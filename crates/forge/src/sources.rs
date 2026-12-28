//! What solc's AST would give, read from the source files instead with solar's parser:
//! each file's string literals, its contracts' doc comments, and where its functions are
//! defined.

use std::collections::BTreeMap;
use std::num::NonZeroUsize;
use std::ops::ControlFlow;
use std::path::Path;
use std::sync::Arc;
use std::sync::atomic::{AtomicUsize, Ordering};

use alloy_primitives::{B256, U256, keccak256};
use serde::Deserialize;

use solar_parse::Parser;
use solar_parse::ast::{self, ItemKind, LitKind, visit::Visit};
use solar_parse::interface::{ColorChoice, Session, source_map::FileName};

use crate::artifacts::{Error, FunctionSpan};

/// One source file, parsed.
#[derive(Debug, Default)]
pub struct Source {
    /// The bytes of each string, hex and unicode literal outside inline assembly, each once,
    /// in source order.
    pub literals: Vec<Vec<u8>>,
    /// Each number literal outside inline assembly, once, in ascending order.
    pub numbers: Vec<U256>,
    /// The functions with a body that its contracts define, in source order.
    pub functions: Vec<FunctionSpan>,
    /// Each contract's doc comment, and its functions' by name.
    pub contracts: BTreeMap<String, Docs>,
    /// Its text, as the build compiled it.
    pub text: Arc<str>,
}

/// The text of a contract's doc comments, as solc gives a node's `documentation`.
#[derive(Debug, Default)]
pub struct Docs {
    pub contract: Option<String>,
    /// Each function's, by name: empty for a constructor, as solc names it. A later
    /// overload's replaces an earlier one's.
    pub functions: BTreeMap<String, String>,
}

/// A source file the build compiled: its id in the compilation and the keccak256 of its text,
/// from the metadata.
#[derive(Clone, Copy, Debug)]
pub struct Compiled {
    pub file: u32,
    pub hash: B256,
}

/// Each source in `compiled`, by its path relative to `root`, read and parsed. Its text is the
/// file on disk if that hashes to what the build compiled, and otherwise the text a full build
/// info under `out` (`forge build --build-info`) holds for it, as when dynamic test linking
/// compiled a rewritten copy: under its path, or under any path with the same hash, as when
/// the compiler named a library's file by an include path (`src/X.sol` for
/// `lib/dep/src/X.sol`). `Err` if none matches, or solar can't parse it.
pub fn read(
    out: &Path,
    root: &Path,
    compiled: &BTreeMap<String, Compiled>,
) -> Result<BTreeMap<String, Source>, Error> {
    let mut texts = BTreeMap::new();
    let mut changed = Vec::new();
    for (path, &Compiled { hash, .. }) in compiled {
        match std::fs::read_to_string(root.join(path)) {
            Ok(text) if keccak256(text.as_bytes()) == hash => {
                texts.insert(path.clone(), text);
            }
            // forge compiles a file with Windows line ends as one with Unix ones.
            Ok(text) => {
                let text = text.replace("\r\n", "\n");
                if keccak256(text.as_bytes()) == hash {
                    texts.insert(path.clone(), text);
                } else {
                    changed.push(path.clone());
                }
            }
            Err(_) => changed.push(path.clone()),
        }
    }
    if !changed.is_empty() {
        let built = built_texts(out)?;
        for path in changed {
            let hash = compiled.get(&path).map(|compiled| compiled.hash);
            let matches = |text: &String| Some(keccak256(text.as_bytes())) == hash;
            let text = built
                .get(&path)
                .into_iter()
                .flatten()
                .find(|text| matches(text))
                .or_else(|| built.values().flatten().find(|text| matches(text)))
                .cloned()
                .ok_or_else(|| Error::Changed { path: path.clone() })?;
            texts.insert(path, text);
        }
    }
    let mut texts: BTreeMap<String, String> = texts;
    let listed: Vec<(&String, &String)> = texts.iter().collect();
    let threads = std::thread::available_parallelism()
        .map_or(1, NonZeroUsize::get)
        .min(listed.len())
        .max(1);
    let next = AtomicUsize::new(0);
    let parsed = std::thread::scope(|scope| {
        let workers: Vec<_> = (0..threads)
            .map(|_| {
                scope.spawn(|| {
                    let mut done = Vec::new();
                    while let Some(&(path, text)) = listed.get(next.fetch_add(1, Ordering::Relaxed))
                    {
                        let file = compiled
                            .get(path)
                            .map_or(u32::MAX, |compiled| compiled.file);
                        done.push((path.clone(), parse(path, text, file)));
                    }
                    done
                })
            })
            .collect();
        let mut parsed = Vec::new();
        for worker in workers {
            parsed.extend(
                worker
                    .join()
                    .unwrap_or_else(|panic| std::panic::resume_unwind(panic)),
            );
        }
        parsed
    });
    let mut sources = BTreeMap::new();
    for (path, source) in parsed {
        let mut source = source.map_err(|message| Error::Solar {
            path: path.clone(),
            message,
        })?;
        source.text = texts.remove(&path).unwrap_or_default().into();
        sources.insert(path, source);
    }
    Ok(sources)
}

#[derive(Deserialize)]
struct FullBuildInfo {
    #[serde(default)]
    input: Option<Input>,
}

#[derive(Deserialize)]
struct Input {
    #[serde(default)]
    sources: BTreeMap<String, Content>,
}

#[derive(Deserialize)]
struct Content {
    #[serde(default)]
    content: Option<String>,
}

/// The texts the full build infos under `out/build-info` compiled, by path: several when
/// builds disagree, which the hash tells apart. None when forge wrote only the short ones.
fn built_texts(out: &Path) -> Result<BTreeMap<String, Vec<String>>, Error> {
    let dir = out.join("build-info");
    let mut texts: BTreeMap<String, Vec<String>> = BTreeMap::new();
    let Ok(entries) = std::fs::read_dir(&dir) else {
        return Ok(texts);
    };
    let mut paths: Vec<_> = entries
        .filter_map(|entry| Some(entry.ok()?.path()))
        .filter(|path| path.extension().is_some_and(|ext| ext == "json"))
        .collect();
    paths.sort_unstable();
    for path in paths {
        let json = std::fs::read_to_string(&path).map_err(|source| Error::Io {
            path: path.clone(),
            source,
        })?;
        let info: FullBuildInfo =
            serde_json::from_str(&json).map_err(|source| Error::Json { path, source })?;
        for (source, content) in info.input.map_or_default(|input| input.sources) {
            if let Some(text) = content.content {
                texts.entry(source).or_default().push(text);
            }
        }
    }
    Ok(texts)
}

/// Parses `text`, the source file the build numbered `file`. `Err` with the parser's
/// diagnostics if it isn't Solidity solar can parse.
pub fn parse(name: &str, text: &str, file: u32) -> Result<Source, String> {
    let sess = Session::builder()
        .with_buffer_emitter(ColorChoice::Never)
        .build();
    let parsed = sess.enter_sequential(|| -> solar_parse::interface::Result<Source> {
        let arena = ast::Arena::new();
        let mut parser = Parser::from_source_code(
            &sess,
            &arena,
            FileName::Custom(name.to_owned()),
            text.to_owned(),
        )?;
        let unit = parser.parse_file().map_err(|error| error.emit())?;
        // The visitor borrows the unit for as long as the arena lives.
        let unit = &*arena.alloc(unit);
        let mut literals = Literals::default();
        let _ = literals.visit_source_unit(unit);
        let mut source = Source {
            literals: literals.found,
            numbers: literals.numbers.into_iter().collect(),
            ..Source::default()
        };
        for item in unit.items.iter() {
            let ItemKind::Contract(contract) = &item.kind else {
                continue;
            };
            let name = contract.name.as_str().to_owned();
            let mut docs = Docs {
                contract: doc_text(&item.docs),
                functions: BTreeMap::new(),
            };
            for member in contract.body.iter() {
                let ItemKind::Function(function) = &member.kind else {
                    continue;
                };
                let word = match function.kind {
                    ast::FunctionKind::Modifier => continue,
                    ast::FunctionKind::Constructor => "constructor",
                    ast::FunctionKind::Function => "function",
                    ast::FunctionKind::Fallback => "fallback",
                    ast::FunctionKind::Receive => "receive",
                };
                let own = function.header.name.map(|ident| ident.as_str().to_owned());
                if let Some(text) = doc_text(&member.docs) {
                    docs.functions.insert(own.clone().unwrap_or_default(), text);
                }
                if !function.is_implemented() {
                    continue;
                }
                let Ok(range) = sess.source_map().span_to_range(member.span) else {
                    continue;
                };
                source.functions.push(FunctionSpan {
                    contract: name.clone(),
                    name: own.unwrap_or_else(|| word.to_owned()),
                    mutability: function
                        .header
                        .state_mutability
                        .map_or("nonpayable", |mutability| mutability.to_str())
                        .to_owned(),
                    visibility: visibility(function, contract.kind).to_owned(),
                    file,
                    start: range.start,
                    length: range.len(),
                });
            }
            source.contracts.insert(name, docs);
        }
        Ok(source)
    });
    match (parsed, sess.emitted_errors()) {
        (Ok(source), None | Some(Ok(()))) => Ok(source),
        (Ok(_) | Err(_), Some(Err(diagnostics))) => Err(diagnostics.to_string()),
        (Err(_), None | Some(Ok(()))) => Err(String::from("solar failed without a diagnostic")),
    }
}

/// A function's visibility, with solc's default where none is written: a constructor is
/// `internal` in an abstract contract and `public` otherwise, `fallback` and `receive` are
/// `external`, and a function is `public`.
fn visibility(function: &ast::ItemFunction<'_>, contract: ast::ContractKind) -> &'static str {
    match function.header.visibility {
        Some(visibility) => visibility.to_str(),
        None => match function.kind {
            ast::FunctionKind::Constructor if contract.is_abstract_contract() => "internal",
            ast::FunctionKind::Fallback | ast::FunctionKind::Receive => "external",
            ast::FunctionKind::Constructor
            | ast::FunctionKind::Function
            | ast::FunctionKind::Modifier => "public",
        },
    }
}

/// The doc comments before an item as one text: each comment's lines, without a block
/// comment's leading `*`, joined by newlines. `None` if there are none.
fn doc_text(docs: &ast::DocComments<'_>) -> Option<String> {
    let mut lines = Vec::new();
    for doc in docs.iter() {
        for line in doc.symbol.as_str().lines() {
            lines.push(match doc.kind {
                ast::token::CommentKind::Line => line,
                ast::token::CommentKind::Block => {
                    let line = line.trim_start();
                    line.strip_prefix('*').unwrap_or(line)
                }
            });
        }
    }
    (!lines.is_empty()).then(|| lines.join("\n"))
}

/// The string and number literals a walk of a source unit meets, outside inline assembly,
/// which solc's AST gives as `YulLiteral`s rather than `Literal`s.
#[derive(Default)]
struct Literals {
    found: Vec<Vec<u8>>,
    seen: std::collections::BTreeSet<Vec<u8>>,
    numbers: std::collections::BTreeSet<U256>,
}

impl<'ast> Visit<'ast> for Literals {
    type BreakValue = ();

    fn visit_lit(&mut self, lit: &'ast ast::Lit<'_>) -> ControlFlow<()> {
        match lit.kind {
            LitKind::Str(_, bytes, _) => {
                let bytes = bytes.as_byte_str();
                if !self.seen.contains(bytes) {
                    self.seen.insert(bytes.to_vec());
                    self.found.push(bytes.to_vec());
                }
            }
            LitKind::Number(value) => {
                self.numbers.insert(value);
            }
            LitKind::BigNumber(_)
            | LitKind::Rational(_, _)
            | LitKind::Address(_)
            | LitKind::Bool(_)
            | LitKind::Err(_) => {}
        }
        ControlFlow::Continue(())
    }

    fn visit_yul_block(&mut self, _block: &'ast ast::yul::Block<'ast>) -> ControlFlow<()> {
        ControlFlow::Continue(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const SOURCE: &str = r#"
/** @custom:halmos --loop 4
 * @dev forge-config: default.fuzz.runs = 10
 */
abstract contract A {
    constructor() {}
    /// forge-config: default.isolate = true
    function f() external pure returns (bytes32) {
        assembly { let x := "in assembly" }
        return keccak256(abi.encodePacked("one" "two", hex"0102", unicode"é", "one" "two"));
    }
    function g() internal virtual;
    modifier m() { _; }
    receive() external payable {}
}
"#;

    #[test]
    fn literals_are_the_bytes_of_each_string_once_outside_assembly() {
        let source = parse("A.sol", SOURCE, 3).unwrap();
        assert_eq!(
            source.literals,
            vec![b"onetwo".to_vec(), vec![1, 2], "é".as_bytes().to_vec()]
        );
    }

    #[test]
    fn spans_cover_implemented_functions_with_solcs_defaults() {
        let source = parse("A.sol", SOURCE, 3).unwrap();
        let names: Vec<(&str, &str, &str)> = source
            .functions
            .iter()
            .map(|span| {
                (
                    span.name.as_str(),
                    span.visibility.as_str(),
                    span.mutability.as_str(),
                )
            })
            .collect();
        assert_eq!(
            names,
            vec![
                ("constructor", "internal", "nonpayable"),
                ("f", "external", "pure"),
                ("receive", "external", "payable"),
            ]
        );
        let f = &source.functions[1];
        assert_eq!(f.file, 3);
        assert!(SOURCE[f.start..f.start + f.length].starts_with("function f()"));
        assert!(SOURCE[f.start..f.start + f.length].ends_with('}'));
    }

    #[test]
    fn doc_comments_lose_a_block_comments_stars() {
        let source = parse("A.sol", SOURCE, 3).unwrap();
        let docs = &source.contracts["A"];
        let contract = docs.contract.as_deref().unwrap();
        assert!(!contract.contains('*'), "{contract}");
        assert!(contract.contains("@custom:halmos --loop 4"), "{contract}");
        assert_eq!(
            docs.functions.get("f").map(String::as_str),
            Some(" forge-config: default.isolate = true")
        );
    }

    /// A mapping key Solar folds into its slot, `m[0xfa..]`, reaches the slot search only
    /// from the source: the code pushes the slot, not the key.
    #[test]
    fn numbers_are_each_number_literal_once_outside_assembly() {
        let source = parse(
            "B.sol",
            "contract B { mapping(uint => uint) m; function f() public { \
             m[0xfaaa] = 50; m[0xfaaa] = 2e3; uint x = 0.5 * 4; \
             assembly { let y := 77 } } }",
            0,
        )
        .unwrap();
        assert_eq!(
            source.numbers,
            [4u64, 50, 2000, 0xfaaa].map(U256::from).to_vec()
        );
    }

    #[test]
    fn a_file_solar_cant_parse_is_an_error() {
        assert!(parse("Bad.sol", "contract {", 0).is_err());
    }
}
