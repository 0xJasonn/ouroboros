//! What `forge build` writes to `out/`: each contract's ABI, creation and runtime code, and
//! the source it came from, which is how `vm.deployCode` names it.

use std::collections::{BTreeMap, BTreeSet};
use std::num::NonZeroUsize;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Arc, Mutex};

use alloy_json_abi::JsonAbi;
use alloy_primitives::{Address, B256, hex};
use memchr::memmem;
use serde::Deserialize;
use serde::de::DeserializeOwned;

use ouroboros_concrete::Template;
use ouroboros_evm::forge_env::CREATE2_DEPLOYER;

use crate::layout::{self, Layout};
use crate::repro;
use crate::sources;

#[derive(Debug, thiserror::Error)]
pub enum Error {
    #[error("reading {path}: {source}")]
    Io {
        path: PathBuf,
        source: std::io::Error,
    },
    #[error("parsing {path}: {source}")]
    Json {
        path: PathBuf,
        source: serde_json::Error,
    },
    #[error(
        "{path} isn't the text the build compiled: its keccak256 differs from the metadata's. \
         Rebuild; a test file dynamic test linking rewrote needs `forge build --build-info`, or \
         `dynamic_test_linking = false`"
    )]
    Changed { path: String },
    #[error("parsing {path} with solar: {message}")]
    Solar { path: String, message: String },
    #[error(
        "{path} has no storageLayout: build as ouroboros does, with `forge build --extra-output \
         storageLayout metadata` and `dynamic_test_linking = false`, or drop `--no-build`"
    )]
    NoLayout { path: PathBuf },
}

/// A compiled contract.
#[derive(Clone, Debug)]
pub struct Artifact {
    /// The source file, relative to the project root, as forge names it.
    pub source: String,
    pub name: String,
    pub abi: JsonAbi,
    /// Creation code; empty for an interface or abstract contract, and `None` when it needs
    /// libraries linked, until [`Index::new`] links them.
    pub bytecode: Option<Vec<u8>>,
    /// Deployed code, `None` like `bytecode`; empty for an interface.
    pub deployed: Option<Vec<u8>>,
    /// Where `deployed` holds immutables, as `(start, length)`: the constructor fills
    /// them in, so deployed instances differ there.
    pub immutables: Vec<(usize, usize)>,
    /// The text of its `@custom:halmos` tags: the contract's, and each function's by
    /// signature.
    pub natspec: Natspec,
    /// Its source file's id in the compilation, which `source_map` and the build info
    /// name files by.
    pub source_id: Option<u32>,
    /// solc's source map of `deployed`: one `start:length:file:jump:depth` entry per
    /// instruction, an empty field repeating the entry before.
    pub source_map: Option<String>,
    /// Every function with a body that its source file's contracts define.
    pub functions: Vec<FunctionSpan>,
    /// The bytes of every string and hex literal in its source file, outside inline
    /// assembly: what the code may hash, such as `keccak256("...")`, which solc folds into a constant.
    pub literals: Vec<Vec<u8>>,
    /// Every number literal in its source file, outside inline assembly: keys a compiler may
    /// fold into a storage slot, as Solar folds `m[0xfa..]` without pushing the key.
    pub numbers: Vec<alloy_primitives::U256>,
    /// The project it was built in, which [`crate::reach`] compiles its source again from.
    pub project: Arc<Project>,
    /// Its code before libraries are linked in, when it needs any.
    pub unlinked: Option<Unlinked>,
    /// Its storage, from solc's `storageLayout`; empty when the build has none.
    pub layout: Layout,
}

/// Code with a library's address left out wherever it calls one.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Unlinked {
    /// Creation code, with zeros where the addresses go.
    pub bytecode: Vec<u8>,
    /// Deployed code, the same way.
    pub deployed: Vec<u8>,
    /// Each library, by source and name, with where its address goes in `bytecode` and
    /// in `deployed`.
    pub libraries: BTreeMap<(String, String), (Vec<usize>, Vec<usize>)>,
}

/// Where a function is defined: its bytes `start..start + length` in source file `file`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FunctionSpan {
    pub contract: String,
    /// Its name; for a constructor, `fallback` or `receive`, that word.
    pub name: String,
    /// `pure`, `view`, `nonpayable` or `payable`.
    pub mutability: String,
    /// `external`, `public`, `internal` or `private`.
    pub visibility: String,
    pub file: u32,
    pub start: usize,
    pub length: usize,
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Natspec {
    pub contract: Option<String>,
    pub functions: BTreeMap<String, String>,
    /// The `forge-config:` lines of the contract's own doc comment.
    pub contract_config: Vec<String>,
    /// The `forge-config:` lines of each of the contract's own functions' doc comments, by
    /// name, as forge keys them.
    pub function_config: BTreeMap<String, Vec<String>>,
    /// Whether the contract's own doc comment has the tag of a repro ouroboros wrote.
    pub repro: bool,
}

/// What a build compiled, for compiling it again ([`crate::reach`]): its import remappings, as
/// `context:prefix=target`, and the text of each source it read, by the path its metadata
/// names it by, as [`sources::read`] verified it against the build's hash.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Project {
    pub remappings: Vec<String>,
    pub sources: BTreeMap<String, Arc<str>>,
}

impl Artifact {
    /// `"<source>:<name>"`, the identifier forge's preprocessor passes to `deployCode`.
    pub fn id(&self) -> String {
        format!("{}:{}", self.source, self.name)
    }

    /// Where its deployed code differs from deployment to deployment, as `(start, length)`:
    /// its immutables, which the constructor fills, its libraries' addresses, which Chimera
    /// mode links where the fuzzers' settings place them, and, for a library, its own address.
    pub fn variable_ranges(&self) -> Vec<(usize, usize)> {
        let libraries = self.unlinked.iter().flat_map(|unlinked| {
            unlinked
                .libraries
                .values()
                .flat_map(|(_, in_deployed)| in_deployed)
                .map(|&start| (start, Address::len_bytes()))
        });
        self.immutables
            .iter()
            .copied()
            .chain(libraries)
            .chain(self.call_guard())
            .collect()
    }

    /// A library's own address in its deployed code: solc starts that code with
    /// `PUSH20 0; ADDRESS; EQ`, a guard that tells a direct call from a `DELEGATECALL`, and its
    /// deployment writes the library's address over the zeros.
    fn call_guard(&self) -> Option<(usize, usize)> {
        const PUSH20: u8 = 0x73;
        const ADDRESS: u8 = 0x30;
        const EQ: u8 = 0x14;
        let code = self.deployed.as_deref()?;
        let after = 1 + Address::len_bytes();
        let zeros = code.get(1..after)?;
        (code.first() == Some(&PUSH20)
            && zeros.iter().all(|&byte| byte == 0)
            && code.get(after..after + 2) == Some(&[ADDRESS, EQ][..]))
        .then_some((1, Address::len_bytes()))
    }
}

#[derive(Deserialize)]
struct Raw {
    abi: JsonAbi,
    bytecode: Code,
    #[serde(rename = "deployedBytecode", default)]
    deployed_bytecode: Option<DeployedCode>,
    metadata: Option<Metadata>,
    #[serde(default)]
    id: Option<u32>,
    #[serde(rename = "storageLayout", default)]
    storage_layout: Option<layout::Raw>,
}

/// Where solc left a library's address out: by source, then library name.
type LinkReferences = BTreeMap<String, BTreeMap<String, Vec<CodeRange>>>;

#[derive(Deserialize)]
struct Code {
    object: String,
    #[serde(rename = "linkReferences", default)]
    link_references: LinkReferences,
}

#[derive(Deserialize)]
struct DeployedCode {
    object: String,
    #[serde(rename = "linkReferences", default)]
    link_references: LinkReferences,
    #[serde(rename = "sourceMap", default)]
    source_map: Option<String>,
    #[serde(rename = "immutableReferences", default)]
    immutable_references: Option<BTreeMap<String, Vec<CodeRange>>>,
}

#[derive(Deserialize)]
struct CodeRange {
    start: usize,
    length: usize,
}

#[derive(Deserialize)]
struct Metadata {
    #[serde(default)]
    compiler: Option<Compiler>,
    settings: Settings,
    /// Each source file's hash, by path.
    #[serde(default)]
    sources: BTreeMap<String, Hashed>,
    #[serde(default)]
    output: Option<Output>,
}

#[derive(Deserialize)]
struct Compiler {
    version: String,
}

/// Whether solc at `version` (`0.4.26+commit.4563c3fc`) writes `storageLayout`, as 0.5.13
/// and later do; a version that doesn't parse is taken to.
fn writes_layout(version: &str) -> bool {
    let release = version.split(['+', '-']).next().unwrap_or(version);
    let parts: Option<Vec<u32>> = release.split('.').map(|part| part.parse().ok()).collect();
    match parts.as_deref() {
        Some(&[major, minor, patch]) => (major, minor, patch) >= (0, 5, 13),
        Some(_) | None => true,
    }
}

#[derive(Deserialize)]
struct Hashed {
    keccak256: B256,
}

#[derive(Deserialize)]
struct Output {
    #[serde(default)]
    devdoc: Option<Devdoc>,
}

#[derive(Deserialize)]
struct Devdoc {
    #[serde(default)]
    methods: BTreeMap<String, Method>,
}

#[derive(Deserialize)]
struct Method {
    #[serde(rename = "custom:halmos")]
    halmos: Option<String>,
}

#[derive(Deserialize)]
struct Settings {
    #[serde(rename = "compilationTarget")]
    compilation_target: BTreeMap<String, String>,
    #[serde(default)]
    remappings: Vec<String>,
}

/// Every artifact under `out`, sorted by identifier, with what its source file under `root`
/// gives ([`sources::read`]). Files that aren't contract artifacts (`build-info/`, and
/// artifacts without metadata) are skipped, and so, when `root` holds forge's build cache,
/// are the artifacts it doesn't list: forge leaves those of an earlier build in `out`, such
/// as the `VmContractHelper…` that `forge test`'s dynamic test linking writes.
pub fn load(out: &Path, root: &Path) -> Result<Vec<Artifact>, Error> {
    let built = built(root)?;
    let mut paths = Vec::new();
    let mut dirs = vec![out.to_path_buf()];
    while let Some(dir) = dirs.pop() {
        let entries = std::fs::read_dir(&dir).map_err(|source| Error::Io {
            path: dir.clone(),
            source,
        })?;
        for entry in entries {
            let path = entry
                .map_err(|source| Error::Io {
                    path: dir.clone(),
                    source,
                })?
                .path();
            if path.is_dir() {
                if path.file_name().is_some_and(|name| name != "build-info") {
                    dirs.push(path);
                }
                continue;
            }
            let listed = built.as_ref().is_none_or(|built| {
                path.strip_prefix(out)
                    .is_ok_and(|relative| built.contains(relative))
            });
            if path.extension().is_some_and(|ext| ext == "json") && listed {
                paths.push(path);
            }
        }
    }
    // Sorted, so the error reported among several bad files doesn't depend on the order
    // the directories list them in.
    paths.sort_unstable();
    let mut artifacts = Vec::new();
    let mut compiled = BTreeMap::new();
    // By remappings, which every artifact of a build shares, the sources its compilations read.
    let mut read_by: BTreeMap<Vec<String>, BTreeSet<String>> = BTreeMap::new();
    let mut remappings_of = Vec::new();
    for parsed in parse_all(&paths) {
        let Some(Parsed {
            artifact,
            hash,
            remappings,
            read,
        }) = parsed?
        else {
            continue;
        };
        let hash = hash.ok_or_else(|| Error::Changed {
            path: artifact.source.clone(),
        })?;
        // A file with no contract of its own, such as one of file-level constants, has no
        // artifact to give its id.
        for (path, &hash) in &read {
            compiled.entry(path.clone()).or_insert(sources::Compiled {
                file: u32::MAX,
                hash,
            });
        }
        read_by
            .entry(remappings.clone())
            .or_default()
            .extend(read.into_keys());
        let file = artifact.source_id.unwrap_or(u32::MAX);
        compiled.insert(artifact.source.clone(), sources::Compiled { file, hash });
        artifacts.push(artifact);
        remappings_of.push(remappings);
    }
    let sources = sources::read(out, root, &compiled)?;
    let projects: BTreeMap<Vec<String>, Arc<Project>> = read_by
        .into_iter()
        .map(|(remappings, read)| {
            let texts = read
                .into_iter()
                .filter_map(|path| {
                    let text = Arc::clone(&sources.get(&path)?.text);
                    Some((path, text))
                })
                .collect();
            let project = Project {
                remappings: remappings.clone(),
                sources: texts,
            };
            (remappings, Arc::new(project))
        })
        .collect();
    for (artifact, remappings) in artifacts.iter_mut().zip(&remappings_of) {
        if let Some(source) = sources.get(&artifact.source) {
            attach(artifact, source);
        }
        if let Some(project) = projects.get(remappings) {
            artifact.project = Arc::clone(project);
        }
    }
    artifacts.sort_by_key(Artifact::id);
    Ok(artifacts)
}

/// Gives `artifact` its source file's literals and function spans, and its contract's tags.
fn attach(artifact: &mut Artifact, source: &sources::Source) {
    artifact.literals.clone_from(&source.literals);
    artifact.numbers.clone_from(&source.numbers);
    artifact.functions.clone_from(&source.functions);
    let Some(docs) = source.contracts.get(&artifact.name) else {
        return;
    };
    let natspec = &mut artifact.natspec;
    if let Some(text) = &docs.contract {
        natspec.contract = halmos_tags(text);
        natspec.contract_config = forge_config(text);
        natspec.repro = text.contains(repro::TAG);
    }
    natspec.function_config = docs
        .functions
        .iter()
        .filter_map(|(name, text)| {
            let lines = forge_config(text);
            (!lines.is_empty()).then(|| (name.clone(), lines))
        })
        .collect();
}

/// [`parse`] of each of `paths`, in their order, on a thread per core: parsing is most of a
/// run's startup in a project of many contracts. Each thread takes
/// the largest file not yet taken, so a large file isn't left to finish alone at the end.
fn parse_all(paths: &[PathBuf]) -> Vec<Result<Option<Parsed>, Error>> {
    let threads = std::thread::available_parallelism()
        .map_or(1, NonZeroUsize::get)
        .min(paths.len());
    let mut largest_first: Vec<&PathBuf> = paths.iter().collect();
    // A file that can't be read sorts last; `parse` reports it.
    largest_first.sort_by_cached_key(|path| {
        std::cmp::Reverse(std::fs::metadata(path).map_or(0, |metadata| metadata.len()))
    });
    let next = AtomicUsize::new(0);
    let mut parsed = std::thread::scope(|scope| {
        let mut workers = Vec::with_capacity(threads);
        for _ in 0..threads {
            workers.push(scope.spawn(|| {
                let mut done = Vec::new();
                while let Some(&path) = largest_first.get(next.fetch_add(1, Ordering::Relaxed)) {
                    done.push((path, parse(path)));
                }
                done
            }));
        }
        let mut parsed = Vec::with_capacity(paths.len());
        for worker in workers {
            parsed.extend(
                worker
                    .join()
                    .unwrap_or_else(|panic| std::panic::resume_unwind(panic)),
            );
        }
        parsed
    });
    parsed.sort_unstable_by_key(|&(path, _)| path);
    parsed.into_iter().map(|(_, result)| result).collect()
}

/// An artifact without what its source gives ([`attach`]), and the hash of that source,
/// which the metadata gives.
struct Parsed {
    artifact: Artifact,
    hash: Option<B256>,
    /// The compilation's import remappings, which the metadata gives.
    remappings: Vec<String>,
    /// Each source file the compilation read, with its hash, which the metadata gives.
    read: BTreeMap<String, B256>,
}

/// The artifact at `path`.
fn parse(path: &Path) -> Result<Option<Parsed>, Error> {
    let json = std::fs::read(path).map_err(|source| Error::Io {
        path: path.to_path_buf(),
        source,
    })?;
    let raw: Raw = from_artifact(&json).map_err(|source| Error::Json {
        path: path.to_path_buf(),
        source,
    })?;
    let Some(metadata) = raw.metadata else {
        return Ok(None);
    };
    // Without a layout the fuzzer's state signatures see no mappings: on Aave a build without
    // it kept seven times the states and made calls at half the rate. A compiler before
    // solc 0.5.13 has none to give, such as WETH9's 0.4 in many test setups.
    let layout = match (&raw.storage_layout, &metadata.compiler) {
        (Some(storage_layout), _) => Layout::new(storage_layout),
        (None, Some(compiler)) if !writes_layout(&compiler.version) => Layout::default(),
        (None, _) => {
            return Err(Error::NoLayout {
                path: path.to_path_buf(),
            });
        }
    };
    let Some((source, name)) = metadata.settings.compilation_target.into_iter().next() else {
        return Ok(None);
    };
    let source_hash = metadata.sources.get(&source).map(|hashed| hashed.keccak256);
    let remappings = metadata.settings.remappings;
    let read = metadata
        .sources
        .iter()
        .map(|(path, hashed)| (path.clone(), hashed.keccak256))
        .collect();
    let functions = metadata
        .output
        .and_then(|output| output.devdoc)
        .map_or_default(|devdoc| {
            devdoc
                .methods
                .into_iter()
                .filter_map(|(signature, method)| Some((signature, method.halmos?)))
                .collect()
        });
    let no_references = LinkReferences::new();
    let deployed_references = raw
        .deployed_bytecode
        .as_ref()
        .map_or(&no_references, |code| &code.link_references);
    let unlinked = unlinked(
        &raw.bytecode,
        raw.deployed_bytecode.as_ref(),
        deployed_references,
    );
    // Unlinked libraries leave `__$…$__` placeholders, which aren't hex.
    let bytecode = hex::decode(&raw.bytecode.object).ok();
    let source_map = raw
        .deployed_bytecode
        .as_ref()
        .and_then(|code| code.source_map.clone());
    let (deployed, immutables) = match raw.deployed_bytecode {
        Some(code) => {
            let mut immutables: Vec<(usize, usize)> = code
                .immutable_references
                .into_iter()
                .flat_map(BTreeMap::into_values)
                .flatten()
                .map(|range| (range.start, range.length))
                .collect();
            immutables.sort_unstable();
            (hex::decode(&code.object).ok(), immutables)
        }
        None => (None, Vec::new()),
    };
    Ok(Some(Parsed {
        artifact: Artifact {
            source,
            name,
            abi: raw.abi,
            bytecode,
            deployed,
            immutables,
            natspec: Natspec {
                functions,
                ..Natspec::default()
            },
            source_id: raw.id,
            source_map,
            functions: Vec::new(),
            literals: Vec::new(),
            numbers: Vec::new(),
            project: Arc::default(),
            unlinked,
            layout,
        },
        hash: source_hash,
        remappings,
        read,
    }))
}

/// The code of an artifact that needs libraries linked, or `None` when it needs none.
fn unlinked(
    bytecode: &Code,
    deployed: Option<&DeployedCode>,
    deployed_references: &LinkReferences,
) -> Option<Unlinked> {
    if bytecode.link_references.is_empty() && deployed_references.is_empty() {
        return None;
    }
    let mut libraries: BTreeMap<(String, String), (Vec<usize>, Vec<usize>)> = BTreeMap::new();
    for (references, deployed) in [
        (&bytecode.link_references, false),
        (deployed_references, true),
    ] {
        for (source, names) in references {
            for (name, ranges) in names {
                let offsets = libraries.entry((source.clone(), name.clone())).or_default();
                let offsets = if deployed {
                    &mut offsets.1
                } else {
                    &mut offsets.0
                };
                offsets.extend(ranges.iter().map(|range| range.start));
            }
        }
    }
    Some(Unlinked {
        bytecode: zeroed(&bytecode.object, &bytecode.link_references)?,
        deployed: deployed.map_or(Some(Vec::new()), |code| {
            zeroed(&code.object, deployed_references)
        })?,
        libraries,
    })
}

/// `object` decoded, with zeros where `references` place a library's address.
fn zeroed(object: &str, references: &LinkReferences) -> Option<Vec<u8>> {
    let mut text = object
        .strip_prefix("0x")
        .unwrap_or(object)
        .as_bytes()
        .to_vec();
    for range in references.values().flat_map(BTreeMap::values).flatten() {
        let hex_digits = text.get_mut(2 * range.start..2 * (range.start + range.length))?;
        hex_digits.fill(b'0');
    }
    hex::decode(text).ok()
}

/// Writes `address` into `code` at each of `offsets`.
fn place(code: &mut [u8], offsets: &[usize], address: Address) {
    for &offset in offsets {
        if let Some(bytes) = code.get_mut(offset..offset + Address::len_bytes()) {
            bytes.copy_from_slice(address.as_slice());
        }
    }
}

/// Links every artifact as forge's test runner does when the CREATE2 deployer is there:
/// each library goes at the deployer's CREATE2 address, with salt 0, of its creation code
/// with its own libraries linked, so those are placed first. The libraries any artifact
/// needs are placed in order of their identifiers, each time the first whose libraries
/// are all placed, which is then swapped out of the list, as forge's linker does. Returns
/// their creation code in that order, which is the order forge deploys them in. An artifact
/// whose libraries can't all be placed, because one has no artifact or they need each other
/// in a cycle, stays unlinked.
fn link(artifacts: &mut [Artifact]) -> Vec<Vec<u8>> {
    let positions: BTreeMap<(String, String), usize> = artifacts
        .iter()
        .enumerate()
        .map(|(position, artifact)| ((artifact.source.clone(), artifact.name.clone()), position))
        .collect();
    let libraries_of = |artifact: &Artifact| -> Vec<Option<usize>> {
        artifact
            .unlinked
            .as_ref()
            .map_or_else(Vec::new, |unlinked| {
                unlinked
                    .libraries
                    .keys()
                    .map(|key| positions.get(key).copied())
                    .collect()
            })
    };
    let mut needed = std::collections::BTreeSet::new();
    let mut stack: Vec<usize> = artifacts.iter().flat_map(&libraries_of).flatten().collect();
    while let Some(position) = stack.pop() {
        if needed.insert(position) {
            stack.extend(
                artifacts
                    .get(position)
                    .into_iter()
                    .flat_map(&libraries_of)
                    .flatten(),
            );
        }
    }
    let mut pending: Vec<usize> = needed.into_iter().collect();
    let mut addresses: BTreeMap<usize, Address> = BTreeMap::new();
    let mut deployed: Vec<(Address, Vec<u8>)> = Vec::new();
    loop {
        let next = pending.iter().enumerate().find_map(|(index, &position)| {
            let code = linked_code(artifacts.get(position)?, &positions, &addresses)?.0;
            Some((index, position, code))
        });
        let Some((index, position, code)) = next else {
            break;
        };
        pending.swap_remove(index);
        let address = CREATE2_DEPLOYER.create2_from_code(B256::ZERO, &code);
        if deployed.iter().all(|(placed, _)| *placed != address) {
            deployed.push((address, code));
        }
        addresses.insert(position, address);
    }
    for artifact in artifacts.iter_mut() {
        if artifact.unlinked.is_some()
            && let Some((bytecode, code)) = linked_code(artifact, &positions, &addresses)
        {
            artifact.bytecode = Some(bytecode);
            artifact.deployed = Some(code);
        }
    }
    deployed.into_iter().map(|(_, code)| code).collect()
}

/// `artifact`'s creation and deployed code with its libraries at `addresses`, or `None`
/// while one of them isn't placed.
fn linked_code(
    artifact: &Artifact,
    positions: &BTreeMap<(String, String), usize>,
    addresses: &BTreeMap<usize, Address>,
) -> Option<(Vec<u8>, Vec<u8>)> {
    let Some(unlinked) = &artifact.unlinked else {
        return Some((artifact.bytecode.clone()?, artifact.deployed.clone()?));
    };
    let mut bytecode = unlinked.bytecode.clone();
    let mut deployed = unlinked.deployed.clone();
    for (library, (in_bytecode, in_deployed)) in &unlinked.libraries {
        let address = *addresses.get(positions.get(library)?)?;
        place(&mut bytecode, in_bytecode, address);
        place(&mut deployed, in_deployed, address);
    }
    Some((bytecode, deployed))
}

/// `artifact`'s creation code with each library at the address `libraries` gives its
/// name, as crytic-compile's `--compile-libraries` links them, which matches on the name
/// alone. `Err` names a library it needs that `libraries` doesn't.
pub fn linked_by_name(
    artifact: &Artifact,
    libraries: &[(String, Address)],
) -> Result<Vec<u8>, String> {
    let Some(unlinked) = &artifact.unlinked else {
        return artifact
            .bytecode
            .clone()
            .ok_or_else(|| format!("`{}` has no creation code", artifact.id()));
    };
    let mut bytecode = unlinked.bytecode.clone();
    for ((_, library), (in_bytecode, _)) in &unlinked.libraries {
        let Some(&(_, address)) = libraries.iter().find(|(name, _)| name == library) else {
            return Err(format!(
                "`{}` needs library `{library}`, which `--compile-libraries` doesn't place",
                artifact.id()
            ));
        };
        place(&mut bytecode, in_bytecode, address);
    }
    Ok(bytecode)
}

/// The text of the `@custom:halmos` tags in a doc comment, joined: each runs until the
/// next tag.
fn halmos_tags(text: &str) -> Option<String> {
    let mut in_tag = false;
    let mut found = Vec::new();
    for word in text.split_whitespace() {
        if word.starts_with('@') {
            in_tag = word == "@custom:halmos";
        } else if in_tag {
            found.push(word);
        }
    }
    (!found.is_empty()).then(|| found.join(" "))
}

/// What follows `forge-config:` on each line of a doc comment that has it, as forge reads
/// inline config.
fn forge_config(text: &str) -> Vec<String> {
    const PREFIX: &str = "forge-config:";
    text.lines()
        .filter_map(|line| {
            let at = line.find(PREFIX)?;
            Some(line.get(at + PREFIX.len()..)?.trim().to_owned())
        })
        .collect()
}

/// Finds artifacts the way `vm.deployCode` and `vm.getCode` name them: `"path:Name"`,
/// `"File.sol:Name"`, `"Name"`, or a file with one contract.
pub struct Index {
    artifacts: Vec<Artifact>,
    libraries: Vec<Vec<u8>>,
    /// The project root, which a `deployCode` path to a `.json` file is relative to.
    root: PathBuf,
    /// The creation code of each `.json` file read so far, as a path deploys it again on
    /// every run.
    files: Mutex<BTreeMap<String, Option<Vec<u8>>>>,
}

/// A copy for another thread, as the fuzzer's symbolic worker takes: the files read so far
/// copied with it.
impl Clone for Index {
    fn clone(&self) -> Self {
        let files = self
            .files
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner)
            .clone();
        Self {
            artifacts: self.artifacts.clone(),
            libraries: self.libraries.clone(),
            root: self.root.clone(),
            files: Mutex::new(files),
        }
    }
}

impl Index {
    /// The index of `artifacts`, with their libraries linked by `link`.
    pub fn new(mut artifacts: Vec<Artifact>) -> Self {
        let libraries = link(&mut artifacts);
        Self {
            artifacts,
            libraries,
            root: PathBuf::new(),
            files: Mutex::new(BTreeMap::new()),
        }
    }

    /// Resolves `.json` paths against `root`.
    #[must_use]
    pub fn with_root(mut self, root: &Path) -> Self {
        self.root = root.to_path_buf();
        self
    }

    pub fn artifacts(&self) -> &[Artifact] {
        &self.artifacts
    }

    /// The project root, as [`Index::with_root`] set it.
    pub fn root(&self) -> &Path {
        &self.root
    }

    /// The artifact Echidna's `deployContracts` means by `name`: one whose
    /// `"<source>:<name>"` ends with `":<name>"`, or with `name` itself when it has a `:`.
    /// Echidna takes the first match in its build's order, so more than one is an error
    /// here rather than a guess.
    pub fn by_echidna_name(&self, name: &str) -> Result<&Artifact, String> {
        let suffix = if name.contains(':') {
            name.to_owned()
        } else {
            format!(":{name}")
        };
        let mut found = self
            .artifacts
            .iter()
            .filter(|artifact| artifact.id().ends_with(&suffix));
        match (found.next(), found.next()) {
            (Some(artifact), None) => Ok(artifact),
            (None, _) => Err(format!("no contract is named `{name}`")),
            (Some(first), Some(second)) => Err(format!(
                "`{name}` names more than one contract, such as `{}` and `{}`, and which one \
                 Echidna takes depends on its build's order",
                first.id(),
                second.id()
            )),
        }
    }

    /// The creation code of each library the artifacts are linked against, in the order
    /// forge deploys them before each test contract.
    pub fn libraries(&self) -> &[Vec<u8>] {
        &self.libraries
    }

    /// The literals searched for the storage slots `artifact`'s tests can reach as
    /// constants, as solc folds `m[3]` ([`ouroboros_expr::slot_inputs`]): those of its own
    /// code only, which embeds the initcode of what it creates and the code it etches, with
    /// the libraries and the artifacts its string literals name for `vm.deployCode` added,
    /// and the number literals of their sources, which a compiler that folds a whole key
    /// into its slot (Solar) leaves out of the code. A project's literals together are
    /// thousands, which crowd a test's own keys out of the search or make it take seconds.
    pub fn slot_literals(&self, artifact: &Artifact) -> Vec<alloy_primitives::U256> {
        let named: Vec<&Artifact> = std::iter::once(artifact)
            .chain(
                artifact
                    .literals
                    .iter()
                    .filter_map(|literal| std::str::from_utf8(literal).ok())
                    .filter_map(|name| self.find(name)),
            )
            .collect();
        let pushed = named
            .iter()
            .flat_map(|artifact| [&artifact.bytecode, &artifact.deployed])
            .flatten()
            .chain(&self.libraries)
            .flat_map(|code| {
                ouroboros_evm::Program::decode(code)
                    .instrs()
                    .iter()
                    .filter_map(|instr| {
                        if let ouroboros_evm::Opcode::Push { size: _, value } = instr.op {
                            Some(value)
                        } else {
                            None
                        }
                    })
                    .collect::<Vec<_>>()
            });
        let numbers = named
            .iter()
            .flat_map(|artifact| artifact.numbers.iter().copied());
        // Selectors from the whole project: a contract the test creates keeps a selector it
        // folded into a slot only in its own source, and a project has few numbers that size.
        let selectors = self
            .artifacts
            .iter()
            .flat_map(|artifact| artifact.numbers.iter().copied())
            .filter(|&number| ouroboros_expr::selector_key(number).is_some());
        let all: BTreeSet<alloy_primitives::U256> =
            pushed.chain(numbers).chain(selectors).collect();
        all.into_iter().collect()
    }

    /// The artifacts whose deployed code `code` is, but for immutables and the addresses of
    /// its libraries: Chimera mode links them where the fuzzers' settings place them, not at
    /// forge's addresses, which the artifact's code holds.
    pub fn deployed_as<'a>(&'a self, code: &[u8]) -> impl Iterator<Item = &'a Artifact> {
        self.artifacts.iter().filter(move |artifact| {
            let anywhere = artifact.variable_ranges();
            artifact.deployed.as_deref().is_some_and(|deployed| {
                deployed.len() == code.len()
                    && !deployed.is_empty()
                    && deployed.iter().zip(code).enumerate().all(|(at, (a, b))| {
                        a == b
                            || anywhere
                                .iter()
                                .any(|&(start, length)| (start..start + length).contains(&at))
                    })
            })
        })
    }

    /// The artifacts `id` names.
    pub fn matching<'a>(&'a self, id: &str) -> impl Iterator<Item = &'a Artifact> {
        self.artifacts
            .iter()
            .filter(move |artifact| match id.split_once(':') {
                Some((file, name)) => {
                    artifact.name == name
                        && (artifact.source == file || file_name(&artifact.source) == file)
                }
                None if Path::new(id).extension().is_some_and(|ext| ext == "sol") => {
                    artifact.source == id || file_name(&artifact.source) == id
                }
                None => artifact.name == id,
            })
    }

    /// The one artifact `id` names, if exactly one matches.
    pub fn find(&self, id: &str) -> Option<&Artifact> {
        let mut found = self.matching(id);
        let first = found.next()?;
        found.next().is_none().then_some(first)
    }

    /// The creation code `deployCode(id)` deploys: as forge does, a path to a `.json` file
    /// is read from disk, and anything else names an artifact. `None` if there is none, or
    /// its code is empty or has unlinked libraries.
    pub fn creation_code(&self, id: &str) -> Option<Vec<u8>> {
        let code = if Path::new(id).extension().is_some_and(|ext| ext == "json") {
            let mut files = self
                .files
                .lock()
                .unwrap_or_else(std::sync::PoisonError::into_inner);
            files
                .entry(id.to_owned())
                .or_insert_with(|| read_creation_code(&self.root.join(id)))
                .clone()
        } else {
            self.find(id)?.bytecode.clone()
        };
        code.filter(|code| !code.is_empty())
    }

    /// A template for each artifact whose deployed code differs between deployments, so
    /// coverage takes each deployment of it as one program.
    pub fn templates(&self) -> Vec<Template> {
        self.artifacts
            .iter()
            .filter_map(|artifact| {
                Template::new(artifact.deployed.as_deref()?, artifact.variable_ranges())
            })
            .collect()
    }

    /// A copy with `extra` added: artifacts made outside the build, such as one whose ABI was
    /// recovered from a contract's bytecode, which have no libraries to link.
    #[must_use]
    pub fn with_artifacts(&self, extra: impl IntoIterator<Item = Artifact>) -> Self {
        let mut index = self.clone();
        index.artifacts.extend(extra);
        index
    }
}

/// The creation code of the artifact file at `path`, wherever forge finds it
/// (`alloy_json_abi::ContractObject`): forge's own `bytecode`, solc's `evm.bytecode`, or a
/// plain hex string, as Truffle and solc's combined JSON write it.
fn read_creation_code(path: &Path) -> Option<Vec<u8>> {
    #[derive(Deserialize)]
    #[serde(untagged)]
    enum Bytecode {
        Object { object: String },
        Hex(String),
    }
    #[derive(Deserialize)]
    struct Evm {
        bytecode: Option<Bytecode>,
    }
    #[derive(Deserialize)]
    struct File {
        #[serde(alias = "bin")]
        bytecode: Option<Bytecode>,
        evm: Option<Evm>,
    }
    let json = std::fs::read(path).ok()?;
    let file: File = from_artifact(&json).ok()?;
    let (Bytecode::Object { object } | Bytecode::Hex(object)) =
        file.bytecode.or_else(|| file.evm?.bytecode)?;
    hex::decode(object).ok()
}

/// `T` from an artifact's JSON, read from [`without_ast`]'s text when there is one: a cut in
/// the wrong place leaves more braces open than closed, so that text doesn't parse and the whole
/// text is read instead.
fn from_artifact<T: DeserializeOwned>(json: &[u8]) -> serde_json::Result<T> {
    if let Some(cut) = without_ast(json)
        && let Ok(value) = from_text(&cut)
    {
        return Ok(value);
    }
    from_text(json)
}

/// `T` from JSON bytes, checked as UTF-8 in one pass first: serde_json reads a `&str` without
/// checking it again, which is faster than its check of each string in a byte slice.
fn from_text<T: DeserializeOwned>(json: &[u8]) -> serde_json::Result<T> {
    let text = std::str::from_utf8(json).map_err(serde::de::Error::custom)?;
    serde_json::from_str(text)
}

/// An artifact's JSON without its AST, or `None` if it isn't laid out as forge writes it. forge
/// writes `ast`, most of an artifact's bytes, second to last and `id` last, and serde skips a
/// value only by scanning all of it, so the text from `,"ast":` to the last `,"id":` is cut out.
/// solc writes the AST's keys sorted, so it opens with `absolutePath`: its rare letters keep the
/// search fast through an artifact built without an AST, where `,"ast":` alone, all punctuation
/// JSON is full of, made it scan slowly.
fn without_ast(json: &[u8]) -> Option<Vec<u8>> {
    let ast = memmem::find(json, br#","ast":{"absolutePath":"#)?;
    let id = memmem::rfind(json, br#","id":"#)?;
    let (head, tail) = (json.get(..ast)?, json.get(id..)?);
    is_id_tail(tail).then(|| [head, tail].concat())
}

/// Whether `tail` is `,"id":` and a number closing the top-level object.
fn is_id_tail(tail: &[u8]) -> bool {
    let Some(rest) = tail.strip_prefix(br#","id":"#) else {
        return false;
    };
    let digits = rest.iter().take_while(|byte| byte.is_ascii_digit()).count();
    rest.get(digits..).is_some_and(|end| {
        digits > 0 && end.first() == Some(&b'}') && end.iter().skip(1).all(u8::is_ascii_whitespace)
    })
}

fn file_name(source: &str) -> &str {
    source.rsplit('/').next().unwrap_or(source)
}

/// What one compilation named its source files: forge's `out/build-info/*.json`.
#[derive(Clone, Debug)]
pub struct BuildInfo {
    /// Each source file's path, relative to the project root, by its id.
    pub paths: BTreeMap<u32, String>,
    pub modified: std::time::SystemTime,
}

#[derive(Deserialize)]
struct RawBuildInfo {
    #[serde(default)]
    source_id_to_path: BTreeMap<String, String>,
}

/// The build infos under `out/build-info`, newest first. A build that compiled nothing new
/// leaves older ones there, so an artifact's is the newest that names its source file at
/// its id.
///
/// # Errors
///
/// When a file can't be read or parsed.
pub fn build_infos(out: &Path) -> Result<Vec<BuildInfo>, Error> {
    let dir = out.join("build-info");
    let io = |path: &Path| {
        let path = path.to_path_buf();
        move |source| Error::Io { path, source }
    };
    let mut infos = Vec::new();
    for entry in std::fs::read_dir(&dir).map_err(io(&dir))? {
        let path = entry.map_err(io(&dir))?.path();
        if path.extension().is_none_or(|ext| ext != "json") {
            continue;
        }
        let file = std::fs::File::open(&path).map_err(io(&path))?;
        let modified = file
            .metadata()
            .and_then(|metadata| metadata.modified())
            .map_err(io(&path))?;
        let raw: RawBuildInfo =
            serde_json::from_reader(std::io::BufReader::new(file)).map_err(|source| {
                Error::Json {
                    path: path.clone(),
                    source,
                }
            })?;
        let paths = raw
            .source_id_to_path
            .into_iter()
            .filter_map(|(id, path)| Some((id.parse().ok()?, path)))
            .collect();
        infos.push(BuildInfo { paths, modified });
    }
    infos.sort_by_key(|info| std::cmp::Reverse(info.modified));
    Ok(infos)
}

/// The artifacts, as paths under `out`, that forge's build cache under `root` lists, or
/// `None` without a cache (`cache = false`, or a build forge didn't make). The cache nests
/// each path by contract, compiler version and, from forge 1.0, profile, so every `path`
/// under a file's `artifacts` is taken, whatever the depth.
fn built(root: &Path) -> Result<Option<BTreeSet<PathBuf>>, Error> {
    fn paths(value: &serde_json::Value, built: &mut BTreeSet<PathBuf>) {
        match value {
            serde_json::Value::Object(entries) => {
                for (key, value) in entries {
                    if let ("path", serde_json::Value::String(path)) = (key.as_str(), value) {
                        built.insert(PathBuf::from(path));
                    } else {
                        paths(value, built);
                    }
                }
            }
            serde_json::Value::Null
            | serde_json::Value::Bool(_)
            | serde_json::Value::Number(_)
            | serde_json::Value::String(_)
            | serde_json::Value::Array(_) => {}
        }
    }
    let path = root.join("cache/solidity-files-cache.json");
    let json = match std::fs::read(&path) {
        Ok(json) => json,
        Err(error) if error.kind() == std::io::ErrorKind::NotFound => return Ok(None),
        Err(source) => return Err(Error::Io { path, source }),
    };
    let cache: serde_json::Value = serde_json::from_slice(&json).map_err(|source| Error::Json {
        path: path.clone(),
        source,
    })?;
    let mut built = BTreeSet::new();
    let files = cache.get("files").and_then(serde_json::Value::as_object);
    for file in files.into_iter().flat_map(serde_json::Map::values) {
        if let Some(artifacts) = file.get("artifacts") {
            paths(artifacts, &mut built);
        }
    }
    Ok(Some(built))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[derive(Debug, Deserialize, PartialEq)]
    struct Shape {
        abi: Vec<u32>,
        #[serde(default)]
        meta: Option<serde_json::Value>,
        #[serde(default)]
        id: Option<u32>,
    }

    fn whole(json: &str) -> Shape {
        serde_json::from_str(json).unwrap_or_else(|error| panic!("{json}: {error}"))
    }

    #[test]
    fn an_artifact_reads_the_same_with_its_ast_cut_out() {
        let json = r#"{"abi":[1,2],"meta":{"a":1},"ast":{"absolutePath":"a.sol","nodes":[{"k":0,"id":3},",\"id\":4}"]},"id":7}
"#;
        assert_eq!(
            from_artifact::<Shape>(json.as_bytes()).ok(),
            Some(whole(json))
        );
        assert_eq!(whole(json).id, Some(7));
    }

    #[test]
    fn the_cut_drops_the_ast_and_keeps_the_last_id() {
        let json = br#"{"abi":[1],"ast":{"absolutePath":"a.sol","nodes":[{"k":0,"id":3}]},"id":7}"#;
        assert_eq!(
            without_ast(json).as_deref(),
            Some(&br#"{"abi":[1],"id":7}"#[..])
        );
        assert_eq!(
            without_ast(br#"{"abi":[1],"ast":{"absolutePath":"a.sol","id":3}}"#),
            None
        );
        assert_eq!(without_ast(br#"{"abi":[1],"id":7}"#), None);
    }

    #[test]
    fn an_ast_key_inside_another_value_reads_the_whole_text() {
        let json = r#"{"abi":[1],"meta":{"x":0,"ast":{"absolutePath":"b"}},"ast":{"absolutePath":"a","id":2},"id":9}"#;
        assert_eq!(
            from_artifact::<Shape>(json.as_bytes()).ok(),
            Some(whole(json))
        );
    }

    #[test]
    fn an_artifact_without_an_ast_or_id_reads_whole() {
        for json in [
            r#"{"abi":[5],"id":1}"#,
            r#"{"abi":[5],"ast":{"id":1}}"#,
            r#"{"abi":[5]}"#,
        ] {
            assert_eq!(
                from_artifact::<Shape>(json.as_bytes()).ok(),
                Some(whole(json)),
                "{json}"
            );
        }
    }

    /// Solar folds `m[0xfaaa..] = 50` into one `PUSH32` of the slot, with no push of the key:
    /// the key comes to the slot search from the source's number literals.
    #[test]
    fn slot_literals_add_the_sources_numbers_to_the_codes_pushes() {
        let slot = alloy_primitives::U256::from(0x4fad_u64) << 240usize;
        let key = alloy_primitives::U256::from(0xfaaa_u64);
        let mut code = vec![0x7f];
        code.extend(slot.to_be_bytes::<32>());
        let artifact = Artifact {
            source: "test/K.t.sol".to_owned(),
            name: "K".to_owned(),
            abi: JsonAbi::new(),
            bytecode: Some(Vec::new()),
            deployed: Some(code),
            immutables: Vec::new(),
            natspec: Natspec::default(),
            source_id: None,
            source_map: None,
            functions: Vec::new(),
            literals: Vec::new(),
            numbers: vec![key],
            project: Arc::default(),
            unlinked: None,
            layout: Default::default(),
        };
        let index = Index::new(vec![artifact.clone()]);
        assert_eq!(index.slot_literals(&artifact), vec![key, slot]);
        let mut attached = Artifact {
            numbers: Vec::new(),
            ..artifact
        };
        let source = sources::parse(
            "test/K.t.sol",
            "contract K { mapping(uint => uint) m; function f() public { m[0xfaaa] = 50; } }",
            0,
        )
        .unwrap();
        attach(&mut attached, &source);
        assert_eq!(
            attached.numbers,
            [50u64, 0xfaaa].map(alloy_primitives::U256::from).to_vec()
        );
    }

    #[test]
    fn an_id_tail_is_a_number_closing_the_object() {
        assert!(is_id_tail(br#","id":12}"#));
        assert!(is_id_tail(b",\"id\":12}\n"));
        assert!(!is_id_tail(br#","id":}"#));
        assert!(!is_id_tail(br#","id":12},"x":1}"#));
        assert!(!is_id_tail(br#","id":"a"}"#));
    }
}
