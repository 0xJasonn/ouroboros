//! The constants a deployed contract's code can use, the fuzzer's magic values: the value of
//! each expression Solar's constant evaluator folds in the code reachable from the
//! contract's entry points. Slither's `echidna` printer gives Echidna the same set but for
//! folding (each entry point's `constants_used`), so a value only a test or an unused
//! library mentions, such as forge-std's, never reaches the dictionary, and a folded one
//! such as `type(uint40).max` or `keccak256("...")` does. The string and hex literals it
//! reaches are kept too, for `bytes` and `string` arguments: a hash's preimage, such as the
//! `"hello"` of `keccak256(v) != keccak256("hello")`, which solc folds out of the bytecode.
//!
//! The walk starts at each public or external function, constructor, `fallback` and
//! `receive` of the contract and its bases, as virtual dispatch resolves them, and at the
//! initializers of their state variables. From a function it follows its modifiers, the
//! functions it calls (`super` and virtual calls as the contract resolves them) and the
//! functions it names, and into the initializer of each constant it reads. Inline assembly
//! isn't walked.
//!
//! Where Solar parses the sources but its semantic analysis fails, as on code for a solc
//! release it doesn't check the same way, the constants are instead every literal in the
//! contracts' sources, and negated number literals, as Foundry's fuzz dictionary collects
//! them from the syntax trees whatever lowering reports (`LiteralsCollector`).

use std::collections::BTreeSet;
use std::ops::ControlFlow;
use std::path::{Path, PathBuf};

use alloy_primitives::U256;

use solar_sema::eval::ConstValue;
use solar_sema::hir::{self, Visit};
use solar_sema::interface::config::CompileOpts;
use solar_sema::interface::source_map::FileName;
use solar_sema::interface::{ColorChoice, Session};
use solar_sema::ty::Gcx;
use solar_sema::{Compiler, CompilerRef, ast};

use crate::artifacts::Project;

/// What code can reach: its constants as words, and its string and hex literals.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Constants {
    /// Sorted, each once.
    pub words: Vec<U256>,
    /// Sorted, each once.
    pub strings: Vec<Vec<u8>>,
    /// Solar's diagnostics when its semantic analysis failed, so these are the sources'
    /// literals instead.
    pub literals_only: Option<String>,
}

/// The constants reachable from the entry points of `contracts`, each a source path as
/// `project` names it and a contract name, or their sources' literals if Solar parses them but
/// can't analyse them. `Err` with Solar's diagnostics if it can't parse their sources, or if it
/// finds no contract by a name.
pub fn constants(project: &Project, contracts: &[(&str, &str)]) -> Result<Constants, String> {
    // An empty base path makes file names source unit names, as in solc's Standard JSON: an
    // import resolves to the build's text of that source, never to a file on disk.
    let mut opts = CompileOpts {
        base_path: Some(PathBuf::new()),
        ..CompileOpts::default()
    };
    for remapping in &project.remappings {
        let parsed = remapping
            .parse()
            .map_err(|error| format!("remapping `{remapping}`: {error}"))?;
        opts.import_remappings.push(parsed);
    }
    let inputs: BTreeSet<&str> = contracts.iter().map(|&(source, _)| source).collect();
    if let Some(missing) = inputs
        .iter()
        .find(|&&source| !project.sources.contains_key(source))
    {
        return Err(format!("the build read no source {missing}"));
    }
    let sess = Session::builder()
        .with_buffer_emitter(ColorChoice::Never)
        .opts(opts)
        .build();
    let mut compiler = Compiler::new(sess);
    let compiled = compiler.enter_mut(|compiler| -> solar_sema::interface::Result<()> {
        let mut files = Vec::new();
        for (name, text) in &project.sources {
            let file = compiler
                .sess()
                .source_map()
                .new_source_file(PathBuf::from(name), text.to_string())
                .map_err(|error| compiler.sess().dcx.err(error.to_string()).emit())?;
            if inputs.contains(name.as_str()) {
                files.push(file);
            }
        }
        let mut parsing = compiler.parse();
        parsing.add_files(files);
        parsing.parse();
        let _ = compiler.lower_asts()?;
        let _ = compiler.analysis()?;
        Ok(())
    });
    let failed = match (compiled, compiler.sess().emitted_errors()) {
        (Ok(()), None | Some(Ok(()))) => None,
        (Ok(()) | Err(_), Some(Err(diagnostics))) => Some(diagnostics.to_string()),
        (Err(_), None | Some(Ok(()))) => {
            return Err(String::from("solar failed without a diagnostic"));
        }
    };
    if let Some(diagnostics) = failed {
        let Some(constants) = compiler.enter(|compiler| literals(compiler, &inputs)) else {
            return Err(diagnostics);
        };
        return Ok(Constants {
            literals_only: Some(diagnostics),
            ..constants
        });
    }
    compiler.enter(|compiler| {
        let gcx = compiler.gcx();
        let (mut words, mut strings) = (BTreeSet::new(), BTreeSet::new());
        for &(source, name) in contracts {
            let found = gcx.hir.contracts_enumerated().find(|(_, contract)| {
                contract.name.as_str() == name
                    && matches!(&gcx.hir.source(contract.source).file.name,
                        FileName::Real(file) if file.as_path() == Path::new(source))
            });
            let Some((id, _)) = found else {
                return Err(format!("solar found no contract `{name}` in {source}"));
            };
            let walk = Walk::new(gcx, id).run();
            words.extend(walk.words);
            strings.extend(walk.strings);
        }
        Ok(Constants {
            words: words.into_iter().collect(),
            strings: strings.into_iter().collect(),
            literals_only: None,
        })
    })
}

/// A walk of the code reachable from one contract's entry points.
struct Walk<'gcx> {
    gcx: Gcx<'gcx>,
    contract: hir::ContractId,
    queue: Vec<hir::FunctionId>,
    functions: BTreeSet<hir::FunctionId>,
    constants: BTreeSet<hir::VariableId>,
    words: BTreeSet<U256>,
    strings: BTreeSet<Vec<u8>>,
}

impl<'gcx> Walk<'gcx> {
    fn new(gcx: Gcx<'gcx>, contract: hir::ContractId) -> Self {
        Self {
            gcx,
            contract,
            queue: Vec::new(),
            functions: BTreeSet::new(),
            constants: BTreeSet::new(),
            words: BTreeSet::new(),
            strings: BTreeSet::new(),
        }
    }

    fn run(mut self) -> Self {
        let hir = &self.gcx.hir;
        for &base in hir.contract(self.contract).linearized_bases {
            let base = hir.contract(base);
            for id in base.all_functions() {
                let function = hir.function(id);
                let entry = matches!(
                    function.visibility,
                    hir::Visibility::Public | hir::Visibility::External
                ) || matches!(
                    function.kind,
                    hir::FunctionKind::Constructor
                        | hir::FunctionKind::Fallback
                        | hir::FunctionKind::Receive
                );
                if entry {
                    self.reach(self.gcx.resolve_virtual_function(self.contract, id));
                }
            }
            for id in base.variables() {
                let variable = hir.variable(id);
                if !variable.is_constant()
                    && let Some(init) = variable.initializer
                {
                    let _ = self.visit_expr(init);
                }
            }
        }
        while let Some(id) = self.queue.pop() {
            let function = hir.function(id);
            for modifier in function.modifiers {
                if let Some(target) = self.gcx.resolve_modifier_target(self.contract, modifier) {
                    self.reach(target);
                }
                let _ = self.visit_call_args(&modifier.args);
            }
            if let Some(body) = &function.body {
                for stmt in body.stmts {
                    let _ = self.visit_stmt(stmt);
                }
            }
        }
        self
    }

    fn reach(&mut self, id: hir::FunctionId) {
        if self.functions.insert(id) {
            self.queue.push(id);
        }
    }

    fn add(&mut self, value: &ConstValue) {
        if let ConstValue::Bytes(bytes, _) = value {
            self.strings.insert(bytes.as_byte_str().to_vec());
            return;
        }
        // A `bytesN` shorter than a word is left-aligned, so as an integer it is a multiple
        // of 2^(256 - 8N): a selector is never a useful amount.
        if let ConstValue::FixedBytes(bytes) = value
            && bytes.size() < 32
        {
            return;
        }
        if let Some(word) = value.as_word() {
            self.words.insert(word);
        }
    }

    fn fold(&mut self, expr: &'gcx hir::Expr<'gcx>) {
        if let Ok(value) = self.gcx.const_eval().eval_expr(expr) {
            self.add(value);
        }
    }
}

impl<'gcx> Visit<'gcx> for Walk<'gcx> {
    type BreakValue = ();

    fn hir(&self) -> &'gcx hir::Hir<'gcx> {
        &self.gcx.hir
    }

    fn visit_expr(&mut self, expr: &'gcx hir::Expr<'gcx>) -> ControlFlow<()> {
        match &expr.kind {
            hir::ExprKind::Ident(resolutions) => {
                for res in *resolutions {
                    match res {
                        &hir::Res::Item(hir::ItemId::Variable(id)) => {
                            let variable = self.gcx.hir.variable(id);
                            if variable.is_constant()
                                && self.constants.insert(id)
                                && let Some(init) = variable.initializer
                            {
                                let _ = self.visit_expr(init);
                            }
                        }
                        &hir::Res::Item(hir::ItemId::Function(id)) => {
                            self.reach(self.gcx.resolve_virtual_function(self.contract, id));
                        }
                        hir::Res::Item(_)
                        | hir::Res::Namespace(_)
                        | hir::Res::Builtin(_)
                        | hir::Res::Err(_) => {}
                    }
                }
            }
            hir::ExprKind::Call(callee, ..) => {
                if let Some(resolved) = self.gcx.resolved_call(expr)
                    && let hir::Res::Item(hir::ItemId::Function(id)) = resolved.res
                {
                    self.reach(self.gcx.resolve_call_target(self.contract, callee, id));
                }
                self.fold(expr);
            }
            hir::ExprKind::Lit(_)
            | hir::ExprKind::Binary(..)
            | hir::ExprKind::Unary(..)
            | hir::ExprKind::Member(..) => self.fold(expr),
            hir::ExprKind::Array(_)
            | hir::ExprKind::Assign(..)
            | hir::ExprKind::CallOptions(..)
            | hir::ExprKind::Delete(_)
            | hir::ExprKind::Index(..)
            | hir::ExprKind::Slice(..)
            | hir::ExprKind::New(_)
            | hir::ExprKind::Payable(_)
            | hir::ExprKind::Ternary(..)
            | hir::ExprKind::Tuple(_)
            | hir::ExprKind::TypeCall(_)
            | hir::ExprKind::Type(_)
            | hir::ExprKind::YulMember(..)
            | hir::ExprKind::Err(_) => {}
        }
        self.walk_expr(expr)
    }
}

/// Every literal in the sources named `inputs`, and each number literal negated, from the
/// syntax trees Solar parsed. `None` if one of them didn't parse.
fn literals(compiler: &CompilerRef<'_>, inputs: &BTreeSet<&str>) -> Option<Constants> {
    let mut found = Literals::default();
    for input in inputs {
        let source = compiler.sources().iter().find(|source| {
            matches!(&source.file.name, FileName::Real(file) if file.as_path() == Path::new(input))
        })?;
        let _ = ast::Visit::visit_source_unit(&mut found, source.ast.as_ref()?);
    }
    Some(Constants {
        words: found.words.into_iter().collect(),
        strings: found.strings.into_iter().collect(),
        literals_only: None,
    })
}

/// The literals of syntax trees: numbers and addresses as words, string and hex literals as
/// bytes.
#[derive(Default)]
struct Literals {
    words: BTreeSet<U256>,
    strings: BTreeSet<Vec<u8>>,
}

impl Literals {
    fn add(&mut self, lit: &ast::Lit<'_>, negated: bool) {
        match &lit.kind {
            ast::LitKind::Str(_, bytes, _) => {
                self.strings.insert(bytes.as_byte_str().to_vec());
            }
            &ast::LitKind::Number(number) => {
                self.words.insert(if negated {
                    U256::ZERO.wrapping_sub(number)
                } else {
                    number
                });
            }
            ast::LitKind::Address(address) => {
                self.words
                    .insert(U256::from_be_bytes(address.into_word().0));
            }
            ast::LitKind::BigNumber(_)
            | ast::LitKind::Rational(..)
            | ast::LitKind::Bool(_)
            | ast::LitKind::Err(_) => {}
        }
    }
}

impl<'ast> ast::Visit<'ast> for Literals {
    type BreakValue = ();

    fn visit_expr(&mut self, expr: &'ast ast::Expr<'ast>) -> ControlFlow<()> {
        if let ast::ExprKind::Lit(lit, _) = &expr.kind {
            self.add(lit, false);
        }
        if let ast::ExprKind::Unary(op, operand) = &expr.kind
            && matches!(op.kind, ast::UnOpKind::Neg)
            && let ast::ExprKind::Lit(lit, _) = &operand.kind
        {
            self.add(lit, true);
        }
        ast::Visit::walk_expr(self, expr)
    }
}
