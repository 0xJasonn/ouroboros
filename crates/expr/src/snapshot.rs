//! A branch check written out on its own, to replay and time offline: the nodes a path's
//! constraints and a condition reach, with the witness the check starts from. The text is
//! one item per line (lines starting with `#` are comments), children before parents, each node
//! naming its children by line order among the nodes, so a file stands alone and reads back
//! into a fresh pool with the same structure. Nodes are read back without folding, exactly as
//! they were.
//!
//! ```text
//! var <sort> <name>
//! fun <range> <interpretation> <domain sorts>... ; <name>
//! node <sort> <kind> <fields>...
//! path <node>...
//! cond <node>
//! value <var> <value>
//! table <fun> <result> <args>...
//! ```

use std::collections::BTreeMap;
use std::fmt::Write as _;

use alloy_primitives::U256;

use crate::{
    ArrayValue, BinOp, ExprId, ExprPool, FunId, Interpretation, Model, Node, Positions, Sort,
    SortError, Value, VarId, Width, precompile,
};

/// A branch check read back: its own pool, the path, the condition and the witness.
#[derive(Debug)]
pub struct Snapshot {
    pub pool: ExprPool,
    pub path: Vec<ExprId>,
    pub cond: ExprId,
    pub witness: Model,
}

impl Snapshot {
    /// Every node of the snapshot rebuilt in order through the folding constructors, into
    /// a fresh pool with the same variables and functions: the interning and folding a run
    /// does to make these expressions, without the run.
    pub fn replay(&self) -> Result<ExprPool, SortError> {
        let source = &self.pool;
        let mut pool = ExprPool::new();
        let mut image: Vec<ExprId> = Vec::with_capacity(source.len());
        let mut funs: BTreeMap<FunId, FunId> = BTreeMap::new();
        for index in 0..source.len() {
            let id = ExprId::at(index);
            let mapped = |child: ExprId| image.get(child.index()).copied().unwrap_or(child);
            let rebuilt = match *source.node(id) {
                Node::Bool(b) => pool.bool_const(b),
                Node::Const { value, width } => pool.bv_const(source.constant(value), width)?,
                Node::Var(var) => pool.var(source.var_name(var), source.var_sort(var))?,
                Node::Not(a) => pool.not(mapped(a))?,
                Node::And(a, b) => pool.and(mapped(a), mapped(b))?,
                Node::Or(a, b) => pool.or(mapped(a), mapped(b))?,
                Node::Ite(c, a, b) => pool.ite(mapped(c), mapped(a), mapped(b))?,
                Node::Eq(a, b) => pool.eq(mapped(a), mapped(b))?,
                Node::Ult(a, b) => pool.ult(mapped(a), mapped(b))?,
                Node::Slt(a, b) => pool.slt(mapped(a), mapped(b))?,
                Node::BvNot(a) => pool.bv_not(mapped(a))?,
                Node::Clz(a) => pool.clz(mapped(a))?,
                Node::Bin(op, a, b) => pool.bin(op, mapped(a), mapped(b))?,
                Node::AddMod(a, b, n) => pool.addmod(mapped(a), mapped(b), mapped(n))?,
                Node::MulMod(a, b, n) => pool.mulmod(mapped(a), mapped(b), mapped(n))?,
                Node::MulHigh(a, b) => pool.mul_high(mapped(a), mapped(b))?,
                Node::MulDiv(a, b, d) => pool.mul_div(mapped(a), mapped(b), mapped(d))?,
                Node::Concat(hi, lo) => pool.concat(mapped(hi), mapped(lo))?,
                Node::Extract { hi, lo, arg } => pool.extract(hi, lo, mapped(arg))?,
                Node::ZeroExtend { by, arg } => pool.zero_extend(by, mapped(arg))?,
                Node::ConstArray { index, value } => pool.const_array(index, mapped(value))?,
                Node::Select { array, index } => pool.select(mapped(array), mapped(index))?,
                Node::Store {
                    array,
                    index,
                    value,
                } => pool.store(mapped(array), mapped(index), mapped(value))?,
                Node::Apply { fun, args } => {
                    let fun = if let Some(&fun) = funs.get(&fun) {
                        fun
                    } else {
                        let decl = source.fun(fun);
                        let declared = pool.declare(
                            &decl.name,
                            decl.domain.clone(),
                            decl.range,
                            decl.interpretation,
                        )?;
                        funs.insert(fun, declared);
                        declared
                    };
                    let args: Vec<ExprId> =
                        source.args(args).iter().map(|&arg| mapped(arg)).collect();
                    pool.apply_folded(fun, &args)?
                }
            };
            image.push(rebuilt);
        }
        Ok(pool)
    }
}

/// The check of `cond` on `path` from `witness`, as text [`read`] takes back. Only the
/// variables and functions the nodes use go in, and the witness's values for them.
pub fn write(pool: &ExprPool, path: &[ExprId], cond: ExprId, witness: &Model) -> String {
    let mut roots = path.to_vec();
    roots.push(cond);
    let nodes = pool.reachable_all(&roots);
    let positions = Positions::new(pool, &nodes);
    let at = |id: ExprId| positions.get(id).unwrap_or(usize::MAX);
    let mut vars: BTreeMap<VarId, usize> = BTreeMap::new();
    let mut funs: BTreeMap<FunId, usize> = BTreeMap::new();
    for &id in &nodes {
        match *pool.node(id) {
            Node::Var(var) => {
                let next = vars.len();
                vars.entry(var).or_insert(next);
            }
            Node::Apply { fun, args: _ } => {
                let next = funs.len();
                funs.entry(fun).or_insert(next);
            }
            Node::Bool(_)
            | Node::Const { value: _, width: _ }
            | Node::Not(_)
            | Node::And(_, _)
            | Node::Or(_, _)
            | Node::Ite(_, _, _)
            | Node::Eq(_, _)
            | Node::Ult(_, _)
            | Node::Slt(_, _)
            | Node::BvNot(_)
            | Node::Clz(_)
            | Node::Bin(_, _, _)
            | Node::AddMod(_, _, _)
            | Node::MulMod(_, _, _)
            | Node::MulHigh(_, _)
            | Node::MulDiv(_, _, _)
            | Node::Concat(_, _)
            | Node::Extract {
                hi: _,
                lo: _,
                arg: _,
            }
            | Node::ZeroExtend { by: _, arg: _ }
            | Node::ConstArray { index: _, value: _ }
            | Node::Select { array: _, index: _ }
            | Node::Store {
                array: _,
                index: _,
                value: _,
            } => {}
        }
    }
    let mut out = String::new();
    let mut by_var: Vec<(usize, VarId)> = vars.iter().map(|(&var, &at)| (at, var)).collect();
    by_var.sort_unstable();
    for &(_, var) in &by_var {
        let _ = writeln!(
            out,
            "var {} {}",
            sort(pool.var_sort(var)),
            pool.var_name(var)
        );
    }
    let mut by_fun: Vec<(usize, FunId)> = funs.iter().map(|(&fun, &at)| (at, fun)).collect();
    by_fun.sort_unstable();
    for &(_, fun) in &by_fun {
        let decl = pool.fun(fun);
        let _ = write!(
            out,
            "fun {} {}",
            sort(decl.range),
            interpretation(decl.interpretation)
        );
        for &arg in &decl.domain {
            let _ = write!(out, " {}", sort(arg));
        }
        let _ = writeln!(out, " ; {}", decl.name);
    }
    for &id in &nodes {
        let _ = write!(out, "node {} ", sort(pool.sort(id)));
        let var_at = |var: VarId| vars.get(&var).copied().unwrap_or(usize::MAX);
        let fun_at = |fun: FunId| funs.get(&fun).copied().unwrap_or(usize::MAX);
        let _ = match *pool.node(id) {
            Node::Bool(b) => write!(out, "bool {}", u8::from(b)),
            Node::Const { value, width } => {
                write!(out, "const {} {:x}", width.bits(), pool.constant(value))
            }
            Node::Var(var) => write!(out, "var {}", var_at(var)),
            Node::Not(a) => write!(out, "not {}", at(a)),
            Node::And(a, b) => write!(out, "and {} {}", at(a), at(b)),
            Node::Or(a, b) => write!(out, "or {} {}", at(a), at(b)),
            Node::Ite(c, a, b) => write!(out, "ite {} {} {}", at(c), at(a), at(b)),
            Node::Eq(a, b) => write!(out, "eq {} {}", at(a), at(b)),
            Node::Ult(a, b) => write!(out, "ult {} {}", at(a), at(b)),
            Node::Slt(a, b) => write!(out, "slt {} {}", at(a), at(b)),
            Node::BvNot(a) => write!(out, "bvnot {}", at(a)),
            Node::Clz(a) => write!(out, "clz {}", at(a)),
            Node::Bin(op, a, b) => write!(out, "bin {} {} {}", op_name(op), at(a), at(b)),
            Node::AddMod(a, b, n) => write!(out, "addmod {} {} {}", at(a), at(b), at(n)),
            Node::MulMod(a, b, n) => write!(out, "mulmod {} {} {}", at(a), at(b), at(n)),
            Node::MulHigh(a, b) => write!(out, "mulhigh {} {}", at(a), at(b)),
            Node::MulDiv(a, b, d) => write!(out, "muldiv {} {} {}", at(a), at(b), at(d)),
            Node::Concat(hi, lo) => write!(out, "concat {} {}", at(hi), at(lo)),
            Node::Extract { hi, lo, arg } => write!(out, "extract {hi} {lo} {}", at(arg)),
            Node::ZeroExtend { by, arg } => write!(out, "zext {by} {}", at(arg)),
            Node::ConstArray { index, value } => {
                write!(out, "constarray {} {}", index.bits(), at(value))
            }
            Node::Select { array, index } => write!(out, "select {} {}", at(array), at(index)),
            Node::Store {
                array,
                index,
                value,
            } => write!(out, "store {} {} {}", at(array), at(index), at(value)),
            Node::Apply { fun, args } => {
                let _ = write!(out, "apply {}", fun_at(fun));
                for &arg in pool.args(args) {
                    let _ = write!(out, " {}", at(arg));
                }
                Ok(())
            }
        };
        out.push('\n');
    }
    out.push_str("path");
    for &id in path {
        let _ = write!(out, " {}", at(id));
    }
    let _ = writeln!(out, "\ncond {}", at(cond));
    for &(local, var) in &by_var {
        if let Some(value) = witness.var(var) {
            let _ = writeln!(out, "value {local} {}", value_text(value));
        }
    }
    for &(local, fun) in &by_fun {
        for (args, result) in witness.funs.get(&fun).into_iter().flatten() {
            let _ = write!(out, "table {local} {}", value_text(result));
            for arg in args {
                let _ = write!(out, " {}", value_text(arg));
            }
            out.push('\n');
        }
    }
    out
}

/// The check [`write()`] wrote, in a fresh pool.
pub fn read(text: &str) -> Result<Snapshot, String> {
    let mut pool = ExprPool::new();
    let mut vars: Vec<VarId> = Vec::new();
    let mut funs: Vec<FunId> = Vec::new();
    let mut nodes: Vec<ExprId> = Vec::new();
    let mut path = None;
    let mut cond = None;
    let mut witness = Model::new();
    for (number, line) in text.lines().enumerate() {
        if line.starts_with('#') {
            continue;
        }
        let mut read_line = |pool: &mut ExprPool, witness: &mut Model| -> Result<_, String> {
            let (head, rest) = line.split_once(' ').unwrap_or((line, ""));
            let mut words = rest.split(' ').filter(|word| !word.is_empty());
            let node = |index: &str| -> Result<ExprId, String> {
                let index: usize = index.parse().map_err(|_| format!("bad node {index}"))?;
                nodes
                    .get(index)
                    .copied()
                    .ok_or_else(|| format!("node {index} before it is defined"))
            };
            match head {
                "var" => {
                    let sort = parse_sort(words.next().unwrap_or(""))?;
                    let name = words.next().ok_or("var without a name")?;
                    let id = pool.var(name, sort).map_err(|err| err.to_string())?;
                    let &Node::Var(var) = pool.node(id) else {
                        return Err(format!("{name} isn't a variable"));
                    };
                    vars.push(var);
                }
                "fun" => {
                    let (sorts, name) = rest.split_once(" ; ").ok_or("fun without a name")?;
                    let mut words = sorts.split(' ');
                    let range = parse_sort(words.next().unwrap_or(""))?;
                    let interpretation = parse_interpretation(words.next().unwrap_or(""))?;
                    let domain = words.map(parse_sort).collect::<Result<Vec<_>, _>>()?;
                    let fun = pool
                        .declare(name, domain, range, interpretation)
                        .map_err(|err| err.to_string())?;
                    funs.push(fun);
                }
                "node" => {
                    let sort = parse_sort(words.next().unwrap_or(""))?;
                    let kind = words.next().ok_or("node without a kind")?;
                    let fields: Vec<&str> = words.collect();
                    let field = |i: usize| fields.get(i).copied().ok_or("missing field");
                    let child = |i: usize| field(i).map_err(str::to_owned).and_then(node);
                    let small = |i: usize| -> Result<u16, String> {
                        field(i)?.parse().map_err(|_| "bad number".to_owned())
                    };
                    let width = |i: usize| -> Result<Width, String> {
                        Width::new(small(i)?).ok_or_else(|| "bad width".to_owned())
                    };
                    let built = match kind {
                        "bool" => Node::Bool(field(0)? == "1"),
                        "const" => {
                            let width = width(0)?;
                            let value =
                                U256::from_str_radix(field(1)?, 16).map_err(|_| "bad constant")?;
                            return Ok(Some(
                                pool.bv_const(value, width).map_err(|e| e.to_string())?,
                            ));
                        }
                        "var" => {
                            let index: usize = field(0)?.parse().map_err(|_| "bad var")?;
                            Node::Var(*vars.get(index).ok_or("undeclared var")?)
                        }
                        "not" => Node::Not(child(0)?),
                        "and" => Node::And(child(0)?, child(1)?),
                        "or" => Node::Or(child(0)?, child(1)?),
                        "ite" => Node::Ite(child(0)?, child(1)?, child(2)?),
                        "eq" => Node::Eq(child(0)?, child(1)?),
                        "ult" => Node::Ult(child(0)?, child(1)?),
                        "slt" => Node::Slt(child(0)?, child(1)?),
                        "bvnot" => Node::BvNot(child(0)?),
                        "clz" => Node::Clz(child(0)?),
                        "bin" => Node::Bin(parse_op(field(0)?)?, child(1)?, child(2)?),
                        "addmod" => Node::AddMod(child(0)?, child(1)?, child(2)?),
                        "mulmod" => Node::MulMod(child(0)?, child(1)?, child(2)?),
                        "mulhigh" => Node::MulHigh(child(0)?, child(1)?),
                        "muldiv" => Node::MulDiv(child(0)?, child(1)?, child(2)?),
                        "concat" => Node::Concat(child(0)?, child(1)?),
                        "extract" => Node::Extract {
                            hi: small(0)?,
                            lo: small(1)?,
                            arg: child(2)?,
                        },
                        "zext" => Node::ZeroExtend {
                            by: small(0)?,
                            arg: child(1)?,
                        },
                        "constarray" => Node::ConstArray {
                            index: width(0)?,
                            value: child(1)?,
                        },
                        "select" => Node::Select {
                            array: child(0)?,
                            index: child(1)?,
                        },
                        "store" => Node::Store {
                            array: child(0)?,
                            index: child(1)?,
                            value: child(2)?,
                        },
                        "apply" => {
                            let index: usize = field(0)?.parse().map_err(|_| "bad fun")?;
                            let fun = *funs.get(index).ok_or("undeclared fun")?;
                            let args = (1..fields.len())
                                .map(child)
                                .collect::<Result<Vec<_>, _>>()?;
                            Node::Apply {
                                fun,
                                args: pool.arg_run(&args),
                            }
                        }
                        other => return Err(format!("unknown node kind {other}")),
                    };
                    return Ok(Some(pool.intern(built, sort)));
                }
                "path" => path = Some(words.map(node).collect::<Result<Vec<_>, _>>()?),
                "cond" => cond = Some(node(words.next().unwrap_or(""))?),
                "value" => {
                    let index: usize = words.next().unwrap_or("").parse().map_err(|_| "bad var")?;
                    let var = *vars.get(index).ok_or("undeclared var")?;
                    let value = parse_value(words.next().unwrap_or(""))?;
                    witness
                        .assign(pool, var, value)
                        .map_err(|err| err.to_string())?;
                }
                "table" => {
                    let index: usize = words.next().unwrap_or("").parse().map_err(|_| "bad fun")?;
                    let fun = *funs.get(index).ok_or("undeclared fun")?;
                    let result = parse_value(words.next().unwrap_or(""))?;
                    let args = words.map(parse_value).collect::<Result<Vec<_>, _>>()?;
                    witness
                        .define(pool, fun, args, result)
                        .map_err(|err| err.to_string())?;
                }
                other => return Err(format!("unknown line {other}")),
            }
            Ok(None)
        };
        if let Some(id) = read_line(&mut pool, &mut witness)
            .map_err(|err| format!("line {}: {err}", number + 1))?
        {
            nodes.push(id);
        }
    }
    Ok(Snapshot {
        pool,
        path: path.ok_or("no path line")?,
        cond: cond.ok_or("no cond line")?,
        witness,
    })
}

fn sort(sort: Sort) -> String {
    match sort {
        Sort::Bool => "b".to_owned(),
        Sort::BitVec(width) => format!("bv{}", width.bits()),
        Sort::Array { index, value } => format!("a{}:{}", index.bits(), value.bits()),
    }
}

fn parse_sort(text: &str) -> Result<Sort, String> {
    let width = |bits: &str| {
        bits.parse()
            .ok()
            .and_then(Width::new)
            .ok_or_else(|| format!("bad sort {text}"))
    };
    if text == "b" {
        Ok(Sort::Bool)
    } else if let Some(bits) = text.strip_prefix("bv") {
        Ok(Sort::BitVec(width(bits)?))
    } else if let Some((index, value)) = text.strip_prefix('a').and_then(|t| t.split_once(':')) {
        Ok(Sort::Array {
            index: width(index)?,
            value: width(value)?,
        })
    } else {
        Err(format!("bad sort {text}"))
    }
}

fn interpretation(interpretation: Option<Interpretation>) -> String {
    match interpretation {
        None => "-".to_owned(),
        Some(Interpretation::Keccak) => "keccak".to_owned(),
        Some(Interpretation::VmAddr) => "vmaddr".to_owned(),
        Some(Interpretation::SignV) => "signv".to_owned(),
        Some(Interpretation::SignR) => "signr".to_owned(),
        Some(Interpretation::SignS) => "signs".to_owned(),
        Some(Interpretation::EcRecover) => "ecrecover".to_owned(),
        Some(Interpretation::Precompile { address, part }) => match part {
            precompile::Part::Success => format!("precompile:{address}:success"),
            precompile::Part::Word(word) => format!("precompile:{address}:{word}"),
        },
    }
}

fn parse_interpretation(text: &str) -> Result<Option<Interpretation>, String> {
    Ok(Some(match text {
        "-" => return Ok(None),
        "keccak" => Interpretation::Keccak,
        "vmaddr" => Interpretation::VmAddr,
        "signv" => Interpretation::SignV,
        "signr" => Interpretation::SignR,
        "signs" => Interpretation::SignS,
        "ecrecover" => Interpretation::EcRecover,
        other => {
            let bad = || format!("bad interpretation {other}");
            let mut parts = other
                .strip_prefix("precompile:")
                .ok_or_else(bad)?
                .split(':');
            let address = parts.next().and_then(|a| a.parse().ok()).ok_or_else(bad)?;
            let part = match parts.next().ok_or_else(bad)? {
                "success" => precompile::Part::Success,
                word => precompile::Part::Word(word.parse().map_err(|_| bad())?),
            };
            Interpretation::Precompile { address, part }
        }
    }))
}

const OPS: [(BinOp, &str); 16] = [
    (BinOp::Add, "add"),
    (BinOp::Sub, "sub"),
    (BinOp::Mul, "mul"),
    (BinOp::And, "and"),
    (BinOp::Or, "or"),
    (BinOp::Xor, "xor"),
    (BinOp::Div, "div"),
    (BinOp::SDiv, "sdiv"),
    (BinOp::Mod, "mod"),
    (BinOp::SMod, "smod"),
    (BinOp::Exp, "exp"),
    (BinOp::Shl, "shl"),
    (BinOp::Shr, "shr"),
    (BinOp::Sar, "sar"),
    (BinOp::Byte, "byte"),
    (BinOp::SignExtend, "signextend"),
];

fn op_name(op: BinOp) -> &'static str {
    OPS.iter()
        .find(|&&(known, _)| known == op)
        .map_or("?", |&(_, name)| name)
}

fn parse_op(text: &str) -> Result<BinOp, String> {
    OPS.iter()
        .find(|&&(_, name)| name == text)
        .map(|&(op, _)| op)
        .ok_or_else(|| format!("bad operator {text}"))
}

/// One word: `T`, `F`, `<width>:<hex>`, or `[<index>:<value>:<default>;<key>=<value>,...]`.
fn value_text(value: &Value) -> String {
    match value {
        Value::Bool(b) => if *b { "T" } else { "F" }.to_owned(),
        Value::Bv { value, width } => format!("{}:{value:x}", width.bits()),
        Value::Array(array) => {
            let entries: Vec<String> = array
                .entries
                .iter()
                .map(|(key, value)| format!("{key:x}={value:x}"))
                .collect();
            format!(
                "[{}:{}:{:x};{}]",
                array.index.bits(),
                array.value.bits(),
                array.default,
                entries.join(",")
            )
        }
    }
}

fn parse_value(text: &str) -> Result<Value, String> {
    let bad = || format!("bad value {text}");
    let hex = |digits: &str| U256::from_str_radix(digits, 16).map_err(|_| bad());
    let width = |bits: &str| bits.parse().ok().and_then(Width::new).ok_or_else(bad);
    match text {
        "T" => Ok(Value::Bool(true)),
        "F" => Ok(Value::Bool(false)),
        _ => {
            if let Some(inner) = text.strip_prefix('[').and_then(|t| t.strip_suffix(']')) {
                let (head, entries) = inner.split_once(';').ok_or_else(bad)?;
                let mut head = head.split(':');
                let (Some(index), Some(value), Some(default)) =
                    (head.next(), head.next(), head.next())
                else {
                    return Err(bad());
                };
                let mut array = ArrayValue::constant(width(index)?, width(value)?, hex(default)?);
                for entry in entries.split(',').filter(|entry| !entry.is_empty()) {
                    let (key, value) = entry.split_once('=').ok_or_else(bad)?;
                    array.set(hex(key)?, hex(value)?);
                }
                Ok(Value::Array(array))
            } else {
                let (bits, digits) = text.split_once(':').ok_or_else(bad)?;
                Ok(Value::Bv {
                    value: hex(digits)?,
                    width: width(bits)?,
                })
            }
        }
    }
}

/// `id`'s operators down to `depth` levels, with variables as `x`, constants as `k`, and
/// what lies deeper as `_`: `ult(mul(x,k),k)`. Terms that differ only in their leaves
/// share a shape, so shapes group the facts a check missed by the rule they need.
pub fn shape(pool: &ExprPool, id: ExprId, depth: usize) -> String {
    enum Item {
        Node(ExprId, usize),
        Text(&'static str),
    }
    let mut out = String::new();
    let mut work = vec![Item::Node(id, depth)];
    while let Some(item) = work.pop() {
        let (id, left) = match item {
            Item::Text(text) => {
                out.push_str(text);
                continue;
            }
            Item::Node(id, left) => (id, left),
        };
        let word = match *pool.node(id) {
            Node::Bool(b) => {
                if b {
                    "true"
                } else {
                    "false"
                }
            }
            Node::Const { value: _, width: _ } => "k",
            Node::Var(_) => "x",
            Node::Not(_) => "not",
            Node::And(_, _) => "and",
            Node::Or(_, _) => "or",
            Node::Ite(_, _, _) => "ite",
            Node::Eq(_, _) => "eq",
            Node::Ult(_, _) => "ult",
            Node::Slt(_, _) => "slt",
            Node::BvNot(_) => "bvnot",
            Node::Clz(_) => "clz",
            Node::Bin(op, _, _) => op_name(op),
            Node::AddMod(_, _, _) => "addmod",
            Node::MulMod(_, _, _) => "mulmod",
            Node::MulHigh(_, _) => "mulhigh",
            Node::MulDiv(_, _, _) => "muldiv",
            Node::Concat(_, _) => "concat",
            Node::Extract {
                hi: _,
                lo: _,
                arg: _,
            } => "extract",
            Node::ZeroExtend { by: _, arg: _ } => "zext",
            Node::ConstArray { index: _, value: _ } => "constarray",
            Node::Select { array: _, index: _ } => "select",
            Node::Store {
                array: _,
                index: _,
                value: _,
            } => "store",
            Node::Apply { fun: _, args: _ } => "f",
        };
        out.push_str(word);
        let mut children = Vec::new();
        pool.for_each_child(id, |child| children.push(child));
        if children.is_empty() {
            continue;
        }
        let Some(next) = left.checked_sub(1) else {
            out.push_str("(_)");
            continue;
        };
        out.push('(');
        work.push(Item::Text(")"));
        for (position, &child) in children.iter().enumerate().rev() {
            work.push(Item::Node(child, next));
            if position > 0 {
                work.push(Item::Text(","));
            }
        }
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Leaves become `x` and `k`, and below the depth only `_` is left.
    #[test]
    fn a_shape_names_operators_down_to_its_depth() {
        let mut pool = ExprPool::new();
        let x = pool.var("x", Sort::BitVec(Width::WORD)).unwrap();
        let y = pool.var("y", Sort::BitVec(Width::WORD)).unwrap();
        let k = pool.word(U256::from(3));
        let product = pool.bin(BinOp::Mul, x, y).unwrap();
        let below = pool.ult(product, k).unwrap();
        assert_eq!(shape(&pool, below, 2), "ult(mul(x,x),k)");
        assert_eq!(shape(&pool, below, 1), "ult(mul(_),k)");
        assert_eq!(shape(&pool, below, 0), "ult(_)");
        assert_eq!(shape(&pool, x, 0), "x");
    }

    #[test]
    fn a_check_reads_back_as_written() {
        let mut pool = ExprPool::new();
        let x = pool.var("x", Sort::BitVec(Width::WORD)).unwrap();
        let m = pool
            .var(
                "m",
                Sort::Array {
                    index: Width::WORD,
                    value: Width::WORD,
                },
            )
            .unwrap();
        let ten = pool.word(U256::from(10));
        let below = pool.ult(x, ten).unwrap();
        let read_m = pool.select(m, x).unwrap();
        let byte = pool.bv_const(U256::from(7), Width::BYTE).unwrap();
        let hash = pool.keccak(&[byte, byte]).unwrap();
        let low = pool.extract(7, 0, x).unwrap();
        let hashed = pool.keccak(&[byte, low]).unwrap();
        let sum = pool.bin(BinOp::Add, read_m, hashed).unwrap();
        let cond = pool.eq(sum, hash).unwrap();
        let (&Node::Var(var), &Node::Var(array)) = (pool.node(x), pool.node(m)) else {
            panic!("var builds a variable");
        };
        let mut witness = Model::new();
        witness
            .assign(&pool, var, Value::word(U256::from(3)))
            .unwrap();
        let mut stored = ArrayValue::constant(Width::WORD, Width::WORD, U256::from(1));
        stored.set(U256::from(3), U256::from(9));
        witness.assign(&pool, array, Value::Array(stored)).unwrap();

        let text = write(&pool, &[below], cond, &witness);
        let back = read(&text).unwrap();
        assert_eq!(
            write(&back.pool, &back.path, back.cond, &back.witness),
            text
        );
        assert_eq!(back.pool.len(), pool.reachable_all(&[below, cond]).len());
        assert_eq!(
            crate::eval(&back.pool, &back.witness, back.cond),
            crate::eval(&pool, &witness, cond)
        );
        // Every node here is already folded, so replaying it builds the same pool.
        let replayed = back.replay().unwrap();
        assert_eq!(replayed.len(), back.pool.len());
    }

    #[test]
    fn malformed_lines_are_errors() {
        for text in [
            "node bv256 not 0\npath\ncond 0",
            "node bv999 const 999 1\npath\ncond 0",
            "frob\n",
            "node b bool 1\npath 0",
            "node b bool 1\ncond 0",
            "fun b nonsense ; f\n",
            "value 0 T\n",
        ] {
            assert!(read(text).is_err(), "{text:?} should not read");
        }
    }
}
