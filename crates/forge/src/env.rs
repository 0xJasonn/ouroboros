//! Foundry's `vm.env*` cheats, as forge 1.8.5 runs them: variables come from the process
//! environment, then from `.env` in the project root and then in the working directory, each
//! only where not already set. Values are parsed as forge parses them, with
//! `DynSolType::coerce_str` and the same fallbacks, and a failure reverts with
//! `CheatcodeError(string)`.
//!
//! Exploration runs these through the runner's host and the replay through this same code, so
//! the replay doesn't check them independently: this is forge's behaviour, not a model of it.
//!
//! Environment variables and `.env` files hold secrets (private keys, RPC URLs), so no value
//! ever appears in an error or a warning: only names do.

use std::collections::BTreeMap;
use std::path::Path;
use std::sync::LazyLock;

use alloy_dyn_abi::{DynSolType, DynSolValue};
use alloy_primitives::{Address, B256, I256, U256, hex, keccak256};
use ouroboros_evm::{EnvOr, EnvType};

use crate::diagnose;

pub(crate) use ouroboros_evm::cheats::cheatcode_error;

/// Every variable a test can read, by name.
pub type Vars = BTreeMap<String, String>;

/// `vars`, the process environment, then the `.env` files of `root` and of `cwd`, each
/// variable taking its first value. The warnings name the files that didn't parse.
pub fn load(
    vars: impl IntoIterator<Item = (String, String)>,
    root: &Path,
    cwd: &Path,
) -> (Vars, Vec<String>) {
    let mut env: Vars = vars.into_iter().collect();
    let mut warnings = Vec::new();
    // `.` and the absolute path of the same directory are one file.
    let same = |a: &Path, b: &Path| match (a.canonicalize(), b.canonicalize()) {
        (Ok(a), Ok(b)) => a == b,
        (Ok(_) | Err(_), _) => a == b,
    };
    let mut paths = vec![root.join(".env")];
    if !same(cwd, root) {
        paths.push(cwd.join(".env"));
    }
    for path in paths.into_iter().filter(|path| path.is_file()) {
        let items = match dotenvy::from_path_iter(&path) {
            Ok(items) => items,
            Err(error) => {
                warnings.push(format!(
                    "failed to load {}: {}",
                    path.display(),
                    reason(&error)
                ));
                continue;
            }
        };
        for item in items {
            match item {
                Ok((name, value)) => {
                    env.entry(name).or_insert(value);
                }
                Err(error) => {
                    warnings.push(format!(
                        "failed to load {}: {}",
                        path.display(),
                        reason(&error)
                    ));
                    break;
                }
            }
        }
    }
    (env, warnings)
}

/// Why a `.env` file didn't load, without the line, which may hold a secret.
fn reason(error: &dotenvy::Error) -> String {
    // `EnvVar` can hold a value that isn't valid Unicode: never shown.
    if let dotenvy::Error::Io(error) = error {
        error.to_string()
    } else if matches!(error, dotenvy::Error::LineParse(..)) {
        String::from("invalid syntax; remaining variables were not loaded")
    } else {
        String::from("not readable")
    }
}

/// What an env cheat does, by the types it reads.
#[derive(Clone, Debug)]
enum Kind {
    Exists,
    Get(DynSolType),
    /// Split on a delimiter.
    GetArray(DynSolType),
    Or(DynSolType),
    OrArray(DynSolType),
}

impl Kind {
    fn params(&self) -> Vec<DynSolType> {
        match self {
            Self::Exists | Self::Get(_) => vec![DynSolType::String],
            Self::GetArray(_) => vec![DynSolType::String, DynSolType::String],
            Self::Or(ty) => vec![DynSolType::String, ty.clone()],
            Self::OrArray(ty) => vec![
                DynSolType::String,
                DynSolType::String,
                DynSolType::Array(Box::new(ty.clone())),
            ],
        }
    }
}

/// The env cheats by selector, with the name forge prefixes their errors with.
static CHEATS: LazyLock<BTreeMap<[u8; 4], (&'static str, Kind)>> = LazyLock::new(|| {
    let types = [
        ("envBool", "bool", DynSolType::Bool),
        ("envUint", "uint256", DynSolType::Uint(256)),
        ("envInt", "int256", DynSolType::Int(256)),
        ("envAddress", "address", DynSolType::Address),
        ("envBytes32", "bytes32", DynSolType::FixedBytes(32)),
        ("envString", "string", DynSolType::String),
        ("envBytes", "bytes", DynSolType::Bytes),
    ];
    let mut cheats = vec![(String::from("envExists(string)"), "envExists", Kind::Exists)];
    for (name, solidity, ty) in types {
        cheats.push((format!("{name}(string)"), name, Kind::Get(ty.clone())));
        cheats.push((
            format!("{name}(string,string)"),
            name,
            Kind::GetArray(ty.clone()),
        ));
        cheats.push((
            format!("envOr(string,{solidity})"),
            "envOr",
            Kind::Or(ty.clone()),
        ));
        cheats.push((
            format!("envOr(string,string,{solidity}[])"),
            "envOr",
            Kind::OrArray(ty),
        ));
    }
    cheats
        .into_iter()
        .map(|(signature, name, kind)| (selector(&signature), (name, kind)))
        .collect()
});

fn selector(signature: &str) -> [u8; 4] {
    let [a, b, c, d, ..] = keccak256(signature.as_bytes()).0;
    [a, b, c, d]
}

/// The env cheat `selector` names, run on `args` under `env`: the data it returns, or that it
/// reverts with. `None` if `selector` isn't an env cheat.
pub fn cheat(env: &Vars, selector: [u8; 4], args: &[u8]) -> Option<Result<Vec<u8>, Vec<u8>>> {
    let (name, kind) = CHEATS.get(&selector)?;
    // forge decodes the call before it picks the cheat, so a decoding error is alloy's own
    // message, without the cheat's name. It can show the arguments, never a variable.
    let decoded = match DynSolType::Tuple(kind.params()).abi_decode_params(args) {
        Ok(decoded) => decoded,
        Err(error) => return Some(Err(cheatcode_error(&error.to_string()))),
    };
    Some(
        run(env, kind, decoded)
            .map_err(|message| cheatcode_error(&format!("vm.{name}: {message}"))),
    )
}

/// Whether `selector` is an env cheat.
pub fn is_cheat(selector: [u8; 4]) -> bool {
    CHEATS.contains_key(&selector)
}

/// The cheats a host runs on concrete arguments: the engine's and the concrete interpreter's
/// (and so the replay's) alike, so they agree. They are the env cheats;
/// `projectRoot()`, which forge answers with the project's root as an absolute path;
/// `isContext(uint8)`, true for `TestGroup` and `Test`, as in `forge test`; and `toString`.
pub fn host_cheat(
    env: &Vars,
    root: &Path,
    selector: [u8; 4],
    args: &[u8],
) -> Option<Result<Vec<u8>, Vec<u8>>> {
    if selector == *PROJECT_ROOT {
        let root = std::path::absolute(root).unwrap_or_else(|_| root.to_path_buf());
        return Some(Ok(returned(DynSolValue::String(
            root.display().to_string(),
        ))));
    }
    if let Some(text) = to_string(selector, args) {
        return Some(text.map(|text| returned(DynSolValue::String(text))));
    }
    if selector == *IS_CONTEXT {
        // forge 1.9.0 reads the word's low byte only, so 256 is `TestGroup` too, and
        // never reverts on a value past the enum's last.
        let context = args.get(..32)?.last()?;
        return Some(Ok(returned(DynSolValue::Bool(*context <= 1))));
    }
    cheat(env, selector, args)
}

/// Whether [`host_cheat`] runs `selector`.
pub fn is_host_cheat(selector: [u8; 4]) -> bool {
    selector == *PROJECT_ROOT
        || selector == *IS_CONTEXT
        || TO_STRING
            .iter()
            .any(|(to_string, _)| *to_string == selector)
        || is_cheat(selector)
}

/// What `toString` takes.
#[derive(Clone, Copy)]
enum Shown {
    Uint,
    Int,
    Address,
    Bytes32,
    Bytes,
    Bool,
}

static TO_STRING: LazyLock<[([u8; 4], Shown); 6]> = LazyLock::new(|| {
    [
        ("uint256", Shown::Uint),
        ("int256", Shown::Int),
        ("address", Shown::Address),
        ("bytes32", Shown::Bytes32),
        ("bytes", Shown::Bytes),
        ("bool", Shown::Bool),
    ]
    .map(|(ty, shown)| (selector(&format!("toString({ty})")), shown))
});

/// `toString` of `args` as forge 1.9.0 prints it, if `selector` is one: a word read
/// whole, so `true` for any nonzero `bool` and an address's low 20 bytes, as forge decodes
/// them. `Err` is what a `bytes` that doesn't decode reverts with. `None` for another
/// selector, or arguments too short for a word, which forge rejects in a way not modelled.
fn to_string(selector: [u8; 4], args: &[u8]) -> Option<Result<String, Vec<u8>>> {
    let &(_, shown) = TO_STRING
        .iter()
        .find(|(to_string, _)| *to_string == selector)?;
    let word = U256::from_be_slice(args.get(..32)?);
    Some(Ok(match shown {
        Shown::Uint => word.to_string(),
        Shown::Int => I256::from_raw(word).to_string(),
        Shown::Address => Address::from_word(B256::from(word)).to_checksum(None),
        Shown::Bytes32 => B256::from(word).to_string(),
        Shown::Bool => (!word.is_zero()).to_string(),
        Shown::Bytes => {
            let decoded = DynSolType::Tuple(vec![DynSolType::Bytes]).abi_decode_params(args);
            match decoded {
                Ok(DynSolValue::Tuple(values)) => match values.as_slice() {
                    [DynSolValue::Bytes(bytes)] => hex::encode_prefixed(bytes),
                    _ => return None,
                },
                Ok(_) => return None,
                Err(error) => return Some(Err(cheatcode_error(&error.to_string()))),
            }
        }
    }))
}

static PROJECT_ROOT: LazyLock<[u8; 4]> = LazyLock::new(|| selector("projectRoot()"));
static IS_CONTEXT: LazyLock<[u8; 4]> = LazyLock::new(|| selector("isContext(uint8)"));

/// `value` as the only return value of a function.
fn returned(value: DynSolValue) -> Vec<u8> {
    DynSolValue::Tuple(vec![value]).abi_encode_params()
}

fn run(env: &Vars, kind: &Kind, decoded: DynSolValue) -> Result<Vec<u8>, String> {
    let DynSolValue::Tuple(values) = decoded else {
        return Err(String::from("arguments that aren't a tuple"));
    };
    let text = |index: usize| match values.get(index) {
        Some(DynSolValue::String(text)) => Ok(text.as_str()),
        Some(_) | None => Err(String::from("a missing string argument")),
    };
    let name = text(0)?;
    // Whether a variable is set says nothing of its value; anything else that finds it
    // set reads the value.
    let read = |name: &str| diagnose::env_read(name);
    let value = match kind {
        Kind::Exists => DynSolValue::Bool(env.contains_key(name)),
        Kind::Get(ty) => {
            let value = get(env, name)?;
            read(name);
            parse(name, value, ty)?
        }
        Kind::GetArray(ty) => {
            let value = get(env, name)?;
            read(name);
            array(name, value, text(1)?, ty)?
        }
        Kind::Or(ty) => match or_value(env, name, ty) {
            Some(value) => {
                read(name);
                parse(name, value, ty)?
            }
            None => values.get(1).cloned().ok_or("a missing default")?,
        },
        Kind::OrArray(ty) => match env.get(name) {
            Some(value) => {
                read(name);
                array(name, value, text(1)?, ty)?
            }
            None => values.get(2).cloned().ok_or("a missing default")?,
        },
    };
    Ok(returned(value))
}

/// The value `envOr(name, default)` parses, or `None` when it returns its default. Empty is a
/// valid string, but never any other type's value.
fn or_value<'a>(env: &'a Vars, name: &str, ty: &DynSolType) -> Option<&'a str> {
    env.get(name)
        .map(String::as_str)
        .filter(|value| !value.is_empty() || *ty == DynSolType::String)
}

/// The `envOr` cheats whose default is one head word, which the engine can take symbolic.
static STATIC_DEFAULTS: LazyLock<BTreeMap<[u8; 4], (DynSolType, EnvType)>> = LazyLock::new(|| {
    [
        ("bool", DynSolType::Bool, EnvType::Bool),
        ("uint256", DynSolType::Uint(256), EnvType::Word),
        ("int256", DynSolType::Int(256), EnvType::Word),
        ("address", DynSolType::Address, EnvType::Address),
        ("bytes32", DynSolType::FixedBytes(32), EnvType::Word),
    ]
    .into_iter()
    .map(|(solidity, ty, clean)| (selector(&format!("envOr(string,{solidity})")), (ty, clean)))
    .collect()
});

/// `envOr(name, default)`, with a static default type, run on `args` with the default
/// zeroed; `None` for any other cheat. It returns the default only when the variable is
/// unset, so the answer says whether it is set, never what it holds.
pub fn env_or(env: &Vars, selector: [u8; 4], args: &[u8]) -> Option<EnvOr> {
    let (ty, clean) = STATIC_DEFAULTS.get(&selector)?;
    let data = match cheat(env, selector, args)? {
        Ok(data) => data,
        Err(data) => return Some(EnvOr::Reverts(data)),
    };
    // The cheat returned, so the same arguments decode. Were the name not to, the data was
    // computed with the zeroed default: `None` makes the path stuck instead.
    let decoded = DynSolType::Tuple(vec![DynSolType::String, ty.clone()])
        .abi_decode_params(args)
        .ok()?;
    let DynSolValue::Tuple(values) = decoded else {
        return None;
    };
    let Some(DynSolValue::String(name)) = values.first() else {
        return None;
    };
    Some(match or_value(env, name, ty) {
        Some(_) => EnvOr::Returns(data),
        None => EnvOr::Default(*clean),
    })
}

fn get<'a>(env: &'a Vars, name: &str) -> Result<&'a str, String> {
    env.get(name)
        .map(String::as_str)
        .ok_or_else(|| format!("environment variable {name:?} not found"))
}

/// `value` split on `delim`, each item trimmed; an empty value is the empty array.
fn array(name: &str, value: &str, delim: &str, ty: &DynSolType) -> Result<DynSolValue, String> {
    let mut items = value.split(delim).map(str::trim).peekable();
    if items.peek().is_none_or(|first| first.is_empty()) {
        return Ok(DynSolValue::Array(Vec::new()));
    }
    items
        .map(|item| parse(name, item, ty))
        .collect::<Result<_, _>>()
        .map(DynSolValue::Array)
}

/// `value` as a `ty`, as forge parses it; the error names the variable, never the value.
fn parse(name: &str, value: &str, ty: &DynSolType) -> Result<DynSolValue, String> {
    if let Ok(parsed) = ty.coerce_str(value) {
        return Ok(parsed);
    }
    if *ty == DynSolType::Bool {
        if value == "1" || value.eq_ignore_ascii_case("true") {
            return Ok(DynSolValue::Bool(true));
        }
        if value == "0" || value.eq_ignore_ascii_case("false") {
            return Ok(DynSolValue::Bool(false));
        }
    }
    let hex_typed = matches!(
        ty,
        DynSolType::Int(_) | DynSolType::Uint(_) | DynSolType::FixedBytes(_) | DynSolType::Bytes
    );
    if hex_typed && !value.starts_with("0x") && hex::check_raw(value) {
        return Err(format!(
            "failed parsing ${name} as type `{ty}`: missing hex prefix (\"0x\") for hex string"
        ));
    }
    Err(format!("failed parsing ${name} as type `{ty}`"))
}
