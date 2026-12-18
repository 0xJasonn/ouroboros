//! `vm.env*` as forge 1.8.5 runs them, from forge's own rules in its cheatcodes crate.

#![allow(
    clippy::unwrap_used,
    clippy::expect_used,
    clippy::panic,
    clippy::indexing_slicing,
    clippy::panic_in_result_fn,
    reason = "test helpers outside #[test] functions; clippy.toml relaxes these only inside them"
)]

use alloy_dyn_abi::{DynSolType, DynSolValue};
use alloy_primitives::{U256, address, hex, keccak256};
use ouroboros_evm::{EnvOr, EnvType};
use ouroboros_forge::env::{self, Vars};

/// Parses as none of the types, so every cheat below fails on it.
const SECRET: &str = "secret-5ec2e75ec2e75ec2e7";

fn vars(entries: &[(&str, &str)]) -> Vars {
    entries
        .iter()
        .map(|&(name, value)| (name.to_owned(), value.to_owned()))
        .collect()
}

fn selector(signature: &str) -> [u8; 4] {
    let [a, b, c, d, ..] = keccak256(signature.as_bytes()).0;
    [a, b, c, d]
}

/// Runs `signature` on `args`, decoding what it returns as `returns`, or the message it
/// reverts with.
fn call(
    env: &Vars,
    signature: &str,
    args: Vec<DynSolValue>,
    returns: &str,
) -> Result<DynSolValue, String> {
    let data = DynSolValue::Tuple(args).abi_encode_params();
    match env::cheat(env, selector(signature), &data).expect("an env cheat") {
        Ok(data) => {
            let ty = DynSolType::Tuple(vec![DynSolType::parse(returns).unwrap()]);
            let DynSolValue::Tuple(mut values) = ty.abi_decode_params(&data).unwrap() else {
                panic!("a tuple");
            };
            Ok(values.remove(0))
        }
        Err(data) => {
            let (error, message) = data.split_at(4);
            assert_eq!(error, selector("CheatcodeError(string)"));
            let DynSolValue::Tuple(values) = DynSolType::Tuple(vec![DynSolType::String])
                .abi_decode_params(message)
                .unwrap()
            else {
                panic!("a tuple");
            };
            let [DynSolValue::String(message)] = &values[..] else {
                panic!("a message");
            };
            Err(message.clone())
        }
    }
}

fn name(text: &str) -> DynSolValue {
    DynSolValue::String(text.to_owned())
}

fn uint(value: u64) -> DynSolValue {
    DynSolValue::Uint(U256::from(value), 256)
}

#[test]
fn each_type_parses_as_forge_parses_it() {
    let env = vars(&[
        ("DEC", "10"),
        ("HEX", "0xff"),
        ("NEG", "-5"),
        ("YES", "TRUE"),
        ("ONE", "1"),
        ("ADDR", "0x00000000000000000000000000000000DeaDBeef"),
        (
            "WORD",
            "0x0100000000000000000000000000000000000000000000000000000000000000",
        ),
        ("SHORT", "0x01"),
        ("TEXT", "hello world"),
        ("BYTES", "0xdeadbeef"),
    ]);
    let get = |signature: &str, var: &str, returns: &str| {
        call(&env, signature, vec![name(var)], returns).unwrap()
    };
    assert_eq!(get("envUint(string)", "DEC", "uint256"), uint(10));
    assert_eq!(get("envUint(string)", "HEX", "uint256"), uint(255));
    assert_eq!(
        get("envInt(string)", "NEG", "int256"),
        DynSolValue::Int(alloy_primitives::I256::try_from(-5).unwrap(), 256)
    );
    assert_eq!(
        get("envBool(string)", "YES", "bool"),
        DynSolValue::Bool(true)
    );
    assert_eq!(
        get("envBool(string)", "ONE", "bool"),
        DynSolValue::Bool(true)
    );
    assert_eq!(
        get("envAddress(string)", "ADDR", "address"),
        DynSolValue::Address(address!("0x00000000000000000000000000000000DeaDBeef"))
    );
    let mut word = [0u8; 32];
    word[0] = 1;
    assert_eq!(
        get("envBytes32(string)", "WORD", "bytes32"),
        DynSolValue::FixedBytes(word.into(), 32),
    );
    assert_eq!(
        call(&env, "envBytes32(string)", vec![name("SHORT")], "bytes32"),
        Err(String::from(
            "vm.envBytes32: failed parsing $SHORT as type `bytes32`"
        )),
        "bytes32 takes exactly 32 bytes"
    );
    assert_eq!(
        get("envString(string)", "TEXT", "string"),
        name("hello world")
    );
    assert_eq!(
        get("envBytes(string)", "BYTES", "bytes"),
        DynSolValue::Bytes(hex!("deadbeef").to_vec())
    );
}

#[test]
fn an_unset_variable_reverts_with_forges_exact_bytes() {
    let data = DynSolValue::Tuple(vec![name("MISSING")]).abi_encode_params();
    let reverted = env::cheat(&Vars::new(), selector("envUint(string)"), &data)
        .unwrap()
        .unwrap_err();
    // `cast calldata "CheatcodeError(string)" 'vm.envUint: environment variable "MISSING" not found'`
    let expected = hex!(
        "eeaa9e6f"
        "0000000000000000000000000000000000000000000000000000000000000020"
        "0000000000000000000000000000000000000000000000000000000000000034"
        "766d2e656e7655696e743a20656e7669726f6e6d656e74207661726961626c65"
        "20224d495353494e4722206e6f7420666f756e64000000000000000000000000"
    );
    assert_eq!(reverted, expected);
}

#[test]
fn env_or_falls_back_only_when_unset_or_empty() {
    let env = vars(&[("EMPTY", ""), ("SET", "7"), ("BAD", "seven")]);
    let or = |var: &str| {
        call(
            &env,
            "envOr(string,uint256)",
            vec![name(var), uint(3)],
            "uint256",
        )
    };
    assert_eq!(or("UNSET"), Ok(uint(3)));
    assert_eq!(or("EMPTY"), Ok(uint(3)), "empty is no uint256");
    assert_eq!(or("SET"), Ok(uint(7)));
    assert_eq!(
        or("BAD"),
        Err(String::from(
            "vm.envOr: failed parsing $BAD as type `uint256`"
        )),
        "set but unparsable is an error, not the default"
    );
    let string_or = call(
        &env,
        "envOr(string,string)",
        vec![name("EMPTY"), name("default")],
        "string",
    );
    assert_eq!(string_or, Ok(name("")), "empty is a valid string");
}

#[test]
fn arrays_split_on_the_delimiter_and_trim() {
    let env = vars(&[("LIST", "1, 2 ,3"), ("EMPTY", ""), ("FIRST_EMPTY", ",1")]);
    let get = |var: &str| {
        call(
            &env,
            "envUint(string,string)",
            vec![name(var), name(",")],
            "uint256[]",
        )
    };
    assert_eq!(
        get("LIST"),
        Ok(DynSolValue::Array(vec![uint(1), uint(2), uint(3)]))
    );
    assert_eq!(get("EMPTY"), Ok(DynSolValue::Array(Vec::new())));
    assert_eq!(get("FIRST_EMPTY"), Ok(DynSolValue::Array(Vec::new())));
    assert_eq!(
        get("UNSET"),
        Err(String::from(
            "vm.envUint: environment variable \"UNSET\" not found"
        ))
    );
    let or = |var: &str| {
        call(
            &env,
            "envOr(string,string,uint256[])",
            vec![name(var), name(","), DynSolValue::Array(vec![uint(9)])],
            "uint256[]",
        )
    };
    assert_eq!(or("UNSET"), Ok(DynSolValue::Array(vec![uint(9)])));
    assert_eq!(
        or("EMPTY"),
        Ok(DynSolValue::Array(Vec::new())),
        "an array's default is only for unset"
    );
}

#[test]
fn exists_counts_an_empty_variable() {
    let env = vars(&[("EMPTY", "")]);
    let exists = |var: &str| call(&env, "envExists(string)", vec![name(var)], "bool");
    assert_eq!(exists("EMPTY"), Ok(DynSolValue::Bool(true)));
    assert_eq!(exists("UNSET"), Ok(DynSolValue::Bool(false)));
}

#[test]
fn hex_needs_its_prefix_where_decimal_would_fail() {
    let env = vars(&[("RAW", "ff")]);
    assert_eq!(
        call(&env, "envUint(string)", vec![name("RAW")], "uint256"),
        Err(String::from(
            "vm.envUint: failed parsing $RAW as type `uint256`: missing hex prefix (\"0x\") for \
             hex string"
        ))
    );
    // `coerce_str` takes bytes without the prefix, so forge's fallback never sees them.
    assert_eq!(
        call(&env, "envBytes(string)", vec![name("RAW")], "bytes"),
        Ok(DynSolValue::Bytes(vec![0xff]))
    );
}

#[test]
fn errors_never_show_a_value() {
    let env = vars(&[("KEY", SECRET), ("LIST", &format!("{SECRET},1"))]);
    for (signature, args, returns) in [
        ("envBool(string)", vec![name("KEY")], "bool"),
        ("envAddress(string)", vec![name("KEY")], "address"),
        (
            "envUint(string,string)",
            vec![name("LIST"), name(",")],
            "uint256[]",
        ),
        (
            "envOr(string,bool)",
            vec![name("KEY"), DynSolValue::Bool(false)],
            "bool",
        ),
    ] {
        let message = call(&env, signature, args, returns).unwrap_err();
        assert!(
            message.contains("$KEY") || message.contains("$LIST"),
            "{message}"
        );
        assert!(
            !message.contains(&SECRET[2..]),
            "{signature} leaked: {message}"
        );
    }
}

#[test]
fn env_or_says_when_a_static_default_is_returned() {
    let env = vars(&[("SET", "1"), ("EMPTY", ""), ("SECRET", SECRET)]);
    for (ty, clean) in [
        ("bool", EnvType::Bool),
        ("uint256", EnvType::Word),
        ("int256", EnvType::Word),
        ("address", EnvType::Address),
        ("bytes32", EnvType::Word),
    ] {
        let at = selector(&format!("envOr(string,{ty})"));
        let args = |variable: &str| {
            DynSolValue::Tuple(vec![name(variable), DynSolValue::Uint(U256::ZERO, 256)])
                .abi_encode_params()
        };
        for variable in ["NOPE", "EMPTY"] {
            assert_eq!(
                env::env_or(&env, at, &args(variable)),
                Some(EnvOr::Default(clean)),
                "{ty} {variable}"
            );
        }
        // Set, as the ordinary cheat runs it: the value, or the revert of one that doesn't
        // parse, whatever the default.
        for variable in ["SET", "SECRET"] {
            let expected = match env::cheat(&env, at, &args(variable)).unwrap() {
                Ok(data) => EnvOr::Returns(data),
                Err(data) => EnvOr::Reverts(data),
            };
            assert_eq!(
                env::env_or(&env, at, &args(variable)),
                Some(expected),
                "{ty} {variable}"
            );
        }
        // Arguments that don't decode revert even when the variable is unset.
        let mut overrun = U256::from(0x40).to_be_bytes::<32>().to_vec();
        overrun.extend([0; 32]);
        overrun.extend(U256::from(100).to_be_bytes::<32>());
        let Some(EnvOr::Reverts(_)) = env::env_or(&env, at, &overrun) else {
            panic!("{ty}: {:?}", env::env_or(&env, at, &overrun));
        };
    }
    let data = DynSolValue::Tuple(vec![name("NOPE"), DynSolValue::Uint(U256::ZERO, 256)])
        .abi_encode_params();
    for other in [
        "envOr(string,string)",
        "envOr(string,bytes)",
        "envOr(string,string,bool[])",
        "envOr(string,string,uint256[])",
        "envUint(string)",
        "envExists(string)",
    ] {
        assert_eq!(env::env_or(&env, selector(other), &data), None, "{other}");
    }
}

#[test]
fn other_selectors_are_not_env_cheats() {
    let data = DynSolValue::Tuple(vec![name("X")]).abi_encode_params();
    assert!(env::cheat(&Vars::new(), selector("label(address,string)"), &data).is_none());
    assert!(!env::is_cheat(selector("assume(bool)")));
    assert!(env::is_cheat(selector("envExists(string)")));
}

#[test]
fn the_process_wins_then_the_root_file_then_the_cwd_file() {
    let dir = std::env::temp_dir().join(format!("ouroboros-env-{}", std::process::id()));
    let (root, cwd) = (dir.join("root"), dir.join("root/sub"));
    std::fs::create_dir_all(&cwd).unwrap();
    std::fs::write(root.join(".env"), "A = root\nB = root\nKEY = \"\"\n").unwrap();
    std::fs::write(cwd.join(".env"), "B = cwd\nC = cwd\n").unwrap();
    let (env, warnings) = env::load([(String::from("A"), String::from("process"))], &root, &cwd);
    std::fs::remove_dir_all(&dir).unwrap();
    assert!(warnings.is_empty(), "{warnings:?}");
    assert_eq!(env.get("A").map(String::as_str), Some("process"));
    assert_eq!(env.get("B").map(String::as_str), Some("root"));
    assert_eq!(env.get("C").map(String::as_str), Some("cwd"));
    assert_eq!(env.get("KEY").map(String::as_str), Some(""));
}

#[test]
fn a_bad_line_keeps_what_came_before_and_never_shows_the_line() {
    let dir = std::env::temp_dir().join(format!("ouroboros-env-bad-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(dir.join(".env"), format!("A = 1\n'{SECRET}\nB = 2\n")).unwrap();
    let (env, warnings) = env::load([], &dir, &dir);
    std::fs::remove_dir_all(&dir).unwrap();
    assert_eq!(env.get("A").map(String::as_str), Some("1"));
    assert_eq!(env.get("B"), None, "nothing after the bad line");
    let [warning] = &warnings[..] else {
        panic!("one warning: {warnings:?}");
    };
    assert!(warning.contains("invalid syntax"), "{warning}");
    assert!(!warning.contains(SECRET), "{warning}");
}

#[test]
fn a_directory_named_two_ways_is_read_once() {
    let dir = std::env::temp_dir().join(format!("ouroboros-env-twice-{}", std::process::id()));
    std::fs::create_dir_all(dir.join("sub")).unwrap();
    std::fs::write(dir.join(".env"), "'bad\n").unwrap();
    let (_, warnings) = env::load([], &dir.join("sub/.."), &dir);
    std::fs::remove_dir_all(&dir).unwrap();
    assert_eq!(warnings.len(), 1, "{warnings:?}");
}

#[test]
fn a_missing_file_is_no_warning() {
    let (env, warnings) = env::load(
        [],
        &std::env::temp_dir().join("no-such-dir"),
        &std::env::temp_dir().join("no-such-dir"),
    );
    assert!(env.is_empty());
    assert_eq!(warnings, Vec::<String>::new());
}

/// `projectRoot()` as forge answers it: the root as an absolute path, a string. The hosts of
/// the engine, the replay and the concrete interpreter all run it through `host_cheat`.
#[test]
fn project_root_is_the_absolute_root_and_the_env_cheats_still_run() {
    let root_of = |root: &str| {
        let data = env::host_cheat(
            &Vars::new(),
            std::path::Path::new(root),
            selector("projectRoot()"),
            &[],
        )
        .expect("a host cheat")
        .expect("returns");
        let DynSolValue::Tuple(values) = DynSolType::Tuple(vec![DynSolType::String])
            .abi_decode_params(&data)
            .unwrap()
        else {
            panic!("a tuple");
        };
        let [DynSolValue::String(root)] = &values[..] else {
            panic!("a string");
        };
        root.clone()
    };
    assert_eq!(root_of("/work/project"), "/work/project");
    let cwd = std::env::current_dir().unwrap();
    assert_eq!(
        root_of("project"),
        cwd.join("project").display().to_string()
    );
    assert!(env::is_host_cheat(selector("projectRoot()")));
    assert!(env::is_host_cheat(selector("envUint(string)")));
    assert!(!env::is_host_cheat(selector("ffi(string[])")));
    // An env cheat goes through as `env::cheat` runs it.
    let env = vars(&[("N", "7")]);
    let data = DynSolValue::Tuple(vec![name("N")]).abi_encode_params();
    assert_eq!(
        env::host_cheat(
            &env,
            std::path::Path::new("/"),
            selector("envUint(string)"),
            &data
        ),
        env::cheat(&env, selector("envUint(string)"), &data)
    );
}

/// `isContext(uint8)` as forge 1.9.0's `forge test` answered it for 0..=10 and 256: true
/// for `TestGroup` (0) and `Test` (1), read from the low byte.
#[test]
fn is_context_is_true_for_test_group_and_test() {
    let is_context = |value: u64| {
        let data = DynSolValue::Tuple(vec![uint(value)]).abi_encode_params();
        let data = env::host_cheat(
            &Vars::new(),
            std::path::Path::new("/"),
            selector("isContext(uint8)"),
            &data,
        )
        .expect("a host cheat")
        .expect("returns");
        U256::from_be_slice(&data)
    };
    for (value, expected) in [
        (0, 1u8),
        (1, 1),
        (2, 0),
        (8, 0),
        (9, 0),
        (10, 0),
        (256, 1),
        (257, 1),
    ] {
        assert_eq!(is_context(value), U256::from(expected), "{value}");
    }
}

/// `toString` as forge 1.9.0 printed each overload, a `bool` of 2 and an address word
/// with bits above 160 included.
#[test]
fn to_string_prints_as_forge_prints() {
    let show = |ty: &str, args: Vec<u8>| {
        let data = env::host_cheat(
            &Vars::new(),
            std::path::Path::new("/"),
            selector(&format!("toString({ty})")),
            &args,
        )
        .expect("a host cheat")
        .expect("returns");
        let DynSolValue::Tuple(values) = DynSolType::Tuple(vec![DynSolType::String])
            .abi_decode_params(&data)
            .unwrap()
        else {
            panic!("a tuple");
        };
        let [DynSolValue::String(text)] = &values[..] else {
            panic!("a string");
        };
        text.clone()
    };
    let word = |value: U256| value.to_be_bytes::<32>().to_vec();
    let bytes = |data: &[u8]| {
        DynSolValue::Tuple(vec![DynSolValue::Bytes(data.to_vec())]).abi_encode_params()
    };
    for (ty, args, expected) in [
        (
            "uint256",
            word(U256::from(1_234_567_890_123u64)),
            "1234567890123",
        ),
        ("uint256", word(U256::ZERO), "0"),
        ("int256", word(U256::ZERO - U256::from(42u8)), "-42"),
        (
            "address",
            word(U256::from_be_slice(
                address!("0x7FA9385bE102ac3EAc297483Dd6233D62b3e1496").as_slice(),
            )),
            "0x7FA9385bE102ac3EAc297483Dd6233D62b3e1496",
        ),
        (
            "address",
            word(U256::from(1u8) << 200),
            "0x0000000000000000000000000000000000000000",
        ),
        (
            "bytes32",
            word(U256::from(0xabu8)),
            "0x00000000000000000000000000000000000000000000000000000000000000ab",
        ),
        ("bytes", bytes(&hex!("00ff10")), "0x00ff10"),
        ("bytes", bytes(&[]), "0x"),
        ("bool", word(U256::from(1u8)), "true"),
        ("bool", word(U256::ZERO), "false"),
        ("bool", word(U256::from(2u8)), "true"),
    ] {
        assert_eq!(show(ty, args.clone()), expected, "{ty} {args:x?}");
    }
}
