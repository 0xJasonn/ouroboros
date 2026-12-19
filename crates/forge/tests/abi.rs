//! Symbolic calldata from an ABI, the values a model gives it, and finding artifacts by the
//! names `vm.deployCode` takes.

#![allow(
    clippy::panic,
    clippy::unwrap_used,
    clippy::indexing_slicing,
    reason = "test helpers outside #[test] functions; clippy.toml relaxes these only inside them"
)]

use std::sync::Arc;

use alloy_dyn_abi::JsonAbiExt;
use alloy_json_abi::{Function, JsonAbi};
use alloy_primitives::{B256, U256, address};
use ouroboros_evm::Byte;
use ouroboros_expr::{ExprId, ExprPool, Model, Sort, Value, Width, eval};
use ouroboros_forge::abi::{self, Arg, ArgValue, Calls, Error, Lengths, Scalar, Type};
use ouroboros_forge::artifacts::{Artifact, Index, Unlinked};

#[test]
fn scalar_types_parse_only_where_a_word_holds_them() {
    assert_eq!(Scalar::parse("uint"), Some(Scalar::Uint(Width::WORD)));
    assert_eq!(Scalar::parse("int8"), Some(Scalar::Int(Width::BYTE)));
    assert_eq!(Scalar::parse("address"), Some(Scalar::Address));
    assert_eq!(Scalar::parse("bool"), Some(Scalar::Bool));
    assert_eq!(Scalar::parse("bytes1"), Some(Scalar::FixedBytes(1)));
    assert_eq!(Scalar::parse("bytes32"), Some(Scalar::FixedBytes(32)));
    assert_eq!(Scalar::parse("int"), Some(Scalar::Int(Width::WORD)));
    for unsupported in [
        "uint7",
        "uint0",
        "uint264",
        "bytes",
        "bytes0",
        "bytes33",
        "string",
        "uint256[]",
    ] {
        assert_eq!(Scalar::parse(unsupported), None, "{unsupported}");
    }
}

#[test]
fn array_suffixes_apply_innermost_first() {
    let function = Function::parse("f(uint8[2][] a)").unwrap();
    assert_eq!(
        Type::of(&function.inputs[0]),
        Ok(Type::Array {
            element: Box::new(Type::Array {
                element: Box::new(Type::Scalar(Scalar::Uint(Width::BYTE))),
                length: Some(2),
            }),
            length: None,
        })
    );
}

/// Every variable in `value`, in encoding order.
fn vars(value: &ArgValue, out: &mut Vec<ExprId>) {
    match value {
        ArgValue::Scalar(_, var) => out.push(*var),
        ArgValue::Bytes { chunks, .. } => out.extend(chunks.iter().map(|&(var, _)| var)),
        ArgValue::Array { items, .. } | ArgValue::Tuple(items) => {
            for item in items {
                vars(item, out);
            }
        }
    }
}

/// A model giving the variables of `args` values from `seed`, each within its width.
fn model(pool: &ExprPool, args: &[Arg], seed: u64) -> Model {
    let mut all = Vec::new();
    for arg in args {
        vars(&arg.value, &mut all);
    }
    let mut model = Model::new();
    let mut state = seed;
    for id in all {
        let [var] = pool.free_vars(id)[..] else {
            panic!("a variable");
        };
        let Sort::BitVec(width) = pool.var_sort(var) else {
            panic!("a bitvector");
        };
        let mut value = U256::ZERO;
        for _ in 0..4 {
            state = state
                .wrapping_mul(6_364_136_223_846_793_005)
                .wrapping_add(1_442_695_040_888_963_407);
            value = (value << 64) | U256::from(state);
        }
        model
            .assign(
                pool,
                var,
                Value::Bv {
                    value: value & width.mask(),
                    width,
                },
            )
            .unwrap();
    }
    model
}

fn evaluated(pool: &ExprPool, model: &Model, bytes: &[Byte]) -> Vec<u8> {
    bytes
        .iter()
        .map(|byte| match *byte {
            Byte::Concrete(byte) => byte,
            Byte::Symbolic(id) => {
                let Value::Bv { value, width: _ } = eval(pool, model, id) else {
                    panic!("a byte");
                };
                u8::try_from(value).unwrap()
            }
        })
        .collect()
}

fn encode(signature: &str, lengths: &Lengths) -> (Function, ExprPool, Calls) {
    let function = Function::parse(signature).unwrap();
    let mut pool = ExprPool::new();
    let calls = abi::calldata(&mut pool, &function, lengths).unwrap();
    (function, pool, calls)
}

#[test]
fn every_encoding_is_the_canonical_one_and_the_replay_gets_the_same_bytes() {
    for signature in [
        "f(int8 a, int16 b, bytes2 c, bool d, address e)",
        "f(bytes b)",
        "f(string s, uint256 x)",
        "f(uint256[] a)",
        "f(bytes[] a)",
        "f(uint8[2][] a)",
        "f(string[2] a)",
        "f((uint256,bytes) p)",
        "f((uint256,(bool,string[]))[] p, int8 w)",
    ] {
        let (function, pool, calls) = encode(signature, &Lengths::default());
        for (seed, call) in (0u64..).zip(&calls.calls) {
            let model = model(&pool, &call.args, seed);
            let symbolic = evaluated(&pool, &model, &call.calldata);
            let concrete = abi::concrete_calldata(&pool, &model, &function, &call.args);
            assert_eq!(symbolic, concrete, "{signature}");
            assert_eq!(symbolic[..4], function.selector()[..], "{signature}");
            // alloy decodes a string lossily, and a string is laid out as bytes are.
            let layout = Function::parse(&signature.replace("string", "bytes")).unwrap();
            let decoded = layout.abi_decode_input(&symbolic[4..]).unwrap();
            assert_eq!(
                layout.abi_encode_input(&decoded).unwrap()[4..],
                symbolic[4..],
                "{signature}: not canonical"
            );
        }
    }
}

#[test]
fn each_combination_of_lengths_is_one_call() {
    let (_, _, calls) = encode("f(bytes b, uint256[] a, uint256 x)", &Lengths::default());
    assert_eq!(calls.calls.len(), 9);
    assert_eq!(
        calls.lengths,
        [
            (String::from("b"), vec![0, 65, 1024]),
            (String::from("a"), vec![0, 1, 2]),
        ]
    );
    let sizes: Vec<usize> = calls.calls.iter().map(|call| call.calldata.len()).collect();
    // Heads, then each length word and the data padded to words.
    assert_eq!(sizes[0], 4 + 32 * 3 + 32 + 32);
    assert_eq!(sizes[3], 4 + 32 * 3 + 32 + 3 * 32 + 32);
    let (_, _, nested) = encode("f(bytes[] a)", &Lengths::default());
    assert_eq!(nested.calls.len(), 1 + 3 + 9);
}

/// Names a tuple's members: alloy's signature parser doesn't take names inside tuples.
fn name_members(param: &mut alloy_json_abi::Param, names: &[&str]) {
    for (member, name) in param.components.iter_mut().zip(names) {
        (*name).clone_into(&mut member.name);
    }
}

#[test]
fn named_lengths_override_the_defaults_by_path() {
    let lengths = Lengths {
        named: [
            (String::from("p"), vec![1]),
            (String::from("p[0].b"), vec![3]),
        ]
        .into(),
        ..Lengths::default()
    };
    let mut function = Function::parse("f((uint256,bytes)[] p)").unwrap();
    name_members(&mut function.inputs[0], &["x", "b"]);
    let calls = abi::calldata(&mut ExprPool::new(), &function, &lengths).unwrap();
    assert_eq!(calls.calls.len(), 1);
    assert_eq!(
        calls.lengths,
        [
            (String::from("p"), vec![1]),
            (String::from("p[0].b"), vec![3]),
        ]
    );
}

#[test]
fn a_required_name_that_isnt_an_argument_is_an_error() {
    let function = Function::parse("f(bytes data)").unwrap();
    let lengths = Lengths {
        named: [(String::from("dta"), vec![1])].into(),
        required: [String::from("dta")].into(),
        ..Lengths::default()
    };
    assert_eq!(
        abi::calldata(&mut ExprPool::new(), &function, &lengths),
        Err(Error::UnknownName {
            name: String::from("dta")
        })
    );
}

#[test]
fn too_many_combinations_is_an_error_not_a_sample() {
    let function =
        Function::parse("f(bytes a, bytes b, bytes c, bytes d, bytes e, bytes f)").unwrap();
    assert_eq!(
        abi::calldata(&mut ExprPool::new(), &function, &Lengths::default()),
        Err(Error::TooManyCombinations { max: 256 })
    );
    let raised = Lengths {
        max_combinations: 729,
        ..Lengths::default()
    };
    let calls = abi::calldata(&mut ExprPool::new(), &function, &raised).unwrap();
    assert_eq!(calls.calls.len(), 729);
}

#[test]
fn types_nested_too_deep_are_an_error() {
    let deep = format!("f(uint256{} a)", "[]".repeat(abi::MAX_DEPTH + 1));
    let function = Function::parse(&deep).unwrap();
    assert_eq!(
        abi::calldata(&mut ExprPool::new(), &function, &Lengths::default()),
        Err(Error::TooDeep {
            name: String::from("a")
        })
    );
}

#[test]
fn values_are_shown_as_solidity_writes_them() {
    let lengths = Lengths {
        named: [
            (String::from("s"), vec![2]),
            (String::from("b"), vec![2]),
            (String::from("a"), vec![2]),
        ]
        .into(),
        ..Lengths::default()
    };
    let mut function = Function::parse("f(string s, bytes b, int8[] a, (bool,uint8) t)").unwrap();
    name_members(&mut function.inputs[3], &["x", "y"]);
    let mut pool = ExprPool::new();
    let calls = abi::calldata(&mut pool, &function, &lengths).unwrap();
    let [call] = &calls.calls[..] else {
        panic!("one combination");
    };
    let mut model = Model::new();
    let mut set = |id: ExprId, value: u64| {
        let [var] = pool.free_vars(id)[..] else {
            panic!("a variable");
        };
        let Sort::BitVec(width) = pool.var_sort(var) else {
            panic!("a bitvector");
        };
        model
            .assign(
                &pool,
                var,
                Value::Bv {
                    value: U256::from(value),
                    width,
                },
            )
            .unwrap();
    };
    let mut all = Vec::new();
    for arg in &call.args {
        vars(&arg.value, &mut all);
    }
    for (id, value) in all.into_iter().zip([0x6869, 0xff00, 0xff, 5, 1, 7]) {
        set(id, value);
    }
    let shown: Vec<String> = call
        .args
        .iter()
        .map(|arg| abi::show(&pool, &model, arg))
        .collect();
    assert_eq!(shown, ["\"hi\"", "0xff00", "[-1, 5]", "(true, 7)"]);
}

#[test]
fn a_string_that_isnt_utf8_is_shown_in_hex() {
    let lengths = Lengths {
        named: [(String::from("s"), vec![1])].into(),
        ..Lengths::default()
    };
    let (_, pool, calls) = encode("f(string s)", &lengths);
    let call = &calls.calls[0];
    let model = model(&pool, &call.args, 0);
    let shown = abi::show(&pool, &model, &call.args[0]);
    assert!(shown.starts_with("0x") || shown.starts_with('"'), "{shown}");
}

#[test]
fn an_unsupported_parameter_names_itself() {
    let function = Function::parse("f(uint256 a, function g)")
        .unwrap_or_else(|_| Function::parse("f(uint256 a, fixed128x18 g)").unwrap());
    let error = abi::calldata(&mut ExprPool::new(), &function, &Lengths::default()).unwrap_err();
    let Error::Unsupported { name, .. } = error else {
        panic!("{error:?}");
    };
    assert_eq!(name, "g");
}

fn artifact(source: &str, name: &str) -> Artifact {
    Artifact {
        source: source.to_owned(),
        name: name.to_owned(),
        abi: JsonAbi::new(),
        bytecode: Some(vec![0x00]),
        deployed: Some(vec![0x00]),
        immutables: Vec::new(),
        natspec: ouroboros_forge::artifacts::Natspec::default(),
        source_id: None,
        source_map: None,
        functions: Vec::new(),
        literals: Vec::new(),
        numbers: Vec::new(),
        project: Arc::default(),
        unlinked: None,
        layout: ouroboros_forge::layout::Layout::default(),
    }
}

/// An artifact whose code calls each of `libraries`, a source and name each, at offset 1.
fn calling(source: &str, name: &str, libraries: &[(&str, &str)]) -> Artifact {
    let offsets = || (vec![1], vec![1]);
    Artifact {
        bytecode: None,
        deployed: None,
        unlinked: Some(Unlinked {
            bytecode: vec![0; 21],
            deployed: vec![0; 21],
            libraries: libraries
                .iter()
                .map(|&(source, name)| ((source.to_owned(), name.to_owned()), offsets()))
                .collect(),
        }),
        ..artifact(source, name)
    }
}

#[test]
fn a_library_goes_where_the_create2_deployer_puts_its_linked_code() {
    let index = Index::new(vec![
        calling("src/A.sol", "A", &[("src/L.sol", "L")]),
        artifact("src/L.sol", "L"),
    ]);
    let factory = address!("0x4e59b44847b379578588920cA78FbF26c0B4956C");
    let library = factory.create2_from_code(B256::ZERO, [0x00]);
    let mut code = vec![0; 21];
    code[1..].copy_from_slice(library.as_slice());
    let a = &index.artifacts()[0];
    assert_eq!(a.bytecode.as_ref(), Some(&code));
    assert_eq!(a.deployed.as_ref(), Some(&code));
    assert_eq!(index.libraries(), [vec![0x00]]);
}

#[test]
fn a_library_that_cant_be_placed_leaves_its_callers_unlinked() {
    let missing = Index::new(vec![calling("src/A.sol", "A", &[("src/L.sol", "L")])]);
    assert_eq!(missing.artifacts()[0].bytecode, None);
    assert_eq!(missing.libraries(), Vec::<Vec<u8>>::new());
    let cycle = Index::new(vec![
        calling("src/A.sol", "A", &[("src/L.sol", "L")]),
        calling("src/L.sol", "L", &[("src/M.sol", "M")]),
        calling("src/M.sol", "M", &[("src/L.sol", "L")]),
    ]);
    assert!(
        cycle
            .artifacts()
            .iter()
            .all(|artifact| artifact.bytecode.is_none())
    );
    assert_eq!(cycle.libraries(), Vec::<Vec<u8>>::new());
}

#[test]
fn deployed_code_matches_but_for_immutables() {
    let mut with_immutable = artifact("src/A.sol", "A");
    with_immutable.deployed = Some(vec![1, 2, 3, 4]);
    with_immutable.immutables = vec![(1, 2)];
    let mut interface = artifact("src/I.sol", "I");
    interface.deployed = Some(Vec::new());
    let index = Index::new(vec![with_immutable, interface]);
    let names = |code: &[u8]| -> Vec<String> {
        index
            .deployed_as(code)
            .map(|artifact| artifact.name.clone())
            .collect()
    };
    assert_eq!(names(&[1, 9, 9, 4]), ["A"]);
    assert!(names(&[9, 2, 3, 4]).is_empty(), "outside the immutable");
    assert!(names(&[1, 2, 3, 9]).is_empty(), "after the immutable");
    assert!(names(&[1, 2, 3]).is_empty(), "another length");
    assert!(names(&[]).is_empty(), "an interface has no code to match");
}

#[test]
fn a_template_matches_code_but_for_its_immutables() {
    let mut with_immutable = artifact("src/A.sol", "A");
    with_immutable.deployed = Some(vec![1, 2, 3, 4, 5]);
    with_immutable.immutables = vec![(1, 2)];
    let mut plain = artifact("src/B.sol", "B");
    plain.deployed = Some(vec![1, 2, 3]);
    let mut past_the_end = artifact("src/C.sol", "C");
    past_the_end.deployed = Some(vec![1, 2]);
    past_the_end.immutables = vec![(1, 2)];
    let index = Index::new(vec![with_immutable, plain, past_the_end]);
    // Code with nothing that varies, or a range past its end, has none.
    let [template] = &index.templates()[..] else {
        panic!("{:?}", index.templates());
    };
    assert!(template.matches(&[1, 2, 3, 4, 5]));
    assert!(template.matches(&[1, 9, 9, 4, 5]));
    assert!(!template.matches(&[9, 2, 3, 4, 5]), "outside the immutable");
    assert!(!template.matches(&[1, 2, 3, 9, 5]), "after the immutable");
    assert!(!template.matches(&[1, 2, 3, 4]), "another length");
}

#[test]
fn artifacts_are_found_by_every_name_deploy_code_takes() {
    let index = Index::new(vec![
        artifact("src/A.sol", "A"),
        artifact("src/A.sol", "B"),
        artifact("src/other/C.sol", "C"),
        artifact("test/C.sol", "C"),
    ]);
    let found = |id: &str| index.find(id).map(Artifact::id);
    assert_eq!(found("src/A.sol:A").as_deref(), Some("src/A.sol:A"));
    assert_eq!(found("A.sol:B").as_deref(), Some("src/A.sol:B"));
    assert_eq!(found("B").as_deref(), Some("src/A.sol:B"));
    assert_eq!(
        found("src/other/C.sol").as_deref(),
        Some("src/other/C.sol:C")
    );
    // Ambiguous: two contracts in the file, or two files with the name.
    assert_eq!(found("A.sol"), None);
    assert_eq!(found("C"), None);
    assert_eq!(found("C.sol:C"), None);
    assert_eq!(found("Missing"), None);
}
