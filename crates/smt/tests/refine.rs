//! Pins for a model the replay rejected: each application of a real function the model got
//! wrong, at the model's arguments, and nothing for one it got right; and the inputs held
//! at those arguments. An unknown function is pinned only where the caller knows a value.

#![allow(
    clippy::unwrap_used,
    clippy::panic,
    reason = "test helpers outside #[test] functions; clippy.toml relaxes these only inside them"
)]

use alloy_primitives::U256;
use ouroboros_expr::{
    ExprId, ExprPool, FunId, Model, Node, Sort, Value, VarId, Width, crypto, eval,
};
use ouroboros_smt::{held, pins, realized};

/// No unknown function has a real value.
fn none(_: &ExprPool, _: FunId, _: &[(U256, Width)]) -> Option<U256> {
    None
}

const WORD: Sort = Sort::BitVec(Width::WORD);

fn var(pool: &mut ExprPool, name: &str) -> (VarId, ExprId) {
    let id = pool.var(name, WORD).unwrap();
    let &Node::Var(var) = pool.node(id) else {
        panic!("a variable is a variable");
    };
    (var, id)
}

/// The function applied in `term`, under a zero-extension to a word if there is one.
fn applied(pool: &ExprPool, term: ExprId) -> FunId {
    if let Node::ZeroExtend { by: _, arg } = pool.node(term) {
        return applied(pool, *arg);
    }
    let Node::Apply { fun, args: _ } = pool.node(term) else {
        panic!("not an application: {:?}", pool.node(term));
    };
    *fun
}

/// Bytes of a word, most significant first.
fn bytes(pool: &mut ExprPool, word: ExprId) -> Vec<ExprId> {
    (0..32u16)
        .rev()
        .map(|byte| pool.extract(byte * 8 + 7, byte * 8, word).unwrap())
        .collect()
}

/// The pins hold under the real functions and not under `model`, which they correct.
fn corrects(pool: &mut ExprPool, query: ExprId, model: &Model) {
    let Some(pinned) = pins(pool, query, model, &none).unwrap() else {
        panic!("a wrong value is pinned");
    };
    assert_eq!(eval(pool, model, pinned), Value::Bool(false));
    let real = model.with_real_functions(pool);
    assert_eq!(eval(pool, &real, pinned), Value::Bool(true));
}

#[test]
fn a_hash_the_model_got_wrong_is_pinned_to_the_real_one() {
    let mut pool = ExprPool::new();
    let (x, x_id) = var(&mut pool, "x");
    let input = bytes(&mut pool, x_id);
    let hash = pool.keccak(&input).unwrap();
    let seven = pool.word(U256::from(7u8));
    let query = pool.eq(hash, seven).unwrap();
    let fun = applied(&pool, hash);
    let five = U256::from(5u8);
    let mut model = Model::new();
    model.assign(&pool, x, Value::word(five)).unwrap();
    model
        .define(
            &pool,
            fun,
            vec![Value::word(five)],
            Value::word(U256::from(7u8)),
        )
        .unwrap();
    corrects(&mut pool, query, &model);
    let real = pool.keccak_bytes(&five.to_be_bytes::<32>());
    model
        .define(&pool, fun, vec![Value::word(five)], Value::word(real))
        .unwrap();
    assert_eq!(pins(&mut pool, query, &model, &none).unwrap(), None);
}

#[test]
fn signatures_and_addresses_the_model_got_wrong_are_pinned() {
    let mut pool = ExprPool::new();
    let (key, key_id) = var(&mut pool, "key");
    let (digest, digest_id) = var(&mut pool, "digest");
    let address = pool.vm_addr(key_id).unwrap();
    let [v, r, s] = pool.vm_sign(key_id, digest_id).unwrap();
    let recovered = pool.ecrecover(digest_id, v, r, s).unwrap();
    let mut query = pool.eq(recovered, address).unwrap();
    for part in [v, r, s] {
        let zero = pool.word(U256::ZERO);
        let is_zero = pool.eq(part, zero).unwrap();
        query = pool.or(query, is_zero).unwrap();
    }
    let (key_value, digest_value) = (U256::from(3u8), U256::from(9u8));
    let (word, address_value) = (Value::word, |value: u8| Value::Bv {
        value: U256::from(value),
        width: Width::ADDRESS,
    });
    let mut model = Model::new();
    model.assign(&pool, key, word(key_value)).unwrap();
    model.assign(&pool, digest, word(digest_value)).unwrap();
    let signing = vec![word(key_value), word(digest_value)];
    let wrong_signature = [27u8, 1, 1].map(|part| word(U256::from(part)));
    model
        .define(
            &pool,
            applied(&pool, address),
            vec![word(key_value)],
            address_value(1),
        )
        .unwrap();
    for (part, value) in [v, r, s].into_iter().zip(wrong_signature.clone()) {
        model
            .define(&pool, applied(&pool, part), signing.clone(), value)
            .unwrap();
    }
    let mut recovering = vec![word(digest_value)];
    recovering.extend(wrong_signature);
    model
        .define(
            &pool,
            applied(&pool, recovered),
            recovering,
            address_value(5),
        )
        .unwrap();
    corrects(&mut pool, query, &model);
    // A key that isn't one has no address or signature, so nothing pins them.
    let mut invalid = Model::new();
    invalid.assign(&pool, key, word(U256::ZERO)).unwrap();
    invalid.assign(&pool, digest, word(digest_value)).unwrap();
    invalid
        .define(
            &pool,
            applied(&pool, address),
            vec![word(U256::ZERO)],
            address_value(1),
        )
        .unwrap();
    assert_eq!(crypto::address(U256::ZERO), None);
    let pinned = pins(&mut pool, query, &invalid, &none).unwrap();
    let address_pin = pinned.is_some_and(|pinned| {
        pool.reachable(pinned)
            .into_iter()
            .any(|term| matches!(pool.node(term), Node::Apply { fun, .. } if *fun == applied(&pool, address)))
    });
    assert!(!address_pin);
}

/// A mapping slot the model hashed wrongly holds its key, and only its key, at the model's
/// value: the other input is free, and nothing is held once the hash is right.
#[test]
fn the_inputs_of_a_hash_the_model_got_wrong_are_held() {
    let mut pool = ExprPool::new();
    let (k, k_id) = var(&mut pool, "k");
    let (v, v_id) = var(&mut pool, "v");
    let input = bytes(&mut pool, k_id);
    let hash = pool.keccak(&input).unwrap();
    let query = pool.eq(hash, v_id).unwrap();
    let fun = applied(&pool, hash);
    let five = U256::from(5u8);
    let mut model = Model::new();
    model.assign(&pool, k, Value::word(five)).unwrap();
    model
        .assign(&pool, v, Value::word(U256::from(9u8)))
        .unwrap();
    model
        .define(
            &pool,
            fun,
            vec![Value::word(five)],
            Value::word(U256::from(9u8)),
        )
        .unwrap();
    let Some(kept) = held(&mut pool, query, &model, &none).unwrap() else {
        panic!("the key of a wrong hash is held");
    };
    let five_id = pool.word(five);
    assert_eq!(kept, pool.eq(k_id, five_id).unwrap());
    let real = pool.keccak_bytes(&five.to_be_bytes::<32>());
    model
        .define(&pool, fun, vec![Value::word(five)], Value::word(real))
        .unwrap();
    assert_eq!(held(&mut pool, query, &model, &none).unwrap(), None);
}

/// An unknown function such as a fork's unfetched slots: a value the model got wrong is
/// pinned to the caller's, one it got right or one the caller doesn't know is left free.
#[test]
fn an_unknown_function_is_pinned_where_its_value_is_known() {
    let mut pool = ExprPool::new();
    let (k, k_id) = var(&mut pool, "k");
    let fun = pool.declare_fun("slots", vec![WORD], WORD).unwrap();
    let slot = pool.apply(fun, &[k_id]).unwrap();
    let nine = pool.word(U256::from(9u8));
    let query = pool.eq(slot, nine).unwrap();
    let (three, nine_value) = (U256::from(3u8), U256::from(9u8));
    let mut model = Model::new();
    model.assign(&pool, k, Value::word(three)).unwrap();
    model
        .define(
            &pool,
            fun,
            vec![Value::word(three)],
            Value::word(nine_value),
        )
        .unwrap();
    let real = |_: &ExprPool, at: FunId, args: &[(U256, Width)]| {
        (at == fun && args == [(U256::from(3u8), Width::WORD)]).then_some(U256::from(4u8))
    };
    let Some(pinned) = pins(&mut pool, query, &model, &real).unwrap() else {
        panic!("a wrong value of a known slot is pinned");
    };
    let (three_id, four_id) = (pool.word(three), pool.word(U256::from(4u8)));
    let at_three = pool.apply(fun, &[three_id]).unwrap();
    assert_eq!(pinned, pool.eq(at_three, four_id).unwrap());
    let three_held = pool.eq(k_id, three_id).unwrap();
    assert_eq!(
        held(&mut pool, query, &model, &real).unwrap(),
        Some(three_held)
    );
    assert_eq!(pins(&mut pool, query, &model, &none).unwrap(), None);
    model
        .define(
            &pool,
            fun,
            vec![Value::word(three)],
            Value::word(U256::from(4u8)),
        )
        .unwrap();
    assert_eq!(pins(&mut pool, query, &model, &real).unwrap(), None);
}

/// A chain of reads, `slots(slots(k)) == 5`, with slot 0 holding 2 and slot 2 holding 5: the
/// witness's own values for `slots` are replaced by the real ones, and the outer read's key,
/// which the first round moves from 0 to 2, is fetched in a second round. With one round the
/// model isn't settled; a function the caller doesn't know keeps the witness's values.
#[test]
fn a_witness_reads_the_real_values_of_a_chain_of_slots() {
    let mut pool = ExprPool::new();
    let (k, k_id) = var(&mut pool, "k");
    let fun = pool.declare_fun("slots", vec![WORD], WORD).unwrap();
    let inner = pool.apply(fun, &[k_id]).unwrap();
    let outer = pool.apply(fun, &[inner]).unwrap();
    let five = pool.word(U256::from(5u8));
    let query = pool.eq(outer, five).unwrap();
    let mut witness = Model::new();
    witness.assign(&pool, k, Value::word(U256::ZERO)).unwrap();
    witness
        .define(
            &pool,
            fun,
            vec![Value::word(U256::ZERO)],
            Value::word(U256::ZERO),
        )
        .unwrap();
    let real = |_: &ExprPool, at: FunId, args: &[(U256, Width)]| {
        let &[(key, _)] = args else {
            return None;
        };
        (at == fun).then(|| match key.to::<u8>() {
            0 => U256::from(2u8),
            2 => U256::from(5u8),
            _ => U256::ZERO,
        })
    };
    assert_eq!(eval(&pool, &witness, query), Value::Bool(false));
    let model = realized(&mut pool, query, &witness, &real, 2)
        .unwrap()
        .unwrap();
    assert_eq!(eval(&pool, &model, query), Value::Bool(true));
    assert_eq!(
        model.entry(fun, &[Value::word(U256::from(2u8))]),
        Some(&Value::word(U256::from(5u8)))
    );
    assert_eq!(
        realized(&mut pool, query, &witness, &real, 1).unwrap(),
        None
    );
    let unknown = realized(&mut pool, query, &witness, &none, 1)
        .unwrap()
        .unwrap();
    assert_eq!(eval(&pool, &unknown, query), Value::Bool(false));
}
