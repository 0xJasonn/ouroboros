//! evm2, the interpreter forge runs and the tests' reference, with a state the tests read
//! whole: every account's balance, nonce, code and storage, kept beside evm2 and updated from
//! what each transaction changed.

#![allow(
    clippy::unwrap_used,
    clippy::expect_used,
    reason = "test helpers outside #[test] functions; clippy.toml relaxes these only inside them"
)]

use std::collections::BTreeMap;

use alloy_consensus::TxLegacy;
use alloy_consensus::transaction::Recovered;
use alloy_primitives::{Address, Bytes, KECCAK256_EMPTY, TxKind, U256};
use evm2::bytecode::Bytecode;
use evm2::env::BlockEnvExt;
use evm2::ethereum::{TxEnvelope, ethereum_tx_registry};
use evm2::evm::{AccountInfo, ExecutedTx, InMemoryDB};
use evm2::{
    BaseEvmTypes, Evm, EvmFeatures, ExecutionConfig, Inspector, Precompiles, SpecId, TxResult,
    Version,
};
use ouroboros_evm::Hardfork;

/// An account's balance, nonce, code and nonzero storage.
pub(crate) type AccountState = (U256, u64, Vec<u8>, BTreeMap<U256, U256>);

pub(crate) type State = BTreeMap<Address, AccountState>;

pub(crate) const fn spec(fork: Hardfork) -> SpecId {
    match fork {
        Hardfork::Frontier => SpecId::FRONTIER,
        Hardfork::Homestead => SpecId::HOMESTEAD,
        Hardfork::TangerineWhistle => SpecId::TANGERINE,
        Hardfork::SpuriousDragon => SpecId::SPURIOUS_DRAGON,
        Hardfork::Byzantium => SpecId::BYZANTIUM,
        Hardfork::Petersburg => SpecId::PETERSBURG,
        Hardfork::Istanbul => SpecId::ISTANBUL,
        Hardfork::Berlin => SpecId::BERLIN,
        Hardfork::London => SpecId::LONDON,
        Hardfork::Paris => SpecId::MERGE,
        Hardfork::Shanghai => SpecId::SHANGHAI,
        Hardfork::Cancun => SpecId::CANCUN,
        Hardfork::Prague => SpecId::PRAGUE,
        Hardfork::Osaka => SpecId::OSAKA,
    }
}

/// The bytecode evm2 holds for `code`, or `None` for code that starts as an EIP-7702
/// delegation and isn't one, which no account can hold.
pub(crate) fn bytecode(code: &[u8]) -> Option<Bytecode> {
    Bytecode::new_raw_checked(Bytes::copy_from_slice(code)).ok()
}

/// A database holding `state`.
pub(crate) fn db_of(state: &State) -> InMemoryDB {
    let mut db = InMemoryDB::default();
    for (address, (balance, nonce, code, storage)) in state {
        let info = AccountInfo::default()
            .with_balance(*balance)
            .with_nonce(*nonce)
            .with_code(bytecode(code).expect("code evm2 accepts"));
        db.insert_account_info(address, info);
        for (key, value) in storage {
            db.insert_account_storage(address, key, value);
        }
    }
    db
}

/// Brings `state` up to what `executed` left, before it is committed.
pub(crate) fn apply(executed: &ExecutedTx<'_, '_>, state: &mut State) {
    for change in executed.account_changes() {
        let account = state.entry(change.address).or_default();
        let Some(info) = change.current else {
            *account = AccountState::default();
            continue;
        };
        account.0 = info.balance;
        account.1 = info.nonce;
        if let Some((_, code)) = change.code {
            account.2 = code.original_bytes().to_vec();
        } else if info.code_hash == KECCAK256_EMPTY {
            account.2.clear();
        }
        if change.storage.wiped {
            account.3.clear();
        }
        for (&key, slot) in &change.storage.slots {
            if slot.value.current.is_zero() {
                account.3.remove(&key);
            } else {
                account.3.insert(key, slot.value.current);
            }
        }
    }
}

const SPEC: SpecId = SpecId::OSAKA;

/// evm2 on `state` at Osaka on chain 1, with no nonce check and no cap on a transaction's
/// gas, so that any sender can send any number of transactions, of any gas: the setting of
/// the corpus tests, which deploy and set up their contracts with transactions.
pub(crate) fn evm(state: &State) -> Evm<'static, BaseEvmTypes> {
    let mut version = Version::new(SPEC);
    version.chain_id = 1;
    version.tx_gas_limit_cap = u64::MAX;
    version.features.remove(EvmFeatures::NONCE_CHECK);
    let block = BlockEnvExt {
        timestamp: U256::from(1u8),
        gas_limit: U256::from(u64::MAX),
        basefee: U256::ZERO,
        blob_basefee: U256::from(1u8),
        ..BlockEnvExt::default()
    };
    Evm::new_with_execution_config(
        ExecutionConfig::for_spec_and_version(SPEC, version),
        SPEC,
        block,
        ethereum_tx_registry(SPEC),
        db_of(state),
        Precompiles::base(SPEC),
    )
}

/// Runs a legacy transaction from `from` in `evm` with `gas` and no fee, watched by
/// `inspector`, and commits it to `evm` and `state` both.
#[expect(clippy::too_many_arguments, reason = "a transaction's fields")]
pub(crate) fn transact(
    evm: &mut Evm<'_, BaseEvmTypes>,
    state: &mut State,
    from: Address,
    kind: TxKind,
    value: U256,
    data: &[u8],
    gas: u64,
    inspector: &mut impl Inspector<BaseEvmTypes>,
) -> TxResult {
    let tx = TxLegacy {
        chain_id: Some(1),
        nonce: 0,
        gas_price: 0,
        gas_limit: gas,
        to: kind,
        value,
        input: Bytes::copy_from_slice(data),
    };
    let request = Recovered::new_unchecked(TxEnvelope::Legacy(tx), from);
    let executed = evm
        .transact_with_inspector(&request, inspector)
        .unwrap_or_else(|why| panic!("rejected: {why:?}"));
    let result = executed.result().clone();
    apply(&executed, state);
    let _ = executed.commit();
    result
}
