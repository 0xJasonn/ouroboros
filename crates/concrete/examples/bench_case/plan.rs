//! What every interpreter's case runner shares: the contract workloads, how many batches a
//! case runs, and perf's control FIFOs. `fuzz/evm2-bench/examples/bench_case_evm2.rs`
//! includes this file by path, so evm2 runs exactly the calls the concrete interpreter does.

use std::fs::OpenOptions;
use std::io::{BufRead, BufReader, Write};
use std::path::Path;

use alloy_primitives::{Address, U256};
use ouroboros_evm::forge_env::SENDER;

/// The workloads, with how many batches a case of each runs: enough that a run counts some
/// hundred million instructions, so the process's fixed costs stay small.
pub(crate) const WORKLOADS: [(&str, usize); 5] = [
    ("erc20_transfer", 4000),
    ("vault_deposit_withdraw", 2000),
    ("sum_to_n_100", 4000),
    ("arith_10000", 40),
    ("hash_mem_100", 1000),
];

/// A call: its target and calldata.
pub(crate) type Call = (Address, Vec<u8>);

/// The sender's nonce before the creates.
pub(crate) const SENDER_NONCE: u64 = 1;

/// The contracts of `crates/evm/benches/contracts` deployed in order from [`SENDER`] (so at its
/// creates 1 to 5), the setup calls after them, and each workload's batch of calls.
pub(crate) struct Plan {
    pub(crate) contracts: [Address; 5],
    pub(crate) creates: Vec<Vec<u8>>,
    pub(crate) setup: Vec<Call>,
    pub(crate) workloads: Vec<(&'static str, Vec<Call>)>,
}

fn word(value: U256) -> [u8; 32] {
    value.to_be_bytes()
}

fn addr_word(address: Address) -> [u8; 32] {
    address.into_word().0
}

fn calldata(selector: u32, words: &[[u8; 32]]) -> Vec<u8> {
    let mut data = selector.to_be_bytes().to_vec();
    for w in words {
        data.extend_from_slice(w);
    }
    data
}

impl Plan {
    /// The plan over the contracts' `.bin` files in `contracts`.
    pub(crate) fn new(contracts: &Path) -> Self {
        let bytecode = |name: &str| {
            let text = std::fs::read_to_string(contracts.join(format!("{name}.bin"))).unwrap();
            alloy_primitives::hex::decode(text.trim()).unwrap()
        };
        let addresses @ [token, vault, looper, arith, hash_mem] =
            [1, 2, 3, 4, 5].map(|n| SENDER.create(n));
        let mut vault_init = bytecode("Vault");
        vault_init.extend_from_slice(&addr_word(token));
        let creates = vec![
            bytecode("Token"),
            vault_init,
            bytecode("Loop"),
            bytecode("Arith"),
            bytecode("HashMem"),
        ];
        // mint(sender, 10^30), approve(vault, max)
        let setup = vec![
            (
                token,
                calldata(
                    0x40c1_0f19,
                    &[
                        addr_word(SENDER),
                        word(U256::from(10u64).pow(U256::from(30u64))),
                    ],
                ),
            ),
            (
                token,
                calldata(0x095e_a7b3, &[addr_word(vault), word(U256::MAX)]),
            ),
        ];
        let recipient = |i: u8| Address::with_last_byte(0x10 + i % 16);
        let one = |to: Address, selector: u32, n: u32| {
            vec![(to, calldata(selector, &[word(U256::from(n))]))]
        };
        let workloads = vec![
            (
                "erc20_transfer",
                // transfer(recipient, 1)
                (0..16)
                    .map(|i| {
                        (
                            token,
                            calldata(
                                0xa905_9cbb,
                                &[addr_word(recipient(i)), word(U256::from(1u8))],
                            ),
                        )
                    })
                    .collect(),
            ),
            (
                "vault_deposit_withdraw",
                // deposit(1000), withdraw(500), each a call into the token
                (0..16)
                    .map(|i| {
                        let (selector, amount) = if i % 2 == 0 {
                            (0xb6b5_5f25, 1000u32)
                        } else {
                            (0x2e1a_7d4d, 500)
                        };
                        (vault, calldata(selector, &[word(U256::from(amount))]))
                    })
                    .collect(),
            ),
            ("sum_to_n_100", one(looper, 0x27cd_9d9e, 100)),
            ("arith_10000", one(arith, 0x921f_6d4c, 10_000)),
            ("hash_mem_100", one(hash_mem, 0x91db_39b9, 100)),
        ];
        Self {
            contracts: addresses,
            creates,
            setup,
            workloads,
        }
    }

    /// Workload `name`'s batch and how many times a case runs it.
    pub(crate) fn workload(&self, name: &str) -> (&[Call], usize) {
        let Some((_, batch)) = self.workloads.iter().find(|(n, _)| *n == name) else {
            panic!("unknown workload {name}");
        };
        let Some(&(_, repeats)) = WORKLOADS.iter().find(|(n, _)| *n == name) else {
            panic!("no repeat count for {name}");
        };
        (batch, repeats)
    }
}

/// perf's control FIFOs, when `scripts/bench.py` runs the case under `perf stat --delay=-1`
/// (`BENCH_PERF_CTL=<ctl fifo>:<ack fifo>`).
pub(crate) struct Counters(Option<(std::fs::File, BufReader<std::fs::File>)>);

impl Counters {
    pub(crate) fn from_env() -> Self {
        Self(std::env::var("BENCH_PERF_CTL").ok().map(|fifos| {
            let (ctl, ack) = fifos
                .split_once(':')
                .expect("BENCH_PERF_CTL is <ctl fifo>:<ack fifo>");
            let ctl = OpenOptions::new().write(true).open(ctl).unwrap();
            let ack = BufReader::new(OpenOptions::new().read(true).open(ack).unwrap());
            (ctl, ack)
        }))
    }

    /// Sends `enable` or `disable` and waits for perf's acknowledgement.
    pub(crate) fn send(&mut self, command: &str) {
        if let Some((ctl, ack)) = &mut self.0 {
            writeln!(ctl, "{command}").unwrap();
            let mut reply = String::new();
            ack.read_line(&mut reply).unwrap();
            // perf ends each reply with a NUL, which the next read starts with.
            let reply = reply.trim_matches(|c: char| c == '\0' || c.is_whitespace());
            assert_eq!(reply, "ack", "perf: {reply:?}");
        }
    }
}
