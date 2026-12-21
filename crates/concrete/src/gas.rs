//! What each fork's gas depends on that the static table doesn't hold: evm2's `GasParams` and
//! the features (`EvmFeatures`) that change how gas is charged, one [`Schedule`] a fork.

use ouroboros_evm::Hardfork;

/// The dynamic gas of one fork.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Schedule {
    /// What a cold account adds to its access (EIP-2929, Berlin); 0 before.
    pub(crate) cold_account: u64,
    /// What a cold slot adds to `SLOAD` (EIP-2929); 0 before.
    pub(crate) cold_sload: u64,
    /// `SLOAD`'s static gas.
    pub(crate) sload: i64,
    /// `SELFDESTRUCT`'s cost for a cold beneficiary: the whole access, as its static gas has
    /// no warm part (EIP-2929); 0 before Berlin.
    pub(crate) selfdestruct_cold: u64,
    /// What `SELFDESTRUCT` adds for a new account it sends value to: from Tangerine Whistle
    /// (EIP-150), 0 before.
    pub(crate) selfdestruct_new_account: u64,
    /// `EXP`'s gas per byte of the exponent: 10, then 50 from Spurious Dragon (EIP-160).
    pub(crate) exp_byte: u64,
    pub(crate) sstore: SStoreGas,
    /// The refund for an account's first `SELFDESTRUCT`, until London (EIP-3529).
    pub(crate) selfdestruct_refund: i64,
    /// At most this fraction of the gas used comes back as a refund: a half, then a fifth from
    /// London (EIP-3529).
    pub(crate) refund_quotient: u64,
    /// What a calldata byte other than zero counts as, in tokens of 4 gas: 68 gas, then 16
    /// from Istanbul (EIP-2028).
    pub(crate) nonzero_tokens: u64,
    /// What a create transaction adds to its intrinsic gas: nothing in Frontier, 32,000 from
    /// Homestead (EIP-2).
    pub(crate) create_tx: u64,
    /// EIP-150: a call or create passes on at most all but a 64th of the gas left; before it,
    /// a call passes on what it asks for, or runs out, and a create all of it.
    pub(crate) all_but_64th: bool,
    /// EIP-2: a create whose code deposit runs out of gas fails; in Frontier the account is
    /// made with no code, and the gas the deposit would have cost stays.
    pub(crate) deposit_fails: bool,
    /// EIP-161 (Spurious Dragon): an account with no code, nonce or balance is as one that
    /// doesn't exist, so a call pays for a new account only when it sends value to one; before
    /// it, a call pays to reach an account that doesn't exist, and reaching one makes it.
    pub(crate) empty_is_absent: bool,
    /// EIP-170 (Spurious Dragon): the limit on deployed code applies.
    pub(crate) code_size_limit: bool,
}

/// How `SSTORE` is priced: `static_gas` first, then by [`SStoreGas::net`] the slot's
/// original and present values (EIP-2200, Istanbul) or only the present one.
#[derive(Clone, Copy, Debug)]
pub(crate) struct SStoreGas {
    /// EIP-2200: priced by the original and present values, and the call stipend's gas or less
    /// left fails it.
    pub(crate) net: bool,
    /// Charged before the slot is read.
    pub(crate) static_gas: u64,
    /// What a cold slot adds (EIP-2929).
    pub(crate) cold: u64,
    /// What setting a zero slot adds.
    pub(crate) set: u64,
    /// What changing a nonzero slot adds.
    pub(crate) reset: u64,
    /// The refund for clearing a slot: 15,000, then 4,800 from London (EIP-3529).
    pub(crate) clears: i64,
}

impl Schedule {
    /// The schedule of `fork`.
    pub(crate) fn of(fork: Hardfork) -> &'static Self {
        SCHEDULES
            .get(fork as usize)
            .unwrap_or_else(|| unreachable!("a schedule for every fork"))
    }

    const fn new(fork: Hardfork) -> Self {
        let berlin = since(fork, Hardfork::Berlin);
        let istanbul = since(fork, Hardfork::Istanbul);
        let london = since(fork, Hardfork::London);
        let sstore = if berlin {
            SStoreGas {
                net: true,
                static_gas: 100,
                cold: 2_100,
                set: 19_900,
                reset: 2_800,
                clears: if london { 4_800 } else { 15_000 },
            }
        } else if istanbul {
            SStoreGas {
                net: true,
                static_gas: 800,
                cold: 0,
                set: 19_200,
                reset: 4_200,
                clears: 15_000,
            }
        } else {
            SStoreGas {
                net: false,
                static_gas: 5_000,
                cold: 0,
                set: 15_000,
                reset: 0,
                clears: 15_000,
            }
        };
        Self {
            cold_account: if berlin { 2_500 } else { 0 },
            cold_sload: if berlin { 2_000 } else { 0 },
            sload: if berlin {
                100
            } else if istanbul {
                800
            } else if since(fork, Hardfork::TangerineWhistle) {
                200
            } else {
                50
            },
            selfdestruct_cold: if berlin { 2_600 } else { 0 },
            selfdestruct_new_account: if since(fork, Hardfork::TangerineWhistle) {
                25_000
            } else {
                0
            },
            exp_byte: if since(fork, Hardfork::SpuriousDragon) {
                50
            } else {
                10
            },
            sstore,
            selfdestruct_refund: if london { 0 } else { 24_000 },
            refund_quotient: if london { 5 } else { 2 },
            nonzero_tokens: if istanbul { 4 } else { 17 },
            create_tx: if since(fork, Hardfork::Homestead) {
                32_000
            } else {
                0
            },
            all_but_64th: since(fork, Hardfork::TangerineWhistle),
            deposit_fails: since(fork, Hardfork::Homestead),
            empty_is_absent: since(fork, Hardfork::SpuriousDragon),
            code_size_limit: since(fork, Hardfork::SpuriousDragon),
        }
    }
}

/// Whether `fork` is `first` or later, in a constant.
const fn since(fork: Hardfork, first: Hardfork) -> bool {
    fork as u8 >= first as u8
}

/// By [`Hardfork::ALL`]'s order.
static SCHEDULES: [Schedule; Hardfork::ALL.len()] = [
    Schedule::new(Hardfork::Frontier),
    Schedule::new(Hardfork::Homestead),
    Schedule::new(Hardfork::TangerineWhistle),
    Schedule::new(Hardfork::SpuriousDragon),
    Schedule::new(Hardfork::Byzantium),
    Schedule::new(Hardfork::Petersburg),
    Schedule::new(Hardfork::Istanbul),
    Schedule::new(Hardfork::Berlin),
    Schedule::new(Hardfork::London),
    Schedule::new(Hardfork::Paris),
    Schedule::new(Hardfork::Shanghai),
    Schedule::new(Hardfork::Cancun),
    Schedule::new(Hardfork::Prague),
    Schedule::new(Hardfork::Osaka),
];

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn each_fork_has_its_own_schedule() {
        for fork in Hardfork::ALL {
            let at = Schedule::of(fork);
            let built = Schedule::new(fork);
            assert_eq!(format!("{at:?}"), format!("{built:?}"), "{fork:?}");
        }
    }
}
