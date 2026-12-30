//! Parsing `@custom:halmos` options.

use std::collections::BTreeSet;

use alloy_primitives::U256;
use ouroboros_forge::natspec::{
    Overrides, PanicCodes, ignored_symbolic_keys, inline_array_lengths, inline_isolate,
};

fn codes(values: &[u64]) -> PanicCodes {
    PanicCodes::Only(
        values
            .iter()
            .copied()
            .map(U256::from)
            .collect::<BTreeSet<_>>(),
    )
}

#[test]
fn options_take_their_value_as_the_next_word_or_after_an_equals_sign() {
    let overrides = Overrides::parse("--loop 3 --panic-error-codes=0x11,18").unwrap();
    assert_eq!(overrides.loop_bound, Some(Some(3)));
    assert_eq!(overrides.panic_codes, Some(codes(&[0x11, 18])));
    assert_eq!(overrides.solver_timeout, None);
}

#[test]
fn panic_codes_take_any_radix_or_a_star() {
    let parsed = |text: &str| Overrides::parse(text).unwrap().panic_codes.unwrap();
    assert_eq!(
        parsed("--panic-error-codes 0b111,0o10,0x00"),
        codes(&[7, 8, 0])
    );
    assert_eq!(parsed("--panic-error-codes *"), PanicCodes::Any);
    assert!(Overrides::parse("--panic-error-codes 0xzz").is_err());
}

#[test]
fn the_solver_timeout_counts_milliseconds_unless_a_unit_says_otherwise() {
    let timeout = |text: &str| {
        Overrides::parse(&format!("--solver-timeout-assertion {text}"))
            .unwrap()
            .solver_timeout
            .unwrap()
    };
    assert_eq!(timeout("250"), Some(250));
    assert_eq!(timeout("250ms"), Some(250));
    assert_eq!(timeout("5s"), Some(5_000));
    assert_eq!(timeout("2m"), Some(120_000));
    assert_eq!(timeout("1h"), Some(3_600_000));
    assert_eq!(timeout("0"), None, "0 means no limit");
    assert!(Overrides::parse("--solver-timeout-assertion soon").is_err());
}

#[test]
fn options_the_runner_lacks_are_ignored_and_malformed_text_is_an_error() {
    assert_eq!(
        Overrides::parse("--storage-layout generic --solver-threads 4").unwrap(),
        Overrides::default()
    );
    assert!(Overrides::parse("--loop").is_err(), "no value");
    assert!(Overrides::parse("--loop --early-exit").is_err(), "no value");
    assert!(Overrides::parse("--loop many").is_err());
    assert!(Overrides::parse("loop 3").is_err(), "not an option");
}

#[test]
fn the_options_skipped_are_reported_in_order() {
    let (overrides, skipped) =
        Overrides::parse_reporting("--print-steps --loop 3 --loops=4 --solver-threads 2").unwrap();
    assert_eq!(overrides.loop_bound, Some(Some(3)));
    assert_eq!(skipped, ["print-steps", "loops", "solver-threads"]);
}

#[test]
fn flags_the_runner_lacks_take_no_value() {
    let overrides = Overrides::parse("--print-steps --loop 3 --print-states").unwrap();
    assert_eq!(overrides.loop_bound, Some(Some(3)));
    assert_eq!(
        Overrides::parse("--print-steps").unwrap(),
        Overrides::default()
    );
}

#[test]
fn early_exit_is_a_flag() {
    let overrides = Overrides::parse("--early-exit --loop 3").unwrap();
    assert_eq!(overrides.early_exit, Some(true));
    assert_eq!(overrides.loop_bound, Some(Some(3)));
    assert!(Overrides::parse("--early-exit=yes").is_err(), "a value");
    assert!(Overrides::parse("--early-exit yes").is_err(), "a value");
}

#[test]
fn early_exit_fastest_is_a_flag() {
    let overrides = Overrides::parse("--early-exit-fastest --loop 3").unwrap();
    assert_eq!(overrides.early_exit_fastest, Some(true));
    assert_eq!(overrides.early_exit, None);
    assert_eq!(overrides.loop_bound, Some(Some(3)));
    assert!(
        Overrides::parse("--early-exit-fastest=yes").is_err(),
        "a value"
    );
    let both = Overrides::parse("--loop 2")
        .unwrap()
        .then(Overrides::parse("--early-exit-fastest").unwrap());
    assert_eq!(both.early_exit_fastest, Some(true));
}

#[test]
fn solver_race_deterministic_is_a_flag() {
    let overrides = Overrides::parse("--solver-race-deterministic --loop 3").unwrap();
    assert_eq!(overrides.solver_race_deterministic, Some(true));
    assert_eq!(overrides.early_exit_fastest, None);
    assert!(
        Overrides::parse("--solver-race-deterministic=yes").is_err(),
        "a value"
    );
    let both = Overrides::parse("--loop 2")
        .unwrap()
        .then(Overrides::parse("--solver-race-deterministic").unwrap());
    assert_eq!(both.solver_race_deterministic, Some(true));
}

#[test]
fn invariant_options_take_counts() {
    let overrides = Overrides::parse("--invariant-depth 4 --invariant-max-states 10").unwrap();
    assert_eq!(overrides.invariant_depth, Some(4));
    assert_eq!(overrides.invariant_max_states, Some(10));
    assert!(Overrides::parse("--invariant-depth deep").is_err());
    let both = overrides.then(Overrides::parse("--invariant-depth 1").unwrap());
    assert_eq!(both.invariant_depth, Some(1));
    assert_eq!(both.invariant_max_states, Some(10));
}

#[test]
fn the_refinements_take_a_count() {
    let overrides = Overrides::parse("--refinements 32").unwrap();
    assert_eq!(overrides.refinements, Some(32));
    assert_eq!(
        Overrides::parse("--refinements -1").unwrap_err(),
        "`--refinements -1` isn't a count"
    );
    let both = overrides.then(Overrides::parse("--refinements 0").unwrap());
    assert_eq!(both.refinements, Some(0));
}

#[test]
fn the_reentry_depth_takes_a_count() {
    let overrides = Overrides::parse("--reentry-depth 3").unwrap();
    assert_eq!(overrides.reentry_depth, Some(3));
    assert_eq!(
        Overrides::parse("--reentry-depth -1").unwrap_err(),
        "`--reentry-depth -1` isn't a count"
    );
    let both = overrides.then(Overrides::parse("--reentry-depth 0").unwrap());
    assert_eq!(both.reentry_depth, Some(0));
    assert_eq!(
        Overrides::default()
            .then(Overrides::parse("--reentry-depth 2").unwrap())
            .reentry_depth,
        Some(2)
    );
}

#[test]
fn the_step_limit_takes_a_count() {
    let overrides = Overrides::parse("--step-limit 5000000000").unwrap();
    assert_eq!(overrides.step_limit, Some(5_000_000_000));
    assert_eq!(
        Overrides::parse("--step-limit 1e9").unwrap_err(),
        "`--step-limit 1e9` isn't a count"
    );
    let both = overrides.then(Overrides::parse("--step-limit 10").unwrap());
    assert_eq!(both.step_limit, Some(10));
}

#[test]
fn the_width_takes_a_count_and_zero_is_no_limit() {
    let overrides = Overrides::parse("--width 20000").unwrap();
    assert_eq!(overrides.width, Some(20_000));
    assert_eq!(
        Overrides::parse("--width many").unwrap_err(),
        "`--width many` isn't a count"
    );
    let both = overrides.then(Overrides::parse("--width 3").unwrap());
    assert_eq!(both.width, Some(3));
    assert_eq!(
        Overrides::parse("--width 0").unwrap().width,
        Some(usize::MAX)
    );
}

#[test]
fn a_functions_tags_override_its_contracts() {
    let contract = Overrides::parse("--loop 3 --panic-error-codes 0x11").unwrap();
    let function = Overrides::parse("--loop 4").unwrap();
    let both = contract.then(function);
    assert_eq!(both.loop_bound, Some(Some(4)));
    assert_eq!(both.panic_codes, Some(codes(&[0x11])));
}

#[test]
fn array_lengths_take_a_list_or_one_length_per_path() {
    let overrides =
        Overrides::parse("--array-lengths p={1,2},p[0]=1,s.items={0} --default-bytes-lengths 0,65")
            .unwrap();
    assert_eq!(
        overrides.array_lengths,
        Some(
            [
                (String::from("p"), vec![1, 2]),
                (String::from("p[0]"), vec![1]),
                (String::from("s.items"), vec![0]),
            ]
            .into()
        )
    );
    assert_eq!(overrides.default_bytes_lengths, Some(vec![0, 65]));
    let both = Overrides::parse("--default-array-lengths=2 --max-length-combinations 9").unwrap();
    assert_eq!(both.default_array_lengths, Some(vec![2]));
    assert_eq!(both.max_length_combinations, Some(9));
    for malformed in [
        "--array-lengths p",
        "--array-lengths p={1,x}",
        "--array-lengths p=",
        "--default-array-lengths 1,,2",
        "--max-length-combinations many",
    ] {
        assert!(Overrides::parse(malformed).is_err(), "{malformed}");
    }
}

#[test]
fn inline_isolate_follows_forges_precedence() {
    let lines = |lines: &[&str]| {
        lines
            .iter()
            .map(|line| (*line).to_owned())
            .collect::<Vec<_>>()
    };
    let contract = lines(&["default.isolate = false", "default.fuzz.runs = 10"]);
    // The contract's value, with other keys ignored.
    assert_eq!(inline_isolate(&[], &contract, "default"), Ok(Some(false)));
    // A test's value beats its contract's for the same profile.
    let function = lines(&["default.isolate = true"]);
    assert_eq!(
        inline_isolate(&function, &contract, "default"),
        Ok(Some(true))
    );
    // A profile's own value beats `default`'s, even at the contract's level.
    let ci = lines(&["ci.isolate = true", "default.isolate = false"]);
    assert_eq!(inline_isolate(&[], &ci, "ci"), Ok(Some(true)));
    assert_eq!(
        inline_isolate(&lines(&["default.isolate = false"]), &ci, "ci"),
        Ok(Some(true))
    );
    // Another profile's value doesn't apply, and nothing set is `None`.
    assert_eq!(
        inline_isolate(&[], &lines(&["ci.isolate = true"]), "default"),
        Ok(None)
    );
    assert_eq!(inline_isolate(&[], &[], "default"), Ok(None));
}

#[test]
fn inline_isolate_rejects_what_forge_cant_parse() {
    let line = |line: &str| vec![line.to_owned()];
    assert!(inline_isolate(&[], &line("default.isolate"), "default").is_err());
    assert!(inline_isolate(&[], &line("default.isolate = 1"), "default").is_err());
}

#[test]
fn inline_array_lengths_reads_forges_list() {
    let line = |line: &str| vec![line.to_owned()];
    assert_eq!(
        inline_array_lengths(
            &[],
            &line("default.symbolic.array_lengths = [2, 3]"),
            "default"
        ),
        Ok(Some(vec![2, 3]))
    );
    assert_eq!(
        inline_array_lengths(&[], &line("default.symbolic.array-lengths = []"), "default"),
        Ok(Some(Vec::new()))
    );
    assert_eq!(
        inline_array_lengths(&[], &line("default.symbolic.timeout = 5"), "default"),
        Ok(None)
    );
    for malformed in [
        "default.symbolic.array_lengths = 2",
        "default.symbolic.array_lengths = [2, x]",
        "default.symbolic.array_lengths = [-1]",
    ] {
        assert!(
            inline_array_lengths(&[], &line(malformed), "default").is_err(),
            "{malformed}"
        );
    }
}

#[test]
fn forges_symbolic_settings_but_array_lengths_are_named_as_ignored() {
    let lines: Vec<String> = [
        "default.symbolic.storage_layout = \"generic\"",
        "ci.symbolic.invariant-depth = 1",
        "default.symbolic.array_lengths = [2]",
        "default.isolate = true",
        "default.fuzz.runs = 10",
    ]
    .into_iter()
    .map(String::from)
    .collect();
    assert_eq!(
        ignored_symbolic_keys(&lines),
        BTreeSet::from([
            String::from("ci.symbolic.invariant_depth"),
            String::from("default.symbolic.storage_layout"),
        ])
    );
}

#[test]
fn a_panic_fails_a_test_when_its_code_is_listed_or_any_code_fails() {
    let (one, seventeen) = (U256::from(1u8), U256::from(0x11u8));
    assert!(PanicCodes::default().fails(one));
    assert!(!PanicCodes::default().fails(seventeen));
    assert!(codes(&[0x11]).fails(seventeen));
    assert!(PanicCodes::Any.fails(seventeen));
}

#[test]
fn sample_takes_a_count() {
    assert_eq!(Overrides::parse("--sample 50").unwrap().sample, Some(50));
    assert_eq!(Overrides::parse("--sample=0").unwrap().sample, Some(0));
    assert!(Overrides::parse("--sample many").is_err(), "not a count");
    assert!(Overrides::parse("--sample").is_err(), "no value");
    let later = Overrides::parse("--sample 5")
        .unwrap()
        .then(Overrides::parse("--sample 9").unwrap());
    assert_eq!(later.sample, Some(9));
}

#[test]
fn optimize_time_takes_seconds() {
    assert_eq!(
        Overrides::parse("--optimize-time 30")
            .unwrap()
            .optimize_time,
        Some(30)
    );
    assert!(
        Overrides::parse("--optimize-time soon").is_err(),
        "not seconds"
    );
    assert!(Overrides::parse("--optimize-time -1").is_err(), "negative");
}
