# Contributing to ouroboros

Thanks for your interest in improving ouroboros. Bug reports are as valuable as code: a
property ouroboros passes that another tool breaks is the most useful thing you can send.

## Reporting a bug or asking for a feature

Open an issue with the bug report or feature request form. Every issue starts with the
`T-needs-triage` label until the maintainer has looked at it. For a bug, the form asks for
the command, the full output, the ouroboros commit and the tool versions; a minimal Foundry
project that shows the problem helps most.

Please report security problems in ouroboros itself privately, through GitHub's
[private vulnerability reporting](https://github.com/0xJasonn/ouroboros/security/advisories/new),
rather than in a public issue.

## Submitting a pull request

1. Open an issue first for anything larger than a small fix, so the approach can be agreed
   before you write it.
2. Fork the repository and branch from `main`.
3. Make the change, with a test that fails without it (see [Tests](#tests)).
4. Run the checks below; all of them must pass with zero warnings.
5. Open the pull request, fill in the template, and select "Allow edits from maintainers".

Every pull request is reviewed by the maintainer before it is merged; `main` can't be
changed without that review.

## Checks

```sh
cargo build --workspace
cargo nextest run --workspace --exclude ouroboros-forge   # every crate but the CLI's
cargo nextest run -p ouroboros-forge                      # the CLI's Solidity fixtures
cargo clippy --workspace --all-targets
cargo fmt --all
cargo doc --workspace --no-deps
ast-grep scan
cargo deny --locked check                                 # after a dependency change
```

The forge fixture tests grow `target/tmp` to about 40 GB: run the two `nextest` steps
separately and clear `target/tmp` between them. They need Foundry and the solvers that
`scripts/install.sh` installs.

## Tests

- Every behaviour change gets a test, and every error path the code handles gets one that
  triggers it.
- A new verdict on a Solidity test belongs in a fixture: a test contract under
  `crates/forge/tests/fixtures/basic/test/`, with its verdict asserted in
  `crates/forge/tests/fixture.rs`.
- The concrete interpreter follows evm2, the EVM forge runs; its differential tests
  (`crates/concrete/tests/differential.rs`) compare the two.
- Commit any `*.proptest-regressions` files the tests write.

## Code style

[`AGENTS.md`](AGENTS.md) holds the codebase's conventions, and
[`crates/evm/AGENTS.md`](crates/evm/AGENTS.md) the engine's invariants; read the second
before changing `crates/evm`, `crates/expr`, `crates/branch`, `crates/arith` or
`crates/smt`. Mechanical rules are enforced by clippy, rustfmt and `ast-grep scan`.

## Commit messages

An imperative sentence saying what changed, with no prefix and no trailing period. For a
bug fix or a performance change, add a body saying what was wrong and why the change fixes
it, with measurements for performance.

## License

Unless you explicitly state otherwise, any contribution intentionally submitted for
inclusion in ouroboros by you, as defined in the Apache-2.0 license, shall be dual licensed
under the MIT and Apache-2.0 licenses, without any additional terms or conditions.
