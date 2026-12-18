<!--
Thank you for your pull request. Please describe it below and go through the checklist.

Bug fixes and new features need tests. Contributors guide:
https://github.com/0xJasonn/ouroboros/blob/main/CONTRIBUTING.md
-->

<!-- ** Please select "Allow edits from maintainers" in the PR options ** -->

## Motivation

<!--
What problem does this solve? Link the issue if there is one. For a wrong verdict, name the
test and what it should have been.
-->

## Solution

<!--
Summarize the change and what a reviewer needs to understand it. For an engine change,
say how verdicts and speed moved on the tests you ran it on.
-->

## PR Checklist

- [ ] Added tests (a test that fails without the change)
- [ ] `cargo nextest run`, `cargo clippy --workspace --all-targets`, `cargo fmt --all` and `ast-grep scan` pass
- [ ] Updated documentation (`README.md`, `crates/forge/README.md`) where behaviour changed
- [ ] Breaking changes (flags, output format)
