Runtime bytecode for the function-entry finder's tests (`crates/evm/tests/entries.rs`).

- `*.legacy.hex`: `solc --bin-runtime` (0.8.29)
- `*.opt.hex`: `solc --optimize --bin-runtime` (0.8.29)
- `*.viair.hex`: `solc --via-ir --optimize --bin-runtime` (0.8.29)
- `Small.v0426.hex`: solc 0.4.26 `--bin-runtime`, which extracts the selector with `DIV` instead of `SHR`
- `*.solar-gas.hex`, `*.solar-size.hex`: Solar (the local fork, 0.3.0-dev+commit.4a0c37f4)
  `-O gas` / `-O size --emit bin-runtime`
- `*.solar-runs.hex`: the same Solar, `-O gas --optimize-runs 999999 --emit bin-runtime`, the settings
  forge passes for `optimizer_runs = 999999`
- `*.selectors`: `solc --hashes`, sorted

Shapes covered: linear dispatch (`Small`), binary search (`Many` optimised), a value check before
dispatch when no function is payable (`NonPayable`), `receive` and `fallback` (`Fallbacks`), no functions
(`Empty`), and Solar's jump-table dispatch, the selector masked to a slot (`Table`, 40 functions,
`-O gas`), and Solar's `BYTE` table, where the slot picks a one-byte target out of a constant
(`Byte8` as `MOD 9`, `Byte16` as `AND 15`, `Many` as `MOD 13`, all `solar-runs`).
