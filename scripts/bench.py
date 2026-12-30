#!/usr/bin/env -S uv run --no-project python -I
"""Benchmarks ouroboros on fixed cases.

    scripts/bench.py run [--base REV] [--change REV] [--cases REGEX] [--runs N] [--layouts N]
    scripts/bench.py compare [--commit REV] [--cases REGEX] [--runs N] [--layouts N]
    scripts/bench.py list

`run` compares two commits. Each is built once, in a detached worktree of its own under
`$OUROBOROS_WORK/bench/trees`, through `bench/link.py`, then relinked with shuffled sections
(`--layouts` seeds besides the default layout; symbolic cases run on the default alone). Every case
runs `--runs` times on each layout of each commit, pinned to one core, the two commits alternating.
The deciding number is the median of `instructions:u`; `cycles:u` is the second check; the spreads
between layouts and between runs say what noise looks like.

`compare` sets other engines beside one commit's: the concrete interpreter against evm2 (its stable
build and its nightly tail-call build) on the same calls, and the symbolic engine against Foundry's
(`forge test --symbolic`) with each tool's default solvers, with Bitwuzla alone, and with the same
race. Across tools instructions aren't like for like; cycles and wall time are what to compare, and
the verdicts beside them.

Concrete cases count only their batches (perf's control FIFOs, `crates/concrete/examples/bench_case/`).
Symbolic cases count the whole run, with each solver process counted on its own
(`bench/solver_count.c`), so the engine's count is the total minus the solvers'. Fuzz cases count the
whole `ouroboros fuzz` run of a fixed number of calls at seed 1, in the project the case names; their
verdicts include the states kept, so a change to what the campaign keeps reads as "verdicts differ",
and each run's peak RSS is recorded. Each invocation writes `runs.jsonl` and `table.md` to a
directory of its own under `$OUROBOROS_WORK/bench/`.

`OUROBOROS_WORK` names a working directory outside the repository: the built trees and
results go under its `bench/`, and the real-contract corpus and the Aave harness some cases
read are expected in it.
"""

import argparse
import datetime
import json
import os
import re
import shutil
import statistics
import subprocess
import sys
import tempfile
import time
from dataclasses import dataclass, field
from pathlib import Path

HERE = Path(__file__).resolve().parent
REPO = HERE.parent
# Unset, `main` stops before anything reads it.
WORK_ROOT = Path(os.environ.get("OUROBOROS_WORK", "")).expanduser()
WORK = WORK_ROOT / "bench"
TREES = WORK / "trees"
SANDBOX = Path.home() / "ouroboros-sandbox"
REAL_CORPUS = WORK_ROOT / "real-corpus" / "corpus-r1"
# The scfuzzbench Aave v4 harness (Recon-Fuzz/aave-v4-scfuzzbench, harness 459b020), built.
AAVE = WORK_ROOT / "stress" / "aave-v4"
CORE = "2"
# Symbolic tools race solvers in parallel; pinning them all to one core would serialize the race.
RACE_CORES = "2-5"
RUN_TIMEOUT = 600
BUILD_TIMEOUT = 3600
EVENTS = ["instructions:u", "cycles:u", "branch-misses:u", "cache-misses:u"]
SOLVERS = ["bitwuzla", "cvc5", "yices-smt2", "z3"]
# Bitwuzla only, with no wall-clock limits, so each query's work is the same from run to run.
SOLVER_FLAGS = ["--solver-race", "none", "--solver-timeout", "none", "--solver-threads", "1"]


def find_perf():
    """`$BENCH_PERF`, or the newest `linux-tools-*/perf`: Ubuntu's `/usr/bin/perf` is a wrapper that
    looks for tools built for the running kernel, and there are none for WSL2's, so it fails; the
    versioned directory changes with each linux-tools upgrade."""
    if found := os.environ.get("BENCH_PERF"):
        return found
    tools = sorted(
        Path("/usr/lib").glob("linux-tools-*/perf"), key=lambda p: [int(n) for n in re.findall(r"\d+", p.parent.name)]
    )
    return str(tools[-1]) if tools else "perf"


PERF = find_perf()
INSTRUCTION_THRESHOLD = 0.01
CYCLE_THRESHOLD = 0.05
# Above this 1-minute load average, other work shares the caches and the clock: the table says so.
BUSY_LOAD = 1.5
# What a commit may predate: the case runners, copied from this checkout into its tree.
RUNNER_FILES = [
    Path("crates/concrete/examples/bench_case/main.rs"),
    Path("crates/concrete/examples/bench_case/plan.rs"),
    Path("fuzz/evm2-bench/examples/bench_case_evm2.rs"),
]
OLD_RUNNER = Path("crates/concrete/examples/bench_case.rs")


@dataclass
class Case:
    name: str
    engine: str
    tier: str
    measures: str
    target: str = ""
    # Fuzz cases: the project, and the calls the campaign makes.
    root: Path | None = None
    calls: int = 0


def concrete(name, tier, measures):
    return Case(name, "concrete", tier, measures, name)


def symbolic(contract, tier, measures):
    return Case(f"symbolic/{contract}", "symbolic", tier, measures, contract)


def fuzz(name, root, contract, calls, tier, measures):
    return Case(f"fuzz/{name}", "fuzz", tier, measures, contract, root, calls)


def fuzz_args(case):
    """`ouroboros fuzz` on a fuzz case: one worker's campaign, seed 1, no shrinking."""
    if case.engine != "fuzz":
        return None
    calls = ["--calls", str(case.calls), "--seed", "1", "--shrink-limit", "0"]
    return ["fuzz", "--no-status", "--no-build", *calls, "--contract", case.target, "--root", "."]


CASES = [
    concrete("concrete/arith_10000", "micro", "arithmetic dispatch"),
    concrete("concrete/hash_mem_100", "micro", "KECCAK and memory"),
    concrete("concrete/sum_to_n_100", "micro", "jumps, the fast path"),
    concrete("concrete/erc20_transfer", "real", "storage and an ERC20 transfer"),
    concrete("concrete/vault_deposit_withdraw", "real", "calls between contracts"),
    concrete("real/univ2-optimize", "large", "real-corpus Uniswap V2 sequences"),
    concrete("real/solady-weth-optimize", "large", "real-corpus Solady WETH sequences"),
    concrete("real/oz-vault-optimize", "large", "real-corpus OpenZeppelin vault sequences"),
    symbolic("BadVaultTest", "micro", "a small stateful search"),
    symbolic("Test116", "real", "one deep FAIL, counterexample and replay"),
    symbolic("PopcountStorageTest", "real", "storage-heavy, mixed verdicts"),
    # `run` leaves Test115 (Solady sqrt) out: its proof needs the solver race; on Bitwuzla alone
    # with no timeout it ran past 900 s, where the race proves it in about 132 s (2026-11-09).
    symbolic("Test115", "large", "a nonlinear proof, solver-bound (compare only)"),
    fuzz("aave-v4-50k", AAVE, "CryticTester", 50_000, "large", "a Chimera campaign: deploys, coverage, checks"),
]
RACE_ONLY = {"symbolic/Test115"}


@dataclass
class Subject:
    """One thing measured: a commit's build, or a tool. `binaries` maps each layout to a binary."""

    label: str
    binaries: dict
    args: object  # Case -> argv after the binary, or None where the subject doesn't run the case
    window: bool  # counts only the case's batches, through perf's control FIFOs
    cores: str = CORE
    extra: dict = field(default_factory=dict)


def git(*args, cwd=REPO):
    return subprocess.run(["git", *args], cwd=cwd, check=True, capture_output=True, text=True).stdout.strip()


def capped(argv, timeout):
    """`argv` under the memory cap every build and run here gets."""
    return [
        "timeout",
        "-s",
        "KILL",
        str(timeout),
        "systemd-run",
        "--user",
        "--scope",
        "-q",
        "-p",
        "MemoryMax=16G",
        "-p",
        "MemorySwapMax=0",
        *argv,
    ]


def tree(sha):
    path = TREES / sha[:12]
    if not path.exists():
        TREES.mkdir(parents=True, exist_ok=True)
        git("worktree", "add", "--detach", str(path), sha)
    return path


def has(sha, path):
    probe = ["git", "cat-file", "-e", f"{sha}:{path}"]
    return subprocess.run(probe, cwd=REPO, stderr=subprocess.DEVNULL, check=False).returncode == 0


def borrow_runners(sha, path):
    """Copies the case runners `sha` predates into its tree; returns whether any were."""
    borrowed = False
    for runner in RUNNER_FILES:
        if not has(sha, runner):
            (path / runner).parent.mkdir(parents=True, exist_ok=True)
            shutil.copy2(REPO / runner, path / runner)
            borrowed = True
    if borrowed and (path / OLD_RUNNER).exists():
        (path / OLD_RUNNER).unlink()
    return borrowed


def cargo(argv, cwd, target, stash, binary, log, extra_env=None):
    env = {
        **os.environ,
        "CARGO_TARGET_DIR": str(target),
        # rustc infers the flavor from the linker's name, and doesn't know link.py's.
        "RUSTFLAGS": f"-C linker={HERE / 'bench' / 'link.py'} -C linker-flavor=gcc",
        "BENCH_LINK_STASH": str(stash),
        "BENCH_LINK_BINS": binary,
        **(extra_env or {}),
    }
    with open(log, "a") as out:
        subprocess.run(capped(argv, BUILD_TIMEOUT), cwd=cwd, env=env, check=True, stdout=out, stderr=out)


def build(sha, log, evm2=False):
    """Builds `sha`'s binaries through the stashing linker, and with `evm2` its evm2 runner on
    stable and on nightly with evm2's tail-call backend. Returns the tree, the stash directory of
    each binary, and whether the case runners came from this checkout."""
    path = tree(sha)
    borrowed = borrow_runners(sha, path)
    # Fat LTO in one unit, as `dist` ships, on any commit: `release` is thin LTO in 16 units
    # since it was made the everyday build, which costs 2.7% instructions over the cases.
    release = [
        "cargo",
        "build",
        "--release",
        "--config",
        'profile.release.lto = "fat"',
        "--config",
        "profile.release.codegen-units = 1",
    ]
    cargo(
        [*release, "-p", "ouroboros-forge", "--bin", "ouroboros"],
        path,
        path / "target",
        path / "link",
        "ouroboros",
        log,
    )
    concrete_runner = [*release, "-p", "ouroboros-concrete", "--example", "bench_case"]
    cargo(concrete_runner, path, path / "target", path / "link", "bench_case", log)
    stashes = {"ouroboros": path / "link" / "ouroboros", "bench_case": path / "link" / "bench_case"}
    if evm2:
        bench = path / "fuzz" / "evm2-bench"
        evm2_runner = [*release, "--example", "bench_case_evm2"]
        for name, extra in (
            ("evm2", None),
            ("evm2-tco", {"RUSTUP_TOOLCHAIN": "nightly", "EVM2_DISPATCH_BACKEND": "tco"}),
        ):
            stash = path / f"link-{name}"
            cargo(evm2_runner, bench, path / f"target-{name}", stash, "bench_case_evm2", log, extra)
            stashes[name] = stash / "bench_case_evm2"
    return path, stashes, borrowed


def relink(stash, out, name, layouts):
    """The binary for each layout: `default` as built, then one per shuffle seed. Seeds start at
    1: lld takes 0 to mean a random seed."""
    command = json.loads((stash / "command.json").read_text())
    out.mkdir(exist_ok=True)
    built = {}
    for layout in ["default", *(str(seed) for seed in range(1, layouts + 1))]:
        target = out / f"{name}.{layout}"
        args = list(command)
        args[args.index("-o") + 1] = str(target)
        if layout != "default":
            args.append(f"-Wl,--shuffle-sections=.text*={layout}")
        subprocess.run(["cc", *args], check=True)
        built[layout] = target
    return built


def solver_counter(directory):
    """The solver shim: `solver_count` compiled and linked under each solver's name."""
    shim = directory / "shim"
    shim.mkdir(exist_ok=True)
    binary = directory / "solver_count"
    source = HERE / "bench" / "solver_count.c"
    subprocess.run(["gcc", "-O2", "-Wall", "-Wextra", "-Werror", "-o", str(binary), str(source)], check=True)
    for name in SOLVERS:
        (shim / name).unlink(missing_ok=True)
        (shim / name).symlink_to(binary)
    return shim


def parse_perf(text):
    counts = {}
    for line in text.splitlines():
        fields = line.split(",")
        if len(fields) > 4 and fields[2] in EVENTS:
            if fields[0].startswith("<"):
                raise RuntimeError(f"perf couldn't count {fields[2]}: {line}")
            if fields[4] and float(fields[4]) < 100.0:
                raise RuntimeError(f"perf multiplexed {fields[2]} ({fields[4]}% of the time)")
            counts[fields[2]] = int(fields[0])
    return counts


OUROBOROS_VERDICT = re.compile(
    r"^\[(PASS|FAIL|VACUOUS|UNKNOWN|STUCK|BOUNDED|MISMATCH|ERROR|REVERT_ALL|NO_FAILURE|NOT_FOUND|MAX|ROUNDING)\] ([^(\s]+)"
)
STATES_KEPT = re.compile(r", (\d+) states kept,")
# A failure's reason can hold brackets (`args=[]`), so the name is the word before `(` after the last `] `.
FORGE_VERDICT = re.compile(r"^\[(PASS|FAIL)(?:: (.*))?\] (\w+)\(")


def verdicts(stdout):
    """Each test's verdict: ouroboros's as printed; forge's as PASS, FAIL (a counterexample) or
    INCOMPLETE (forge's own "incomplete symbolic execution" failures)."""
    found = {}
    for line in stdout.splitlines():
        if m := OUROBOROS_VERDICT.match(line):
            found[m.group(2)] = m.group(1)
        elif m := FORGE_VERDICT.match(line):
            reason = m.group(2) or ""
            found[m.group(3)] = "INCOMPLETE" if reason.startswith("incomplete") else m.group(1)
        if m := STATES_KEPT.search(line):
            found["(states kept)"] = m.group(1)
    return dict(sorted(found.items()))


def measure(subject, layout, case, scratch, shim):
    perf_out = scratch / "perf.csv"
    perf = [PERF, "stat", "-x", ",", "-o", str(perf_out), "-e", ",".join(EVENTS)]
    env = dict(os.environ)
    cwd = REPO
    solver_log = scratch / "solver.log"
    if subject.window:
        ctl, ack = scratch / "ctl", scratch / "ack"
        for fifo in (ctl, ack):
            fifo.unlink(missing_ok=True)
            os.mkfifo(fifo)
        perf += ["--delay=-1", f"--control=fifo:{ctl},{ack}"]
        env["BENCH_PERF_CTL"] = f"{ctl}:{ack}"
        env["REAL_CORPUS"] = str(REAL_CORPUS)
    else:
        solver_log.write_text("")
        env["BENCH_SOLVER_PATH"] = env["PATH"]
        env["PATH"] = f"{shim}:{env['PATH']}"
        env["BENCH_SOLVER_LOG"] = str(solver_log)
        cwd = case.root or SANDBOX
    binary = subject.binaries[layout]
    rss = scratch / "rss"
    timed = ["/usr/bin/time", "-o", str(rss), "-f", "%M"] if case.engine == "fuzz" else []
    argv = capped([*perf, *timed, "taskset", "-c", subject.cores, str(binary), *subject.args(case)], RUN_TIMEOUT)
    start = time.monotonic()
    done = subprocess.run(argv, cwd=cwd, env=env, capture_output=True, text=True, check=False)
    wall = time.monotonic() - start
    # A symbolic run exits 1 when a test fails; 137 is the timeout's kill.
    if done.returncode not in ((0,) if subject.window else (0, 1, 137)):
        raise RuntimeError(f"{subject.label} on {case.name} exited {done.returncode}: {done.stderr[-2000:]}")
    counts = parse_perf(perf_out.read_text()) if perf_out.exists() and done.returncode != 137 else {}
    result = {"wall": wall, "load": os.getloadavg()[0], "exit": done.returncode, **counts}
    if done.returncode == 137:
        result["timed_out"] = True
        return result
    if subject.window:
        result["engine_instructions"] = counts["instructions:u"]
        result["engine_cycles"] = counts["cycles:u"]
    else:
        solves = [line.split() for line in solver_log.read_text().splitlines()]
        result["solver_calls"] = {name: sum(1 for s in solves if s[0] == name) for name in {s[0] for s in solves}}
        result["solver_instructions"] = sum(int(s[1]) for s in solves)
        result["solver_cycles"] = sum(int(s[2]) for s in solves)
        result["engine_instructions"] = counts["instructions:u"] - result["solver_instructions"]
        result["engine_cycles"] = counts["cycles:u"] - result["solver_cycles"]
        result["verdicts"] = verdicts(done.stdout)
    if timed:
        result["peak_rss_kb"] = int(rss.read_text().split()[-1])
    return result


def relative_range(values):
    middle = statistics.median(values)
    return (max(values) - min(values)) / middle if middle else 0.0


def spread(values_by_layout):
    return relative_range([statistics.median(values) for values in values_by_layout.values()])


def stats(mine):
    """Medians and spreads of one subject's runs of one case."""
    done = [r for r in mine if not r.get("timed_out")]
    by_layout = {}
    for r in done:
        by_layout.setdefault(r["layout"], []).append(r)
    if not done:
        return {"timed_out": len(mine)}
    return {
        "instructions": statistics.median(r["engine_instructions"] for r in done),
        "cycles": statistics.median(r["engine_cycles"] for r in done),
        "total_cycles": statistics.median(r["cycles:u"] for r in done),
        "wall": statistics.median(r["wall"] for r in done),
        "solver": statistics.median(r.get("solver_instructions", 0) for r in done),
        "instruction_spread": max(
            spread({k: [r["engine_instructions"] for r in v] for k, v in by_layout.items()}),
            # Runs of one binary can differ too, where a case's work depends on timing.
            relative_range([r["engine_instructions"] for r in done]),
        ),
        "cycle_spread": spread({k: [r["engine_cycles"] for r in v] for k, v in by_layout.items()}),
        "wall_spread": relative_range([r["wall"] for r in done]),
        "verdicts": {json.dumps(r.get("verdicts"), sort_keys=True) for r in done},
        "peak_rss_kb": statistics.median(r["peak_rss_kb"] for r in done) if "peak_rss_kb" in done[0] else None,
        "timed_out": len(mine) - len(done),
    }


def call(b, c):
    delta = (c["instructions"] - b["instructions"]) / b["instructions"]
    cycles = (c["cycles"] - b["cycles"]) / b["cycles"]
    instruction_noise = max(b["instruction_spread"], c["instruction_spread"])
    cycle_noise = max(b["cycle_spread"], c["cycle_spread"])
    if b["verdicts"] != c["verdicts"] or len(b["verdicts"]) > 1:
        return delta, cycles, instruction_noise, cycle_noise, "verdicts differ: not comparable"
    if abs(delta) > INSTRUCTION_THRESHOLD and abs(delta) > instruction_noise:
        verdict = "gain" if delta < 0 else "regression"
        if abs(cycles) > CYCLE_THRESHOLD and abs(cycles) > cycle_noise and (cycles < 0) != (delta < 0):
            verdict += ", but cycles move the other way"
    elif abs(cycles) > CYCLE_THRESHOLD and abs(cycles) > cycle_noise:
        verdict = "cycles " + ("gain" if cycles < 0 else "regression") + " only"
    else:
        verdict = "no change"
    return delta, cycles, instruction_noise, cycle_noise, verdict


def footer(runs, borrowed):
    lines = []
    load = max(r["load"] for r in runs)
    if load > BUSY_LOAD:
        lines += [
            "",
            (
                f"**The machine was busy** (1-minute load up to {load:.1f}): cycles and wall time aren't "
                "trustworthy in this run; instructions still are."
            ),
        ]
    if borrowed:
        lines += ["", "The case runners came from this checkout for: " + ", ".join(s[:12] for s in borrowed) + "."]
    return lines


def ab_table(cases, runs, base, change, borrowed):
    lines = [
        f"# {change[:12]} against {base[:12]}",
        "",
        (
            f"`instructions:u` medians decide (threshold {INSTRUCTION_THRESHOLD:.0%}), `cycles:u` second "
            f"({CYCLE_THRESHOLD:.0%}); a change smaller than the spread between layouts or runs is noise. "
            "Symbolic rows count the engine alone, solvers apart."
        ),
        "",
        (
            "| Case | Tier | Base instructions | Change | Δ instructions | Instruction spread | Δ cycles "
            "| Cycle spread | Δ solver | Wall base / change | Call |"
        ),
        "| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |",
    ]
    for case in cases:
        b = stats([r for r in runs if r["case"] == case.name and r["subject"] == base])
        c = stats([r for r in runs if r["case"] == case.name and r["subject"] == change])
        delta, cycles, instruction_noise, cycle_noise, verdict = call(b, c)
        solver = (c["solver"] - b["solver"]) / b["solver"] if b["solver"] else 0.0
        lines.append(
            f"| {case.name} | {case.tier} | {b['instructions']:,.0f} | {c['instructions']:,.0f} | {delta:+.2%} | "
            f"{instruction_noise:.2%} | {cycles:+.2%} | {cycle_noise:.1%} | {solver:+.2%} | "
            f"{b['wall']:.2f} / {c['wall']:.2f} s | {verdict} |"
        )
    memory = []
    for case in cases:
        b = stats([r for r in runs if r["case"] == case.name and r["subject"] == base])
        c = stats([r for r in runs if r["case"] == case.name and r["subject"] == change])
        if b.get("peak_rss_kb") and c.get("peak_rss_kb"):
            change_rss = (c["peak_rss_kb"] - b["peak_rss_kb"]) / b["peak_rss_kb"]
            memory.append(
                f"- {case.name}: peak RSS {b['peak_rss_kb'] / 1024:,.0f} MB / {c['peak_rss_kb'] / 1024:,.0f} MB "
                f"({change_rss:+.1%}), medians"
            )
    if memory:
        memory = ["", "Memory, base / change:", *memory]
    return "\n".join(lines + memory + footer(runs, borrowed)) + "\n"


def tally(verdict_sets):
    """`FAIL×2 PASS×1`, or the distinct tallies when runs disagree."""
    tallies = []
    for encoded in sorted(verdict_sets):
        counts = {}
        for verdict in (json.loads(encoded) or {}).values():
            counts[verdict] = counts.get(verdict, 0) + 1
        tallies.append(" ".join(f"{v}×{n}" for v, n in sorted(counts.items())))
    return " / ".join(tallies)


def compare_table(cases, runs, subjects, sha, versions, borrowed):
    lines = [
        f"# Engines compared at {sha[:12]}",
        "",
        "Across tools instructions aren't like for like: compare cycles and wall time, with the verdicts.",
        "Concrete cases count only the batches, pinned to one core; symbolic cases count the whole run",
        f"(engine apart from solvers), pinned to cores {RACE_CORES} so races run in parallel.",
        "",
        "Versions: " + "; ".join(versions),
        "",
        (
            "| Case | Engine | Engine instructions | Engine cycles | Cycles vs first | Solver instructions | Wall "
            "| Wall spread | Verdicts |"
        ),
        "| --- | --- | --- | --- | --- | --- | --- | --- | --- |",
    ]
    for case in cases:
        first = None
        for subject in subjects:
            mine = [r for r in runs if r["case"] == case.name and r["subject"] == subject.label]
            if not mine:
                continue
            s = stats(mine)
            if "instructions" not in s:
                lines.append(
                    f"| {case.name} | {subject.label} | | | | | timed out ({RUN_TIMEOUT} s) ×{s['timed_out']} | | |"
                )
                continue
            first = first or s
            ratio = s["total_cycles"] / first["total_cycles"]
            timeouts = f", {s['timed_out']} timed out" if s["timed_out"] else ""
            lines.append(
                f"| {case.name} | {subject.label} | {s['instructions']:,.0f} | {s['cycles']:,.0f} | {ratio:.2f}× | "
                f"{s['solver']:,.0f} | {s['wall']:.2f} s | {s['wall_spread']:.1%} | {tally(s['verdicts'])}{timeouts} |"
            )
    detail = []
    for case in cases:
        if case.engine != "symbolic":
            continue
        per_subject = {}
        for subject in subjects:
            for r in runs:
                if r["case"] == case.name and r["subject"] == subject.label and r.get("verdicts"):
                    per_subject.setdefault(subject.label, r["verdicts"])
        tests = sorted({t for v in per_subject.values() for t in v})
        if not tests:
            continue
        labels = list(per_subject)
        detail += [
            "",
            f"### {case.name}",
            "",
            "| Test | " + " | ".join(labels) + " |",
            "| --- |" + " --- |" * len(labels),
        ]
        for test in tests:
            detail.append(f"| {test} | " + " | ".join(per_subject[label].get(test, "") for label in labels) + " |")
    return "\n".join(lines + footer(runs, borrowed) + detail) + "\n"


def output_dir(*parts):
    stamp = datetime.datetime.now(datetime.UTC).strftime("%Y%m%dT%H%M%SZ")
    out = WORK.joinpath(*parts) / stamp
    out.mkdir(parents=True)
    latest = out.parent / "latest"
    latest.unlink(missing_ok=True)
    latest.symlink_to(stamp)
    return out


def measure_all(subjects, cases, runs, out):
    """Runs every case on every subject and layout `runs` times, the subjects' order alternating."""
    records = []
    with tempfile.TemporaryDirectory(prefix="bench-") as tmp, open(out / "runs.jsonl", "w") as sink:
        scratch = Path(tmp)
        shim = solver_counter(scratch)
        for number in range(runs):
            order = subjects if number % 2 == 0 else subjects[::-1]
            for case in cases:
                for subject in order:
                    if subject.args(case) is None:
                        continue
                    for layout in subject.binaries:
                        result = measure(subject, layout, case, scratch, shim)
                        record = {
                            "case": case.name,
                            "subject": subject.label,
                            "layout": layout,
                            "run": number,
                            **result,
                        }
                        records.append(record)
                        sink.write(json.dumps(record) + "\n")
                        sink.flush()
                        shown = (
                            "timed out"
                            if result.get("timed_out")
                            else f"{result['engine_instructions']:,} instructions"
                        )
                        print(
                            f"run {number + 1}/{runs} {case.name} {subject.label} layout {layout}: "
                            f"{shown}, {result['wall']:.2f} s",
                            flush=True,
                        )
    return records


def pick(pattern, allowed):
    cases = [c for c in CASES if re.search(pattern, c.name) and allowed(c)]
    if not cases:
        sys.exit(f"no case matches {pattern!r}")
    return cases


def run(args):
    change = git("rev-parse", args.change)
    base = git("rev-parse", args.base or f"{change}^")
    cases = pick(args.cases, lambda c: c.name not in RACE_ONLY)
    out = output_dir(change[:12], f"vs-{base[:12]}")
    log = out / "build.log"
    subjects, borrowed = [], []
    for sha in (base, change):
        print(f"building {sha[:12]}", flush=True)
        path, stashes, was_borrowed = build(sha, log)
        if was_borrowed:
            borrowed.append(sha)
        concrete_bins = relink(stashes["bench_case"], path / "bins", "bench_case", args.layouts)
        symbolic_bins = relink(stashes["ouroboros"], path / "bins", "ouroboros", 0)
        fuzz_bins = relink(stashes["ouroboros"], path / "bins", "ouroboros-fuzz", args.layouts)
        subjects.append(Subject(sha, concrete_bins, lambda c: [c.target] if c.engine == "concrete" else None, True))
        subjects.append(
            Subject(
                sha,
                symbolic_bins,
                lambda c: (
                    ["--no-status", "--no-build", "--contract", c.target, *SOLVER_FLAGS]
                    if c.engine == "symbolic"
                    else None
                ),
                False,
            )
        )
        subjects.append(Subject(sha, fuzz_bins, fuzz_args, False))
    records = measure_all(subjects, cases, args.runs, out)
    report = ab_table(cases, records, base, change, borrowed)
    (out / "table.md").write_text(report)
    print(report)
    print(f"results in {out}")


def version(argv):
    found = shutil.which(argv[0])
    if not found:
        return f"{argv[0]} missing"
    done = subprocess.run([found, *argv[1:]], capture_output=True, text=True, check=False)
    return (done.stdout or done.stderr).strip().splitlines()[0]


def compare(args):
    sha = git("rev-parse", args.commit)
    cases = pick(args.cases, lambda c: True)
    out = output_dir(sha[:12], "compare")
    log = out / "build.log"
    print(f"building {sha[:12]} with evm2", flush=True)
    path, stashes, borrowed = build(sha, log, evm2=True)
    bins = path / "bins"
    workload = lambda c: c.target.removeprefix("concrete/") if c.target.startswith("concrete/") else None
    forge = Path(shutil.which("forge"))
    ours = relink(stashes["ouroboros"], bins, "ouroboros", 0)
    plain = ["--no-status", "--no-build", "--contract"]
    forge_test = ["test", "--symbolic", "--match-contract"]
    symbolic_only = lambda build_args: lambda c: build_args(c) if c.engine == "symbolic" else None
    subjects = [
        Subject(
            "ouroboros",
            relink(stashes["bench_case"], bins, "bench_case", args.layouts),
            lambda c: [c.target] if c.engine == "concrete" else None,
            True,
        ),
        Subject(
            "evm2 stable",
            relink(stashes["evm2"], bins, "bench_case_evm2", args.layouts),
            lambda c: [f"evm2/{workload(c)}"] if workload(c) else None,
            True,
        ),
        Subject(
            "evm2 nightly tail calls",
            relink(stashes["evm2-tco"], bins, "bench_case_evm2-tco", args.layouts),
            lambda c: [f"evm2/{workload(c)}"] if workload(c) else None,
            True,
        ),
        Subject("ouroboros (race)", ours, symbolic_only(lambda c: [*plain, c.target]), False, RACE_CORES),
        Subject(
            "ouroboros (Bitwuzla)",
            ours,
            symbolic_only(lambda c: None if c.name in RACE_ONLY else [*plain, c.target, *SOLVER_FLAGS]),
            False,
            RACE_CORES,
        ),
        Subject(
            "forge (z3, default)",
            {"default": forge},
            symbolic_only(lambda c: [*forge_test, f"^{c.target}$"]),
            False,
            RACE_CORES,
        ),
        Subject(
            "forge (Bitwuzla)",
            {"default": forge},
            symbolic_only(lambda c: [*forge_test, f"^{c.target}$", "--symbolic-solver", "bitwuzla"]),
            False,
            RACE_CORES,
        ),
        Subject(
            "forge (race: Bitwuzla, cvc5, Yices)",
            {"default": forge},
            symbolic_only(
                lambda c: [*forge_test, f"^{c.target}$", "--symbolic-solver-portfolio", "bitwuzla,cvc5,yices"]
            ),
            False,
            RACE_CORES,
        ),
    ]
    versions = [
        f"ouroboros {sha[:12]}",
        "evm2 1.0.0 (fuzz/evm2-bench), nightly " + version(["rustc", "+nightly", "--version"]),
        version(["forge", "--version"]),
        *(version([solver, "--version"]) for solver in SOLVERS),
    ]
    # forge checks its build before testing; build once so every run finds it current.
    subprocess.run(["forge", "build"], cwd=SANDBOX, check=True, capture_output=True)
    records = measure_all(subjects, cases, args.runs, out)
    report = compare_table(cases, records, subjects, sha, versions, [sha] if borrowed else [])
    (out / "table.md").write_text(report)
    print(report)
    print(f"results in {out}")


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    commands = parser.add_subparsers(dest="command", required=True)
    ab = commands.add_parser("run", help="compare two commits")
    ab.add_argument("--base", help="baseline commit (default: the change's parent)")
    ab.add_argument("--change", default="HEAD", help="commit to measure (default: HEAD)")
    ab.add_argument("--cases", default=".", help="regex over case names")
    ab.add_argument("--runs", type=int, default=5)
    ab.add_argument("--layouts", type=int, default=3, help="shuffled layouts besides the default")
    other = commands.add_parser("compare", help="compare engines at one commit")
    other.add_argument("--commit", default="HEAD")
    other.add_argument("--cases", default=".", help="regex over case names")
    other.add_argument("--runs", type=int, default=5)
    other.add_argument("--layouts", type=int, default=3, help="shuffled layouts besides the default")
    commands.add_parser("list", help="print the cases")
    args = parser.parse_args()
    if args.command != "list" and not os.environ.get("OUROBOROS_WORK"):
        sys.exit("bench.py: set OUROBOROS_WORK to the directory for benchmark trees, results and corpora")
    if args.command == "list":
        for case in CASES:
            print(f"{case.name:34} {case.engine:9} {case.tier:6} {case.measures}")
    elif args.command == "run":
        run(args)
    else:
        compare(args)


if __name__ == "__main__":
    main()
