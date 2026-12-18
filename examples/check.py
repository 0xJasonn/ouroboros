"""Runs ouroboros over the examples and compares each test's verdict with expected.tsv.

Usage: uv run python -I examples/check.py [--ouroboros PATH]

Exits 0 when every test in expected.tsv got its verdict and no other test ran, 1 otherwise.
"""

import argparse
import re
import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
RUNNING = re.compile(r"^Running (\S+):(\w+)$")
VERDICT = re.compile(r"^\[([A-Z_]+)\] (\w+)\(")


def expected() -> dict[tuple[str, str], str]:
    rows = {}
    for line in (HERE / "expected.tsv").read_text().splitlines():
        if not line or line.startswith("#"):
            continue
        contract, test, verdict = line.split("\t")
        rows[(contract, test)] = verdict
    return rows


def actual(binary: str) -> dict[tuple[str, str], str]:
    run = subprocess.run(
        [binary, "--root", str(HERE), "--no-status"],
        capture_output=True,
        text=True,
        check=False,
    )
    if run.returncode not in (0, 1):
        sys.exit(f"ouroboros failed with status {run.returncode}:\n{run.stderr}")
    rows = {}
    contract = None
    for line in run.stdout.splitlines():
        if m := RUNNING.match(line):
            contract = m.group(2)
        elif (m := VERDICT.match(line)) and contract:
            rows[(contract, m.group(2))] = m.group(1)
    return rows


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--ouroboros", default="ouroboros", help="the binary to run")
    args = parser.parse_args()
    want, got = expected(), actual(args.ouroboros)
    problems = []
    for key, verdict in sorted(want.items()):
        if key not in got:
            problems.append(f"{key[0]}.{key[1]}: expected {verdict}, did not run")
        elif got[key] != verdict:
            problems.append(f"{key[0]}.{key[1]}: expected {verdict}, got {got[key]}")
    problems += [
        f"{c}.{t}: ran ({v}) but is not in expected.tsv" for (c, t), v in sorted(got.items()) if (c, t) not in want
    ]
    for problem in problems:
        print(problem)
    matched = sum(1 for key, verdict in want.items() if got.get(key) == verdict)
    print(f"{matched} of {len(want)} verdicts as expected")
    sys.exit(1 if problems else 0)


if __name__ == "__main__":
    main()
