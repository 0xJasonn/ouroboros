#!/usr/bin/env -S uv run --no-project python -I
"""The linker bench.py builds with (`-C linker=`): links as `cc` would, and for each binary
named in $BENCH_LINK_BINS also saves the command and copies of the objects rustc deletes after
linking, under $BENCH_LINK_STASH/<binary>/, so bench.py can relink it with shuffled sections
instead of rebuilding with LTO once per layout."""

import json
import os
import shutil
import subprocess
import sys
from pathlib import Path


def expand(args):
    """Inlines rustc's response files (`@path`, one argument per line, `\\` escapes)."""
    out = []
    for arg in args:
        if not arg.startswith("@"):
            out.append(arg)
            continue
        for line in Path(arg[1:]).read_text().splitlines():
            unescaped, escape = [], False
            for char in line:
                if escape:
                    unescaped.append(char)
                    escape = False
                elif char == "\\":
                    escape = True
                else:
                    unescaped.append(char)
            out.append("".join(unescaped))
    return out


def binary_name(args):
    """The output's name without the hash cargo adds to it in `deps/`."""
    output = Path(args[args.index("-o") + 1])
    return output.name.rsplit("-", 1)[0]


def stash(args, directory):
    """Copies the objects rustc removes once the link is done and returns the command with
    paths to the copies."""
    if directory.exists():
        shutil.rmtree(directory)
    directory.mkdir(parents=True)
    saved = []
    for index, arg in enumerate(args):
        path = Path(arg)
        temporary = arg.endswith(".o") or any(part.startswith("rustc") for part in path.parent.parts)
        if temporary and path.is_file():
            copy = directory / f"{index}-{path.name}"
            shutil.copy2(path, copy)
            saved.append(str(copy))
        else:
            saved.append(arg)
    (directory / "command.json").write_text(json.dumps(saved))


def main():
    args = expand(sys.argv[1:])
    if "-o" in args:
        wanted = os.environ.get("BENCH_LINK_BINS", "").split(",")
        name = binary_name(args)
        if name in wanted:
            stash(args, Path(os.environ["BENCH_LINK_STASH"]) / name)
    sys.exit(subprocess.run(["cc", *args], check=False).returncode)


if __name__ == "__main__":
    main()
