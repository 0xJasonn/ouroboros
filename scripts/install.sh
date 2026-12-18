#!/usr/bin/env bash
# Installs ouroboros from this checkout: the SMT solvers it runs, at the versions it is tested
# with, then the `ouroboros` binary, all into one directory (default ~/.local/bin).
#
#   scripts/install.sh [--prefix DIR] [--no-solvers] [--no-build]
#
# Rust is checked, not installed (rustup.rs does that). Without forge, Foundry is installed with
# foundryup, its latest release, into foundryup's own directory. Each solver archive is downloaded from its project's GitHub release and checked
# against the SHA-256 recorded here before anything is unpacked. A solver already in the
# directory at the pinned version is left alone, so rerunning the script only rebuilds.
set -euo pipefail

BITWUZLA_VERSION=0.9.1
CVC5_VERSION=1.4.2
YICES_VERSION=2.7.0
prefix="$HOME/.local/bin"
solvers=1
build=1
while [ $# -gt 0 ]; do
    case "$1" in
        --prefix) prefix="${2:?--prefix needs a directory}"; shift 2 ;;
        --no-solvers) solvers=0; shift ;;
        --no-build) build=0; shift ;;
        -h | --help) sed -n '2,10p' "$0" | sed 's/^# \{0,1\}//'; exit 0 ;;
        *) echo "unknown option: $1 (see --help)" >&2; exit 2 ;;
    esac
done

root="$(cd "$(dirname "$0")/.." && pwd)"
say() { printf '==> %s\n' "$*"; }
die() { printf 'error: %s\n' "$*" >&2; exit 1; }
need() { command -v "$1" > /dev/null || die "$1 is required: $2"; }

# --- Platform ---------------------------------------------------------------------------

case "$(uname -s)-$(uname -m)" in
    Linux-x86_64) platform=linux-x86_64 ;;
    Linux-aarch64 | Linux-arm64) platform=linux-arm64 ;;
    Darwin-arm64) platform=macos-arm64 ;;
    Darwin-x86_64) platform=macos-x86_64 ;;
    *) die "unsupported platform $(uname -s) $(uname -m): Linux and macOS on x86_64 or arm64" ;;
esac

if command -v sha256sum > /dev/null; then
    sha256() { sha256sum "$1" | cut -d' ' -f1; }
elif command -v shasum > /dev/null; then
    sha256() { shasum -a 256 "$1" | cut -d' ' -f1; }
else
    die "sha256sum or shasum is required to check the downloads"
fi

# --- Prerequisites ----------------------------------------------------------------------

need git "install it with your package manager"
need cargo "install Rust from https://rustup.rs, then open a new shell"
if [ "$solvers" = 1 ]; then
    need curl "install it with your package manager"
    need unzip "install it with your package manager"
    need tar "install it with your package manager"
fi

mkdir -p "$prefix"
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT

# --- Foundry ----------------------------------------------------------------------------

# Where foundryup puts itself and forge.
foundry_bin="${FOUNDRY_DIR:-${XDG_CONFIG_HOME:-$HOME}/.foundry}/bin"
installed_foundry=0
if ! command -v forge > /dev/null; then
    export PATH="$foundry_bin:$PATH"
    if ! command -v foundryup > /dev/null; then
        need curl "install it with your package manager"
        say "installing foundryup (https://foundry.paradigm.xyz, as in Foundry's README)"
        curl -fsSL --proto '=https' --tlsv1.2 --retry 3 -o "$tmp/foundryup-init.sh" \
            https://foundry.paradigm.xyz \
            || die "downloading foundryup's installer failed"
        sh "$tmp/foundryup-init.sh" --yes
    fi
    say "installing Foundry with foundryup"
    foundryup
    need forge "foundryup didn't install it into $foundry_bin"
    installed_foundry=1
fi

# --- Solvers ----------------------------------------------------------------------------

# fetch NAME URL SHA256: downloads URL into the scratch directory and checks its hash.
fetch() {
    local file="$tmp/$1"
    curl -fsSL --retry 3 -o "$file" "$2" || die "downloading $2 failed"
    local got
    got="$(sha256 "$file")"
    [ "$got" = "$3" ] || die "$2: SHA-256 $got, expected $3"
    printf '%s' "$file"
}

# current NAME VERSION: whether the prefix already holds NAME reporting VERSION.
current() {
    [ -x "$prefix/$1" ] || return 1
    local reported
    reported="$("$prefix/$1" --version 2> /dev/null || true)"
    [[ "${reported%%$'\n'*}" == *"$2"* ]]
}

install_bitwuzla() {
    if current bitwuzla "$BITWUZLA_VERSION"; then
        say "bitwuzla $BITWUZLA_VERSION already installed"
        return
    fi
    local asset sum
    case "$platform" in
        linux-x86_64) asset=Bitwuzla-Linux-x86_64-static sum=057f1546ae2068df57beb178f3eeab1678f0e5f0c378787a05b7bb294617c9c6 ;;
        linux-arm64) asset=Bitwuzla-Linux-arm64-static sum=f2e9f77b5f5c5d6a7bbb2c0fbea096952f61f9fd5d387f0a06fd235f2ec0d3a1 ;;
        macos-arm64) asset=Bitwuzla-macOS-arm64-static sum=86a6fb1af2b7cdaf3f7807662ab679088113bbf3e55d243597f98d826bcb7511 ;;
        macos-x86_64) die "Bitwuzla $BITWUZLA_VERSION has no release build for Intel macOS: build it from source (https://bitwuzla.github.io/docs/install.html) into $prefix, then rerun" ;;
    esac
    say "installing bitwuzla $BITWUZLA_VERSION"
    local zip
    zip="$(fetch "$asset.zip" "https://github.com/bitwuzla/bitwuzla/releases/download/$BITWUZLA_VERSION/$asset.zip" "$sum")"
    unzip -q -o "$zip" -d "$tmp"
    install -m 755 "$tmp/$asset/bin/bitwuzla" "$prefix/bitwuzla"
}

install_cvc5() {
    if current cvc5 "cvc5 $CVC5_VERSION"; then
        say "cvc5 $CVC5_VERSION already installed"
        return
    fi
    local asset sum
    case "$platform" in
        linux-x86_64) asset=cvc5-Linux-x86_64-static sum=7eb18f8c814c36a46c5a7d003983e9cfbc4b0a9828d6dd596239291bd4cc61d8 ;;
        linux-arm64) asset=cvc5-Linux-arm64-static sum=765ebee59d9e5efccb60a445fa66fbddfb07a8de9fe7a5b6d128e5c2aafec974 ;;
        macos-arm64) asset=cvc5-macOS-arm64-static sum=24397f7d022e755876ca836193d4c5f9c1d4326f0f6c01f7d7fc1ddd6bc5096c ;;
        macos-x86_64) asset=cvc5-macOS-x86_64-static sum=f2bbbfe089c77c4a676dd05f262eee86b9718c32374c424138c416024ff42477 ;;
    esac
    say "installing cvc5 $CVC5_VERSION"
    local zip
    zip="$(fetch "$asset.zip" "https://github.com/cvc5/cvc5/releases/download/cvc5-$CVC5_VERSION/$asset.zip" "$sum")"
    unzip -q -o "$zip" -d "$tmp"
    install -m 755 "$tmp/$asset/bin/cvc5" "$prefix/cvc5"
}

install_yices() {
    if current yices-smt2 "Yices $YICES_VERSION"; then
        say "yices-smt2 $YICES_VERSION already installed"
        return
    fi
    local asset sum
    case "$platform" in
        linux-x86_64) asset=yices-$YICES_VERSION-x86_64-pc-linux-gnu-static-gmp sum=49566b6f817692820538df78fe406878400d79810631c9372b2495bc81d3e00a ;;
        macos-arm64) asset=yices-$YICES_VERSION-arm-apple-darwin24.5.0-static-gmp sum=5682fedf13add7818e8d05796b9133e67844fce2bb72fd1ecc75dcb73167c7ac ;;
        macos-x86_64) asset=yices-$YICES_VERSION-x86_64-apple-darwin21.6.0-static-gmp sum=dff40838ae5674abed2c08c383d702c1358ad64627c15799d2a15e67d1b4495a ;;
        linux-arm64)
            say "warning: Yices $YICES_VERSION has no release build for Linux arm64; skipped (ouroboros races Bitwuzla and cvc5 without it)"
            return
            ;;
    esac
    say "installing yices-smt2 $YICES_VERSION"
    local archive
    archive="$(fetch "$asset.tar.gz" "https://github.com/SRI-CSL/yices2/releases/download/yices-$YICES_VERSION/$asset.tar.gz" "$sum")"
    tar -xzf "$archive" -C "$tmp" 2> /dev/null
    install -m 755 "$tmp/yices-$YICES_VERSION/bin/yices-smt2" "$prefix/yices-smt2"
}

if [ "$solvers" = 1 ]; then
    install_bitwuzla
    install_cvc5
    install_yices
fi

# --- ouroboros --------------------------------------------------------------------------

if [ "$build" = 1 ]; then
    say "building ouroboros (the first build takes several minutes and downloads Z3)"
    (cd "$root" && cargo build --locked --profile dist -p ouroboros-forge)
    install -m 755 "$root/target/dist/ouroboros" "$prefix/ouroboros"
    say "installed $prefix/ouroboros"
fi

# --- Check ------------------------------------------------------------------------------

case ":$PATH:" in
    *":$prefix:"*) ;;
    *) say "warning: $prefix isn't on PATH; add it, e.g. export PATH=\"$prefix:\$PATH\"" ;;
esac
if [ "$installed_foundry" = 1 ]; then
    say "Foundry is in $foundry_bin; add it to PATH in your shell's profile, e.g. export PATH=\"$foundry_bin:\$PATH\""
fi
for tool in bitwuzla cvc5 yices-smt2; do
    found="$(command -v "$tool" || true)"
    if [ -n "$found" ] && [ -x "$prefix/$tool" ] && [ "$found" != "$prefix/$tool" ]; then
        say "warning: $found comes before $prefix/$tool on PATH"
    fi
done
say "done:"
printf '    %-11s %s\n' forge "$(forge --version | head -n1)"
for tool in bitwuzla cvc5 yices-smt2 ouroboros; do
    if [ -x "$prefix/$tool" ]; then
        case "$tool" in
            ouroboros) printf '    %-11s %s\n' "$tool" "$(git -C "$root" describe --always --dirty)" ;;
            *) printf '    %-11s %s\n' "$tool" "$("$prefix/$tool" --version 2> /dev/null | head -n1)" ;;
        esac
    fi
done
