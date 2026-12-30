#!/usr/bin/env bash
# Build the export tool, the local Comparator entry point and Nanoda.
set -euo pipefail
cd "$(dirname "$0")/.."
root=$PWD
export ELAN_TOOLCHAIN=$(cat lean/lean-toolchain)
export LEAN_NUM_THREADS=2
unset LEAN_PATH
mkdir -p "${1:?Give a new directory for the checkers}"
cd "$1"
work=$PWD
# Source revisions are fixed so the kernel comparison is reproducible.
fetch_source() {
    local name="$1" revision="$2" url="$3"
    git init -q "$name"
    git -C "$name" remote add origin "$url"
    git -C "$name" fetch -q --depth 1 origin "$revision"
    git -C "$name" checkout -q --detach FETCH_HEAD
    test "$(git -C "$name" rev-parse HEAD)" = "$revision"
}
fetch_source lean4export 076e8e57707e813375e8f9da8bf989799ace9680 https://github.com/leanprover/lean4export.git
fetch_source comparator d03acab154d269c06e60e4de7e4cc85deebff94b https://github.com/leanprover/comparator.git
fetch_source nanoda_lib 7aa17cf6d5aca6a298db935f5a317076db2d1e25 https://github.com/ammkrn/nanoda_lib.git

# Compare two already-built NDJSON exports, using Comparator's verifyMatch.
cd comparator
mkdir -p .lake/packages
ln -s "$work/lean4export" .lake/packages/lean4export
sed '/^def main (args/,$d' Main.lean > JudgeFiles.lean
cat "$root/verification/Entry.lean.txt" >> JudgeFiles.lean
cat >> lakefile.toml <<'TOML'

[[lean_exe]]
name = "judgeFiles"
root = "JudgeFiles"
TOML
lake build lean4export judgeFiles
cd "$work/nanoda_lib"
cargo build --release --locked --jobs 2
