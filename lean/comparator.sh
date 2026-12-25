#!/usr/bin/env bash
# `lake comparator` under the memory cap of check.sh. Usage: ./comparator.sh [options of lake comparator]; default configuration: comparator.json (Lean's kernel); --config comparator-checkers.json adds nanoda and con-ron
# Runs alone: takes the build lock and all three slots of check.sh. Limit for the job: MLC_MEM (default 10G, allowed by the user on 2026-12-23); lowest priority.
set -u
export PATH="$(cd "$(dirname "$0")" && lake env printenv LEAN_SYSROOT)/bin:$PATH"   # nanoda_bin, con-ron
cd "$(dirname "$(readlink -f "$0")")" || exit 2
systemctl --user set-property --runtime mlc-lean.slice MemoryMax=12G MemorySwapMax=0 || { echo "no memory cap available, refusing to run"; exit 2; }
# the export (2.6 GB) must not lie in /tmp, which is RAM on many systems and counts against the limit
export TMPDIR="${MLC_TMP:-$HOME/.cache/mlc-comparator}"; mkdir -p "$TMPDIR"; trap 'rm -f "$TMPDIR"/tmp.*' EXIT
dir="${XDG_RUNTIME_DIR:-/tmp}/mlc-lean-slots"; mkdir -p "$dir"
exec 8>"$dir/build"; flock 8
exec 5>"$dir/1" 6>"$dir/2" 7>"$dir/3"; flock 5; flock 6; flock 7
systemd-run --user --scope --quiet --collect --slice=mlc-lean.slice -p MemoryMax="${MLC_MEM:-10G}" -p MemorySwapMax=0 nice -n 19 ionice -c3 env LEAN_NUM_THREADS=2 lake comparator "$@"
code=$?; [ $code -eq 137 ] && echo "KILLED: memory cap reached"
exit $code
