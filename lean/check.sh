#!/usr/bin/env bash
# Memory-capped Lean. Usage:  ./check.sh MLC/File.lean     check one file
#                             ./check.sh --build [targets]  capped `lake build`
# At most 3 Lean jobs run at once (others wait). Each job may use 5 GB (kernel limit; `lean -M` miscounts mapped files). All jobs together live in the
# systemd slice mlc-lean.slice with a hard 12 GB limit and no swap: past it the kernel kills a Lean job,
# never other programs.
set -u
cd "$(dirname "$(readlink -f "$0")")" || exit 1
run() { systemd-run --user --scope --quiet --collect --slice=mlc-lean.slice -p MemoryMax=5G -p MemorySwapMax=0 "$@"; }
systemctl --user set-property --runtime mlc-lean.slice MemoryMax=12G MemorySwapMax=0 || { echo "no memory cap available, refusing to run"; exit 1; }
dir="${XDG_RUNTIME_DIR:-/tmp}/mlc-lean-slots"; mkdir -p "$dir"
# Two `lake build` at once damage each other's files: one build at a time, the others wait here.
if [ "${1:-}" = "--build" ]; then exec 8>"$dir/build"; flock 8; fi
while :; do
  for i in 1 2 3; do
    exec 9>"$dir/$i"
    if flock -n 9; then
      if [ "${1:-}" = "--build" ]; then shift; run env LEAN_NUM_THREADS=2 lake build "$@"
      else run lake env lean -D autoImplicit=false -j 2 "$@"; fi
      code=$?
      [ $code -eq 137 ] && echo "KILLED: memory cap reached; make the proof cheaper or split the lemma"
      exit $code
    fi
  done
  sleep 1
done
