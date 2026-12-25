#!/usr/bin/env bash
# Replay our own and the ported modules with Lean's kernel (leanchecker), under the memory cap. Usage: recheck-own.sh K N OUT (part K of N, K = 0..N-1)
cd "$(dirname "$(readlink -f "$0")")" || exit 1
k=$1; n=$2; out=$3; : > "$out"; ok=0; bad=0; i=0
dir="${XDG_RUNTIME_DIR:-/tmp}/mlc-lean-slots"; mkdir -p "$dir"
while read -r m; do
  if [ $((i % n)) -eq "$k" ]; then
    exec 9>"$dir/$((k+1))"; flock 9
    systemd-run --user --scope --quiet --collect --slice=mlc-lean.slice -p MemoryMax=5G -p MemorySwapMax=0 env LEAN_NUM_THREADS=2 timeout 900 lake env leanchecker "$m" >>"$out" 2>&1 </dev/null; c=$?
    exec 9>&-
    if [ $c -eq 0 ]; then ok=$((ok+1)); else bad=$((bad+1)); echo "FAILED ($c): $m" | tee -a "$out"; fi
  fi
  i=$((i+1))
done < <(cat "${LIST:?}")
echo "part $k: $ok replayed, $bad failed" | tee -a "$out"
