#!/usr/bin/env bash
# Runs all of Audit.lean in 3 independent parts at the same time, each through ./check.sh (same memory caps: 5 GB a job, 12 GB together).
# Every `#print axioms` line is in exactly one part. Exit code 0 only if every result uses just the three standard axioms.
set -u
cd "$(dirname "$(readlink -f "$0")")" || exit 1
d=$(mktemp -d) || exit 1
trap 'rm -rf "$d"' EXIT
# the parts are not modules (no `module` header), so that they load the proofs of all imported modules
echo 'import MLC' > "$d/head"
grep '^#print axioms' Audit.lean > "$d/all"
total=$(wc -l < "$d/all")
pids=()
for i in 0 1 2; do
  { cat "$d/head"; awk -v i=$i 'NR % 3 == i' "$d/all"; } > "$d/part$i.lean"
  ./check.sh "$d/part$i.lean" > "$d/out$i" 2>&1 & pids+=($!)
done
bad=0
for p in "${pids[@]}"; do wait "$p" || bad=1; done
cat "$d"/out? > "${1:-/dev/null}"
clean=$(cat "$d"/out? | grep -c '\[propext, Classical.choice, Quot.sound\]')
grep -h error -A2 "$d"/out? | head -20
echo "clean: $clean of $total"
[ $bad -eq 0 ] && [ "$clean" -eq "$total" ]
