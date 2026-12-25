#!/usr/bin/env bash
# Re-verify the prebuilt Tau Ceti modules that are not yet listed in vendor/verified.txt with Lean's kernel, one at a time, under the memory cap.
# If the checker fails, the module is compiled from source instead (check.sh).
cd "$(dirname "$(readlink -f "$0")")/.." || exit 1
dir="${XDG_RUNTIME_DIR:-/tmp}/mlc-lean-slots"; mkdir -p "$dir"; v=vendor/verified.txt; ok=0; src=0; bad=0
while read -r m; do
  exec 9>"$dir/3"; flock 9
  systemd-run --user --scope --quiet --collect --slice=mlc-lean.slice -p MemoryMax=5G -p MemorySwapMax=0 env LEAN_NUM_THREADS=2 timeout 300 lake env leanchecker "$m" >/dev/null 2>&1 </dev/null; c=$?
  exec 9>&-
  if [ $c -eq 0 ]; then ok=$((ok+1)); echo "$m" >> $v
  elif ./check.sh ".lake/packages/TauCeti/$(echo "$m" | tr . /).lean" >/dev/null 2>&1 </dev/null; then src=$((src+1)); echo "$m" >> $v; echo "checker code $c, compiles from source: $m"
  else bad=$((bad+1)); echo "NOT VERIFIED: $m"; fi
done < <(find .lake/packages/TauCeti/.lake/build/lib/lean/TauCeti -name '*.olean' | sed 's|.lake/packages/TauCeti/.lake/build/lib/lean/||; s|\.olean$||; s|/|.|g' | sort | comm -23 - <(sort $v))
echo "checked: $ok, from source: $src, not verified: $bad, verified in all: $(sort -u $v | wc -l)"
