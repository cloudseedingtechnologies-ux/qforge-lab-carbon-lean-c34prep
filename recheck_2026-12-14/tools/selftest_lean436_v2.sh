#!/bin/bash
# Self-test for lean436-check-v2.sh. Read-only on the fixtures; writes only under ./selftest_runs/<timestamp>.
set -u
HERE="$(cd "$(dirname "$0")" && pwd)"
V2="${V2:-$HERE/lean436-check-v2.sh}"
OLD="${OLD:-$HOME/projects/qforge-atlas/external/agent-access/bin/lean436-check.sh}"
ST="${ST:-$HERE/../selftest}"
RUN="$HERE/../selftest_runs/$(date +%Y%m%dT%H%M%S)"; mkdir -p "$RUN"
export CUDA_VISIBLE_DEVICES="" LEAN436_NUM_THREADS=2
fails=0
check() { # name expected_rc_zero(yes/no) file wrapper
  local name="$1" want_ok="$2" f="$3" wrap="$4"
  bash "$wrap" --out "$RUN/$name" "$f" > "$RUN/$name.out" 2>&1; local rc=$?
  local v2line; v2line=$(grep -E '^V2_EXPORT' "$RUN/$name.out" | tail -1)
  local eb; eb=$(echo "$v2line" | grep -oE 'export_bytes=[0-9]+' | cut -d= -f2)
  local ok=FAIL
  if [ "$want_ok" = yes ]; then
    [ $rc -eq 0 ] && grep -q LEAN_OK_NANODA_OK "$RUN/$name.out" && [ "${eb:-0}" -gt 1000 ] && ok=PASS
  else
    [ $rc -ne 0 ] && ok=PASS
  fi
  [ $ok = PASS ] || fails=$((fails+1))
  echo "$ok $name rc=$rc ${v2line:-$(grep -oE '^(LEAN_[A-Z_]+|NANODA_POS_FAIL)[^ ]*' "$RUN/$name.out" | tail -1)}"
}
check honest_nonnamespace_pass yes "$ST/honest_nonns_Carbon_Wave61.lean" "$V2"
check honest_namespace_pass yes "$ST/honest_ns_Carbon_Wave79.lean" "$V2"
check planted_error_fail no "$ST/planted_error_Carbon_Wave79.lean" "$V2"
# namespace-heavy file under the OLD wrapper: document that its export was empty while it reported OK
bash "$OLD" --out "$RUN/old_namespace" "$ST/honest_ns_Carbon_Wave79.lean" > "$RUN/old_namespace.out" 2>&1; orc=$?
oeb=$(find "$RUN/old_namespace" -name '*.export' -exec wc -c {} + | tail -1 | awk '{print $1}')
echo "INFO old_wrapper_on_namespace_file rc=$orc export_bytes=${oeb:-NA} verdict=$(grep -oE '^LEAN_[A-Z_]+' "$RUN/old_namespace.out" | tail -1)"
# cone checker unit tests
python3 -B "$HERE/lean436_export_cone_check_v2.py" "$ST/header_only.export" "$ST/req.txt" >/dev/null 2>&1; r1=$?
python3 -B "$HERE/lean436_export_cone_check_v2.py" "$ST/header_only.export" "$ST/req_missing.txt" >/dev/null 2>&1; r2=$?
if [ $r1 -ne 0 ]; then echo "PASS cone_checker_rejects_header_only_export rc=$r1"; else echo "FAIL cone_checker_rejects_header_only_export"; fails=$((fails+1)); fi
echo "cone_missing_case rc=$r2"
if [ $fails -eq 0 ]; then echo "SELFTEST_PASS"; exit 0; else echo "SELFTEST_FAIL fails=$fails"; exit 1; fi
