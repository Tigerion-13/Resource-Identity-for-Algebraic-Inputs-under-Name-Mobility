#!/usr/bin/env bash
# Release-only runner. Original .thy and ROOT files are not edited.
set -euo pipefail
BASE=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)
cd "$BASE"
mode=all; clean=1; plan=0
for arg in "$@"; do
  case "$arg" in
    --all) mode=all;; --core) mode=core;; --with-diagnostics) mode=diagnostics;;
    --clean) clean=1;; --incremental) clean=0;; --plan) plan=1;;
    *) echo "Usage: bash build.sh [--all|--core|--with-diagnostics] [--clean|--incremental] [--plan]" >&2; exit 2;;
  esac
done
sessions_file=verification/release_sessions.txt
[[ "$mode" != core ]] || sessions_file=verification/core_sessions.txt
mapfile -t sessions < "$sessions_file"
if [[ "$mode" == diagnostics ]]; then mapfile -t diag < verification/diagnostic_sessions.txt; sessions+=("${diag[@]}"); fi
if [[ $plan == 1 ]]; then bash verify.sh; printf 'Selected sessions (%s):\n' "${#sessions[@]}"; printf '%s\n' "${sessions[@]}"; exit 0; fi
ISABELLE=${ISABELLE:-isabelle}; THREADS=${THREADS:-2}; AFP_MODE=${AFP_MODE:-explicit}
[[ "$THREADS" =~ ^[1-9][0-9]*$ ]] || { echo 'THREADS must be a positive integer' >&2; exit 2; }
command -v "$ISABELLE" >/dev/null || { echo 'Isabelle2026 executable not found; no build attempted' >&2; exit 2; }
: "${AFP_DIR:?Set AFP_DIR to the matching AFP thys directory}"
AFP_DIR=$(cd -- "$AFP_DIR" && pwd)
log_parent=${LOG_DIR:-"$(dirname "$BASE")/ri-v3-replay"}; mkdir -p -- "$log_parent"; log_parent=$(cd -- "$log_parent" && pwd)
case "$log_parent/" in "$BASE/"*) echo 'LOG_DIR must be outside the release root' >&2; exit 2;; esac
OUT=$(mktemp -d "$log_parent/run.XXXXXXXX"); echo "Evidence: $OUT"
finish() {
  rc=$?; trap - EXIT
  bash verify.sh --afp-dir "$AFP_DIR" > "$OUT/after.log" 2>&1 || rc=5
  cp SHA256SUMS "$OUT/manifest.after" || rc=5
  cmp -s "$OUT/manifest.before" "$OUT/manifest.after" || rc=5
  printf '%s\n' "$rc" > "$OUT/exit_code.txt"
  echo "Evidence: $OUT (exit $rc)"
  exit "$rc"
}
cp SHA256SUMS "$OUT/manifest.before"; trap finish EXIT
bash verify.sh --afp-dir "$AFP_DIR" | tee "$OUT/before.log"
"$ISABELLE" version | tee "$OUT/version.log"; grep -qx Isabelle2026 "$OUT/version.log"
D=(-d "$BASE" -d "$BASE/R6" -d "$BASE/R11" -d "$BASE/R15/F1")
case "$AFP_MODE" in
  explicit) D+=(-d "$AFP_DIR/FinFun" -d "$AFP_DIR/Nominal2");;
  registered) echo 'Registered AFP: ensure the resolved sessions refer to AFP_DIR, not another installation.' | tee "$OUT/afp-resolver-note.txt";;
  *) echo 'AFP_MODE must be explicit or registered' >&2; exit 2;;
esac
C=(); [[ $clean == 0 ]] || C=(-c)
printf '%s\n' "${sessions[@]}" > "$OUT/sessions.txt"
cmd=("$ISABELLE" build -v -j 1 "${C[@]}" -o "threads=$THREADS" -o parallel_proofs=0 -o quick_and_dirty=false "${D[@]}" "${sessions[@]}")
printf '%q ' "${cmd[@]}" > "$OUT/build.command"; printf '\n' >> "$OUT/build.command"
rc=0; "${cmd[@]}" 2>&1 | tee "$OUT/build.log" || rc=$?
printf '%s\n' "$rc" > "$OUT/build.exit"; [[ $rc == 0 ]] || exit "$rc"
if [[ $clean == 1 ]]; then
  for sess in "${sessions[@]}"; do
    grep -Fq "Finished $sess (" "$OUT/build.log" || { echo "Missing clean completion: $sess" >&2; exit 4; }
  done
fi
printf 'session\tlog_exit\n' > "$OUT/results.tsv"
for sess in "${sessions[@]}"; do
  lr=0; "$ISABELLE" build_log -v -m 100000 "$sess" > "$OUT/$sess.detail.log" 2>&1 || lr=$?
  printf '%s\t%s\n' "$sess" "$lr" >> "$OUT/results.tsv"; [[ $lr == 0 ]] || rc=3
done
[[ $rc == 0 ]] || exit "$rc"
python3 verification/check_replay.py "$OUT" | tee "$OUT/audit.log"
echo 'Build and selected audit checks passed; release acceptance still requires source/log and dependency review.'
