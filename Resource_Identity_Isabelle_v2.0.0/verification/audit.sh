#!/usr/bin/env bash
set -euo pipefail
here=$(cd -- "$(dirname -- "$0")" && pwd); base=$(dirname "$here")
[[ $# == 1 ]] || { echo 'Usage: audit.sh recorded|axioms|commands' >&2; exit 2; }
mode=$1; ml=; extra=()
case "$mode" in
 recorded) target=RI_IF10B_Recorded_Graph; ml=recorded_graph.ML;;
 axioms) target=RI_IF10B_Axiom_Inventory; ml=axiom_inventory.ML; extra=(-o record_proofs=2);;
 commands) target=RI_IF10B_Dependency_Commands;;
 *) exit 2;; esac
bash "$base/verify.sh"; isabelle=${ISABELLE:-isabelle}; [[ $("$isabelle" version) == Isabelle2026 ]] || exit 3
args=(-l IF10 -d "$base/theories/DIM2_D_group" -d "$base/theories/IF9C_R16" -d "$base/theories/IF10" -O -o threads=2 -o parallel_proofs=0 -o quick_and_dirty=false -o condition_proofs=true -f "$here/diagnostics/$target.thy")
if [[ -n ${AFP_DIR:-} ]]; then
 afp=$(realpath "$AFP_DIR"); (cd "$afp"; sha256sum -c --quiet --strict "$here/AFP_Nominal2_SHA256SUMS.txt"); args+=(-d "$afp")
else echo 'AFP registered mode; verify dependency fingerprint separately.' >&2; fi
[[ -z $ml ]] || args+=(-f "$here/diagnostics/$ml")
parent=$(realpath -m "${LOG_DIR:-${TMPDIR:-/tmp}}"); case "$parent/" in "$base/"*) exit 2;; esac
mkdir -p "$parent"; logs=$(mktemp -d "$parent/ri-audit.XXXXXXXX"); echo "Audit logs: $logs"
"$isabelle" version > "$logs/version.log"; bash "$base/verify.sh" > "$logs/before.log"
if [[ $mode == recorded ]]; then export IF10B_RECORDED_OUTPUT="$logs/recorded-graph.tsv"; fi
set +e
"$isabelle" process_theories "${args[@]}" "${extra[@]}" 2>&1 | tee "$logs/$mode.log"
statuses=("${PIPESTATUS[@]}"); set -e
printf 'isabelle_exit=%s\ntee_exit=%s\n' "${statuses[@]}" > "$logs/exit-status.txt"
bash "$base/verify.sh" > "$logs/after.log" || exit 5
(( statuses[0] == 0 )) || exit "${statuses[0]}"; (( statuses[1] == 0 )) || exit "${statuses[1]}"
if [[ $mode == recorded ]]; then python3 "$here/analyze_recorded.py" "$logs/recorded-graph.tsv" "$here/diagnostics/targets.txt" > "$logs/recorded-summary.json"; fi
