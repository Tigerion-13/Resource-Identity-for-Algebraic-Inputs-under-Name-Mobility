#!/usr/bin/env bash
set -euo pipefail
here=$(cd -- "$(dirname -- "$0")" && pwd)
[[ $# -le 1 ]] || { echo 'Usage: build.sh [--clean|--incremental]' >&2; exit 2; }
case "${1:---clean}" in --clean) clean=(-c);; --incremental) clean=();; *) echo 'Usage: build.sh [--clean|--incremental]' >&2; exit 2;; esac
isabelle=${ISABELLE:-isabelle}; threads=${THREADS:-2}; [[ $threads =~ ^[1-9][0-9]*$ ]] || exit 2
bash "$here/verify.sh"
command -v "$isabelle" >/dev/null || { echo 'Isabelle not found; set ISABELLE' >&2; exit 127; }
[[ $("$isabelle" version) == Isabelle2026 ]] || { echo 'Expected Isabelle2026' >&2; exit 3; }
afp=(); explicit=${AFP_DIR:-}; loc=$explicit
if [[ -z $loc ]]; then loc=$("$isabelle" getenv -b AFP 2>/dev/null || true); fi
if [[ -n $loc && -d $loc/Nominal2 ]]; then
  loc=$(realpath "$loc"); (cd "$loc"; sha256sum -c --quiet --strict "$here/verification/AFP_Nominal2_SHA256SUMS.txt")
  [[ -z $explicit ]] || afp=(-d "$loc")
elif [[ -n $explicit ]]; then echo 'AFP_DIR must point to AFP thys with Nominal2' >&2; exit 3
else echo 'AFP registered mode: fingerprint NOT checked; verify manually before certification.' >&2; fi
parent=$(realpath -m "${LOG_DIR:-${TMPDIR:-/tmp}}")
case "$parent/" in "$here/"*) echo 'Logs must be outside release directory' >&2; exit 2;; esac
mkdir -p "$parent"; logs=$(mktemp -d "$parent/ri-build.XXXXXXXX"); echo "Build logs: $logs"
"$isabelle" version > "$logs/version.log"
set +e
"$isabelle" build -v "${clean[@]}" -o "threads=$threads" -o parallel_proofs=0 -o quick_and_dirty=false "${afp[@]}" \
 -d "$here/theories/DIM2_D_group" -d "$here/theories/IF9C_R16" -d "$here/theories/IF10" DIM2_D_group IF9C_R16 IF10 2>&1 | tee "$logs/build.log"
statuses=("${PIPESTATUS[@]}"); set -e
printf 'isabelle_exit=%s\ntee_exit=%s\n' "${statuses[@]}" > "$logs/exit-status.txt"
bash "$here/verify.sh" > "$logs/after.log" || exit 5
(( statuses[0] == 0 )) || exit "${statuses[0]}"
(( statuses[1] == 0 )) || exit "${statuses[1]}"
echo "Build command completed successfully; see $logs"
