#!/bin/bash
# run_official.sh <folder with Solution.lean> [verifier folder]
# Runs the registered checker of PC-46, unchanged, in the container "official". Default verifier: official/tasks/PC-000046/tests/verifier.
# One run at a time (lock in the container; a second call waits). Log: logs/. Exit 0 accepted, 1 rejected,
# 2 no verdict (bad call, killed for lack of memory, time limit), 3 sandbox or environment broken.
set -euo pipefail
E="$(cd "$(dirname "$0")" && pwd)"; ROOT="$(cd "$E/../../.." && pwd)"; O="$ROOT/official/tasks/PC-000046"
S="$(cd "${1:-/none}" 2>/dev/null && pwd)" && V="$(cd "${2:-$O/tests/verifier}" 2>/dev/null && pwd)" || { sed -n "2,5p" "$0"; exit 2; }
[ -f "$S/Solution.lean" ] || { echo "no Solution.lean in $S"; exit 2; }
LOG="$E/logs/$(date +%Y%m%d_%H%M%S)_$$_$(basename "$S").log"; mkdir -p "$E/logs"
X() { limactl shell --workdir / pcommons nerdctl "$@" 2> >(grep -vi -E 'mux|ControlSocket|exec failed with exit code' >&2); }
export COPYFILE_DISABLE=1
{ echo "solution: $S"; echo "verifier: $V"; date; } > "$LOG"
[ "$(X inspect official --format '{{.State.Status}}' </dev/null)" = running ] || X start official </dev/null >/dev/null
R=/root/run_$$_$RANDOM
T="$(mktemp -d)"; trap 'rm -rf "$T"' EXIT
mkdir "$T/r" "$T/r/sub"; cp "$S/Solution.lean" "$T/r/sub/"; cp -R "$V" "$T/r/verifier"; cp "$O/environment/opb-bwrap" "$E/runner.py" "$T/r/"
tar --no-xattrs -C "$T/r" -cf - . | X exec -i official sh -c "mkdir $R && tar --no-same-owner -xf - -C $R"
rm -rf "$T"
set +e
X exec ${LEAN_CHECK_TIMEOUT:+-e LEAN_CHECK_TIMEOUT=$LEAN_CHECK_TIMEOUT} official python3 -I $R/runner.py $R </dev/null 2>&1 | tee -a "$LOG"
c=${PIPESTATUS[0]}; echo "log: $LOG"; exit $c
