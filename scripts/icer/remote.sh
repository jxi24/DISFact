#!/usr/bin/env bash
# Run memory-heavy lake work for this worktree on the MSU ICER cluster instead of the laptop.
#
#   scripts/icer/remote.sh setup                 # once: elan + Mathlib cache on scratch (dev node)
#   scripts/icer/remote.sh build                 # lake build on a compute node (sbatch --wait)
#   scripts/icer/remote.sh env lean F.lean       # any lake command, e.g. the axiom check
#   scripts/icer/remote.sh build DISFact.Main    # a single target
#   PULL=1 scripts/icer/remote.sh build         # after a successful build, copy the compiled files back
#   scripts/icer/remote.sh pull-build            # only copy the compiled files back (no sync, no job)
#
# Pulling copies <checkout on scratch>/.lake/build/ into the worktree's .lake/build/ (rsync, file
# transfer only; .lake/packages is never touched), so the lean-lsp tools on this worktree find the
# compiled DISFact modules instead of recompiling them. The oleans match the local Mathlib as long
# as both come from the same `lake exe cache get` (same lean-toolchain and Mathlib revision).
#
# Each call syncs the current worktree (no .git, .lake or refs/) to
# /mnt/scratch/$USER/disfact/checkouts/<worktree>-<branch>/ via hpcc-rsync, runs there through
# SLURM (build.sbatch: 16 cores, 48 GB, amd24, 2 h), waits, prints a short error summary (FULL=1: the log tail), and exits with the
# job's status. Uses the ssh aliases hpcc, hpcc-dev, hpcc-rsync from ~/.ssh/config. Modeled on the
# ResBos2 ICER scripts (env.sh + sbatch on scratch).
set -euo pipefail
HERE=$(cd "$(dirname "$0")" && pwd)
# The worktree to sync is the one you run from (so agents can call this script by absolute path).
REPO=$(git rev-parse --show-toplevel)
BRANCH=$(git -C "$REPO" rev-parse --abbrev-ref HEAD | tr '/' '-')
NAME="$(basename "$REPO")-$BRANCH"
RUSER=$(ssh hpcc-rsync 'echo $USER')
ROOT=/mnt/scratch/$RUSER/disfact
DEST=$ROOT/checkouts/$NAME

pull_build() {
  mkdir -p "$REPO/.lake/build"
  rsync -az --delete "hpcc-rsync:$DEST/.lake/build/" "$REPO/.lake/build/"
  echo "pulled $DEST/.lake/build/ into $REPO/.lake/build/"
}
if [ "${1:-}" = pull-build ]; then
  pull_build
  exit 0
fi

ssh hpcc-rsync "mkdir -p $ROOT/icer $ROOT/logs $ROOT/packages $DEST"
rsync -az --delete "$HERE"/ "hpcc-rsync:$ROOT/icer/"
rsync -az --delete --exclude .git --exclude .lake --exclude refs "$REPO"/ "hpcc-rsync:$DEST/"

if [ "${1:-build}" = setup ]; then
  exec ssh hpcc-dev "bash $ROOT/icer/setup.sh $DEST"
fi

ARGS=$(printf '%q ' "${@:-build}")
set +e
OUT=$(ssh hpcc-dev "sbatch --wait --chdir=$DEST $ROOT/icer/build.sbatch $ARGS" 2>&1)
RC=$?
set -e
JOB=$(grep -o 'Submitted batch job [0-9]*' <<<"$OUT" | grep -o '[0-9]*$' || true)
[ -n "$JOB" ] || { echo "$OUT" >&2; exit "${RC:-1}"; }
echo "ICER job $JOB finished with status $RC; log: $ROOT/logs/lake.$JOB.log"
LOG=$ROOT/logs/lake.$JOB.log
if [ -n "${FULL:-}" ]; then
  ssh hpcc-rsync "tail -n ${TAIL:-60} $LOG"
else
  # Short output: errors (with up to 15 continuation lines each, 150 lines max), a warning/sorry
  # count line, then the final "Build completed"/"build failed" line. FULL=1 gives the log tail.
  ssh hpcc-rsync "awk -v max=150 -f /dev/stdin $LOG" <<'AWK'
/^error:|^[^ ]+:[0-9]+:[0-9]+: error:|^error: / && !/build failed/ { c = 15; if (n < max) { print; n++ }; next }
c > 0 && !/^(warning|info|error):/ && !/^[^ ]+:[0-9]+:[0-9]+: (warning|error|info)/ { c--; if (n < max) { print; n++ }; next }
{ c = 0 }
/warning:/ { w++ }
/declaration uses .sorry./ { s++ }
/Build completed|build failed|Some builds failed/ { last = $0 }
END { printf "%d warning lines, %d sorry lines\n", w, s; if (last != "") print last }
AWK
fi
if [ "$RC" = 0 ] && [ -n "${PULL:-}" ]; then pull_build; fi
exit $RC
