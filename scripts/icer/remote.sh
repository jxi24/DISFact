#!/usr/bin/env bash
# Run memory-heavy lake work for this worktree on the MSU ICER cluster instead of the laptop.
#
#   scripts/icer/remote.sh setup                 # once: elan + Mathlib cache on scratch (dev node)
#   scripts/icer/remote.sh build                 # lake build on a compute node (sbatch --wait)
#   scripts/icer/remote.sh env lean F.lean       # any lake command, e.g. the axiom check
#   scripts/icer/remote.sh build DISFact.Main    # a single target
#
# Each call syncs the current worktree (no .git, .lake or refs/) to
# /mnt/scratch/$USER/disfact/checkouts/<worktree>-<branch>/ via hpcc-rsync, runs there through
# SLURM (build.sbatch: 16 cores, 48 GB, amd24, 2 h), waits, prints the log tail, and exits with the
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
ssh hpcc-rsync "tail -n ${TAIL:-60} $ROOT/logs/lake.$JOB.log"
exit $RC
