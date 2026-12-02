#!/bin/bash
#SBATCH --job-name=disfact-lake
#SBATCH --time=00:45:00
#SBATCH --cpus-per-task=8
#SBATCH --mem=16G
#SBATCH --constraint=amd24
# at most one of our build jobs runs at a time (others wait in the queue)
#SBATCH --dependency=singleton
#SBATCH --output=/mnt/scratch/%u/disfact/logs/lake.%j.log
# Run `lake <args>` (default: build) in the checkout the job was submitted from (--chdir).
# Submitted by remote.sh; by hand:  sbatch --chdir=<checkout> build.sbatch build
source /mnt/scratch/$USER/disfact/icer/env.sh
set -eo pipefail
[ -d "$DISFACT_ROOT/packages/mathlib" ] || { echo "no Mathlib cache: run 'scripts/icer/remote.sh setup' first" >&2; exit 2; }
# Stage the packages (Mathlib oleans, ~7 GB, ~150k files) on node-local disk: several jobs
# reading them from shared scratch at once made builds ~40x slower, and copying the files one
# by one took ~20 min (2026-12-02). They are packed once into a single archive on scratch
# (sequential read) and unpacked into the job's own $TMPDIR, which SLURM deletes when the job
# ends (ICER asks jobs to use $TMPDIR and not leave files in /tmp: node disks are shared).
ARCHIVE="$DISFACT_ROOT/packages.tar.zst"
: "${TMPDIR:?no per-job TMPDIR}"
LOCAL_PKGS="$TMPDIR/disfact-packages"
t0=$(date +%s)
# setup.sh deletes the archive whenever it updates the packages; rebuild it if missing.
flock "$ARCHIVE.lock" bash -c '[ -f "$1" ] ||
  { tar -C "$2" -cf - . | zstd -q -T8 -o "$1.tmp" && mv "$1.tmp" "$1"; }' _ "$ARCHIVE" "$DISFACT_ROOT/packages"
mkdir -p "$LOCAL_PKGS"
zstd -q -d -T8 -c "$ARCHIVE" | tar -C "$LOCAL_PKGS" -xf -
echo "=== packages unpacked on $(hostname):$LOCAL_PKGS in $(( $(date +%s) - t0 ))s"
mkdir -p .lake && ln -sfn "$LOCAL_PKGS" .lake/packages
# leave the checkout pointing at the shared copy, so it never refers to a deleted directory
trap 'ln -sfn "$DISFACT_ROOT/packages" .lake/packages' EXIT
echo "=== $(date +%T) lake ${*:-build} on $(hostname) in $PWD ($(git rev-parse --short HEAD 2>/dev/null || echo synced))"
lake "${@:-build}"
echo "=== $(date +%T) done"
