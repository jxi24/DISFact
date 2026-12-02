#!/bin/bash
#SBATCH --job-name=disfact-lake
#SBATCH --time=02:00:00
#SBATCH --cpus-per-task=16
#SBATCH --mem=48G
#SBATCH --constraint=amd24
#SBATCH --output=/mnt/scratch/%u/disfact/logs/lake.%j.log
# Run `lake <args>` (default: build) in the checkout the job was submitted from (--chdir).
# Submitted by remote.sh; by hand:  sbatch --chdir=<checkout> build.sbatch build
source /mnt/scratch/$USER/disfact/icer/env.sh
set -eo pipefail
mkdir -p .lake && { [ -L .lake/packages ] || ln -s "$DISFACT_ROOT/packages" .lake/packages; }
[ -d .lake/packages/mathlib ] || { echo "no Mathlib cache: run 'scripts/icer/remote.sh setup' first" >&2; exit 2; }
echo "=== $(date +%T) lake ${*:-build} on $(hostname) in $PWD ($(git rev-parse --short HEAD 2>/dev/null || echo synced))"
lake "${@:-build}"
echo "=== $(date +%T) done"
