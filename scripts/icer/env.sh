# Source on ICER (dev or compute node) before running lake for DISFact.
# Layout on scratch (purged after 45 days of no access; everything here is re-creatable):
#   $DISFACT_ROOT/icer/        these scripts (synced from the laptop by remote.sh)
#   $DISFACT_ROOT/packages/    one shared copy of Mathlib + deps (lake packages), filled by `remote.sh setup`
#   $DISFACT_ROOT/checkouts/<worktree>-<branch>/   synced source trees, .lake/packages -> ../../packages
#   $DISFACT_ROOT/logs/        SLURM logs
export DISFACT_ROOT=/mnt/scratch/$USER/disfact
export ELAN_HOME=$HOME/.elan
export PATH=$ELAN_HOME/bin:$PATH
