#!/usr/bin/env bash
# Run `lake` with a memory cap, one invocation at a time per machine.
#
#   scripts/lake-capped.sh build            # instead of `lake build`
#   scripts/lake-capped.sh env lean F.lean  # instead of `lake env lean F.lean`
#
# Why: several agents building in parallel ran the laptop out of RAM
# (2026-12-02). Each Lean worker uses ~1 GB, and lake starts one per core.
# - `flock` serializes all capped lake runs on this machine (all worktrees).
# - `systemd-run --scope` puts the run in its own cgroup, with MemoryMax and no
#   swap, so if it overflows the kernel kills only this build, not the desktop.
# Override the cap with LAKE_MEM_MAX (default 8G).
set -euo pipefail
LOCK="${XDG_RUNTIME_DIR:-/tmp}/disfact-lake.lock"
MEM="${LAKE_MEM_MAX:-8G}"
exec flock "$LOCK" systemd-run --user --scope --quiet \
  -p MemoryMax="$MEM" -p MemorySwapMax=0 -- lake "$@"
