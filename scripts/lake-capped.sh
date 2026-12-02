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
# - Fallback when there is no systemd user session (containers, cloud sessions,
#   SSH without lingering: "Failed to connect to bus"): a watchdog sums the
#   private resident memory (RssAnon + RssShmem; shared mmapped .olean pages are
#   not counted) of the lake session once a second and kills the whole session
#   when it exceeds the cap. It is coarser than a cgroup (a spike shorter
#   than the polling interval can get through), but it needs nothing beyond
#   procps.
# Override the cap with LAKE_MEM_MAX (default 8G; suffix K, M, G or T).
# Force a mode with LAKE_CAP_MODE=systemd|watchdog (default: systemd if it works).
# Exit code 137 means the cap was hit (in both modes).
set -euo pipefail
LOCK="${XDG_RUNTIME_DIR:-/tmp}/disfact-lake.lock"
MEM="${LAKE_MEM_MAX:-8G}"
MODE="${LAKE_CAP_MODE:-}"
POLL="${LAKE_CAP_POLL:-1}"

if [[ -z "$MODE" ]]; then
  if command -v systemd-run >/dev/null 2>&1 &&
     systemd-run --user --scope --quiet true >/dev/null 2>&1; then
    MODE=systemd
  else
    MODE=watchdog
  fi
fi

# Re-run this script under the machine-wide lock (once).
if [[ -z "${DISFACT_LAKE_LOCKED:-}" ]]; then
  if command -v flock >/dev/null 2>&1; then
    export DISFACT_LAKE_LOCKED=1 LAKE_CAP_MODE="$MODE"
    exec flock "$LOCK" "$0" "$@"
  fi
  echo "lake-capped: flock not found; runs are not serialized" >&2
fi

if [[ "$MODE" == systemd ]]; then
  exec systemd-run --user --scope --quiet \
    -p MemoryMax="$MEM" -p MemorySwapMax=0 -- lake "$@"
fi

# --- watchdog mode ---
to_kb() {
  local v="${1^^}" n
  n="${v%[KMGT]}"
  case "$v" in
    *K) echo "$n" ;;
    *M) echo $((n * 1024)) ;;
    *G) echo $((n * 1024 * 1024)) ;;
    *T) echo $((n * 1024 * 1024 * 1024)) ;;
    *)  echo $((v / 1024)) ;;  # plain bytes
  esac
}
LIMIT_KB="$(to_kb "$MEM")"
echo "lake-capped: no systemd user session; using RSS watchdog (cap $MEM)" >&2

# setsid makes lake the leader of its own session and process group, so the
# group holds lake and every Lean worker it starts.
setsid lake "$@" &
PID=$!
trap 'kill -TERM -- -"$PID" 2>/dev/null || true' INT TERM HUP

while kill -0 "$PID" 2>/dev/null; do
  # Private memory only (RssAnon + RssShmem). Plain RSS counts the Mathlib .olean files, which
  # every Lean worker mmaps, once per process; those pages are shared, reclaimable page cache.
  RSS_KB=0
  for p in $(ps -o pid= -s "$PID" 2>/dev/null); do
    kb="$(awk '/^(RssAnon|RssShmem):/ {s += $2} END {print s + 0}' "/proc/$p/status" 2>/dev/null || echo 0)"
    RSS_KB=$((RSS_KB + ${kb:-0}))
  done
  if (( RSS_KB > LIMIT_KB )); then
    echo "lake-capped: memory cap $MEM exceeded (${RSS_KB} kB private resident); killing build" >&2
    kill -KILL -- -"$PID" 2>/dev/null || true
    wait "$PID" 2>/dev/null || true
    exit 137
  fi
  sleep "$POLL"
done

set +e
wait "$PID"
exit $?
