#!/usr/bin/env bash
# Cron job: refresh the artifact's data file .claude/status/status.json (no model involved).
#
#   scripts/lead/status_cron.sh
#
# Regenerates status.json from origin/main, gh and the Codex chain status files. If the data changed,
# it touches .claude/status/NEEDS_PUBLISH. Uploading needs the claude.ai artifact tools, which only an
# interactive Claude session has (not `claude -p` or cron): the next session publishes it with one
# call, publish_files(slug, files=[{as: "status.json", path: <main>/.claude/status/status.json}]),
# and deletes NEEDS_PUBLISH. The page renders the figures, chapter bars, PRs, blockers and agent
# states from that file; its prose sections stay as they are.
#
# Crontab (every 30 min; cron has no login environment, so give PATH for gh, git, python3):
#   */30 * * * * PATH=/usr/local/bin:/usr/bin:/bin <main>/scripts/lead/status_cron.sh >> <main>/.claude/status/cron.log 2>&1
set -uo pipefail
HERE=$(cd "$(dirname "$0")" && pwd)
MAIN=$(git -C "$HERE" worktree list --porcelain | awk '/^worktree /&&!f{print $2; f=1}')
mkdir -p "$MAIN/.claude/status"
exec 9>"$MAIN/.claude/status/.lock"; flock -n 9 || exit 0
python3 "$HERE/status_json.py" "$MAIN/.claude/status/status.json" >/dev/null; rc=$?
case $rc in
  0) touch "$MAIN/.claude/status/NEEDS_PUBLISH"; echo "$(date -u +%FT%H:%MZ) status.json changed: publish pending" ;;
  3) ;;
  *) echo "$(date -u +%FT%H:%MZ) status_json.py failed ($rc)" ;;
esac
