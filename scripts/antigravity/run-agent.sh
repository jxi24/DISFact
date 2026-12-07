#!/usr/bin/env bash
# Launch an Antigravity (agy) agent on a DISFact task branch, in its own git worktree.
#
#   scripts/antigravity/run-agent.sh <branch> <prompt-file> [base-ref]
#
# Same contract as scripts/codex/run-agent.sh: the worktree is .claude/worktrees/<branch>
# (an existing local or remote branch is checked out as is), .lake/packages is symlinked to the main
# checkout, the agent reads AGENTS.md, leaves its changes uncommitted, and its final message goes to
# .claude/worktrees/<branch>.agy-report.md. The lead reviews the diff and commits.
#
# Environment:
#   AGY_MODEL=...    model (see `agy models`); default: the CLI's default
#   AGY_EFFORT=...   low|medium|high|xhigh|max (default high)
#   AGY_MODE=...     agent mode (default accept-edits)
#   AGY_ALLOW=...    extra comma-separated command names to allow (headless mode cannot prompt)
#   DRY=1            print the command instead of running it
# agy runs without a sandbox (it can reach ICER and git directly); AGENTS.md still tells it not to commit.
set -euo pipefail
[ $# -ge 2 ] || { sed -n '2,17p' "$0"; exit 2; }
BRANCH=$1; PROMPT=$(realpath "$2"); BASE=${3:-origin/main}
REPO=$(git -C "$(dirname "$0")" rev-parse --show-toplevel)
MAIN=$(git -C "$REPO" worktree list --porcelain | awk '/^worktree /{print $2; exit}')
WT="$MAIN/.claude/worktrees/$BRANCH"
git -C "$MAIN" fetch -q origin
if [ ! -d "$WT" ]; then
  if git -C "$MAIN" show-ref -q --verify "refs/heads/$BRANCH"; then
    git -C "$MAIN" worktree add -q "$WT" "$BRANCH"
  elif git -C "$MAIN" show-ref -q --verify "refs/remotes/origin/$BRANCH"; then
    git -C "$MAIN" worktree add -q -b "$BRANCH" "$WT" "origin/$BRANCH"
  else
    git -C "$MAIN" worktree add -q -b "$BRANCH" "$WT" "$BASE"
  fi
fi
mkdir -p "$WT/.lake"
[ -e "$WT/.lake/packages" ] || ln -s "$MAIN/.lake/packages" "$WT/.lake/packages"
REPORT="$WT.agy-report.md"
# Headless agy cannot prompt for shell commands: allow read/search/build/git commands for this
# session only (--settings is never saved). Nothing destructive (no rm, mv, ssh, scancel).
ALLOW="git gh grep rg sed awk cat head tail ls find wc sort uniq diff python3 echo printf cd pwd true test cut tr xargs basename dirname realpath env which sleep stat date tee mkdir touch nl comm scripts/icer/remote.sh scripts/lake-capped.sh ${AGY_ALLOW:+${AGY_ALLOW//,/ }}"
RULES=$(printf '"command(%s)",' $ALLOW)
# Files: read anywhere in the repository (incl. .lake), write only in this agent's worktree.
RULES="[${RULES}\"read_file($MAIN)\",\"write_file($WT)\"]"
ARGS=(--mode "${AGY_MODE:-accept-edits}" --effort "${AGY_EFFORT:-high}" --print-timeout 0
      --settings "{\"permissions\":{\"allow\":$RULES}}")
[ -n "${AGY_MODEL:-}" ] && ARGS+=(--model "$AGY_MODEL")
TEXT="You work in the git worktree $WT on branch $BRANCH. Read AGENTS.md and CLAUDE.md first.

$(cat "$PROMPT")"
if [ "${DRY:-0}" = 1 ]; then
  echo "cd $WT && agy ${ARGS[*]} -p <preamble + $PROMPT> > $REPORT"; exit 0
fi
cd "$WT" && agy "${ARGS[@]}" -p "$TEXT" > "$REPORT"
echo "report: $REPORT"
