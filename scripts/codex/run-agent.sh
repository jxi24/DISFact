#!/usr/bin/env bash
# Launch a Codex agent on a DISFact task branch, in its own git worktree.
#
#   scripts/codex/run-agent.sh <branch> <prompt-file> [base-ref]
#
#   <branch>       task branch, e.g. codex-relabel (created from base-ref if it does not exist;
#                  an existing local or remote branch is checked out as is)
#   <prompt-file>  the task prompt (start from scripts/codex/TASK-TEMPLATE.md)
#   [base-ref]     default origin/main
#
# Environment:
#   CODEX_PROFILE=...    worker (default) | routine | explorer: the Codex equivalent of the Claude agent
#                        of that name (.claude/agents/disfact-worker.md: Opus; disfact-routine.md: Sonnet,
#                        medium; lean-explorer.md: Sonnet, low):
#                          worker   -> gpt-6.2-sol,   reasoning high (lead 2026-12-15: one tier below astra; 6.3-astra unavailable
#                                      with a ChatGPT-account login)
#                          routine  -> gpt-6.2-sol,   reasoning medium
#                          explorer -> gpt-6.2-sol,   reasoning low
#   CODEX_MODEL=...      override the profile's model
#   CODEX_EFFORT=...     override the profile's reasoning effort (low|medium|high|xhigh|max)
#   CODEX_FULL=1         run without Codex's sandbox (needed if ssh to ICER or gh fail inside the
#                        sandbox; only on this machine, which is the project lead's)
#   DRY=1                print the codex command instead of running it
#
# The worktree is .claude/worktrees/<branch>; .lake/packages is symlinked to the main checkout so lake
# does not rebuild Mathlib. The agent's final message goes to .claude/worktrees/<branch>.codex-report.md.
set -euo pipefail
[ $# -ge 2 ] || { sed -n '2,20p' "$0"; exit 2; }
BRANCH=$1; PROMPT=$(realpath "$2"); BASE=${3:-origin/main}
REPO=$(git -C "$(dirname "$0")" rev-parse --show-toplevel)
# Use the main checkout (the first worktree), even when called from inside another worktree.
MAIN=$(git -C "$REPO" worktree list --porcelain | awk '/^worktree /&&!f{print $2; f=1}')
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
REPORT="$WT.codex-report.md"
ARGS=(exec -C "$WT" -o "$REPORT")
case "${CODEX_PROFILE:-worker}" in
  worker)   P_MODEL=gpt-6.2-sol;   P_EFFORT=high ;;
  routine)  P_MODEL=gpt-6.2-sol;   P_EFFORT=medium ;;
  explorer) P_MODEL=gpt-6.2-sol;   P_EFFORT=low ;;
  *) echo "unknown CODEX_PROFILE=${CODEX_PROFILE}" >&2; exit 2 ;;
esac
ARGS+=(-m "${CODEX_MODEL:-$P_MODEL}" -c "model_reasoning_effort=\"${CODEX_EFFORT:-$P_EFFORT}\"")
if [ "${CODEX_FULL:-0}" = 1 ]; then
  ARGS+=(--dangerously-bypass-approvals-and-sandbox)
else
  # workspace-write keeps writes inside the worktree; ssh (ICER) and gh need the network.
  # The worktree's git metadata lives in the main checkout's .git, so it must be writable too.
  ARGS+=(-s workspace-write -c sandbox_workspace_write.network_access=true
         --add-dir "$MAIN/.lake" --add-dir "$(git -C "$MAIN" rev-parse --absolute-git-dir)")
  # ssh wrapper (the system ssh config fails ssh's ownership check inside the sandbox).
  export PATH="$MAIN/scripts/codex/bin:$PATH"
fi
PRE="You work in the git worktree $WT on branch $BRANCH. Read AGENTS.md and CLAUDE.md first.

"
if [ "${DRY:-0}" = 1 ]; then
  printf 'codex'; printf ' %q' "${ARGS[@]}" -; echo " < (preamble + $PROMPT)"; exit 0
fi
{ printf '%s' "$PRE"; cat "$PROMPT"; } | codex "${ARGS[@]}" -
echo "report: $REPORT"
