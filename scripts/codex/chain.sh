#!/usr/bin/env bash
# Chain Codex runs on one task branch without an LLM orchestrator.
#
#   scripts/codex/chain.sh <branch> <prompt-file> [base-ref]
#
# Each round: merge origin/main into the branch (generated-file conflicts resolved by regenerating
# them), run scripts/codex/run-agent.sh with the same prompt (prompts say "read the Resume section
# and continue"), run the full build, commit Codex's changes (trailer `Agent: Codex (<model>)`),
# push, open a draft PR on the first push or post the agent report as a collapsed PR comment.
#
# Stops on: MAX_RUNS rounds; a run that changes nothing; a new blocker file NOTES/blockers/B<n>.md
# marked OPEN; two failing builds in a row; a merge conflict outside generated files; Codex out of
# credits after MAX_WAITS waits. The reason goes to the status file
# .claude/worktrees/<branch>.chain-status (last line = state) and to .claude/handoff/codex-chain.log.
#
# Environment (plus everything run-agent.sh takes: CODEX_PROFILE, CODEX_MODEL, CODEX_EFFORT, CODEX_FULL):
#   MAX_RUNS=4         Codex runs per chain
#   WAIT_CREDITS=18000 seconds to sleep when Codex is out of credits (5-hour window); 0 = stop at once
#   MAX_WAITS=2        how many such waits before stopping
#   BUILD=1            full build after each run (ICER, falling back to scripts/lake-capped.sh)
#   PR_TITLE=...       title of the draft PR if one is opened (default: "<branch>: Codex WIP")
set -uo pipefail
[ $# -ge 2 ] || { sed -n '2,24p' "$0"; exit 2; }
BRANCH=$1; PROMPT=$(realpath "$2"); BASE=${3:-origin/main}
MAX_RUNS=${MAX_RUNS:-4}; WAIT_CREDITS=${WAIT_CREDITS:-18000}; MAX_WAITS=${MAX_WAITS:-2}; BUILD=${BUILD:-1}
HERE=$(cd "$(dirname "$0")" && pwd)
MAIN=$(git -C "$HERE" worktree list --porcelain | awk '/^worktree /&&!f{print $2; f=1}')
WT="$MAIN/.claude/worktrees/$BRANCH"; REPORT="$WT.codex-report.md"; STATUS="$WT.chain-status"
LOGDIR="$MAIN/.claude/worktrees/$BRANCH.chain-logs"; mkdir -p "$LOGDIR" "$MAIN/.claude/handoff"
TRAILER_EXTRA=${TRAILER_EXTRA:-}

note() { local m="$(date -u +%FT%H:%MZ) $BRANCH: $*"; echo "$m" | tee -a "$STATUS" >> "$MAIN/.claude/handoff/codex-chain.log"; }
stop() { note "STOP $*"; command -v notify-send >/dev/null && notify-send "Codex chain $BRANCH" "$*" || true; exit 0; }

regen() {  # regenerate the generated files in the worktree
  (cd "$WT" && python3 scripts/decl_index.py >/dev/null &&
   { head -27 PROGRESS.md; python3 scripts/progress_table.py; } > "$LOGDIR/P.md" && mv "$LOGDIR/P.md" PROGRESS.md)
}

merge_main() {
  git -C "$WT" fetch -q origin 2>/dev/null || { sleep 20; git -C "$WT" fetch -q origin; }
  git -C "$WT" merge -q --no-edit origin/main >/dev/null 2>&1 && return 0
  local bad; bad=$(git -C "$WT" diff --name-only --diff-filter=U | grep -vE '(^|/)(INDEX\.md|PROGRESS\.md)$')
  if [ -n "$bad" ]; then git -C "$WT" merge --abort; return 1; fi
  git -C "$WT" diff --name-only --diff-filter=U | grep -v '^NOTES/' | xargs -r git -C "$WT" checkout --theirs --
  # NOTES/blockers/INDEX.md: keep both sides' lines
  if git -C "$WT" diff --name-only --diff-filter=U | grep -q '^NOTES/blockers/INDEX.md$'; then
    sed -i '/^<<<<<<< /d;/^||||||| /d;/^=======$/d;/^>>>>>>> /d' "$WT/NOTES/blockers/INDEX.md"
  fi
  regen; git -C "$WT" add -A && git -C "$WT" commit -q --no-edit
}

build() {  # prints green | fails | unknown
  local log="$LOGDIR/build-$1.log"
  (cd "$WT" && timeout 3600 scripts/icer/remote.sh build) > "$log" 2>&1
  if grep -q "Build completed successfully" "$log"; then echo green; return; fi
  if grep -qE "^error" "$log"; then echo fails; return; fi
  (cd "$WT" && timeout 5400 scripts/lake-capped.sh build) >> "$log" 2>&1
  if grep -q "Build completed successfully" "$log"; then echo green
  elif grep -qE "^error" "$log"; then echo fails; else echo unknown; fi
}

pr_number() { gh pr list --head "$BRANCH" --state open --json number --jq '.[0].number // empty' 2>/dev/null; }

: > "$STATUS"; note "start: prompt $PROMPT, max $MAX_RUNS runs"
run=0; waits=0; fails=0
while [ "$run" -lt "$MAX_RUNS" ]; do
  if [ -d "$WT" ]; then merge_main || stop "merge conflict with origin/main outside generated files"; fi
  rm -f "$REPORT"; alog="$LOGDIR/run-$((run+1)).log"
  "$HERE/run-agent.sh" "$BRANCH" "$PROMPT" "$BASE" > "$alog" 2>&1
  if grep -q "cannot lock ref" "$alog" && ! grep -q "^model:" "$alog"; then   # fetch race with another launch
    sleep 30; "$HERE/run-agent.sh" "$BRANCH" "$PROMPT" "$BASE" > "$alog" 2>&1
  fi
  model=$(grep -m1 '^model:' "$alog" | awk '{print $2}'); model=${model:-codex}
  credits=0; grep -qiE "^ERROR:.*(out of credits|usage limit)" "$alog" && credits=1
  if [ -z "$(git -C "$WT" status --porcelain)" ]; then
    if [ "$credits" = 1 ] && [ "$waits" -lt "$MAX_WAITS" ] && [ "$WAIT_CREDITS" -gt 0 ]; then
      waits=$((waits+1)); note "out of credits, no changes; waiting ${WAIT_CREDITS}s ($waits/$MAX_WAITS)"
      sleep "$WAIT_CREDITS"; continue
    fi
    [ "$credits" = 1 ] && stop "out of credits"
    stop "run $((run+1)) made no changes (task done or stuck: read $REPORT)"
  fi
  run=$((run+1))
  state=unbuilt; [ "$BUILD" = 1 ] && state=$(build "$run")
  [ "$state" = green ] && regen
  fresh=""; [ -s "$REPORT" ] && fresh=1
  head=$(if [ -n "$fresh" ]; then grep -v '^\s*$' "$REPORT" | grep -v '^#' | head -1 | cut -c1-90; fi)
  newblk=$(git -C "$WT" status --porcelain -- NOTES/blockers | awk '$1=="??"||$1=="A"{print $2}' | grep -E 'B[0-9]+\.md$' || true)
  git -C "$WT" add -A
  git -C "$WT" commit -q -F - <<EOF
$BRANCH: Codex run $run (build $state)$([ "$credits" = 1 ] && echo "; out of credits")

${head:-No report (run interrupted).}

Agent: Codex ($model)${TRAILER_EXTRA:+
$TRAILER_EXTRA}
EOF
  git -C "$WT" push -q -u origin "$BRANCH" 2>/dev/null || git -C "$WT" push -q origin "$BRANCH"
  pr=$(pr_number)
  body="$LOGDIR/pr-$run.md"
  { echo "<details><summary>Codex run $run: build $state</summary>"; echo
    if [ -n "$fresh" ]; then cat "$REPORT"; else echo "(no report: run interrupted)"; fi
    echo; echo "</details>"; } > "$body"
  if [ -z "$pr" ]; then
    { if [ -n "$fresh" ]; then cat "$REPORT"; else echo "Codex WIP (run interrupted)."; fi
      echo; echo "_Opened by scripts/codex/chain.sh; the lead rewrites this description before review._"; } > "$body.desc"
    gh pr create --draft --head "$BRANCH" --title "${PR_TITLE:-$BRANCH: Codex WIP}" --body-file "$body.desc" >/dev/null && pr=$(pr_number)
  else
    gh pr comment "$pr" --body-file "$body" >/dev/null
  fi
  note "run $run: build $state, commit $(git -C "$WT" rev-parse --short HEAD), PR #${pr:-?}"
  for b in $newblk; do grep -qi 'OPEN' "$WT/$b" && stop "new blocker $b needs a lead decision (PR #${pr:-?})"; done
  if [ "$state" = fails ]; then fails=$((fails+1)); [ "$fails" -ge 2 ] && stop "two failing builds in a row"; else fails=0; fi
  if [ "$credits" = 1 ]; then
    [ "$waits" -lt "$MAX_WAITS" ] && [ "$WAIT_CREDITS" -gt 0 ] || stop "out of credits"
    waits=$((waits+1)); note "out of credits; waiting ${WAIT_CREDITS}s ($waits/$MAX_WAITS)"; sleep "$WAIT_CREDITS"
  fi
done
stop "done: $MAX_RUNS runs"
