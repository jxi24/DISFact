#!/usr/bin/env bash
# Pre-merge review facts for a PR, in ~20 lines, so the lead (or an LLM session) need not read diffs.
#
#   scripts/lead/premerge.sh <pr-number>
#
# Prints: state, mergeability, CI checks; files with large deletions; declarations removed from the
# diff that are not defined anywhere in the head tree (real deletions, the #35 failure); declarations
# whose header line changed (candidate statement changes, to compare with the PR's old → new list);
# `sorry` count base → head; new blocker files and their status. Read-only: never builds or runs PR code.
set -euo pipefail
[ $# -eq 1 ] || { sed -n '2,9p' "$0"; exit 2; }
PR=$1
REPO=$(git -C "$(dirname "$0")" rev-parse --show-toplevel); cd "$REPO"
read -r BASE HEADREF STATE MERGE DRAFT < <(gh pr view "$PR" --json baseRefName,headRefName,state,mergeable,isDraft \
  --jq '"\(.baseRefName) \(.headRefName) \(.state) \(.mergeable) \(.isDraft)"')
git fetch -q origin "$BASE" "$HEADREF" 2>/dev/null || git fetch -q origin "$BASE"
H=$(gh pr view "$PR" --json headRefOid --jq .headRefOid); git cat-file -e "$H" 2>/dev/null || H=$(git rev-parse "origin/$HEADREF")
if [ "$STATE" = MERGED ]; then B=$(gh pr view "$PR" --json mergeCommit --jq .mergeCommit.oid)^1; B=$(git rev-parse "$B")
else B=$(git merge-base "origin/$BASE" "$H"); fi
echo "PR #$PR $HEADREF → $BASE: $STATE, mergeable=$MERGE, draft=$DRAFT, head ${H:0:7}"
echo "CI: $(gh pr checks "$PR" 2>/dev/null | awk '{printf "%s=%s ", $1, $2}')"
echo "Files: $(git diff --shortstat "$B" "$H")"
git diff --numstat "$B" "$H" | awk '$2>40{printf "  large deletion: %s (+%s -%s)\n", $3, $1, $2}'
DECL='(theorem|lemma|def|noncomputable def|abbrev|structure|inductive|class|instance)'
gone=0
while read -r name; do
  [ -z "$name" ] && continue
  git grep -qE "^(private |protected |@\[[^]]*\] )*$DECL $name\b" "$H" -- 'DISFact/*.lean' 'DISFact.lean' ||
    { echo "  REMOVED (not defined in head): $name"; gone=$((gone+1)); }
done < <(git diff "$B" "$H" -- 'DISFact/*.lean' | sed -nE "s/^-(private |protected )?$DECL ([^ :({]+).*/\3/p" | sort -u)
[ "$gone" = 0 ] && echo "Removed declarations: none (moves and restatements only)"
changed=$(git diff -U0 "$B" "$H" -- 'DISFact/*.lean' | sed -nE "s/^\+(private |protected )?$DECL ([^ :({]+).*/\3/p" | sort -u |
  while read -r n; do if git grep -qE "$DECL $n\b" "$B" -- 'DISFact/*.lean'; then echo "$n"; fi; done | head -40 | tr '\n' ' ' || true)
echo "Header lines changed (existing declarations; check against the PR's old → new list): ${changed:-none}"
sb=$(git grep -cw sorry "$B" -- 'DISFact/*.lean' | awk -F: '{s+=$NF} END{print s+0}')
sh=$(git grep -cw sorry "$H" -- 'DISFact/*.lean' | awk -F: '{s+=$NF} END{print s+0}')
echo "sorry occurrences: $sb → $sh"
git diff --name-status "$B" "$H" -- NOTES/blockers | awk '$1=="A"{print $2}' | grep -E 'B[0-9]+\.md$' |
  while read -r f; do echo "  new blocker $f: $(git show "$H:$f" | head -1 | cut -c1-110)"; done || true
