#!/usr/bin/env bash
# Who works on what, live from GitHub (rules: NOTES/COORDINATION.md).
#   claims.sh                          overview
#   claims.sh claim <issue> "<text>"   label in-progress + comment "Claim: <text>"
#   claims.sh release <issue> "<text>" remove the label + comment "Released: <text>"
set -euo pipefail

case "${1:-list}" in
  claim|release)
    [ $# -eq 3 ] || { echo "usage: claims.sh $1 <issue> \"<text>\"" >&2; exit 2; }
    ;;
  list) ;;
  *) sed -n '2,5p' "$0" >&2; exit 2 ;;
esac

if [ "${1:-list}" = claim ]; then
  if gh issue view "$2" --json labels --jq '.labels[].name' | grep -qx in-progress; then
    echo "note: #$2 already has a claim; make sure your part is a different one:" >&2
    gh issue view "$2" --json comments --jq '.comments[].body | select(startswith("Claim:"))' >&2
  fi
  gh issue comment "$2" --body "Claim: $3"
  gh issue edit "$2" --add-label in-progress >/dev/null
  exit
elif [ "${1:-list}" = release ]; then
  gh issue comment "$2" --body "Released: $3"
  gh issue edit "$2" --remove-label in-progress >/dev/null
  exit
fi

git fetch -q --prune origin
echo "== Claimed issues (label in-progress)"
gh issue list -L 100 --label in-progress --json number,title,comments --jq '.[] |
  "#\(.number) \(.title)", (.comments[] | select(.body | test("^(Claim|Released):")) |
  "    \(.createdAt[0:16])Z \(.body | split("\n")[0])")'

echo; echo "== Open PRs"
gh pr list -L 50 --json number,title,headRefName,isDraft,updatedAt --jq '.[] |
  "#\(.number) \(.headRefName)\(if .isDraft then " (draft)" else "" end), updated \(.updatedAt[0:16])Z: \(.title)"'

heads=$(gh pr list -L 50 --json headRefName --jq '.[].headRefName')
echo; echo "== Branches pushed in the last 3 days, not merged, without an open PR"
since=$(( $(date +%s) - 3*86400 ))
git for-each-ref --no-merged origin/main --sort=-committerdate \
  --format='%(committerdate:unix) %(refname:lstrip=3) %(committerdate:relative)' refs/remotes/origin |
  while read -r t b rel; do
    [ "$t" -ge "$since" ] || continue
    grep -qxF -- "$b" <<<"$heads" || echo "$b ($rel)"
  done

echo; echo "== Files changed by more than one open PR (generated files left out)"
for b in $heads; do
  git rev-parse -q --verify "origin/$b" >/dev/null || continue
  git diff --name-only "origin/main...origin/$b" | grep -vE 'INDEX\.md$|^PROGRESS\.md$' | sed "s|\$|\t$b|" || true
done | sort | awk -F'\t' '{n[$1]++; w[$1]=w[$1]" "$2} END{for(f in n) if(n[f]>1) print f":"w[f]}' | sort

echo; echo -n "== Next free blocker number (all branches and claims): B"
{ git for-each-ref --format='%(refname)' refs/remotes/origin refs/heads | while read -r r; do
    git ls-tree --name-only "$r" NOTES/blockers/ 2>/dev/null || true
  done | sed -nE 's|.*/B([0-9]+)[^0-9].*|\1|p'
  gh issue list -L 100 --label in-progress --json comments \
    --jq '.comments? // .[].comments | .[].body | select(startswith("Claim:"))' | grep -oE 'B[0-9]+' | tr -d B || true
} | sort -n | tail -1 | awk '{print $1+1}'
