"""Write the proof-status data the artifact page renders (status.json), without any LLM.

Usage: python3 scripts/lead/status_json.py [OUT]   (default: <main checkout>/.claude/status/status.json)

Collects: counts per chapter from PROGRESS.md on origin/main; open sorry / TODO-def items; open PRs
with CI state (gh); the last merged PRs; open blockers (NOTES/blockers/INDEX.md); Codex chain states
(.claude/worktrees/*.chain-status, last line). Writes only if the content (ignoring the timestamp)
changed; exit status 0 = written, 3 = unchanged.
"""
import collections, datetime, glob, json, os, subprocess, sys

def sh(*a, cwd=None):
    return subprocess.run(a, cwd=cwd, capture_output=True, text=True).stdout

repo = sh("git", "-C", os.path.dirname(os.path.abspath(__file__)), "rev-parse", "--show-toplevel").strip()
main = sh("git", "-C", repo, "worktree", "list", "--porcelain").split("\n")[0].split(" ", 1)[1]
out = sys.argv[1] if len(sys.argv) > 1 else os.path.join(main, ".claude/status/status.json")
sh("git", "-C", main, "fetch", "-q", "origin", "main")
sha = sh("git", "-C", main, "rev-parse", "--short", "origin/main").strip()
show = lambda path: sh("git", "-C", main, "show", f"origin/main:{path}")

order = ["Foundations", "DimReg", "Subtraction", "Ward", "Regions", "Renorm", "Graphs", "Assembly", "Main"]
cols = ["proved", "def", "sorry", "TODO-def"]
per = collections.defaultdict(collections.Counter)
open_items = []
for line in show("PROGRESS.md").splitlines():
    f = [x.strip() for x in line.split("|")]
    if len(f) < 7 or "DISFact" not in f[3]:
        continue
    path = f[3].strip("`").split("/")
    ch = "Main" if path[1] == "Main.lean" else path[1]
    per[ch][f[5]] += 1
    if f[5] in ("sorry", "TODO-def"):
        open_items.append({"id": f[1], "status": f[5], "note": f[6][:90]})
tot = collections.Counter()
for c in per.values():
    tot.update(c)

def gh_json(*a):
    try:
        return json.loads(sh("gh", *a, cwd=main) or "[]")
    except json.JSONDecodeError:
        return []

prs = []
for p in gh_json("pr", "list", "--state", "open", "--json", "number,title,isDraft,statusCheckRollup,headRefName"):
    if p["number"] in (17, 42):  # parked (paper outline, QED extension)
        continue
    ch = {c.get("name"): (c.get("conclusion") or c.get("status") or "").lower() for c in p.get("statusCheckRollup") or []}
    prs.append({"number": p["number"], "title": p["title"][:90], "draft": p["isDraft"], "branch": p["headRefName"],
                "checks": " ".join(f"{k}={v}" for k, v in sorted(ch.items()))})
merged = [{"number": p["number"], "title": p["title"][:90], "date": p["mergedAt"][:10]}
          for p in gh_json("pr", "list", "--state", "merged", "--limit", "8", "--json", "number,title,mergedAt")]

blockers = []
for line in show("NOTES/blockers/INDEX.md").splitlines():
    f = [x.strip() for x in line.split("|")]
    if len(f) >= 3 and f[0].startswith("B") and f[1].lower().startswith("open"):
        blockers.append({"id": f[0], "summary": f[2][:120]})

agents = []
for st in sorted(glob.glob(os.path.join(main, ".claude/worktrees/*.chain-status"))):
    lines = [l for l in open(st).read().splitlines() if l.strip()]
    if lines:
        agents.append({"branch": os.path.basename(st)[: -len(".chain-status")], "last": lines[-1][:160],
                       "running": not lines[-1].split(" ", 2)[-1].startswith("STOP")})

data = {"main": sha, "totals": {k: tot[k] for k in cols},
        "chapters": [[ch] + [per[ch][k] for k in cols] for ch in order if ch in per],
        "open_items": open_items, "prs": prs, "merged": merged, "blockers": blockers, "agents": agents}
old = None
if os.path.exists(out):
    try:
        old = json.load(open(out)); old.pop("generated", None)
    except json.JSONDecodeError:
        pass
if old == data:
    sys.exit(3)
data["generated"] = datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%d %H:%M UTC")
os.makedirs(os.path.dirname(out), exist_ok=True)
json.dump(data, open(out, "w"), indent=1, ensure_ascii=False)
print(out)
