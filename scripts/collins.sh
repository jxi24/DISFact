#!/usr/bin/env bash
# Search Collins, Foundations of Perturbative QCD (docs/references/collins/README.md).
#   collins.sh grep <regex>          hits with printed page numbers (at most 40)
#   collins.sh eq <n.m>              printed pages where equation (n.m) is set
#   collins.sh page <p> [q]          text of printed pages p..q
set -euo pipefail
root=$(cd "$(dirname "$0")/.." && pwd)
pdf=$root/docs/references/collins/collins-foundations-pqcd.pdf
txt=${XDG_CACHE_HOME:-$HOME/.cache}/disfact/collins.txt
offset=15   # PDF page = printed page + 15
[ $# -ge 2 ] || { sed -n '2,5p' "$0" >&2; exit 2; }
command -v pdftotext >/dev/null || { echo "pdftotext (poppler) is missing" >&2; exit 1; }
if [ ! -s "$txt" ]; then mkdir -p "$(dirname "$txt")"; pdftotext -layout "$pdf" "$txt.$$" && mv "$txt.$$" "$txt"; fi

search() {  # regex, limit
  RE=$1 OFF=$offset LIM=$2 python3 - "$txt" <<'PY'
import os, re, sys
rx, off, n = re.compile(os.environ["RE"], re.I), int(os.environ["OFF"]), 0
for i, page in enumerate(open(sys.argv[1], errors="replace").read().split("\f"), 1):
    for line in page.split("\n"):
        if rx.search(line):
            n += 1
            if n > int(os.environ["LIM"]):
                sys.exit(print("... more hits, narrow the search"))
            print(f"p. {i - off}: {' '.join(line.split())[:150]}")
if not n: print("no hit")
PY
}

case $1 in
  grep) search "$2" 40 ;;
  eq) search "\\(${2//./\\.}[a-z]?\\)\\s*\$" 10 ;;
  page) pdftotext -layout -f $(($2 + offset)) -l $((${3:-$2} + offset)) "$pdf" - ;;
  *) sed -n '2,5p' "$0" >&2; exit 2 ;;
esac
