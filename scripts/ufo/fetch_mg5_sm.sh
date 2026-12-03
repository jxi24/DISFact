#!/usr/bin/env bash
# Fetch the SM UFO shipped with MadGraph5_aMC@NLO v3.6.0 (models/sm) into DIR and verify the
# SHA-256 of every file read by scripts/ufo2lean.py. Usage: scripts/ufo/fetch_mg5_sm.sh DIR
# Then: python3 -I scripts/ufo2lean.py DIR -o DISFact/Graphs/Model/SM.lean --source '...'
set -euo pipefail
DIR="${1:?usage: $0 DIR}"
BASE="https://raw.githubusercontent.com/mg5amcnlo/mg5amcnlo/3.6.0/models/sm"
HERE="$(cd "$(dirname "$0")" && pwd)"
mkdir -p "$DIR"
for f in __init__.py particles.py parameters.py couplings.py lorentz.py vertices.py; do
  curl -sSf -o "$DIR/$f" "$BASE/$f"
done
(cd "$DIR" && sha256sum -c "$HERE/mg5-3.6.0-sm.sha256")
