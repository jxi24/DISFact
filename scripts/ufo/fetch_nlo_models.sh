#!/usr/bin/env bash
# Download and verify two NLO SM UFOs in new subdirectories of DIR.
# Usage from the worktree root: scripts/ufo/fetch_nlo_models.sh .
set -euo pipefail
dir="${1:?usage: $0 DIR}"
here="$(cd "$(dirname "$0")" && pwd)"
fr="https://feynrules.irmp.ucl.ac.be/raw-attachment/wiki"
mg5="https://raw.githubusercontent.com/mg5amcnlo/mg5amcnlo/3.6.0/models/loop_sm"
fr_dir="$dir/.ufo-sm5f-nlo"
mg5_dir="$dir/.ufo-loop-sm"
archive="$fr_dir/SM5F_NLO.tar.gz"

mkdir -p -- "$dir"
mkdir -- "$fr_dir" "$mg5_dir"
if ! curl -fsSL --max-time 60 -o "$archive" "$fr/StandardModel/SM5F_NLO.tar.gz"; then
  curl -fsSL --max-time 60 -o "$archive" "$fr/SM/SM5F_NLO.tar.gz"
fi
for file in __init__.py particles.py parameters.py couplings.py lorentz.py vertices.py \
            CT_vertices.py CT_couplings.py CT_parameters.py; do
  curl -fsSL --max-time 60 -o "$mg5_dir/$file" "$mg5/$file"
done
(cd "$dir" && sha256sum -c "$here/nlo-models.sha256")

python3 -I - "$archive" "$fr_dir" <<'PY'
from pathlib import PurePosixPath
import sys
import tarfile

with tarfile.open(sys.argv[1], "r:gz") as archive:
    members = archive.getmembers()
    for member in members:
        path = PurePosixPath(member.name)
        if path.is_absolute() or ".." in path.parts or not (member.isdir() or member.isfile()):
            raise ValueError(f"unsafe archive member: {member.name!r}")
    archive.extractall(sys.argv[2], members=members, filter="data")
PY
