#!/bin/bash
# One-time (idempotent) setup on an ICER dev node: elan, and the Mathlib cache in the shared packages
# directory. Run by `remote.sh setup` through ssh on hpcc-dev (downloads only; well under the dev-node
# CPU limit). Usage: bash setup.sh <checkout dir>
source /mnt/scratch/$USER/disfact/icer/env.sh
set -eo pipefail
mkdir -p "$DISFACT_ROOT/packages" "$DISFACT_ROOT/logs"
if ! command -v elan > /dev/null; then
  curl -sSfL https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh -o /tmp/elan-init.$$.sh
  bash /tmp/elan-init.$$.sh -y --default-toolchain none --no-modify-path && rm -f /tmp/elan-init.$$.sh
fi
cd "$1"
# (build jobs repoint this link at their node-local copy, so always reset it here)
mkdir -p .lake && ln -sfn "$DISFACT_ROOT/packages" .lake/packages
lake exe cache get
# the packages may have changed: drop the archive that build jobs unpack (they rebuild it)
rm -f "$DISFACT_ROOT/packages.tar.zst"
echo "setup done: $(lean --version)"
