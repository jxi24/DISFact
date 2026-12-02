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
mkdir -p .lake && { [ -L .lake/packages ] || ln -s "$DISFACT_ROOT/packages" .lake/packages; }
lake exe cache get
echo "setup done: $(lean --version)"
