---
name: icer-build
description: Run the full DISFact build on the ICER cluster before every push (never `lake build` on the laptop). Use before pushing or opening/updating a PR, and to pull compiled files for lean-lsp checks.
---

# ICER build

When: before every push, and whenever you need compiled files in your worktree for lean-lsp.

1. From the worktree root (not `REPO` main), run one command, output filtered:
   `PULL=1 scripts/icer/remote.sh build 2>&1 | grep -E -A12 "^error|Build completed|build failed" | head -150`
   `PULL=1` also copies the compiled files into the worktree so `lean_diagnostic_messages` / `lean_goal`
   work on absolute worktree paths. Later, `scripts/icer/remote.sh pull-build` only transfers files.
2. Expect a queue wait (one of our jobs at a time) plus about a minute of build. Do not poll in a loop;
   run it in the background and continue with independent work.
3. On failure: read only the first error block, fix it, rebuild. `FULL=1` gives the log tail if the
   filter shows nothing. Never open the whole log. Exit 137 locally means the memory cap was hit.
4. The push needs "Build completed" with no `error`. `sorry` warnings are fine only for TODO items.
5. ICER unreachable: `scripts/lake-capped.sh build`. Never plain `lake build` or `lake env lean` on the laptop,
   never the MCP `lean_build` tool. Do not change the resource request or run other compute on the cluster.
