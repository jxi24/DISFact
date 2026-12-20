# Codex agents on DISFact

Codex reads `AGENTS.md` (repo root), which adapts the rules of `CLAUDE.md` and the Claude agent
definitions in `.claude/agents/` and `.claude/skills/` (it reads the skill files as recipes).

1. Write a task prompt from `TASK-TEMPLATE.md` (short: PR number, 3–5 ordered steps, stop conditions).
2. Launch: `scripts/codex/run-agent.sh <branch> <prompt-file>`, e.g.
   `scripts/codex/run-agent.sh codex-relabel /tmp/relabel.md`. Add `CODEX_MODEL=<model>` to pick a model.
   If ssh to ICER or `gh` fails inside the sandbox, rerun with `CODEX_FULL=1`.
3. Codex cannot write `.git` in its sandbox: after the run, review `git diff` in the worktree,
   commit it (trailer `Agent: Codex`), push, and open or update the PR from the report text.
4. Read the report (`.claude/worktrees/<branch>.codex-report.md`) and the PR. Codex PRs are
   reviewed and merged like any agent PR (diffstat check, ICER build, CI).

## Chained runs without an orchestrator (scripts/codex/chain.sh)

`MAX_RUNS=4 scripts/codex/chain.sh <branch> <prompt-file> [base-ref]` repeats run-agent.sh on one
branch with the same prompt (write prompts as "read the Resume section of <notes file> and continue").
Each round it merges origin/main (regenerating INDEX/PROGRESS on conflict), runs Codex, builds
(ICER, else lake-capped), commits with the `Agent: Codex (<model>)` trailer, pushes, opens a draft PR
or posts the report as a collapsed PR comment. It waits out Codex credit resets (`WAIT_CREDITS`,
default 5 h, `MAX_WAITS`) and stops on a new OPEN blocker, two failing builds, a run with no changes,
or a non-generated merge conflict. State: `.claude/worktrees/<branch>.chain-status` (last line) and
`.claude/handoff/codex-chain.log` (local only). Launch two chains a minute apart (they share `git fetch`).

## Lead scripts (scripts/lead/)

- `premerge.sh <pr>`: CI, large deletions, declarations removed for real, changed headers, sorry count,
  new blockers. Read-only; replaces reading the diff before a merge.
- `postmerge.sh [--pr]`: pull main, regenerate INDEX/PROGRESS (optionally as a PR), print the counts
  and the artifact's `chapters` array.
- `status_json.py`: the data of the GitHub Pages dashboard (https://jxi24.github.io/DISFact/), built and
  deployed by `.github/workflows/dashboard.yml` on every push to main, PR open/close and hourly. No model.

Run at most 2–3 agents at once in total (Claude and Codex together): they share the ICER queue,
which takes one job at a time. Do not point two agents at the same branch.

## Antigravity

`scripts/antigravity/run-agent.sh <branch> <prompt-file>` does the same with the Antigravity CLI
(`agy`), which also reads `AGENTS.md`. It runs without a sandbox, so ssh to ICER works directly;
the report goes to `.claude/worktrees/<branch>.agy-report.md`. Same prompt template, same review.
