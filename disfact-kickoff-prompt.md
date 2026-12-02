# Kickoff prompt for Claude Code: DISFact Lean formalization

## Before you paste this

1. Install Claude Code on your laptop and make an empty folder, e.g. `~/DISFact`.
2. Export the blueprint doc ("Lean Formalization of DIS Factorization — Statement & Blueprint") as Markdown and save it to `~/DISFact/docs/blueprint.md`. The agents on your laptop can't read the claude.ai doc, so they need this copy.
3. Optional: install a Lean MCP server (e.g. the community `lean-lsp-mcp`) so the agents can see goal states without running a full build each time. Everything below also works without it.
4. Open Claude Code in `~/DISFact` and paste everything below the line.

---

You are the lead engineer on DISFact, a Lean 4 + Mathlib formalization of leading-twist collinear factorization for inclusive DIS, following Collins–Soper–Sterman and Collins, *Foundations of Perturbative QCD* (2011). The specification is `docs/blueprint.md`. Read it fully before doing anything else. I am the QCD expert. You own the Lean engineering, and you coordinate subagents.

## Ground rules (also write these into CLAUDE.md in the repo root)

- The blueprint is the source of truth. Never change the statement of a hypothesis (H1–H5), the main theorem `dis_factorization`, or any definition I have approved without asking me first. Never make a statement weaker, more special or vacuous just to get a proof through. If a statement looks false or unprovable as written, stop work on it and write the reason in `NOTES/blockers.md`.
- Never use `axiom`, `admit`, `native_decide` or `implemented_by`. Hypotheses are `structure`s passed as arguments. `sorry` is allowed only in lemmas marked TODO in `PROGRESS.md`.
- `lake build` must pass before every commit. Commit small and often, with messages that name the blueprint lemma (e.g. "P0a: radial integral agrees with Lebesgue at integer dimension").
- Find Mathlib lemmas with `exact?`, `apply?`, `rw?`, and by grepping `.lake/packages/mathlib`. Never invent lemma names. Check them by compiling.
- After 3 failed approaches to one lemma, record what you tried in `NOTES/blockers.md`, leave the `sorry`, and move on.
- Keep `PROGRESS.md` current: one row per blueprint item with columns Lean name, file, status (stated / sorry / proved), and notes.

## Phase 0: set up (do this yourself, no subagents)

1. Install elan if it is missing. Create the project with `lake new DISFact math`, pin the current stable Mathlib release in `lakefile`/`lake-manifest`, and run `lake exe cache get`.
2. Create the module layout from the blueprint's "Lean project architecture" section: Foundations, DimReg, Graphs, Renorm, Regions, Ward, Subtraction, Assembly, `Main.lean`.
3. Initialize git, add a `.gitignore` for `.lake/`, and commit.
4. Add a `scripts/check_axioms.lean` that runs `#print axioms dis_factorization` and fails if anything other than `propext`, `Classical.choice` or `Quot.sound` appears.

## Phase 1: statements only (do this yourself, no subagents)

Write every definition, every hypothesis structure (H1–H5), and every lemma statement (P0–P5 and the supporting lemmas in each blueprint chapter), with `sorry` for every proof. Add a docstring to each one naming its blueprint ID and giving the informal statement. The order of quantifiers in `dis_factorization` must be ∃ C, ∀ target: the coefficients are chosen before the target. Get `lake build` passing.

Then STOP. Send me a summary listing each hypothesis and the main theorem, as Lean code and in one plain-English sentence each. Wait for my approval before Phase 2. This is the milestone where I check the statements with Dave Soper.

## Phase 2: proofs in parallel (after my approval)

Use subagents to work in parallel. Give each one its own git worktree and branch, one blueprint chapter, the ground rules above, and the instruction to return a short report: what it proved, what is still `sorry`, and any blockers. Merge a branch only when `lake build` passes on main after the merge. The first wave covers the self-contained chapters:

- **Agent A, DimReg (P0, P0a, P0b, P0c).** Start with the concrete class of radial integrands f(r) = r^a (r² + M²)^(−b). Their radial integral has a closed form in Beta/Gamma functions:
  ∫₀^∞ r^(s−1) (r² + M²)^(−b) dr = M^(s−2b) Γ(s/2) Γ(b − s/2) / (2 Γ(b)).
  Prove that formula where it converges, define the continuation through it, and prove agreement with Lebesgue integration at integer dimension using Mathlib's polar decomposition of volume on ℝⁿ (unit sphere × radius). Then generalize to the split-at-λ definition from the blueprint and prove that scaleless integrals vanish.
- **Agent B, Foundations.** Light-cone coordinates, the d-dimensional Dirac trace rules (stated as a structure), and the SU(3) color factors C_F = 4/3, C_A = 3, T_F = 1/2, derived from Mathlib's Lie algebra library where possible.
- **Agent C, Subtraction identity (P2).** This is pure combinatorics over a finite partially ordered set of regions. State it abstractly, for any finite poset and any family of idempotent-like approximators, so it doesn't depend on the graph chapter, and prove it there. Then specialize it.
- **Agent D, Graphs.** The half-edge graph type, cut graphs, and the lemma that each order has finitely many graphs. Check first whether PhysLean has reusable Feynman-diagram structures, and report what it found before building its own.

When the first wave finishes, update `PROGRESS.md`, summarize for me what was proved, what is blocked and why, and propose the second wave (Ward identity P1, Renorm definitions, Regions definitions). Ask me any physics questions that came up. Don't guess at physics: if a definition depends on a convention (normalizations, signs, light-cone conventions), ask.
