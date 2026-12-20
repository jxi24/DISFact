# DISFact lead handoff — 2026-12-20

Paste this into a fresh session as the first message ("You are the DISFact lead; continue from this handoff").
Read `CLAUDE.md` (auto-loaded). Do not read this session's transcript.

## Your role and standing instructions from the project lead
- You coordinate `disfact-worker` agents. Run at most two at a time. You review their work and merge only with the project lead's go-ahead.
- **Merge PR #167 only when p3 (k = 2) and E.h2 are both proved.** Before merging, check:
  - no `sorry` left in them;
  - no statement or definition from main or the blueprint changed;
  - CI is green;
  - main is merged in first if it moved.
- **Prefer fresh agents.** When an agent stops (budget, rate limit, restart), start a new one with a short brief. Do not resume it with SendMessage. If a report shows more than about 150k tokens used, the next stretch goes to a fresh agent.
- The lead decides helper-level and route choices themselves and records them in the notes. Stop and ask the project lead only if a statement or definition from main or the blueprint would change, or if a physics convention is unsettled.
- Cloud-session tooling:
  - ICER is unavailable.
  - Build with `export PATH=$HOME/.elan/bin:$PATH; scripts/lake-capped.sh build`. It is serialized across worktrees, so two agents building at once queue up.
  - Use only `gh api`; `gh pr` and GraphQL are blocked.
  - Mark a PR ready with `gh api -X POST repos/jxi24/DISFact/pulls/N/ccr/ready_for_review`.
  - Merge with `gh api -X PUT repos/jxi24/DISFact/pulls/N/merge -f merge_method=merge -f sha=SHA`.

## Branches and worktrees (all pushed, worktrees clean)
| branch | worktree | head | contents |
|---|---|---|---|
| `agent-p3-k2` (PR #167, draft) | `/home/user/DISFact-p3k2` | 93a48c7 | p3 vertexLeft cancellation chain, plus the 12-skeleton classification (merged in) |
| `agent-p3-k2-eh2` | `/home/user/DISFact-p3cls` | 1c00196 | E.h2 work; contains `agent-p3-k2` up to e4424ca and main |

- Both branches contain all of main as of 2026-12-20.
- `agent-p3-k2-eh2` lacks 3 newer `agent-p3-k2` commits. Merge `origin/agent-p3-k2` into it, or the reverse, at the end; there have been no conflicts so far.
- Agents on `agent-p3-k2` must run `git pull --no-rebase` before pushing.
- **Blocker numbering:** main has its own B68 (P4 Born matching, decided (A): massless factorTerm). This branch's classification blocker is **B85**.
- Old worktrees `/home/user/DISFact-*` (e.g. `-cxp2h`, `-b65`, `-p2j*`) are stale. Reuse them for test merges.
- `DISFact-cxp2h` has a local branch `test-p3k2-main`, already pushed as e4424ca. It can be deleted.

## p3 (R.15a.3.p3, `tendsto_sum_nonCtGraphs_remainderUVValueD`, Factorize.lean), on `agent-p3-k2`

**Route.** T₁V and T₀T₁V enter with opposite signs. The cancellation lemma h5k (`UVCancelVertexLeft.lean`) cancels them if their UV coefficients agree almost everywhere (a.e.). Do not use h5b (junk-0).
- The concrete h5k hypothesis on `vertexLeft` is being proved through steps A1–A6 (plan in B62).
- Numeric check: `scripts/b62_full_check.py` PASSES in the massless frame. The u⁰, u¹ and u² coefficients agree pointwise.

**Done.**
- Closed forms h5z*–h5zz47, restated to `factorTerm` kinematics after the main merge (list in B62, 2026-12-20).
- Routing facts h5zz35–h5zz39.
- Degree bounds and pole conditions h5zz48–h5zz50.
- The a.e. tools and plus components h5zz51 (`UVCancelVertexLeftAE.lean`).
- `GE.entry_classify`: every kept k = 2 graph without counterterm vertices is a labelling of one of 12 skeletons, grouped 4 vertex ∨ 8 self-energy (`UVClassify*.lean`).

**Next, in order** (resume from the newest section of `NOTES/blockers/B62.md`):
1. **The k̂⁺ = 0 branch.** Here x = 0, so in Lean q⁻ = 0, the `if 0 < p₀⁻` factor of `hardMap` is 0, and both `uvBarInput` vanish. Lemmas needed:
   - `q₂ = q₄ = 0` and `q₇ = ±1` (by `decide` via `vertexLeft0_qCoeff_sub`);
   - `plusCoeff t₁ 0 7 = −1`;
   - `minusValue` of 0 is 0.
2. **The final `hbar` wrapper** via `ae_ae_of_ne_ne` (two excluded points in lp) and `Filter.Eventually.mono`.
3. **Risk:** the agent assumed h5k's loop `u` is loop 1 (the gluon loop). Check whether h5k needs every `u`; if so, loop 0 is still open.
4. **A6**, the large-`tt` expansion (the `L`, `A` conjuncts of `hbar`): plan it as named lemmas in B62, then prove it.
5. **Chain pairing:** a Lean statement that the remainder terms on the regions {0} ⊂ {0,3} are b, t₀, t₁ and t₂, so that h5k is actually called. Support: `UVCancelRemainderSupport.lean` (`ApproxReach`).
6. **The other skeleton pairings:** the 3 other vertex skeletons and the 8 self-energy skeletons. The 4 cut-line self-energy skeletons are proved 0 via [GE.E27b] (h6p).
   - The vertex+self-energy (Ward) and T₀V+T₂S pairings go via h5c, the ε-expansion of A_ε.
   - Mirror skeletons may follow by relabelling.
7. **Assembly** of p3 in Factorize.lean.

## E.h2 (R.15a.3.E.h2, `tendsto_sum_notKeep_remainderUVValueD_two`, Factorize.lean), on `agent-p3-k2-eh2`

**Plan:** the corrected plan is at the end of `NOTES/blockers/B67.md`. Read "E.h2j progress 3" first.
- Graphs that fail `Keep` have no regions, so their remainder is their DIS expression (h2a–h2c).
- Counterterm side (lead decision, option (a)): 10 two-flavour families (`catEarsCt*FG`, `*Cut`). The classification h2h and the coefficients h2i2 (δ₁/δ₂) are proved.
- Ordinary side: 12 families, all defined with labellings (h2j21):
  - N1 vertex: classification proved (h2j27);
  - N2 quark triangle: classification proved (h2j31);
  - N4 self-energy: OPEN;
  - N3 and the spectator counterterm graph do not exist (they are not DIS graphs).

**Next, in order:**
1. **(2b) Gluon line plus self-energy entry gives N4.** The plan is in B67 "E.h2j progress 3". Put it in a new `UVCatEarsOrdinaryN4.lean` and copy the N1/N2 inner-lemma pattern.
2. **Top-level ordinary classification:** `GE.noCt_entry_vertices` + `GE.gluon_line_or_target` + h2j27 + h2j31 + N4 + `false_of_selfEnergy_gluons_target`.
3. **h2i:** `evalD = δ·T_G` for the 6 same-side counterterm families (model: [p2j.h8x], `PartnerIdentityMomenta.lean`).
4. **The ordinary values (h2k, via h5c) and the residue identities (h2l).** The 4 cut-side counterterm families are handled together with their N4 partners.
5. **h2m, Furry pairing for N2.** It is needed: there is no term-by-term shortcut, because `uvBarInput` keeps the external momenta.
6. **Assembly** of E.h2 in Factorize.lean.

## Agent pitfalls already learned (put the relevant ones into briefs)
- **Abbrev skeletons:** any term typed `Γ ∈ labellings (skeleton f)` explodes when elaborated (it unfolds 120 permutations). Always `generalize hG : skeleton f = Γ₀` and use the `_of_adj'` lemmas.
- **autoImplicit mismatch:** `scripts/lake-capped.sh env lean <file>` runs with autoImplicit on, but the full build has it off. Declare variables explicitly.
- **Matrix-instance timeouts:** state helpers for an abstract ℂ-module, not for `Matrix (Fin 4) (Fin 4) ℂ`.
- **Flavour-dependent computations:** transfer to an `f`-free graph, then use `decide` (see `vertexLeft_bfsFrom`).
- **Measure-zero conditions** (p⁺ = 0, coinciding poles) must be proved off an explicit null set. They must never become hypotheses of p3, E.h2 or h5k.

## Brief template for a fresh agent (fill in the bracketed parts)
> Goal: [one line, naming the thread and the next step from above]. Part of draft PR #167 (merges only when p3 and E.h2 are both proved).
> Worktree [path], branch [b], head [sha] (pushed). Work only there; [other branch's agent: don't touch its files]. Run `git pull --no-rebase origin [b]` before each push.
> Tooling: `export PATH=$HOME/.elan/bin:$PATH`; full build `scripts/lake-capped.sh build`; logs go to scratch/; ICER is unavailable.
> Read first: the newest section of [B62|B67] and the statements of [lemmas]. Read at most 80 lines per read.
> Steps: [numbered]. If a statement looks false, STOP and record it in the notes.
> Rules: no changes to main or blueprint statements or definitions; no metaprogramming, axiom, admit or native_decide; no new sorry; the build must pass before each push; update [B62|B67]; refresh #167's description via REST (gh api PATCH); do not merge.
> Stop at about 50 tool calls: checkpoint and report in ≤8 bullets.

## Wider picture (not this PR)
P4 `tendsto_sum_regionTermValue`, the `couplingPow` off-diagonal branch and R.15c are being handled in other sessions on main (B70–B84). Check `NOTES/blockers/INDEX.md` before starting anything there.
