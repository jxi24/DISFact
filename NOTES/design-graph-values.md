# Design: graph values G.35 `disIntegrand`, G.34 `disGraphValue`, G.36 `pdfGraphValue` (Agent G, wave 3)

Status: DRAFT (Agent G, 2026-12-03), for the project lead and Agents H, I and M. No approved
statement is changed. Sources:
- `NOTES/plan-wave3.md` (on `claude/magical-brahmagupta-clbrjw`);
- `NOTES/design-lightfront.md`, as amended;
- `NOTES/report-agent-G-O1.md`;
- `NOTES/blockers.md` B12 (option (iii)), B15 (b′), B18 (Agent I, pending);
- `NOTES/questions.md` Q-G1, Q-G2, Q-M3.

## 0. What this PR delivers, and what waits

| Item | Status in this PR |
|---|---|
| One-loop light-front `l⁻` kernel [LF.19–LF.21]: the residue sum in propagator form and the support property | proved |
| B15 (b′) Cauchy lemma [LF.22–LF.24] and the detour in a real variable with its Jacobian [LF.25–LF.26] | proved |
| **`GraphExpr` API** (B18 S1, owned by G), `DISFact/Graphs/GraphExpr.lean` [GE.1–GE.20]: `MomentumRouting`, `lineMomentum`, `Term`, `GraphExpr`, `eval`, `evalD`, `disExpr`, `pdfExpr` | landed; interface N1–N6 (§6) |
| G.34, G.35 and G.36 bodies, moved to `DISFact/Graphs/GraphValues.lean` | `evalD D disExpr`, `eval disExpr`, `evalD D pdfExpr` (G.36 confirmed by the project lead, 2026-12-03, relayed) |
| Per-term evaluators [GE.14] `termEval` and [GE.15] `termEvalD` | **TODO-def** (specified in their docstrings): next step |
| Momentum routing | computable canonical spanning-tree routing [GE.7a–GE.7p], checked by `decide`; verified on the handbag and the real-emission graph [GE.21, GE.22]. The general theorem (it always passes for connected well-formed cut graphs) is TODO. |

**Caution.** `PROGRESS.md` lists G.34–G.36 as `def`, because their bodies no longer contain
`sorry`. Their content still sits in the TODO-defs [GE.14]/[GE.15], so they are not yet
meaningful.

## 1. Architecture: why the bodies factor through a structured expression

Every graph value is built in the same steps:
1. **Momentum routing** of the cut graph: each half-edge momentum is a linear form in the loop
   variables plus a multiple of `q` (Agent D §4.1). Its existence needs a spanning-tree argument
   on `FGraph`.
2. **Factorized Feynman-rule terms**, before index contraction. These are vertex factors,
   propagator numerators, cut-line numerators, `T.amp` with open spin and colour indices, and the
   photon projector. The collinear approximator `approx` [RG.11] acts **here**, not on the
   traced scalar (Agent I, B18). It replaces hard-part momenta by `(k⁺, 0, 0_T)`, inserts the
   spinor projector, and applies the `−g → n` replacement.
3. **Evaluation** in one of two modes:
   - `eval` (G.35, `d = 4`): contract the indices with `DiracModel4`. Then do each virtual loop's
     `l⁻` integral by residues (§2) and each cut line by its `δ⁺` (LF.9–LF.12). Then apply the
     option (iii) subtractions (§3) and the B15 deformation (§4). The result is a function of the
     real loop variables.
   - `evalD` (G.34, G.36, `d = 4 − 2ε`): contract with `DiracModelD.rules d` (Q-M3, the same
     numerator as the subtraction terms). The order is `l⁻` by residues or `δ⁺`, then `l_T` by
     `radialDimReg` at `r = 0` in phase C, then `l⁺` by the `ε`-continued endpoint integral (E2).
     Blob legs stay 4-dimensional Lebesgue integrals. Q-G1 (LSZ) applies to external and cut
     lines.

Writing G.35 directly as a traced scalar would make `approx` impossible to define (B18). So
**G.35 = `eval disExpr` and G.34 = `evalD disExpr`**. Steps 1–2 are the `GraphExpr` and
`MomentumRouting` of Agent I's proposal S1. Who owns them is the lead's decision; the
orchestrator recommended G. Until then, this PR builds the analytic kernels that step 3 uses.
It writes no body that would fix the shape of `GraphExpr`.

## 2. Eliminating the minus components

`LoopMomenta Γ` holds `(k⁺, k_T)` per loop [G.31]. Each loop's minus component is removed in one
of three ways:
- **(a) a virtual QCD loop** (no target leg, no cut line): by residues, [LF.20]. The integrand is
  rational in `l⁻` once the instantaneous terms are split off. Those are dropped (Q-G2).
- **(b) a loop through a cut line:** the cut `δ⁺` is solved for the component that is not a
  coordinate (cut-line rule, 2026-12-03): [LF.9], [LF.10]; in phase C, [LF.11], [LF.12].
- **(c) a target-leg loop with no `δ⁺` left** (multi-leg blobs, e.g. the 4-leg K-gluon graphs at
  gPower 2): `T.amp` is not analytic in `k⁻` (H3), so the `k⁻` integral cannot be done by
  residues. **Proposal:** do it by Lebesgue inside the integrand,
  `disIntegrand(k⁺, k_T) := ∫ dk⁻ (…)`. **DECIDED (project lead, 2026-12-03, relayed): Q-G3
  approved.**

## 3. Option (iii) subtractions

These follow the G.35 docstring, which is already approved. For each one-loop UV-divergent
subgraph `γ` (current vertex, quark self-energy), the subtraction is the large-`l_T` asymptote at
fixed `l⁺`, `a_γ(l⁺)/(l_T² + μ_γ²)`, with `μ_γ² = μ² e^{B_γ/A_γ}`. The constants `B_γ/A_γ` are
Agent M's item (1). They enter as parameters until M's closed forms land. Counterterm graphs
contribute `0`.

## 4. B15 (b′) deformation and the Cauchy lemma

- **Variable.** At one loop, take the internal loop's transverse variable `u = |l_T − c|²`
  (`l_T − c = √u ω`). After the residue, a non-pinch ring zero is a factor `1/(u − ρ − i0)` with
  `ρ = |μ| > 0` (report §2: `μ − i0` with `μ < 0`). Its pole `u = ρ + i0` lies **above** the real
  axis, so the contour is moved **below** it.
- **Detour.** The rectangle `[a, b] × [−h, 0]` with `0 < a < ρ < b`, for example `a = ρ/2`,
  `b = 3ρ/2`, `h = ρ/2`. It shrinks with the ring as `k² → 0⁺` (`ρ ∝ x(1 − x)k²`) and is empty at
  the pinch `ρ = 0`. If two rings of the same loop are close, `h` is taken smaller than their
  separation.
- **Cauchy lemma** ([LF.24]). Let `g` be continuous on the closed rectangle and holomorphic inside.
  Then `∫_a^b g(u)/(u − ρ − iη) du → ∫_detour g(z)/(z − ρ) dz` as `η → 0⁺`. The proof uses
  Mathlib's rectangle Cauchy theorem for each `η > 0` (the pole `ρ + iη` lies outside the
  rectangle), then dominated convergence on the three sides, whose denominators are bounded below
  by `ρ − a`, `b − ρ` and `h`.
- **As a function of real variables.** The detour is parametrized by the real `u ∈ [a, b]` with a
  piecewise-linear map `z(u)` and its Jacobian `z′(u)`, so the deformed integrand
  `g(z(u)) z′(u)/(z(u) − ρ)` is a function of the real loop variables, as B15 requires.
- **Analyticity in `u`.** Numerators depend on `l_T` through `u`, `√u ω` and
  `ω · (external k_T)`. The square root is analytic on the rectangle because `Re z ≥ a > 0`.

## 5. Questions and coordination
- **Q-G3** (§2(c)): decided 2026-12-03. The `k⁻` of target-leg loops with no `δ⁺` is integrated by Lebesgue inside the integrand.
- **B18:** who owns `GraphExpr` and `MomentumRouting`, and their final shape. G.35, G.34 and G.36
  are written as `eval`/`evalD` of `disExpr` as soon as that is decided.
- **Shared helpers with H** (propagators, vertex factors, numerator traces): proposed file
  `DISFact/Graphs/FeynmanHelpers.lean`. Whoever lands first owns it.
- **Agent M, B12.5:** the cut-line convention for the real target. It affects step 3 for cut
  lines with self-energy insertions.

## 6. The `GraphExpr` API (B18 S1), against Agent I's interface request

| Request | Provided |
|---|---|
| N1 free module | [GE.13] `GraphExpr Γ := Term Γ →₀ ℂ` |
| N2 evaluations | [GE.16] `eval : GraphExpr Γ →ₗ[ℂ] Integrand Γ`; [GE.17] `evalD D : GraphExpr Γ →ₗ[ℂ] (ℂ → ℂ)`. `D` is a parameter, because G.34's signature takes `D`. Single-term lemmas [GE.17a], [GE.17b]. |
| N3 graph expression | [GE.19] `disExpr th ct T Γ i x Q μ`; [GE.20] `pdfExpr`. `disIntegrand = eval disExpr`, `disGraphValue = evalD D disExpr`, `pdfGraphValue = evalD D pdfExpr`, all by definition. |
| N4 (a) momentum substitution | `Term.vsub : Fin nV → MomSub Γ` (vertex factors) and `Term.lsub : Fin nH → MomSub Γ` (propagators). `MomSub Γ` is a componentwise-linear substitution of the loop momenta [GE.10], so the collinear projection is `CompScale.collinear` [GE.9b, GE.9c]. A collinear `H` takes the routing's coordinate lines [GE.6] for the `A → H` inflows. |
| N4 (b) Dirac insertion | `Term.ins : Fin nH → Matrix (Fin 4) (Fin 4) ℂ`, inserted between the vertex factor and the line, `1` by default. |
| N4 (c) K-gluon | `Term.gnum : Fin nH → GluonNum`, `.feynman` or `.kGluon` (`k^μ` at the vertex of the marked half-edge, `n = wilsonDir`). |
| N5 PDF counterterm | `Term.pdfCt : Option (PdfCt Γ)` with `A` and `kernel ε z`. `eval` gives 0; `evalD` replaces `A`. |
| N6 line momenta | [GE.8] `lineMomentum R q h ℓ` on full loop momenta [GE.1]. [GE.1a] `fullOf` assembles `(k⁺, k_T)` with chosen minus components; [GE.8a] coordinate lines. Which `k⁻` to use for `regionScale` (on-shell value [LF.7], or a residue value) is I's choice. |

`Term.base` [GE.12a] is the unmodified term. `photonMom` [GE.3a] is the Q9 photon momentum, with
`q² = −Q²` [GE.3b].

## 7. Plan for the per-term evaluators GE.14 `termEval` and GE.15 `termEvalD`

These hold the whole Feynman-rule engine for arbitrary cut graphs. The layers below are listed
in build order; each can be its own PR.

1. **Routing existence.** Done for concrete graphs: [GE.7p] computes a BFS spanning-tree routing
   whose chords are the coordinate lines, and checks it by `decide` ([GE.21], [GE.22]). Still TODO:
   the general theorem. Cut lines should be chords wherever possible, so
   that each cut `δ⁺` fixes one coordinate minus component ([LF.9]).
2. **Pre-integrand (tensor network)** at full, possibly complex, loop momenta and finite `η`.
   - Sum over index assignments (spin `Fin 4`, Lorentz `Fin 4`, colour `Fin 3`/`Fin 8`; Q17) of the
     product of the vertex factors (Q4–Q7: `qqg`, `ggg`, `gggg`, ghost, current and counterterm
     vertices, eikonal, `pdfOp`), the propagators `1/(p² + iη)` at `propMom`, the cut-line
     numerators, `ins` and `gnum`, and `T.amp` on the target legs. The target legs come from the
     target vertex's half-edges, with their side.
   - Then the `F_i` projector (Q9), the labelling factor and the fermion-loop sign.
   - In `d = 4` the Lorentz contraction is `DiracModel4.contract`. In `d = 4 − 2ε` it is
     `DiracModelD.contract d`, which needs each gluon line's two ends in one Dirac string. That
     holds for the one-loop graphs (a single fermion line through the hard part); the general
     case is open.
3. **Instantaneous terms dropped (Q-G2)** by construction: quark lines in virtual loops get the
   on-shell numerator `p̸_on` (`p̸ = p̸_on + γ⁺p²/(2p⁺)`, report §4.2). The `l⁻` integrand then
   decays like `|l⁻|^{−2}` for loops with at least two lines, and [LF.20] applies. For general
   `ξ` the gauge term `k^μk^ν/k²` needs the same split (open; phase C is Feynman gauge).
4. **Minus components:**
   - cut coordinates are fixed by `δ⁺` (Jacobian [LF.10]);
   - virtual loops: `limUnder (𝓝[>] 0)` of the Lebesgue `l⁻` integral at `η`, which equals the
     residue sum by [LF.20];
   - target loops with no `δ⁺`: Lebesgue (Q-G3).
5. **Option (iii) subtractions:** the fixed-`l⁺` transverse asymptotes of the vertex and
   self-energy subgraphs, with `μ_γ` from Agent M's closed forms.
6. **B15 (b′) deformation:** per virtual loop, find the ring zeros of the residue-evaluated
   denominators (`μ_ij < 0`, report §2). On the detour [LF.25] in `u = |l_T − c|²` with
   `a, b, h ∝ |μ_ij|`, evaluate the layer-2 pre-integrand at the complex `l_T` and multiply by the
   Jacobian. [LF.26] gives agreement with the `η → 0` value. **Open point:** a one-loop
   integrand can have several rings with different centres `c_ij`. The single-variable detour of
   the B15 decision covers one ring per loop, or several with a common centre, as in the DIS
   vertex (one ring, `Δ = k`). For distinct centres the detours must be nested or separated in
   `l_T`; this goes on the B15 REVISIT list.
7. **`termEvalD`:** the same layers with `DiracModelD`, then `l_T` by `D` at `r = 0` and `l⁺`
   by `endpointDR`. Phase C also needs the LSZ factors (Q-G1) and the struck-quark `δ(1 − z)`
   weight [LF.12]; G.37/G.38 (Agent H) do this for partonic targets and should share layers 2–4.

Rough size: layers 1–4 are the bulk (several hundred lines of definitions plus lemmas). Layers 5
and 6 depend on M's constants and on the B15 REVISIT. A split between agents is worth
considering: one agent on layers 1–2, G on layers 3–6.
