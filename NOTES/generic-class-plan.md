# From one example target to a class of targets (#387, parts B and C)

Marks: [L] read or compiled in Lean, [P] paper argument, [N] numerical. No library file was changed and none of the new statements is proved.
Lean paths without a folder are `DISFact/Assembly/NonVacuity*.lean` in the branch with the finished example. Scope: quark and antiquark legs only (gluons: #288).

## Results
1. **Smoothness in `k⁻` is only a gate** [L definitions, P]. The evaluator returns 0 for a real cut unless `T` has power expansions in `k⁻`. Once they exist, no size or uniformity of their coefficients is used.
2. **A second condition is needed, at `k⁺ → P⁺`** [P, N]. H3 `holder` allows its constant to grow without any bound as the margin goes to 0. A target can satisfy H3, be smooth in `k⁻`, and still violate H1.
   Part A found the same gap on the ladder PDF (`scripts/generic_class_edgeholder.py`). So the theorem "H3 + smoothness ⟹ H1" is false as posed.
3. **"Almost every point" must be stated with care** [P]. The set `K² = (k+q)² = 0` has measure 0 in `k`, but the real cut needs an expansion exactly there, for every `x` and `Q`.
4. **Recommended S (a proposal, the project lead decides):** `MinusExpandable` + `EdgeRegular`, on two-quark amplitudes. The example target and a spectator model of the proton with a smooth spectrum satisfy both [P].
5. **Route: generalize the existing lemmas**, not a new proof. The graph algebra and much of the `ε → 0` analysis are already written for a general density [L]. The large-`Q` bounds and the PDF integrals are not.
6. **Cost, two-quark legs: 36–53 runs by the old way of estimating; about 16–25 if the old overestimate repeats.** Four-quark legs come on top: 8–20, poorly known.

## B1. What the evaluator needs of `T`
Read in Lean [L]: `RadialAdmissible` (continuous on `ρ > 0`; at `ρ → 0` and `ρ → ∞` finite sums of powers with remainder of every order `N`); `ContinuesPiece` (the continuation `G` must be meromorphic on all of `ℂ`);
`endpointDR` (remainder order `> −1` is enough); `limCont` (`η → 0` at `Re ε < 0`, then a meromorphic function on some ball around 0). If one of them fails, the value is 0.

Notation: `X = −q⁺`, `K = k + q`, `s = K²`. In a real cut the cut lines fix `k⁻ = (s + k_T²)/(2(k⁺−X)) − q⁻`, and `s` grows with `ρ²` (`outH` [L]). So only expansions **from the right** in `k⁻` occur.

| Part | Where `T` is evaluated | Needed beyond H3 |
|---|---|---|
| real cuts: struck line, ladder, vertex | along `k⁻(s)`, `s ≥ 0` | right expansions at almost every `k⁻` (slices at fixed `l_T`) **and** at `s = 0` (continuation of the whole `l_T` integral). Then Hölder at `s = 0` for the jet pole, with integrable constants |
| virtual cuts: struck line, vertex | only at `s = 0`, constant in `(l_T, ρ)` | no expansion |
| UV value, Born | only at `s = 0` | no expansion |
| region terms `T_{T}` | real emission: `lebesgueDR` [L], no gate | no expansion; `f⁰` Hölder at `x` and bounded on `[x,1]`, which H3 gives [L, `TreePdfHolder`] |
| PDF graphs, `T_{T,x}`, `T_{T,x,y}` | `k⁻` is integrated at fixed `l_T` inside the radial functional | no expansion in `k⁻`. The expansion at `ρ → ∞` uses all `k⁻` moments: given by H3 `decay` for `k⁺ < P⁺` [P] |
| `pdf_finite` at `ξ = 1` | `k⁺ = P⁺`, where H3 gives one power only | `f⁰(P⁺) = 0` (B135 item 2). Simplest: amplitude 0 at `k⁺ = P⁺` |
| cat's ears (four quark legs) | several `k_j⁻` move with `l_T` | nothing [P]: these real cuts have no pole at `ε = 0` (`generic-targets.md`, 4). A failed gate gives 0, an open one the integral; the same bound holds for both |

## B2. Which variables, and what H3 gives
- **Variables.** Expansions: `k⁻` only, at fixed `(k⁺, k_T)`. In `k⁺` Hölder continuity is enough (`f⁰` at `x`, and `x_N → x`); in `k_T` only integrability. The resulting power `p` is then small, of order `α`; the definition asks only for `p > 0`.
- **`holder` gives** continuity of the slices, also across `k² = 0`, where `T` vanishes by `spacelike`; the convergence at the jet pole `s → 0`; and the ball for `limCont`, with radius of order `α`, independent of `Q` [P].
- **`holder` does not give** expansions (`T(s) = T(0) + O(s^α)` only), nor any control of its constant `C(δ)` at total plus fraction `→ 1`. `gluon_zero` (2) has a power bound, but only for gluon legs and at fixed `δ₀` [L].
- **Uniformity.** Not needed for the expansions. Needed for the Hölder constant: at most a power of `1/(1−ξ)`. Interpolating with `decay` (`N₀ > 3/2`) then gives an integrable weight for a smaller exponent [P].

**Why H3 and smoothness are not enough** [P, N]. Fix one `(x, Q)`. Take a density `(1−ξ)^b`, times a fixed smooth function, times `cos(ω(ξ)·(k⁻ − k⁻|_{s=0}))`, with `ω = exp exp(1/(1−ξ))`.
For each margin `δ` the Hölder constant is finite. The pole-subtracted real cut contains `∫dξ (1−ξ)^b ω(ξ)^ε Γ(−ε)`. With `y = e^{1/(1−ξ)}` this is `F(ε) = ∫ e^{εy} dy/(y ln^{b+2} y)` times `Γ(−ε)`.
`F` stays bounded as `ε → 0⁻`, but `F' ~ 1/(|ε| ln^{b+2}(1/|ε|))` diverges. Computed for `b = 3`: `F → 0.25`; `F'·|ε| ln⁵(1/|ε|)` = 1.33, 1.11, 1.05, 1.02 at `|ε| = 1e-8, 1e-16, 1e-32, 1e-64`.
So `F` is not meromorphic at 0, `limCont` gives 0 for this cut, and the pole of the virtual cut remains.

## B3. Candidate texts (type-checked in Lean against the finished branch; scratch file, not in the library)
```lean
def RightExpandable (g : ℝ → ℂ) (u₀ : ℝ) : Prop :=
  ∀ N : ℕ, ∃ E : DR.IRExpansion (fun h => g (u₀ + h)), (N : ℝ) ≤ E.order
-- T.pairSlice f a p s c u := T.amp (quark pair a = true, antiquark pair a = false) (both legs at ⟨p.1, u, p.2⟩) s c
def MinusExpandableAE : Prop := ∀ f a s c, ∀ X q : ℝ, 0 < X → 0 < q →                        -- S1
  ∀ᵐ p : LF.Momentum, X < p.1 → p.1 < T.Pplus →
    RightExpandable (T.pairSlice f a p s c) (‖p.2‖ ^ 2 / (2 * (p.1 - X)) - q) ∧
    ∀ᵐ u : ℝ, RightExpandable (T.pairSlice f a p s c) u
def MinusExpandable : Prop := ∀ f a s c (p : LF.Momentum), 0 < p.1 → p.1 < T.Pplus →          -- S2
  ∀ u, RightExpandable (T.pairSlice f a p s c) u
def MinusRightSmooth : Prop := ∀ f a s c (p : LF.Momentum), 0 < p.1 → p.1 < T.Pplus →         -- S3
  ∀ u, ∃ g₀ : ℝ → ℂ, ContDiffAt ℝ (↑(⊤ : ℕ∞)) g₀ u ∧ T.pairSlice f a p s c =ᶠ[𝓝[>] u] g₀
def MinusSmooth : Prop := ∀ f a s c (p : LF.Momentum), 0 < p.1 → p.1 < T.Pplus →              -- S4
  ContDiffOn ℝ (↑(⊤ : ℕ∞)) (T.pairSlice f a p s c) (interior (tsupport (T.pairSlice f a p s c)))
structure EdgeRegular : Prop where                                                          -- needed with each of S1–S4
  edge : ∀ f a s c (p : LF.Momentum), p.1 = T.Pplus → ∀ u, T.pairSlice f a p s c u = 0
  holder : ∃ α M : ℝ, 0 < α ∧ α ≤ 1 ∧ 0 ≤ M ∧ ∀ f a s c, ∀ δ : ℝ, 0 < δ → ∃ C : ℝ,
    ∀ (p : LF.Momentum) (u u' : ℝ), δ * T.Pplus ≤ p.1 → p.1 < T.Pplus →
      ‖T.pairSlice f a p s c u - T.pairSlice f a p s c u'‖ ≤
        C * (1 - p.1 / T.Pplus) ^ (-M) * (|u - u'| * T.Pplus / T.m ^ 2) ^ α
def MinusNonpos : Prop := ∀ f a s c (p : LF.Momentum) (u : ℝ), T.pairSlice f a p s c u ≠ 0 → u ≤ 0   -- optional
```
| Text | Example target | Spectator model of the proton [P] | Minimal? |
|---|---|---|---|
| S1 | yes (S2 ⟹ S1 [L]) | yes | closest to what the gate asks; not shown necessary. Hard to read |
| **S2** | yes: S3 for its density [L], S3 ⟹ S2 by Taylor [P] | yes, also with thresholds (`√` behaviour at a new channel) | stronger than needed only on a null set |
| S3 | yes, for its density [L] | yes for a smooth spectrum; a `√` cusp to the right of a threshold violates it | no |
| S4 | **no**: ramp kink at `k⁻ = −1`, inside the support [L text, P] | only without inner thresholds | no |
| `EdgeRegular` | yes: density Lipschitz with one constant, 0 at `k⁺ = P⁺` [L] | yes if the vertex and the spectrum are Hölder in `k²` and `M_X²` | nearly: already `ω = exp(1/(1−ξ))` in the example of B2 gives a branch point at `ε = 0`; `ω = (1−ξ)^{−M}` does not |
| `MinusNonpos` | yes [L] | yes for `M_X ≥ M`: `2P⁺k⁻(1−ξ) ≤ −ξM² − k_T²` | not needed on paper |

- "Spectator model" means a continuous spectrum of `M_X²`. With one fixed `M_X`, `T` is a `δ` function in `k⁻` and already fails H3.
- **Recommendation:** S2 + `EdgeRegular`. `MinusNonpos` is a useful option: it gives `|k²| ≥ k_T²`, so every `1/|k²|` is integrable without the zero of `T` at `k² = 0`. It costs generality that a stable target does not use.
- A clause "amplitudes with gluon legs are 0" must be added separately for the scope of this study.

## C4. What is general already
"Density interface" = `StruckDens` (`StruckOuter`): any `G(k⁺,k⁻,k_T)` that is bounded, Lipschitz in `k⁻` with one constant, 0 for `k⁺ ≥ 1` and for `k⁻ ≥ 0`, and analytic from the right at every `k⁻` [L].

| Files (lines) | State | Special feature used | General version needs |
|---|---|---|---|
| `Ball`, `Limit`, `VertexBound`, `Scheme`, `DisFinite`, `StruckInner` | general in `T` or without `T` | – | `StruckInner`, `BallAdm`: smooth or analytic → power expansions |
| `StruckForm/Kin/Graph/Trace`, `LadderCut/Form/Trace`, `VertexRealForm/Pre`, `VertexVirtForm/Graph/Lines/Trace/Pre` | general in density and routing | matrix `γ⁻δ_{cc'}/6` (`GammaTarget`) | the other Dirac components: a trace per component, new numerators |
| `StruckOuter/Limit/Value`, `LadderDom`, `VertexRealAmp/Dom/Lim/Value`, `VertexVirt*` (5,400) | density interface | one Lipschitz constant; `minus`; vertex real cut: `QuadDens`, density quadratic at `k⁻ = 0` (linear was not enough) | Hölder with weight; `1/|k²|` integrated, not bounded pointwise |
| `LadderBound*`, `LadderPole` | example only | product `bW`: Gaussian in `k_T` times ramp in `k⁻`; `(1−k⁺)²` | bounds against the `decay` weight; small and `k_T` components |
| `VertexBoundReal*` (3,400), `VertexBoundVirt*` (2,700) | algebra of kernels general, final bounds example only | the same product, `limH`, `limU` | the same; largest item |
| `LadderRegion`, `VertexRegion/Sum/Pole`, `StruckRegion/Sum/Coef` | example only | closed forms `wF·(1−x)²` | kernels on `f⁰`: [P4] has them for every H3 target (`plan-nonvacuity.md`, 5) |
| `Pdf*` (2,000) | example only | `wG`, closed `k⁻` integrals, `P_qq ⊗ (1−t)²` | dominated integrals over a general density; plus distribution with Hölder `f⁰` |
| `Low*`, `Classify`, `Born`, `Families` | example only | one flavour, one leg list, no four-quark legs | all flavours, antiquark pairs, off-diagonal spin and colour; two-current graphs if four-quark legs are kept |

## C5. The two special arguments
- **Maximum principle: survives.** `zero_bound_of_lines` is about any family `f Q ε` [L]. It needs a ball with radius independent of `Q`, growth at most `Q^M`, and decay `Q^{−p}` on `Re ε = −δ` with `p` independent of `δ`.
  For Hölder densities the radius shrinks to order `α` [P]. Without `EdgeRegular` there may be no ball.
- **Complex conjugation: survives in another form.** `TargetSubgraph` and H3 have no hermiticity clause [L]; the mirror lemmas assume a real density (`hden` in `VertexMirrorReal`) and `GammaTarget`.
  Remedy [P]: define `T†` (sides exchanged, complex conjugate). H3 and S are symmetric under this, so prove the first order for **every** `T` and apply it to `T†`. No new hypothesis on `T`. A similar map (quark ↔ antiquark) may cover antiquark pairs.

## C6. Route and work packages
Generalizing keeps the graph algebra, the cut kinematics, the `η → 0` lemmas and the pole bookkeeping. A new proof with uniform weights would redo these for a gain only in the bounds. So: change the interface first, then replace the bounds file by file.

| WP | Content | Needs | Runs (old way) |
|---|---|---|---:|
| 0 | S in Lean, the example satisfies it, `T†`, units (`P⁺`, `m` general), new density interface | decisions 1–4 | 2–3 |
| 1 | gate: `splitDR` for profiles with power expansions (angular average instead of `halfPhi`) | 0 | 2–3 |
| 2 | Dirac components: which traces vanish; numerators for the rest | 0 | 4–6 |
| 3 | `k ≤ 1`, classification for all flavours and antiquarks | 0, 2 | 3–4 |
| 4 | `pdf_finite` at `k = 2`, `0 < ξ ≤ 1` | 0 | 4–6 |
| 5 | struck line | 1, 2 | 3–4 |
| 6 | ladder: limit and power | 1, 2, 4 | 5–7 |
| 7 | vertex, real cut: poles, then bound | 1, 2, 5 | 6–9 |
| 8 | vertex, virtual cut: poles, then bound | 2, 5 | 4–6 |
| 9 | second vertex order through `T†` | 7, 8 | 2–3 |
| 10 | assembly | all | 1–2 |
| | **Two-quark legs** | | **36–53** |
| 11 | four-quark legs: classification, tree, one-loop cat's ears and any other four-leg graph | 0, 3 | 8–20 |

Calibration: the example took 19 runs against an estimate of 34–50, a factor 0.4–0.55. Applied here: 16–25 runs for two-quark legs. I would not rely on the lower end, because the new bounds have no worked example to copy.

**Three biggest risks and the cheapest test**
1. **Bounds at `|k²| → 0` without the quadratic zero** (`QuadDens`), with only Hölder and weights. Paper: doing the `y` integral first leaves `|k²|^{−a}`, `a < 1`, which is integrable. Test: reprove `realRest_holo` (`VertexRealLim`) from the new interface; 1 run.
2. **The small and transverse Dirac components.** They need separate power counting; the example says nothing about them. Test: the ladder graph (one cut, no UV value) with one transverse component, numerators and bound; 1 run. Part A's numbers come first.
3. **Four-quark legs.** The number of graphs is not known here, in particular those with a gluon between the struck quark and a second quark line. If one of them is leading power, it needs region terms. Test: list them from `disGraphs` at `k = 2` on paper; half a run, no Lean.

## Results of the test runs (2026-12-30)
- **(a) Vertex real cut: works** [L, `GenericVertexReal.lean`]. H3 + `EdgeRegular` + `MinusExpandable` give the interface `GenDens` for every pair component (`genDens_of_target`), and the subtracted real cut is
  dominated and analytic at `ε = 0` without `QuadDens` (`realRest_holo_target`), on a ball independent of `Q`. `MinusNonpos` is not needed there. The dependence of the bound on `Q` is not tracked: this is now the main risk of WP 7 and 8.
- **(b) Ladder, other Dirac components: works** [L, `GenericLadder*.lean`]. Only vector components contribute (`dirDot_other`, `pairMat_octet`). For `γ_T` and `γ⁺` the `1/|k²|` terms of exact graph and gluon-in-PDF region
  cancel up to `(|k²|+k_T²)/Q² · ln` in the metric mode (`lKT_sub_region`, `lKP_sub_region`). Open: the link to the evaluator for a general density, the region outside phase space, the `γ⁺` momentum mode.
- **(c) Other target legs:** `NOTES/generic-class-graph-list.md`. Four-quark amplitudes with one gluon exchange are probably not suppressed under H3; gluon legs next to the pair are leading power.
- **Revised estimate, quark pairs (old way of estimating):** WP 0: 1–2, 1: 2–3, 2: 2–3, 3: 3–4, 4: 4–6, 5: 2–3, 6: 3–4, 7: 5–7, 8: 4–5, 9: 2–3, 10: 1–2; total **29–42** instead of 36–53.

## Decisions needed from the project lead
1. The text of S: S2 (recommended), S1, or S3; and whether it is a separate hypothesis of the new theorem or a clause of H3.
2. `EdgeRegular`: accept it as an additional condition? Without it (or a substitute) the theorem is false for some targets [P].
3. `MinusNonpos`: add it to save work, or keep the more general `spacelike` only?
4. Four-quark amplitudes: include them (WP 11), or first prove the theorem for targets with quark pairs only? A real proton has them, so the first version would be a partial result.

## Open questions
- Exact form of `T†` for the spin indices (Dirac conjugation) and the sign in `amp_exchange`: to be read off the convention of `amp`, not guessed.
- Is the mass `m` of `T` meant to be the proton mass in the argument for `MinusNonpos`? (`P = (P⁺, m²/(2P⁺), 0)` in Lean suggests yes [L].)

## Not checked
- The implications "H3 + S2 + `EdgeRegular` ⟹ H1 and power suppression" are not proved, not even completely on paper; the bounds above are sketches per graph.
- The counterexample is an argument about the continued integral, not a Lean proof. I did not write out all clauses of H3 for it, and not the smooth cutoffs.
- The state of the files in C4 comes from statements and searches, not from reading the proofs. The line counts include comments.
- Part A's results (numbers for general components, struck line, ladder, vertex) were not available except for one script header.
- Axial-vector and off-diagonal colour components; graphs with four-quark legs beyond cat's ears; behaviour for gauge parameter `≠ 1`.
