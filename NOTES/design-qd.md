# Design: decisions on Agent D's questions (2026-12-02)

The project lead approved every recommendation below (2026-12-02). Items 1–6 are mechanical
statement revisions (Agent E). Item 7, the multi-scale H4/H5 redesign, is drafted separately and
shown to the project lead before it is committed.

## 1. Q-D1b: `target_side` (decided)
Add `target_side : ∀ v, Γ.g.kind v = .target → Γ.side v = true` to `IsDIS` and `IsPDF`.
This removes the double counting from the free side of the target vertex.
Docstrings cite "decision Q-D1b, 2026-12-02".

## 2. Q-D3: `attach_same_side` (decided)
Add `attach_not_cut : ∀ s, ∀ h ∈ Γ.attachments A s, ¬ Γ.IsCut h` to `IsRegion`: no `A`–`H`
propagator is a cut line. **Not** a side-equality clause: the target blob is one vertex that
straddles the cut, so `Γ.side` of the target vertex is meaningless (a side-equality clause would
reject every region, the handbag's included). `IsCut` already excludes target endpoints.

`Regions/Examples.lean` must be updated:
- `handbagFlip` now gives a non-DIS graph. Prove `¬ (handbagFlip f).IsDIS`, which shows the
  double counting is gone.
- Real emission: `{T, a}` is no longer a region. Re-prove the list of regions.
- Cat's ears: still no region. It stays as the D4 example.
- `regions_oneLoop_counterexamples`: keep only what is still true, and rename it accordingly.

## 3. Q-D2: labelling factor (decided)
Each graph value carries the factor `1/(nV! · nH!)`. Summed over labellings this gives
`1/|Aut|`. Record this in the docstrings of `disGraphValue`, `disIntegrand`, `pdfGraphValue`
and the partonic values. These are TODO-defs, so no body changes.

## 4. Q-D1: cut measure (decided, option B)
New TODO-def in `Graphs/FeynmanRules.lean`:
- `cutMeasure (Γ : CutGraph nf) : Measure (LoopMomenta Γ)` [G.31a].
- It is the loop-momentum measure with `2π δ⁺(k²)` on every cut propagator: positive energy,
  on shell, massless.
- Everywhere a DIS integrand is integrated or bounded a.e., use `cutMeasure Γ`:
  - `Integrable f` becomes `Integrable f (cutMeasure Γ)`;
  - `∫ ℓ, f ℓ` becomes `∫ ℓ, f ℓ ∂cutMeasure Γ`;
  - `∀ᵐ ℓ` becomes `∀ᵐ ℓ ∂cutMeasure Γ`.
- This covers H4, H5, R.15 (`F_eq_remainder_add_regionTerms`) and P3.

## 5. Q-D5: partonic values are `CoeffFn`-valued (decided)
- `partonicDISValue … (Q μ : ℝ) (ε : ℂ) : CoeffFn`.
- `partonicPDFValue … (μ : ℝ) (ε : ℂ) : CoeffFn`.
- The momentum fraction argument `z` is dropped, because the result is a distribution in `z`
  (δ(1−z) plus plus-distributions plus a regular part).
- Neither is used elsewhere yet.

## 6. Q-D6: orders counted in powers of g (decided)
The expansion parameter is `g_s/(4π) = √a_s`, so `(g_s/4π)^{2j} = a_s^j`.
- Graphs:
  - Drop `even` from `FGraph.WellFormed`.
  - `disGraphs nf k` and `pdfGraphs nf a k` are the graphs with `gPower = k`.
  - Keep `order` only if it is still used; otherwise remove it.
- `F ren T k …`, `pdf ren T k …`, `disSum`, `pdfBare` and `pdfRenEps` are indexed by
  `k` = power of `g_s/(4π)`. Odd `k` is allowed: targets with an odd number of extra gluon legs,
  such as the O(g) Wilson-line term.
- The coefficient functions `C j`, `coeff ren j …`, `Z j` and `couplingPow j m` stay indexed
  by powers of `a_s`.
- `pdfRenEps T k a μf μr ε ξ = ∑ m ≤ k/2, ∑ j ≤ m, ∑ b, couplingPow j m ε (μf/μr) *
  conv (Z j a b ε) (pdfBare T (k − 2m) b μr ε) ξ`.
- Main-theorem conclusion, for all `k`:
  `F ren T k i x Q μr − ∑ j ∈ range (k/2 + 1), ∑ a, conv (C j i a (μr/Q) (μf/Q))
  (pdf ren T (k − 2j) a μf μr) x = O(...)`.
- One-loop milestone: replace `n ≤ 1` by `k ≤ 2` everywhere (H4, H5, R.15, P3, P4, P5.1).
  This covers the handbag at k = 0, the O(g) target-gluon graphs at k = 1, and the one-loop
  graphs at k = 2.
- Docstrings: graph values carry `(g_s/4π)^{gPower}` stripped off, and are coefficients of
  `a_s(μ_r)^{k/2}` (Q3/Q8).
- `coeff_zero_gluon`, R.13/R.14 and P4 are updated to the new indexing. Statements otherwise
  keep their meaning; proved lemmas stay proved.

## 7. Q-RG17 + D4: multi-scale H4/H5 (decided: option 1; statement drafted for review)
RG.17 `regions_oneLoop` is false and is deleted. Agent D's counterexamples stay as RG.ex*.
The draft is in this file's appendix (written by the lead) and is not committed to Lean until the
project lead has reviewed it.

## Appendix: draft multi-scale H4/H5 (for project-lead review; not yet in Lean)

**Scales.** `regionScale T Γ R ℓ` [RG.12, TODO-def, now one per region] is the radial variable
`λ_R` of region `R`:
- it is the maximum of `√(|k⁻| P⁺ + k_T²)` over the propagators of `Γ` with an end in `A(R)`;
- target legs are excluded, because H3 controls them;
- it is `0` if there are no such propagators.

Since `A(R) ⊇ A(R')` for `R ≤ R'`, we have `λ_R ≥ λ_{R'}`. A maximal region whose `A` is only
the target has `λ = 0`, like Collins's all-hard region `λ_H = 0`.

The collinear scale of the graph is `λ*(ℓ) = min_{R not maximal} λ_R(ℓ)`, or `Q` if every
region is maximal or there is no region [RG.12a]. The accuracy weight is
`w = min((λ*/Q)^a, (m/λ*)^b)` [H4.d2]. With no case split, a graph with no non-maximal region
gets `w = (m/Q)^b`.

**H4** is unchanged in shape. It gives the envelope `E ≥ 0` and the bound
`∫ w E ∂cutMeasure = O((m/Q)^p log^k)`, for `k ≤ 2`.

**H5**, for each `Γ ∈ disGraphs k` with `k ≤ 2`: there is a `C` such that eventually in `Q`, and
for a.e. `ℓ` with respect to `cutMeasure Γ`:
- `integrable`: as now.
- `collinear` (Collins §10.7, theorems 1–2 for the maximal regions):
  - `‖Γ − Σ_{R not max} C_R Γ‖ ≤ C (λ*/Q)^a E`;
  - `‖Σ_{R max} C_R Γ‖ ≤ C (λ*/Q)^a E`.

  That is, once the non-maximal regions are subtracted, the integrand is suppressed near every
  collinear pinch surface, and the maximal-region terms are too.
- `hard` (accuracy of the maximal-region approximators, degraded near the closest collinear pinch
  surface, Collins (10.80)): `‖Γ − Σ_R C_R Γ‖ ≤ C (m/λ*)^b E`.

**P3** follows:
- the remainder is (collinear-subtracted) − (maximal terms), so it is `≤ 2C (λ*/Q)^a E`;
- it is also `≤ C (m/λ*)^b E`;
- so it is `≤ 2C w E`, and integrating with H4 gives the bound.

**How it relates to the current H5:**
- For a chain `min < top` it reduces exactly to the current H5: the collinear-subtracted integrand
  is `(1−T_min)Γ`, and the maximal term is `T_top(1−T_min)Γ`.
- Handbag: the only region is `{T}`, so `λ* = Q`. H5 then says the parton-model error is
  `≤ C (m/Q)^b E`.
- No-region graphs (D4) are covered with no separate clause: `λ* = Q`, so the `hard` clause
  says `‖Γ‖ ≤ C (m/Q)^b E`.
- Diamond (Agent D): `λ* = min(λ_a, λ_b)`, because `λ_min ≥ λ_a, λ_b`.

**Caveat for Soper:** as with the current H5, the clauses bound composite subtracted integrands,
not single approximators. Collins derives the `collinear` clause inductively from single-region
accuracy and the overlap/non-intersection geometry of approximators (§10.7.6). Proving that from
primitive approximator properties is the all-order part (Q10).
