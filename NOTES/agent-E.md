# Agent E report: implementing `NOTES/design-qd.md` (items 1–7) and P3

Branch `agent-e-revision`, based on `main` at 70cd6fd. Full build passes on ICER (job 22211597).
I did not edit `PROGRESS.md`, `NOTES/blockers.md`, `NOTES/questions.md` or `docs/blueprint.md`.
The blueprint text still describes the old indexing and the old H4/H5, so the lead should update it.

## Statement changes (old → new)

| ID | Lean name | old → new |
|----|-----------|-----------|
| G.13 | `FGraph.order` | `gPower / 2` → **deleted** (no remaining uses) |
| G.16 | `FGraph.WellFormed` | field `even : Even G.gPower` → removed (Q-D6) |
| G.20 | `CutGraph.IsDIS` | + `target_side : ∀ v, kind v = .target → side v = true` (Q-D1b) |
| G.21 | `CutGraph.IsPDF` | + `target_side` (same clause) (Q-D1b) |
| G.23/G.24 | `finite_disGraphs`, `finite_pdfGraphs` | `order = n` → `gPower = k` (re-proved) |
| G.25/G.26 | `disGraphs nf k`, `pdfGraphs nf a k` | graphs with `order = n` → graphs with `gPower = k` |
| G.31a (new) | `cutMeasure Γ : Measure (LoopMomenta Γ)` | new TODO-def (`sorry` body) |
| G.37 | `partonicDISValue … (z Q μ) ε : ℂ` | → `… (Q μ) ε : CoeffFn` (Q-D5) |
| G.38 | `partonicPDFValue … (z μ) ε : ℂ` | → `… (μ) ε : CoeffFn` (Q-D5) |
| G.34–G.38 | docstrings | + labelling factor `1/(nV!·nH!)` (Q-D2), coefficient of `(g_s/4π)^{gPower}` (Q-D6) |
| RG.5 | `CutGraph.IsRegion` | + `attach_not_cut : ∀ s, ∀ h ∈ Γ.attachments A s, ¬ Γ.IsCut h` (Q-D3) |
| RG.12 | `regionScale T Γ : LoopMomenta Γ → ℝ` | → `regionScale T Γ (R : Region Γ) : LoopMomenta Γ → ℝ` (TODO-def) |
| RG.12a (new) | `collinearScale T Γ Q ℓ` | `inf'` of `regionScale T Γ R ℓ` over non-maximal `R`, else `Q` |
| RG.15a/b (new) | `collinearSubtracted`, `maximalTerms` | `Γ − ∑_{¬IsMax R} C_R Γ`, `∑_{IsMax R} C_R Γ` |
| H4.d2 | `accuracyWeight Γ m a b λ Q` (case split on non-minimal regions) | → `accuracyWeight m a b λ Q = min((λ/Q)^a, (m/λ)^b)` |
| H4 | `envelope_bound` | `n ≤ 1` → `k ≤ 2`; `λ` → `collinearScale`; `volume` → `cutMeasure Γ` |
| H5 | `ApproximatorBounds` | `n ≤ 1` → `k ≤ 2`; `integrable` w.r.t. `cutMeasure Γ`; `collinear`: `‖collinearSubtracted‖ ≤ C(λ*/Q)^a E ∧ ‖maximalTerms‖ ≤ C(λ*/Q)^a E`; `hard`: `‖regionRemainder‖ ≤ C(m/λ*)^b E`; all `∀ᵐ ℓ ∂cutMeasure Γ` |
| H2.d2/d3 | `disSum T k`, `pdfBare T k` | index = `g_s` power |
| H2.d4 | `pdfRenEps T k …` | `∑ m < n+1, …, pdfBare (n−m)` → `∑ m < k/2+1, ∑ j < m+1, ∑ b, couplingPow j m … * conv (Z j a b ε) (pdfBare T (k − 2m) b μr ε) ξ` |
| H2 | `Valid.dis_finite`, `pdf_finite` | bound variable renamed `n → k` (now a `g_s` power) |
| R.11/R.12 | `pdf ren T k`, `F ren T k` | index = `g_s` power |
| R.15 | `F_eq_remainder_add_regionTerms` | `n ≤ 1` → `k ≤ 2`; `∫ ℓ, r ℓ` → `∫ ℓ, r ℓ ∂cutMeasure Γ` |
| P4 | `tendsto_sum_regionTermValue` | `∑ j ∈ range (n+1), … pdf (n − j)` → `∑ j ∈ range (k/2+1), … pdf (k − 2*j)` |
| P5, P5.F | `dis_factorization`, `…_feynmanGauge` | conclusion → `F ren T k i x Q μr − ∑ j ∈ range (k/2 + 1), ∑ a, conv (C j i a (μr/Q) (μf/Q)) (pdf ren T (k − 2*j) a μf μr) x`; log exponent renamed `k → N` |
| P5.1 | `dis_factorization_oneLoop` | as P5, with `n ≤ 1` → `k ≤ 2` |
| RG.17 | `regions_oneLoop` | **deleted** (false) |
| P3.f | `remainder_bound_of_regions` | **deleted** (it depended on the RG.17 shape; P3 no longer needs it) |
| P3.e | `remainder_isBigO_of_graph` | extra hypothesis `hreg` removed; `n ≤ 1` → `k ≤ 2`; integral against `cutMeasure Γ` |
| P3 | `remainder_bound` | `n ≤ 1` → `k ≤ 2`; integral against `cutMeasure Γ`; now **proved** |

`coeff`, `C j`, `Z j` and `couplingPow j m` keep their `a_s` indexing (docstrings updated). A.2
`coeff_zero_gluon`, R.13 and R.14 have the same statements; only their docstrings changed.

## Examples (`DISFact/Regions/Examples.lean`)

| ID | Lean name | status |
|----|-----------|--------|
| G.43a/G.44a/G.45a | `handbag_isDIS`, `realEmission_isDIS`, `catEars_mem_disGraphs` | re-proved (no `even`, + `target_side`) |
| G.43b | `handbag_gPower` (was `handbag_order`) | proved: `gPower = 0` |
| G.44b | `realEmission_gPower` (was `realEmission_order`) | proved: `gPower = 2` |
| G.43d/G.44d | `handbag_mem_disGraphs` (k=0), `realEmission_mem_disGraphs` (now k=2) | proved |
| G.43f | `handbagFlip_not_isDIS` (replaces `handbagFlip_mem_disGraphs`) | proved |
| G.43g (new) | `handbagFlip_not_mem_disGraphs` | proved |
| RG.ex2a/c, RG.ex3a | region proofs for `{T}` and `{T,a,b}` (real emission), `{T}` (handbag) | re-proved (+ `attach_not_cut`) |
| RG.ex2b | `realEmission_not_isRegion_left` (replaces `realEmission_isRegion_left`) | proved: `{T,a}` is not a region |
| RG.ex2b' (new) | `realEmission_not_isRegion_right` | proved: `{T,b}` is not a region |
| RG.ex2 | `realEmission_regions` (replaces `realEmission_not_topMin`, which is now false) | proved: every region is `{T}` or `{T,a,b}` |
| RG.ex3 | `handbag_region_unique` | unchanged, proved |
| RG.ex1 | `catEars_isEmpty_region` | unchanged, proved |
| RG.ex4 | `exists_disGraph_without_topRegion` (was `regions_oneLoop_counterexamples`) | proved; only the cat's-ears half is still true |

## Subtraction / P3

| ID | Lean name | status |
|----|-----------|--------|
| RG.15c (new) | `regionRemainder_eq_sub`: `r = collinearSubtracted − maximalTerms` | proved |
| P3.2, P3.a–P3.d | unchanged | proved |
| P3.e | `remainder_isBigO_of_graph` | proved |
| P3 | `remainder_bound` | **proved** (no `sorry` in the proof) |

Proof of P3, following the appendix. H5 `collinear` gives `‖r‖ ≤ ‖cs‖ + ‖mt‖ ≤ 2 C_c (λ*/Q)^a E`
and H5 `hard` gives `‖r‖ ≤ C_h (m/λ*)^b E`, a.e. for `cutMeasure Γ`. `pointwise_two` turns these
into `‖r‖ ≤ K σ · accuracyWeight · E` with no sign assumptions. `norm_integral_le_of_signed_bound`
(any measure) together with H4 then gives the bound for each graph, and `sum_isBigO_powerScale`
gives it for the finite sum. P3 still depends on `sorryAx` through the TODO-defs `cutMeasure`,
`regionScale`, `approx`, `disIntegrand`, as expected. Axiom-check output: see the end of this
file.

## Spec issues

All seven items are implemented as written. Points to note:
* **H5 constants.** I gave each of `collinear` and `hard` its own `∃ C`, as the old H5 did. The
  appendix says "there is a C" for all clauses together. The per-clause form is a weaker
  hypothesis than one shared `C` (it is equivalent when the right-hand sides are nonnegative), and
  P3 does not need a shared `C`.
* **`accuracyWeight` signature.** The `Γ` argument is dropped because the case split is gone. For a
  graph with no non-maximal region, the weight is `min((Q/Q)^a, (m/Q)^b)`, which equals
  `min(1, (m/Q)^b)`, i.e. `(m/Q)^b` once `Q ≥ m`. That matches the spec.
* **Variable names.** The `g_s` order is now called `k`, as in the spec. The log exponent in the
  conclusions of P5, H4 and P3 was renamed from `k` to `N` (an alpha-renaming).
* **`order`** was removed: once the examples switched to `gPower`, nothing used it.
* `docs/blueprint.md` was not updated.

## Axiom check (ICER job 22211948)

* `remainder_bound`, `regionRemainder_eq_sub`: `propext, sorryAx, Classical.choice, Quot.sound`.
  The `sorryAx` comes only from the TODO-def bodies (`approx`, `disIntegrand`, `cutMeasure`,
  `regionScale`); the proofs contain no `sorry`.
* `realEmission_regions`, `handbagFlip_not_isDIS`, `exists_disGraph_without_topRegion`:
  `propext, Classical.choice, Quot.sound`.
