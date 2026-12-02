# Agent B report — Foundations, Ward algebra, MS-bar

Branch: `agent-b-foundations`.

## Status per lemma (all previously `sorry`)

| ID | Lean name | File | Status |
|----|-----------|------|--------|
| F1.4–F1.6 | `Mink.dot_comm`, `dot_add_left`, `dot_smul_left` | Foundations/Minkowski.lean | proved |
| F1.11–F1.13 | `LC.toMink_ofMink`, `ofMink_toMink`, `dot_ofMink` | Foundations/LightCone.lean | proved |
| F1.15–F1.16 | `LC.collinearProj_idem`, `dot_collinearProj_self` | Foundations/LightCone.lean | proved |
| F1.D2 | `DiracTraceRules.slash_mul_self` | Foundations/Dirac.lean | proved |
| F1.D3 | `DiracTraceRules.tr_two` | Foundations/Dirac.lean | proved |
| F1.D4 | `DiracTraceRules.tr_four` | Foundations/Dirac.lean | proved |
| F1.D5 | `diracTraceRules_four_nonempty` | Foundations/Dirac.lean | proved (explicit model) |
| F1.C4, F1.C5 | `colorCF_three`, `colorCA_three` | Foundations/Color.lean | proved |
| F1.C8 | `SUNGenerators.casimir_fundamental` | Foundations/Color.lean | proved, all N ≥ 2 |
| F1.C9 | `SUNGenerators.casimir_adjoint` | Foundations/Color.lean | proved, all N ≥ 2 |
| F1.C10 | `sunGenerators_nonempty` | Foundations/Color.lean | proved, all N ≥ 2 |
| G.41 | `dot_wilsonDir` | Graphs/WilsonLine.lean | proved |
| P1a.1, P1a, P1a.2 | `slash_eq_sub`, `ward_one_gluon`, `ward_one_gluon_onShell` | Ward/Eikonal.lean | proved |
| P1b | `ward_two_gluons_onShell` | Ward/WardIdentity.lean | proved |
| R.3 | `exists_polePart` | Renorm/MSbar.lean | proved |
| R.4 | `IsPurePole.eq_of_sub_analyticAt` | Renorm/MSbar.lean | proved |
| R.9, R.10 | `conv_deltaOne`, `conv_zero` | Renorm/MSbar.lean | proved |

No statement was changed. Helper lemmas use IDs of the form `**[F1.xx.aux]**`.
They should get rows in `PROGRESS.md` if the lead wants them tracked.

## Notes on the proofs

- **F1.D5 model.** `V = ℂ⁴` with `g = diag(1,−1,−1,−1)`, `v̸ = Σ v_μ γ^μ` in the Dirac
  representation, `tr = Matrix.trace`. Contraction: `X ↦ Σ_μ η_μμ X(e_μ, e_μ)`. Odd traces
  vanish by the usual `γ₅ = ((0,1),(1,0))` argument (`DiracModel4.prod_mul_γ5`). This is a
  consistency check at `d = 4` only. It says nothing about `d ≠ 4`, where `contract` is abstract.
- **Color, general N.** The proof never uses explicit Gell-Mann matrices:
  - Completeness: `(1, tᵃ)` is ℂ-linearly independent (trace-orthogonal), and there are N² of
    them, so they form a basis. This gives `X = Σₐ 2 tr(X tᵃ) tᵃ + (tr X/N) 1`
    (`expand_of_normalized`), then the Fierz identity (`SUNGenerators.fierz`), then
    `Σₐ tᵃXtᵃ = ½(tr X − X/N)`.
  - The Casimirs follow from these by algebra.
  - Existence: an orthogonal basis of the real trace form on traceless Hermitian matrices
    (`LinearMap.BilinForm.exists_orthogonal_basis`), normalized. Its real dimension is shown to
    be N² − 1 (`finrank_tracelessHerm`) by two bounds:
    - linear independence over ℂ gives `d + 1 ≤ N²`;
    - `X = A + iB` with A, B Hermitian gives spanning, so `N² ≤ d + 1`.
- **R.3** peels Taylor coefficients off `z^n f(z)` with `dslope`. **R.4**: `c − c'` is
  `P(1/ε)` for a polynomial `P` with `P(0) = 0`. If `P ≠ 0`, then `‖P(1/ε)‖ → ∞`
  (`Polynomial.tendsto_norm_atTop`). That contradicts the boundedness of the analytic `h`. At
  `ε = 0` both pure poles are `0`, because `0 ^ (negative) = 0` in Lean.

## Statements believed false

None.

## Open questions / remarks for the lead

1. **IsPurePole at `ε = 0`.** `IsPurePole c` constrains `c 0` through Lean's `0⁻¹ = 0`
   (so `c 0 = 0`). R.4's conclusion `c = c'` is a global function equality, and it holds only
   because of this convention. This is harmless, but worth knowing if `IsPurePole` is ever
   redefined (e.g. on `𝓝[≠] 0` only). If that happens, R.4 should conclude
   `∀ᶠ ε in 𝓝[≠] 0, c ε = c' ε` or equality of coefficients.
2. **DiracTraceRules.** The structure has no axiom linking `contract` to `g` beyond the two
   normalizations. For example, `γ^μ a̸ γ_μ = (2 − d) a̸` is not derivable from the fields as
   stated, because `contract` is only fixed on two specific bilinear maps. Graph computations in
   `d` dimensions will need such contraction identities, so consider adding a field such as
   `contract (fun v w => γ v * x * γ w)`-type rules, or a completeness property for `contract`.
   I did not change the structure.
