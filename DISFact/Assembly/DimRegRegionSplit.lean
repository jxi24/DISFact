import DISFact.Assembly.DimRegTreeSplit
import DISFact.Graphs.RegionMatPoly

/-!
# [R.15c.1] helpers: pair-projected tree terms from the `ε`-split of the pre-integrand

Analogue of `Assembly/DimRegTreeSplit.lean` for the region terms `C_R Γ` (DIS terms with a quark
pair projection, pre-integrand [GE.E26c]). [R.15c.1.h126] splits the pre-integrand at `dir = 0`,
`l_reg² = 0`, `d = 4 − 2ε` as `∑ⱼ cⱼ(ε) pⱼ(L, η)` with the coefficients [R.15c.1.h109]; with
[R.15c.1.h88] and [R.15c.1.h87] this gives the per-term statement of [R.15c.1.h15] for a
pair-projected remainder term of a tree graph from

* the `d = 4` bridge of the pre-integrands ([R.15c.1.h85]);
* integrability of each piece over the free minus components;
* measurability, a dominating bound and the `η → 0⁺` limit of each integrated piece
  [R.15c.1.h127].
-/

namespace DISFact

open Filter MeasureTheory Set Topology

variable {th : QCDTheory}

/-- **[R.15c.1.h127] Integrated piece of the `ε`-split of a pair-projected term:** the value
[GE.E15p] of the piece [R.15c.1.h126]: `(2π)^{−4·loops}`, the cut Jacobian and the Lebesgue
integral over the free minus components with the hard Jacobian factor (no hard direction,
`l_reg² = 0`). -/
noncomputable def GE.regionTerm {nf : ℕ} {Γ : CutGraph nf} (t : GE.Term Γ) (j : Bool × ℕ)
    (ℓ : LoopMomenta Γ) (η : ℝ) : ℂ :=
  ((2 * Real.pi : ℂ) ^ (4 * Γ.g.loops))⁻¹ * (GE.cutJac t ℓ : ℂ) *
    ∫ m : GE.FreeLoop t → ℝ,
      ((GE.hardMap t 0 0 ℓ m).2 : ℂ) * GE.regionPiece t j (GE.hardMap t 0 0 ℓ m).1 η

/-- **[R.15c.1.h128] [GE.E29] of a pair-projected term is a finite `ε`-split:** if each piece
[R.15c.1.h126] is integrable over the free minus components, then for every `ε` and `η > 0`
[GE.E29] (no hard factor) is `∑ⱼ cⱼ(ε) · regionTerm j` [R.15c.1.h127]. -/
theorem termEvalDAt_eq_split_region {nf : ℕ} {Γ : CutGraph nf} (t : GE.Term Γ)
    (hpdf : t.kin.pdf = none) (hpp : t.pairProj ≠ [])
    (hint : ∀ j ∈ (Finset.univ : Finset Bool) ×ˢ Finset.range (GE.ppDeg t + 1),
      ∀ η : ℝ, 0 < η → ∀ ℓ, Integrable (fun m : GE.FreeLoop t → ℝ =>
        ((GE.hardMap t 0 0 ℓ m).2 : ℂ) * GE.regionPiece t j (GE.hardMap t 0 0 ℓ m).1 η)) :
    ∀ᶠ ε in 𝓝 (0 : ℂ), ∀ η : ℝ, 0 < η → ∀ ℓ,
      GE.termEvalDAt t false 0 0 ℓ η ε =
        ∑ j ∈ (Finset.univ : Finset Bool) ×ˢ Finset.range (GE.ppDeg t + 1),
          GE.splitCoeff t j ε * GE.regionTerm t j ℓ η :=
  termEvalDAt_eq_sum_of_decomp t _
    (Filter.Eventually.of_forall fun ε η _ L => GE.preIntegrandD_eq_split_region t hpdf hpp ε L η)
    hint

/-- **[R.15c.1.h129] Pair-projected remainder terms of a tree graph:** in the setting of
[R.15c.1.h22], let the remainder term `u` be a DIS term with a pair projection (a region term
`C_R Γ`, pre-integrand [GE.E26c]), with the `d = 4` bridge of the pre-integrands
([R.15c.1.h85]). If each piece [R.15c.1.h126] is integrable over the free minus components, and
each integrated piece [R.15c.1.h127] is measurable and dominated by an integrable `Bⱼ` for small
`η > 0` and converges a.e. as `η → 0⁺`, then `u` satisfies the per-term statement of
[R.15c.1.h15]. Old → new (B99 (A), project lead
2026-12-22): new hypothesis `hcv`, as in [R.15c.1.h87]. -/
theorem tendsto_term_of_remainder_tree_region (D : DimReg) (ct : CounterTerms th.nf)
    (T : TargetSubgraph th.nf) {Γ : CutGraph th.nf} (i : StructFn) (x Q μr : ℝ)
    {R : GE.MomentumRouting Γ} (hR : GE.routing Γ = some R) (hhas : GE.hasCt (Γ := Γ) = false)
    (huv : GE.uvSubsOf R = []) (htree : GE.hardShape R = .tree) (hμ : μr ≠ 0)
    {u : GE.Term Γ} (hu : u ∈ (regionRemainderExpr th ct T Γ i x Q μr).support)
    (hos : GE.onShellInsertion u = false) (hpdf : u.kin.pdf = none) (hpp : u.pairProj ≠ [])
    (hb : ∀ (L : GE.FullLoop Γ) (η : ℝ),
      GE.preIntegrandD u ⟨0, L, 0, true⟩ η 4 = GE.preIntegrand u L η)
    (hcv : Integrable (fun ℓ => limUnder (𝓝[>] (0 : ℝ)) fun η => GE.termEvalPlusAt u ℓ η) →
      Integrable (GE.termEval u) ∧ ∫ ℓ, GE.termEval u ℓ =
        ∫ ℓ, limUnder (𝓝[>] (0 : ℝ)) fun η => GE.termEvalPlusAt u ℓ η)
    {F0 : Bool × ℕ → LoopMomenta Γ → ℂ} {B : Bool × ℕ → LoopMomenta Γ → ℝ}
    (hint : ∀ j ∈ (Finset.univ : Finset Bool) ×ˢ Finset.range (GE.ppDeg u + 1),
      ∀ η : ℝ, 0 < η → ∀ ℓ, Integrable (fun m : GE.FreeLoop u → ℝ =>
        ((GE.hardMap u 0 0 ℓ m).2 : ℂ) * GE.regionPiece u j (GE.hardMap u 0 0 ℓ m).1 η))
    (hB : ∀ j ∈ (Finset.univ : Finset Bool) ×ˢ Finset.range (GE.ppDeg u + 1), Integrable (B j))
    (hmeas : ∀ j ∈ (Finset.univ : Finset Bool) ×ˢ Finset.range (GE.ppDeg u + 1),
      ∀ᶠ η in 𝓝[>] (0 : ℝ), AEStronglyMeasurable (fun ℓ => GE.regionTerm u j ℓ η))
    (hbound : ∀ j ∈ (Finset.univ : Finset Bool) ×ˢ Finset.range (GE.ppDeg u + 1),
      ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ ℓ, ‖GE.regionTerm u j ℓ η‖ ≤ B j ℓ)
    (hlim : ∀ j ∈ (Finset.univ : Finset Bool) ×ˢ Finset.range (GE.ppDeg u + 1),
      ∀ᵐ ℓ, Tendsto (GE.regionTerm u j ℓ) (𝓝[>] 0) (𝓝 (F0 j ℓ))) :
    Integrable (GE.termEval u) ∧
      Tendsto (fun ε => GE.termEvalD D u ε - termUVValueD (th := th) D u ε) (𝓝[≠] 0)
        (𝓝 (∫ ℓ, GE.termEval u ℓ)) :=
  tendsto_term_of_remainder_tree_decomp D ct T i x Q μr hR hhas huv htree hμ hu hos
    (termEvalDAt_zero_eq_termEvalPlusAt u hb) hcv _ (termEvalDAt_eq_split_region u hpdf hpp hint)
    (fun j _ => GE.continuousAt_splitCoeff u j) hB hmeas hbound hlim

/-- **[R.15c.1.h133] Integrated photon-mode part at a fixed dimension:** the value [GE.E15p] (no
hard direction, `l_reg² = 0`) of the photon-mode part [R.15c.1.h120] of [GE.E26c] at the fixed
dimension `d = i`. -/
noncomputable def GE.regionModeTerm {nf : ℕ} {Γ : CutGraph nf} (t : GE.Term Γ)
    (pm : GE.PhotonMode) (i : ℕ) (ℓ : LoopMomenta Γ) (η : ℝ) : ℂ :=
  ((2 * Real.pi : ℂ) ^ (4 * Γ.g.loops))⁻¹ * (GE.cutJac t ℓ : ℂ) *
    ∫ m : GE.FreeLoop t → ℝ,
      ((GE.hardMap t 0 0 ℓ m).2 : ℂ) * GE.ppModeD t ⟨0, (GE.hardMap t 0 0 ℓ m).1, 0, true⟩ η pm i

/-- **[R.15c.1.h133] The integrated pieces from finitely many fixed dimensions:** if the
photon-mode part of the piece `j` is integrable over the free minus components at each node
`d = 0, …, ppDeg t`, the integrated piece [R.15c.1.h127] is the fixed linear combination
[R.15c.1.h132] of the integrated photon-mode parts [R.15c.1.h133] at these dimensions. Bounds,
measurability and `η`-limits of `regionTerm` thus follow from those at fixed `d`. -/
theorem GE.regionTerm_eq_sum {nf : ℕ} {Γ : CutGraph nf} (t : GE.Term Γ) (j : Bool × ℕ)
    (ℓ : LoopMomenta Γ) (η : ℝ)
    (hint : ∀ i ∈ Finset.range (GE.ppDeg t + 1), Integrable (fun m : GE.FreeLoop t → ℝ =>
      ((GE.hardMap t 0 0 ℓ m).2 : ℂ) * GE.ppModeD t ⟨0, (GE.hardMap t 0 0 ℓ m).1, 0, true⟩ η
        (if j.1 then .momenta else .metric) i)) :
    GE.regionTerm t j ℓ η = ∑ i ∈ Finset.range (GE.ppDeg t + 1),
      GE.regionModeTerm t (if j.1 then .momenta else .metric) i ℓ η *
        (Lagrange.basis (Finset.range (GE.ppDeg t + 1)) (fun i : ℕ => (i : ℂ)) i).coeff j.2 := by
  unfold GE.regionTerm GE.regionModeTerm
  simp only [GE.regionPiece_eq_sum, Finset.mul_sum, ← mul_assoc]
  rw [integral_finsetSum _ fun i hi => (hint i hi).mul_const _, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_mul_const]
  ring

end DISFact
