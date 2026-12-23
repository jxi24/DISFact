import DISFact.Assembly.DimRegTreeLimit
import DISFact.Graphs.ChainMatPoly

/-!
# [R.15c.1] helpers: single-chain tree terms from the `ε`-split of the pre-integrand

[R.15c.1.h113] splits the pre-integrand [GE.E26] of a single-chain DIS term at `dir = 0`,
`l_reg² = 0`, `d = 4 − 2ε` as `∑ⱼ cⱼ(ε) pⱼ(L, η)`, with coefficients continuous at `ε = 0`
([R.15c.1.h110]). With [R.15c.1.h88] this is a decomposition of [GE.E29], and [R.15c.1.h87]
gives the per-term statement of [R.15c.1.h15] for a remainder term of a tree graph whose
pre-integrand has one open chain, from

* the `d = 4` bridge of the pre-integrands ([R.15c.1.h85]);
* integrability of each piece over the free minus components;
* measurability, a dominating bound and the `η → 0⁺` limit of each integrated piece
  [R.15c.1.h114].
-/

namespace DISFact

open Filter MeasureTheory Set Topology

variable {th : QCDTheory}

/-- **[R.15c.1.h114] Integrated piece of the `ε`-split:** the value [GE.E15p] of the piece
[R.15c.1.h112]: `(2π)^{−4·loops}`, the cut Jacobian and the Lebesgue integral over the free minus
components with the hard Jacobian factor (no hard direction, `l_reg² = 0`). -/
noncomputable def GE.splitTerm {nf : ℕ} {Γ : CutGraph nf} (t : GE.Term Γ)
    (hs : List (Fin Γ.g.nH)) (j : Bool × ℕ) (ℓ : LoopMomenta Γ) (η : ℝ) : ℂ :=
  ((2 * Real.pi : ℂ) ^ (4 * Γ.g.loops))⁻¹ * (GE.cutJac t ℓ : ℂ) *
    ∫ m : GE.FreeLoop t → ℝ,
      ((GE.hardMap t 0 0 ℓ m).2 : ℂ) * GE.splitPiece t hs j (GE.hardMap t 0 0 ℓ m).1 η

/-- **[R.15c.1.h115] [GE.E29] of a single-chain term is a finite `ε`-split:** if each piece
[R.15c.1.h112] is integrable over the free minus components, then for every `ε` and `η > 0`
[GE.E29] (no hard factor) is `∑ⱼ cⱼ(ε) · splitTerm j` [R.15c.1.h114]. -/
theorem termEvalDAt_eq_split {nf : ℕ} {Γ : CutGraph nf} (t : GE.Term Γ)
    (hpdf : t.kin.pdf = none) {hs : List (Fin Γ.g.nH)} (hoc : GE.openChain t = some hs)
    (hint : ∀ j ∈ (Finset.univ : Finset Bool) ×ˢ Finset.range (18 * hs.length + 1),
      ∀ η : ℝ, 0 < η → ∀ ℓ, Integrable (fun m : GE.FreeLoop t → ℝ =>
        ((GE.hardMap t 0 0 ℓ m).2 : ℂ) * GE.splitPiece t hs j (GE.hardMap t 0 0 ℓ m).1 η)) :
    ∀ᶠ ε in 𝓝 (0 : ℂ), ∀ η : ℝ, 0 < η → ∀ ℓ,
      GE.termEvalDAt t false 0 0 ℓ η ε =
        ∑ j ∈ (Finset.univ : Finset Bool) ×ˢ Finset.range (18 * hs.length + 1),
          GE.splitCoeff t j ε * GE.splitTerm t hs j ℓ η :=
  termEvalDAt_eq_sum_of_decomp t _
    (Filter.Eventually.of_forall fun ε η _ L => GE.preIntegrandD_eq_split t hpdf hoc ε L η) hint

/-- **[R.15c.1.h116] Single-chain remainder terms of a tree graph:** in the setting of
[R.15c.1.h22], let the remainder term `u` be a DIS term whose pre-integrand has one open chain
`hs` ([GE.E24]), with the `d = 4` bridge of the pre-integrands ([R.15c.1.h85]). If each piece
[R.15c.1.h112] is integrable over the free minus components, and each integrated piece
[R.15c.1.h114] is measurable and dominated by an integrable `Bⱼ` for small `η > 0` and converges
a.e. as `η → 0⁺`, then `u` satisfies the per-term statement of [R.15c.1.h15]. Old → new (B99 (A), project lead
2026-12-22): new hypothesis `hcv`, as in [R.15c.1.h87]. -/
theorem tendsto_term_of_remainder_tree_chain (D : DimReg) (ct : CounterTerms th.nf)
    (T : TargetSubgraph th.nf) {Γ : CutGraph th.nf} (i : StructFn) (x Q μr : ℝ)
    {R : GE.MomentumRouting Γ} (hR : GE.routing Γ = some R) (hhas : GE.hasCt (Γ := Γ) = false)
    (huv : GE.uvSubsOf R = []) (htree : GE.hardShape R = .tree) (hμ : μr ≠ 0)
    {u : GE.Term Γ} (hu : u ∈ (regionRemainderExpr th ct T Γ i x Q μr).support)
    (hos : GE.onShellInsertion u = false) (hpdf : u.kin.pdf = none)
    {hs : List (Fin Γ.g.nH)} (hoc : GE.openChain u = some hs)
    (hb : ∀ (L : GE.FullLoop Γ) (η : ℝ),
      GE.preIntegrandD u ⟨0, L, 0, true⟩ η 4 = GE.preIntegrand u L η)
    (hcv : Integrable (fun ℓ => limUnder (𝓝[>] (0 : ℝ)) fun η => GE.termEvalPlusAt u ℓ η) →
      Integrable (GE.termEval u) ∧ ∫ ℓ, GE.termEval u ℓ =
        ∫ ℓ, limUnder (𝓝[>] (0 : ℝ)) fun η => GE.termEvalPlusAt u ℓ η)
    {F0 : Bool × ℕ → LoopMomenta Γ → ℂ} {B : Bool × ℕ → LoopMomenta Γ → ℝ}
    (hint : ∀ j ∈ (Finset.univ : Finset Bool) ×ˢ Finset.range (18 * hs.length + 1),
      ∀ η : ℝ, 0 < η → ∀ ℓ, Integrable (fun m : GE.FreeLoop u → ℝ =>
        ((GE.hardMap u 0 0 ℓ m).2 : ℂ) * GE.splitPiece u hs j (GE.hardMap u 0 0 ℓ m).1 η))
    (hB : ∀ j ∈ (Finset.univ : Finset Bool) ×ˢ Finset.range (18 * hs.length + 1),
      Integrable (B j))
    (hmeas : ∀ j ∈ (Finset.univ : Finset Bool) ×ˢ Finset.range (18 * hs.length + 1),
      ∀ᶠ η in 𝓝[>] (0 : ℝ), AEStronglyMeasurable (fun ℓ => GE.splitTerm u hs j ℓ η))
    (hbound : ∀ j ∈ (Finset.univ : Finset Bool) ×ˢ Finset.range (18 * hs.length + 1),
      ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ ℓ, ‖GE.splitTerm u hs j ℓ η‖ ≤ B j ℓ)
    (hlim : ∀ j ∈ (Finset.univ : Finset Bool) ×ˢ Finset.range (18 * hs.length + 1),
      ∀ᵐ ℓ, Tendsto (GE.splitTerm u hs j ℓ) (𝓝[>] 0) (𝓝 (F0 j ℓ))) :
    Integrable (GE.termEval u) ∧
      Tendsto (fun ε => GE.termEvalD D u ε - termUVValueD (th := th) D u ε) (𝓝[≠] 0)
        (𝓝 (∫ ℓ, GE.termEval u ℓ)) :=
  tendsto_term_of_remainder_tree_decomp D ct T i x Q μr hR hhas huv htree hμ hu hos
    (termEvalDAt_zero_eq_termEvalPlusAt u hb) hcv _ (termEvalDAt_eq_split u hpdf hoc hint)
    (fun j _ => GE.continuousAt_splitCoeff u j) hB hmeas hbound hlim

end DISFact
