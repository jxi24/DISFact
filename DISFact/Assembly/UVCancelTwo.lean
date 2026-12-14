import DISFact.Assembly.UVCancelNonCt
import DISFact.Graphs.SelfEnergy

/-!
# [R.15a.3.p3] / [R.15a.3.E.h2] Shared infrastructure for the order-two UV cancellations

Helpers shared by [R.15a.3.p3] at `k = 2` (`Keep` graphs, no counterterm vertex, B62) and by
[R.15a.3.E.h2] (cat's-ears graphs, B67). Plan and progress: `NOTES/blockers/B62.md`, section
"k = 2 infrastructure (agent-p3-k2)".
* [R.15a.3.p3.h5a] the value [R.15a.d1a] of one UV subtraction depends on the term only through
  its [GE.E30a] input on that loop, its scale `μ` and its pinned plus components [GE.E31a]: terms
  with the same data have the same value for every `ε` (no integrability needed); a tool of the
  termwise route of h5 (B62, "Decided by agent").
* [R.15a.3.p3.h5b] where the `l⁺` integrand is not integrable the value is `0` (Bochner
  convention); the terms `T₁V`, `T₀T₁V` (`A₀ ∼ 1/l⁺`, B65) are handled this way.
* [R.15a.3.E.h3] the counterterm side of the residue identity: under H2 (`Valid`) and [H1.fin]
  (`se_finite`), the one-loop current and quark-field counterterms of every flavor both equal the
  MS-bar `δ₂ = −ξ C_F S_ε/ε` [G.34a.4a] near `ε = 0` ([G.34a.5] and [H2.w]).
-/

namespace DISFact

open Filter MeasureTheory Set Topology

variable {th : QCDTheory}

/-- **[R.15a.3.p3.h5a] Congruence of one UV subtraction value:** two terms of the same graph with
the same scale `μ`, the same pinned plus components [GE.E31a] and the same [GE.E30a] input on the
loops `u`, `u'` (with `u = u'`) have the same value [R.15a.d1a], for every `ε`. -/
theorem uvSubValueD_congr (D : DimReg) {Γ : CutGraph th.nf} {t t' : GE.Term Γ}
    (u : Fin Γ.g.loops) (hμ : t.kin.μ = t'.kin.μ) (hpin : ∀ k, GE.pinPlus t k = GE.pinPlus t' k)
    (hbar : ∀ ℓ, GE.uvBarInput t u ℓ = GE.uvBarInput t' u ℓ) (ε : ℂ) :
    uvSubValueD D t u ε = uvSubValueD D t' u ε := by
  have hpin' : (fun k : {k // k ≠ u} => GE.pinPlus t k.1) =
      fun k : {k // k ≠ u} => GE.pinPlus t' k.1 := funext fun k => hpin k.1
  simp only [uvSubValueD, hμ, hbar, hpin']

/-- **[R.15a.3.p3.h5b] Non-integrable `l⁺` integrand, value `0`:** if for almost every value of
the other loops' variables (pinned measure [GE.E31a]) the `l⁺` integrand of [R.15a.d1a] on loop `u`
is not Lebesgue integrable, the value [R.15a.d1a] is `0` (Bochner convention). This is the termwise
route of h5 (B62, "Decided by agent") for the terms whose `l⁺` coefficient `A₀ ∼ 1/l⁺` is not
integrable (`T₁V`, `T₀T₁V`, B65). -/
theorem uvSubValueD_eq_zero_of_not_integrable (D : DimReg) {Γ : CutGraph th.nf} (t : GE.Term Γ)
    (u : Fin Γ.g.loops) (ε : ℂ)
    (h : ∀ᵐ b ∂(GE.pinMeasure fun k : {k // k ≠ u} => GE.pinPlus t k.1),
      ¬ Integrable (fun lp : ℝ => D.integral (FR.transverseDim ε) 0 (fun _ ρ =>
        uvSubtraction (GE.uvBarInput t u (GE.withHard u b lp 0)) t.kin.μ ε (ρ ^ 2)))) :
    uvSubValueD D t u ε = 0 := by
  rw [uvSubValueD, integral_eq_zero_of_ae (h.mono fun b hb => integral_undef hb), mul_zero]

/-- **[R.15a.3.E.h3] One-loop counterterm residues** (counterterm side of the residue identity,
B62 step 3, B67 "Scope of E"): for a valid MS-bar scheme (H2) that is finite for a target through
any order (its `se_finite` field, [H1.fin]), the one-loop current and quark-field counterterms of
every flavor are both the MS-bar `δ₂ = −ξ C_F S_ε/ε` [G.34a.4a] on a punctured neighbourhood of
`0` ([G.34a.5], [H2.w]). -/
theorem ct_oneLoop_eq_msbarDelta2 (ren : MSbarScheme th radialDimReg) (hren : ren.Valid)
    {T : TargetSubgraph th.nf} {K : ℕ} (hfin : ren.FiniteFor T K) (f : Fin th.nf) :
    ∀ᶠ ε in 𝓝[≠] (0 : ℂ), ren.ct (.ctCurrent f 1) ε = SE.msbarDelta2 th.gaugeParam ε ∧
      ren.ct (.ctQuark f 1) ε = SE.msbarDelta2 th.gaugeParam ε := by
  have hq := SE.ct_ctQuark_eq_msbarDelta2 ren hren f (p2 := -1) (μ := 1) (by norm_num) one_pos
    (hfin.se_finite f (-1) 1 (by norm_num) one_pos)
  filter_upwards [hq, hren.ct_ward f] with ε h1 h2
  exact ⟨h2.trans h1, h1⟩

end DISFact
