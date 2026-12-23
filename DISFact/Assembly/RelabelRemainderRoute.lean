import DISFact.Assembly.RelabelRemainder
import DISFact.Assembly.UVCancelTwo

/-!
# [R.15a.3.p2.v48] Routing change of a UV subtraction value (V6, step (B))

Step (B) of rung V6 (`NOTES/blockers/B62.md`, "V6 route"; `NOTES/blockers/B100.md`): the
hypothesis `hroute` of [R.15a.3.p2.v47] compares the remainder UV value of `Γ₀` started from the
pulled-back routing of a labelling with that at `routing Γ₀`. On the vertex skeletons both routings
have the vertex loop as their only UV subtraction, and the loop variables differ by a unimodular map
`ℓ_u ↦ ±ℓ_u ± ℓ_k + c q`, `ℓ_k ↦ ±ℓ_k + c' q`. The shift of `ℓ_u` by `ℓ_k` moves the origin of the
transverse angle average of [GE.E30a], so the inputs `uvBarInput` are not equal pointwise; the value
[R.15a.d1a] sees them only through their UV coefficients ([R.15a.3.p3.h5d]).

[R.15a.3.p2.v48] is the general (any graph, any number of loops) change-of-variables lemma: a
measure-preserving change of the other loops' variables and an affine `l⁺` change `lp ↦ ±lp + c b`
of the UV loop, with UV coefficients that agree along the change, preserve [R.15a.d1a].
-/

namespace DISFact

open MeasureTheory Filter Topology

variable {th : QCDTheory}

/-- **[R.15a.3.p2.v48] (V6, step (B)) Change of variables in one UV subtraction value:** for two
terms `t`, `t'` of a graph without pinned plus components [GE.E31] and with the same scale, a
measure-preserving map `e` of the other loops' variables and an affine map `lp ↦ s lp + c b`
(`s = ±1`) of the UV loop's plus component such that, for almost every `(b, lp)`, the input
[GE.E30a] of `t'` at `(b, lp)` has UV coefficients and agrees with that of `t` at
`(e b, s lp + c b)` up to `o(1/l_T²)`, give the same value [R.15a.d1a] (loops `u'`, `u`). -/
theorem uvSubValueD_eq_of_change (D : DimReg) {Γ : CutGraph th.nf} {t t' : GE.Term Γ}
    (u u' : Fin Γ.g.loops) (hμ : t.kin.μ = t'.kin.μ)
    (hpin : ∀ k, GE.pinPlus t k = none) (hpin' : ∀ k, GE.pinPlus t' k = none)
    (e : ({k // k ≠ u'} → LF.Momentum) ≃ᵐ ({k // k ≠ u} → LF.Momentum))
    (he : MeasurePreserving e volume volume) (s : ℝ) (hs : s = 1 ∨ s = -1)
    (c : ({k // k ≠ u'} → LF.Momentum) → ℝ)
    (hbar : ∀ᵐ b : {k // k ≠ u'} → LF.Momentum, ∀ᵐ lp : ℝ, ∃ L A : ℂ → ℂ,
      (∀ ε : ℂ, ε.re < 1 →
        Tendsto (GE.uvBarInput t' u' (GE.withHard u' b lp 0) ε) atTop (𝓝 (L ε))) ∧
      (∀ ε : ℂ, ε.re < 1 → Tendsto (fun x : ℝ =>
        (x : ℂ) * (GE.uvBarInput t' u' (GE.withHard u' b lp 0) ε x - L ε)) atTop (𝓝 (A ε))) ∧
      ∀ ε : ℂ, ε.re < 1 → Tendsto (fun x : ℝ => (x : ℂ) *
        (GE.uvBarInput t' u' (GE.withHard u' b lp 0) ε x -
          GE.uvBarInput t u (GE.withHard u (e b) (s * lp + c b) 0) ε x)) atTop (𝓝 0))
    (ε : ℂ) (hε : ε.re < 1) :
    uvSubValueD D t' u' ε = uvSubValueD D t u ε := by
  have hm : GE.pinMeasure (fun k : {k // k ≠ u'} => GE.pinPlus t' k.1) = volume :=
    GE.pinMeasure_of_none _ fun k => hpin' k.1
  have hm' : GE.pinMeasure (fun k : {k // k ≠ u} => GE.pinPlus t k.1) = volume :=
    GE.pinMeasure_of_none _ fun k => hpin k.1
  simp only [uvSubValueD]
  rw [hm, hm', ← hμ]
  refine congrArg (fun z => (2 * Real.pi : ℂ) ^ (2 * ε) * z) ?_
  set J : ({k // k ≠ u} → LF.Momentum) → ℝ → ℂ := fun b lp =>
    D.integral (FR.transverseDim ε) 0 (fun _ ρ =>
      uvSubtraction (GE.uvBarInput t u (GE.withHard u b lp 0)) t.kin.μ ε (ρ ^ 2)) with hJ
  have hlp : ∀ (b : {k // k ≠ u} → LF.Momentum) (a : ℝ),
      ∫ lp : ℝ, J b (s * lp + a) = ∫ lp : ℝ, J b lp := by
    intro b a
    rcases hs with rfl | rfl
    · simp only [one_mul]
      exact integral_add_right_eq_self (fun lp => J b lp) a
    · simp only [neg_one_mul]
      exact (integral_neg_eq_self (fun lp => J b (lp + a)) volume).trans
        (integral_add_right_eq_self (fun lp => J b lp) a)
  calc ∫ b, ∫ lp : ℝ, D.integral (FR.transverseDim ε) 0 (fun _ ρ =>
          uvSubtraction (GE.uvBarInput t' u' (GE.withHard u' b lp 0)) t.kin.μ ε (ρ ^ 2))
        = ∫ b, ∫ lp : ℝ, J (e b) (s * lp + c b) := by
          refine integral_congr_ae (hbar.mono fun b hb => integral_congr_ae ?_)
          filter_upwards [hb] with lp hlp'
          obtain ⟨L, A, h1, h2, h3⟩ := hlp'
          have key : ∀ x, uvSubtraction (GE.uvBarInput t' u' (GE.withHard u' b lp 0))
              t.kin.μ ε x = uvSubtraction (GE.uvBarInput t u (GE.withHard u (e b) (s * lp + c b) 0))
                t.kin.μ ε x :=
            fun x => uvSubtraction_congr_of_tendsto_re_lt_one h1 h2 h3 _ hε x
          exact congrArg (D.integral (FR.transverseDim ε) 0)
            (funext fun _ => funext fun ρ => key (ρ ^ 2))
      _ = ∫ b, ∫ lp : ℝ, J (e b) lp :=
          integral_congr_ae (ae_of_all _ fun b => hlp (e b) (c b))
      _ = ∫ b, ∫ lp : ℝ, J b lp := he.integral_comp' (fun b => ∫ lp : ℝ, J b lp)

end DISFact
