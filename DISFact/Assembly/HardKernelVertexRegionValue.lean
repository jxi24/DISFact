import DISFact.Assembly.HardKernelVertexRegionPre
import DISFact.Assembly.OrderTwoLadderTop

/-!
# [P4.h13.reg.e12], [P4.h13.reg.e13] The region term of the vertex graph and the vertex kernel

The hard loop's value [GE.E29n] is a constant times the target density [H3.d4] at `(k̂⁺, k⁻, k_T)` times the
`X`, `l_T`, `l⁻` integral of `vertexM`, for every `η > 0`. The outer integral acts on the density only, so the
limit `η → 0⁺` is that of the kernel, `F_V` [G.37.V6].
-/

namespace DISFact.HardKernelReal

open MeasureTheory Complex Set Filter Topology _root_.DISFact.GE _root_.DISFact.PartonicEval
  _root_.DISFact.CtGraphs _root_.DISFact.OrderTwo

variable {th : QCDTheory} {f : Fin th.nf} {R : MomentumRouting (vertexLeft f)}
  {o u : Fin (vertexLeft f).g.loops}

/-- **[P4.h13.reg.e12.h1]** The transverse integral of the kernel is linear in a constant factor. -/
theorem radialDimReg_vertexM_const_mul (c : ℂ) (s : Bool) {Q x : ℝ} (hQ : 0 < Q) (h0 : x ≠ 0) (h1 : x ≠ 1)
    {ε : ℂ} (hε : ε ≠ 0) (hε1 : ‖ε‖ < 1) {η : ℝ} (hη : 0 < η) :
    radialDimReg.integral (FR.transverseDim ε) 2
        (fun v ρ => c * ∫ lm : ℝ, vertexM s Q x (‖v‖ ^ 2 + ρ ^ 2) ε η lm) =
      c * radialDimReg.integral (FR.transverseDim ε) 2
        (fun v ρ => ∫ lm : ℝ, vertexM s Q x (‖v‖ ^ 2 + ρ ^ 2) ε η lm) := by
  by_cases hx : x ∈ Ioo (0 : ℝ) 1
  · rw [radialDimReg_vertexM_eta_parallel one_le_two s hQ hx hε hε1 hη]
    obtain ⟨_, hi⟩ := etaShift_facts s hη
    have hf : (fun (v : EuclideanSpace ℝ (Fin 2)) (ρ : ℝ) =>
        c * ∫ lm : ℝ, vertexM s Q x (‖v‖ ^ 2 + ρ ^ 2) ε η lm) =
        fun v ρ => (c * (-8 * Real.pi * sgI s * Q ^ 2 * (1 - ε) *
            -(vertexN2 (Q ^ 2) ε (-(sgI s * η)) x / ((x * (1 - x) * Q ^ 2 : ℝ) : ℂ)))) /
              (((‖v‖ ^ 2 + ρ ^ 2 : ℝ) : ℂ) + (((x * (1 - x) * Q ^ 2 : ℝ) : ℂ) + -(sgI s * η))) +
          (c * (-8 * Real.pi * sgI s * Q ^ 2 * (1 - ε) *
            (vertexN1 (Q ^ 2) ε (-(sgI s * η)) x / ((x * (1 - x) * Q ^ 2 : ℝ) : ℂ)))) /
              (((‖v‖ ^ 2 + ρ ^ 2 : ℝ) : ℂ) + -(sgI s * η)) := by
      funext v ρ
      rw [integral_vertexM s _ hQ hx ε hη]
      ring
    rw [hf, radialDimReg_two_tadpoles_parallel one_le_two (mem_slitPlane_iff.2 (Or.inr hi))
      (mem_slitPlane_iff.2 (Or.inr (by rwa [add_im, ofReal_im, zero_add]))) hε hε1, vertexEta]
    ring
  · have hx' : x < 0 ∨ 1 < x := by
      by_contra h
      push Not at h
      exact hx ⟨lt_of_le_of_ne h.1 h0.symm, lt_of_le_of_ne h.2 h1⟩
    have hz : radialDimReg.integral (FR.transverseDim ε) 2 (fun _ _ => 0) = 0 := by
      have h := radialDimReg_two_tadpoles_parallel (r := 2) one_le_two (a := 1) (b := 1)
        (mem_slitPlane_iff.2 (Or.inl (by simp))) (mem_slitPlane_iff.2 (Or.inl (by simp))) hε hε1 0 0
      simpa using h
    simp only [integral_vertexM_eq_zero s _ hQ hx' ε hη, mul_zero, hz]

/-- **[P4.h13.reg.e12.d1]** The constant of the region value: `(2π)^{−8+2ε}`, the cut factor `π/q̂⁻` and
[P4.h13.reg.e11.d1]. -/
noncomputable def vertexRegionConst (K : Kin th.nf) (f : Fin th.nf) (pp qm : ℝ) (ε : ℂ) : ℂ :=
  ((2 * Real.pi : ℂ) ^ 8)⁻¹ * (2 * Real.pi : ℂ) ^ (2 * ε) * ((Real.pi : ℂ) / qm) * vertexPre K f pp ε

/-- **[P4.h13.reg.e12.h2]** The value [GE.E29l] at fixed `l⁺`, `l_T`, for `X ≠ 0, 1`. -/
theorem VertexRoute.termEvalDBlobAt_eq (h : VertexRoute R o u) (K : Kin th.nf) (hpdf : K.pdf = none)
    (hG : K.gaugeParam = 1) (l : List (UVSub (vertexLeft f))) {Q pp qm Pp : ℝ}
    (hq : (factorKin K).q = ⟨-pp, qm, 0⟩) (hP : (factorKin K).projectorP = ⟨Pp, 0, 0⟩)
    (hQ : 2 * pp * qm = Q ^ 2) (hp : 0 < pp) (hqm : 0 < qm) (ℓ : LoopMomenta (vertexLeft f)) (ρ : ℝ) {η : ℝ}
    (hη : 0 < η) {ε : ℂ} (hε : ε ≠ 0) (h0 : -(R.loopCoeff 2 u * (ℓ u).1) / pp ≠ 0)
    (h1 : -(R.loopCoeff 2 u * (ℓ u).1) / pp ≠ 1) :
    termEvalDBlobAt (vertexTerm f K R l) true (Pi.single u 1) (-ρ ^ 2) ℓ η ε =
      (vertexRegionConst (factorKin K) f pp qm ε *
        K.T.treeQuarkDensity f ⟨pp, R.loopCoeff 7 o * (ℓ o).1, (R.loopCoeff 7 o : ℝ) • (ℓ o).2⟩ * (pp : ℂ)⁻¹) *
          ∫ m : ℝ, vertexM true Q (-(R.loopCoeff 2 u * (ℓ u).1) / pp) (‖(ℓ u).2‖ ^ 2 + ρ ^ 2) ε η m := by
  obtain ⟨-, -, c2, -, -, -⟩ := h.coeffs
  have hpre := fun m => h.preIntegrandD_eq K hpdf hG l hq hP hQ hp.ne' ℓ m ρ η hε
  set X : ℝ := -(R.loopCoeff 2 u * (ℓ u).1) / pp with hX
  have hs : ∀ m : ℝ, pp * -(R.loopCoeff 2 u * m) = (-(pp * R.loopCoeff 2 u)) * m := fun m => by ring
  have ha : -(pp * (R.loopCoeff 2 u : ℝ)) ≠ 0 := by
    rcases c2 with e | e <;> rw [e] <;> simp [hp.ne']
  have habs : |(-(pp * (R.loopCoeff 2 u : ℝ)))⁻¹| = pp⁻¹ := by
    rw [abs_inv, abs_neg, abs_mul, abs_of_pos hp]
    rcases c2 with e | e <;> rw [e] <;> simp
  have hV : Integrable (vertexM true Q X (‖(ℓ u).2‖ ^ 2 + ρ ^ 2) ε η) := by
    have := integrable_vertexMinus (Q := Q) (‖(ℓ u).2‖ ^ 2 + ρ ^ 2) h0 h1 ε hη
    exact this
  have hint : Integrable fun m : ℝ => preIntegrandD (vertexTerm f K R l) ⟨Pi.single u 1,
      oneCutMom o u (R.loopCoeff 7 o) (factorKin K).q.plus ℓ m, -ρ ^ 2, true⟩ η (4 - 2 * ε) := by
    simp only [hpre, hs]
    exact (hV.comp_mul_left' ha).const_mul _
  have hL2 : (vertexLeft f).g.loops = 2 := by simp [FGraph.loops]
  have hL : 4 * (vertexLeft f).g.loops = 8 := by rw [hL2]
  have hq2 : (vertexTerm f K R l).factorTerm.kin.q.minus = qm := congrArg LC.minus hq
  refine ((h.oneCutLoop K l).termEvalDBlobAt_eq (-ρ ^ 2) η ℓ ε hint).trans ?_
  rw [hq2, ite_eq_left hqm, abs_of_pos hqm]
  have hI : ∫ m : ℝ, preIntegrandD (vertexTerm f K R l) ⟨Pi.single u 1,
      oneCutMom o u (R.loopCoeff 7 o) (factorKin K).q.plus ℓ m, -ρ ^ 2, true⟩ η (4 - 2 * ε) =
      vertexPre (factorKin K) f pp ε *
        K.T.treeQuarkDensity f ⟨pp, R.loopCoeff 7 o * (ℓ o).1, (R.loopCoeff 7 o : ℝ) • (ℓ o).2⟩ *
          ((pp : ℂ)⁻¹ * ∫ m : ℝ, vertexM true Q X (‖(ℓ u).2‖ ^ 2 + ρ ^ 2) ε η m) := by
    simp only [hpre, hs]
    rw [integral_const_mul, Measure.integral_comp_mul_left, habs, real_smul, ofReal_inv]
  refine (congrArg (fun z => _ * (_ * z)) hI).trans ?_
  rw [hL]
  unfold vertexRegionConst
  push_cast
  ring

set_option maxHeartbeats 1000000 in
/-- **[P4.h13.reg.e12] The hard loop's value [GE.E29n] of the region term** `T_{T} Γ` of the vertex left of the
cut, at every `η > 0`: constant times target density times the `X`, `l_T`, `l⁻` integral of the kernel. -/
theorem VertexRoute.hardValueOne_eq (h : VertexRoute R o u) (K : Kin th.nf) (hpdf : K.pdf = none)
    (hG : K.gaugeParam = 1) (l : List (UVSub (vertexLeft f))) {Q pp qm Pp : ℝ}
    (hq : (factorKin K).q = ⟨-pp, qm, 0⟩) (hP : (factorKin K).projectorP = ⟨Pp, 0, 0⟩)
    (hQ : 2 * pp * qm = Q ^ 2) (hQ0 : 0 < Q) (hp : 0 < pp) (b : {k // k ≠ u} → LF.Momentum) {η : ℝ}
    (hη : 0 < η) {ε : ℂ} (hε : ε ≠ 0) (hε1 : ‖ε‖ < 1) :
    hardValueOne radialDimReg (vertexTerm f K R l) u (Pi.single u 1) b η ε =
      vertexRegionConst (factorKin K) f pp qm ε *
        K.T.treeQuarkDensity f ⟨pp, R.loopCoeff 7 o * (b ⟨o, h.centre.ne⟩).1,
          (R.loopCoeff 7 o : ℝ) • (b ⟨o, h.centre.ne⟩).2⟩ *
        ∫ X in Ioo (0 : ℝ) 1, radialDimReg.integral (FR.transverseDim ε) 2
          (fun v ρ => ∫ m : ℝ, vertexM true Q X (‖v‖ ^ 2 + ρ ^ 2) ε η m) := by
  obtain ⟨-, -, c2, -, -, -⟩ := h.coeffs
  have hqm : 0 < qm := by
    have : 0 < 2 * pp * qm := by rw [hQ]; positivity
    exact (mul_pos_iff_of_pos_left (by linarith)).1 this
  have ho := h.oneCutLoop K l
  have hwo : ∀ lp v, withHard u b lp v o = b ⟨o, h.centre.ne⟩ := fun lp v => by
    simp [withHard, h.centre.ne]
  have hwu : ∀ lp v, withHard u b lp v u = (lp, v) := fun lp v => by simp [withHard]
  set dens := K.T.treeQuarkDensity f ⟨pp, R.loopCoeff 7 o * (b ⟨o, h.centre.ne⟩).1,
    (R.loopCoeff 7 o : ℝ) • (b ⟨o, h.centre.ne⟩).2⟩ with hdens
  set G : ℝ → ℂ := fun X => radialDimReg.integral (FR.transverseDim ε) 2
    (fun v ρ => ∫ m : ℝ, vertexM true Q X (‖v‖ ^ 2 + ρ ^ 2) ε η m) with hGd
  set a : ℝ := -(R.loopCoeff 2 u : ℝ) / pp with ha
  have ha0 : a ≠ 0 := by rw [ha]; rcases c2 with e | e <;> rw [e] <;> simp [hp.ne']
  have habs : |a⁻¹| = pp := by
    rw [ha, abs_inv, abs_div, abs_neg, abs_of_pos hp]
    rcases c2 with e | e <;> rw [e] <;> simp
  have hX : ∀ lp : ℝ, -((R.loopCoeff 2 u : ℝ) * lp) / pp = a * lp := fun lp => by rw [ha]; ring
  unfold hardValueOne
  rw [show pinPlus (vertexTerm f K R l) u = none from pinPlus_dis _ hpdf _, ho.hard]
  dsimp only
  have hae : (fun lp : ℝ => radialDimReg.integral (FR.transverseDim ε) 2 fun v ρ =>
      termEvalDBlobAt (vertexTerm f K R l) true (Pi.single u 1) (-ρ ^ 2) (withHard u b lp v) η ε) =ᵐ[volume]
      fun lp => (vertexRegionConst (factorKin K) f pp qm ε * dens * (pp : ℂ)⁻¹) * G (a * lp) := by
    have hz : ∀ᵐ lp : ℝ, lp ∉ ({0, a⁻¹} : Set ℝ) :=
      measure_eq_zero_iff_ae_notMem.1 ((Set.toFinite _).measure_zero _)
    filter_upwards [hz] with lp hlp
    simp only [mem_insert_iff, mem_singleton_iff, not_or] at hlp
    have h0 : a * lp ≠ 0 := mul_ne_zero ha0 hlp.1
    have h1 : a * lp ≠ 1 := fun e => hlp.2 (eq_inv_of_mul_eq_one_right e)
    rw [hGd]
    dsimp only
    rw [← radialDimReg_vertexM_const_mul _ true hQ0 h0 h1 hε hε1 hη]
    refine congrArg (radialDimReg.integral (FR.transverseDim ε) 2) (funext fun v => funext fun ρ => ?_)
    have := h.termEvalDBlobAt_eq K hpdf hG l hq hP hQ hp hqm (withHard u b lp v) ρ hη hε
      (by rw [hwu, hX]; exact h0) (by rw [hwu, hX]; exact h1)
    rw [this, hwu, hwo, hX]
  rw [integral_congr_ae hae, integral_const_mul, Measure.integral_comp_mul_left, habs, real_smul, hGd,
    integral_radialDimReg_vertexM_support 2 true hQ0 ε hη]
  have hpC : (pp : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  field_simp

end DISFact.HardKernelReal
