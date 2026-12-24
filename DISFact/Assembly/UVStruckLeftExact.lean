import DISFact.Assembly.UVStruckLeft

/-!
# [R.15a.3.p3.s24] `∫ dl⁻ A₀` of the residue term `t'` on `selfEnergyCutLeft` (B95)
-/

namespace DISFact

open Chain CtGraphs MeasureTheory Filter
open scoped Topology

variable {th : QCDTheory}

/-- **[R.15a.3.p3.s24c]** The tree value [R.15a.3.p3.s20] for a term without the on-shell kinematics. -/
theorem struckLeftTree_eq (f : Fin th.nf) (t : GE.Term (selfEnergyCutLeft f)) (hft : t.factorTerm = t)
    {c : Fin (selfEnergyCutLeft f).g.nH}
    {o u : Fin (selfEnergyCutLeft f).g.loops} {ℓ : LoopMomenta (selfEnergyCutLeft f)} {k : LC}
    (h : t.propMom c (GE.frameLoops o u ℓ 0 (GE.exactPlus t c o ℓ) 0) = k) :
    struckLeftTree f t c o u ℓ = GE.exactFactor t c o ℓ *
      (struckLeftEntry f t o u ℓ (GE.exactPlus t c o ℓ) ∘ₗ struckLeftBorn f t) (DiracModel4.γ (GE.cvec k)) := by
  unfold struckLeftTree
  rw [LinearMap.comp_apply, ← h]
  generalize t.factorTerm = t' at hft ⊢
  subst hft
  rfl

set_option maxHeartbeats 1600000 in
/-- **[R.15a.3.p3.s24] `∫ dl⁻ A₀` of `t'`:** `−π (4π)² Q_f²` times the tree, at every outer point (`P_T ≠ 0` included). -/
theorem struckLeft_integral_uvLogCoeff (f : Fin th.nf) (t : GE.Term (selfEnergyCutLeft f)) (hp : t.pairProj = [])
    (hpdf : t.kin.pdf = none) (hins : ∀ h, t.ins h = 1)
    (hres : t.res = GE.struckRules (7 : Fin 12) (2 : Fin 12) (4 : Fin 12) (6 : Fin 12))
    (h6 : t.gnum 6 = .feynman) (h9 : t.gnum 9 = .feynman) (hξ : t.kin.gaugeParam = 1)
    (hv : t.vsub 0 = GE.MomSub.id _) (hls : ∀ h, t.lsub h = GE.MomSub.id _) (hh : t.hardPlus = none)
    (hlp : t.leadingPower = false) {o u : Fin (selfEnergyCutLeft f).g.loops}
    (B : GE.StruckBasis t.route (2 : Fin 12) (6 : Fin 12) u o) (hcut : GE.OneCut t (7 : Fin 12) o u)
    (ℓ : LoopMomenta (selfEnergyCutLeft f)) (w : EuclideanSpace ℝ (Fin 2)) :
    ∫ l : ℝ, uvLogCoeff (GE.uvBarInput t u (Function.update ℓ u (l, w)) 0) =
      struckLeftC f t * struckLeftTree f t 7 o u ℓ := by
  have S := selfEnergyCutLeft_struckGraph f
  have hft : t.factorTerm = t := GE.factorTerm_of_exact t hlp
  obtain ⟨c0, c1, c7⟩ := struckLeft_leg_coeff f B
  obtain ⟨p7, p6, p4⟩ := struckLeft_momenta f t hls B hcut ℓ w
  set P := GE.exactPlus t 7 o ℓ with hP
  set Pm : ℝ := (t.route.loopCoeff 7 o : ℝ) * (ℓ o).1 + t.route.qCoeff 7 * t.kin.q.minus with hPm
  set PT : EuclideanSpace ℝ (Fin 2) := (t.route.loopCoeff 7 o : ℝ) • (ℓ o).2 with hPT
  set s : ℝ := (t.route.loopCoeff 6 u : ℝ) with hs
  have hs1 : s = 1 ∨ s = -1 := by
    rcases B.gg with h | h <;> simp [hs, h]
  set φ := struckLeftEntry f t o u ℓ P with hφ
  set ψ := φ ∘ₗ struckLeftBorn f t with hψ
  have key := GE.integral_uvLogCoeff_struckLoop (t := t) (u := u) (ℓ := fun l => Function.update ℓ u (l, w))
    (C := GE.exactFactor t 7 o ℓ)
    (e := fun i => 32 * Real.pi ^ 2 * Complex.I * (t.kin.charge f : ℂ) ^ 2 * slashCoeff ψ i) (s := s)
    (r := t.route.qCoeff 6 * t.kin.q.minus) (Pm := Pm) (ρ := fun _ => t.route.qCoeff 6 * t.kin.q.plus) (PT := PT)
    hs1 (fun h0 => .inl (by
      rw [GE.exactFactor, ← hPm, LF.cutFactor, ite_eq_right (not_lt.mpr h0)]; simp)) (by
    intro l v η _
    rw [GE.uvBarPoint_exact hcut hh (hls 7), LF.struckLoop, GE.minusValue_unique (ι := Unit)]
    simp only [Function.update_of_ne hcut.ne]
    rw [show GE.exactFactor t 7 o ℓ = ((2 * Real.pi : ℂ) ^ (4 * (selfEnergyCutLeft f).g.loops))⁻¹ *
      (LF.cutFactor (t.route.loopCoeff 7 o * (ℓ o).1 + t.route.qCoeff 7 * t.kin.q.minus) : ℂ) from rfl]
    refine congrArg _ (congrArg _ (funext fun δ => integral_congr_ae (ae_of_all _ fun y => congrArg _ ?_)))
    change GE.preIntegrandD t ⟨Pi.single u 1, GE.frameLoops o u (Function.update ℓ u (l, w)) v P y, 0, true⟩ η
      (4 - 2 * 0) = _
    rw [mul_zero, sub_zero]
    have hN := struckLeft_preIntegrand_entry f t hp hpdf hins hres (by rw [hft]; exact h6) (by rw [hft]; exact h9)
      (by rw [hft]; exact hξ)
      ⟨Pi.single u 1, GE.frameLoops o u (Function.update ℓ u (l, w)) v P y, 0, true⟩ rfl η
      (o := o) (u := u) (ℓ := ℓ) (P := P) fun σ =>
        struckLeft_targetFactor_frame f t hv c0 c1 B.two (Function.update_of_ne hcut.ne _ _) v P y σ
    rw [hft] at hN
    have hI := struckLeft_integrand f t
      ⟨Pi.single u 1, GE.frameLoops o u (Function.update ℓ u (l, w)) v P y, 0, true⟩ rfl η ψ (p6 l v y) (p4 l v y)
    rw [hN.trans hI])
  refine key.trans ?_
  have hup : Function.update ℓ u ((ℓ u).1, w) o = ℓ o := Function.update_of_ne hcut.ne _ _
  have hfr : GE.frameLoops o u ℓ 0 P 0 = GE.frameLoops o u (Function.update ℓ u ((ℓ u).1, w)) 0 P 0 := by
    funext j
    simp [GE.frameLoops, hup]
  have htree : struckLeftTree f t 7 o u ℓ = GE.exactFactor t 7 o ℓ *
      ψ (DiracModel4.γ (GE.cvec ⟨‖PT‖ ^ 2 / (2 * Pm), Pm, PT⟩)) := by
    have h7 : t.propMom 7 (GE.frameLoops o u ℓ 0 (GE.exactPlus t 7 o ℓ) 0) = ⟨‖PT‖ ^ 2 / (2 * Pm), Pm, PT⟩ := by
      rw [← hP, hfr]
      exact p7 _ _ _
    have h8 := struckLeftTree_eq f t hft h7
    rw [← hP, ← hφ, ← hψ] at h8
    exact h8
  rw [htree, slashCoeff_apply, struckLeftC, hft]
  push_cast
  linear_combination (16 * Real.pi ^ 3 * (t.kin.charge f : ℂ) ^ 2 * GE.exactFactor t 7 o ℓ *
    (slashCoeff ψ 0 * ((‖PT‖ : ℂ) ^ 2 / (2 * Pm)) + slashCoeff ψ 1 * Pm + slashCoeff ψ 2 * (PT 0 : ℝ) +
      slashCoeff ψ 3 * (PT 1 : ℝ))) * Complex.I_sq

end DISFact
