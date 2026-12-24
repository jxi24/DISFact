import DISFact.Assembly.UVStruckLeft

/-!
# [R.15a.3.p3.s25], [R.15a.3.p3.s26] `∫ dl⁻ A₀` of the residue term of `T_{0} t` on `selfEnergyCutLeft` (B95)
-/

namespace DISFact

open Chain CtGraphs MeasureTheory Filter
open scoped Topology

variable {th : QCDTheory}

set_option maxHeartbeats 1600000 in
/-- **[R.15a.3.p3.s25] `∫ dl⁻ A₀` of `T_{0} t'`:** `−π (4π)² Q_f²` times the tree with the hard kinematics (`p̂⁺ = 0`,
`p̂_T = 0`), at every outer point. -/
theorem struckLeft_integral_uvLogCoeff_target (f : Fin th.nf) (t : GE.Term (selfEnergyCutLeft f))
    {o u : Fin (selfEnergyCutLeft f).g.loops}
    (E : GE.TargetTerm t 0 (2 : Fin 12) (4 : Fin 12) (7 : Fin 12) (6 : Fin 12) (0 : Fin 12) (10 : Fin 12) o)
    (hres : t.res = GE.struckRules (7 : Fin 12) (2 : Fin 12) (4 : Fin 12) (6 : Fin 12))
    (B : GE.StruckBasis t.route (2 : Fin 12) (6 : Fin 12) u o) (hcut : GE.OneCut t (7 : Fin 12) o u)
    (ℓ : LoopMomenta (selfEnergyCutLeft f)) (w : EuclideanSpace ℝ (Fin 2)) :
    ∫ l : ℝ, uvLogCoeff (GE.uvBarInput t u (Function.update ℓ u (l, w)) 0) =
      struckLeftC f t * struckLeftTreeHard f t o u ℓ := by
  have S := selfEnergyCutLeft_struckGraph f
  obtain ⟨c0, c1, c7⟩ := struckLeft_leg_coeff f B
  have hξ : t.factorTerm.kin.gaugeParam = 1 := by
    exact E.gauge
  have hcomp : ∀ {h : Fin 12}, t.lsub h = GE.tgtSub o → ∀ L, _ := fun {h} hs L =>
    GE.propMom_tgtSub t.factorTerm B.two B.ne (h := h) hs L
  set P : ℝ := -(t.route.loopCoeff 7 o * (t.route.qCoeff 7 * t.factorTerm.kin.q.plus)) with hP
  set Pm : ℝ := t.route.qCoeff 7 * t.factorTerm.kin.q.minus with hPm
  have hr7s : (t.route.loopCoeff 7 o : ℝ) * (t.route.loopCoeff 7 o : ℝ) = 1 := hcut.sq
  have p7 : ∀ ℓ' v y, t.factorTerm.propMom 7 (GE.frameLoops o u ℓ' v P y) =
      ⟨‖(0 : EuclideanSpace ℝ (Fin 2))‖ ^ 2 / (2 * Pm), Pm, 0⟩ := by
    intro ℓ' v y
    obtain ⟨m1, m2, m3⟩ := hcomp E.lc (GE.frameLoops o u ℓ' v P y)
    have hc7 : t.factorTerm.route.loopCoeff 7 u = 0 := c7
    rw [hc7] at m1 m2 m3
    refine GE.lc_ext (m1.trans ?_) (m2.trans ?_) (m3.trans ?_)
    · simp only [GE.frameLoops, ite_true, norm_zero, Int.cast_zero, zero_mul, zero_add, hP]
      change (t.route.loopCoeff 7 o : ℝ) * _ + (t.route.qCoeff 7 : ℝ) * _ = _
      rw [zero_pow two_ne_zero, zero_div]
      linear_combination (-(t.route.qCoeff 7 : ℝ) * t.factorTerm.kin.q.plus) * hr7s
    · rw [Int.cast_zero, zero_mul, zero_add]; rfl
    · rw [GE.Kin.q_perp]; simp
  set s : ℝ := (t.route.loopCoeff 6 u : ℝ) with hs
  have hs1 : s = 1 ∨ s = -1 := by
    rcases B.gg with h | h <;> simp [hs, h]
  have p6 : ∀ l v y, t.factorTerm.propMom 6 (GE.frameLoops o u (Function.update ℓ u (l, w)) v P y) =
      ⟨s * y + t.route.qCoeff 6 * t.factorTerm.kin.q.plus, s * l + t.route.qCoeff 6 * t.factorTerm.kin.q.minus,
        s • v⟩ := by
    intro l v y
    obtain ⟨m1, m2, m3⟩ := hcomp E.lg (GE.frameLoops o u (Function.update ℓ u (l, w)) v P y)
    have hc6 : t.factorTerm.route.loopCoeff 6 o = 0 := B.gt
    rw [hc6] at m1
    refine GE.lc_ext (m1.trans ?_) (m2.trans ?_) (m3.trans ?_)
    · simp only [GE.frameLoops, hcut.ne.symm, ite_false, Int.cast_zero, zero_mul, add_zero]; rfl
    · simp only [GE.frameLoops, hcut.ne.symm, ite_false, Function.update_self]; rfl
    · simp only [GE.frameLoops, hcut.ne.symm, ite_false, GE.Kin.q_perp, smul_zero, add_zero]; rfl
  have p4 : ∀ l v y, t.factorTerm.propMom 4 (GE.frameLoops o u (Function.update ℓ u (l, w)) v P y) =
      ⟨‖(0 : EuclideanSpace ℝ (Fin 2))‖ ^ 2 / (2 * Pm) - (s * y + t.route.qCoeff 6 * t.factorTerm.kin.q.plus),
        Pm - (s * l + t.route.qCoeff 6 * t.factorTerm.kin.q.minus), 0 - s • v⟩ := by
    intro l v y
    have hlm : ∀ {h : Fin 12}, t.lsub h = GE.tgtSub o → ∀ L, t.factorTerm.propMom h L =
        GE.lineMomentum t.route t.factorTerm.kin.q h ((GE.tgtSub o).apply L) := by
      intro h hh L
      have : t.factorTerm.lsub h = GE.tgtSub o := hh
      rw [GE.Term.propMom, this]; rfl
    obtain ⟨m1, m2, m3, m4⟩ := S.momenta t.route t.factorTerm.kin.q
      ((GE.tgtSub o).apply (GE.frameLoops o u (Function.update ℓ u (l, w)) v P y))
    rw [← m4, ← hlm E.lc, ← hlm E.lb, ← hlm E.lg, p7, p6] at m1 m2 m3
    refine GE.lc_ext ?_ ?_ ?_
    · linear_combination -m1
    · linear_combination -m2
    · first
      | exact eq_sub_of_add_eq m3.symm
      | exact eq_sub_of_add_eq' m3.symm
  set φ := struckLeftTrace f t o u ℓ P with hφ
  set ψ := φ ∘ₗ struckLeftBorn f t.factorTerm with hψ
  set e₀ : Fin 4 → ℂ := fun i => 32 * Real.pi ^ 2 * Complex.I * (t.factorTerm.kin.charge f : ℂ) ^ 2 *
    slashCoeff ψ i with he₀
  have key := GE.integral_uvLogCoeff_struckLoop (t := t) (u := u) (ℓ := fun l => Function.update ℓ u (l, w))
    (C := ((2 * Real.pi : ℂ) ^ (4 * (selfEnergyCutLeft f).g.loops))⁻¹)
    (e := fun i => (LF.cutFactor Pm : ℂ) * e₀ i) (s := s)
    (r := t.route.qCoeff 6 * t.factorTerm.kin.q.minus) (Pm := Pm)
    (ρ := fun _ => t.route.qCoeff 6 * t.factorTerm.kin.q.plus) (PT := 0)
    hs1 (fun h0 => .inr (by
      funext i
      rw [LF.cutFactor, ite_eq_right (not_lt.mpr h0)]; simp)) (by
    intro l v η _
    rw [GE.uvBarPoint_hard hcut E.hard (fun L => by rw [E.lc, GE.tgtSub_apply, ite_eq_left rfl]; rfl),
      LF.struckLoop, GE.minusValue_unique (ι := Unit)]
    refine congrArg _ (congrArg _ (funext fun δ => integral_congr_ae (ae_of_all _ fun y => congrArg _ ?_)))
    change (LF.cutFactor Pm : ℂ) * GE.preIntegrandD t
      ⟨Pi.single u 1, GE.frameLoops o u (Function.update ℓ u (l, w)) v P y, 0, true⟩ η (4 - 2 * 0) = _
    rw [mul_zero, sub_zero]
    have hN := (struckLeft_preIntegrand_trace f t E.pair E.pdf E.ins hres (E.gnum _) (E.gnum _) hξ
      ⟨Pi.single u 1, GE.frameLoops o u (Function.update ℓ u (l, w)) v P y, 0, true⟩ rfl η
      (o := o) (u := u) (ℓ := ℓ) (P := P) fun σ =>
        struckLeft_targetFactor_frame f t E.vT c0 c1 B.two (Function.update_of_ne hcut.ne _ _) v P y σ).trans
      (struckLeft_integrand f t.factorTerm
        ⟨Pi.single u 1, GE.frameLoops o u (Function.update ℓ u (l, w)) v P y, 0, true⟩ rfl η ψ
        (p6 l v y) (p4 l v y))
    rw [hN]
    dsimp only
    rw [← mul_div_assoc]
    refine congrArg₂ (· / ·) ?_ rfl
    simp only [he₀]
    ring)
  refine key.trans ?_
  have htree : struckLeftTreeHard f t o u ℓ = ((2 * Real.pi : ℂ) ^ (4 * (selfEnergyCutLeft f).g.loops))⁻¹ *
      (LF.cutFactor Pm : ℂ) *
      ψ (DiracModel4.γ (GE.cvec ⟨‖(0 : EuclideanSpace ℝ (Fin 2))‖ ^ 2 / (2 * Pm), Pm, 0⟩)) := by
    rw [struckLeftTreeHard, ← hP, p7, hψ, LinearMap.comp_apply, hφ]
  rw [htree, slashCoeff_apply, struckLeftC]
  simp only [he₀]
  push_cast
  linear_combination (16 * Real.pi ^ 3 * (t.factorTerm.kin.charge f : ℂ) ^ 2 *
    (((2 * Real.pi : ℂ) ^ (4 * (selfEnergyCutLeft f).g.loops))⁻¹ * (LF.cutFactor Pm : ℂ)) *
    (slashCoeff ψ 0 * ((‖(0 : EuclideanSpace ℝ (Fin 2))‖ : ℂ) ^ 2 / (2 * Pm)) + slashCoeff ψ 1 * Pm +
      slashCoeff ψ 2 * (((0 : EuclideanSpace ℝ (Fin 2)) 0 : ℝ) : ℂ) +
      slashCoeff ψ 3 * (((0 : EuclideanSpace ℝ (Fin 2)) 1 : ℝ) : ℂ))) * Complex.I_sq

/-- **[R.15a.3.p3.s26]** The constant is `−1 ×` the one of the vertex side of [R.15a.3.p2] at equal charges; with the half
per side of [R.15a.d1r] the struck line has `−1/2` of it. -/
theorem struckLeftC_eq_neg_vertexLeftC (f : Fin th.nf) (t : GE.Term (selfEnergyCutLeft f))
    (b : GE.Term (vertexLeft f)) (h : t.factorTerm.kin.charge f = b.factorTerm.kin.charge f) :
    struckLeftC f t = -vertexLeftC f b := by
  rw [struckLeftC, vertexLeftC, vertexLeftKappa, h]
  push_cast
  linear_combination (Real.pi * (4 * Real.pi) ^ 2 * (b.factorTerm.kin.charge f : ℂ) ^ 2 * (Complex.I ^ 2 - 1) *
    (Complex.I ^ 4 + 1)) * Complex.I_sq

/-- **[R.15a.3.p3.s26a]** The Born chain [R.15a.3.p3.s14] is the tree matrix [R.15a.3.p2.v108e] of the vertex graphs. -/
theorem struckBorn_eq_crossBorn (ab : ℂ × ℂ) (P X : Matrix (Fin 4) (Fin 4) ℂ) :
    struckBorn ab P X = crossBorn ab P X := by
  rw [struckBorn_apply]
  simp only [crossBorn]

end DISFact
