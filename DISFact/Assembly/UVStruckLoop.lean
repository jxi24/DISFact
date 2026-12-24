import DISFact.Assembly.UVStruckRight
import DISFact.Assembly.UVVertexInput
import DISFact.Assembly.WitnessStruckTarget

/-!
# [R.15a.3.p3.s39]–[R.15a.3.p3.s42] `∫ dl⁻ A₀` of a virtual cut of the struck line, for any graph (B95)

One evaluation for the loop on either side of the cut and for both flows. The graph enters through the coefficients of
the cut line `e`, the loop quark `b` and the gluon `g` ([R.15a.3.p3.s39]) and through the form of the pre-integrand
([R.15a.3.p3.s40]). The value is `−16 π³ Q_f²` times the functional at the momentum of the cut line.
-/

namespace DISFact

open MeasureTheory Filter GE
open scoped Topology

variable {th : QCDTheory} {Γ : CutGraph th.nf}

/-- **[R.15a.3.p3.s18]** The slashed momentum in light-cone components. -/
theorem slash_components (k : LC) : DiracModel4.γ (GE.cvec k) =
    (k.plus : ℂ) • DiracModel4.γ (GE.cvec ⟨1, 0, 0⟩) + (k.minus : ℂ) • DiracModel4.γ (GE.cvec ⟨0, 1, 0⟩) +
      (k.perp 0 : ℂ) • DiracModel4.γ (GE.cvec ⟨0, 0, !₂[1, 0]⟩) +
        (k.perp 1 : ℂ) • DiracModel4.γ (GE.cvec ⟨0, 0, !₂[0, 1]⟩) := by
  simp only [← map_smul, ← map_add]
  congr 1
  funext μ
  simp only [GE.cvec, Pi.add_apply, Pi.smul_apply, smul_eq_mul, LC.toMink]
  fin_cases μ <;> simp <;> ring

/-- **[R.15a.3.p3.s18]** The coefficients of a linear functional of `k̸` in light-cone components. -/
noncomputable def slashCoeff (ψ : Matrix (Fin 4) (Fin 4) ℂ →ₗ[ℂ] ℂ) : Fin 4 → ℂ :=
  ![ψ (DiracModel4.γ (GE.cvec ⟨1, 0, 0⟩)), ψ (DiracModel4.γ (GE.cvec ⟨0, 1, 0⟩)),
    ψ (DiracModel4.γ (GE.cvec ⟨0, 0, !₂[1, 0]⟩)), ψ (DiracModel4.γ (GE.cvec ⟨0, 0, !₂[0, 1]⟩))]

/-- **[R.15a.3.p3.s18]** -/
theorem slashCoeff_apply (ψ : Matrix (Fin 4) (Fin 4) ℂ →ₗ[ℂ] ℂ) (k : LC) :
    ψ (DiracModel4.γ (GE.cvec k)) = slashCoeff ψ 0 * k.plus + slashCoeff ψ 1 * k.minus +
      slashCoeff ψ 2 * (k.perp 0 : ℝ) + slashCoeff ψ 3 * (k.perp 1 : ℝ) := by
  rw [slash_components]
  simp only [map_add, map_smul, smul_eq_mul, slashCoeff, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  ring

/-- **[R.15a.3.p3.s39] The coefficients of a virtual cut of the struck line:** cut line `e`, loop quark `b`, gluon `g`, all
oriented along the momentum of `e`; gluon loop `u`, outer loop `o`. -/
structure StruckLines (R : MomentumRouting Γ) (e b g : Fin Γ.g.nH) (u o : Fin Γ.g.loops) : Prop where
  two : ∀ j, j = u ∨ j = o
  ne : u ≠ o
  gu : R.loopCoeff g u = 1 ∨ R.loopCoeff g u = -1
  go : R.loopCoeff g o = 0
  sum : ∀ j, R.loopCoeff e j = R.loopCoeff b j + R.loopCoeff g j
  sumq : R.qCoeff e = R.qCoeff b + R.qCoeff g

/-- **[R.15a.3.p3.s39]** Momentum conservation on the lines. -/
theorem StruckLines.momenta {R : MomentumRouting Γ} {e b g : Fin Γ.g.nH} {u o : Fin Γ.g.loops}
    (S : StruckLines R e b g u o) (k : LC) (L : FullLoop Γ) :
    (lineMomentum R k b L).plus = (lineMomentum R k e L).plus - (lineMomentum R k g L).plus ∧
    (lineMomentum R k b L).minus = (lineMomentum R k e L).minus - (lineMomentum R k g L).minus ∧
    (lineMomentum R k b L).perp = (lineMomentum R k e L).perp - (lineMomentum R k g L).perp := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [lineMomentum, lcAdd, zlin, lcZsmul, S.sum, S.sumq, Int.cast_add, add_mul, Finset.sum_add_distrib]
    ring
  · simp only [lineMomentum, lcAdd, zlin, lcZsmul, S.sum, S.sumq, Int.cast_add, add_mul, Finset.sum_add_distrib]
    ring
  · simp only [lineMomentum, lcAdd, zlin, lcZsmul, S.sum, S.sumq, Int.cast_add, add_smul, Finset.sum_add_distrib]
    abel

/-- **[R.15a.3.p3.s40] The scalar factor of the loop:** `± 32 π² i Q_f² / (D_g D_b)` with `D ± iη`. -/
noncomputable def struckDen (left : Bool) (q2 : ℂ) (k q : LC) (η : ℝ) : ℂ :=
  32 * Real.pi ^ 2 * (LF.sideSg left * Complex.I) * q2 /
    ((((2 * k.plus * k.minus - ‖k.perp‖ ^ 2 : ℝ) : ℂ) + LF.sideSg left * (η * Complex.I)) *
      (((2 * q.plus * q.minus - ‖q.perp‖ ^ 2 : ℝ) : ℂ) + LF.sideSg left * (η * Complex.I)))

/-- **[R.15a.3.p3.s40]** The integrand in the form of [R.15a.3.p3.s34]. -/
theorem struckDen_mul (left : Bool) (q2 : ℂ) (η : ℝ) (ψ : Matrix (Fin 4) (Fin 4) ℂ →ₗ[ℂ] ℂ)
    {κ y ρ Pm lm : ℝ} {PT lT : EuclideanSpace ℝ (Fin 2)} {k q : LC} (h6 : k = ⟨κ * y + ρ, lm, lT⟩)
    (h4 : q = ⟨‖PT‖ ^ 2 / (2 * Pm) - (κ * y + ρ), Pm - lm, PT - lT⟩) :
    struckDen left q2 k q η * ψ (DiracModel4.γ (cvec k)) =
      let e : Fin 4 → ℂ := fun i => 32 * Real.pi ^ 2 * (LF.sideSg left * Complex.I) * q2 * slashCoeff ψ i
      ((e 1 * lm + e 2 * (lT 0 : ℝ) + e 3 * (lT 1 : ℝ)) + e 0 * ((κ * y + ρ : ℝ) : ℂ)) /
        ((((2 * (κ * y + ρ) * lm - ‖lT‖ ^ 2 : ℝ) : ℂ) + LF.sideSg left * (η * Complex.I)) *
          (((2 * (‖PT‖ ^ 2 / (2 * Pm) - (κ * y + ρ)) * (Pm - lm) - ‖PT - lT‖ ^ 2 : ℝ) : ℂ) +
            LF.sideSg left * (η * Complex.I))) := by
  subst h6 h4
  rw [slashCoeff_apply, struckDen]
  dsimp only
  ring

/-- **[R.15a.3.p3.s40]** The square of the side sign. -/
theorem sideSg_mul_self (left : Bool) : LF.sideSg left * LF.sideSg left = 1 := by
  cases left <;> simp [LF.sideSg]

set_option maxHeartbeats 1600000 in
/-- **[R.15a.3.p3.s41] `∫ dl⁻ A₀` for exact kinematics:** `−16 π³ Q_f²` times the cut factor and the functional `ψ` at the
momentum of the cut line, at every outer point. -/
theorem struck_integral_exact (left : Bool) {t : Term Γ} {e b g : Fin Γ.g.nH} {o u : Fin Γ.g.loops}
    (S : StruckLines t.route e b g u o) (hcut : OneCut t e o u) (hh : t.hardPlus = none)
    (he : t.lsub e = MomSub.id _) (hb : t.lsub b = MomSub.id _) (hg : t.lsub g = MomSub.id _) {q2 : ℂ}
    {ψ : Matrix (Fin 4) (Fin 4) ℂ →ₗ[ℂ] ℂ} (ℓ : LoopMomenta Γ) (w : EuclideanSpace ℝ (Fin 2))
    (hN : ∀ l v y η, preIntegrandD t ⟨Pi.single u 1, frameLoops o u (Function.update ℓ u (l, w)) v
        (exactPlus t e o ℓ) y, 0, true⟩ η 4 =
      struckDen left q2 (t.propMom g (frameLoops o u (Function.update ℓ u (l, w)) v (exactPlus t e o ℓ) y))
          (t.propMom b (frameLoops o u (Function.update ℓ u (l, w)) v (exactPlus t e o ℓ) y)) η *
        ψ (DiracModel4.γ (cvec (t.propMom g
          (frameLoops o u (Function.update ℓ u (l, w)) v (exactPlus t e o ℓ) y))))) :
    let Pm : ℝ := (t.route.loopCoeff e o : ℝ) * (ℓ o).1 + t.route.qCoeff e * t.kin.q.minus
    let PT : EuclideanSpace ℝ (Fin 2) := (t.route.loopCoeff e o : ℝ) • (ℓ o).2
    ∫ l : ℝ, uvLogCoeff (uvBarInput t u (Function.update ℓ u (l, w)) 0) =
      -(16 * Real.pi ^ 3 * q2) *
        (exactFactor t e o ℓ * ψ (DiracModel4.γ (cvec ⟨‖PT‖ ^ 2 / (2 * Pm), Pm, PT⟩))) := by
  intro Pm PT
  have hmom : ∀ {h}, t.lsub h = MomSub.id _ → ∀ L, t.propMom h L = lineMomentum t.route t.kin.q h L :=
    fun {h} hh L => by rw [Term.propMom, hh, MomSub.id_apply]
  set P := exactPlus t e o ℓ with hP
  have hPm : Pm = (t.route.loopCoeff e o : ℝ) * (ℓ o).1 + t.route.qCoeff e * t.kin.q.minus := rfl
  have hPT : PT = (t.route.loopCoeff e o : ℝ) • (ℓ o).2 := rfl
  have hr7s : (t.route.loopCoeff e o : ℝ) * (t.route.loopCoeff e o : ℝ) = 1 := hcut.sq
  set s : ℝ := (t.route.loopCoeff g u : ℝ) with hs
  have hs1 : s = 1 ∨ s = -1 := by rcases S.gu with h | h <;> simp [hs, h]
  have p7 : ∀ l v y, t.propMom e (frameLoops o u (Function.update ℓ u (l, w)) v P y) =
      ⟨‖PT‖ ^ 2 / (2 * Pm), Pm, PT⟩ := by
    intro l v y
    rw [hmom he, hcut.line]
    simp only [frameLoops, ite_true, Function.update_of_ne hcut.ne, Kin.q_perp, smul_zero, add_zero]
    refine lc_ext ?_ rfl rfl
    simp only [hP, exactPlus, ← hPm, ← hPT, LF.onShellMinus]
    linear_combination (‖PT‖ ^ 2 / (2 * Pm) - t.route.qCoeff e * t.kin.q.plus) * hr7s
  have p6 : ∀ l v y, t.propMom g (frameLoops o u (Function.update ℓ u (l, w)) v P y) =
      ⟨s * y + t.route.qCoeff g * t.kin.q.plus, s * l + t.route.qCoeff g * t.kin.q.minus, s • v⟩ := by
    intro l v y
    have hu2 : (Finset.univ : Finset (Fin Γ.g.loops)) = {u, o} := by
      ext j; simpa using S.two j
    rw [hmom hg]
    simp only [lineMomentum, zlin, lcAdd, lcZsmul, hu2, Finset.sum_pair S.ne, S.go, frameLoops,
      hcut.ne.symm, ite_true, ite_false, Function.update_self, Kin.q_perp, Int.cast_zero, zero_mul, zero_smul,
      smul_zero, add_zero, ← hs]
  have p4 : ∀ l v y, t.propMom b (frameLoops o u (Function.update ℓ u (l, w)) v P y) =
      ⟨‖PT‖ ^ 2 / (2 * Pm) - (s * y + t.route.qCoeff g * t.kin.q.plus),
        Pm - (s * l + t.route.qCoeff g * t.kin.q.minus), PT - s • v⟩ := by
    intro l v y
    obtain ⟨m1, m2, m3⟩ := S.momenta t.kin.q (frameLoops o u (Function.update ℓ u (l, w)) v P y)
    rw [← hmom hb, ← hmom he, ← hmom hg, p7, p6] at m1 m2 m3
    exact lc_ext m1 m2 m3
  have key := integral_uvLogCoeff_struckLoopS left (t := t) (u := u) (ℓ := fun l => Function.update ℓ u (l, w))
    (C := exactFactor t e o ℓ)
    (e := fun i => 32 * Real.pi ^ 2 * (LF.sideSg left * Complex.I) * q2 * slashCoeff ψ i) (s := s)
    (r := t.route.qCoeff g * t.kin.q.minus) (Pm := Pm) (ρ := fun _ => t.route.qCoeff g * t.kin.q.plus) (PT := PT)
    hs1 (fun h0 => .inl (by
      rw [exactFactor, ← hPm, LF.cutFactor, ite_eq_right (not_lt.mpr h0)]; simp)) (by
    intro l v η _
    rw [uvBarPoint_exact hcut hh he, LF.struckLoopS, minusValue_unique (ι := Unit)]
    simp only [Function.update_of_ne hcut.ne]
    rw [show exactFactor t e o ℓ = ((2 * Real.pi : ℂ) ^ (4 * Γ.g.loops))⁻¹ *
      (LF.cutFactor (t.route.loopCoeff e o * (ℓ o).1 + t.route.qCoeff e * t.kin.q.minus) : ℂ) from rfl]
    refine congrArg _ (congrArg _ (funext fun δ => integral_congr_ae (ae_of_all _ fun y => congrArg _ ?_)))
    change preIntegrandD t ⟨Pi.single u 1, frameLoops o u (Function.update ℓ u (l, w)) v P y, 0, true⟩ η
      (4 - 2 * 0) = _
    rw [mul_zero, sub_zero, hN l v y η]
    exact struckDen_mul left q2 η ψ (p6 l v y) (p4 l v y))
  refine key.trans ?_
  rw [slashCoeff_apply]
  push_cast
  have h2 := sideSg_mul_self left
  linear_combination (16 * Real.pi ^ 3 * q2 * exactFactor t e o ℓ *
    (slashCoeff ψ 0 * ((‖PT‖ : ℂ) ^ 2 / (2 * Pm)) + slashCoeff ψ 1 * Pm + slashCoeff ψ 2 * (PT 0 : ℝ) +
      slashCoeff ψ 3 * (PT 1 : ℝ))) * (Complex.I_sq * LF.sideSg left * LF.sideSg left - h2)

set_option maxHeartbeats 1600000 in
/-- **[R.15a.3.p3.s42] `∫ dl⁻ A₀` for the hard kinematics of `T_{0}`:** as [R.15a.3.p3.s41], with the cut line at
`p̂ = (0, q̂⁻, 0)`. -/
theorem struck_integral_target (left : Bool) {t : Term Γ} {e b g : Fin Γ.g.nH} {o u : Fin Γ.g.loops}
    (S : StruckLines t.route e b g u o) (hcut : OneCut t e o u) (hh : t.hardPlus = some o)
    (he : t.lsub e = tgtSub o) (hb : t.lsub b = tgtSub o) (hg : t.lsub g = tgtSub o) {q2 : ℂ}
    {ψ : Matrix (Fin 4) (Fin 4) ℂ →ₗ[ℂ] ℂ} (ℓ : LoopMomenta Γ) (w : EuclideanSpace ℝ (Fin 2)) :
    let P : ℝ := -(t.route.loopCoeff e o * (t.route.qCoeff e * t.factorTerm.kin.q.plus))
    let Pm : ℝ := t.route.qCoeff e * t.factorTerm.kin.q.minus
    (∀ l v y η, preIntegrandD t ⟨Pi.single u 1, frameLoops o u (Function.update ℓ u (l, w)) v P y, 0, true⟩ η 4 =
      struckDen left q2 (t.factorTerm.propMom g (frameLoops o u (Function.update ℓ u (l, w)) v P y))
          (t.factorTerm.propMom b (frameLoops o u (Function.update ℓ u (l, w)) v P y)) η *
        ψ (DiracModel4.γ (cvec (t.factorTerm.propMom g (frameLoops o u (Function.update ℓ u (l, w)) v P y))))) →
    ∫ l : ℝ, uvLogCoeff (uvBarInput t u (Function.update ℓ u (l, w)) 0) =
      -(16 * Real.pi ^ 3 * q2) * (((2 * Real.pi : ℂ) ^ (4 * Γ.g.loops))⁻¹ * (LF.cutFactor Pm : ℂ) *
        ψ (DiracModel4.γ (cvec ⟨0, Pm, 0⟩))) := by
  intro P Pm hN
  have hP : P = -(t.route.loopCoeff e o * (t.route.qCoeff e * t.factorTerm.kin.q.plus)) := rfl
  have hPm : Pm = t.route.qCoeff e * t.factorTerm.kin.q.minus := rfl
  have hr7s : (t.route.loopCoeff e o : ℝ) * (t.route.loopCoeff e o : ℝ) = 1 := hcut.sq
  have hcomp : ∀ {h}, t.lsub h = tgtSub o → ∀ L, _ := fun {h} hs L =>
    propMom_tgtSub t.factorTerm S.two S.ne (h := h) hs L
  have p7 : ∀ ℓ' v y, t.factorTerm.propMom e (frameLoops o u ℓ' v P y) =
      ⟨‖(0 : EuclideanSpace ℝ (Fin 2))‖ ^ 2 / (2 * Pm), Pm, 0⟩ := by
    intro ℓ' v y
    obtain ⟨m1, m2, m3⟩ := hcomp he (frameLoops o u ℓ' v P y)
    have hc7 : t.factorTerm.route.loopCoeff e u = 0 := hcut.cu
    rw [hc7] at m1 m2 m3
    refine lc_ext (m1.trans ?_) (m2.trans ?_) (m3.trans ?_)
    · simp only [frameLoops, ite_true, norm_zero, Int.cast_zero, zero_mul, zero_add, hP]
      change (t.route.loopCoeff e o : ℝ) * _ + (t.route.qCoeff e : ℝ) * _ = _
      rw [zero_pow two_ne_zero, zero_div]
      linear_combination (-(t.route.qCoeff e : ℝ) * t.factorTerm.kin.q.plus) * hr7s
    · rw [Int.cast_zero, zero_mul, zero_add]; rfl
    · rw [Kin.q_perp]; simp
  set s : ℝ := (t.route.loopCoeff g u : ℝ) with hs
  have hs1 : s = 1 ∨ s = -1 := by rcases S.gu with h | h <;> simp [hs, h]
  have p6 : ∀ l v y, t.factorTerm.propMom g (frameLoops o u (Function.update ℓ u (l, w)) v P y) =
      ⟨s * y + t.route.qCoeff g * t.factorTerm.kin.q.plus, s * l + t.route.qCoeff g * t.factorTerm.kin.q.minus,
        s • v⟩ := by
    intro l v y
    obtain ⟨m1, m2, m3⟩ := hcomp hg (frameLoops o u (Function.update ℓ u (l, w)) v P y)
    have hc6 : t.factorTerm.route.loopCoeff g o = 0 := S.go
    rw [hc6] at m1
    refine lc_ext (m1.trans ?_) (m2.trans ?_) (m3.trans ?_)
    · simp only [frameLoops, hcut.ne.symm, ite_false, Int.cast_zero, zero_mul, add_zero]; rfl
    · simp only [frameLoops, hcut.ne.symm, ite_false, Function.update_self]; rfl
    · simp only [frameLoops, hcut.ne.symm, ite_false, Kin.q_perp, smul_zero, add_zero]; rfl
  have p4 : ∀ l v y, t.factorTerm.propMom b (frameLoops o u (Function.update ℓ u (l, w)) v P y) =
      ⟨‖(0 : EuclideanSpace ℝ (Fin 2))‖ ^ 2 / (2 * Pm) - (s * y + t.route.qCoeff g * t.factorTerm.kin.q.plus),
        Pm - (s * l + t.route.qCoeff g * t.factorTerm.kin.q.minus), 0 - s • v⟩ := by
    intro l v y
    have hlm : ∀ {h}, t.lsub h = tgtSub o → ∀ L, t.factorTerm.propMom h L =
        lineMomentum t.route t.factorTerm.kin.q h ((tgtSub o).apply L) := by
      intro h hh L
      have : t.factorTerm.lsub h = tgtSub o := hh
      rw [Term.propMom, this]; rfl
    obtain ⟨m1, m2, m3⟩ := S.momenta t.factorTerm.kin.q
      ((tgtSub o).apply (frameLoops o u (Function.update ℓ u (l, w)) v P y))
    rw [← hlm hb, ← hlm he, ← hlm hg, p7, p6] at m1 m2 m3
    exact lc_ext m1 m2 m3
  have key := integral_uvLogCoeff_struckLoopS left (t := t) (u := u) (ℓ := fun l => Function.update ℓ u (l, w))
    (C := ((2 * Real.pi : ℂ) ^ (4 * Γ.g.loops))⁻¹)
    (e := fun i => (LF.cutFactor Pm : ℂ) *
      (32 * Real.pi ^ 2 * (LF.sideSg left * Complex.I) * q2 * slashCoeff ψ i)) (s := s)
    (r := t.route.qCoeff g * t.factorTerm.kin.q.minus) (Pm := Pm)
    (ρ := fun _ => t.route.qCoeff g * t.factorTerm.kin.q.plus) (PT := 0)
    hs1 (fun h0 => .inr (by
      funext i
      rw [LF.cutFactor, ite_eq_right (not_lt.mpr h0)]; simp)) (by
    intro l v η _
    rw [uvBarPoint_hard hcut hh (fun L => by rw [he, tgtSub_apply, ite_eq_left rfl]; rfl),
      LF.struckLoopS, minusValue_unique (ι := Unit)]
    refine congrArg _ (congrArg _ (funext fun δ => integral_congr_ae (ae_of_all _ fun y => congrArg _ ?_)))
    change (LF.cutFactor Pm : ℂ) * preIntegrandD t
      ⟨Pi.single u 1, frameLoops o u (Function.update ℓ u (l, w)) v P y, 0, true⟩ η (4 - 2 * 0) = _
    rw [mul_zero, sub_zero, hN l v y η, struckDen_mul left q2 η ψ (p6 l v y) (p4 l v y)]
    dsimp only
    rw [← mul_div_assoc]
    refine congrArg₂ (· / ·) ?_ rfl
    ring)
  refine key.trans ?_
  rw [slashCoeff_apply]
  have h2 := sideSg_mul_self left
  simp only [norm_zero, PiLp.zero_apply, Complex.ofReal_zero, mul_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, zero_div]
  linear_combination (16 * Real.pi ^ 3 * q2 * ((2 * Real.pi : ℂ) ^ (4 * Γ.g.loops))⁻¹ * (LF.cutFactor Pm : ℂ) *
    (slashCoeff ψ 1 * Pm)) * (Complex.I_sq * LF.sideSg left * LF.sideSg left - h2)

end DISFact
