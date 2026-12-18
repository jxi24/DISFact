import DISFact.Assembly.WitnessDimReg
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Two-particle cut estimates for the spacelike witness [P5.V.d1]

In exact real-emission coordinates the target momentum is the sum of the two on-shell
cut momenta minus the photon momentum. The support of the witness bounds the plus and
minus components of that sum. These bounds control the cut Jacobians and the target-leg
pole before the graph numerator and the region subtractions are inserted.
-/

namespace DISFact

open Filter MeasureTheory Set Topology

/-- **[P5.V.d1]** The positive-energy cut Jacobian is measurable, including at zero plus. -/
private theorem measurable_cutFactor : Measurable LF.cutFactor := by
  unfold LF.cutFactor
  exact Measurable.ite (measurableSet_lt measurable_const measurable_id)
    (measurable_const.div measurable_id) measurable_const

/-- **[P5.V.d1]** With bounded plus and on-shell minus components, the transverse disk shrinks
linearly in area at zero plus. It compensates the inverse plus factor in the cut measure. -/
private theorem integrable_cutFactor_bounded_onShell (A B : ℝ) (hB : 0 ≤ B) :
    Integrable (fun p : LF.Momentum =>
      (Ioo (0 : ℝ) A).indicator (fun a =>
        (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (Real.sqrt (2 * a * B))).indicator
          (fun _ => LF.cutFactor a) p.2) p.1) := by
  let F : LF.Momentum → ℝ := fun p =>
    (Ioo (0 : ℝ) A).indicator (fun a =>
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (Real.sqrt (2 * a * B))).indicator
        (fun _ => LF.cutFactor a) p.2) p.1
  have hF : F = ({p : LF.Momentum | p.1 ∈ Ioo (0 : ℝ) A} ∩
      {p | dist p.2 0 ≤ Real.sqrt (2 * p.1 * B)}).indicator (fun p => LF.cutFactor p.1) := by
    funext p
    by_cases hp : 0 < p.1 ∧ p.1 < A <;>
      simp [F, hp, indicator, Metric.mem_closedBall]
  have hm : Measurable F := by
    rw [hF]
    exact (measurable_cutFactor.comp measurable_fst).indicator
      ((measurableSet_Ioo.preimage measurable_fst).inter
        (measurableSet_le (by fun_prop) (by fun_prop)))
  change Integrable F
  rw [Measure.volume_eq_prod, integrable_prod_iff hm.aestronglyMeasurable]
  constructor
  · refine ae_of_all _ fun a => ?_
    by_cases ha : a ∈ Ioo (0 : ℝ) A
    · simpa only [F, indicator_of_mem ha] using
        (integrable_indicator_iff (measurableSet_closedBall (x := (0 : EuclideanSpace ℝ (Fin 2)))
          (ε := Real.sqrt (2 * a * B)))).2
          (integrableOn_const (C := LF.cutFactor a) measure_closedBall_lt_top.ne)
    · simp [F, ha]
  · have hslice : (fun a => ∫ z, ‖F (a, z)‖) =
        (Ioo (0 : ℝ) A).indicator (fun _ => 2 * B * Real.pi ^ 2) := by
      funext a
      by_cases ha : a ∈ Ioo (0 : ℝ) A
      · have ha0 := ha.1
        have he (z : EuclideanSpace ℝ (Fin 2)) :
            ‖F (a, z)‖ = (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2))
              (Real.sqrt (2 * a * B))).indicator (fun _ => LF.cutFactor a) z := by
          simp only [F, indicator_of_mem ha, Real.norm_eq_abs]
          by_cases hz : z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2))
              (Real.sqrt (2 * a * B))
          · simp [hz, abs_of_nonneg (LF.cutFactor_nonneg a)]
          · simp [hz]
        simp only [he, integral_indicator_const _ measurableSet_closedBall,
          measureReal_def, EuclideanSpace.volume_closedBall_fin_two, ENNReal.toReal_mul,
          ENNReal.toReal_pow, ENNReal.toReal_ofReal (Real.sqrt_nonneg _),
          ENNReal.toReal_ofReal Real.pi_pos.le, Real.sq_sqrt (by positivity : 0 ≤ 2 * a * B),
          smul_eq_mul, indicator_of_mem ha, LF.cutFactor, ite_eq_left ha0]
        field_simp [ha.1.ne']
      · simp [F, ha]
    rw [hslice, integrable_indicator_iff measurableSet_Ioo]
    exact integrableOn_const measure_Ioo_lt_top.ne

/-- **[P5.V.d1]** A nonzero exact witness amplitude on a two-particle cut keeps the total
target plus component at most one and its minus component strictly negative. -/
theorem spacelikeWitness_real_cut_support {nf : ℕ} (f : Fin nf) (q : LC)
    (p r : LF.Momentum) {legs : List (FieldKind nf × Bool)} {ks : Fin legs.length → LC}
    {spins : (j : Fin legs.length) → (legs.get j).1.spinIdx}
    {colors : (j : Fin legs.length) → (legs.get j).1.colorIdx}
    (h : (spacelikeQuarkTarget nf f).amp legs ks spins colors ≠ 0)
    (j : Fin legs.length)
    (hj : ks j = GE.lcAdd (GE.lcAdd (LF.onShell p) (LF.onShell r)) (GE.lcNeg q)) :
    let k := GE.lcAdd (GE.lcAdd (LF.onShell p) (LF.onShell r)) (GE.lcNeg q)
    k.plus ≤ 1 ∧ k.minus < 0 := by
  have hp := (spacelikeQuarkTarget_collinearScaling nf f).leg_support legs ks spins colors h j
  have hm := (spacelikeQuarkTarget_leg_spacelike nf f legs ks spins colors h j).2.1
  exact ⟨hj ▸ (le_abs_self _).trans hp, hj ▸ hm⟩

/-- **[P5.V.d1]** On the two-particle cut the witness cutoff also bounds the shifted
quark pole after subtracting the momentum of one of the cut particles. -/
theorem norm_spacelikeWitness_real_cut_shiftedPole_le (q : LC) (hq : q.plus < 0)
    (p r : LF.Momentum) (hp : 0 < p.1) (hr : 0 < r.1) (η : ℝ) :
    let v := GE.lcAdd (LF.onShell r) (GE.lcNeg q)
    let k := GE.lcAdd (GE.lcAdd (LF.onShell p) (LF.onShell r)) (GE.lcNeg q)
    ‖(spacelikeCutoff k.minus : ℂ) / ((LC.dot v v : ℂ) - (η : ℂ) * Complex.I)‖ ≤
      (2 * (-q.plus))⁻¹ := by
  intro v k
  have hq' := neg_pos.mpr hq
  have hv : -q.plus ≤ v.plus := by
    change -q.plus ≤ r.1 + -q.plus
    linarith
  have hminus : v.minus ≤ k.minus := by
    change LF.onShellMinus r.1 r.2 + -q.minus ≤
      LF.onShellMinus p.1 p.2 + LF.onShellMinus r.1 r.2 + -q.minus
    have hpminus : 0 ≤ LF.onShellMinus p.1 p.2 := by
      unfold LF.onShellMinus
      positivity
    linarith
  have hcut_nonneg (u : ℝ) : 0 ≤ spacelikeCutoff u := by
    exact le_min zero_le_one (le_max_left _ _)
  have hcut_le : spacelikeCutoff k.minus ≤ spacelikeCutoff v.minus := by
    unfold spacelikeCutoff
    exact min_le_min_left 1 (max_le_max_left 0 (neg_le_neg hminus))
  calc
    _ ≤ ‖(spacelikeCutoff v.minus : ℂ) / ((LC.dot v v : ℂ) - (η : ℂ) * Complex.I)‖ := by
      simp only [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hcut_nonneg _)]
      exact div_le_div_of_nonneg_right hcut_le (norm_nonneg _)
    _ ≤ (2 * v.plus)⁻¹ := norm_spacelikeCutoff_div_le v (hq'.trans_le hv) η
    _ ≤ _ := inv_anti₀ (mul_pos zero_lt_two hq') (mul_le_mul_of_nonneg_left hv zero_le_two)

/-- **[P5.V.d1]** The invariant mass squared of the two cut particles is their plus product
times the squared difference of their transverse momenta divided by their plus components. -/
theorem spacelikeWitness_real_cut_pair_virtuality (p r : LF.Momentum)
    (hp : 0 < p.1) (hr : 0 < r.1) :
    let K := GE.lcAdd (LF.onShell p) (LF.onShell r)
    LC.dot K K = p.1 * r.1 * ‖p.1⁻¹ • p.2 - r.1⁻¹ • r.2‖ ^ 2 := by
  dsimp [GE.lcAdd, LF.onShell, LF.onShellMinus, LC.dot]
  rw [real_inner_self_eq_norm_sq, norm_add_sq_real, norm_sub_sq_real,
    real_inner_smul_left, real_inner_smul_right, norm_smul, norm_smul]
  simp only [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hp.le),
    abs_of_nonneg (inv_nonneg.mpr hr.le)]
  field_simp [hp.ne', hr.ne']
  ring

/-- **[P5.V.d1]** The exact two-particle target slice is measurable. -/
private theorem measurableSet_spacelikeWitness_real_cut (q : LC) (A : ℝ) :
    let k := fun z : LF.Momentum × LF.Momentum =>
      GE.lcAdd (GE.lcAdd (LF.onShell z.1) (LF.onShell z.2)) (GE.lcNeg q)
    MeasurableSet {z | 0 < z.1.1 ∧ 0 < z.2.1 ∧ (k z).plus ≤ A ∧ (k z).minus < 0} := by
  intro k
  have hplus_meas : Measurable fun z => (k z).plus := by
    dsimp [k, GE.lcAdd, GE.lcNeg, LF.onShell]
    fun_prop
  have hminus_meas : Measurable fun z => (k z).minus := by
    dsimp [k, GE.lcAdd, GE.lcNeg, LF.onShell, LF.onShellMinus]
    fun_prop
  exact
    (measurableSet_lt (measurable_const (a := (0 : ℝ)))
      (measurable_fst.comp measurable_fst)).inter
      ((measurableSet_lt (measurable_const (a := (0 : ℝ)))
        (measurable_fst.comp measurable_snd)).inter
        ((measurableSet_le hplus_meas (measurable_const (a := A))).inter
          (measurableSet_lt hminus_meas (measurable_const (a := (0 : ℝ))))))

/-- **[P5.V.d1]** In the two-particle on-shell coordinates, the product of cut Jacobians is
integrable on the exact target slice with bounded plus and negative minus. -/
theorem integrable_spacelikeWitness_real_cutJacobian (q : LC) (A : ℝ) :
    let k := fun z : LF.Momentum × LF.Momentum =>
      GE.lcAdd (GE.lcAdd (LF.onShell z.1) (LF.onShell z.2)) (GE.lcNeg q)
    let S := {z | 0 < z.1.1 ∧ 0 < z.2.1 ∧ (k z).plus ≤ A ∧ (k z).minus < 0}
    IntegrableOn (fun z => LF.cutFactor z.1.1 * LF.cutFactor z.2.1) S := by
  intro k S
  let a := A + q.plus
  let b := max q.minus 0
  let F : LF.Momentum → ℝ := fun p =>
    (Ioo (0 : ℝ) a).indicator (fun t =>
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (Real.sqrt (2 * t * b))).indicator
        (fun _ => LF.cutFactor t) p.2) p.1
  have hF : Integrable F := integrable_cutFactor_bounded_onShell a b (le_max_right _ _)
  have hS : MeasurableSet S := measurableSet_spacelikeWitness_real_cut q A
  have h_eq (z : LF.Momentum × LF.Momentum) (hz : z ∈ S) :
      LF.cutFactor z.1.1 * LF.cutFactor z.2.1 = F z.1 * F z.2 := by
    obtain ⟨hp, hr, hplus, hminus⟩ := hz
    change z.1.1 + z.2.1 + -q.plus ≤ A at hplus
    change LF.onShellMinus z.1.1 z.1.2 + LF.onShellMinus z.2.1 z.2.2 + -q.minus < 0 at hminus
    have hnonneg (p : LF.Momentum) (hp : 0 < p.1) : 0 ≤ LF.onShellMinus p.1 p.2 := by
      unfold LF.onShellMinus
      positivity
    have hpminus : LF.onShellMinus z.1.1 z.1.2 ≤ b := by
      have := hnonneg z.2 hr
      have := le_max_left q.minus 0
      linarith
    have hrminus : LF.onShellMinus z.2.1 z.2.2 ≤ b := by
      have := hnonneg z.1 hp
      have := le_max_left q.minus 0
      linarith
    have hslice (p : LF.Momentum) (hp : p.1 ∈ Ioo 0 a)
        (hm : LF.onShellMinus p.1 p.2 ≤ b) : F p = LF.cutFactor p.1 := by
      have hd : 0 < 2 * p.1 := mul_pos zero_lt_two hp.1
      have hs : ‖p.2‖ ^ 2 ≤ 2 * p.1 * b := by
        simpa [LF.onShellMinus, mul_comm b] using (div_le_iff₀ hd).mp hm
      have hball : p.2 ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2))
          (Real.sqrt (2 * p.1 * b)) := by
        rw [Metric.mem_closedBall, dist_zero_right,
          Real.le_sqrt (norm_nonneg _) ((sq_nonneg _).trans hs)]
        exact hs
      simp [F, hp, hball]
    rw [hslice z.1 ⟨hp, by dsimp [a]; linarith⟩ hpminus,
      hslice z.2 ⟨hr, by dsimp [a]; linarith⟩ hrminus]
  have hi : Integrable (fun z : LF.Momentum × LF.Momentum => F z.1 * F z.2) := by
    rw [Measure.volume_eq_prod]
    exact hF.mul_prod hF
  exact (hi.integrableOn.congr_fun (fun z hz => (h_eq z hz).symm) hS)

set_option maxHeartbeats 450000 in
/-- **[P5.V.d1]** In the exact two-particle coordinates, the target pole has an integrable,
regulator-independent bound when the remaining numerator is bounded on the cut. Its regulator
limit is obtained by setting `η = 0` under the integral. -/
theorem tendsto_spacelikeWitness_real_cut_targetPole (q : LC) (hq : q.plus < 0) (A C : ℝ)
    (U : ℝ → LF.Momentum × LF.Momentum → ℂ) (hU : ∀ η, Measurable (U η)) :
    let k := fun z : LF.Momentum × LF.Momentum =>
      GE.lcAdd (GE.lcAdd (LF.onShell z.1) (LF.onShell z.2)) (GE.lcNeg q)
    let S := {z | 0 < z.1.1 ∧ 0 < z.2.1 ∧ (k z).plus ≤ A ∧ (k z).minus < 0}
    let F := fun (η : ℝ) z =>
      (↑(LF.cutFactor z.1.1 * LF.cutFactor z.2.1) : ℂ) * U η z *
        ((spacelikeCutoff (k z).minus : ℂ) / ((LC.dot (k z) (k z) : ℂ) - (η : ℂ) * Complex.I))
    (∀ η, ∀ z ∈ S, ‖U η z‖ ≤ C) →
    (∀ z ∈ S, Tendsto (fun η => U η z) (𝓝[>] 0) (𝓝 (U 0 z))) →
      (∀ η, IntegrableOn (F η) S) ∧
      Tendsto (fun η => ∫ z in S, F η z) (𝓝[>] 0) (𝓝 (∫ z in S, F 0 z)) := by
  intro k S F hB hlim
  let J := fun z : LF.Momentum × LF.Momentum => LF.cutFactor z.1.1 * LF.cutFactor z.2.1
  have hJ (z) : 0 ≤ J z := mul_nonneg (LF.cutFactor_nonneg _) (LF.cutFactor_nonneg _)
  have hS : MeasurableSet S := measurableSet_spacelikeWitness_real_cut q A
  have hJmeas : Measurable J := by
    exact (measurable_cutFactor.comp (measurable_fst.comp measurable_fst)).mul
      (measurable_cutFactor.comp (measurable_fst.comp measurable_snd))
  have hcutoff : Measurable fun z => spacelikeCutoff (k z).minus := by
    dsimp [k, GE.lcAdd, GE.lcNeg, LF.onShell, LF.onShellMinus, spacelikeCutoff]
    fun_prop
  have hdot : Measurable fun z => LC.dot (k z) (k z) := by
    dsimp [k, GE.lcAdd, GE.lcNeg, LF.onShell, LF.onShellMinus, LC.dot]
    fun_prop
  have hpos (z) (hz : z ∈ S) : -q.plus < (k z).plus := by
    have hp := hz.1
    have hr := hz.2.1
    change -q.plus < z.1.1 + z.2.1 + -q.plus
    linarith
  have hq' : 0 < -q.plus := neg_pos.mpr hq
  let B := fun z => (C * (2 * (-q.plus))⁻¹) * J z
  have hInt : IntegrableOn B S := (integrable_spacelikeWitness_real_cutJacobian q A).const_mul _
  have hF (η : ℝ) : Measurable (F η) := by
    change Measurable (fun z => (↑(J z) : ℂ) * U η z *
      ((spacelikeCutoff (k z).minus : ℂ) / ((LC.dot (k z) (k z) : ℂ) - (η : ℂ) * Complex.I)))
    have hnum := (Complex.continuous_ofReal.measurable.comp hJmeas).mul (hU η)
    have hden := (Complex.continuous_ofReal.measurable.comp hdot).sub
      (measurable_const (a := (η : ℂ) * Complex.I))
    exact hnum.mul ((Complex.continuous_ofReal.measurable.comp hcutoff).div hden)
  have hbound (η : ℝ) : ∀ᵐ z ∂(volume.restrict S), ‖F η z‖ ≤ B z := by
    refine (ae_restrict_iff' hS).mpr (ae_of_all _ fun z hz => ?_)
    have hr := norm_spacelikeCutoff_div_le (k z) (hq'.trans (hpos z hz)) η
    have hR := hr.trans (inv_anti₀ (mul_pos zero_lt_two hq')
      (mul_le_mul_of_nonneg_left (hpos z hz).le zero_le_two))
    have hU0 := (norm_nonneg _).trans (hB η z hz)
    change ‖(↑(J z) : ℂ) * U η z * ((spacelikeCutoff (k z).minus : ℂ) /
      ((LC.dot (k z) (k z) : ℂ) - (η : ℂ) * Complex.I))‖ ≤ B z
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hJ z)]
    calc
      _ ≤ J z * C * (2 * (-q.plus))⁻¹ :=
        mul_le_mul (mul_le_mul_of_nonneg_left (hB η z hz) (hJ z)) hR (norm_nonneg _)
          (mul_nonneg (hJ z) hU0)
      _ = B z := by dsimp [B]; ring
  refine ⟨fun η => hInt.mono' (hF η).aestronglyMeasurable (hbound η), ?_⟩
  apply tendsto_integral_filter_of_dominated_convergence B
    (Eventually.of_forall fun η => (hF η).aestronglyMeasurable) (Eventually.of_forall hbound) hInt
  refine (ae_restrict_iff' hS).mpr (ae_of_all _ fun z hz => ?_)
  have hk := hq'.trans (hpos z hz)
  have hs : LC.dot (k z) (k z) < 0 := by
    rw [LF.dot_self_eq _ hk.ne']
    apply mul_neg_of_pos_of_neg (mul_pos zero_lt_two hk)
    exact sub_neg.mpr (hz.2.2.2.trans_le (by unfold LF.onShellMinus; positivity))
  let D := fun η : ℝ => (LC.dot (k z) (k z) : ℂ) - (η : ℂ) * Complex.I
  have hD : Continuous D :=
    continuous_const.sub (Complex.continuous_ofReal.mul continuous_const)
  have hD0 : D 0 ≠ 0 := by
    simpa [D] using Complex.ofReal_ne_zero.mpr hs.ne
  have hnum : ContinuousAt (fun _ : ℝ => (spacelikeCutoff (k z).minus : ℂ)) (0 : ℝ) :=
    continuousAt_const
  have hden : ContinuousAt D 0 := hD.continuousAt
  have hratio := hnum.div hden hD0
  have hη : Tendsto (fun η => (spacelikeCutoff (k z).minus : ℂ) / D η)
      (𝓝[>] 0) (𝓝 ((spacelikeCutoff (k z).minus : ℂ) / D 0)) :=
    hratio.tendsto.mono_left nhdsWithin_le_nhds
  have hprod := ((hlim z hz).const_mul (↑(J z) : ℂ)).mul hη
  exact hprod

end DISFact
