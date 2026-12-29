import DISFact.Assembly.WilsonOneVertexForm
import DISFact.Assembly.WilsonOneVertexPdf
import DISFact.DimReg.EndpointBetaGen
import DISFact.Assembly.UVCatEarsN1EtaPoint

/-!
# [P4.h12.a3.i] Integrals of the virtual quark–Wilson line PDF graph

Integrability of the kernel [P4.h12.a3.k.d1] over both minus components, the continued `l_T` integral with a shifted gluon
momentum, and the endpoint integral over `(0, X)` in either direction.
-/

namespace DISFact.WilsonOne

open Complex MeasureTheory Set Filter Topology _root_.DISFact.DR _root_.DISFact.OrderTwo _root_.DISFact.HardKernelReal
  _root_.DISFact.RegionReal

/-! ### Two minus components -/

/-- **[P4.h12.a3.i.h1]** Two real coordinates of a two-element family, as a measurable equivalence. -/
theorem exists_two_coords {ι : Type*} [Fintype ι] {w u : ι} (ne : w ≠ u) (all : ∀ i, i = w ∨ i = u) :
    ∃ E : (ι → ℝ) ≃ᵐ ℝ × ℝ, MeasurePreserving E volume volume ∧ ∀ x, E x = (x w, x u) := by
  let g : Fin 2 → ι := ![w, u]
  have hg : Function.Bijective g := by
    constructor
    · intro i j hij
      fin_cases i <;> fin_cases j <;> first | rfl | exact absurd hij ne | exact absurd hij.symm ne
    · intro i
      rcases all i with rfl | rfl
      exacts [⟨0, rfl⟩, ⟨1, rfl⟩]
  let e : Fin 2 ≃ ι := Equiv.ofBijective g hg
  refine ⟨(MeasurableEquiv.piCongrLeft (fun _ : ι => ℝ) e).symm.trans MeasurableEquiv.finTwoArrow,
    (volume_preserving_finTwoArrow ℝ).comp (volume_measurePreserving_piCongrLeft (fun _ : ι => ℝ) e).symm, fun x => rfl⟩

/-- **[P4.h12.a3.i.h2]** Integrability and integral of a function of the two coordinates. -/
theorem integral_two_coords {ι : Type*} [Fintype ι] {w u : ι} (ne : w ≠ u) (all : ∀ i, i = w ∨ i = u) {G : ℝ × ℝ → ℂ}
    (hG : Integrable G) :
    Integrable (fun x : ι → ℝ => G (x w, x u)) ∧ ∫ x : ι → ℝ, G (x w, x u) = ∫ m : ℝ, ∫ t : ℝ, G (m, t) := by
  obtain ⟨E, hE, he⟩ := exists_two_coords ne all
  have h1 : (fun x : ι → ℝ => G (x w, x u)) = fun x => G (E x) := funext fun x => by rw [he]
  rw [h1]
  exact ⟨hE.integrable_comp_of_integrable hG, (hE.integral_comp' G).trans (integral_prod _ hG)⟩

/-- **[P4.h12.a3.i.h3]** A product of integrable functions, sheared. -/
theorem integrable_shear {φ g : ℝ → ℝ} (hφ : Integrable φ) (hg : Integrable g) (c : ℝ) :
    Integrable fun z : ℝ × ℝ => φ z.1 * g (z.2 + c * z.1) := by
  have h1 : MeasurePreserving (fun z : ℝ × ℝ => (z.1, z.2 + c * z.1)) (volume.prod volume) (volume.prod volume) :=
    (MeasurePreserving.id (volume : Measure ℝ)).skew_product (g := fun x t => t + c * x) (by fun_prop)
      (.of_forall fun x => (measurePreserving_add_right volume (c * x)).map_eq)
  exact h1.integrable_comp_of_integrable (hφ.mul_prod hg)

/-- **[P4.h12.a3.i.h4]** The square of a Feynman denominator that is linear in the variable. -/
theorem integrable_inv_denom_sq (s : Bool) {α : ℝ} (hα : α ≠ 0) (E : ℝ) {η : ℝ} (hη : 0 < η) :
    Integrable fun t : ℝ => (‖Model.SM.feynmanDenom s ((α * t - E : ℝ) : ℂ) η‖ ^ 2)⁻¹ := by
  obtain ⟨c, hc, hb⟩ := linear_denom_bound (a := α) hα (-E) hη
  simp only [← sub_eq_add_neg] at hb
  refine Integrable.mono' (g := fun t => (c ^ 2)⁻¹ * (1 + t ^ 2)⁻¹) (integrable_inv_one_add_sq.const_mul _) ?_ (.of_forall fun t => ?_)
  · refine Measurable.aestronglyMeasurable ?_
    unfold Model.SM.feynmanDenom
    fun_prop
  · have h1 := hb t
    have hm : 0 < c * (1 + |t|) := by positivity
    rw [norm_inv, norm_pow, norm_norm, norm_feynmanDenom_side s, ← mul_inv]
    refine inv_anti₀ (by positivity) ?_
    calc c ^ 2 * (1 + t ^ 2) ≤ (c * (1 + |t|)) ^ 2 := by
          rw [mul_pow]; refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          nlinarith [abs_nonneg t, sq_abs t]
      _ ≤ _ := pow_le_pow_left₀ hm.le h1 2

variable {s : Bool} {X η η' : ℝ} {B : LF.Momentum → ℂ}

/-- **[P4.h12.a3.i.h5]** A weight decays in `k⁻`, so it is integrable in `k⁻`. -/
theorem LegAmp.integrable_minus (hB : LegAmp B) (kT : EuclideanSpace ℝ (Fin 2)) : Integrable fun m : ℝ => ‖B (m, kT)‖ := by
  obtain ⟨C, hC0, hC⟩ := hB.decay 2
  refine Integrable.mono' (g := fun m => C * (1 + m ^ 2)⁻¹) (integrable_inv_one_add_sq.const_mul C) ?_ (.of_forall fun m => ?_)
  · exact (hB.cont.comp (by fun_prop : Continuous fun m : ℝ => ((m, kT) : LF.Momentum))).norm.aestronglyMeasurable
  · rw [norm_norm, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)) (hC (m, kT))
    unfold legSize
    dsimp only
    nlinarith [abs_nonneg m, sq_abs m, sq_nonneg ‖kT‖, norm_nonneg kT, mul_nonneg (abs_nonneg m) (sq_nonneg ‖kT‖),
      mul_nonneg (abs_nonneg m) (norm_nonneg kT)]

/-- **[P4.h12.a3.i.a] The kernel is integrable over both minus components**, `t = X (e m + b l)`, for `y ≠ 0, 1`. -/
theorem integrable_virKer_two (hB : LegAmp B) (hX : 0 < X) (hη : 0 < η) {y : ℝ} (h0 : y ≠ 0) (h1 : y ≠ 1)
    (kT v : EuclideanSpace ℝ (Fin 2)) (ρ : ℝ) {b : ℝ} (hb : b * b = 1) (e : ℝ) :
    Integrable fun z : ℝ × ℝ => virKer s X η η' B y z.1 kT (X * (e * z.1 + b * z.2)) v ρ := by
  have hb0 : b ≠ 0 := fun h => by simp [h] at hb
  have h1' : 1 - y ≠ 0 := sub_ne_zero.2 (Ne.symm h1)
  set c : ℂ := Model.SM.eikonalProp (!s) (y * X) η' * (2 * X * (1 - y)) with hc
  let g1 : ℝ → ℝ := fun t => (‖Model.SM.feynmanDenom s ((2 * y * X * b * t - (‖v‖ ^ 2 + ρ ^ 2) : ℝ) : ℂ) η‖ ^ 2)⁻¹
  let g2 : ℝ → ℝ := fun t => (‖Model.SM.feynmanDenom s ((-(2 * (1 - y) * X * b) * t - (‖kT - v‖ ^ 2 + ρ ^ 2) : ℝ) : ℂ) η‖ ^ 2)⁻¹
  have i1 : Integrable g1 := integrable_inv_denom_sq s (by positivity) _ hη
  have i2 : Integrable g2 := integrable_inv_denom_sq s (by simp [h1', hX.ne', hb0]) _ hη
  have hφ := (hB.integrable_minus kT).const_mul ‖c‖
  refine Integrable.mono' ((integrable_shear hφ i1 (b * e)).add (integrable_shear hφ i2 (b * e - b))) ?_ (.of_forall fun z => ?_)
  · have hne : ∀ x : ℝ, Model.SM.feynmanDenom s ((x : ℝ) : ℂ) η ≠ 0 := fun x => by
      rw [← norm_pos_iff, norm_feynmanDenom_side s]
      refine norm_pos_iff.2 fun h => hη.ne' ?_
      simpa [Model.SM.feynmanDenom, Chain.i0Sign] using congrArg Complex.im h
    have hBc : Continuous fun z : ℝ × ℝ => B (z.1, kT) := hB.cont.comp (by fun_prop)
    refine Continuous.aestronglyMeasurable ?_
    unfold virKer
    refine (continuous_const.mul hBc).mul (Continuous.inv₀ ?_ fun z => mul_ne_zero (hne _) (hne _))
    unfold Model.SM.feynmanDenom
    fun_prop
  · have e1 : 2 * y * X * b * (z.2 + b * e * z.1) - (‖v‖ ^ 2 + ρ ^ 2) = 2 * y * (X * (e * z.1 + b * z.2)) - (‖v‖ ^ 2 + ρ ^ 2) := by
      linear_combination (2 * y * X * e * z.1) * hb
    have e2 : -(2 * (1 - y) * X * b) * (z.2 + (b * e - b) * z.1) - (‖kT - v‖ ^ 2 + ρ ^ 2) =
        2 * (1 - y) * (X * z.1 - X * (e * z.1 + b * z.2)) - (‖kT - v‖ ^ 2 + ρ ^ 2) := by
      linear_combination (2 * (1 - y) * X * (z.1 - e * z.1)) * hb
    change _ ≤ ‖c‖ * ‖B (z.1, kT)‖ * g1 (z.2 + b * e * z.1) + ‖c‖ * ‖B (z.1, kT)‖ * g2 (z.2 + (b * e - b) * z.1)
    simp only [g1, g2, e1, e2]
    unfold virKer
    rw [← hc, norm_mul, norm_mul c, norm_inv, norm_mul (Model.SM.feynmanDenom s _ η), ← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    generalize ‖Model.SM.feynmanDenom s ((2 * y * _ - _ : ℝ) : ℂ) η‖ = p
    generalize ‖Model.SM.feynmanDenom s _ η‖ = q
    rw [mul_inv, ← inv_pow, ← inv_pow]
    nlinarith [sq_nonneg (p⁻¹ - q⁻¹), sq_nonneg p⁻¹, sq_nonneg q⁻¹]

/-- **[P4.h12.a3.i.h6]** The gluon's minus component as `t/X`. -/
theorem integral_minus_shift (F : ℝ → ℂ) (hX : 0 < X) {b : ℝ} (hb : b * b = 1) (r : ℝ) :
    ∫ t : ℝ, F (X * (r + b * t)) = (X : ℂ)⁻¹ * ∫ t : ℝ, F t := by
  have hb1 : |b| = 1 := by rcases mul_self_eq_one_iff.1 hb with h | h <;> simp [h]
  have h1 : ∀ t : ℝ, X * (r + b * t) = X * b * (t + b * r) := fun t => by linear_combination (-(X * r)) * hb
  simp only [h1]
  rw [integral_add_right_eq_self (fun t => F (X * b * t)) (b * r), Measure.integral_comp_mul_left F (X * b), abs_inv, abs_mul, hb1,
    mul_one, abs_of_pos hX, real_smul, ofReal_inv]

/-- **[P4.h12.a3.i.b]** [P4.h12.a3.k.b] at the shifted gluon momentum `l_T = e k_T + b v`. -/
theorem splitDR_integral_virKer_shift (hB : LegAmp B) (hX : 0 < X) (hη : 0 < η) {ε : ℂ} (hε : ε ≠ 0) (hε1 : ‖ε‖ < 1) {y : ℝ}
    (hy : y ∈ Ioo (0 : ℝ) 1) (kT : EuclideanSpace ℝ (Fin 2)) {b : ℝ} (hb : b * b = 1) (e : ℝ) :
    splitDR 2 (fun v ρ => ∫ m : ℝ, ∫ t : ℝ, virKer s X η η' B y m kT t (e • kT + b • v) ρ) (2 - 2 * ε) =
      ∫ m : ℝ, virPhi s X η η' ε B y (m, kT) := by
  have hn : ∀ v : EuclideanSpace ℝ (Fin 2), ‖(e • kT + b • v) - y • kT‖ ^ 2 = ‖v + (b * (e - y)) • kT‖ ^ 2 := fun v => by
    have hv : (e • kT + b • v) - y • kT = b • (v + (b * (e - y)) • kT) := by
      rw [smul_add, smul_smul, ← mul_assoc, hb]; module
    have hb1 : ‖b‖ = 1 := by rcases mul_self_eq_one_iff.1 hb with h | h <;> simp [h]
    rw [hv, norm_smul, hb1, one_mul]
  simp only [integral_virKer hη hy.1.ne' hy.2.ne, if_pos hy]
  have hM := (hB.mixedMass (b := s) hX hη hy kT).const_mul (virWt s X η' y)
  have h := hM.splitDR_mixIntegrand_eps (r := 2) one_le_two ((b * (e - y)) • kT) hε hε1
  refine Eq.trans (congrFun (congrArg (splitDR 2) ?_) _) (h.trans ?_)
  · funext v ρ
    rw [hn]
    rfl
  · rw [← integral_const_mul]
    exact integral_congr_ae (.of_forall fun m => by unfold virPhi; rfl)

/-! ### The endpoint integral in either direction -/

/-- **[P4.h12.a3.i.h7]** [P4.h12.a3.e.h1] with a bound that is singular at both ends. -/
theorem endpointRegAny_eq_integral_of_bound_two {g : ℝ → ℂ} {L C m : ℝ} (hL : 0 < L) (hC : 0 ≤ C) (hc : ContinuousOn g (Ioo 0 L))
    (hm : -1 < m) (hm0 : m ≤ 0) (hb : ∀ x ∈ Ioo 0 L, ‖g x‖ ≤ C * (x ^ m + (L - x) ^ m)) :
    endpointRegAny g L = ∫ x in (0 : ℝ)..L, g x := by
  have key : ∀ x ∈ Ioc 0 (L / 2), (L - x) ^ m ≤ x ^ m := fun x hx =>
    Real.rpow_le_rpow_of_nonpos hx.1 (by linarith [hx.2]) hm0
  let D : EndpointData g L :=
    { L_pos := hL
      cont := hc
      lo := ⟨[], m, isBigO_of_bound_Ioc hL (g := fun x => g x - powerSum [] x) (C := 2 * C) fun x hx => by
        have h1 := hb x ⟨hx.1, by linarith [hx.2]⟩
        have h2 := mul_le_mul_of_nonneg_left (key x hx) hC
        simp only [powerSum, List.map_nil, List.sum_nil, sub_zero]
        linarith⟩
      lo_order := hm
      hi := ⟨[], m, isBigO_of_bound_Ioc hL (g := fun x => g (L - x) - powerSum [] x) (C := 2 * C) fun x hx => by
        have h1 := hb (L - x) ⟨by linarith [hx.2], by linarith [hx.1]⟩
        have h2 := mul_le_mul_of_nonneg_left (key x hx) hC
        simp only [powerSum, List.map_nil, List.sum_nil, sub_zero]
        rw [sub_sub_cancel] at h1
        linarith⟩
      hi_order := hm }
  have i1 : IntervalIntegrable (fun x : ℝ => x ^ m) volume 0 L := intervalIntegral.intervalIntegrable_rpow' hm
  have i2 : IntervalIntegrable (fun x : ℝ => (L - x) ^ m) volume 0 L := by
    have := (i1.comp_sub_left L).symm
    simpa using this
  have hint : IntervalIntegrable g volume 0 L := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hL.le]
    refine Integrable.mono' ((intervalIntegrable_iff_integrableOn_Ioo_of_le hL.le).1 ((i1.add i2).const_mul C))
      (hc.aestronglyMeasurable measurableSet_Ioo) ?_
    exact (ae_restrict_iff' measurableSet_Ioo).2 (.of_forall hb)
  rw [endpointRegAny_eq D, endpointReg_eq_integral D ⟨half_pos hL, half_lt_self hL⟩ hint]

/-- **[P4.h12.a3.i.c]** The endpoint integral over `x ∈ (0, X)` with `y = x/X` or `y = 1 − x/X` is `X` times that over `y`. -/
theorem endpoint_virPhi_scale (hX : 0 < X) (hη : 0 < η) (hB : LegAmp B) {κ : ℝ} (hκ : 0 < κ) {ε : ℂ} (hre : ε.re < 0) (hε1 : ‖ε‖ < 1)
    (kT : EuclideanSpace ℝ (Fin 2)) {Y : ℝ → ℝ} (hY : (∀ x, Y x = x / X) ∨ ∀ x, Y x = 1 - x / X) :
    endpointRegAny (fun x => ∫ m : ℝ, virPhi s X η (κ * η) ε B (Y x) (m, kT)) X =
      X * endpointRegAny (fun y => ∫ m : ℝ, virPhi s X η (κ * η) ε B y (m, kT)) 1 := by
  obtain ⟨hc, C, hC⟩ := virPhi_minus_facts (b := s) hX hη hB hκ hre hε1 kT
  have hσ : -ε.re - 1 ≤ 0 := by have := (abs_le.1 (abs_re_le_norm ε)).1; linarith
  have hσ1 : -1 < -ε.re - 1 := by linarith
  have hC0 : 0 ≤ C := by
    have h := (norm_nonneg _).trans (hC (1 / 2) ⟨by norm_num, by norm_num⟩)
    exact nonneg_of_mul_nonneg_left h (Real.rpow_pos_of_pos (by norm_num) _)
  have hYm : ∀ x ∈ Ioo 0 X, Y x ∈ Ioo (0 : ℝ) 1 := fun x hx => by
    have h1 : 0 < x / X := div_pos hx.1 hX
    have h2 : x / X < 1 := (div_lt_one hX).2 hx.2
    rcases hY with h | h <;> rw [h] <;> constructor <;> linarith
  have hYc : Continuous Y := by
    rcases hY with h | h <;> rw [show Y = _ from funext h] <;> fun_prop
  have hc' : ContinuousOn (fun x => ∫ m : ℝ, virPhi s X η (κ * η) ε B (Y x) (m, kT)) (Ioo 0 X) :=
    hc.comp hYc.continuousOn fun x hx => hYm x hx
  rw [endpointRegAny_eq_integral_of_bound one_pos hc hσ1 hσ hC,
    endpointRegAny_eq_integral_of_bound_two (C := C * X ^ (-(-ε.re - 1))) hX (by positivity)
      hc' hσ1 hσ fun x hx => ?_]
  · rcases hY with h | h
    · simp only [h]
      rw [intervalIntegral.integral_comp_div (fun y => ∫ m : ℝ, virPhi s X η (κ * η) ε B y (m, kT)) hX.ne', zero_div,
        div_self hX.ne', real_smul]
    · simp only [h]
      rw [intervalIntegral.integral_comp_sub_div (fun y => ∫ m : ℝ, virPhi s X η (κ * η) ε B y (m, kT)) hX.ne' 1, zero_div,
        div_self hX.ne', sub_self, sub_zero, real_smul]
  · refine (hC _ (hYm x hx)).trans ?_
    have hr : ∀ z : ℝ, 0 < z → (z / X) ^ (-ε.re - 1) = X ^ (-(-ε.re - 1)) * z ^ (-ε.re - 1) := fun z hz => by
      rw [Real.div_rpow hz.le hX.le, Real.rpow_neg hX.le]; ring
    have p1 : 0 ≤ x ^ (-ε.re - 1) := Real.rpow_nonneg hx.1.le _
    have p2 : 0 ≤ (X - x) ^ (-ε.re - 1) := Real.rpow_nonneg (by linarith [hx.2]) _
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hC0
    rcases hY with h | h
    · rw [h, hr x hx.1]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    · rw [h, show 1 - x / X = (X - x) / X by field_simp, hr _ (by linarith [hx.2])]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-- **[P4.h12.a3.i.h8]** A weight times a constant. -/
theorem LegAmp.const_mul (hB : LegAmp B) (c : ℂ) : LegAmp fun k => c * B k := by
  refine ⟨continuous_const.mul hB.cont, fun N => ?_⟩
  obtain ⟨C, h0, h⟩ := hB.decay N
  exact ⟨‖c‖ * C, by positivity, fun k => by rw [norm_mul, mul_assoc]; exact mul_le_mul_of_nonneg_left (h k) (norm_nonneg _)⟩

/-- **[P4.h12.a3.i.h9a]** An integral over a one-element family. -/
theorem integral_pi_unique {ι β : Type*} [inst : Fintype ι] [Unique ι] [MeasurableSpace β] (μ : Measure β) (G : β → ℂ) :
    ∫ b : ι → β, G (b default) ∂(Measure.pi fun _ : ι => μ) = ∫ v, G v ∂μ := by
  obtain rfl : inst = Unique.fintype := Subsingleton.elim _ _
  exact (measurePreserving_funUnique μ ι).integral_comp (MeasurableEquiv.funUnique ι β).measurableEmbedding G

set_option maxHeartbeats 1000000 in
/-- **[P4.h12.a3.i.h9]** The outer integral with one pinned loop. -/
theorem integral_pin_one {ι : Type*} [Fintype ι] [Unique ι] {pin : ι → Option ℝ} (h : pin default = some X)
    (G : LF.Momentum → ℂ) : ∫ b : ι → LF.Momentum, G (b default) ∂GE.pinMeasure pin = ∫ v : EuclideanSpace ℝ (Fin 2), G (X, v) := by
  have h1 : GE.pinMeasure pin = Measure.pi fun _ : ι => (Measure.dirac X).prod (volume : Measure (EuclideanSpace ℝ (Fin 2))) := by
    unfold GE.pinMeasure
    refine congrArg Measure.pi (funext fun i => ?_)
    rw [Unique.eq_default i, h]
  rw [h1]
  refine (integral_pi_unique ((Measure.dirac X).prod (volume : Measure (EuclideanSpace ℝ (Fin 2)))) G).trans ?_
  rw [Measure.dirac_prod, (measurableEmbedding_prodMk_left X).integral_map]

end DISFact.WilsonOne
