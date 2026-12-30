import DISFact.Assembly.NonVacuityVertexRealLim

/-!
# [P5.V.1.X9] Rotation invariance of the phase space of the real vertex cut

The variables `(y, θ)` of the real cut are coordinates on the unit sphere: `a = 1 - 2y`, `b = 2 √(y(1-y)) cos θ` are two
components of the direction of the gluon in the rest frame of the cut pair. The weight depends only on `a² + b²`.
-/

namespace DISFact.NonVac

open Complex Filter Set Topology MeasureTheory

/-- **[P5.V.1.X9.d15]** The weight on the unit disc. -/
noncomputable def discW (ε : ℂ) (a b : ℝ) : ℂ := if a ^ 2 + b ^ 2 < 1 then ((1 - a ^ 2 - b ^ 2 : ℝ) : ℂ) ^ (-ε - 1 / 2) else 0

/-- **[P5.V.1.X9.h8]** The integral over `θ` at fixed radius `r`. -/
theorem integral_theta_disc (ε : ℂ) {r : ℝ} (hr : 0 < r) (g : ℝ → ℂ) :
    ∫ θ in Ioo (0 : ℝ) Real.pi, ((r ^ 2 : ℝ) : ℂ) ^ (-ε) * ((Real.sin θ : ℝ) : ℂ) ^ (-2 * ε) * g (r * Real.cos θ) =
      ∫ b in Ioo (-r) r, ((r ^ 2 - b ^ 2 : ℝ) : ℂ) ^ (-ε - 1 / 2) * g b := by
  have hinj : InjOn (fun θ : ℝ => r * Real.cos θ) (Ioo 0 Real.pi) := fun a ha b hb h =>
    Real.injOn_cos (Ioo_subset_Icc_self ha) (Ioo_subset_Icc_self hb) (mul_left_cancel₀ hr.ne' h)
  have himg : (fun θ : ℝ => r * Real.cos θ) '' Ioo 0 Real.pi = Ioo (-r) r := by
    ext b
    constructor
    · rintro ⟨θ, hθ, rfl⟩
      have h1 : Real.cos θ < 1 := by
        have := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl hθ.2.le hθ.1; rwa [Real.cos_zero] at this
      have h2 : -1 < Real.cos θ := by
        have := Real.cos_lt_cos_of_nonneg_of_le_pi hθ.1.le le_rfl hθ.2; rwa [Real.cos_pi] at this
      constructor <;> simp only <;> nlinarith
    · intro hb
      have h1 : -1 < b / r := by rw [lt_div_iff₀ hr]; linarith [hb.1]
      have h2 : b / r < 1 := by rw [div_lt_iff₀ hr]; linarith [hb.2]
      refine ⟨Real.arccos (b / r), ⟨Real.arccos_pos.2 h2, ?_⟩, ?_⟩
      · refine lt_of_le_of_ne (Real.arccos_le_pi _) fun h => ?_
        rw [Real.arccos_eq_pi] at h; linarith
      · simp only
        rw [Real.cos_arccos h1.le h2.le]; field_simp
  have h := integral_image_eq_integral_abs_deriv_smul (f := fun θ : ℝ => r * Real.cos θ) (f' := fun θ => r * -Real.sin θ) measurableSet_Ioo
    (fun θ _ => ((Real.hasDerivAt_cos θ).const_mul r).hasDerivWithinAt) hinj
    (fun b : ℝ => ((r ^ 2 - b ^ 2 : ℝ) : ℂ) ^ (-ε - 1 / 2) * g b)
  rw [himg] at h
  rw [h]
  refine setIntegral_congr_fun measurableSet_Ioo fun θ hθ => ?_
  have hs : 0 < Real.sin θ := Real.sin_pos_of_mem_Ioo hθ
  have hsC : ((Real.sin θ : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 hs.ne'
  have hrC : (r : ℂ) ≠ 0 := ofReal_ne_zero.2 hr.ne'
  beta_reduce
  have e1 : r ^ 2 - (r * Real.cos θ) ^ 2 = r ^ 2 * Real.sin θ ^ 2 := by rw [Real.sin_sq]; ring
  have p2 : ∀ {t : ℝ}, 0 < t → ∀ w : ℂ, ((t ^ 2 : ℝ) : ℂ) ^ w = (t : ℂ) ^ (2 * w) := fun {t} ht w => by
    rw [ofReal_pow, ← cpow_nat_mul' (by rw [arg_ofReal_of_nonneg ht.le]; simp [Real.pi_pos]) (by
      rw [arg_ofReal_of_nonneg ht.le]; simp [Real.pi_pos.le])]
    norm_num
  rw [e1, ofReal_mul, mul_cpow_ofReal_nonneg (sq_nonneg _) (sq_nonneg _), p2 hr, p2 hr, p2 hs, abs_mul, abs_neg, abs_of_pos hr, abs_of_pos hs,
    real_smul, show (2 * (-ε - 1 / 2) : ℂ) = 2 * -ε - 1 by ring, cpow_sub _ _ hrC, cpow_sub _ _ hsC, cpow_one, cpow_one,
    show (-2 * ε : ℂ) = 2 * -ε by ring]
  generalize Real.sin θ = S at hsC ⊢
  push_cast
  field_simp

/-- **[P5.V.1.X9.21] The integral over `(y, θ)` as an integral over the unit disc.** -/
theorem integral_disc (ε : ℂ) (g : ℝ → ℝ → ℂ) :
    ∫ y in Ioo (0 : ℝ) 1, ∫ θ in Ioo (0 : ℝ) Real.pi, ((4 * (y * (1 - y)) : ℝ) : ℂ) ^ (-ε) * ((Real.sin θ : ℝ) : ℂ) ^ (-2 * ε) *
        g (1 - 2 * y) (2 * Real.sqrt (y * (1 - y)) * Real.cos θ) = 1 / 2 * ∫ a : ℝ, ∫ b : ℝ, discW ε a b * g a b := by
  have h1 : ∀ y ∈ Ioo (0 : ℝ) 1, ∫ θ in Ioo (0 : ℝ) Real.pi, ((4 * (y * (1 - y)) : ℝ) : ℂ) ^ (-ε) * ((Real.sin θ : ℝ) : ℂ) ^ (-2 * ε) *
      g (1 - 2 * y) (2 * Real.sqrt (y * (1 - y)) * Real.cos θ) = ∫ b : ℝ, discW ε (1 - 2 * y) b * g (1 - 2 * y) b := fun y hy => by
    have hp : 0 < y * (1 - y) := mul_pos hy.1 (sub_pos.2 hy.2)
    have hr : 0 < 2 * Real.sqrt (y * (1 - y)) := by positivity
    have hr2 : (2 * Real.sqrt (y * (1 - y))) ^ 2 = 4 * (y * (1 - y)) := by rw [mul_pow, Real.sq_sqrt hp.le]; norm_num
    have h := integral_theta_disc ε hr (g (1 - 2 * y))
    rw [hr2] at h
    rw [h, ← integral_indicator measurableSet_Ioo]
    refine integral_congr_ae (Eventually.of_forall fun b => ?_)
    unfold discW
    have hiff : b ∈ Ioo (-(2 * Real.sqrt (y * (1 - y)))) (2 * Real.sqrt (y * (1 - y))) ↔ (1 - 2 * y) ^ 2 + b ^ 2 < 1 := by
      rw [mem_Ioo, ← abs_lt, ← sq_lt_sq₀ (abs_nonneg b) hr.le, sq_abs, hr2]
      constructor <;> intro h <;> nlinarith
    beta_reduce
    by_cases hb : b ∈ Ioo (-(2 * Real.sqrt (y * (1 - y)))) (2 * Real.sqrt (y * (1 - y)))
    · rw [indicator_of_mem hb, ite_eq_left (hiff.1 hb)]
      congr 3; ring
    · rw [indicator_of_notMem hb, ite_eq_right (fun h => hb (hiff.2 h)), zero_mul]
  rw [setIntegral_congr_fun measurableSet_Ioo h1]
  let F : ℝ → ℂ := fun a => ∫ b : ℝ, discW ε a b * g a b
  have h2 : (∫ a : ℝ, F a) = ∫ a in Ioo (-1 : ℝ) 1, F a := by
    rw [← integral_indicator measurableSet_Ioo]
    refine integral_congr_ae (Eventually.of_forall fun a => ?_)
    by_cases ha : a ∈ Ioo (-1 : ℝ) 1
    · rw [indicator_of_mem ha]
    · rw [indicator_of_notMem ha]
      refine (integral_congr_ae (Eventually.of_forall fun b => ?_)).trans (integral_zero _ _)
      have h : ¬ a ^ 2 + b ^ 2 < 1 := fun h => ha (abs_lt.1 ((sq_lt_one_iff_abs_lt_one a).1 (by nlinarith [sq_nonneg b])))
      simp only [discW, ite_eq_right h, zero_mul]
  have h3 : ∫ y in Ioo (0 : ℝ) 1, F (1 - 2 * y) = 1 / 2 * ∫ a in Ioo (-1 : ℝ) 1, F a := by
    rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
      ← intervalIntegral.integral_of_le (by norm_num), intervalIntegral.integral_comp_sub_mul F (by norm_num : (2 : ℝ) ≠ 0) 1]
    norm_num
  rw [h2]
  exact h3

/-- **[P5.V.1.X9.h9]** The weight does not change under a rotation. -/
theorem discW_rot (ε : ℂ) {c s : ℝ} (h : c ^ 2 + s ^ 2 = 1) (a b : ℝ) : discW ε (c * a - s * b) (s * a + c * b) = discW ε a b := by
  have e : (c * a - s * b) ^ 2 + (s * a + c * b) ^ 2 = a ^ 2 + b ^ 2 := by linear_combination (a ^ 2 + b ^ 2) * h
  have e' : 1 - (c * a - s * b) ^ 2 - (s * a + c * b) ^ 2 = 1 - a ^ 2 - b ^ 2 := by linear_combination -e
  unfold discW
  rw [e, e']

/-- **[P5.V.1.X9.h10]** Rotation invariance of the Lebesgue measure on the plane. -/
theorem integral_rot {c s : ℝ} (h : c ^ 2 + s ^ 2 = 1) (F : ℝ × ℝ → ℂ) :
    ∫ p : ℝ × ℝ, F (c * p.1 - s * p.2, s * p.1 + c * p.2) = ∫ p, F p := by
  have hz : ‖(⟨c, s⟩ : ℂ)‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, Complex.sq_norm, normSq_mk, one_pow]; linarith
  let z : Circle := ⟨⟨c, s⟩, mem_sphere_zero_iff_norm.2 hz⟩
  have h1 := Complex.volume_preserving_equiv_real_prod
  have h2 := (rotation z).measurePreserving
  rw [← h1.integral_comp Complex.measurableEquivRealProd.measurableEmbedding F,
    ← h1.integral_comp Complex.measurableEquivRealProd.measurableEmbedding]
  refine Eq.trans ?_ (h2.integral_comp (rotation z).toHomeomorph.measurableEmbedding
    fun w => F (Complex.measurableEquivRealProd w))
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  simp only [Complex.measurableEquivRealProd_apply, rotation_apply]
  congr 1
  refine Prod.ext ?_ ?_
  · simp [z, mul_re]
  · simp [z, mul_im]; ring

/-- **[P5.V.1.X9.22] Rotation invariance of the phase space.** The average over the unit disc of `g` is that of `g` after a rotation, as
an integral over the plane. -/
theorem disc_rot (ε : ℂ) {c s : ℝ} (h : c ^ 2 + s ^ 2 = 1) (g : ℝ → ℝ → ℂ) :
    ∫ p : ℝ × ℝ, discW ε p.1 p.2 * g (c * p.1 - s * p.2) (s * p.1 + c * p.2) = ∫ p : ℝ × ℝ, discW ε p.1 p.2 * g p.1 p.2 := by
  rw [← integral_rot h fun p => discW ε p.1 p.2 * g p.1 p.2]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  beta_reduce
  rw [discW_rot ε h]

/-- **[P5.V.1.X9.23]** The part odd in the second component drops out. -/
theorem disc_odd (ε : ℂ) (g : ℝ → ℂ) : ∫ p : ℝ × ℝ, discW ε p.1 p.2 * (g p.1 * p.2) = 0 := by
  have hm : MeasurePreserving (fun p : ℝ × ℝ => (p.1, -p.2)) volume volume :=
    (MeasurePreserving.id volume).prod (Measure.measurePreserving_neg volume)
  have h := hm.integral_comp ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.neg ℝ)).measurableEmbedding
    (fun p : ℝ × ℝ => discW ε p.1 p.2 * (g p.1 * p.2))
  have h2 : ∀ p : ℝ × ℝ, discW ε p.1 (-p.2) * (g p.1 * ((-p.2 : ℝ) : ℂ)) = -(discW ε p.1 p.2 * (g p.1 * p.2)) := fun p => by
    unfold discW; rw [neg_sq]; push_cast; ring
  simp only [h2, integral_neg] at h
  have h3 : (2 : ℂ) * ∫ p : ℝ × ℝ, discW ε p.1 p.2 * (g p.1 * p.2) = 0 := by linear_combination -h
  exact (mul_eq_zero.1 h3).resolve_left two_ne_zero

/-! ### Integrability and the reduction to one angle -/

/-- **[P5.V.1.X9.h11]** The weight is integrable over the plane for `Re ε < 1/2`. -/
theorem integrable_discW {ε : ℂ} (hε : ε.re < 1 / 2) : Integrable fun p : ℝ × ℝ => discW ε p.1 p.2 := by
  let φ : ℝ → ℂ := fun r => if r ^ 2 < 1 then ((1 - r ^ 2 : ℝ) : ℂ) ^ (-ε - 1 / 2) else 0
  have hmφ : Measurable φ := Measurable.ite (measurableSet_lt (by fun_prop) measurable_const)
    ((measurable_ofReal.comp (by fun_prop)).pow_const _) measurable_const
  have hσ : -1 < (-ε - 1 / 2).re := by simp; linarith
  have h1 : IntegrableOn (fun r : ℝ => (1 - r) ^ (-ε - 1 / 2).re) (Ioo 0 1) := by
    have h := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1) hσ).comp_sub_left 1
    simp only [sub_zero, sub_self] at h
    exact (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).1 h.symm
  have h2 : IntegrableOn (fun r : ℝ => r ^ (Module.finrank ℝ ℂ - 1) • φ r) (Ioi 0) := by
    have hs : IntegrableOn (fun r : ℝ => r ^ (Module.finrank ℝ ℂ - 1) • φ r) (Ioo 0 1) := by
      obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
        (f := fun r : ℝ => (1 + r) ^ (-ε - 1 / 2).re) (fun r hr => (ContinuousAt.rpow_const (by fun_prop)
          (Or.inl (by linarith [hr.1]))).continuousWithinAt)
      refine Integrable.mono' (h1.const_mul B) (Measurable.aestronglyMeasurable (by
        exact (by fun_prop : Measurable fun r : ℝ => r ^ (Module.finrank ℝ ℂ - 1)).smul hmφ)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
      have hr2 : r ^ 2 < 1 := by nlinarith [hr.1, hr.2]
      have hb := hB r (Ioo_subset_Icc_self hr)
      have hp : 0 < 1 - r := sub_pos.2 hr.2
      have hp' : 0 < 1 + r := by linarith [hr.1]
      simp only [φ]
      rw [ite_eq_left hr2, norm_smul, norm_cpow_eq_rpow_re_of_pos (by linarith), Complex.finrank_real_complex,
        show 1 - r ^ 2 = (1 + r) * (1 - r) by ring, Real.mul_rpow hp'.le hp.le]
      rw [Real.norm_of_nonneg (Real.rpow_nonneg hp'.le _)] at hb
      have h0 := Real.rpow_nonneg hp.le (-ε - 1 / 2).re
      have h3 : ‖r ^ (2 - 1)‖ ≤ 1 := by rw [Real.norm_of_nonneg (by have := hr.1; positivity)]; norm_num; exact hr.2.le
      calc _ ≤ 1 * (B * (1 - r) ^ (-ε - 1 / 2).re) :=
            mul_le_mul h3 (mul_le_mul_of_nonneg_right hb h0) (by positivity) zero_le_one
        _ = _ := one_mul _
    refine (hs.integrable_indicator measurableSet_Ioo).integrableOn.congr_fun (fun r hr => ?_) measurableSet_Ioi
    have hr0 : 0 < r := hr
    by_cases h : r < 1
    · rw [indicator_of_mem (show r ∈ Ioo (0 : ℝ) 1 from ⟨hr0, h⟩)]
    · rw [indicator_of_notMem fun h' : r ∈ Ioo (0 : ℝ) 1 => h h'.2]
      have : ¬ r ^ 2 < 1 := fun h3 => h (by nlinarith)
      simp only [φ, ite_eq_right this, smul_zero]
  have h3 : Integrable fun z : ℂ => φ ‖z‖ := (integrable_fun_norm_addHaar (volume : Measure ℂ)).2 h2
  refine (Complex.volume_preserving_equiv_real_prod.integrable_comp_emb Complex.measurableEquivRealProd.measurableEmbedding).1
    (h3.congr (Eventually.of_forall fun z => ?_))
  have hz : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by rw [Complex.sq_norm, normSq_apply]; ring
  change φ ‖z‖ = discW ε z.re z.im
  simp only [φ, discW, hz, sub_add_eq_sub_sub]

/-- **[P5.V.1.X9.h12]** The weight times a function that is bounded on the disc. -/
theorem integrable_discW_mul {ε : ℂ} (hε : ε.re < 1 / 2) {g : ℝ × ℝ → ℂ} (hg : Measurable g) {C : ℝ}
    (hC : ∀ p : ℝ × ℝ, p.1 ^ 2 + p.2 ^ 2 < 1 → ‖g p‖ ≤ C) : Integrable fun p : ℝ × ℝ => discW ε p.1 p.2 * g p := by
  have hi := integrable_discW hε
  refine (hi.norm.const_mul C).mono' (hi.aestronglyMeasurable.mul hg.aestronglyMeasurable) (Eventually.of_forall fun p => ?_)
  rw [norm_mul, mul_comm C]
  by_cases h : p.1 ^ 2 + p.2 ^ 2 < 1
  · exact mul_le_mul_of_nonneg_left (hC p h) (norm_nonneg _)
  · simp [discW, ite_eq_right h]

/-- **[P5.V.1.X9.24] One angle is enough.** `S = c a - s b` and `W = s a + c b` are orthogonal directions on the disc. A function of `S`,
linear in `W`, has the integral with the term in `W` left out, and there `S` can be replaced by `1 - 2y`. -/
theorem integral_one_angle {ε : ℂ} (hε : ε.re < 1 / 2) {c s : ℝ} (h : c ^ 2 + s ^ 2 = 1) {g₀ g₁ : ℝ → ℂ} (m0 : Measurable g₀)
    (m1 : Measurable g₁) {C : ℝ} (h0 : ∀ a ∈ Icc (-1 : ℝ) 1, ‖g₀ a‖ ≤ C) (h1 : ∀ a ∈ Icc (-1 : ℝ) 1, ‖g₁ a‖ ≤ C) :
    ∫ y in Ioo (0 : ℝ) 1, ∫ θ in Ioo (0 : ℝ) Real.pi, ((4 * (y * (1 - y)) : ℝ) : ℂ) ^ (-ε) * ((Real.sin θ : ℝ) : ℂ) ^ (-2 * ε) *
        (g₀ (c * (1 - 2 * y) - s * (2 * Real.sqrt (y * (1 - y)) * Real.cos θ)) +
          g₁ (c * (1 - 2 * y) - s * (2 * Real.sqrt (y * (1 - y)) * Real.cos θ)) *
            ((s * (1 - 2 * y) + c * (2 * Real.sqrt (y * (1 - y)) * Real.cos θ) : ℝ) : ℂ)) =
      sinInt ε * ∫ y in Ioo (0 : ℝ) 1, ((4 * (y * (1 - y)) : ℝ) : ℂ) ^ (-ε) * g₀ (1 - 2 * y) := by
  have hC : 0 ≤ C := (norm_nonneg _).trans (h0 0 (by constructor <;> norm_num))
  have hab : ∀ {a b : ℝ}, a ^ 2 + b ^ 2 < 1 → a ∈ Icc (-1 : ℝ) 1 := fun {a b} h =>
    abs_le.1 ((sq_le_one_iff_abs_le_one a).1 (by nlinarith [sq_nonneg b]))
  have i0 : Integrable fun p : ℝ × ℝ => discW ε p.1 p.2 * g₀ p.1 :=
    integrable_discW_mul hε (m0.comp measurable_fst) fun p hp => h0 _ (hab hp)
  have i1 : Integrable fun p : ℝ × ℝ => discW ε p.1 p.2 * (g₁ p.1 * (p.2 : ℂ)) :=
    integrable_discW_mul hε ((m1.comp measurable_fst).mul (measurable_ofReal.comp measurable_snd)) (C := C * 1) fun p hp => by
      rw [norm_mul, norm_real]
      exact mul_le_mul (h1 _ (hab hp)) (abs_le.2 (hab (a := p.2) (b := p.1) (by linarith))) (norm_nonneg _) hC
  let G : ℝ → ℝ → ℂ := fun a b => g₀ a + g₁ a * (b : ℂ)
  have iG : Integrable fun p : ℝ × ℝ => discW ε p.1 p.2 * G p.1 p.2 := (i0.add i1).congr (Eventually.of_forall fun p => by
    simp only [G, Pi.add_apply]; ring)
  have e1 : ∫ p : ℝ × ℝ, discW ε p.1 p.2 * G p.1 p.2 = ∫ p : ℝ × ℝ, discW ε p.1 p.2 * g₀ p.1 := by
    rw [← add_zero (∫ p : ℝ × ℝ, discW ε p.1 p.2 * g₀ p.1), ← disc_odd ε g₁, ← integral_add i0 i1]
    exact integral_congr_ae (Eventually.of_forall fun p => by simp only [G]; ring)
  -- the rotated function
  have hrm : Measurable fun p : ℝ × ℝ => G (c * p.1 - s * p.2) (s * p.1 + c * p.2) :=
    (m0.comp (by fun_prop)).add ((m1.comp (by fun_prop)).mul (measurable_ofReal.comp (by fun_prop)))
  have iR : Integrable fun p : ℝ × ℝ => discW ε p.1 p.2 * G (c * p.1 - s * p.2) (s * p.1 + c * p.2) := by
    refine integrable_discW_mul hε hrm (C := C + C * 1) fun p hp => ?_
    have h2 : (c * p.1 - s * p.2) ^ 2 + (s * p.1 + c * p.2) ^ 2 < 1 := by
      have : (c * p.1 - s * p.2) ^ 2 + (s * p.1 + c * p.2) ^ 2 = p.1 ^ 2 + p.2 ^ 2 := by linear_combination (p.1 ^ 2 + p.2 ^ 2) * h
      rwa [this]
    refine (norm_add_le _ _).trans (add_le_add (h0 _ (hab h2)) ?_)
    rw [norm_mul, norm_real]
    exact mul_le_mul (h1 _ (hab h2)) (abs_le.2 (hab (b := c * p.1 - s * p.2) (by linarith))) (norm_nonneg _) hC
  have l1 := integral_disc ε fun a b => G (c * a - s * b) (s * a + c * b)
  have l2 := integral_disc ε fun a _ => g₀ a
  rw [Measure.volume_eq_prod] at iR i0
  have f1 := integral_prod _ iR
  have f2 := integral_prod _ i0
  have e2 := disc_rot ε h G
  rw [e1] at e2
  rw [← Measure.volume_eq_prod, e2] at f1
  rw [← Measure.volume_eq_prod] at f2
  refine l1.trans ?_
  rw [← f1, f2]
  refine l2.symm.trans ?_
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  beta_reduce
  rw [integral_mul_const, integral_const_mul]
  unfold sinInt
  ring

end DISFact.NonVac
