import DISFact.Graphs.LightFrontLoop

/-!
# Chapter 3 — The virtual-loop `l⁻` value (B37 option (a2))

The `l⁻` integrand of a virtual loop with the full off-shell numerator (B40) has numerator degree
up to `n − 1`, so it is not Lebesgue integrable. B37 (a2) (project lead, 2026-12-14) defines the
virtual-loop value as the residue sum of [LF.20] extended to degree `≤ n − 1`, without arc term.
[LF.27a] realizes it for any integrand over the free minus components as the `ε → 0⁺` limit of the
damped integral `∫ dm ∏ₖ(1 − iε mₖ)⁻¹ F(m)`: the damping factor is analytic in the upper half plane
(its pole `−i/ε` is in the lower one), so closing upwards picks up exactly the [LF.20] residues.
* [LF.27e] For integrable `F` the value is the Lebesgue integral (dominated convergence).
* [LF.27j] For one virtual loop with numerator degree `≤ n − 1` it is the [LF.20] residue sum.
* [LF.27k] For degree `≤ n − 2` it agrees with the Lebesgue integral [LF.20].
-/

namespace DISFact

namespace LF

open Complex MeasureTheory Polynomial Finset Filter Topology

/-- **[LF.27] Damping factor** `∏_{k ∈ S} (1 − iε mₖ)⁻¹` of the virtual-loop `l⁻` value on the damped
coordinates `S` (virtual loops; target-leg and eikonal loops stay Lebesgue): analytic in the
upper half plane of each damped `mₖ`, of modulus `≤ 1` on the real axis, `1` at `ε = 0`. -/
noncomputable def lfDamp {ι : Type*} [Fintype ι] (S : ι → Bool) (ε : ℝ) (m : ι → ℝ) : ℂ :=
  ∏ k, if S k then (1 - ((ε * m k : ℝ) : ℂ) * I)⁻¹ else 1

/-- **[LF.27a] The virtual-loop `l⁻` value** (B37 (a2), project lead 2026-12-14): the `ε → 0⁺`
limit of the damped Lebesgue integral `∫ dm ∏ₖ(1 − iε mₖ)⁻¹ F(m)` over the free minus components.
For integrable `F` it is the Lebesgue integral [LF.27e]; for one virtual loop with numerator degree
`≤ n − 1` it is the residue sum of [LF.20], without arc term [LF.27j]. -/
noncomputable def minusValue {ι : Type*} [Fintype ι] (S : ι → Bool) (F : (ι → ℝ) → ℂ) : ℂ :=
  limUnder (𝓝[>] (0 : ℝ)) fun ε => ∫ m, lfDamp S ε m * F m

/-- **[LF.27b]** `1 − ia ≠ 0` for real `a`. -/
theorem one_sub_ofReal_mul_I_ne_zero (a : ℝ) : (1 - (a : ℂ) * I) ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  simp at this

/-- **[LF.27c]** `‖(1 − ia)⁻¹‖ ≤ 1` for real `a`. -/
theorem norm_one_sub_ofReal_mul_I_inv_le (a : ℝ) : ‖(1 - (a : ℂ) * I)⁻¹‖ ≤ 1 := by
  rw [norm_inv]
  apply inv_le_one_of_one_le₀
  have h := Complex.re_le_norm (1 - (a : ℂ) * I)
  simpa using h

/-- **[LF.27d]** Properties of the damping factor: bounded by `1`, equal to `1` at `ε = 0`,
continuous in `ε` and in `m`. -/
theorem norm_lfDamp_le {ι : Type*} [Fintype ι] (S : ι → Bool) (ε : ℝ) (m : ι → ℝ) :
    ‖lfDamp S ε m‖ ≤ 1 := by
  rw [lfDamp, norm_prod]
  refine Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun k _ => ?_
  split_ifs
  · exact norm_one_sub_ofReal_mul_I_inv_le _
  · simp

/-- **[LF.27d]** -/
theorem lfDamp_zero {ι : Type*} [Fintype ι] (S : ι → Bool) (m : ι → ℝ) : lfDamp S 0 m = 1 := by
  simp [lfDamp]

/-- **[LF.27d]** -/
theorem continuous_lfDamp_eps {ι : Type*} [Fintype ι] (S : ι → Bool) (m : ι → ℝ) :
    Continuous fun ε : ℝ => lfDamp S ε m := by
  unfold lfDamp
  refine continuous_finsetProd _ fun k _ => ?_
  split_ifs
  swap; · exact continuous_const
  exact (by fun_prop : Continuous fun ε : ℝ => 1 - ((ε * m k : ℝ) : ℂ) * I).inv₀
    fun ε => one_sub_ofReal_mul_I_ne_zero _

/-- **[LF.27d]** -/
theorem continuous_lfDamp_m {ι : Type*} [Fintype ι] (S : ι → Bool) (ε : ℝ) :
    Continuous fun m : ι → ℝ => lfDamp S ε m := by
  unfold lfDamp
  refine continuous_finsetProd _ fun k _ => ?_
  split_ifs
  swap; · exact continuous_const
  exact (by fun_prop : Continuous fun m : ι → ℝ => 1 - ((ε * m k : ℝ) : ℂ) * I).inv₀
    fun m => one_sub_ofReal_mul_I_ne_zero _

/-- **[LF.27e] Integrable integrands:** the damped integral tends to the Lebesgue integral. -/
theorem tendsto_integral_lfDamp {ι : Type*} [Fintype ι] (S : ι → Bool) {F : (ι → ℝ) → ℂ}
    (hF : Integrable F) :
    Tendsto (fun ε : ℝ => ∫ m, lfDamp S ε m * F m) (𝓝[>] 0) (𝓝 (∫ m, F m)) := by
  refine tendsto_integral_filter_of_dominated_convergence (fun m => ‖F m‖)
    (Eventually.of_forall fun ε =>
      (continuous_lfDamp_m S ε).aestronglyMeasurable.mul hF.aestronglyMeasurable)
    (Eventually.of_forall fun ε => ae_of_all _ fun m => ?_) hF.norm (ae_of_all _ fun m => ?_)
  · rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (norm_lfDamp_le S ε m)
  · have h : Tendsto (fun ε : ℝ => lfDamp S ε m * F m) (𝓝[>] 0) (𝓝 (lfDamp S 0 m * F m)) :=
      (((continuous_lfDamp_eps S m).tendsto 0).mono_left nhdsWithin_le_nhds).mul_const (F m)
    rwa [lfDamp_zero, one_mul] at h

/-- **[LF.27e] For an integrable integrand the virtual-loop value is the Lebesgue integral.** -/
theorem minusValue_eq_integral {ι : Type*} [Fintype ι] (S : ι → Bool) {F : (ι → ℝ) → ℂ}
    (hF : Integrable F) : minusValue S F = ∫ m, F m :=
  (tendsto_integral_lfDamp S hF).limUnder_eq

/-- **[LF.27e]** The value of the zero integrand. -/
@[simp] theorem minusValue_zero {ι : Type*} [Fintype ι] (S : ι → Bool) :
    minusValue S (fun _ : ι → ℝ => (0 : ℂ)) = 0 := by
  exact (minusValue_eq_integral S (integrable_zero _ _ _)).trans (integral_zero _ _)

/-- **[LF.27e] No damped coordinate** (no virtual loop): the value is the Lebesgue integral. -/
theorem minusValue_of_forall_false {ι : Type*} [Fintype ι] (S : ι → Bool) (hS : ∀ k, S k = false)
    (F : (ι → ℝ) → ℂ) : minusValue S F = ∫ m, F m := by
  have h : ∀ ε : ℝ, ∫ m : ι → ℝ, lfDamp S ε m * F m = ∫ m, F m := by
    intro ε
    simp only [lfDamp, hS, Bool.false_eq_true, ↓reduceIte, Finset.prod_const_one, one_mul]
  unfold minusValue
  simp only [h]
  exact tendsto_const_nhds.limUnder_eq

/-- **[LF.27e] No free minus components:** the value is the integrand at the point. -/
theorem minusValue_of_isEmpty {ι : Type*} [Fintype ι] [IsEmpty ι] (S : ι → Bool)
    (F : (ι → ℝ) → ℂ) : minusValue S F = F 0 := by
  rw [minusValue_of_forall_false S (fun k => isEmptyElim k), MeasureTheory.volume_pi,
    Measure.pi_of_empty _ 0, integral_dirac]

/-- **[LF.27f] Pole of the damping factor** `1/(1 − iεt)`: `t = −i/ε`. -/
noncomputable def dampPole (ε : ℝ) : ℂ := ((-(1 / ε) : ℝ) : ℂ) * I

/-- **[LF.27f]** `1 − iεt = −iε (t − dampPole ε)`. -/
theorem one_sub_eq_dampPole {ε : ℝ} (hε : ε ≠ 0) (t : ℝ) :
    (1 - ((ε * t : ℝ) : ℂ) * I) = -(I * (ε : ℂ)) * ((t : ℂ) - dampPole ε) := by
  have hε' : (ε : ℂ) ≠ 0 := ofReal_ne_zero.mpr hε
  have he : (ε : ℂ) * (1 / (ε : ℂ)) = 1 := mul_one_div_cancel hε'
  simp only [dampPole]
  push_cast
  linear_combination ((ε : ℂ) * (1 / (ε : ℂ))) * I_mul_I - he

/-- **[LF.27g]** Erasing a successor index from a product over `Fin (n + 1)`. -/
theorem prod_erase_succ {n : ℕ} (g : Fin (n + 1) → ℂ) (j : Fin n) :
    ∏ k ∈ univ.erase j.succ, g k = g 0 * ∏ k ∈ univ.erase j, g k.succ := by
  have e : univ.erase j.succ = insert 0 ((univ.erase j).map (Fin.succEmb n)) := by
    ext k
    refine Fin.cases ?_ (fun i => ?_) k <;> simp [(Fin.succ_ne_zero j).symm]
  rw [e, prod_insert (by simp), prod_map]
  rfl

/-- **[LF.27g]** Residue at a successor index of `Fin.cons w z`. -/
theorem residue_cons_succ {n : ℕ} (w : ℂ) (z : Fin n → ℂ) (P : ℂ[X]) (j : Fin n) :
    residue (Fin.cons w z : Fin (n + 1) → ℂ) P j.succ = residue z P j / (z j - w) := by
  unfold residue
  rw [prod_erase_succ]
  simp only [Fin.cons_succ, Fin.cons_zero]
  rw [div_div, mul_comm]

/-- **[LF.27h] The damped one-loop integrand** is rational with one extra pole `dampPole ε`. -/
theorem lfLoop_damped_eq {n : ℕ} (x r E : Fin n → ℝ) (η : ℝ) {ε : ℝ} (hε : ε ≠ 0)
    (hx : ∀ j, x j ≠ 0) (P : ℂ[X]) (t : ℝ) :
    (1 - ((ε * t : ℝ) : ℂ) * I)⁻¹ *
        (P.eval (t : ℂ) / ∏ j, (2 * (x j : ℂ) * ((t : ℂ) + r j) - E j + η * I)) =
      (∏ j, (2 * (x j : ℂ)))⁻¹ * (I / ε) *
        (P.eval (t : ℂ) / ∏ k, ((t : ℂ) -
          (Fin.cons (dampPole ε) (fun j => lfPole (x j) (r j) (E j) η) : Fin (n + 1) → ℂ) k)) := by
  have hε' : (ε : ℂ) ≠ 0 := ofReal_ne_zero.mpr hε
  have h2 : (-(I * (ε : ℂ)))⁻¹ = I * (ε : ℂ)⁻¹ := by
    apply inv_eq_of_mul_eq_one_right
    rw [show -(I * (ε : ℂ)) * (I * (ε : ℂ)⁻¹) = -(I * I) * ((ε : ℂ) * (ε : ℂ)⁻¹) by ring,
      mul_inv_cancel₀ hε', I_mul_I]
    ring
  rw [one_sub_eq_dampPole hε t, Fin.prod_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]
  simp_rw [lf_denom_eq _ _ _ _ (hx _) t, prod_mul_distrib]
  rw [mul_inv, h2]
  simp only [div_eq_mul_inv, mul_inv]
  ring

/-- **[LF.27i] The damped one-loop integral** at `ε > 0` off finitely many values: the [LF.20]
residues, each with the factor `i/(ε zⱼ + i)`. -/
theorem integral_lfLoop_damped {n : ℕ} (x r E : Fin n → ℝ) (η : ℝ) (hη : 0 < η)
    (hx : ∀ j, x j ≠ 0) (hinj : Function.Injective fun j => lfPole (x j) (r j) (E j) η)
    (P : ℂ[X]) (hdeg : P.natDegree + 1 ≤ n) {ε : ℝ} (hε : 0 < ε)
    (hεx : ∀ j, ε ≠ 2 * x j / η) :
    ∫ t : ℝ, (1 - ((ε * t : ℝ) : ℂ) * I)⁻¹ *
        (P.eval (t : ℂ) / ∏ j, (2 * (x j : ℂ) * ((t : ℂ) + r j) - E j + η * I)) =
      (∏ j, (2 * (x j : ℂ)))⁻¹ * (2 * Real.pi * I *
        ∑ j ∈ univ.filter (fun j => x j < 0),
          residue (fun j => lfPole (x j) (r j) (E j) η) P j *
            (I / ((ε : ℂ) * lfPole (x j) (r j) (E j) η + I))) := by
  set z : Fin n → ℂ := fun j => lfPole (x j) (r j) (E j) η with hz
  have hε' : (ε : ℂ) ≠ 0 := ofReal_ne_zero.mpr hε.ne'
  have hwim : (dampPole ε).im = -(1 / ε) := by simp [dampPole]
  have hzim : ∀ j, (z j).im = -η / (2 * x j) := fun j => lfPole_im _ _ _ _
  have hzw : ∀ j, z j ≠ dampPole ε := by
    intro j hj
    have h := congrArg Complex.im hj
    rw [hzim, hwim, neg_div, neg_inj,
      div_eq_div_iff (mul_ne_zero two_ne_zero (hx j)) hε.ne'] at h
    apply hεx j
    rw [eq_div_iff hη.ne']
    linarith
  have hinj' : Function.Injective (Fin.cons (dampPole ε) z : Fin (n + 1) → ℂ) := by
    rw [Fin.cons_injective_iff]
    refine ⟨?_, hinj⟩
    rintro ⟨j, hj⟩
    exact hzw j hj
  have him' : ∀ k, ((Fin.cons (dampPole ε) z : Fin (n + 1) → ℂ) k).im ≠ 0 := by
    intro k
    refine Fin.cases ?_ (fun j => ?_) k
    · rw [Fin.cons_zero, hwim]
      simp [hε.ne']
    · rw [Fin.cons_succ, hzim]
      exact div_ne_zero (by linarith) (mul_ne_zero two_ne_zero (hx j))
  simp_rw [lfLoop_damped_eq x r E η hε.ne' hx P]
  rw [integral_const_mul, integral_rational_eq_residue_sum hinj' him' P (by omega),
    sum_filter, Fin.sum_univ_succ, sum_filter]
  simp only [Fin.cons_zero, Fin.cons_succ, residue_cons_succ, hwim]
  have hneg : ¬ (0 : ℝ) < -(1 / ε) := by
    have : 0 < 1 / ε := one_div_pos.mpr hε
    linarith
  rw [if_neg hneg, zero_add,
    show (∏ j, (2 * (x j : ℂ)))⁻¹ * (I / ε) * (2 * Real.pi * I *
        ∑ j, if 0 < (z j).im then residue z P j / (z j - dampPole ε) else 0) =
      (∏ j, (2 * (x j : ℂ)))⁻¹ * (2 * Real.pi * I *
        ∑ j, (I / ε) * (if 0 < (z j).im then residue z P j / (z j - dampPole ε) else 0)) by
      rw [← Finset.mul_sum]; ring]
  refine congrArg _ (congrArg _ (Finset.sum_congr rfl fun j _ => ?_))
  have hiff : 0 < (z j).im ↔ x j < 0 := lfPole_im_pos_iff hη (hx j)
  have he : (ε : ℂ) * z j + I = (ε : ℂ) * (z j - dampPole ε) := by
    have h1 : (ε : ℂ) * (1 / (ε : ℂ)) = 1 := mul_one_div_cancel hε'
    simp only [dampPole]
    push_cast
    linear_combination (-I) * h1
  by_cases hj : x j < 0
  · rw [if_pos (hiff.mpr hj), if_pos hj, he]
    field_simp
  · rw [if_neg (fun h => hj (hiff.mp h)), if_neg hj, mul_zero]

/-- **[LF.27j] (B37 (a2)) The virtual-loop value of one light-front loop** with numerator degree
`≤ n − 1`: the [LF.20] residue sum, without arc term. -/
theorem tendsto_lfLoop_damped {n : ℕ} (x r E : Fin n → ℝ) (η : ℝ) (hη : 0 < η)
    (hx : ∀ j, x j ≠ 0) (hinj : Function.Injective fun j => lfPole (x j) (r j) (E j) η)
    (P : ℂ[X]) (hdeg : P.natDegree + 1 ≤ n) :
    Tendsto (fun ε : ℝ => ∫ t : ℝ, (1 - ((ε * t : ℝ) : ℂ) * I)⁻¹ *
        (P.eval (t : ℂ) / ∏ j, (2 * (x j : ℂ) * ((t : ℂ) + r j) - E j + η * I))) (𝓝[>] 0)
      (𝓝 ((∏ j, (2 * (x j : ℂ)))⁻¹ * (2 * Real.pi * I *
        ∑ j ∈ univ.filter (fun j => x j < 0),
          residue (fun j => lfPole (x j) (r j) (E j) η) P j))) := by
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε ∧ ∀ j, ε ≠ 2 * x j / η := by
    have h0 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε := self_mem_nhdsWithin
    have h1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ j, ε ≠ 2 * x j / η := by
      rw [eventually_all]
      intro j
      exact (eventually_ne_nhds (div_ne_zero (mul_ne_zero two_ne_zero (hx j))
        hη.ne').symm).filter_mono nhdsWithin_le_nhds
    exact h0.and h1
  have hc : ∀ w : ℂ, Tendsto (fun ε : ℝ => I / ((ε : ℂ) * w + I)) (𝓝 0) (𝓝 1) := by
    intro w
    have hcont : Continuous fun ε : ℝ => (ε : ℂ) * w + I := by fun_prop
    have h := (tendsto_const_nhds (x := I)).div (hcont.tendsto 0) (by simp)
    simpa [Pi.div_def, div_self I_ne_zero] using h
  have hlim := ((tendsto_finsetSum (univ.filter fun j => x j < 0) fun j _ =>
      (hc (lfPole (x j) (r j) (E j) η)).const_mul
        (residue (fun j => lfPole (x j) (r j) (E j) η) P j)).const_mul
      (2 * Real.pi * I)).const_mul (∏ j, (2 * (x j : ℂ)))⁻¹
  simp only [mul_one] at hlim
  refine (hlim.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [hev] with ε hε
  exact (integral_lfLoop_damped x r E η hη hx hinj P hdeg hε.1 hε.2).symm

/-- **[LF.27j]** The same as a [LF.27a] value over one free minus component. -/
theorem minusValue_lfLoop {ι : Type*} [Fintype ι] [Unique ι] {n : ℕ} (x r E : Fin n → ℝ) (η : ℝ)
    (hη : 0 < η) (hx : ∀ j, x j ≠ 0)
    (hinj : Function.Injective fun j => lfPole (x j) (r j) (E j) η)
    (P : ℂ[X]) (hdeg : P.natDegree + 1 ≤ n) :
    minusValue (fun _ => true) (fun m : ι → ℝ => P.eval ((m default : ℝ) : ℂ) /
        ∏ j, (2 * (x j : ℂ) * ((m default : ℂ) + r j) - E j + η * I)) =
      (∏ j, (2 * (x j : ℂ)))⁻¹ * (2 * Real.pi * I *
        ∑ j ∈ univ.filter (fun j => x j < 0),
          residue (fun j => lfPole (x j) (r j) (E j) η) P j) := by
  obtain rfl : ‹Fintype ι› = Unique.fintype := Subsingleton.elim _ _
  set f : ℝ → ℂ := fun t => P.eval (t : ℂ) /
    ∏ j, (2 * (x j : ℂ) * ((t : ℂ) + r j) - E j + η * I) with hf
  have e : ∀ ε : ℝ, (∫ t : ℝ, (1 - ((ε * t : ℝ) : ℂ) * I)⁻¹ * f t) =
      ∫ m : ι → ℝ, lfDamp (fun _ => true) ε m * f (m default) := by
    intro ε
    have h := (volume_preserving_funUnique ι ℝ).integral_comp'
      (fun t : ℝ => (1 - ((ε * t : ℝ) : ℂ) * I)⁻¹ * f t)
    refine Eq.trans h.symm (integral_congr_ae (ae_of_all _ fun m => ?_))
    simp only [lfDamp, ↓reduceIte, Fintype.prod_unique, MeasurableEquiv.funUnique_apply,
      Function.eval]
  have ht : Tendsto (fun ε : ℝ => ∫ m : ι → ℝ, lfDamp (fun _ => true) ε m * f (m default)) (𝓝[>] 0) _ :=
    (tendsto_lfLoop_damped x r E η hη hx hinj P hdeg).congr e
  unfold minusValue
  exact ht.limUnder_eq

/-- **[LF.27k]** For numerator degree `≤ n − 2` the virtual-loop value is the Lebesgue integral of
[LF.20]. -/
theorem minusValue_lfLoop_eq_integral {ι : Type*} [Fintype ι] [Unique ι] {n : ℕ}
    (x r E : Fin n → ℝ) (η : ℝ) (hη : 0 < η) (hx : ∀ j, x j ≠ 0)
    (hinj : Function.Injective fun j => lfPole (x j) (r j) (E j) η)
    (P : ℂ[X]) (hdeg : P.natDegree + 2 ≤ n) :
    minusValue (fun _ => true) (fun m : ι → ℝ => P.eval ((m default : ℝ) : ℂ) /
        ∏ j, (2 * (x j : ℂ) * ((m default : ℂ) + r j) - E j + η * I)) =
      ∫ t : ℝ, P.eval (t : ℂ) / ∏ j, (2 * (x j : ℂ) * ((t : ℂ) + r j) - E j + η * I) := by
  rw [minusValue_lfLoop x r E η hη hx hinj P (by omega), integral_lfLoop x r E η hη hx hinj P hdeg]

end LF

end DISFact
