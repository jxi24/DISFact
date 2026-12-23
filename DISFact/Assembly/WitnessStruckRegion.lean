import DISFact.Graphs.LightFrontMinus
import Mathlib.Analysis.SpecialFunctions.NonIntegrable

/-!
# The target-region term of the struck-line self-energy [P5.V.d2] (B99)

Light-front kernels of `T_{T}` applied to the struck-line graph, at the on-shell hard kinematics
[GE.E14m]. They are written out by hand from the evaluator's rules (`NOTES/blockers/B99.md`), not derived
here from `termEval`. They describe the evaluator [GE.E15p] in `(l⁺, l_T)`, replaced on the 4-d side by
[GE.E15] in `(l⁻, l_T)` (B99 (A), project lead 2026-12-22): this file is the reason for that change, not a
statement about the present `termEval`.

* Virtual cuts: `P̂ = k̂ + q = (0, q⁻, 0_T)`, so both propagators of the loop have the same plus
  component. The `l⁻` value [LF.27a] is `0` for `l⁺ > 0` (`minusValue_struckHat_of_pos`) and a constant
  in `l_T` for `l⁺ < 0` (`minusValue_struckHat_of_neg`); right of the cut the signs are exchanged.
* Real cut: the kernel `struckHatReal` is `∼ 1/l_T²` along `l_T² = 2 y q⁻ l⁺` and is not integrable at
  `l⁺ = l_T = 0` (`not_integrableOn_struckHatReal`).
-/

namespace DISFact

namespace LF

open Complex MeasureTheory Polynomial Finset Filter Topology

/-- **[P5.V.d2]** Data of the two propagators `l²` and `(P̂ − l)²` at `P̂ = (0, q⁻, 0_T)`, as
[LF.20] lines: `2l⁺(l⁻ + r) − l_T² + iη` with `r = 0` and `r = −q⁻`. -/
theorem lfPole_struckHat_injective {lp qm t η : ℝ} (hq : qm ≠ 0) :
    Function.Injective fun j : Fin 2 =>
      lfPole ((![lp, lp] : Fin 2 → ℝ) j) ((![0, -qm] : Fin 2 → ℝ) j) ((![t, t] : Fin 2 → ℝ) j) η := by
  intro i j h
  have hq' : (qm : ℂ) ≠ 0 := ofReal_ne_zero.mpr hq
  fin_cases i <;> fin_cases j <;> simp_all [lfPole]

/-- **[P5.V.d2] The `l⁻` value of the projected virtual struck loop**, as the residue sum [LF.27j]:
numerator `a + b l⁻`, denominators `l² + iη` and `(P̂ − l)² + iη` at `P̂ = (0, q⁻, 0_T)`. -/
theorem minusValue_struckHat (lp qm t η : ℝ) (a b : ℂ) (hη : 0 < η) (hl : lp ≠ 0) (hq : qm ≠ 0) :
    minusValue (fun _ : Unit => true) (fun m : Unit → ℝ => (a + b * (m default : ℂ)) /
        ((2 * lp * (m default : ℂ) - t + η * I) *
          (-(2 * lp * ((qm : ℂ) - (m default : ℂ))) - t + η * I))) =
      if lp < 0 then 2 * Real.pi * I * b / (2 * lp) ^ 2 else 0 := by
  have hx : ∀ j, (![lp, lp] : Fin 2 → ℝ) j ≠ 0 := by intro j; fin_cases j <;> simpa using hl
  have hdeg : (C a + C b * X : ℂ[X]).natDegree + 1 ≤ 2 := by
    have : (C a + C b * X : ℂ[X]).natDegree ≤ 1 := by compute_degree
    omega
  have h := minusValue_lfLoop (ι := Unit) ![lp, lp] ![0, -qm] ![t, t] η hη hx
    (lfPole_struckHat_injective (t := t) (η := η) hq) (C a + C b * X) hdeg
  have hf : (fun m : Unit → ℝ => (a + b * (m default : ℂ)) /
        ((2 * lp * (m default : ℂ) - t + η * I) *
          (-(2 * lp * ((qm : ℂ) - (m default : ℂ))) - t + η * I))) =
      fun m : Unit → ℝ => (C a + C b * X : ℂ[X]).eval ((m default : ℝ) : ℂ) /
        ∏ j, (2 * (((![lp, lp] : Fin 2 → ℝ) j : ℝ) : ℂ) *
          ((m default : ℂ) + (((![0, -qm] : Fin 2 → ℝ) j : ℝ) : ℂ)) -
            (((![t, t] : Fin 2 → ℝ) j : ℝ) : ℂ) + η * I) := by
    funext m
    simp only [eval_add, eval_mul, eval_C, eval_X, Fin.prod_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, ofReal_zero, ofReal_neg, add_zero]
    congr 2
    ring
  rw [hf, h]
  split_ifs with hneg
  · have hl' : (lp : ℂ) ≠ 0 := ofReal_ne_zero.mpr hl
    have hq' : (qm : ℂ) ≠ 0 := ofReal_ne_zero.mpr hq
    have hs : (univ.filter fun j : Fin 2 => (![lp, lp] : Fin 2 → ℝ) j < 0) = univ := by
      ext j; fin_cases j <;> simp [hneg]
    rw [hs]
    simp only [Fin.sum_univ_two, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    have e0 : (univ.erase (0 : Fin 2)) = {1} := by decide
    have e1 : (univ.erase (1 : Fin 2)) = {0} := by decide
    simp only [residue, e0, e1, prod_singleton, Matrix.cons_val_zero, Matrix.cons_val_one,
      eval_add, eval_mul, eval_C, eval_X, lfPole, ofReal_zero, ofReal_neg]
    have h1 : (-(0 : ℂ) + ((t : ℂ) - η * I) / (2 * lp)) - (-(-(qm : ℂ)) + ((t : ℂ) - η * I) / (2 * lp))
        = -qm := by ring
    have h2 : (-(-(qm : ℂ)) + ((t : ℂ) - η * I) / (2 * lp)) - (-(0 : ℂ) + ((t : ℂ) - η * I) / (2 * lp))
        = qm := by ring
    rw [h1, h2]
    field_simp
    ring
  · have hs : (univ.filter fun j : Fin 2 => (![lp, lp] : Fin 2 → ℝ) j < 0) = ∅ := by
      ext j; fin_cases j <;> simp [not_lt.mp hneg]
    rw [hs]
    simp

/-- **[P5.V.d2]** For `l⁺ > 0`, where the real cut lives, the projected virtual struck loop left of the
cut is `0` for every numerator of degree `≤ 1` in `l⁻`. -/
theorem minusValue_struckHat_of_pos {lp qm t η : ℝ} (a b : ℂ) (hη : 0 < η) (hl : 0 < lp)
    (hq : qm ≠ 0) :
    minusValue (fun _ : Unit => true) (fun m : Unit → ℝ => (a + b * (m default : ℂ)) /
        ((2 * lp * (m default : ℂ) - t + η * I) *
          (-(2 * lp * ((qm : ℂ) - (m default : ℂ))) - t + η * I))) = 0 := by
  rw [minusValue_struckHat lp qm t η a b hη hl.ne' hq, ite_eq_right (not_lt.mpr hl.le)]

/-- **[P5.V.d2]** For `l⁺ < 0` the projected virtual struck loop left of the cut is a constant in
`l_T` and `η`: the uvSub ray term `F₀` [G.35s.d9] removes it, and it has no `1/l_T²` part. -/
theorem minusValue_struckHat_of_neg {lp qm t η : ℝ} (a b : ℂ) (hη : 0 < η) (hl : lp < 0)
    (hq : qm ≠ 0) :
    minusValue (fun _ : Unit => true) (fun m : Unit → ℝ => (a + b * (m default : ℂ)) /
        ((2 * lp * (m default : ℂ) - t + η * I) *
          (-(2 * lp * ((qm : ℂ) - (m default : ℂ))) - t + η * I))) =
      2 * Real.pi * I * b / (2 * lp) ^ 2 := by
  rw [minusValue_struckHat lp qm t η a b hη hl.ne hq, ite_eq_left hl]

/-- **[P5.V.d2] Kernel of the real cut of the projected struck line** in `(l⁺, t = l_T²)`:
`l⁻ / (l⁺ (q⁻ − l⁻) P̂²)` with `l⁻ = t/(2l⁺)` and `P̂² = 2q⁻(l⁺ + t/(2(q⁻ − l⁻)))`. The factors
`1/l⁺`, `1/(q⁻ − l⁻)` are the cut Jacobians, `l⁻` is the trace with the blob spin `γ⁻`. The
target factor and `|∂k⁻/∂k⁺|` are regular and left out. -/
noncomputable def struckHatReal (qm : ℝ) (p : ℝ × ℝ) : ℝ :=
  p.2 / (2 * p.1) / (p.1 * (qm - p.2 / (2 * p.1)) *
    (2 * qm * (p.1 + p.2 / (2 * (qm - p.2 / (2 * p.1))))))

/-- **[P5.V.d2]** Lower bound of [`struckHatReal`] on the sector `q⁻l⁺/2 < l_T² < q⁻l⁺`
(`q⁻/4 < l⁻ < q⁻/2`). -/
theorem le_struckHatReal {qm lp t : ℝ} (hq : 0 < qm) (hl : 0 < lp) (h1 : qm * lp / 2 < t)
    (h2 : t < qm * lp) : 1 / (16 * qm * lp ^ 2) ≤ struckHatReal qm (lp, t) := by
  have a1 : qm / 4 < t / (2 * lp) := by rw [lt_div_iff₀ (by positivity)]; nlinarith
  have a2 : t / (2 * lp) < qm / 2 := by rw [div_lt_iff₀ (by positivity)]; nlinarith
  simp only [struckHatReal]
  generalize t / (2 * lp) = y at a1 a2 ⊢
  have b1 : 0 < qm - y := by linarith
  have b2 : t / (2 * (qm - y)) ≤ lp := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have b3 : 0 < t / (2 * (qm - y)) := div_pos (by nlinarith [mul_pos hq hl]) (by positivity)
  generalize t / (2 * (qm - y)) = w at b2 b3 ⊢
  have hD : lp * (qm - y) * (2 * qm * (lp + w)) ≤ 4 * qm ^ 2 * lp ^ 2 := by
    have c1 : lp * (qm - y) ≤ lp * qm := by nlinarith
    have c2 : 2 * qm * (lp + w) ≤ 4 * qm * lp := by nlinarith
    calc lp * (qm - y) * (2 * qm * (lp + w)) ≤ (lp * qm) * (4 * qm * lp) :=
          mul_le_mul c1 c2 (by positivity) (by positivity)
      _ = _ := by ring
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have : 4 * qm ^ 2 * lp ^ 2 ≤ y * (16 * qm * lp ^ 2) := by
    have := mul_le_mul_of_nonneg_right a1.le (show 0 ≤ 16 * qm * lp ^ 2 by positivity)
    nlinarith
  linarith

/-- **[P5.V.d2] The real cut of the projected struck line is not integrable** at
`l⁺ = l_T = 0`: the collinear logarithm of the massless struck line in `T_{T}`, for which the virtual
cuts have no partner at `l⁺ ≠ 0` ([`minusValue_struckHat_of_pos`]). -/
theorem not_integrableOn_struckHatReal {qm δ : ℝ} (hq : 0 < qm) (hδ : 0 < δ) :
    ¬ IntegrableOn (struckHatReal qm) (Set.Ioo 0 δ ×ˢ Set.Ioo 0 δ) := by
  intro h
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at h
  have hn := h.integral_norm_prod_left
  have hs := h.prod_right_ae
  set b := min δ (δ / qm) with hb
  have hb0 : 0 < b := lt_min hδ (div_pos hδ hq)
  have hsub : Set.Ioo 0 b ⊆ Set.Ioo 0 δ := Set.Ioo_subset_Ioo_right (min_le_left _ _)
  have key : IntegrableOn (fun x : ℝ => (1 / 32) * x⁻¹) (Set.Ioo 0 b) := by
    refine Integrable.mono' (hn.mono_measure (Measure.restrict_mono hsub le_rfl))
      (by fun_prop) ?_
    have hs' := ae_mono (Measure.restrict_mono hsub (le_refl (volume : Measure ℝ))) hs
    filter_upwards [hs', ae_restrict_mem measurableSet_Ioo] with x hx hxb
    have hx0 : 0 < x := hxb.1
    have hqx : qm * x ≤ δ := by
      have := hxb.2.le.trans (min_le_right _ _)
      rw [le_div_iff₀ hq] at this
      linarith
    have hsec : Set.Ioo (qm * x / 2) (qm * x) ⊆ Set.Ioo 0 δ := fun t ht =>
      ⟨by nlinarith [ht.1, mul_pos hq hx0], ht.2.trans_le hqx⟩
    have hni : IntegrableOn (fun t => ‖struckHatReal qm (x, t)‖) (Set.Ioo 0 δ) := hx.norm
    have l1 := setIntegral_ge_of_const_le_real (μ := (volume : Measure ℝ))
      (c := 1 / (16 * qm * x ^ 2)) (measurableSet_Ioo (a := qm * x / 2) (b := qm * x))
      (by simp) (fun t ht => (le_struckHatReal hq hx0 ht.1 ht.2).trans (le_abs_self _))
      (hni.mono_set hsec)
    have l2 := setIntegral_mono_set hni (ae_of_all _ fun t => norm_nonneg _)
      (ae_of_all _ hsec : Set.Ioo (qm * x / 2) (qm * x) ≤ᵐ[volume] Set.Ioo 0 δ)
    have hv : (volume : Measure ℝ).real (Set.Ioo (qm * x / 2) (qm * x)) = qm * x / 2 := by
      rw [Real.volume_real_Ioo_of_le (by nlinarith [mul_pos hq hx0])]; ring
    rw [hv] at l1
    have e : 1 / (16 * qm * x ^ 2) * (qm * x / 2) = 1 / 32 * x⁻¹ := by
      field_simp; norm_num
    rw [Real.norm_of_nonneg (by positivity), ← e]
    exact l1.trans l2
  have hinv : IntegrableOn (fun x : ℝ => x⁻¹) (Set.Ioo 0 b) :=
    (key.const_mul 32).congr (ae_of_all _ fun x => by simp)
  have := (intervalIntegrable_iff_integrableOn_Ioo_of_le hb0.le).mpr hinv
  rw [intervalIntegrable_inv_iff] at this
  rcases this with h0 | h0
  · exact hb0.ne h0
  · exact h0 Set.left_mem_uIcc

end LF

end DISFact
