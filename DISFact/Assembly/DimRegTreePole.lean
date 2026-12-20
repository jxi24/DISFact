import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Asymptotics.Defs

/-!
# [R.15c.1] Local subtraction at an uncut tree pole

The numerator in the normal coordinate includes its change-of-variables Jacobian.
The Hölder estimate below controls the subtracted kernel on an interior chart,
and the even cutoff carries the residue in the `s - iη` prescription.
-/

namespace DISFact

open Filter MeasureTheory Set Topology

/-- **[R.15c.1.h271]** A Hölder numerator with its value at the pole subtracted has the
regulator-independent majorant `C |s|^(α - 1)` wherever the cutoff equals one. -/
theorem norm_treePole_subtracted_le {f : ℝ → ℂ} {χ : ℝ → ℝ} {s η C α : ℝ}
    (hs : s ≠ 0) (hχ : χ s = 1) (hf : ‖f s - f 0‖ ≤ C * |s| ^ α) :
    ‖(f s - f 0 * (χ s : ℂ)) / ((s : ℂ) - (η : ℂ) * Complex.I)‖ ≤
      C * |s| ^ (α - 1) := by
  have hn : |s| ≤ ‖(s : ℂ) - (η : ℂ) * Complex.I‖ := by
    simpa using Complex.abs_re_le_norm ((s : ℂ) - (η : ℂ) * Complex.I)
  have hs' : 0 < |s| := abs_pos.mpr hs
  rw [hχ, Complex.ofReal_one, mul_one, norm_div, Real.rpow_sub_one hs'.ne', ← mul_div_assoc]
  exact div_le_div₀ ((norm_nonneg _).trans hf) hf hs' hn

/-- **[R.15c.1.h272]** The local Hölder majorant for the subtracted pole is integrable
in the normal coordinate for any positive Hölder exponent. -/
theorem integrableOn_treePole_majorant {a α : ℝ} (ha : 0 < a) (hα : 0 < α) (C : ℝ) :
    IntegrableOn (fun s : ℝ => C * |s| ^ (α - 1)) (Ioo (-a) a) := by
  have h : IntegrableOn (fun s : ℝ => s ^ (α - 1)) (Ioo 0 a) :=
    (intervalIntegral.integrableOn_Ioo_rpow_iff ha).2 (by linarith)
  have hpos : IntegrableOn (fun s : ℝ => |s| ^ (α - 1)) (Ioo 0 a) :=
    (integrableOn_congr_fun (fun s hs => by rw [abs_of_pos hs.1]) measurableSet_Ioo).1 h
  have hneg : IntegrableOn (fun s : ℝ => |s| ^ (α - 1)) (Ioo (-a) 0) := by
    rw [IntegrableOn] at hpos ⊢
    have hm := (Measure.measurePreserving_neg (volume : Measure ℝ)).restrict_preimage
      (measurableSet_Ioo (a := (0 : ℝ)) (b := a))
    have hc := (hm.integrable_comp_emb (MeasurableEquiv.neg ℝ).measurableEmbedding).2 hpos
    simpa [Function.comp_def, Set.preimage, Ioo, neg_lt, lt_neg, and_comm] using hc
  have hpunctured : Ioo (-a) 0 ∪ Ioo 0 a = Ioo (-a) a \ {0} := by
    ext s
    simp only [mem_union, mem_Ioo, Set.mem_sdiff, mem_singleton_iff]
    constructor
    · rintro (⟨hl, hr⟩ | ⟨hl, hr⟩) <;> exact ⟨⟨by linarith, by linarith⟩, by linarith⟩
    · rintro ⟨⟨hl, hr⟩, hne⟩
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Or.inl ⟨hl, hlt⟩
      · exact Or.inr ⟨hgt, hr⟩
  have hu := hneg.union hpos
  rw [hpunctured, IntegrableOn, Measure.restrict_congr_set
    (sdiff_null_ae_eq_self (by simp : volume ({0} : Set ℝ) = 0))] at hu
  exact hu.const_mul C

/-- **[R.15c.1.h273]** The separate even cutoff term at an interior tree pole has limit
`iπ c`. The cutoff may be any continuous compactly supported even function with
value one at the pole, in particular a smooth cutoff equal to one near it. -/
theorem tendsto_integral_treePole_residue {χ : ℝ → ℝ} (hχ : Continuous χ)
    (hsupp : HasCompactSupport χ) (heven : Function.Even χ) (hzero : χ 0 = 1) (c : ℂ) :
    Tendsto (fun η : ℝ => ∫ s : ℝ, c * (χ s : ℂ) / ((s : ℂ) - (η : ℂ) * Complex.I))
      (𝓝[>] 0) (𝓝 (Complex.I * (Real.pi : ℂ) * c)) := by
  obtain ⟨M, hM⟩ := hχ.bounded_above_of_compact_support hsupp
  have hden (s : ℝ) {η : ℝ} (hη : 0 < η) :
      (s : ℂ) - (η : ℂ) * Complex.I ≠ 0 := by
    intro h
    have him := congrArg Complex.im h
    simp at him
    linarith
  have hscale {η : ℝ} (hη : 0 < η) :
      (∫ s : ℝ, (χ s : ℂ) / ((s : ℂ) - (η : ℂ) * Complex.I)) =
        ∫ t : ℝ, (χ (η * t) : ℂ) / ((t : ℂ) - Complex.I) := by
    let F : ℝ → ℂ := fun s => (χ s : ℂ) / ((s : ℂ) - (η : ℂ) * Complex.I)
    have hcomp : (fun t => (χ (η * t) : ℂ) / ((t : ℂ) - Complex.I)) =
        fun t => (η : ℂ) * F (η * t) := by
      funext t
      simp only [F, Complex.ofReal_mul]
      have hηc : (η : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hη.ne'
      have ht := hden t (show (0 : ℝ) < 1 by norm_num)
      simp only [Complex.ofReal_one, one_mul] at ht
      field_simp
    rw [hcomp, integral_const_mul, Measure.integral_comp_mul_left, abs_of_pos (inv_pos.mpr hη),
      Complex.real_smul, Complex.ofReal_inv, ← mul_assoc, mul_inv_cancel₀
        (Complex.ofReal_ne_zero.mpr hη.ne'), one_mul]
  have hsym {η : ℝ} (hη : 0 < η) :
      (∫ t : ℝ, (χ (η * t) : ℂ) / ((t : ℂ) - Complex.I)) =
        Complex.I * ↑(∫ t : ℝ, χ (η * t) * (1 + t ^ 2)⁻¹) := by
    let g : ℝ → ℂ := fun t => (χ (η * t) : ℂ) / ((t : ℂ) - Complex.I)
    have hcont : Continuous g := (Complex.continuous_ofReal.comp
      (hχ.comp (continuous_const.mul continuous_id))).div
      (Complex.continuous_ofReal.sub continuous_const) (by
        intro t
        simpa using hden t (show (0 : ℝ) < 1 by norm_num))
    have hcompact : HasCompactSupport g := by
      have hc : HasCompactSupport (fun t : ℝ => χ (η * t)) :=
        hsupp.comp_homeomorph (Homeomorph.mulLeft₀ η hη.ne')
      apply hc.mono
      intro t ht hzero'
      exact ht (by simp [g, hzero'])
    have hg : Integrable g := hcont.integrable_of_hasCompactSupport hcompact
    have hneg : (∫ t : ℝ, g (-t)) = ∫ t : ℝ, g t :=
      (Measure.measurePreserving_neg volume).integral_comp (MeasurableEquiv.neg ℝ).measurableEmbedding g
    have hadd (t : ℝ) :
        g t + g (-t) = 2 * Complex.I * ((χ (η * t) * (1 + t ^ 2)⁻¹ : ℝ) : ℂ) := by
      simp only [g, mul_neg, heven (η * t), Complex.ofReal_neg, Complex.ofReal_mul,
        Complex.ofReal_inv, Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_pow]
      have hi := Complex.I_sq
      have hn : (1 : ℂ) + (t : ℂ) ^ 2 ≠ 0 := by
        rw [← Complex.ofReal_pow, ← Complex.ofReal_one, ← Complex.ofReal_add]
        exact Complex.ofReal_ne_zero.mpr (by positivity)
      have hp := hden t (show (0 : ℝ) < 1 by norm_num)
      have hm := hden (-t) (show (0 : ℝ) < 1 by norm_num)
      simp only [Complex.ofReal_one, one_mul, Complex.ofReal_neg] at hp hm
      field_simp
      linear_combination (-2 * Complex.I * (χ (η * t) : ℂ)) * hi
    change (∫ t : ℝ, g t) = _
    have h := integral_add hg hg.comp_neg
    simp only [hadd, integral_const_mul, hneg] at h
    rw [integral_complex_ofReal] at h
    linear_combination -h / 2
  have hlim : Tendsto (fun η : ℝ => ∫ t : ℝ, χ (η * t) * (1 + t ^ 2)⁻¹)
      (𝓝[>] 0) (𝓝 Real.pi) := by
    rw [← integral_univ_inv_one_add_sq]
    apply tendsto_integral_filter_of_dominated_convergence
      (fun t : ℝ => M * (1 + t ^ 2)⁻¹)
    · exact Eventually.of_forall fun η =>
        ((hχ.comp (continuous_const.mul continuous_id)).mul
          ((continuous_const.add (continuous_id.pow 2)).inv₀
            (fun t : ℝ => by change 1 + t ^ 2 ≠ 0; positivity))).aestronglyMeasurable
    · exact Eventually.of_forall fun η => ae_of_all _ fun t => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (1 + t ^ 2)⁻¹)]
        exact mul_le_mul_of_nonneg_right (by simpa [Real.norm_eq_abs] using hM (η * t))
          (by positivity)
    · exact integrable_inv_one_add_sq.const_mul M
    · exact ae_of_all _ fun t => by
        have ht : Tendsto (fun η : ℝ => η * t) (𝓝[>] 0) (𝓝 0) := by
          have hid : Tendsto (fun η : ℝ => η) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
          simpa using hid.mul_const t
        simpa [hzero] using (hχ.continuousAt.tendsto.comp ht).mul_const (1 + t ^ 2)⁻¹
  have h := (Complex.continuous_ofReal.continuousAt.tendsto.comp hlim).const_mul (c * Complex.I)
  rw [show c * Complex.I * (Real.pi : ℂ) = Complex.I * (Real.pi : ℂ) * c by ring] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin (α := ℝ) (a := 0) (s := Ioi 0)] with η hη
  have hη' : 0 < η := hη
  simp only [Function.comp_apply, mul_div_assoc, integral_const_mul]
  rw [hscale hη', hsym hη', mul_assoc]

/-- **[R.15c.1.h274]** In the B75 witness, the pole coefficient left by the two
photon modes produces an integrated residue of order `d - 4`. -/
theorem isBigO_treePole_B75_residue (B : ℂ) :
    Asymptotics.IsBigO (𝓝 (4 : ℂ))
      (fun d => Complex.I * (Real.pi : ℂ) * ((1 / (d - 2) - 1 / 2) * B))
      (fun d => d - 4) := by
  refine Asymptotics.IsBigO.of_bound (‖Complex.I * (Real.pi : ℂ) * B‖ / 2) ?_
  filter_upwards [Metric.ball_mem_nhds (4 : ℂ) (show (0 : ℝ) < 1 by norm_num)] with d hd
  have hclose : ‖4 - d‖ < 1 := by
    rw [norm_sub_rev]
    simpa only [dist_eq_norm] using Metric.mem_ball.mp hd
  have htriangle : 2 ≤ ‖4 - d‖ + ‖d - 2‖ := by
    calc
      2 = ‖(4 - d) + (d - 2)‖ := by rw [show (4 - d) + (d - 2) = 2 by ring]; norm_num
      _ ≤ _ := norm_add_le _ _
  have hlarge : 1 ≤ ‖d - 2‖ := by linarith
  have hne : d - 2 ≠ 0 := by
    intro he
    norm_num [he] at hlarge
  have hsplit :
      Complex.I * (Real.pi : ℂ) * ((1 / (d - 2) - 1 / 2) * B) =
        (Complex.I * (Real.pi : ℂ) * B) * (-(d - 4) / (2 * (d - 2))) := by
    field_simp
    ring
  have hnorm : ‖2 * (d - 2)‖ = 2 * ‖d - 2‖ := by rw [norm_mul]; norm_num
  rw [hsplit, norm_mul, norm_div, norm_neg, hnorm]
  have hbound : ‖d - 4‖ / (2 * ‖d - 2‖) ≤ ‖d - 4‖ / 2 :=
    div_le_div_of_nonneg_left (norm_nonneg _) (by norm_num) (by linarith)
  calc
    _ ≤ ‖Complex.I * (Real.pi : ℂ) * B‖ * (‖d - 4‖ / 2) :=
      mul_le_mul_of_nonneg_left hbound (norm_nonneg _)
    _ = _ := by ring

end DISFact
