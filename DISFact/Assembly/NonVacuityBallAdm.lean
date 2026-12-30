import DISFact.Assembly.NonVacuityBall

/-!
# [P5.V.1.Ball4] Radial continuations of cut-off smooth profiles

A profile `S(T, w)` for `T < T₀`, `0` for `T ≥ T₀`, with `S` smooth and `S(T₀, ·) = 0`, satisfies the two conditions of
[P5.V.1.Ball3]. After the substitution `w = √(T₀ - t) v` the profile `Φ` is smooth in `t = r²` near `0`.
-/

namespace DISFact.DR

open Complex Filter Set Topology MeasureTheory Asymptotics
open scoped ContDiff

/-- **[P5.V.1.Ball4.a]** As [P5.V.1.S1.a1], with a smooth function in place of an analytic one near `0`. -/
theorem radialAdmissible_of_sq_smooth {f h h₀ : ℝ → ℂ} {B δ : ℝ} (hf : ∀ ρ, 0 < ρ → f ρ = h (ρ ^ 2))
    (hc : ContinuousOn h (Ioi 0)) (hB : ∀ t, B ≤ t → h t = 0) (hδ : 0 < δ) (hs : ContDiffOn ℝ ∞ h₀ (Icc 0 δ))
    (he : ∀ t ∈ Ioo 0 δ, h t = h₀ t) : Nonempty (RadialAdmissible f) := by
  set c : ℕ → ℂ := fun n => ((n.factorial : ℝ)⁻¹ : ℝ) • iteratedDerivWithin n h₀ (Icc 0 δ) 0 with hcd
  have hps : ∀ (N : ℕ) (ρ : ℝ), powerSum ((List.range (N + 1)).map fun n => (c n, ((2 * n : ℕ) : ℂ))) ρ =
      taylorWithinEval h₀ N (Icc 0 δ) 0 (ρ ^ 2) := by
    intro N ρ
    rw [taylor_within_apply]
    unfold powerSum
    rw [List.map_map, ← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
    refine Finset.sum_congr rfl fun n _ => ?_
    simp only [Function.comp_apply, cpow_natCast, hcd, real_smul, sub_zero]
    push_cast
    rw [← pow_mul]; ring
  have hir : ∀ N : ℕ, (fun ρ => f ρ - powerSum ((List.range (N + 1)).map fun n => (c n, ((2 * n : ℕ) : ℂ))) ρ)
      =O[𝓝[>] 0] fun ρ : ℝ => ρ ^ (N : ℝ) := by
    intro N
    obtain ⟨C, hC⟩ := exists_taylor_mean_remainder_bound (n := N) (hs.of_le (by exact_mod_cast le_top))
    refine IsBigO.of_bound |C| ?_
    have hm : 0 < min 1 δ := lt_min one_pos hδ
    filter_upwards [Ioo_mem_nhdsGT hm] with ρ hρ
    have h1 : ρ < 1 := hρ.2.trans_le (min_le_left _ _)
    have h2 : ρ < δ := hρ.2.trans_le (min_le_right _ _)
    have h3 : 0 < ρ ^ 2 := pow_pos hρ.1 2
    have h4 : ρ ^ 2 < δ := by nlinarith [hρ.1]
    rw [hf ρ hρ.1, he _ ⟨h3, h4⟩, hps, Real.rpow_natCast, Real.norm_of_nonneg (pow_nonneg hρ.1.le _)]
    refine (hC _ ⟨h3.le, h4.le⟩).trans ?_
    rw [sub_zero]
    refine mul_le_mul (le_abs_self C) ?_ (by positivity) (abs_nonneg C)
    rw [← pow_mul]
    exact pow_le_pow_of_le_one hρ.1.le h1.le (by omega)
  refine ⟨⟨?_, fun N => ⟨_, N, hir N⟩, fun N => le_rfl, fun N => ⟨[], N, ?_⟩, fun N => le_rfl⟩⟩
  · refine ContinuousOn.congr (f := fun ρ => h (ρ ^ 2)) ?_ fun ρ hρ => hf ρ hρ
    exact hc.comp (continuous_pow 2).continuousOn fun ρ hρ => pow_pos (mem_Ioi.1 hρ) 2
  · refine IsBigO.of_bound 0 ?_
    filter_upwards [eventually_ge_atTop (|B| + 1)] with ρ hρ
    have h1 : 0 < ρ := by linarith [abs_nonneg B]
    rw [hf ρ h1, hB _ (le_sq_of_abs (hρ.trans (le_abs_self ρ)))]
    simp [powerSum]

/-- **[P5.V.1.Ball4.d1]** A smooth profile cut off at `T₀`. -/
noncomputable def cutH (T₀ : ℝ) (S : ℝ × ℝ → ℂ) (T w : ℝ) : ℂ := if T₀ ≤ T then 0 else S (T, w)

variable {T₀ m : ℝ} {S : ℝ × ℝ → ℂ}

/-- **[P5.V.1.Ball4.b]** The cut-off profile is continuous if `S` vanishes at `T₀`. -/
theorem continuous_cutH (hS : Continuous S) (h0 : ∀ w, S (T₀, w) = 0) : Continuous fun q : ℝ × ℝ => cutH T₀ S q.1 q.2 := by
  unfold cutH
  exact Continuous.if_le continuous_const hS continuous_const continuous_fst fun q hq => by
    rw [show q = (T₀, q.2) from Prod.ext hq.symm rfl, h0]

/-- **[P5.V.1.Ball4.c]** The slices have radial continuations. -/
theorem adm_slice (hS : ContDiff ℝ ∞ S) (h0 : ∀ w, S (T₀, w) = 0) (b w : ℝ) :
    Nonempty (RadialAdmissible fun ρ : ℝ => cutH T₀ S (b + ρ ^ 2) w) := by
  have hc : Continuous fun t : ℝ => cutH T₀ S (b + t) w :=
    (continuous_cutH hS.continuous h0).comp (f := fun t : ℝ => (b + t, w)) (by fun_prop)
  have hz : ∀ t, T₀ - b ≤ t → cutH T₀ S (b + t) w = 0 := fun t ht => by
    unfold cutH; rw [ite_eq_left (by linarith)]
  rcases le_or_gt T₀ b with h | h
  · exact radialAdmissible_of_sq_smooth (h := fun t => cutH T₀ S (b + t) w) (h₀ := fun _ => 0) (δ := 1) (fun _ _ => rfl)
      hc.continuousOn hz one_pos contDiffOn_const fun t ht => hz t (by linarith [ht.1])
  · refine radialAdmissible_of_sq_smooth (h := fun t => cutH T₀ S (b + t) w) (h₀ := fun t => S (b + t, w)) (δ := T₀ - b)
      (fun _ _ => rfl) hc.continuousOn hz (by linarith) ?_ fun t ht => ?_
    · exact (hS.comp (f := fun t : ℝ => (b + t, w)) (by fun_prop)).contDiffOn
    · simp only [cutH]; rw [ite_eq_right (by linarith [ht.2])]

/-- **[P5.V.1.Ball4.e]** The integrand of the profile `Φ` is integrable. -/
theorem integrable_cutH (hS : Continuous S) (h0 : ∀ w, S (T₀, w) = 0) (r : ℝ) :
    Integrable fun w : ℝ => cutH T₀ S (w ^ 2 + r ^ 2) (m * w) := by
  have hc : Continuous fun w : ℝ => cutH T₀ S (w ^ 2 + r ^ 2) (m * w) :=
    (continuous_cutH hS h0).comp (f := fun w : ℝ => (w ^ 2 + r ^ 2, m * w)) (by fun_prop)
  refine (integrableOn_iff_integrable_of_support_subset (s := Icc (-(|T₀| + 1)) (|T₀| + 1)) fun w hw => ?_).1
    (hc.continuousOn.integrableOn_compact isCompact_Icc)
  by_contra h
  apply hw
  have : |T₀| + 1 ≤ |w| := by
    by_contra h2
    exact h (abs_le.1 (not_le.1 h2).le)
  simp only [cutH]
  rw [ite_eq_left (by nlinarith [le_sq_of_abs this, sq_nonneg r])]

set_option maxHeartbeats 1000000 in
/-- **[P5.V.1.Ball4.f]** The profile `Φ` has a radial continuation. -/
theorem adm_halfPhi (hS : ContDiff ℝ ∞ S) (h0 : ∀ w, S (T₀, w) = 0) (m : ℝ) :
    Nonempty (RadialAdmissible (halfPhi (cutH T₀ S) m)) := by
  set h : ℝ → ℂ := fun t => ∫ w : ℝ, cutH T₀ S (w ^ 2 + t) (m * w) with hh
  have hz : ∀ t, T₀ ≤ t → h t = 0 := fun t ht => by
    refine integral_eq_zero_of_ae (Eventually.of_forall fun w => ?_)
    simp only [cutH]
    rw [ite_eq_left (by nlinarith [sq_nonneg w])]; rfl
  set R := |T₀| + 1 with hR
  have hR0 : 0 < R := by positivity
  have hc : ContinuousOn h (Ioi 0) := by
    have h1 : Continuous fun t : ℝ => ∫ w in (-R)..R, cutH T₀ S (w ^ 2 + t) (m * w) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun t w : ℝ => cutH T₀ S (w ^ 2 + t) (m * w))
        ((continuous_cutH hS.continuous h0).comp (f := fun q : ℝ × ℝ => (q.2 ^ 2 + q.1, m * q.2)) (by fun_prop)) _ _
    refine h1.continuousOn.congr fun t ht => ?_
    simp only [hh]
    rw [intervalIntegral.integral_of_le (by linarith), setIntegral_eq_integral_of_forall_compl_eq_zero]
    intro w hw
    have : R ≤ |w| := by
      by_contra h2
      obtain ⟨h3, h4⟩ := abs_lt.1 (not_le.1 h2)
      exact hw ⟨h3, h4.le⟩
    simp only [cutH]
    rw [ite_eq_left (by nlinarith [le_sq_of_abs this, mem_Ioi.1 ht])]
  rcases le_or_gt T₀ 0 with hT | hT
  · exact radialAdmissible_of_sq_smooth (h := h) (h₀ := fun _ => 0) (δ := 1) (fun _ _ => rfl) hc hz one_pos
      contDiffOn_const fun t ht => hz t (hT.trans ht.1.le)
  refine radialAdmissible_of_sq_smooth (h := h) (h₀ := fun t => ((Real.sqrt (T₀ - t) : ℝ) : ℂ) *
    ∫ v in (-1 : ℝ)..1, S ((T₀ - t) * v ^ 2 + t, m * (Real.sqrt (T₀ - t) * v))) (δ := T₀ / 2) (fun _ _ => rfl) hc hz
    (by linarith) ?_ fun t ht => ?_
  · have hsq : ContDiffOn ℝ ∞ (fun t : ℝ => Real.sqrt (T₀ - t)) (Iio T₀) :=
      ContDiffOn.sqrt (contDiff_const.sub contDiff_id).contDiffOn fun t ht => (sub_pos.2 (mem_Iio.1 ht)).ne'
    have h1 : ContDiffOn ℝ ∞ (fun t : ℝ => ((Real.sqrt (T₀ - t) : ℝ) : ℂ)) (Iio T₀) :=
      ofRealCLM.contDiff.comp_contDiffOn hsq
    have hsub : Icc 0 (T₀ / 2) ⊆ Iio T₀ := fun t ht => mem_Iio.2 (by linarith [ht.2])
    refine (h1.mul ?_).mono hsub
    refine ContDiffOn.parametric_intervalIntegral (n := (⊤ : ℕ∞))
      (f := fun t v : ℝ => S ((T₀ - t) * v ^ 2 + t, m * (Real.sqrt (T₀ - t) * v))) isOpen_Iio ?_
    refine hS.comp_contDiffOn (f := fun q : ℝ × ℝ => ((T₀ - q.1) * q.2 ^ 2 + q.1, m * (Real.sqrt (T₀ - q.1) * q.2))) ?_
    have h2 : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => Real.sqrt (T₀ - q.1)) (Iio T₀ ×ˢ uIcc (-1) 1) :=
      hsq.comp contDiff_fst.contDiffOn fun q hq => hq.1
    refine ContDiffOn.prodMk ?_ (contDiffOn_const.mul (h2.mul contDiff_snd.contDiffOn))
    exact (((contDiff_const.sub contDiff_fst).mul (contDiff_snd.pow 2)).add contDiff_fst).contDiffOn
  · have hq : 0 < T₀ - t := by linarith [ht.2]
    set q := Real.sqrt (T₀ - t) with hqd
    have hq0 : 0 < q := Real.sqrt_pos.2 hq
    have hq2 : q ^ 2 = T₀ - t := Real.sq_sqrt hq.le
    have e1 : h t = ∫ w in (-q)..q, S (w ^ 2 + t, m * w) := by
      have hR : ∫ w in Ioc (-q) q, cutH T₀ S (w ^ 2 + t) (m * w) = h t := by
        refine setIntegral_eq_integral_of_forall_compl_eq_zero fun w hw => ?_
        have : q ≤ |w| := by
          by_contra h2
          obtain ⟨h3, h4⟩ := abs_lt.1 (not_le.1 h2)
          exact hw ⟨h3, h4.le⟩
        have h5 := pow_le_pow_left₀ hq0.le this 2
        rw [sq_abs] at h5
        simp only [cutH]
        rw [ite_eq_left (by linarith)]
      rw [intervalIntegral.integral_of_le (by linarith), ← hR]
      · refine setIntegral_congr_fun measurableSet_Ioc fun w hw => ?_
        unfold cutH
        split_ifs with h2
        · have h3 : w = q := by
            refine le_antisymm hw.2 ?_
            nlinarith [hw.1, hw.2]
          rw [h3, hq2, sub_add_cancel, h0]
        · rfl
    have e2 := intervalIntegral.smul_integral_comp_mul_left (a := -1) (b := 1) (fun w : ℝ => S (w ^ 2 + t, m * w)) q
    rw [mul_neg, mul_one] at e2
    rw [e1, ← e2, real_smul]
    congr 1
    refine intervalIntegral.integral_congr fun v _ => ?_
    rw [mul_pow, hq2]

/-- **[P5.V.1.Ball4] Both conditions of [P5.V.1.Ball3]** for a sum of two cut-off smooth profiles. -/
theorem adm_two {T₁ T₂ : ℝ} {S₁ S₂ : ℝ × ℝ → ℂ} (h1 : ContDiff ℝ ∞ S₁) (h2 : ContDiff ℝ ∞ S₂)
    (z1 : ∀ w, S₁ (T₁, w) = 0) (z2 : ∀ w, S₂ (T₂, w) = 0) {H : ℝ → ℝ → ℂ}
    (hH : ∀ T w, H T w = cutH T₁ S₁ T w + cutH T₂ S₂ T w) (a p : EuclideanSpace ℝ (Fin 2)) :
    (∀ v, Nonempty (RadialAdmissible (planeInt a p H v))) ∧ Nonempty (RadialAdmissible (halfPhi H ‖p‖)) := by
  constructor
  · intro v
    obtain ⟨A⟩ := adm_slice h1 z1 (‖v - a‖ ^ 2) (inner ℝ (v - a) p)
    obtain ⟨A'⟩ := adm_slice h2 z2 (‖v - a‖ ^ 2) (inner ℝ (v - a) p)
    exact ⟨(A.addSmul A' 1).congr fun r _ => by simp only [planeInt, hH, one_mul]⟩
  · obtain ⟨A⟩ := adm_halfPhi h1 z1 ‖p‖
    obtain ⟨A'⟩ := adm_halfPhi h2 z2 ‖p‖
    refine ⟨(A.addSmul A' 1).congr fun r _ => ?_⟩
    simp only [halfPhi, hH, one_mul]
    exact (integral_add (integrable_cutH h1.continuous z1 r) (integrable_cutH h2.continuous z2 r)).symm

end DISFact.DR
