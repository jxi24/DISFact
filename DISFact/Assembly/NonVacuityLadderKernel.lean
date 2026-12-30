import DISFact.Assembly.NonVacuityBallAdm
import DISFact.Assembly.NonVacuityStruckReal

/-!
# [P5.V.1.L6] The kernel of the exact ladder cut

With both cut lines on shell the uncut momentum is `r = c - q`, so all invariants depend only on `c⁺` and `c⁻`. For a target leg
with `k⁻ < 0` the virtuality satisfies `|r²| ≥ 2x |k⁻|` and `|r²| ≥ 2x |r⁻|`; so the kernel times `|k⁻|` is bounded,
uniformly in the regulator `η`. The witness density is `O(|k⁻|)`.
-/

namespace DISFact.NonVac

open Complex Filter Set Topology MeasureTheory _root_.DISFact.DR
open scoped ContDiff

/-! ### The kernel -/

/-- **[P5.V.1.L6.d1]** The virtuality `r²` of the uncut lines, `x = -q⁺`. -/
noncomputable def lkS (x qm cp cm : ℝ) : ℝ := -2 * (x * (qm - cm) + cp * qm)

/-- **[P5.V.1.L6.d2]** `r·c`. -/
noncomputable def lkD (x qm cp cm : ℝ) : ℝ := x * cm - qm * cp

/-- **[P5.V.1.L6.d3]** The numerator [P5.V.1.L2.d2] of the metric photon mode. -/
noncomputable def lkN1 (x qm cp cm : ℝ) : ℝ := 2 * lkD x qm cp cm * (cm - qm) - lkS x qm cp cm * cm

/-- **[P5.V.1.L6.d4]** The numerator [P5.V.1.L2.d3] of the momentum photon mode, `P = (Pp, Pm)`. -/
noncomputable def lkN2 (Pp Pm x qm cp cm : ℝ) : ℝ :=
  2 * (2 * (Pp * cm + Pm * cp) * (Pp * (cm - qm) + Pm * (cp + x)) - 2 * Pp * Pm * lkD x qm cp cm) * (cm - qm) -
    lkS x qm cp cm * (2 * (Pp * cm + Pm * cp) * Pm - 2 * Pp * Pm * cm)

/-- **[P5.V.1.L6.d5]** Numerators over the two propagators at `i0 = η`. -/
noncomputable def lker (α β : ℂ) (Pp Pm x qm η cp cm : ℝ) : ℂ :=
  (((lkS x qm cp cm ^ 2 + η ^ 2)⁻¹ : ℝ) : ℂ) * (α * (lkN1 x qm cp cm : ℂ) + β * (lkN2 Pp Pm x qm cp cm : ℂ))

variable {Pp Pm x qm η : ℝ} {α β : ℂ}

/-- **[P5.V.1.L6.a1]** The kernel is smooth in `c⁻` for `η > 0`. -/
theorem contDiff_lker (hη : 0 < η) (cp : ℝ) : ContDiff ℝ ∞ (lker α β Pp Pm x qm η cp) := by
  have h : ∀ cm, lkS x qm cp cm ^ 2 + η ^ 2 ≠ 0 := fun cm => by positivity
  have hS : ContDiff ℝ ∞ fun cm => lkS x qm cp cm := by unfold lkS; fun_prop
  have hD : ContDiff ℝ ∞ fun cm => lkD x qm cp cm := by unfold lkD; fun_prop
  have h1 : ContDiff ℝ ∞ fun cm => lkN1 x qm cp cm := by unfold lkN1; fun_prop
  have h2 : ContDiff ℝ ∞ fun cm => lkN2 Pp Pm x qm cp cm := by unfold lkN2; fun_prop
  have h3 : ContDiff ℝ ∞ fun cm => (lkS x qm cp cm ^ 2 + η ^ 2)⁻¹ := ((hS.pow 2).add contDiff_const).inv h
  exact (ofRealCLM.contDiff.comp h3).mul ((contDiff_const.mul (ofRealCLM.contDiff.comp h1)).add
    (contDiff_const.mul (ofRealCLM.contDiff.comp h2)))

/-- **[P5.V.1.L6.a2]** The lower bounds of the virtuality. -/
theorem lkS_bound (hx : 0 < x) (hq : 0 < qm) {cp cm u : ℝ} (h1 : 0 ≤ cp) (h3 : cm ≤ u + qm) (hu : u < 0) :
    2 * x * |u| ≤ |lkS x qm cp cm| ∧ 2 * x * (qm - cm) ≤ |lkS x qm cp cm| ∧ 0 < qm - cm := by
  have h4 : 0 < qm - cm := by linarith
  have h5 : 0 ≤ cp * qm := by positivity
  have h6 : 0 < x * (qm - cm) := by positivity
  have h7 : |lkS x qm cp cm| = 2 * (x * (qm - cm) + cp * qm) := by
    unfold lkS; rw [abs_of_neg (by linarith)]; ring
  rw [h7, abs_of_neg hu]
  exact ⟨by nlinarith, by linarith, h4⟩

set_option maxHeartbeats 1600000 in
/-- **[P5.V.1.L6.a] The kernel times `|k⁻|` is bounded**, uniformly in `η`. -/
theorem lker_bound (hx : 0 < x) (hq : 0 < qm) (α β : ℂ) (Pp Pm : ℝ) : ∃ C, 0 ≤ C ∧ ∀ η cp cm u : ℝ, 0 ≤ cp → cp ≤ 1 →
    0 ≤ cm → cm ≤ u + qm → u < 0 → ‖lker α β Pp Pm x qm η cp cm‖ * |u| ≤ C := by
  set d := x * qm + qm with hd
  set a1 := |Pp| * qm + |Pm| with ha1
  set a2 := |Pp| * qm + |Pm| * (1 + x) with ha2
  set e := 2 * a1 * a2 + 2 * |Pp| * |Pm| * d with he
  set g := 2 * a1 * |Pm| + 2 * |Pp| * |Pm| * qm with hg
  have d0 : 0 ≤ d := by positivity
  have a10 : 0 ≤ a1 := by positivity
  have a20 : 0 ≤ a2 := by positivity
  have e0 : 0 ≤ e := by positivity
  have g0 : 0 ≤ g := by positivity
  set C1 := d / x + qm with hC1
  set C2 := e / x + g with hC2
  have c10 : 0 ≤ C1 := by positivity
  have c20 : 0 ≤ C2 := by positivity
  refine ⟨(‖α‖ * C1 + ‖β‖ * C2) / (2 * x), by positivity, fun η cp cm u h1 h2 h3 h4 hu => ?_⟩
  obtain ⟨s1, s2, s3⟩ := lkS_bound hx hq h1 h4 hu
  set S := lkS x qm cp cm with hS
  have hu0 : 0 < |u| := abs_pos.2 hu.ne
  have hS0 : 0 < |S| := lt_of_lt_of_le (by positivity) s1
  have hcm : cm ≤ qm := by linarith
  have hD : |lkD x qm cp cm| ≤ d := by
    unfold lkD
    have b1 : x * cm ≤ x * qm := by gcongr
    have b2 : qm * cp ≤ qm := by nlinarith
    have b3 : 0 ≤ x * cm := by positivity
    have b4 : 0 ≤ qm * cp := by positivity
    rw [abs_le]; constructor <;> linarith
  have hrm : |cm - qm| = qm - cm := by rw [abs_sub_comm, abs_of_pos s3]
  have hrS : qm - cm ≤ |S| / (2 * x) := by rw [le_div_iff₀ (by positivity)]; linarith
  have hPc : |Pp * cm + Pm * cp| ≤ a1 := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg h3, abs_of_nonneg h1]
    have := mul_le_mul_of_nonneg_left hcm (abs_nonneg Pp)
    have := mul_le_mul_of_nonneg_left h2 (abs_nonneg Pm)
    linarith
  have hPr : |Pp * (cm - qm) + Pm * (cp + x)| ≤ a2 := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, hrm, abs_of_nonneg (by linarith : 0 ≤ cp + x)]
    have := mul_le_mul_of_nonneg_left (by linarith : qm - cm ≤ qm) (abs_nonneg Pp)
    have := mul_le_mul_of_nonneg_left (by linarith : cp + x ≤ 1 + x) (abs_nonneg Pm)
    linarith
  have hN1 : |lkN1 x qm cp cm| ≤ C1 * |S| := by
    unfold lkN1
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul, abs_mul, abs_two, hrm, ← hS, abs_of_nonneg h3]
    have b1 : 2 * |lkD x qm cp cm| * (qm - cm) ≤ 2 * d * (|S| / (2 * x)) :=
      mul_le_mul (by linarith) hrS s3.le (by positivity)
    have b2 : |S| * cm ≤ |S| * qm := by gcongr
    have b3 : 2 * d * (|S| / (2 * x)) = d / x * |S| := by field_simp
    have b4 : C1 * |S| = d / x * |S| + |S| * qm := by rw [hC1]; ring
    linarith
  have hE : |2 * (Pp * cm + Pm * cp) * (Pp * (cm - qm) + Pm * (cp + x)) - 2 * Pp * Pm * lkD x qm cp cm| ≤ e := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_two]
    have b1 := mul_le_mul hPc hPr (abs_nonneg _) a10
    have b2 := mul_le_mul_of_nonneg_left hD (by positivity : 0 ≤ 2 * |Pp| * |Pm|)
    have b3 : e = 2 * (a1 * a2) + 2 * |Pp| * |Pm| * d := by rw [he]; ring
    linarith
  have hF : |2 * (Pp * cm + Pm * cp) * Pm - 2 * Pp * Pm * cm| ≤ g := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_two, abs_of_nonneg h3]
    have b1 := mul_le_mul_of_nonneg_right hPc (abs_nonneg Pm)
    have b2 := mul_le_mul_of_nonneg_left hcm (by positivity : 0 ≤ 2 * |Pp| * |Pm|)
    have b3 : g = 2 * (a1 * |Pm|) + 2 * |Pp| * |Pm| * qm := by rw [hg]; ring
    linarith
  have hN2 : |lkN2 Pp Pm x qm cp cm| ≤ C2 * |S| := by
    unfold lkN2
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul, abs_mul, abs_two, hrm, ← hS]
    have b1 : 2 * |2 * (Pp * cm + Pm * cp) * (Pp * (cm - qm) + Pm * (cp + x)) - 2 * Pp * Pm * lkD x qm cp cm| * (qm - cm) ≤
        2 * e * (|S| / (2 * x)) := mul_le_mul (by linarith) hrS s3.le (by positivity)
    have b2 := mul_le_mul_of_nonneg_left hF (abs_nonneg S)
    have b3 : 2 * e * (|S| / (2 * x)) = e / x * |S| := by field_simp
    have b4 : C2 * |S| = e / x * |S| + |S| * g := by rw [hC2]; ring
    linarith
  have hnum : ‖α * (lkN1 x qm cp cm : ℂ) + β * (lkN2 Pp Pm x qm cp cm : ℂ)‖ ≤ (‖α‖ * C1 + ‖β‖ * C2) * |S| := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_real, norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    have b1 := mul_le_mul_of_nonneg_left hN1 (norm_nonneg α)
    have b2 := mul_le_mul_of_nonneg_left hN2 (norm_nonneg β)
    linarith
  have hinv : (S ^ 2 + η ^ 2)⁻¹ ≤ (|S| ^ 2)⁻¹ := by
    rw [sq_abs]
    exact inv_anti₀ (by rw [← sq_abs]; positivity) (by nlinarith [sq_nonneg η])
  unfold lker
  rw [← hS, norm_mul, norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  calc (S ^ 2 + η ^ 2)⁻¹ * ‖α * (lkN1 x qm cp cm : ℂ) + β * (lkN2 Pp Pm x qm cp cm : ℂ)‖ * |u|
      ≤ (|S| ^ 2)⁻¹ * ((‖α‖ * C1 + ‖β‖ * C2) * |S|) * (|S| / (2 * x)) := by
        have b1 : |u| ≤ |S| / (2 * x) := by rw [le_div_iff₀ (by positivity)]; linarith
        exact mul_le_mul (mul_le_mul hinv hnum (norm_nonneg _) (by positivity)) b1 hu0.le (by positivity)
    _ = (‖α‖ * C1 + ‖β‖ * C2) / (2 * x) := by field_simp

/-! ### The minus component of the cut quark -/

/-- **[P5.V.1.L6.d6]** `c⁻` at `y = l⁺/X`, `s = K²`, `m = |k_T|`; `w` is the rescaled relative transverse momentum along `k_T`. -/
noncomputable def lcm' (X m y s w : ℝ) : ℝ := ((1 - y) * m ^ 2 - 2 * Real.sqrt (y * (1 - y)) * m * w + y * s) / (2 * X)

/-- **[P5.V.1.L6.b]** `0 ≤ c⁻ ≤ K⁻`. -/
theorem lcm'_mem {X m y s w : ℝ} (hX : 0 < X) (h0 : 0 ≤ y) (h1 : y ≤ 1) (hw : w ^ 2 ≤ s) :
    0 ≤ lcm' X m y s w ∧ lcm' X m y s w ≤ (s + m ^ 2) / (2 * X) := by
  have h1' : 0 ≤ 1 - y := by linarith
  have ha := Real.sq_sqrt h0
  have hb := Real.sq_sqrt h1'
  have e : Real.sqrt (y * (1 - y)) = Real.sqrt y * Real.sqrt (1 - y) := Real.sqrt_mul h0 _
  set a := Real.sqrt y
  set b := Real.sqrt (1 - y)
  unfold lcm'
  rw [e]
  have k1 : 0 ≤ y * (s - w ^ 2) := mul_nonneg h0 (by linarith)
  have k2 : 0 ≤ (1 - y) * (s - w ^ 2) := mul_nonneg h1' (by linarith)
  constructor
  · refine div_nonneg ?_ (by linarith)
    have : (1 - y) * m ^ 2 - 2 * (a * b) * m * w + y * s = (b * m - a * w) ^ 2 + y * (s - w ^ 2) := by
      linear_combination -(m ^ 2) * hb - w ^ 2 * ha
    rw [this]; positivity
  · refine div_le_div_of_nonneg_right ?_ (by linarith)
    have : s + m ^ 2 - ((1 - y) * m ^ 2 - 2 * (a * b) * m * w + y * s) = (a * m + b * w) ^ 2 + (1 - y) * (s - w ^ 2) := by
      linear_combination -(m ^ 2) * ha - w ^ 2 * hb
    nlinarith [sq_nonneg (a * m + b * w)]

/-! ### The witness density in the transverse integral -/

/-- **[P5.V.1.L6.c1]** The profile of the witness as two cut-off smooth functions. -/
theorem edgeProf_split (u : ℝ) : edgeProf u = (if 0 ≤ u then 0 else u ^ 2 * Real.exp (2 * u)) +
    if -1 ≤ u then 0 else (1 - u ^ 2) * Real.exp (2 * u) := by
  unfold edgeProf spacelikeCutoff
  by_cases h : 0 ≤ u
  · rw [ite_eq_left h, ite_eq_left (by linarith), max_eq_left (by linarith), min_eq_right zero_le_one]; simp
  have h' := not_le.1 h
  rw [ite_eq_right h, max_eq_right (by linarith), abs_of_neg h', show -2 * -u = 2 * u by ring]
  by_cases h1 : -1 ≤ u
  · rw [ite_eq_left h1, min_eq_right (by linarith)]; ring
  · rw [ite_eq_right h1, min_eq_left (by linarith)]; ring

/-- **[P5.V.1.L6.c] The profile of the witness times a smooth kernel satisfies the conditions of [P5.V.1.Ball3].** Here
`k⁻ = a T + b` with `a > 0`, as for every two-particle cut. -/
theorem edge_ball {a b : ℝ} (ha : 0 < a) (c₀ : ℂ) {K : ℝ × ℝ → ℂ} (hK : ContDiff ℝ ∞ K) {H : ℝ → ℝ → ℂ}
    (hH : ∀ T w, H T w = c₀ * (edgeProf (a * T + b) : ℂ) * K (T, w)) (v₀ p : EuclideanSpace ℝ (Fin 2)) :
    (∃ B M, BallReg H ‖p‖ B M) ∧ (∀ v, Nonempty (RadialAdmissible (planeInt v₀ p H v))) ∧
      Nonempty (RadialAdmissible (halfPhi H ‖p‖)) := by
  have hcut : ∀ c T : ℝ, (c - b) / a ≤ T ↔ c ≤ a * T + b := fun c T => by
    rw [div_le_iff₀ ha]; constructor <;> intro h <;> linarith
  have hval : ∀ c : ℝ, a * ((c - b) / a) + b = c := fun c => by field_simp; ring
  have hu : ContDiff ℝ ∞ fun q : ℝ × ℝ => a * q.1 + b := by fun_prop
  have hexp : ContDiff ℝ ∞ fun q : ℝ × ℝ => Real.exp (2 * (a * q.1 + b)) := (contDiff_const.mul hu).exp
  constructor
  · have hc : Continuous fun q : ℝ × ℝ => H q.1 q.2 := by
      simp only [hH]
      exact (continuous_const.mul (continuous_ofReal.comp (edgeProf_props.2.2.2.comp (by fun_prop)))).mul hK.continuous
    set B := (0 - b) / a with hB
    have hz : ∀ T w, B ≤ T → H T w = 0 := fun T w h => by
      rw [hH, edgeProf_props.2.2.1 _ ((hcut 0 T).1 h)]; simp
    obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc :
      IsCompact (Icc (0 : ℝ) |B| ×ˢ Icc (-(‖p‖ ^ 2 * |B| + 1)) (‖p‖ ^ 2 * |B| + 1))).exists_bound_of_continuousOn hc.continuousOn
    refine ⟨B, max M 0, hc.measurable, hz, fun T w h0 h1 => ?_⟩
    rcases le_or_gt B T with h | h
    · rw [hz T w h, norm_zero]; exact le_max_right _ _
    · have h2 : T ≤ |B| := h.le.trans (le_abs_self B)
      have h3 : w ^ 2 ≤ ‖p‖ ^ 2 * |B| := h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
      have h4 : |w| ≤ ‖p‖ ^ 2 * |B| + 1 := by
        rw [← sq_abs] at h3
        nlinarith [abs_nonneg w, sq_nonneg (|w| - 1)]
      exact (hM (T, w) ⟨⟨h0, h2⟩, abs_le.1 h4⟩).trans (le_max_left _ _)
  · refine adm_two (T₁ := (0 - b) / a) (T₂ := (-1 - b) / a)
      (S₁ := fun q => c₀ * (((a * q.1 + b) ^ 2 * Real.exp (2 * (a * q.1 + b)) : ℝ) : ℂ) * K q)
      (S₂ := fun q => c₀ * (((1 - (a * q.1 + b) ^ 2) * Real.exp (2 * (a * q.1 + b)) : ℝ) : ℂ) * K q) ?_ ?_ ?_ ?_ (fun T w => ?_) v₀ p
    · exact (contDiff_const.mul (ofRealCLM.contDiff.comp ((hu.pow 2).mul hexp))).mul hK
    · exact (contDiff_const.mul (ofRealCLM.contDiff.comp ((contDiff_const.sub (hu.pow 2)).mul hexp))).mul hK
    · intro w; simp only [hval]; simp
    · intro w; simp only [hval]; norm_num
    · rw [hH, edgeProf_split]
      simp only [cutH, hcut]
      split_ifs <;> push_cast <;> ring

end DISFact.NonVac
