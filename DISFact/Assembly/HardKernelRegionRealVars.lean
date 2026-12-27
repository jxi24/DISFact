import DISFact.Assembly.HardKernelRegionReal
import DISFact.Assembly.HardKernelRegionRealRadial

/-!
# [P4.h13.reg.b, step 5] The change of variables of the real-emission region term

At fixed target momentum the region term is `∫ dl⁺ ∫ d^{2−2ε}l_T (π/l⁺)(π θ(q⁻ − l⁻)/(q⁻ − l⁻)) h(l⁺, l_T²) D(k̂⁺/P⁺)`
with `k̂⁺ = xP⁺ + l⁺ + l_T²/(2(q⁻ − l⁻))`. With `l_T² = 2 l⁺ q⁻ u` and `l⁺ = (1 − u)(ξ − x)P⁺` one has `k̂⁺ = ξP⁺`,
`l_T² = 2 q⁻ P⁺ (ξ − x) u (1 − u)`, and the integral is
`π^{1−ε}/Γ(1−ε) · 2π² P⁺ ∫_x^1 dξ ∫_0^1 du (l_T²)^{−ε} h D(ξ)`.
-/

namespace DISFact.RegionReal

open Complex Filter Set Topology MeasureTheory _root_.DISFact.GE

/-- **[P4.h13.reg.b.c1]** A scaling of the first variable that depends on the second one, with Fubini. -/
theorem integral_scale_fubini {G : ℝ → ℝ → ℂ} {c : ℝ → ℝ} {S : Set ℝ} (hS : MeasurableSet S)
    (hc : ∀ u ∈ S, 0 < c u) (hG : Measurable (Function.uncurry G))
    (hI : Integrable (fun p : ℝ × ℝ => (c p.2 : ℂ) * G (c p.2 * p.1) p.2)
      (((volume : Measure ℝ).restrict (Ioi 0)).prod (volume.restrict S))) :
    ∫ a in Ioi (0 : ℝ), ∫ u in S, G a u =
      ∫ y in Ioi (0 : ℝ), ∫ u in S, (c u : ℂ) * G (c u * y) u := by
  have hsub : ∀ u ∈ S, ∀ g : ℝ → ℂ, ∫ y in Ioi (0 : ℝ), (c u : ℂ) * g (c u * y) = ∫ a in Ioi (0 : ℝ), g a := by
    intro u hu g
    rw [integral_const_mul, integral_comp_mul_left_Ioi _ _ (hc u hu), mul_zero, real_smul, ← mul_assoc,
      ← ofReal_mul, mul_inv_cancel₀ (hc u hu).ne', ofReal_one, one_mul]
  have hsubR : ∀ u ∈ S, ∀ g : ℝ → ℂ, ∫ y in Ioi (0 : ℝ), ‖(c u : ℂ) * g (c u * y)‖ = ∫ a in Ioi (0 : ℝ), ‖g a‖ := by
    intro u hu g
    have h0 := hc u hu
    simp only [norm_mul, norm_real, Real.norm_of_nonneg h0.le]
    rw [integral_const_mul, integral_comp_mul_left_Ioi (fun a => ‖g a‖) _ h0, mul_zero, smul_eq_mul,
      ← mul_assoc, mul_inv_cancel₀ h0.ne', one_mul]
  have hI' := (integrable_prod_iff' hI.aestronglyMeasurable).1 hI
  have hGI : Integrable (Function.uncurry G)
      (((volume : Measure ℝ).restrict (Ioi 0)).prod (volume.restrict S)) := by
    refine (integrable_prod_iff' hG.aestronglyMeasurable).2 ⟨?_, ?_⟩
    · filter_upwards [hI'.1, ae_restrict_mem hS] with u hu huS
      have h0 := hc u huS
      have h1 : IntegrableOn (fun y : ℝ => G (c u * y) u) (Ioi 0) := by
        refine (Integrable.const_mul hu (c u : ℂ)⁻¹).congr (Eventually.of_forall fun y => ?_)
        dsimp only
        rw [inv_mul_cancel_left₀ (by exact_mod_cast h0.ne')]
      have := (integrableOn_Ioi_comp_mul_left_iff (fun a => G a u) 0 h0).1 h1
      rwa [mul_zero] at this
    · refine hI'.2.congr ?_
      filter_upwards [ae_restrict_mem hS] with u huS
      exact hsubR u huS fun a => G a u
  rw [integral_integral_swap hGI,
    integral_integral_swap (f := fun y u => (c u : ℂ) * G (c u * y) u) hI]
  exact setIntegral_congr_fun hS fun u hu => (hsub u hu fun a => G a u).symm

/-- **[P4.h13.reg.b.d2]** The integrand of the region term as a function of `t = l_T²`, at gluon plus momentum
`lp`; the density `D` is a function of the momentum fraction. -/
noncomputable def regionF (h : ℝ → ℝ → ℂ) (D : ℝ → ℂ) (P x qm lp : ℝ) : ℝ → ℂ := fun t =>
  (LF.cutFactor lp : ℂ) * ((LF.cutFactor (qm - gluonMinus lp t) : ℂ) *
    (h lp t * D (realPlus (-(x * P)) qm lp t / P)))

/-- **[P4.h13.reg.b.d3]** The gluon plus momentum at `(ξ, u)`. -/
noncomputable def lpOf (P x ξ u : ℝ) : ℝ := (1 - u) * P * (ξ - x)

/-- **[P4.h13.reg.b.d4]** `l_T²` at `(ξ, u)`; with `ξ = x/z` it is `ŝ u(1 − u)`. -/
noncomputable def ttOf (P x qm ξ u : ℝ) : ℝ := 2 * qm * P * (ξ - x) * (u * (1 - u))

/-- **[P4.h13.reg.b.d5]** The hard factor at `(ξ, u)` with the transverse measure. -/
noncomputable def hardAt (ε : ℂ) (h : ℝ → ℝ → ℂ) (P x qm ξ u : ℝ) : ℂ :=
  ((ttOf P x qm ξ u : ℝ) : ℂ) ^ (-ε) * h (lpOf P x ξ u) (ttOf P x qm ξ u)

section

variable {h : ℝ → ℝ → ℂ} {D : ℝ → ℂ} {P x qm : ℝ}

/-- **[P4.h13.reg.b.c2]** The kinematics: `k̂⁺ = ξP⁺` and the two cut factors. -/
theorem kin_at (hP : 0 < P) (hq : 0 < qm) {ξ u : ℝ} (hξ : x < ξ) (hu0 : 0 < u) (hu1 : u < 1) :
    0 < lpOf P x ξ u ∧ 0 < ttOf P x qm ξ u ∧ 2 * lpOf P x ξ u * qm * u = ttOf P x qm ξ u ∧
      qm - gluonMinus (lpOf P x ξ u) (ttOf P x qm ξ u) = qm * (1 - u) ∧
      realPlus (-(x * P)) qm (lpOf P x ξ u) (ttOf P x qm ξ u) / P = ξ := by
  have h1 : 0 < 1 - u := by linarith
  have h2 : 0 < ξ - x := by linarith
  have hl : 0 < lpOf P x ξ u := by unfold lpOf; positivity
  have e1 : qm - gluonMinus (lpOf P x ξ u) (ttOf P x qm ξ u) = qm * (1 - u) := by
    unfold gluonMinus ttOf lpOf; field_simp
  refine ⟨hl, by unfold ttOf; positivity, by unfold lpOf ttOf; ring, e1, ?_⟩
  unfold realPlus
  rw [e1]
  unfold ttOf lpOf
  field_simp
  ring

/-- **[P4.h13.reg.b.c3]** `k̂⁺/P⁺` for `l_T² = 2 l⁺ q⁻ u`. -/
theorem frac_of_lp (hP : 0 < P) (hq : 0 < qm) {lp u : ℝ} (hl : 0 < lp) (hu1 : u < 1) :
    qm - gluonMinus lp (2 * lp * qm * u) = qm * (1 - u) ∧
      realPlus (-(x * P)) qm lp (2 * lp * qm * u) / P = x + lp / ((1 - u) * P) := by
  have h1 : 0 < 1 - u := by linarith
  have e1 : qm - gluonMinus lp (2 * lp * qm * u) = qm * (1 - u) := by
    unfold gluonMinus; field_simp
  refine ⟨e1, ?_⟩
  unfold realPlus
  rw [e1]
  field_simp
  ring

/-- **[P4.h13.reg.b.c4]** The integrand vanishes for `l_T² ≥ 2 l⁺ q⁻`. -/
theorem regionF_eq_zero {lp t : ℝ} (hl : 0 < lp) (ht : 2 * lp * qm ≤ t) : regionF h D P x qm lp t = 0 := by
  have : ¬ 0 < qm - gluonMinus lp t := by
    unfold gluonMinus
    rw [not_lt, sub_nonpos, le_div_iff₀ (by positivity)]; linarith
  unfold regionF LF.cutFactor
  rw [ite_eq_right this]; simp

/-- **[P4.h13.reg.b.c5]** The integrand is bounded at fixed `l⁺` if `h` and `D` are bounded on the support. -/
theorem norm_regionF_le (hP : 0 < P) (hq : 0 < qm) (hx : x < 1) (hD0 : ∀ ξ, 1 < ξ → D ξ = 0) {lp Mh Md : ℝ}
    (hl : 0 < lp) (hMh : 0 ≤ Mh) (hMd : 0 ≤ Md)
    (hh : ∀ t, 0 < t → t < 2 * lp * qm → realPlus (-(x * P)) qm lp t ≤ P → ‖h lp t‖ ≤ Mh)
    (hDb : ∀ ξ ∈ Ioc x 1, ‖D ξ‖ ≤ Md) {t : ℝ} (ht : 0 < t) :
    ‖regionF h D P x qm lp t‖ ≤ Real.pi / lp * (Real.pi * ((1 - x) * P) / (qm * lp) * (Mh * Md)) := by
  have hx' : 0 < 1 - x := by linarith
  have hπ := Real.pi_pos
  have hR : 0 ≤ Real.pi / lp * (Real.pi * ((1 - x) * P) / (qm * lp) * (Mh * Md)) := by positivity
  by_cases h2 : 2 * lp * qm ≤ t
  · rwa [regionF_eq_zero hl h2, norm_zero]
  · have hb : 0 < 2 * lp * qm := by positivity
    have hu1 : t / (2 * lp * qm) < 1 := (div_lt_one hb).2 (not_le.1 h2)
    have hu0 : 0 < t / (2 * lp * qm) := by positivity
    have e : 2 * lp * qm * (t / (2 * lp * qm)) = t := by field_simp
    obtain ⟨e1, e2⟩ := frac_of_lp (x := x) hP hq hl hu1
    rw [e] at e1 e2
    set u := t / (2 * lp * qm)
    have h1 : 0 < 1 - u := by linarith
    by_cases hξ : 1 < x + lp / ((1 - u) * P)
    · unfold regionF
      rw [e2, hD0 _ hξ]
      simpa using hR
    · have hle : lp / ((1 - u) * P) ≤ 1 - x := by linarith
      have hpos : 0 < lp / ((1 - u) * P) := by positivity
      have hrp : realPlus (-(x * P)) qm lp t ≤ P := by
        rw [← div_le_one hP, e2]; linarith
      unfold regionF
      rw [e2, e1, norm_mul, norm_mul, norm_mul, norm_real, norm_real,
        Real.norm_of_nonneg (LF.cutFactor_nonneg _), Real.norm_of_nonneg (LF.cutFactor_nonneg _),
        LF.cutFactor, LF.cutFactor, ite_eq_left hl, ite_eq_left (mul_pos hq h1)]
      have h3 : Real.pi / (qm * (1 - u)) ≤ Real.pi * ((1 - x) * P) / (qm * lp) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        rw [div_le_iff₀ (by positivity)] at hle
        nlinarith [mul_le_mul_of_nonneg_left hle (mul_pos hπ hq).le]
      gcongr
      · exact hh t ht (not_le.1 h2) hrp
      · exact hDb _ ⟨by linarith, not_lt.1 hξ⟩

/-- **[P4.h13.reg.b.d6]** The majorant in `(ξ, u)`. -/
noncomputable def hardMaj (ε : ℂ) (P x qm Mh : ℝ) (p : ℝ × ℝ) : ℝ :=
  (2 * qm * P) ^ (-ε.re) * Mh * ((p.1 - x) ^ (-ε.re - 1) * p.2 ^ (-ε.re - 1))

/-- **[P4.h13.reg.b.c6]** The majorant is integrable for `Re ε < 0`. -/
theorem integrable_hardMaj (hx : x < 1) {ε : ℂ} (hε : ε.re < 0) (P qm Mh : ℝ) :
    Integrable (hardMaj ε P x qm Mh) ((volume.restrict (Ioo x 1)).prod (volume.restrict (Ioo 0 1))) := by
  have h1 : IntegrableOn (fun u : ℝ => u ^ (-ε.re - 1)) (Ioo 0 1) :=
    (intervalIntegral.integrableOn_Ioo_rpow_iff one_pos).2 (by linarith)
  have h2 : IntegrableOn (fun u : ℝ => (u - x) ^ (-ε.re - 1)) (Ioo x 1) := by
    have h3 := (integrable_indicator_iff measurableSet_Ioo).2
      ((intervalIntegral.integrableOn_Ioo_rpow_iff (sub_pos.2 hx) (s := -ε.re - 1)).2 (by linarith))
    refine (integrable_indicator_iff measurableSet_Ioo).1 ((h3.comp_sub_right x).congr
      (Eventually.of_forall fun u => ?_))
    simp only [indicator, mem_Ioo, sub_pos, sub_lt_sub_iff_right]
  exact (h2.mul_prod h1).const_mul _

/-- **[P4.h13.reg.b.c7]** The hard factor is below the majorant. -/
theorem norm_hardAt_le (hP : 0 < P) (hq : 0 < qm) {ε : ℂ} (hε : ε.re < 0) {Mh ξ u : ℝ}
    (hb : ‖h (lpOf P x ξ u) (ttOf P x qm ξ u)‖ ≤ Mh / ((ξ - x) * u)) (hξ : x < ξ) (hu0 : 0 < u) (hu1 : u < 1) :
    ‖hardAt ε h P x qm ξ u‖ ≤ hardMaj ε P x qm Mh (ξ, u) := by
  obtain ⟨-, ht, -, -, -⟩ := kin_at hP hq hξ hu0 hu1
  have h2 : 0 < ξ - x := by linarith
  have h1 : 0 < 1 - u := by linarith
  have hM : 0 ≤ Mh / ((ξ - x) * u) := (norm_nonneg _).trans hb
  have h3 : ttOf P x qm ξ u ^ (-ε.re) ≤ (2 * qm * P * (ξ - x) * u) ^ (-ε.re) := by
    refine Real.rpow_le_rpow ht.le ?_ (by linarith)
    unfold ttOf
    exact mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
  unfold hardAt hardMaj
  rw [norm_mul, norm_cpow_eq_rpow_re_of_pos ht, neg_re]
  refine (mul_le_mul h3 hb (norm_nonneg _) (by positivity)).trans (le_of_eq ?_)
  rw [Real.mul_rpow (by positivity) hu0.le, Real.mul_rpow (by positivity) h2.le, Real.rpow_sub_one h2.ne',
    Real.rpow_sub_one hu0.ne']
  field_simp

/-- **[P4.h13.reg.b.c8]** Measurability of the region integrand. -/
theorem measurable_regionF (hh : Measurable (Function.uncurry h)) (hD : Measurable D) :
    Measurable (Function.uncurry fun lp t => regionF h D P x qm lp t) := by
  have hc : Measurable LF.cutFactor := by
    unfold LF.cutFactor
    exact Measurable.ite measurableSet_Ioi (measurable_const.div measurable_id) measurable_const
  have hg : Measurable fun p : ℝ × ℝ => gluonMinus p.1 p.2 := by
    unfold gluonMinus; fun_prop
  have hr : Measurable fun p : ℝ × ℝ => realPlus (-(x * P)) qm p.1 p.2 := by
    unfold realPlus; fun_prop
  exact (measurable_ofReal.comp (hc.comp measurable_fst)).mul
    ((measurable_ofReal.comp (hc.comp (measurable_const.sub hg))).mul (hh.mul (hD.comp (hr.div_const _))))

/-- **[P4.h13.reg.b.c8a]** Measurability of the hard factor in `(ξ, u)`. -/
theorem measurable_hardAt (hh : Measurable (Function.uncurry h)) (ε : ℂ) :
    Measurable fun p : ℝ × ℝ => hardAt ε h P x qm p.1 p.2 := by
  have m1 : Measurable fun p : ℝ × ℝ => lpOf P x p.1 p.2 := by unfold lpOf; fun_prop
  have m2 : Measurable fun p : ℝ × ℝ => ttOf P x qm p.1 p.2 := by unfold ttOf; fun_prop
  have m3 : Measurable fun p : ℝ × ℝ => ((ttOf P x qm p.1 p.2 : ℝ) : ℂ) ^ (-ε) :=
    (measurable_ofReal.comp m2).pow_const _
  have m4 : Measurable fun p : ℝ × ℝ => h (lpOf P x p.1 p.2) (ttOf P x qm p.1 p.2) := hh.comp (m1.prodMk m2)
  unfold hardAt
  exact m3.mul m4

/-- **[P4.h13.reg.b.c8b]** Measurability in `(l⁺, u)`. -/
theorem measurable_scaled (hh : Measurable (Function.uncurry h)) (hD : Measurable D) (ε : ℂ) :
    Measurable (Function.uncurry fun lp u => ((2 * lp * qm : ℝ) : ℂ) * (((2 * lp * qm * u : ℝ) : ℂ) ^ (-ε) *
      regionF h D P x qm lp (2 * lp * qm * u))) := by
  have m1 : Measurable fun p : ℝ × ℝ => 2 * p.1 * qm := by fun_prop
  have m2 : Measurable fun p : ℝ × ℝ => 2 * p.1 * qm * p.2 := by fun_prop
  have m3 : Measurable fun p : ℝ × ℝ => ((2 * p.1 * qm : ℝ) : ℂ) := measurable_ofReal.comp m1
  have m4 : Measurable fun p : ℝ × ℝ => ((2 * p.1 * qm * p.2 : ℝ) : ℂ) ^ (-ε) :=
    (measurable_ofReal.comp m2).pow_const _
  have m0 := measurable_regionF (P := P) (x := x) (qm := qm) hh hD
  generalize regionF h D P x qm = F at m0 ⊢
  have m5 : Measurable fun p : ℝ × ℝ => F p.1 (2 * p.1 * qm * p.2) := m0.comp (measurable_fst.prodMk m2)
  have m6 := m3.mul (m4.mul m5)
  exact m6

/-- **[P4.h13.reg.b.c9]** The scaled integrand at `(ξ, u)`. -/
theorem scaled_eq (hP : 0 < P) (hq : 0 < qm) (ε : ℂ) {y u : ℝ} (hy : 0 < y) (hu0 : 0 < u) (hu1 : u < 1) :
    (((1 - u) * P : ℝ) : ℂ) * (((2 * ((1 - u) * P * y) * qm : ℝ) : ℂ) *
      (((2 * ((1 - u) * P * y) * qm * u : ℝ) : ℂ) ^ (-ε) *
        regionF h D P x qm ((1 - u) * P * y) (2 * ((1 - u) * P * y) * qm * u))) =
      2 * Real.pi ^ 2 * P * (hardAt ε h P x qm (x + y) u * D (x + y)) := by
  obtain ⟨hl, ht, e1, e2, e3⟩ := kin_at (x := x) (ξ := x + y) hP hq (by linarith) hu0 hu1
  have h1 : 0 < 1 - u := by linarith
  have e4 : (1 - u) * P * y = lpOf P x (x + y) u := by unfold lpOf; ring
  rw [e4, e1]
  unfold regionF hardAt
  rw [e2, e3, LF.cutFactor, LF.cutFactor, ite_eq_left hl, ite_eq_left (mul_pos hq h1)]
  have a1 : ((lpOf P x (x + y) u : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hl.ne'
  have a2 : (qm : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have a3 : (1 - (u : ℂ)) ≠ 0 := by exact_mod_cast h1.ne'
  push_cast
  field_simp

set_option maxHeartbeats 1000000 in
/-- **[P4.h13.reg.b.c] The change of variables** at fixed target momentum and `i0 = η`, `Re ε < 0`. -/
theorem integral_region (hP : 0 < P) (hq : 0 < qm) (hx : x < 1) {ε : ℂ} (hε : ε.re < 0)
    (hh : Measurable (Function.uncurry h)) (hD : Measurable D) (hD0 : ∀ ξ, 1 < ξ → D ξ = 0) {Mh Md : ℝ}
    (hDb : ∀ ξ ∈ Ioc x 1, ‖D ξ‖ ≤ Md)
    (hb : ∀ ξ ∈ Ioo x 1, ∀ u ∈ Ioo (0 : ℝ) 1, ‖h (lpOf P x ξ u) (ttOf P x qm ξ u)‖ ≤ Mh / ((ξ - x) * u)) :
    ∫ lp in Ioi (0 : ℝ), ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (-ε) * regionF h D P x qm lp t =
      2 * Real.pi ^ 2 * P * ∫ ξ in Ioo x 1, ∫ u in Ioo (0 : ℝ) 1, hardAt ε h P x qm ξ u * D ξ := by
  have hx' : 0 < 1 - x := by linarith
  have hMd : 0 ≤ Md := (norm_nonneg _).trans (hDb 1 ⟨hx, le_rfl⟩)
  set G : ℝ → ℝ → ℂ := fun lp u => ((2 * lp * qm : ℝ) : ℂ) * (((2 * lp * qm * u : ℝ) : ℂ) ^ (-ε) *
    regionF h D P x qm lp (2 * lp * qm * u)) with hG
  have hin : ∀ lp ∈ Ioi (0 : ℝ), ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (-ε) * regionF h D P x qm lp t =
      ∫ u in Ioo (0 : ℝ) 1, G lp u := by
    intro lp hlp
    have hl : (0 : ℝ) < lp := hlp
    have hc : 0 < 2 * lp * qm := by positivity
    have h1 := integral_comp_mul_left_Ioi (fun t : ℝ => (t : ℂ) ^ (-ε) * regionF h D P x qm lp t) 0 hc
    rw [mul_zero, real_smul] at h1
    rw [← setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi (s := Ioo (0 : ℝ) 1)
      (t := Ioi 0) (fun u hu => hu.1) (f := G lp), hG]
    · dsimp only
      rw [integral_const_mul, h1, ← mul_assoc, ← ofReal_mul, mul_inv_cancel₀ hc.ne', ofReal_one, one_mul]
    · rintro u ⟨hu, hu'⟩
      have hu1 : 1 ≤ u := by
        by_contra hh; exact hu' ⟨hu, not_le.1 hh⟩
      rw [hG]
      dsimp only
      rw [regionF_eq_zero hl (by nlinarith), mul_zero, mul_zero]
  rw [setIntegral_congr_fun measurableSet_Ioi hin]
  have hGm : Measurable (Function.uncurry G) := measurable_scaled hh hD ε
  -- the scaled integrand is the target integrand, a.e.
  set Φ : ℝ × ℝ → ℂ := fun p => 2 * Real.pi ^ 2 * P * (hardAt ε h P x qm p.1 p.2 * D p.1) with hΦ
  have hsc : ∀ y ∈ Ioi (0 : ℝ), ∀ u ∈ Ioo (0 : ℝ) 1,
      (((1 - u) * P : ℝ) : ℂ) * G ((1 - u) * P * y) u = Φ (x + y, u) := fun y hy u hu =>
    scaled_eq hP hq ε hy hu.1 hu.2
  have hΦm : Measurable Φ := by
    have m1 : Measurable fun p : ℝ × ℝ => D p.1 := hD.comp measurable_fst
    exact ((measurable_hardAt hh ε).mul m1).const_mul _
  have hΦI : Integrable (fun p : ℝ × ℝ => Φ (x + p.1, p.2))
      (((volume : Measure ℝ).restrict (Ioi 0)).prod (volume.restrict (Ioo 0 1))) := by
    have h1 : IntegrableOn (fun u : ℝ => u ^ (-ε.re - 1)) (Ioo 0 1) :=
      (intervalIntegral.integrableOn_Ioo_rpow_iff one_pos).2 (by linarith)
    have h2 : Integrable ((Ioo 0 (1 - x)).indicator fun y : ℝ => y ^ (-ε.re - 1))
        ((volume : Measure ℝ).restrict (Ioi 0)) :=
      ((integrable_indicator_iff measurableSet_Ioo).2
        ((intervalIntegral.integrableOn_Ioo_rpow_iff hx').2 (by linarith))).integrableOn
    refine ((h2.mul_prod h1).const_mul (2 * Real.pi ^ 2 * P * ((2 * qm * P) ^ (-ε.re) * Mh * Md))).mono'
      (hΦm.comp ((measurable_const.add measurable_fst).prodMk measurable_snd)).aestronglyMeasurable ?_
    have hne : ∀ᵐ p : ℝ × ℝ ∂((volume : Measure ℝ).restrict (Ioi 0)).prod (volume.restrict (Ioo 0 1)),
        p.1 ≠ 1 - x := by
      refine Measure.quasiMeasurePreserving_fst.ae (p := fun y : ℝ => y ≠ 1 - x) ?_
      exact ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.1 (measure_singleton (1 - x)))
    have hmem : ∀ᵐ p : ℝ × ℝ ∂((volume : Measure ℝ).restrict (Ioi 0)).prod (volume.restrict (Ioo 0 1)),
        p ∈ Ioi (0 : ℝ) ×ˢ Ioo (0 : ℝ) 1 := by
      rw [Measure.prod_restrict]
      exact ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioo)
    filter_upwards [hne, hmem] with p hp1 hp2
    obtain ⟨hy, hu⟩ := hp2
    have hy0 : (0 : ℝ) < p.1 := hy
    by_cases hlt : p.1 < 1 - x
    · rw [indicator_of_mem (show p.1 ∈ Ioo 0 (1 - x) from ⟨hy0, hlt⟩)]
      have h3 := norm_hardAt_le hP hq hε (hb (x + p.1) ⟨by linarith, by linarith⟩ p.2 hu) (by linarith) hu.1 hu.2
      have h4 := hDb (x + p.1) ⟨by linarith, by linarith⟩
      have e : ‖(2 * Real.pi ^ 2 * P : ℂ)‖ = 2 * Real.pi ^ 2 * P := by
        rw [show (2 * Real.pi ^ 2 * P : ℂ) = ((2 * Real.pi ^ 2 * P : ℝ) : ℂ) by push_cast; ring, norm_real,
          Real.norm_of_nonneg (by positivity)]
      simp only [hΦ]
      rw [norm_mul (2 * Real.pi ^ 2 * P : ℂ), norm_mul (hardAt _ _ _ _ _ _ _), e]
      calc _ ≤ 2 * Real.pi ^ 2 * P * (hardMaj ε P x qm Mh (x + p.1, p.2) * Md) := by
            have := (norm_nonneg _).trans h3
            gcongr
        _ = _ := by unfold hardMaj; simp only [add_sub_cancel_left]; ring
    · have : 1 < x + p.1 := by
        rcases lt_or_eq_of_le (not_lt.1 hlt) with h5 | h5
        · linarith
        · exact absurd h5.symm hp1
      simp only [hΦ]
      rw [hD0 _ this, indicator_of_notMem (show p.1 ∉ Ioo 0 (1 - x) from fun h => hlt h.2)]
      simp
  rw [integral_scale_fubini (c := fun u => (1 - u) * P) measurableSet_Ioo
    (fun u hu => mul_pos (by linarith [hu.2]) hP) hGm]
  · have e1 : ∫ y in Ioi (0 : ℝ), ∫ u in Ioo (0 : ℝ) 1, (((1 - u) * P : ℝ) : ℂ) * G ((1 - u) * P * y) u =
        ∫ y in Ioi (0 : ℝ), ∫ u in Ioo (0 : ℝ) 1, Φ (x + y, u) :=
      setIntegral_congr_fun measurableSet_Ioi fun y hy =>
        setIntegral_congr_fun measurableSet_Ioo fun u hu => hsc y hy u hu
    rw [e1, ← integral_const_mul]
    have e2 : ∫ y in Ioi (0 : ℝ), ∫ u in Ioo (0 : ℝ) 1, Φ (x + y, u) =
        ∫ ξ in Ioi x, ∫ u in Ioo (0 : ℝ) 1, Φ (ξ, u) := by
      rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi,
        ← integral_add_left_eq_self (μ := volume)
          ((Ioi x).indicator fun ξ => ∫ u in Ioo (0 : ℝ) 1, Φ (ξ, u)) x]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      simp only [indicator, mem_Ioi, lt_add_iff_pos_right]
    rw [e2]
    refine (setIntegral_eq_of_subset_of_ae_sdiff_eq_zero measurableSet_Ioi.nullMeasurableSet
      (s := Ioo x 1) (t := Ioi x) (fun ξ hξ => hξ.1) ?_).trans ?_
    · have : ∀ᵐ ξ : ℝ, ξ ≠ 1 := measure_eq_zero_iff_ae_notMem.1 (measure_singleton (1 : ℝ))
      filter_upwards [this] with ξ h1 h2
      have h3 : 1 < ξ := by
        rcases lt_trichotomy ξ 1 with h | h | h
        · exact absurd ⟨h2.1, h⟩ h2.2
        · exact absurd h h1
        · exact h
      simp only [hΦ, hD0 ξ h3, mul_zero, integral_zero]
    · refine setIntegral_congr_fun measurableSet_Ioo fun ξ _ => ?_
      simp only [hΦ]
      rw [integral_const_mul]
  · refine hΦI.congr ?_
    have hmem : ∀ᵐ p : ℝ × ℝ ∂((volume : Measure ℝ).restrict (Ioi 0)).prod (volume.restrict (Ioo 0 1)),
        p ∈ Ioi (0 : ℝ) ×ˢ Ioo (0 : ℝ) 1 := by
      rw [Measure.prod_restrict]
      exact ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioo)
    filter_upwards [hmem] with p hp
    exact (hsc p.1 hp.1 p.2 hp.2).symm

end

end DISFact.RegionReal
