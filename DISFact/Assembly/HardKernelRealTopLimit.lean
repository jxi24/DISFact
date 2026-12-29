import DISFact.Assembly.OrderTwoLadderFubini
import DISFact.Assembly.OrderTwoLadderAmp
import DISFact.Assembly.OrderTwoLadderReduce
import DISFact.Assembly.HardKernelRealTopForms

/-!
# [P4.h13.reg.c.u] The common integral of `T_{T,x} Γ` and of the quark–Wilson line PDF graph

One uncut quark line `S = k − l`, `S⁺ = X`, and one eikonal propagator. The continued transverse integral is a tadpole at fixed
target leg; the integral over `k⁻` commutes with it ([P4.h11.c3.e3]). For `Re ε < 0` the rest is dominated by
`(l⁺)^{−1−Re ε}` times an integrable function of `(k⁻, k_T)`, so both orders of integration agree and the limit `η → 0⁺` does not
depend on the ratio of the two `i0`.
-/

namespace DISFact.RegionReal

open Complex MeasureTheory Set Filter Topology _root_.DISFact.DR _root_.DISFact.OrderTwo _root_.DISFact.HardKernelReal

/-- **[P4.h13.reg.c.u.d1]** The sign of `i0` on the side `b`. -/
noncomputable def sgR (b : Bool) : ℝ := if b then 1 else -1

/-- **[P4.h13.reg.c.u.h1]** Its size. -/
theorem abs_sgR (b : Bool) : |sgR b| = 1 := by cases b <;> simp [sgR]

/-- **[P4.h13.reg.c.u.d2] The integrand** at the target leg `(p, m, k_T)` and the quark's transverse momentum `(v, ρ)`: quark line on
the side `b` at `η`, eikonal propagator on the other side at `η'`. -/
noncomputable def wilKer (b : Bool) (X η η' : ℝ) (B : ℝ → LF.Momentum → ℂ) (p m : ℝ) (kT v : EuclideanSpace ℝ (Fin 2)) (ρ : ℝ) : ℂ :=
  (LF.cutFactor (p - X) : ℂ) * Model.SM.eikonalProp (!b) (p - X) η' * (2 * X) * B p (m, kT) *
    (Model.SM.feynmanDenom b ((ladVirt X p m kT v ρ : ℝ) : ℂ) η)⁻¹

/-- **[P4.h13.reg.c.u.d3]** The factor in front of the tadpole. -/
noncomputable def wilWt (b : Bool) (X η' : ℝ) (p : ℝ) : ℂ :=
  (LF.cutFactor (p - X) : ℂ) * Model.SM.eikonalProp (!b) (p - X) η' * (2 * X) * -((1 - X / p : ℝ) : ℂ)

/-- **[P4.h13.reg.c.u.d4]** The integrand after the transverse integral. -/
noncomputable def wilPhi (b : Bool) (X η η' : ℝ) (ε : ℂ) (B : ℝ → LF.Momentum → ℂ) (p : ℝ) (y : LF.Momentum) : ℂ :=
  (Real.pi : ℂ) ^ (1 - ε) * Gamma ε * (wilWt b X η' p * B p y * ladMass X η (sgR b) p y ^ (-ε))

variable {b : Bool} {σ₀ X P η η' : ℝ} {B : ℝ → LF.Momentum → ℂ}

/-- **[P4.h13.reg.c.u.h2]** Below the threshold everything vanishes. -/
theorem wil_of_le {p : ℝ} (hp : p ≤ X) : (∀ m kT v ρ, wilKer b X η η' B p m kT v ρ = 0) ∧ wilWt b X η' p = 0 ∧
    ∀ ε y, wilPhi b X η η' ε B p y = 0 := by
  have h : LF.cutFactor (p - X) = 0 := ite_eq_right (by linarith)
  have h2 : wilWt b X η' p = 0 := by simp [wilWt, h]
  exact ⟨fun m kT v ρ => by simp [wilKer, h], h2, fun ε y => by simp [wilPhi, h2]⟩

/-- **[P4.h13.reg.c.u.h3]** The integrand as one propagator in `w = v − z k_T`. -/
theorem wilKer_eq {p : ℝ} (hX : 0 < X) (hp : X < p) (m : ℝ) (kT v : EuclideanSpace ℝ (Fin 2)) (ρ : ℝ) {W : ℝ}
    (hW : W = ‖v - (X / p) • kT‖ ^ 2 + ρ ^ 2) :
    wilKer b X η η' B p m kT v ρ = wilWt b X η' p * B p (m, kT) / (((W : ℝ) : ℂ) + ladMass X η (sgR b) p (m, kT)) := by
  have hp0 : 0 < p := hX.trans hp
  have ht : 0 < 1 - X / p := by rw [sub_pos, div_lt_one hp0]; exact hp
  have htc : ((1 - X / p : ℝ) : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have hS := ladVirt_eq hX hp m kT v ρ
  rw [← hW] at hS
  have hS' : ((ladVirt X p m kT v ρ : ℝ) : ℂ) * ((1 - X / p : ℝ) : ℂ) =
      -((W : ℂ) + ((1 - X / p : ℝ) : ℂ) * ((X / p * ‖kT‖ ^ 2 - 2 * X * m : ℝ) : ℂ)) := by exact_mod_cast hS
  have e1 : ((W : ℝ) : ℂ) + ladMass X η (sgR b) p (m, kT) =
      -(((1 - X / p : ℝ) : ℂ) * Model.SM.feynmanDenom b ((ladVirt X p m kT v ρ : ℝ) : ℂ) η) := by
    rw [feynmanDenom_sgI]
    cases b <;> simp only [sgI, sgR, ladMass, Bool.false_eq_true, ↓reduceIte] <;> push_cast at hS' ⊢ <;> linear_combination hS'
  have key : ∀ a F c : ℂ, c ≠ 0 → a * F⁻¹ = a * -c / -(c * F) := fun a F c hc => by
    rw [mul_neg, neg_div_neg_eq, mul_comm a c, mul_div_mul_left _ _ hc, div_eq_mul_inv]
  rw [e1]
  unfold wilKer wilWt
  exact (key _ _ _ htc).trans (by ring)

/-- **[P4.h13.reg.c.u.h4]** The mass is off the real axis. -/
theorem ladMass_dist {p : ℝ} (hX : 0 < X) (hp : X < p) (hη : 0 < η) : 0 < η * (1 - X / p) ∧
    ∀ y, η * (1 - X / p) ≤ |(ladMass X η (sgR b) p y).im| := by
  have ht : 0 < 1 - X / p := by rw [sub_pos, div_lt_one (hX.trans hp)]; exact hp
  exact ⟨mul_pos hη ht, fun y => by rw [ladMass_im, abs_neg, abs_mul, abs_mul, abs_sgR, one_mul, abs_of_pos hη, abs_of_pos ht]⟩

/-- **[P4.h13.reg.c.u.a] Region side:** the continued integral over the gluon's transverse momentum `s v`, `s = ±1`, at fixed target
leg. -/
theorem splitDR_wilKer (hX : 0 < X) (hη : 0 < η) {ε : ℂ} (hε : ε ≠ 0) (hε1 : ‖ε‖ < 1) (p : ℝ) (y : LF.Momentum) {s : ℝ}
    (hs : s * s = 1) :
    splitDR 2 (fun v ρ => wilKer b X η η' B p y.1 y.2 (y.2 - s • v) ρ) (2 - 2 * ε) = wilPhi b X η η' ε B p y := by
  rcases le_or_gt p X with hp | hp
  · simp only [(wil_of_le hp).1, (wil_of_le hp).2.2]
    exact splitDR_two_zero hε hε1
  obtain ⟨h0, hd⟩ := ladMass_dist (b := b) hX hp hη
  have hM : MixedMass (Measure.dirac ()) (fun _ : Unit => wilWt b X η' p * B p y) (fun _ => ladMass X η (sgR b) p y)
      (η * (1 - X / p)) :=
    ⟨h0, aestronglyMeasurable_const, measurable_const, fun _ => hd y, fun N => integrable_const _⟩
  have h := hM.splitDR_mixIntegrand_eps (r := 2) one_le_two (-((s * (1 - X / p)) • y.2)) hε hε1
  rw [integral_dirac] at h
  have hs1 : ‖-s‖ = 1 := by
    rw [norm_neg, Real.norm_eq_abs]
    rcases mul_self_eq_one_iff.1 hs with e | e <;> simp [e]
  refine Eq.trans (congrFun (congrArg (splitDR 2) ?_) _) (h.trans (by unfold wilPhi; ring))
  funext v ρ
  have hv : y.2 - s • v - (X / p) • y.2 = (-s) • (v + -((s * (1 - X / p)) • y.2)) := by
    rw [smul_add, smul_neg, smul_smul, show -s * (s * (1 - X / p)) = -(1 - X / p) by linear_combination -(1 - X / p) * hs]
    module
  rw [wilKer_eq hX hp y.1 y.2 (y.2 - s • v) ρ (W := ‖v + -((s * (1 - X / p)) • y.2)‖ ^ 2 + ρ ^ 2)
    (by rw [hv, norm_smul, hs1, one_mul])]
  simp only [mixIntegrand, integral_dirac]

/-- **[P4.h13.reg.c.u.b] PDF side:** the integral over the target leg's minus component inside the continued integral. -/
theorem splitDR_integral_wilKer (hX : 0 < X) (hη : 0 < η) (hB : LadderAmp σ₀ X P B) {ε : ℂ} (hε : ε ≠ 0) (hε1 : ‖ε‖ < 1)
    {p : ℝ} (hpP : p ≠ P) (kT : EuclideanSpace ℝ (Fin 2)) :
    splitDR 2 (fun v ρ => ∫ m : ℝ, wilKer b X η η' B p (m + pdfGluonMinus X (p, kT) v ρ) kT v ρ) (2 - 2 * ε) =
      ∫ m : ℝ, wilPhi b X η η' ε B p (m, kT) := by
  rcases le_or_gt p X with hp | hp
  · simp only [(wil_of_le hp).1, (wil_of_le hp).2.2, integral_zero]
    exact splitDR_two_zero hε hε1
  have hM := (hB.mixedMass hX hp hpP hη (abs_sgR b) kT).const_mul (wilWt b X η' p)
  have h := hM.splitDR_mixIntegrand_eps (r := 2) one_le_two (-((X / p) • kT)) hε hε1
  refine Eq.trans (congrFun (congrArg (splitDR 2) ?_) _) (h.trans ?_)
  · funext v ρ
    refine (integral_add_right_eq_self (fun m => wilKer b X η η' B p m kT v ρ) _).trans ?_
    exact integral_congr_ae (.of_forall fun m => wilKer_eq hX hp m kT v ρ (by rw [← sub_eq_add_neg]))
  · rw [← integral_const_mul]
    exact integral_congr_ae (.of_forall fun m => by unfold wilPhi; rfl)

/-! ### Domination -/

/-- **[P4.h13.reg.c.u.h5]** The eikonal propagator is at most `1/l⁺`. -/
theorem norm_eikonalProp_le (s : Bool) {l : ℝ} (hl : 0 < l) (δ : ℝ) : ‖Model.SM.eikonalProp s l δ‖ ≤ l⁻¹ := by
  unfold Model.SM.eikonalProp
  have h1 : ‖Chain.sideConj s I‖ = 1 := by cases s <;> simp [Chain.sideConj]
  have h2 : l ≤ ‖(l : ℂ) + (Chain.i0Sign s * δ : ℝ) * I‖ := by
    have := abs_re_le_norm ((l : ℂ) + (Chain.i0Sign s * δ : ℝ) * I)
    rw [add_re, ofReal_re, re_ofReal_mul, I_re, mul_zero, add_zero] at this
    exact (le_abs_self l).trans this
  rw [norm_div, h1, one_div]
  exact inv_anti₀ hl h2

/-- **[P4.h13.reg.c.u.h6]** Size of the mass, with its zero at `l⁺ = 0`. -/
theorem norm_ladMass_le' {p : ℝ} (hX : 0 < X) (hp : X < p) (hη : 0 ≤ η) (hη1 : η ≤ 1) (y : LF.Momentum) :
    ‖ladMass X η (sgR b) p y‖ ≤ (p - X) * (X⁻¹ * (2 + 2 * X) * legSize y) := by
  have hp0 : 0 < p := hX.trans hp
  have hz0 : 0 < X / p := div_pos hX hp0
  have hz1 : X / p < 1 := (div_lt_one hp0).2 hp
  obtain ⟨h1, h2, h3, -⟩ := legSize_bounds y
  have ha : ‖((1 - X / p : ℝ) : ℂ)‖ ≤ (p - X) * X⁻¹ := by
    rw [norm_real, Real.norm_eq_abs, abs_of_pos (by linarith), one_sub_div hp0.ne', div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ hX hp.le) (by linarith)
  have hb : ‖((X / p * ‖y.2‖ ^ 2 - 2 * X * y.1 : ℝ) : ℂ) - sgR b * η * I‖ ≤ (2 + 2 * X) * legSize y := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_real, norm_mul, norm_mul, norm_I, norm_real, norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_sgR, abs_of_nonneg hη]
    have h4 : |X / p * ‖y.2‖ ^ 2 - 2 * X * y.1| ≤ ‖y.2‖ ^ 2 + 2 * X * |y.1| := by
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_pos hz0, abs_of_nonneg (sq_nonneg ‖y.2‖), abs_of_pos (by positivity : 0 < 2 * X)]
      nlinarith [sq_nonneg ‖y.2‖]
    nlinarith
  unfold ladMass
  rw [norm_mul]
  calc _ ≤ (p - X) * X⁻¹ * ((2 + 2 * X) * legSize y) :=
        mul_le_mul ha hb (norm_nonneg _) (mul_nonneg (by linarith) (by positivity))
    _ = _ := by ring

/-- **[P4.h13.reg.c.u.c] The majorant** `(l⁺)^{−1−Re ε}` times an integrable function of `(k⁻, k_T)`, uniform in `η ≤ 1`, `η'`. -/
theorem exists_wilPhi_bound (b : Bool) (hX : 0 < X) (hB : LadderAmp σ₀ X P B) {ε : ℂ} (hre : ε.re < 0) (hε1 : ‖ε‖ < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ η η', 0 ≤ η → η ≤ 1 → ∀ p, X < p → ∀ y,
      ‖wilPhi b X η η' ε B p y‖ ≤ C * ((p - X) ^ (-ε.re - 1) * topDom (σ₀ - 1) y) := by
  obtain ⟨C₀, hC₀0, hC₀⟩ := hB.decay_top
  set σ := -ε.re with hσ
  have hσ0 : 0 < σ := by rw [hσ]; linarith
  have hσ1 : σ ≤ 1 := by have := (abs_le.1 (abs_re_le_norm ε)).1; rw [hσ]; linarith
  set K := X⁻¹ * (2 + 2 * X) with hK
  have hK0 : 0 < K := by positivity
  set G := ‖(Real.pi : ℂ) ^ (1 - ε) * Gamma ε‖
  set E := Real.exp (Real.pi * |(-ε).im|)
  refine ⟨G * (2 * Real.pi) * E * K ^ σ * C₀, by positivity, fun η η' hη hη1 p hp y => ?_⟩
  have hl : 0 < p - X := by linarith
  have hp0 : 0 < p := hX.trans hp
  obtain ⟨l1, -, -, -⟩ := legSize_bounds y
  set L := legSize y
  have hL : 0 < L := zero_lt_one.trans_le l1
  have hw : ‖wilWt b X η' p‖ ≤ 2 * Real.pi * (p - X)⁻¹ := by
    have h1 : LF.cutFactor (p - X) = Real.pi / (p - X) := by unfold LF.cutFactor; exact ite_eq_left hl
    have h2 : ‖((1 - X / p : ℝ) : ℂ)‖ = (p - X) / p := by
      rw [norm_real, one_sub_div hp0.ne', Real.norm_of_nonneg (by positivity)]
    have h3 : ‖(2 * X : ℂ)‖ = 2 * X := by rw [norm_mul, norm_real, Real.norm_of_nonneg hX.le]; norm_num
    unfold wilWt
    rw [norm_mul, norm_mul, norm_mul, norm_neg, h1, h2, h3, norm_real, Real.norm_of_nonneg (by positivity)]
    calc _ ≤ Real.pi / (p - X) * (p - X)⁻¹ * (2 * X) * ((p - X) / p) := by
          gcongr; exact norm_eikonalProp_le _ hl _
      _ = 2 * Real.pi * (p - X)⁻¹ * (X / p) := by field_simp
      _ ≤ 2 * Real.pi * (p - X)⁻¹ * 1 := by gcongr; exact ((div_lt_one hp0).2 hp).le
      _ = _ := mul_one _
  have hm : ‖ladMass X η (sgR b) p y ^ (-ε)‖ ≤ E * ((p - X) ^ σ * (K ^ σ * L)) := by
    refine (norm_cpow_le_exp _ _).trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
    rw [neg_re, ← hσ]
    calc _ ≤ ((p - X) * (K * L)) ^ σ := Real.rpow_le_rpow (norm_nonneg _) (norm_ladMass_le' hX hp hη hη1 y) hσ0.le
      _ = (p - X) ^ σ * (K ^ σ * L ^ σ) := by rw [Real.mul_rpow hl.le (by positivity), Real.mul_rpow hK0.le hL.le]
      _ ≤ _ := by
        gcongr
        calc L ^ σ ≤ L ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le l1 hσ1
          _ = L := Real.rpow_one L
  have hb : ‖B p y‖ * L ≤ C₀ * topDom (σ₀ - 1) y := by
    simpa only [Real.rpow_one] using le_topDom 1 y (hC₀ p hp y)
  have hpow : (p - X) ^ (σ - 1) = (p - X) ^ σ * (p - X)⁻¹ := by rw [Real.rpow_sub_one hl.ne', div_eq_mul_inv]
  unfold wilPhi
  rw [norm_mul, norm_mul (_ * _) (_ ^ _), norm_mul (wilWt _ _ _ _), hpow]
  calc _ ≤ G * (2 * Real.pi * (p - X)⁻¹ * ‖B p y‖ * (E * ((p - X) ^ σ * (K ^ σ * L)))) := by gcongr
    _ = G * (2 * Real.pi) * E * K ^ σ * ((p - X) ^ σ * (p - X)⁻¹) * (‖B p y‖ * L) := by ring
    _ ≤ G * (2 * Real.pi) * E * K ^ σ * ((p - X) ^ σ * (p - X)⁻¹) * (C₀ * topDom (σ₀ - 1) y) := by gcongr
    _ = _ := by ring

/-- **[P4.h13.reg.c.u.d5]** The majorant as a function on the space of `(p⁺, (k⁻, k_T))`. -/
noncomputable def wilDom (X P σ t : ℝ) (z : ℝ × LF.Momentum) : ℝ :=
  (Ioc X P).indicator (fun p => (p - X) ^ (σ - 1)) z.1 * topDom t z.2

/-- **[P4.h13.reg.c.u.h7]** It is integrable for `σ > 0` and `t > 2`. -/
theorem integrable_wilDom (X P : ℝ) {σ t : ℝ} (hσ : 0 < σ) (ht : 2 < t) : Integrable (wilDom X P σ t) := by
  refine Integrable.mul_prod ?_ (integrable_topDom ht)
  rw [integrable_indicator_iff measurableSet_Ioc]
  rcases le_or_gt P X with h | h
  · rw [Ioc_eq_empty (not_lt.2 h)]; exact integrableOn_empty
  have h1 : IntervalIntegrable (fun x : ℝ => x ^ (σ - 1)) volume (X - X) (P - X) :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have h2 := h1.comp_sub_right X
  simp only [sub_add_cancel] at h2
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le h.le).1 h2

/-- **[P4.h13.reg.c.u.h8]** The integrand is below the majorant everywhere. -/
theorem norm_wilPhi_le_dom (b : Bool) (hX : 0 < X) (hB : LadderAmp σ₀ X P B) {ε : ℂ} (hre : ε.re < 0) (hε1 : ‖ε‖ < 1) :
    ∃ C : ℝ, ∀ η η', 0 ≤ η → η ≤ 1 → ∀ z : ℝ × LF.Momentum, ‖wilPhi b X η η' ε B z.1 z.2‖ ≤ C * wilDom X P (-ε.re) (σ₀ - 1) z := by
  obtain ⟨C, hC0, hC⟩ := exists_wilPhi_bound b hX hB hre hε1
  refine ⟨C, fun η η' hη hη1 z => ?_⟩
  unfold wilDom
  by_cases h : z.1 ∈ Ioc X P
  · rw [indicator_of_mem h]; exact hC η η' hη hη1 z.1 h.1 z.2
  · rw [indicator_of_notMem h, zero_mul, mul_zero]
    refine le_of_eq (norm_eq_zero.2 ?_)
    rcases le_or_gt z.1 X with h1 | h1
    · exact (wil_of_le h1).2.2 _ _
    · unfold wilPhi; rw [hB.supp z.1 (not_le.1 fun h2 => h ⟨h1, h2⟩)]; ring

/-- **[P4.h13.reg.c.u.h9a]** The eikonal propagator is continuous in `(l⁺, η')` off `l⁺ = 0`. -/
theorem continuousAt_eikonalProp {Y : Type*} [TopologicalSpace Y] (s : Bool) {g h : Y → ℝ} {y : Y} (hg : ContinuousAt g y)
    (hh : ContinuousAt h y) (h0 : g y ≠ 0) : ContinuousAt (fun y => Model.SM.eikonalProp s (g y) (h y)) y := by
  have h3 : (g y : ℂ) + ((Chain.i0Sign s * h y : ℝ) : ℂ) * I ≠ 0 := fun e => by
    have := congrArg re e
    rw [add_re, ofReal_re, re_ofReal_mul, I_re, mul_zero, add_zero, zero_re] at this
    exact h0 this
  have h1 : Tendsto (fun y => (g y : ℂ)) (𝓝 y) (𝓝 (g y : ℂ)) := (continuous_ofReal.tendsto _).comp hg.tendsto
  have h2 : Tendsto (fun y => ((Chain.i0Sign s * h y : ℝ) : ℂ)) (𝓝 y) (𝓝 ((Chain.i0Sign s * h y : ℝ) : ℂ)) :=
    (continuous_ofReal.tendsto _).comp (hh.tendsto.const_mul _)
  have h4 := Tendsto.div (tendsto_const_nhds (x := Chain.sideConj s I) (f := 𝓝 y)) (h1.add (h2.mul_const I)) h3
  unfold ContinuousAt Model.SM.eikonalProp
  exact h4

/-- **[P4.h13.reg.c.u.h9b]** The factor in front of the tadpole is continuous above the threshold. -/
theorem continuousAt_wilWt (b : Bool) {p : ℝ} (η' : ℝ) (hX : 0 < X) (hp : X < p) : ContinuousAt (wilWt b X η') p := by
  have hl : p - X ≠ 0 := (sub_pos.2 hp).ne'
  have a0 : ContinuousAt (fun p : ℝ => p - X) p := (continuous_id.sub continuous_const).continuousAt
  have a1 : ContinuousAt (fun p : ℝ => (LF.cutFactor (p - X) : ℂ)) p := by
    have h1 : ContinuousAt (fun p : ℝ => Real.pi / (p - X)) p := ContinuousAt.div continuousAt_const a0 hl
    have h2 : ContinuousAt (fun p : ℝ => LF.cutFactor (p - X)) p := h1.congr (by
      filter_upwards [lt_mem_nhds hp] with q hq
      exact (ite_eq_left (sub_pos.2 hq)).symm)
    exact continuous_ofReal.continuousAt.comp h2
  have a2 : ContinuousAt (fun p : ℝ => Model.SM.eikonalProp (!b) (p - X) η') p :=
    continuousAt_eikonalProp (!b) a0 continuousAt_const hl
  have a3 : ContinuousAt (fun p : ℝ => ((1 - X / p : ℝ) : ℂ)) p :=
    continuous_ofReal.continuousAt.comp (continuousAt_const.sub (ContinuousAt.div continuousAt_const continuousAt_id (hX.trans hp).ne'))
  exact ((a1.mul a2).mul (continuousAt_const (y := (2 * X : ℂ)))).mul a3.neg

/-- **[P4.h13.reg.c.u.h9c]** The mass is continuous in the leg variables. -/
theorem continuousAt_ladMass (s : ℝ) {z : ℝ × LF.Momentum} (hz : z.1 ≠ 0) :
    ContinuousAt (fun z : ℝ × LF.Momentum => ladMass X η s z.1 z.2) z := by
  have h : ContinuousAt (fun z : ℝ × LF.Momentum => X / z.1) z := continuousAt_const.div continuousAt_fst hz
  have h1 : ContinuousAt (fun z : ℝ × LF.Momentum => ((1 - X / z.1 : ℝ) : ℂ)) z :=
    continuous_ofReal.continuousAt.comp (continuousAt_const.sub h)
  have h2 : ContinuousAt (fun z : ℝ × LF.Momentum => X / z.1 * ‖z.2.2‖ ^ 2 - 2 * X * z.2.1) z :=
    (h.mul (by fun_prop)).sub (by fun_prop)
  exact h1.mul ((continuous_ofReal.continuousAt.comp h2).sub continuousAt_const)

/-- **[P4.h13.reg.c.u.h9]** Joint measurability. -/
theorem aestronglyMeasurable_wilPhi (hX : 0 < X) (hη : 0 < η) (hB : LadderAmp σ₀ X P B) (ε : ℂ) :
    AEStronglyMeasurable (fun z : ℝ × LF.Momentum => wilPhi b X η η' ε B z.1 z.2) := by
  have hS : MeasurableSet (Ioo X P ×ˢ (univ : Set LF.Momentum)) := measurableSet_Ioo.prod MeasurableSet.univ
  have hc : ContinuousOn (fun z : ℝ × LF.Momentum => wilPhi b X η η' ε B z.1 z.2) (Ioo X P ×ˢ univ) := by
    have h1 : ContinuousOn (fun z : ℝ × LF.Momentum => B z.1 z.2) (Ioo X P ×ˢ univ) :=
      hB.cont.comp (f := fun z : ℝ × LF.Momentum => (z.2, z.1)) (by fun_prop) fun z hz => ⟨mem_univ _, hz.1⟩
    have h3 : ContinuousOn (fun z : ℝ × LF.Momentum => wilWt b X η' z.1) (Ioo X P ×ˢ univ) := fun z hz =>
      (ContinuousAt.comp (g := wilWt b X η') (f := Prod.fst) (continuousAt_wilWt b η' hX hz.1.1)
        continuousAt_fst).continuousWithinAt
    have h2 : ContinuousOn (fun z : ℝ × LF.Momentum => ladMass X η (sgR b) z.1 z.2 ^ (-ε)) (Ioo X P ×ˢ univ) := fun z hz => by
      obtain ⟨h0, hd⟩ := ladMass_dist (b := b) hX hz.1.1 hη
      exact ((continuousAt_ladMass (sgR b) (hX.trans hz.1.1).ne').cpow continuousAt_const
        (mem_slitPlane_iff.2 (Or.inr (abs_pos.1 (h0.trans_le (hd z.2)))))).continuousWithinAt
    exact continuousOn_const.mul ((h3.mul h1).mul h2)
  have h2 := (aestronglyMeasurable_indicator_iff hS).2 (hc.aestronglyMeasurable (μ := volume) hS)
  refine h2.congr ?_
  have hne : ∀ᵐ z : ℝ × LF.Momentum, z.1 ≠ P := by
    have : ∀ᵐ p : ℝ, p ≠ P := by simp [ae_iff]
    exact Measure.quasiMeasurePreserving_fst.ae this
  filter_upwards [hne] with z hz
  by_cases h : z ∈ Ioo X P ×ˢ (univ : Set LF.Momentum)
  · exact indicator_of_mem h _
  · rw [indicator_of_notMem h]
    symm
    rcases le_or_gt z.1 X with h3 | h3
    · exact (wil_of_le h3).2.2 _ _
    · unfold wilPhi
      rw [hB.supp z.1 (lt_of_le_of_ne (not_lt.1 fun h4 => h ⟨⟨h3, h4⟩, mem_univ _⟩) (Ne.symm hz))]; ring

/-- **[P4.h13.reg.c.u.h10]** The integrand is integrable in `(p⁺, (k⁻, k_T))`. -/
theorem integrable_wilPhi (hX : 0 < X) (hη : 0 < η) (hη1 : η ≤ 1) (hB : LadderAmp σ₀ X P B) {ε : ℂ} (hre : ε.re < 0)
    (hε1 : ‖ε‖ < 1) : Integrable fun z : ℝ × LF.Momentum => wilPhi b X η η' ε B z.1 z.2 := by
  obtain ⟨C, hC⟩ := norm_wilPhi_le_dom b hX hB hre hε1
  exact ((integrable_wilDom X P (by linarith) (by linarith [hB.three_lt])).const_mul C).mono' (aestronglyMeasurable_wilPhi hX hη hB ε)
    (.of_forall (hC η η' hη.le hη1))

/-- **[P4.h13.reg.c.u.d] The two orders of integration agree**, and both are the integral over `(p⁺, (k⁻, k_T))`. -/
theorem wilPhi_fubini {F : ℝ × LF.Momentum → ℂ} (hF : Integrable F) :
    (∫ q : LF.Momentum, ∫ m : ℝ, F (q.1, (m, q.2))) = ∫ z, F z ∧ (∫ y : LF.Momentum, ∫ p : ℝ, F (p, y)) = ∫ z, F z := by
  refine ⟨?_, (integral_prod_symm F hF).symm⟩
  have h1 : MeasurePreserving (fun z : (ℝ × EuclideanSpace ℝ (Fin 2)) × ℝ => (z.1.1, (z.2, z.1.2)))
      ((volume.prod volume).prod volume) (volume.prod (volume.prod volume)) :=
    ((MeasurePreserving.id (volume : Measure ℝ)).prod (Measure.measurePreserving_swap (μ := (volume : Measure (EuclideanSpace ℝ (Fin 2))))
      (ν := (volume : Measure ℝ)))).comp (measurePreserving_prodAssoc volume volume volume)
  have h2 : Integrable (fun z : (ℝ × EuclideanSpace ℝ (Fin 2)) × ℝ => F (z.1.1, (z.2, z.1.2)))
      ((volume.prod volume).prod volume) := h1.integrable_comp_of_integrable hF
  refine (integral_prod _ h2).symm.trans ?_
  have he : MeasurableEmbedding (fun z : (ℝ × EuclideanSpace ℝ (Fin 2)) × ℝ => (z.1.1, (z.2, z.1.2))) :=
    ((MeasurableEquiv.prodAssoc (α := ℝ) (β := EuclideanSpace ℝ (Fin 2)) (γ := ℝ)).trans
      ((MeasurableEquiv.refl ℝ).prodCongr MeasurableEquiv.prodComm)).measurableEmbedding
  exact h1.integral_comp he F

/-- **[P4.h13.reg.c.u.e] The limit `η → 0⁺`**, eikonal `i0` at `κη`: it does not depend on `κ`. The target density is `0` at timelike
`k`. -/
theorem tendsto_integral_wilPhi (b : Bool) (κ : ℝ) (hX : 0 < X) (hB : LadderAmp σ₀ X P B)
    (hs : ∀ p, X < p → ∀ y, B p y ≠ 0 → 2 * p * y.1 ≤ ‖y.2‖ ^ 2) {ε : ℂ} (hre : ε.re < 0) (hε1 : ‖ε‖ < 1) :
    Tendsto (fun η : ℝ => ∫ z : ℝ × LF.Momentum, wilPhi b X η (κ * η) ε B z.1 z.2) (𝓝[>] 0)
      (𝓝 (∫ z : ℝ × LF.Momentum, wilPhi b X 0 0 ε B z.1 z.2)) := by
  obtain ⟨C, hC⟩ := norm_wilPhi_le_dom b hX hB hre hε1
  have h01 : ∀ᶠ η : ℝ in 𝓝[>] 0, 0 < η ∧ η ≤ 1 := by
    filter_upwards [Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with η hη using hη
  refine tendsto_integral_filter_of_dominated_convergence (fun z => C * wilDom X P (-ε.re) (σ₀ - 1) z) ?_ ?_
    ((integrable_wilDom X P (by linarith) (by linarith [hB.three_lt])).const_mul C) (.of_forall fun z => ?_)
  · filter_upwards [h01] with η hη using aestronglyMeasurable_wilPhi hX hη.1 hB ε
  · filter_upwards [h01] with η hη using .of_forall (hC η (κ * η) hη.1.le hη.2)
  rcases le_or_gt z.1 X with hp | hp
  · simp only [(wil_of_le hp).2.2]; exact tendsto_const_nhds
  by_cases hB0 : B z.1 z.2 = 0
  · simp only [wilPhi, hB0, mul_zero, zero_mul]; exact tendsto_const_nhds
  refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
  have hl : 0 < z.1 - X := by linarith
  have hp0 : 0 < z.1 := hX.trans hp
  have c0 : ContinuousAt (fun η : ℝ => Model.SM.eikonalProp (!b) (z.1 - X) (κ * η)) 0 :=
    continuousAt_eikonalProp (!b) (g := fun _ => z.1 - X) continuousAt_const (continuous_const.mul continuous_id).continuousAt hl.ne'
  have c1 : Tendsto (fun η : ℝ => wilWt b X (κ * η) z.1) (𝓝 0) (𝓝 (wilWt b X 0 z.1)) := by
    have := ((c0.tendsto.const_mul (LF.cutFactor (z.1 - X) : ℂ)).mul_const (2 * X : ℂ)).mul_const (-((1 - X / z.1 : ℝ) : ℂ))
    rw [mul_zero] at this
    exact this
  have c2 : ContinuousAt (fun η : ℝ => ladMass X η (sgR b) z.1 z.2) 0 := by unfold ladMass; fun_prop
  have hv : ladMass X 0 (sgR b) z.1 z.2 = (((1 - X / z.1) * (X / z.1 * ‖z.2.2‖ ^ 2 - 2 * X * z.2.1) : ℝ) : ℂ) := by
    unfold ladMass; push_cast; ring
  have hn : 0 ≤ (1 - X / z.1) * (X / z.1 * ‖z.2.2‖ ^ 2 - 2 * X * z.2.1) := by
    have h1 : 0 < 1 - X / z.1 := by rw [sub_pos, div_lt_one hp0]; exact hp
    have h2 : X / z.1 * ‖z.2.2‖ ^ 2 - 2 * X * z.2.1 = X / z.1 * (‖z.2.2‖ ^ 2 - 2 * z.1 * z.2.1) := by field_simp
    rw [h2]
    exact mul_nonneg h1.le (mul_nonneg (by positivity) (sub_nonneg.2 (hs _ hp _ hB0)))
  have c3 : Tendsto (fun η : ℝ => ladMass X η (sgR b) z.1 z.2 ^ (-ε)) (𝓝 0) (𝓝 (ladMass X 0 (sgR b) z.1 z.2 ^ (-ε))) := by
    rcases hn.eq_or_lt with h | h
    · have h0 : ladMass X 0 (sgR b) z.1 z.2 = 0 := by rw [hv, ← h, ofReal_zero]
      have h1 : ContinuousAt (fun x : ℂ × ℂ => x.1 ^ x.2) (ladMass X 0 (sgR b) z.1 z.2, -ε) := by
        rw [h0]; exact continuousAt_cpow_zero_of_re_pos (by rw [neg_re]; linarith)
      exact h1.tendsto.comp (c2.tendsto.prodMk_nhds tendsto_const_nhds)
    · exact (c2.cpow continuousAt_const (by rw [hv]; exact ofReal_mem_slitPlane.2 h)).tendsto
  exact ((c1.mul_const (B z.1 z.2)).mul c3).const_mul _

/-! ### The common function of `η` and `ε` -/

/-- **[P4.h13.reg.c.u.f] Two families with the same limit for `Re ε < 0` have the same continued limit** [P0.d41]. -/
theorem limCont_eq_of_tendsto {v w : ℝ → ℂ → ℂ} {r : ℝ} (h : ∀ z ∈ Metric.ball (0 : ℂ) r, z.re < 0 →
      ∃ l, Tendsto (fun η => v η z) (𝓝[>] 0) (𝓝 l) ∧ Tendsto (fun η => w η z) (𝓝[>] 0) (𝓝 l)) {ε : ℂ} (hε : ‖ε‖ < r) :
    limCont v ε = limCont w ε := by
  have key : ∀ {v w : ℝ → ℂ → ℂ}, (∀ z ∈ Metric.ball (0 : ℂ) r, z.re < 0 →
      ∃ l, Tendsto (fun η => v η z) (𝓝[>] 0) (𝓝 l) ∧ Tendsto (fun η => w η z) (𝓝[>] 0) (𝓝 l)) →
      ∀ G r', IsLimCont v G r' → IsLimCont v G (min r r') ∧ IsLimCont w G (min r r') := by
    intro v w h G r' hG
    have h1 : Metric.ball (0 : ℂ) (min r r') ⊆ Metric.ball 0 r' := Metric.ball_subset_ball (min_le_right _ _)
    have h2 : Metric.ball (0 : ℂ) (min r r') ⊆ Metric.ball 0 r := Metric.ball_subset_ball (min_le_left _ _)
    have hm : MeromorphicNFOn G (Metric.ball 0 (min r r')) := fun z hz => hG.1 (h1 hz)
    refine ⟨⟨hm, fun z hz hre => hG.2 z (h1 hz) hre⟩, hm, fun z hz hre => ?_⟩
    obtain ⟨l, l1, l2⟩ := h z (h2 hz) hre
    rwa [tendsto_nhds_unique (hG.2 z (h1 hz) hre) l1]
  have h' : ∀ z ∈ Metric.ball (0 : ℂ) r, z.re < 0 →
      ∃ l, Tendsto (fun η => w η z) (𝓝[>] 0) (𝓝 l) ∧ Tendsto (fun η => v η z) (𝓝[>] 0) (𝓝 l) := fun z hz hre => by
    obtain ⟨l, l1, l2⟩ := h z hz hre; exact ⟨l, l2, l1⟩
  by_cases hv : ∃ q : (ℂ → ℂ) × ℝ, ‖ε‖ < q.2 ∧ IsLimCont v q.1 q.2
  · obtain ⟨q, hq, hG⟩ := hv
    obtain ⟨g1, g2⟩ := key h _ _ hG
    rw [limCont_eq g1 (lt_min hε hq), limCont_eq g2 (lt_min hε hq)]
  · have hw : ¬ ∃ q : (ℂ → ℂ) × ℝ, ‖ε‖ < q.2 ∧ IsLimCont w q.1 q.2 := fun ⟨q, hq, hG⟩ =>
      hv ⟨(q.1, min r q.2), lt_min hε hq, (key h' _ _ hG).2⟩
    unfold limCont
    rw [dite_eq_right hv, dite_eq_right hw]

/-- **[P4.h13.reg.c.u.d6]** The common integral at equal `i0`: the PDF graph, without couplings. -/
noncomputable def wilU (b : Bool) (X : ℝ) (B : ℝ → LF.Momentum → ℂ) (C : ℂ → ℂ) (η : ℝ) (ε : ℂ) : ℂ :=
  C ε * ∫ z : ℝ × LF.Momentum, wilPhi b X η η ε B z.1 z.2

/-- **[P4.h13.reg.c.u.g]** A family that is `w₀ C(ε)` times the integral at small `η`, with the eikonal `i0` at `κη`, has the continued
limit `w₀` times that of [P4.h13.reg.c.u.d6]. -/
theorem limCont_wil (b : Bool) (κ : ℝ) (hX : 0 < X) (hB : LadderAmp σ₀ X P B)
    (hs : ∀ p, X < p → ∀ y, B p y ≠ 0 → 2 * p * y.1 ≤ ‖y.2‖ ^ 2) {v : ℝ → ℂ → ℂ} {C : ℂ → ℂ} {w₀ : ℂ}
    (hv : ∀ ε : ℂ, ε.re < 0 → ‖ε‖ < 1 → ∀ η, 0 < η → η ≤ 1 →
      v η ε = w₀ * C ε * ∫ z : ℝ × LF.Momentum, wilPhi b X η (κ * η) ε B z.1 z.2) {ε : ℂ} (hε : ‖ε‖ < 1) :
    limCont v ε = w₀ * limCont (wilU b X B C) ε := by
  have h1 : limCont v ε = limCont (fun η ε => w₀ * wilU b X B C η ε) ε := by
    refine limCont_eq_of_tendsto (r := 1) (fun z hz hre => ?_) hε
    have hz1 := mem_ball_zero_iff.1 hz
    refine ⟨w₀ * C z * ∫ y : ℝ × LF.Momentum, wilPhi b X 0 0 z B y.1 y.2, ?_, ?_⟩
    · refine ((tendsto_integral_wilPhi b κ hX hB hs hre hz1).const_mul _).congr' ?_
      filter_upwards [Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with η hη using (hv z hre hz1 η hη.1 hη.2).symm
    · refine ((tendsto_integral_wilPhi b 1 hX hB hs hre hz1).const_mul (w₀ * C z)).congr fun η => ?_
      unfold wilU
      rw [one_mul, mul_assoc]
  rw [h1]
  exact limCont_const_mul (r := 1) (fun z _ _ => .of_forall fun η => rfl) (mem_ball_zero_iff.2 hε)

/-! ### The target density -/

/-- **[P4.h13.reg.c.u.d7]** The quark density as a weight of the target leg `(p, (k⁻, k_T))`. -/
noncomputable def densW {nf : ℕ} (T : TargetSubgraph nf) (f : Fin nf) (p : ℝ) (y : LF.Momentum) : ℂ :=
  T.treeQuarkDensity f ⟨p, y.1, y.2⟩

/-- **[P4.h13.reg.c.u.h11]** It has support, continuity and decay from [H3], and vanishes at timelike momentum. -/
theorem ladderAmp_densW {nf : ℕ} {T : TargetSubgraph nf} (hT : T.CollinearScaling) (f : Fin nf) (hX : 0 < X) :
    LadderAmp hT.topPower X T.Pplus (densW T f) ∧ ∀ p, X < p → ∀ y, densW T f p y ≠ 0 → 2 * p * y.1 ≤ ‖y.2‖ ^ 2 := by
  constructor
  · have h := LadderAmp.sum (Finset.univ : Finset (Fin 3 × Fin 4 × Fin 4)) (X := X) (P := T.Pplus) hT.three_lt_topPower
      (fun c => ((1 / 2 : ℂ) • gammaPlus) c.2.2 c.2.1) fun c _ =>
        ladderAmp_of_H3 hT hX (.quark f) (.antiquark f) (Fin.cons c.2.1 (Fin.cons c.2.2 finZeroElim))
          (Fin.cons c.1 (Fin.cons c.1 finZeroElim))
    refine cast (congrArg _ (funext fun p => funext fun y => ?_)) h
    unfold densW TargetSubgraph.treeQuarkDensity
    simp only [Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _
  · intro p _ y hne
    unfold densW TargetSubgraph.treeQuarkDensity at hne
    obtain ⟨c, -, hc⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc
    obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hi
    have h := hT.spacelike _ _ _ _ (right_ne_zero_of_mul hj)
    have e : ∀ {M : Type} [AddCommMonoid M] (g : LC → M),
        (∑ j : Fin ([(.quark f, true), (.antiquark f, false)] : List (FieldKind nf × Bool)).length with
          (([(.quark f, true), (.antiquark f, false)] : List (FieldKind nf × Bool)).get j).2 = true,
            g ((![(⟨p, y.1, y.2⟩ : LC), ⟨p, y.1, y.2⟩] : Fin 2 → LC) j)) = g ⟨p, y.1, y.2⟩ := by
      intro M _ g
      rw [Finset.sum_filter]
      exact (Fin.sum_univ_two _).trans (by simp)
    rw [e LC.plus, e LC.minus, e LC.perp] at h
    simp only [LC.dot, real_inner_self_eq_norm_sq] at h
    linarith

end DISFact.RegionReal
