import Mathlib

/-!
# Chapter 2 — Dimensional regularization: radial integrals

Blueprint "Dimensional regularization by radial continuation", steps 2 and 4.
A radially symmetric integrand in complex dimension `s` is integrated as
`∫ dˢk f(|k|) := (2π^{s/2}/Γ(s/2)) ∫₀^∞ dr r^{s−1} f(r)`.

The concrete class `f(r) = r^a (r² + M²)^{−b}` has the closed form
`∫₀^∞ r^{s−1} (r² + M²)^{−b} dr = M^{s−2b} Γ(s/2) Γ(b − s/2) / (2 Γ(b))`.
-/

namespace DISFact.DR

open Complex MeasureTheory Set

/-- **[P0.d1] Area of the unit sphere in complex dimension `s`:** `2 π^{s/2} / Γ(s/2)`. -/
noncomputable def sphereArea (s : ℂ) : ℂ := 2 * (Real.pi : ℂ) ^ (s / 2) / Gamma (s / 2)

/-- **[P0.d2] Radial integral** `∫₀^∞ r^{s−1} f(r) dr` (Lebesgue integral; Mathlib's junk value `0`
when the integrand is not integrable). -/
noncomputable def radialIntegral (s : ℂ) (f : ℝ → ℂ) : ℂ :=
  ∫ r in Ioi (0 : ℝ), (r : ℂ) ^ (s - 1) * f r

/-- **[P0.d3] Closed form of the propagator radial integral**
`M^{s−2b} Γ(s/2) Γ(b − s/2) / (2 Γ(b))`. This is the definition of its continuation in `s`. -/
noncomputable def propagatorClosedForm (s b : ℂ) (M : ℝ) : ℂ :=
  (M : ℂ) ^ (s - 2 * b) * Gamma (s / 2) * Gamma (b - s / 2) / (2 * Gamma b)

/-- **[P0.2a]** The map `t ↦ t/(1−t)` sends `(0,1)` onto `(0,∞)`. -/
theorem image_div_one_sub : (fun t : ℝ => t / (1 - t)) '' Ioo 0 1 = Ioi 0 := by
  ext v
  simp only [mem_image, mem_Ioo, mem_Ioi]
  constructor
  · rintro ⟨t, ⟨h0, h1⟩, rfl⟩
    exact div_pos h0 (by linarith)
  · intro hv
    refine ⟨v / (1 + v), ⟨by positivity, ?_⟩, ?_⟩
    · rw [div_lt_one (by linarith)]; linarith
    · field_simp
      ring

/-- **[P0.2a]** Derivative of `t ↦ t/(1−t)` on `(0,1)`. -/
theorem hasDerivWithinAt_div_one_sub (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
    HasDerivWithinAt (fun t : ℝ => t / (1 - t)) (1 / (1 - t) ^ 2) (Ioo 0 1) t := by
  have h1 : (1 - t) ≠ 0 := by linarith [ht.2]
  have := (hasDerivAt_id' t).div ((hasDerivAt_const t (1:ℝ)).sub (hasDerivAt_id' t)) h1
  convert this.hasDerivWithinAt using 1
  simp only [Pi.sub_apply]
  field_simp
  ring

/-- **[P0.2a]** `t ↦ t/(1−t)` is injective on `(0,1)`. -/
theorem injOn_div_one_sub : InjOn (fun t : ℝ => t / (1 - t)) (Ioo 0 1) := by
  intro x hx y hy hxy
  simp only at hxy
  have h1 : (1 - x) ≠ 0 := by linarith [hx.2]
  have h2 : (1 - y) ≠ 0 := by linarith [hy.2]
  field_simp at hxy
  linarith

/-- **[P0.2a]** Pointwise identity for the substitution `v = t/(1−t)` in the Beta integral. -/
theorem beta_pointwise (p q : ℂ) (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
    |1 / (1 - t) ^ 2| • (((t / (1 - t) : ℝ) : ℂ) ^ (p - 1) *
      (((1 + t / (1 - t) : ℝ)) : ℂ) ^ (-(p + q)))
      = (t : ℂ) ^ (p - 1) * (1 - (t : ℂ)) ^ (q - 1) := by
  obtain ⟨h0, h1⟩ := ht
  have hu : 0 < 1 - t := by linarith
  have e1 : (1 + t / (1 - t) : ℝ) = (1 - t)⁻¹ := by field_simp; ring
  rw [e1, abs_of_pos (by positivity), ofReal_inv, inv_cpow_ofReal_nonneg hu.le, ofReal_div,
    div_cpow_ofReal_nonneg h0.le hu.le, cpow_neg, inv_inv]
  have hu' : ((1 - t : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hu.ne'
  have : ((1 - t : ℝ) : ℂ) ^ (p + q) = ((1 - t : ℝ) : ℂ) ^ (p - 1) * ((1 - t : ℝ) : ℂ) ^ (q - 1) *
      ((1 - t : ℝ) : ℂ) ^ (2 : ℂ) := by
    rw [← cpow_add _ _ hu', ← cpow_add _ _ hu']; ring_nf
  rw [this, real_smul]
  have h2 : ((1 - t : ℝ) : ℂ) ^ (2 : ℂ) = ((1 - t : ℝ) : ℂ) ^ (2 : ℕ) := by
    rw [← cpow_natCast]; norm_num
  have h3 : ((1 - t : ℝ) : ℂ) ^ (p - 1) ≠ 0 := cpow_ne_zero_iff.mpr (Or.inl hu')
  have e2 : ((1 / (1 - t) ^ 2 : ℝ) : ℂ) = 1 / ((1 - t : ℝ) : ℂ) ^ (2 : ℕ) := by push_cast; ring
  have e3 : (1 - (t : ℂ)) = ((1 - t : ℝ) : ℂ) := by push_cast; ring
  rw [h2, e2, e3]
  generalize ((1 - t : ℝ) : ℂ) = u at *
  field_simp

/-- **[P0.2a] Beta integral on the half-line:** for `Re p, Re q > 0`,
`∫₀^∞ v^{p−1}(1+v)^{−(p+q)} dv = B(p, q)` (with integrability). -/
theorem beta_Ioi {p q : ℂ} (hp : 0 < p.re) (hq : 0 < q.re) :
    IntegrableOn (fun v : ℝ => (v : ℂ) ^ (p - 1) * ((1 + v : ℝ) : ℂ) ^ (-(p + q))) (Ioi 0) ∧
    ∫ v : ℝ in Ioi 0, (v : ℂ) ^ (p - 1) * ((1 + v : ℝ) : ℂ) ^ (-(p + q)) = betaIntegral p q := by
  rw [← image_div_one_sub,
    integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo
      hasDerivWithinAt_div_one_sub injOn_div_one_sub,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
      hasDerivWithinAt_div_one_sub injOn_div_one_sub,
    integrableOn_congr_fun (beta_pointwise p q) measurableSet_Ioo,
    setIntegral_congr_fun measurableSet_Ioo (beta_pointwise p q)]
  constructor
  · exact (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
      (betaIntegral_convergent hp hq)
  · rw [betaIntegral, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]

/-- **[P0.2b]** Pointwise identity for the substitution `v = x²`. -/
theorem unit_pointwise (c b : ℂ) (x : ℝ) (hx : x ∈ Ioi (0 : ℝ)) :
    (|(2 : ℝ)| * x ^ ((2 : ℝ) - 1)) •
      (((x ^ (2 : ℝ) : ℝ) : ℂ) ^ (c / 2 - 1) *
        ((1 + x ^ (2 : ℝ) : ℝ) : ℂ) ^ (-(c / 2 + (b - c / 2))))
      = 2 * ((x : ℂ) ^ (c - 1) * ((x : ℂ) ^ 2 + 1) ^ (-b)) := by
  have hx0 : 0 < x := hx
  have hxc : (x : ℂ) ≠ 0 := by exact_mod_cast hx0.ne'
  rw [← cpow_mul_ofReal_nonneg hx0.le]
  have e1 : ((1 + x ^ (2 : ℝ) : ℝ) : ℂ) = (x : ℂ) ^ 2 + 1 := by
    rw [Real.rpow_two]; push_cast; ring
  have e2 : -(c / 2 + (b - c / 2)) = -b := by ring
  have e3 : (x : ℂ) ^ ((2 : ℝ) * (c / 2 - 1) : ℂ) = (x : ℂ) ^ (c - 1) * (x : ℂ) ^ (-1 : ℂ) := by
    rw [← cpow_add _ _ hxc]; push_cast; ring_nf
  rw [e1, e2, e3, abs_of_pos two_pos, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, real_smul,
    cpow_neg_one]
  push_cast
  field_simp

/-- **[P0.2b] Unit-mass radial integral:** for `0 < Re c < 2 Re b`,
`∫₀^∞ x^{c−1}(x²+1)^{−b} dx = B(c/2, b−c/2)/2` (with integrability). -/
theorem unit_radial {c b : ℂ} (h₁ : 0 < c.re) (h₂ : c.re < 2 * b.re) :
    IntegrableOn (fun x : ℝ => (x : ℂ) ^ (c - 1) * ((x : ℂ) ^ 2 + 1) ^ (-b)) (Ioi 0) ∧
    ∫ x : ℝ in Ioi 0, (x : ℂ) ^ (c - 1) * ((x : ℂ) ^ 2 + 1) ^ (-b) =
      betaIntegral (c / 2) (b - c / 2) / 2 := by
  have hp : 0 < (c / 2).re := by simp; linarith
  have hq : 0 < (b - c / 2).re := by simp; linarith
  obtain ⟨hint, hval⟩ := beta_Ioi hp hq
  have h2 : (2 : ℝ) ≠ 0 := two_ne_zero
  have hI := (integrableOn_Ioi_comp_rpow_iff _ h2).mpr hint
  have hV := integral_comp_rpow_Ioi
    (fun v : ℝ => (v : ℂ) ^ (c / 2 - 1) * ((1 + v : ℝ) : ℂ) ^ (-(c / 2 + (b - c / 2)))) h2
  rw [integrableOn_congr_fun (unit_pointwise c b) measurableSet_Ioi] at hI
  rw [setIntegral_congr_fun measurableSet_Ioi (unit_pointwise c b), hval,
    integral_const_mul] at hV
  refine ⟨?_, ?_⟩
  · have := hI.const_mul (1 / 2 : ℂ)
    simp only [← mul_assoc, one_div, inv_mul_cancel₀ (two_ne_zero' ℂ), one_mul] at this
    exact this
  · rw [← hV]; ring

/-- **[P0.2c]** Pointwise identity for the rescaling `r = M x`. -/
theorem scale_pointwise (c b : ℂ) {M : ℝ} (hM : 0 < M) (x : ℝ) (hx : x ∈ Ioi (0 : ℝ)) :
    ((M * x : ℝ) : ℂ) ^ (c - 1) * (((M * x : ℝ) : ℂ) ^ 2 + (M : ℂ) ^ 2) ^ (-b) =
      (M : ℂ) ^ (c - 1 - 2 * b) * ((x : ℂ) ^ (c - 1) * ((x : ℂ) ^ 2 + 1) ^ (-b)) := by
  have hx0 : 0 < x := hx
  have hMc : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  have e1 : ((M * x : ℝ) : ℂ) ^ 2 + (M : ℂ) ^ 2 =
      ((M ^ (2 : ℝ) : ℝ) : ℂ) * ((x ^ 2 + 1 : ℝ) : ℂ) := by
    rw [Real.rpow_two]; push_cast; ring
  rw [e1, mul_cpow_ofReal_nonneg (by positivity) (by positivity), ← cpow_mul_ofReal_nonneg hM.le,
    ofReal_mul, mul_cpow_ofReal_nonneg hM.le hx0.le]
  have e2 : (M : ℂ) ^ (c - 1 - 2 * b) = (M : ℂ) ^ (c - 1) * (M : ℂ) ^ (((2 : ℝ) : ℂ) * -b) := by
    rw [← cpow_add _ _ hMc]; push_cast; ring_nf
  rw [e2]
  push_cast
  ring

/-- **[P0.2c] Propagator radial integral, `a = 0`:** for `M > 0`, `0 < Re c < 2 Re b`,
`∫₀^∞ r^{c−1}(r²+M²)^{−b} dr = M^{c−2b} Γ(c/2) Γ(b−c/2)/(2Γ(b))` (with integrability). -/
theorem radial_core {c b : ℂ} {M : ℝ} (hM : 0 < M) (h₁ : 0 < c.re) (h₂ : c.re < 2 * b.re) :
    IntegrableOn (fun r : ℝ => (r : ℂ) ^ (c - 1) * ((r : ℂ) ^ 2 + (M : ℂ) ^ 2) ^ (-b)) (Ioi 0) ∧
    ∫ r : ℝ in Ioi 0, (r : ℂ) ^ (c - 1) * ((r : ℂ) ^ 2 + (M : ℂ) ^ 2) ^ (-b) =
      (M : ℂ) ^ (c - 2 * b) * Gamma (c / 2) * Gamma (b - c / 2) / (2 * Gamma b) := by
  obtain ⟨hint, hval⟩ := unit_radial (b := b) h₁ h₂
  set g := fun r : ℝ => (r : ℂ) ^ (c - 1) * ((r : ℂ) ^ 2 + (M : ℂ) ^ 2) ^ (-b) with hg
  have hcomp : ∀ x ∈ Ioi (0 : ℝ), g (M * x) =
      (M : ℂ) ^ (c - 1 - 2 * b) * ((x : ℂ) ^ (c - 1) * ((x : ℂ) ^ 2 + 1) ^ (-b)) := by
    intro x hx
    simp only [hg]
    rw [← scale_pointwise c b hM x hx]
  have hI := integrableOn_Ioi_comp_mul_left_iff g 0 hM
  have hV := integral_comp_mul_left_Ioi g 0 hM
  rw [mul_zero] at hI hV
  rw [integrableOn_congr_fun hcomp measurableSet_Ioi] at hI
  rw [setIntegral_congr_fun measurableSet_Ioi hcomp, integral_const_mul, hval] at hV
  refine ⟨hI.mp (hint.const_mul _), ?_⟩
  have hMc : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  have hb : (c / 2 + (b - c / 2)) = b := by ring
  have hp : 0 < (c / 2).re := by simp; linarith
  have hq : 0 < (b - c / 2).re := by simp; linarith
  have hΓ : Gamma b ≠ 0 := Gamma_ne_zero_of_re_pos (by rw [← hb]; simp; linarith)
  rw [betaIntegral_eq_Gamma_mul_div _ _ hp hq, hb] at hV
  have hM' : (M : ℂ) ^ (c - 2 * b) = M * (M : ℂ) ^ (c - 1 - 2 * b) := by
    rw [show c - 2 * b = (c - 1 - 2 * b) + 1 by ring, cpow_add _ _ hMc, cpow_one]; ring
  have hV' : (M : ℂ)⁻¹ * ∫ r : ℝ in Ioi 0, g r =
      (M : ℂ) ^ (c - 1 - 2 * b) * (Gamma (c / 2) * Gamma (b - c / 2) / Gamma b / 2) := by
    rw [hV, real_smul, ofReal_inv]
  rw [hM']
  field_simp at hV' ⊢
  rw [← hV']

/-- **[P0.2d]** On `(0, ∞)`, `r^{s−1} r^a = r^{(s+a)−1}`. -/
theorem propagator_pointwise (a b s : ℂ) (M : ℝ) (r : ℝ) (hr : r ∈ Ioi (0 : ℝ)) :
    (r : ℂ) ^ (s - 1) * ((r : ℂ) ^ a * ((r : ℂ) ^ 2 + (M : ℂ) ^ 2) ^ (-b)) =
      (r : ℂ) ^ (s + a - 1) * ((r : ℂ) ^ 2 + (M : ℂ) ^ 2) ^ (-b) := by
  have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast (show (0 : ℝ) < r from hr).ne'
  rw [← mul_assoc, ← cpow_add _ _ hr0]
  ring_nf

/-- **[P0.1] Convergence of the propagator radial integral.** For `M > 0` and
`0 < Re(s + a) < 2 Re b`, `r^{s−1} r^a (r² + M²)^{−b}` is integrable on `(0, ∞)`. -/
theorem integrableOn_propagator {a b s : ℂ} {M : ℝ} (hM : 0 < M) (h₁ : 0 < (s + a).re)
    (h₂ : (s + a).re < 2 * b.re) :
    IntegrableOn
      (fun r : ℝ => (r : ℂ) ^ (s - 1) * ((r : ℂ) ^ a * ((r : ℂ) ^ 2 + (M : ℂ) ^ 2) ^ (-b)))
      (Ioi 0) := by
  rw [integrableOn_congr_fun (propagator_pointwise a b s M) measurableSet_Ioi]
  exact (radial_core hM h₁ h₂).1

/-- **[P0.2] Closed form of the propagator radial integral.** For `M > 0` and
`0 < Re(s + a) < 2 Re b`,
`∫₀^∞ r^{s−1} r^a (r² + M²)^{−b} dr = M^{s+a−2b} Γ((s+a)/2) Γ(b − (s+a)/2) / (2 Γ(b))`. -/
theorem radialIntegral_propagator {a b s : ℂ} {M : ℝ} (hM : 0 < M) (h₁ : 0 < (s + a).re)
    (h₂ : (s + a).re < 2 * b.re) :
    radialIntegral s (fun r => (r : ℂ) ^ a * ((r : ℂ) ^ 2 + (M : ℂ) ^ 2) ^ (-b)) =
      propagatorClosedForm (s + a) b M := by
  rw [radialIntegral, setIntegral_congr_fun measurableSet_Ioi (propagator_pointwise a b s M),
    (radial_core hM h₁ h₂).2, propagatorClosedForm]

/-- **[P0a.1] Sphere area at integer dimension.** For `n ≥ 1`,
`2π^{n/2}/Γ(n/2) = n · vol(B¹ ⊂ ℝⁿ)`. -/
theorem sphereArea_natCast (n : ℕ) (hn : 1 ≤ n) :
    sphereArea n = n * (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rw [EuclideanSpace.volume_ball, Fintype.card_fin, ENNReal.ofReal_one, one_pow, one_mul,
    ENNReal.toReal_ofReal (by positivity), sphereArea]
  have hn0 : (n : ℝ) / 2 ≠ 0 := by positivity
  rw [Real.Gamma_add_one hn0]
  have hΓ : Real.Gamma ((n : ℝ) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hpi : (Real.sqrt Real.pi) ^ n = Real.pi ^ ((n : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul Real.pi_pos.le]; ring_nf
  rw [hpi, show ((n : ℂ) / 2) = (((n : ℝ) / 2 : ℝ) : ℂ) by push_cast; rfl, Gamma_ofReal,
    ← ofReal_cpow Real.pi_pos.le]
  have hnc : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hΓc : ((Real.Gamma ((n : ℝ) / 2) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hΓ
  push_cast
  field_simp

/-- **[P0a.2] Polar decomposition.** For `n ≥ 1` and every `f`,
`∫_{ℝⁿ} f(‖x‖) dx = (2π^{n/2}/Γ(n/2)) ∫₀^∞ r^{n−1} f(r) dr`
(both sides use Mathlib's junk value `0` when not integrable; cf. `integral_fun_norm_addHaar`). -/
theorem integral_fun_norm_eq (n : ℕ) (hn : 1 ≤ n) (f : ℝ → ℂ) :
    ∫ x : EuclideanSpace ℝ (Fin n), f ‖x‖ = sphereArea n * radialIntegral n f := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rw [MeasureTheory.integral_fun_norm_addHaar volume f, finrank_euclideanSpace_fin,
    sphereArea_natCast n hn, radialIntegral, measureReal_def]
  have hpt : ∀ r ∈ Ioi (0 : ℝ), r ^ (n - 1) • f r = (r : ℂ) ^ ((n : ℂ) - 1) * f r := by
    intro r _
    rw [real_smul, show (n : ℂ) - 1 = ((n - 1 : ℕ) : ℂ) by push_cast [Nat.cast_sub hn]; ring,
      cpow_natCast]
    push_cast; rfl
  rw [setIntegral_congr_fun measurableSet_Ioi hpt, nsmul_eq_mul, real_smul]
  ring

/-- **[P0a.3] The Euclidean propagator integral at integer dimension.** For `n ≥ 1`,
`M > 0`, `n < 2 Re b`:
`∫_{ℝⁿ} (‖x‖² + M²)^{−b} dx = π^{n/2} Γ(b − n/2) / Γ(b) · M^{n−2b}`. -/
theorem integral_propagator_euclidean (n : ℕ) (hn : 1 ≤ n) {b : ℂ} {M : ℝ} (hM : 0 < M)
    (hb : (n : ℝ) < 2 * b.re) :
    ∫ x : EuclideanSpace ℝ (Fin n), (((‖x‖ ^ 2 + M ^ 2 : ℝ)) : ℂ) ^ (-b) =
      (Real.pi : ℂ) ^ ((n : ℂ) / 2) * Gamma (b - n / 2) / Gamma b *
        (M : ℂ) ^ ((n : ℂ) - 2 * b) := by
  have h₁ : 0 < ((n : ℂ) + 0).re := by simp; exact_mod_cast hn
  have h₂ : ((n : ℂ) + 0).re < 2 * b.re := by simpa using hb
  have hf : (fun r : ℝ => (((r ^ 2 + M ^ 2 : ℝ)) : ℂ) ^ (-b)) =
      fun r : ℝ => (r : ℂ) ^ (0 : ℂ) * ((r : ℂ) ^ 2 + (M : ℂ) ^ 2) ^ (-b) := by
    funext r; simp
  have hΓ : Gamma ((n : ℂ) / 2) ≠ 0 := Gamma_ne_zero_of_re_pos (by simp; exact_mod_cast hn)
  rw [integral_fun_norm_eq n hn (fun r => (((r ^ 2 + M ^ 2 : ℝ)) : ℂ) ^ (-b)), hf,
    radialIntegral_propagator hM h₁ h₂, sphereArea, propagatorClosedForm, add_zero]
  field_simp

end DISFact.DR
