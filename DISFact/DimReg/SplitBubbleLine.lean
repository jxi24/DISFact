import DISFact.DimReg.SplitHardLoopLebesgue
import DISFact.DimReg.SplitLebesgue

/-!
# Chapter 2 — The massless bubble at `r = 1`: one-dimensional analysis (P0.G3 helpers)

Helpers for [P0.G3] (`OpenTasks.lean`, issue #45), route `NOTES/plan-dimreg-open-tasks.md` §T3.
At a parallel point `t ∈ ℝ` (with `t ≠ 0, −q`) the transverse continuation of the massless bubble is
a prefactor times the Feynman-parameter integral

  `g(c, t) = ∫₀¹ x^{a−1} (1 − x)^{b−1} Q_x(t)^c dx`,  `Q_x(t) = x t² + (1 − x)(t + q)²`,

with `c = (s − 1)/2 − a − b`. Here:

* the line integral `∫_ℝ ((t + u)² + m²)^c dt = m^{2c+1} Γ(½) Γ(−c−½)/Γ(−c)` for `Re c < −½`;
* joint integrability on `ℝ × (0, 1)` and the full integral on the strip
  `−min(Re a, Re b) − ½ < Re c < −½` (a Beta integral);
* the UV piece `∫_{t > R}`: integration by parts gives a recurrence `c ↦ c − 1`, which continues
  it meromorphically to all `c` (no Taylor expansion is needed);
* the ball piece `∫_{|t| < R}` is holomorphic for `Re c > −min(Re a, Re b) − ½`.
-/

namespace DISFact.DR

open Complex MeasureTheory Set Filter Topology

/-! ### Definitions -/

/-- **[P0.G3.d1] Feynman weight** `x^{a−1} (1 − x)^{b−1}`. -/
noncomputable def bubW (a b : ℂ) (x : ℝ) : ℂ := (x : ℂ) ^ (a - 1) * ((1 - x : ℝ) : ℂ) ^ (b - 1)

/-- **[P0.G3.d2] Feynman mass** `Q_x(t) = x t² + (1 − x)(t + q)²`. -/
def bubQ (q x t : ℝ) : ℝ := x * t ^ 2 + (1 - x) * (t + q) ^ 2

/-- **[P0.G3.d3] Squared mass after the shift** `m_x² = x (1 − x) q²`. -/
def bubM (q x : ℝ) : ℝ := x * (1 - x) * q ^ 2

/-- **[P0.G3.d4] Feynman-parameter integral at a parallel point**
`g(c, t) = ∫₀¹ x^{a−1} (1 − x)^{b−1} Q_x(t)^c dx`. -/
noncomputable def bubG (a b : ℂ) (q : ℝ) (c : ℂ) (t : ℝ) : ℂ :=
  ∫ x in Ioo (0 : ℝ) 1, bubW a b x * ((bubQ q x t : ℝ) : ℂ) ^ c

/-- **[P0.G3.d5] Line-integral constant** `Γ(½) Γ(−c − ½)/Γ(−c)`. -/
noncomputable def bubK (c : ℂ) : ℂ := Gamma (1 / 2) * Gamma (-c - 1 / 2) / Gamma (-c)

/-- **[P0.G3.h1]** Completing the square: `Q_x(t) = (t + (1 − x) q)² + m_x²`. -/
theorem bubQ_eq (q x t : ℝ) : bubQ q x t = (t + (1 - x) * q) ^ 2 + bubM q x := by
  unfold bubQ bubM; ring

/-- **[P0.G3.h2]** Reflection `t ↦ −t` flips the sign of `q`. -/
theorem bubQ_neg (q x t : ℝ) : bubQ q x (-t) = bubQ (-q) x t := by
  unfold bubQ; ring

/-- **[P0.G3.h3]** `m_x² > 0` on `(0, 1)` for `q ≠ 0`. -/
theorem bubM_pos {q : ℝ} (hq : q ≠ 0) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) : 0 < bubM q x := by
  have := hx.1; have := hx.2
  unfold bubM
  have : 0 < q ^ 2 := by positivity
  have : 0 < 1 - x := by linarith
  positivity

/-- **[P0.G3.h4]** `Q_x(t) > 0` on `(0, 1)` for `q ≠ 0`. -/
theorem bubQ_pos {q : ℝ} (hq : q ≠ 0) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (t : ℝ) :
    0 < bubQ q x t := by
  rw [bubQ_eq]; have := bubM_pos hq hx; positivity

/-- **[P0.G3.h5]** The norm of the Feynman weight: `x^{Re a − 1} (1 − x)^{Re b − 1}` on `(0, 1)`. -/
theorem norm_bubW {a b : ℂ} {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    ‖bubW a b x‖ = x ^ (a.re - 1) * (1 - x) ^ (b.re - 1) := by
  have h1 : 0 < 1 - x := by linarith [hx.2]
  rw [bubW, norm_mul, norm_cpow_eq_rpow_re_of_pos hx.1, norm_cpow_eq_rpow_re_of_pos h1]
  simp

/-! ### Beta integrals -/

/-- **[P0.G3.h6]** `x^{p−1} (1 − x)^{q−1}` is integrable on `(0, 1)` for `p, q > 0`. -/
theorem integrableOn_beta_real {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    IntegrableOn (fun x : ℝ => x ^ (p - 1) * (1 - x) ^ (q - 1)) (Ioo 0 1) := by
  have h := (betaIntegral_convergent (u := (p : ℂ)) (v := (q : ℂ)) (by simpa) (by simpa)).norm
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one] at h
  refine h.congr_fun (fun x hx => ?_) measurableSet_Ioo
  have h1 : 0 < 1 - x := by linarith [hx.2]
  beta_reduce
  rw [norm_mul, show (1 : ℂ) - (x : ℂ) = ((1 - x : ℝ) : ℂ) by push_cast; ring,
    norm_cpow_eq_rpow_re_of_pos hx.1, norm_cpow_eq_rpow_re_of_pos h1]
  simp

/-- **[P0.G3.h7]** The Feynman weight is integrable on `(0, 1)`. -/
theorem integrableOn_bubW {a b : ℂ} (ha : 0 < a.re) (hb : 0 < b.re) :
    IntegrableOn (bubW a b) (Ioo 0 1) := by
  have hm : AEStronglyMeasurable (bubW a b) (volume.restrict (Ioo (0 : ℝ) 1)) := by
    refine Measurable.aestronglyMeasurable ?_
    unfold bubW; fun_prop
  refine Integrable.mono' (integrableOn_beta_real ha hb) hm ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  rw [norm_bubW hx]

/-! ### The line integral -/

/-- **[P0.G3.h8] Half-line integral.** For `M > 0` and `Re c < −½`,
`∫₀^∞ (r² + M²)^c dr = M^{1+2c} Γ(½) Γ(−c−½)/(2 Γ(−c))` ([P0.2c] with `c = 1`, `b = −c`). -/
theorem bub_halfLine {c : ℂ} (hc : c.re < -1 / 2) {M : ℝ} (hM : 0 < M) :
    IntegrableOn (fun r : ℝ => ((r ^ 2 + M ^ 2 : ℝ) : ℂ) ^ c) (Ioi 0) ∧
      ∫ r in Ioi (0 : ℝ), ((r ^ 2 + M ^ 2 : ℝ) : ℂ) ^ c = (M : ℂ) ^ (1 + 2 * c) * bubK c / 2 := by
  obtain ⟨h1, h2⟩ := radial_core (c := 1) (b := -c) hM (by norm_num) (by simp; linarith)
  have e : ∀ r ∈ Ioi (0 : ℝ), (r : ℂ) ^ ((1 : ℂ) - 1) * ((r : ℂ) ^ 2 + (M : ℂ) ^ 2) ^ (-(-c)) =
      ((r ^ 2 + M ^ 2 : ℝ) : ℂ) ^ c := by
    intro r _; simp
  refine ⟨(integrableOn_congr_fun e measurableSet_Ioi).mp h1, ?_⟩
  rw [← setIntegral_congr_fun measurableSet_Ioi e, h2, bubK,
    show (1 : ℂ) - 2 * -c = 1 + 2 * c by ring, show -c - (1 : ℂ) / 2 = -c - 1 / 2 by ring]
  ring

/-- **[P0.G3.h9] Line integral.** For `m² > 0`, `Re c < −½` and any shift `u`,
`∫_ℝ ((t + u)² + m²)^c dt = (m²)^{c+½} Γ(½) Γ(−c−½)/Γ(−c)`. -/
theorem bub_line {c : ℂ} (hc : c.re < -1 / 2) {m2 : ℝ} (hm : 0 < m2) (u : ℝ) :
    Integrable (fun t : ℝ => (((t + u) ^ 2 + m2 : ℝ) : ℂ) ^ c) ∧
      ∫ t, (((t + u) ^ 2 + m2 : ℝ) : ℂ) ^ c = ((m2 : ℝ) : ℂ) ^ (c + 1 / 2) * bubK c := by
  set M := Real.sqrt m2
  have hM : 0 < M := Real.sqrt_pos.mpr hm
  have hM2 : M ^ 2 = m2 := Real.sq_sqrt hm.le
  set h : ℝ → ℂ := fun r => ((r ^ 2 + m2 : ℝ) : ℂ) ^ c
  obtain ⟨hI, hV⟩ := bub_halfLine hc hM
  rw [hM2] at hI hV
  have hneg : ∀ r, h (-r) = h r := fun r => by simp only [h, neg_sq]
  have hIic : IntegrableOn h (Iic 0) := by
    rw [← Measure.map_neg_eq_self (volume : Measure ℝ)]
    let m : MeasurableEmbedding fun x : ℝ => -x := (Homeomorph.neg ℝ).measurableEmbedding
    rw [m.integrableOn_map_iff]
    simp_rw [Function.comp_def, neg_preimage, neg_Iic, neg_zero, hneg]
    exact (integrableOn_Ici_iff_integrableOn_Ioi).mpr hI
  have hint : Integrable h := by
    rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
    exact hIic.union hI
  have hval : ∫ t, h t = ((m2 : ℝ) : ℂ) ^ (c + 1 / 2) * bubK c := by
    rw [← setIntegral_univ, ← Iic_union_Ioi (a := (0 : ℝ)),
      setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi hIic hI]
    have e1 : ∫ t in Iic (0 : ℝ), h t = ∫ t in Ioi (0 : ℝ), h t := by
      rw [← neg_zero, ← integral_comp_neg_Ioi]
      simp only [neg_zero, hneg]
    rw [e1, hV]
    have e2 : ((m2 : ℝ) : ℂ) ^ (c + 1 / 2) = (M : ℂ) ^ (1 + 2 * c) := by
      rw [← hM2, ofReal_pow, sq_cpow_ofReal hM.le]
      ring_nf
    rw [e2]; ring
  refine ⟨hint.comp_add_right u, ?_⟩
  rw [← hval]
  exact integral_add_right_eq_self h u

/-- **[P0.G3.h10]** For a nonnegative real integrand, `∫ ‖f‖ = ‖∫ f‖`. -/
theorem integral_norm_ofReal_eq {f : ℝ → ℝ} (hf : ∀ t, 0 ≤ f t) :
    ∫ t, ‖((f t : ℝ) : ℂ)‖ = ‖∫ t, ((f t : ℝ) : ℂ)‖ := by
  rw [integral_complex_ofReal, norm_real, Real.norm_of_nonneg (integral_nonneg hf)]
  exact integral_congr_ae (Eventually.of_forall fun t => by
    simp only [norm_real, Real.norm_of_nonneg (hf t)])

/-- **[P0.G3.h11]** The line integral of the norm: for `m² > 0`, `Re c < −½`,
`∫_ℝ ‖((t + u)² + m²)^c‖ dt = (m²)^{Re c + ½} ‖Γ(½) Γ(−Re c−½)/Γ(−Re c)‖`. -/
theorem bub_line_norm {c : ℂ} (hc : c.re < -1 / 2) {m2 : ℝ} (hm : 0 < m2) (u : ℝ) :
    ∫ t, ‖(((t + u) ^ 2 + m2 : ℝ) : ℂ) ^ c‖ = m2 ^ (c.re + 1 / 2) * ‖bubK (c.re : ℂ)‖ := by
  have hpos : ∀ t : ℝ, 0 < (t + u) ^ 2 + m2 := fun t => by positivity
  have e : ∀ t : ℝ, ‖(((t + u) ^ 2 + m2 : ℝ) : ℂ) ^ c‖ =
      ‖((((t + u) ^ 2 + m2) ^ c.re : ℝ) : ℂ)‖ := fun t => by
    rw [norm_cpow_eq_rpow_re_of_pos (hpos t), norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg (hpos t).le _)]
  simp_rw [e]
  rw [integral_norm_ofReal_eq fun t => Real.rpow_nonneg (hpos t).le _]
  have e2 : ∀ t : ℝ, ((((t + u) ^ 2 + m2) ^ c.re : ℝ) : ℂ) =
      (((t + u) ^ 2 + m2 : ℝ) : ℂ) ^ ((c.re : ℝ) : ℂ) := fun t =>
    ofReal_cpow (hpos t).le _
  simp_rw [e2]
  rw [(bub_line (c := (c.re : ℂ)) (by simpa using hc) hm u).2, norm_mul,
    norm_cpow_eq_rpow_re_of_pos hm]
  simp

/-- **[P0.G3.d6] The integrand on `ℝ × (0, 1)`:** `(t, x) ↦ x^{a−1} (1 − x)^{b−1} Q_x(t)^c`. -/
noncomputable def bubH (a b : ℂ) (q : ℝ) (c : ℂ) (z : ℝ × ℝ) : ℂ :=
  bubW a b z.2 * ((bubQ q z.2 z.1 : ℝ) : ℂ) ^ c

/-- **[P0.G3.h12]** `bubH` is measurable. -/
theorem measurable_bubH (a b : ℂ) (q : ℝ) (c : ℂ) : Measurable (bubH a b q c) := by
  unfold bubH bubW bubQ; fun_prop

/-- **[P0.G3.h13] Joint integrability on the strip.** For `q ≠ 0`, `Re c < −½`,
`Re a + Re c + ½ > 0` and `Re b + Re c + ½ > 0`, `bubH` is integrable on `ℝ × (0, 1)`. -/
theorem integrable_bubH (a b : ℂ) {q : ℝ} (hq : q ≠ 0) {c : ℂ} (hc : c.re < -1 / 2)
    (hac : 0 < a.re + c.re + 1 / 2) (hbc : 0 < b.re + c.re + 1 / 2) :
    Integrable (bubH a b q c) (volume.prod (volume.restrict (Ioo (0 : ℝ) 1))) := by
  rw [integrable_prod_iff' (measurable_bubH a b q c).aestronglyMeasurable]
  have hQ : ∀ x t, bubH a b q c (t, x) =
      bubW a b x * ((((t + (1 - x) * q) ^ 2 + bubM q x : ℝ) : ℂ) ^ c) := fun x t => by
    simp only [bubH, bubQ_eq]
  refine ⟨?_, ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    simp_rw [hQ]
    exact (bub_line hc (bubM_pos hq hx) ((1 - x) * q)).1.const_mul _
  · set σ := c.re
    set K := ‖bubK (σ : ℂ)‖ * (q ^ 2) ^ (σ + 1 / 2)
    have hB := (integrableOn_beta_real hac hbc).const_mul K
    refine Integrable.congr hB ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have h1 : 0 < 1 - x := by linarith [hx.2]
    simp_rw [hQ, norm_mul]
    rw [integral_const_mul, bub_line_norm hc (bubM_pos hq hx), norm_bubW hx, bubM,
      Real.mul_rpow (mul_nonneg hx.1.le h1.le) (sq_nonneg q), Real.mul_rpow hx.1.le h1.le]
    have ex : x ^ (a.re + σ + 1 / 2 - 1) = x ^ (a.re - 1) * x ^ (σ + 1 / 2) := by
      rw [← Real.rpow_add hx.1]; ring_nf
    have ey : (1 - x) ^ (b.re + σ + 1 / 2 - 1) = (1 - x) ^ (b.re - 1) * (1 - x) ^ (σ + 1 / 2) := by
      rw [← Real.rpow_add h1]; ring_nf
    rw [ex, ey]
    simp only [K]
    ring

/-- **[P0.G3.h14]** On `(0, 1)`: `x^{a−1}(1 − x)^{b−1} (m_x²)^{c+½}
= (q²)^{c+½} x^{(a+c+½)−1} (1 − x)^{(b+c+½)−1}`. -/
theorem bubW_mul_bubM_cpow (a b : ℂ) (q : ℝ) (c : ℂ) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    bubW a b x * ((bubM q x : ℝ) : ℂ) ^ (c + 1 / 2) =
      ((q ^ 2 : ℝ) : ℂ) ^ (c + 1 / 2) *
        ((x : ℂ) ^ (a + c + 1 / 2 - 1) * (1 - (x : ℂ)) ^ (b + c + 1 / 2 - 1)) := by
  have h1 : 0 < 1 - x := by linarith [hx.2]
  have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast hx.1.ne'
  have h10 : ((1 - x : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h1.ne'
  rw [show ((bubM q x : ℝ) : ℂ) = ((x * (1 - x) : ℝ) : ℂ) * ((q ^ 2 : ℝ) : ℂ) by
      simp [bubM],
    mul_cpow_ofReal_nonneg (mul_nonneg hx.1.le h1.le) (sq_nonneg q), ofReal_mul,
    mul_cpow_ofReal_nonneg hx.1.le h1.le, show (1 : ℂ) - (x : ℂ) = ((1 - x : ℝ) : ℂ) by push_cast; ring,
    show a + c + 1 / 2 - 1 = (a - 1) + (c + 1 / 2) by ring,
    show b + c + 1 / 2 - 1 = (b - 1) + (c + 1 / 2) by ring, cpow_add (a - 1) (c + 1 / 2) hx0,
    cpow_add (b - 1) (c + 1 / 2) h10, bubW]
  ring

/-- **[P0.G3.h15] The full integral on the strip** (T3b). For `q ≠ 0`, `Re c < −½`,
`Re a + Re c + ½ > 0`, `Re b + Re c + ½ > 0`: `g(c, ·)` is integrable on `ℝ` and
`∫_ℝ g(c, t) dt = Γ(½) Γ(−c−½)/Γ(−c) · (q²)^{c+½} · Γ(a+c+½) Γ(b+c+½)/Γ(a+b+2c+1)`. -/
theorem bub_full (a b : ℂ) {q : ℝ} (hq : q ≠ 0) {c : ℂ} (hc : c.re < -1 / 2)
    (hac : 0 < a.re + c.re + 1 / 2) (hbc : 0 < b.re + c.re + 1 / 2) :
    Integrable (bubG a b q c) ∧ ∫ t, bubG a b q c t = bubK c * ((q ^ 2 : ℝ) : ℂ) ^ (c + 1 / 2) *
      (Gamma (a + c + 1 / 2) * Gamma (b + c + 1 / 2) / Gamma (a + b + 2 * c + 1)) := by
  have hΦ := integrable_bubH a b hq hc hac hbc
  have eG : bubG a b q c = fun t => ∫ x, bubH a b q c (t, x) ∂(volume.restrict (Ioo (0 : ℝ) 1)) :=
    rfl
  refine ⟨eG ▸ hΦ.integral_prod_left, ?_⟩
  have hsw := integral_integral_swap (f := fun t x => bubH a b q c (t, x)) hΦ
  rw [eG, hsw]
  have hin : ∀ x ∈ Ioo (0 : ℝ) 1, ∫ t, bubH a b q c (t, x) =
      ((q ^ 2 : ℝ) : ℂ) ^ (c + 1 / 2) * bubK c *
        ((x : ℂ) ^ (a + c + 1 / 2 - 1) * (1 - (x : ℂ)) ^ (b + c + 1 / 2 - 1)) := by
    intro x hx
    simp only [bubH, bubQ_eq]
    rw [integral_const_mul, (bub_line hc (bubM_pos hq hx) ((1 - x) * q)).2, ← mul_assoc,
      bubW_mul_bubM_cpow a b q c hx]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioo hin, integral_const_mul,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one, ← betaIntegral,
    betaIntegral_eq_Gamma_mul_div _ _ (by simp; linarith) (by simp; linarith),
    show a + c + 1 / 2 + (b + c + 1 / 2) = a + b + 2 * c + 1 by ring]
  ring

end DISFact.DR
