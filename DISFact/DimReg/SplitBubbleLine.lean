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
    mul_cpow_ofReal_nonneg hx.1.le h1.le,
    show (1 : ℂ) - (x : ℂ) = ((1 - x : ℝ) : ℂ) by push_cast; ring,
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

/-! ### Continuation by a recurrence -/

/-- **[P0.G3.d7] Iterated recurrence:** `Ψ₀(N, c) = 𝒥_N(c)`,
`Ψ_{K+1}(N, c) = A(c) Ψ_K(N + 1, c − 1) + B_N(c)`. -/
noncomputable def recIter (J B : ℕ → ℂ → ℂ) (A : ℂ → ℂ) : ℕ → ℕ → ℂ → ℂ
  | 0, N, c => J N c
  | K + 1, N, c => A c * recIter J B A K (N + 1) (c - 1) + B N c

/-- **[P0.G3.h16]** `Ψ_K(N, ·)` is meromorphic on `Re c < c₀ + K`. -/
theorem meromorphicAt_recIter {J B : ℕ → ℂ → ℂ} {A : ℂ → ℂ} {c₀ : ℝ}
    (hJ : ∀ N, ∀ c : ℂ, c.re < c₀ → MeromorphicAt (J N) c) (hA : MeromorphicOn A univ)
    (hB : ∀ N, MeromorphicOn (B N) univ) :
    ∀ (K : ℕ) N, ∀ c : ℂ, c.re < c₀ + K → MeromorphicAt (recIter J B A K N) c := by
  intro K
  induction K with
  | zero => intro N c hc; simpa [recIter] using hJ N c (by simpa using hc)
  | succ K ih =>
    intro N c hc
    have h0 : MeromorphicAt (recIter J B A K (N + 1)) ((fun c : ℂ => c - 1) c) :=
      ih (N + 1) (c - 1) (by simp; push_cast at hc; linarith)
    have hg : AnalyticAt ℂ (fun c : ℂ => c - 1) c := by fun_prop
    have h1 : MeromorphicAt (recIter J B A K (N + 1) ∘ fun c : ℂ => c - 1) c :=
      MeromorphicAt.comp_analyticAt (g := fun c : ℂ => c - 1) (x := c) h0 hg
    have e : recIter J B A (K + 1) N = fun c => A c * recIter J B A K (N + 1) (c - 1) + B N c :=
      rfl
    rw [e]
    exact ((hA c trivial).mul h1).add (hB N c trivial)

/-- **[P0.G3.h17]** One more step of the recurrence does not change `Ψ_K(N, c)` for
`Re c < c₀ + K`. -/
theorem recIter_succ_eq {J B : ℕ → ℂ → ℂ} {A : ℂ → ℂ} {c₀ : ℝ}
    (hrec : ∀ N, ∀ c : ℂ, c.re < c₀ → J N c = A c * J (N + 1) (c - 1) + B N c) :
    ∀ (K : ℕ) N, ∀ c : ℂ, c.re < c₀ + K → recIter J B A (K + 1) N c = recIter J B A K N c := by
  intro K
  induction K with
  | zero => intro N c hc; simp only [recIter]; exact (hrec N c (by simpa using hc)).symm
  | succ K ih =>
    intro N c hc
    have h := ih (N + 1) (c - 1) (by simp; push_cast at hc; linarith)
    change A c * recIter J B A (K + 1) (N + 1) (c - 1) + B N c =
      A c * recIter J B A K (N + 1) (c - 1) + B N c
    rw [h]

/-- **[P0.G3.h18]** Any number of further steps does not change `Ψ_K(N, c)` for
`Re c < c₀ + K`. -/
theorem recIter_add_eq {J B : ℕ → ℂ → ℂ} {A : ℂ → ℂ} {c₀ : ℝ}
    (hrec : ∀ N, ∀ c : ℂ, c.re < c₀ → J N c = A c * J (N + 1) (c - 1) + B N c) (j : ℕ) :
    ∀ (K : ℕ) N, ∀ c : ℂ, c.re < c₀ + K → recIter J B A (K + j) N c = recIter J B A K N c := by
  induction j with
  | zero => intro K N c _; rfl
  | succ j ih =>
    intro K N c hc
    rw [← add_assoc, recIter_succ_eq hrec (K + j) N c
      (by push_cast; linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]),
      ih K N c hc]

/-- **[P0.G3.h19] Meromorphic continuation by a recurrence.** If every `𝒥_N` is meromorphic on
`Re c < c₀`, `A` and every `B_N` are meromorphic on `ℂ`, and
`𝒥_N(c) = A(c) 𝒥_{N+1}(c − 1) + B_N(c)` for `Re c < c₀`, then `𝒥₀` agrees on `Re c < c₀` with a
function meromorphic on `ℂ`. -/
theorem exists_meromorphic_of_recurrence {J B : ℕ → ℂ → ℂ} {A : ℂ → ℂ} {c₀ : ℝ}
    (hJ : ∀ N, ∀ c : ℂ, c.re < c₀ → MeromorphicAt (J N) c) (hA : MeromorphicOn A univ)
    (hB : ∀ N, MeromorphicOn (B N) univ)
    (hrec : ∀ N, ∀ c : ℂ, c.re < c₀ → J N c = A c * J (N + 1) (c - 1) + B N c) :
    ∃ G : ℂ → ℂ, MeromorphicOn G univ ∧ ∀ c : ℂ, c.re < c₀ → G c = J 0 c := by
  set κ : ℂ → ℕ := fun c => ⌈c.re - c₀⌉₊ + 1
  have hκ : ∀ c : ℂ, c.re < c₀ + κ c := fun c => by
    have := Nat.le_ceil (c.re - c₀)
    simp only [κ]; push_cast; linarith
  refine ⟨fun c => recIter J B A (κ c) 0 c, fun c₁ _ => ?_, fun c hc => ?_⟩
  · set K₁ := ⌈c₁.re + 1 - c₀⌉₊ + 1
    have hK₁ : c₁.re < c₀ + K₁ := by
      have := Nat.le_ceil (c₁.re + 1 - c₀)
      simp only [K₁]; push_cast; linarith
    have hloc : ∀ᶠ c in 𝓝 c₁, recIter J B A K₁ 0 c = recIter J B A (κ c) 0 c := by
      filter_upwards [(isOpen_lt continuous_re continuous_const).mem_nhds
        (show c₁ ∈ {c : ℂ | c.re < c₁.re + 1} by simp)] with c hc
      have hle : κ c ≤ K₁ := by
        simp only [κ, K₁]
        have hc' : c.re < c₁.re + 1 := hc
        exact Nat.add_le_add_right (Nat.ceil_mono (by linarith)) 1
      have h := recIter_add_eq hrec (K₁ - κ c) (κ c) 0 c (hκ c)
      rwa [Nat.add_sub_cancel' hle] at h
    exact (meromorphicAt_recIter hJ hA hB K₁ 0 c₁ hK₁).congr
      (hloc.filter_mono nhdsWithin_le_nhds)
  · have h := recIter_add_eq hrec (κ c) 0 0 c (by simpa using hc)
    rw [zero_add] at h
    exact h

/-! ### Holomorphic parameter integrals over `(0, 1)` -/

/-- **[P0.G3.h20]** `c ↦ ∫₀¹ ψ(x) φ(x)^c dx` is entire when `ψ` is integrable and `φ` stays in a
fixed interval `[lo, hi]`, `lo > 0`; the integrand is integrable for every `c`. -/
theorem differentiable_integral_Ioo_cpow {ψ : ℝ → ℂ} (hψ : IntegrableOn ψ (Ioo 0 1)) {φ : ℝ → ℝ}
    (hφ : Measurable φ) {lo hi : ℝ} (hlo : 0 < lo) (hφb : ∀ x ∈ Ioo (0 : ℝ) 1, φ x ∈ Icc lo hi) :
    (∀ c : ℂ, IntegrableOn (fun x => ψ x * ((φ x : ℝ) : ℂ) ^ c) (Ioo 0 1)) ∧
      Differentiable ℂ fun c : ℂ => ∫ x in Ioo (0 : ℝ) 1, ψ x * ((φ x : ℝ) : ℂ) ^ c := by
  have hmeas : ∀ c : ℂ, AEStronglyMeasurable (fun x => ψ x * ((φ x : ℝ) : ℂ) ^ c)
      (volume.restrict (Ioo (0 : ℝ) 1)) := fun c =>
    hψ.aestronglyMeasurable.mul ((measurable_ofReal.comp hφ).pow_const c).aestronglyMeasurable
  have hnorm : ∀ x ∈ Ioo (0 : ℝ) 1, ‖((φ x : ℝ) : ℂ)‖ ∈ Icc lo hi := fun x hx => by
    have h := hφb x hx
    rw [norm_real, Real.norm_of_nonneg (hlo.le.trans h.1)]; exact h
  have hbd : ∀ c₀ c : ℂ, ‖c - c₀‖ < 1 → ∀ x ∈ Ioo (0 : ℝ) 1,
      ‖ψ x * ((φ x : ℝ) : ℂ) ^ c‖ ≤ ‖ψ x‖ * cpowBound lo hi c₀ := fun c₀ c hc x hx => by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (norm_cpow_le_cpowBound hlo (hnorm x hx) hc) (norm_nonneg _)
  refine ⟨fun c => ?_, fun c₀ => ?_⟩
  · refine Integrable.mono' (hψ.norm.mul_const (cpowBound lo hi c)) (hmeas c) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact hbd c c (by simp) x hx
  · refine differentiableAt_integral_of_holo one_pos
      (bound := fun x => ‖ψ x‖ * cpowBound lo hi c₀) (hψ.norm.mul_const _)
      (fun c _ => hmeas c) ?_ ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      have h0 : ((φ x : ℝ) : ℂ) ≠ 0 := by
        exact_mod_cast (hlo.trans_le (hφb x hx).1).ne'
      exact ((differentiable_id.const_cpow (Or.inl h0)).const_mul (ψ x)).differentiableOn
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx c hc
      rw [Metric.mem_ball, dist_eq_norm] at hc
      exact hbd c₀ c hc x hx

/-! ### Bounds in the UV region -/

/-- **[P0.G3.h21]** For `t ≥ R ≥ 2|u| + 1`: `t/2 ≤ t + u` and `1 ≤ t + u`. -/
theorem bub_uv_lin {u R t : ℝ} (hR : 2 * |u| + 1 ≤ R) (ht : R ≤ t) : t / 2 ≤ t + u ∧ 1 ≤ t + u := by
  have := neg_abs_le u
  have := abs_nonneg u
  constructor <;> linarith

/-- **[P0.G3.h22]** For `t ≥ R ≥ 2|u| + 1`, `m ≥ 0` and `Re c ≤ σ ≤ 0`:
`‖((t + u)² + m)^c‖ ≤ (t/2)^{2σ}`. -/
theorem bub_uv_bound {u R t m : ℝ} (hR : 2 * |u| + 1 ≤ R) (ht : R ≤ t) (hm : 0 ≤ m) {c : ℂ}
    {σ : ℝ} (hcσ : c.re ≤ σ) (hσ : σ ≤ 0) :
    ‖(((t + u) ^ 2 + m : ℝ) : ℂ) ^ c‖ ≤ (t / 2) ^ (2 * σ) := by
  obtain ⟨h1, h2⟩ := bub_uv_lin hR ht
  have ht2 : 0 < t / 2 := by linarith [abs_nonneg u]
  have hQ1 : 1 ≤ (t + u) ^ 2 + m := by nlinarith
  have hQ2 : (t / 2) ^ 2 ≤ (t + u) ^ 2 + m := by nlinarith
  rw [norm_cpow_eq_rpow_re_of_pos (by linarith)]
  calc ((t + u) ^ 2 + m) ^ c.re ≤ ((t + u) ^ 2 + m) ^ σ :=
        Real.rpow_le_rpow_of_exponent_le hQ1 hcσ
    _ ≤ ((t / 2) ^ 2) ^ σ := Real.rpow_le_rpow_of_nonpos (by positivity) hQ2 hσ
    _ = (t / 2) ^ (2 * σ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul ht2.le]; norm_num

/-- **[P0.G3.h23]** `(t/2)^{2σ}` is integrable on `(R, ∞)` for `σ < −½`, `R > 0`. -/
theorem integrableOn_half_rpow {σ : ℝ} (hσ : σ < -1 / 2) {R : ℝ} (hR : 0 < R) :
    IntegrableOn (fun t : ℝ => (t / 2) ^ (2 * σ)) (Ioi R) := by
  have h := (integrableOn_Ioi_rpow_of_lt (a := 2 * σ) (by linarith) hR).const_mul
    ((1 / 2 : ℝ) ^ (2 * σ))
  refine IntegrableOn.congr_fun (f := fun t : ℝ => (1 / 2 : ℝ) ^ (2 * σ) * t ^ (2 * σ)) h
    (fun t ht => ?_) measurableSet_Ioi
  have : (0 : ℝ) < t := hR.trans ht
  simp only
  rw [div_eq_mul_one_div t 2, Real.mul_rpow this.le (by norm_num)]
  ring

/-- **[P0.G3.h24a]** Derivative of `t ↦ (t + u) ((t + u)² + m)^c` where `(t + u)² + m > 0`:
`(1 + 2c) Q^c − 2c m Q^{c−1}`. -/
theorem bub_hasDerivAt {u m t : ℝ} (hQ : 0 < (t + u) ^ 2 + m) (c : ℂ) :
    HasDerivAt (fun t : ℝ => ((t + u : ℝ) : ℂ) * (((t + u) ^ 2 + m : ℝ) : ℂ) ^ c)
      ((1 + 2 * c) * (((t + u) ^ 2 + m : ℝ) : ℂ) ^ c -
        2 * c * m * (((t + u) ^ 2 + m : ℝ) : ℂ) ^ (c - 1)) t := by
  set X : ℂ := (((t + u) ^ 2 + m : ℝ) : ℂ) with hX
  have hX0 : X ≠ 0 := by rw [hX]; exact_mod_cast hQ.ne'
  have h1 : HasDerivAt (fun t : ℝ => (((t + u) ^ 2 + m : ℝ) : ℂ)) (((2 * (t + u) : ℝ)) : ℂ) t := by
    have : HasDerivAt (fun t : ℝ => (t + u) ^ 2 + m) (2 * (t + u)) t := by
      have := (((hasDerivAt_id t).add_const u).pow 2).add_const m
      simpa using this
    exact this.ofReal_comp
  have hcp : HasDerivAt (fun z : ℂ => z ^ c) (c * X ^ (c - 1)) X :=
    (hasStrictDerivAt_cpow_const (ofReal_mem_slitPlane.mpr hQ)).hasDerivAt
  have h2 := hcp.comp t h1
  have h3 : HasDerivAt (fun t : ℝ => ((t + u : ℝ) : ℂ)) 1 t := by
    have := ((hasDerivAt_id t).add_const u).ofReal_comp
    simpa using this
  have h4 := h3.mul h2
  refine h4.congr_deriv ?_
  simp only [Function.comp_apply, ← hX]
  have hsub : X ^ (c - 1) = X ^ c / X := by rw [cpow_sub _ _ hX0, cpow_one]
  have key : ((t + u : ℝ) : ℂ) ^ 2 = X - m := by rw [hX]; push_cast; ring
  rw [hsub]
  field_simp
  push_cast at key ⊢
  linear_combination (2 * c * X ^ c) * key

/-- **[P0.G3.h24] Integration by parts in the UV region.** For `Re c < −½`, `m ≥ 0` and
`R ≥ 2|u| + 1`, with `Q(t) = (t + u)² + m`:
`(1 + 2c) ∫_R^∞ Q^c = −(R + u) Q(R)^c + 2c m ∫_R^∞ Q^{c−1}` (both integrals converge). -/
theorem bub_ibp {c : ℂ} (hc : c.re < -1 / 2) {u m R : ℝ} (hm : 0 ≤ m) (hR : 2 * |u| + 1 ≤ R) :
    IntegrableOn (fun t : ℝ => (((t + u) ^ 2 + m : ℝ) : ℂ) ^ c) (Ioi R) ∧
    (1 + 2 * c) * ∫ t in Ioi R, (((t + u) ^ 2 + m : ℝ) : ℂ) ^ c =
      -(((R + u : ℝ) : ℂ) * (((R + u) ^ 2 + m : ℝ) : ℂ) ^ c) +
        2 * c * m * ∫ t in Ioi R, (((t + u) ^ 2 + m : ℝ) : ℂ) ^ (c - 1) := by
  have hR0 : 0 < R := by linarith [abs_nonneg u]
  set Q : ℝ → ℝ := fun t => (t + u) ^ 2 + m
  have hint : ∀ c : ℂ, c.re < -1 / 2 → IntegrableOn (fun t : ℝ => ((Q t : ℝ) : ℂ) ^ c) (Ioi R) :=
    fun c hc => by
      refine Integrable.mono' (integrableOn_half_rpow hc hR0) ?_ ?_
      · exact (((measurable_ofReal.comp (by fun_prop : Measurable Q)).pow_const c)
          ).aestronglyMeasurable
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        exact bub_uv_bound hR (le_of_lt ht) hm le_rfl (by linarith)
  have hc1 : (c - 1).re < -1 / 2 := by simp; linarith
  refine ⟨hint c hc, ?_⟩
  have hQpos : ∀ t, R ≤ t → 0 < Q t := fun t ht => by
    have := (bub_uv_lin hR ht).2; simp only [Q]; nlinarith
  set f : ℝ → ℂ := fun t => ((t + u : ℝ) : ℂ) * ((Q t : ℝ) : ℂ) ^ c
  set f' : ℝ → ℂ := fun t =>
    (1 + 2 * c) * ((Q t : ℝ) : ℂ) ^ c - 2 * c * m * ((Q t : ℝ) : ℂ) ^ (c - 1)
  have hderiv : ∀ t, R ≤ t → HasDerivAt f (f' t) t := fun t ht =>
    bub_hasDerivAt (hQpos t ht) c
  have hlim : Tendsto f atTop (𝓝 0) := by
    have hpos : 0 < -(2 * c.re + 1) := by linarith
    have hT : Tendsto (fun t : ℝ => 4 * (t / 2) ^ (2 * c.re + 1)) atTop (𝓝 0) := by
      have := (tendsto_rpow_neg_atTop hpos).comp (tendsto_id.atTop_div_const two_pos)
      simpa [neg_neg] using this.const_mul 4
    refine squeeze_zero_norm' ?_ hT
    filter_upwards [eventually_ge_atTop R] with t ht
    obtain ⟨h1, h2⟩ := bub_uv_lin hR ht
    have ht2 : 0 < t / 2 := by linarith
    simp only [f, norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos (by linarith : (0 : ℝ) < t + u)]
    have hb := bub_uv_bound hR ht hm le_rfl (by linarith : c.re ≤ 0)
    have htu : t + u ≤ 4 * (t / 2) := by have := le_abs_self u; linarith
    calc (t + u) * ‖((Q t : ℝ) : ℂ) ^ c‖ ≤ (4 * (t / 2)) * (t / 2) ^ (2 * c.re) :=
          mul_le_mul htu hb (norm_nonneg _) (by positivity)
      _ = 4 * (t / 2) ^ (2 * c.re + 1) := by
          rw [Real.rpow_add ht2, Real.rpow_one]; ring
  have hf'int : IntegrableOn f' (Ioi R) :=
    ((hint c hc).const_mul _).sub ((hint (c - 1) hc1).const_mul _)
  have hibp := integral_Ioi_of_hasDerivAt_of_tendsto
    (hderiv R le_rfl).continuousAt.continuousWithinAt (fun t ht => hderiv t (le_of_lt ht))
    hf'int hlim
  simp only [f'] at hibp
  rw [integral_sub ((hint c hc).const_mul _) ((hint (c - 1) hc1).const_mul _), integral_const_mul,
    integral_const_mul, zero_sub] at hibp
  simp only [f] at hibp
  linear_combination hibp

/-! ### The UV piece -/

/-- **[P0.G3.d8] UV integrand** on `(0, 1) × (R, ∞)`: `x^{a−1}(1 − x)^{b−1} (m_x²)^N Q_x(t)^c`. -/
noncomputable def bubF (a b : ℂ) (q : ℝ) (N : ℕ) (c : ℂ) (z : ℝ × ℝ) : ℂ :=
  bubW a b z.1 * ((bubM q z.1 : ℝ) : ℂ) ^ N * ((bubQ q z.1 z.2 : ℝ) : ℂ) ^ c

/-- **[P0.G3.d9] The measure on `(0, 1) × (R, ∞)`.** -/
noncomputable def bubMu (R : ℝ) : Measure (ℝ × ℝ) :=
  (volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioi R))

/-- **[P0.G3.d10] UV integrals** `𝒥_N(c) = ∫₀¹ ∫_R^∞ x^{a−1}(1 − x)^{b−1} (m_x²)^N Q_x(t)^c`. -/
noncomputable def bubJ (a b : ℂ) (q R : ℝ) (N : ℕ) (c : ℂ) : ℂ :=
  ∫ z, bubF a b q N c z ∂bubMu R

/-- **[P0.G3.d11] Boundary terms**
`E_N(c) = ∫₀¹ x^{a−1}(1 − x)^{b−1} (m_x²)^N (R + (1 − x) q) Q_x(R)^c`. -/
noncomputable def bubE (a b : ℂ) (q R : ℝ) (N : ℕ) (c : ℂ) : ℂ :=
  ∫ x in Ioo (0 : ℝ) 1, bubW a b x * ((bubM q x : ℝ) : ℂ) ^ N * ((R + (1 - x) * q : ℝ) : ℂ) *
    ((bubQ q x R : ℝ) : ℂ) ^ c

/-- **[P0.G3.h25]** Almost every point of `(0, 1) × (R, ∞)` lies in it. -/
theorem ae_bubMu (R : ℝ) : ∀ᵐ z ∂bubMu R, z.1 ∈ Ioo (0 : ℝ) 1 ∧ z.2 ∈ Ioi R := by
  rw [bubMu, Measure.prod_restrict]
  filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioi)] with z hz
  exact hz

/-- **[P0.G3.h26]** `0 ≤ m_x² ≤ q²` on `(0, 1)`. -/
theorem bubM_mem {q x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) : 0 ≤ bubM q x ∧ bubM q x ≤ q ^ 2 := by
  have h0 := hx.1; have h1 := hx.2
  unfold bubM
  constructor
  · have : 0 < 1 - x := by linarith
    positivity
  · have : x * (1 - x) ≤ 1 := by nlinarith
    nlinarith [sq_nonneg q]

/-- **[P0.G3.h27]** `2|(1 − x) q| + 1 ≤ R` on `(0, 1)` when `2|q| + 1 ≤ R`. -/
theorem bub_shift_le {q R x : ℝ} (hR : 2 * |q| + 1 ≤ R) (hx : x ∈ Ioo (0 : ℝ) 1) :
    2 * |(1 - x) * q| + 1 ≤ R := by
  have h1 : 0 < 1 - x := by linarith [hx.2]
  rw [abs_mul, abs_of_pos h1]
  nlinarith [abs_nonneg q, hx.1]

/-- **[P0.G3.h28] UV bound:** for `Re c ≤ σ ≤ 0`, a.e. on `(0, 1) × (R, ∞)`,
`‖bubF‖ ≤ ‖w(x)‖ (q²)^N (t/2)^{2σ}`. -/
theorem norm_bubF_le (a b : ℂ) {q R : ℝ} (hR : 2 * |q| + 1 ≤ R) (N : ℕ) {c : ℂ} {σ : ℝ}
    (hcσ : c.re ≤ σ) (hσ : σ ≤ 0) {z : ℝ × ℝ} (hz : z.1 ∈ Ioo (0 : ℝ) 1 ∧ z.2 ∈ Ioi R) :
    ‖bubF a b q N c z‖ ≤ ‖bubW a b z.1‖ * (q ^ 2) ^ N * (z.2 / 2) ^ (2 * σ) := by
  obtain ⟨hm0, hm1⟩ := bubM_mem (q := q) hz.1
  rw [bubF, norm_mul, norm_mul, norm_pow, norm_real, Real.norm_of_nonneg hm0, bubQ_eq]
  refine mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hm0 hm1 N) (norm_nonneg _))
    (bub_uv_bound (bub_shift_le hR hz.1) (le_of_lt hz.2) hm0 hcσ hσ) (norm_nonneg _)
    (by positivity)

/-- **[P0.G3.h29]** The UV bound is integrable for `σ < −½`. -/
theorem integrable_bubF_bound {a b : ℂ} (ha : 0 < a.re) (hb : 0 < b.re) (q : ℝ) {R : ℝ}
    (hR0 : 0 < R) (N : ℕ) {σ : ℝ} (hσ : σ < -1 / 2) :
    Integrable (fun z : ℝ × ℝ => ‖bubW a b z.1‖ * (q ^ 2) ^ N * (z.2 / 2) ^ (2 * σ)) (bubMu R) :=
  ((integrableOn_bubW ha hb).norm.mul_const ((q ^ 2) ^ N)).mul_prod
    (integrableOn_half_rpow hσ hR0)

/-- **[P0.G3.h30]** `bubF` is measurable. -/
theorem measurable_bubF (a b : ℂ) (q : ℝ) (N : ℕ) (c : ℂ) : Measurable (bubF a b q N c) := by
  unfold bubF bubW bubM bubQ; fun_prop

/-- **[P0.G3.h31]** `bubF` is integrable on `(0, 1) × (R, ∞)` for `Re c < −½`. -/
theorem integrable_bubF {a b : ℂ} (ha : 0 < a.re) (hb : 0 < b.re) {q R : ℝ}
    (hR : 2 * |q| + 1 ≤ R) (N : ℕ) {c : ℂ} (hc : c.re < -1 / 2) :
    Integrable (bubF a b q N c) (bubMu R) := by
  have hR0 : 0 < R := by linarith [abs_nonneg q]
  refine (integrable_bubF_bound ha hb q hR0 N hc).mono'
    (measurable_bubF a b q N c).aestronglyMeasurable ?_
  filter_upwards [ae_bubMu R] with z hz
  exact norm_bubF_le a b hR N le_rfl (by linarith) hz

/-- **[P0.G3.h32] `𝒥_N` is holomorphic on `Re c < −½`.** -/
theorem differentiableAt_bubJ {a b : ℂ} (ha : 0 < a.re) (hb : 0 < b.re) {q R : ℝ}
    (hR : 2 * |q| + 1 ≤ R) (N : ℕ) {c₀ : ℂ} (hc₀ : c₀.re < -1 / 2) :
    DifferentiableAt ℂ (bubJ a b q R N) c₀ := by
  have hR0 : 0 < R := by linarith [abs_nonneg q]
  set δ := (-1 / 2 - c₀.re) / 2
  have hδ : 0 < δ := by simp only [δ]; linarith
  have hσ : c₀.re + δ < -1 / 2 := by simp only [δ]; linarith
  refine differentiableAt_integral_of_holo hδ (integrable_bubF_bound ha hb q hR0 N hσ)
    (fun c _ => (measurable_bubF a b q N c).aestronglyMeasurable) ?_ ?_
  · filter_upwards [ae_bubMu R] with z hz
    have hQ : ((bubQ q z.1 z.2 : ℝ) : ℂ) ≠ 0 := by
      have h1 := bub_uv_lin (bub_shift_le hR hz.1) (le_of_lt hz.2)
      rw [bubQ_eq]
      have : 0 < (z.2 + (1 - z.1) * q) ^ 2 + bubM q z.1 := by
        nlinarith [(bubM_mem (q := q) hz.1).1]
      exact_mod_cast this.ne'
    exact ((differentiable_id.const_cpow (Or.inl hQ)).const_mul _).differentiableOn
  · filter_upwards [ae_bubMu R] with z hz c hc
    rw [Metric.mem_ball, dist_eq_norm] at hc
    have hre : c.re ≤ c₀.re + δ := by
      have := abs_re_le_norm (c - c₀)
      rw [sub_re] at this
      linarith [le_abs_self (c.re - c₀.re)]
    exact norm_bubF_le a b hR N hre (by linarith) hz

/-- **[P0.G3.h33]** `𝒥_N` as an iterated integral, for `Re c < −½`. -/
theorem bubJ_eq_iter {a b : ℂ} (ha : 0 < a.re) (hb : 0 < b.re) {q R : ℝ}
    (hR : 2 * |q| + 1 ≤ R) (N : ℕ) {c : ℂ} (hc : c.re < -1 / 2) :
    bubJ a b q R N c = ∫ x in Ioo (0 : ℝ) 1, ∫ t in Ioi R, bubF a b q N c (x, t) := by
  rw [bubJ, bubMu, integral_prod _ (integrable_bubF ha hb hR N hc)]

/-- **[P0.G3.h34] The UV recurrence:** for `Re c < −½`,
`(1 + 2c) 𝒥_N(c) = −E_N(c) + 2c 𝒥_{N+1}(c − 1)`. -/
theorem bubJ_recurrence {a b : ℂ} (ha : 0 < a.re) (hb : 0 < b.re) {q R : ℝ}
    (hR : 2 * |q| + 1 ≤ R) (N : ℕ) {c : ℂ} (hc : c.re < -1 / 2) :
    (1 + 2 * c) * bubJ a b q R N c = -bubE a b q R N c + 2 * c * bubJ a b q R (N + 1) (c - 1) := by
  have hc1 : (c - 1).re < -1 / 2 := by simp; linarith
  have hI := (integrable_bubF ha hb hR N hc).integral_prod_left
  have hI' := (integrable_bubF ha hb hR (N + 1) hc1).integral_prod_left
  have hE : IntegrableOn (fun x => bubW a b x * ((bubM q x : ℝ) : ℂ) ^ N *
      ((R + (1 - x) * q : ℝ) : ℂ) * ((bubQ q x R : ℝ) : ℂ) ^ c) (Ioo 0 1) := by
    refine Integrable.mono' ((integrableOn_bubW ha hb).norm.mul_const
      ((q ^ 2) ^ N * (R + |q|) * cpowBound 1 ((R + |q|) ^ 2 + q ^ 2) c)) ?_ ?_
    · refine Measurable.aestronglyMeasurable ?_
      unfold bubW bubM bubQ; fun_prop
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      obtain ⟨hm0, hm1⟩ := bubM_mem (q := q) hx
      have h1 := bub_uv_lin (bub_shift_le hR hx) (le_refl R)
      have hL : |R + (1 - x) * q| ≤ R + |q| := by
        have h1x : 0 < 1 - x := by linarith [hx.2]
        have : |(1 - x) * q| ≤ |q| := by
          rw [abs_mul, abs_of_pos h1x]; nlinarith [abs_nonneg q, hx.1]
        calc |R + (1 - x) * q| ≤ |R| + |(1 - x) * q| := abs_add_le _ _
          _ ≤ R + |q| := by rw [abs_of_pos (by linarith [abs_nonneg q])]; linarith
      have hQ : ‖((bubQ q x R : ℝ) : ℂ)‖ ∈ Icc 1 ((R + |q|) ^ 2 + q ^ 2) := by
        rw [norm_real, bubQ_eq]
        have hpos : 0 ≤ (R + (1 - x) * q) ^ 2 + bubM q x := by positivity
        rw [Real.norm_of_nonneg hpos]
        constructor
        · nlinarith
        · have : (R + (1 - x) * q) ^ 2 ≤ (R + |q|) ^ 2 := by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hL 2
          linarith
      rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_real, norm_real, Real.norm_of_nonneg hm0,
        Real.norm_eq_abs]
      have hb1 := norm_cpow_le_cpowBound one_pos hQ (w₀ := c) (w := c) (by simp)
      have hpow := pow_le_pow_left₀ hm0 hm1 N
      calc ‖bubW a b x‖ * bubM q x ^ N * |R + (1 - x) * q| * ‖((bubQ q x R : ℝ) : ℂ) ^ c‖
          ≤ ‖bubW a b x‖ * (q ^ 2) ^ N * (R + |q|) * cpowBound 1 ((R + |q|) ^ 2 + q ^ 2) c := by
            have hRq : 0 ≤ R + |q| := by linarith [abs_nonneg q]
            exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hpow (norm_nonneg _)) hL
              (abs_nonneg _) (by positivity)) hb1 (norm_nonneg _) (mul_nonneg (by positivity) hRq)
        _ = _ := by ring
  have hE' : IntegrableOn (fun x => -(bubW a b x * ((bubM q x : ℝ) : ℂ) ^ N *
      ((R + (1 - x) * q : ℝ) : ℂ) * ((bubQ q x R : ℝ) : ℂ) ^ c)) (Ioo 0 1) := hE.neg
  rw [bubJ_eq_iter ha hb hR N hc, bubJ_eq_iter ha hb hR (N + 1) hc1, bubE,
    ← integral_const_mul, ← integral_const_mul, ← integral_neg,
    ← integral_add hE' (hI'.const_mul _)]
  refine setIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
  obtain ⟨hm0, -⟩ := bubM_mem (q := q) hx
  obtain ⟨-, hibp⟩ := bub_ibp hc hm0 (bub_shift_le hR hx)
  simp only [bubF, bubQ_eq, pow_succ ((bubM q x : ℝ) : ℂ) N, mul_assoc, integral_const_mul]
  linear_combination (bubW a b x * ((bubM q x : ℝ) : ℂ) ^ N) * hibp

/-- **[P0.G3.h35] The boundary terms are entire.** -/
theorem differentiable_bubE {a b : ℂ} (ha : 0 < a.re) (hb : 0 < b.re) {q R : ℝ}
    (hR : 2 * |q| + 1 ≤ R) (N : ℕ) : Differentiable ℂ (bubE a b q R N) := by
  have hRq : 0 ≤ R + |q| := by linarith [abs_nonneg q]
  have hψ : IntegrableOn (fun x => bubW a b x * ((bubM q x : ℝ) : ℂ) ^ N *
      ((R + (1 - x) * q : ℝ) : ℂ)) (Ioo 0 1) := by
    refine Integrable.mono' ((integrableOn_bubW ha hb).norm.mul_const ((q ^ 2) ^ N * (R + |q|)))
      ?_ ?_
    · refine Measurable.aestronglyMeasurable ?_
      unfold bubW bubM; fun_prop
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      obtain ⟨hm0, hm1⟩ := bubM_mem (q := q) hx
      have h1x : 0 < 1 - x := by linarith [hx.2]
      have hL : |R + (1 - x) * q| ≤ R + |q| := by
        have : |(1 - x) * q| ≤ |q| := by
          rw [abs_mul, abs_of_pos h1x]; nlinarith [abs_nonneg q, hx.1]
        calc |R + (1 - x) * q| ≤ |R| + |(1 - x) * q| := abs_add_le _ _
          _ ≤ R + |q| := by rw [abs_of_pos (by linarith [abs_nonneg q])]; linarith
      rw [norm_mul, norm_mul, norm_pow, norm_real, norm_real, Real.norm_of_nonneg hm0,
        Real.norm_eq_abs, mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul (pow_le_pow_left₀ hm0 hm1 N) hL (abs_nonneg _)
        (by positivity)) (norm_nonneg _)
  have h := (differentiable_integral_Ioo_cpow hψ (φ := fun x => bubQ q x R)
    (by unfold bubQ; fun_prop) one_pos (hi := (R + |q|) ^ 2 + q ^ 2) (fun x hx => by
      obtain ⟨hm0, hm1⟩ := bubM_mem (q := q) hx
      have h1 := bub_uv_lin (bub_shift_le hR hx) (le_refl R)
      have h1x : 0 < 1 - x := by linarith [hx.2]
      have hL : |R + (1 - x) * q| ≤ R + |q| := by
        have : |(1 - x) * q| ≤ |q| := by
          rw [abs_mul, abs_of_pos h1x]; nlinarith [abs_nonneg q, hx.1]
        calc |R + (1 - x) * q| ≤ |R| + |(1 - x) * q| := abs_add_le _ _
          _ ≤ R + |q| := by rw [abs_of_pos (by linarith [abs_nonneg q])]; linarith
      simp only [bubQ_eq]
      constructor
      · nlinarith
      · have : (R + (1 - x) * q) ^ 2 ≤ (R + |q|) ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hL 2
        linarith)).2
  exact h

/-- **[P0.G3.h36] Meromorphic continuation of the UV piece** (T3c). For `2|q| + 1 ≤ R`,
`𝒥₀^{q} + 𝒥₀^{−q}` agrees on `Re c < −½` with a function meromorphic on `ℂ`. -/
theorem bub_uv_continuation {a b : ℂ} (ha : 0 < a.re) (hb : 0 < b.re) {q R : ℝ}
    (hR : 2 * |q| + 1 ≤ R) :
    ∃ G : ℂ → ℂ, MeromorphicOn G univ ∧
      ∀ c : ℂ, c.re < -1 / 2 → G c = bubJ a b q R 0 c + bubJ a b (-q) R 0 c := by
  have hR' : 2 * |-q| + 1 ≤ R := by rwa [abs_neg]
  have hden : ∀ c : ℂ, c.re < -1 / 2 → 1 + 2 * c ≠ 0 := fun c hc h => by
    have := congrArg re h; simp at this; linarith
  have hpoly : ∀ c : ℂ, AnalyticAt ℂ (fun c : ℂ => 1 + 2 * c) c := fun c => by fun_prop
  refine exists_meromorphic_of_recurrence (c₀ := -1 / 2)
    (J := fun N c => bubJ a b q R N c + bubJ a b (-q) R N c)
    (A := fun c => 2 * c / (1 + 2 * c))
    (B := fun N c => -(bubE a b q R N c + bubE a b (-q) R N c) / (1 + 2 * c)) ?_ ?_ ?_ ?_
  · intro N c hc
    have hU : {c : ℂ | c.re < -1 / 2} ∈ 𝓝 c :=
      (isOpen_lt continuous_re continuous_const).mem_nhds hc
    have hd : DifferentiableOn ℂ (fun c => bubJ a b q R N c + bubJ a b (-q) R N c)
        {c : ℂ | c.re < -1 / 2} := fun c' hc' =>
      ((differentiableAt_bubJ ha hb hR N hc').add
        (differentiableAt_bubJ ha hb hR' N hc')).differentiableWithinAt
    exact (hd.analyticAt hU).meromorphicAt
  · intro c _
    have h1 : AnalyticAt ℂ (fun c : ℂ => 2 * c) c := by fun_prop
    exact h1.meromorphicAt.div (hpoly c).meromorphicAt
  · intro N c _
    have h1 : AnalyticAt ℂ (fun c => -(bubE a b q R N c + bubE a b (-q) R N c)) c :=
      (((differentiable_bubE ha hb hR N).analyticAt c).add
        ((differentiable_bubE ha hb hR' N).analyticAt c)).neg
    exact h1.meromorphicAt.div (hpoly c).meromorphicAt
  · intro N c hc
    have h1 := bubJ_recurrence ha hb hR N hc
    have h2 := bubJ_recurrence ha hb hR' N hc
    have hd := hden c hc
    field_simp
    linear_combination h1 + h2

/-- **[P0.G3.h37]** The UV integral over `t > R` by Fubini, for `Re c < −½`. -/
theorem bub_Ioi_piece {a b : ℂ} (ha : 0 < a.re) (hb : 0 < b.re) {q R : ℝ}
    (hR : 2 * |q| + 1 ≤ R) {c : ℂ} (hc : c.re < -1 / 2) :
    IntegrableOn (bubG a b q c) (Ioi R) ∧ ∫ t in Ioi R, bubG a b q c t = bubJ a b q R 0 c := by
  have hF := integrable_bubF ha hb hR 0 hc
  have e : bubG a b q c =
      fun t => ∫ x, bubF a b q 0 c (x, t) ∂(volume.restrict (Ioo (0 : ℝ) 1)) := by
    funext t; simp [bubG, bubF]
  rw [e]
  exact ⟨hF.integral_prod_right, (integral_prod_symm _ hF).symm⟩

/-- **[P0.G3.h38]** Splitting `|t| ≥ R` into two half-lines. -/
theorem setIntegral_compl_Ioo {h : ℝ → ℂ} {R : ℝ} (hR : 0 < R) (h1 : IntegrableOn h (Ioi R))
    (h2 : IntegrableOn (fun t => h (-t)) (Ioi R)) :
    IntegrableOn h (Ioo (-R) R)ᶜ ∧
      ∫ t in (Ioo (-R) R)ᶜ, h t = (∫ t in Ioi R, h t) + ∫ t in Ioi R, h (-t) := by
  have hset : (Ioo (-R) R)ᶜ = Iic (-R) ∪ Ici R := by
    ext t; simp only [mem_compl_iff, mem_Ioo, mem_union, mem_Iic, mem_Ici, not_and_or, not_lt]
  have hIic : IntegrableOn h (Iic (-R)) := by
    rw [← Measure.map_neg_eq_self (volume : Measure ℝ)]
    let m : MeasurableEmbedding fun x : ℝ => -x := (Homeomorph.neg ℝ).measurableEmbedding
    rw [m.integrableOn_map_iff]
    simp_rw [Function.comp_def, neg_preimage, neg_Iic, neg_neg]
    exact (integrableOn_Ici_iff_integrableOn_Ioi).mpr h2
  have hIci : IntegrableOn h (Ici R) := (integrableOn_Ici_iff_integrableOn_Ioi).mpr h1
  have hdis : Disjoint (Iic (-R)) (Ici R) :=
    Set.disjoint_left.mpr fun x hx1 hx2 => by simp at hx1 hx2; linarith
  rw [hset]
  refine ⟨hIic.union hIci, ?_⟩
  rw [setIntegral_union hdis measurableSet_Ici hIic hIci, integral_Ici_eq_integral_Ioi,
    ← integral_comp_neg_Ioi R h, add_comm]

/-- **[P0.G3.h39] The UV piece on the line** (`|t| ≥ R ≥ 2|q| + 1`, `Re c < −½`):
`∫_{|t| ≥ R} g(c, t) dt = 𝒥₀^{q}(c) + 𝒥₀^{−q}(c)`. -/
theorem bub_uv_piece {a b : ℂ} (ha : 0 < a.re) (hb : 0 < b.re) {q R : ℝ}
    (hR : 2 * |q| + 1 ≤ R) {c : ℂ} (hc : c.re < -1 / 2) :
    IntegrableOn (bubG a b q c) (Ioo (-R) R)ᶜ ∧
      ∫ t in (Ioo (-R) R)ᶜ, bubG a b q c t = bubJ a b q R 0 c + bubJ a b (-q) R 0 c := by
  have hR0 : 0 < R := by linarith [abs_nonneg q]
  have hR' : 2 * |-q| + 1 ≤ R := by rwa [abs_neg]
  have hneg : (fun t => bubG a b q c (-t)) = bubG a b (-q) c := by
    funext t; simp only [bubG, bubQ_neg]
  obtain ⟨i1, e1⟩ := bub_Ioi_piece ha hb hR hc
  obtain ⟨i2, e2⟩ := bub_Ioi_piece ha hb hR' hc
  rw [← hneg] at i2 e2
  obtain ⟨i, e⟩ := setIntegral_compl_Ioo hR0 i1 i2
  exact ⟨i, by rw [e, e1, e2]⟩

/-! ### The ball piece -/

/-- **[P0.G3.h40]** At a parallel point `t ∉ {0, −q}`, `c ↦ g(c, t)` is entire. -/
theorem differentiable_bubG {a b : ℂ} (ha : 0 < a.re) (hb : 0 < b.re) (q : ℝ) {t : ℝ}
    (h0 : t ≠ 0) (h1 : t + q ≠ 0) : Differentiable ℂ fun c => bubG a b q c t := by
  have hA : 0 < t ^ 2 := by positivity
  have hB : 0 < (t + q) ^ 2 := by positivity
  refine (differentiable_integral_Ioo_cpow (integrableOn_bubW ha hb) (φ := fun x => bubQ q x t)
    (by unfold bubQ; fun_prop) (lt_min hA hB) (hi := max (t ^ 2) ((t + q) ^ 2))
    (fun x hx => ?_)).2
  have hx0 := hx.1.le
  have hx1 : 0 ≤ 1 - x := by linarith [hx.2]
  have e1 := min_le_left (t ^ 2) ((t + q) ^ 2)
  have e2 := min_le_right (t ^ 2) ((t + q) ^ 2)
  have e3 := le_max_left (t ^ 2) ((t + q) ^ 2)
  have e4 := le_max_right (t ^ 2) ((t + q) ^ 2)
  simp only [bubQ]
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left e1 hx0, mul_le_mul_of_nonneg_left e2 hx1]
  · nlinarith [mul_le_mul_of_nonneg_left e3 hx0, mul_le_mul_of_nonneg_left e4 hx1]

/-- **[P0.G3.h41]** On the ball `|t| < R`, `Q_x(t) ≤ (R + |q|)²`. -/
theorem bubQ_le_ball {q R t x : ℝ} (ht : t ∈ Ioo (-R) R) (hx : x ∈ Ioo (0 : ℝ) 1) :
    bubQ q x t ≤ (R + |q|) ^ 2 := by
  have hx0 := hx.1.le
  have hx1 : 0 ≤ 1 - x := by linarith [hx.2]
  have ht' : |t| ≤ R := (abs_lt.mpr ht).le
  have h1 : t ^ 2 ≤ (R + |q|) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (by linarith [abs_nonneg q]) 2
  have h2 : (t + q) ^ 2 ≤ (R + |q|) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) ((abs_add_le t q).trans (by linarith)) 2
  simp only [bubQ]
  nlinarith [mul_le_mul_of_nonneg_left h1 hx0, mul_le_mul_of_nonneg_left h2 hx1]

/-- **[P0.G3.h42] The ball piece is holomorphic** (T3d). For `q ≠ 0`, any `R` and
`Re a + Re c₀ + ½ > 0`, `Re b + Re c₀ + ½ > 0`, `g(c₀, ·)` is integrable on `(−R, R)` and
`c ↦ ∫_{−R}^{R} g(c, t) dt` is complex differentiable at `c₀`. -/
theorem bub_ir {a b : ℂ} (ha : 0 < a.re) (hb : 0 < b.re) {q : ℝ} (hq : q ≠ 0) (R : ℝ)
    {c₀ : ℂ} (hac : 0 < a.re + c₀.re + 1 / 2) (hbc : 0 < b.re + c₀.re + 1 / 2) :
    IntegrableOn (bubG a b q c₀) (Ioo (-R) R) ∧
      DifferentiableAt ℂ (fun c => ∫ t in Ioo (-R) R, bubG a b q c t) c₀ := by
  set δ := min (a.re + c₀.re + 1 / 2) (b.re + c₀.re + 1 / 2) / 2
  have hδ : 0 < δ := by simp only [δ]; exact half_pos (lt_min hac hbc)
  set ε := min a.re b.re / 2
  have hε : 0 < ε := half_pos (lt_min ha hb)
  set σ' := min (c₀.re - δ) (-1 / 2 - ε)
  have hσ1 : σ' < -1 / 2 := by
    have : σ' ≤ -1 / 2 - ε := min_le_right _ _
    linarith
  have hδa : δ ≤ (a.re + c₀.re + 1 / 2) / 2 := by
    simp only [δ]; linarith [min_le_left (a.re + c₀.re + 1 / 2) (b.re + c₀.re + 1 / 2)]
  have hδb : δ ≤ (b.re + c₀.re + 1 / 2) / 2 := by
    simp only [δ]; linarith [min_le_right (a.re + c₀.re + 1 / 2) (b.re + c₀.re + 1 / 2)]
  have hεa : ε ≤ a.re / 2 := by simp only [ε]; linarith [min_le_left a.re b.re]
  have hεb : ε ≤ b.re / 2 := by simp only [ε]; linarith [min_le_right a.re b.re]
  have hσa : 0 < a.re + σ' + 1 / 2 := by
    rcases min_choice (c₀.re - δ) (-1 / 2 - ε) with h | h <;> simp only [σ', h] <;> linarith
  have hσb : 0 < b.re + σ' + 1 / 2 := by
    rcases min_choice (c₀.re - δ) (-1 / 2 - ε) with h | h <;> simp only [σ', h] <;> linarith
  have hΦ := integrable_bubH a b hq (c := (σ' : ℂ)) (by simpa using hσ1) (by simpa using hσa)
    (by simpa using hσb)
  obtain ⟨hae, hB⟩ := (integrable_prod_iff (measurable_bubH a b q _).aestronglyMeasurable).mp hΦ
  set C : ℝ := (R + |q|) ^ 2 + 1
  have hC : 1 ≤ C := by simp only [C]; nlinarith [sq_nonneg (R + |q|)]
  set K : ℝ := C ^ (c₀.re + δ - σ')
  set bound : ℝ → ℝ := fun t =>
    K * ∫ x, ‖bubH a b q (σ' : ℂ) (t, x)‖ ∂(volume.restrict (Ioo (0 : ℝ) 1))
  have hbound : Integrable bound (volume.restrict (Ioo (-R) R)) := (hB.const_mul K).integrableOn
  have hmeas : ∀ c : ℂ, AEStronglyMeasurable (bubG a b q c) (volume.restrict (Ioo (-R) R)) :=
    fun c => ((measurable_bubH a b q c).stronglyMeasurable.integral_prod_right'
      (ν := volume.restrict (Ioo (0 : ℝ) 1))).aestronglyMeasurable
  have hball : ∀ c ∈ Metric.ball c₀ δ, σ' ≤ c.re ∧ c.re ≤ c₀.re + δ := fun c hc => by
    rw [Metric.mem_ball, dist_eq_norm] at hc
    have := abs_re_le_norm (c - c₀)
    rw [sub_re] at this
    have h := abs_lt.mp (lt_of_le_of_lt this hc)
    have : σ' ≤ c₀.re - δ := min_le_left _ _
    constructor <;> linarith [h.1, h.2]
  have hbd : ∀ᵐ t ∂(volume.restrict (Ioo (-R) R)), ∀ c ∈ Metric.ball c₀ δ,
      ‖bubG a b q c t‖ ≤ bound t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_restrict_of_ae hae] with t ht hint c hc
    obtain ⟨hc1, hc2⟩ := hball c hc
    refine (norm_integral_le_of_norm_le (hint.norm.const_mul K) ?_).trans
      (by rw [integral_const_mul])
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have hQ := bubQ_pos hq hx t
    have hQC : bubQ q x t ≤ C := by have := bubQ_le_ball (q := q) ht hx; simp only [C]; linarith
    simp only [bubH, norm_mul, norm_cpow_eq_rpow_re_of_pos hQ, ofReal_re]
    have e : bubQ q x t ^ c.re = bubQ q x t ^ σ' * bubQ q x t ^ (c.re - σ') := by
      rw [← Real.rpow_add hQ]; ring_nf
    have h1 : bubQ q x t ^ (c.re - σ') ≤ C ^ (c.re - σ') :=
      Real.rpow_le_rpow hQ.le hQC (by linarith)
    have h2 : C ^ (c.re - σ') ≤ K := Real.rpow_le_rpow_of_exponent_le hC (by linarith)
    rw [e]
    have hp : 0 ≤ bubQ q x t ^ σ' := Real.rpow_nonneg hQ.le _
    calc ‖bubW a b x‖ * (bubQ q x t ^ σ' * bubQ q x t ^ (c.re - σ'))
        ≤ ‖bubW a b x‖ * (bubQ q x t ^ σ' * K) := by gcongr; exact h1.trans h2
      _ = K * (‖bubW a b x‖ * bubQ q x t ^ σ') := by ring
  have hdiff : ∀ᵐ t ∂(volume.restrict (Ioo (-R) R)),
      DifferentiableOn ℂ (fun c => bubG a b q c t) (Metric.ball c₀ δ) := by
    have h0 : ∀ᵐ t ∂(volume : Measure ℝ), t ∉ ({0, -q} : Set ℝ) :=
      measure_eq_zero_iff_ae_notMem.mp ((Set.toFinite _).measure_zero _)
    filter_upwards [ae_restrict_of_ae h0] with t ht
    simp only [mem_insert_iff, mem_singleton_iff, not_or] at ht
    exact (differentiable_bubG ha hb q ht.1 (by intro h; apply ht.2; linarith)).differentiableOn
  refine ⟨Integrable.mono' hbound (hmeas c₀) ?_,
    differentiableAt_integral_of_holo hδ hbound (fun c _ => hmeas c) hdiff hbd⟩
  filter_upwards [hbd] with t ht
  exact ht c₀ (Metric.mem_ball_self hδ)

end DISFact.DR
