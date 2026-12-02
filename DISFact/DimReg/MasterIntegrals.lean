import DISFact.DimReg.WilsonAxioms

/-!
# Chapter 2 — Dimensional regularization: one-loop master integrals (sanity tests)

Euclidean one-loop integrals in total dimension `s`, computed with the radial-continuation
functional `radialDimReg`.
-/

namespace DISFact.DR

open Complex Filter

/-- **[P0.M0a]** The total volume of `ℝ⁰` is `1`. -/
theorem volume_real_univ_fin_zero :
    (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin 0))).real Set.univ =
      1 := by
  rw [volume_euclideanSpace_eq_dirac]; simp

/-- **[P0.M0b]** `sphereArea` is entire (`2π^{s/2} · (1/Γ(s/2))`). -/
theorem analyticAt_sphereArea (s : ℂ) : AnalyticAt ℂ sphereArea s := by
  have e : sphereArea = fun s : ℂ => 2 * (Real.pi : ℂ) ^ (s / 2) * (Gamma (s / 2))⁻¹ := by
    funext s; simp [sphereArea, div_eq_mul_inv]
  rw [e]
  have h1 : AnalyticAt ℂ (fun s : ℂ => (Real.pi : ℂ) ^ (s / 2)) s :=
    analyticAt_const.cpow (by fun_prop) (ofReal_mem_slitPlane.mpr Real.pi_pos)
  have hd : Differentiable ℂ (fun s : ℂ => (Gamma (s / 2))⁻¹) :=
    differentiable_one_div_Gamma.comp (f := fun s : ℂ => s / 2) (by fun_prop)
  have h2 : AnalyticAt ℂ (fun s : ℂ => (Gamma (s / 2))⁻¹) s := hd.analyticAt s
  exact (analyticAt_const.mul h1).mul h2

/-- **[P0.M0c]** Off a discrete set of `s`, neither `Γ(s/2)` nor `Γ(b − s/2)` is at a pole. -/
theorem gamma_ne_zero_codiscrete (b : ℂ) :
    {s : ℂ | Gamma (s / 2) ≠ 0 ∧ Gamma (b - s / 2) ≠ 0} ∈ codiscrete ℂ := by
  set h : ℂ → ℂ := fun s => (Gamma (s / 2))⁻¹ * (Gamma (b - s / 2))⁻¹
  have hd1 : Differentiable ℂ (fun s : ℂ => (Gamma (s / 2))⁻¹) :=
    differentiable_one_div_Gamma.comp (f := fun s : ℂ => s / 2) (by fun_prop)
  have hd2 : Differentiable ℂ (fun s : ℂ => (Gamma (b - s / 2))⁻¹) :=
    differentiable_one_div_Gamma.comp (f := fun s : ℂ => b - s / 2) (by fun_prop)
  have hd : Differentiable ℂ h := hd1.mul hd2
  have han : AnalyticOnNhd ℂ h Set.univ := fun s _ => hd.analyticAt s
  have hset : {s : ℂ | Gamma (s / 2) ≠ 0 ∧ Gamma (b - s / 2) ≠ 0} = h ⁻¹' {0}ᶜ := by
    ext s; simp [h]
  have hre : ∀ (q : ℝ) (n : ℕ), 0 < q → ((q : ℂ) ≠ -n) := fun q n hq hqn => by
    have := congrArg Complex.re hqn
    simp at this
    have : (0 : ℝ) ≤ n := n.cast_nonneg
    linarith
  rw [hset]
  by_cases hb : Gamma (b - 1 / 2) = 0
  · obtain ⟨n, hn⟩ := (Complex.Gamma_eq_zero_iff _).mp hb
    refine han.preimage_zero_mem_codiscrete (x := 2 / 3) ?_
    simp only [h, ne_eq, mul_eq_zero, inv_eq_zero, not_or]
    constructor
    · rw [Complex.Gamma_eq_zero_iff]; rintro ⟨m, hm⟩
      exact hre (1 / 3) m (by norm_num) (by push_cast; linear_combination hm)
    · rw [Complex.Gamma_eq_zero_iff]; rintro ⟨m, hm⟩
      have h6 := congrArg Complex.re (show (1 / 6 : ℂ) = (n : ℂ) - m by
        linear_combination hm - hn)
      simp at h6
      have : (1 : ℤ) = 6 * n - 6 * m := by
        have : (1 : ℝ) = 6 * n - 6 * m := by linarith
        exact_mod_cast this
      omega
  · refine han.preimage_zero_mem_codiscrete (x := 1) ?_
    simp only [h, ne_eq, mul_eq_zero, inv_eq_zero, not_or]
    refine ⟨?_, hb⟩
    rw [Complex.Gamma_eq_zero_iff]; rintro ⟨m, hm⟩
    exact hre (1 / 2) m (by norm_num) (by push_cast; linear_combination hm)

/-- **[P0.M1] Massive tadpole:**
`∫ dˢk (k² + M²)^{−b} = π^{s/2} Γ(b − s/2)/Γ(b) · M^{s−2b}` (off a discrete set of `s`). -/
theorem tadpole (b : ℂ) {M : ℝ} (hM : 0 < M) :
    (fun s => radialDimReg.integral s 0 (propagatorIntegrand 0 0 M b)) =ᶠ[codiscrete ℂ]
      fun s => (Real.pi : ℂ) ^ (s / 2) * Gamma (b - s / 2) / Gamma b * (M : ℂ) ^ (s - 2 * b) := by
  set f := propagatorIntegrand 0 0 M b
  have hfv : ∀ v, f v = f 0 := fun v => by rw [Subsingleton.elim v 0]
  set R := radialDR (propagatorAdmissible 0 b hM) 1
  have hrad : ∀ s, radialDRAny (f 0) s = R s := by
    intro s
    have heq : Set.EqOn (propagatorRadial 0 b M) (f 0) (Set.Ioi 0) := by
      intro r _
      simp only [f, propagatorIntegrand, propagatorRadial, add_zero, norm_zero, cpow_zero, one_mul]
      push_cast; ring_nf
    rw [radialDRAny_eq ((propagatorAdmissible 0 b hM).congr heq), radialDR_congr _ _ one_pos]
  set g : ℂ → ℂ := fun s => sphereArea s * R s
  have hconst : ∀ s, (fun v => sphereArea (s - ((0 : ℕ) : ℂ)) *
      radialDRAny (f v) (s - ((0 : ℕ) : ℂ))) = fun _ => g s := fun s => by
    funext v; rw [hfv v, Nat.cast_zero, sub_zero, hrad]
  have hsplit : (fun s => splitIntegral s 0 f) = g := by
    funext s
    rw [splitIntegral, hconst s, MeasureTheory.integral_const, volume_real_univ_fin_zero,
      one_smul]
  have hU : splitConvergence 0 f = Set.univ := by
    have : {s : ℂ | MeasureTheory.Integrable fun v => sphereArea (s - ((0 : ℕ) : ℂ)) *
        radialDRAny (f v) (s - ((0 : ℕ) : ℂ))} = Set.univ := by
      ext s
      simp only [Set.mem_setOf_eq, Set.mem_univ, iff_true]
      rw [hconst s]
      exact MeasureTheory.integrable_const _
    rw [splitConvergence, this, interior_univ]
  have hmer : MeromorphicOn g Set.univ := fun s _ =>
    (analyticAt_sphereArea s).meromorphicAt.mul (meromorphicOn_radialDR _ one_pos s trivial)
  show (fun s => merContinuation (fun s => splitIntegral s 0 f) (splitConvergence 0 f) s)
    =ᶠ[codiscrete ℂ] _
  rw [hsplit, hU]
  filter_upwards [merContinuation_eventuallyEq hmer isOpen_univ Set.univ_nonempty,
    gamma_ne_zero_codiscrete b] with s hs hp
  obtain ⟨h₁, h₂⟩ := hp
  have hs₁ : ∀ n : ℕ, (s + 0) / 2 ≠ -n := fun n hn =>
    h₁ ((Complex.Gamma_eq_zero_iff _).mpr ⟨n, by rw [← hn, add_zero]⟩)
  have hs₂ : ∀ n : ℕ, b - (s + 0) / 2 ≠ -n := fun n hn =>
    h₂ ((Complex.Gamma_eq_zero_iff _).mpr ⟨n, by rw [← hn, add_zero]⟩)
  rw [hs]
  simp only [g, R]
  rw [radialDR_propagator 0 b hM one_pos hs₁ hs₂, add_zero]
  simp only [sphereArea, propagatorClosedForm]
  have hG := mul_inv_cancel₀ h₁
  calc 2 * (Real.pi : ℂ) ^ (s / 2) / Gamma (s / 2) *
        ((M : ℂ) ^ (s - 2 * b) * Gamma (s / 2) * Gamma (b - s / 2) / (2 * Gamma b))
      = (Real.pi : ℂ) ^ (s / 2) * Gamma (b - s / 2) / Gamma b * (M : ℂ) ^ (s - 2 * b) *
          (Gamma (s / 2) * (Gamma (s / 2))⁻¹) := by ring
    _ = _ := by rw [hG, mul_one]

/-- **[P0.M2] (TODO) Massless bubble:** for an external momentum `p ≠ 0` (one parallel dimension),
`∫ dˢk (k²)^{−a} ((k+p)²)^{−b}
  = π^{s/2} (p²)^{s/2−a−b} Γ(a+b−s/2) Γ(s/2−a) Γ(s/2−b) / (Γ(a) Γ(b) Γ(s−a−b))`. -/
theorem masslessBubble (a b : ℂ) (p : EuclideanSpace ℝ (Fin 1)) (hp : p ≠ 0) :
    (fun s => radialDimReg.integral s 1 (propagatorProduct 1 [(0, 0, a), (p, 0, b)]))
      =ᶠ[codiscrete ℂ] fun s =>
        (Real.pi : ℂ) ^ (s / 2) * ((‖p‖ ^ 2 : ℝ) : ℂ) ^ (s / 2 - a - b) *
          (Gamma (a + b - s / 2) * Gamma (s / 2 - a) * Gamma (s / 2 - b)) /
          (Gamma a * Gamma b * Gamma (s - a - b)) := by sorry

/-- **[P0.M3] Massless tadpole vanishes** (scaleless). -/
theorem masslessTadpole (b : ℂ) :
    (fun s => radialDimReg.integral s 0 (propagatorIntegrand 0 0 0 b)) =ᶠ[codiscrete ℂ]
      fun _ => 0 := by
  set f := propagatorIntegrand 0 0 0 b
  have hrad : ∀ v s, radialDRAny (f v) s = 0 := by
    intro v s
    have hv : ‖v‖ = 0 := by rw [Subsingleton.elim v 0, norm_zero]
    have heq : Set.EqOn (fun r : ℝ => (r : ℂ) ^ (-2 * b)) (f v) (Set.Ioi 0) := by
      intro r (hr : 0 < r)
      simp only [f, propagatorIntegrand, add_zero, hv]
      rw [show ((0 ^ 2 + r ^ 2 + 0 ^ 2 : ℝ) : ℂ) = (r : ℂ) ^ 2 by push_cast; ring,
        sq_cpow_ofReal hr.le]
      ring_nf
    rw [radialDRAny_eq ((scalelessAdmissible (-2 * b)).congr heq), radialDR_congr _ _ one_pos,
      radialDR_scaleless]
  have hsplit : (fun s => splitIntegral s 0 f) = fun _ => 0 := by
    funext s; simp [splitIntegral, hrad]
  show (fun s => merContinuation (fun s => splitIntegral s 0 f) (splitConvergence 0 f) s)
    =ᶠ[codiscrete ℂ] _
  rw [hsplit]
  exact merContinuation_zero _


/-! ### Euclidean master formulas (Peskin–Schroeder (A.44)–(A.47) after Wick rotation (A.43))

Design-dimreg §2(b), approved 2026-12-02. With `r = 0` (no external momentum, after completing
the square [P0.M8]) the regulated integral is the radial continuation times the sphere area. The
`(2π)^{−d}` and `i` factors of the Minkowski table are not part of `DimReg`. -/

/-- **[P0.M4a] Radial dim reg with no parallel dimensions.** For every integrand `f` on `ℝ⁰`,
the regulated value is `Ω_s · [radial continuation of f(0, ·)](s)` off a discrete set. -/
theorem radialDimReg_zero (f : DRIntegrand 0) :
    (fun s => radialDimReg.integral s 0 f) =ᶠ[codiscrete ℂ]
      fun s => sphereArea s * radialDRAny (f 0) s := by
  have hfv : ∀ v, f v = f 0 := fun v => by rw [Subsingleton.elim v 0]
  set g : ℂ → ℂ := fun s => sphereArea s * radialDRAny (f 0) s
  have hconst : ∀ s, (fun v => sphereArea (s - ((0 : ℕ) : ℂ)) *
      radialDRAny (f v) (s - ((0 : ℕ) : ℂ))) = fun _ => g s := fun s => by
    funext v; rw [hfv v, Nat.cast_zero, sub_zero]
  have hsplit : (fun s => splitIntegral s 0 f) = g := by
    funext s
    rw [splitIntegral, hconst s, MeasureTheory.integral_const, volume_real_univ_fin_zero,
      one_smul]
  have hU : splitConvergence 0 f = Set.univ := by
    have : {s : ℂ | MeasureTheory.Integrable fun v => sphereArea (s - ((0 : ℕ) : ℂ)) *
        radialDRAny (f v) (s - ((0 : ℕ) : ℂ))} = Set.univ := by
      ext s
      simp only [Set.mem_setOf_eq, Set.mem_univ, iff_true]
      rw [hconst s]
      exact MeasureTheory.integrable_const _
    rw [splitConvergence, this, interior_univ]
  have hR : MeromorphicOn (radialDRAny (f 0)) Set.univ := by
    by_cases h : Nonempty (RadialAdmissible (f 0))
    · have e : radialDRAny (f 0) = radialDR h.some 1 := funext (radialDRAny_eq h.some)
      rw [e]; exact meromorphicOn_radialDR _ one_pos
    · have e : radialDRAny (f 0) = fun _ => 0 := by
        funext s; unfold radialDRAny; rw [dif_neg h]
      rw [e]; exact fun z _ => MeromorphicAt.const 0 z
  have hmer : MeromorphicOn g Set.univ := fun s _ =>
    (analyticAt_sphereArea s).meromorphicAt.mul (hR s trivial)
  change (fun s => merContinuation (fun s => splitIntegral s 0 f) (splitConvergence 0 f) s)
    =ᶠ[codiscrete ℂ] _
  rw [hsplit, hU]
  exact merContinuation_eventuallyEq hmer isOpen_univ Set.univ_nonempty

/-- **[P0.M0d]** Off a discrete set of `s`, neither `Γ((s+a)/2)` nor `Γ(n − (s+a)/2)` is at a
pole. -/
theorem gamma_ne_zero_codiscrete_shift (a n : ℂ) :
    {s : ℂ | Gamma ((s + a) / 2) ≠ 0 ∧ Gamma (n - (s + a) / 2) ≠ 0} ∈ codiscrete ℂ := by
  set h : ℂ → ℂ := fun s => (Gamma ((s + a) / 2))⁻¹ * (Gamma (n - (s + a) / 2))⁻¹
  have hd1 : Differentiable ℂ (fun s : ℂ => (Gamma ((s + a) / 2))⁻¹) :=
    differentiable_one_div_Gamma.comp (f := fun s : ℂ => (s + a) / 2) (by fun_prop)
  have hd2 : Differentiable ℂ (fun s : ℂ => (Gamma (n - (s + a) / 2))⁻¹) :=
    differentiable_one_div_Gamma.comp (f := fun s : ℂ => n - (s + a) / 2) (by fun_prop)
  have han : AnalyticOnNhd ℂ h Set.univ := fun s _ => (hd1.mul hd2).analyticAt s
  have hset : {s : ℂ | Gamma ((s + a) / 2) ≠ 0 ∧ Gamma (n - (s + a) / 2) ≠ 0} = h ⁻¹' {0}ᶜ := by
    ext s; simp [h]
  have hre : ∀ (q : ℝ) (m : ℕ), 0 < q → ((q : ℂ) ≠ -m) := fun q m hq hqm => by
    have := congrArg Complex.re hqm
    simp at this
    have : (0 : ℝ) ≤ m := m.cast_nonneg
    linarith
  rw [hset]
  by_cases hb : Gamma (n - 1 / 2) = 0
  · obtain ⟨k, hk⟩ := (Complex.Gamma_eq_zero_iff _).mp hb
    refine han.preimage_zero_mem_codiscrete (x := 2 / 3 - a) ?_
    have e : (2 / 3 - a + a) / 2 = 1 / 3 := by ring
    simp only [h, ne_eq, mul_eq_zero, inv_eq_zero, not_or, e]
    constructor
    · rw [Complex.Gamma_eq_zero_iff]; rintro ⟨m, hm⟩
      exact hre (1 / 3) m (by norm_num) (by push_cast; linear_combination hm)
    · rw [Complex.Gamma_eq_zero_iff]; rintro ⟨m, hm⟩
      have h6 := congrArg Complex.re (show (1 / 6 : ℂ) = (k : ℂ) - m by
        linear_combination hm - hk)
      simp at h6
      have : (1 : ℤ) = 6 * k - 6 * m := by
        have : (1 : ℝ) = 6 * k - 6 * m := by linarith
        exact_mod_cast this
      omega
  · refine han.preimage_zero_mem_codiscrete (x := 1 - a) ?_
    have e : (1 - a + a) / 2 = 1 / 2 := by ring
    simp only [h, ne_eq, mul_eq_zero, inv_eq_zero, not_or, e]
    refine ⟨?_, hb⟩
    rw [Complex.Gamma_eq_zero_iff]; rintro ⟨m, hm⟩
    exact hre (1 / 2) m (by norm_num) (by push_cast; linear_combination hm)

/-- **[P0.M4b] Radial dim reg of `k^a (k² + M²)^{−n}` with no parallel dimensions:**
`π^{s/2} Γ((s+a)/2)/Γ(s/2) · Γ(n − (s+a)/2)/Γ(n) · M^{s+a−2n}` off a discrete set. -/
theorem powerPropagator_zero (a n : ℂ) {M : ℝ} (hM : 0 < M) :
    (fun s => radialDimReg.integral s 0 (fun _ ρ => propagatorRadial a n M ρ))
      =ᶠ[codiscrete ℂ] fun s => (Real.pi : ℂ) ^ (s / 2) * Gamma ((s + a) / 2) / Gamma (s / 2) *
        Gamma (n - (s + a) / 2) / Gamma n * (M : ℂ) ^ (s + a - 2 * n) := by
  filter_upwards [radialDimReg_zero (fun _ ρ => propagatorRadial a n M ρ),
    gamma_ne_zero_codiscrete_shift a n,
    gamma_ne_zero_codiscrete 0] with s hs hp hq
  rw [hs, radialDRAny_eq (propagatorAdmissible a n hM)]
  have hs₁ : ∀ k : ℕ, (s + a) / 2 ≠ -k := fun k hk =>
    hp.1 ((Complex.Gamma_eq_zero_iff _).mpr ⟨k, hk⟩)
  have hs₂ : ∀ k : ℕ, n - (s + a) / 2 ≠ -k := fun k hk =>
    hp.2 ((Complex.Gamma_eq_zero_iff _).mpr ⟨k, hk⟩)
  rw [radialDR_propagator a n hM one_pos hs₁ hs₂]
  simp only [sphereArea, propagatorClosedForm]
  have h1 := hq.1
  field_simp


/-- **[P0.M4c]** `radialDRAny` only depends on the integrand on `(0, ∞)`. -/
theorem radialDRAny_congr {f g : ℝ → ℂ} (h : Set.EqOn f g (Set.Ioi 0)) :
    radialDRAny f = radialDRAny g := by
  funext s
  by_cases hf : Nonempty (RadialAdmissible f)
  · obtain ⟨A⟩ := hf
    rw [radialDRAny_eq A, radialDRAny_eq (A.congr h), radialDR_congr A h one_pos]
  · have hg : ¬ Nonempty (RadialAdmissible g) := fun ⟨B⟩ =>
      hf ⟨B.congr fun r hr => (h hr).symm⟩
    unfold radialDRAny
    rw [dif_neg hf, dif_neg hg]

/-- **[P0.M4d]** With no parallel dimensions, integrands that agree on `k_⊥ > 0` have the same
regulated value (off a discrete set). -/
theorem radialDimReg_zero_congr {f g : DRIntegrand 0} (h : Set.EqOn (f 0) (g 0) (Set.Ioi 0)) :
    (fun s => radialDimReg.integral s 0 f) =ᶠ[codiscrete ℂ]
      fun s => radialDimReg.integral s 0 g := by
  filter_upwards [radialDimReg_zero f, radialDimReg_zero g] with s hf hg
  rw [hf, hg, radialDRAny_congr h]

/-- **[P0.M4e]** `(√Δ)^{2w} = Δ^w` for `Δ > 0`. -/
theorem sqrt_cpow_two_mul {Δ : ℝ} (hΔ : 0 < Δ) (w : ℂ) :
    ((Real.sqrt Δ : ℝ) : ℂ) ^ (2 * w) = (Δ : ℂ) ^ w := by
  rw [← Real.sq_sqrt hΔ.le, ofReal_pow, ← sq_cpow_ofReal (Real.sqrt_nonneg _), Real.sqrt_sq
    (Real.sqrt_nonneg _)]

/-- **[P0.M4f]** Pointwise form of `(k²)^j (k² + Δ)^{−n}` as a propagator radial integrand. -/
theorem pow_propagator_eqOn {Δ : ℝ} (hΔ : 0 < Δ) (n : ℂ) (j : ℕ) :
    Set.EqOn (fun ρ : ℝ => ((ρ ^ 2 : ℝ) : ℂ) ^ j * ((ρ ^ 2 + Δ : ℝ) : ℂ) ^ (-n))
      (propagatorRadial (2 * j) n (Real.sqrt Δ)) (Set.Ioi 0) := by
  intro ρ hρ
  simp only [propagatorRadial]
  have hρ0 : (0 : ℝ) ≤ ρ := le_of_lt hρ
  have e1 : (ρ : ℂ) ^ ((2 : ℂ) * j) = ((ρ ^ 2 : ℝ) : ℂ) ^ j := by
    rw [← sq_cpow_ofReal hρ0, cpow_natCast]; push_cast; rfl
  have e2 : (ρ : ℂ) ^ 2 + ((Real.sqrt Δ : ℝ) : ℂ) ^ 2 = ((ρ ^ 2 + Δ : ℝ) : ℂ) := by
    rw [← ofReal_pow (Real.sqrt Δ), Real.sq_sqrt hΔ.le]; push_cast; ring
  rw [e1, e2]

/-- **[P0.M4] Euclidean scalar master formula** (Peskin–Schroeder (A.44) after (A.43)): for
`Δ > 0`, `∫ dˢℓ_E (ℓ_E² + Δ)^{−n} = π^{s/2} Γ(n − s/2)/Γ(n) · Δ^{s/2−n}` (off a discrete set). -/
theorem euclidean_scalar {Δ : ℝ} (hΔ : 0 < Δ) (n : ℂ) :
    (fun s => radialDimReg.integral s 0 (fun _ ρ => ((ρ ^ 2 + Δ : ℝ) : ℂ) ^ (-n)))
      =ᶠ[codiscrete ℂ] fun s => (Real.pi : ℂ) ^ (s / 2) * Gamma (n - s / 2) / Gamma n *
        (Δ : ℂ) ^ (s / 2 - n) := by
  have hM : 0 < Real.sqrt Δ := Real.sqrt_pos.mpr hΔ
  have heq := pow_propagator_eqOn hΔ n 0
  simp only [pow_zero, one_mul, Nat.cast_zero, mul_zero] at heq
  filter_upwards [radialDimReg_zero_congr (f := fun _ ρ => ((ρ ^ 2 + Δ : ℝ) : ℂ) ^ (-n))
      (g := fun _ ρ => propagatorRadial 0 n (Real.sqrt Δ) ρ) heq, powerPropagator_zero 0 n hM, gamma_ne_zero_codiscrete 0] with s h1 h2 h3
  rw [h1, h2, add_zero, show s - 2 * n = 2 * (s / 2 - n) by ring, sqrt_cpow_two_mul hΔ]
  have := h3.1
  field_simp

/-- **[P0.M5] Euclidean master formula with an `ℓ_E²` numerator** (Peskin–Schroeder (A.45) after
(A.43)): `∫ dˢℓ_E ℓ_E² (ℓ_E² + Δ)^{−n} = π^{s/2} (s/2) Γ(n − s/2 − 1)/Γ(n) · Δ^{s/2−n+1}`. -/
theorem euclidean_l2 {Δ : ℝ} (hΔ : 0 < Δ) (n : ℂ) :
    (fun s => radialDimReg.integral s 0
        (fun _ ρ => ((ρ ^ 2 : ℝ) : ℂ) * ((ρ ^ 2 + Δ : ℝ) : ℂ) ^ (-n)))
      =ᶠ[codiscrete ℂ] fun s => (Real.pi : ℂ) ^ (s / 2) * (s / 2) * Gamma (n - s / 2 - 1) /
        Gamma n * (Δ : ℂ) ^ (s / 2 - n + 1) := by
  have hM : 0 < Real.sqrt Δ := Real.sqrt_pos.mpr hΔ
  have heq := pow_propagator_eqOn hΔ n 1
  simp only [pow_one, Nat.cast_one, mul_one] at heq
  filter_upwards [radialDimReg_zero_congr
      (f := fun _ ρ => ((ρ ^ 2 : ℝ) : ℂ) * ((ρ ^ 2 + Δ : ℝ) : ℂ) ^ (-n))
      (g := fun _ ρ => propagatorRadial 2 n (Real.sqrt Δ) ρ) heq, powerPropagator_zero 2 n hM, gamma_ne_zero_codiscrete 0] with s h1 h2 h3
  rw [h1, h2, show s + 2 - 2 * n = 2 * (s / 2 - n + 1) by ring, sqrt_cpow_two_mul hΔ,
    show (s + 2) / 2 = s / 2 + 1 by ring, Complex.Gamma_add_one _ (fun h => h3.1 (by
      rw [h]; exact Complex.Gamma_zero)), show n - (s / 2 + 1) = n - s / 2 - 1 by ring]
  have := h3.1
  field_simp

/-- **[P0.M6] Euclidean master formula with an `(ℓ_E²)²` numerator** (Peskin–Schroeder (A.47)
after (A.43)): `∫ dˢℓ_E (ℓ_E²)² (ℓ_E² + Δ)^{−n}
  = π^{s/2} s(s+2)/4 · Γ(n − s/2 − 2)/Γ(n) · Δ^{s/2−n+2}`. -/
theorem euclidean_l4 {Δ : ℝ} (hΔ : 0 < Δ) (n : ℂ) :
    (fun s => radialDimReg.integral s 0
        (fun _ ρ => ((ρ ^ 2 : ℝ) : ℂ) ^ 2 * ((ρ ^ 2 + Δ : ℝ) : ℂ) ^ (-n)))
      =ᶠ[codiscrete ℂ] fun s => (Real.pi : ℂ) ^ (s / 2) * (s * (s + 2) / 4) *
        Gamma (n - s / 2 - 2) / Gamma n * (Δ : ℂ) ^ (s / 2 - n + 2) := by
  have hM : 0 < Real.sqrt Δ := Real.sqrt_pos.mpr hΔ
  have heq := pow_propagator_eqOn hΔ n 2
  rw [show (2 : ℂ) * ((2 : ℕ) : ℂ) = 4 by norm_num] at heq
  filter_upwards [radialDimReg_zero_congr
      (f := fun _ ρ => ((ρ ^ 2 : ℝ) : ℂ) ^ 2 * ((ρ ^ 2 + Δ : ℝ) : ℂ) ^ (-n))
      (g := fun _ ρ => propagatorRadial 4 n (Real.sqrt Δ) ρ) heq, powerPropagator_zero 4 n hM, gamma_ne_zero_codiscrete 0] with s h1 h2 h3
  have hs0 : s / 2 ≠ 0 := fun h => h3.1 (by rw [h]; exact Complex.Gamma_zero)
  have hs1 : s / 2 + 1 ≠ 0 := fun h => h3.1 (by
    rw [show s / 2 = -1 by linear_combination h]
    exact (Complex.Gamma_eq_zero_iff _).mpr ⟨1, by simp⟩)
  rw [h1, h2, show s + 4 - 2 * n = 2 * (s / 2 - n + 2) by ring, sqrt_cpow_two_mul hΔ,
    show (s + 4) / 2 = (s / 2 + 1) + 1 by ring, Complex.Gamma_add_one _ hs1,
    Complex.Gamma_add_one _ hs0, show n - (s / 2 + 1 + 1) = n - s / 2 - 2 by ring]
  have := h3.1
  field_simp
  ring

/-- **[P0.M8] Completing the square** (shift `ℓ → ℓ + x p`): for any functional obeying Wilson's
axioms, a shifted propagator power has the same regulated value as the unshifted one. -/
theorem DimReg.WilsonAxioms.shift_propagator {D : DimReg} (hD : D.WilsonAxioms) (r : ℕ)
    (p : EuclideanSpace ℝ (Fin r)) (M : ℝ) (b : ℂ)
    (hmem : propagatorIntegrand r 0 M b ∈ D.admissible r) :
    (fun s => D.integral s r (propagatorIntegrand r p M b)) =ᶠ[codiscrete ℂ]
      fun s => D.integral s r (propagatorIntegrand r 0 M b) := by
  have e : propagatorIntegrand r p M b = translate (propagatorIntegrand r 0 M b) p := by
    funext v ρ; simp [propagatorIntegrand, translate]
  rw [e]
  exact hD.translation r _ p hmem

end DISFact.DR
