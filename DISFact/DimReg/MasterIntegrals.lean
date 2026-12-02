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

end DISFact.DR
