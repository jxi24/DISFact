import DISFact.DimReg.SplitHardLoop
import DISFact.DimReg.SplitUVTerms

/-!
# Chapter 2 — Dimensional regularization: Gaussian generators are good (P0.G1)

Helpers for [P0.G1] `splitGood_gaussian` (#43, `OpenTasks.lean`). At fixed `v` the translated,
rescaled Gaussian is `e^{−c²‖v+q‖²} · e^{−(cρ)²}`. The radial profile `e^{−(cρ)²}` is radially
admissible (IR: Taylor polynomials; UV: no terms), and its radial continuation in dimension `x`
is `c^{−x} Γ(x/2)/2` for `Re x > 0`. So the transverse continuation is `A(s) e^{−c²‖v+q‖²}`
with `A` meromorphic, the ball piece is entire, the full integral converges everywhere, and
[P0.H0] `splitDR_of_ball_full` applies (also at `r = 0`).
-/

namespace DISFact.DR

open Complex MeasureTheory Set Filter Topology Asymptotics

/-- **[P0.G1.h1] Gaussian radial profile** `ρ ↦ e^{−(cρ)²}`. -/
noncomputable def gaussRadial (c : ℝ) (ρ : ℝ) : ℂ := (Real.exp (-(c * ρ) ^ 2) : ℂ)

/-- **[P0.G1.h2] IR expansion terms of the Gaussian profile:**
`∑_{k<K} (−c²)^k/k! · ρ^{2k}` (its Taylor polynomial). -/
noncomputable def gaussIRTerms (c : ℝ) (K : ℕ) : List (ℂ × ℂ) :=
  (List.range K).map fun k => ((-(c : ℂ) ^ 2) ^ k / k.factorial, ((2 * k : ℕ) : ℂ))

/-- **[P0.G1.h3]** The Gaussian profile minus its IR power sum is the exponential remainder. -/
theorem gaussRadial_sub_powerSum (c : ℝ) (K : ℕ) (ρ : ℝ) :
    gaussRadial c ρ - powerSum (gaussIRTerms c K) ρ =
      exp (-((c : ℂ) * ρ) ^ 2) -
        ∑ m ∈ Finset.range K, (-((c : ℂ) * ρ) ^ 2) ^ m / m.factorial := by
  rw [gaussRadial, gaussIRTerms, powerSum_range]
  congr 1
  · push_cast; ring_nf
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [cpow_natCast]
    push_cast
    rw [mul_pow, ← neg_mul, mul_pow, pow_mul]
    ring

/-- **[P0.G1.h4] IR bound:** the Gaussian profile minus its `K`-term Taylor polynomial is
`O(ρ^{2K})` as `ρ → 0⁺`. -/
theorem gaussRadial_ir_bound (c : ℝ) {K : ℕ} (hK : 0 < K) :
    (fun ρ => gaussRadial c ρ - powerSum (gaussIRTerms c K) ρ) =O[𝓝[>] 0]
      fun ρ => ρ ^ ((2 * K : ℕ) : ℝ) := by
  have ht : Tendsto (fun ρ : ℝ => (c * ρ) ^ 2) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun ρ : ℝ => (c * ρ) ^ 2) (𝓝 0) (𝓝 ((c * 0) ^ 2)) :=
      (by fun_prop : Continuous fun ρ : ℝ => (c * ρ) ^ 2).tendsto 0
    simpa using this.mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ ρ in 𝓝[>] 0, (c * ρ) ^ 2 ≤ 1 := ht.eventually (ge_mem_nhds one_pos)
  refine IsBigO.of_bound ((c ^ 2) ^ K * ((K.succ : ℝ) * (K.factorial * K : ℝ)⁻¹)) ?_
  filter_upwards [hev, self_mem_nhdsWithin] with ρ hρ (hρ0 : 0 < ρ)
  rw [gaussRadial_sub_powerSum]
  have hz : ‖-((c : ℂ) * ρ) ^ 2‖ = (c * ρ) ^ 2 := by
    rw [norm_neg, norm_pow, ← ofReal_mul, norm_real, Real.norm_eq_abs, sq_abs]
  have hb := Complex.exp_bound (x := -((c : ℂ) * ρ) ^ 2) (by rw [hz]; exact hρ) hK
  rw [hz] at hb
  refine hb.trans (le_of_eq ?_)
  rw [Real.rpow_natCast, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  ring

/-- **[P0.G1.h5] UV bound:** the Gaussian profile is `O(ρ^{−N})` as `ρ → ∞`, for every `N`. -/
theorem gaussRadial_uv_bound {c : ℝ} (hc : 0 < c) (N : ℝ) :
    (fun ρ => gaussRadial c ρ - powerSum [] ρ) =O[atTop] fun ρ => ρ ^ (-N) := by
  have h1 := rpow_mul_exp_neg_mul_sq_isLittleO_exp_neg (b := c ^ 2) (by positivity) N
  have h2 : (fun x : ℝ => Real.exp (-(1 / 2) * x)) =O[atTop] fun _ => (1 : ℝ) := by
    refine Tendsto.isBigO_one ℝ (c := (0 : ℝ)) ?_
    have : Tendsto (fun x : ℝ => (1 / 2) * x) atTop atTop :=
      tendsto_id.const_mul_atTop (by norm_num)
    refine (Real.tendsto_exp_neg_atTop_nhds_zero.comp this).congr fun x => ?_
    simp only [Function.comp_apply, neg_mul]
  have h4 := (isBigO_refl (fun ρ : ℝ => ρ ^ (-N)) atTop).mul (h1.isBigO.trans h2)
  simp only [mul_one] at h4
  refine isBigO_norm_left.mp (h4.congr' ?_ EventuallyEq.rfl)
  filter_upwards [eventually_gt_atTop 0] with ρ hρ
  rw [powerSum_nil, sub_zero, gaussRadial, norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _), ← mul_assoc, ← Real.rpow_add hρ, neg_add_cancel,
    Real.rpow_zero, one_mul]
  ring_nf

/-- **[P0.G1.h6] The Gaussian profile is radially admissible.** -/
noncomputable def gaussAdmissible {c : ℝ} (hc : 0 < c) : RadialAdmissible (gaussRadial c) where
  cont := (by unfold gaussRadial; fun_prop : Continuous (gaussRadial c)).continuousOn
  ir N := ⟨gaussIRTerms c (N + 1), ((2 * (N + 1) : ℕ) : ℝ), gaussRadial_ir_bound c N.succ_pos⟩
  ir_order N := by push_cast; linarith
  uv N := ⟨[], N, gaussRadial_uv_bound hc N⟩
  uv_order _ := le_rfl

/-- **[P0.G1.h7]** For `Re x > 0`, `ρ^{x−1} e^{−(cρ)²}` is integrable on `(0, ∞)`. -/
theorem integrableOn_gaussRadial {c : ℝ} (hc : 0 < c) {x : ℂ} (hx : 0 < x.re) :
    IntegrableOn (fun ρ : ℝ => (ρ : ℂ) ^ (x - 1) * gaussRadial c ρ) (Ioi 0) := by
  have hi := integrableOn_rpow_mul_exp_neg_mul_sq (b := c ^ 2) (by positivity)
    (s := x.re - 1) (by linarith)
  refine hi.mono' ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    exact (continuousOn_rpow_complex (x - 1)).mul
      (by unfold gaussRadial; fun_prop : Continuous (gaussRadial c)).continuousOn
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with ρ (hρ : 0 < ρ)
    rw [norm_mul, norm_cpow_eq_rpow_re_of_pos hρ, gaussRadial, norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _), sub_re, one_re]
    refine le_of_eq ?_
    congr 2
    ring

/-- **[P0.G1.h8] Radial continuation of the Gaussian profile:** `c^{−x} Γ(x/2)/2` for
`Re x > 0`. -/
theorem radialDRAny_gaussRadial {c : ℝ} (hc : 0 < c) {x : ℂ} (hx : 0 < x.re) :
    radialDRAny (gaussRadial c) x = (c : ℂ) ^ (-x) * (Gamma (x / 2) / 2) := by
  rw [radialDRAny_eq (gaussAdmissible hc),
    radialDR_eq_radialIntegral _ one_pos (integrableOn_gaussRadial hc hx)]
  have e1 : radialIntegral x (gaussRadial c) =
      mellin (fun t : ℝ => (fun u : ℝ => ((Real.exp (-u ^ 2) : ℝ) : ℂ)) (c * t)) x := by
    simp only [radialIntegral, mellin, smul_eq_mul, gaussRadial]
  have e2 : (fun u : ℝ => ((Real.exp (-u ^ 2) : ℝ) : ℂ)) =
      fun u => (fun w : ℝ => ((Real.exp (-w) : ℝ) : ℂ)) (u ^ (2 : ℝ)) := by
    funext u; simp only [Real.rpow_two]
  rw [e1, mellin_comp_mul_left (fun u : ℝ => ((Real.exp (-u ^ 2) : ℝ) : ℂ)) x hc, e2,
    mellin_comp_rpow (fun w : ℝ => ((Real.exp (-w) : ℝ) : ℂ)), ← GammaIntegral_eq_mellin,
    ← Gamma_eq_integral (by simpa using hx)]
  simp only [smul_eq_mul, abs_two, real_smul]
  push_cast
  ring

/-- **[P0.G1.h9] Factorization of the profile:** at fixed `v` the translated, rescaled Gaussian
is `e^{−c²‖v+q‖²}` times the Gaussian profile. -/
theorem gaussian_profile (r : ℕ) (c : ℝ) (q v : EuclideanSpace ℝ (Fin r)) :
    translate (rescale (gaussian r) c) q v =
      fun ρ => ((Real.exp (-(c ^ 2 * ‖v + q‖ ^ 2)) : ℝ) : ℂ) * gaussRadial c ρ := by
  funext ρ
  simp only [translate, rescale, gaussian, gaussRadial, norm_smul, Real.norm_eq_abs, mul_pow,
    sq_abs]
  rw [← ofReal_mul, ← Real.exp_add]
  congr 2
  ring

/-- **[P0.G1.h10]** A constant multiple of a radially admissible profile is admissible. -/
theorem nonempty_radialAdmissible_const_mul {f : ℝ → ℂ} (hf : Nonempty (RadialAdmissible f))
    (K : ℂ) : Nonempty (RadialAdmissible fun ρ => K * f ρ) := by
  obtain ⟨A⟩ := hf
  obtain ⟨Z⟩ := nonempty_radialAdmissible_zero
  exact ⟨(Z.addSmul A K).congr fun ρ _ => zero_add _⟩

/-- **[P0.G1.h11] Transverse continuation of the Gaussian:**
`[Ω_{s−r} · radial continuation of e^{−(cρ)²} in dimension s − r] · e^{−c²‖v+q‖²}`, at every
`s` and `v`. -/
theorem transverseDR_gaussian (r : ℕ) {c : ℝ} (hc : 0 < c) (q : EuclideanSpace ℝ (Fin r))
    (s : ℂ) (v : EuclideanSpace ℝ (Fin r)) :
    transverseDR s r (translate (rescale (gaussian r) c) q) v =
      (sphereArea (s - r) * radialDRAny (gaussRadial c) (s - r)) *
        ((Real.exp (-(c ^ 2 * ‖v + q‖ ^ 2)) : ℝ) : ℂ) := by
  rw [transverseDR, gaussian_profile, radialDRAny_const_mul ⟨gaussAdmissible hc⟩]
  ring

/-- **[P0.G1.h12]** For `Re x > 0`,
`Ω_x · [radial continuation of e^{−(cρ)²}](x) = π^{x/2} c^{−x}`. -/
theorem sphereArea_mul_radialDRAny_gaussRadial {c : ℝ} (hc : 0 < c) {x : ℂ} (hx : 0 < x.re) :
    sphereArea x * radialDRAny (gaussRadial c) x = (Real.pi : ℂ) ^ (x / 2) * (c : ℂ) ^ (-x) := by
  have hG : Gamma (x / 2) ≠ 0 := Gamma_ne_zero_of_re_pos (by simpa using hx)
  rw [radialDRAny_gaussRadial hc hx, sphereArea]
  field_simp

/-- **[P0.G1.h13]** The parallel Gaussian `e^{−c²‖v+q‖²}` is integrable on `ℝʳ`. -/
theorem integrable_gaussParallel (r : ℕ) {c : ℝ} (hc : 0 < c) (q : EuclideanSpace ℝ (Fin r)) :
    Integrable fun v : EuclideanSpace ℝ (Fin r) =>
      ((Real.exp (-(c ^ 2 * ‖v + q‖ ^ 2)) : ℝ) : ℂ) := by
  have hb : 0 < ((c : ℂ) ^ 2).re := by rw [← ofReal_pow, ofReal_re]; positivity
  have h0 : Integrable fun w : EuclideanSpace ℝ (Fin r) => cexp (-((c : ℂ) ^ 2) * ‖w‖ ^ 2) := by
    simpa using
      GaussianFourier.integrable_cexp_neg_mul_sq_norm_add hb 0 (0 : EuclideanSpace ℝ (Fin r))
  refine (h0.comp_add_right q).congr (Eventually.of_forall fun v => ?_)
  simp only [ofReal_exp]
  push_cast
  ring_nf

/-- **[P0.G1.h14]** `∫_{ℝʳ} e^{−c²‖v+q‖²} dv = (π/c²)^{r/2}`. -/
theorem integral_gaussParallel (r : ℕ) {c : ℝ} (hc : 0 < c) (q : EuclideanSpace ℝ (Fin r)) :
    ∫ v : EuclideanSpace ℝ (Fin r), ((Real.exp (-(c ^ 2 * ‖v + q‖ ^ 2)) : ℝ) : ℂ) =
      ((Real.pi : ℂ) / (c : ℂ) ^ 2) ^ ((r : ℂ) / 2) := by
  have hb : 0 < ((c : ℂ) ^ 2).re := by rw [← ofReal_pow, ofReal_re]; positivity
  have e : (fun v : EuclideanSpace ℝ (Fin r) => ((Real.exp (-(c ^ 2 * ‖v + q‖ ^ 2)) : ℝ) : ℂ)) =
      fun v => (fun w : EuclideanSpace ℝ (Fin r) => cexp (-((c : ℂ) ^ 2) * ‖w‖ ^ 2)) (v + q) := by
    funext v
    simp only [ofReal_exp]
    push_cast
    ring_nf
  rw [e, integral_add_right_eq_self (fun w : EuclideanSpace ℝ (Fin r) =>
    cexp (-((c : ℂ) ^ 2) * ‖w‖ ^ 2)) q, GaussianFourier.integral_cexp_neg_mul_sq_norm hb,
    finrank_euclideanSpace_fin]

/-- **[P0.G1.h15]** Algebra: `π^{(s−r)/2} c^{−(s−r)} (π/c²)^{r/2} = c^{−s} π^{s/2}`. -/
theorem gaussian_alg {c : ℝ} (hc : 0 < c) (r : ℕ) (s : ℂ) :
    (Real.pi : ℂ) ^ ((s - r) / 2) * (c : ℂ) ^ (-(s - r)) *
        ((Real.pi : ℂ) / (c : ℂ) ^ 2) ^ ((r : ℂ) / 2) =
      (c : ℂ) ^ (-s) * (Real.pi : ℂ) ^ (s / 2) := by
  have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_pos.ne'
  have hc0 : (c : ℂ) ≠ 0 := ofReal_ne_zero.mpr hc.ne'
  have hq : (Real.pi : ℂ) / (c : ℂ) ^ 2 = ((Real.pi / c ^ 2 : ℝ) : ℂ) := by push_cast; rfl
  have hq0 : ((Real.pi / c ^ 2 : ℝ) : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (div_pos Real.pi_pos (by positivity)).ne'
  rw [hq, cpow_def_of_ne_zero hpi, cpow_def_of_ne_zero hc0, cpow_def_of_ne_zero hq0,
    cpow_def_of_ne_zero hc0, cpow_def_of_ne_zero hpi, ← Complex.exp_add, ← Complex.exp_add,
    ← Complex.exp_add]
  congr 1
  rw [← ofReal_log Real.pi_pos.le, ← ofReal_log hc.le,
    ← ofReal_log (div_pos Real.pi_pos (by positivity)).le,
    Real.log_div Real.pi_pos.ne' (by positivity), Real.log_pow]
  push_cast
  ring

/-- **[P0.G1.h16] Gaussian generators are good, with value `c^{−s} π^{s/2}`.** The transverse
continuation is `A(s) e^{−c²‖v+q‖²}`, so [P0.H0] `splitDR_of_ball_full` applies; `A(s)(π/c²)^{r/2}`
equals `c^{−s} π^{s/2}` on `Re s > r`, hence off a discrete set, hence everywhere (normal forms). -/
theorem splitGood_gaussian_of_ball_full (r : ℕ) {c : ℝ} (hc : 0 < c)
    (q : EuclideanSpace ℝ (Fin r)) :
    SplitGood r (translate (rescale (gaussian r) c) q) ∧
      splitDR r (translate (rescale (gaussian r) c) q) =
        fun s => (c : ℂ) ^ (-s) * (Real.pi : ℂ) ^ (s / 2) := by
  set A : ℂ → ℂ := fun s => sphereArea (s - r) * radialDRAny (gaussRadial c) (s - r) with hAdef
  set K : EuclideanSpace ℝ (Fin r) → ℂ :=
    fun v => ((Real.exp (-(c ^ 2 * ‖v + q‖ ^ 2)) : ℝ) : ℂ) with hKdef
  set F : ℂ → ℂ := fun _ => ((Real.pi : ℂ) / (c : ℂ) ^ 2) ^ ((r : ℂ) / 2) with hFdef
  set E : ℂ → ℂ := fun s => (c : ℂ) ^ (-s) * (Real.pi : ℂ) ^ (s / 2) with hEdef
  have hsub : ∀ s : ℂ, AnalyticAt ℂ (fun s : ℂ => s - (r : ℂ)) s := fun s => by fun_prop
  have hA : MeromorphicOn A univ := fun s _ => by
    have h1 : AnalyticAt ℂ (sphereArea ∘ fun s : ℂ => s - (r : ℂ)) s :=
      AnalyticAt.comp (g := sphereArea) (f := fun s : ℂ => s - (r : ℂ))
        (analyticAt_sphereArea (s - r)) (hsub s)
    have h2 : MeromorphicAt (radialDRAny (gaussRadial c) ∘ fun s : ℂ => s - (r : ℂ)) s :=
      MeromorphicAt.comp_analyticAt (g := fun s : ℂ => s - (r : ℂ))
        (meromorphicOn_radialDRAny (gaussRadial c) (s - r) trivial) (hsub s)
    exact h1.meromorphicAt.mul h2
  have hF : MeromorphicOn F univ := fun s _ => MeromorphicAt.const _ s
  have hKint : Integrable K := integrable_gaussParallel r hc q
  obtain ⟨hst, heq⟩ := splitDR_of_ball_full (f := translate (rescale (gaussian r) c) q) hA
    (g := fun _ => K) hF 0
    (Eventually.of_forall fun s v => transverseDR_gaussian r hc q s v)
    (fun _ _ => differentiable_const _) (fun _ _ _ => hKint.integrableOn)
    (Eventually.of_forall fun _ => ⟨hKint, integral_gaussParallel r hc q⟩)
  have hEan : ∀ s, AnalyticAt ℂ E s := fun s =>
    (analyticAt_const.cpow (by fun_prop) (ofReal_mem_slitPlane.mpr hc)).mul
      (analyticAt_const.cpow (by fun_prop) (ofReal_mem_slitPlane.mpr Real.pi_pos))
  have hAF : (fun s => A s * F s) =ᶠ[codiscrete ℂ] E := by
    refine eventuallyEq_codiscrete_of_codiscreteWithin (fun s hs => (hA s hs).mul (hF s hs))
      (fun s _ => (hEan s).meromorphicAt) (isOpen_rightHalf (r : ℝ)) (rightHalf_nonempty _)
      (Filter.mem_of_superset (self_mem_codiscreteWithin _) fun s (hs : (r : ℝ) < s.re) => ?_)
    have hx : 0 < (s - r).re := by simp only [sub_re, natCast_re]; linarith
    change sphereArea (s - r) * radialDRAny (gaussRadial c) (s - r) * F s = E s
    rw [sphereArea_mul_radialDRAny_gaussRadial hc hx]
    exact gaussian_alg hc r s
  refine ⟨⟨⟨1, hst⟩, fun v => ?_⟩, eq_of_meromorphicNFOn_of_codiscrete
    (meromorphicNFOn_splitDR r _) (fun s _ => (hEan s).meromorphicNFAt) (heq.trans hAF)⟩
  rw [gaussian_profile]
  exact nonempty_radialAdmissible_const_mul ⟨gaussAdmissible hc⟩ _

end DISFact.DR
