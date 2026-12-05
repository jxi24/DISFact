import DISFact.DimReg.SplitTranslated
import DISFact.DimReg.FeynmanE1

/-!
# Chapter 2 — Dimensional regularization: the general hard loop at `r ≥ 1` (P0.H)

Second step towards the `r = 2` hard-loop transverse integrands (decision of the project lead,
2026-12-04, PR #28). At fixed `l^±` the integrand is a product of complex-mass propagators, each
translated by its own external transverse momentum `pᵢ`, times a numerator. Here

  `f(v, ρ) = ∏ₗ ⟨eₗ, v⟩ · ρ^a · ∏ᵢ (‖v + pᵢ‖² + ρ² + μᵢ)^{−bᵢ}`.

Products of linear forms `∏ₗ ⟨eₗ, v⟩` span the polynomials in `v`, and `a = 0, 2` gives the
numerators `w₀ + l_ε² w₁` of degree `≤ 1` in `ρ²`; the good integrands form a submodule
([P0.S13]), so these generators cover every polynomial numerator.

* [P0.H1–H3] The transverse continuation at fixed `v`, for every `s` off a discrete set that does
  not depend on `v`: the complex-mass product closed form ([P0.FP.E]) with masses
  `μᵢ(v) = ‖v + pᵢ‖² + μᵢ`. The candidate poles of the radial continuation are tracked through the
  product, so the exceptional set is the pole set of the closed form.
* [P0.H0] A stable radius follows from an entire ball piece and a full parallel integral that
  converges on a left half-plane with a meromorphic continuation (the UV piece is the difference).
* [P0.H4] The ball piece is entire: on a ball the Feynman mass stays in a fixed annulus.
* [P0.H5–H9] The full integral, by Fubini over `ℝʳ × Δ_n`: at each `x` the Feynman mass is
  `‖v + P(x)‖² + M(x)`, the shift `v = u − P(x)` expands the numerator into homogeneous terms, and
  polar coordinates turn each into a sphere moment times a radial closed form.
* [P0.H] The hard loop has stable radius 1, with its value; [P0.Ha] it is good.
-/

namespace DISFact.DR

open Complex MeasureTheory Set Filter Topology

/-! ### Exponents of the product expansions -/

/-- **[P0.H1d] Exponent form of admissibility data:** every IR exponent is `a + 2k` and every UV
exponent is `a − 2β − 2k` (`k ∈ ℕ`), as for `ρ^a (ρ² + μ)^{−β}`. -/
def RadialAdmissible.ExpForm {f : ℝ → ℂ} (A : RadialAdmissible f) (a β : ℂ) : Prop :=
  ∀ N, (∀ t ∈ (A.ir N).terms, ∃ k : ℕ, t.2 = a + 2 * k) ∧
    ∀ t ∈ (A.uv N).terms, ∃ k : ℕ, t.2 = a - 2 * β - 2 * k

/-- **[P0.H1a]** Terms of `mulTerms` are products of terms. -/
theorem mem_mulTerms {L L' : List (ℂ × ℂ)} {t : ℂ × ℂ} (ht : t ∈ mulTerms L L') :
    ∃ t₁ ∈ L, ∃ t₂ ∈ L', t = (t₁.1 * t₂.1, t₁.2 + t₂.2) := by
  simp only [mulTerms, List.mem_flatMap, List.mem_map] at ht
  obtain ⟨t₁, h₁, t₂, h₂, rfl⟩ := ht
  exact ⟨t₁, h₁, t₂, h₂, rfl⟩

/-- **[P0.H1b]** The exponent form of a product. -/
theorem RadialAdmissible.ExpForm.mul {f g : ℝ → ℂ} {A : RadialAdmissible f}
    {B : RadialAdmissible g} {a β a' β' : ℂ} (hA : A.ExpForm a β) (hB : B.ExpForm a' β') :
    (A.mul B).ExpForm (a + a') (β + β') := by
  intro N
  refine ⟨fun t ht => ?_, fun t ht => ?_⟩
  · obtain ⟨t₁, h₁, t₂, h₂, rfl⟩ := mem_mulTerms ht
    obtain ⟨k₁, e₁⟩ := (hA _).1 t₁ h₁
    obtain ⟨k₂, e₂⟩ := (hB _).1 t₂ h₂
    exact ⟨k₁ + k₂, by simp only [e₁, e₂]; push_cast; ring⟩
  · obtain ⟨t₁, h₁, t₂, h₂, rfl⟩ := mem_mulTerms ht
    obtain ⟨k₁, e₁⟩ := (hA _).2 t₁ h₁
    obtain ⟨k₂, e₂⟩ := (hB _).2 t₂ h₂
    exact ⟨k₁ + k₂, by simp only [e₁, e₂]; push_cast; ring⟩

/-- **[P0.H1c]** Transport along equality on `(0, ∞)` keeps the exponents. -/
theorem RadialAdmissible.ExpForm.congr {f g : ℝ → ℂ} {A : RadialAdmissible f} {a β : ℂ}
    (hA : A.ExpForm a β) (h : EqOn f g (Ioi 0)) : (A.congr h).ExpForm a β :=
  hA

/-- **[P0.H1e]** The exponent form of `ρ^α`. -/
theorem expForm_scaleless (α : ℂ) : (scalelessAdmissible α).ExpForm α 0 := by
  intro N
  refine ⟨fun t ht => ⟨0, ?_⟩, fun t ht => ⟨0, ?_⟩⟩ <;>
  · simp only [scalelessAdmissible, List.mem_singleton] at ht
    subst ht; simp

/-- **[P0.H1f]** The exponent form of `(ρ² + μ)^{−b}`. -/
theorem expForm_propagatorC (b : ℂ) {μ : ℂ} (hμ : μ ∈ slitPlane) :
    (propagatorAdmissibleC 0 b hμ).ExpForm 0 b := by
  intro N
  refine ⟨fun t ht => ?_, fun t ht => ?_⟩
  · simp only [propagatorAdmissibleC, propagatorIRTermsC, List.mem_map, List.mem_range] at ht
    obtain ⟨k, -, rfl⟩ := ht
    exact ⟨k, rfl⟩
  · simp only [propagatorAdmissibleC, propagatorUVTermsC, List.mem_map, List.mem_range] at ht
    obtain ⟨k, -, rfl⟩ := ht
    exact ⟨k, rfl⟩

/-- **[P0.H1g]** Candidate poles of data in exponent form lie in the pole set of the closed form
`Γ((s + a)/2) Γ(β − (s + a)/2)`. -/
theorem RadialAdmissible.ExpForm.poles_subset {f : ℝ → ℂ} {A : RadialAdmissible f} {a β : ℂ}
    (hA : A.ExpForm a β) : A.poles ⊆ propagatorPoles a β := by
  rintro s ⟨α, ⟨N, t, ht, rfl⟩, hs⟩
  rcases List.mem_append.mp ht with ht | ht
  · obtain ⟨k, e⟩ := (hA N).1 t ht
    left
    rw [Complex.Gamma_eq_zero_iff]
    exact ⟨k, by rw [e] at hs; linear_combination hs / 2⟩
  · obtain ⟨k, e⟩ := (hA N).2 t ht
    right
    rw [Complex.Gamma_eq_zero_iff]
    exact ⟨k, by rw [e] at hs; linear_combination -hs / 2⟩

/-- **[P0.H1h]** Admissibility data in exponent form for a finite product of propagators. -/
theorem exists_expForm_prod {ι : Type*} (S : Finset ι) (μ : ι → ℂ) (hμ : ∀ i, μ i ∈ slitPlane)
    (b : ι → ℂ) :
    ∃ A : RadialAdmissible (fun ρ : ℝ => ∏ i ∈ S, ((ρ : ℂ) ^ 2 + μ i) ^ (-b i)),
      A.ExpForm 0 (∑ i ∈ S, b i) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨(scalelessAdmissible 0).congr fun ρ _ => ?_, ?_⟩
    · simp
    · simpa using (expForm_scaleless 0).congr (g := fun ρ : ℝ => ∏ i ∈ (∅ : Finset ι),
        ((ρ : ℂ) ^ 2 + μ i) ^ (-b i)) (fun ρ _ => by simp)
  | insert j S hj ih =>
    obtain ⟨AS, hAS⟩ := ih
    have hj' : EqOn (propagatorRadialC 0 (b j) (μ j)) (fun ρ : ℝ => ((ρ : ℂ) ^ 2 + μ j) ^ (-b j))
        (Ioi 0) := fun ρ _ => by simp [propagatorRadialC]
    set Aj := (propagatorAdmissibleC 0 (b j) (hμ j)).congr hj'
    have hAj : Aj.ExpForm 0 (b j) := (expForm_propagatorC (b j) (hμ j)).congr hj'
    have heq : EqOn (fun ρ : ℝ => ((ρ : ℂ) ^ 2 + μ j) ^ (-b j) *
        ∏ i ∈ S, ((ρ : ℂ) ^ 2 + μ i) ^ (-b i))
        (fun ρ : ℝ => ∏ i ∈ insert j S, ((ρ : ℂ) ^ 2 + μ i) ^ (-b i)) (Ioi 0) := fun ρ _ => by
      simp [Finset.prod_insert hj]
    refine ⟨(Aj.mul AS).congr heq, ?_⟩
    have := (hAj.mul hAS).congr heq
    rw [Finset.sum_insert hj]
    simpa using this

/-- **[P0.H1] Admissibility data in exponent form for the E1 product integrand**
`ρ^a ∏ᵢ (ρ² + μᵢ)^{−bᵢ}`: the candidate poles lie in `propagatorPoles a (Σ bᵢ)`, a set that does
not depend on the masses. -/
theorem exists_expForm_radialProductC {n : ℕ} (a : ℂ) {μ : Fin (n + 1) → ℂ}
    (hμ : ∀ i, μ i ∈ lowerSlit) (b : Fin (n + 1) → ℂ) :
    ∃ A : RadialAdmissible (radialProductC a μ b), A.poles ⊆ propagatorPoles a (∑ i, b i) := by
  obtain ⟨P, hP⟩ := exists_expForm_prod Finset.univ μ (fun i => mem_slitPlane_of_mem_lowerSlit (hμ i))
    b
  have h := (expForm_scaleless a).mul hP
  simp only [add_zero, zero_add] at h
  exact ⟨(scalelessAdmissible a).mul P, h.poles_subset⟩

/-- **[P0.H2a]** The complement of the closed-form pole set is open and preconnected. -/
theorem isPreconnected_compl_propagatorPoles (a b : ℂ) :
    IsOpen (propagatorPoles a b)ᶜ ∧ IsPreconnected (propagatorPoles a b)ᶜ :=
  ⟨(isClosed_propagatorPoles a b).isOpen_compl,
    ((countable_propagatorPoles a b).isPathConnected_compl_of_one_lt_rank
      (by rw [Complex.rank_real_complex]; norm_num)).isConnected.isPreconnected⟩

/-- **[P0.H2b]** The closed form of [P0.FP.E] is analytic off `propagatorPoles a (Σ bᵢ)`. -/
theorem analyticAt_productClosedFormC {n : ℕ} (a : ℂ) {μ : Fin (n + 1) → ℂ}
    {b : Fin (n + 1) → ℂ} (hμ : ∀ i, μ i ∈ lowerSlit) (hb : ∀ i, 0 < (b i).re) {s : ℂ}
    (hs : s ∉ propagatorPoles a (∑ i, b i)) :
    AnalyticAt ℂ (fun s => (Real.pi : ℂ) ^ (s / 2) * Gamma ((s + a) / 2) / Gamma (s / 2) *
      Gamma ((∑ i, b i) - (s + a) / 2) / (∏ i, Gamma (b i)) *
        feynMassIntegralC (s + a) μ b) s := by
  simp only [propagatorPoles, mem_ofPred_eq, not_or] at hs
  have hpi : AnalyticAt ℂ (fun s : ℂ => (Real.pi : ℂ) ^ (s / 2)) s :=
    analyticAt_const.cpow (by fun_prop) (ofReal_mem_slitPlane.mpr Real.pi_pos)
  have hinv : AnalyticAt ℂ (fun s : ℂ => (Gamma (s / 2))⁻¹) s :=
    (differentiable_one_div_Gamma.comp (f := fun s : ℂ => s / 2) (by fun_prop)).analyticAt s
  have hF : AnalyticAt ℂ (fun s => feynMassIntegralC (s + a) μ b) s :=
    ((differentiable_feynMassIntegralC hμ hb).comp (f := fun s : ℂ => s + a)
      (by fun_prop)).analyticAt s
  have hG1 : AnalyticAt ℂ (fun s : ℂ => Gamma ((s + a) / 2)) s :=
    analyticAt_Gamma_comp (by fun_prop) hs.1
  have hG2 : AnalyticAt ℂ (fun s : ℂ => Gamma ((∑ i, b i) - (s + a) / 2)) s :=
    analyticAt_Gamma_comp (by fun_prop) hs.2
  have e : (fun s => (Real.pi : ℂ) ^ (s / 2) * Gamma ((s + a) / 2) / Gamma (s / 2) *
      Gamma ((∑ i, b i) - (s + a) / 2) / (∏ i, Gamma (b i)) * feynMassIntegralC (s + a) μ b) =
      fun s => (Real.pi : ℂ) ^ (s / 2) * Gamma ((s + a) / 2) * (Gamma (s / 2))⁻¹ *
        Gamma ((∑ i, b i) - (s + a) / 2) * (∏ i, Gamma (b i))⁻¹ *
          feynMassIntegralC (s + a) μ b := by
    funext s; simp only [div_eq_mul_inv]
  rw [e]
  exact ((((hpi.mul hG1).mul hinv).mul hG2).mul analyticAt_const).mul hF

/-- **[P0.H2] The radial continuation of an E1 product, at every `s` off the pole set.** For
`μᵢ ∈ lowerSlit`, `Re bᵢ > 0` and `s ∉ propagatorPoles a (Σ bᵢ)` (a set that does not depend on
the masses):
`Ω_s · [radial continuation of ρ^a ∏ (ρ² + μᵢ)^{−bᵢ}](s)
  = π^{s/2} Γ((s+a)/2)/Γ(s/2) · Γ(Σb − (s+a)/2)/∏Γ(bᵢ) · ∫_{Δ_n} ∏ xᵢ^{bᵢ−1} (Σ xᵢμᵢ)^{(s+a)/2−Σb}`.
Both sides are analytic on the complement of the pole set, which is connected, and they agree
on the strip of convergence ([P0.FP.E9]). -/
theorem sphereArea_mul_radialDRAny_radialProductC {n : ℕ} (a : ℂ) {μ : Fin (n + 1) → ℂ}
    {b : Fin (n + 1) → ℂ} (hμ : ∀ i, μ i ∈ lowerSlit) (hb : ∀ i, 0 < (b i).re) {s : ℂ}
    (hs : s ∉ propagatorPoles a (∑ i, b i)) :
    sphereArea s * radialDRAny (radialProductC a μ b) s =
      (Real.pi : ℂ) ^ (s / 2) * Gamma ((s + a) / 2) / Gamma (s / 2) *
        Gamma ((∑ i, b i) - (s + a) / 2) / (∏ i, Gamma (b i)) * feynMassIntegralC (s + a) μ b := by
  obtain ⟨A, hA⟩ := exists_expForm_radialProductC a hμ b
  set B := ∑ i, b i with hB
  have hBre : 0 < B.re := by
    simp only [B, re_sum]; exact Finset.sum_pos (fun i _ => hb i) Finset.univ_nonempty
  obtain ⟨hopen, hconn⟩ := isPreconnected_compl_propagatorPoles a B
  rw [radialDRAny_eq A]
  have hL : AnalyticOnNhd ℂ (fun s => sphereArea s * radialDR A 1 s) (propagatorPoles a B)ᶜ :=
    fun z hz => (analyticAt_sphereArea z).mul (analyticAt_radialDR A one_pos
      fun h => hz (closure_minimal hA (isClosed_propagatorPoles a B) h))
  have hR : AnalyticOnNhd ℂ (fun s => (Real.pi : ℂ) ^ (s / 2) * Gamma ((s + a) / 2) /
      Gamma (s / 2) * Gamma (B - (s + a) / 2) / (∏ i, Gamma (b i)) *
        feynMassIntegralC (s + a) μ b) (propagatorPoles a B)ᶜ :=
    fun z hz => analyticAt_productClosedFormC a hμ hb hz
  set U := {s : ℂ | 0 < (s + a).re ∧ (s + a).re < 2 * B.re}
  have hc : Continuous fun s : ℂ => (s + a).re := continuous_re.comp (continuous_id.add
    continuous_const)
  have hU : IsOpen U := by
    rw [show U = {s : ℂ | 0 < (s + a).re} ∩ {s : ℂ | (s + a).re < 2 * B.re} from rfl]
    exact (isOpen_lt continuous_const hc).inter (isOpen_lt hc continuous_const)
  set z₀ : ℂ := (B.re : ℂ) - a
  have hz₀re : (z₀ + a).re = B.re := by simp [z₀]
  have hz₀U : z₀ ∈ U := ⟨by rw [hz₀re]; exact hBre, by rw [hz₀re]; linarith⟩
  have hz₀P : z₀ ∉ propagatorPoles a B := by
    simp only [propagatorPoles, mem_ofPred_eq, not_or]
    have h2 : ((z₀ + a) / 2).re = B.re / 2 := by simp [z₀]
    refine ⟨Gamma_ne_zero_of_re_pos ?_, Gamma_ne_zero_of_re_pos ?_⟩
    · rw [h2]; linarith
    · rw [sub_re, h2]; linarith
  have hEq : (fun s => sphereArea s * radialDR A 1 s) =ᶠ[𝓝 z₀]
      (fun s => (Real.pi : ℂ) ^ (s / 2) * Gamma ((s + a) / 2) / Gamma (s / 2) *
        Gamma (B - (s + a) / 2) / (∏ i, Gamma (b i)) * feynMassIntegralC (s + a) μ b) := by
    filter_upwards [hU.mem_nhds hz₀U] with s ⟨h₁, h₂⟩
    rw [radialDR_eq_radialIntegral A one_pos (integrableOn_radialProductC a hμ hb h₁ h₂),
      radialIntegral_radialProductC a hμ hb h₁ h₂, sphereArea]
    ring
  exact hL.eqOn_of_preconnected_of_eventuallyEq hR hconn hz₀P hEq hs

/-! ### A stable radius from an entire ball piece and a continued full integral -/

/-- **[P0.H0] Stable radius from the full integral.** Suppose that off a discrete set of `s`
(independent of `v`) the transverse continuation is `A(s) g(s, v)` with `A` meromorphic, that every
ball integral `∫_{|v|<R} g(s, v)` is entire in `s`, and that off a discrete subset of a left
half-plane `g(s, ·)` is integrable on `ℝʳ` with integral `F(s)`, `F` meromorphic. Then every radius
`R ≥ 1` is stable and the regulated value is `A F`: the UV piece is the full integral minus the
ball piece. -/
theorem splitDR_of_ball_full {r : ℕ} {f : DRIntegrand r} {A : ℂ → ℂ} (hA : MeromorphicOn A univ)
    {g : ℂ → EuclideanSpace ℝ (Fin r) → ℂ} {F : ℂ → ℂ} (hF : MeromorphicOn F univ) (σ : ℝ)
    (hf : ∀ᶠ s in codiscrete ℂ, ∀ v, transverseDR s r f v = A s * g s v)
    (hball : ∀ R, 0 < R → Differentiable ℂ fun s => ∫ v in Metric.ball 0 R, g s v)
    (hballint : ∀ R, 0 < R → ∀ s, IntegrableOn (g s) (Metric.ball 0 R))
    (hfull : ∀ᶠ s in codiscreteWithin (leftHalf σ), Integrable (g s) ∧ ∫ v, g s v = F s) :
    StableRadius r f 1 ∧ splitDR r f =ᶠ[codiscrete ℂ] fun s => A s * F s := by
  have hf' : ∀ᶠ s in codiscrete ℂ, transverseDR s r f = fun v => A s * g s v := by
    filter_upwards [hf] with s hs
    funext v
    rw [hs v]
  refine splitDR_of_pieces one_pos fun R hR => ?_
  have hRpos : 0 < R := by linarith
  set I : ℂ → ℂ := fun s => ∫ v in Metric.ball (0 : EuclideanSpace ℝ (Fin r)) R, g s v
  have hIRmer : MeromorphicOn (fun s => A s * I s) univ := fun s hs =>
    (hA s hs).mul ((hball R hRpos).analyticAt s).meromorphicAt
  refine ⟨fun s => A s * I s, fun s => A s * F s - A s * I s,
    ⟨0, hIRmer, ?_⟩, ⟨σ, fun s hs => ((hA s hs).mul (hF s hs)).sub (hIRmer s hs), ?_⟩,
    Eventually.of_forall fun s => by simp⟩
  · filter_upwards [hf'.filter_mono (codiscreteWithin_mono (subset_univ _))] with s hs
    refine ⟨?_, ?_⟩
    · rw [hs]; exact (hballint R hRpos s).const_mul (A s)
    · rw [pieceIntegral, hs, integral_const_mul]
  · filter_upwards [hf'.filter_mono (codiscreteWithin_mono (subset_univ _)), hfull]
      with s hs hfs
    obtain ⟨hint, hval⟩ := hfs
    refine ⟨?_, ?_⟩
    · rw [hs]; exact (hint.const_mul (A s)).integrableOn
    · have hsplit := integral_add_compl (μ := volume) Metric.isOpen_ball.measurableSet
        (s := Metric.ball (0 : EuclideanSpace ℝ (Fin r)) R) hint
      rw [pieceIntegral, hs, integral_const_mul, ← hval, ← hsplit]
      simp only [I]
      ring

/-! ### The hard-loop integrand and its transverse continuation -/

/-- **[P0.H.d1] Numerator generator** `∏ₗ ⟨eₗ, v⟩`, a product of `K` linear forms. These span the
polynomials in `v`. -/
noncomputable def linProd {r K : ℕ} (e : Fin K → EuclideanSpace ℝ (Fin r))
    (v : EuclideanSpace ℝ (Fin r)) : ℂ :=
  ∏ l, ((inner ℝ (e l) v : ℝ) : ℂ)

/-- **[P0.H.d2] Masses at a parallel point:** `μᵢ(v) = ‖v + pᵢ‖² + μᵢ`. -/
noncomputable def massAt {r n : ℕ} (p : Fin (n + 1) → EuclideanSpace ℝ (Fin r))
    (μ : Fin (n + 1) → ℂ) (v : EuclideanSpace ℝ (Fin r)) : Fin (n + 1) → ℂ :=
  fun i => ((‖v + p i‖ ^ 2 : ℝ) : ℂ) + μ i

/-- **[P0.H.d3] The hard-loop integrand**
`f(v, ρ) = ∏ₗ ⟨eₗ, v⟩ · ρ^a ∏ᵢ (ρ² + ‖v + pᵢ‖² + μᵢ)^{−bᵢ}`. -/
noncomputable def hardLoopIntegrand {r n K : ℕ} (a : ℂ)
    (p : Fin (n + 1) → EuclideanSpace ℝ (Fin r)) (μ b : Fin (n + 1) → ℂ)
    (e : Fin K → EuclideanSpace ℝ (Fin r)) : DRIntegrand r :=
  fun v ρ => linProd e v * radialProductC a (massAt p μ v) b ρ

/-- **[P0.H.d4] Prefactor of the transverse continuation:**
`π^{(s−r)/2} Γ((s−r+a)/2)/Γ((s−r)/2) · Γ(Σb − (s−r+a)/2)/∏Γ(bᵢ)`. -/
noncomputable def hardLoopPrefactor {n : ℕ} (r : ℕ) (a : ℂ) (b : Fin (n + 1) → ℂ) (s : ℂ) : ℂ :=
  (Real.pi : ℂ) ^ ((s - r) / 2) * Gamma ((s - r + a) / 2) / Gamma ((s - r) / 2) *
    Gamma ((∑ i, b i) - (s - r + a) / 2) / (∏ i, Gamma (b i))

/-- **[P0.H3a]** The masses at a parallel point stay in `lowerSlit`. -/
theorem massAt_mem_lowerSlit {r n : ℕ} (p : Fin (n + 1) → EuclideanSpace ℝ (Fin r))
    {μ : Fin (n + 1) → ℂ} (hμ : ∀ i, μ i ∈ lowerSlit) (v : EuclideanSpace ℝ (Fin r)) (i : Fin (n + 1)) :
    massAt p μ v i ∈ lowerSlit :=
  ofReal_add_mem_lowerSlit (hμ i) (sq_nonneg _)

/-- **[P0.H3b]** The prefactor is meromorphic. -/
theorem meromorphicOn_hardLoopPrefactor {n : ℕ} (r : ℕ) (a : ℂ) (b : Fin (n + 1) → ℂ) :
    MeromorphicOn (hardLoopPrefactor r a b) univ := by
  intro s _
  have hpi : AnalyticAt ℂ (fun s : ℂ => (Real.pi : ℂ) ^ ((s - r) / 2)) s :=
    analyticAt_const.cpow (by fun_prop) (ofReal_mem_slitPlane.mpr Real.pi_pos)
  have hinv : AnalyticAt ℂ (fun s : ℂ => (Gamma ((s - r) / 2))⁻¹) s :=
    (differentiable_one_div_Gamma.comp (f := fun s : ℂ => (s - r) / 2) (by fun_prop)).analyticAt s
  have hG1 : MeromorphicAt (fun s : ℂ => Gamma ((s - r + a) / 2)) s :=
    (Meromorphic.Gamma _).comp_analyticAt (by fun_prop)
  have hG2 : MeromorphicAt (fun s : ℂ => Gamma ((∑ i, b i) - (s - r + a) / 2)) s :=
    (Meromorphic.Gamma _).comp_analyticAt (by fun_prop)
  have e : hardLoopPrefactor r a b = fun s : ℂ => (Real.pi : ℂ) ^ ((s - r) / 2) *
      Gamma ((s - r + a) / 2) * (Gamma ((s - r) / 2))⁻¹ *
      Gamma ((∑ i, b i) - (s - r + a) / 2) * (∏ i, Gamma (b i))⁻¹ := by
    funext s; simp only [hardLoopPrefactor, div_eq_mul_inv]
  rw [e]
  exact (((hpi.meromorphicAt.mul hG1).mul hinv.meromorphicAt).mul hG2).mul
    (MeromorphicAt.const _ s)

/-- **[P0.H3] Transverse continuation of the hard-loop integrand.** For `s − r` off the pole set
`propagatorPoles a (Σ bᵢ)` (independent of `v`), at every parallel point `v`:
`transverseDR = prefactor(s) · ∏ₗ ⟨eₗ, v⟩ · ∫_{Δ_n} ∏ xᵢ^{bᵢ−1} (Σ xᵢ μᵢ(v))^{(s−r+a)/2−Σb}`. -/
theorem transverseDR_hardLoop {r n K : ℕ} (a : ℂ) (p : Fin (n + 1) → EuclideanSpace ℝ (Fin r))
    {μ : Fin (n + 1) → ℂ} (hμ : ∀ i, μ i ∈ lowerSlit) {b : Fin (n + 1) → ℂ}
    (hb : ∀ i, 0 < (b i).re) (e : Fin K → EuclideanSpace ℝ (Fin r)) {s : ℂ}
    (hs : s - r ∉ propagatorPoles a (∑ i, b i)) (v : EuclideanSpace ℝ (Fin r)) :
    transverseDR s r (hardLoopIntegrand a p μ b e) v =
      hardLoopPrefactor r a b s *
        (linProd e v * feynMassIntegralC (s - r + a) (massAt p μ v) b) := by
  have hμv := massAt_mem_lowerSlit p hμ v
  rw [transverseDR, show hardLoopIntegrand a p μ b e v =
      fun ρ => linProd e v * radialProductC a (massAt p μ v) b ρ from rfl,
    radialDRAny_const_mul (nonempty_radialAdmissible_radialProductC a hμv b), mul_left_comm,
    sphereArea_mul_radialDRAny_radialProductC a hμv hb hs, hardLoopPrefactor]
  ring

/-! ### Bounds on the simplex and the ball piece -/

/-- **[P0.H4a] Uniform bound for a power** `Δ^w` with `‖Δ‖ ∈ [lo, hi]` and `‖w − w₀‖ < 1`. -/
noncomputable def cpowBound (lo hi : ℝ) (w₀ : ℂ) : ℝ :=
  (lo ^ (w₀.re - 1) + lo ^ (w₀.re + 1) + hi ^ (w₀.re - 1) + hi ^ (w₀.re + 1)) *
    Real.exp (Real.pi * (|w₀.im| + 1))

/-- **[P0.H4a]** The bound `cpowBound` holds. -/
theorem norm_cpow_le_cpowBound {Δ : ℂ} {lo hi : ℝ} (hlo : 0 < lo) (hΔ : ‖Δ‖ ∈ Icc lo hi)
    {w₀ w : ℂ} (hw : ‖w - w₀‖ < 1) : ‖Δ ^ w‖ ≤ cpowBound lo hi w₀ := by
  have hhi : 0 < hi := hlo.trans_le (hΔ.1.trans hΔ.2)
  have h := norm_cpow_neg_le Δ (-w)
  simp only [neg_neg, neg_re, neg_im, abs_neg] at h
  have hre : |w.re - w₀.re| ≤ ‖w - w₀‖ := by rw [← sub_re]; exact abs_re_le_norm _
  have him : |w.im| ≤ |w₀.im| + 1 := by
    have : |w.im - w₀.im| ≤ ‖w - w₀‖ := by rw [← sub_im]; exact abs_im_le_norm _
    have := abs_sub_abs_le_abs_sub w.im w₀.im
    linarith
  refine h.trans (mul_le_mul (rpow_le_of_mem_Icc hlo hΔ ⟨?_, ?_⟩) ?_ (Real.exp_pos _).le
    (by positivity))
  · linarith [(abs_le.mp hre).1]
  · linarith [(abs_le.mp hre).2]
  · exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left him Real.pi_pos.le)

/-- **[P0.H4b]** On the simplex, `‖Σ xᵢ μᵢ‖ ∈ [m/‖ω‖, Σ ‖μᵢ‖]` when `Re(ω μᵢ) ≥ m`, `Re ω = 1`. -/
theorem norm_feynMassC_mem_Icc {n : ℕ} {μ : Fin (n + 1) → ℂ} {ω : ℂ} (hωr : ω.re = 1) {m : ℝ}
    (hmμ : ∀ i, m ≤ (ω * μ i).re) {x : Fin (n + 1) → ℝ} (hx : (∀ i, 0 < x i) ∧ ∑ i, x i = 1) :
    ‖feynMassC μ x‖ ∈ Icc (m / ‖ω‖) (∑ i, ‖μ i‖) := by
  have hω : 0 < ‖ω‖ := norm_pos_iff.mpr fun h => by simp [h] at hωr
  have h1 := le_re_mul_feynMassC hmμ hx
  have h2 := re_mul_le_norm_mul ω (feynMassC μ x)
  refine ⟨by rw [div_le_iff₀ hω]; linarith, ?_⟩
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_mul, norm_real, Real.norm_of_nonneg (hx.1 i).le]
  have : x i ≤ 1 := hx.2 ▸ Finset.single_le_sum (fun j _ => (hx.1 j).le) (Finset.mem_univ i)
  nlinarith [norm_nonneg (μ i)]

/-- **[P0.H4c]** The rotation for `μ` also works for the masses `μᵢ(v)`. -/
theorem le_re_mul_massAt {r n : ℕ} {μ : Fin (n + 1) → ℂ} {ω : ℂ} (hωr : ω.re = 1) {m : ℝ}
    (hmμ : ∀ i, m ≤ (ω * μ i).re) (p : Fin (n + 1) → EuclideanSpace ℝ (Fin r))
    (v : EuclideanSpace ℝ (Fin r)) (i : Fin (n + 1)) : m ≤ (ω * massAt p μ v i).re := by
  simp only [massAt]
  rw [mul_add, add_re, mul_comm ω, re_ofReal_mul, hωr, mul_one]
  linarith [hmμ i, sq_nonneg ‖v + p i‖]

/-- **[P0.H4d]** On the ball `|v| < R`, `‖μᵢ(v)‖ ≤ (|R| + ‖pᵢ‖)² + ‖μᵢ‖`. -/
theorem norm_massAt_le {r n : ℕ} (p : Fin (n + 1) → EuclideanSpace ℝ (Fin r))
    (μ : Fin (n + 1) → ℂ) {R : ℝ} {v : EuclideanSpace ℝ (Fin r)} (hv : ‖v‖ ≤ |R|)
    (i : Fin (n + 1)) : ‖massAt p μ v i‖ ≤ (|R| + ‖p i‖) ^ 2 + ‖μ i‖ := by
  simp only [massAt]
  refine (norm_add_le _ _).trans ?_
  rw [norm_real, Real.norm_of_nonneg (sq_nonneg _)]
  have h1 : ‖v + p i‖ ≤ |R| + ‖p i‖ := (norm_add_le v (p i)).trans (by linarith)
  have := pow_le_pow_left₀ (norm_nonneg _) h1 2
  linarith

/-- **[P0.H4e] Uniform bound on the Feynman-parameter integral** for `z` within 2 of `z₀`. -/
theorem norm_feynMassIntegralC_le {n : ℕ} {μ : Fin (n + 1) → ℂ} {b : Fin (n + 1) → ℂ}
    (hb : ∀ i, 0 < (b i).re) {lo hi : ℝ} (hlo : 0 < lo)
    (hμ : ∀ᵐ x ∂simplexMeasure n, ‖feynMassC μ x‖ ∈ Icc lo hi) {z₀ z : ℂ} (hz : ‖z - z₀‖ < 2) :
    ‖feynMassIntegralC z μ b‖ ≤
      (∫ x, ‖feynWeight b x‖ ∂simplexMeasure n) * cpowBound lo hi (z₀ / 2 - ∑ i, b i) := by
  rw [feynMassIntegralC, ← integral_mul_const]
  refine norm_integral_le_of_norm_le ((integrable_feynWeight hb).norm.mul_const _) ?_
  filter_upwards [hμ] with x hx
  rw [norm_mul]
  refine mul_le_mul_of_nonneg_left (norm_cpow_le_cpowBound hlo hx ?_) (norm_nonneg _)
  rw [show z / 2 - ∑ i, b i - (z₀ / 2 - ∑ i, b i) = (z - z₀) / 2 by ring, norm_div]
  have h2 : ‖(2 : ℂ)‖ = 2 := by simp
  rw [h2]
  linarith

/-- **[P0.H4f]** The Feynman-parameter integral at the masses `μᵢ(v)` is measurable in `v`. -/
theorem measurable_feynMassIntegralC_massAt {r n : ℕ} (z : ℂ)
    (p : Fin (n + 1) → EuclideanSpace ℝ (Fin r)) (μ b : Fin (n + 1) → ℂ) :
    Measurable fun v : EuclideanSpace ℝ (Fin r) => feynMassIntegralC z (massAt p μ v) b := by
  have h : StronglyMeasurable fun q : EuclideanSpace ℝ (Fin r) × (Fin (n + 1) → ℝ) =>
      feynWeight b q.2 * (feynMassC (massAt p μ q.1) q.2) ^ (z / 2 - ∑ i, b i) := by
    refine Measurable.stronglyMeasurable ?_
    unfold feynWeight feynMassC massAt
    fun_prop
  exact (h.integral_prod_right' (ν := simplexMeasure n)).measurable

/-- **[P0.H4g]** `∏ₗ ⟨eₗ, v⟩` is continuous. -/
theorem continuous_linProd {r K : ℕ} (e : Fin K → EuclideanSpace ℝ (Fin r)) :
    Continuous (linProd e) := by
  unfold linProd
  fun_prop

/-- **[P0.H4] The ball piece of the hard loop is entire.** For a continuous numerator `q`, the
ball integral `∫_{|v|<R} q(v) ∫_{Δ_n} ∏ xᵢ^{bᵢ−1} (Σ xᵢ μᵢ(v))^{(s−r+a)/2−Σb}` converges for every
`s` and is entire in `s`: on the ball the Feynman mass stays in a fixed annulus. -/
theorem hardLoop_ball {r n : ℕ} {q : EuclideanSpace ℝ (Fin r) → ℂ} (hq : Continuous q) (a : ℂ)
    (p : Fin (n + 1) → EuclideanSpace ℝ (Fin r)) {μ : Fin (n + 1) → ℂ}
    (hμ : ∀ i, μ i ∈ lowerSlit) {b : Fin (n + 1) → ℂ} (hb : ∀ i, 0 < (b i).re) (R : ℝ) :
    (∀ s, IntegrableOn (fun v => q v * feynMassIntegralC (s - r + a) (massAt p μ v) b)
      (Metric.ball 0 R)) ∧
    Differentiable ℂ fun s => ∫ v in Metric.ball (0 : EuclideanSpace ℝ (Fin r)) R,
      q v * feynMassIntegralC (s - r + a) (massAt p μ v) b := by
  obtain ⟨ω, hωr, -, m, hm, hmμ⟩ := exists_rotation hμ
  have hω : 0 < ‖ω‖ := norm_pos_iff.mpr fun h => by simp [h] at hωr
  set lo := m / ‖ω‖
  have hlo : 0 < lo := div_pos hm hω
  set hi := ∑ i, ((|R| + ‖p i‖) ^ 2 + ‖μ i‖)
  set B := ∑ i, b i
  have hball : ∀ v ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin r)) R, ‖v‖ ≤ |R| := fun v hv => by
    rw [Metric.mem_ball, dist_zero_right] at hv
    linarith [le_abs_self R]
  have hΔ : ∀ v ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin r)) R,
      ∀ᵐ x ∂simplexMeasure n, ‖feynMassC (massAt p μ v) x‖ ∈ Icc lo hi := by
    intro v hv
    filter_upwards [ae_simplexMeasure n] with x hx
    have h := norm_feynMassC_mem_Icc hωr (le_re_mul_massAt hωr hmμ p v) hx
    exact ⟨h.1, h.2.trans (Finset.sum_le_sum fun i _ => norm_massAt_le p μ (hball v hv) i)⟩
  set W := ∫ x, ‖feynWeight b x‖ ∂simplexMeasure n
  obtain ⟨Cq, hCq⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin r)) |R|).exists_bound_of_continuousOn
    hq.continuousOn
  have hCq0 : ∀ v ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin r)) R, ‖q v‖ ≤ Cq := fun v hv =>
    hCq v (by rw [Metric.mem_closedBall, dist_zero_right]; exact hball v hv)
  have key : ∀ s₀ s : ℂ, ‖s - s₀‖ < 1 → ∀ v ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin r)) R,
      ‖q v * feynMassIntegralC (s - r + a) (massAt p μ v) b‖ ≤
        Cq * (W * cpowBound lo hi ((s₀ - r + a) / 2 - B)) := by
    intro s₀ s hs v hv
    rw [norm_mul]
    refine mul_le_mul (hCq0 v hv) (norm_feynMassIntegralC_le hb hlo (hΔ v hv) ?_)
      (norm_nonneg _) ((norm_nonneg _).trans (hCq0 v hv))
    rw [show s - r + a - (s₀ - r + a) = s - s₀ by ring]
    linarith
  have hmeas : ∀ s : ℂ, AEStronglyMeasurable
      (fun v => q v * feynMassIntegralC (s - r + a) (massAt p μ v) b)
      (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin r)) R)) := fun s =>
    (hq.measurable.mul (measurable_feynMassIntegralC_massAt _ p μ b)).aestronglyMeasurable
  have hconst : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin r) => (1 : ℝ))
      (Metric.ball (0 : EuclideanSpace ℝ (Fin r)) R) := integrableOn_const measure_ball_lt_top.ne
  refine ⟨fun s => ?_, fun s₀ => ?_⟩
  · refine Integrable.mono' (hconst.mul_const (Cq * (W * cpowBound lo hi ((s - r + a) / 2 - B))))
      (hmeas s) ?_
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with v hv
    simpa using key s s (by simp) v hv
  · refine differentiableAt_integral_of_holo one_pos
      (bound := fun _ => Cq * (W * cpowBound lo hi ((s₀ - r + a) / 2 - B)))
      (integrableOn_const measure_ball_lt_top.ne) (fun s _ => hmeas s) ?_ ?_
    · refine Eventually.of_forall fun v => ?_
      have hd := ((differentiable_feynMassIntegralC (massAt_mem_lowerSlit p hμ v) hb).comp
        (f := fun s : ℂ => s - r + a) (by fun_prop)).const_mul (q v)
      exact hd.differentiableOn
    · filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with v hv s hs
      rw [Metric.mem_ball, dist_eq_norm] at hs
      exact key s₀ s hs v hv

/-! ### Polar coordinates for homogeneous numerators -/

/-- **[P0.H5a]** An integral against `volumeIoiPow n` as an integral over `(0, ∞)` with weight
`y^n`. -/
theorem integral_volumeIoiPow (n : ℕ) (g : ℝ → ℂ) :
    ∫ t, g t.1 ∂(Measure.volumeIoiPow n) = ∫ y in Ioi (0 : ℝ), (y ^ n : ℝ) • g y := by
  simp only [Measure.volumeIoiPow, ENNReal.ofReal]
  rw [integral_withDensity_eq_integral_smul,
    integral_subtype_comap measurableSet_Ioi fun a ↦ Real.toNNReal (a ^ n) • g a,
    setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_]
  · rw [NNReal.smul_def, Real.coe_toNNReal _ (pow_nonneg (le_of_lt hx) _)]
  · exact (measurable_subtype_coe.pow_const _).real_toNNReal

/-- **[P0.H5] Polar coordinates for a homogeneous numerator.** If `H(t ω) = t^k H(ω)` for
`t > 0`, then `∫_{ℝʳ} H(u) h(‖u‖) du = (∫_{S^{r−1}} H dσ) · ∫₀^∞ y^{r+k−1} h(y) dy`, with `σ` the
surface measure of Mathlib's polar decomposition (`Measure.toSphere`). No integrability is needed:
both sides are images of one integral under a measure-preserving map. -/
theorem integral_homogeneous_mul_radial {r : ℕ} (hr : 1 ≤ r) {k : ℕ}
    {H : EuclideanSpace ℝ (Fin r) → ℂ} (hH : ∀ t : ℝ, 0 < t → ∀ ω, H (t • ω) = (t : ℂ) ^ k * H ω)
    (h : ℝ → ℂ) :
    ∫ u, H u * h ‖u‖ =
      (∫ ω, H ω ∂(volume : Measure (EuclideanSpace ℝ (Fin r))).toSphere) *
        radialIntegral ((r + k : ℕ) : ℂ) h := by
  have : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin r)) = r := finrank_euclideanSpace_fin
  set G : Metric.sphere (0 : EuclideanSpace ℝ (Fin r)) 1 × Ioi (0 : ℝ) → ℂ := fun q =>
    H (((homeomorphUnitSphereProd (EuclideanSpace ℝ (Fin r))).symm q : EuclideanSpace ℝ (Fin r))) * h (q.2 : ℝ)
  calc ∫ u, H u * h ‖u‖
      = ∫ x : ({(0 : EuclideanSpace ℝ (Fin r))}ᶜ : Set (EuclideanSpace ℝ (Fin r))), H x.1 * h ‖x.1‖
          ∂((volume : Measure (EuclideanSpace ℝ (Fin r))).comap Subtype.val) := by
        rw [integral_subtype_comap (measurableSet_singleton _).compl fun x => H x * h ‖x‖,
          restrict_compl_singleton]
    _ = ∫ q, G q ∂((volume : Measure (EuclideanSpace ℝ (Fin r))).toSphere.prod
          (Measure.volumeIoiPow (Module.finrank ℝ (EuclideanSpace ℝ (Fin r)) - 1))) := by
        rw [← (Measure.measurePreserving_homeomorphUnitSphereProd (volume : Measure (EuclideanSpace ℝ (Fin r)))).integral_comp
          (Homeomorph.measurableEmbedding _) G]
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        simp only [G, Homeomorph.symm_apply_apply, homeomorphUnitSphereProd_apply_snd_coe]
    _ = ∫ q, H (q.1 : EuclideanSpace ℝ (Fin r)) * ((q.2 : ℝ) ^ k • h (q.2 : ℝ)) ∂((volume : Measure (EuclideanSpace ℝ (Fin r))).toSphere.prod
          (Measure.volumeIoiPow (Module.finrank ℝ (EuclideanSpace ℝ (Fin r)) - 1))) := by
        refine integral_congr_ae (Eventually.of_forall fun q => ?_)
        simp only [G, homeomorphUnitSphereProd_symm_apply_coe]
        rw [hH _ q.2.2, real_smul]
        push_cast
        ring
    _ = (∫ ω, H ω ∂(volume : Measure (EuclideanSpace ℝ (Fin r))).toSphere) *
          ∫ t, (t.1 ^ k • h t.1) ∂(Measure.volumeIoiPow (Module.finrank ℝ (EuclideanSpace ℝ (Fin r)) - 1)) :=
        integral_prod_mul (fun ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin r)) 1 => H ω)
          (fun t : Ioi (0 : ℝ) => (t.1 ^ k • h t.1))
    _ = _ := by
        rw [integral_volumeIoiPow _ (fun y => y ^ k • h y), hdim, radialIntegral]
        congr 1
        refine setIntegral_congr_fun measurableSet_Ioi fun y (hy : 0 < y) => ?_
        simp only [real_smul]
        rw [show ((r + k : ℕ) : ℂ) - 1 = ((r - 1 + k : ℕ) : ℂ) by
          push_cast [Nat.cast_sub hr]; ring, cpow_natCast]
        push_cast
        ring

/-! ### The full integral of a translated numerator term -/

/-- **[P0.H.d5] Sphere moments** `∫_{S^{r−1}} ∏_{l ∈ S} ⟨eₗ, ω⟩ dσ(ω)` (Mathlib's surface measure
`Measure.toSphere`). For `S = ∅` this is the area `Ω_r`. -/
noncomputable def sphereMoment {r K : ℕ} (e : Fin K → EuclideanSpace ℝ (Fin r))
    (S : Finset (Fin K)) : ℂ :=
  ∫ ω, ∏ l ∈ S, ((inner ℝ (e l) (ω : EuclideanSpace ℝ (Fin r)) : ℝ) : ℂ)
    ∂(volume : Measure (EuclideanSpace ℝ (Fin r))).toSphere

/-- **[P0.H6a]** Expansion of a translated product of linear forms:
`∏ₗ ⟨eₗ, u − P⟩ = Σ_{S} ∏_{l ∉ S} (−⟨eₗ, P⟩) · ∏_{l ∈ S} ⟨eₗ, u⟩`. -/
theorem linProd_sub {r K : ℕ} (e : Fin K → EuclideanSpace ℝ (Fin r))
    (u P : EuclideanSpace ℝ (Fin r)) :
    linProd e (u - P) = ∑ S ∈ (Finset.univ : Finset (Fin K)).powerset,
      (∏ l ∈ Finset.univ \ S, -((inner ℝ (e l) P : ℝ) : ℂ)) *
        ∏ l ∈ S, ((inner ℝ (e l) u : ℝ) : ℂ) := by
  unfold linProd
  simp only [sub_eq_add_neg, inner_add_right, inner_neg_right, ofReal_add, ofReal_neg]
  rw [Finset.prod_add]
  exact Finset.sum_congr rfl fun S _ => mul_comm _ _

/-- **[P0.H6b]** A product of `|S|` linear forms is homogeneous of degree `|S|`. -/
theorem prod_inner_smul {r K : ℕ} (e : Fin K → EuclideanSpace ℝ (Fin r)) (S : Finset (Fin K))
    (t : ℝ) (ω : EuclideanSpace ℝ (Fin r)) :
    ∏ l ∈ S, ((inner ℝ (e l) (t • ω) : ℝ) : ℂ) =
      (t : ℂ) ^ S.card * ∏ l ∈ S, ((inner ℝ (e l) ω : ℝ) : ℂ) := by
  simp only [inner_smul_right, ofReal_mul, Finset.prod_mul_distrib, Finset.prod_const]

/-- **[P0.H6c]** `|∏_{l ∈ S} ⟨eₗ, u⟩| ≤ ∏ ‖eₗ‖ · ‖u‖^{|S|}`. -/
theorem norm_prod_inner_le {r K : ℕ} (e : Fin K → EuclideanSpace ℝ (Fin r)) (S : Finset (Fin K))
    (u : EuclideanSpace ℝ (Fin r)) :
    ‖∏ l ∈ S, ((inner ℝ (e l) u : ℝ) : ℂ)‖ ≤ (∏ l ∈ S, ‖e l‖) * ‖u‖ ^ S.card := by
  rw [norm_prod, ← Finset.prod_const, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun l _ => norm_nonneg _) fun l _ => ?_
  rw [norm_real, Real.norm_eq_abs]
  exact abs_real_inner_le_norm _ _

/-- **[P0.H6d]** `‖u‖^j (‖u‖² + 1)^{−σ}` is integrable on `ℝʳ` for `r + j < 2σ`. -/
theorem integrable_norm_pow_mul_rpow {r : ℕ} (hr : 1 ≤ r) (j : ℕ) {σ : ℝ}
    (hσ : (r + j : ℝ) < 2 * σ) :
    Integrable (fun u : EuclideanSpace ℝ (Fin r) => ‖u‖ ^ j * (‖u‖ ^ 2 + 1) ^ (-σ)) := by
  have : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  have h := integrable_fun_norm_addHaar (volume : Measure (EuclideanSpace ℝ (Fin r)))
    (f := fun y : ℝ => y ^ j * (y ^ 2 + 1) ^ (-σ))
  rw [finrank_euclideanSpace_fin] at h
  refine h.mpr ?_
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hm := integrableOn_radial_majorant (a := r + j) (c := σ)
    (by linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]) hσ
  refine hm.congr_fun (fun y (hy : 0 < y) => ?_) measurableSet_Ioi
  simp only [smul_eq_mul]
  rw [show (r + j : ℝ) - 1 = ((r - 1 + j : ℕ) : ℝ) by push_cast [Nat.cast_sub hr]; ring,
    Real.rpow_natCast, pow_add]
  ring

/-- **[P0.H6] Full integral of a translated numerator term.** For `M` in the slit plane and
`r + K < 2 Re c`, `∏ₗ ⟨eₗ, v⟩ (‖v + P‖² + M)^{−c}` is integrable on `ℝʳ` and
`∫ ∏ₗ ⟨eₗ, v⟩ (‖v + P‖² + M)^{−c} dv
  = Σ_{S ⊆ {1..K}} ∏_{l ∉ S} (−⟨eₗ, P⟩) · σ_S · M^{(r+|S|)/2−c} Γ((r+|S|)/2) Γ(c − (r+|S|)/2)/(2Γ(c))`
with `σ_S` the sphere moments: shift `v = u − P`, expand, and use polar coordinates. -/
theorem integral_linProd_translated {r K : ℕ} (hr : 1 ≤ r) (e : Fin K → EuclideanSpace ℝ (Fin r))
    (P : EuclideanSpace ℝ (Fin r)) {M : ℂ} (hM : M ∈ slitPlane) {c : ℂ}
    (hc : (r + K : ℝ) < 2 * c.re) :
    Integrable (fun v => linProd e v * (((‖v + P‖ ^ 2 : ℝ) : ℂ) + M) ^ (-c)) ∧
      ∫ v, linProd e v * (((‖v + P‖ ^ 2 : ℝ) : ℂ) + M) ^ (-c) =
        ∑ S ∈ (Finset.univ : Finset (Fin K)).powerset,
          (∏ l ∈ Finset.univ \ S, -((inner ℝ (e l) P : ℝ) : ℂ)) * sphereMoment e S *
            propagatorClosedFormC ((r + S.card : ℕ) : ℂ) c M := by
  obtain ⟨k, hk, hkM⟩ := exists_pos_mul_le_norm_ofReal_add hM
  set g : ℝ → ℂ := fun t => (((t ^ 2 : ℝ) : ℂ) + M) ^ (-c) with hg_def
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hcre : 0 ≤ c.re := by linarith [(Nat.cast_nonneg K : (0 : ℝ) ≤ K)]
  set E0 := Real.exp (Real.pi * |c.im|)
  have hg : ∀ t : ℝ, ‖g t‖ ≤ k ^ (-c.re) * E0 * (t ^ 2 + 1) ^ (-c.re) := by
    intro t
    have h1 := norm_cpow_neg_le (((t ^ 2 : ℝ) : ℂ) + M) c
    have h2 := hkM (t ^ 2) (sq_nonneg t)
    have h3 : ‖((t ^ 2 : ℝ) : ℂ) + M‖ ^ (-c.re) ≤ (k * (t ^ 2 + 1)) ^ (-c.re) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) h2 (by linarith)
    rw [Real.mul_rpow hk.le (by positivity)] at h3
    calc ‖g t‖ ≤ _ := h1
      _ ≤ k ^ (-c.re) * (t ^ 2 + 1) ^ (-c.re) * E0 :=
        mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le
      _ = _ := by ring
  have hgc : Continuous fun u : EuclideanSpace ℝ (Fin r) => g ‖u‖ :=
    ((continuous_ofReal.comp (by fun_prop)).add continuous_const).cpow continuous_const
      fun u => ofReal_add_mem_slitPlane hM (sq_nonneg _)
  set coef : Finset (Fin K) → ℂ := fun S => ∏ l ∈ Finset.univ \ S, -((inner ℝ (e l) P : ℝ) : ℂ)
  set HS : Finset (Fin K) → EuclideanSpace ℝ (Fin r) → ℂ :=
    fun S u => ∏ l ∈ S, ((inner ℝ (e l) u : ℝ) : ℂ)
  have hHc : ∀ S, Continuous (HS S) := fun S => by simp only [HS]; fun_prop
  have hterm : ∀ S ∈ (Finset.univ : Finset (Fin K)).powerset,
      Integrable (fun u => coef S * (HS S u * g ‖u‖)) := by
    intro S _
    refine Integrable.const_mul ?_ _
    have hS : (S.card : ℝ) ≤ K := by exact_mod_cast S.card_le_univ.trans (by simp)
    have hmaj := (integrable_norm_pow_mul_rpow hr S.card (σ := c.re) (by linarith)).const_mul
      ((∏ l ∈ S, ‖e l‖) * (k ^ (-c.re) * E0))
    refine hmaj.mono' ((hHc S).mul hgc).aestronglyMeasurable (Eventually.of_forall fun u => ?_)
    rw [norm_mul]
    have hp : 0 ≤ ∏ l ∈ S, ‖e l‖ := Finset.prod_nonneg fun l _ => norm_nonneg _
    calc ‖HS S u‖ * ‖g ‖u‖‖
        ≤ ((∏ l ∈ S, ‖e l‖) * ‖u‖ ^ S.card) * (k ^ (-c.re) * E0 * (‖u‖ ^ 2 + 1) ^ (-c.re)) :=
          mul_le_mul (norm_prod_inner_le e S u) (hg ‖u‖) (norm_nonneg _) (by positivity)
      _ = _ := by ring
  set F : EuclideanSpace ℝ (Fin r) → ℂ := fun u => linProd e (u - P) * g ‖u‖
  have hF : F = fun u => ∑ S ∈ (Finset.univ : Finset (Fin K)).powerset,
      coef S * (HS S u * g ‖u‖) := by
    funext u
    simp only [F, linProd_sub, Finset.sum_mul, coef, HS]
    exact Finset.sum_congr rfl fun S _ => by ring
  have hFint : Integrable F := by rw [hF]; exact integrable_finsetSum _ hterm
  have e1 : (fun v => linProd e v * (((‖v + P‖ ^ 2 : ℝ) : ℂ) + M) ^ (-c)) =
      fun v => F (v + P) := by
    funext v; simp only [F, add_sub_cancel_right, g]
  rw [e1]
  refine ⟨hFint.comp_add_right P, ?_⟩
  rw [integral_add_right_eq_self F P, hF, integral_finsetSum _ hterm]
  refine Finset.sum_congr rfl fun S hS => ?_
  have hSK : (S.card : ℝ) ≤ K := by exact_mod_cast S.card_le_univ.trans (by simp)
  rw [integral_const_mul, integral_homogeneous_mul_radial hr (H := HS S) (fun t _ ω => prod_inner_smul e S t ω) g,
    mul_assoc]
  congr 2
  rw [radialIntegral]
  simp only [g, ofReal_pow]
  refine radialIntegralC_eq hM ?_ ?_
  · rw [natCast_re]; push_cast; linarith [(Nat.cast_nonneg S.card : (0 : ℝ) ≤ S.card)]
  · rw [natCast_re]; push_cast; linarith

/-! ### Feynman parameters for translated propagators -/

/-- **[P0.H.d6] Feynman shift** `P(x) = Σ xᵢ pᵢ`. -/
noncomputable def feynP {r n : ℕ} (p : Fin (n + 1) → EuclideanSpace ℝ (Fin r))
    (x : Fin (n + 1) → ℝ) : EuclideanSpace ℝ (Fin r) :=
  ∑ i, x i • p i

/-- **[P0.H.d7] Feynman mass of the translated product**
`M(x) = Σ xᵢ μᵢ + Σ xᵢ ‖pᵢ‖² − ‖P(x)‖²`. -/
noncomputable def feynM {r n : ℕ} (p : Fin (n + 1) → EuclideanSpace ℝ (Fin r))
    (μ : Fin (n + 1) → ℂ) (x : Fin (n + 1) → ℝ) : ℂ :=
  feynMassC μ x + ((∑ i, x i * ‖p i‖ ^ 2 - ‖feynP p x‖ ^ 2 : ℝ) : ℂ)

/-- **[P0.H7a]** `Σ xᵢ ‖v + pᵢ‖² = ‖v + P(x)‖² + (Σ xᵢ ‖pᵢ‖² − ‖P(x)‖²)` when `Σ xᵢ = 1`. -/
theorem sum_mul_norm_add_sq {r n : ℕ} (p : Fin (n + 1) → EuclideanSpace ℝ (Fin r))
    (v : EuclideanSpace ℝ (Fin r)) {x : Fin (n + 1) → ℝ} (hx : ∑ i, x i = 1) :
    ∑ i, x i * ‖v + p i‖ ^ 2 =
      ‖v + feynP p x‖ ^ 2 + (∑ i, x i * ‖p i‖ ^ 2 - ‖feynP p x‖ ^ 2) := by
  have h3 : inner ℝ v (feynP p x) = ∑ i, x i * inner ℝ v (p i) := by
    simp only [feynP, inner_sum, inner_smul_right]
  calc ∑ i, x i * ‖v + p i‖ ^ 2
      = ∑ i, (x i * ‖v‖ ^ 2 + 2 * (x i * inner ℝ v (p i)) + x i * ‖p i‖ ^ 2) :=
        Finset.sum_congr rfl fun i _ => by rw [norm_add_sq_real]; ring
    _ = (∑ i, x i) * ‖v‖ ^ 2 + 2 * ∑ i, x i * inner ℝ v (p i) + ∑ i, x i * ‖p i‖ ^ 2 := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
    _ = _ := by rw [hx, ← h3, norm_add_sq_real]; ring

/-- **[P0.H7b] The Feynman mass at `v`** is `‖v + P(x)‖² + M(x)` on the simplex. -/
theorem feynMassC_massAt {r n : ℕ} (p : Fin (n + 1) → EuclideanSpace ℝ (Fin r))
    (μ : Fin (n + 1) → ℂ) (v : EuclideanSpace ℝ (Fin r)) {x : Fin (n + 1) → ℝ}
    (hx : ∑ i, x i = 1) :
    feynMassC (massAt p μ v) x = ((‖v + feynP p x‖ ^ 2 : ℝ) : ℂ) + feynM p μ x := by
  have e1 : feynMassC (massAt p μ v) x =
      ((∑ i, x i * ‖v + p i‖ ^ 2 : ℝ) : ℂ) + feynMassC μ x := by
    simp only [feynMassC, massAt, mul_add, Finset.sum_add_distrib]
    push_cast; ring
  rw [e1, sum_mul_norm_add_sq p v hx, feynM]
  push_cast; ring

/-- **[P0.H7c]** `M(x)` is the Feynman mass at `v = −P(x)`. -/
theorem feynM_eq {r n : ℕ} (p : Fin (n + 1) → EuclideanSpace ℝ (Fin r)) (μ : Fin (n + 1) → ℂ)
    {x : Fin (n + 1) → ℝ} (hx : ∑ i, x i = 1) :
    feynM p μ x = feynMassC (massAt p μ (-feynP p x)) x := by
  rw [feynMassC_massAt p μ _ hx]; simp

/-- **[P0.H7d]** `‖P(x)‖ ≤ Σ ‖pᵢ‖` on the simplex. -/
theorem norm_feynP_le {r n : ℕ} (p : Fin (n + 1) → EuclideanSpace ℝ (Fin r))
    {x : Fin (n + 1) → ℝ} (hx : (∀ i, 0 < x i) ∧ ∑ i, x i = 1) :
    ‖feynP p x‖ ≤ ∑ i, ‖p i‖ := by
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_smul, Real.norm_of_nonneg (hx.1 i).le]
  have : x i ≤ 1 := hx.2 ▸ Finset.single_le_sum (fun j _ => (hx.1 j).le) (Finset.mem_univ i)
  nlinarith [norm_nonneg (p i)]

/-- **[P0.H7e] The Feynman mass `M(x)` on the simplex:** it lies in `lowerSlit`, satisfies the
rotation bound `Re(ω M(x)) ≥ m`, and `‖M(x)‖ ∈ [m/‖ω‖, Σ ((Σ‖pⱼ‖ + ‖pᵢ‖)² + ‖μᵢ‖)]`. -/
theorem feynM_bounds {r n : ℕ} (p : Fin (n + 1) → EuclideanSpace ℝ (Fin r))
    {μ : Fin (n + 1) → ℂ} (hμ : ∀ i, μ i ∈ lowerSlit) {ω : ℂ} (hωr : ω.re = 1) {m : ℝ}
    (hmμ : ∀ i, m ≤ (ω * μ i).re) {x : Fin (n + 1) → ℝ} (hx : (∀ i, 0 < x i) ∧ ∑ i, x i = 1) :
    feynM p μ x ∈ lowerSlit ∧ m ≤ (ω * feynM p μ x).re ∧
      ‖feynM p μ x‖ ∈ Icc (m / ‖ω‖) (∑ i, (((∑ j, ‖p j‖) + ‖p i‖) ^ 2 + ‖μ i‖)) := by
  rw [feynM_eq p μ hx.2]
  have hP : ‖-feynP p x‖ ≤ |∑ j, ‖p j‖| := by
    rw [norm_neg]; exact (norm_feynP_le p hx).trans (le_abs_self _)
  have h := norm_feynMassC_mem_Icc hωr (le_re_mul_massAt hωr hmμ p (-feynP p x)) hx
  refine ⟨sum_mem_lowerSlit (massAt_mem_lowerSlit p hμ _) hx.1,
    le_re_mul_feynMassC (le_re_mul_massAt hωr hmμ p _) hx, h.1, h.2.trans ?_⟩
  refine Finset.sum_le_sum fun i _ => (norm_massAt_le p μ hP i).trans ?_
  rw [abs_of_nonneg (Finset.sum_nonneg fun j _ => norm_nonneg _)]

/-! ### Simplex integrals with a bounded weight -/

/-- **[P0.H8a]** A bounded weight times a power of a mass in an annulus is integrable against the
Feynman weight. -/
theorem integrable_simplexPow {n : ℕ} {b : Fin (n + 1) → ℂ} (hb : ∀ i, 0 < (b i).re)
    {φ M : (Fin (n + 1) → ℝ) → ℂ} (hφm : Measurable φ) (hMm : Measurable M) {Cφ lo hi : ℝ}
    (hlo : 0 < lo) (hφ : ∀ᵐ x ∂simplexMeasure n, ‖φ x‖ ≤ Cφ)
    (hM : ∀ᵐ x ∂simplexMeasure n, M x ≠ 0 ∧ ‖M x‖ ∈ Icc lo hi) (w : ℂ) :
    Integrable (fun x => feynWeight b x * (φ x * M x ^ w)) (simplexMeasure n) := by
  refine ((integrable_feynWeight hb).norm.mul_const (Cφ * cpowBound lo hi w)).mono'
    ?_ ?_
  · refine Measurable.aestronglyMeasurable ?_
    unfold feynWeight
    fun_prop
  · filter_upwards [hM, hφ] with x hx hφx
    rw [norm_mul, norm_mul]
    refine mul_le_mul_of_nonneg_left (mul_le_mul hφx (norm_cpow_le_cpowBound hlo hx.2
      (by simp)) (norm_nonneg _) ((norm_nonneg _).trans hφx)) (norm_nonneg _)

/-- **[P0.H8] Entire simplex integrals.** `w ↦ ∫_{Δ_n} ∏ xᵢ^{bᵢ−1} φ(x) M(x)^w` is entire when `φ`
is bounded and `M(x)` stays nonzero in a fixed annulus. -/
theorem differentiable_simplexPow {n : ℕ} {b : Fin (n + 1) → ℂ} (hb : ∀ i, 0 < (b i).re)
    {φ M : (Fin (n + 1) → ℝ) → ℂ} (hφm : Measurable φ) (hMm : Measurable M) {Cφ lo hi : ℝ}
    (hlo : 0 < lo) (hφ : ∀ᵐ x ∂simplexMeasure n, ‖φ x‖ ≤ Cφ)
    (hM : ∀ᵐ x ∂simplexMeasure n, M x ≠ 0 ∧ ‖M x‖ ∈ Icc lo hi) :
    Differentiable ℂ fun w : ℂ => ∫ x, feynWeight b x * (φ x * M x ^ w) ∂simplexMeasure n := by
  intro w₀
  refine differentiableAt_integral_of_holo one_pos
    (bound := fun x => ‖feynWeight b x‖ * (Cφ * cpowBound lo hi w₀))
    ((integrable_feynWeight hb).norm.mul_const _)
    (fun w _ => (integrable_simplexPow hb hφm hMm hlo hφ hM w).aestronglyMeasurable) ?_ ?_
  · filter_upwards [hM] with x hx
    intro w _
    exact (((differentiableAt_id.const_cpow (Or.inl hx.1)).const_mul (φ x)).const_mul
      (feynWeight b x)).differentiableWithinAt
  · filter_upwards [hM, hφ] with x hx hφx w hw
    rw [Metric.mem_ball, dist_eq_norm] at hw
    rw [norm_mul, norm_mul]
    exact mul_le_mul_of_nonneg_left (mul_le_mul hφx (norm_cpow_le_cpowBound hlo hx.2 hw)
      (norm_nonneg _) ((norm_nonneg _).trans hφx)) (norm_nonneg _)

/-! ### The value of the hard loop -/

/-- **[P0.H.d8] Transverse exponent** `c(s) = Σb − (s − r + a)/2`. -/
noncomputable def hardLoopC {n : ℕ} (r : ℕ) (a : ℂ) (b : Fin (n + 1) → ℂ) (s : ℂ) : ℂ :=
  (∑ i, b i) - (s - r + a) / 2

/-- **[P0.H.d9] Shift coefficient** `∏_{l ∉ S} (−⟨eₗ, P(x)⟩)`. -/
noncomputable def feynCoef {r n K : ℕ} (e : Fin K → EuclideanSpace ℝ (Fin r))
    (p : Fin (n + 1) → EuclideanSpace ℝ (Fin r)) (S : Finset (Fin K)) (x : Fin (n + 1) → ℝ) : ℂ :=
  ∏ l ∈ Finset.univ \ S, -((inner ℝ (e l) (feynP p x) : ℝ) : ℂ)

/-- **[P0.H.d10] Simplex integral of the term `S`:**
`J_S(s) = ∫_{Δ_n} ∏ xᵢ^{bᵢ−1} ∏_{l ∉ S} (−⟨eₗ, P(x)⟩) M(x)^{(r+|S|)/2 − c(s)}`. -/
noncomputable def hardLoopJ {r n K : ℕ} (a : ℂ) (p : Fin (n + 1) → EuclideanSpace ℝ (Fin r))
    (μ b : Fin (n + 1) → ℂ) (e : Fin K → EuclideanSpace ℝ (Fin r)) (S : Finset (Fin K)) :
    ℂ → ℂ := fun s =>
  ∫ x, feynWeight b x * (feynCoef e p S x *
    feynM p μ x ^ (((r + S.card : ℕ) : ℂ) / 2 - hardLoopC r a b s)) ∂simplexMeasure n

/-- **[P0.H.d11] The continued parallel integral of the hard loop:**
`Σ_S σ_S · Γ((r+|S|)/2) Γ(c(s) − (r+|S|)/2)/(2Γ(c(s))) · J_S(s)`. -/
noncomputable def hardLoopFull {r n K : ℕ} (a : ℂ) (p : Fin (n + 1) → EuclideanSpace ℝ (Fin r))
    (μ b : Fin (n + 1) → ℂ) (e : Fin K → EuclideanSpace ℝ (Fin r)) : ℂ → ℂ := fun s =>
  ∑ S ∈ (Finset.univ : Finset (Fin K)).powerset, sphereMoment e S *
    (Gamma (((r + S.card : ℕ) : ℂ) / 2) *
      Gamma (hardLoopC r a b s - ((r + S.card : ℕ) : ℂ) / 2) / (2 * Gamma (hardLoopC r a b s))) *
    hardLoopJ a p μ b e S s

/-- **[P0.H9a]** Hypotheses of [P0.H8] for the hard-loop simplex integrals: the shift coefficient
is measurable and bounded, and `M(x)` is measurable, nonzero and in a fixed annulus. -/
theorem hardLoop_simplex_hyps {r n K : ℕ} (p : Fin (n + 1) → EuclideanSpace ℝ (Fin r))
    {μ : Fin (n + 1) → ℂ} (hμ : ∀ i, μ i ∈ lowerSlit) (e : Fin K → EuclideanSpace ℝ (Fin r))
    (S : Finset (Fin K)) :
    Measurable (feynCoef e p S) ∧ Measurable (feynM p μ) ∧ ∃ Cφ lo hi : ℝ, 0 < lo ∧
      (∀ᵐ x ∂simplexMeasure n, ‖feynCoef e p S x‖ ≤ Cφ) ∧
      (∀ᵐ x ∂simplexMeasure n, feynM p μ x ≠ 0 ∧ ‖feynM p μ x‖ ∈ Icc lo hi) := by
  obtain ⟨ω, hωr, -, m, hm, hmμ⟩ := exists_rotation hμ
  have hω : 0 < ‖ω‖ := norm_pos_iff.mpr fun h => by simp [h] at hωr
  refine ⟨?_, ?_, ∏ l ∈ Finset.univ \ S, (‖e l‖ * ∑ j, ‖p j‖), m / ‖ω‖,
    ∑ i, (((∑ j, ‖p j‖) + ‖p i‖) ^ 2 + ‖μ i‖), div_pos hm hω, ?_, ?_⟩
  · refine Continuous.measurable ?_
    unfold feynCoef feynP
    fun_prop
  · refine Continuous.measurable ?_
    unfold feynM feynMassC feynP
    fun_prop
  · filter_upwards [ae_simplexMeasure n] with x hx
    rw [feynCoef, norm_prod]
    refine Finset.prod_le_prod₀ (fun l _ => norm_nonneg _) fun l _ => ?_
    rw [norm_neg, norm_real, Real.norm_eq_abs]
    exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (norm_feynP_le p hx) (norm_nonneg _))
  · filter_upwards [ae_simplexMeasure n] with x hx
    obtain ⟨h1, -, h3⟩ := feynM_bounds p hμ hωr hmμ hx
    exact ⟨ne_zero_of_mem_lowerSlit h1, h3⟩

/-- **[P0.H9b]** `J_S` is entire in `s`. -/
theorem differentiable_hardLoopJ {r n K : ℕ} (a : ℂ) (p : Fin (n + 1) → EuclideanSpace ℝ (Fin r))
    {μ : Fin (n + 1) → ℂ} (hμ : ∀ i, μ i ∈ lowerSlit) {b : Fin (n + 1) → ℂ}
    (hb : ∀ i, 0 < (b i).re) (e : Fin K → EuclideanSpace ℝ (Fin r)) (S : Finset (Fin K)) :
    Differentiable ℂ (hardLoopJ a p μ b e S) := by
  obtain ⟨hφm, hMm, Cφ, lo, hi, hlo, hφ, hM⟩ := hardLoop_simplex_hyps p hμ e S
  have h := differentiable_simplexPow hb hφm hMm hlo hφ hM
  exact h.comp (f := fun s => ((r + S.card : ℕ) : ℂ) / 2 - hardLoopC r a b s)
    (by unfold hardLoopC; fun_prop)

/-- **[P0.H9c]** The continued parallel integral is meromorphic. -/
theorem meromorphicOn_hardLoopFull {r n K : ℕ} (a : ℂ)
    (p : Fin (n + 1) → EuclideanSpace ℝ (Fin r)) {μ : Fin (n + 1) → ℂ}
    (hμ : ∀ i, μ i ∈ lowerSlit) {b : Fin (n + 1) → ℂ} (hb : ∀ i, 0 < (b i).re)
    (e : Fin K → EuclideanSpace ℝ (Fin r)) : MeromorphicOn (hardLoopFull a p μ b e) univ := by
  intro s _
  unfold hardLoopFull
  refine MeromorphicAt.fun_sum fun S _ => ?_
  have hJ : AnalyticAt ℂ (hardLoopJ a p μ b e S) s :=
    (differentiable_hardLoopJ a p hμ hb e S).analyticAt s
  have hc : AnalyticAt ℂ (fun s => hardLoopC r a b s) s := by unfold hardLoopC; fun_prop
  have hG1 : MeromorphicAt (fun s => Gamma (hardLoopC r a b s - ((r + S.card : ℕ) : ℂ) / 2)) s :=
    (Meromorphic.Gamma _).comp_analyticAt (hc.sub analyticAt_const)
  have hinv : AnalyticAt ℂ (fun s => (Gamma (hardLoopC r a b s))⁻¹) s :=
    (differentiable_one_div_Gamma.analyticAt _).comp hc
  have e : (fun s => sphereMoment e S *
      (Gamma (((r + S.card : ℕ) : ℂ) / 2) *
        Gamma (hardLoopC r a b s - ((r + S.card : ℕ) : ℂ) / 2) / (2 * Gamma (hardLoopC r a b s))) *
      hardLoopJ a p μ b e S s) = fun s => sphereMoment e S * Gamma (((r + S.card : ℕ) : ℂ) / 2) *
        2⁻¹ * (Gamma (hardLoopC r a b s - ((r + S.card : ℕ) : ℂ) / 2) *
          (Gamma (hardLoopC r a b s))⁻¹ * hardLoopJ a p μ b e S s) := by
    funext s; simp only [div_eq_mul_inv, mul_inv]; ring
  rw [e]
  exact (MeromorphicAt.const _ s).mul ((hG1.mul hinv.meromorphicAt).mul hJ.meromorphicAt)

/-- **[P0.H9] The full parallel integral of the hard loop.** On the left half-plane
`Re s < 2 Re Σb − Re a − K`, `v ↦ ∏ₗ ⟨eₗ, v⟩ ∫_{Δ_n} ∏ xᵢ^{bᵢ−1} (Σ xᵢ μᵢ(v))^{(s−r+a)/2−Σb}` is
integrable on `ℝʳ` and its integral is `hardLoopFull`: Fubini over `ℝʳ × Δ_n`, then [P0.H6] at each
`x` with the shift `P(x)` and the mass `M(x)`. -/
theorem hardLoop_full {r n K : ℕ} (hr : 1 ≤ r) (a : ℂ)
    (p : Fin (n + 1) → EuclideanSpace ℝ (Fin r)) {μ : Fin (n + 1) → ℂ}
    (hμ : ∀ i, μ i ∈ lowerSlit) {b : Fin (n + 1) → ℂ} (hb : ∀ i, 0 < (b i).re)
    (e : Fin K → EuclideanSpace ℝ (Fin r)) {s : ℂ}
    (hs : s.re < 2 * (∑ i, b i).re - a.re - K) :
    Integrable (fun v => linProd e v * feynMassIntegralC (s - r + a) (massAt p μ v) b) ∧
      ∫ v, linProd e v * feynMassIntegralC (s - r + a) (massAt p μ v) b =
        hardLoopFull a p μ b e s := by
  set c := hardLoopC r a b s with hc_def
  have hcre : (r + K : ℝ) < 2 * c.re := by
    simp only [c, hardLoopC, sub_re, add_re, div_re, natCast_re, re_sum]
    simp only [re_sum] at hs
    norm_num
    linarith
  have hσ : 0 ≤ c.re := by
    have : (0 : ℝ) ≤ r + K := by positivity
    linarith
  have hexp : (s - r + a) / 2 - ∑ i, b i = -c := by simp only [c, hardLoopC]; ring
  obtain ⟨ω, hωr, -, m, hm, hmμ⟩ := exists_rotation hμ
  have hω : 0 < ‖ω‖ := norm_pos_iff.mpr fun h => by simp [h] at hωr
  set k := min m 1 / ‖ω‖
  have hk : 0 < k := div_pos (lt_min hm one_pos) hω
  set σ := c.re
  set Pn := ∑ j, ‖p j‖
  set E0 := Real.exp (Real.pi * |c.im|)
  set D := 2 + 2 * Pn ^ 2
  have hD : 0 < D := by positivity
  set Ce := ∏ l, ‖e l‖
  set Φ : EuclideanSpace ℝ (Fin r) × (Fin (n + 1) → ℝ) → ℂ := fun q =>
    linProd e q.1 * (feynWeight b q.2 * (feynMassC (massAt p μ q.1) q.2) ^ (-c))
  have hΦm : Measurable Φ := by
    refine ((continuous_linProd e).measurable.comp measurable_fst).mul ?_
    unfold feynWeight feynMassC massAt
    fun_prop
  have hbound : ∀ᵐ q ∂(volume.prod (simplexMeasure n)), ‖Φ q‖ ≤
      (Ce * (k ^ (-σ) * E0 * D ^ σ)) * ((‖q.1‖ ^ K * (‖q.1‖ ^ 2 + 1) ^ (-σ)) *
        ‖feynWeight b q.2‖) := by
    have h2 : ∀ᵐ q ∂(volume : Measure (EuclideanSpace ℝ (Fin r))).prod (simplexMeasure n),
        (∀ i, 0 < q.2 i) ∧ ∑ i, q.2 i = 1 :=
      QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd (ae_simplexMeasure n)
    filter_upwards [h2] with q hq
    obtain ⟨-, hmM, -⟩ := feynM_bounds p hμ hωr hmμ hq
    set v := q.1
    set x := q.2
    set P := feynP p x
    have hlow : k * (‖v + P‖ ^ 2 + 1) ≤ ‖feynMassC (massAt p μ v) x‖ := by
      rw [feynMassC_massAt p μ v hq.2, ofReal_pow]
      exact norm_sq_add_ge hωr hm hmM _
    have hP : ‖P‖ ≤ Pn := norm_feynP_le p hq
    have hvv : ‖v‖ ^ 2 + 1 ≤ D * (‖v + P‖ ^ 2 + 1) := by
      have h1 : ‖v‖ ≤ ‖v + P‖ + ‖P‖ := by
        calc ‖v‖ = ‖(v + P) - P‖ := by rw [add_sub_cancel_right]
          _ ≤ _ := norm_sub_le _ _
      have h1' := pow_le_pow_left₀ (norm_nonneg _) h1 2
      have hP2 := pow_le_pow_left₀ (norm_nonneg _) hP 2
      nlinarith [sq_nonneg (‖v + P‖ - ‖P‖), mul_nonneg (sq_nonneg Pn) (sq_nonneg ‖v + P‖)]
    have hpow : ‖(feynMassC (massAt p μ v) x) ^ (-c)‖ ≤
        k ^ (-σ) * E0 * D ^ σ * (‖v‖ ^ 2 + 1) ^ (-σ) := by
      have h1 := norm_cpow_neg_le (feynMassC (massAt p μ v) x) c
      have h3 : ‖feynMassC (massAt p μ v) x‖ ^ (-σ) ≤ (k * (‖v + P‖ ^ 2 + 1)) ^ (-σ) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hlow (by linarith)
      rw [Real.mul_rpow hk.le (by positivity)] at h3
      have hY : (‖v‖ ^ 2 + 1) / D ≤ ‖v + P‖ ^ 2 + 1 := by
        rw [div_le_iff₀ hD]; linarith
      have h4 : (‖v + P‖ ^ 2 + 1) ^ (-σ) ≤ D ^ σ * (‖v‖ ^ 2 + 1) ^ (-σ) := by
        calc (‖v + P‖ ^ 2 + 1) ^ (-σ) ≤ ((‖v‖ ^ 2 + 1) / D) ^ (-σ) :=
              Real.rpow_le_rpow_of_nonpos (by positivity) hY (by linarith)
          _ = D ^ σ * (‖v‖ ^ 2 + 1) ^ (-σ) := by
              rw [Real.div_rpow (by positivity) hD.le, Real.rpow_neg hD.le, div_inv_eq_mul,
                mul_comm]
      have hk0 : 0 ≤ k ^ (-σ) := Real.rpow_nonneg hk.le _
      calc ‖(feynMassC (massAt p μ v) x) ^ (-c)‖
          ≤ ‖feynMassC (massAt p μ v) x‖ ^ (-σ) * E0 := h1
        _ ≤ (k ^ (-σ) * (‖v + P‖ ^ 2 + 1) ^ (-σ)) * E0 :=
            mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le
        _ ≤ (k ^ (-σ) * (D ^ σ * (‖v‖ ^ 2 + 1) ^ (-σ))) * E0 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h4 hk0) (Real.exp_pos _).le
        _ = _ := by ring
    have hlin : ‖linProd e v‖ ≤ Ce * ‖v‖ ^ K := by
      have := norm_prod_inner_le e Finset.univ v
      simpa [linProd, Ce] using this
    have hw := norm_nonneg (feynWeight b x)
    calc ‖Φ q‖ = ‖linProd e v‖ * (‖feynWeight b x‖ * ‖(feynMassC (massAt p μ v) x) ^ (-c)‖) := by
          simp only [Φ, norm_mul]; rfl
      _ ≤ (Ce * ‖v‖ ^ K) * (‖feynWeight b x‖ * (k ^ (-σ) * E0 * D ^ σ * (‖v‖ ^ 2 + 1) ^ (-σ))) :=
          mul_le_mul hlin (mul_le_mul_of_nonneg_left hpow hw) (by positivity)
            ((norm_nonneg _).trans hlin)
      _ = _ := by ring
  have hmaj : Integrable (fun q : EuclideanSpace ℝ (Fin r) × (Fin (n + 1) → ℝ) =>
      (Ce * (k ^ (-σ) * E0 * D ^ σ)) * ((‖q.1‖ ^ K * (‖q.1‖ ^ 2 + 1) ^ (-σ)) *
        ‖feynWeight b q.2‖)) ((volume : Measure (EuclideanSpace ℝ (Fin r))).prod
          (simplexMeasure n)) :=
    ((integrable_norm_pow_mul_rpow hr K hcre).mul_prod (integrable_feynWeight hb).norm).const_mul _
  have hΦint : Integrable Φ ((volume : Measure (EuclideanSpace ℝ (Fin r))).prod
      (simplexMeasure n)) := hmaj.mono' hΦm.aestronglyMeasurable hbound
  have hg : (fun v => linProd e v * feynMassIntegralC (s - r + a) (massAt p μ v) b) =
      fun v => ∫ x, Φ (v, x) ∂simplexMeasure n := by
    funext v
    rw [feynMassIntegralC, hexp, ← integral_const_mul]
  rw [hg]
  refine ⟨hΦint.integral_prod_left, ?_⟩
  rw [integral_integral_swap (f := fun v x => Φ (v, x)) hΦint]
  have hin : ∀ᵐ x ∂simplexMeasure n, ∫ v, Φ (v, x) =
      ∑ S ∈ (Finset.univ : Finset (Fin K)).powerset, sphereMoment e S *
        (Gamma (((r + S.card : ℕ) : ℂ) / 2) * Gamma (c - ((r + S.card : ℕ) : ℂ) / 2) /
          (2 * Gamma c)) *
        (feynWeight b x * (feynCoef e p S x *
          feynM p μ x ^ (((r + S.card : ℕ) : ℂ) / 2 - c))) := by
    filter_upwards [ae_simplexMeasure n] with x hx
    obtain ⟨hMl, -, -⟩ := feynM_bounds p hμ hωr hmμ hx
    have e2 : (fun v => Φ (v, x)) = fun v => feynWeight b x *
        (linProd e v * (((‖v + feynP p x‖ ^ 2 : ℝ) : ℂ) + feynM p μ x) ^ (-c)) := by
      funext v
      simp only [Φ, feynMassC_massAt p μ v hx.2]
      ring
    rw [e2, integral_const_mul, (integral_linProd_translated hr e (feynP p x)
      (mem_slitPlane_of_mem_lowerSlit hMl) hcre).2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun S _ => ?_
    simp only [propagatorClosedFormC, feynCoef]
    ring
  rw [integral_congr_ae hin, integral_finsetSum]
  · unfold hardLoopFull hardLoopJ
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [integral_const_mul]
  · intro S _
    obtain ⟨hφm, hMm, Cφ, lo, hi, hlo, hφ, hM⟩ := hardLoop_simplex_hyps p hμ e S
    exact (integrable_simplexPow hb hφm hMm hlo hφ hM _).const_mul _

/-! ### The hard loop at `r ≥ 1`: stable radius and value -/

/-- **[P0.H] The general hard loop at `r ≥ 1`.** For complex masses `μᵢ ∈ lowerSlit`
(`complexMassDomain ∖ {0}`), `Re bᵢ > 0`, translations `pᵢ ∈ ℝʳ`, a numerator power `ρ^a` and a
product of `K` linear forms `∏ₗ ⟨eₗ, v⟩`, the integrand
`∏ₗ ⟨eₗ, v⟩ · ρ^a ∏ᵢ (‖v + pᵢ‖² + ρ² + μᵢ)^{−bᵢ}` has stable radius 1, and off a discrete set of
`s` its regulated value is

`π^{(s−r)/2} Γ((s−r+a)/2)/Γ((s−r)/2) · Γ(c)/∏Γ(bᵢ)
  · Σ_{S ⊆ {1..K}} σ_S Γ((r+|S|)/2) Γ(c − (r+|S|)/2)/(2Γ(c))
      · ∫_{Δ_n} ∏ xᵢ^{bᵢ−1} ∏_{l ∉ S} (−⟨eₗ, P(x)⟩) M(x)^{(r+|S|)/2 − c}`

with `c = Σb − (s−r+a)/2`, `P(x) = Σ xᵢ pᵢ`, `M(x) = Σ xᵢ μᵢ + Σ xᵢ ‖pᵢ‖² − ‖P(x)‖²` and the sphere
moments `σ_S = ∫_{S^{r−1}} ∏_{l ∈ S} ⟨eₗ, ω⟩ dσ`. -/
theorem splitDR_hardLoop {r n K : ℕ} (hr : 1 ≤ r) (a : ℂ)
    (p : Fin (n + 1) → EuclideanSpace ℝ (Fin r)) {μ : Fin (n + 1) → ℂ}
    (hμ : ∀ i, μ i ∈ lowerSlit) {b : Fin (n + 1) → ℂ} (hb : ∀ i, 0 < (b i).re)
    (e : Fin K → EuclideanSpace ℝ (Fin r)) :
    StableRadius r (hardLoopIntegrand a p μ b e) 1 ∧
      splitDR r (hardLoopIntegrand a p μ b e) =ᶠ[codiscrete ℂ]
        fun s => hardLoopPrefactor r a b s * hardLoopFull a p μ b e s := by
  refine splitDR_of_ball_full (meromorphicOn_hardLoopPrefactor r a b)
    (g := fun s v => linProd e v * feynMassIntegralC (s - r + a) (massAt p μ v) b)
    (meromorphicOn_hardLoopFull a p hμ hb e) (2 * (∑ i, b i).re - a.re - K) ?_
    (fun R _ => (hardLoop_ball (continuous_linProd e) a p hμ hb R).2)
    (fun R _ s => (hardLoop_ball (continuous_linProd e) a p hμ hb R).1 s) ?_
  · filter_upwards [eventually_sub_not_mem_propagatorPoles a (∑ i, b i) r] with s hs v
    exact transverseDR_hardLoop a p hμ hb e hs v
  · have hmem : leftHalf (2 * (∑ i, b i).re - a.re - K) ∈
        codiscreteWithin (leftHalf (2 * (∑ i, b i).re - a.re - K)) := by simp
    filter_upwards [hmem] with s hs
    exact hardLoop_full hr a p hμ hb e hs

/-- **[P0.Ha] The hard-loop integrand is good** ([P0.S12a]): it has a stable radius and every
transverse profile is radially admissible. So sums of these generators (every polynomial numerator
in `v`, and `w₀ + l_ε² w₁` via `a = 0, 2`) are good, with linear values ([P0.S12c]). -/
theorem splitGood_hardLoop {r n K : ℕ} (hr : 1 ≤ r) (a : ℂ)
    (p : Fin (n + 1) → EuclideanSpace ℝ (Fin r)) {μ : Fin (n + 1) → ℂ}
    (hμ : ∀ i, μ i ∈ lowerSlit) {b : Fin (n + 1) → ℂ} (hb : ∀ i, 0 < (b i).re)
    (e : Fin K → EuclideanSpace ℝ (Fin r)) :
    SplitGood r (hardLoopIntegrand a p μ b e) := by
  refine ⟨⟨1, (splitDR_hardLoop hr a p hμ hb e).1⟩, fun v => ?_⟩
  obtain ⟨A⟩ := nonempty_radialAdmissible_radialProductC a (massAt_mem_lowerSlit p hμ v) b
  obtain ⟨Z⟩ := nonempty_radialAdmissible_zero
  exact ⟨(Z.addSmul A (linProd e v)).congr fun ρ _ => by
    change 0 + linProd e v * radialProductC a (massAt p μ v) b ρ = _
    simp [hardLoopIntegrand]⟩

/-- **[P0.Hb] The hard-loop integrand in propagator form:** `hardLoopIntegrand` is
`∏ₗ ⟨eₗ, v⟩ ρ^a` times `propagatorProductC r [(pᵢ, μᵢ, bᵢ)]` ([P0.E1.d3]), since
`ρ² + μᵢ(v) = (‖v + pᵢ‖² + ρ²) + μᵢ`. -/
theorem hardLoopIntegrand_eq {r n K : ℕ} (a : ℂ) (p : Fin (n + 1) → EuclideanSpace ℝ (Fin r))
    (μ b : Fin (n + 1) → ℂ) (e : Fin K → EuclideanSpace ℝ (Fin r)) :
    hardLoopIntegrand a p μ b e = fun v (ρ : ℝ) => linProd e v * (ρ : ℂ) ^ a *
      propagatorProductC r (List.ofFn fun i => (p i, μ i, b i)) v ρ := by
  funext v ρ
  simp only [hardLoopIntegrand, radialProductC, propagatorProductC, propagatorIntegrandC,
    massAt, List.map_ofFn, List.prod_ofFn, Function.comp_def]
  rw [mul_assoc]
  congr 2
  refine Finset.prod_congr rfl fun i _ => ?_
  push_cast
  ring_nf

end DISFact.DR
