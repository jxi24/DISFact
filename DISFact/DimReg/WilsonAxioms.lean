import DISFact.DimReg.Continuation

/-!
# Chapter 2 — Dimensional regularization: the functional and Wilson's axioms (H1, P0b)

A regulated integral acts on one integration momentum at a time (multi-loop integrals are
iterated, as in Collins, *Renormalization* (1984) ch. 4). The momentum is split into a component
`v` in an `r`-dimensional Euclidean space `ℝ^r` (spanned by the external transverse momenta) and a
component `k_⊥` in the orthogonal complement, on which the integrand depends only through `|k_⊥|`.
The total Euclidean dimension `s` is complex; the complement has dimension `s − r`. In the DIS
application `s = d − 2` is the transverse dimension: the light-cone components `k⁺, k⁻` stay
ordinary integrals (blueprint step 5), so no Wick rotation is used.

Wilson's axioms are required to hold for all `s` off a discrete set (`Filter.codiscrete ℂ`):
values at isolated poles carry no meaning.
-/

namespace DISFact

open Complex MeasureTheory Set Filter Topology

/-- **[H1.d1] Integrand of one regulated integration:** `f(v, |k_⊥|)` with `v ∈ ℝ^r`. -/
abbrev DRIntegrand (r : ℕ) : Type := EuclideanSpace ℝ (Fin r) → ℝ → ℂ

/-- **[H1.d2] A dimensional-regularization functional.** `integral s r f` is the regulated value of
`∫ dʳv d^{s−r}k_⊥ f(v, |k_⊥|)` in total Euclidean dimension `s`, defined on the `admissible`
integrands. -/
structure DimReg where
  /-- the regulated integral -/
  integral : ℂ → (r : ℕ) → DRIntegrand r → ℂ
  /-- the admissible integrands -/
  admissible : (r : ℕ) → Submodule ℂ (DRIntegrand r)

namespace DR

/-- **[H1.d3] Gaussian** `exp(−(|v|² + |k_⊥|²))`. -/
noncomputable def gaussian (r : ℕ) : DRIntegrand r :=
  fun v ρ => (Real.exp (-(‖v‖ ^ 2 + ρ ^ 2)) : ℂ)

/-- **[H1.d4] Euclidean propagator power** `((v + p)² + k_⊥² + M²)^{−b}`. -/
noncomputable def propagatorIntegrand (r : ℕ) (p : EuclideanSpace ℝ (Fin r)) (M : ℝ) (b : ℂ) :
    DRIntegrand r :=
  fun v ρ => ((‖v + p‖ ^ 2 + ρ ^ 2 + M ^ 2 : ℝ) : ℂ) ^ (-b)

/-- **[H1.d5] Product of propagator powers** `∏ᵢ ((v + pᵢ)² + k_⊥² + Mᵢ²)^{−bᵢ}`. -/
noncomputable def propagatorProduct (r : ℕ) (l : List (EuclideanSpace ℝ (Fin r) × ℝ × ℂ)) :
    DRIntegrand r :=
  fun v ρ => (l.map fun t => propagatorIntegrand r t.1 t.2.1 t.2.2 v ρ).prod

/-- **[P0.E1.d1] Complex-mass domain** (E1(a), project lead 2026-12-03): the open lower half plane
`Im μ < 0` together with the non-negative reals `μ ≥ 0`. The Feynman `i0` is reached as the boundary
value `μ = B − iη`, `η → 0⁺`, from inside this set ([P0.E1.13]). The set is convex, so
Feynman-parameter combinations of masses in it stay in it. -/
def complexMassDomain : Set ℂ := {μ | μ.im < 0 ∨ (μ.im = 0 ∧ 0 ≤ μ.re)}

/-- **[P0.E1.d2] Euclidean propagator power with a complex mass** `((v + p)² + k_⊥² + μ)^{−b}`
(E1(a), project lead 2026-12-03), intended for `μ ∈ complexMassDomain`: `μ` in the open lower half
plane or `μ ≥ 0`. The real-mass `propagatorIntegrand r p M b` is the case `μ = M²`
([P0.E1.1]).

**Branch warning (E1(c)).** The power is Mathlib's principal `cpow`, with `arg ∈ (−π, π]`. For
`μ` in the lower half plane the base `(v + p)² + k_⊥² + μ` stays in the lower half plane, where
this is the principal branch reached from below. At an exactly negative real base Mathlib takes
`arg = π`, i.e. the value **from above**, which is the wrong side of the cut for the Feynman
prescription. So never evaluate at a negative real `μ` directly: a negative real `B` is reached
only as the limit `μ = B − iη`, `η → 0⁺` ([P0.E1.13]), which gives `arg → −π`. -/
noncomputable def propagatorIntegrandC (r : ℕ) (p : EuclideanSpace ℝ (Fin r)) (μ : ℂ) (b : ℂ) :
    DRIntegrand r :=
  fun v ρ => (((‖v + p‖ ^ 2 + ρ ^ 2 : ℝ) : ℂ) + μ) ^ (-b)

/-- **[P0.E1.d3] Product of complex-mass propagator powers**
`∏ᵢ ((v + pᵢ)² + k_⊥² + μᵢ)^{−bᵢ}`. The same branch warning as [P0.E1.d2] applies. -/
noncomputable def propagatorProductC (r : ℕ) (l : List (EuclideanSpace ℝ (Fin r) × ℂ × ℂ)) :
    DRIntegrand r :=
  fun v ρ => (l.map fun t => propagatorIntegrandC r t.1 t.2.1 t.2.2 v ρ).prod

/-- **[P0.E1.1] The real-mass propagator is the case `μ = M²`.** -/
theorem propagatorIntegrandC_ofReal_sq (r : ℕ) (p : EuclideanSpace ℝ (Fin r)) (M : ℝ) (b : ℂ) :
    propagatorIntegrandC r p ((M : ℂ) ^ 2) b = propagatorIntegrand r p M b := by
  funext v ρ
  simp only [propagatorIntegrandC, propagatorIntegrand]
  push_cast
  rfl

/-- **[P0.E1.2] The real-mass propagator product is the case `μᵢ = Mᵢ²`.** -/
theorem propagatorProductC_ofReal_sq (r : ℕ) (l : List (EuclideanSpace ℝ (Fin r) × ℝ × ℂ)) :
    propagatorProductC r (l.map fun t => (t.1, (t.2.1 : ℂ) ^ 2, t.2.2)) =
      propagatorProduct r l := by
  funext v ρ
  simp only [propagatorProductC, propagatorProduct, List.map_map]
  congr 1
  refine List.map_congr_left fun t _ => ?_
  simp only [Function.comp_apply]
  rw [propagatorIntegrandC_ofReal_sq]

/-- **[P0.E1.3]** Real squared masses lie in the complex-mass domain. -/
theorem ofReal_sq_mem_complexMassDomain (M : ℝ) : (M : ℂ) ^ 2 ∈ complexMassDomain := by
  right
  constructor
  · rw [← ofReal_pow, ofReal_im]
  · rw [← ofReal_pow, ofReal_re]; positivity

/-- **[H1.d6] Translation** `f(v + p, ρ)`. -/
def translate {r : ℕ} (f : DRIntegrand r) (p : EuclideanSpace ℝ (Fin r)) : DRIntegrand r :=
  fun v ρ => f (v + p) ρ

/-- **[H1.d7] Rescaling** `f(c v, c ρ)`. -/
def rescale {r : ℕ} (f : DRIntegrand r) (c : ℝ) : DRIntegrand r :=
  fun v ρ => f (c • v) (c * ρ)

end DR

/-- **[H1] Wilson's axioms** (Wilson 1973; Collins 1984 §4.1) for a dim-reg functional:
linearity, translation invariance, scaling `∫ f(c k) = c^{−s} ∫ f(k)`, and the normalization
`∫ exp(−k²) = π^{s/2}`, each as an identity of functions of `s` off a discrete set. The admissible
class must contain the Gaussian and all products of (possibly massless) propagator powers, and be
closed under translation and rescaling; regulated values are meromorphic in `s`. -/
structure DimReg.WilsonAxioms (D : DimReg) : Prop where
  gaussian_mem : ∀ r, DR.gaussian r ∈ D.admissible r
  propagatorProduct_mem : ∀ r (l : List (EuclideanSpace ℝ (Fin r) × ℝ × ℂ)),
    (∀ t ∈ l, 0 ≤ t.2.1) → DR.propagatorProduct r l ∈ D.admissible r
  translate_mem : ∀ r f p, f ∈ D.admissible r → DR.translate f p ∈ D.admissible r
  rescale_mem : ∀ r f c, 0 < c → f ∈ D.admissible r → DR.rescale f c ∈ D.admissible r
  linear : ∀ r f g (c : ℂ), f ∈ D.admissible r → g ∈ D.admissible r →
    (fun s => D.integral s r (c • f + g)) =ᶠ[codiscrete ℂ]
      fun s => c * D.integral s r f + D.integral s r g
  translation : ∀ r f p, f ∈ D.admissible r →
    (fun s => D.integral s r (DR.translate f p)) =ᶠ[codiscrete ℂ] fun s => D.integral s r f
  scaling : ∀ r f (c : ℝ), 0 < c → f ∈ D.admissible r →
    (fun s => D.integral s r (DR.rescale f c)) =ᶠ[codiscrete ℂ]
      fun s => (c : ℂ) ^ (-s) * D.integral s r f
  normalization : ∀ r,
    (fun s => D.integral s r (DR.gaussian r)) =ᶠ[codiscrete ℂ] fun s => (Real.pi : ℂ) ^ (s / 2)
  meromorphic : ∀ r f, f ∈ D.admissible r → MeromorphicOn (fun s => D.integral s r f) univ

namespace DR

/-- **[P0.d20] Meromorphic continuation from an open set**, in Mathlib's normal form
(`toMeromorphicNFOn`), or `0` if there is none. Unique by the identity theorem when `U` is
nonempty. -/
noncomputable def merContinuation (g : ℂ → ℂ) (U : Set ℂ) : ℂ → ℂ :=
  open Classical in
  if h : ∃ G : ℂ → ℂ, MeromorphicOn G univ ∧ IsOpen U ∧ U.Nonempty ∧ EqOn G g U then
    toMeromorphicNFOn h.choose univ
  else 0

/-- **[P0.d21]** Radial continuation of `f` at `s`, choosing admissibility data if it exists
(independent of the choice off the poles, by [P0.5]). -/
noncomputable def radialDRAny (f : ℝ → ℂ) (s : ℂ) : ℂ :=
  open Classical in
  if h : Nonempty (RadialAdmissible f) then radialDR h.some 1 s else 0

/-- **[P0.d27] Transverse continuation at a parallel point `v`:**
`(2π^{(s−r)/2}/Γ((s−r)/2)) · [radial continuation in dimension s − r of f(v, ·)]`, the regulated
`∫ d^{s−r}k_⊥ f(v, |k_⊥|)`. It is the integrand of the parallel-space integral. -/
noncomputable def transverseDR (s : ℂ) (r : ℕ) (f : DRIntegrand r)
    (v : EuclideanSpace ℝ (Fin r)) : ℂ :=
  sphereArea (s - r) * radialDRAny (f v) (s - r)

/-- **[P0.d22]** The parallel-space integral of the radially continued transverse integral:
`∫ dʳv (2π^{(s−r)/2}/Γ((s−r)/2)) · [radial continuation in dimension s − r of f(v, ·)]`. -/
noncomputable def splitIntegral (s : ℂ) (r : ℕ) (f : DRIntegrand r) : ℂ :=
  ∫ v, transverseDR s r f v

/-- **[P0.d28] Right half-plane** `Re s > σ` (where IR pieces converge). -/
def rightHalf (σ : ℝ) : Set ℂ := {s | σ < s.re}

/-- **[P0.d29] Left half-plane** `Re s < σ` (where UV pieces converge). -/
def leftHalf (σ : ℝ) : Set ℂ := {s | s.re < σ}

/-- **[P0.d30] A piece of the parallel-space integral:** `∫_{v ∈ A} [transverse continuation]`. -/
noncomputable def pieceIntegral (r : ℕ) (f : DRIntegrand r) (A : Set (EuclideanSpace ℝ (Fin r)))
    (s : ℂ) : ℂ :=
  ∫ v in A, transverseDR s r f v

/-- **[P0.d31] `G` continues the piece over `A` from `H`:** `G` is meromorphic on `ℂ`, and off a
discrete subset of `H` the piece converges absolutely and equals `G`. -/
def ContinuesPiece (r : ℕ) (f : DRIntegrand r) (A : Set (EuclideanSpace ℝ (Fin r))) (H : Set ℂ)
    (G : ℂ → ℂ) : Prop :=
  MeromorphicOn G univ ∧
    ∀ᶠ s in codiscreteWithin H, IntegrableOn (transverseDR s r f) A ∧ G s = pieceIntegral r f A s

/-- **[P0.d32] IR piece continued from a right half-plane** (B3 repair, design-dimreg §4): the
piece over the ball `|v| < R`, a neighbourhood of every singular point once `R` is large. -/
def IRContinues (r : ℕ) (f : DRIntegrand r) (R : ℝ) (G : ℂ → ℂ) : Prop :=
  ∃ σ : ℝ, ContinuesPiece r f (Metric.ball 0 R) (rightHalf σ) G

/-- **[P0.d33] UV piece continued from a left half-plane** (B3 repair, design-dimreg §4): the
piece over `|v| ≥ R`, outside all singular points once `R` is large. -/
def UVContinues (r : ℕ) (f : DRIntegrand r) (R : ℝ) (G : ℂ → ℂ) : Prop :=
  ∃ σ : ℝ, ContinuesPiece r f (Metric.ball 0 R)ᶜ (leftHalf σ) G

/-- **[P0.d34]** The continued IR piece (normal form), or `0` if there is none. -/
noncomputable def irValue (r : ℕ) (f : DRIntegrand r) (R : ℝ) : ℂ → ℂ :=
  open Classical in
  if h : ∃ G, IRContinues r f R G then toMeromorphicNFOn h.choose univ else 0

/-- **[P0.d35]** The continued UV piece (normal form), or `0` if there is none. -/
noncomputable def uvValue (r : ℕ) (f : DRIntegrand r) (R : ℝ) : ℂ → ℂ :=
  open Classical in
  if h : ∃ G, UVContinues r f R G then toMeromorphicNFOn h.choose univ else 0

/-- **[P0.d36] Value with split radius `R`:** continued IR piece plus continued UV piece, in
meromorphic normal form. -/
noncomputable def splitValue (r : ℕ) (f : DRIntegrand r) (R : ℝ) : ℂ → ℂ :=
  toMeromorphicNFOn (irValue r f R + uvValue r f R) univ

/-- **[P0.d37] Stable split radius:** for every `R ≥ R₀` both pieces have continuations and the
value does not depend on `R`. Such an `R₀` lies beyond every singular point of `f`. -/
def StableRadius (r : ℕ) (f : DRIntegrand r) (R₀ : ℝ) : Prop :=
  0 < R₀ ∧ ∀ R, R₀ ≤ R → (∃ G, IRContinues r f R G) ∧ (∃ G, UVContinues r f R G) ∧
    splitValue r f R = splitValue r f R₀

/-- **[P0.d38] The split continuation** (B3 repair, design-dimreg §4, approved 2026-12-02): the
value at any stable split radius, or `0` if `f` has none. -/
noncomputable def splitDR (r : ℕ) (f : DRIntegrand r) : ℂ → ℂ :=
  open Classical in
  if h : ∃ R₀, StableRadius r f R₀ then splitValue r f h.choose else 0

/-- **[P0.d24]** `radialDRAny` is the continuation built from any admissibility data. -/
theorem radialDRAny_eq {f : ℝ → ℂ} (A : RadialAdmissible f) (s : ℂ) :
    radialDRAny f s = radialDR A 1 s := by
  unfold radialDRAny
  rw [dif_pos ⟨A⟩]
  exact radialDR_indep_expansion' _ _ one_pos s

/-- **[P0.d25] Identity theorem for `merContinuation`.** If `g` is already meromorphic on `ℂ`
and `U` is open and nonempty, the continuation agrees with `g` off a discrete set. -/
theorem merContinuation_eventuallyEq {g : ℂ → ℂ} {U : Set ℂ} (hg : MeromorphicOn g univ)
    (hU : IsOpen U) (hne : U.Nonempty) : merContinuation g U =ᶠ[codiscrete ℂ] g := by
  have hex : ∃ G : ℂ → ℂ, MeromorphicOn G univ ∧ IsOpen U ∧ U.Nonempty ∧ EqOn G g U :=
    ⟨g, hg, hU, hne, fun _ _ => rfl⟩
  unfold merContinuation
  rw [dif_pos hex]
  obtain ⟨hG, -, -, hGg⟩ := hex.choose_spec
  set G := hex.choose
  obtain ⟨x₀, hx₀⟩ := hne
  have hh : MeromorphicOn (G - g) univ := hG.sub hg
  have htop : meromorphicOrderAt (G - g) x₀ = ⊤ := by
    rw [meromorphicOrderAt_eq_top_iff]
    filter_upwards [nhdsWithin_le_nhds (hU.mem_nhds hx₀)] with z hz
    simp [hGg hz]
  have hall : ∀ y, ∀ᶠ z in 𝓝[≠] y, G z = g z := fun y => by
    have := hh.meromorphicOrderAt_eq_top_of_isPreconnected isPreconnected_univ (mem_univ x₀)
      (mem_univ y) htop
    rw [meromorphicOrderAt_eq_top_iff] at this
    filter_upwards [this] with z hz
    simpa [sub_eq_zero] using hz
  have hGg' : G =ᶠ[codiscrete ℂ] g := mem_codiscrete_iff_forall_mem_nhdsNE.mpr hall
  have hNF : G =ᶠ[codiscrete ℂ] toMeromorphicNFOn G univ := toMeromorphicNFOn_eqOn_codiscrete hG
  exact hNF.symm.trans hGg'

/-- **[P0.d26]** The continuation of the zero function vanishes off a discrete set. -/
theorem merContinuation_zero (U : Set ℂ) :
    merContinuation (fun _ => 0) U =ᶠ[codiscrete ℂ] fun _ => 0 := by
  by_cases h : IsOpen U ∧ U.Nonempty
  · exact merContinuation_eventuallyEq (fun z _ => MeromorphicAt.const 0 z) h.1 h.2
  · have hex : ¬ ∃ G : ℂ → ℂ, MeromorphicOn G univ ∧ IsOpen U ∧ U.Nonempty ∧
        EqOn G (fun _ => 0) U := fun ⟨_, _, h1, h2, _⟩ => h ⟨h1, h2⟩
    unfold merContinuation
    rw [dif_neg hex]
    exact EventuallyEq.rfl

/-- **[P0.d25a] Identity theorem for `merContinuation`, general form.** If `G` is meromorphic on
`ℂ` and agrees with `g` on a nonempty open `U`, the continuation of `g` from `U` agrees with `G`
off a discrete set. -/
theorem merContinuation_eventuallyEq_of_eqOn {g G : ℂ → ℂ} {U : Set ℂ}
    (hG : MeromorphicOn G univ) (hU : IsOpen U) (hne : U.Nonempty) (hGg : EqOn G g U) :
    merContinuation g U =ᶠ[codiscrete ℂ] G := by
  have hex : ∃ G : ℂ → ℂ, MeromorphicOn G univ ∧ IsOpen U ∧ U.Nonempty ∧ EqOn G g U :=
    ⟨G, hG, hU, hne, hGg⟩
  unfold merContinuation
  rw [dif_pos hex]
  obtain ⟨hH, -, -, hHg⟩ := hex.choose_spec
  set H := hex.choose
  obtain ⟨x₀, hx₀⟩ := hne
  have hh : MeromorphicOn (H - G) univ := hH.sub hG
  have htop : meromorphicOrderAt (H - G) x₀ = ⊤ := by
    rw [meromorphicOrderAt_eq_top_iff]
    filter_upwards [nhdsWithin_le_nhds (hU.mem_nhds hx₀)] with z hz
    simp [hHg hz, hGg hz]
  have hall : ∀ y, ∀ᶠ z in 𝓝[≠] y, H z = G z := fun y => by
    have := hh.meromorphicOrderAt_eq_top_of_isPreconnected isPreconnected_univ (mem_univ x₀)
      (mem_univ y) htop
    rw [meromorphicOrderAt_eq_top_iff] at this
    filter_upwards [this] with z hz
    simpa [sub_eq_zero] using hz
  have hHG : H =ᶠ[codiscrete ℂ] G := mem_codiscrete_iff_forall_mem_nhdsNE.mpr hall
  have hNF : H =ᶠ[codiscrete ℂ] toMeromorphicNFOn H univ := toMeromorphicNFOn_eqOn_codiscrete hH
  exact hNF.symm.trans hHG

/-- **[P0.B3a] Scaleless example of design-dimreg §2(c): IR and UV poles cancel.** For the
scaleless radial integrand `v^{s−1−2b}` split at `ρ₀ > 0`, the IR piece `∫₀^{ρ₀}` continued from
its half-plane `Re s > 2 Re b` is `ρ₀^{s−2b}/(s−2b)`, the UV piece `∫_{ρ₀}^∞` continued from
`Re s < 2 Re b` is `−ρ₀^{s−2b}/(s−2b)`, and their sum vanishes off a discrete set. -/
theorem scaleless_split_cancel (b : ℂ) {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀) :
    (fun s => merContinuation (fun s => ∫ v in (0 : ℝ)..ρ₀, (v : ℂ) ^ (s - 1 - 2 * b))
        {s | 2 * b.re < s.re} s +
      merContinuation (fun s => ∫ v in Ioi ρ₀, (v : ℂ) ^ (s - 1 - 2 * b))
        {s | s.re < 2 * b.re} s) =ᶠ[codiscrete ℂ] fun _ => 0 := by
  set G : ℂ → ℂ := fun s => 1 * (ρ₀ : ℂ) ^ (s + -(2 * b)) / (s + -(2 * b))
  have hG : MeromorphicOn G univ := fun s _ =>
    (analyticAt_cpow_term 1 (-(2 * b)) hρ₀ s).meromorphicAt.div
      (analyticAt_id.add analyticAt_const).meromorphicAt
  have hGneg : MeromorphicOn (fun s => -G s) univ := hG.neg
  have hexp : ∀ s : ℂ, s - 1 - 2 * b = s + -(2 * b) - 1 := fun s => by ring
  have hre : ∀ s : ℂ, (s + -(2 * b)).re = s.re - 2 * b.re := fun s => by simp; ring
  have hIR : EqOn G (fun s => ∫ v in (0 : ℝ)..ρ₀, (v : ℂ) ^ (s - 1 - 2 * b))
      {s | 2 * b.re < s.re} := fun s hs => by
    have h := integral_cpow_term (s := s) (β := -(2 * b)) (by rw [hre]; simp at hs; linarith)
      hρ₀ 1
    simp only [one_mul] at h
    simp only [G, one_mul, hexp, h]
  have hUV : EqOn (fun s => -G s) (fun s => ∫ v in Ioi ρ₀, (v : ℂ) ^ (s - 1 - 2 * b))
      {s | s.re < 2 * b.re} := fun s hs => by
    have h := integral_Ioi_cpow_term (s := s) (β := -(2 * b)) (by rw [hre]; simp at hs; linarith)
      hρ₀ 1
    simp only [one_mul] at h
    simp only [G, one_mul, hexp, h, neg_div]
  have hoIR : IsOpen {s : ℂ | 2 * b.re < s.re} :=
    isOpen_lt continuous_const Complex.continuous_re
  have hoUV : IsOpen {s : ℂ | s.re < 2 * b.re} :=
    isOpen_lt Complex.continuous_re continuous_const
  have hneIR : ({s : ℂ | 2 * b.re < s.re}).Nonempty :=
    ⟨(2 * b.re + 1 : ℝ), by simp⟩
  have hneUV : ({s : ℂ | s.re < 2 * b.re}).Nonempty :=
    ⟨(2 * b.re - 1 : ℝ), by simp⟩
  filter_upwards [merContinuation_eventuallyEq_of_eqOn hG hoIR hneIR hIR,
    merContinuation_eventuallyEq_of_eqOn hGneg hoUV hneUV hUV] with s h1 h2
  rw [h1, h2]; ring

end DR

/-- **[P0] The radial-continuation dim-reg functional.** The transverse integral `∫ d^{s−r}k_⊥` is
continued radially at each parallel point `v` ([P0.d27]). The parallel integral `∫ dʳv` is split
at a radius `R` beyond every singular point (B3 repair, `NOTES/design-dimreg.md` §4, approved
2026-12-02): the IR piece `|v| < R`, a neighbourhood of all singular points, is continued from a
right half-plane, the UV piece `|v| ≥ R` from a left half-plane, and the value is their sum, taken
at a stable radius ([P0.d38]). A scaleless integrand gives `1/ε_IR − 1/ε_UV = 0`, and linearity
holds because IR pieces of a sum share a right half-plane and UV pieces a left one. At `r = 0` the
parallel space is a point and the value is the radial continuation ([P0.S10]).
Admissible integrands: the span of Gaussians, propagator products and, since E1(a) (project lead,
2026-12-03), complex-mass propagator products with masses in `complexMassDomain`
([P0.E1.d3]), all rescaled and translated. The E1 generators contain the real-mass ones
(`μ = M²`, [P0.E1.2]); the real-mass disjunct is kept so that existing membership proofs are
unchanged. H1 (`DimReg.WilsonAxioms`) only requires real masses, a lower bound on the class. -/
noncomputable def radialDimReg : DimReg where
  integral s r f := DR.splitDR r f s
  admissible r := Submodule.span ℂ
    {f | ∃ (c : ℝ) (p : EuclideanSpace ℝ (Fin r)), 0 < c ∧
      (f = DR.translate (DR.rescale (DR.gaussian r) c) p ∨
       ∃ l : List (EuclideanSpace ℝ (Fin r) × ℝ × ℂ), (∀ t ∈ l, 0 ≤ t.2.1) ∧
         f = DR.translate (DR.rescale (DR.propagatorProduct r l) c) p ∨
       ∃ l : List (EuclideanSpace ℝ (Fin r) × ℂ × ℂ), (∀ t ∈ l, t.2.1 ∈ DR.complexMassDomain) ∧
         f = DR.translate (DR.rescale (DR.propagatorProductC r l) c) p)}

/-- **[P0b] (TODO) The radial construction obeys Wilson's axioms.** -/
theorem radialDimReg_wilsonAxioms : radialDimReg.WilsonAxioms := by sorry

/-- **[P0a.4] (TODO) Agreement with Lebesgue integration at integer dimension.** For
`m ≥ 1` extra dimensions, an admissible `f` whose lift `(v, k) ↦ f(v, |k|)` to `ℝ^r × ℝ^m` is
integrable has regulated value in dimension `r + m` equal to the Lebesgue integral. -/
theorem radialDimReg_eq_lebesgue (r m : ℕ) (hm : 1 ≤ m) (f : DRIntegrand r)
    (hf : f ∈ radialDimReg.admissible r)
    (hint : Integrable fun x : EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin m) =>
      f x.1 ‖x.2‖) :
    radialDimReg.integral ((r + m : ℕ) : ℂ) r f =
      ∫ x : EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin m), f x.1 ‖x.2‖ := by sorry

/-- **[P0c.4] Scaleless integrals vanish, from the axioms alone.** If the pure power
`(v² + k_⊥²)^{−b}` is admissible for a functional obeying Wilson's axioms, its regulated value
vanishes for all `s` off a discrete set (scaling gives `c^{−2b} I = c^{−s} I`). -/
theorem DimReg.WilsonAxioms.scaleless {D : DimReg} (hD : D.WilsonAxioms) (r : ℕ) (b : ℂ)
    (hmem : DR.propagatorIntegrand r 0 0 b ∈ D.admissible r) :
    (fun s => D.integral s r (DR.propagatorIntegrand r 0 0 b)) =ᶠ[codiscrete ℂ] fun _ => 0 := by
  set f := DR.propagatorIntegrand r 0 0 b with hf
  set c : ℂ := ((4 : ℝ) : ℂ) ^ (-b) with hc
  -- rescaling by 2 multiplies the scaleless integrand by `4^{−b}`
  have hres : DR.rescale f 2 = c • f + 0 := by
    funext v ρ
    simp only [hf, hc, DR.rescale, DR.propagatorIntegrand, add_zero, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    rw [norm_smul, Real.norm_two, ← mul_cpow_ofReal_nonneg (by norm_num) (by positivity)]
    congr 1
    push_cast; ring
  have h0 : (0 : DRIntegrand r) ∈ D.admissible r := zero_mem _
  have hzero : (fun s => D.integral s r 0) =ᶠ[codiscrete ℂ] fun _ => 0 := by
    filter_upwards [hD.linear r 0 0 1 h0 h0] with s hs
    simpa using hs
  -- the set where `2^{−s} = 4^{−b}` is discrete
  have hne : {s : ℂ | (2 : ℂ) ^ (-s) - c ≠ 0} ∈ codiscrete ℂ := by
    have han : AnalyticOnNhd ℂ (fun s : ℂ => (2 : ℂ) ^ (-s) - c) univ := by
      intro s _
      exact (analyticAt_const.cpow (analyticAt_id.neg) (by norm_num)).sub analyticAt_const
    have h2 : (2 : ℂ) ≠ 0 := two_ne_zero
    obtain ⟨x, hx⟩ : ∃ x : ℂ, (2 : ℂ) ^ (-x) - c ≠ 0 := by
      by_contra hcon
      push Not at hcon
      have e0 := hcon 0
      have e1 := hcon (-1)
      simp only [neg_zero, cpow_zero, neg_neg, cpow_one] at e0 e1
      have : (2 : ℂ) = 1 := by rw [sub_eq_zero] at e0 e1; rw [e1, e0]
      norm_num at this
    exact han.preimage_zero_mem_codiscrete hx
  filter_upwards [hzero, hD.linear r f 0 c hmem h0, hD.scaling r f 2 two_pos hmem, hne]
    with s hz hl hs hn
  rw [hres, hl, hz, add_zero] at hs
  have : ((2 : ℂ) ^ (-s) - c) * D.integral s r f = 0 := by
    push_cast at hs; rw [sub_mul, ← hs]; ring
  exact (mul_eq_zero.mp this).resolve_left hn

end DISFact
