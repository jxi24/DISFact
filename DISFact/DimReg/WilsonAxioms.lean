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

/-- **[P0.d22]** The parallel-space integral of the radially continued transverse integral:
`∫ dʳv (2π^{(s−r)/2}/Γ((s−r)/2)) · [radial continuation in dimension s − r of f(v, ·)]`. -/
noncomputable def splitIntegral (s : ℂ) (r : ℕ) (f : DRIntegrand r) : ℂ :=
  ∫ v, sphereArea (s - r) * radialDRAny (f v) (s - r)

/-- **[P0.d23]** The open set of `s` where the parallel-space integral converges absolutely. -/
noncomputable def splitConvergence (r : ℕ) (f : DRIntegrand r) : Set ℂ :=
  interior {s | Integrable fun v => sphereArea (s - r) * radialDRAny (f v) (s - r)}

end DR

/-- **[P0] The radial-continuation dim-reg functional.** Its value is the meromorphic continuation,
from the region where the parallel-space integral converges, of the radially continued integral.
Admissible integrands: the span of Gaussians, propagator products and their rescalings.
**Known defect (`NOTES/blockers.md` B3):** for `r ≥ 1` this violates linearity when a summand is
scaleless; to be redesigned in wave 1 (the statement of P0b stays). -/
noncomputable def radialDimReg : DimReg where
  integral s r f := DR.merContinuation (DR.splitIntegral · r f) (DR.splitConvergence r f) s
  admissible r := Submodule.span ℂ
    {f | ∃ (c : ℝ) (p : EuclideanSpace ℝ (Fin r)), 0 < c ∧
      (f = DR.translate (DR.rescale (DR.gaussian r) c) p ∨
       ∃ l : List (EuclideanSpace ℝ (Fin r) × ℝ × ℂ), (∀ t ∈ l, 0 ≤ t.2.1) ∧
         f = DR.translate (DR.rescale (DR.propagatorProduct r l) c) p)}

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

/-- **[P0c.4] (TODO) Scaleless integrals vanish, from the axioms alone.** If the pure power
`(v² + k_⊥²)^{−b}` is admissible for a functional obeying Wilson's axioms, its regulated value
vanishes for all `s` off a discrete set (scaling gives `c^{−2b} I = c^{−s} I`). -/
theorem DimReg.WilsonAxioms.scaleless {D : DimReg} (hD : D.WilsonAxioms) (r : ℕ) (b : ℂ)
    (hmem : DR.propagatorIntegrand r 0 0 b ∈ D.admissible r) :
    (fun s => D.integral s r (DR.propagatorIntegrand r 0 0 b)) =ᶠ[codiscrete ℂ] fun _ => 0 := by
  sorry

end DISFact
