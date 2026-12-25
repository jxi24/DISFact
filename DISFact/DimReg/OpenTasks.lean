import DISFact.DimReg.SplitHardLoopLebesgue
import DISFact.DimReg.SplitUVTerms
import DISFact.DimReg.SplitMassive
import DISFact.DimReg.SplitGaussian
import DISFact.DimReg.SplitBubble
import DISFact.DimReg.MasslessBubbleProof
import DISFact.DimReg.SplitMassless
import DISFact.DimReg.SplitMasslessCore
import DISFact.DimReg.WilsonProof
import DISFact.DimReg.WilsonScalingProof
import DISFact.DimReg.WilsonTranslationProof
import DISFact.DimReg.LebesgueProofIR

/-!
# Chapter 2 — Dimensional regularization: open task statements (P0.M2, P0a.4, P0b, P0.G)

Decision of the project lead (2026-12-06, `NOTES/plan-dimreg-open-tasks.md` §6). The three open
DimReg tasks P0.M2 `masslessBubble` (#37), P0a.4 `radialDimReg_eq_lebesgue` (#38) and P0b
`radialDimReg_wilsonAxioms` (#39) are moved here, statements unchanged, from `MasterIntegrals.lean`
and `WilsonAxioms.lean`. Those files sit upstream of the split-continuation machinery
(`SplitDR`, `SplitLebesgue`, `SplitHardLoop`), so the proofs could not use it there.

The frozen prerequisite statements [P0.G1]–[P0.G4a] (issues #43–#46) are stated here too:
goodness ([P0.S12a] `SplitGood`) of every generator of `radialDimReg.admissible`. With them,
[P0.S14a] gives P0b `linear`.

* [P0.G1] Gaussians (#43); [P0.G2], [P0.G2a] massive propagator products, any powers (#44);
* [P0.G3] the massless bubble for `Re a, Re b > 0` (#45);
* [P0.G4], [P0.G4a] every propagator product, massless included, any powers (#46).
-/

namespace DISFact

open Complex MeasureTheory Set Filter Topology

namespace DR

/-! ### Frozen prerequisites (project lead, 2026-12-06) -/

/-- **[P0.G1] Gaussian generators are good** (#43). For every `r`, `c > 0` and `q`, the
translated, rescaled Gaussian `e^{−c²(‖v+q‖² + ρ²)}` is good and its regulated value is
`c^{−s} π^{s/2}` for every `s` (`splitDR` is in normal form and the right side is entire). With
`c = 1`, `q = 0` this is P0b `normalization`. -/
theorem splitGood_gaussian (r : ℕ) {c : ℝ} (hc : 0 < c) (q : EuclideanSpace ℝ (Fin r)) :
    SplitGood r (translate (rescale (gaussian r) c) q) ∧
      splitDR r (translate (rescale (gaussian r) c) q) =
        fun s => (c : ℂ) ^ (-s) * (Real.pi : ℂ) ^ (s / 2) :=
  splitGood_gaussian_of_ball_full r hc q

/-- **[P0.G2] Massive complex-mass generators are good** (#44). If every mass `μᵢ` is in
`lowerSlit` (`complexMassDomain ∖ {0}`), then for all powers `bᵢ ∈ ℂ`, `c > 0` and `q` the
translated, rescaled product `∏ᵢ (‖v + pᵢ‖² + ρ² + μᵢ)^{−bᵢ}` is good. Route: reduce powers with
`Re bᵢ ≤ 0` by `Bᵢ^{−bᵢ} = Bᵢ^N Bᵢ^{−bᵢ−N}` to [P0.Ha] `splitGood_hardLoop`. -/
theorem splitGood_propagatorProductC_massive (r : ℕ)
    (l : List (EuclideanSpace ℝ (Fin r) × ℂ × ℂ)) (hl : ∀ t ∈ l, t.2.1 ∈ lowerSlit)
    {c : ℝ} (hc : 0 < c) (q : EuclideanSpace ℝ (Fin r)) :
    SplitGood r (translate (rescale (propagatorProductC r l) c) q) :=
  splitGood_translate_rescale_propagatorProductC_lowerSlit l hl hc q

/-- **[P0.G2a] Massive real-mass generators are good** (#44): `Mᵢ > 0`, any `bᵢ ∈ ℂ`
(the case `μᵢ = Mᵢ²` of [P0.G2], via [P0.E1.1]). -/
theorem splitGood_propagatorProduct_massive (r : ℕ)
    (l : List (EuclideanSpace ℝ (Fin r) × ℝ × ℂ)) (hl : ∀ t ∈ l, 0 < t.2.1)
    {c : ℝ} (hc : 0 < c) (q : EuclideanSpace ℝ (Fin r)) :
    SplitGood r (translate (rescale (propagatorProduct r l) c) q) := by
  rw [← propagatorProductC_ofReal_sq]
  refine splitGood_translate_rescale_propagatorProductC_lowerSlit _ ?_ hc q
  simp only [List.mem_map]
  rintro _ ⟨t, ht, rfl⟩
  exact ofReal_sq_mem_lowerSlit (hl t ht)

/-- **[P0.G3] Massless bubble, convergent-strip case** (#45). For `Re a, Re b > 0` and
`p ≠ 0` (one parallel dimension) the massless bubble integrand is good and its regulated value is
the textbook formula off a discrete set. Route: full integral on the strip
`max(2Re a, 2Re b) < Re s < 2Re(a+b)` (Feynman parameters, Beta integral); UV piece continued to
all of ℂ by an integration-by-parts recurrence in the power; IR piece = full − UV, matched by the
identity theorem (`NOTES/plan-dimreg-open-tasks.md` §T3; helpers in `SplitBubbleLine.lean` and
`SplitBubble.lean`). -/
theorem splitGood_masslessBubble {a b : ℂ} (ha : 0 < a.re) (hb : 0 < b.re)
    (p : EuclideanSpace ℝ (Fin 1)) (hp : p ≠ 0) :
    SplitGood 1 (propagatorProduct 1 [(0, 0, a), (p, 0, b)]) ∧
      splitDR 1 (propagatorProduct 1 [(0, 0, a), (p, 0, b)]) =ᶠ[codiscrete ℂ] fun s =>
        (Real.pi : ℂ) ^ (s / 2) * ((‖p‖ ^ 2 : ℝ) : ℂ) ^ (s / 2 - a - b) *
          (Gamma (a + b - s / 2) * Gamma (s / 2 - a) * Gamma (s / 2 - b)) /
          (Gamma a * Gamma b * Gamma (s - a - b)) := by
  exact splitGood_masslessBubble_aux ha hb p hp

/-- **[P0.G4] Every complex-mass generator is good** (#46). For masses in
`complexMassDomain` (so `μᵢ = 0` is allowed), any powers `bᵢ ∈ ℂ`, `c > 0` and `q`, the
translated, rescaled product `∏ᵢ (‖v + pᵢ‖² + ρ² + μᵢ)^{−bᵢ}` is good. Route
(`NOTES/plan-dimreg-open-tasks.md` §T4): massive lines are absorbed as in [P0.G2], which reduces
the claim to the massless hard loop [P0.G4.d1]; that core [P0.G4.h100] is proved by induction on
the number of lines, merging lines massless at the same point, and then continuing the pieces
separately (IR balls around each massless point `−pᵢ`, an entire remainder, the UV region outside
a large ball) by radial integration-by-parts recurrences (helpers in `SplitMassless*.lean`,
`SplitIR*.lean`, `SplitUVFamily.lean`, `SplitPieces.lean`). -/
theorem splitGood_propagatorProductC (r : ℕ)
    (l : List (EuclideanSpace ℝ (Fin r) × ℂ × ℂ)) (hl : ∀ t ∈ l, t.2.1 ∈ complexMassDomain)
    {c : ℝ} (hc : 0 < c) (q : EuclideanSpace ℝ (Fin r)) :
    SplitGood r (translate (rescale (propagatorProductC r l) c) q) :=
  splitGood_translate_rescale_propagatorProductC_of_core (fun hr => masslessHardLoopGood_of_pos hr)
    l hl hc q

/-- **[P0.G4a] Every real-mass generator is good** (#46): any real masses `Mᵢ` (the line uses
`Mᵢ²`, so no sign condition is needed; the hypothesis `0 ≤ Mᵢ` of the 2026-12-06 freeze was dropped
as unused, project lead 2026-12-07), any `bᵢ ∈ ℂ`. -/
theorem splitGood_propagatorProduct (r : ℕ)
    (l : List (EuclideanSpace ℝ (Fin r) × ℝ × ℂ))
    {c : ℝ} (hc : 0 < c) (q : EuclideanSpace ℝ (Fin r)) :
    SplitGood r (translate (rescale (propagatorProduct r l) c) q) :=
  splitGood_translate_rescale_propagatorProduct_of_core (fun hr => masslessHardLoopGood_of_pos hr)
    l hc q

/-! ### The open tasks (moved here unchanged, 2026-12-06) -/

/-- **[P0.M2] (TODO) Massless bubble:** for an external momentum `p ≠ 0` (one parallel dimension),
`∫ dˢk (k²)^{−a} ((k+p)²)^{−b}
  = π^{s/2} (p²)^{s/2−a−b} Γ(a+b−s/2) Γ(s/2−a) Γ(s/2−b) / (Γ(a) Γ(b) Γ(s−a−b))`. -/
theorem masslessBubble (a b : ℂ) (p : EuclideanSpace ℝ (Fin 1)) (hp : p ≠ 0) :
    (fun s => radialDimReg.integral s 1 (propagatorProduct 1 [(0, 0, a), (p, 0, b)]))
      =ᶠ[codiscrete ℂ] fun s =>
        (Real.pi : ℂ) ^ (s / 2) * ((‖p‖ ^ 2 : ℝ) : ℂ) ^ (s / 2 - a - b) *
          (Gamma (a + b - s / 2) * Gamma (s / 2 - a) * Gamma (s / 2 - b)) /
          (Gamma a * Gamma b * Gamma (s - a - b)) := by
  by_cases hab : 0 < a.re ∧ 0 < b.re
  · exact masslessBubble_of_re_pos hab.1 hab.2 p hp
  · exact masslessBubble_of_not_re_pos hab p hp

end DR

/-- **[P0b] (TODO) The radial construction obeys Wilson's axioms.** -/
theorem radialDimReg_wilsonAxioms : radialDimReg.WilsonAxioms where
  gaussian_mem := DR.radialDimReg_gaussian_mem
  propagatorProduct_mem := DR.radialDimReg_propagatorProduct_mem
  translate_mem := DR.radialDimReg_translate_mem
  rescale_mem := DR.radialDimReg_rescale_mem
  linear := DR.radialDimReg_linear
  translation := DR.radialDimReg_translation
  scaling := DR.radialDimReg_scaling
  normalization := DR.radialDimReg_normalization
  meromorphic := fun r f _ => DR.radialDimReg_meromorphic r f

/-- **[P0a.4] (TODO) Agreement with Lebesgue integration at integer dimension.** For
`m ≥ 1` extra dimensions, an admissible `f` whose lift `(v, k) ↦ f(v, |k|)` to `ℝ^r × ℝ^m` is
integrable has regulated value in dimension `r + m` equal to the Lebesgue integral. -/
theorem radialDimReg_eq_lebesgue (r m : ℕ) (hm : 1 ≤ m) (f : DRIntegrand r)
    (hf : f ∈ radialDimReg.admissible r)
    (hint : Integrable fun x : EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin m) =>
      f x.1 ‖x.2‖) :
    radialDimReg.integral ((r + m : ℕ) : ℂ) r f =
      ∫ x : EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin m), f x.1 ‖x.2‖ := by
  obtain ⟨⟨R₀, hst⟩, hadm⟩ := DR.splitGood_of_mem_admissible hf
  obtain ⟨σ₁, σ₂, hσ₁, hσ₂, h₁, h₂⟩ := DR.exists_weightedLift_margin hm hf hint
  obtain ⟨G₁, hT⟩ := DR.exists_tailContinues_of_mem_admissible hf R₀
  obtain ⟨σUV, hUV, G₂, hG₂⟩ := DR.exists_continuesPiece_outer hm hf hint hst
  exact DR.radialDimReg_eq_lebesgue_of_tail r m hm hst hadm hσ₁ hσ₂ (by linarith : σ₁ < σ₂)
    (by linarith : σ₁ < σUV) (hT.mono (subset_univ _)) hG₂ h₁ h₂ hint

end DISFact
