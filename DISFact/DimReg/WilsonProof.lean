import DISFact.DimReg.SplitGaussian
import DISFact.DimReg.SplitMassless
import DISFact.DimReg.SplitMasslessCore
import DISFact.DimReg.WilsonScaling

/-!
# Chapter 2 — Dimensional regularization: helpers for P0b (`radialDimReg` obeys Wilson's axioms)

Field-by-field lemmas for [P0b] `radialDimReg_wilsonAxioms` (`OpenTasks.lean`), following
`NOTES/plan-dimreg-open-tasks.md` §T5: membership of the Gaussian and the propagator products,
closure of the admissible class under translation and rescaling, linearity (via [P0.S14a] and the
goodness of every generator), normalization (from the Gaussian value) and meromorphy (normal form).
-/

namespace DISFact

open Complex MeasureTheory Set Filter Topology

namespace DR

/-- **[P0b.1] The generator set of `radialDimReg.admissible`.** -/
def wilsonGen (r : ℕ) : Set (DRIntegrand r) :=
  {f | ∃ (c : ℝ) (p : EuclideanSpace ℝ (Fin r)), 0 < c ∧
      (f = DR.translate (DR.rescale (DR.gaussian r) c) p ∨
       ∃ l : List (EuclideanSpace ℝ (Fin r) × ℝ × ℂ), (∀ t ∈ l, 0 ≤ t.2.1) ∧
         f = DR.translate (DR.rescale (DR.propagatorProduct r l) c) p ∨
       ∃ l : List (EuclideanSpace ℝ (Fin r) × ℂ × ℂ), (∀ t ∈ l, t.2.1 ∈ DR.complexMassDomain) ∧
         f = DR.translate (DR.rescale (DR.propagatorProductC r l) c) p)}

/-- **[P0b.2]** The admissible class is the span of `wilsonGen`. -/
theorem radialDimReg_admissible_eq (r : ℕ) :
    radialDimReg.admissible r = Submodule.span ℂ (wilsonGen r) := rfl

/-- **[P0b.3]** Translating by `0` and rescaling by `1` change nothing. -/
theorem translate_rescale_one_zero {r : ℕ} (f : DRIntegrand r) :
    translate (rescale f 1) 0 = f := by
  funext v ρ; simp [translate, rescale]

/-- **[P0b.4]** Translation composes additively. -/
theorem translate_translate {r : ℕ} (f : DRIntegrand r) (q p : EuclideanSpace ℝ (Fin r)) :
    translate (translate f q) p = translate f (p + q) := by
  funext v ρ; simp [translate, add_assoc]

/-- **[P0b.5]** Rescaling a translated rescaled integrand. -/
theorem rescale_translate_rescale {r : ℕ} (f : DRIntegrand r) {c c' : ℝ} (hc' : 0 < c')
    (q : EuclideanSpace ℝ (Fin r)) :
    rescale (translate (rescale f c) q) c' = translate (rescale f (c * c')) (c'⁻¹ • q) := by
  funext v ρ
  simp only [rescale, translate]
  congr 1
  · have e2 : c * c' * c'⁻¹ = c := by field_simp
    rw [smul_add, smul_add, smul_smul, smul_smul, e2]
  · ring

/-- **[P0b.6]** Translation as a `ℂ`-linear map. -/
def translateL (r : ℕ) (p : EuclideanSpace ℝ (Fin r)) : DRIntegrand r →ₗ[ℂ] DRIntegrand r where
  toFun f := translate f p
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- **[P0b.7]** Rescaling as a `ℂ`-linear map. -/
def rescaleL (r : ℕ) (c : ℝ) : DRIntegrand r →ₗ[ℂ] DRIntegrand r where
  toFun f := rescale f c
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- **[P0b.8]** A linear map sending generators to generators preserves the admissible class. -/
theorem map_mem_admissible {r : ℕ} (T : DRIntegrand r →ₗ[ℂ] DRIntegrand r)
    (hT : ∀ g ∈ wilsonGen r, T g ∈ wilsonGen r) {f : DRIntegrand r}
    (hf : f ∈ radialDimReg.admissible r) : T f ∈ radialDimReg.admissible r := by
  have hle : Submodule.span ℂ (wilsonGen r) ≤ (Submodule.span ℂ (wilsonGen r)).comap T :=
    Submodule.span_le.mpr fun g hg => Submodule.subset_span (hT g hg)
  exact hle hf

/-- **[P0b.9] Generators are closed under translation.** -/
theorem translate_mem_wilsonGen {r : ℕ} {g : DRIntegrand r} (hg : g ∈ wilsonGen r)
    (p : EuclideanSpace ℝ (Fin r)) : translate g p ∈ wilsonGen r := by
  obtain ⟨c, q, hc, h⟩ := hg
  refine ⟨c, p + q, hc, ?_⟩
  rcases h with rfl | ⟨l, ⟨hl, rfl⟩ | ⟨l', hl', rfl⟩⟩
  · exact Or.inl (translate_translate _ _ _)
  · exact Or.inr ⟨l, Or.inl ⟨hl, translate_translate _ _ _⟩⟩
  · exact Or.inr ⟨l, Or.inr ⟨l', hl', translate_translate _ _ _⟩⟩

/-- **[P0b.10] Generators are closed under rescaling by `c' > 0`.** -/
theorem rescale_mem_wilsonGen {r : ℕ} {g : DRIntegrand r} (hg : g ∈ wilsonGen r) {c' : ℝ}
    (hc' : 0 < c') : rescale g c' ∈ wilsonGen r := by
  obtain ⟨c, q, hc, h⟩ := hg
  refine ⟨c * c', c'⁻¹ • q, mul_pos hc hc', ?_⟩
  rcases h with rfl | ⟨l, ⟨hl, rfl⟩ | ⟨l', hl', rfl⟩⟩
  · exact Or.inl (rescale_translate_rescale _ hc' _)
  · exact Or.inr ⟨l, Or.inl ⟨hl, rescale_translate_rescale _ hc' _⟩⟩
  · exact Or.inr ⟨l, Or.inr ⟨l', hl', rescale_translate_rescale _ hc' _⟩⟩

/-- **[P0b.11] Every generator is good** ([P0.G1], [P0.G4], [P0.G4a]). -/
theorem splitGood_of_mem_wilsonGen {r : ℕ} {g : DRIntegrand r} (hg : g ∈ wilsonGen r) :
    SplitGood r g := by
  obtain ⟨c, q, hc, h⟩ := hg
  rcases h with rfl | ⟨l, ⟨-, rfl⟩ | ⟨l', hl', rfl⟩⟩
  · exact (splitGood_gaussian_of_ball_full r hc q).1
  · exact splitGood_translate_rescale_propagatorProduct_of_core
      (fun hr => masslessHardLoopGood_of_pos hr) l hc q
  · exact splitGood_translate_rescale_propagatorProductC_of_core
      (fun hr => masslessHardLoopGood_of_pos hr) l' hl' hc q

/-- **[P0b.12] Every admissible integrand is good.** -/
theorem splitGood_of_mem_admissible {r : ℕ} {f : DRIntegrand r}
    (hf : f ∈ radialDimReg.admissible r) : SplitGood r f :=
  (Submodule.span_le.mpr fun _ hg => splitGood_of_mem_wilsonGen hg :
    Submodule.span ℂ (wilsonGen r) ≤ goodSubmodule r) hf

/-- **[P0b.13]** The Gaussian is admissible. -/
theorem radialDimReg_gaussian_mem (r : ℕ) : gaussian r ∈ radialDimReg.admissible r :=
  Submodule.subset_span ⟨1, 0, one_pos, Or.inl (translate_rescale_one_zero _).symm⟩

/-- **[P0b.14]** Propagator products with masses `≥ 0` are admissible. -/
theorem radialDimReg_propagatorProduct_mem (r : ℕ) (l : List (EuclideanSpace ℝ (Fin r) × ℝ × ℂ))
    (hl : ∀ t ∈ l, 0 ≤ t.2.1) : propagatorProduct r l ∈ radialDimReg.admissible r :=
  Submodule.subset_span
    ⟨1, 0, one_pos, Or.inr ⟨l, Or.inl ⟨hl, (translate_rescale_one_zero _).symm⟩⟩⟩

/-- **[P0b.15]** The admissible class is closed under translation. -/
theorem radialDimReg_translate_mem (r : ℕ) (f : DRIntegrand r) (p : EuclideanSpace ℝ (Fin r))
    (hf : f ∈ radialDimReg.admissible r) : translate f p ∈ radialDimReg.admissible r :=
  map_mem_admissible (translateL r p) (fun _ hg => translate_mem_wilsonGen hg p) hf

/-- **[P0b.16]** The admissible class is closed under rescaling by `c > 0`. -/
theorem radialDimReg_rescale_mem (r : ℕ) (f : DRIntegrand r) (c : ℝ) (hc : 0 < c)
    (hf : f ∈ radialDimReg.admissible r) : rescale f c ∈ radialDimReg.admissible r :=
  map_mem_admissible (rescaleL r c) (fun _ hg => rescale_mem_wilsonGen hg hc) hf

/-- **[P0b.17]** Linearity of `radialDimReg` on the admissible class. -/
theorem radialDimReg_linear (r : ℕ) (f g : DRIntegrand r) (c : ℂ)
    (hf : f ∈ radialDimReg.admissible r) (hg : g ∈ radialDimReg.admissible r) :
    (fun s => radialDimReg.integral s r (c • f + g)) =ᶠ[codiscrete ℂ]
      fun s => c * radialDimReg.integral s r f + radialDimReg.integral s r g :=
  radialDimReg_linear_of_good (splitGood_of_mem_admissible hf) (splitGood_of_mem_admissible hg) c

/-- **[P0b.18]** Normalization `∫ e^{−k²} = π^{s/2}` (from [P0.G1] with `c = 1`, `q = 0`). -/
theorem radialDimReg_normalization (r : ℕ) :
    (fun s => radialDimReg.integral s r (gaussian r)) =ᶠ[codiscrete ℂ]
      fun s => (Real.pi : ℂ) ^ (s / 2) := by
  have h := (splitGood_gaussian_of_ball_full r one_pos (0 : EuclideanSpace ℝ (Fin r))).2
  rw [translate_rescale_one_zero] at h
  refine Eventually.of_forall fun s => ?_
  change splitDR r (gaussian r) s = _
  rw [h]
  simp

/-- **[P0b.19]** Regulated values are meromorphic (`splitDR` is in normal form). -/
theorem radialDimReg_meromorphic (r : ℕ) (f : DRIntegrand r) :
    MeromorphicOn (fun s => radialDimReg.integral s r f) univ :=
  (meromorphicNFOn_splitDR r f).meromorphicOn

end DR

end DISFact
