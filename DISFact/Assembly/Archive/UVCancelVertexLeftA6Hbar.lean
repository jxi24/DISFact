import DISFact.Assembly.Archive.UVCancelVertexLeftA6
import DISFact.Assembly.UVCancelVertexLeftA6Res

/-!
# [R.15a.3.p3.h5zz53] `vertexLeft_hbar` without `hk`, `hi`

Split off `UVCancelVertexLeftA6Res.lean`, which keeps the generic two-pole lemmas.

**Archived 2026-12-23** (B99 A-4d): only about the old values in `(l⁺, l_T)` (`uvBarInputPlus` [R.15a.3.p2.v88b]), no longer the evaluator's.
-/

open Filter Topology Polynomial MeasureTheory

namespace DISFact

section HkHi

variable {th : QCDTheory}

/-- **[R.15a.3.p3.h5zz53] `hk` of `vertexLeft_hbar`:** every approximated term of a base term `b`
(routing `= b.route`) has `hardPlus = some 0`: `hardPlus` is `targetLoop b` (inherited,
[RG.11.d13c]), the single cut line `7` gives `(solveLoops b).head?`, and `solveLoops b = [0]`
([R.15a.3.p3.h5zz37]). -/
theorem vertexLeft_hardPlus_approx (f : Fin th.nf) {b t₁ : GE.Term (CtGraphs.vertexLeft f)}
    {A : Finset (Fin (CtGraphs.vertexLeft f).g.nV)}
    (hR : GE.routing (CtGraphs.vertexLeft f) = some b.route) (h₁ : t₁ ∈ (approxTerm A b).support) :
    t₁.hardPlus = some ⟨0, by simp [FGraph.loops]⟩ := by
  obtain ⟨-, hc0, hc1⟩ := vertexLeft_routing_eq f hR
  rw [(approxTerm_support_fields _ b t₁ h₁).2.1, targetLoop, GE.vertexLeft_solveLoops f b hc0 hc1]
  simp [GE.vertexLeft_cutReps f]

/-- **[R.15a.3.p3.h5zz53] `hi` of `vertexLeft_hbar`:** the hard cut [GE.E14n] of `t₁` for loop `0`
exists: the only cut line is `7` (`cutReps = [7]`) and its loop-`0` plus coefficient is `−1 ≠ 0`. -/
theorem vertexLeft_hardCut_approx (f : Fin th.nf) {b t₁ : GE.Term (CtGraphs.vertexLeft f)}
    (hR : GE.routing (CtGraphs.vertexLeft f) = some b.route) (hl : ∀ h, b.lsub h = GE.MomSub.id _)
    (h₁ : t₁ ∈ (approxTerm {0, 3} b).support) :
    ∃ i, GE.hardCut t₁ ⟨0, by simp [FGraph.loops]⟩ = some i := by
  obtain ⟨-, hc0, hc1⟩ := vertexLeft_routing_eq f hR
  have hp := vertexLeft_plusCoeff_seven f b hc0 hc1 hl t₁ h₁
  simp only [GE.hardCut]
  generalize hL : GE.cutReps (Γ := CtGraphs.vertexLeft f) = L
  rw [GE.vertexLeft_cutReps f] at hL
  subst hL
  simp [List.finRange_succ, hp]

/-- **[R.15a.3.p3.h5zz53] `vertexLeft_hbar` without `hk`, `hi`** (discharged by
`vertexLeft_hardPlus_approx`, `vertexLeft_hardCut_approx`); only `hgood` (A6) remains. -/
theorem vertexLeft_hbar' (f : Fin th.nf) {b t₀ t₁ t₂ : GE.Term (CtGraphs.vertexLeft f)}
    (hR : GE.routing (CtGraphs.vertexLeft f) = some b.route) (hl : ∀ h, b.lsub h = GE.MomSub.id _)
    (h₀ : t₀ ∈ (approxTerm {0} b).support) (h₁ : t₁ ∈ (approxTerm {0, 3} b).support)
    (h₂ : t₂ ∈ (approxTerm {0, 3} t₀).support)
    (hgood : ∀ bb lp, (∀ w, (w = t₁ ∨ w = t₂) → ∀ (tt : ℝ) (m : GE.FreeLoop t₁ → ℝ),
        (w.factorTerm.propMom 4 (vertexLeftFrameL f t₁ bb lp tt m)).plus ≠ 0 ∧
        (w.factorTerm.propMom 2 (vertexLeftFrameL f t₁ bb lp tt m)).plus ≠ 0 ∧
        (w.factorTerm.propMom 2 (vertexLeftFrameL f t₁ bb lp tt m)).plus +
          (w.factorTerm.propMom 4 (vertexLeftFrameL f t₁ bb lp tt m)).plus ≠ 0 ∧
        ∀ (dir : Fin (CtGraphs.vertexLeft f).g.loops → ℤ) (lsq : ℝ) (e : Bool),
          GE.sqD w.factorTerm ⟨dir, vertexLeftFrameL f t₁ bb lp tt m, lsq, e⟩ 5 ≠ 0) →
      ∃ L A : ℂ → ℂ,
        (∀ ε, Tendsto (GE.uvBarInputPlus t₁ (⟨1, by simp [FGraph.loops]⟩ : Fin (CtGraphs.vertexLeft f).g.loops) (GE.withHard (⟨1, by simp [FGraph.loops]⟩ : Fin (CtGraphs.vertexLeft f).g.loops) bb lp 0) ε) atTop (𝓝 (L ε))) ∧
        (∀ ε, Tendsto (fun s : ℝ => (s : ℂ) * (GE.uvBarInputPlus t₁ (⟨1, by simp [FGraph.loops]⟩ : Fin (CtGraphs.vertexLeft f).g.loops) (GE.withHard (⟨1, by simp [FGraph.loops]⟩ : Fin (CtGraphs.vertexLeft f).g.loops) bb lp 0) ε s - L ε))
          atTop (𝓝 (A ε))) ∧
        ∀ ε, Tendsto (fun s : ℝ => (s : ℂ) * (GE.uvBarInputPlus t₁ (⟨1, by simp [FGraph.loops]⟩ : Fin (CtGraphs.vertexLeft f).g.loops) (GE.withHard (⟨1, by simp [FGraph.loops]⟩ : Fin (CtGraphs.vertexLeft f).g.loops) bb lp 0) ε s -
          GE.uvBarInputPlus t₂ (⟨1, by simp [FGraph.loops]⟩ : Fin (CtGraphs.vertexLeft f).g.loops) (GE.withHard (⟨1, by simp [FGraph.loops]⟩ : Fin (CtGraphs.vertexLeft f).g.loops) bb lp 0) ε s)) atTop (𝓝 0)) :
    ∀ᵐ bb ∂(GE.pinMeasure fun k : {k // k ≠ (⟨1, by simp [FGraph.loops]⟩ : Fin (CtGraphs.vertexLeft f).g.loops)} => GE.pinPlus t₁ k.1), ∀ᵐ lp : ℝ,
      ∃ L A : ℂ → ℂ,
        (∀ ε, Tendsto (GE.uvBarInputPlus t₁ (⟨1, by simp [FGraph.loops]⟩ : Fin (CtGraphs.vertexLeft f).g.loops) (GE.withHard (⟨1, by simp [FGraph.loops]⟩ : Fin (CtGraphs.vertexLeft f).g.loops) bb lp 0) ε) atTop (𝓝 (L ε))) ∧
        (∀ ε, Tendsto (fun s : ℝ => (s : ℂ) * (GE.uvBarInputPlus t₁ (⟨1, by simp [FGraph.loops]⟩ : Fin (CtGraphs.vertexLeft f).g.loops) (GE.withHard (⟨1, by simp [FGraph.loops]⟩ : Fin (CtGraphs.vertexLeft f).g.loops) bb lp 0) ε s - L ε))
          atTop (𝓝 (A ε))) ∧
        ∀ ε, Tendsto (fun s : ℝ => (s : ℂ) * (GE.uvBarInputPlus t₁ (⟨1, by simp [FGraph.loops]⟩ : Fin (CtGraphs.vertexLeft f).g.loops) (GE.withHard (⟨1, by simp [FGraph.loops]⟩ : Fin (CtGraphs.vertexLeft f).g.loops) bb lp 0) ε s -
          GE.uvBarInputPlus t₂ (⟨1, by simp [FGraph.loops]⟩ : Fin (CtGraphs.vertexLeft f).g.loops) (GE.withHard (⟨1, by simp [FGraph.loops]⟩ : Fin (CtGraphs.vertexLeft f).g.loops) bb lp 0) ε s)) atTop (𝓝 0) := by
  obtain ⟨i, hi⟩ := vertexLeft_hardCut_approx f hR hl h₁
  exact vertexLeft_hbar f hR hl h₀ h₁ h₂ (vertexLeft_hardPlus_approx f hR h₁) hi hgood

end HkHi

end DISFact
