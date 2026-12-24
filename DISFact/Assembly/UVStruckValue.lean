import DISFact.Assembly.UVStruckFour

/-!
# [R.15a.3.p3.s59] The pole of the virtual cuts of the struck line in terms of the Born values (B95)

For all four graphs `struckUVValueD b − struckUVValueD (T₀ b) = P̃(ε)/ε · (−½) · vtxResidue` near `ε = 0`: minus one half of
the vertex residue [R.15a.3.p2.v184] per side.
-/

namespace DISFact

open CtGraphs GE MeasureTheory Filter
open scoped Topology

variable {th : QCDTheory}

/-- **[R.15a.3.p3.s59]** The value from an input in Born form, for any graph and flow `a`. -/
theorem StruckInput.value_born {Γ : CutGraph th.nf} {ct : CounterTerms th.nf} {T : TargetSubgraph th.nf} {f : Fin th.nf}
    {i : StructFn} {x Q μr : ℝ} (a : Bool) {b b₀ : Term Γ} {o u : Fin Γ.g.loops} (hne : o ≠ u)
    (two : ∀ j, j = u ∨ j = o) {s : ℝ} (hs : s = 1 ∨ s = -1)
    (h : StruckInput b b₀ u (-(16 * (Real.pi : ℂ) ^ 3 * ((disKin th ct T i x Q μr).charge f : ℂ) ^ 2))
      (fun z => struckTree a (disKin th ct T i x Q μr) f s (z ⟨o, hne⟩))
      (fun z => struckTreeHard a T (factorKin (disKin th ct T i x Q μr)) f s (z ⟨o, hne⟩)))
    (hg : Γ.g.gPower = 2) (hhas : hasCt (Γ := Γ) = false) (hb : b.kin = disKin th ct T i x Q μr) (hk : b₀.kin = b.kin)
    (hξ : th.gaugeParam = 1) (hμ : 0 < μr) {k : UVKind} (hu : b.uvSub = [⟨u, k⟩]) (hu₀ : b₀.uvSub = [⟨u, k⟩]) :
    ∀ᶠ ε in 𝓝[≠] (0 : ℂ), struckUVValueD radialDimReg b ε - struckUVValueD radialDimReg b₀ ε =
      CatEarsResidue.poleFactor ε / ε * (-(1 / 2) * vtxResidue ct T a f i x Q μr) := by
  have hv := treeValue_of_forms ct T a f i x Q μr rfl (⟨o, hne⟩ : {k // k ≠ u})
    (fun j => Subtype.ext ((two j.1).resolve_left j.2)) hs rfl
    (B := fun z => struckTree a (disKin th ct T i x Q μr) f s (z ⟨o, hne⟩))
    (B₀ := fun z => struckTreeHard a T (factorKin (disKin th ct T i x Q μr)) f s (z ⟨o, hne⟩))
    (fun _ => rfl) (fun _ => rfl)
  filter_upwards [h.value hg hhas hk (by rw [hb]; exact hξ) (by rw [hb]; rfl) (by rw [hb]; exact hμ) hu hu₀] with ε hε
  rw [hε, ← hv]
  ring

/-- **[R.15a.3.p3.s59] The pole on `selfEnergyCutLeft`**, `ξ = 1`: minus one half of the vertex residue. -/
theorem struckLeft_value (hξ : th.gaugeParam = 1) (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf) (f : Fin th.nf)
    (i : StructFn) (x Q : ℝ) {μr : ℝ} (hμ : 0 < μr) {R : MomentumRouting (selfEnergyCutLeft f)} {o u : Fin (selfEnergyCutLeft f).g.loops}
    (B : StruckBasis R (2 : Fin 12) (6 : Fin 12) u o) (hq : R.qCoeff (7 : Fin 12) = 1) (k : UVKind) :
    let b : Term (selfEnergyCutLeft f) := { Term.base (disKin th ct T i x Q μr) R with uvSub := [⟨u, k⟩] }
    ∀ᶠ ε in 𝓝[≠] (0 : ℂ), struckUVValueD radialDimReg b ε -
        struckUVValueD radialDimReg (pairRegionTerm (Γ := selfEnergyCutLeft f) (.quark 0 1) {(0 : Fin 5)} b) ε =
      CatEarsResidue.poleFactor ε / ε * (-(1 / 2) * vtxResidue ct T true f i x Q μr) := by
  intro b
  have hs : (R.loopCoeff (7 : Fin 12) o : ℝ) = 1 ∨ (R.loopCoeff (7 : Fin 12) o : ℝ) = -1 := by
    rcases (struckLeft_lines f b B hq).2.2.co with h | h
    · exact .inl (by rw [show R.loopCoeff (7 : Fin 12) o = 1 from h, Int.cast_one])
    · exact .inr (by rw [show R.loopCoeff (7 : Fin 12) o = -1 from h, Int.cast_neg, Int.cast_one])
  exact (struckLeft_input hξ ct T f i x Q μr B hq [⟨u, k⟩] rfl).value_born true B.ne.symm B.two hs rfl
    (by simp (config := {decide := true}) [hasCt, List.finRange_succ, VertexKind.ctOrder]) rfl rfl hξ hμ rfl rfl

/-- **[R.15a.3.p3.s59] The pole on `selfEnergyCutRight`**, `ξ = 1`: minus one half of the vertex residue. -/
theorem struckRight_value (hξ : th.gaugeParam = 1) (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf) (f : Fin th.nf)
    (i : StructFn) (x Q : ℝ) {μr : ℝ} (hμ : 0 < μr) {R : MomentumRouting (selfEnergyCutRight f)} {o u : Fin (selfEnergyCutRight f).g.loops}
    (B : StruckBasis R (2 : Fin 12) (6 : Fin 12) u o) (hq : R.qCoeff (2 : Fin 12) = 1) (k : UVKind) :
    let b : Term (selfEnergyCutRight f) := { Term.base (disKin th ct T i x Q μr) R with uvSub := [⟨u, k⟩] }
    ∀ᶠ ε in 𝓝[≠] (0 : ℂ), struckUVValueD radialDimReg b ε -
        struckUVValueD radialDimReg (pairRegionTerm (Γ := selfEnergyCutRight f) (.quark 0 1) {(0 : Fin 5)} b) ε =
      CatEarsResidue.poleFactor ε / ε * (-(1 / 2) * vtxResidue ct T true f i x Q μr) := by
  intro b
  have hs : (R.loopCoeff (2 : Fin 12) o : ℝ) = 1 ∨ (R.loopCoeff (2 : Fin 12) o : ℝ) = -1 := by
    rcases (struckRight_lines f b B hq).2.2.co with h | h
    · exact .inl (by rw [show R.loopCoeff (2 : Fin 12) o = 1 from h, Int.cast_one])
    · exact .inr (by rw [show R.loopCoeff (2 : Fin 12) o = -1 from h, Int.cast_neg, Int.cast_one])
  exact (struckRight_input hξ ct T f i x Q μr B hq [⟨u, k⟩] rfl).value_born true B.ne.symm B.two hs rfl
    (by simp (config := {decide := true}) [hasCt, List.finRange_succ, VertexKind.ctOrder]) rfl rfl hξ hμ rfl rfl

/-- **[R.15a.3.p3.s59] The pole on `antiSelfEnergyCutLeft`**, `ξ = 1`: minus one half of the vertex residue. -/
theorem struckAntiLeft_value (hξ : th.gaugeParam = 1) (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf) (f : Fin th.nf)
    (i : StructFn) (x Q : ℝ) {μr : ℝ} (hμ : 0 < μr) {R : MomentumRouting (antiSelfEnergyCutLeft f)} {o u : Fin (antiSelfEnergyCutLeft f).g.loops}
    (B : StruckBasis R (11 : Fin 12) (9 : Fin 12) u o) (hq : R.qCoeff (7 : Fin 12) = 1) (k : UVKind) :
    let b : Term (antiSelfEnergyCutLeft f) := { Term.base (disKin th ct T i x Q μr) R with uvSub := [⟨u, k⟩] }
    ∀ᶠ ε in 𝓝[≠] (0 : ℂ), struckUVValueD radialDimReg b ε -
        struckUVValueD radialDimReg (pairRegionTerm (Γ := antiSelfEnergyCutLeft f) (.quark 0 1) {(0 : Fin 5)} b) ε =
      CatEarsResidue.poleFactor ε / ε * (-(1 / 2) * vtxResidue ct T false f i x Q μr) := by
  intro b
  have hs : (R.loopCoeff (7 : Fin 12) o : ℝ) = 1 ∨ (R.loopCoeff (7 : Fin 12) o : ℝ) = -1 := by
    rcases (struckAntiLeft_lines f b B hq).2.2.co with h | h
    · exact .inl (by rw [show R.loopCoeff (7 : Fin 12) o = 1 from h, Int.cast_one])
    · exact .inr (by rw [show R.loopCoeff (7 : Fin 12) o = -1 from h, Int.cast_neg, Int.cast_one])
  exact (struckAntiLeft_input hξ ct T f i x Q μr B hq [⟨u, k⟩] rfl).value_born false B.ne.symm B.two hs rfl
    (by simp (config := {decide := true}) [hasCt, List.finRange_succ, VertexKind.ctOrder]) rfl rfl hξ hμ rfl rfl

/-- **[R.15a.3.p3.s59] The pole on `antiSelfEnergyCutRight`**, `ξ = 1`: minus one half of the vertex residue. -/
theorem struckAntiRight_value (hξ : th.gaugeParam = 1) (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf) (f : Fin th.nf)
    (i : StructFn) (x Q : ℝ) {μr : ℝ} (hμ : 0 < μr) {R : MomentumRouting (antiSelfEnergyCutRight f)} {o u : Fin (antiSelfEnergyCutRight f).g.loops}
    (B : StruckBasis R (11 : Fin 12) (9 : Fin 12) u o) (hq : R.qCoeff (2 : Fin 12) = 1) (k : UVKind) :
    let b : Term (antiSelfEnergyCutRight f) := { Term.base (disKin th ct T i x Q μr) R with uvSub := [⟨u, k⟩] }
    ∀ᶠ ε in 𝓝[≠] (0 : ℂ), struckUVValueD radialDimReg b ε -
        struckUVValueD radialDimReg (pairRegionTerm (Γ := antiSelfEnergyCutRight f) (.quark 0 1) {(0 : Fin 5)} b) ε =
      CatEarsResidue.poleFactor ε / ε * (-(1 / 2) * vtxResidue ct T false f i x Q μr) := by
  intro b
  have hs : (R.loopCoeff (2 : Fin 12) o : ℝ) = 1 ∨ (R.loopCoeff (2 : Fin 12) o : ℝ) = -1 := by
    rcases (struckAntiRight_lines f b B hq).2.2.co with h | h
    · exact .inl (by rw [show R.loopCoeff (2 : Fin 12) o = 1 from h, Int.cast_one])
    · exact .inr (by rw [show R.loopCoeff (2 : Fin 12) o = -1 from h, Int.cast_neg, Int.cast_one])
  exact (struckAntiRight_input hξ ct T f i x Q μr B hq [⟨u, k⟩] rfl).value_born false B.ne.symm B.two hs rfl
    (by simp (config := {decide := true}) [hasCt, List.finRange_succ, VertexKind.ctOrder]) rfl rfl hξ hμ rfl rfl

end DISFact
