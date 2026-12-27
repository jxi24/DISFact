import DISFact.Assembly.UVCancelCatEarsPower
import DISFact.Graphs.RelabelValue

/-!
# [R.15a.3.E.h2x1]–[R.15a.3.E.h2x4] Cuts of the two-flavour cat's-ears tree (S9, B67)

The two-flavour cat's-ears forward graph `(catEarsFG f g).g` ([R.15a.3.E.h2v2]) has exactly two DIS
cuts: the target on the left and one photon vertex on each side, `![t, t, f]` (the graph
`catEarsFG f g` itself) and `![t, f, t]`. The second cut is the relabelling of `catEarsFG g f` by the
vertex swap `1 ↔ 2` and the half-edge swap of the two chains (cut-swap identity). So the tree value
[R.15a.3.E.h2v7] is the integral of the sum of the two cut integrands.
-/

namespace DISFact.CtGraphs

open DISFact.GE MeasureTheory

variable {nf : ℕ}

/-- **[R.15a.3.E.h2x1a]** The vertex swap `1 ↔ 2` of the cat's ears (an involution). -/
def catEarsSwapV : Equiv.Perm (Fin 3) := ⟨![0, 2, 1], ![0, 2, 1], by decide, by decide⟩

/-- **[R.15a.3.E.h2x1b]** The half-edge swap of the two chains of the cat's ears, `0 ↔ 2`, `1 ↔ 3`,
`4 ↔ 6`, `5 ↔ 7` (an involution). -/
def catEarsSwapH : Equiv.Perm (Fin 8) :=
  ⟨![2, 3, 0, 1, 6, 7, 4, 5], ![2, 3, 0, 1, 6, 7, 4, 5], by decide, by decide⟩

/-- **[R.15a.3.E.h2x1] Cut-swap identity:** the cut `![t, f, t]` of the two-flavour cat's ears
`(catEarsFG f g).g` is `catEarsFG g f` relabelled by the vertex swap `1 ↔ 2` and the half-edge
swaps `0 ↔ 2`, `1 ↔ 3`, `4 ↔ 6`, `5 ↔ 7` ([R.15a.3.E.h2x1a], [R.15a.3.E.h2x1b]). -/
theorem catEarsFG_cut_swap (f g : Fin nf) :
    (⟨(catEarsFG f g).g, ![true, false, true]⟩ : CutGraph nf) =
      (catEarsFG g f).relabel catEarsSwapV catEarsSwapH := by
  unfold CutGraph.relabel catEarsFG
  dsimp only
  congr 1
  · congr 1
    · funext h; fin_cases h <;> rfl
    · funext v; fin_cases v <;> rfl
    · funext h; fin_cases h <;> rfl
    · funext h; fin_cases h <;> rfl
  · funext v; fin_cases v <;> rfl

/-- **[R.15a.3.E.h2x2]** The cut `![t, f, t]` of the two-flavour cat's-ears forward graph is a DIS
cut graph with `gPower = 0` (photon vertex `2` left of the cut, `1` right). -/
theorem catEarsFG_cut_swap_mem_disGraphs (f g : Fin nf) :
    (⟨(catEarsFG f g).g, ![true, false, true]⟩ : CutGraph nf) ∈ disGraphs nf 0 := by
  simp only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  refine ⟨?_, by simp [FGraph.gPower, Fin.sum_univ_three, VertexKind.gPower]⟩
  exact
  { wf := (catEarsFG_mem_disGraphs f g |> fun h => by
      simp only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at h
      exact h.1.wf)
    one_target := Finset.card_eq_one.mpr ⟨0, by
      ext v; fin_cases v <;> simp [CutGraph.verticesOfKind]⟩
    currents := ⟨g, f, 2, 1, by simp, rfl, rfl, rfl, rfl, by
      intro u f'' hu; fin_cases u <;> simp_all [VertexKind.photonFlavor]⟩
    no_eikonal := by intro v; fin_cases v <;> simp
    no_pdfOp := by intro v a; fin_cases v <;> simp
    cut_ok := by intro h _; fin_cases h <;> trivial
    target_side := by intro v hv; fin_cases v <;> simp_all
    target_cut := by
      intro v hv s; fin_cases v <;> simp at hv
      cases s; exacts [⟨0, rfl, rfl⟩, ⟨2, rfl, rfl⟩]
    no_target_leg := CutGraph.noTargetLegCorrection_of_forall _ fun v hv => by
      fin_cases v <;> simp [CutGraph.LegVertexOK] at hv
    photon_reach := by
      intro v hv; fin_cases v
      · simp at hv
      · exact ⟨1, f, rfl, .refl⟩
      · exact ⟨2, g, rfl, .refl⟩ }

/-- **[R.15a.3.E.h2x3] The DIS cuts of the two-flavour cat's ears** are `![t, t, f]` and
`![t, f, t]` (target left of the cut, one photon vertex on each side). -/
theorem cutsOf_catEarsFG (f g : Fin nf) :
    cutsOf nf 0 (catEarsFG f g).g = {![true, true, false], ![true, false, true]} := by
  ext s
  simp only [cutsOf, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton]
  constructor
  · intro hs
    simp only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hs
    obtain ⟨hD, -⟩ := hs
    have h0 : s 0 = true := hD.target_side 0 rfl
    obtain ⟨f₁, f₂, v, w, hvw, hv, hw, hsv, hsw, -⟩ := hD.currents
    have hs' : s = ![s 0, s 1, s 2] := by funext i; fin_cases i <;> rfl
    rw [hs']
    fin_cases v <;> fin_cases w <;> simp at hv hw hvw hsv hsw <;> simp [h0, hsv, hsw]
  · rintro (rfl | rfl)
    · exact catEarsFG_mem_disGraphs f g
    · exact catEarsFG_cut_swap_mem_disGraphs f g

/-- **[R.15a.3.E.h2x4] The two-flavour tree value as two cut integrals:** [R.15a.3.E.h2v7] is the
integral of the sum of the integrands [G.35] of the cuts `![t, t, f]` and `![t, f, t]`. -/
theorem catEarsTreeValueFG_eq_two_cuts (th : QCDTheory) (ct : CounterTerms th.nf)
    (T : TargetSubgraph th.nf) (f g : Fin th.nf) (i : StructFn) (x Q μr : ℝ) :
    catEarsTreeValueFG th ct T f g i x Q μr =
      ∫ ℓ, (disIntegrand th ct T ⟨(catEarsFG f g).g, ![true, true, false]⟩ i x Q μr ℓ +
          disIntegrand th ct T ⟨(catEarsFG f g).g, ![true, false, true]⟩ i x Q μr ℓ)
        ∂fwdMeasure (catEarsFG f g).g := by
  have hne : (![true, true, false] : Fin 3 → Bool) ≠ ![true, false, true] := fun h => by
    simpa using congrFun h 1
  unfold catEarsTreeValueFG sumCuts
  rw [cutsOf_catEarsFG]
  exact integral_congr_ae (Filter.Eventually.of_forall fun ℓ => Finset.sum_pair hne)

end DISFact.CtGraphs
