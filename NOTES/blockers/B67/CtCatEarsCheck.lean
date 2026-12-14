import DISFact.Assembly.CtGraphs
import DISFact.Graphs.LowOrderUV
import DISFact.Graphs.MultiChainDExamples

namespace DISFact.CtGraphs

open _root_.DISFact.GE

variable {nf : ℕ}

/-- **[R.15a.3.p2h]** Cat's ears with the left photon vertex replaced by its counterterm. -/
private abbrev ctCatEars (f : Fin nf) : CutGraph nf :=
  { catEars f with g := { (catEars f).g with kind := ![.target, .ctCurrent f 1, .current f] } }

/-- **[R.15a.3.p2h]** The counterterm cat's-ears graph satisfies the DIS constraints. -/
private theorem ctCatEars_mem (f : Fin nf) : ctCatEars f ∈ disGraphs nf 2 := by
  have hd := ((Set.Finite.mem_toFinset _).mp (catEars_mem_disGraphs f)).1
  simp only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  refine ⟨?_, by simp [FGraph.gPower, Fin.sum_univ_three, VertexKind.gPower]⟩
  exact
    { wf :=
        { no_external := hd.wf.no_external
          dual := hd.wf.dual
          no_target_selfloop := by intro h; fin_cases h <;> simp
          signature := by intro v sig hs; fin_cases v <;> cases hs <;> exact .inl rfl
          ct_pos := by
            intro v j hj
            fin_cases v <;> simp [VertexKind.ctOrder] at hj
            omega
          connected := hd.wf.connected }
      one_target := Finset.card_eq_one.mpr ⟨0, by
        ext v; fin_cases v <;> simp [CutGraph.verticesOfKind]⟩
      currents := ⟨f, f, 1, 2, by simp, rfl, rfl, rfl, rfl, by
        intro u f' hu; fin_cases u <;> simp_all⟩
      no_eikonal := by intro v; fin_cases v <;> simp
      no_pdfOp := by intro v a; fin_cases v <;> simp
      cut_ok := by intro h _; fin_cases h <;> trivial
      target_side := by intro v hv; fin_cases v <;> simp_all
      target_cut := by
        intro v hv s
        fin_cases v <;> simp at hv
        cases s; exacts [⟨2, rfl, rfl⟩, ⟨0, rfl, rfl⟩]
      photon_reach := by
        intro v hv
        fin_cases v
        · exact (hv rfl).elim
        · exact ⟨1, f, rfl, .refl⟩
        · exact ⟨2, f, rfl, .refl⟩ }

example (f : Fin nf) : hasCt (Γ := ctCatEars f) = true := by
  simp [hasCt, List.finRange_succ, VertexKind.ctOrder]

example (f : Fin nf) (g : Fin nf) :
    ctCatEars f ∉ labellings (ctCurrentLeft g) ∧
    ctCatEars f ∉ labellings (ctCurrentRight g) ∧
    ctCatEars f ∉ labellings (ctQuarkLeft g) ∧
    ctCatEars f ∉ labellings (ctQuarkRight g) ∧
    ctCatEars f ∉ labellings (antiCtCurrentLeft g) ∧
    ctCatEars f ∉ labellings (antiCtCurrentRight g) ∧
    ctCatEars f ∉ labellings (antiCtQuarkLeft g) ∧
    ctCatEars f ∉ labellings (antiCtQuarkRight g) := by
  classical
  have exclude (Γ₀ : CutGraph nf) (h : Γ₀.g.nV ≠ 3 ∨ Γ₀.g.nH ≠ 8) :
      ctCatEars f ∉ labellings Γ₀ := by
    intro hm
    obtain ⟨⟨σV, σH⟩, -, he⟩ := Finset.mem_image.mp hm
    exact h.elim
      (fun hn => hn (congrArg (fun Γ : CutGraph nf => Γ.g.nV) he))
      (fun hn => hn (congrArg (fun Γ : CutGraph nf => Γ.g.nH) he))
  refine ⟨exclude _ (.inr ?_), exclude _ (.inr ?_), exclude _ (.inl ?_),
    exclude _ (.inl ?_), exclude _ (.inr ?_), exclude _ (.inr ?_), exclude _ (.inl ?_),
    exclude _ (.inl ?_)⟩ <;> first | (change (6 : ℕ) ≠ 8; decide) | (change (4 : ℕ) ≠ 3; decide)

example (f : Fin nf) : IsEmpty (Region (ctCatEars f)) := by
  constructor
  rintro ⟨A, hA⟩
  have h0 : (0 : Fin 3) ∈ A := hA.target_mem 0 rfl
  have h1 : (1 : Fin 3) ∉ A := hA.current_not_mem 1 f rfl
  have m0 : (0 : Fin 8) ∈ (ctCatEars f).attachments A true := by
    simp [CutGraph.attachments, h0, h1]
  have m1 : (1 : Fin 8) ∈ (ctCatEars f).attachments A true := by
    simp [CutGraph.attachments, h0, h1]
  exact absurd (hA.attach_one_quark true 0 m0 1 m1 trivial trivial) (by simp)

example (f : Fin nf) : (routing (ctCatEars f)).isSome = true := by
  have hd := ((Set.Finite.mem_toFinset _).mp (ctCatEars_mem f)).1
  have hc := canonicalRouting_isSome (ctCatEars f) hd.wf (by change 0 < 3; decide) (by
    simp [Fin.sum_univ_three, qSource])
  rw [routing, Canon.hasCutWilson_eq_false_of_isDIS hd]
  simp only [Bool.false_eq_true, ↓reduceIte]
  split
  · rfl
  · split
    · rfl
    · split
      · rfl
      · simp_all

example (f : Fin nf) (R : MomentumRouting (ctCatEars f)) : hardShape R = .tree := by
  apply hardShape_eq_tree_of_ker R
  intro c hc
  have hz (h : Fin (ctCatEars f).g.nH) :
      ∑ k, (R.loopCoeff h k : ℚ) * c k = 0 := by
    have hp (h : Fin (ctCatEars f).g.nH)
        (ht : ((ctCatEars f).g.kind ((ctCatEars f).g.vtx ((ctCatEars f).g.pair h))) = .target) :
        ∑ k, (R.loopCoeff h k : ℚ) * c k = 0 := by
      simpa [R.pair_loop, neg_mul, Finset.sum_neg_distrib] using hc _ ht
    fin_cases h <;> first | exact hc _ rfl | exact hp _ rfl
  funext j
  simpa [R.coord_loop, Pi.single_apply] using hz (R.coord j)

example (f : Fin nf) : cutReps (Γ := ctCatEars f) = [] := by rfl

example (f : Fin nf) (t : Term (ctCatEars f)) (ℓ : LoopMomenta (ctCatEars f)) :
    cutJac t ℓ = 1 := by
  have : IsEmpty (Fin (cutReps (Γ := ctCatEars f)).length) := inferInstanceAs (IsEmpty (Fin 0))
  simp [cutJac, Matrix.det_isEmpty]

example (f : Fin nf) (t : Term (ctCatEars f)) : onShellInsertion t = false := by
  have h (e : Fin (ctCatEars f).g.nH) : Canon.isCut (ctCatEars f) e = false := by
    fin_cases e <;> rfl
  simp [onShellInsertion, h]

example (f : Fin nf) (k : Kin nf) (hk : k.pdf = none) (R : MomentumRouting (ctCatEars f)) :
    openChain (Term.base k R) = none ∧ openChains (Term.base k R) = some [[0, 4], [2, 6]] := by
  constructor
  · simp (config := {decide := true}) [openChain, Term.base, hList, walkQuark, nextQuark, findField,
      List.finRange_succ, List.find?, List.filter]
  · have hg : gluonReps (Γ := ctCatEars f) = [] := rfl
    simp (config := {decide := true}) [openChains, Term.base, hList, walkQuark, nextQuark,
      findField, innerGluonReps, hg, List.finRange_succ, List.filter, hk]

end DISFact.CtGraphs
