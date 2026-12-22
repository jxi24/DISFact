-- superseded by Q-TLEG (#211), not built
-- Lemmas moved out of `DISFact.Assembly.UVSkeleton`: false after Q-TLEG (the graphs violate `no_target_leg`).
import DISFact.Assembly.UVSkeleton

namespace DISFact

variable {nf : ℕ}

/-- **[R.15a.3.p3.h4u]** The left self-energy handbag is a DIS cut graph with `gPower = 2`. -/
theorem selfEnergyLeft_mem_disGraphs (f : Fin nf) : selfEnergyLeft f ∈ disGraphs nf 2 := by
  simp only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  refine ⟨?_, by simp [FGraph.gPower, Fin.sum_univ_five, VertexKind.gPower]⟩
  exact
  { wf :=
      { no_external := by intro h; fin_cases h <;> simp
        dual := by intro h; fin_cases h <;> rfl
        no_target_selfloop := by intro h; fin_cases h <;> simp
        signature := by
          intro v sig hsig
          fin_cases v <;> cases hsig <;> exact .inl rfl
        ct_pos := by intro v j hj; fin_cases v <;> simp_all [VertexKind.ctOrder]
        connected := FGraph.connected_of_root _ 0 fun v => by
          fin_cases v
          · rfl
          · exact .tail (.tail (.single ⟨0, rfl, rfl⟩) ⟨2, rfl, rfl⟩) ⟨5, rfl, rfl⟩
          · exact .single ⟨1, rfl, rfl⟩
          · exact .single ⟨0, rfl, rfl⟩
          · exact .tail (.single ⟨0, rfl, rfl⟩) ⟨2, rfl, rfl⟩ }
    one_target := Finset.card_eq_one.mpr ⟨0, by
      ext v; fin_cases v <;> simp [CutGraph.verticesOfKind]⟩
    currents := ⟨f, f, 1, 2, by simp, rfl, rfl, rfl, rfl, by
      intro u f'' hu; fin_cases u <;> simp_all [VertexKind.photonFlavor]⟩
    no_eikonal := by intro v; fin_cases v <;> simp
    no_pdfOp := by intro v a; fin_cases v <;> simp
    cut_ok := by intro h _; fin_cases h <;> trivial
    target_side := by intro v hv; fin_cases v <;> simp_all
    target_cut := by
      intro v hv s; fin_cases v <;> simp at hv
      cases s; exacts [⟨1, rfl, rfl⟩, ⟨0, rfl, rfl⟩]
    photon_reach := by
      intro v hv; fin_cases v
      · simp at hv
      · exact ⟨1, f, rfl, .refl⟩
      · exact ⟨2, f, rfl, .refl⟩
      · exact ⟨1, f, rfl, .tail (.single ⟨by simp, by simp, 2, rfl, rfl⟩)
        ⟨by simp, by simp, 5, rfl, rfl⟩⟩
      · exact ⟨1, f, rfl, .single ⟨by simp, by simp, 5, rfl, rfl⟩⟩ }

/-- **[R.15a.3.p3.h4y]** The right self-energy handbag is a DIS cut graph with `gPower = 2`. -/
theorem selfEnergyRight_mem_disGraphs (f : Fin nf) : selfEnergyRight f ∈ disGraphs nf 2 := by
  simp only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  refine ⟨?_, by simp [FGraph.gPower, Fin.sum_univ_five, VertexKind.gPower]⟩
  exact
  { wf :=
      { no_external := by intro h; fin_cases h <;> simp
        dual := by intro h; fin_cases h <;> rfl
        no_target_selfloop := by intro h; fin_cases h <;> simp
        signature := by
          intro v sig hsig
          fin_cases v <;> cases hsig <;> exact .inl rfl
        ct_pos := by intro v j hj; fin_cases v <;> simp_all [VertexKind.ctOrder]
        connected := FGraph.connected_of_root _ 0 fun v => by
          fin_cases v
          · rfl
          · exact .single ⟨0, rfl, rfl⟩
          · exact .tail (.tail (.single ⟨1, rfl, rfl⟩) ⟨3, rfl, rfl⟩) ⟨6, rfl, rfl⟩
          · exact .single ⟨1, rfl, rfl⟩
          · exact .tail (.single ⟨1, rfl, rfl⟩) ⟨3, rfl, rfl⟩ }
    one_target := Finset.card_eq_one.mpr ⟨0, by
      ext v; fin_cases v <;> simp [CutGraph.verticesOfKind]⟩
    currents := ⟨f, f, 1, 2, by simp, rfl, rfl, rfl, rfl, by
      intro u f'' hu; fin_cases u <;> simp_all [VertexKind.photonFlavor]⟩
    no_eikonal := by intro v; fin_cases v <;> simp
    no_pdfOp := by intro v a; fin_cases v <;> simp
    cut_ok := by intro h _; fin_cases h <;> trivial
    target_side := by intro v hv; fin_cases v <;> simp_all
    target_cut := by
      intro v hv s; fin_cases v <;> simp at hv
      cases s; exacts [⟨1, rfl, rfl⟩, ⟨0, rfl, rfl⟩]
    photon_reach := by
      intro v hv; fin_cases v
      · simp at hv
      · exact ⟨1, f, rfl, .refl⟩
      · exact ⟨2, f, rfl, .refl⟩
      · exact ⟨2, f, rfl, .tail (.single ⟨by simp, by simp, 3, rfl, rfl⟩)
        ⟨by simp, by simp, 6, rfl, rfl⟩⟩
      · exact ⟨2, f, rfl, .single ⟨by simp, by simp, 6, rfl, rfl⟩⟩ }

/-- **[R.15a.3.p3.h4z6]** The antiquark-flow graph [R.15a.3.p3.h4z2] is a DIS cut graph with `gPower
= 2`. -/
theorem antiSelfEnergyLeft_mem_disGraphs (f : Fin nf) : antiSelfEnergyLeft f ∈ disGraphs nf 2 := by
  simp only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  have h := (by simpa only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] using
    selfEnergyLeft_mem_disGraphs f : (selfEnergyLeft f).IsDIS ∧ _)
  refine ⟨{ h.1 with wf := ?_, cut_ok := ?_ }, h.2⟩
  · exact {
      no_external := by intro i; fin_cases i <;> simp
      dual := by intro i; fin_cases i <;> rfl
      no_target_selfloop := h.1.wf.no_target_selfloop
      signature := by
        intro v sig hsig
        fin_cases v <;> cases hsig
        all_goals
          apply Or.inl
          first
          | (change ({.antiquark f, .quark f} : Multiset (FieldKind nf)) = _
             exact Multiset.cons_swap _ _ _)
          | (change ({.antiquark f, .quark f, .gluon} : Multiset (FieldKind nf)) = _
             exact Multiset.cons_swap _ _ _)
      ct_pos := h.1.wf.ct_pos
      connected := h.1.wf.connected }
  · intro i _
    fin_cases i <;> trivial

/-- **[R.15a.3.p3.h4z8]** The antiquark-flow graph [R.15a.3.p3.h4z4] is a DIS cut graph with `gPower
= 2`. -/
theorem antiSelfEnergyRight_mem_disGraphs (f : Fin nf) :
    antiSelfEnergyRight f ∈ disGraphs nf 2 := by
  simp only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  have h := (by simpa only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] using
    selfEnergyRight_mem_disGraphs f : (selfEnergyRight f).IsDIS ∧ _)
  refine ⟨{ h.1 with wf := ?_, cut_ok := ?_ }, h.2⟩
  · exact {
      no_external := by intro i; fin_cases i <;> simp
      dual := by intro i; fin_cases i <;> rfl
      no_target_selfloop := h.1.wf.no_target_selfloop
      signature := by
        intro v sig hsig
        fin_cases v <;> cases hsig
        all_goals
          apply Or.inl
          first
          | (change ({.antiquark f, .quark f} : Multiset (FieldKind nf)) = _
             exact Multiset.cons_swap _ _ _)
          | (change ({.antiquark f, .quark f, .gluon} : Multiset (FieldKind nf)) = _
             exact Multiset.cons_swap _ _ _)
      ct_pos := h.1.wf.ct_pos
      connected := h.1.wf.connected }
  · intro i _
    fin_cases i <;> trivial

