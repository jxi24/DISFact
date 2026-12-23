-- superseded by Q-TLEG (#211), not built
-- Lemmas moved out of `DISFact.Assembly.UVCancelCatEars`: false after Q-TLEG (the graphs violate `no_target_leg`).
import DISFact.Assembly.UVCancelCatEars

namespace DISFact

variable {nf : ℕ}

/-- **[R.15a.3.E.h2g6]** The left quark-counterterm cat's ears is a DIS cut graph with
`gPower = 2`. -/
theorem catEarsCtQuarkLeft_mem_disGraphs (f : Fin nf) :
    catEarsCtQuarkLeft f ∈ disGraphs nf 2 := by
  simp only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  refine ⟨?_, by simp [FGraph.gPower, Fin.sum_univ_four, VertexKind.gPower]⟩
  exact
  { wf :=
      { no_external := by intro h; fin_cases h <;> simp
        dual := by intro h; fin_cases h <;> rfl
        no_target_selfloop := by intro h; fin_cases h <;> simp
        signature := by intro v sig hsig; fin_cases v <;> cases hsig <;> exact .inl rfl
        ct_pos := by intro v j hj; fin_cases v <;> simp_all [VertexKind.ctOrder]
        connected := FGraph.connected_of_root _ 0 fun v => by
          fin_cases v
          · rfl
          · exact .single ⟨1, rfl, rfl⟩
          · exact .single ⟨2, rfl, rfl⟩
          · exact .single ⟨0, rfl, rfl⟩ }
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
      cases s; exacts [⟨2, rfl, rfl⟩, ⟨0, rfl, rfl⟩]
    photon_reach := by
      intro v hv; fin_cases v
      · simp at hv
      · exact ⟨1, f, rfl, .refl⟩
      · exact ⟨2, f, rfl, .refl⟩
      · exact ⟨1, f, rfl, .single ⟨by simp, by simp, 8, rfl, rfl⟩⟩ }

/-- **[R.15a.3.E.h2g8b]** `catEarsCtQuarkLeft' f` is a DIS cut graph with `gPower = 2` and fails
[R.15a.3.keep] (both left target legs are quark-like). -/
theorem catEarsCtQuarkLeft'_mem_disGraphs (f : Fin nf) :
    catEarsCtQuarkLeft' f ∈ disGraphs nf 2 ∧ ¬ Keep (catEarsCtQuarkLeft' f) := by
  refine ⟨?_, fun h => ?_⟩
  · simp only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    refine ⟨?_, by simp [FGraph.gPower, Fin.sum_univ_four, VertexKind.gPower]⟩
    exact
    { wf :=
        { no_external := by intro h; fin_cases h <;> simp
          dual := by intro h; fin_cases h <;> rfl
          no_target_selfloop := by intro h; fin_cases h <;> simp
          signature := by intro v sig hsig; fin_cases v <;> cases hsig <;> exact .inl rfl
          ct_pos := by intro v j hj; fin_cases v <;> simp_all [VertexKind.ctOrder]
          connected := FGraph.connected_of_root _ 0 fun v => by
            fin_cases v
            · rfl
            · exact .single ⟨0, rfl, rfl⟩
            · exact .single ⟨2, rfl, rfl⟩
            · exact .single ⟨1, rfl, rfl⟩ }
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
        cases s; exacts [⟨2, rfl, rfl⟩, ⟨0, rfl, rfl⟩]
      photon_reach := by
        intro v hv; fin_cases v
        · simp at hv
        · exact ⟨1, f, rfl, .refl⟩
        · exact ⟨2, f, rfl, .refl⟩
        · exact ⟨1, f, rfl, .single ⟨by simp, by simp, 9, rfl, rfl⟩⟩ }
  · have := (keep_iff _).mp h true 0 ⟨⟨rfl, rfl⟩, by simp [CutGraph.isQuarkLike]⟩ 1
      ⟨⟨rfl, rfl⟩, by simp [CutGraph.isQuarkLike]⟩
    exact absurd (congrArg Fin.val this) (by simp)

/-- **[R.15a.3.E.h2g9b]** `catEarsCtQuarkRight f` is a DIS cut graph with `gPower = 2` and fails
[R.15a.3.keep] (both left target legs are quark-like). -/
theorem catEarsCtQuarkRight_mem_disGraphs (f : Fin nf) :
    catEarsCtQuarkRight f ∈ disGraphs nf 2 ∧ ¬ Keep (catEarsCtQuarkRight f) := by
  refine ⟨?_, fun h => ?_⟩
  · simp only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    refine ⟨?_, by simp [FGraph.gPower, Fin.sum_univ_four, VertexKind.gPower]⟩
    exact
    { wf :=
        { no_external := by intro h; fin_cases h <;> simp
          dual := by intro h; fin_cases h <;> rfl
          no_target_selfloop := by intro h; fin_cases h <;> simp
          signature := by intro v sig hsig; fin_cases v <;> cases hsig <;> exact .inl rfl
          ct_pos := by intro v j hj; fin_cases v <;> simp_all [VertexKind.ctOrder]
          connected := FGraph.connected_of_root _ 0 fun v => by
            fin_cases v
            · rfl
            · exact .single ⟨0, rfl, rfl⟩
            · exact .single ⟨3, rfl, rfl⟩
            · exact .single ⟨2, rfl, rfl⟩ }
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
        cases s; exacts [⟨3, rfl, rfl⟩, ⟨0, rfl, rfl⟩]
      photon_reach := by
        intro v hv; fin_cases v
        · simp at hv
        · exact ⟨1, f, rfl, .refl⟩
        · exact ⟨2, f, rfl, .refl⟩
        · exact ⟨2, f, rfl, .single ⟨by simp, by simp, 8, rfl, rfl⟩⟩ }
  · have := (keep_iff _).mp h true 0 ⟨⟨rfl, rfl⟩, by simp [CutGraph.isQuarkLike]⟩ 1
      ⟨⟨rfl, rfl⟩, by simp [CutGraph.isQuarkLike]⟩
    exact absurd (congrArg Fin.val this) (by simp)

/-- **[R.15a.3.E.h2g10b]** `catEarsCtQuarkRight' f` is a DIS cut graph with `gPower = 2` and fails
[R.15a.3.keep] (both left target legs are quark-like). -/
theorem catEarsCtQuarkRight'_mem_disGraphs (f : Fin nf) :
    catEarsCtQuarkRight' f ∈ disGraphs nf 2 ∧ ¬ Keep (catEarsCtQuarkRight' f) := by
  refine ⟨?_, fun h => ?_⟩
  · simp only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    refine ⟨?_, by simp [FGraph.gPower, Fin.sum_univ_four, VertexKind.gPower]⟩
    exact
    { wf :=
        { no_external := by intro h; fin_cases h <;> simp
          dual := by intro h; fin_cases h <;> rfl
          no_target_selfloop := by intro h; fin_cases h <;> simp
          signature := by intro v sig hsig; fin_cases v <;> cases hsig <;> exact .inl rfl
          ct_pos := by intro v j hj; fin_cases v <;> simp_all [VertexKind.ctOrder]
          connected := FGraph.connected_of_root _ 0 fun v => by
            fin_cases v
            · rfl
            · exact .single ⟨0, rfl, rfl⟩
            · exact .single ⟨2, rfl, rfl⟩
            · exact .single ⟨3, rfl, rfl⟩ }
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
        cases s; exacts [⟨3, rfl, rfl⟩, ⟨0, rfl, rfl⟩]
      photon_reach := by
        intro v hv; fin_cases v
        · simp at hv
        · exact ⟨1, f, rfl, .refl⟩
        · exact ⟨2, f, rfl, .refl⟩
        · exact ⟨2, f, rfl, .single ⟨by simp, by simp, 9, rfl, rfl⟩⟩ }
  · have := (keep_iff _).mp h true 0 ⟨⟨rfl, rfl⟩, by simp [CutGraph.isQuarkLike]⟩ 1
      ⟨⟨rfl, rfl⟩, by simp [CutGraph.isQuarkLike]⟩
    exact absurd (congrArg Fin.val this) (by simp)

/-- **[R.15a.3.E.h2g12]** `catEarsCtQuarkRightCut f g` is a DIS cut graph with `gPower = 2`
and fails [R.15a.3.keep] (B67: a not-Keep counterterm graph missing from the plan's h2h list). -/
theorem catEarsCtQuarkRightCut_mem_disGraphs (f g : Fin nf) :
    catEarsCtQuarkRightCut f g ∈ disGraphs nf 2 ∧ ¬ Keep (catEarsCtQuarkRightCut f g) := by
  refine ⟨?_, fun h => ?_⟩
  · simp only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    refine ⟨?_, by simp [FGraph.gPower, Fin.sum_univ_four, VertexKind.gPower]⟩
    exact
    { wf :=
        { no_external := by intro h; fin_cases h <;> simp
          dual := by intro h; fin_cases h <;> rfl
          no_target_selfloop := by intro h; fin_cases h <;> simp
          signature := by intro v sig hsig; fin_cases v <;> cases hsig <;> exact .inl rfl
          ct_pos := by intro v j hj; fin_cases v <;> simp_all [VertexKind.ctOrder]
          connected := FGraph.connected_of_root _ 0 fun v => by
            fin_cases v
            · rfl
            · exact .single ⟨0, rfl, rfl⟩
            · exact .single ⟨3, rfl, rfl⟩
            · exact .single ⟨2, rfl, rfl⟩ }
      one_target := Finset.card_eq_one.mpr ⟨0, by
        ext v; fin_cases v <;> simp [CutGraph.verticesOfKind]⟩
      currents := ⟨g, f, 1, 2, by simp, rfl, rfl, rfl, rfl, by
        intro u f'' hu; fin_cases u <;> simp_all [VertexKind.photonFlavor]⟩
      no_eikonal := by intro v; fin_cases v <;> simp
      no_pdfOp := by intro v a; fin_cases v <;> simp
      cut_ok := by intro h _; fin_cases h <;> trivial
      target_side := by intro v hv; fin_cases v <;> simp_all
      target_cut := by
        intro v hv s; fin_cases v <;> simp at hv
        cases s; exacts [⟨3, rfl, rfl⟩, ⟨0, rfl, rfl⟩]
      photon_reach := by
        intro v hv; fin_cases v
        · simp at hv
        · exact ⟨1, g, rfl, .refl⟩
        · exact ⟨2, f, rfl, .refl⟩
        · exact ⟨2, f, rfl, .single ⟨by simp, by simp, 8, rfl, rfl⟩⟩ }
  · have := (keep_iff _).mp h true 0 ⟨⟨rfl, rfl⟩, by simp [CutGraph.isQuarkLike]⟩ 1
      ⟨⟨rfl, rfl⟩, by simp [CutGraph.isQuarkLike]⟩
    exact absurd (congrArg Fin.val this) (by simp)

theorem catEarsCtQuarkLeftFG_mem_disGraphs (f g : Fin nf) :
    catEarsCtQuarkLeftFG f g ∈ disGraphs nf 2 ∧ ¬ Keep (catEarsCtQuarkLeftFG f g) := by
  refine ⟨?_, fun h => ?_⟩
  · simp only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    refine ⟨?_, by simp [FGraph.gPower, Fin.sum_univ_four, VertexKind.gPower]⟩
    exact
    { wf :=
        { no_external := by intro h; fin_cases h <;> simp
          dual := by intro h; fin_cases h <;> rfl
          no_target_selfloop := by intro h; fin_cases h <;> simp
          signature := by intro v sig hsig; fin_cases v <;> cases hsig <;> exact .inl rfl
          ct_pos := by intro v j hj; fin_cases v <;> simp_all [VertexKind.ctOrder]
          connected := FGraph.connected_of_root _ 0 fun v => by
            fin_cases v
            · rfl
            · exact .single ⟨1, rfl, rfl⟩
            · exact .single ⟨2, rfl, rfl⟩
            · exact .single ⟨0, rfl, rfl⟩ }
      one_target := Finset.card_eq_one.mpr ⟨0, by
        ext v; fin_cases v <;> simp [CutGraph.verticesOfKind]⟩
      currents := ⟨f, g, 1, 2, by simp, rfl, rfl, rfl, rfl, by
        intro u f'' hu; fin_cases u <;> simp_all [VertexKind.photonFlavor]⟩
      no_eikonal := by intro v; fin_cases v <;> simp
      no_pdfOp := by intro v a; fin_cases v <;> simp
      cut_ok := by intro h _; fin_cases h <;> trivial
      target_side := by intro v hv; fin_cases v <;> simp_all
      target_cut := by
        intro v hv s; fin_cases v <;> simp at hv
        cases s; exacts [⟨3, rfl, rfl⟩, ⟨1, rfl, rfl⟩]
      photon_reach := by
        intro v hv; fin_cases v
        · simp at hv
        · exact ⟨1, f, rfl, .refl⟩
        · exact ⟨2, g, rfl, .refl⟩
        · exact ⟨1, f, rfl, .single ⟨by simp, by simp, 8, rfl, rfl⟩⟩ }
  · have := (keep_iff _).mp h true 0 ⟨⟨rfl, rfl⟩, by simp [CutGraph.isQuarkLike]⟩ 1
      ⟨⟨rfl, rfl⟩, by simp [CutGraph.isQuarkLike]⟩
    exact absurd (congrArg Fin.val this) (by simp)

theorem catEarsCtQuarkLeft'FG_mem_disGraphs (f g : Fin nf) :
    catEarsCtQuarkLeft'FG f g ∈ disGraphs nf 2 ∧ ¬ Keep (catEarsCtQuarkLeft'FG f g) := by
  refine ⟨?_, fun h => ?_⟩
  · simp only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    refine ⟨?_, by simp [FGraph.gPower, Fin.sum_univ_four, VertexKind.gPower]⟩
    exact
    { wf :=
        { no_external := by intro h; fin_cases h <;> simp
          dual := by intro h; fin_cases h <;> rfl
          no_target_selfloop := by intro h; fin_cases h <;> simp
          signature := by intro v sig hsig; fin_cases v <;> cases hsig <;> exact .inl rfl
          ct_pos := by intro v j hj; fin_cases v <;> simp_all [VertexKind.ctOrder]
          connected := FGraph.connected_of_root _ 0 fun v => by
            fin_cases v
            · rfl
            · exact .single ⟨0, rfl, rfl⟩
            · exact .single ⟨2, rfl, rfl⟩
            · exact .single ⟨1, rfl, rfl⟩ }
      one_target := Finset.card_eq_one.mpr ⟨0, by
        ext v; fin_cases v <;> simp [CutGraph.verticesOfKind]⟩
      currents := ⟨f, g, 1, 2, by simp, rfl, rfl, rfl, rfl, by
        intro u f'' hu; fin_cases u <;> simp_all [VertexKind.photonFlavor]⟩
      no_eikonal := by intro v; fin_cases v <;> simp
      no_pdfOp := by intro v a; fin_cases v <;> simp
      cut_ok := by intro h _; fin_cases h <;> trivial
      target_side := by intro v hv; fin_cases v <;> simp_all
      target_cut := by
        intro v hv s; fin_cases v <;> simp at hv
        cases s; exacts [⟨3, rfl, rfl⟩, ⟨0, rfl, rfl⟩]
      photon_reach := by
        intro v hv; fin_cases v
        · simp at hv
        · exact ⟨1, f, rfl, .refl⟩
        · exact ⟨2, g, rfl, .refl⟩
        · exact ⟨1, f, rfl, .single ⟨by simp, by simp, 9, rfl, rfl⟩⟩ }
  · have := (keep_iff _).mp h true 0 ⟨⟨rfl, rfl⟩, by simp [CutGraph.isQuarkLike]⟩ 1
      ⟨⟨rfl, rfl⟩, by simp [CutGraph.isQuarkLike]⟩
    exact absurd (congrArg Fin.val this) (by simp)

theorem catEarsCtQuarkRightFG_mem_disGraphs (f g : Fin nf) :
    catEarsCtQuarkRightFG f g ∈ disGraphs nf 2 ∧ ¬ Keep (catEarsCtQuarkRightFG f g) := by
  refine ⟨?_, fun h => ?_⟩
  · simp only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    refine ⟨?_, by simp [FGraph.gPower, Fin.sum_univ_four, VertexKind.gPower]⟩
    exact
    { wf :=
        { no_external := by intro h; fin_cases h <;> simp
          dual := by intro h; fin_cases h <;> rfl
          no_target_selfloop := by intro h; fin_cases h <;> simp
          signature := by intro v sig hsig; fin_cases v <;> cases hsig <;> exact .inl rfl
          ct_pos := by intro v j hj; fin_cases v <;> simp_all [VertexKind.ctOrder]
          connected := FGraph.connected_of_root _ 0 fun v => by
            fin_cases v
            · rfl
            · exact .single ⟨0, rfl, rfl⟩
            · exact .single ⟨3, rfl, rfl⟩
            · exact .single ⟨2, rfl, rfl⟩ }
      one_target := Finset.card_eq_one.mpr ⟨0, by
        ext v; fin_cases v <;> simp [CutGraph.verticesOfKind]⟩
      currents := ⟨g, f, 1, 2, by simp, rfl, rfl, rfl, rfl, by
        intro u f'' hu; fin_cases u <;> simp_all [VertexKind.photonFlavor]⟩
      no_eikonal := by intro v; fin_cases v <;> simp
      no_pdfOp := by intro v a; fin_cases v <;> simp
      cut_ok := by intro h _; fin_cases h <;> trivial
      target_side := by intro v hv; fin_cases v <;> simp_all
      target_cut := by
        intro v hv s; fin_cases v <;> simp at hv
        cases s; exacts [⟨3, rfl, rfl⟩, ⟨0, rfl, rfl⟩]
      photon_reach := by
        intro v hv; fin_cases v
        · simp at hv
        · exact ⟨1, g, rfl, .refl⟩
        · exact ⟨2, f, rfl, .refl⟩
        · exact ⟨2, f, rfl, .single ⟨by simp, by simp, 8, rfl, rfl⟩⟩ }
  · have := (keep_iff _).mp h true 0 ⟨⟨rfl, rfl⟩, by simp [CutGraph.isQuarkLike]⟩ 1
      ⟨⟨rfl, rfl⟩, by simp [CutGraph.isQuarkLike]⟩
    exact absurd (congrArg Fin.val this) (by simp)

theorem catEarsCtQuarkRight'FG_mem_disGraphs (f g : Fin nf) :
    catEarsCtQuarkRight'FG f g ∈ disGraphs nf 2 ∧ ¬ Keep (catEarsCtQuarkRight'FG f g) := by
  refine ⟨?_, fun h => ?_⟩
  · simp only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    refine ⟨?_, by simp [FGraph.gPower, Fin.sum_univ_four, VertexKind.gPower]⟩
    exact
    { wf :=
        { no_external := by intro h; fin_cases h <;> simp
          dual := by intro h; fin_cases h <;> rfl
          no_target_selfloop := by intro h; fin_cases h <;> simp
          signature := by intro v sig hsig; fin_cases v <;> cases hsig <;> exact .inl rfl
          ct_pos := by intro v j hj; fin_cases v <;> simp_all [VertexKind.ctOrder]
          connected := FGraph.connected_of_root _ 0 fun v => by
            fin_cases v
            · rfl
            · exact .single ⟨0, rfl, rfl⟩
            · exact .single ⟨2, rfl, rfl⟩
            · exact .single ⟨3, rfl, rfl⟩ }
      one_target := Finset.card_eq_one.mpr ⟨0, by
        ext v; fin_cases v <;> simp [CutGraph.verticesOfKind]⟩
      currents := ⟨g, f, 1, 2, by simp, rfl, rfl, rfl, rfl, by
        intro u f'' hu; fin_cases u <;> simp_all [VertexKind.photonFlavor]⟩
      no_eikonal := by intro v; fin_cases v <;> simp
      no_pdfOp := by intro v a; fin_cases v <;> simp
      cut_ok := by intro h _; fin_cases h <;> trivial
      target_side := by intro v hv; fin_cases v <;> simp_all
      target_cut := by
        intro v hv s; fin_cases v <;> simp at hv
        cases s; exacts [⟨2, rfl, rfl⟩, ⟨0, rfl, rfl⟩]
      photon_reach := by
        intro v hv; fin_cases v
        · simp at hv
        · exact ⟨1, g, rfl, .refl⟩
        · exact ⟨2, f, rfl, .refl⟩
        · exact ⟨2, f, rfl, .single ⟨by simp, by simp, 9, rfl, rfl⟩⟩ }
  · have := (keep_iff _).mp h true 0 ⟨⟨rfl, rfl⟩, by simp [CutGraph.isQuarkLike]⟩ 1
      ⟨⟨rfl, rfl⟩, by simp [CutGraph.isQuarkLike]⟩
    exact absurd (congrArg Fin.val this) (by simp)

theorem catEarsCtQuarkLeftCut_mem_disGraphs (f g : Fin nf) :
    catEarsCtQuarkLeftCut f g ∈ disGraphs nf 2 ∧ ¬ Keep (catEarsCtQuarkLeftCut f g) := by
  refine ⟨?_, fun h => ?_⟩
  · simp only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    refine ⟨?_, by simp [FGraph.gPower, Fin.sum_univ_four, VertexKind.gPower]⟩
    exact
    { wf :=
        { no_external := by intro h; fin_cases h <;> simp
          dual := by intro h; fin_cases h <;> rfl
          no_target_selfloop := by intro h; fin_cases h <;> simp
          signature := by intro v sig hsig; fin_cases v <;> cases hsig <;> exact .inl rfl
          ct_pos := by intro v j hj; fin_cases v <;> simp_all [VertexKind.ctOrder]
          connected := FGraph.connected_of_root _ 0 fun v => by
            fin_cases v
            · rfl
            · exact .single ⟨1, rfl, rfl⟩
            · exact .single ⟨2, rfl, rfl⟩
            · exact .single ⟨0, rfl, rfl⟩ }
      one_target := Finset.card_eq_one.mpr ⟨0, by
        ext v; fin_cases v <;> simp [CutGraph.verticesOfKind]⟩
      currents := ⟨f, g, 1, 2, by simp, rfl, rfl, rfl, rfl, by
        intro u f'' hu; fin_cases u <;> simp_all [VertexKind.photonFlavor]⟩
      no_eikonal := by intro v; fin_cases v <;> simp
      no_pdfOp := by intro v a; fin_cases v <;> simp
      cut_ok := by intro h _; fin_cases h <;> trivial
      target_side := by intro v hv; fin_cases v <;> simp_all
      target_cut := by
        intro v hv s; fin_cases v <;> simp at hv
        cases s; exacts [⟨3, rfl, rfl⟩, ⟨1, rfl, rfl⟩]
      photon_reach := by
        intro v hv; fin_cases v
        · simp at hv
        · exact ⟨1, f, rfl, .refl⟩
        · exact ⟨2, g, rfl, .refl⟩
        · exact ⟨1, f, rfl, .single ⟨by simp, by simp, 8, rfl, rfl⟩⟩ }
  · have := (keep_iff _).mp h false 2 ⟨⟨rfl, rfl⟩, by simp [CutGraph.isQuarkLike]⟩ 3
      ⟨⟨rfl, rfl⟩, by simp [CutGraph.isQuarkLike]⟩
    exact absurd (congrArg Fin.val this) (by simp)

theorem catEarsCtQuarkLeft'Cut_mem_disGraphs (f g : Fin nf) :
    catEarsCtQuarkLeft'Cut f g ∈ disGraphs nf 2 ∧ ¬ Keep (catEarsCtQuarkLeft'Cut f g) := by
  refine ⟨?_, fun h => ?_⟩
  · simp only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    refine ⟨?_, by simp [FGraph.gPower, Fin.sum_univ_four, VertexKind.gPower]⟩
    exact
    { wf :=
        { no_external := by intro h; fin_cases h <;> simp
          dual := by intro h; fin_cases h <;> rfl
          no_target_selfloop := by intro h; fin_cases h <;> simp
          signature := by intro v sig hsig; fin_cases v <;> cases hsig <;> exact .inl rfl
          ct_pos := by intro v j hj; fin_cases v <;> simp_all [VertexKind.ctOrder]
          connected := FGraph.connected_of_root _ 0 fun v => by
            fin_cases v
            · rfl
            · exact .single ⟨0, rfl, rfl⟩
            · exact .single ⟨2, rfl, rfl⟩
            · exact .single ⟨1, rfl, rfl⟩ }
      one_target := Finset.card_eq_one.mpr ⟨0, by
        ext v; fin_cases v <;> simp [CutGraph.verticesOfKind]⟩
      currents := ⟨f, g, 1, 2, by simp, rfl, rfl, rfl, rfl, by
        intro u f'' hu; fin_cases u <;> simp_all [VertexKind.photonFlavor]⟩
      no_eikonal := by intro v; fin_cases v <;> simp
      no_pdfOp := by intro v a; fin_cases v <;> simp
      cut_ok := by intro h _; fin_cases h <;> trivial
      target_side := by intro v hv; fin_cases v <;> simp_all
      target_cut := by
        intro v hv s; fin_cases v <;> simp at hv
        cases s; exacts [⟨3, rfl, rfl⟩, ⟨0, rfl, rfl⟩]
      photon_reach := by
        intro v hv; fin_cases v
        · simp at hv
        · exact ⟨1, f, rfl, .refl⟩
        · exact ⟨2, g, rfl, .refl⟩
        · exact ⟨1, f, rfl, .single ⟨by simp, by simp, 9, rfl, rfl⟩⟩ }
  · have := (keep_iff _).mp h false 2 ⟨⟨rfl, rfl⟩, by simp [CutGraph.isQuarkLike]⟩ 3
      ⟨⟨rfl, rfl⟩, by simp [CutGraph.isQuarkLike]⟩
    exact absurd (congrArg Fin.val this) (by simp)

theorem catEarsCtQuarkRight'Cut_mem_disGraphs (f g : Fin nf) :
    catEarsCtQuarkRight'Cut f g ∈ disGraphs nf 2 ∧ ¬ Keep (catEarsCtQuarkRight'Cut f g) := by
  refine ⟨?_, fun h => ?_⟩
  · simp only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    refine ⟨?_, by simp [FGraph.gPower, Fin.sum_univ_four, VertexKind.gPower]⟩
    exact
    { wf :=
        { no_external := by intro h; fin_cases h <;> simp
          dual := by intro h; fin_cases h <;> rfl
          no_target_selfloop := by intro h; fin_cases h <;> simp
          signature := by intro v sig hsig; fin_cases v <;> cases hsig <;> exact .inl rfl
          ct_pos := by intro v j hj; fin_cases v <;> simp_all [VertexKind.ctOrder]
          connected := FGraph.connected_of_root _ 0 fun v => by
            fin_cases v
            · rfl
            · exact .single ⟨0, rfl, rfl⟩
            · exact .single ⟨2, rfl, rfl⟩
            · exact .single ⟨3, rfl, rfl⟩ }
      one_target := Finset.card_eq_one.mpr ⟨0, by
        ext v; fin_cases v <;> simp [CutGraph.verticesOfKind]⟩
      currents := ⟨g, f, 1, 2, by simp, rfl, rfl, rfl, rfl, by
        intro u f'' hu; fin_cases u <;> simp_all [VertexKind.photonFlavor]⟩
      no_eikonal := by intro v; fin_cases v <;> simp
      no_pdfOp := by intro v a; fin_cases v <;> simp
      cut_ok := by intro h _; fin_cases h <;> trivial
      target_side := by intro v hv; fin_cases v <;> simp_all
      target_cut := by
        intro v hv s; fin_cases v <;> simp at hv
        cases s; exacts [⟨2, rfl, rfl⟩, ⟨0, rfl, rfl⟩]
      photon_reach := by
        intro v hv; fin_cases v
        · simp at hv
        · exact ⟨1, g, rfl, .refl⟩
        · exact ⟨2, f, rfl, .refl⟩
        · exact ⟨2, f, rfl, .single ⟨by simp, by simp, 9, rfl, rfl⟩⟩ }
  · have := (keep_iff _).mp h true 0 ⟨⟨rfl, rfl⟩, by simp [CutGraph.isQuarkLike]⟩ 1
      ⟨⟨rfl, rfl⟩, by simp [CutGraph.isQuarkLike]⟩
    exact absurd (congrArg Fin.val this) (by simp)

-- Docstrings of the moved lemmas above (separated from them by a blank line in the source):
/-- **[R.15a.3.E.h2g16b]** `catEarsCtQuarkLeftFG f g` is a DIS cut graph with `gPower = 2` and fails
[R.15a.3.keep] (two quark-like target legs on one side). -/
/-- **[R.15a.3.E.h2g17b]** `catEarsCtQuarkLeft'FG f g` is a DIS cut graph with `gPower = 2` and fails
[R.15a.3.keep] (two quark-like target legs on one side). -/
/-- **[R.15a.3.E.h2g18b]** `catEarsCtQuarkRightFG f g` is a DIS cut graph with `gPower = 2` and fails
[R.15a.3.keep] (two quark-like target legs on one side). -/
/-- **[R.15a.3.E.h2g19b]** `catEarsCtQuarkRight'FG f g` is a DIS cut graph with `gPower = 2` and fails
[R.15a.3.keep] (two quark-like target legs on one side). -/
/-- **[R.15a.3.E.h2g20b]** `catEarsCtQuarkLeftCut f g` is a DIS cut graph with `gPower = 2` and fails
[R.15a.3.keep] (two quark-like target legs on one side). -/
/-- **[R.15a.3.E.h2g21b]** `catEarsCtQuarkLeft'Cut f g` is a DIS cut graph with `gPower = 2` and fails
[R.15a.3.keep] (two quark-like target legs on one side). -/
/-- **[R.15a.3.E.h2g22b]** `catEarsCtQuarkRight'Cut f g` is a DIS cut graph with `gPower = 2` and fails
[R.15a.3.keep] (two quark-like target legs on one side). -/
