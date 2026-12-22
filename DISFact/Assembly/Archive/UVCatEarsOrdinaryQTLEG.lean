-- superseded by Q-TLEG (#211), not built
-- Lemmas moved out of `DISFact.Assembly.UVCatEarsOrdinary`: false after Q-TLEG (the graphs violate `no_target_leg`).
import DISFact.Assembly.UVCatEarsOrdinary

namespace DISFact

variable {nf : ℕ}

/-- **[R.15a.3.E.h2j3b]** `catEarsSelfEnergyLeftFG f g` is a DIS cut graph with `gPower = 2` and fails
[R.15a.3.keep] (two quark-like target legs on one side). -/
theorem catEarsSelfEnergyLeftFG_mem_disGraphs (f g : Fin nf) :
    catEarsSelfEnergyLeftFG f g ∈ disGraphs nf 2 ∧ ¬ Keep (catEarsSelfEnergyLeftFG f g) := by
  refine ⟨?_, fun h => ?_⟩
  · simp only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    refine ⟨?_, by simp [FGraph.gPower, Fin.sum_univ_five, VertexKind.gPower]⟩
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
            · exact .single ⟨0, rfl, rfl⟩
            · exact .tail (.single ⟨0, rfl, rfl⟩) ⟨8, rfl, rfl⟩ }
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
        cases s; exacts [⟨2, rfl, rfl⟩, ⟨0, rfl, rfl⟩]
      photon_reach := by
        intro v hv; fin_cases v
        · simp at hv
        · exact ⟨1, f, rfl, .refl⟩
        · exact ⟨2, g, rfl, .refl⟩
        · exact ⟨1, f, rfl, .tail (.single ⟨by simp, by simp, 8, rfl, rfl⟩) ⟨by simp, by simp, 11, rfl, rfl⟩⟩
        · exact ⟨1, f, rfl, .single ⟨by simp, by simp, 11, rfl, rfl⟩⟩ }
  · have := (keep_iff _).mp h true 0 ⟨⟨rfl, rfl⟩, by simp [CutGraph.isQuarkLike]⟩ 1
      ⟨⟨rfl, rfl⟩, by simp [CutGraph.isQuarkLike]⟩
    exact absurd (congrArg Fin.val this) (by simp)

/-- **[R.15a.3.E.h2j4b]** `catEarsSelfEnergyLeftCut f g` is a DIS cut graph with `gPower = 2` and fails
[R.15a.3.keep] (two quark-like target legs on one side). -/
theorem catEarsSelfEnergyLeftCut_mem_disGraphs (f g : Fin nf) :
    catEarsSelfEnergyLeftCut f g ∈ disGraphs nf 2 ∧ ¬ Keep (catEarsSelfEnergyLeftCut f g) := by
  refine ⟨?_, fun h => ?_⟩
  · simp only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    refine ⟨?_, by simp [FGraph.gPower, Fin.sum_univ_five, VertexKind.gPower]⟩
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
            · exact .single ⟨0, rfl, rfl⟩
            · exact .tail (.single ⟨0, rfl, rfl⟩) ⟨8, rfl, rfl⟩ }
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
        cases s; exacts [⟨0, rfl, rfl⟩, ⟨1, rfl, rfl⟩]
      photon_reach := by
        intro v hv; fin_cases v
        · simp at hv
        · exact ⟨1, f, rfl, .refl⟩
        · exact ⟨2, g, rfl, .refl⟩
        · exact ⟨1, f, rfl, .tail (.single ⟨by simp, by simp, 8, rfl, rfl⟩) ⟨by simp, by simp, 11, rfl, rfl⟩⟩
        · exact ⟨1, f, rfl, .single ⟨by simp, by simp, 11, rfl, rfl⟩⟩ }
  · have := (keep_iff _).mp h false 0 ⟨⟨rfl, rfl⟩, by simp [CutGraph.isQuarkLike]⟩ 2
      ⟨⟨rfl, rfl⟩, by simp [CutGraph.isQuarkLike]⟩
    exact absurd (congrArg Fin.val this) (by simp)

/-- **[R.15a.3.E.h2j5b]** `catEarsSelfEnergyLeft'FG f g` is a DIS cut graph with `gPower = 2` and fails
[R.15a.3.keep] (two quark-like target legs on one side). -/
theorem catEarsSelfEnergyLeft'FG_mem_disGraphs (f g : Fin nf) :
    catEarsSelfEnergyLeft'FG f g ∈ disGraphs nf 2 ∧ ¬ Keep (catEarsSelfEnergyLeft'FG f g) := by
  refine ⟨?_, fun h => ?_⟩
  · simp only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    refine ⟨?_, by simp [FGraph.gPower, Fin.sum_univ_five, VertexKind.gPower]⟩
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
            · exact .tail (.single ⟨0, rfl, rfl⟩) ⟨4, rfl, rfl⟩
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
        cases s; exacts [⟨2, rfl, rfl⟩, ⟨0, rfl, rfl⟩]
      photon_reach := by
        intro v hv; fin_cases v
        · simp at hv
        · exact ⟨1, f, rfl, .refl⟩
        · exact ⟨2, g, rfl, .refl⟩
        · exact ⟨1, f, rfl, .single ⟨by simp, by simp, 9, rfl, rfl⟩⟩
        · exact ⟨1, f, rfl, .tail (.single ⟨by simp, by simp, 12, rfl, rfl⟩) ⟨by simp, by simp, 9, rfl, rfl⟩⟩ }
  · have := (keep_iff _).mp h true 0 ⟨⟨rfl, rfl⟩, by simp [CutGraph.isQuarkLike]⟩ 1
      ⟨⟨rfl, rfl⟩, by simp [CutGraph.isQuarkLike]⟩
    exact absurd (congrArg Fin.val this) (by simp)

/-- **[R.15a.3.E.h2j6b]** `catEarsSelfEnergyLeft'Cut f g` is a DIS cut graph with `gPower = 2` and fails
[R.15a.3.keep] (two quark-like target legs on one side). -/
theorem catEarsSelfEnergyLeft'Cut_mem_disGraphs (f g : Fin nf) :
    catEarsSelfEnergyLeft'Cut f g ∈ disGraphs nf 2 ∧ ¬ Keep (catEarsSelfEnergyLeft'Cut f g) := by
  refine ⟨?_, fun h => ?_⟩
  · simp only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    refine ⟨?_, by simp [FGraph.gPower, Fin.sum_univ_five, VertexKind.gPower]⟩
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
            · exact .tail (.single ⟨0, rfl, rfl⟩) ⟨4, rfl, rfl⟩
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
        cases s; exacts [⟨1, rfl, rfl⟩, ⟨0, rfl, rfl⟩]
      photon_reach := by
        intro v hv; fin_cases v
        · simp at hv
        · exact ⟨1, f, rfl, .refl⟩
        · exact ⟨2, g, rfl, .refl⟩
        · exact ⟨1, f, rfl, .single ⟨by simp, by simp, 9, rfl, rfl⟩⟩
        · exact ⟨1, f, rfl, .tail (.single ⟨by simp, by simp, 12, rfl, rfl⟩) ⟨by simp, by simp, 9, rfl, rfl⟩⟩ }
  · have := (keep_iff _).mp h false 1 ⟨⟨rfl, rfl⟩, by simp [CutGraph.isQuarkLike]⟩ 2
      ⟨⟨rfl, rfl⟩, by simp [CutGraph.isQuarkLike]⟩
    exact absurd (congrArg Fin.val this) (by simp)

/-- **[R.15a.3.E.h2j9b]** `catEarsSelfEnergyRightFG f g` is a DIS cut graph with `gPower = 2` and fails
[R.15a.3.keep] (two quark-like target legs on one side). -/
theorem catEarsSelfEnergyRightFG_mem_disGraphs (f g : Fin nf) :
    catEarsSelfEnergyRightFG f g ∈ disGraphs nf 2 ∧ ¬ Keep (catEarsSelfEnergyRightFG f g) := by
  refine ⟨?_, fun h => ?_⟩
  · simp only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    refine ⟨?_, by simp [FGraph.gPower, Fin.sum_univ_five, VertexKind.gPower]⟩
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
            · exact .single ⟨2, rfl, rfl⟩
            · exact .tail (.single ⟨2, rfl, rfl⟩) ⟨8, rfl, rfl⟩ }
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
        · exact ⟨2, f, rfl, .tail (.single ⟨by simp, by simp, 8, rfl, rfl⟩) ⟨by simp, by simp, 11, rfl, rfl⟩⟩
        · exact ⟨2, f, rfl, .single ⟨by simp, by simp, 11, rfl, rfl⟩⟩ }
  · have := (keep_iff _).mp h true 0 ⟨⟨rfl, rfl⟩, by simp [CutGraph.isQuarkLike]⟩ 1
      ⟨⟨rfl, rfl⟩, by simp [CutGraph.isQuarkLike]⟩
    exact absurd (congrArg Fin.val this) (by simp)

/-- **[R.15a.3.E.h2j10b]** `catEarsSelfEnergyRightCut f g` is a DIS cut graph with `gPower = 2` and fails
[R.15a.3.keep] (two quark-like target legs on one side). -/
theorem catEarsSelfEnergyRightCut_mem_disGraphs (f g : Fin nf) :
    catEarsSelfEnergyRightCut f g ∈ disGraphs nf 2 ∧ ¬ Keep (catEarsSelfEnergyRightCut f g) := by
  refine ⟨?_, fun h => ?_⟩
  · simp only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    refine ⟨?_, by simp [FGraph.gPower, Fin.sum_univ_five, VertexKind.gPower]⟩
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
            · exact .single ⟨2, rfl, rfl⟩
            · exact .tail (.single ⟨2, rfl, rfl⟩) ⟨8, rfl, rfl⟩ }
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
        · exact ⟨2, f, rfl, .tail (.single ⟨by simp, by simp, 8, rfl, rfl⟩) ⟨by simp, by simp, 11, rfl, rfl⟩⟩
        · exact ⟨2, f, rfl, .single ⟨by simp, by simp, 11, rfl, rfl⟩⟩ }
  · have := (keep_iff _).mp h true 0 ⟨⟨rfl, rfl⟩, by simp [CutGraph.isQuarkLike]⟩ 1
      ⟨⟨rfl, rfl⟩, by simp [CutGraph.isQuarkLike]⟩
    exact absurd (congrArg Fin.val this) (by simp)

/-- **[R.15a.3.E.h2j11b]** `catEarsSelfEnergyRight'FG f g` is a DIS cut graph with `gPower = 2` and fails
[R.15a.3.keep] (two quark-like target legs on one side). -/
theorem catEarsSelfEnergyRight'FG_mem_disGraphs (f g : Fin nf) :
    catEarsSelfEnergyRight'FG f g ∈ disGraphs nf 2 ∧ ¬ Keep (catEarsSelfEnergyRight'FG f g) := by
  refine ⟨?_, fun h => ?_⟩
  · simp only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    refine ⟨?_, by simp [FGraph.gPower, Fin.sum_univ_five, VertexKind.gPower]⟩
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
            · exact .tail (.single ⟨2, rfl, rfl⟩) ⟨6, rfl, rfl⟩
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
        · exact ⟨2, f, rfl, .single ⟨by simp, by simp, 9, rfl, rfl⟩⟩
        · exact ⟨2, f, rfl, .tail (.single ⟨by simp, by simp, 12, rfl, rfl⟩) ⟨by simp, by simp, 9, rfl, rfl⟩⟩ }
  · have := (keep_iff _).mp h true 0 ⟨⟨rfl, rfl⟩, by simp [CutGraph.isQuarkLike]⟩ 1
      ⟨⟨rfl, rfl⟩, by simp [CutGraph.isQuarkLike]⟩
    exact absurd (congrArg Fin.val this) (by simp)

/-- **[R.15a.3.E.h2j12b]** `catEarsSelfEnergyRight'Cut f g` is a DIS cut graph with `gPower = 2` and fails
[R.15a.3.keep] (two quark-like target legs on one side). -/
theorem catEarsSelfEnergyRight'Cut_mem_disGraphs (f g : Fin nf) :
    catEarsSelfEnergyRight'Cut f g ∈ disGraphs nf 2 ∧ ¬ Keep (catEarsSelfEnergyRight'Cut f g) := by
  refine ⟨?_, fun h => ?_⟩
  · simp only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    refine ⟨?_, by simp [FGraph.gPower, Fin.sum_univ_five, VertexKind.gPower]⟩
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
            · exact .tail (.single ⟨2, rfl, rfl⟩) ⟨6, rfl, rfl⟩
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
        · exact ⟨2, f, rfl, .single ⟨by simp, by simp, 9, rfl, rfl⟩⟩
        · exact ⟨2, f, rfl, .tail (.single ⟨by simp, by simp, 12, rfl, rfl⟩) ⟨by simp, by simp, 9, rfl, rfl⟩⟩ }
  · have := (keep_iff _).mp h true 0 ⟨⟨rfl, rfl⟩, by simp [CutGraph.isQuarkLike]⟩ 1
      ⟨⟨rfl, rfl⟩, by simp [CutGraph.isQuarkLike]⟩
    exact absurd (congrArg Fin.val this) (by simp)

