import DISFact.Assembly.CtKeep
import DISFact.Assembly.UVSkeleton

/-!
# [R.15a.3.E.h2j] The ordinary cat's-ears graphs at `k = 2` (B67, h2j)

The order-two graphs without counterterm vertex that fail [R.15a.3.keep] and have a [GE.19a] entry
are two-flavor cat's ears (chains target–`1`–target, target–`2`–target, flavors `f` for the chain
with the insertion and `g` for the other) with one one-loop insertion (B67, "E.h2 lemma plan,
corrected"): N1 a vertex correction at a photon vertex, N2 a quark triangle at a photon vertex with
two gluon target legs, N4 a self-energy on a target leg, on the photon vertex's side (`FG`) or on the
other side of the cut (`Cut`). Vertices: `0` target, `1` left current, `2` right current, `3`, `4`
the two `qqg f` vertices. This file defines the 12 families and proves membership in
`disGraphs nf 2` and `¬ Keep`. (Generated text; the families are explicit cut graphs.)
-/

namespace DISFact.CtGraphs

variable {nf : ℕ}

/-- **[R.15a.3.E.h2j1a] Two-flavor cat's ears with a vertex correction at the left photon vertex: quark line target→`3`→`1`→`4`→target of flavor `f`, gluon `3`–`4`, the other chain target–`2`–target of flavor `g` (family N1)** (B67, h2j). -/
abbrev catEarsVertexLeftFG (f g : Fin nf) : CutGraph nf where
  g :=
    { nV := 5
      nH := 14
      vtx := ![0, 0, 0, 0, 1, 1, 2, 2, 3, 3, 3, 4, 4, 4]
      kind := ![.target, .current f, .current g, .qqg f, .qqg f]
      pair := ![9, 11, 7, 6, 12, 8, 3, 2, 5, 0, 13, 1, 4, 10]
      pair_invol := by decide
      field := ![.quark f, .antiquark f, .quark g, .antiquark g, .quark f, .antiquark f, .quark g, .antiquark g, .quark f, .antiquark f, .gluon, .quark f, .antiquark f, .gluon] }
  side := ![true, true, false, true, true]

/-- **[R.15a.3.E.h2j1b]** `catEarsVertexLeftFG f g` is a DIS cut graph with `gPower = 2` and fails
[R.15a.3.keep] (two quark-like target legs on one side). -/
theorem catEarsVertexLeftFG_mem_disGraphs (f g : Fin nf) :
    catEarsVertexLeftFG f g ∈ disGraphs nf 2 ∧ ¬ Keep (catEarsVertexLeftFG f g) := by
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
            · exact .tail (.single ⟨0, rfl, rfl⟩) ⟨8, rfl, rfl⟩
            · exact .single ⟨2, rfl, rfl⟩
            · exact .single ⟨0, rfl, rfl⟩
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
        · exact ⟨1, f, rfl, .single ⟨by simp, by simp, 8, rfl, rfl⟩⟩
        · exact ⟨1, f, rfl, .single ⟨by simp, by simp, 12, rfl, rfl⟩⟩ }
  · have := (keep_iff _).mp h true 0 ⟨⟨rfl, rfl⟩, by simp [CutGraph.isQuarkLike]⟩ 1
      ⟨⟨rfl, rfl⟩, by simp [CutGraph.isQuarkLike]⟩
    exact absurd (congrArg Fin.val this) (by simp)

/-- **[R.15a.3.E.h2j2a] Two-flavor cat's ears with a quark triangle at the left photon vertex: closed quark loop `1`→`3`→`4`→`1` of flavor `f`, gluons target–`3`, target–`4`, the other chain target–`2`–target of flavor `g` (family N2; the reversed loop orientation is the relabelling `3 ↔ 4`)** (B67, h2j). -/
abbrev catEarsTriangleLeftFG (f g : Fin nf) : CutGraph nf where
  g :=
    { nV := 5
      nH := 14
      vtx := ![0, 0, 0, 0, 1, 1, 2, 2, 3, 3, 3, 4, 4, 4]
      kind := ![.target, .current f, .current g, .qqg f, .qqg f]
      pair := ![10, 13, 7, 6, 9, 11, 3, 2, 12, 4, 0, 5, 8, 1]
      pair_invol := by decide
      field := ![.gluon, .gluon, .quark g, .antiquark g, .quark f, .antiquark f, .quark g, .antiquark g, .quark f, .antiquark f, .gluon, .quark f, .antiquark f, .gluon] }
  side := ![true, true, false, true, true]

/-- **[R.15a.3.E.h2j2b]** `catEarsTriangleLeftFG f g` is a DIS cut graph with `gPower = 2` and fails
[R.15a.3.keep] (two quark-like target legs on one side). -/
theorem catEarsTriangleLeftFG_mem_disGraphs (f g : Fin nf) :
    catEarsTriangleLeftFG f g ∈ disGraphs nf 2 ∧ ¬ Keep (catEarsTriangleLeftFG f g) := by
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
            · exact .tail (.single ⟨0, rfl, rfl⟩) ⟨9, rfl, rfl⟩
            · exact .single ⟨2, rfl, rfl⟩
            · exact .single ⟨0, rfl, rfl⟩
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
        · exact ⟨1, f, rfl, .single ⟨by simp, by simp, 11, rfl, rfl⟩⟩ }
  · have := (keep_iff _).mp h false 2 ⟨⟨rfl, rfl⟩, by simp [CutGraph.isQuarkLike]⟩ 3
      ⟨⟨rfl, rfl⟩, by simp [CutGraph.isQuarkLike]⟩
    exact absurd (congrArg Fin.val this) (by simp)

/-- **[R.15a.3.E.h2j3a] Two-flavor cat's ears with a self-energy bubble `3`–`4` (quark and gluon) on a left target leg, on its photon vertex's side (no cut line): quark line target→`3`→`4`→`1`→target of flavor `f`, the other chain target–`2`–target of flavor `g` (family N4)** (B67, h2j). -/
abbrev catEarsSelfEnergyLeftFG (f g : Fin nf) : CutGraph nf where
  g :=
    { nV := 5
      nH := 14
      vtx := ![0, 0, 0, 0, 1, 1, 2, 2, 3, 3, 3, 4, 4, 4]
      kind := ![.target, .current f, .current g, .qqg f, .qqg f]
      pair := ![9, 4, 7, 6, 1, 11, 3, 2, 12, 0, 13, 5, 8, 10]
      pair_invol := by decide
      field := ![.quark f, .antiquark f, .quark g, .antiquark g, .quark f, .antiquark f, .quark g, .antiquark g, .quark f, .antiquark f, .gluon, .quark f, .antiquark f, .gluon] }
  side := ![true, true, false, true, true]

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

/-- **[R.15a.3.E.h2j4a] Two-flavor cat's ears with a self-energy bubble `3`–`4` (quark and gluon) on a left target leg, on the other side of the cut (the line between the bubble and the photon vertex is cut): quark line target→`3`→`4`→`1`→target of flavor `f`, the other chain target–`2`–target of flavor `g` (family N4)** (B67, h2j). -/
abbrev catEarsSelfEnergyLeftCut (f g : Fin nf) : CutGraph nf where
  g :=
    { nV := 5
      nH := 14
      vtx := ![0, 0, 0, 0, 1, 1, 2, 2, 3, 3, 3, 4, 4, 4]
      kind := ![.target, .current f, .current g, .qqg f, .qqg f]
      pair := ![9, 4, 7, 6, 1, 11, 3, 2, 12, 0, 13, 5, 8, 10]
      pair_invol := by decide
      field := ![.quark f, .antiquark f, .quark g, .antiquark g, .quark f, .antiquark f, .quark g, .antiquark g, .quark f, .antiquark f, .gluon, .quark f, .antiquark f, .gluon] }
  side := ![true, true, false, false, false]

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

/-- **[R.15a.3.E.h2j5a] Two-flavor cat's ears with a self-energy bubble `3`–`4` (quark and gluon) on a left target leg, on its photon vertex's side (no cut line): quark line target→`1`→`3`→`4`→target of flavor `f`, the other chain target–`2`–target of flavor `g` (family N4)** (B67, h2j). -/
abbrev catEarsSelfEnergyLeft'FG (f g : Fin nf) : CutGraph nf where
  g :=
    { nV := 5
      nH := 14
      vtx := ![0, 0, 0, 0, 1, 1, 2, 2, 3, 3, 3, 4, 4, 4]
      kind := ![.target, .current f, .current g, .qqg f, .qqg f]
      pair := ![5, 11, 7, 6, 9, 0, 3, 2, 12, 4, 13, 1, 8, 10]
      pair_invol := by decide
      field := ![.quark f, .antiquark f, .quark g, .antiquark g, .quark f, .antiquark f, .quark g, .antiquark g, .quark f, .antiquark f, .gluon, .quark f, .antiquark f, .gluon] }
  side := ![true, true, false, true, true]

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

/-- **[R.15a.3.E.h2j6a] Two-flavor cat's ears with a self-energy bubble `3`–`4` (quark and gluon) on a left target leg, on the other side of the cut (the line between the bubble and the photon vertex is cut): quark line target→`1`→`3`→`4`→target of flavor `f`, the other chain target–`2`–target of flavor `g` (family N4)** (B67, h2j). -/
abbrev catEarsSelfEnergyLeft'Cut (f g : Fin nf) : CutGraph nf where
  g :=
    { nV := 5
      nH := 14
      vtx := ![0, 0, 0, 0, 1, 1, 2, 2, 3, 3, 3, 4, 4, 4]
      kind := ![.target, .current f, .current g, .qqg f, .qqg f]
      pair := ![5, 11, 7, 6, 9, 0, 3, 2, 12, 4, 13, 1, 8, 10]
      pair_invol := by decide
      field := ![.quark f, .antiquark f, .quark g, .antiquark g, .quark f, .antiquark f, .quark g, .antiquark g, .quark f, .antiquark f, .gluon, .quark f, .antiquark f, .gluon] }
  side := ![true, true, false, false, false]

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

/-- **[R.15a.3.E.h2j7a] Two-flavor cat's ears with a vertex correction at the right photon vertex: quark line target→`3`→`2`→`4`→target of flavor `f`, gluon `3`–`4`, the other chain target–`1`–target of flavor `g` (family N1)** (B67, h2j). -/
abbrev catEarsVertexRightFG (f g : Fin nf) : CutGraph nf where
  g :=
    { nV := 5
      nH := 14
      vtx := ![0, 0, 0, 0, 1, 1, 2, 2, 3, 3, 3, 4, 4, 4]
      kind := ![.target, .current g, .current f, .qqg f, .qqg f]
      pair := ![5, 4, 9, 11, 1, 0, 12, 8, 7, 2, 13, 3, 6, 10]
      pair_invol := by decide
      field := ![.quark g, .antiquark g, .quark f, .antiquark f, .quark g, .antiquark g, .quark f, .antiquark f, .quark f, .antiquark f, .gluon, .quark f, .antiquark f, .gluon] }
  side := ![true, true, false, false, false]

/-- **[R.15a.3.E.h2j7b]** `catEarsVertexRightFG f g` is a DIS cut graph with `gPower = 2` and fails
[R.15a.3.keep] (two quark-like target legs on one side). -/
theorem catEarsVertexRightFG_mem_disGraphs (f g : Fin nf) :
    catEarsVertexRightFG f g ∈ disGraphs nf 2 ∧ ¬ Keep (catEarsVertexRightFG f g) := by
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
            · exact .tail (.single ⟨2, rfl, rfl⟩) ⟨8, rfl, rfl⟩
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
        · exact ⟨2, f, rfl, .single ⟨by simp, by simp, 8, rfl, rfl⟩⟩
        · exact ⟨2, f, rfl, .single ⟨by simp, by simp, 12, rfl, rfl⟩⟩ }
  · have := (keep_iff _).mp h true 0 ⟨⟨rfl, rfl⟩, by simp [CutGraph.isQuarkLike]⟩ 1
      ⟨⟨rfl, rfl⟩, by simp [CutGraph.isQuarkLike]⟩
    exact absurd (congrArg Fin.val this) (by simp)

/-- **[R.15a.3.E.h2j8a] Two-flavor cat's ears with a quark triangle at the right photon vertex: closed quark loop `2`→`3`→`4`→`2` of flavor `f`, gluons target–`3`, target–`4`, the other chain target–`1`–target of flavor `g` (family N2; the reversed loop orientation is the relabelling `3 ↔ 4`)** (B67, h2j). -/
abbrev catEarsTriangleRightFG (f g : Fin nf) : CutGraph nf where
  g :=
    { nV := 5
      nH := 14
      vtx := ![0, 0, 0, 0, 1, 1, 2, 2, 3, 3, 3, 4, 4, 4]
      kind := ![.target, .current g, .current f, .qqg f, .qqg f]
      pair := ![5, 4, 10, 13, 1, 0, 9, 11, 12, 6, 2, 7, 8, 3]
      pair_invol := by decide
      field := ![.quark g, .antiquark g, .gluon, .gluon, .quark g, .antiquark g, .quark f, .antiquark f, .quark f, .antiquark f, .gluon, .quark f, .antiquark f, .gluon] }
  side := ![true, true, false, false, false]

/-- **[R.15a.3.E.h2j8b]** `catEarsTriangleRightFG f g` is a DIS cut graph with `gPower = 2` and fails
[R.15a.3.keep] (two quark-like target legs on one side). -/
theorem catEarsTriangleRightFG_mem_disGraphs (f g : Fin nf) :
    catEarsTriangleRightFG f g ∈ disGraphs nf 2 ∧ ¬ Keep (catEarsTriangleRightFG f g) := by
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
            · exact .tail (.single ⟨2, rfl, rfl⟩) ⟨9, rfl, rfl⟩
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
        · exact ⟨2, f, rfl, .single ⟨by simp, by simp, 9, rfl, rfl⟩⟩
        · exact ⟨2, f, rfl, .single ⟨by simp, by simp, 11, rfl, rfl⟩⟩ }
  · have := (keep_iff _).mp h true 0 ⟨⟨rfl, rfl⟩, by simp [CutGraph.isQuarkLike]⟩ 1
      ⟨⟨rfl, rfl⟩, by simp [CutGraph.isQuarkLike]⟩
    exact absurd (congrArg Fin.val this) (by simp)

/-- **[R.15a.3.E.h2j9a] Two-flavor cat's ears with a self-energy bubble `3`–`4` (quark and gluon) on a right target leg, on its photon vertex's side (no cut line): quark line target→`3`→`4`→`2`→target of flavor `f`, the other chain target–`1`–target of flavor `g` (family N4)** (B67, h2j). -/
abbrev catEarsSelfEnergyRightFG (f g : Fin nf) : CutGraph nf where
  g :=
    { nV := 5
      nH := 14
      vtx := ![0, 0, 0, 0, 1, 1, 2, 2, 3, 3, 3, 4, 4, 4]
      kind := ![.target, .current g, .current f, .qqg f, .qqg f]
      pair := ![5, 4, 9, 6, 1, 0, 3, 11, 12, 2, 13, 7, 8, 10]
      pair_invol := by decide
      field := ![.quark g, .antiquark g, .quark f, .antiquark f, .quark g, .antiquark g, .quark f, .antiquark f, .quark f, .antiquark f, .gluon, .quark f, .antiquark f, .gluon] }
  side := ![true, true, false, false, false]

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

/-- **[R.15a.3.E.h2j10a] Two-flavor cat's ears with a self-energy bubble `3`–`4` (quark and gluon) on a right target leg, on the other side of the cut (the line between the bubble and the photon vertex is cut): quark line target→`3`→`4`→`2`→target of flavor `f`, the other chain target–`1`–target of flavor `g` (family N4)** (B67, h2j). -/
abbrev catEarsSelfEnergyRightCut (f g : Fin nf) : CutGraph nf where
  g :=
    { nV := 5
      nH := 14
      vtx := ![0, 0, 0, 0, 1, 1, 2, 2, 3, 3, 3, 4, 4, 4]
      kind := ![.target, .current g, .current f, .qqg f, .qqg f]
      pair := ![5, 4, 9, 6, 1, 0, 3, 11, 12, 2, 13, 7, 8, 10]
      pair_invol := by decide
      field := ![.quark g, .antiquark g, .quark f, .antiquark f, .quark g, .antiquark g, .quark f, .antiquark f, .quark f, .antiquark f, .gluon, .quark f, .antiquark f, .gluon] }
  side := ![true, true, false, true, true]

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

/-- **[R.15a.3.E.h2j11a] Two-flavor cat's ears with a self-energy bubble `3`–`4` (quark and gluon) on a right target leg, on its photon vertex's side (no cut line): quark line target→`2`→`3`→`4`→target of flavor `f`, the other chain target–`1`–target of flavor `g` (family N4)** (B67, h2j). -/
abbrev catEarsSelfEnergyRight'FG (f g : Fin nf) : CutGraph nf where
  g :=
    { nV := 5
      nH := 14
      vtx := ![0, 0, 0, 0, 1, 1, 2, 2, 3, 3, 3, 4, 4, 4]
      kind := ![.target, .current g, .current f, .qqg f, .qqg f]
      pair := ![5, 4, 7, 11, 1, 0, 9, 2, 12, 6, 13, 3, 8, 10]
      pair_invol := by decide
      field := ![.quark g, .antiquark g, .quark f, .antiquark f, .quark g, .antiquark g, .quark f, .antiquark f, .quark f, .antiquark f, .gluon, .quark f, .antiquark f, .gluon] }
  side := ![true, true, false, false, false]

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

/-- **[R.15a.3.E.h2j12a] Two-flavor cat's ears with a self-energy bubble `3`–`4` (quark and gluon) on a right target leg, on the other side of the cut (the line between the bubble and the photon vertex is cut): quark line target→`2`→`3`→`4`→target of flavor `f`, the other chain target–`1`–target of flavor `g` (family N4)** (B67, h2j). -/
abbrev catEarsSelfEnergyRight'Cut (f g : Fin nf) : CutGraph nf where
  g :=
    { nV := 5
      nH := 14
      vtx := ![0, 0, 0, 0, 1, 1, 2, 2, 3, 3, 3, 4, 4, 4]
      kind := ![.target, .current g, .current f, .qqg f, .qqg f]
      pair := ![5, 4, 7, 11, 1, 0, 9, 2, 12, 6, 13, 3, 8, 10]
      pair_invol := by decide
      field := ![.quark g, .antiquark g, .quark f, .antiquark f, .quark g, .antiquark g, .quark f, .antiquark f, .quark f, .antiquark f, .gluon, .quark f, .antiquark f, .gluon] }
  side := ![true, true, false, true, true]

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

end DISFact.CtGraphs
