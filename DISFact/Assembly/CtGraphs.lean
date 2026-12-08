import DISFact.Graphs.RelabelValue

/-!
# The counterterm handbag graphs ([R.15a.3.p2], B54)

At `gPower = 2` the counterterm graphs with a nonzero dim-reg value are the handbag [G.43] with one
counterterm vertex of order 1: `ctCurrent` at a photon vertex, or `ctQuark` on the uncut quark line
between the target and a photon vertex (B54, "What the evaluator gives"). The representatives and
their labellings are defined here; the pairing [R.15a.3.p2f] is stated in `Factorize.lean`.
-/

namespace DISFact

variable {nf : ℕ}

namespace CtGraphs

/-- **[R.15a.3.c1] Handbag with the current counterterm on the left** for flavor `f`: the handbag
[G.43] with vertex `1` (left photon vertex) of kind `ctCurrent f 1`. -/
abbrev ctCurrentLeft (f : Fin nf) : CutGraph nf where
  g :=
    { nV := 3
      nH := 6
      vtx := ![0, 0, 1, 1, 2, 2]
      kind := ![.target, .ctCurrent f 1, .current f]
      pair := ![3, 4, 5, 0, 1, 2]
      pair_invol := by decide
      field := ![.quark f, .antiquark f, .quark f, .antiquark f, .quark f, .antiquark f] }
  side := ![true, true, false]

/-- **[R.15a.3.c2] Handbag with the current counterterm on the right** for flavor `f`. -/
abbrev ctCurrentRight (f : Fin nf) : CutGraph nf where
  g :=
    { nV := 3
      nH := 6
      vtx := ![0, 0, 1, 1, 2, 2]
      kind := ![.target, .current f, .ctCurrent f 1]
      pair := ![3, 4, 5, 0, 1, 2]
      pair_invol := by decide
      field := ![.quark f, .antiquark f, .quark f, .antiquark f, .quark f, .antiquark f] }
  side := ![true, true, false]

/-- **[R.15a.3.c3] Handbag with the quark counterterm on the left target line** for flavor `f`:
vertices `0` target, `1` current (left), `2` current (right), `3` `ctQuark f 1` (left). Lines:
target–`3`, `3`–`1`, `1`–`2` (cut), `2`–target. Partner of [R.15a.3.c1]. -/
abbrev ctQuarkLeft (f : Fin nf) : CutGraph nf where
  g :=
    { nV := 4
      nH := 8
      vtx := ![0, 0, 1, 1, 2, 2, 3, 3]
      kind := ![.target, .current f, .current f, .ctQuark f 1]
      pair := ![7, 4, 5, 6, 1, 2, 3, 0]
      pair_invol := by decide
      field := ![.quark f, .antiquark f, .quark f, .antiquark f, .quark f, .antiquark f,
        .quark f, .antiquark f] }
  side := ![true, true, false, true]

/-- **[R.15a.3.c4] Handbag with the quark counterterm on the right target line** for flavor `f`:
vertex `3` is `ctQuark f 1` (right) on the line `2`–target. Partner of [R.15a.3.c2]. -/
abbrev ctQuarkRight (f : Fin nf) : CutGraph nf where
  g :=
    { nV := 4
      nH := 8
      vtx := ![0, 0, 1, 1, 2, 2, 3, 3]
      kind := ![.target, .current f, .current f, .ctQuark f 1]
      pair := ![3, 6, 5, 0, 7, 2, 1, 4]
      pair_invol := by decide
      field := ![.quark f, .antiquark f, .quark f, .antiquark f, .quark f, .antiquark f,
        .quark f, .antiquark f] }
  side := ![true, true, false, false]

/-- **[R.15a.3.c5]** The left current-counterterm handbag is a DIS cut graph with `gPower = 2`. -/
theorem ctCurrentLeft_mem_disGraphs (f : Fin nf) : ctCurrentLeft f ∈ disGraphs nf 2 := by
  simp only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  refine ⟨?_, by simp [FGraph.gPower, Fin.sum_univ_three, VertexKind.gPower]⟩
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
      cases s; exacts [⟨1, rfl, rfl⟩, ⟨0, rfl, rfl⟩]
    photon_reach := by
      intro v hv; fin_cases v
      · simp at hv
      · exact ⟨1, f, rfl, .refl⟩
      · exact ⟨2, f, rfl, .refl⟩ }

/-- **[R.15a.3.c6]** The right current-counterterm handbag is a DIS cut graph with `gPower = 2`. -/
theorem ctCurrentRight_mem_disGraphs (f : Fin nf) : ctCurrentRight f ∈ disGraphs nf 2 := by
  simp only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  refine ⟨?_, by simp [FGraph.gPower, Fin.sum_univ_three, VertexKind.gPower]⟩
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
      cases s; exacts [⟨1, rfl, rfl⟩, ⟨0, rfl, rfl⟩]
    photon_reach := by
      intro v hv; fin_cases v
      · simp at hv
      · exact ⟨1, f, rfl, .refl⟩
      · exact ⟨2, f, rfl, .refl⟩ }

/-- **[R.15a.3.c7]** The left quark-counterterm handbag is a DIS cut graph with `gPower = 2`. -/
theorem ctQuarkLeft_mem_disGraphs (f : Fin nf) : ctQuarkLeft f ∈ disGraphs nf 2 := by
  simp only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  refine ⟨?_, by simp [FGraph.gPower, Fin.sum_univ_four, VertexKind.gPower]⟩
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
          · exact .tail (.single ⟨0, rfl, rfl⟩) ⟨6, rfl, rfl⟩
          · exact .single ⟨1, rfl, rfl⟩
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
      cases s; exacts [⟨1, rfl, rfl⟩, ⟨0, rfl, rfl⟩]
    photon_reach := by
      intro v hv; fin_cases v
      · simp at hv
      · exact ⟨1, f, rfl, .refl⟩
      · exact ⟨2, f, rfl, .refl⟩
      · exact ⟨1, f, rfl, .single ⟨by simp, by simp, 6, rfl, rfl⟩⟩ }

/-- **[R.15a.3.c8]** The right quark-counterterm handbag is a DIS cut graph with `gPower = 2`. -/
theorem ctQuarkRight_mem_disGraphs (f : Fin nf) : ctQuarkRight f ∈ disGraphs nf 2 := by
  simp only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  refine ⟨?_, by simp [FGraph.gPower, Fin.sum_univ_four, VertexKind.gPower]⟩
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
          · exact .tail (.single ⟨1, rfl, rfl⟩) ⟨7, rfl, rfl⟩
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
      cases s; exacts [⟨1, rfl, rfl⟩, ⟨0, rfl, rfl⟩]
    photon_reach := by
      intro v hv; fin_cases v
      · simp at hv
      · exact ⟨1, f, rfl, .refl⟩
      · exact ⟨2, f, rfl, .refl⟩
      · exact ⟨2, f, rfl, .single ⟨by simp, by simp, 7, rfl, rfl⟩⟩ }

open Classical in
/-- **[R.15a.3.c9] The labellings of a counterterm handbag** `Γ₀`: its relabellings [GE.E33y] by all
vertex and half-edge permutations. -/
noncomputable def labellings (Γ₀ : CutGraph nf) : Finset (CutGraph nf) :=
  (Finset.univ : Finset (Equiv.Perm (Fin Γ₀.g.nV) × Equiv.Perm (Fin Γ₀.g.nH))).image
    fun σ => Γ₀.relabel σ.1 σ.2

end CtGraphs

end DISFact
