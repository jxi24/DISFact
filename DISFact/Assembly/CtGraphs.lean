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
      · exact ⟨2, f, rfl, .refl⟩
    no_target_leg := CutGraph.noTargetLegCorrection_of_forall _ fun v hv => by
      fin_cases v <;> simp [CutGraph.LegVertexOK] at hv }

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
      · exact ⟨2, f, rfl, .refl⟩
    no_target_leg := CutGraph.noTargetLegCorrection_of_forall _ fun v hv => by
      fin_cases v <;> simp [CutGraph.LegVertexOK] at hv }

/-- **[R.15a.3.c7]** The left quark-counterterm handbag satisfies [G.20d] with `gPower = 2`. Old → new (Q-TLEG, project lead 2026-12-22):
membership in `disGraphs nf 2`, now false ([R.15a.3.c18]) → the clauses [G.20d] and `gPower = 2`,
which the evaluator lemmas use. -/
theorem ctQuarkLeft_isDISBase (f : Fin nf) :
    (ctQuarkLeft f).IsDISBase ∧ (ctQuarkLeft f).g.gPower = 2 := by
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

/-- **[R.15a.3.c8]** The right quark-counterterm handbag satisfies [G.20d] with `gPower = 2`. Old → new (Q-TLEG, project lead 2026-12-22):
membership in `disGraphs nf 2`, now false ([R.15a.3.c18]) → the clauses [G.20d] and `gPower = 2`,
which the evaluator lemmas use. -/
theorem ctQuarkRight_isDISBase (f : Fin nf) :
    (ctQuarkRight f).IsDISBase ∧ (ctQuarkRight f).g.gPower = 2 := by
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

/-- **[R.15a.3.c10] Antiquark-flow left current-counterterm handbag** for flavor `f`: the handbag
[R.15a.3.c1] with the fermion flow reversed (every field replaced by its `dual`, same vertices,
pairing and sides), as [H.B1] `antiHandbag` (B63, decision (A), project lead 2026-12-14). -/
abbrev antiCtCurrentLeft (f : Fin nf) : CutGraph nf :=
  ⟨{ (ctCurrentLeft f).g with field := fun h => ((ctCurrentLeft f).g.field h).dual }, (ctCurrentLeft f).side⟩

/-- **[R.15a.3.c11] Antiquark-flow right current-counterterm handbag** for flavor `f`: the handbag
[R.15a.3.c2] with the fermion flow reversed (every field replaced by its `dual`, same vertices,
pairing and sides), as [H.B1] `antiHandbag` (B63, decision (A), project lead 2026-12-14). -/
abbrev antiCtCurrentRight (f : Fin nf) : CutGraph nf :=
  ⟨{ (ctCurrentRight f).g with field := fun h => ((ctCurrentRight f).g.field h).dual }, (ctCurrentRight f).side⟩

/-- **[R.15a.3.c12] Antiquark-flow left quark-counterterm handbag** for flavor `f`: the handbag
[R.15a.3.c3] with the fermion flow reversed (every field replaced by its `dual`, same vertices,
pairing and sides), as [H.B1] `antiHandbag` (B63, decision (A), project lead 2026-12-14). -/
abbrev antiCtQuarkLeft (f : Fin nf) : CutGraph nf :=
  ⟨{ (ctQuarkLeft f).g with field := fun h => ((ctQuarkLeft f).g.field h).dual }, (ctQuarkLeft f).side⟩

/-- **[R.15a.3.c13] Antiquark-flow right quark-counterterm handbag** for flavor `f`: the handbag
[R.15a.3.c4] with the fermion flow reversed (every field replaced by its `dual`, same vertices,
pairing and sides), as [H.B1] `antiHandbag` (B63, decision (A), project lead 2026-12-14). -/
abbrev antiCtQuarkRight (f : Fin nf) : CutGraph nf :=
  ⟨{ (ctQuarkRight f).g with field := fun h => ((ctQuarkRight f).g.field h).dual }, (ctQuarkRight f).side⟩

/-- **[R.15a.3.c14]** The antiquark-flow left current-counterterm handbag [R.15a.3.c10] is a DIS cut
graph with `gPower = 2`. -/
theorem antiCtCurrentLeft_mem_disGraphs (f : Fin nf) : antiCtCurrentLeft f ∈ disGraphs nf 2 := by
  simp only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  have h := (by simpa only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] using
    ctCurrentLeft_mem_disGraphs f : (ctCurrentLeft f).IsDIS ∧ _)
  refine ⟨{ h.1 with
    wf := ?_
    cut_ok := ?_
    no_target_leg := fun X hX => h.1.no_target_leg X ⟨hX.1, hX.2, hX.3, hX.4⟩ }, h.2⟩
  · exact {
      no_external := by intro i; fin_cases i <;> simp
      dual := by intro i; fin_cases i <;> rfl
      no_target_selfloop := h.1.wf.no_target_selfloop
      signature := by
        intro v sig hsig
        fin_cases v <;> cases hsig
        all_goals
          apply Or.inl
          change ({.antiquark f, .quark f} : Multiset (FieldKind nf)) = _
          exact Multiset.cons_swap _ _ _
      ct_pos := h.1.wf.ct_pos
      connected := h.1.wf.connected }
  · intro i _
    fin_cases i <;> trivial

/-- **[R.15a.3.c15]** The antiquark-flow right current-counterterm handbag [R.15a.3.c11] is a DIS cut
graph with `gPower = 2`. -/
theorem antiCtCurrentRight_mem_disGraphs (f : Fin nf) : antiCtCurrentRight f ∈ disGraphs nf 2 := by
  simp only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  have h := (by simpa only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] using
    ctCurrentRight_mem_disGraphs f : (ctCurrentRight f).IsDIS ∧ _)
  refine ⟨{ h.1 with
    wf := ?_
    cut_ok := ?_
    no_target_leg := fun X hX => h.1.no_target_leg X ⟨hX.1, hX.2, hX.3, hX.4⟩ }, h.2⟩
  · exact {
      no_external := by intro i; fin_cases i <;> simp
      dual := by intro i; fin_cases i <;> rfl
      no_target_selfloop := h.1.wf.no_target_selfloop
      signature := by
        intro v sig hsig
        fin_cases v <;> cases hsig
        all_goals
          apply Or.inl
          change ({.antiquark f, .quark f} : Multiset (FieldKind nf)) = _
          exact Multiset.cons_swap _ _ _
      ct_pos := h.1.wf.ct_pos
      connected := h.1.wf.connected }
  · intro i _
    fin_cases i <;> trivial

/-- **[R.15a.3.c16]** The antiquark-flow left quark-counterterm handbag [R.15a.3.c12] satisfies
[G.20d] with `gPower = 2`. Old → new (Q-TLEG, project lead 2026-12-22):
membership in `disGraphs nf 2`, now false ([R.15a.3.c18]) → the clauses [G.20d] and `gPower = 2`,
which the evaluator lemmas use. -/
theorem antiCtQuarkLeft_isDISBase (f : Fin nf) :
    (antiCtQuarkLeft f).IsDISBase ∧ (antiCtQuarkLeft f).g.gPower = 2 := by
  have h := ctQuarkLeft_isDISBase f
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
          change ({.antiquark f, .quark f} : Multiset (FieldKind nf)) = _
          exact Multiset.cons_swap _ _ _
      ct_pos := h.1.wf.ct_pos
      connected := h.1.wf.connected }
  · intro i _
    fin_cases i <;> trivial

/-- **[R.15a.3.c17]** The antiquark-flow right quark-counterterm handbag [R.15a.3.c13] satisfies
[G.20d] with `gPower = 2`. Old → new (Q-TLEG, project lead 2026-12-22):
membership in `disGraphs nf 2`, now false ([R.15a.3.c18]) → the clauses [G.20d] and `gPower = 2`,
which the evaluator lemmas use. -/
theorem antiCtQuarkRight_isDISBase (f : Fin nf) :
    (antiCtQuarkRight f).IsDISBase ∧ (antiCtQuarkRight f).g.gPower = 2 := by
  have h := ctQuarkRight_isDISBase f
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
          change ({.antiquark f, .quark f} : Multiset (FieldKind nf)) = _
          exact Multiset.cons_swap _ _ _
      ct_pos := h.1.wf.ct_pos
      connected := h.1.wf.connected }
  · intro i _
    fin_cases i <;> trivial

/-- **[R.15a.3.c18]** The `ctQuark` handbags are not DIS cut graphs (Q-TLEG, project lead
2026-12-22): the counterterm vertex is a correction on a single target leg [G.20c]. -/
theorem ctQuark_not_isDIS (f : Fin nf) : ¬ (ctQuarkLeft f).IsDIS ∧ ¬ (ctQuarkRight f).IsDIS ∧
    ¬ (antiCtQuarkLeft f).IsDIS ∧ ¬ (antiCtQuarkRight f).IsDIS := by
  have hL : (ctQuarkLeft f).IsTargetLegCorrection {(3 : Fin 4)} :=
    CutGraph.isTargetLegCorrection_singleton (ctQuarkLeft f) (x := (3 : Fin 4)) (t := (7 : Fin 8))
      ⟨by simp, rfl, by simp, by simp⟩ (6 : Fin 8) rfl rfl
      (by intro h hh; fin_cases h <;> simp at hh ⊢)
  have hR : (ctQuarkRight f).IsTargetLegCorrection {(3 : Fin 4)} :=
    CutGraph.isTargetLegCorrection_singleton (ctQuarkRight f) (x := (3 : Fin 4)) (t := (6 : Fin 8))
      ⟨by simp, rfl, by simp, by simp⟩ (7 : Fin 8) rfl rfl
      (by intro h hh; fin_cases h <;> simp at hh ⊢)
  exact ⟨fun h => h.no_target_leg _ hL, fun h => h.no_target_leg _ hR,
    fun h => h.no_target_leg _ ⟨hL.1, hL.2, hL.3, hL.4⟩,
    fun h => h.no_target_leg _ ⟨hR.1, hR.2, hR.3, hR.4⟩⟩

open Classical in
/-- **[R.15a.3.c9] The labellings of a counterterm handbag** `Γ₀`: its relabellings [GE.E33y] by all
vertex and half-edge permutations. -/
noncomputable def labellings (Γ₀ : CutGraph nf) : Finset (CutGraph nf) :=
  (Finset.univ : Finset (Equiv.Perm (Fin Γ₀.g.nV) × Equiv.Perm (Fin Γ₀.g.nH))).image
    fun σ => Γ₀.relabel σ.1 σ.2

end CtGraphs

end DISFact
