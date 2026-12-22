import DISFact.Assembly.OrderOneTargetOnlyScope
import DISFact.Assembly.OrderOnePdfVanish

/-! # Target-only insertions: the labelling classes (B90 (A))

Representatives [P4.h8.d5] (DIS) and [P4.h8.d6] (PDF) of the target-only insertions, indexed by
flavour, side of the insertion and fermion orientation: membership, disjointness and the
classification of the order-one graphs with a target-only insertion. -/

namespace DISFact

open _root_.DISFact.GE CtGraphs Classical

variable {nf : ℕ}

/-- **[P4.h8.d5]** DIS graph with a target-only insertion (B90 (A)): the target's gluon and one quark
leg join at the `qqg` vertex `3`, next to the current `1`, both on the side `left` of the cut. For
`left = true`, `anti = false` this is [P4.h8.d3]. -/
abbrev targetOnlyDIS (f : Fin nf) (left anti : Bool) : CutGraph nf where
  g :=
    { nV := 4
      nH := 10
      vtx := ![0, 0, 0, 1, 1, 2, 2, 3, 3, 3]
      kind := ![.target, .current f, .current f, .qqg f]
      pair := ![7, 6, 9, 8, 5, 4, 1, 0, 3, 2]
      pair_invol := by decide
      field := fun h =>
        let fields : Fin 10 → FieldKind nf :=
          ![.quark f, .antiquark f, .gluon, .antiquark f, .quark f, .antiquark f,
            .quark f, .antiquark f, .quark f, .gluon]
        if left == anti then (fields h).dual else fields h }
  side := ![true, left, !left, left]

/-- **[P4.h8.d6]** PDF graph with the same target-only insertion (B90 (A)): the `qqg` vertex `3` is
next to the operator `1`, both on the side `left` of the cut. For `left = true`, `anti = false`
this is [P4.h8.d4]. -/
abbrev targetOnlyPDF (f : Fin nf) (left anti : Bool) : CutGraph nf where
  g :=
    { nV := 4
      nH := 10
      vtx := ![0, 0, 0, 1, 1, 2, 2, 3, 3, 3]
      kind := let a := if anti then Parton.antiquark f else Parton.quark f
        ![.target, .pdfOp a, .pdfOp a, .qqg f]
      pair := ![7, 5, 9, 8, 6, 1, 4, 0, 3, 2]
      pair_invol := by decide
      field := fun h =>
        let fields : Fin 10 → FieldKind nf :=
          ![.quark f, .antiquark f, .gluon, .antiquark f, .eikonal, .quark f,
            .eikonal, .antiquark f, .quark f, .gluon]
        if left == anti then (fields h).dual else fields h }
  side := ![true, left, !left, left]

/-- **[P4.h8.s1.z18]** The representative [P4.h8.d5] is an order-one DIS graph. -/
theorem targetOnlyDIS_mem (f : Fin nf) (left anti : Bool) :
    targetOnlyDIS f left anti ∈ disGraphs nf 1 := by
  simp only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  refine ⟨?_, by simp [FGraph.gPower, Fin.sum_univ_four, VertexKind.gPower]⟩
  have hne : (1 : Fin 4) ≠ 2 := by decide
  cases anti <;> cases left
  all_goals exact
    { wf :=
        { no_external := by intro h; fin_cases h <;> simp
          dual := by intro h; fin_cases h <;> rfl
          no_target_selfloop := by intro h; fin_cases h <;> simp
          signature := by
            intro v sig hsig
            fin_cases v <;> cases hsig
            all_goals first
              | exact .inl rfl
              | exact .inl (show ({.antiquark f, .quark f, .gluon} : Multiset (FieldKind nf)) = _
                  from Multiset.cons_swap _ _ _)
              | exact .inl (show ({.antiquark f, .quark f} : Multiset (FieldKind nf)) = _
                  from Multiset.cons_swap _ _ _)
          ct_pos := by intro v j; fin_cases v <;> simp [VertexKind.ctOrder]
          connected := FGraph.connected_of_root _ 0 fun v => by
            fin_cases v
            · rfl
            · exact .tail (.single ⟨0, rfl, rfl⟩) ⟨8, rfl, rfl⟩
            · exact .single ⟨1, rfl, rfl⟩
            · exact .single ⟨0, rfl, rfl⟩ }
      one_target := Finset.card_eq_one.mpr ⟨0, by
        ext v; fin_cases v <;> simp [CutGraph.verticesOfKind]⟩
      currents := by
        first
        | exact ⟨f, f, 1, 2, hne, rfl, rfl, rfl, rfl, by
            intro u f'' hu; fin_cases u <;> simp_all⟩
        | exact ⟨f, f, 2, 1, hne.symm, rfl, rfl, rfl, rfl, by
            intro u f'' hu; fin_cases u <;> simp_all⟩
      no_eikonal := by intro v; fin_cases v <;> simp
      no_pdfOp := by intro v a; fin_cases v <;> simp
      cut_ok := by intro h _; fin_cases h <;> trivial
      target_side := by intro v hv; fin_cases v <;> simp_all
      target_cut := by
        intro v hv s; fin_cases v <;> simp at hv
        cases s
        all_goals first | exact ⟨1, rfl, rfl⟩ | exact ⟨0, rfl, rfl⟩
      photon_reach := by
        intro v hv; fin_cases v
        · simp at hv
        · exact ⟨1, f, rfl, .refl⟩
        · exact ⟨2, f, rfl, .refl⟩
        · exact ⟨1, f, rfl, .single ⟨by simp, by simp, 8, rfl, rfl⟩⟩ }

set_option maxHeartbeats 1000000 in
/-- **[P4.h8.s2.z37]** The representative [P4.h8.d6] is an order-one PDF graph of its parton. -/
theorem targetOnlyPDF_mem (f : Fin nf) (left anti : Bool) :
    targetOnlyPDF f left anti ∈ pdfGraphs nf (orderOneParton f anti) 1 := by
  simp only [pdfGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  refine ⟨?_, by simp [FGraph.gPower, Fin.sum_univ_four, VertexKind.gPower]⟩
  have hcut : (targetOnlyPDF f left anti).IsCutEikonal (4 : Fin 10) := by
    cases anti <;> cases left <;> simp [CutGraph.IsCutEikonal, CutGraph.IsCut, FieldKind.dual]
  have hnE : ∀ h : Fin 10, h = 3 ∨ h = 5 ∨ h = 7 → ¬(targetOnlyPDF f left anti).IsCutEikonal h := by
    rintro h (rfl | rfl | rfl) hE <;> cases anti <;> cases left <;>
      simp [CutGraph.IsCutEikonal, FieldKind.dual] at hE
  have h30 : Relation.ReflTransGen (fun a b => ∃ h, (targetOnlyPDF f left anti).g.vtx h = a ∧
      (targetOnlyPDF f left anti).g.vtx ((targetOnlyPDF f left anti).g.pair h) = b ∧
      ¬(targetOnlyPDF f left anti).IsCutEikonal h) (3 : Fin 4) (0 : Fin 4) :=
    .single ⟨7, rfl, rfl, hnE 7 (by simp)⟩
  have hne : (1 : Fin 4) ≠ 2 := by decide
  cases anti <;> cases left
  all_goals exact
    { wf :=
        { no_external := by intro h; fin_cases h <;> simp
          dual := by intro h; fin_cases h <;> rfl
          no_target_selfloop := by intro h; fin_cases h <;> simp
          signature := by
            intro v sig hsig
            fin_cases v
            · cases hsig
            all_goals cases hsig
            all_goals first
              | exact .inl rfl
              | exact .inr ⟨_, rfl, rfl⟩
              | exact .inl (show ({.antiquark f, .quark f, .gluon} : Multiset (FieldKind nf)) = _
                  from Multiset.cons_swap _ _ _)
          ct_pos := by intro v j; fin_cases v <;> simp [VertexKind.ctOrder]
          connected := FGraph.connected_of_root _ 0 fun v => by
            fin_cases v
            · rfl
            · exact .tail (.single ⟨0, rfl, rfl⟩) ⟨8, rfl, rfl⟩
            · exact .single ⟨1, rfl, rfl⟩
            · exact .single ⟨0, rfl, rfl⟩ }
      one_target := Finset.card_eq_one.mpr ⟨0, by
        ext v; fin_cases v <;> simp [CutGraph.verticesOfKind]⟩
      ops := by
        first
        | exact ⟨1, 2, hne, rfl, rfl, rfl, rfl, by
            intro u b hu; fin_cases u <;> simp_all⟩
        | exact ⟨2, 1, hne.symm, rfl, rfl, rfl, rfl, by
            intro u b hu; fin_cases u <;> simp_all⟩
      no_current := by intro v; fin_cases v <;> rfl
      op_orient := by
        intro h hk he; fin_cases h <;> simp_all [orderOneParton, Parton.toField, FieldKind.dual]
      cut_ok := by intro h _; fin_cases h <;> trivial
      target_side := by intro v hv; fin_cases v <;> simp_all
      wilson_reach := by
        intro v t ht
        have h : t = 0 := by fin_cases t <;> simp_all
        subst t
        fin_cases v
        · rfl
        · exact .head ⟨3, rfl, rfl, hnE 3 (by simp)⟩ h30
        · exact .single ⟨5, rfl, rfl, hnE 5 (by simp)⟩
        · exact h30
      wilson_paths := by
        intro h hh
        fin_cases h <;> simp [FieldKind.dual] at hh
        · exact ⟨4, 4, 4, rfl, rfl, .refl, .inl rfl, .refl, hcut⟩
        · exact ⟨4, 4, 4, rfl, rfl, .refl, .inr rfl, .refl, hcut⟩ }

/-! ### Labellings -/

/-- **[P4.h8.s1.z19]** The labellings of [P4.h8.d5] are order-one DIS graphs. -/
theorem targetOnlyDISLabellings_subset (f : Fin nf) (left anti : Bool) :
    CtGraphs.labellings (targetOnlyDIS f left anti) ⊆ disGraphs nf 1 := by
  intro Γ hΓ
  obtain ⟨⟨σV, σH⟩, -, rfl⟩ := Finset.mem_image.mp hΓ
  have h₀ := targetOnlyDIS_mem f left anti
  simp only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at h₀ ⊢
  exact ⟨h₀.1.relabel σV σH, (CutGraph.gPower_relabel _ _ _).trans h₀.2⟩

/-- **[P4.h8.s2.z38]** The labellings of [P4.h8.d6] are order-one PDF graphs of its parton. -/
theorem targetOnlyPDFLabellings_subset (f : Fin nf) (left anti : Bool) :
    CtGraphs.labellings (targetOnlyPDF f left anti) ⊆ pdfGraphs nf (orderOneParton f anti) 1 := by
  intro Γ hΓ
  obtain ⟨⟨σV, σH⟩, -, rfl⟩ := Finset.mem_image.mp hΓ
  have h₀ := targetOnlyPDF_mem f left anti
  simp only [pdfGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at h₀ ⊢
  exact ⟨h₀.1.relabel σV σH, (CutGraph.gPower_relabel _ _ _).trans h₀.2⟩

/-- **[P4.h8.s4.h1]** Each representative [P4.h8.d5] has the full labelling orbit. -/
theorem card_targetOnlyDISLabellings (f : Fin nf) (left anti : Bool) :
    (CtGraphs.labellings (targetOnlyDIS f left anti)).card =
      Nat.factorial 4 * Nat.factorial 10 := by
  apply CtGraphs.card_labellings_of_rigid_incidence
  · intro v w
    cases left <;> fin_cases v <;> fin_cases w <;> simp [targetOnlyDIS]
  · intro a b
    cases left <;> cases anti <;> fin_cases a <;> fin_cases b <;> simp [targetOnlyDIS, FieldKind.dual]

/-- **[P4.h8.s4.h2]** Each representative [P4.h8.d6] has the full labelling orbit. -/
theorem card_targetOnlyPDFLabellings (f : Fin nf) (left anti : Bool) :
    (CtGraphs.labellings (targetOnlyPDF f left anti)).card =
      Nat.factorial 4 * Nat.factorial 10 := by
  apply CtGraphs.card_labellings_of_rigid_incidence
  · intro v w
    cases left <;> cases anti <;> fin_cases v <;> fin_cases w <;> simp [targetOnlyPDF]
  · intro a b
    cases left <;> cases anti <;> fin_cases a <;> fin_cases b <;> simp [targetOnlyPDF, FieldKind.dual]

/-- **[P4.h8.s1.z20]** `IsTargetOnlyInsertion` is invariant under relabelling. -/
theorem isTargetOnlyInsertion_relabel (Γ : CutGraph nf) (σV : Equiv.Perm (Fin Γ.g.nV))
    (σH : Equiv.Perm (Fin Γ.g.nH)) :
    IsTargetOnlyInsertion (Γ.relabel σV σH) ↔ IsTargetOnlyInsertion Γ := by
  constructor
  · rintro ⟨hg, hq, h1, ⟨f, h2⟩, h3, h4, h5, h6⟩
    exact ⟨σH.symm hg, σH.symm hq, by simpa [CutGraph.relabel] using h1,
      ⟨f, by simpa [CutGraph.relabel] using h2⟩, by simpa [CutGraph.relabel] using h3,
      by simpa [CutGraph.relabel] using h4, by simpa [CutGraph.relabel] using h5,
      by simpa [CutGraph.relabel] using h6⟩
  · rintro ⟨hg, hq, h1, ⟨f, h2⟩, h3, h4, h5, h6⟩
    exact ⟨σH hg, σH hq, by simpa [CutGraph.relabel] using h1,
      ⟨f, by simpa [CutGraph.relabel] using h2⟩, by simpa [CutGraph.relabel] using h3,
      by simpa [CutGraph.relabel] using h4, by simpa [CutGraph.relabel] using h5,
      by simpa [CutGraph.relabel] using h6⟩

/-- **[P4.h8.s1.z21]** The invariants [P4.h8.s1.m4], [P4.h8.s1.m6] and [P4.h8.s1.z1] agree on two
labelling classes sharing a graph. -/
private theorem invariants_of_mem {Γ Γ₀ Γ₁ : CutGraph nf}
    (h₀ : Γ ∈ CtGraphs.labellings Γ₀) (h₁ : Γ ∈ CtGraphs.labellings Γ₁) :
    (∀ k s, HasSideVtx Γ₀ k s → HasSideVtx Γ₁ k s) ∧
      (∀ φ, HasLeftTargetLeg Γ₀ φ → HasLeftTargetLeg Γ₁ φ) ∧
      (IsTargetOnlyInsertion Γ₀ → IsTargetOnlyInsertion Γ₁) := by
  obtain ⟨σ, -, rfl⟩ := Finset.mem_image.mp h₀
  obtain ⟨τ, -, he⟩ := Finset.mem_image.mp h₁
  refine ⟨fun k s h => ?_, fun φ h => ?_, fun h => ?_⟩
  · have := (hasSideVtx_relabel Γ₀ σ.1 σ.2 k s).2 h
    rw [← he] at this
    exact (hasSideVtx_relabel Γ₁ τ.1 τ.2 k s).1 this
  · have := (hasLeftTargetLeg_relabel Γ₀ σ.1 σ.2 φ).2 h
    rw [← he] at this
    exact (hasLeftTargetLeg_relabel Γ₁ τ.1 τ.2 φ).1 this
  · have := (isTargetOnlyInsertion_relabel Γ₀ σ.1 σ.2).2 h
    rw [← he] at this
    exact (isTargetOnlyInsertion_relabel Γ₁ τ.1 τ.2).1 this

/-- **[P4.h8.s1.z22]** The representative [P4.h8.d5] is a target-only insertion [P4.h8.s1.z1]. -/
theorem targetOnlyDIS_isTargetOnly (f : Fin nf) (left anti : Bool) :
    IsTargetOnlyInsertion (targetOnlyDIS f left anti) :=
  ⟨9, 7, rfl, ⟨f, rfl⟩, by cases left <;> cases anti <;> rfl,
    by cases left <;> cases anti <;> trivial, rfl, rfl⟩

/-- **[P4.h8.s2.z39]** The representative [P4.h8.d6] is a target-only insertion [P4.h8.s1.z1]. -/
theorem targetOnlyPDF_isTargetOnly (f : Fin nf) (left anti : Bool) :
    IsTargetOnlyInsertion (targetOnlyPDF f left anti) :=
  ⟨9, 7, rfl, ⟨f, rfl⟩, by cases left <;> cases anti <;> rfl,
    by cases left <;> cases anti <;> trivial, rfl, rfl⟩

/-- **[P4.h8.s1.z23]** A cut-adjacent representative is no target-only insertion. -/
theorem not_isTargetOnly_adjacent (f : Fin nf) (left anti : Bool) :
    ¬ IsTargetOnlyInsertion (orderOneAdjacentGraph f left anti) := by
  rintro ⟨hg, hq, h1, ⟨f', h2⟩, h3, h4, h5, h6⟩
  have hx : ∀ e : Fin 10, (orderOneAdjacentGraph f left anti).g.vtx e = 3 →
      (orderOneAdjacentGraph f left anti).g.kind
        ((orderOneAdjacentGraph f left anti).g.vtx
          ((orderOneAdjacentGraph f left anti).g.pair e)) = .target → e = 9 := by
    intro e he hk
    fin_cases e <;> simp_all [orderOneAdjacentGraph]
  have hv : (orderOneAdjacentGraph f left anti).g.vtx hg = 3 := by
    generalize (orderOneAdjacentGraph f left anti).g.vtx hg = v at h2
    revert v
    intro v h2
    fin_cases v <;> simp_all [orderOneAdjacentGraph]
  have e1 := hx hg hv h5
  have e2 := hx hq (h1.trans hv) h6
  subst e1; subst e2
  cases anti <;> simp [orderOneAdjacentGraph, CutGraph.isQuarkLike, FieldKind.dual] at h4

/-- **[P4.h8.s2.z40]** A one-emission Wilson representative is no target-only insertion. -/
theorem not_isTargetOnly_wilson (f : Fin nf) (left anti : Bool) :
    ¬ IsTargetOnlyInsertion (orderOneWilsonGraph f left anti) := by
  rintro ⟨hg, -, -, ⟨f', h2⟩, -⟩
  generalize (orderOneWilsonGraph f left anti).g.vtx hg = v at h2
  fin_cases v <;> simp_all [orderOneWilsonGraph]

/-- **[P4.h8.s1.z24]** The labelling classes of the representatives [P4.h8.d5] are disjoint. -/
theorem eq_of_mem_targetOnlyDISLabellings {Γ : CutGraph nf} {f f' : Fin nf}
    {left left' anti anti' : Bool}
    (h : Γ ∈ CtGraphs.labellings (targetOnlyDIS f left anti))
    (h' : Γ ∈ CtGraphs.labellings (targetOnlyDIS f' left' anti')) :
    f' = f ∧ left' = left ∧ anti' = anti := by
  obtain ⟨hv, hl, -⟩ := invariants_of_mem h h'
  obtain ⟨v, hvk, hvs⟩ := hv (.qqg f) left ⟨3, rfl, rfl⟩
  have hf : f' = f ∧ left' = left := by
    fin_cases v <;> simp_all
  obtain ⟨rfl, rfl⟩ := hf
  refine ⟨rfl, rfl, ?_⟩
  obtain ⟨e, hek, hes, hef⟩ := hl (if anti then .antiquark f' else .quark f') (by
    cases left'
    · exact ⟨1, rfl, rfl, by cases anti <;> rfl⟩
    · exact ⟨0, rfl, rfl, by cases anti <;> rfl⟩)
  cases anti <;> cases anti' <;> cases left' <;> fin_cases e <;> simp_all [FieldKind.dual]

/-- **[P4.h8.s1.z25]** The target-only classes are disjoint from the cut-adjacent ones. -/
theorem not_mem_adjacent_of_mem_targetOnlyDIS {Γ : CutGraph nf} {f f' : Fin nf}
    {left left' anti anti' : Bool}
    (h : Γ ∈ CtGraphs.labellings (targetOnlyDIS f left anti)) :
    Γ ∉ CtGraphs.labellings (orderOneAdjacentGraph f' left' anti') := fun h' =>
  not_isTargetOnly_adjacent f' left' anti'
    ((invariants_of_mem h h').2.2 (targetOnlyDIS_isTargetOnly f left anti))

/-- **[P4.h8.s2.z41]** The labelling classes of [P4.h8.d6] for one parton are disjoint. -/
theorem eq_of_mem_targetOnlyPDFLabellings {Γ : CutGraph nf} {f : Fin nf} {left left' anti : Bool}
    (h : Γ ∈ CtGraphs.labellings (targetOnlyPDF f left anti))
    (h' : Γ ∈ CtGraphs.labellings (targetOnlyPDF f left' anti)) : left' = left := by
  obtain ⟨hv, -⟩ := invariants_of_mem h h'
  obtain ⟨v, hvk, hvs⟩ := hv (.qqg f) left ⟨3, rfl, rfl⟩
  fin_cases v <;> simp_all

/-- **[P4.h8.s2.z42]** The target-only classes are disjoint from the one-emission Wilson ones. -/
theorem not_mem_wilson_of_mem_targetOnlyPDF {Γ : CutGraph nf} {f f' : Fin nf}
    {left left' anti anti' : Bool}
    (h : Γ ∈ CtGraphs.labellings (targetOnlyPDF f left anti)) :
    Γ ∉ CtGraphs.labellings (orderOneWilsonGraph f' left' anti') := fun h' =>
  not_isTargetOnly_wilson f' left' anti'
    ((invariants_of_mem h h').2.2 (targetOnlyPDF_isTargetOnly f left anti))

end DISFact
