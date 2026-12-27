import DISFact.Graphs.GluonPDF

namespace DISFact.GluonPDF

/-- **[G.21]** B44 example in pure glue. Edges (0,2) and (1,5) are
target legs, (3,6) is the cut gluon and (4,7) is the cut Wilson line. -/
abbrev doubleContact : CutGraph 0 where
  g :=
    { nV := 3
      nH := 8
      kind := ![.target, .pdfOp .gluon, .pdfOp .gluon]
      vtx := ![0, 0, 1, 1, 1, 2, 2, 2]
      pair := ![2, 5, 0, 6, 7, 1, 3, 4]
      pair_invol := by decide
      field := ![.gluon, .gluon, .gluon, .gluon, .eikonal, .gluon, .gluon, .eikonal] }
  side := ![true, true, false]

/-- **[G.7]** Exactly the two operator vertices carry the nonlinear signature. -/
theorem doubleContact_slots : ∀ v, doubleContact.g.IsGluonContact v ↔ v = 1 ∨ v = 2 := by
  unfold FGraph.IsGluonContact
  decide

/-- **[G.21]** Both local insertions are compatible with Wilson coverage and
the cut condition. The cut gluon is distinct from the Wilson propagator. -/
theorem doubleContact_valid : doubleContact.IsGluonPDF := by
  refine ⟨⟨by decide, by decide, by decide, ?_, ?_, ?_⟩, ?_, ?_, by decide,
    by decide, ?_, by decide, ?_, ?_,
    CutGraph.noTargetLegCorrection_of_forall _ fun v hv => by
      fin_cases v <;> simp [CutGraph.LegVertexOK, doubleContact] at hv⟩
  · intro v s hs
    by_cases hv : v = 0
    · subst v
      change none = some s at hs
      contradiction
    · have hv' : ∀ u : Fin 3, u ≠ 0 → u = 1 ∨ u = 2 := by decide
      exact Or.inl ((doubleContact_slots v).mpr (hv' v hv))
  · intro v j hj
    have hn : ∀ u, (doubleContact.g.kind u).ctOrder = none := by decide
    rw [hn] at hj
    contradiction
  · intro v w
    by_cases he : v = w
    · subst w; exact .refl
    · have hedge : ∀ u t, u ≠ t → ∃ h, doubleContact.g.vtx h = u ∧
          doubleContact.g.vtx (doubleContact.g.pair h) = t := by decide
      exact .single (hedge v w he)
  · unfold CutGraph.verticesOfKind
    decide
  · exact ⟨1, 2, by decide, rfl, rfl, rfl, rfl, by decide⟩
  · intro h _
    cases doubleContact.g.field h <;> simp [CutGraph.cutSpeciesOK]
  · intro v t ht
    by_cases he : v = t
    · subst t; exact .refl
    · have hedge : ∀ u w, doubleContact.g.kind w = .target → u ≠ w →
          ∃ h, doubleContact.g.vtx h = u ∧ doubleContact.g.vtx (doubleContact.g.pair h) = w ∧
          ¬doubleContact.IsCutEikonal h := by
        unfold CutGraph.IsCutEikonal CutGraph.IsCut
        decide
      exact .single (hedge v t ht he)
  · intro h hh
    have hpath : ∀ e, doubleContact.g.field e = .eikonal →
        doubleContact.g.kind (doubleContact.g.vtx e) = .pdfOp .gluon ∧
        doubleContact.IsCutEikonal e := by
      unfold CutGraph.IsCutEikonal CutGraph.IsCut
      decide
    exact ⟨h, h, h, (hpath h hh).1, hh, .refl, Or.inl rfl, .refl, (hpath h hh).2⟩

/-- **[G.26]** The two contacts give the entire order-two power. This
labelled graph is absent from the original linear enumeration at every order. -/
theorem doubleContact_order_two :
    doubleContact ∈ gluonPDFGraphs 0 2 ∧ ∀ k, doubleContact ∉ pdfGraphs 0 .gluon k := by
  have hc : doubleContact.g.gluonContacts = {1, 2} := by
    ext v
    simp only [FGraph.gluonContacts, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton]
    exact doubleContact_slots v
  constructor
  · simp only [gluonPDFGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    refine ⟨doubleContact_valid, ?_⟩
    rw [FGraph.gluonPower, hc, Finset.card_pair (by decide)]
    decide
  · intro k hk
    simp only [pdfGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hk
    exact hk.1.wf.no_gluon_contact 1 ((doubleContact_slots 1).mpr (Or.inl rfl))

end DISFact.GluonPDF
