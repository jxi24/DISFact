import DISFact.Graphs.CutGraph

/-!
# Gluon PDF graphs with local field-strength insertions (B44)

The half-edge multiset distinguishes the two terms of G⁺ʲ. This avoids
a second labelling of a linear graph. A contact has two gluons and one
Wilson slot, whereas a Wilson emission has one gluon and two Wilson slots.
The old PDF enumeration is recovered by selecting zero contacts.
-/

namespace DISFact

variable {nf : ℕ}

namespace FGraph

variable (G : FGraph nf)

/-- **[G.7]** A local nonlinear gluon operator endpoint in the Q7 basis. -/
def IsGluonContact (v : Fin G.nV) : Prop :=
  G.kind v = .pdfOp .gluon ∧
    (G.halfEdgesAt v).val.map G.field = {.gluon, .gluon, .eikonal}

/-- **[G.8]** Each local field-strength contact carries one factor of g_s. -/
noncomputable def gluonContacts : Finset (Fin G.nV) :=
  open Classical in Finset.univ.filter G.IsGluonContact

/-- **[G.12]** Total coupling power in the enlarged gluon operator basis. -/
noncomputable def gluonPower : ℕ := G.gPower + G.gluonContacts.card

/-- **[G.16]** Only a local gluon contact may depart from the original
signature or its allowed operator mirror. -/
structure GluonWellFormed : Prop where
  no_external : ∀ h, G.pair h ≠ h
  dual : ∀ h, G.field (G.pair h) = (G.field h).dual
  no_target_selfloop : ∀ h, G.kind (G.vtx h) = .target → G.kind (G.vtx (G.pair h)) ≠ .target
  signature : ∀ v sig, (G.kind v).signature = some sig →
    G.IsGluonContact v ∨ (G.halfEdgesAt v).val.map G.field = sig ∨
      ∃ a, G.kind v = .pdfOp a ∧
        (G.halfEdgesAt v).val.map G.field = {a.toField.dual, .eikonal}
  ct_pos : ∀ v j, (G.kind v).ctOrder = some j → 1 ≤ j
  connected : G.Connected

variable {G}

/-- **[G.16]** A contact is never a linear endpoint, even after mirroring. -/
theorem WellFormed.no_gluon_contact (h : G.WellFormed) (v : Fin G.nV) :
    ¬ G.IsGluonContact v := by
  rintro ⟨hv, hs⟩
  have hk : (G.kind v).signature = some ({.gluon, .eikonal} : Multiset (FieldKind nf)) := by
    rw [hv]; rfl
  rcases h.signature v _ hk with he | ⟨a, _, he⟩ <;>
    have hc := congrArg Multiset.card (hs.symm.trans he) <;> simp at hc

/-- **[G.16]** Both the local contact and ordinary signatures respect the
valence bound used by the graph enumeration. -/
theorem GluonWellFormed.nH_le (h : G.GluonWellFormed) : G.nH ≤ 8 * G.nV := by
  apply nH_le_of_valence h.no_target_selfloop
  intro v hv
  obtain ⟨s, hs, hc⟩ := (G.kind v).signature_card_le hv
  rw [Finset.card_def, ← Multiset.card_map G.field]
  rcases h.signature v s hs with hcontact | he | ⟨_, _, he⟩
  · simp [hcontact.2]
  · rwa [he]
  · simp [he]

end FGraph

namespace CutGraph

variable (Γ : CutGraph nf)

/-- **[G.21]** The Q7 gluon PDF with both local operator signatures. The
cut, orientation, reachability and Wilson coverage rules are unchanged. -/
structure IsGluonPDF : Prop where
  wf : Γ.g.GluonWellFormed
  one_target : (Γ.verticesOfKind .target).card = 1
  ops : ∃ v w : Fin Γ.g.nV, v ≠ w ∧ Γ.g.kind v = .pdfOp .gluon ∧ Γ.g.kind w = .pdfOp .gluon ∧
    Γ.side v = true ∧ Γ.side w = false ∧
    ∀ u b, Γ.g.kind u = .pdfOp b → u = v ∨ u = w
  no_current : ∀ v, (Γ.g.kind v).photonFlavor = none
  op_orient : ∀ h, Γ.g.kind (Γ.g.vtx h) = .pdfOp .gluon → Γ.g.field h ≠ .eikonal →
    Γ.g.field h = .gluon
  cut_ok : ∀ h, Γ.IsCut h → cutSpeciesOK true (Γ.g.field h)
  target_side : ∀ v, Γ.g.kind v = .target → Γ.side v = true
  wilson_reach : ∀ v t, Γ.g.kind t = .target →
    Relation.ReflTransGen (fun a b => ∃ h, Γ.g.vtx h = a ∧
      Γ.g.vtx (Γ.g.pair h) = b ∧ ¬Γ.IsCutEikonal h) v t
  wilson_paths : ∀ h, Γ.g.field h = .eikonal → Γ.OnWilsonPath .gluon h
  /-- **[G.21]** Q-TLEG assigns corrections on one target leg to the target amplitude. -/
  no_target_leg : Γ.NoTargetLegCorrection

variable {Γ}

/-- **[G.21]** The linear sector is precisely the old gluon graph predicate. -/
theorem isPDF_gluon_iff :
    Γ.IsPDF .gluon ↔ Γ.IsGluonPDF ∧ Γ.g.gluonContacts = ∅ := by
  constructor
  · intro h
    refine ⟨⟨?_, h.one_target, h.ops, h.no_current, ?_, h.cut_ok, h.target_side,
      h.wilson_reach, h.wilson_paths, h.no_target_leg⟩, ?_⟩
    · exact ⟨h.wf.no_external, h.wf.dual, h.wf.no_target_selfloop,
        fun v s hs => Or.inr (h.wf.signature v s hs), h.wf.ct_pos, h.wf.connected⟩
    · simpa [Parton.toField, FieldKind.dual] using h.op_orient
    · ext v
      simp [FGraph.gluonContacts, h.wf.no_gluon_contact]
  · rintro ⟨h, hempty⟩
    refine ⟨?_, h.one_target, h.ops, h.no_current, ?_, h.cut_ok, h.target_side,
      h.wilson_reach, h.wilson_paths, h.no_target_leg⟩
    · refine ⟨h.wf.no_external, h.wf.dual, h.wf.no_target_selfloop, ?_,
        h.wf.ct_pos, h.wf.connected⟩
      intro v s hs
      exact (h.wf.signature v s hs).resolve_left fun hc => by
        have hm : v ∈ Γ.g.gluonContacts := by simp [FGraph.gluonContacts, hc]
        simp [hempty] at hm
    · simpa [Parton.toField, FieldKind.dual] using h.op_orient

/-- **[G.21]** There is at most one local contact per side. -/
theorem IsGluonPDF.contacts_le_two (h : Γ.IsGluonPDF) : Γ.g.gluonContacts.card ≤ 2 := by
  classical
  obtain ⟨v, w, _, _, _, _, _, hu⟩ := h.ops
  suffices Γ.g.gluonContacts ⊆ ({v, w} : Finset _) from
    le_trans (Finset.card_le_card this) Finset.card_le_two
  intro u hm
  have hc : Γ.g.IsGluonContact u := (Finset.mem_filter.mp hm).2
  simpa only [Finset.mem_insert, Finset.mem_singleton] using hu u .gluon hc.1

end CutGraph

/-- **[G.24]** The gluon operator basis remains finite at every order.
Ordinary power is bounded by the power including the local contacts. -/
theorem finite_gluonPDFGraphs (nf k : ℕ) :
    {Γ : CutGraph nf | Γ.IsGluonPDF ∧ Γ.g.gluonPower = k}.Finite := by
  classical
  apply (CutGraph.finite_bounded nf (8 * (3 + k))).subset
  rintro Γ ⟨hΓ, hk⟩
  suffices hz : (Finset.univ.filter fun u => (Γ.g.kind u).gPower = 0).card ≤ 3 by
    have hv := Γ.g.nV_le_card_zero_add_gPower
    have hh := hΓ.wf.nH_le
    unfold FGraph.gluonPower at hk
    refine ⟨by omega, by omega, fun v => ?_⟩
    have := Γ.g.gPower_kind_le v
    omega
  obtain ⟨v, w, -, hv, hw, -, -, huniq⟩ := hΓ.ops
  calc (Finset.univ.filter fun u => (Γ.g.kind u).gPower = 0).card
      ≤ (Γ.verticesOfKind .target ∪ {v, w}).card := by
        apply Finset.card_le_card
        intro u hu
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
        simp only [Finset.mem_union, CutGraph.verticesOfKind, Finset.mem_filter,
          Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
        have hct := hΓ.wf.ct_pos u
        have hcur := hΓ.no_current u
        cases hk : Γ.g.kind u <;> simp_all [VertexKind.gPower, VertexKind.ctOrder]
    _ ≤ (Γ.verticesOfKind .target).card + ({v, w} : Finset _).card := Finset.card_union_le _ _
    _ ≤ 1 + 2 := by rw [hΓ.one_target]; gcongr; exact Finset.card_le_two
    _ = 3 := rfl

/-- **[G.26]** All labelled gluon PDF graphs at the indicated total order. -/
noncomputable def gluonPDFGraphs (nf k : ℕ) : Finset (CutGraph nf) :=
  (finite_gluonPDFGraphs nf k).toFinset

/-- **[G.26]** Filtering out contacts recovers the original linear enumeration
at the same power, including all graph labels. -/
theorem gluonPDFGraphs_linear (nf k : ℕ) :
    (gluonPDFGraphs nf k).filter (fun Γ => Γ.g.gluonContacts.card = 0) =
      pdfGraphs nf .gluon k := by
  classical
  ext Γ
  simp only [gluonPDFGraphs, pdfGraphs, Finset.mem_filter, Set.Finite.mem_toFinset,
    Set.mem_ofPred_eq, CutGraph.isPDF_gluon_iff, FGraph.gluonPower]
  by_cases h : Γ.g.gluonContacts = ∅
  · simp [h]
  · simp [Finset.card_eq_zero, h]

/-- **[G.26]** Neither the graph set nor its multiplicities change at tree level. -/
theorem gluonPDFGraphs_zero (nf : ℕ) : gluonPDFGraphs nf 0 = pdfGraphs nf .gluon 0 := by
  rw [← gluonPDFGraphs_linear]
  symm
  apply Finset.filter_eq_self.mpr
  intro Γ h
  simp only [gluonPDFGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq,
    FGraph.gluonPower] at h
  exact (Nat.add_eq_zero_iff.mp h.2).2

/-- **[G.26]** The enlarged sum splits into the unchanged linear contribution
and the one- and two-contact contributions, with no duplicate labels. This
identity applies separately to each distribution component. -/
theorem sum_gluonPDFGraphs {M : Type*} [AddCommMonoid M] (nf k : ℕ) (f : CutGraph nf → M) :
    (∑ Γ ∈ gluonPDFGraphs nf k, f Γ) =
      (∑ Γ ∈ pdfGraphs nf .gluon k, f Γ) +
      (∑ Γ ∈ (gluonPDFGraphs nf k).filter (fun Γ => Γ.g.gluonContacts.card = 1), f Γ) +
      (∑ Γ ∈ (gluonPDFGraphs nf k).filter (fun Γ => Γ.g.gluonContacts.card = 2), f Γ) := by
  rw [← gluonPDFGraphs_linear nf k]
  simp only [Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun Γ hΓ => ?_
  simp only [gluonPDFGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hΓ
  have hle := hΓ.1.contacts_le_two
  interval_cases Γ.g.gluonContacts.card <;> simp

end DISFact
