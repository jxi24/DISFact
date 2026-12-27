import DISFact.Graphs.GluonPDFRealSum

namespace DISFact.GluonPDF

open _root_.DISFact.GE

variable {nf : ℕ} {Γ : CutGraph nf}

/-- **[G.38]** At zero ordinary coupling power only the target and
the two gluon operators are allowed by the PDF signature. -/
theorem free_vertex (ok : Γ.IsGluonPDF) (v : Fin Γ.g.nV)
    (zero : (Γ.g.kind v).gPower = 0) :
    Γ.g.kind v = .target ∨ Γ.g.kind v = .pdfOp .gluon := by
  obtain ⟨x, y, _, hx, hy, _, _, hu⟩ := ok.ops
  have op (b) (e : Γ.g.kind v = .pdfOp b) : b = .gluon := by
    rcases hu v b e with rfl | rfl
    · exact VertexKind.pdfOp.inj (e.symm.trans hx)
    · exact VertexKind.pdfOp.inj (e.symm.trans hy)
  have ct := ok.wf.ct_pos v
  have cur := ok.no_current v
  cases e : Γ.g.kind v <;> simp [e, VertexKind.gPower, VertexKind.ctOrder] at zero ct cur ⊢
    <;> first | exact op _ e | omega

/-- **[G.38]** In a two-gluon target graph, a field other than a gluon
or a Wilson line must be incident to an interaction vertex. -/
theorem matter_incident (ok : Γ.IsGluonPDF) (legs : partonicTreeLegs Γ .gluon)
    (h : Fin Γ.g.nH) (hg : Γ.g.field h ≠ .gluon) (he : Γ.g.field h ≠ .eikonal) :
    (Γ.g.kind (Γ.g.vtx h)).gPower ≠ 0 := by
  intro zero
  apply hg
  rcases free_vertex ok _ zero with ht | hp
  · obtain ⟨l, r, fl, fr, _, _, targets⟩ := gluon_legs legs
    rcases (targets h).mp ht with e | e
    · exact e.symm ▸ fl
    · exact e.symm ▸ fr
  · exact ok.op_orient h hp he

/-- **[G.38]** A single contact leaves only one cubic vertex. Every
fermion or ghost line is therefore an uncut self-loop at that vertex. -/
theorem matter_loop (ok : Γ.IsGluonPDF) (legs : partonicTreeLegs Γ .gluon)
    (order : Γ.g.gluonPower = 2) (count : Γ.g.gluonContacts.card = 1)
    (h : Fin Γ.g.nH) (hg : Γ.g.field h ≠ .gluon) (he : Γ.g.field h ≠ .eikonal) :
    Γ.g.pair h ≠ h ∧ Γ.g.vtx (Γ.g.pair h) = Γ.g.vtx h ∧ ¬Γ.IsCut h := by
  obtain ⟨v, _, unique⟩ := one_contact_vertex ok order count
  have atV (k : Fin Γ.g.nH) (g : Γ.g.field k ≠ .gluon) (e : Γ.g.field k ≠ .eikonal) :
      Γ.g.vtx k = v := by
    by_contra ne
    exact matter_incident ok legs k g e (unique _ ne)
  have dual : Γ.g.field (Γ.g.pair h) ≠ .gluon ∧ Γ.g.field (Γ.g.pair h) ≠ .eikonal := by
    rw [ok.wf.dual]
    cases hh : Γ.g.field h <;> simp [hh, FieldKind.dual] at hg he ⊢
  have same := (atV _ dual.1 dual.2).trans (atV _ hg he).symm
  exact ⟨ok.wf.no_external h, same, fun hc => hc.2.2 (by rw [same])⟩

/-- **[G.38]** The production cut list in the single-contact sector
contains only gluons. The Wilson cut is accounted for in the measurement. -/
theorem cut_gluon (ok : Γ.IsGluonPDF) (legs : partonicTreeLegs Γ .gluon)
    (order : Γ.g.gluonPower = 2) (count : Γ.g.gluonContacts.card = 1)
    (h : Fin Γ.g.nH) (hh : h ∈ cutReps (Γ := Γ)) : Γ.g.field h = .gluon := by
  have test := (List.mem_filter.mp hh).2
  simp only [Bool.and_eq_true, bne_iff_ne] at test
  have cut : Γ.IsCut h := by
    simpa [Canon.isCut, CutGraph.IsCut, and_assoc] using test.1.1
  by_contra hg
  exact (matter_loop ok legs order count h hg test.2).2.2 cut

/-- **[G.38]** The virtual branch is selected exactly when there is no
left-to-right physical gluon cut in a single-contact gluon-target graph. -/
theorem virtual_iff (ok : Γ.IsGluonPDF) (legs : partonicTreeLegs Γ .gluon)
    (order : Γ.g.gluonPower = 2) (count : Γ.g.gluonContacts.card = 1) :
    cutReps (Γ := Γ) = [] ↔
    ¬ ∃ h, Γ.IsCut h ∧ Γ.side (Γ.g.vtx h) = true ∧ Γ.g.field h = .gluon := by
  constructor
  · rintro nil ⟨h, hc, hs, hg⟩
    have c : Canon.isCut Γ h = true := by
      simpa [Canon.isCut, CutGraph.IsCut, and_assoc] using hc
    have m : h ∈ cutReps (Γ := Γ) := by simp [cutReps, c, hs, hg]
    simp [nil] at m
  · intro hn
    cases eq : cutReps (Γ := Γ) with
    | nil => rfl
    | cons h tail =>
      have hm : h ∈ cutReps (Γ := Γ) := by simp [eq]
      have test := (List.mem_filter.mp hm).2
      simp only [Bool.and_eq_true] at test
      exact (hn ⟨h, by simpa [Canon.isCut, CutGraph.IsCut, and_assoc] using test.1.1,
        test.1.2, cut_gluon ok legs order count h hm⟩).elim

/-- **[G.38]** A closed fundamental color line with one gluon insertion
has zero trace. The adjoint self-loop vanishes before the color sum. -/
theorem tadpole_colors (a b : Model.SM.Adj) :
    (SU3.su3.t a).trace = 0 ∧ SU3.su3.structConst a b b = 0 := by
  refine ⟨SU3.su3.traceless a, ?_⟩
  rw [SU3.su3.structConst_cyclic a b b]
  have e := SU3.su3.structConst_swap b b a
  linear_combination e / 2

/-- **[G.38]** With no physical cut, every internal gluon stays on
one side, regardless of which end was chosen as representative. -/
theorem virtual_same_side (virt : cutReps (Γ := Γ) = [])
    (ok : Γ.IsGluonPDF) (h : Fin Γ.g.nH) (fg : Γ.g.field h = .gluon)
    (a : Γ.g.kind (Γ.g.vtx h) ≠ .target)
    (b : Γ.g.kind (Γ.g.vtx (Γ.g.pair h)) ≠ .target) :
    Γ.side (Γ.g.vtx (Γ.g.pair h)) = Γ.side (Γ.g.vtx h) := by
  have absent (k : Fin Γ.g.nH) : k ∉ cutReps (Γ := Γ) := by simp [virt]
  have fg' : Γ.g.field (Γ.g.pair h) = .gluon := by rw [ok.wf.dual, fg]; rfl
  cases l : Γ.side (Γ.g.vtx h) <;> cases r : Γ.side (Γ.g.vtx (Γ.g.pair h)) <;> try rfl
  · exact (absent (Γ.g.pair h) (by
      simp [cutReps, Canon.isCut, Γ.g.pair_invol, a, b, l, r, fg'])).elim
  · exact (absent h (by simp [cutReps, Canon.isCut, a, b, l, r, fg])).elim

/-- **[G.38]** A virtual single-contact graph has its unique interaction
on the contact side. In particular a three-gluon vertex on the other
side necessarily creates a physical cut. -/
theorem virtual_cubic_side (ok : Γ.IsGluonPDF) (legs : partonicTreeLegs Γ .gluon)
    (order : Γ.g.gluonPower = 2) (count : Γ.g.gluonContacts.card = 1)
    (virt : cutReps (Γ := Γ) = []) (v u : Fin Γ.g.nV)
    (hv : Γ.g.IsGluonContact v) (hu : (Γ.g.kind u).gPower ≠ 0) :
    Γ.side u = Γ.side v := by
  by_contra diff
  obtain ⟨k, _, only⟩ := one_contact_vertex ok order count
  have uk : u = k := by by_contra ne; exact hu (only u ne)
  obtain ⟨x, y, _, _, _, sx, sy, ops⟩ := ok.ops
  have alone (w : Fin Γ.g.nV) (sw : Γ.side w = Γ.side v) (nw : Γ.g.kind w ≠ .target) :
      w = v := by
    have wk : w ≠ k := by
      intro e
      exact diff (by rw [uk, ← e, sw])
    have op := (free_vertex ok w (only w wk)).resolve_left nw
    rcases ops w .gluon op with wx | wy <;> rcases ops v .gluon hv.1 with vx | vy
    · exact wx.trans vx.symm
    · rw [wx, vy, sx, sy] at sw
      contradiction
    · rw [wy, vx, sx, sy] at sw
      contradiction
    · exact wy.trans vy.symm
  obtain ⟨l, r, fl, fr, sl, sr, targets⟩ := gluon_legs legs
  have external : ∃ e, Γ.g.kind (Γ.g.vtx e) = .target ∧ Γ.g.field e = .gluon ∧
      Γ.side (Γ.g.vtx (Γ.g.pair e)) = Γ.side v := by
    cases sv : Γ.side v
    · exact ⟨r, (targets r).mpr (.inr rfl), fr, sr⟩
    · exact ⟨l, (targets l).mpr (.inl rfl), fl, sl⟩
  obtain ⟨e, te, fe, se⟩ := external
  have ve := alone _ se (ok.wf.no_target_selfloop e te)
  obtain ⟨s, sb⟩ := target_slots (Γ := Γ) hv _ ve (by rw [ok.wf.dual, fe]; rfl)
  have nt : Γ.g.kind (Γ.g.vtx s.c) ≠ .target := by simp [s.free.1, hv.1]
  have np : Γ.g.kind (Γ.g.vtx (Γ.g.pair s.c)) ≠ .target := by
    intro tp
    have same : Γ.side (Γ.g.vtx (Γ.g.pair (Γ.g.pair s.c))) =
        Γ.side (Γ.g.vtx (Γ.g.pair e)) := by rw [Γ.g.pair_invol, s.free.1, se]
    have pe : Γ.g.pair s.c = e := by
      rcases (targets _).mp tp with a | a <;> rcases (targets _).mp te with b | b
      · exact a.trans b.symm
      · rw [a, b, sl, sr] at same
        contradiction
      · rw [a, b, sr, sl] at same
        contradiction
      · exact a.trans b.symm
    exact s.free.2 (by rw [sb, ← pe, Γ.g.pair_invol])
  have vp := alone _ ((virtual_same_side virt ok _ s.hc nt np).trans
    (congrArg Γ.side s.free.1)) np
  rcases s.cases_gluon _ vp (by rw [ok.wf.dual, s.hc]; rfl) with eb | ec
  · rw [sb] at eb
    have same := congrArg Γ.g.pair eb
    rw [Γ.g.pair_invol, Γ.g.pair_invol] at same
    exact nt (by rw [same, te])
  · exact ok.wf.no_external _ ec

end DISFact.GluonPDF
