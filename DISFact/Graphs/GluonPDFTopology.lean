import DISFact.Graphs.GluonPDFDensity

namespace DISFact.GluonPDF

open _root_.DISFact.GE

variable {nf : ℕ} {Γ : CutGraph nf}

/-- **[G.26]** With one contact at order two there is exactly one
interaction, a cubic QCD vertex or a Wilson emission. No counterterm fits. -/
theorem one_contact_vertex (ok : Γ.IsGluonPDF) (order : Γ.g.gluonPower = 2)
    (count : Γ.g.gluonContacts.card = 1) :
    ∃ v, (Γ.g.kind v = .eikonalG ∨ Γ.g.kind v = .ggg ∨ Γ.g.kind v = .ghost ∨
      ∃ f, Γ.g.kind v = .qqg f) ∧
      ∀ u, u ≠ v → (Γ.g.kind u).gPower = 0 := by
  have power : Γ.g.gPower = 1 := by unfold FGraph.gluonPower at order; omega
  have ex : ∃ v, (Γ.g.kind v).gPower ≠ 0 := by
    by_contra! h
    simp [FGraph.gPower, h] at power
  obtain ⟨v, hv⟩ := ex
  have le := Γ.g.gPower_kind_le v
  have eq : (Γ.g.kind v).gPower = 1 := by omega
  refine ⟨v, ?_, ?_⟩
  · have ct := ok.wf.ct_pos v
    cases e : Γ.g.kind v <;> simp [e, VertexKind.gPower, VertexKind.ctOrder] at eq ct ⊢ <;>
      omega
  · intro u ne
    have h : (Γ.g.kind u).gPower + (Γ.g.kind v).gPower ≤ Γ.g.gPower := by
      unfold FGraph.gPower
      calc
        _ = ∑ i ∈ ({u, v} : Finset _), (Γ.g.kind i).gPower := by
          rw [Finset.sum_insert (by simp [ne]), Finset.sum_singleton]
        _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    omega

/-- **[G.26]** Two contacts exhaust the coupling power. Every vertex
other than the target must be one of those two contacts. -/
theorem two_contact_vertices (ok : Γ.IsGluonPDF) (order : Γ.g.gluonPower = 2)
    (count : Γ.g.gluonContacts.card = 2) :
    ∃ v w, Γ.g.IsGluonContact v ∧ Γ.g.IsGluonContact w ∧ Γ.side v = true ∧
      Γ.side w = false ∧ ∀ u, Γ.g.kind u = .target ∨ u = v ∨ u = w := by
  classical
  obtain ⟨v, w, ne, hv, hw, lv, rw', unique⟩ := ok.ops
  have sub : Γ.g.gluonContacts ⊆ ({v,w} : Finset _) := by
    intro u hu
    have hc : Γ.g.IsGluonContact u := (Finset.mem_filter.mp hu).2
    simpa using unique u .gluon hc.1
  have pair := Finset.eq_of_subset_of_card_le sub (by rw [Finset.card_pair ne, count])
  have mem (u) : u ∈ Γ.g.gluonContacts → Γ.g.IsGluonContact u :=
    fun h => (Finset.mem_filter.mp h).2
  refine ⟨v, w, mem v (by simp [pair]), mem w (by simp [pair]), lv, rw', ?_⟩
  intro u
  have zero : (Γ.g.kind u).gPower = 0 := by
    have := Γ.g.gPower_kind_le u
    unfold FGraph.gluonPower at order
    omega
  have ct := ok.wf.ct_pos u
  have cur := ok.no_current u
  cases e : Γ.g.kind u <;> simp [e, VertexKind.gPower, VertexKind.ctOrder] at zero ct cur ⊢
    <;> first | exact unique u _ e | omega

/-- **[G.38]** Extract the two external labels with their partner sides
from the production partonic leg test. -/
theorem gluon_legs (legs : partonicTreeLegs Γ .gluon) :
    ∃ l r, Γ.g.field l = .gluon ∧ Γ.g.field r = .gluon ∧
      Γ.side (Γ.g.vtx (Γ.g.pair l)) = true ∧ Γ.side (Γ.g.vtx (Γ.g.pair r)) = false ∧
      ∀ h, Γ.g.kind (Γ.g.vtx h) = .target ↔ h = l ∨ h = r := by
  let S := (List.finRange Γ.g.nH).filter fun h => Γ.g.kind (Γ.g.vtx h) == .target
  let f := fun h => (Γ.g.field h, Γ.side (Γ.g.vtx (Γ.g.pair h)))
  change Multiset.map f (S : Multiset _) =
    {(.gluon, true), (.gluon, false)} at legs
  obtain ⟨l, ml, fl, rest⟩ := (Multiset.map_eq_cons f _ _ _).mpr legs
  obtain ⟨r, er, fr⟩ := Multiset.map_eq_singleton.mp rest
  have es : (S : Multiset _) = l ::ₘ {r} := by rw [← Multiset.cons_erase ml, er]
  refine ⟨l, r, congrArg Prod.fst fl, congrArg Prod.fst fr, congrArg Prod.snd fl,
    congrArg Prod.snd fr, ?_⟩
  intro h
  have hm : Γ.g.kind (Γ.g.vtx h) = .target ↔ h ∈ (S : Multiset _) := by
    simp [S]
  rw [hm, es]
  simp

variable {v : Fin Γ.g.nV}

/-- **[G.38]** Orient a contact with a specified incoming target slot. -/
theorem target_slots (hv : Γ.g.IsGluonContact v) (e : Fin Γ.g.nH)
    (ve : Γ.g.vtx e = v) (fe : Γ.g.field e = .gluon) :
    ∃ s : ContactSlots Γ v, s.b = e := by
  obtain ⟨s, he⟩ := slots_at_gluon (Γ := Γ) hv e ve fe
  exact ⟨⟨s.c, s.b, s.a, s.cover.trans (Multiset.cons_swap _ _ _), s.hc, s.hb, s.ha⟩, he⟩

/-- **[G.38]** The open gluon is incident at its contact and distinct
from the external gluon. -/
theorem ContactSlots.free (s : ContactSlots Γ v) : Γ.g.vtx s.c = v ∧ s.c ≠ s.b := by
  have hm : s.c ∈ (Γ.g.halfEdgesAt v).val := by rw [s.cover]; simp
  have hn := (Γ.g.halfEdgesAt v).nodup
  rw [s.cover, Multiset.nodup_cons] at hn
  constructor
  · change s.c ∈ Γ.g.halfEdgesAt v at hm
    simpa [FGraph.halfEdgesAt] using hm
  · intro e
    exact hn.1 (by simp [e])

/-- **[G.38]** A gluon arriving at a contact is one of its two gluon slots. -/
theorem ContactSlots.cases_gluon (s : ContactSlots Γ v) (h : Fin Γ.g.nH)
    (vh : Γ.g.vtx h = v) (fh : Γ.g.field h = .gluon) : h = s.b ∨ h = s.c := by
  have hm : h ∈ (Γ.g.halfEdgesAt v).val := by
    change h ∈ Γ.g.halfEdgesAt v
    simp [FGraph.halfEdgesAt, vh]
  rw [s.cover] at hm
  simp only [Multiset.mem_cons, Multiset.mem_singleton] at hm
  rcases hm with e | e | e
  · exact .inl e
  · exact .inr e
  · rw [e, s.ha] at fh
    contradiction

/-- **[G.38]** A double contact with target slots b and cut slots c. -/
structure DoublePorts (Γ : CutGraph nf) where
  left : Fin Γ.g.nV
  right : Fin Γ.g.nV
  s : ContactSlots Γ left
  r : ContactSlots Γ right
  targetL : Γ.g.kind (Γ.g.vtx (Γ.g.pair s.b)) = .target
  targetR : Γ.g.kind (Γ.g.vtx (Γ.g.pair r.b)) = .target
  paired : Γ.g.pair s.c = r.c
  cut : Canon.isCut Γ s.c = true

/-- **[G.38]** In the partonic double-contact sector the spare gluons must
pair across the cut. There is no internal vertex left for another routing. -/
theorem double_ports (ok : Γ.IsGluonPDF) (order : Γ.g.gluonPower = 2)
    (count : Γ.g.gluonContacts.card = 2) (legs : partonicTreeLegs Γ .gluon) :
    Nonempty (DoublePorts Γ) := by
  obtain ⟨x, y, hx, hy, lx, ry, vertices⟩ := two_contact_vertices ok order count
  obtain ⟨l, r, fl, fr, sl, sr, targets⟩ := gluon_legs legs
  have tl := (targets l).mpr (Or.inl rfl)
  have tr := (targets r).mpr (Or.inr rfl)
  have vl : Γ.g.vtx (Γ.g.pair l) = x := by
    rcases (vertices _).resolve_left (ok.wf.no_target_selfloop l tl) with e | e
    · exact e
    · rw [e, ry] at sl
      contradiction
  have vr : Γ.g.vtx (Γ.g.pair r) = y := by
    rcases (vertices _).resolve_left (ok.wf.no_target_selfloop r tr) with e | e
    · rw [e, lx] at sr
      contradiction
    · exact e
  obtain ⟨s, sb⟩ := target_slots (Γ := Γ) hx _ vl (by rw [ok.wf.dual, fl]; rfl)
  obtain ⟨t, tb⟩ := target_slots (Γ := Γ) hy _ vr (by rw [ok.wf.dual, fr]; rfl)
  have bl : Γ.g.kind (Γ.g.vtx (Γ.g.pair s.b)) = .target := by
    rw [sb, Γ.g.pair_invol, tl]
  have br : Γ.g.kind (Γ.g.vtx (Γ.g.pair t.b)) = .target := by
    rw [tb, Γ.g.pair_invol, tr]
  have notTarget : Γ.g.kind (Γ.g.vtx s.c) ≠ .target := by simp [s.free.1, hx.1]
  have noB (b : Fin Γ.g.nH) (hb : Γ.g.kind (Γ.g.vtx (Γ.g.pair b)) = .target)
      (e : Γ.g.pair s.c = b) : False := by
    rw [← e, Γ.g.pair_invol] at hb
    exact notTarget hb
  have fg : Γ.g.field (Γ.g.pair s.c) = .gluon := by rw [ok.wf.dual, s.hc]; rfl
  have pair : Γ.g.pair s.c = t.c := by
    rcases vertices (Γ.g.vtx (Γ.g.pair s.c)) with h | h | h
    · rcases (targets _).mp h with e | e
      · apply False.elim
        apply s.free.2
        rw [sb, ← e, Γ.g.pair_invol]
      · rw [← e, Γ.g.pair_invol, s.free.1, lx] at sr
        contradiction
    · rcases s.cases_gluon _ h fg with e | e
      · exact (noB _ bl e).elim
      · exact (ok.wf.no_external _ e).elim
    · exact (t.cases_gluon _ h fg).resolve_left (noB _ br)
  refine ⟨⟨x, y, s, t, bl, br, pair, ?_⟩⟩
  simp [Canon.isCut, pair, s.free.1, t.free.1, hx.1, hy.1, lx, ry]

end DISFact.GluonPDF
