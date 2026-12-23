import DISFact.Graphs.GluonPDFThird

namespace DISFact.GluonPDF

open _root_.DISFact.GE

variable {nf : ℕ} {Γ : CutGraph nf}

/-- **[G.38]** The linear operator has a unique gluon half-edge, also
when its signature is given in the mirrored convention. -/
theorem linear_label (ok : Γ.IsGluonPDF) (w : Fin Γ.g.nV)
    (hw : Γ.g.kind w = .pdfOp .gluon) (single : ¬ Γ.g.IsGluonContact w) :
    ∃ j, ∀ h, Γ.g.vtx h = w → Γ.g.field h = .gluon → h = j := by
  have sig : (Γ.g.halfEdgesAt w).val.map Γ.g.field = {.gluon, .eikonal} := by
    rcases ok.wf.signature w {.gluon, .eikonal} (by rw [hw]; rfl) with
      hc | eq | ⟨a, ha, eq⟩
    · exact (single hc).elim
    · exact eq
    · rw [hw] at ha
      have e := VertexKind.pdfOp.inj ha
      subst a
      exact eq
  obtain ⟨j, mj, _, rest⟩ := (Multiset.map_eq_cons Γ.g.field _ _ .gluon).mpr sig
  obtain ⟨a, ea, fa⟩ := Multiset.map_eq_singleton.mp rest
  refine ⟨j, ?_⟩
  intro h vh fh
  have mem : h ∈ (Γ.g.halfEdgesAt w).val := by
    change h ∈ Γ.g.halfEdgesAt w
    simp [FGraph.halfEdgesAt, vh]
  rw [← Multiset.cons_erase mj, ea, Multiset.mem_cons, Multiset.mem_singleton] at mem
  exact mem.resolve_right (fun e => by rw [e, fa] at fh; contradiction)

/-- **[G.38]** A three-gluon self-loop has coincident colors on its
paired slots in every admissible assignment. -/
theorem cubic_loop_color (h : Fin Γ.g.nH) (σ : Fin Γ.g.nH → Model.SM.Adj)
    (hs : σ ∈ adjointAssignments Γ) (a : Model.SM.Adj) :
    SU3.su3.structConst a (σ h) (σ (Γ.g.pair h)) = 0 := by
  classical
  obtain ⟨pair, _⟩ := (Finset.mem_filter.mp hs).2
  rw [pair]
  exact (tadpole_colors a (σ h)).2

/-- **[G.38]** Classify the one-contact cubic sector by incidence.
A self-loop is isolated explicitly. In its absence, the target must
feed the cubic vertex. Opposite sides then give the real ports, and
equal sides give both internal gluons of the virtual exchange. -/
theorem cubic_classify (ok : Γ.IsGluonPDF) (legs : partonicTreeLegs Γ .gluon)
    (order : Γ.g.gluonPower = 2) (count : Γ.g.gluonContacts.card = 1)
    (u v : Fin Γ.g.nV) (hu : Γ.g.kind u = .ggg) (hv : Γ.g.IsGluonContact v) :
    (∃ h, Γ.g.vtx h = u ∧ Γ.g.vtx (Γ.g.pair h) = u) ∨
    (Γ.side u ≠ Γ.side v ∧ ∃ p : RealThreePorts Γ, Γ.g.vtx p.ext = u ∧ p.v = v) ∨
    (Γ.side u = Γ.side v ∧ ∃ p : VirtualThree Γ, p.u = u ∧ p.v = v) := by
  by_cases loop : ∃ h, Γ.g.vtx h = u ∧ Γ.g.vtx (Γ.g.pair h) = u
  · exact Or.inl loop
  right
  obtain ⟨k, _, only⟩ := one_contact_vertex ok order count
  have uk : u = k := by
    by_contra ne
    have z := only u ne
    simp [hu, VertexKind.gPower] at z
  subst k
  obtain ⟨x, y, _, hx, hy, sx, sy, ops⟩ := ok.ops
  have other : ∃ w, Γ.g.kind w = .pdfOp .gluon ∧ Γ.side v ≠ Γ.side w ∧
      ∀ z, Γ.g.kind z = .pdfOp .gluon → z = v ∨ z = w := by
    rcases ops v .gluon hv.1 with e | e
    · exact ⟨y, hy, by simp [e, sx, sy], fun z hz => by rw [e]; exact ops z _ hz⟩
    · exact ⟨x, hx, by simp [e, sx, sy], fun z hz => by rw [e]; exact (ops z _ hz).symm⟩
  obtain ⟨w, hw, diff, endpoints⟩ := other
  have single := (cubic_linear_wire ok order count u v w hu hv hw diff).1
  obtain ⟨j, unique⟩ := linear_label ok w hw single
  obtain ⟨s⟩ := contactSlots_exist (Γ := Γ) hv
  have fields := (cubic_spare ok u hu s.b s.c).2.1
  have neighbor (h : Fin Γ.g.nH) (vh : Γ.g.vtx h = u) :
      Γ.g.kind (Γ.g.vtx (Γ.g.pair h)) = .target ∨
      h = Γ.g.pair s.b ∨ h = Γ.g.pair s.c ∨ h = Γ.g.pair j := by
    have away : Γ.g.vtx (Γ.g.pair h) ≠ u := fun e => loop ⟨h, vh, e⟩
    rcases free_vertex ok _ (only _ away) with t | op
    · exact .inl t
    right
    have f : Γ.g.field (Γ.g.pair h) = .gluon := by rw [ok.wf.dual, fields h vh]; rfl
    have inv (a) (e : Γ.g.pair h = a) : h = Γ.g.pair a := by rw [← e, Γ.g.pair_invol]
    rcases endpoints _ op with ev | ew
    · rcases s.cases_gluon _ ev f with eb | ec
      · exact .inl (inv _ eb)
      · exact .inr (.inl (inv _ ec))
    · exact .inr (.inr (inv _ (unique _ ew f)))
  obtain ⟨l, r, fl, fr, sl, sr, targets⟩ := gluon_legs legs
  have linear_side : ∃ a, Γ.g.kind (Γ.g.vtx a) = .target ∧ Γ.g.field a = .gluon ∧
      Γ.side (Γ.g.vtx (Γ.g.pair a)) = Γ.side w := by
    cases sw : Γ.side w
    · exact ⟨r, (targets r).mpr (.inr rfl), fr, sr⟩
    · exact ⟨l, (targets l).mpr (.inl rfl), fl, sl⟩
  obtain ⟨a, ta, fa, sa⟩ := linear_side
  have land : Γ.g.vtx (Γ.g.pair a) = u ∨ Γ.g.pair a = j := by
    by_cases e : Γ.g.vtx (Γ.g.pair a) = u
    · exact .inl e
    have op := (free_vertex ok _ (only _ e)).resolve_left (ok.wf.no_target_selfloop a ta)
    rcases endpoints _ op with ev | ew
    · rw [ev] at sa
      exact (diff sa).elim
    · exact .inr (unique _ ew (by rw [ok.wf.dual, fa]; rfl))
  have occupied (e : Γ.g.pair a = j) : Γ.g.vtx (Γ.g.pair j) ≠ u := by
    intro eq
    rw [← e, Γ.g.pair_invol] at eq
    rw [eq, hu] at ta
    contradiction
  have attached : ∃ ext, Γ.g.vtx ext = u ∧ Γ.g.kind (Γ.g.vtx (Γ.g.pair ext)) = .target := by
    rcases land with e | e
    · exact ⟨Γ.g.pair a, e, by rw [Γ.g.pair_invol, ta]⟩
    obtain ⟨i, vi, nb, nc⟩ := (cubic_spare ok u hu (Γ.g.pair s.b) (Γ.g.pair s.c)).2.2
    rcases neighbor i vi with t | b | c | h
    · exact ⟨i, vi, t⟩
    · exact (nb b).elim
    · exact (nc c).elim
    · exact (occupied e (by rw [← h, vi])).elim
  obtain ⟨ext, ve, te⟩ := attached
  have internal (i) (vi : Γ.g.vtx i = u) (ne : i ≠ ext) :
      i = Γ.g.pair s.b ∨ i = Γ.g.pair s.c ∨ i = Γ.g.pair j :=
    (neighbor i vi).resolve_left (fun t => ne (same_target_leg legs i ext t te (by rw [vi, ve])))
  by_cases same : Γ.side u = Γ.side v
  · right
    have busy : Γ.g.vtx (Γ.g.pair j) ≠ u := by
      rcases land with e | e
      · rw [e, same] at sa
        exact (diff sa).elim
      · exact occupied e
    have two (i) (vi : Γ.g.vtx i = u) (ne : i ≠ ext) :
        i = Γ.g.pair s.b ∨ i = Γ.g.pair s.c := by
      rcases internal i vi ne with b | c | h
      · exact .inl b
      · exact .inr c
      · exact (busy (by rw [← h, vi])).elim
    obtain ⟨b, vb, be, bc⟩ := (cubic_spare ok u hu ext (Γ.g.pair s.c)).2.2
    obtain ⟨c, vc, ce, cb⟩ := (cubic_spare ok u hu ext (Γ.g.pair s.b)).2.2
    rw [(two b vb be).resolve_right bc] at vb
    rw [(two c vc ce).resolve_left cb] at vc
    exact ⟨same, ⟨v, hv, s, u, hu, same, vb, vc, ext, ve, te⟩, rfl, rfl⟩
  · left
    obtain ⟨i, vi, ne, nj⟩ := (cubic_spare ok u hu ext (Γ.g.pair j)).2.2
    have atV : Γ.g.vtx (Γ.g.pair i) = v := by
      rcases internal i vi ne with b | c | h
      · rw [b, Γ.g.pair_invol]
        have mem : s.b ∈ (Γ.g.halfEdgesAt v).val := by rw [s.cover]; simp
        change s.b ∈ Γ.g.halfEdgesAt v at mem
        simpa [FGraph.halfEdgesAt] using mem
      · rw [c, Γ.g.pair_invol, s.free.1]
      · exact (nj h).elim
    have cut : Γ.IsCut (Γ.g.pair i) := by
      unfold CutGraph.IsCut
      rw [atV, Γ.g.pair_invol, vi, hv.1, hu]
      exact ⟨by simp, by simp, Ne.symm same⟩
    obtain ⟨p, pc, pe⟩ := cubic_from_cut ok legs order count v hv _ ext atV cut
      (by rw [ve, hu]) te (by rw [Γ.g.pair_invol, vi, ve])
    exact ⟨same, p, by rw [pe, ve], by rw [← p.s.free.1, pc, atV]⟩

/-- **[G.38]** The generated UFO three-gluon tadpole vanishes for
every slot order, even with assignment-dependent scalar weights and
polarizations. This applies before taking any regulator limit. -/
theorem cubic_loop_weighted {V : Type*} [AddCommGroup V] [Module ℂ V]
    (B : LinearMap.BilinForm ℂ V) (g : ℝ) (slot : Fin 3 → Fin Γ.g.nH)
    (loop : Γ.g.pair (slot 0) = slot 1 ∨ Γ.g.pair (slot 1) = slot 2 ∨
      Γ.g.pair (slot 2) = slot 0)
    (weight : (Fin Γ.g.nH → Model.SM.Adj) → ℂ)
    (x p : (Fin Γ.g.nH → Model.SM.Adj) → Fin 3 → V) :
    graphWeight Γ * (∑ σ ∈ adjointAssignments Γ, weight σ *
      Model.SM.ggg B g 1 (fun k => σ (slot k)) (x σ) (p σ)) = 0 := by
  suffices z : (∑ σ ∈ adjointAssignments Γ, weight σ *
      Model.SM.ggg B g 1 (fun k => σ (slot k)) (x σ) (p σ)) = 0 by rw [z, mul_zero]
  refine Finset.sum_eq_zero fun σ hs => ?_
  have zero : SU3.su3.structConst (σ (slot 0)) (σ (slot 1)) (σ (slot 2)) = 0 := by
    rcases loop with e | e | e
    · rw [← SU3.su3.structConst_cyclic (σ (slot 2)) (σ (slot 0)) (σ (slot 1)), ← e]
      exact cubic_loop_color _ σ hs _
    · rw [← e]
      exact cubic_loop_color _ σ hs _
    · rw [SU3.su3.structConst_cyclic, ← e]
      exact cubic_loop_color _ σ hs _
  simp only [Model.SM.ggg, Model.SM.V_36, zero, mul_zero, zero_mul]

/-- **[G.38]** Translate a graph self-loop to a cyclic pair in any
enumeration covering its three outgoing slots. -/
theorem cubic_loop_slots (ok : Γ.IsGluonPDF) (u : Fin Γ.g.nV)
    (slot : Fin 3 → Fin Γ.g.nH)
    (cover : ∀ h, Γ.g.vtx h = u → ∃ k, slot k = h)
    (loop : ∃ h, Γ.g.vtx h = u ∧ Γ.g.vtx (Γ.g.pair h) = u) :
    Γ.g.pair (slot 0) = slot 1 ∨ Γ.g.pair (slot 1) = slot 2 ∨
      Γ.g.pair (slot 2) = slot 0 := by
  obtain ⟨h, vh, ph⟩ := loop
  obtain ⟨i, hi⟩ := cover h vh
  obtain ⟨j, hj⟩ := cover _ ph
  have ne : i ≠ j := fun e => ok.wf.no_external h (hj.symm.trans (e ▸ hi))
  have f : Γ.g.pair (slot i) = slot j := by rw [hi, hj]
  have r : Γ.g.pair (slot j) = slot i := by rw [hj, hi, Γ.g.pair_invol]
  fin_cases i <;> fin_cases j <;> first
    | exact (ne rfl).elim
    | exact .inl f
    | exact .inl r
    | exact .inr (.inl f)
    | exact .inr (.inl r)
    | exact .inr (.inr f)
    | exact .inr (.inr r)

end DISFact.GluonPDF
