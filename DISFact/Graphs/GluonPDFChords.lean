import DISFact.Graphs.GluonPDFBothCuts

namespace DISFact.GluonPDF.RealThreePorts

open _root_.DISFact.GE PartonicEval

variable {nf : ℕ} {Γ : CutGraph nf} (r : RealThreePorts Γ)

/-- **[G.38]** The linear endpoint has valence two in either cubic sector. -/
theorem linear_card (ok : Γ.IsGluonPDF) (w : Fin Γ.g.nV)
    (hw : Γ.g.kind w = .pdfOp .gluon) (single : ¬ Γ.g.IsGluonContact w) :
    (Γ.g.halfEdgesAt w).card = 2 := by
  have sig : (Γ.g.halfEdgesAt w).val.map Γ.g.field = {.gluon, .eikonal} := by
    rcases ok.wf.signature w {.gluon, .eikonal} (by rw [hw]; rfl) with
      hc | eq | ⟨a, ha, eq⟩
    · exact (single hc).elim
    · exact eq
    · rw [hw] at ha
      have e := VertexKind.pdfOp.inj ha
      subst a
      exact eq
  rw [Finset.card_def, ← Multiset.card_map Γ.g.field, sig]
  simp

/-- **[G.38]** The opposite linear operator has exactly the internal
gluon and the Wilson line, with distinct incident half-edges. -/
theorem linear_slots (ok : Γ.IsGluonPDF) :
    Γ.g.pair r.i ≠ Γ.g.pair r.s.a ∧
    Γ.g.halfEdgesAt (Γ.g.vtx (Γ.g.pair r.i)) = {Γ.g.pair r.i, Γ.g.pair r.s.a} := by
  have ne : Γ.g.pair r.i ≠ Γ.g.pair r.s.a := by
    intro e
    have eq : r.i = r.s.a := by rw [← Γ.g.pair_invol r.i, e, Γ.g.pair_invol]
    exact r.internal (eq.symm ▸ r.measured.1)
  refine ⟨ne, Eq.symm (Finset.eq_of_subset_of_card_le ?_ ?_)⟩
  · intro h mh
    simp only [Finset.mem_insert, Finset.mem_singleton] at mh
    rcases mh with e | e <;> simp [FGraph.halfEdgesAt, e, r.wire]
  · rw [Finset.card_pair ne]
    exact (linear_card ok _ r.linear r.single).le

/-- **[G.38]** The linear operator forces the internal row to be the
negative of the Wilson row in contact-to-cubic orientation. -/
theorem internal_row (ok : Γ.IsGluonPDF) (R : MomentumRouting Γ) :
    R.loopCoeff r.i = -R.loopCoeff r.s.a := by
  obtain ⟨ne, slots⟩ := r.linear_slots ok
  have cons := R.cons_loop (Γ.g.vtx (Γ.g.pair r.i))
  rw [slots, Finset.sum_pair ne, R.pair_loop, R.pair_loop] at cons
  funext j
  have e := congrFun cons j
  simp only [Pi.add_apply, Pi.neg_apply, Pi.zero_apply] at e
  simp only [Pi.neg_apply]
  omega

/-- **[G.38]** The cubic vertex has no remaining slot for a self-loop. -/
theorem cubic_slots (ok : Γ.IsGluonPDF) :
    Γ.g.halfEdgesAt (Γ.g.vtx r.i) = {r.i, Γ.g.pair r.s.c, r.ext} := by
  have ni : r.i ≠ Γ.g.pair r.s.c := by
    intro e
    exact r.single (by rw [e, Γ.g.pair_invol, r.s.free.1]; exact r.contact)
  have ne : r.i ≠ r.ext := by
    intro e
    have h := r.linear
    rw [e, r.target'] at h
    contradiction
  have ce : Γ.g.pair r.s.c ≠ r.ext := by
    intro e
    have h := r.target'
    rw [← e, Γ.g.pair_invol, r.s.free.1, r.contact.1] at h
    contradiction
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro h mh
    simp only [Finset.mem_insert, Finset.mem_singleton] at mh
    rcases mh with e | e | e <;> simp [FGraph.halfEdgesAt, e, r.first, r.third]
  · rw [(cubic_spare ok _ r.cubic r.i r.ext).1,
      Finset.card_triple_eq_three_iff.mpr ⟨ni, ne, ce⟩]

/-- **[G.38]** Every non-target vertex is the contact, the cubic
interaction or the opposite linear operator. -/
theorem vertices (ok : Γ.IsGluonPDF) (order : Γ.g.gluonPower = 2)
    (count : Γ.g.gluonContacts.card = 1) (x : Fin Γ.g.nV) :
    Γ.g.kind x = .target ∨ x = r.v ∨ x = Γ.g.vtx r.i ∨ x = Γ.g.vtx (Γ.g.pair r.i) := by
  obtain ⟨u, _, only⟩ := one_contact_vertex ok order count
  have eq : Γ.g.vtx r.i = u := by
    by_contra ne
    have z := only _ ne
    simp [r.cubic, VertexKind.gPower] at z
  by_cases h : x = u
  · exact .inr (.inr (.inl (h.trans eq.symm)))
  rcases free_vertex ok x (only x h) with ht | op
  · exact .inl ht
  by_cases side : Γ.side x = Γ.side r.v
  · exact .inr (.inl (operator_same_side ok _ _ op r.contact.1 side))
  have diff := r.measured.1.2.2
  have mem : r.s.a ∈ (Γ.g.halfEdgesAt r.v).val := by rw [r.s.cover]; simp
  change r.s.a ∈ Γ.g.halfEdgesAt r.v at mem
  have va := (Finset.mem_filter.mp mem).2
  rw [va, ← r.wire] at diff
  refine .inr (.inr (.inr (operator_same_side ok _ _ op r.linear ?_)))
  cases a : Γ.side x <;> cases b : Γ.side r.v <;>
    cases c : Γ.side (Γ.g.vtx (Γ.g.pair r.i)) <;> simp_all

/-- **[G.38]** Count the loops from the four vertex valences, regardless
of the side of the cubic interaction. -/
theorem cubic_loop_count (ok : Γ.IsGluonPDF) (legs : partonicTreeLegs Γ .gluon)
    (order : Γ.g.gluonPower = 2) (count : Γ.g.gluonContacts.card = 1)
    (v u w : Fin Γ.g.nV) (contact : Γ.g.IsGluonContact v) (slotsV : ContactSlots Γ v)
    (hu : Γ.g.kind u = .ggg) (hw : Γ.g.kind w = .pdfOp .gluon)
    (single : ¬ Γ.g.IsGluonContact w) : Γ.g.loops = 2 := by
  obtain ⟨l, k, _, _, sl, sk, targets⟩ := gluon_legs legs
  have ne : l ≠ k := by rintro rfl; rw [sl] at sk; contradiction
  obtain ⟨t, ht⟩ := Finset.card_eq_one.mp ok.one_target
  have atT (v) : v = t ↔ Γ.g.kind v = .target := by
    have m : v ∈ Γ.verticesOfKind .target ↔ v = t := by rw [ht]; simp
    simpa [CutGraph.verticesOfKind] using m.symm
  have slots : Γ.g.halfEdgesAt t = {l, k} := by
    ext h
    simp [FGraph.halfEdgesAt, atT, targets]
  have hv := contact.1
  have vw : v ≠ w := fun e => single (e ▸ contact)
  have vu : v ≠ u := by intro e; rw [e, hu] at hv; contradiction
  have uw : u ≠ w := by intro e; rw [e, hw] at hu; contradiction
  have all : (Finset.univ : Finset (Fin Γ.g.nV)) = {v, u, w, t} := by
    ext x
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff, atT]
    obtain ⟨y, _, only⟩ := one_contact_vertex ok order count
    have uy : u = y := by
      by_contra ne'
      have z := only _ ne'
      simp [hu, VertexKind.gPower] at z
    by_cases eq : x = u
    · exact .inr (.inl eq)
    rcases free_vertex ok x (only x (by rwa [← uy])) with xt | op
    · exact .inr (.inr (.inr xt))
    obtain ⟨a, b, _, _, _, _, _, ops⟩ := ok.ops
    rcases ops x .gluon op with ex | ex <;>
      rcases ops v .gluon hv with ev | ev <;>
      rcases ops w .gluon hw with ew | ew <;> grind
  have nv : Γ.g.nV = 4 := by
    rw [← Fintype.card_fin Γ.g.nV, ← Finset.card_univ, all]
    simp [Finset.card_insert_of_notMem, vw, vu, uw, atT, hv, hu, hw]
  have cv : (Γ.g.halfEdgesAt v).card = 3 := by rw [Finset.card_def, slotsV.cover]; simp
  have cu : (Γ.g.halfEdgesAt u).card = 3 := (cubic_spare ok _ hu l k).1
  have cw := linear_card ok w hw single
  have nh : Γ.g.nH = 10 := by
    rw [← Fintype.card_fin Γ.g.nH, ← Finset.card_univ,
      Finset.card_eq_sum_card_fiberwise (f := Γ.g.vtx) (t := Finset.univ)
        (fun _ _ => Finset.mem_univ _)]
    change ∑ v, (Γ.g.halfEdgesAt v).card = 10
    rw [all, Finset.sum_insert (by simp [vw, vu, atT, hv]),
      Finset.sum_insert (by simp [uw, atT, hu]), Finset.sum_insert (by simp [atT, hw]),
      Finset.sum_singleton, cv, cu, cw, slots, Finset.card_pair ne]
    decide
  simp [FGraph.loops, nh, nv]

/-- **[G.38]** Target, contact, cubic and linear vertices contribute
two, three, three and two half-edges, giving two loop coordinates. -/
theorem two_loops (r : RealThreePorts Γ) (ok : Γ.IsGluonPDF) (legs : partonicTreeLegs Γ .gluon)
    (order : Γ.g.gluonPower = 2) (count : Γ.g.gluonContacts.card = 1) :
    Γ.g.loops = 2 := by
  exact cubic_loop_count ok legs order count r.v _ _ r.contact r.s r.cubic r.linear r.single

/-- **[G.38]** Once the Wilson cut is a chord, the other chord must
touch the target or coincide with the physical cut. -/
theorem other_chord (ok : Γ.IsGluonPDF) (order : Γ.g.gluonPower = 2)
    (count : Γ.g.gluonContacts.card = 1) (R : MomentumRouting Γ)
    (i j : Fin Γ.g.loops) (ne : i ≠ j)
    (wire : R.coord j = r.s.a ∨ R.coord j = Γ.g.pair r.s.a) :
    (Γ.g.kind (Γ.g.vtx (R.coord i)) = .target ∨
      Γ.g.kind (Γ.g.vtx (Γ.g.pair (R.coord i))) = .target) ∨
    (R.coord i = r.s.c ∨ R.coord i = Γ.g.pair r.s.c) := by
  have axis : R.loopCoeff (R.coord i) i = 1 := by simp [R.coord_loop]
  have zero : R.loopCoeff r.s.a i = 0 := by
    have z : R.loopCoeff (R.coord j) i = 0 := by simp [R.coord_loop, ne]
    rcases wire with w | w
    · rwa [w] at z
    · rw [w, R.pair_loop, Pi.neg_apply, neg_eq_zero] at z
      exact z
  have internal : R.loopCoeff r.i i = 0 := by rw [r.internal_row ok R, Pi.neg_apply, zero, neg_zero]
  have mem (x) (e : Γ.g.vtx (R.coord i) = x) : R.coord i ∈ Γ.g.halfEdgesAt x := by
    simp [FGraph.halfEdgesAt, e]
  rcases r.vertices ok order count (Γ.g.vtx (R.coord i)) with t | v | u | w
  · exact .inl (.inl t)
  · have m : R.coord i ∈ (Γ.g.halfEdgesAt r.v).val := mem _ v
    rw [r.s.cover] at m
    simp only [Multiset.mem_cons, Multiset.mem_singleton] at m
    rcases m with b | c | a
    · exact .inl (.inr (by rw [b, r.target]))
    · exact .inr (.inl c)
    · rw [a, zero] at axis; contradiction
  · have m := mem _ u
    rw [r.cubic_slots ok] at m
    simp only [Finset.mem_insert, Finset.mem_singleton] at m
    rcases m with x | c | e
    · rw [x, internal] at axis; contradiction
    · exact .inr (.inr c)
    · exact .inl (.inr (by rw [e, r.target']))
  · have m := mem _ w
    rw [(r.linear_slots ok).2] at m
    simp only [Finset.mem_insert, Finset.mem_singleton] at m
    rcases m with x | x <;> rw [x, R.pair_loop, Pi.neg_apply] at axis <;> omega

/-- **[G.38]** A two-coordinate routing has a coordinate distinct from
the chosen Wilson coordinate. -/
private theorem second_index (n : ℕ) (two : n = 2) (j : Fin n) : ∃ i, i ≠ j := by
  subst n
  revert j
  decide

/-- **[G.38]** For any returned routing carrying the measured Wilson
line as a coordinate, the real cubic integral succeeds and vanishes. -/
theorem profile_wire (ok : Γ.IsGluonPDF) (legs : partonicTreeLegs Γ .gluon)
    (order : Γ.g.gluonPower = 2) (count : Γ.g.gluonContacts.card = 1)
    (R : MomentumRouting Γ) (hr : routing Γ = some R)
    (j : Fin Γ.g.loops) (wire : R.coord j = r.s.a ∨ R.coord j = Γ.g.pair r.s.a)
    (kin : Kin nf) (hx : kin.x = 0) (gauge : kin.gaugeParam = 1)
    (g : ℝ) (p e : LC) (hp : p.plus = 0) (he : e.plus = 0) (z : ℝ) (ε : ℂ) :
    realBaseIntegral kin (r.numerator g p e) z ε = some 0 := by
  have two := r.two_loops ok legs order count
  obtain ⟨i, ne⟩ := second_index _ two j
  rcases r.other_chord ok order count R i j ne wire with target | physical
  · exact r.profile_axes ok legs order count R hr two i j ne target wire kin hx gauge g p e hp he z ε
  · exact r.profile_both_cuts ok legs order count R hr two i j ne physical wire
      kin hx gauge g p e hp he z ε

end DISFact.GluonPDF.RealThreePorts
