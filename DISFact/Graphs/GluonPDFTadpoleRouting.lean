import DISFact.Graphs.GluonPDFTadpoleIntegral

namespace DISFact.GluonPDF

open _root_.DISFact.GE PartonicEval Model.SM

variable {nf : ℕ} {Γ : CutGraph nf}

/-- **[G.38]** The self-loop leaves exactly one other port at the cubic vertex. -/
theorem cubicLoop_slots (ok : Γ.IsGluonPDF) (u : Fin Γ.g.nV)
    (hu : Γ.g.kind u = .ggg) (h : Fin Γ.g.nH)
    (vh : Γ.g.vtx h = u) (vp : Γ.g.vtx (Γ.g.pair h) = u)
    (j : Fin Γ.g.nH) (vj : Γ.g.vtx j = u) (jh : j ≠ h) (jp : j ≠ Γ.g.pair h) :
    Γ.g.halfEdgesAt u = {j, h, Γ.g.pair h} := by
  have size := (cubic_spare ok u hu h (Γ.g.pair h)).1
  have ne := (ok.wf.no_external h).symm
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl | rfl <;> simp [FGraph.halfEdgesAt, vj, vh, vp]
  · rw [size, Finset.card_triple_eq_three_iff.mpr ⟨jh, jp, ne⟩]

/-- **[G.38]** A direct target attachment would make the cubic tadpole
a singleton target-leg correction, excluded by Q-TLEG. -/
theorem cubicLoop_not_target (ok : Γ.IsGluonPDF) (u : Fin Γ.g.nV)
    (hu : Γ.g.kind u = .ggg) (h : Fin Γ.g.nH)
    (vh : Γ.g.vtx h = u) (vp : Γ.g.vtx (Γ.g.pair h) = u)
    (e : Fin Γ.g.nH) (te : Γ.g.kind (Γ.g.vtx e) = .target) :
    Γ.g.vtx (Γ.g.pair e) ≠ u := by
  intro pe
  apply ok.no_target_leg {u}
  obtain ⟨_, _, j, vj, jh, jp⟩ := cubic_spare ok u hu h (Γ.g.pair h)
  have slots := cubicLoop_slots ok u hu h vh vp j vj jh jp
  have leg : Γ.LegVertexOK u := by simp [CutGraph.LegVertexOK, hu, VertexKind.photonFlavor]
  refine ⟨?_, ?_, ⟨Γ.g.pair e, by simp [pe], by rw [Γ.g.pair_invol, te]⟩, ?_⟩
  · intro v hv
    rw [Finset.mem_singleton.mp hv]
    exact leg
  · exact ⟨u, Finset.mem_singleton_self _, fun v hv => by rw [Finset.mem_singleton.mp hv]⟩
  have unique (x) (vx : Γ.g.vtx x ∈ ({u} : Finset _))
      (px : Γ.g.vtx (Γ.g.pair x) ∉ ({u} : Finset _)) : x = j := by
    have mem : x ∈ Γ.g.halfEdgesAt u := by simp [FGraph.halfEdgesAt, Finset.mem_singleton.mp vx]
    rw [slots] at mem
    simp only [Finset.mem_insert, Finset.mem_singleton] at mem
    rcases mem with eq | eq | eq
    · exact eq
    · simp [eq, vp] at px
    · simp [eq, Γ.g.pair_invol, vh] at px
  intro x y hx hy
  exact (unique x hx.1 hx.2.1).trans (unique y hy.1 hy.2.1).symm

/-- **[G.38]** The target opposite the contact lands on the linear operator. -/
theorem cubicLoop_attachment (ok : Γ.IsGluonPDF) (u : Fin Γ.g.nV)
    (hu : Γ.g.kind u = .ggg) (h : Fin Γ.g.nH)
    (vh : Γ.g.vtx h = u) (vp : Γ.g.vtx (Γ.g.pair h) = u)
    (legs : partonicTreeLegs Γ .gluon) (order : Γ.g.gluonPower = 2)
    (count : Γ.g.gluonContacts.card = 1) (v : Fin Γ.g.nV)
    (s : ContactSlots Γ v) :
    ∃ e, Γ.g.kind (Γ.g.vtx e) = .target ∧
      Γ.g.vtx (Γ.g.pair e) = Γ.g.vtx (Γ.g.pair s.a) := by
  obtain ⟨k, _, only⟩ := one_contact_vertex ok order count
  have uk : u = k := by
    by_contra ne
    have z := only u ne
    simp [hu, VertexKind.gPower] at z
  subst k
  obtain ⟨l, r, _, _, sl, sr, targets⟩ := gluon_legs legs
  have external : ∃ e, Γ.g.kind (Γ.g.vtx e) = .target ∧
      Γ.side (Γ.g.vtx (Γ.g.pair e)) = Γ.side (Γ.g.vtx (Γ.g.pair s.a)) := by
    cases sv : Γ.side (Γ.g.vtx (Γ.g.pair s.a))
    · exact ⟨r, (targets r).mpr (.inr rfl), sr⟩
    · exact ⟨l, (targets l).mpr (.inl rfl), sl⟩
  obtain ⟨e, te, se⟩ := external
  have ne := cubicLoop_not_target ok u hu h vh vp e te
  have op := (free_vertex ok _ (only _ ne)).resolve_left (ok.wf.no_target_selfloop e te)
  exact ⟨e, te, operator_same_side ok _ _ op (cubic_wire ok order count u hu s.a s.ha).2 se⟩

/-- **[G.38]** The target opposite the contact lands on the linear
operator. This pins the Wilson coordinate and leaves one hard direction. -/
theorem cubicLoop_pinned_shape (ok : Γ.IsGluonPDF) (u : Fin Γ.g.nV)
    (hu : Γ.g.kind u = .ggg) (h : Fin Γ.g.nH)
    (vh : Γ.g.vtx h = u) (vp : Γ.g.vtx (Γ.g.pair h) = u)
    (legs : partonicTreeLegs Γ .gluon) (order : Γ.g.gluonPower = 2)
    (count : Γ.g.gluonContacts.card = 1) (v : Fin Γ.g.nV)
    (hv : Γ.g.IsGluonContact v) (s : ContactSlots Γ v) (q : LC) :
    ∃ R l k L j, routing Γ = some R ∧ externalPoint R q = some (l, k, L) ∧
      hardShape R = .one j (Pi.single j 1) := by
  refine VirtualThree.pinned_shape_of_attachment hu hv s ?_ ok legs order count q
  exact cubicLoop_attachment ok u hu h vh vp legs order count v s

/-- **[G.38]** At a cubic tadpole the two loop ends have opposite rows.
The remaining leg therefore carries no loop momentum in any routing. -/
theorem cubicLoop_third_row (ok : Γ.IsGluonPDF) (u : Fin Γ.g.nV)
    (hu : Γ.g.kind u = .ggg) (h : Fin Γ.g.nH)
    (vh : Γ.g.vtx h = u) (vp : Γ.g.vtx (Γ.g.pair h) = u)
    (j : Fin Γ.g.nH) (vj : Γ.g.vtx j = u) (jh : j ≠ h) (jp : j ≠ Γ.g.pair h)
    (R : MomentumRouting Γ) : R.loopCoeff j = 0 := by
  have ne := (ok.wf.no_external h).symm
  have slots := cubicLoop_slots ok u hu h vh vp j vj jh jp
  have cons := R.cons_loop u
  rw [slots, Finset.sum_insert (by simp [jh, jp]), Finset.sum_pair ne, R.pair_loop] at cons
  simpa using cons

/-- **[G.38]** A cut of a zero-row gluon cannot supply the second
Jacobian in the real PDF measurement, in either orientation. -/
theorem realDirection_zero_row (R : MomentumRouting Γ) (w j : Fin Γ.g.nH)
    (row : R.loopCoeff j = 0) : realDirection R w j = none := by
  cases eq : realDirection R w j with
  | none => rfl
  | some c =>
    have nz := ((realDirection_iff R w j c).mp eq).2.2
    simp [cutSlope, row] at nz

/-- **[G.38]** When a zero-row gluon crosses the cut, the real base
selector reports no supported direction, even with several cut lines. -/
theorem realBaseIntegral_zero_row_cut (ok : Γ.IsGluonPDF) (j : Fin Γ.g.nH)
    (field : Γ.g.field j = .gluon) (cut : Γ.IsCut j)
    (row : ∀ R : MomentumRouting Γ, R.loopCoeff j = 0)
    (kin : Kin nf) (num : Term Γ → HardSplit Γ → ℝ → ℂ → ℂ) (z : ℝ) (ε : ℂ) :
    realBaseIntegral kin num z ε = none := by
  let k := if Γ.side (Γ.g.vtx j) then j else Γ.g.pair j
  obtain ⟨hc, hs, hf⟩ := cut_to_left ok j cut .gluon rfl field _ rfl
  have mem : k ∈ cutReps (Γ := Γ) := by
    apply List.mem_filter.mpr
    exact ⟨List.mem_finRange _, by simp [k, hc, hs, hf]⟩
  have zero (R : MomentumRouting Γ) : R.loopCoeff k = 0 := by
    unfold k
    split <;> simp [R.pair_loop, row R]
  unfold realBaseIntegral
  split
  · rename_i R w h _ _ cuts
    rw [cuts, List.mem_singleton] at mem
    subst h
    rw [realDirection_zero_row R w k (zero R)]
    split <;> first | contradiction | rfl
  · rfl

/-- **[G.38]** On a cut through the third leg the selector returns
none, while the production real integral rejects the zero slope in
either orientation. This calculation needs no numerator hypothesis. -/
theorem cubicLoop_cut_evaluation (ok : Γ.IsGluonPDF) (u : Fin Γ.g.nV)
    (hu : Γ.g.kind u = .ggg) (h : Fin Γ.g.nH)
    (vh : Γ.g.vtx h = u) (vp : Γ.g.vtx (Γ.g.pair h) = u)
    (j : Fin Γ.g.nH) (vj : Γ.g.vtx j = u) (jh : j ≠ h) (jp : j ≠ Γ.g.pair h)
    (cut : Γ.IsCut j) (kin : Kin nf) (num : Term Γ → HardSplit Γ → ℝ → ℂ → ℂ)
    (z : ℝ) (ε : ℂ) :
    realBaseIntegral kin num z ε = none ∧
    ∀ (t : Term Γ) (L : FullLoop Γ) (c : Fin Γ.g.loops → ℤ) (w k : Fin Γ.g.nH),
      (k = j ∨ k = Γ.g.pair j) → pdfReal radialDimReg t L c w k (num t) z ε = 0 := by
  have row := cubicLoop_third_row ok u hu h vh vp j vj jh jp
  have field := (cubic_spare ok u hu h (Γ.g.pair h)).2.1 j vj
  refine ⟨realBaseIntegral_zero_row_cut ok j field cut row kin num z ε, ?_⟩
  intro t L c w k orientation
  have zero : t.route.loopCoeff k = 0 := by
    rcases orientation with rfl | rfl
    · exact row t.route
    · rw [t.route.pair_loop, row, neg_zero]
  simp [pdfReal, zero]

/-- **[G.38]** For an ordinary cubic self-loop in Feynman gauge the
production propagator supplies its metric term on either side of the cut.
The paired colours kill that term at every hard point, before the real
or virtual measure is applied. -/
theorem cubicLoop_metric_integrals (ok : Γ.IsGluonPDF) (u : Fin Γ.g.nV)
    (hu : Γ.g.kind u = .ggg) (h : Fin Γ.g.nH)
    (vh : Γ.g.vtx h = u) (vp : Γ.g.vtx (Γ.g.pair h) = u)
    (g : ℝ) (weight : Term Γ → HardSplit Γ → ℝ → ℂ → (Fin Γ.g.nH → Adj) → ℂ)
    (pol : Term Γ → HardSplit Γ → ℝ → ℂ → (Fin Γ.g.nH → Adj) → Fin Γ.g.nH → Fin 4 → ℂ)
    (other : HardSplit Γ → ℝ → ℂ → GEnd → GEnd → ℂ)
    (t : Term Γ) (gauge : t.kin.gaugeParam = 1)
    (left : t.gnum h = .feynman) (right : t.gnum (Γ.g.pair h) = .feynman)
    (L : FullLoop Γ) (c : Fin Γ.g.loops → ℤ) (w j : Fin Γ.g.nH) (z : ℝ) (ε : ℂ) :
    let num := fun H η d => metricLine t H η h (other H η d)
      (cubicLoopNumerator (Γ := Γ) u g weight pol t H η d)
    virtualLoop radialDimReg t L c num ε = 0 ∧ pdfReal radialDimReg t L c w j num z ε = 0 := by
  intro num
  have side : Γ.side (Γ.g.vtx h) = Γ.side (Γ.g.vtx (Γ.g.pair h)) := by rw [vh, vp]
  have zero (H η d) : num H η d = 0 := by
    unfold num
    rw [metricLine_same t H η h _ _ side gauge left right,
      cubicLoopNumerator_zero ok u hu ⟨h, vh, vp⟩, mul_zero]
  exact ⟨virtual_zero t L c num ε zero, real_zero t L c w j num z ε zero⟩

/-- **[G.38]** A physical cut cannot use the target line of the linear
operator. On that side it must meet the sole free leg of the tadpole. -/
theorem cubicLoop_cut_rep (ok : Γ.IsGluonPDF) (u : Fin Γ.g.nV)
    (hu : Γ.g.kind u = .ggg) (h : Fin Γ.g.nH)
    (vh : Γ.g.vtx h = u) (vp : Γ.g.vtx (Γ.g.pair h) = u)
    (legs : partonicTreeLegs Γ .gluon) (order : Γ.g.gluonPower = 2)
    (count : Γ.g.gluonContacts.card = 1) (v : Fin Γ.g.nV)
    (hv : Γ.g.IsGluonContact v) (s : ContactSlots Γ v)
    (j : Fin Γ.g.nH) (vj : Γ.g.vtx j = u) (jh : j ≠ h) (jp : j ≠ Γ.g.pair h)
    (b : Fin Γ.g.nH) (mem : b ∈ cutReps (Γ := Γ)) :
    Γ.IsCut j ∧ b = if Γ.side u then j else Γ.g.pair j := by
  have field := cut_gluon ok legs order count b mem
  have test := (List.mem_filter.mp mem).2
  simp only [Bool.and_eq_true] at test
  have cb : Γ.IsCut b := by simpa [Canon.isCut, CutGraph.IsCut, and_assoc] using test.1.1
  obtain ⟨wire, op⟩ := cubic_wire ok order count u hu s.a s.ha
  obtain ⟨k, ck, side, fk, eq⟩ :=
    cut_on_side ok b cb test.1.2 .gluon rfl field (Γ.side (Γ.g.vtx (Γ.g.pair s.a)))
  have vk : Γ.g.vtx k = u := by
    by_contra away
    obtain ⟨x, _, only⟩ := one_contact_vertex ok order count
    have ux : u = x := by
      by_contra ne
      have z := only u ne
      simp [hu, VertexKind.gPower] at z
    subst x
    have pk := (free_vertex ok _ (only _ away)).resolve_left ck.1
    have same := operator_same_side ok _ _ pk op side
    have va : Γ.g.vtx s.a = v := by
      have m : s.a ∈ (Γ.g.halfEdgesAt v).val := by rw [s.cover]; simp
      change s.a ∈ Γ.g.halfEdgesAt v at m
      exact (Finset.mem_filter.mp m).2
    have opp := wire.2.2
    rw [va] at opp
    have single := (cubic_linear_wire ok order count u v _ hu hv op opp).1
    obtain ⟨i, unique⟩ := linear_label ok _ op single
    obtain ⟨e, te, ve⟩ := cubicLoop_attachment ok u hu h vh vp legs order count v s
    obtain ⟨l, r, fl, fr, _, _, targets⟩ := gluon_legs legs
    have fe : Γ.g.field e = .gluon := by
      rcases (targets e).mp te with a | a
      · rw [a, fl]
      · rw [a, fr]
    have ei := unique _ ve (by rw [ok.wf.dual, fe]; rfl)
    exact ck.2.1 (by rw [unique k same fk, ← ei, Γ.g.pair_invol, te])
  have m : k ∈ Γ.g.halfEdgesAt u := by simp [FGraph.halfEdgesAt, vk]
  rw [cubicLoop_slots ok u hu h vh vp j vj jh jp] at m
  simp only [Finset.mem_insert, Finset.mem_singleton] at m
  rw [vk] at side
  rw [← side] at eq
  rcases m with e | e | e
  · subst k
    exact ⟨ck, eq⟩
  · exact (ck.2.2 (by rw [e, vh, vp])).elim
  · exact (ck.2.2 (by rw [e, vp, Γ.g.pair_invol, vh])).elim

/-- **[G.38]** The complete physical cut list is empty or consists of
the left-oriented third leg. The Wilson cut is measured separately. -/
theorem cubicLoop_cuts (ok : Γ.IsGluonPDF) (u : Fin Γ.g.nV)
    (hu : Γ.g.kind u = .ggg) (h : Fin Γ.g.nH)
    (vh : Γ.g.vtx h = u) (vp : Γ.g.vtx (Γ.g.pair h) = u)
    (legs : partonicTreeLegs Γ .gluon) (order : Γ.g.gluonPower = 2)
    (count : Γ.g.gluonContacts.card = 1) (v : Fin Γ.g.nV)
    (hv : Γ.g.IsGluonContact v) (s : ContactSlots Γ v)
    (j : Fin Γ.g.nH) (vj : Γ.g.vtx j = u) (jh : j ≠ h) (jp : j ≠ Γ.g.pair h) :
    (¬ Γ.IsCut j ∧ cutReps (Γ := Γ) = []) ∨
      (Γ.IsCut j ∧ cutReps (Γ := Γ) = [if Γ.side u then j else Γ.g.pair j]) := by
  have rep := cubicLoop_cut_rep ok u hu h vh vp legs order count v hv s j vj jh jp
  by_cases cut : Γ.IsCut j
  · refine .inr ⟨cut, ?_⟩
    have field := (cubic_spare ok u hu h (Γ.g.pair h)).2.1 j vj
    obtain ⟨hc, hs, hf⟩ := cut_to_left ok j cut .gluon rfl field u vj
    unfold cutReps
    refine filter_eq_singleton_of_unique (List.nodup_finRange _) (List.mem_finRange _) ?_ ?_
    · simp [hc, hs, hf]
    intro b m test
    exact (rep b (List.mem_filter.mpr ⟨m, test⟩)).2
  · exact .inl ⟨cut, List.eq_nil_iff_forall_not_mem.mpr fun b m => cut (rep b m).1⟩

/-- **[G.38]** With no physical cut the cubic tadpole has a defined
virtual endpoint, equal to zero for every regulator and scale. -/
theorem cubicLoop_virtual_endpoint (ok : Γ.IsGluonPDF) (u : Fin Γ.g.nV)
    (hu : Γ.g.kind u = .ggg) (h : Fin Γ.g.nH)
    (vh : Γ.g.vtx h = u) (vp : Γ.g.vtx (Γ.g.pair h) = u)
    (legs : partonicTreeLegs Γ .gluon) (order : Γ.g.gluonPower = 2)
    (count : Γ.g.gluonContacts.card = 1) (v : Fin Γ.g.nV)
    (hv : Γ.g.IsGluonContact v) (s : ContactSlots Γ v)
    (cuts : cutReps (Γ := Γ) = []) (kin : Kin nf)
    (g : ℝ) (weight : Term Γ → HardSplit Γ → ℝ → ℂ → (Fin Γ.g.nH → Adj) → ℂ)
    (pol : Term Γ → HardSplit Γ → ℝ → ℂ → (Fin Γ.g.nH → Adj) → Fin Γ.g.nH → Fin 4 → ℂ)
    (μ : ℝ) (ε : ℂ) :
    virtualEndpoint kin (cubicLoopNumerator (Γ := Γ) u g weight pol) μ ε = some 0 := by
  obtain ⟨R, l, k, L, j, hr, pin, shape⟩ :=
    cubicLoop_pinned_shape ok u hu h vh vp legs order count v hv s kin.q
  have measure := cubic_measure ok order count u v hu hv s
  have zero := virtual_zero (Term.base kin R) L (Pi.single j 1)
    (cubicLoopNumerator (Γ := Γ) u g weight pol (Term.base kin R)) ε
    (fun H η d => cubicLoopNumerator_zero ok u hu ⟨h, vh, vp⟩ g weight pol _ H η d)
  simp [virtualEndpoint, virtualBaseIntegral, hr, measure, pin, cuts, shape, zero]

end DISFact.GluonPDF
