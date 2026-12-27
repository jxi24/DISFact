import DISFact.Assembly.OrderTwoLadderValue
import DISFact.Assembly.RouteClass
import DISFact.Assembly.CtHandbagRelabelValue

/-!
# [P4.h11.c1] Routings of the DIS ladder

The representative of the ladder and every routing [GE.7] of its labellings: one loop is the target leg
`p`, the other the gluon `l`, up to signs and order; the photon momentum runs through the line `c c'`
only. Hence one hard direction, the gluon loop [GE.E27g].
-/

namespace DISFact

variable {nf : ℕ}

namespace OrderTwo

open CutGraph GE

/-- **[P4.h11.c1.d1]** The representative of the DIS ladder [P4.h10.a.d6]. Half-edges: `0, 1` target legs,
`2, 3` at `c`, `4, 5` at `c'`, `6, 7, 8` at `x`, `9, 10, 11` at `y`; lines `0–7`, `1–9`, `2–5`, `3–6`,
`4–10` and the gluon `8–11`. -/
abbrev ladderRep (f : Fin nf) (anti : Bool) : CutGraph nf := OrderTwoShape.ladder.graph f f anti

variable (f : Fin nf) (anti : Bool)

/-- **[P4.h11.c1.r1]** Every conserved flow on the ladder is fixed by its values on the target leg `0` and
on the gluon `8`. -/
def ladderFrame : TwoLoopFrame (ladderRep f anti) where
  c := (0 : Fin 12)
  t := (8 : Fin 12)
  α := (![1, -1, 1, -1, 1, -1, 1, -1, 0, 1, -1, 0] : Fin 12 → ℤ)
  β := (![0, 0, -1, 1, -1, 1, -1, 0, 1, 0, 1, -1] : Fin 12 → ℤ)
  eq := by
    intro y hy
    have s0 : (Finset.univ.filter fun h : Fin 12 => repVtx h = 0) = {0, 1} := by decide
    have s1 : (Finset.univ.filter fun h : Fin 12 => repVtx h = 1) = {2, 3} := by decide
    have s2 : (Finset.univ.filter fun h : Fin 12 => repVtx h = 2) = {4, 5} := by decide
    have s3 : (Finset.univ.filter fun h : Fin 12 => repVtx h = 3) = {6, 7, 8} := by decide
    change Fin 12 → ℤ at y
    have e0 : ∑ h ∈ Finset.univ.filter (fun h : Fin 12 => repVtx h = 0), y h = 0 :=
      hy.cons (0 : Fin 5)
    have e1 : ∑ h ∈ Finset.univ.filter (fun h : Fin 12 => repVtx h = 1), y h = 0 :=
      hy.cons (1 : Fin 5)
    have e2 : ∑ h ∈ Finset.univ.filter (fun h : Fin 12 => repVtx h = 2), y h = 0 :=
      hy.cons (2 : Fin 5)
    have e3 : ∑ h ∈ Finset.univ.filter (fun h : Fin 12 => repVtx h = 3), y h = 0 :=
      hy.cons (3 : Fin 5)
    rw [s0, Finset.sum_pair (by decide)] at e0
    rw [s1, Finset.sum_pair (by decide)] at e1
    rw [s2, Finset.sum_pair (by decide)] at e2
    rw [s3, Finset.sum_insert (by decide), Finset.sum_pair (by decide)] at e3
    have p0 : y 7 = -y 0 := hy.pair (0 : Fin 12)
    have p1 : y 9 = -y 1 := hy.pair (1 : Fin 12)
    have p2 : y 5 = -y 2 := hy.pair (2 : Fin 12)
    have p3 : y 6 = -y 3 := hy.pair (3 : Fin 12)
    have p4 : y 10 = -y 4 := hy.pair (4 : Fin 12)
    have p8 : y 11 = -y 8 := hy.pair (8 : Fin 12)
    intro h
    change Fin 12 at h
    change y h = (![1, -1, 1, -1, 1, -1, 1, -1, 0, 1, -1, 0] : Fin 12 → ℤ) h * y 0 +
      (![0, 0, -1, 1, -1, 1, -1, 0, 1, 0, 1, -1] : Fin 12 → ℤ) h * y 8
    fin_cases h <;> simp <;> omega

/-- **[P4.h11.c1.d2]** The routings of the ladder in use: loop `k` is a target leg, loop `j` the gluon, up
to signs, and `q` runs through `c c'` only. -/
structure LadderRoute {f : Fin nf} {anti : Bool} (R : MomentumRouting (ladderRep f anti))
    (k j : Fin (ladderRep f anti).g.loops) : Prop where
  ne : k ≠ j
  all : ∀ i, i = k ∨ i = j
  pk : R.loopCoeff (0 : Fin 12) k = 1 ∨ R.loopCoeff (0 : Fin 12) k = -1
  pj : R.loopCoeff (0 : Fin 12) j = 0
  gk : R.loopCoeff (8 : Fin 12) k = 0
  gj : R.loopCoeff (8 : Fin 12) j = 1 ∨ R.loopCoeff (8 : Fin 12) j = -1
  q0 : R.qCoeff (0 : Fin 12) = 0
  q8 : R.qCoeff (8 : Fin 12) = 0
  q2 : R.qCoeff (2 : Fin 12) = 1

variable {f anti}

/-- **[P4.h11.c1.r2]** The loop coefficients of a line of the ladder. -/
theorem ladder_loopCoeff (R : MomentumRouting (ladderRep f anti)) (h : Fin 12)
    (i : Fin (ladderRep f anti).g.loops) :
    R.loopCoeff h i = (ladderFrame f anti).α h * R.loopCoeff (0 : Fin 12) i +
      (ladderFrame f anti).β h * R.loopCoeff (8 : Fin 12) i :=
  (ladderFrame f anti).eq _ (R.conserved i) h

/-- **[P4.h11.c1.r3]** The photon vertices of the ladder are in no region. -/
theorem ladderRep_not_mem_regionUnion {v : Fin 5} (hv : v = 1 ∨ v = 2) :
    v ∉ (ladderRep f anti).regionUnion := by
  intro h
  obtain ⟨R, hR⟩ := (CutGraph.mem_regionUnion (Γ := ladderRep f anti) v).1 h
  rcases hv with rfl | rfl
  · exact R.2.current_not_mem (1 : Fin 5) f rfl hR
  · exact R.2.current_not_mem (2 : Fin 5) f rfl hR

/-- **[P4.h11.c1.r4]** The numbering of the representative by its own labels is a skeleton. -/
theorem ladderRep_hasSkel : HasSkel (ladderRep f anti) id (OrderTwoShape.ladder.flav f f)
    (OrderTwoShape.ladder.next anti) OrderTwoShape.ladder.joined
    ![true, true, false, OrderTwoShape.ladder.sides.1, OrderTwoShape.ladder.sides.2] :=
  repGraph_hasSkel _ _ _ _ _ _ _ _ _ (by intro i; cases anti <;> fin_cases i <;> rfl)
    (by intro i; cases anti <;> fin_cases i <;> rfl) rfl rfl

/-- **[P4.h11.c1.r5]** The target, `x` and `y` form a region of the ladder. -/
theorem ladderRep_isRegion : (ladderRep f anti).IsRegion (skelSet (id : Fin 5 → Fin 5) (true, true)) :=
  isRegion_skelSet (OrderTwoShape.ladder.graph_spec f f anti).1 (S := OrderTwoShape.ladder)
    ladderRep_hasSkel (by decide)

/-- **[P4.h11.c1.r5a]** The vertices of [P4.h11.c1.r5]. -/
theorem skelSet_top : skelSet (id : Fin 5 → Fin 5) (true, true) = {0, 3, 4} := by
  ext v
  rw [show v = (id : Fin 5 → Fin 5) v from rfl, mem_skelSet Function.injective_id]
  revert v
  decide

/-- **[P4.h11.c1.r6]** The `q` search on a relabelled ladder reaches both currents. -/
theorem ladderRep_seenQ (σV : Equiv.Perm (Fin (ladderRep f anti).g.nV))
    (σH : Equiv.Perm (Fin (ladderRep f anti).g.nH)) (v : Fin (ladderRep f anti).g.nV)
    (hv : GE.qSource (ladderRep f anti) v ≠ 0) : SeenQ (ladderRep f anti) σV σH 5 v := by
  have n1 : (1 : Fin 5) ∉ (ladderRep f anti).regionUnion := ladderRep_not_mem_regionUnion (.inl rfl)
  have n2 : (2 : Fin 5) ∉ (ladderRep f anti).regionUnion := ladderRep_not_mem_regionUnion (.inr rfl)
  have up : ∀ n w, SeenQ (ladderRep f anti) σV σH n w → SeenQ (ladderRep f anti) σV σH (n + 1) w :=
    fun n w h => Canon.bfsFrom_succ h
  have up4 : ∀ w, SeenQ (ladderRep f anti) σV σH 1 w → SeenQ (ladderRep f anti) σV σH 5 w :=
    fun w h => up _ _ (up _ _ (up _ _ (up _ _ h)))
  have key : SeenQ (ladderRep f anti) σV σH 5 (1 : Fin 5) ∧
      SeenQ (ladderRep f anti) σV σH 5 (2 : Fin 5) := by
    obtain ⟨w, hw, h0⟩ := exists_rootInit_photon (Γ := ladderRep f anti) (σV := σV) (σH := σH)
      (u := (1 : Fin 5)) rfl
    have h0 : SeenQ (ladderRep f anti) σV σH 0 w := h0
    have hw' : w = (1 : Fin 5) ∨ w = (2 : Fin 5) := by
      change Fin 5 at w
      fin_cases w <;> first
        | exact Or.inl rfl | exact Or.inr rfl | exact absurd hw Bool.false_ne_true
    rcases hw' with rfl | rfl
    · exact ⟨up4 _ (up _ _ h0),
        up4 _ (SeenQ.step (Γ := ladderRep f anti) (n := 0) (5 : Fin 12) n2 n1 h0)⟩
    · exact ⟨up4 _ (SeenQ.step (Γ := ladderRep f anti) (n := 0) (2 : Fin 12) n1 n2 h0),
        up4 _ (up _ _ h0)⟩
  have hv' : v = (1 : Fin 5) ∨ v = (2 : Fin 5) := by
    change Fin 5 at v
    fin_cases v <;> first
      | exact Or.inl rfl | exact Or.inr rfl | exact absurd rfl hv
  rcases hv' with rfl | rfl
  · exact key.1
  · exact key.2

/-- **[P4.h11.c1.r7]** `q` runs through the line `c c'` only, for a routing that keeps `q` off the
regions. -/
theorem ladder_qCoeff {R : MomentumRouting (ladderRep f anti)}
    (hR : R.QAvoids (ladderRep f anti).regionUnion) :
    R.qCoeff (0 : Fin 12) = 0 ∧ R.qCoeff (8 : Fin 12) = 0 ∧ R.qCoeff (2 : Fin 12) = 1 := by
  have hm : ∀ v : Fin 5, v ∈ ({0, 3, 4} : Finset (Fin 5)) → v ∈ (ladderRep f anti).regionUnion :=
    fun v hv => (CutGraph.mem_regionUnion (Γ := ladderRep f anti) v).2
      ⟨⟨_, ladderRep_isRegion⟩, by
        change v ∈ skelSet (id : Fin 5 → Fin 5) (true, true)
        rw [skelSet_top]; exact hv⟩
  have q6 : R.qCoeff (6 : Fin 12) = 0 := hR (6 : Fin 12) (hm 3 (by decide))
  have q3 : R.qCoeff (3 : Fin 12) = -R.qCoeff (6 : Fin 12) := R.pair_q (6 : Fin 12)
  refine ⟨hR (0 : Fin 12) (hm 0 (by decide)), hR (8 : Fin 12) (hm 3 (by decide)), ?_⟩
  have key : ∀ y : Fin 12 → ℤ, ∑ h ∈ Finset.univ.filter (fun h : Fin 12 => repVtx h = 1), y h = 1 →
      y 2 + y 3 = 1 := by
    intro y hy
    have s1 : (Finset.univ.filter fun h : Fin 12 => repVtx h = 1) = {2, 3} := by decide
    rwa [s1, Finset.sum_pair (by decide)] at hy
  have e1 : R.qCoeff (2 : Fin 12) + R.qCoeff (3 : Fin 12) = 1 := key R.qCoeff (R.cons_q (1 : Fin 5))
  rw [q3, q6, neg_zero, add_zero] at e1
  exact e1

/-- **[P4.h11.c1.r7a]** The ladder has two loops. -/
theorem ladderRep_loops : (ladderRep f anti).g.loops = 2 := by
  simp [FGraph.loops, OrderTwoShape.graph, repGraph]

/-- **[P4.h11.c1.r7b]** The two elements of `Fin 2`. -/
theorem exists_two {n : ℕ} (hn : n = 2) : ∃ i0 i1 : Fin n, i0 ≠ i1 ∧ ∀ i, i = i0 ∨ i = i1 := by
  subst hn
  exact ⟨0, 1, by decide, by decide⟩

/-- **[P4.h11.c1.r7c]** The candidate directions [GE.E27d] with two loops that vanish on loop `k`. -/
theorem hardDirs_two {n : ℕ} (hn : n = 2) {k j : Fin n} (hne : k ≠ j) (p : (Fin n → ℤ) → Bool)
    (hp : ∀ c, p c = decide (c k = 0)) :
    ((List.finRange n).map (fun j => (Pi.single j 1 : Fin n → ℤ)) ++
      (List.finRange n).flatMap fun j => ((List.finRange n).filter fun k => decide (j < k)).flatMap
        fun k => [Pi.single j 1 - Pi.single k 1, Pi.single j 1 + Pi.single k 1]).filter p =
          [Pi.single j 1] := by
  subst hn
  have hF : List.finRange 2 = [(0 : Fin 2), 1] := by decide
  rw [List.filter_congr fun c _ => hp c, hF]
  have key : ∀ k j : Fin 2, k ≠ j → (k = 0 ∧ j = 1) ∨ (k = 1 ∧ j = 0) := by decide
  have hkj := key k j hne
  rcases hkj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [List.filter_cons]

/-- **[P4.h11.c1.r8] Two loops:** if each loop's coordinate line is a target leg or the gluon, one loop is
the target leg, the other the gluon. -/
theorem ladderRoute_of_coord {R : MomentumRouting (ladderRep f anti)}
    (hR : R.QAvoids (ladderRep f anti).regionUnion)
    (hc : ∀ i, R.coord i ∈ ({0, 1, 7, 8, 9, 11} : Finset (Fin 12))) :
    ∃ k j, LadderRoute R k j := by
  obtain ⟨q0, q8, q2⟩ := ladder_qCoeff hR
  have key : ∀ i i', (R.loopCoeff (0 : Fin 12) i' = Pi.single (M := fun _ => ℤ) i 1 i' ∨
      R.loopCoeff (0 : Fin 12) i' = -Pi.single (M := fun _ => ℤ) i 1 i') ∧ (∀ i'', (R.loopCoeff
        (0 : Fin 12) i'' = Pi.single (M := fun _ => ℤ) i 1 i'' ∨ R.loopCoeff (0 : Fin 12) i'' =
          -Pi.single (M := fun _ => ℤ) i 1 i'')) ∨
      ∀ i'', (R.loopCoeff (8 : Fin 12) i'' = Pi.single (M := fun _ => ℤ) i 1 i'' ∨
        R.loopCoeff (8 : Fin 12) i'' = -Pi.single (M := fun _ => ℤ) i 1 i'') := by
    intro i i'
    have h1 : ∀ i'', R.loopCoeff (R.coord i) i'' = Pi.single (M := fun _ => ℤ) i 1 i'' :=
      fun i'' => congrFun (R.coord_loop i) i''
    have h2 := hc i
    generalize R.coord i = e at h1 h2
    change Fin 12 at e
    have h3 : ∀ i'', _ = Pi.single (M := fun _ => ℤ) i 1 i'' := fun i'' =>
      (ladder_loopCoeff R e i'').symm.trans (h1 i'')
    have ht : ∀ e : Fin 12, e ∈ ({0, 1, 7, 8, 9, 11} : Finset (Fin 12)) →
        ((![1, -1, 1, -1, 1, -1, 1, -1, 0, 1, -1, 0] : Fin 12 → ℤ) e = 1 ∨
          (![1, -1, 1, -1, 1, -1, 1, -1, 0, 1, -1, 0] : Fin 12 → ℤ) e = -1) ∧
          (![0, 0, -1, 1, -1, 1, -1, 0, 1, 0, 1, -1] : Fin 12 → ℤ) e = 0 ∨
        (![1, -1, 1, -1, 1, -1, 1, -1, 0, 1, -1, 0] : Fin 12 → ℤ) e = 0 ∧
          ((![0, 0, -1, 1, -1, 1, -1, 0, 1, 0, 1, -1] : Fin 12 → ℤ) e = 1 ∨
          (![0, 0, -1, 1, -1, 1, -1, 0, 1, 0, 1, -1] : Fin 12 → ℤ) e = -1) := by decide
    have h4 : ∀ i'', (![1, -1, 1, -1, 1, -1, 1, -1, 0, 1, -1, 0] : Fin 12 → ℤ) e *
        R.loopCoeff (0 : Fin 12) i'' + (![0, 0, -1, 1, -1, 1, -1, 0, 1, 0, 1, -1] : Fin 12 → ℤ) e *
          R.loopCoeff (8 : Fin 12) i'' = Pi.single (M := fun _ => ℤ) i 1 i'' := h3
    rcases ht e h2 with ⟨a | a, b⟩ | ⟨a, b | b⟩ <;> rw [a, b] at h4
    · have : ∀ i'', R.loopCoeff (0 : Fin 12) i'' = Pi.single (M := fun _ => ℤ) i 1 i'' ∨
          R.loopCoeff (0 : Fin 12) i'' = -Pi.single (M := fun _ => ℤ) i 1 i'' :=
        fun i'' => .inl (by have := h4 i''; linarith)
      exact .inl ⟨this i', this⟩
    · have : ∀ i'', R.loopCoeff (0 : Fin 12) i'' = Pi.single (M := fun _ => ℤ) i 1 i'' ∨
          R.loopCoeff (0 : Fin 12) i'' = -Pi.single (M := fun _ => ℤ) i 1 i'' :=
        fun i'' => .inr (by have := h4 i''; linarith)
      exact .inl ⟨this i', this⟩
    · exact .inr fun i'' => .inl (by have := h4 i''; linarith)
    · exact .inr fun i'' => .inr (by have := h4 i''; linarith)
  have hs : ∀ i, (∀ i'', R.loopCoeff (0 : Fin 12) i'' = Pi.single (M := fun _ => ℤ) i 1 i'' ∨
      R.loopCoeff (0 : Fin 12) i'' = -Pi.single (M := fun _ => ℤ) i 1 i'') ∨
      ∀ i'', R.loopCoeff (8 : Fin 12) i'' = Pi.single (M := fun _ => ℤ) i 1 i'' ∨
        R.loopCoeff (8 : Fin 12) i'' = -Pi.single (M := fun _ => ℤ) i 1 i'' :=
    fun i => (key i i).imp (fun h => h.2) id
  obtain ⟨i0, i1, h01, hall⟩ := exists_two ladderRep_loops
  have mk : ∀ k j, k ≠ j → (∀ i, i = k ∨ i = j) →
      (∀ i'', R.loopCoeff (0 : Fin 12) i'' = Pi.single (M := fun _ => ℤ) k 1 i'' ∨
        R.loopCoeff (0 : Fin 12) i'' = -Pi.single (M := fun _ => ℤ) k 1 i'') →
      (∀ i'', R.loopCoeff (8 : Fin 12) i'' = Pi.single (M := fun _ => ℤ) j 1 i'' ∨
        R.loopCoeff (8 : Fin 12) i'' = -Pi.single (M := fun _ => ℤ) j 1 i'') → LadderRoute R k j := by
    intro k j hkj ha hp hg
    refine ⟨hkj, ha, ?_, ?_, ?_, ?_, q0, q8, q2⟩
    · simpa using hp k
    · simpa [hkj.symm] using hp j
    · simpa [hkj] using hg k
    · simpa using hg j
  have excl : ∀ y : Fin (ladderRep f anti).g.loops → ℤ,
      (∀ i'', y i'' = Pi.single (M := fun _ => ℤ) i0 1 i'' ∨
        y i'' = -Pi.single (M := fun _ => ℤ) i0 1 i'') →
      (∀ i'', y i'' = Pi.single (M := fun _ => ℤ) i1 1 i'' ∨
        y i'' = -Pi.single (M := fun _ => ℤ) i1 1 i'') → False := by
    intro y h1 h2
    have a := h1 i0
    have b := h2 i0
    simp only [Pi.single_eq_same, Pi.single_eq_of_ne h01, neg_zero, or_self] at a b
    omega
  rcases hs i0 with a | a <;> rcases hs i1 with b | b
  · exact (excl _ a b).elim
  · exact ⟨i0, i1, mk _ _ h01 hall a b⟩
  · exact ⟨i1, i0, mk _ _ h01.symm (fun i => (hall i).symm) b a⟩
  · exact (excl _ a b).elim

/-- **[P4.h11.c1.r9] Every routing [GE.7] of a labelling of the ladder** has one target loop and one gluon
loop. -/
theorem exists_ladderRoute (σV : Equiv.Perm (Fin (ladderRep f anti).g.nV))
    (σH : Equiv.Perm (Fin (ladderRep f anti).g.nH))
    {R' : MomentumRouting ((ladderRep f anti).relabel σV σH)}
    (hR : routing ((ladderRep f anti).relabel σV σH) = some R') :
    ∃ k j, LadderRoute R'.unrelabel k j := by
  have hD : (ladderRep f anti).IsDIS :=
    ((Set.Finite.mem_toFinset _).mp (OrderTwoShape.ladder.graph_mem_disGraphs f f anti)).1
  obtain ⟨hcan, hq⟩ := canonical_of_routing_relabel (σV := σV) (σH := σH) hD.wf (Nat.succ_pos 4 : 0 < 5)
    (by
      have key : ∀ g : Fin 5 → ℤ, g 0 + g 1 + g 2 + g 3 + g 4 = 0 → ∑ v, g v = 0 := fun g h => by
        rw [Fin.sum_univ_five]; exact h
      exact key (qSource (ladderRep f anti)) rfl)
    (Canon.hasCutWilson_eq_false_of_isDIS hD.toIsDISBase) (ladderRep_seenQ σV σH) hR
  refine ladderRoute_of_coord hq fun i => ?_
  have H := (ladderRep_hasSkel (f := f) (anti := anti)).map (CutGraph.relabelIso _ σV σH)
  have h1 := ladder_coord (hD.relabel σV σH) H hcan i
  obtain ⟨e, he⟩ := σH.surjective (R'.coord i)
  have he' : R'.unrelabel.coord i = e := by
    change σH.symm (R'.coord i) = e
    rw [← he, σH.symm_apply_apply]
  rw [he']
  rw [← he] at h1
  unfold Canon.isQuarkLine Canon.atTarget at h1
  rw [relabel_field, relabel_pair, relabel_vtx, relabel_vtx, relabel_kind, relabel_kind] at h1
  clear he he' H hcan hq hR
  change Fin 12 at e
  have hm : ∀ e : Fin 12, e ∈ ({0, 1, 7, 8, 9, 11} : Finset (Fin 12)) ∨
      (e = 2 ∨ e = 3 ∨ e = 4 ∨ e = 5 ∨ e = 6 ∨ e = 10) := by decide
  refine (hm e).resolve_right fun hr => ?_
  rcases h1 with h1 | h1
  · cases anti <;> rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact Bool.noConfusion (show true = false from h1)
  · rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact Bool.noConfusion (show false = true from h1)

/-- **[P4.h11.c1.r10] One hard direction:** the hard loop [GE.E27g] of the ladder is the gluon loop. -/
theorem ladder_hardShape {R : MomentumRouting (ladderRep f anti)}
    {k j : Fin (ladderRep f anti).g.loops} (h : LadderRoute R k j) :
    hardDirs R = [Pi.single j 1] := by
  have hT : ∀ c, annihTarget R c = true ↔ c k = 0 := by
    intro c
    have hsum : ∀ e : Fin 12, (∑ i, R.loopCoeff e i * c i) = R.loopCoeff e k * c k +
        R.loopCoeff e j * c j := fun e => by
      rw [← Finset.sum_pair (f := fun i => R.loopCoeff e i * c i) h.ne]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext i
      simpa using h.all i
    unfold annihTarget
    rw [List.all_eq_true]
    constructor
    · intro H
      have h0 := H (0 : Fin 12) (List.mem_finRange _)
      rw [show ((ladderRep f anti).g.kind ((ladderRep f anti).g.vtx (0 : Fin 12)) != .target) = false
        from rfl, Bool.false_or, beq_iff_eq, hsum, h.pj] at h0
      rcases h.pk with a | a <;> rw [a] at h0 <;> omega
    · intro hc e _
      change Fin 12 at e
      by_cases he : e = 0 ∨ e = 1
      · refine Bool.or_eq_true_iff.2 (.inr ?_)
        rw [beq_iff_eq, hsum, hc, mul_zero, zero_add, ladder_loopCoeff R e j, h.pj]
        rcases he with rfl | rfl <;> simp [ladderFrame]
      · refine Bool.or_eq_true_iff.2 (.inl ?_)
        fin_cases e <;> first | exact absurd (.inl rfl) he | exact absurd (.inr rfl) he | rfl
  exact hardDirs_two ladderRep_loops h.ne _ fun c => by
    rw [Bool.eq_iff_iff, decide_eq_true_eq]; exact hT c

end OrderTwo

end DISFact
