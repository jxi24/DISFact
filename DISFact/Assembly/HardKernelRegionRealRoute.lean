import DISFact.Assembly.HardKernelRegionRealPre
import DISFact.Assembly.HardKernelTwoCut
import DISFact.Assembly.OrderTwoRegionList
import DISFact.Assembly.RouteGluonChord
import DISFact.Assembly.CtHandbagRelabelValue

/-!
# [P4.h13.reg.c9] Every routing of a labelling of a real-emission graph is a `LoopRoute`

The coordinate lines of the canonical routing [GE.7p'] are a target leg and the gluon: the quark lines off the target
reach every other vertex (`growSet`), so they are on the spanning tree. The photon momentum is off the target. It may run
through the gluon (struck line), which `LoopRoute` allows.
-/

namespace DISFact.RegionReal

open Complex _root_.DISFact.GE _root_.DISFact.PartonicEval _root_.DISFact.CtGraphs _root_.DISFact.OrderTwo
  _root_.DISFact.HardKernelReal

variable {nf : ℕ}

/-! ### Regions -/

/-- **[P4.h13.reg.c9.d1]** The collinear vertices of a graph on five vertices: the target, and at most `3` (if `b3`)
and `4` (if `b4`). -/
def UnionIn (Γ : CutGraph nf) (b3 b4 : Prop) : Prop :=
  (∀ v : Fin Γ.g.nV, v.1 = 0 → v ∈ Γ.regionUnion) ∧
    ∀ v : Fin Γ.g.nV, v ∈ Γ.regionUnion → v.1 = 0 ∨ (v.1 = 3 ∧ b3) ∨ (v.1 = 4 ∧ b4)

/-- **[P4.h13.reg.c9.h1]** The collinear vertices from the list of contents [P4.h10.a.d12]. -/
theorem unionIn_shape {S : OrderTwoShape} {f : Fin nf} {V : Fin 5 → Fin (S.graph f f false).g.nV}
    (H : HasSkel (S.graph f f false) V (S.flav f f) (S.next false) S.joined
      ![true, true, false, S.sides.1, S.sides.2]) (hV : ∀ i, (V i).1 = i.1) (h0 : (false, false) ∈ S.contents) :
    UnionIn (S.graph f f false) (∃ c ∈ S.contents, c.1 = true) (∃ c ∈ S.contents, c.2 = true) := by
  have hD : (S.graph f f false).IsDIS := ((Set.Finite.mem_toFinset _).1 (S.graph_mem_disGraphs f f false)).1
  constructor
  · intro v hv
    have h1 : v = V 0 := Fin.ext (by rw [hv, hV]; rfl)
    rw [h1]
    exact (CutGraph.mem_regionUnion _).2 ⟨⟨_, isRegion_skelSet hD.wf H h0⟩, (mem_skelSet H.bij.injective _ 0).2 rfl⟩
  · intro v hv
    obtain ⟨R, hR⟩ := (CutGraph.mem_regionUnion v).1 hv
    obtain ⟨c, hc, hi⟩ := region_content hD R H
    obtain ⟨i, rfl⟩ := H.bij.surjective v
    have h1 := (hi i).1 hR
    rw [hV]
    fin_cases i
    · exact .inl rfl
    · exact absurd h1 Bool.false_ne_true
    · exact absurd h1 Bool.false_ne_true
    · exact .inr (.inl ⟨rfl, c, hc, h1⟩)
    · exact .inr (.inr ⟨rfl, c, hc, h1⟩)

/-- **[P4.h13.reg.c9.h2]** The collinear vertices of the four graphs. -/
theorem unionIn_real (f : Fin nf) : UnionIn (ladderG f) True True ∧ UnionIn (outerLeftG f) True False ∧
    UnionIn (outerRightG f) True False ∧ UnionIn (struckG f) False False := by
  obtain ⟨e1, e2, e3, e4⟩ := graph_eq f f
  have mono : ∀ {Γ : CutGraph nf} {a b c d : Prop}, UnionIn Γ a b → (a → c) → (b → d) → UnionIn Γ c d :=
    fun h h1 h2 => ⟨h.1, fun v hv => (h.2 v hv).imp_right (Or.imp (And.imp_right h1) (And.imp_right h2))⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← e1]
    exact mono (unionIn_shape (S := .ladder) (V := (id : Fin 5 → Fin 5))
      (repGraph_hasSkel _ _ _ _ _ _ _ _ _ (by decide) (by decide) rfl rfl) (fun _ => rfl) (by decide))
      (fun _ => trivial) (fun _ => trivial)
  · rw [← e2]
    exact mono (unionIn_shape (S := .outer true false) (V := (id : Fin 5 → Fin 5))
      (repGraph_hasSkel _ _ _ _ _ _ _ _ _ (by decide) (by decide) rfl rfl) (fun _ => rfl) (by decide))
      (fun _ => trivial) (by decide)
  · rw [← e3]
    exact mono (unionIn_shape (S := .outer false true) (V := (id : Fin 5 → Fin 5))
      (repGraph_hasSkel _ _ _ _ _ _ _ _ _ (by decide) (by decide) rfl rfl) (fun _ => rfl) (by decide))
      (fun _ => trivial) (by decide)
  · rw [← e4]
    exact mono (unionIn_shape (S := .struck none) (V := (id : Fin 5 → Fin 5))
      (repGraph_hasSkel _ _ _ _ _ _ _ _ _ (by decide) (by decide) rfl rfl) (fun _ => rfl) (by decide))
      (by decide) (by decide)

/-! ### Searches -/

/-- **[P4.h13.reg.c9.d2]** The vertices reached from `s` in `n` sweeps through the half-edges `E` of `realG`. -/
def growSet (p : Fin 12 → Fin 12) (E : List (Fin 12)) : ℕ → List (Fin 5) → List (Fin 5)
  | 0, s => s
  | n + 1, s => growSet p E n s ++ (E.filter fun e => (growSet p E n s).contains (OrderTwo.repVtx (p e))).map OrderTwo.repVtx

/-- **[P4.h13.reg.c9.h3]** A search that sees the neighbours along `E` sees [P4.h13.reg.c9.d2]. -/
theorem reach_growSet {p : Fin 12 → Fin 12} {E : List (Fin 12)} {S : ℕ → Fin 5 → Prop}
    (hs : ∀ n, ∀ e ∈ E, S n (OrderTwo.repVtx (p e)) → S (n + 1) (OrderTwo.repVtx e)) (hm : ∀ n w, S n w → S (n + 1) w) {r : Fin 5}
    (h0 : S 0 r) : ∀ n, ∀ w ∈ growSet p E n [r], S n w := by
  intro n
  induction n with
  | zero => intro w hw; rw [List.mem_singleton.1 hw]; exact h0
  | succ n ih =>
    intro w hw
    rcases List.mem_append.1 hw with h | h
    · exact hm _ _ (ih w h)
    · obtain ⟨e, he, rfl⟩ := List.mem_map.1 h
      obtain ⟨h1, h2⟩ := List.mem_filter.1 he
      exact hs n e h1 (ih _ (List.contains_iff_mem.1 h2))

/-! ### The routing -/

variable {f : Fin nf} {p : Fin 12 → Fin 12} {hp : ∀ h, p (p h) = h} {sx sy : Bool}

/-- **[P4.h13.reg.c9.h4]** The photon vertices are `1` and `2`. -/
theorem photon_real {w : Fin 5} (hw : ((realG f p hp sx sy).g.kind w).photonFlavor.isSome = true) : w = 1 ∨ w = 2 := by
  fin_cases w <;> first | exact .inl rfl | exact .inr rfl | exact absurd hw Bool.false_ne_true

/-- **[P4.h13.reg.c9.a] Every routing [GE.7] of a labelling of `realG` is a `LoopRoute`**, if quark lines `E` off the
target join the other vertices and lines `EQ` off all regions join the currents. -/
theorem exists_loopRoute (hD : (realG f p hp sx sy).IsDIS) {hq hg : Fin 12} (hg8 : hg = 8 ∨ hg = 11) (p8 : p 8 = 11)
    {E EQ : List (Fin 12)} (hE : ∀ e ∈ E, (e ≠ 8 ∧ e ≠ 11) ∧ OrderTwo.repVtx e ≠ 0 ∧ OrderTwo.repVtx (p e) ≠ 0)
    (hr : ∀ r ∈ [(1 : Fin 5), 2], ∀ w ∈ [(1 : Fin 5), 2, 3, 4], w ∈ growSet p E 5 [r])
    (hEQ : ∀ e ∈ EQ, OrderTwo.repVtx e ∉ (realG f p hp sx sy).regionUnion ∧ OrderTwo.repVtx (p e) ∉ (realG f p hp sx sy).regionUnion)
    (hrQ : ∀ r ∈ [(1 : Fin 5), 2], ∀ w ∈ [(1 : Fin 5), 2], w ∈ growSet p EQ 5 [r])
    (h0 : (0 : Fin 5) ∈ (realG f p hp sx sy).regionUnion) (hp0 : OrderTwo.repVtx (p 0) ≠ 0) (hp1 : OrderTwo.repVtx (p 1) ≠ 0)
    (hcq : ∀ e ∈ [0, p 0, 1, p 1, 8, 11], e ≠ hq ∧ e ≠ p hq)
    (σV : Equiv.Perm (Fin (realG f p hp sx sy).g.nV)) (σH : Equiv.Perm (Fin (realG f p hp sx sy).g.nH))
    {R' : MomentumRouting ((realG f p hp sx sy).relabel σV σH)}
    (hR : routing ((realG f p hp sx sy).relabel σV σH) = some R') :
    ∃ k j, LoopRoute R'.unrelabel hq hg k j := by
  have p11 : p 11 = 8 := by rw [← p8, hp]
  have hW := Canon.hasCutWilson_eq_false_of_isDIS hD.toIsDISBase
  have hsum : ∑ v, qSource (realG f p hp sx sy) v = 0 := by
    have key : ∀ g : Fin 5 → ℤ, g 0 + g 1 + g 2 + g 3 + g 4 = 0 → ∑ v, g v = 0 := fun g h => by
      rw [Fin.sum_univ_five]; exact h
    exact key (qSource (realG f p hp sx sy)) rfl
  have two : ∀ {w : Fin 5}, w = 1 ∨ w = 2 → w ∈ [(1 : Fin 5), 2] := by decide
  have four : ∀ {w : Fin 5}, w ≠ 0 → w ∈ [(1 : Fin 5), 2, 3, 4] := by decide
  have hql : ∀ e : Fin 12, e ≠ 8 ∧ e ≠ 11 → Canon.isQuarkLine (realG f p hp sx sy) e = true := by
    rintro e ⟨a, b⟩
    fin_cases e <;> first | rfl | exact absurd rfl a | exact absurd rfl b
  have hoff : ∀ e : Fin 12, OrderTwo.repVtx e ≠ 0 ∧ OrderTwo.repVtx (p e) ≠ 0 → Canon.atTarget (realG f p hp sx sy) e = false := by
    have hk : ∀ v : Fin 5, v ≠ 0 → ((realG f p hp sx sy).g.kind v == .target) = false := by
      intro v hv; fin_cases v <;> first | rfl | exact absurd rfl hv
    rintro e ⟨a, b⟩
    exact Bool.or_eq_false_iff.2 ⟨hk _ a, hk _ b⟩
  -- the searches
  have hK : ∀ w : Fin 5, w ≠ 0 → SeenK (realG f p hp sx sy) σV σH 5 w := by
    obtain ⟨r, hr1, hr0⟩ := exists_rootInit_photon (Γ := realG f p hp sx sy) (σV := σV) (σH := σH) (u := (1 : Fin 5)) rfl
    have := reach_growSet (p := p) (E := E) (S := fun n w => SeenK (realG f p hp sx sy) σV σH n w)
      (fun n e he h => SeenK.step (Γ := realG f p hp sx sy) (n := n) e (hql e (hE e he).1) (hoff e (hE e he).2) h)
      (fun n w h => Canon.bfsFrom_succ h) (r := r) hr0 5
    exact fun w hw => this w (hr r (two (photon_real hr1)) w (four hw))
  have hS : ∀ w : Fin 5, w ≠ 0 → Seen (realG f p hp sx sy) σV σH 5 w := by
    obtain ⟨r, hr1, hr0⟩ := exists_seen_photon (Γ := realG f p hp sx sy) (σV := σV) (σH := σH) (u := (1 : Fin 5)) rfl
    have := reach_growSet (p := p) (E := E) (S := fun n w => Seen (realG f p hp sx sy) σV σH n w)
      (fun n e he h => Seen.step (Γ := realG f p hp sx sy) (n := n) e (hoff e (hE e he).2) h)
      (fun n w h => h.succ) (r := r) hr0 5
    exact fun w hw => this w (hr r (two (photon_real hr1)) w (four hw))
  have hQ : ∀ w : Fin (realG f p hp sx sy).g.nV, qSource (realG f p hp sx sy) w ≠ 0 →
      SeenQ (realG f p hp sx sy) σV σH (realG f p hp sx sy).g.nV w := by
    obtain ⟨r, hr1, hr0⟩ := exists_rootInit_photon (Γ := realG f p hp sx sy) (σV := σV) (σH := σH) (u := (1 : Fin 5)) rfl
    have := reach_growSet (p := p) (E := EQ) (S := fun n w => SeenQ (realG f p hp sx sy) σV σH n w)
      (fun n e he h => SeenQ.step (Γ := realG f p hp sx sy) (n := n) e (hEQ e he).1 (hEQ e he).2 h)
      (fun n w h => Canon.bfsFrom_succ h) (r := r) hr0 5
    intro w hw
    refine this w (hrQ r (two (photon_real hr1)) w (two ?_))
    change Fin 5 at w
    fin_cases w <;> first | exact .inl rfl | exact .inr rfl | exact absurd rfl hw
  obtain ⟨hcan, hqa⟩ := canonical_of_routing_relabel (σV := σV) (σH := σH) hD.wf (Nat.succ_pos 4) hsum hW hQ hR
  -- the coordinate lines
  obtain ⟨o, ho⟩ := exists_coord_at_target_unrelabel hD.wf hW hcan (a := (0 : Fin 12)) (b := (1 : Fin 12)) (by simp) rfl
    rfl (hS _ hp0) (hS _ hp1)
  have v11 : OrderTwo.repVtx (p 8) ≠ 0 := by rw [p8]; decide
  have q11 : Canon.isQuarkLine (realG f p hp sx sy) (p 8) = false := by rw [p8]; rfl
  obtain ⟨u, hu⟩ := exists_coord_unrelabel_of_seenK hD.wf hW hcan (h := (8 : Fin 12)) rfl q11 (hK 3 (by decide)) (hK _ v11)
  change R'.unrelabel.coord o = (0 : Fin 12) ∨ R'.unrelabel.coord o = p 0 ∨ R'.unrelabel.coord o = (1 : Fin 12) ∨
    R'.unrelabel.coord o = p 1 at ho
  change R'.unrelabel.coord u = (8 : Fin 12) ∨ R'.unrelabel.coord u = p 8 at hu
  rw [p8] at hu
  have hc : ∀ i i', R'.unrelabel.loopCoeff (R'.unrelabel.coord i) i' = Pi.single (M := fun _ => ℤ) i 1 i' := fun i i' =>
    congrFun (R'.unrelabel.coord_loop i) i'
  have c0 : ∀ i, R'.unrelabel.loopCoeff (0 : Fin 12) i = Pi.single (M := fun _ => ℤ) o 1 i ∨
      R'.unrelabel.loopCoeff (0 : Fin 12) i = -Pi.single (M := fun _ => ℤ) o 1 i := by
    intro i
    have F := flow_loop f R'.unrelabel i
    have a0 : R'.unrelabel.loopCoeff (p 0) i = -R'.unrelabel.loopCoeff (0 : Fin 12) i := F.pair 0
    have a1 : R'.unrelabel.loopCoeff (p 1) i = -R'.unrelabel.loopCoeff (1 : Fin 12) i := F.pair 1
    have a2 : R'.unrelabel.loopCoeff (0 : Fin 12) i + R'.unrelabel.loopCoeff (1 : Fin 12) i = 0 := F.v0
    have h1 := hc o i
    rcases ho with e | e | e | e <;> rw [e] at h1 <;> omega
  have c8 : ∀ i, R'.unrelabel.loopCoeff hg i = Pi.single (M := fun _ => ℤ) u 1 i ∨
      R'.unrelabel.loopCoeff hg i = -Pi.single (M := fun _ => ℤ) u 1 i := by
    intro i
    have a0 : R'.unrelabel.loopCoeff (p 8) i = -R'.unrelabel.loopCoeff (8 : Fin 12) i := (flow_loop f R'.unrelabel i).pair 8
    rw [p8] at a0
    have h1 := hc u i
    rcases hg8 with rfl | rfl <;> rcases hu with e | e <;> rw [e] at h1 <;> omega
  have hne : o ≠ u := by
    rintro rfl
    have hx : ∀ e : Fin 12, e = 0 ∨ e = p 0 ∨ e = 1 ∨ e = p 1 → e = 8 ∨ e = 11 → False := by
      rintro e h (rfl | rfl)
      · rcases h with h | h | h | h
        · exact absurd h (by decide)
        · have := hp 0; rw [← h, p8] at this; exact absurd this (by decide)
        · exact absurd h (by decide)
        · have := hp 1; rw [← h, p8] at this; exact absurd this (by decide)
      · rcases h with h | h | h | h
        · exact absurd h (by decide)
        · have := hp 0; rw [← h, p11] at this; exact absurd this (by decide)
        · exact absurd h (by decide)
        · have := hp 1; rw [← h, p11] at this; exact absurd this (by decide)
    exact hx _ ho hu
  have all : ∀ i, i = o ∨ i = u := by
    have : ∀ n : ℕ, n = 2 → ∀ o u : Fin n, o ≠ u → ∀ i, i = o ∨ i = u := by
      rintro n rfl; decide
    exact this _ (loops_real f) o u hne
  refine ⟨o, u, { ne := hne, all := all, pk := ?_, pj := ?_, gk := ?_, gj := ?_, q0 := hqa (0 : Fin 12) h0, cg := ?_, cq := ?_ }⟩
  · simpa using c0 o
  · simpa [hne.symm] using c0 u
  · simpa [hne] using c8 o
  · simpa using c8 u
  · rcases hg8 with rfl | rfl
    · rw [p8]; exact hu
    · rw [p11]; exact hu.symm
  · intro i
    rcases all i with rfl | rfl
    · refine hcq _ ?_
      rcases ho with e | e | e | e <;> rw [e] <;> simp
    · refine hcq _ ?_
      rcases hu with e | e <;> rw [e] <;> simp

/-- **[P4.h13.reg.c9.h5]** A vertex off the regions. -/
theorem not_mem_union {Γ : CutGraph nf} {b3 b4 : Prop} (h : UnionIn Γ b3 b4) (v : Fin Γ.g.nV)
    (h1 : v.1 ≠ 0) (h3 : v.1 = 3 → ¬ b3) (h4 : v.1 = 4 → ¬ b4) : v ∉ Γ.regionUnion := fun hv => by
  rcases h.2 v hv with e | ⟨e, b⟩ | ⟨e, b⟩
  exacts [h1 e, h3 e b, h4 e b]

/-- **[P4.h13.reg.c7.a] The rung.** -/
theorem exists_loopRoute_ladder (σV : Equiv.Perm (Fin (ladderG f).g.nV)) (σH : Equiv.Perm (Fin (ladderG f).g.nH))
    {R' : MomentumRouting ((ladderG f).relabel σV σH)} (hR : routing ((ladderG f).relabel σV σH) = some R') :
    ∃ k j, LoopRoute R'.unrelabel (2 : Fin 12) (8 : Fin 12) k j := by
  have hU := (unionIn_real f).1
  refine exists_loopRoute (E := [2, 5, 3, 6, 4, 10]) (EQ := [2, 5]) (isDIS_real f).1 (.inl rfl) rfl (by decide)
    (by decide) ?_ (by decide) (hU.1 (0 : Fin 5) rfl) (by decide) (by decide) (by decide) σV σH hR
  have hx : ∀ e ∈ [(2 : Fin 12), 5], ((OrderTwo.repVtx e).1 ≠ 0 ∧ (OrderTwo.repVtx e).1 ≠ 3 ∧ (OrderTwo.repVtx e).1 ≠ 4) ∧
    (OrderTwo.repVtx ((![7, 9, 5, 6, 10, 2, 3, 0, 11, 1, 4, 8] : Fin 12 → Fin 12) e)).1 ≠ 0 ∧
      (OrderTwo.repVtx ((![7, 9, 5, 6, 10, 2, 3, 0, 11, 1, 4, 8] : Fin 12 → Fin 12) e)).1 ≠ 3 ∧
        (OrderTwo.repVtx ((![7, 9, 5, 6, 10, 2, 3, 0, 11, 1, 4, 8] : Fin 12 → Fin 12) e)).1 ≠ 4 := by decide
  exact fun e he => ⟨not_mem_union hU _ (hx e he).1.1 (fun h => absurd h (hx e he).1.2.1) (fun h => absurd h (hx e he).1.2.2),
    not_mem_union hU _ (hx e he).2.1 (fun h => absurd h (hx e he).2.2.1) (fun h => absurd h (hx e he).2.2.2)⟩

/-- **[P4.h13.reg.c9.b] The struck line.** -/
theorem exists_loopRoute_struck (σV : Equiv.Perm (Fin (struckG f).g.nV)) (σH : Equiv.Perm (Fin (struckG f).g.nH))
    {R' : MomentumRouting ((struckG f).relabel σV σH)} (hR : routing ((struckG f).relabel σV σH) = some R') :
    ∃ k j, LoopRoute R'.unrelabel (6 : Fin 12) (8 : Fin 12) k j := by
  have hU := (unionIn_real f).2.2.2
  refine exists_loopRoute (E := [2, 7, 6, 10, 9, 5]) (EQ := [2, 7, 6, 10, 9, 5]) (isDIS_real f).2.2.2 (.inl rfl) rfl
    (by decide) (by decide) ?_ (by decide) (hU.1 (0 : Fin 5) rfl) (by decide) (by decide) (by decide) σV σH hR
  have hx : ∀ e ∈ [(2 : Fin 12), 7, 6, 10, 9, 5], (OrderTwo.repVtx e).1 ≠ 0 ∧
    (OrderTwo.repVtx ((![3, 4, 7, 0, 1, 9, 10, 2, 11, 5, 6, 8] : Fin 12 → Fin 12) e)).1 ≠ 0 := by decide
  exact fun e he => ⟨not_mem_union hU _ (hx e he).1 (fun _ => id) (fun _ => id),
    not_mem_union hU _ (hx e he).2 (fun _ => id) (fun _ => id)⟩

/-- **[P4.h13.reg.c9.c] The interference, gluon from the left target leg.** -/
theorem exists_loopRoute_outerLeft (σV : Equiv.Perm (Fin (outerLeftG f).g.nV))
    (σH : Equiv.Perm (Fin (outerLeftG f).g.nH)) {R' : MomentumRouting ((outerLeftG f).relabel σV σH)}
    (hR : routing ((outerLeftG f).relabel σV σH) = some R') :
    ∃ k j, LoopRoute R'.unrelabel (2 : Fin 12) (8 : Fin 12) k j := by
  have hU := (unionIn_real f).2.1
  refine exists_loopRoute (E := [2, 10, 3, 6, 9, 5]) (EQ := [2, 10, 9, 5]) (isDIS_real f).2.1 (.inl rfl) rfl
    (by decide) (by decide) ?_ (by decide) (hU.1 (0 : Fin 5) rfl) (by decide) (by decide) (by decide) σV σH hR
  have hx : ∀ e ∈ [(2 : Fin 12), 10, 9, 5], ((OrderTwo.repVtx e).1 ≠ 0 ∧ (OrderTwo.repVtx e).1 ≠ 3) ∧
    (OrderTwo.repVtx ((![7, 4, 10, 6, 1, 9, 3, 0, 11, 5, 2, 8] : Fin 12 → Fin 12) e)).1 ≠ 0 ∧
      (OrderTwo.repVtx ((![7, 4, 10, 6, 1, 9, 3, 0, 11, 5, 2, 8] : Fin 12 → Fin 12) e)).1 ≠ 3 := by decide
  exact fun e he => ⟨not_mem_union hU _ (hx e he).1.1 (fun h => absurd h (hx e he).1.2) (fun _ => id),
    not_mem_union hU _ (hx e he).2.1 (fun h => absurd h (hx e he).2.2) (fun _ => id)⟩

/-- **[P4.h13.reg.c9.d] The interference, gluon from the right target leg.** The gluon end left of the cut is `11`. -/
theorem exists_loopRoute_outerRight (σV : Equiv.Perm (Fin (outerRightG f).g.nV))
    (σH : Equiv.Perm (Fin (outerRightG f).g.nH)) {R' : MomentumRouting ((outerRightG f).relabel σV σH)}
    (hR : routing ((outerRightG f).relabel σV σH) = some R') :
    ∃ k j, LoopRoute R'.unrelabel (9 : Fin 12) (11 : Fin 12) k j := by
  have hU := (unionIn_real f).2.2.1
  refine exists_loopRoute (E := [2, 10, 4, 7, 9, 5]) (EQ := [2, 10, 9, 5]) (isDIS_real f).2.2.1 (.inr rfl) rfl
    (by decide) (by decide) ?_ (by decide) (hU.1 (0 : Fin 5) rfl) (by decide) (by decide) (by decide) σV σH hR
  have hx : ∀ e ∈ [(2 : Fin 12), 10, 9, 5], ((OrderTwo.repVtx e).1 ≠ 0 ∧ (OrderTwo.repVtx e).1 ≠ 3) ∧
    (OrderTwo.repVtx ((![3, 6, 10, 0, 7, 9, 1, 4, 11, 5, 2, 8] : Fin 12 → Fin 12) e)).1 ≠ 0 ∧
      (OrderTwo.repVtx ((![3, 6, 10, 0, 7, 9, 1, 4, 11, 5, 2, 8] : Fin 12 → Fin 12) e)).1 ≠ 3 := by decide
  exact fun e he => ⟨not_mem_union hU _ (hx e he).1.1 (fun h => absurd h (hx e he).1.2) (fun _ => id),
    not_mem_union hU _ (hx e he).2.1 (fun h => absurd h (hx e he).2.2) (fun _ => id)⟩

end DISFact.RegionReal
