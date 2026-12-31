import DISFact.Assembly.UVCancelVertexLeftRouting
import DISFact.Assembly.UVSkeletonQ

/-!
# [R.15a.3.p3] The routing of `vertexRightQ` is the canonical one (B62 Stretch 14, mirror of
`UVCancelVertexLeftRouting`)

Same argument as for `vertexLeftQ`: the canonical search reads only `vtx`, `pair` and flavour-free
kind tests, so the search on `vertexRightQ a f` is the one on `vertexRightQ a (0 : Fin 1)`.
-/

namespace DISFact

variable {nf : ℕ}

namespace GE

open CtGraphs

/-- **[R.15a.3.p3.h5zz35]** The search on `vertexRight f` agrees with the one on the `f`-free copy
`vertexRight (0 : Fin 1)` (it reads only `vtx` and `pair`). -/
theorem vertexRightQ_bfsFrom (a : Bool) (f : Fin nf) (al : Fin 12 → Bool)
    (i : Fin 5 → Option (Option (Fin 12))) (n : ℕ) :
    Canon.bfsFrom (vertexRightQ a f) al i n = Canon.bfsFrom (vertexRightQ a (0 : Fin 1)) al i n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [Canon.bfsFrom, ih]
    rw [Canon.bfsStep_eq_ite, Canon.bfsStep_eq_ite]

/-- **[R.15a.3.p3.h5zz35]** Tree paths [GE.7q.h23] read the graph only through its vertex type. -/
theorem vertexRightQ_treePath (a : Bool) (f : Fin nf) (par : Fin 5 → Option (Fin 5)) (n : ℕ) (u : Fin 5) :
    Canon.treePath (vertexRightQ a f) par n u = Canon.treePath (vertexRightQ a (0 : Fin 1)) par n u := by
  induction n generalizing u with
  | zero => rfl
  | succ n ih =>
    simp only [Canon.treePath]
    cases par u <;> simp [ih]

/-- **[R.15a.3.p3.h5zz35]** Tree-flow coefficients [GE.7q.h27] on `vertexRight f` are the `f`-free
ones. -/
theorem vertexRightQ_treeCoeff (a : Bool) (f : Fin nf) (up : Fin 5 → Option (Fin 12)) (w : Fin 5 → ℤ)
    (h : Fin 12) :
    Canon.treeCoeff (vertexRightQ a f) up w h = Canon.treeCoeff (vertexRightQ a (0 : Fin 1)) up w h := by
  simp only [Canon.treeCoeff, Canon.treeSub, vertexRightQ_treePath a f]
  rfl

/-- **[R.15a.3.p3.h5zz35]** The root test does not see the flavour. -/
theorem vertexRightQ_rootInit (a : Bool) (f : Fin nf) :
    Canon.rootInit (vertexRightQ a f) = Canon.rootInit (vertexRightQ a (0 : Fin 1)) := by
  funext v; fin_cases v <;> rfl

/-- **[R.15a.3.p3.h5zz35]** The target-line test does not see the flavour. -/
theorem vertexRightQ_atTarget (a : Bool) (f : Fin nf) :
    Canon.atTarget (vertexRightQ a f) = Canon.atTarget (vertexRightQ a (0 : Fin 1)) := by
  funext h; fin_cases h <;> rfl

/-- **[R.15a.3.p2.v90]** The quark-line test [GE.7a8] does not see the flavour. -/
theorem vertexRightQ_isQuarkLine (a : Bool) (f : Fin nf) :
    Canon.isQuarkLine (vertexRightQ a f) = Canon.isQuarkLine (vertexRightQ a (0 : Fin 1)) := by
  funext h; cases a <;> fin_cases h <;> rfl

/-- **[R.15a.3.p3.h5zz35]** `vertexRight` has no cut Wilson line. -/
theorem vertexRightQ_hasCutWilson (a : Bool) (f : Fin nf) : Canon.hasCutWilson (vertexRightQ a f) = false := by
  cases a <;>
  · simp [Canon.hasCutWilson, Canon.cutWilson, Canon.isCut, List.any_eq_false]
    intro h; fin_cases h <;> simp [FieldKind.dual]

/-- **[R.15a.3.p3.h5zz35]** The spanning tree [GE.7c] of `vertexRight f` is the `f`-free one. -/
theorem vertexRightQ_up (a : Bool) (f : Fin nf) : Canon.up (vertexRightQ a f) = Canon.up (vertexRightQ a (0 : Fin 1)) := by
  have h0 := vertexRightQ_hasCutWilson a (0 : Fin 1)
  unfold Canon.up Canon.bfs Canon.bfsSeed Canon.quarkSeed
  rw [vertexRightQ_hasCutWilson a f, h0]
  simp only [Bool.false_eq_true, ite_false]
  rw [vertexRightQ_atTarget a f, vertexRightQ_rootInit a f, vertexRightQ_isQuarkLine a f]
  have hph : (fun v : Fin 5 => ((vertexRightQ a f).g.kind v).photonFlavor.isSome) =
      (fun v : Fin 5 => ((vertexRightQ a (0 : Fin 1)).g.kind v).photonFlavor.isSome) := by
    funext v; cases a <;> fin_cases v <;> rfl
  simp only [vertexRightQ_bfsFrom a f, congrFun hph] <;> rfl

/-- **[R.15a.3.p3.h5zz35]** Chords of the `f`-free copy, by evaluation. -/
theorem vertexRightQ0_chords (a : Bool) : Canon.chords (vertexRightQ a (0 : Fin 1)) = [1, 4] := by
  cases a <;> decide +kernel

/-- **[R.15a.3.p3.h5zz35] (i) The chords of `vertexRight`** [GE.7e] are the half-edges `1` (line
`0`–`2`) and `4` (the gluon): loop `0` runs through the target and cut lines, loop `1` is the
gluon. -/
theorem vertexRightQ_chords (a : Bool) (f : Fin nf) : Canon.chords (vertexRightQ a f) = [1, 4] := by
  unfold Canon.chords Canon.isTree
  rw [vertexRightQ_up a f]
  exact vertexRightQ0_chords a

/-- **[R.15a.3.p3.h5zz35]** The `q` search tree [GE.7c'] of `vertexRight f` is the `f`-free one. -/
theorem vertexRightQ_qUp (a : Bool) (f : Fin nf) (S : Finset (Fin 5)) :
    Canon.qUp (vertexRightQ a f) S = Canon.qUp (vertexRightQ a (0 : Fin 1)) S := by
  unfold Canon.qUp
  rw [vertexRightQ_rootInit a f, vertexRightQ_bfsFrom]

/-- **[R.15a.3.p3.h5zz35]** The `q` sources [GE.5] of `vertexRight f` are the `f`-free ones. -/
theorem vertexRightQ_qSource (a : Bool) (f : Fin nf) :
    qSource (vertexRightQ a f) = qSource (vertexRightQ a (0 : Fin 1)) := by
  funext v; fin_cases v <;> rfl

/-- **[R.15a.3.p3.h5zz35]** The candidate `q` coefficients [GE.7m] of `vertexRight f` are the
`f`-free ones. -/
theorem vertexRightQ_qCoeff (a : Bool) (f : Fin nf) (S : Finset (Fin 5)) :
    Canon.qCoeff (Γ := vertexRightQ a f) S = Canon.qCoeff (Γ := vertexRightQ a (0 : Fin 1)) S := by
  funext h
  rw [Canon.qCoeff_eq, Canon.qCoeff_eq, vertexRightQ_qUp a f, vertexRightQ_qSource a f]
  exact vertexRightQ_treeCoeff a f _ _ h

/-- **[R.15a.3.p3.h5zz35]** Avoiding a nonempty part of `{0, 3}` gives `q`'s path `1`–`4`–`2`
(with nothing avoided, the `q` tree of `vertexRight` runs `1`–`0`–`3`–`2` through the target). -/
theorem vertexRightQ0_qCoeff_sub (a : Bool) (S : Finset (Fin 5)) (hS : S ⊆ {0, 3}) (hne : S ≠ ∅) :
    Canon.qCoeff (Γ := vertexRightQ a (0 : Fin 1)) S = Canon.qCoeff {0, 3} := by
  have hS' : S ∈ ({0, 3} : Finset (Fin 5)).powerset := Finset.mem_powerset.mpr hS
  have hp : ({0, 3} : Finset (Fin 5)).powerset = {∅, {0}, {3}, {0, 3}} := by decide
  rw [hp] at hS'
  simp only [Finset.mem_insert, Finset.mem_singleton] at hS'
  rcases hS' with rfl | rfl | rfl | rfl
  · exact absurd rfl hne
  · cases a <;> decide +kernel
  · cases a <;> decide +kernel
  · rfl

/-- **[R.15a.3.p3.h5zz36]** The `q` checks of [GE.7o] on `vertexRight` avoiding `{0, 3}`, on the
`f`-free copy (by evaluation). -/
theorem vertexRightQ0_qChecks (a : Bool) :
    (∀ h, Canon.qCoeff (Γ := vertexRightQ a (0 : Fin 1)) {0, 3} ((vertexRightQ a (0 : Fin 1)).g.pair h) =
        -Canon.qCoeff (Γ := vertexRightQ a (0 : Fin 1)) {0, 3} h) ∧
      (∀ v, ∑ h ∈ (vertexRightQ a (0 : Fin 1)).g.halfEdgesAt v,
        Canon.qCoeff (Γ := vertexRightQ a (0 : Fin 1)) {0, 3} h = qSource (vertexRightQ a (0 : Fin 1)) v) := by
  cases a <;> decide +kernel

/-- **[R.15a.3.p3.h5zz36]** `vertexRight` is a DIS cut graph with `gPower = 2`. -/
theorem vertexRightQ_isDIS (a : Bool) (f : Fin nf) : (vertexRightQ a f).IsDIS ∧ (vertexRightQ a f).g.gPower = 2 := by
  cases a
  · have h := vertexRight_mem_disGraphs f
    simp only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at h
    exact h
  · have h := antiVertexRight_mem_disGraphs f
    simp only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at h
    exact h

/-- **[R.15a.3.p3.h5zz36] The collinear vertices of `vertexRight` lie in `{0, 3}`** ([RG.D8]): the
photon–photon path [RG.D14] avoids `⋃_R A(R)`, so the photon vertices `1`, `2` are outside; it
leaves `1` towards `0` or `4`, and a region containing `4` contains the target `0`. -/
theorem vertexRightQ_regionUnion_subset (a : Bool) (f : Fin nf) : (vertexRightQ a f).regionUnion ⊆ {0, 3} := by
  obtain ⟨hD, hk⟩ := vertexRightQ_isDIS a f
  have hp := hD.photon_path_avoids (le_of_eq hk) (v := 1) (w := 2) (f := f) (f' := f) rfl rfl
  obtain ⟨c, hc1⟩ : ∃ c, (vertexRightQ a f).relIn
      (fun x => decide (x ∉ (vertexRightQ a f).regionUnion)) 1 c := by
    rcases Relation.ReflTransGen.cases_head hp with h | ⟨c, hc, -⟩
    · exact absurd (congrArg Fin.val h) (by norm_num)
    · exact ⟨c, hc⟩
  obtain ⟨h1, hb, e, he1, he2⟩ := hc1
  simp only [decide_eq_true_eq] at h1 hb
  have hb' : c = 0 ∨ c = 4 := by
    subst he2
    revert he1
    fin_cases e <;> simp (config := {decide := true})
  obtain ⟨b', hb2⟩ : ∃ b, (vertexRightQ a f).relIn
      (fun x => decide (x ∉ (vertexRightQ a f).regionUnion)) b 2 := by
    rcases Relation.ReflTransGen.cases_tail hp with h | ⟨c, -, hc⟩
    · exact absurd (congrArg Fin.val h) (by norm_num)
    · exact ⟨c, hc⟩
  have h2 : (2 : Fin 5) ∉ (vertexRightQ a f).regionUnion := by
    have := hb2.2.1
    simpa using this
  have h4 : (4 : Fin 5) ∉ (vertexRightQ a f).regionUnion := by
    intro h4
    obtain ⟨R, hR⟩ := (CutGraph.mem_regionUnion 4).1 h4
    have h0 : (0 : Fin 5) ∈ (vertexRightQ a f).regionUnion :=
      (CutGraph.mem_regionUnion 0).2 ⟨R, R.2.target_mem 0 rfl⟩
    rcases hb' with rfl | rfl
    · exact hb h0
    · exact hb h4
  intro v hv
  fin_cases v
  · simp
  · exact absurd hv h1
  · exact absurd hv h2
  · simp
  · exact absurd hv h4

/-- **[R.15a.3.p3.h5zz36]** `vertexRight` has two loops. -/
theorem vertexRightQ_loops (a : Bool) (f : Fin nf) : (vertexRightQ a f).g.loops = 2 := by
  simp [FGraph.loops]

/-- **[R.15a.3.p3.h5zz36]** The chord count of `vertexRight` is its loop number. -/
theorem vertexRightQ_hlen (a : Bool) (f : Fin nf) :
    (Canon.chords (vertexRightQ a f)).length = (vertexRightQ a f).g.loops := by
  rw [vertexRightQ_chords, vertexRightQ_loops]; rfl

/-- **[R.15a.3.p3.h5zz36] (ii) The routing checks [GE.7o] pass on `vertexRight`** for every avoided
set `S ⊆ {0, 3}`: the loop parts are [GE.7q], and avoiding `S` leaves `q` on `1`–`4`–`2`. -/
theorem vertexRightQ_checks (a : Bool) (f : Fin nf) (S : Finset (Fin 5)) (hS : S ⊆ {0, 3}) :
    Canon.Checks (Γ := vertexRightQ a f) S (vertexRightQ_hlen a f) := by
  have hq : ∑ v, qSource (vertexRightQ a f) v = 0 := by
    simp [qSource, Fin.sum_univ_five, VertexKind.photonFlavor]
  have h0 := Canon.checks_empty (vertexRightQ_isDIS a f).1.wf (by norm_num) hq (vertexRightQ_hlen a f)
  by_cases hne : S = ∅
  · subst hne; exact h0
  have e : Canon.qCoeff (Γ := vertexRightQ a f) S = Canon.qCoeff (Γ := vertexRightQ a (0 : Fin 1)) {0, 3} :=
    (vertexRightQ_qCoeff a f S).trans (vertexRightQ0_qCoeff_sub a S hS hne)
  obtain ⟨q1, q2⟩ := vertexRightQ0_qChecks a
  unfold Canon.Checks at h0 ⊢
  rw [e]
  refine ⟨h0.1, fun h => q1 h, h0.2.2.1, fun v => ?_, h0.2.2.2.2⟩
  rw [vertexRightQ_qSource a f]
  exact q2 v

/-- **[R.15a.3.p3.h5zz36]** The canonical coordinates [GE.7n] of `vertexRight` are the chords. -/
theorem vertexRightQ_coord (a : Bool) (f : Fin nf) :
    Canon.coord (vertexRightQ_hlen a f) ⟨0, by simp [FGraph.loops]⟩ = 1 ∧
      Canon.coord (vertexRightQ_hlen a f) ⟨1, by simp [FGraph.loops]⟩ = 4 := by
  have key : ∀ (l : List (Fin 12)) (_ : l = [1, 4]) (h0 : 0 < l.length) (h1 : 1 < l.length),
      l.get ⟨0, h0⟩ = 1 ∧ l.get ⟨1, h1⟩ = 4 := by
    rintro _ rfl h0 h1; exact ⟨rfl, rfl⟩
  exact key (Canon.chords (vertexRightQ a f)) (vertexRightQ_chords a f) _ _

/-- **[R.15a.3.p3.h5zz36] The routing [GE.7] of `vertexRight` is the canonical one:** its loop
coefficients are [GE.7l] and its coordinates are the chords `1` (loop `0`, line `0`–`2`) and `4`
(loop `1`, the gluon). -/
theorem vertexRightQ_routing (a : Bool) (f : Fin nf) : ∃ R, routing (vertexRightQ a f) = some R ∧
    R.loopCoeff = Canon.loopCoeff (vertexRightQ_hlen a f) ∧
    R.coord ⟨0, by simp [FGraph.loops]⟩ = 1 ∧ R.coord ⟨1, by simp [FGraph.loops]⟩ = 4 := by
  have hc := vertexRightQ_checks a f _ (vertexRightQ_regionUnion_subset a f)
  refine ⟨⟨Canon.loopCoeff (vertexRightQ_hlen a f), Canon.qCoeff (vertexRightQ a f).regionUnion, hc.1,
    hc.2.1, hc.2.2.1, hc.2.2.2.1, Canon.coord (vertexRightQ_hlen a f), hc.2.2.2.2⟩,
    routing_eq_of_canonical (vertexRightQ_hasCutWilson a f) ?_, ?_, ?_, ?_⟩
  · unfold canonicalRoutingAvoiding
    rw [dite_eq_left (vertexRightQ_hlen a f), dite_eq_left hc]
  · dsimp only
  · dsimp only
    exact (vertexRightQ_coord a f).1
  · dsimp only
    exact (vertexRightQ_coord a f).2

/-- **[R.15a.3.p3.h5zz37]** The only cut line of `vertexRight` is `1`–`4` (representative `5`). -/
theorem vertexRightQ_cutReps (a : Bool) (f : Fin nf) : cutReps (Γ := vertexRightQ a f) = [5] := by
  cases a <;>
    simp (config := {decide := true}) [cutReps, Canon.isCut, List.finRange_succ, FieldKind.dual]

/-- **[R.15a.3.p3.h5zz37]** In a routing with loop `0`'s coordinate on the target line `0`–`2`, the
cut line `1`–`4` carries `−ℓ₀` at half-edge `5` (the target lines `0`–`3`, `0`–`1` and the cut line are
in series at `0` and `1`). -/
theorem vertexRightQ_loopCoeff_five (a : Bool) (f : Fin nf) (R : MomentumRouting (vertexRightQ a f))
    (hc0 : R.coord ⟨0, by simp [FGraph.loops]⟩ = 1) :
    R.loopCoeff 5 ⟨0, by simp [FGraph.loops]⟩ = -1 := by
  have p1 := congrFun (R.pair_loop 0) ⟨0, by simp [FGraph.loops]⟩
  have p7 := congrFun (R.pair_loop 5) ⟨0, by simp [FGraph.loops]⟩
  have e0 := congrFun (R.cons_loop 0) ⟨0, by simp [FGraph.loops]⟩
  have e2 := congrFun (R.cons_loop 1) ⟨0, by simp [FGraph.loops]⟩
  have c := congrFun (R.coord_loop ⟨0, by simp [FGraph.loops]⟩) ⟨0, by simp [FGraph.loops]⟩
  rw [hc0] at c
  simp (config := {decide := true}) [FGraph.halfEdgesAt, Finset.sum_filter, Fin.sum_univ_succ]
    at e0 e2
  simp at p1 p7 c
  omega

/-- **[R.15a.3.p3.h5zz37] (iii) The cut solve on `vertexRight`** [GE.E14g]: with the canonical
coordinates (`1` for loop `0`, `4` for loop `1`), the cut line `4`–`2` is no coordinate line and
fixes loop `0`; loop `1` (the gluon) is the only free loop. -/
theorem vertexRightQ_solveLoops (a : Bool) (f : Fin nf) (t : Term (vertexRightQ a f))
    (hc0 : t.route.coord ⟨0, by simp [FGraph.loops]⟩ = 1)
    (hc1 : t.route.coord ⟨1, by simp [FGraph.loops]⟩ = 4) :
    solveLoops t = [⟨0, by simp [FGraph.loops]⟩] := by
  have h7 := vertexRightQ_loopCoeff_five a f t.route hc0
  have hfin : List.finRange (vertexRightQ a f).g.loops =
      [⟨0, by simp [FGraph.loops]⟩, ⟨1, by simp [FGraph.loops]⟩] := by
    apply List.ext_get
    · simp [FGraph.loops]
    · intro n h1 h2
      simp only [List.length_finRange, FGraph.loops] at h1
      have : n = 0 ∨ n = 1 := by omega
      rcases this with rfl | rfl <;> exact Fin.ext (by simp)
  have hco : coordLoop t 5 = none := by
    simp only [coordLoop, hfin, List.find?_cons, hc0, hc1]
    simp (config := {decide := true})
  have hcut1 : Canon.isCut (vertexRightQ a f) 1 = false := by simp [Canon.isCut]
  rw [solveLoops_of_oneCut t (vertexRightQ_cutReps a f)]
  simp only [List.foldl_cons, List.foldl_nil, solveStep, hco, List.filterMap_cons,
    List.filterMap_nil, hfin, List.find?_cons, h7, eikCoord, hc0, hcut1]
  simp

end GE

namespace CtGraphs

/-- **[R.15a.3.p3.h4z10] Inflow loops of target plus vertex on `vertexRightQ a f`** (mirror of
`inflowLoops_vertexLeftQ_targetVertex`): for any routing, the inflow loops [RG.11.d3] of `A₁ = {0, 3}`
are all loops: a loop absent from the `A₁`–`H` lines `0`–`1`, `3`–`4` (gluon), `3`–`2` would be absent
from every line, contradicting its coordinate half-edge. -/
theorem inflowLoops_vertexRightQ_targetVertex (a : Bool) (f : Fin nf)
    (R : GE.MomentumRouting (vertexRightQ a f)) :
    inflowLoops R {0, 3} = Finset.univ := by
  have hA : hardAttach (vertexRightQ a f) {0, 3} = {6, 9, 10} := by
    ext h; fin_cases h <;> simp [hardAttach]
  ext j
  simp only [inflowLoops, hA, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton, exists_eq_or_imp, exists_eq_left, iff_true]
  by_contra hj
  simp only [not_or, not_not] at hj
  obtain ⟨h6, h9, h10⟩ := hj
  have cv : ∀ v : Fin 5, ∑ h ∈ (vertexRightQ a f).g.halfEdgesAt v, R.loopCoeff h j = 0 := fun v => by
    rw [← Finset.sum_apply]; exact congrFun (R.cons_loop v) j
  have c0 := cv 0
  have c1 := cv 1
  have c2 := cv 2
  have c3 := cv 3
  have c4 := cv 4
  simp only [FGraph.halfEdgesAt, Finset.sum_filter, Fin.sum_univ_succ, Fin.sum_univ_zero]
    at c0 c1 c2 c3 c4
  simp at c0 c1 c2 c3 c4
  have p0 : R.loopCoeff 6 j = -R.loopCoeff 0 j := congrFun (R.pair_loop 0) j
  have p1 : R.loopCoeff 2 j = -R.loopCoeff 1 j := congrFun (R.pair_loop 1) j
  have p3 : R.loopCoeff 10 j = -R.loopCoeff 3 j := congrFun (R.pair_loop 3) j
  have p4 : R.loopCoeff 9 j = -R.loopCoeff 4 j := congrFun (R.pair_loop 4) j
  have p5 : R.loopCoeff 8 j = -R.loopCoeff 5 j := congrFun (R.pair_loop 5) j
  have p7 : R.loopCoeff 11 j = -R.loopCoeff 7 j := congrFun (R.pair_loop 7) j
  have hz : ∀ h, R.loopCoeff h j = 0 := by
    intro h; fin_cases h <;> simp <;> omega
  have hc := congrFun (R.coord_loop j) j
  rw [hz, Pi.single_eq_same] at hc
  exact zero_ne_one hc

end CtGraphs

end DISFact
