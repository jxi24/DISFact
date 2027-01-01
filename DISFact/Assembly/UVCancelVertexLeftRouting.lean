import DISFact.Assembly.UVCancelVertexLeftLF

/-!
# [R.15a.3.p3] The routing of `vertexLeft` is the canonical one (B62, step A5, routing facts)

The canonical search [GE.7a]–[GE.7n] reads the graph only through `vtx`, `pair` and a few `Bool`
tests on the vertex kinds; on `vertexLeft f` those tests do not depend on the flavour `f`. So the
search on `vertexLeft f` equals the search on `vertexLeft (0 : Fin 1)`, which `decide` evaluates.
With `⋃_R A(R) ⊆ {0, 3}` (the photon–photon path [RG.D14] ends at `2`, whose neighbours are `0`
and `4`), the routing [GE.7] is the canonical one, with chords `[1, 4]`.
-/

namespace DISFact

variable {nf : ℕ}

namespace GE

open CtGraphs

/-- **[R.15a.3.p3.h5zz35]** One search sweep [GE.7a] without the `match`: a half-edge is recorded
when it is allowed, its vertex is unvisited and its pair's vertex is visited. -/
theorem Canon.bfsStep_eq_ite (Γ : CutGraph nf) (a : Fin Γ.g.nH → Bool)
    (vis : Fin Γ.g.nV → Option (Option (Fin Γ.g.nH))) :
    Canon.bfsStep Γ a vis = (List.finRange Γ.g.nH).foldl (fun vis h =>
      if a h = true ∧ vis (Γ.g.vtx h) = none ∧ vis (Γ.g.vtx (Γ.g.pair h)) ≠ none then
        Function.update vis (Γ.g.vtx h) (some (some h))
      else vis) vis := by
  unfold Canon.bfsStep
  congr 1
  funext vis h
  by_cases ha : a h = true
  · simp only [ha, ite_true, true_and]
    cases hx : vis (Γ.g.vtx h) <;> cases hy : vis (Γ.g.vtx (Γ.g.pair h)) <;> simp
  · simp [ha]

/-- **[R.15a.3.p3.h5zz35]** The search on `vertexLeft f` agrees with the one on the `f`-free copy
`vertexLeft (0 : Fin 1)` (it reads only `vtx` and `pair`). -/
theorem vertexLeftQ_bfsFrom (a : Bool) (f : Fin nf) (al : Fin 12 → Bool)
    (i : Fin 5 → Option (Option (Fin 12))) (n : ℕ) :
    Canon.bfsFrom (vertexLeftQ a f) al i n = Canon.bfsFrom (vertexLeftQ a (0 : Fin 1)) al i n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [Canon.bfsFrom, ih]
    rw [Canon.bfsStep_eq_ite, Canon.bfsStep_eq_ite]

/-- **[R.15a.3.p3.h5zz35]** Wrapper (until the consumers use
`vertexLeftQ`): `vertexLeftQ_bfsFrom` at `a = false`. -/
theorem vertexLeft_bfsFrom (f : Fin nf) (a : Fin 12 → Bool) (i : Fin 5 → Option (Option (Fin 12)))
    (n : ℕ) : Canon.bfsFrom (vertexLeft f) a i n = Canon.bfsFrom (vertexLeft (0 : Fin 1)) a i n :=
  vertexLeftQ_bfsFrom false f a i n

/-- **[R.15a.3.p3.h5zz35]** Tree paths [GE.7q.h23] read the graph only through its vertex type. -/
theorem vertexLeftQ_treePath (a : Bool) (f : Fin nf) (par : Fin 5 → Option (Fin 5)) (n : ℕ) (u : Fin 5) :
    Canon.treePath (vertexLeftQ a f) par n u = Canon.treePath (vertexLeftQ a (0 : Fin 1)) par n u := by
  induction n generalizing u with
  | zero => rfl
  | succ n ih =>
    simp only [Canon.treePath]
    cases par u <;> simp [ih]

/-- **[R.15a.3.p3.h5zz35]** Wrapper (until the consumers use
`vertexLeftQ`): `vertexLeftQ_treePath` at `a = false`. -/
theorem vertexLeft_treePath (f : Fin nf) (par : Fin 5 → Option (Fin 5)) (n : ℕ) (u : Fin 5) :
    Canon.treePath (vertexLeft f) par n u = Canon.treePath (vertexLeft (0 : Fin 1)) par n u :=
  vertexLeftQ_treePath false f par n u

/-- **[R.15a.3.p3.h5zz35]** Tree-flow coefficients [GE.7q.h27] on `vertexLeft f` are the `f`-free
ones. -/
theorem vertexLeftQ_treeCoeff (a : Bool) (f : Fin nf) (up : Fin 5 → Option (Fin 12)) (w : Fin 5 → ℤ)
    (h : Fin 12) :
    Canon.treeCoeff (vertexLeftQ a f) up w h = Canon.treeCoeff (vertexLeftQ a (0 : Fin 1)) up w h := by
  simp only [Canon.treeCoeff, Canon.treeSub, vertexLeftQ_treePath a f]
  rfl

/-- **[R.15a.3.p3.h5zz35]** Wrapper (until the consumers use
`vertexLeftQ`): `vertexLeftQ_treeCoeff` at `a = false`. -/
theorem vertexLeft_treeCoeff (f : Fin nf) (up : Fin 5 → Option (Fin 12)) (w : Fin 5 → ℤ)
    (h : Fin 12) :
    Canon.treeCoeff (vertexLeft f) up w h = Canon.treeCoeff (vertexLeft (0 : Fin 1)) up w h :=
  vertexLeftQ_treeCoeff false f up w h

/-- **[R.15a.3.p3.h5zz35]** The root test does not see the flavour. -/
theorem vertexLeftQ_rootInit (a : Bool) (f : Fin nf) :
    Canon.rootInit (vertexLeftQ a f) = Canon.rootInit (vertexLeftQ a (0 : Fin 1)) := by
  funext v; fin_cases v <;> rfl

/-- **[R.15a.3.p3.h5zz35]** Wrapper (until the consumers use
`vertexLeftQ`): `vertexLeftQ_rootInit` at `a = false`. -/
theorem vertexLeft_rootInit (f : Fin nf) :
    Canon.rootInit (vertexLeft f) = Canon.rootInit (vertexLeft (0 : Fin 1)) :=
  vertexLeftQ_rootInit false f

/-- **[R.15a.3.p3.h5zz35]** The target-line test does not see the flavour. -/
theorem vertexLeftQ_atTarget (a : Bool) (f : Fin nf) :
    Canon.atTarget (vertexLeftQ a f) = Canon.atTarget (vertexLeftQ a (0 : Fin 1)) := by
  funext h; fin_cases h <;> rfl

/-- **[R.15a.3.p3.h5zz35]** Wrapper (until the consumers use
`vertexLeftQ`): `vertexLeftQ_atTarget` at `a = false`. -/
theorem vertexLeft_atTarget (f : Fin nf) :
    Canon.atTarget (vertexLeft f) = Canon.atTarget (vertexLeft (0 : Fin 1)) :=
  vertexLeftQ_atTarget false f

/-- **[R.15a.3.p2.v90]** The quark-line test [GE.7a8] does not see the flavour. -/
theorem vertexLeftQ_isQuarkLine (a : Bool) (f : Fin nf) :
    Canon.isQuarkLine (vertexLeftQ a f) = Canon.isQuarkLine (vertexLeftQ a (0 : Fin 1)) := by
  funext h; cases a <;> fin_cases h <;> rfl

/-- **[R.15a.3.p3.h5zz35]** `vertexLeft` has no cut Wilson line. -/
theorem vertexLeftQ_hasCutWilson (a : Bool) (f : Fin nf) : Canon.hasCutWilson (vertexLeftQ a f) = false := by
  cases a <;>
  · simp [Canon.hasCutWilson, Canon.cutWilson, Canon.isCut, List.any_eq_false]
    intro h; fin_cases h <;> simp [FieldKind.dual]

/-- **[R.15a.3.p3.h5zz35]** Wrapper (until the consumers use
`vertexLeftQ`): `vertexLeftQ_hasCutWilson` at `a = false`. -/
theorem vertexLeft_hasCutWilson (f : Fin nf) : Canon.hasCutWilson (vertexLeft f) = false :=
  vertexLeftQ_hasCutWilson false f

/-- **[R.15a.3.p3.h5zz35]** The spanning tree [GE.7c] of `vertexLeft f` is the `f`-free one. -/
theorem vertexLeftQ_up (a : Bool) (f : Fin nf) : Canon.up (vertexLeftQ a f) = Canon.up (vertexLeftQ a (0 : Fin 1)) := by
  have h0 := vertexLeftQ_hasCutWilson a (0 : Fin 1)
  unfold Canon.up Canon.bfs Canon.bfsSeed Canon.quarkSeed
  rw [vertexLeftQ_hasCutWilson a f, h0]
  simp only [Bool.false_eq_true, ite_false]
  rw [vertexLeftQ_atTarget a f, vertexLeftQ_rootInit a f, vertexLeftQ_isQuarkLine a f]
  have hph : (fun v : Fin 5 => ((vertexLeftQ a f).g.kind v).photonFlavor.isSome) =
      (fun v : Fin 5 => ((vertexLeftQ a (0 : Fin 1)).g.kind v).photonFlavor.isSome) := by
    funext v; cases a <;> fin_cases v <;> rfl
  simp only [vertexLeftQ_bfsFrom a f, congrFun hph] <;> rfl

/-- **[R.15a.3.p3.h5zz35]** Wrapper (until the consumers use
`vertexLeftQ`): `vertexLeftQ_up` at `a = false`. -/
theorem vertexLeft_up (f : Fin nf) : Canon.up (vertexLeft f) = Canon.up (vertexLeft (0 : Fin 1)) :=
  vertexLeftQ_up false f

set_option maxRecDepth 100000 in
/-- **[R.15a.3.p3.h5zz35]** Chords of the `f`-free copy, by evaluation. -/
theorem vertexLeftQ0_chords (a : Bool) : Canon.chords (vertexLeftQ a (0 : Fin 1)) = [1, 4] := by
  cases a <;> decide

/-- **[R.15a.3.p3.h5zz35]** Wrapper (until the consumers use
`vertexLeftQ`): `vertexLeftQ0_chords` at `a = false`. -/
theorem vertexLeft0_chords : Canon.chords (vertexLeft (0 : Fin 1)) = [1, 4] :=
  vertexLeftQ0_chords false

/-- **[R.15a.3.p3.h5zz35] (i) The chords of `vertexLeft`** [GE.7e] are the half-edges `1` (line
`0`–`2`) and `4` (the gluon): loop `0` runs through the target and cut lines, loop `1` is the
gluon. -/
theorem vertexLeftQ_chords (a : Bool) (f : Fin nf) : Canon.chords (vertexLeftQ a f) = [1, 4] := by
  unfold Canon.chords Canon.isTree
  rw [vertexLeftQ_up a f]
  exact vertexLeftQ0_chords a

/-- **[R.15a.3.p3.h5zz35]** Wrapper (until the consumers use
`vertexLeftQ`): `vertexLeftQ_chords` at `a = false`. -/
theorem vertexLeft_chords (f : Fin nf) : Canon.chords (vertexLeft f) = [1, 4] :=
  vertexLeftQ_chords false f

/-- **[R.15a.3.p3.h5zz35]** The `q` search tree [GE.7c'] of `vertexLeft f` is the `f`-free one. -/
theorem vertexLeftQ_qUp (a : Bool) (f : Fin nf) (S : Finset (Fin 5)) :
    Canon.qUp (vertexLeftQ a f) S = Canon.qUp (vertexLeftQ a (0 : Fin 1)) S := by
  unfold Canon.qUp
  rw [vertexLeftQ_rootInit a f, vertexLeftQ_bfsFrom]

/-- **[R.15a.3.p3.h5zz35]** Wrapper (until the consumers use
`vertexLeftQ`): `vertexLeftQ_qUp` at `a = false`. -/
theorem vertexLeft_qUp (f : Fin nf) (S : Finset (Fin 5)) :
    Canon.qUp (vertexLeft f) S = Canon.qUp (vertexLeft (0 : Fin 1)) S :=
  vertexLeftQ_qUp false f S

/-- **[R.15a.3.p3.h5zz35]** The `q` sources [GE.5] of `vertexLeft f` are the `f`-free ones. -/
theorem vertexLeftQ_qSource (a : Bool) (f : Fin nf) :
    qSource (vertexLeftQ a f) = qSource (vertexLeftQ a (0 : Fin 1)) := by
  funext v; fin_cases v <;> rfl

/-- **[R.15a.3.p3.h5zz35]** Wrapper (until the consumers use
`vertexLeftQ`): `vertexLeftQ_qSource` at `a = false`. -/
theorem vertexLeft_qSource (f : Fin nf) :
    qSource (vertexLeft f) = qSource (vertexLeft (0 : Fin 1)) :=
  vertexLeftQ_qSource false f

/-- **[R.15a.3.p3.h5zz35]** The candidate `q` coefficients [GE.7m] of `vertexLeft f` are the
`f`-free ones. -/
theorem vertexLeftQ_qCoeff (a : Bool) (f : Fin nf) (S : Finset (Fin 5)) :
    Canon.qCoeff (Γ := vertexLeftQ a f) S = Canon.qCoeff (Γ := vertexLeftQ a (0 : Fin 1)) S := by
  funext h
  rw [Canon.qCoeff_eq, Canon.qCoeff_eq, vertexLeftQ_qUp a f, vertexLeftQ_qSource a f]
  exact vertexLeftQ_treeCoeff a f _ _ h

/-- **[R.15a.3.p3.h5zz35]** Wrapper (until the consumers use
`vertexLeftQ`): `vertexLeftQ_qCoeff` at `a = false`. -/
theorem vertexLeft_qCoeff (f : Fin nf) (S : Finset (Fin 5)) :
    Canon.qCoeff (Γ := vertexLeft f) S = Canon.qCoeff (Γ := vertexLeft (0 : Fin 1)) S :=
  vertexLeftQ_qCoeff false f S

/-- **[R.15a.3.p3.h5zz35]** Avoiding any part of `{0, 3}` does not change `q`'s path `1`–`4`–`2`. -/
theorem vertexLeftQ0_qCoeff_sub (a : Bool) (S : Finset (Fin 5)) (hS : S ⊆ {0, 3}) :
    Canon.qCoeff (Γ := vertexLeftQ a (0 : Fin 1)) S = Canon.qCoeff ∅ := by
  have hS' : S ∈ ({0, 3} : Finset (Fin 5)).powerset := Finset.mem_powerset.mpr hS
  have hp : ({0, 3} : Finset (Fin 5)).powerset = {∅, {0}, {3}, {0, 3}} := by decide
  rw [hp] at hS'
  simp only [Finset.mem_insert, Finset.mem_singleton] at hS'
  rcases hS' with rfl | rfl | rfl | rfl
  · rfl
  · cases a <;> decide +kernel
  · cases a <;> decide +kernel
  · cases a <;> decide +kernel

/-- **[R.15a.3.p3.h5zz35]** Wrapper (until the consumers use
`vertexLeftQ`): `vertexLeftQ0_qCoeff_sub` at `a = false`. -/
theorem vertexLeft0_qCoeff_sub (S : Finset (Fin 5)) (hS : S ⊆ {0, 3}) :
    Canon.qCoeff (Γ := vertexLeft (0 : Fin 1)) S = Canon.qCoeff ∅ :=
  vertexLeftQ0_qCoeff_sub false S hS

/-- **[R.15a.3.p3.h5zz36]** `vertexLeft` is a DIS cut graph with `gPower = 2`. -/
theorem vertexLeftQ_isDIS (a : Bool) (f : Fin nf) : (vertexLeftQ a f).IsDIS ∧ (vertexLeftQ a f).g.gPower = 2 := by
  cases a
  · have h := vertexLeft_mem_disGraphs f
    simp only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at h
    exact h
  · have h := antiVertexLeft_mem_disGraphs f
    simp only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at h
    exact h

/-- **[R.15a.3.p3.h5zz36]** Wrapper (until the consumers use
`vertexLeftQ`): `vertexLeftQ_isDIS` at `a = false`. -/
theorem vertexLeft_isDIS (f : Fin nf) : (vertexLeft f).IsDIS ∧ (vertexLeft f).g.gPower = 2 :=
  vertexLeftQ_isDIS false f

/-- **[R.15a.3.p3.h5zz36] The collinear vertices of `vertexLeft` lie in `{0, 3}`** ([RG.D8]): the
photon–photon path [RG.D14] avoids `⋃_R A(R)`, so the photon vertices `1`, `2` are outside; it
enters `2` from `0` or `4`, and a region containing `4` contains the target `0`. -/
theorem vertexLeftQ_regionUnion_subset (a : Bool) (f : Fin nf) : (vertexLeftQ a f).regionUnion ⊆ {0, 3} := by
  obtain ⟨hD, hk⟩ := vertexLeftQ_isDIS a f
  have hp := hD.photon_path_avoids (le_of_eq hk) (v := 1) (w := 2) (f := f) (f' := f) rfl rfl
  have h1 : (1 : Fin 5) ∉ (vertexLeftQ a f).regionUnion := by
    rcases Relation.ReflTransGen.cases_head hp with h | ⟨c, hc, -⟩
    · exact absurd (congrArg Fin.val h) (by norm_num)
    · simpa using hc.1
  obtain ⟨b, hb2⟩ : ∃ b, (vertexLeftQ a f).relIn
      (fun x => decide (x ∉ (vertexLeftQ a f).regionUnion)) b 2 := by
    rcases Relation.ReflTransGen.cases_tail hp with h | ⟨c, -, hc⟩
    · exact absurd (congrArg Fin.val h) (by norm_num)
    · exact ⟨c, hc⟩
  obtain ⟨hb, h2, e, he1, he2⟩ := hb2
  simp only [decide_eq_true_eq] at hb h2
  have hb' : b = 0 ∨ b = 4 := by
    subst he1
    revert he2
    fin_cases e <;> simp (config := {decide := true})
  have h4 : (4 : Fin 5) ∉ (vertexLeftQ a f).regionUnion := by
    intro h4
    obtain ⟨R, hR⟩ := (CutGraph.mem_regionUnion 4).1 h4
    have h0 : (0 : Fin 5) ∈ (vertexLeftQ a f).regionUnion :=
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

/-- **[R.15a.3.p3.h5zz36]** Wrapper (until the consumers use
`vertexLeftQ`): `vertexLeftQ_regionUnion_subset` at `a = false`. -/
theorem vertexLeft_regionUnion_subset (f : Fin nf) : (vertexLeft f).regionUnion ⊆ {0, 3} :=
  vertexLeftQ_regionUnion_subset false f

/-- **[R.15a.3.p3.h5zz36]** `vertexLeft` has two loops. -/
theorem vertexLeftQ_loops (a : Bool) (f : Fin nf) : (vertexLeftQ a f).g.loops = 2 := by
  simp [FGraph.loops]

/-- **[R.15a.3.p3.h5zz36]** Wrapper (until the consumers use
`vertexLeftQ`): `vertexLeftQ_loops` at `a = false`. -/
theorem vertexLeft_loops (f : Fin nf) : (vertexLeft f).g.loops = 2 :=
  vertexLeftQ_loops false f

/-- **[R.15a.3.p3.h5zz36]** The chord count of `vertexLeft` is its loop number. -/
theorem vertexLeftQ_hlen (a : Bool) (f : Fin nf) :
    (Canon.chords (vertexLeftQ a f)).length = (vertexLeftQ a f).g.loops := by
  rw [vertexLeftQ_chords, vertexLeftQ_loops]; rfl

/-- **[R.15a.3.p3.h5zz36]** Wrapper (until the consumers use
`vertexLeftQ`): `vertexLeftQ_hlen` at `a = false`. -/
theorem vertexLeft_hlen (f : Fin nf) :
    (Canon.chords (vertexLeft f)).length = (vertexLeft f).g.loops :=
  vertexLeftQ_hlen false f

/-- **[R.15a.3.p3.h5zz36] (ii) The routing checks [GE.7o] pass on `vertexLeft`** for every avoided
set `S ⊆ {0, 3}`: the loop parts are [GE.7q], and avoiding `S` leaves `q` on `1`–`4`–`2`. -/
theorem vertexLeftQ_checks (a : Bool) (f : Fin nf) (S : Finset (Fin 5)) (hS : S ⊆ {0, 3}) :
    Canon.Checks (Γ := vertexLeftQ a f) S (vertexLeftQ_hlen a f) := by
  have hq : ∑ v, qSource (vertexLeftQ a f) v = 0 := by
    simp [qSource, Fin.sum_univ_five, VertexKind.photonFlavor]
  have h0 := Canon.checks_empty (vertexLeftQ_isDIS a f).1.wf (by norm_num) hq (vertexLeftQ_hlen a f)
  have e : Canon.qCoeff (Γ := vertexLeftQ a f) S = Canon.qCoeff ∅ := by
    exact (vertexLeftQ_qCoeff a f S).trans
      ((vertexLeftQ0_qCoeff_sub a S hS).trans (vertexLeftQ_qCoeff a f ∅).symm)
  unfold Canon.Checks at h0 ⊢
  rw [e]
  exact h0

/-- **[R.15a.3.p3.h5zz36]** Wrapper (until the consumers use
`vertexLeftQ`): `vertexLeftQ_checks` at `a = false`. -/
theorem vertexLeft_checks (f : Fin nf) (S : Finset (Fin 5)) (hS : S ⊆ {0, 3}) :
    Canon.Checks (Γ := vertexLeft f) S (vertexLeft_hlen f) :=
  vertexLeftQ_checks false f S hS

/-- **[R.15a.3.p3.h5zz36]** Without a cut Wilson line, a canonical routing avoiding `⋃_R A(R)` is
the routing [GE.7]. -/
theorem routing_eq_of_canonical {Γ : CutGraph nf} (hw : Canon.hasCutWilson Γ = false)
    {R : MomentumRouting Γ} (hR : canonicalRoutingAvoiding Γ Γ.regionUnion = some R) :
    routing Γ = some R := by
  unfold routing
  rw [hw]
  simp only [Bool.false_eq_true, ite_false]
  rw [hR]

/-- **[R.15a.3.p3.h5zz36]** The canonical coordinates [GE.7n] of `vertexLeft` are the chords. -/
theorem vertexLeftQ_coord (a : Bool) (f : Fin nf) :
    Canon.coord (vertexLeftQ_hlen a f) ⟨0, by simp [FGraph.loops]⟩ = 1 ∧
      Canon.coord (vertexLeftQ_hlen a f) ⟨1, by simp [FGraph.loops]⟩ = 4 := by
  have key : ∀ (l : List (Fin 12)) (_ : l = [1, 4]) (h0 : 0 < l.length) (h1 : 1 < l.length),
      l.get ⟨0, h0⟩ = 1 ∧ l.get ⟨1, h1⟩ = 4 := by
    rintro _ rfl h0 h1; exact ⟨rfl, rfl⟩
  exact key (Canon.chords (vertexLeftQ a f)) (vertexLeftQ_chords a f) _ _

/-- **[R.15a.3.p3.h5zz36]** Wrapper (until the consumers use
`vertexLeftQ`): `vertexLeftQ_coord` at `a = false`. -/
theorem vertexLeft_coord (f : Fin nf) :
    Canon.coord (vertexLeft_hlen f) ⟨0, by simp [FGraph.loops]⟩ = 1 ∧
      Canon.coord (vertexLeft_hlen f) ⟨1, by simp [FGraph.loops]⟩ = 4 :=
  vertexLeftQ_coord false f

/-- **[R.15a.3.p3.h5zz36] The routing [GE.7] of `vertexLeft` is the canonical one:** its loop
coefficients are [GE.7l] and its coordinates are the chords `1` (loop `0`, line `0`–`2`) and `4`
(loop `1`, the gluon). -/
theorem vertexLeftQ_routing (a : Bool) (f : Fin nf) : ∃ R, routing (vertexLeftQ a f) = some R ∧
    R.loopCoeff = Canon.loopCoeff (vertexLeftQ_hlen a f) ∧
    R.coord ⟨0, by simp [FGraph.loops]⟩ = 1 ∧ R.coord ⟨1, by simp [FGraph.loops]⟩ = 4 := by
  have hc := vertexLeftQ_checks a f _ (vertexLeftQ_regionUnion_subset a f)
  refine ⟨⟨Canon.loopCoeff (vertexLeftQ_hlen a f), Canon.qCoeff (vertexLeftQ a f).regionUnion, hc.1,
    hc.2.1, hc.2.2.1, hc.2.2.2.1, Canon.coord (vertexLeftQ_hlen a f), hc.2.2.2.2⟩,
    routing_eq_of_canonical (vertexLeftQ_hasCutWilson a f) ?_, ?_, ?_, ?_⟩
  · unfold canonicalRoutingAvoiding
    rw [dite_eq_left (vertexLeftQ_hlen a f), dite_eq_left hc]
  · dsimp only
  · dsimp only
    exact (vertexLeftQ_coord a f).1
  · dsimp only
    exact (vertexLeftQ_coord a f).2

/-- **[R.15a.3.p3.h5zz36]** Wrapper (until the consumers use
`vertexLeftQ`): `vertexLeftQ_routing` at `a = false`. -/
theorem vertexLeft_routing (f : Fin nf) : ∃ R, routing (vertexLeft f) = some R ∧
    R.loopCoeff = Canon.loopCoeff (vertexLeft_hlen f) ∧
    R.coord ⟨0, by simp [FGraph.loops]⟩ = 1 ∧ R.coord ⟨1, by simp [FGraph.loops]⟩ = 4 :=
  vertexLeftQ_routing false f

/-- **[R.15a.3.p3.h5zz37]** The only cut line of `vertexLeft` is `4`–`2` (representative `7`). -/
theorem vertexLeftQ_cutReps (a : Bool) (f : Fin nf) : cutReps (Γ := vertexLeftQ a f) = [7] := by
  cases a <;>
    simp (config := {decide := true}) [cutReps, Canon.isCut, List.finRange_succ, FieldKind.dual]

/-- **[R.15a.3.p3.h5zz37]** Wrapper (until the consumers use
`vertexLeftQ`): `vertexLeftQ_cutReps` at `a = false`. -/
theorem vertexLeft_cutReps (f : Fin nf) : cutReps (Γ := vertexLeft f) = [7] :=
  vertexLeftQ_cutReps false f

/-- **[R.15a.3.p3.h5zz37]** In a routing with loop `0`'s coordinate on the target line `0`–`2`, the
cut line `4`–`2` carries `−ℓ₀` at half-edge `7` (the two lines are in series at vertex `2`). -/
theorem vertexLeftQ_loopCoeff_seven (a : Bool) (f : Fin nf) (R : MomentumRouting (vertexLeftQ a f))
    (hc0 : R.coord ⟨0, by simp [FGraph.loops]⟩ = 1) :
    R.loopCoeff 7 ⟨0, by simp [FGraph.loops]⟩ = -1 := by
  have p1 := congrFun (R.pair_loop 1) ⟨0, by simp [FGraph.loops]⟩
  have p7 := congrFun (R.pair_loop 7) ⟨0, by simp [FGraph.loops]⟩
  have e2 := congrFun (R.cons_loop 2) ⟨0, by simp [FGraph.loops]⟩
  have c := congrFun (R.coord_loop ⟨0, by simp [FGraph.loops]⟩) ⟨0, by simp [FGraph.loops]⟩
  rw [hc0] at c
  simp (config := {decide := true}) [FGraph.halfEdgesAt, Finset.sum_filter, Fin.sum_univ_succ]
    at e2
  simp at p1 p7 c
  omega

/-- **[R.15a.3.p3.h5zz37]** Wrapper (until the consumers use
`vertexLeftQ`): `vertexLeftQ_loopCoeff_seven` at `a = false`. -/
theorem vertexLeft_loopCoeff_seven (f : Fin nf) (R : MomentumRouting (vertexLeft f))
    (hc0 : R.coord ⟨0, by simp [FGraph.loops]⟩ = 1) :
    R.loopCoeff 7 ⟨0, by simp [FGraph.loops]⟩ = -1 :=
  vertexLeftQ_loopCoeff_seven false f R hc0

/-- **[R.15a.3.p3.h5zz37] (iii) The cut solve on `vertexLeft`** [GE.E14g]: with the canonical
coordinates (`1` for loop `0`, `4` for loop `1`), the cut line `4`–`2` is no coordinate line and
fixes loop `0`; loop `1` (the gluon) is the only free loop. -/
theorem vertexLeftQ_solveLoops (a : Bool) (f : Fin nf) (t : Term (vertexLeftQ a f))
    (hc0 : t.route.coord ⟨0, by simp [FGraph.loops]⟩ = 1)
    (hc1 : t.route.coord ⟨1, by simp [FGraph.loops]⟩ = 4) :
    solveLoops t = [⟨0, by simp [FGraph.loops]⟩] := by
  have h7 := vertexLeftQ_loopCoeff_seven a f t.route hc0
  have hfin : List.finRange (vertexLeftQ a f).g.loops =
      [⟨0, by simp [FGraph.loops]⟩, ⟨1, by simp [FGraph.loops]⟩] := by
    apply List.ext_get
    · simp [FGraph.loops]
    · intro n h1 h2
      simp only [List.length_finRange, FGraph.loops] at h1
      have : n = 0 ∨ n = 1 := by omega
      rcases this with rfl | rfl <;> exact Fin.ext (by simp)
  have hco : coordLoop t 7 = none := by
    simp only [coordLoop, hfin, List.find?_cons, hc0, hc1]
    simp (config := {decide := true})
  have hcut1 : Canon.isCut (vertexLeftQ a f) 1 = false := by simp [Canon.isCut]
  rw [solveLoops_of_oneCut t (vertexLeftQ_cutReps a f)]
  simp only [List.foldl_cons, List.foldl_nil, solveStep, hco, List.filterMap_cons,
    List.filterMap_nil, hfin, List.find?_cons, h7, eikCoord, hc0, hcut1]
  simp

/-- **[R.15a.3.p3.h5zz37]** Wrapper (until the consumers use
`vertexLeftQ`): `vertexLeftQ_solveLoops` at `a = false`. -/
theorem vertexLeft_solveLoops (f : Fin nf) (t : Term (vertexLeft f))
    (hc0 : t.route.coord ⟨0, by simp [FGraph.loops]⟩ = 1)
    (hc1 : t.route.coord ⟨1, by simp [FGraph.loops]⟩ = 4) :
    solveLoops t = [⟨0, by simp [FGraph.loops]⟩] :=
  vertexLeftQ_solveLoops false f t hc0 hc1

end GE

end DISFact
