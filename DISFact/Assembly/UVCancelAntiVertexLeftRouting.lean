import DISFact.Assembly.UVCancelVertexLeftRouting

/-!
# [R.15a.3.p3] The routing of `antiVertexLeft` is the canonical one (copy of `UVCancelVertexLeftRouting`) (B62, step A5, routing facts)

The canonical search [GE.7a]–[GE.7n] reads the graph only through `vtx`, `pair` and a few `Bool`
tests on the vertex kinds; on `antiVertexLeft f` those tests do not depend on the flavour `f`. So the
search on `antiVertexLeft f` equals the search on `antiVertexLeft (0 : Fin 1)`, which `decide` evaluates.
With `⋃_R A(R) ⊆ {0, 3}` (the photon–photon path [RG.D14] ends at `2`, whose neighbours are `0`
and `4`), the routing [GE.7] is the canonical one, with chords `[1, 4]`.
-/

namespace DISFact

variable {nf : ℕ}

namespace GE

open CtGraphs

/-- **[R.15a.3.p3.h5zz35.anti]** The search on `antiVertexLeft f` agrees with the one on the `f`-free copy
`antiVertexLeft (0 : Fin 1)` (it reads only `vtx` and `pair`). -/
theorem antiVertexLeft_bfsFrom (f : Fin nf) (a : Fin 12 → Bool) (i : Fin 5 → Option (Option (Fin 12)))
    (n : ℕ) : Canon.bfsFrom (antiVertexLeft f) a i n = Canon.bfsFrom (antiVertexLeft (0 : Fin 1)) a i n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [Canon.bfsFrom, ih]
    rw [Canon.bfsStep_eq_ite, Canon.bfsStep_eq_ite]

/-- **[R.15a.3.p3.h5zz35.anti]** Tree paths [GE.7q.h23] read the graph only through its vertex type. -/
theorem antiVertexLeft_treePath (f : Fin nf) (par : Fin 5 → Option (Fin 5)) (n : ℕ) (u : Fin 5) :
    Canon.treePath (antiVertexLeft f) par n u = Canon.treePath (antiVertexLeft (0 : Fin 1)) par n u := by
  induction n generalizing u with
  | zero => rfl
  | succ n ih =>
    simp only [Canon.treePath]
    cases par u <;> simp [ih]

/-- **[R.15a.3.p3.h5zz35.anti]** Tree-flow coefficients [GE.7q.h27] on `antiVertexLeft f` are the `f`-free
ones. -/
theorem antiVertexLeft_treeCoeff (f : Fin nf) (up : Fin 5 → Option (Fin 12)) (w : Fin 5 → ℤ)
    (h : Fin 12) :
    Canon.treeCoeff (antiVertexLeft f) up w h = Canon.treeCoeff (antiVertexLeft (0 : Fin 1)) up w h := by
  simp only [Canon.treeCoeff, Canon.treeSub, antiVertexLeft_treePath f]
  rfl

/-- **[R.15a.3.p3.h5zz35.anti]** The root test does not see the flavour. -/
theorem antiVertexLeft_rootInit (f : Fin nf) :
    Canon.rootInit (antiVertexLeft f) = Canon.rootInit (antiVertexLeft (0 : Fin 1)) := by
  funext v; fin_cases v <;> rfl

/-- **[R.15a.3.p3.h5zz35.anti]** The target-line test does not see the flavour. -/
theorem antiVertexLeft_atTarget (f : Fin nf) :
    Canon.atTarget (antiVertexLeft f) = Canon.atTarget (antiVertexLeft (0 : Fin 1)) := by
  funext h; fin_cases h <;> rfl

/-- **[R.15a.3.p3.h5zz35.anti]** `antiVertexLeft` has no cut Wilson line. -/
theorem antiVertexLeft_hasCutWilson (f : Fin nf) : Canon.hasCutWilson (antiVertexLeft f) = false := by
  simp [Canon.hasCutWilson, Canon.cutWilson, Canon.isCut, List.any_eq_false]
  intro h; fin_cases h <;> simp [FieldKind.dual]

/-- **[R.15a.3.p3.h5zz35.anti]** The spanning tree [GE.7c] of `antiVertexLeft f` is the `f`-free one. -/
theorem antiVertexLeft_up (f : Fin nf) : Canon.up (antiVertexLeft f) = Canon.up (antiVertexLeft (0 : Fin 1)) := by
  have h0 := antiVertexLeft_hasCutWilson (0 : Fin 1)
  unfold Canon.up Canon.bfs Canon.bfsSeed
  rw [antiVertexLeft_hasCutWilson f, h0]
  simp only [Bool.false_eq_true, ite_false]
  rw [antiVertexLeft_atTarget f, antiVertexLeft_rootInit f]
  simp only [antiVertexLeft_bfsFrom f]

set_option maxRecDepth 100000 in
/-- **[R.15a.3.p3.h5zz35.anti]** Chords of the `f`-free copy, by evaluation. -/
theorem antiVertexLeft0_chords : Canon.chords (antiVertexLeft (0 : Fin 1)) = [1, 4] := by
  decide

/-- **[R.15a.3.p3.h5zz35.anti] (i) The chords of `antiVertexLeft`** [GE.7e] are the half-edges `1` (line
`0`–`2`) and `4` (the gluon): loop `0` runs through the target and cut lines, loop `1` is the
gluon. -/
theorem antiVertexLeft_chords (f : Fin nf) : Canon.chords (antiVertexLeft f) = [1, 4] := by
  unfold Canon.chords Canon.isTree
  rw [antiVertexLeft_up f]
  exact antiVertexLeft0_chords

/-- **[R.15a.3.p3.h5zz35.anti]** The `q` search tree [GE.7c'] of `antiVertexLeft f` is the `f`-free one. -/
theorem antiVertexLeft_qUp (f : Fin nf) (S : Finset (Fin 5)) :
    Canon.qUp (antiVertexLeft f) S = Canon.qUp (antiVertexLeft (0 : Fin 1)) S := by
  unfold Canon.qUp
  rw [antiVertexLeft_rootInit f, antiVertexLeft_bfsFrom]

/-- **[R.15a.3.p3.h5zz35.anti]** The `q` sources [GE.5] of `antiVertexLeft f` are the `f`-free ones. -/
theorem antiVertexLeft_qSource (f : Fin nf) :
    qSource (antiVertexLeft f) = qSource (antiVertexLeft (0 : Fin 1)) := by
  funext v; fin_cases v <;> rfl

/-- **[R.15a.3.p3.h5zz35.anti]** The candidate `q` coefficients [GE.7m] of `antiVertexLeft f` are the
`f`-free ones. -/
theorem antiVertexLeft_qCoeff (f : Fin nf) (S : Finset (Fin 5)) :
    Canon.qCoeff (Γ := antiVertexLeft f) S = Canon.qCoeff (Γ := antiVertexLeft (0 : Fin 1)) S := by
  funext h
  rw [Canon.qCoeff_eq, Canon.qCoeff_eq, antiVertexLeft_qUp f, antiVertexLeft_qSource f]
  exact antiVertexLeft_treeCoeff f _ _ h

/-- **[R.15a.3.p3.h5zz35.anti]** Avoiding any part of `{0, 3}` does not change `q`'s path `1`–`4`–`2`. -/
theorem antiVertexLeft0_qCoeff_sub (S : Finset (Fin 5)) (hS : S ⊆ {0, 3}) :
    Canon.qCoeff (Γ := antiVertexLeft (0 : Fin 1)) S = Canon.qCoeff ∅ := by
  have hS' : S ∈ ({0, 3} : Finset (Fin 5)).powerset := Finset.mem_powerset.mpr hS
  have hp : ({0, 3} : Finset (Fin 5)).powerset = {∅, {0}, {3}, {0, 3}} := by decide
  rw [hp] at hS'
  simp only [Finset.mem_insert, Finset.mem_singleton] at hS'
  rcases hS' with rfl | rfl | rfl | rfl
  · rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel

/-- **[R.15a.3.p3.h5zz36.anti]** `antiVertexLeft` is a DIS cut graph with `gPower = 2`. -/
theorem antiVertexLeft_isDIS (f : Fin nf) : (antiVertexLeft f).IsDIS ∧ (antiVertexLeft f).g.gPower = 2 := by
  have h := antiVertexLeft_mem_disGraphs f
  simpa only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] using h

/-- **[R.15a.3.p3.h5zz36.anti] The collinear vertices of `antiVertexLeft` lie in `{0, 3}`** ([RG.D8]): the
photon–photon path [RG.D14] avoids `⋃_R A(R)`, so the photon vertices `1`, `2` are outside; it
enters `2` from `0` or `4`, and a region containing `4` contains the target `0`. -/
theorem antiVertexLeft_regionUnion_subset (f : Fin nf) : (antiVertexLeft f).regionUnion ⊆ {0, 3} := by
  obtain ⟨hD, hk⟩ := antiVertexLeft_isDIS f
  have hp := hD.photon_path_avoids (le_of_eq hk) (v := 1) (w := 2) (f := f) (f' := f) rfl rfl
  have h1 : (1 : Fin 5) ∉ (antiVertexLeft f).regionUnion := by
    rcases Relation.ReflTransGen.cases_head hp with h | ⟨c, hc, -⟩
    · exact absurd (congrArg Fin.val h) (by norm_num)
    · simpa using hc.1
  obtain ⟨b, hb2⟩ : ∃ b, (antiVertexLeft f).relIn
      (fun x => decide (x ∉ (antiVertexLeft f).regionUnion)) b 2 := by
    rcases Relation.ReflTransGen.cases_tail hp with h | ⟨c, -, hc⟩
    · exact absurd (congrArg Fin.val h) (by norm_num)
    · exact ⟨c, hc⟩
  obtain ⟨hb, h2, e, he1, he2⟩ := hb2
  simp only [decide_eq_true_eq] at hb h2
  have hb' : b = 0 ∨ b = 4 := by
    subst he1
    revert he2
    fin_cases e <;> simp (config := {decide := true})
  have h4 : (4 : Fin 5) ∉ (antiVertexLeft f).regionUnion := by
    intro h4
    obtain ⟨R, hR⟩ := (CutGraph.mem_regionUnion 4).1 h4
    have h0 : (0 : Fin 5) ∈ (antiVertexLeft f).regionUnion :=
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

/-- **[R.15a.3.p3.h5zz36.anti]** `antiVertexLeft` has two loops. -/
theorem antiVertexLeft_loops (f : Fin nf) : (antiVertexLeft f).g.loops = 2 := by
  simp [FGraph.loops]

/-- **[R.15a.3.p3.h5zz36.anti]** The chord count of `antiVertexLeft` is its loop number. -/
theorem antiVertexLeft_hlen (f : Fin nf) :
    (Canon.chords (antiVertexLeft f)).length = (antiVertexLeft f).g.loops := by
  rw [antiVertexLeft_chords, antiVertexLeft_loops]; rfl

/-- **[R.15a.3.p3.h5zz36.anti] (ii) The routing checks [GE.7o] pass on `antiVertexLeft`** for every avoided
set `S ⊆ {0, 3}`: the loop parts are [GE.7q], and avoiding `S` leaves `q` on `1`–`4`–`2`. -/
theorem antiVertexLeft_checks (f : Fin nf) (S : Finset (Fin 5)) (hS : S ⊆ {0, 3}) :
    Canon.Checks (Γ := antiVertexLeft f) S (antiVertexLeft_hlen f) := by
  have hq : ∑ v, qSource (antiVertexLeft f) v = 0 := by
    simp [qSource, Fin.sum_univ_five, VertexKind.photonFlavor]
  have h0 := Canon.checks_empty (antiVertexLeft_isDIS f).1.wf (by norm_num) hq (antiVertexLeft_hlen f)
  have e : Canon.qCoeff (Γ := antiVertexLeft f) S = Canon.qCoeff ∅ := by
    exact (antiVertexLeft_qCoeff f S).trans
      ((antiVertexLeft0_qCoeff_sub S hS).trans (antiVertexLeft_qCoeff f ∅).symm)
  unfold Canon.Checks at h0 ⊢
  rw [e]
  exact h0

/-- **[R.15a.3.p3.h5zz36.anti]** The canonical coordinates [GE.7n] of `antiVertexLeft` are the chords. -/
theorem antiVertexLeft_coord (f : Fin nf) :
    Canon.coord (antiVertexLeft_hlen f) ⟨0, by simp [FGraph.loops]⟩ = 1 ∧
      Canon.coord (antiVertexLeft_hlen f) ⟨1, by simp [FGraph.loops]⟩ = 4 := by
  have key : ∀ (l : List (Fin 12)) (_ : l = [1, 4]) (h0 : 0 < l.length) (h1 : 1 < l.length),
      l.get ⟨0, h0⟩ = 1 ∧ l.get ⟨1, h1⟩ = 4 := by
    rintro _ rfl h0 h1; exact ⟨rfl, rfl⟩
  exact key (Canon.chords (antiVertexLeft f)) (antiVertexLeft_chords f) _ _

/-- **[R.15a.3.p3.h5zz36.anti] The routing [GE.7] of `antiVertexLeft` is the canonical one:** its loop
coefficients are [GE.7l] and its coordinates are the chords `1` (loop `0`, line `0`–`2`) and `4`
(loop `1`, the gluon). -/
theorem antiVertexLeft_routing (f : Fin nf) : ∃ R, routing (antiVertexLeft f) = some R ∧
    R.loopCoeff = Canon.loopCoeff (antiVertexLeft_hlen f) ∧
    R.coord ⟨0, by simp [FGraph.loops]⟩ = 1 ∧ R.coord ⟨1, by simp [FGraph.loops]⟩ = 4 := by
  have hc := antiVertexLeft_checks f _ (antiVertexLeft_regionUnion_subset f)
  refine ⟨⟨Canon.loopCoeff (antiVertexLeft_hlen f), Canon.qCoeff (antiVertexLeft f).regionUnion, hc.1,
    hc.2.1, hc.2.2.1, hc.2.2.2.1, Canon.coord (antiVertexLeft_hlen f), hc.2.2.2.2⟩,
    routing_eq_of_canonical (antiVertexLeft_hasCutWilson f) ?_, ?_, ?_, ?_⟩
  · unfold canonicalRoutingAvoiding
    rw [dite_eq_left (antiVertexLeft_hlen f), dite_eq_left hc]
  · dsimp only
  · dsimp only
    exact (antiVertexLeft_coord f).1
  · dsimp only
    exact (antiVertexLeft_coord f).2

/-- **[R.15a.3.p3.h5zz37.anti]** The only cut line of `antiVertexLeft` is `4`–`2` (representative `7`). -/
theorem antiVertexLeft_cutReps (f : Fin nf) : cutReps (Γ := antiVertexLeft f) = [7] := by
  simp (config := {decide := true}) [cutReps, Canon.isCut, List.finRange_succ, FieldKind.dual]

/-- **[R.15a.3.p3.h5zz37.anti]** In a routing with loop `0`'s coordinate on the target line `0`–`2`, the
cut line `4`–`2` carries `−ℓ₀` at half-edge `7` (the two lines are in series at vertex `2`). -/
theorem antiVertexLeft_loopCoeff_seven (f : Fin nf) (R : MomentumRouting (antiVertexLeft f))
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

/-- **[R.15a.3.p3.h5zz37.anti] (iii) The cut solve on `antiVertexLeft`** [GE.E14g]: with the canonical
coordinates (`1` for loop `0`, `4` for loop `1`), the cut line `4`–`2` is no coordinate line and
fixes loop `0`; loop `1` (the gluon) is the only free loop. -/
theorem antiVertexLeft_solveLoops (f : Fin nf) (t : Term (antiVertexLeft f))
    (hc0 : t.route.coord ⟨0, by simp [FGraph.loops]⟩ = 1)
    (hc1 : t.route.coord ⟨1, by simp [FGraph.loops]⟩ = 4) :
    solveLoops t = [⟨0, by simp [FGraph.loops]⟩] := by
  have h7 := antiVertexLeft_loopCoeff_seven f t.route hc0
  have hfin : List.finRange (antiVertexLeft f).g.loops =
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
  have hcut1 : Canon.isCut (antiVertexLeft f) 1 = false := by simp [Canon.isCut]
  unfold solveLoops
  rw [antiVertexLeft_cutReps]
  simp only [List.foldl_cons, List.foldl_nil, solveStep, hco, List.filterMap_cons,
    List.filterMap_nil, hfin, List.find?_cons, h7, eikCoord, hc0, hcut1]
  simp

end GE

end DISFact
