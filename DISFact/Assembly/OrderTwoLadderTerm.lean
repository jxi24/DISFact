import DISFact.Assembly.OrderTwoLadderChain
import DISFact.Assembly.TwoCutValue
import DISFact.Assembly.WitnessStruckRouting
import DISFact.Assembly.AssemblyBornExplicit

/-!
# [P4.h11.c1] The region term `T_{T,x,y}` of a labelled ladder in closed form

The hypotheses of the two-cut value [P4.h11.v] for every labelling of the ladder.
-/

namespace DISFact

variable {nf : ℕ}

namespace GE

variable {Γ : CutGraph nf}

/-- **[P4.h11.c1.t1]** Solve loops [GE.E14g] of two cut lines: `hg` is the coordinate line of loop `j`,
`hq` no coordinate line but dependent on loop `k`. Both loops are solved, with minor `±1`. -/
theorem solveLoops_two_cut (t : Term Γ) {k j : Fin Γ.g.loops} {hq hg : Fin Γ.g.nH} (ne : k ≠ j)
    (all : ∀ i, i = k ∨ i = j) (hc : cutReps (Γ := Γ) = [hq, hg] ∨ cutReps (Γ := Γ) = [hg, hq])
    (g0 : t.route.loopCoeff hg k = 0)
    (g1 : t.route.loopCoeff hg j = 1 ∨ t.route.loopCoeff hg j = -1)
    (b1 : t.route.loopCoeff hq k = 1 ∨ t.route.loopCoeff hq k = -1)
    (he : ∀ i, eikCoord t.route i = false)
    (hcg : t.route.coord j = hg ∨ t.route.coord j = Γ.g.pair hg)
    (hcq : ∀ i, t.route.coord i ≠ hq ∧ t.route.coord i ≠ Γ.g.pair hq) :
    (solveLoops t).length = (cutReps (Γ := Γ)).length ∧ (∀ i, i ∈ solveLoops t) ∧
      |(cutMat t).det| = 1 := by
  have g1' : t.route.loopCoeff hg j ≠ 0 := by rcases g1 with h | h <;> rw [h] <;> decide
  have b1' : t.route.loopCoeff hq k ≠ 0 := by rcases b1 with h | h <;> rw [h] <;> decide
  have hG : coordLoop t hg = some j := by
    cases h : coordLoop t hg with
    | none =>
      rw [coordLoop, List.find?_eq_none] at h
      exact absurd (by simp only [Bool.and_eq_true, bne_iff_ne, Bool.or_eq_true, beq_iff_eq, he]
                       exact ⟨⟨g1', rfl⟩, hcg⟩) (h j (List.mem_finRange _))
    | some i =>
      have h2 := List.find?_some h
      simp only [Bool.and_eq_true, bne_iff_ne] at h2
      rcases all i with e | e
      · rw [e, g0] at h2; exact absurd rfl h2.1.1
      · rw [e]
  have hB : coordLoop t hq = none := by
    rw [coordLoop, List.find?_eq_none]
    intro i _ h2
    simp only [Bool.and_eq_true, bne_iff_ne, Bool.or_eq_true, beq_iff_eq] at h2
    rcases h2.2 with h4 | h4
    exacts [(hcq i).1 h4, (hcq i).2 h4]
  have hF : ∀ acc : List (Fin Γ.g.loops), k ∉ acc → solveStep t [j] acc hq = acc ++ [k] := by
    intro acc hacc
    rw [solveStep, hB]
    dsimp only
    cases h : (List.finRange Γ.g.loops).find? (fun j' => t.route.loopCoeff hq j' != 0 &&
        !acc.contains j' && !([j] : List _).contains j' && !GE.eikCoord t.route j') with
    | none =>
      rw [List.find?_eq_none] at h
      exact absurd (by simp [b1', hacc, he, ne]) (h k (List.mem_finRange _))
    | some i =>
      have h2 := List.find?_some h
      rcases all i with e | e
      · rw [e]
      · rw [e] at h2; simp at h2
  have hs : solveLoops t = [k, j] ∨ solveLoops t = [j, k] := by
    rcases solveLoops_cases t with hs | hs
    · rw [hs]
      unfold solveLoopsGreedy
      rcases hc with hc | hc
      · left
        rw [hc]
        simp only [List.filterMap_cons, hB, hG, List.filterMap_nil, List.foldl_cons, List.foldl_nil]
        rw [hF [] (by simp), solveStep, hG]
        simp [ne.symm]
      · right
        rw [hc]
        simp only [List.filterMap_cons, hB, hG, List.filterMap_nil, List.foldl_cons, List.foldl_nil]
        have h1 : solveStep t [j] [] hg = [j] := by
          rw [solveStep, hG]; simp
        rw [h1, hF [j] (by simp [ne])]
        rfl
    · have hl := (List.mem_sublistsLen.1 hs).2
      have hl2 : (solveLoops t).length = 2 := by
        rw [hl]; rcases hc with hc | hc <;> rw [hc] <;> rfl
      have hnd := (solveLoops_nodup_length t).1
      match hx : solveLoops t, hl2 with
      | [u, v], _ =>
        rw [hx] at hnd
        have huv : u ≠ v := by simpa using hnd
        rcases all u with rfl | rfl <;> rcases all v with rfl | rfl
        · exact absurd rfl huv
        · exact .inl rfl
        · exact .inr rfl
        · exact absurd rfl huv
  refine ⟨?_, fun i => ?_, ?_⟩
  · rcases hs with hs | hs <;> rcases hc with hc | hc <;> rw [hs, hc] <;> rfl
  · rcases hs with hs | hs <;> rw [hs] <;> rcases all i with rfl | rfl <;> simp
  · rcases hs with hs | hs <;> rcases hc with hc | hc <;> rw [cutMat_det_two t hc hs, g0] <;>
      rcases g1 with h | h <;> rcases b1 with h' | h' <;> rw [h, h'] <;> norm_num

/-- **[P4.h11.c1.t2]** The identity substitution on the right [GE.10]. -/
theorem momSub_comp_id (σ : MomSub Γ) : σ.comp (MomSub.id Γ) = σ := by
  funext i k
  have e : ∀ (g : Fin Γ.g.loops → ℝ) (pr : CompScale → ℝ), pr ⟨1, 1, 1⟩ = 1 → pr ⟨0, 0, 0⟩ = 0 →
      ∑ m, g m * pr (MomSub.id Γ m k) = g k := by
    intro g pr h1 h0
    rw [Finset.sum_eq_single k]
    · simp [MomSub.id, h1]
    · intro m _ hm
      simp [MomSub.id, hm, h0]
    · simp
  simp only [MomSub.comp, e _ CompScale.plus rfl rfl, e _ CompScale.minus rfl rfl,
    e _ CompScale.perp rfl rfl]

/-- **[P4.h11.c1.t3]** The hard-part substitution [RG.11.d4] when every loop flows into the hard part. -/
theorem hardSub_apply_of_all {R : MomentumRouting Γ} {A : Finset (Fin Γ.g.nV)}
    (hin : ∀ i, i ∈ inflowLoops R A) (L : FullLoop Γ) :
    (hardSub R A).apply L = fun i => ⟨(L i).plus, 0, 0⟩ := by
  funext i
  simp only [MomSub.apply, hardSub, hin, if_true]
  congr 1
  · rw [Finset.sum_eq_single i (fun m _ hm => by rw [if_neg hm.symm]; simp [CompScale.apply])
      (by simp), if_pos rfl]
    simp [CompScale.apply, CompScale.collinear]
  · exact Finset.sum_eq_zero fun m _ => by
      split_ifs <;> simp [CompScale.apply, CompScale.collinear]
  · exact Finset.sum_eq_zero fun m _ => by
      split_ifs <;> simp [CompScale.apply, CompScale.collinear]

/-- **[P4.h11.c1.t4]** No UV subtraction [GE.19a] if every loop runs through a target leg or a cut line. -/
theorem uvSubsOf_eq_nil_of_lines (R : MomentumRouting Γ)
    (h : ∀ u, ∃ e, R.loopCoeff e u ≠ 0 ∧ Γ.g.pair e ≠ e ∧
      (Γ.g.kind (Γ.g.vtx e) = .target ∨ Canon.isCut Γ e = true)) : uvSubsOf R = [] := by
  unfold uvSubsOf
  rw [List.filterMap_eq_nil_iff]
  intro u _
  dsimp only
  split
  · rfl
  rename_i hn
  exfalso
  apply hn
  obtain ⟨e, h1, h2, h3⟩ := h u
  have hp : R.loopCoeff (Γ.g.pair e) u ≠ 0 := by
    rw [congrFun (R.pair_loop e) u]
    exact neg_ne_zero.2 h1
  have hcp : Canon.isCut Γ (Γ.g.pair e) = Canon.isCut Γ e := by
    simp only [Canon.isCut, Γ.g.pair_invol]
    rw [Bool.and_comm (Γ.g.kind (Γ.g.vtx (Γ.g.pair e)) != .target)]
    congr 1
    exact bne_comm
  rw [Bool.or_eq_true, List.any_eq_true, List.any_eq_true]
  rcases lt_or_gt_of_ne h2 with hlt | hlt
  · have hm : Γ.g.pair e ∈ (List.finRange Γ.g.nH).filter fun h =>
        decide (h < Γ.g.pair h) && R.loopCoeff h u != 0 := by
      simp [List.mem_filter, Γ.g.pair_invol, hlt, hp]
    rcases h3 with h3 | h3
    · exact .inl ⟨_, hm, by simp [Γ.g.pair_invol, h3]⟩
    · exact .inr ⟨_, hm, by rw [hcp, h3]⟩
  · have hm : e ∈ (List.finRange Γ.g.nH).filter fun h =>
        decide (h < Γ.g.pair h) && R.loopCoeff h u != 0 := by
      simp [List.mem_filter, hlt, h1]
    rcases h3 with h3 | h3
    · exact .inl ⟨_, hm, by simp [h3]⟩
    · exact .inr ⟨_, hm, h3⟩

/-- **[P4.h11.c1.t4a]** The kind of the vertex of a relabelled half-edge. -/
theorem kind_vtx_relabel (σV : Equiv.Perm (Fin Γ.g.nV)) (σH : Equiv.Perm (Fin Γ.g.nH))
    (e : Fin Γ.g.nH) : (Γ.relabel σV σH).g.kind ((Γ.relabel σV σH).g.vtx (σH e)) =
      Γ.g.kind (Γ.g.vtx e) := by
  rw [relabel_vtx, relabel_kind]

/-- **[P4.h11.c1.d3]** The term of [RG.11.d8] with one quark attachment on each side. -/
noncomputable def quarkRegionTerm (A : Finset (Fin Γ.g.nV)) (a b : Fin Γ.g.nH) (t : Term Γ) : Term Γ :=
  addPair (.quark a b) (kGluonsExcept A ∅ (onShellHard (momProj A t)))

/-- **[P4.h11.c1.d3a]** Lines of the hard part see the projected momenta. -/
theorem quarkRegionTerm_lsub_hard {A : Finset (Fin Γ.g.nV)} (a b : Fin Γ.g.nH) (t : Term Γ)
    {e : Fin Γ.g.nH} (h : Γ.g.vtx e ∉ A ∧ Γ.g.vtx (Γ.g.pair e) ∉ A) :
    (quarkRegionTerm A a b t).lsub e = (hardSub t.route A).comp (t.lsub e) := by
  simp only [quarkRegionTerm, addPair, kGluonsExcept, onShellHard, momProj]
  exact if_pos h

/-- **[P4.h11.c1.d3b]** Other lines keep their substitution. -/
theorem quarkRegionTerm_lsub_of_not {A : Finset (Fin Γ.g.nV)} (a b : Fin Γ.g.nH) (t : Term Γ)
    {e : Fin Γ.g.nH} (h : ¬ (Γ.g.vtx e ∉ A ∧ Γ.g.vtx (Γ.g.pair e) ∉ A)) :
    (quarkRegionTerm A a b t).lsub e = t.lsub e := by
  simp only [quarkRegionTerm, addPair, kGluonsExcept, onShellHard, momProj]
  exact if_neg h

/-- **[P4.h11.c1.d3c]** Gluons that do not enter the hard part keep their numerator. -/
theorem quarkRegionTerm_gnum_of_not {A : Finset (Fin Γ.g.nV)} (a b : Fin Γ.g.nH) (t : Term Γ)
    {e : Fin Γ.g.nH} (h : e ∉ hardAttach Γ A) : (quarkRegionTerm A a b t).gnum e = t.gnum e := by
  simp only [quarkRegionTerm, addPair, kGluonsExcept, onShellHard, momProj]
  exact if_neg fun hh => h hh.1

/-- **[P4.h11.c1.d3d]** The hard-cut coordinate reads the routing only. -/
theorem quarkRegionTerm_hardPlus (A : Finset (Fin Γ.g.nV)) (a b : Fin Γ.g.nH) (t : Term Γ) :
    (quarkRegionTerm A a b t).hardPlus = targetLoop t := by
  simp only [quarkRegionTerm, addPair, kGluonsExcept, onShellHard, momProj]
  exact targetLoop_congr_route rfl

end GE

namespace OrderTwo

open CutGraph GE CtGraphs

variable {f : Fin nf} {anti : Bool}

/-- **[P4.h11.c1.d4]** The region `{T, x, y}` of the representative. -/
def ladderTop : Finset (Fin 5) := {0, 3, 4}

/-- **[P4.h11.c1.t5]** The coordinate lines of a routing [P4.h11.c1.d2]. -/
theorem LadderRoute.coords {R : MomentumRouting (ladderRep f anti)}
    {k j : Fin (ladderRep f anti).g.loops} (h : LadderRoute R k j) :
    (R.coord j = (8 : Fin 12) ∨ R.coord j = (11 : Fin 12)) ∧
      ∀ i, R.coord i ≠ (2 : Fin 12) ∧ R.coord i ≠ (5 : Fin 12) := by
  have hc : ∀ i i', R.loopCoeff (R.coord i) i' = Pi.single (M := fun _ => ℤ) i 1 i' :=
    fun i i' => congrFun (R.coord_loop i) i'
  have hα : ∀ e : Fin 12, (![1, -1, 1, -1, 1, -1, 1, -1, 0, 1, -1, 0] : Fin 12 → ℤ) e = 0 →
      e = 8 ∨ e = 11 := by decide
  have hβ : ∀ e : Fin 12, (![0, 0, -1, 1, -1, 1, -1, 0, 1, 0, 1, -1] : Fin 12 → ℤ) e = 0 →
      e ≠ 2 ∧ e ≠ 5 := by decide
  have h1 : R.coord j = (8 : Fin 12) ∨ R.coord j = (11 : Fin 12) := by
    refine hα _ ?_
    have h2 := (ladder_loopCoeff R (R.coord j) k).symm.trans (hc j k)
    rw [h.gk, mul_zero, add_zero, Pi.single_eq_of_ne h.ne] at h2
    refine (mul_eq_zero.1 h2).resolve_right ?_
    rcases h.pk with h3 | h3 <;> rw [h3] <;> decide
  refine ⟨h1, fun i => ?_⟩
  rcases h.all i with rfl | rfl
  · refine hβ _ ?_
    have h2 := (ladder_loopCoeff R (R.coord i) j).symm.trans (hc i j)
    rw [h.pj, mul_zero, zero_add, Pi.single_eq_of_ne h.ne.symm] at h2
    refine (mul_eq_zero.1 h2).resolve_right ?_
    rcases h.gj with h3 | h3 <;> rw [h3] <;> decide
  · have h8 : ∀ e : Fin 12, e = 8 ∨ e = 11 → e ≠ 2 ∧ e ≠ 5 := by decide
    exact h8 _ h1

/-- **[P4.h11.c1.t6]** The loop coefficients of the line `c c'`: `p − l`. -/
theorem LadderRoute.two {R : MomentumRouting (ladderRep f anti)}
    {k j : Fin (ladderRep f anti).g.loops} (h : LadderRoute R k j) :
    R.loopCoeff (2 : Fin 12) k = R.loopCoeff (0 : Fin 12) k ∧
      R.loopCoeff (2 : Fin 12) j = -R.loopCoeff (8 : Fin 12) j ∧
      R.loopCoeff (3 : Fin 12) k = -R.loopCoeff (0 : Fin 12) k ∧
      R.loopCoeff (3 : Fin 12) j = R.loopCoeff (8 : Fin 12) j := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := ladder_loopCoeff R 2 k; rw [h.gk] at this; simpa [ladderFrame] using this
  · have := ladder_loopCoeff R 2 j; rw [h.pj] at this; simpa [ladderFrame] using this
  · have := ladder_loopCoeff R 3 k; rw [h.gk] at this; simpa [ladderFrame] using this
  · have := ladder_loopCoeff R 3 j; rw [h.pj] at this; simpa [ladderFrame] using this

/-- **[P4.h11.c1.t7]** Both loops flow into the hard part of `{T, x, y}`. -/
theorem LadderRoute.inflow {R : MomentumRouting (ladderRep f anti)}
    {k j : Fin (ladderRep f anti).g.loops} (h : LadderRoute R k j) (i) :
    i ∈ inflowLoops R ladderTop := by
  have h3 : (3 : Fin 12) ∈ hardAttach (ladderRep f anti) ladderTop :=
    (ladder_mem_hardAttach f anti 3).2 ⟨(by decide : (1 : Fin 5) ∉ ladderTop),
      (by decide : (3 : Fin 5) ∈ ladderTop)⟩
  unfold inflowLoops
  rw [Finset.mem_filter]
  refine ⟨Finset.mem_univ _, _, h3, ?_⟩
  obtain ⟨-, -, a, b⟩ := h.two
  rcases h.all i with rfl | rfl
  · rw [a]; rcases h.pk with h' | h' <;> rw [h'] <;> decide
  · rw [b]; rcases h.gj with h' | h' <;> rw [h'] <;> decide

/-- **[P4.h11.c1.t8]** The hard cut line of the region term sees `p⁺ − l⁺` and `q` only. -/
theorem LadderRoute.hardMom {R : MomentumRouting (ladderRep f anti)}
    {k j : Fin (ladderRep f anti).g.loops} (h : LadderRoute R k j) (K : Kin nf) (q : LC)
    (L : FullLoop (ladderRep f anti)) :
    lineMomentum R q (2 : Fin 12)
        (((quarkRegionTerm ladderTop (6 : Fin 12) (10 : Fin 12) (Term.base K R)).lsub (2 : Fin 12)).apply L) =
      ⟨R.loopCoeff (0 : Fin 12) k * (L k).plus + (-R.loopCoeff (8 : Fin 12) j : ℤ) * (L j).plus + q.plus,
        q.minus, q.perp⟩ := by
  have hl : (quarkRegionTerm ladderTop (6 : Fin 12) (10 : Fin 12) (Term.base K R)).lsub (2 : Fin 12) =
      hardSub R ladderTop := by
    refine (quarkRegionTerm_lsub_hard (Γ := ladderRep f anti) (A := ladderTop) _ _ _
      (e := (2 : Fin 12)) ⟨(by decide : (1 : Fin 5) ∉ ladderTop),
        (by decide : (2 : Fin 5) ∉ ladderTop)⟩).trans ?_
    exact momSub_comp_id _
  rw [hl, hardSub_apply_of_all h.inflow]
  obtain ⟨a, b, -, -⟩ := h.two
  have hs : ∑ i, (R.loopCoeff (2 : Fin 12) i : ℝ) * (L i).plus =
      R.loopCoeff (0 : Fin 12) k * (L k).plus + (-R.loopCoeff (8 : Fin 12) j : ℤ) * (L j).plus := by
    rw [Fintype.sum_eq_add k j h.ne (fun i hi => ((h.all i).elim hi.1 hi.2).elim), a, b]
  simp only [lineMomentum, zlin, lcAdd, lcZsmul, h.q2, hs, mul_zero, Finset.sum_const_zero, smul_zero,
    Int.cast_one, one_mul, one_smul, zero_add]

/-- **[P4.h11.c1.t8a]** The momentum of the gluon. -/
theorem LadderRoute.gluonMom {R : MomentumRouting (ladderRep f anti)}
    {k j : Fin (ladderRep f anti).g.loops} (h : LadderRoute R k j) (q : LC)
    (L : FullLoop (ladderRep f anti)) : lineMomentum R q (8 : Fin 12) L =
      ⟨R.loopCoeff (8 : Fin 12) j * (L j).plus, R.loopCoeff (8 : Fin 12) j * (L j).minus,
        (R.loopCoeff (8 : Fin 12) j : ℝ) • (L j).perp⟩ := by
  have hR : ∀ x : Fin (ladderRep f anti).g.loops → ℝ,
      ∑ i, (R.loopCoeff (8 : Fin 12) i : ℝ) * x i = R.loopCoeff (8 : Fin 12) j * x j := fun x => by
    rw [Fintype.sum_eq_add k j h.ne (fun i hi => ((h.all i).elim hi.1 hi.2).elim), h.gk]
    simp
  have hP : ∑ i, (R.loopCoeff (8 : Fin 12) i : ℝ) • (L i).perp =
      (R.loopCoeff (8 : Fin 12) j : ℝ) • (L j).perp := by
    rw [Fintype.sum_eq_add k j h.ne (fun i hi => ((h.all i).elim hi.1 hi.2).elim), h.gk]
    simp
  simp only [lineMomentum, zlin, lcAdd, lcZsmul, h.q8, hR, hP, Int.cast_zero, zero_mul, zero_smul,
    add_zero]

/-- **[P4.h11.c1.t9]** No line of the ladder is eikonal. -/
theorem ladder_field_ne (e : Fin 12) : ((ladderRep f anti).g.field e == .eikonal) = false := by
  cases anti <;> fin_cases e <;> rfl

/-- **[P4.h11.c1.g8b] The nested ladder term carries both projections** (B137 (A), project lead 2026-12-27):
`T_{T} T_{T,x,y} b` is one term, with the pair `.quark 0 1` of `{T}` and the pair `.quark 6 10` of
`{T, x, y}`, which share no half-edge. Compare the vertex [R.15a.3.p3.h5zz64a]. -/
theorem ladder_nested_approxTerm (t : Term (ladderRep f anti)) (hp : t.pairProj = []) :
    approxTerm (Γ := ladderRep f anti) ({0} : Finset (Fin 5))
        (quarkRegionTerm (Γ := ladderRep f anti) ladderTop (6 : Fin 12) (10 : Fin 12) t) =
      Finsupp.single (quarkRegionTerm (Γ := ladderRep f anti) ({0} : Finset (Fin 5)) (0 : Fin 12) (1 : Fin 12)
        (quarkRegionTerm (Γ := ladderRep f anti) ladderTop (6 : Fin 12) (10 : Fin 12) t)) 1 ∧
    (quarkRegionTerm (Γ := ladderRep f anti) ({0} : Finset (Fin 5)) (0 : Fin 12) (1 : Fin 12)
        (quarkRegionTerm (Γ := ladderRep f anti) ladderTop (6 : Fin 12) (10 : Fin 12) t)).pairProj =
      [.quark (0 : Fin 12) (1 : Fin 12), .quark (6 : Fin 12) (10 : Fin 12)] := by
  have h1 : (quarkRegionTerm (Γ := ladderRep f anti) ladderTop (6 : Fin 12) (10 : Fin 12) t).pairProj =
      [.quark (6 : Fin 12) (10 : Fin 12)] := addPair_pairProj_of_nil _ hp
  refine ⟨approxTerm_eq_quark _ _ (ladder_quarkAttach_target f anti true)
    (ladder_quarkAttach_target f anti false), ?_⟩
  refine (addPair_pairProj_of_disjoint fun q hq => ?_).trans (congrArg (List.cons _) h1)
  have hq' : q ∈ (quarkRegionTerm (Γ := ladderRep f anti) ladderTop (6 : Fin 12) (10 : Fin 12) t).pairProj := hq
  rw [h1] at hq'
  rw [List.mem_singleton.mp hq']
  rfl

/-- **[P4.h11.c1.g8c]** The nested ladder term is in the scope [GE.E24u] of the `d`-dimensional evaluator. -/
theorem ladder_nested_pairChain (t : Term (ladderRep f anti)) (hp : t.pairProj = [])
    (hpdf : t.kin.pdf = none) :
    pairChain (quarkRegionTerm (Γ := ladderRep f anti) ({0} : Finset (Fin 5)) (0 : Fin 12) (1 : Fin 12)
      (quarkRegionTerm (Γ := ladderRep f anti) ladderTop (6 : Fin 12) (10 : Fin 12) t)) =
      some (ladderChain anti) :=
  pairChain_of_pairCuts _ _ [(0, 4), (1, 3)] (ladder_openChain f anti _ rfl hpdf)
    (by rw [(ladder_nested_approxTerm t hp).2]; exact ladder_pairCuts_nested f anti)

variable (σV : Equiv.Perm (Fin (ladderRep f anti).g.nV)) (σH : Equiv.Perm (Fin (ladderRep f anti).g.nH))

/-- **[P4.h11.c1.t10]** No eikonal coordinates on a labelling of the ladder. -/
theorem ladder_eikCoord (R' : MomentumRouting ((ladderRep f anti).relabel σV σH)) (i) :
    eikCoord R' i = false := by
  unfold eikCoord
  obtain ⟨e, he⟩ := σH.surjective (R'.coord i)
  rw [← he, relabel_field]
  exact (congrArg (Canon.isCut ((ladderRep f anti).relabel σV σH) (σH e) && ·)
    (ladder_field_ne (f := f) (anti := anti) e)).trans (Bool.and_false _)

/-- **[P4.h11.c1.t11]** The two cut lines of a labelling of the ladder. -/
theorem ladder_cutReps_relabel :
    cutReps (Γ := (ladderRep f anti).relabel σV σH) = [σH (2 : Fin 12), σH (8 : Fin 12)] ∨
      cutReps (Γ := (ladderRep f anti).relabel σV σH) = [σH (8 : Fin 12), σH (2 : Fin 12)] := by
  have h := cutReps_relabel_perm (Γ := ladderRep f anti) (σV := σV) (σH := σH)
  rw [ladder_cutReps] at h
  exact List.perm_pair.1 h

/-- **[P4.h11.c1.t11a]** The quark attachments of the image of `{T, x, y}`. -/
theorem ladder_quarkAttach_relabel (s : Bool) : quarkAttach ((ladderRep f anti).relabel σV σH)
    ((ladderTop : Finset (Fin (ladderRep f anti).g.nV)).map σV.toEmbedding) s =
      {σH (cond s (6 : Fin 12) (10 : Fin 12))} :=
  (quarkAttach_relabel (Γ := ladderRep f anti) (σV := σV) (σH := σH) ladderTop s).trans
    ((congrArg (Finset.map σH.toEmbedding) (ladder_quarkAttach f anti s)).trans
      (Finset.map_singleton _ _))

/-- **[P4.h11.c1.d5]** The region term of a labelling: the term of `T_{T,x,y}`. -/
noncomputable def ladderTerm (K : Kin nf) (R' : MomentumRouting ((ladderRep f anti).relabel σV σH)) :
    Term ((ladderRep f anti).relabel σV σH) :=
  quarkRegionTerm (Γ := (ladderRep f anti).relabel σV σH)
    ((ladderTop : Finset (Fin (ladderRep f anti).g.nV)).map σV.toEmbedding)
    (σH (6 : Fin 12)) (σH (10 : Fin 12)) (Term.base K R')

/-- **[P4.h11.c1.t12]** The region term pulls back to that of the representative. -/
theorem ladderTerm_unrelabel (K : Kin nf)
    (R' : MomentumRouting ((ladderRep f anti).relabel σV σH)) :
    (ladderTerm σV σH K R').unrelabel =
      quarkRegionTerm (Γ := ladderRep f anti) ladderTop (6 : Fin 12) (10 : Fin 12)
        (Term.base K R'.unrelabel) := by
  have hL := ladder_quarkAttach f anti true
  have hR := ladder_quarkAttach f anti false
  have hL' := ladder_quarkAttach_relabel (f := f) (anti := anti) σV σH true
  have hR' := ladder_quarkAttach_relabel (f := f) (anti := anti) σV σH false
  refine unrelabel_of_mem_approxTerm (Γ := ladderRep f anti) (σV := σV) (σH := σH)
    (A := ladderTop) (a := (6 : Fin 12)) (b := (10 : Fin 12)) hL hR (t := Term.base K R') ?_
  rw [approxTerm_eq_quark _ _ hL' hR']
  exact Finsupp.mem_support_iff.2 (by
    erw [Finsupp.single_eq_same]; exact one_ne_zero)

/-- **[P4.h11.c1.t13] The two-cut data [P4.h11.v.d1] of the region term** of every labelling. -/
theorem ladderTerm_twoCut (K : Kin nf) (hK : (factorKin K).q.perp = 0)
    {R' : MomentumRouting ((ladderRep f anti).relabel σV σH)}
    {k j : Fin (ladderRep f anti).g.loops} (h : LadderRoute R'.unrelabel k j) :
    TwoCut (ladderTerm σV σH K R') k j (σH (2 : Fin 12)) (σH (8 : Fin 12))
      (R'.unrelabel.loopCoeff (0 : Fin 12) k) (-R'.unrelabel.loopCoeff (8 : Fin 12) j)
      (R'.unrelabel.loopCoeff (8 : Fin 12) j) := by
  have hu := ladderTerm_unrelabel σV σH K R'
  have hlsub : ∀ e : Fin 12, (ladderTerm σV σH K R').lsub (σH e) =
      (quarkRegionTerm (Γ := ladderRep f anti) ladderTop (6 : Fin 12) (10 : Fin 12)
        (Term.base K R'.unrelabel)).lsub e := fun e => by
    rw [← hu]; rfl
  have hmom : ∀ (q : LC) L, lineMomentum R' q (σH (2 : Fin 12))
      (((ladderTerm σV σH K R').lsub (σH (2 : Fin 12))).apply L) =
      ⟨R'.unrelabel.loopCoeff (0 : Fin 12) k * (L k).plus +
        (-R'.unrelabel.loopCoeff (8 : Fin 12) j : ℤ) * (L j).plus + q.plus, q.minus, q.perp⟩ :=
    fun q L => (congrArg (fun σ : MomSub (ladderRep f anti) =>
      lineMomentum R' q (σH (2 : Fin 12)) (σ.apply L)) (hlsub 2)).trans (h.hardMom K q L)
  have hglu : ∀ (q : LC) L, lineMomentum R' q (σH (8 : Fin 12)) L =
      ⟨R'.unrelabel.loopCoeff (8 : Fin 12) j * (L j).plus,
        R'.unrelabel.loopCoeff (8 : Fin 12) j * (L j).minus,
        (R'.unrelabel.loopCoeff (8 : Fin 12) j : ℝ) • (L j).perp⟩ := fun q L => h.gluonMom q L
  have hlg : (ladderTerm σV σH K R').lsub (σH (8 : Fin 12)) = MomSub.id _ :=
    (hlsub 8).trans (quarkRegionTerm_lsub_of_not (Γ := ladderRep f anti) (A := ladderTop) _ _ _
      (e := (8 : Fin 12)) fun hh => hh.1 (by decide : (3 : Fin 5) ∈ ladderTop))
  obtain ⟨c1, c2⟩ := h.coords
  obtain ⟨a, b, -, -⟩ := h.two
  have hco : ∀ i, R'.coord i = σH (R'.unrelabel.coord i) := fun i => (σH.apply_symm_apply _).symm
  have hp8 : ((ladderRep f anti).relabel σV σH).g.pair (σH (8 : Fin 12)) = σH (11 : Fin 12) :=
    relabel_pair _ _ _ _
  have hp2 : ((ladderRep f anti).relabel σV σH).g.pair (σH (2 : Fin 12)) = σH (5 : Fin 12) :=
    relabel_pair _ _ _ _
  have hred := ladder_cutReps_relabel (f := f) (anti := anti) σV σH
  obtain ⟨s1, s2, s3⟩ := solveLoops_two_cut (ladderTerm σV σH K R') h.ne h.all hred h.gk h.gj
    (by have := h.pk; rw [← a] at this; exact this) (ladder_eikCoord σV σH R')
    (by
      rw [hp8]
      change R'.coord j = _ ∨ R'.coord j = _
      exact c1.imp (fun hh => (hco j).trans (congrArg σH hh))
        (fun hh => (hco j).trans (congrArg σH hh)))
    (fun i => by
      rw [hp2]
      change R'.coord i ≠ _ ∧ R'.coord i ≠ _
      exact ⟨fun hh => (c2 i).1 (σH.injective ((hco i).symm.trans hh)),
        fun hh => (c2 i).2 (σH.injective ((hco i).symm.trans hh))⟩)
  refine
    { ne := h.ne
      all := h.all
      nqg := fun hh => absurd (σH.injective hh) (by decide : (2 : Fin 12) ≠ 8)
      reps := fun e => by
        rcases hred with hh | hh <;> rw [hh]
        · exact List.mem_cons.trans (or_congr_right List.mem_singleton)
        · exact (List.mem_cons.trans (or_congr_right List.mem_singleton)).trans or_comm
      solve := s2
      len := s1
      det := s3
      ha := h.pk
      hs := h.gj
      qk := a
      gk := h.gk
      gj := rfl
      gq := h.q8
      hard := ?_
      pq := ?_
      pg := ?_
      lg := hlg
      lq := ?_
      mom := ?_ }
  · -- the hard-cut coordinate is the target loop
    refine (quarkRegionTerm_hardPlus _ _ _ _).trans ?_
    unfold targetLoop
    have hlen : ¬ (cutReps (Γ := (ladderRep f anti).relabel σV σH)).length = 1 := by
      rcases hred with hh | hh <;> rw [hh] <;>
        exact fun h2 => absurd (show (2 : ℕ) = 1 from h2) (by decide)
    rw [if_neg hlen]
    have hT : ∀ e : Fin 12, (ladderRep f anti).g.kind ((ladderRep f anti).g.vtx e) = .target →
        e = 0 ∨ e = 1 := by
      intro e he
      fin_cases e <;> first
        | exact .inl rfl
        | exact .inr rfl
        | cases he
    have h1j : ∀ i, R'.unrelabel.loopCoeff (1 : Fin 12) i = -R'.unrelabel.loopCoeff (0 : Fin 12) i := by
      intro i
      have := ladder_loopCoeff R'.unrelabel 1 i
      simpa [ladderFrame] using this
    refine find?_eq_some_of_unique (List.mem_finRange _) ?_ fun i _ hi => ?_
    · unfold tgtLoop
      rw [List.any_eq_true]
      refine ⟨σH (0 : Fin 12), List.mem_finRange _, ?_⟩
      rw [Bool.and_eq_true]
      refine ⟨beq_iff_eq.2 (kind_vtx_relabel (Γ := ladderRep f anti) σV σH (0 : Fin 12)), ?_⟩
      rw [bne_iff_ne]
      change R'.unrelabel.loopCoeff (0 : Fin 12) k ≠ 0
      rcases h.pk with hh | hh <;> rw [hh] <;> decide
    · unfold tgtLoop at hi
      rw [List.any_eq_true] at hi
      obtain ⟨x, -, hx⟩ := hi
      obtain ⟨e, rfl⟩ := σH.surjective x
      rw [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hx
      refine (h.all i).resolve_right fun hij => hx.2 ?_
      change R'.unrelabel.loopCoeff e i = 0
      rcases hT e ((kind_vtx_relabel (Γ := ladderRep f anti) σV σH e).symm.trans hx.1) with rfl | rfl
      · rw [hij, h.pj]
      · exact (h1j i).trans ((congrArg Neg.neg ((congrArg (R'.unrelabel.loopCoeff (0 : Fin 12))
          hij).trans h.pj)).trans neg_zero)
  · unfold plusCoeff
    change (lineMomentum R' _ _ _).plus - (lineMomentum R' _ _ _).plus = _
    rw [hmom, hmom]
    change ((R'.unrelabel.loopCoeff (0 : Fin 12) k : ℝ) *
        (if k = k then (⟨1, 0, 0⟩ : LC) else ⟨0, 0, 0⟩).plus +
      ((-R'.unrelabel.loopCoeff (8 : Fin 12) j : ℤ) : ℝ) *
        (if j = k then (⟨1, 0, 0⟩ : LC) else ⟨0, 0, 0⟩).plus + _) -
      ((R'.unrelabel.loopCoeff (0 : Fin 12) k : ℝ) * 0 +
        ((-R'.unrelabel.loopCoeff (8 : Fin 12) j : ℤ) : ℝ) * 0 + _) = _
    rw [if_pos rfl, if_neg h.ne.symm]
    dsimp only
    ring
  · unfold plusCoeff
    change (lineMomentum R' _ _ _).plus - (lineMomentum R' _ _ _).plus = _
    rw [hlg, MomSub.id_apply, MomSub.id_apply, hglu, hglu]
    change (R'.unrelabel.loopCoeff (8 : Fin 12) j : ℝ) *
      (if j = k then (⟨1, 0, 0⟩ : LC) else ⟨0, 0, 0⟩).plus -
        (R'.unrelabel.loopCoeff (8 : Fin 12) j : ℝ) * 0 = 0
    rw [if_neg h.ne.symm]
    dsimp only
    ring
  · unfold ltCoeff
    change (((lineMomentum R' _ _ _).perp 0 - (lineMomentum R' _ _ _).perp 0 : ℝ) : ℂ) = 0
    rw [hmom, hmom]
    simp
  · intro L
    refine (hmom _ L).trans ?_
    have hp : (ladderTerm σV σH K R').factorTerm.kin.q.perp = 0 := by
      refine Eq.trans ?_ hK
      change (Kin.q { K with leadingPower := K.leadingPower || true }).perp = _
      rw [Bool.or_true]
      rfl
    congr 1

end OrderTwo

end DISFact
