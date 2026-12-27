import DISFact.Assembly.RelabelPreint
import DISFact.Assembly.UVCancelVertexRight

/-!
# [R.15a.3.p2.v60] The vertex skeletons have one gluon line on one open chain (V6)

The finite checks `OneGluonChain` of [R.15a.3.p2.v59w] on `vertexLeftQ a f` and `vertexRightQ a f`
(gluon line `4`–`9`, representative `4`), so [R.15a.3.p2.v59x] applies to them.
-/

namespace DISFact

open GE CtGraphs

/-- **[R.15a.3.p2.v60a]** The slots of a graph whose vertices carry each species at most once. -/
theorem slots_of_nodup {nf : ℕ} {Γ : CutGraph nf} {v : Fin Γ.g.nV}
    (hn : ((hList Γ v).map Γ.g.field).Nodup) (f : FieldKind nf) :
    ((hList Γ v).filter fun h => Γ.g.field h = f).length ≤ 1 := by
  have h := List.nodup_iff_count_le_one.mp hn f
  rw [List.count_eq_length_filter, List.filter_map, List.length_map] at h
  exact (congrArg List.length (List.filter_congr fun a _ => by
    by_cases hab : Γ.g.field a = f <;> simp [hab])).le.trans h

/-- **[R.15a.3.p2.v60b]** The gluon line of `vertexLeftQ a f`. -/
theorem vertexLeftQ_oneGluonLine {nf : ℕ} (a : Bool) (f : Fin nf) :
    OneGluonLine (vertexLeftQ a f) 4 where
  inner := by
    refine eq_singleton_of_mem_iff (((List.nodup_finRange _).filter _).filter _) fun x => ?_
    refine (mem_innerGluonReps_iff x).trans ?_
    cases a <;> fin_cases x <;> simp (config := {decide := true}) [FieldKind.dual]
  tgt := by
    refine List.eq_nil_iff_forall_not_mem.2 fun x hx => ?_
    rw [mem_tgtGluonReps_iff] at hx
    revert hx
    cases a <;> fin_cases x <;> simp (config := {decide := true}) [FieldKind.dual]
  sym := by cases a <;> intro h <;> fin_cases h <;> simp [FieldKind.dual]
  fix := by intro h; fin_cases h <;> simp (config := {decide := true})

/-- **[R.15a.3.p2.v60b]** The gluon line of `vertexRightQ a f`. -/
theorem vertexRightQ_oneGluonLine {nf : ℕ} (a : Bool) (f : Fin nf) :
    OneGluonLine (vertexRightQ a f) 4 where
  inner := by
    refine eq_singleton_of_mem_iff (((List.nodup_finRange _).filter _).filter _) fun x => ?_
    refine (mem_innerGluonReps_iff x).trans ?_
    cases a <;> fin_cases x <;> simp (config := {decide := true}) [FieldKind.dual]
  tgt := by
    refine List.eq_nil_iff_forall_not_mem.2 fun x hx => ?_
    rw [mem_tgtGluonReps_iff] at hx
    revert hx
    cases a <;> fin_cases x <;> simp (config := {decide := true}) [FieldKind.dual]
  sym := by cases a <;> intro h <;> fin_cases h <;> simp [FieldKind.dual]
  fix := by intro h; fin_cases h <;> simp (config := {decide := true})

/-- **[R.15a.3.p2.v60c]** The chain vertices of `vertexLeftQ a f`. -/
theorem vertexLeftQ_chainVerts {nf : ℕ} (a : Bool) (f : Fin nf) :
    ChainVerts (Γ := vertexLeftQ a f) 4 (cond a [1, 11, 8, 6, 3] [0, 2, 5, 7, 10]) := by
  cases a <;> simp (config := {decide := true}) [ChainVerts, findField, hList, List.finRange_succ,
    List.filter, FieldKind.dual]

/-- **[R.15a.3.p2.v60c]** The chain vertices of `vertexRightQ a f`. -/
theorem vertexRightQ_chainVerts {nf : ℕ} (a : Bool) (f : Fin nf) :
    ChainVerts (Γ := vertexRightQ a f) 4 (cond a [1, 3, 11, 8, 6] [0, 5, 7, 10, 2]) := by
  cases a <;> simp (config := {decide := true}) [ChainVerts, findField, hList, List.finRange_succ,
    List.filter, FieldKind.dual]

/-- **[R.15a.3.p2.v60d]** The signs along the chain of `vertexLeftQ a f` cancel. -/
theorem vertexLeftQ_chainSg {nf : ℕ} (a : Bool) (f : Fin nf) :
    (chainSg (Γ := vertexLeftQ a f) (-1) (cond a [1, 11, 8, 6, 3] [0, 2, 5, 7, 10])).prod = 1 := by
  cases a <;> simp (config := {decide := true}) [chainSg, vSg, findField, hList,
    List.finRange_succ, List.filter, FieldKind.dual]

/-- **[R.15a.3.p2.v60d]** The signs along the chain of `vertexRightQ a f` cancel. -/
theorem vertexRightQ_chainSg {nf : ℕ} (a : Bool) (f : Fin nf) :
    (chainSg (Γ := vertexRightQ a f) (-1) (cond a [1, 3, 11, 8, 6] [0, 5, 7, 10, 2])).prod = 1 := by
  cases a <;> simp (config := {decide := true}) [chainSg, vSg, findField, hList,
    List.finRange_succ, List.filter, FieldKind.dual]

/-- **[R.15a.3.p2.v60] `vertexLeftQ a f` has one gluon line on one open chain.** -/
theorem vertexLeftQ_oneGluonChain {nf : ℕ} (a : Bool) (f : Fin nf) :
    OneGluonChain (vertexLeftQ a f) 0 4 (cond a [1, 11, 8, 6, 3] [0, 2, 5, 7, 10]) where
  line := vertexLeftQ_oneGluonLine a f
  target := by intro v; fin_cases v <;> simp (config := {decide := true})
  legs := ⟨0, 1, .refl _, rfl, rfl⟩
  start := by
    cases a
    · exact ⟨0, by simp (config := {decide := true}) [hList, List.finRange_succ, List.filter]⟩
    · exact ⟨1, by simp (config := {decide := true}) [hList, List.finRange_succ, List.filter,
        FieldKind.dual]⟩
  slots v := by
    refine ⟨?_, ?_, fun f' => slots_of_nodup ?_ f'⟩
    · fin_cases v <;> simp (config := {decide := true}) [isPdfOp]
    · fin_cases v <;> simp (config := {decide := true})
    · cases a <;> fin_cases v <;>
        simp (config := {decide := true}) [hList, List.finRange_succ, FieldKind.dual]
  colour σ h := by
    cases a <;> unfold pairColorFactor <;> fin_cases h <;> simp [FieldKind.dual] <;>
      split_ifs <;> simp_all [eq_comm]
  acyclic := by
    cases a <;> intro h <;> fin_cases h <;> simp (config := {decide := true})
      [walkQuark, nextQuark, findField, hList, List.finRange_succ, List.filter, FieldKind.dual]
  verts := vertexLeftQ_chainVerts a f
  sign := vertexLeftQ_chainSg a f
  chain k R hk := vertexLeftQ_openChain (th := ⟨nf, k.charge, k.gaugeParam⟩) a f _ rfl hk

/-- **[R.15a.3.p2.v60] `vertexRightQ a f` has one gluon line on one open chain.** -/
theorem vertexRightQ_oneGluonChain {nf : ℕ} (a : Bool) (f : Fin nf) :
    OneGluonChain (vertexRightQ a f) 0 4 (cond a [1, 3, 11, 8, 6] [0, 5, 7, 10, 2]) where
  line := vertexRightQ_oneGluonLine a f
  target := by intro v; fin_cases v <;> simp (config := {decide := true})
  legs := ⟨0, 1, .refl _, rfl, rfl⟩
  start := by
    cases a
    · exact ⟨0, by simp (config := {decide := true}) [hList, List.finRange_succ, List.filter]⟩
    · exact ⟨1, by simp (config := {decide := true}) [hList, List.finRange_succ, List.filter,
        FieldKind.dual]⟩
  slots v := by
    refine ⟨?_, ?_, fun f' => slots_of_nodup ?_ f'⟩
    · fin_cases v <;> simp (config := {decide := true}) [isPdfOp]
    · fin_cases v <;> simp (config := {decide := true})
    · cases a <;> fin_cases v <;>
        simp (config := {decide := true}) [hList, List.finRange_succ, FieldKind.dual]
  colour σ h := by
    cases a <;> unfold pairColorFactor <;> fin_cases h <;> simp [FieldKind.dual] <;>
      split_ifs <;> simp_all [eq_comm]
  acyclic := by
    cases a <;> intro h <;> fin_cases h <;> simp (config := {decide := true})
      [walkQuark, nextQuark, findField, hList, List.finRange_succ, List.filter, FieldKind.dual]
  verts := vertexRightQ_chainVerts a f
  sign := vertexRightQ_chainSg a f
  chain k R hk := vertexRightQ_openChain (th := ⟨nf, k.charge, k.gaugeParam⟩) a f _ rfl hk

end DISFact
