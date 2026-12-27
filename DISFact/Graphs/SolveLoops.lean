import DISFact.Graphs.GraphExpr

/-!
# The solve loops succeed whenever some choice does (B106 (A))

[GE.E14g] takes the first list of loops with an invertible cut matrix if the greedy list fails. Any
invertible choice of loops, in any order, is a reordering of a candidate [GE.E14g7], so the cut
matrix [GE.E14h] is singular only if every choice of loops is.
-/

namespace DISFact

namespace GE

variable {nf : ℕ} {Γ : CutGraph nf}

/-- **[GE.E14g10]** The cut matrix [GE.E14h] is the matrix [GE.E14g6] of the solve loops. -/
theorem cutMat_eq_map (t : Term Γ) :
    cutMat t = (solveMat t (solveLoops t)).map fun x : ℤ => (x : ℝ) := by
  funext i i'
  simp only [cutMat, solveMat, Matrix.map_apply]
  cases (solveLoops t)[(i' : ℕ)]? <;> simp

/-- **[GE.E14g11]** Determinant of the cut matrix, over the integers. -/
theorem det_cutMat (t : Term Γ) : (cutMat t).det = ((solveMat t (solveLoops t)).det : ℝ) := by
  rw [cutMat_eq_map, Int.cast_det]

/-- **[GE.E14g12]** If some candidate has an invertible matrix, so have the solve loops. -/
theorem det_solveMat_solveLoops_of_cand (t : Term Γ) {l : List (Fin Γ.g.loops)}
    (hl : l ∈ solveCands t) (hd : (solveMat t l).det ≠ 0) :
    (solveMat t (solveLoops t)).det ≠ 0 := by
  by_cases hg : (solveMat t (solveLoopsGreedy t)).det ≠ 0
  · rwa [solveLoops_eq_greedy t hg]
  · unfold solveLoops pickLoops
    rw [if_neg hg]
    cases h : (solveCands t).find? fun l => decide ((solveMat t l).det ≠ 0) with
    | none => exact absurd (by simpa using hd) (List.find?_eq_none.1 h l hl)
    | some l' => simpa using List.find?_some h

/-- **[GE.E14g13] The solve loops succeed whenever some choice does** (B106 (A)): if one loop per cut
line can be chosen, none the eikonal-cut loop, with an invertible coefficient matrix, then the cut
matrix [GE.E14h] is invertible. -/
theorem det_cutMat_ne_zero (t : Term Γ) (f : Fin (cutReps (Γ := Γ)).length → Fin Γ.g.loops)
    (he : ∀ i, eikCoord t.route (f i) = false)
    (hd : (Matrix.of fun i i' => t.route.loopCoeff ((cutReps (Γ := Γ)).get i) (f i')).det ≠ 0) :
    (cutMat t).det ≠ 0 := by
  classical
  rw [det_cutMat, Int.cast_ne_zero]
  have hf : Function.Injective f := by
    intro a b hab
    by_contra hne
    exact hd (Matrix.det_zero_of_column_eq hne fun i => by simp [hab])
  set l := (List.finRange Γ.g.loops).filter fun j => decide (j ∈ Finset.univ.image f) with hl
  have hnd : l.Nodup := (List.nodup_finRange _).filter _
  have hmem : ∀ j, j ∈ l ↔ ∃ i, f i = j := fun j => by simp [hl]
  have hlen : l.length = (cutReps (Γ := Γ)).length := by
    have h1 : l.toFinset = Finset.univ.image f := by ext j; simp [hmem]
    rw [← List.toFinset_card_of_nodup hnd, h1, Finset.card_image_of_injective _ hf]
    simp
  have hsub : List.Sublist l ((List.finRange Γ.g.loops).filter fun j => !eikCoord t.route j) := by
    have : l = ((List.finRange Γ.g.loops).filter fun j => !eikCoord t.route j).filter
        fun j => decide (j ∈ Finset.univ.image f) := by
      rw [List.filter_filter, hl]
      refine List.filter_congr fun j _ => ?_
      by_cases hj : j ∈ Finset.univ.image f
      · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hj
        simp [he i]
      · simp [hj]
    rw [this]
    exact List.filter_sublist
  refine det_solveMat_solveLoops_of_cand t (List.mem_sublistsLen.2 ⟨hsub, hlen⟩) ?_
  -- `f` is a reordering of `l`
  have hidx : ∀ i, l.idxOf (f i) < (cutReps (Γ := Γ)).length := fun i =>
    hlen ▸ List.idxOf_lt_length_iff.2 ((hmem _).2 ⟨i, rfl⟩)
  have hinj : Function.Injective fun i => (⟨l.idxOf (f i), hidx i⟩ :
      Fin (cutReps (Γ := Γ)).length) := by
    intro a b hab
    have h := congrArg Fin.val hab
    simp only at h
    exact hf ((List.idxOf_inj ((hmem _).2 ⟨a, rfl⟩)).1 h)
  let σ : Equiv.Perm (Fin (cutReps (Γ := Γ)).length) :=
    Equiv.ofBijective _ (Finite.injective_iff_bijective.1 hinj)
  have hσ : (Matrix.of fun i i' => t.route.loopCoeff ((cutReps (Γ := Γ)).get i) (f i')) =
      (solveMat t l).submatrix id σ := by
    funext i i'
    have hget : l[l.idxOf (f i')]? = some (f i') := by
      rw [List.getElem?_eq_getElem (hlen.symm ▸ hidx i'), List.getElem_idxOf]
    change _ = solveMat t l i ⟨l.idxOf (f i'), hidx i'⟩
    simp only [solveMat, hget, Matrix.of_apply]
  intro h0
  apply hd
  rw [hσ, Matrix.det_permute', h0, mul_zero]

end GE

end DISFact
