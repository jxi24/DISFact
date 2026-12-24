import DISFact.Assembly.UVCatEarsN1EtaPoint
import DISFact.Assembly.UVCatEarsN1TargetRouting

/-!
# [R.15a.3.E.h2y22] The frame hypotheses of [R.15a.3.E.h2y20d] at N1

On every labelling and every routing of `catEarsVertexLeftFG`, `catEarsVertexRightFG`, at the loop `u` of a
`uvSub` entry [GE.19a]: no cut loops, cut Jacobian `1`, and `u` is the only virtual loop. What is left of
[R.15a.3.E.h2y20d] is the loop form of the pre-integrand and the integrability of the blob.
-/

namespace DISFact.CtGraphs

open DISFact.GE

variable {nf : ℕ}

/-- **[R.15a.3.E.h2y22a]** Without cut lines there are no cut loops. -/
theorem cutLoop_eq_false_of_noCut {Γ : CutGraph nf} (t : Term Γ) (hc : cutReps (Γ := Γ) = [])
    (j : Fin Γ.g.loops) : cutLoop t j = false := by
  have hs : solveLoops t = [] := by simp [solveLoops_of_noCut _ hc]
  simp [cutLoop, hs]

/-- **[R.15a.3.E.h2y22a]** Without cut lines the cut Jacobian [GE.E15m5] is `1`. -/
theorem cutJacMinus_eq_one_of_noCut {Γ : CutGraph nf} (t : Term Γ) (hc : cutReps (Γ := Γ) = [])
    (ℓ : LoopMomenta Γ) : cutJacMinus t ℓ = 1 := by
  haveI : IsEmpty (Fin (cutReps (Γ := Γ)).length) := by rw [hc, List.length_nil]; infer_instance
  simp [cutJacMinus, Matrix.det_isEmpty]

/-- **[R.15a.3.E.h2y22b] The only virtual loop:** if every line is in the span of two target legs
`h0`, `h2` and one more line `c`, and no target half-edge depends on the loop `u`, then every other loop
passes the target. -/
theorem virtFree_base_eq_decide {Γ : CutGraph nf} (k : Kin nf) (R : MomentumRouting Γ)
    (u : Fin Γ.g.loops) (h0 h2 : Fin Γ.g.nH) (c : Fin Γ.g.loops → ℤ)
    (t0 : Γ.g.kind (Γ.g.vtx h0) = .target) (t2 : Γ.g.kind (Γ.g.vtx h2) = .target)
    (hspan : ∀ h, ∃ x y z : ℤ, ∀ i,
      R.loopCoeff h i = x * R.loopCoeff h0 i + y * R.loopCoeff h2 i + z * c i)
    (hu : ∀ e, Γ.g.kind (Γ.g.vtx e) = .target → R.loopCoeff e u = 0)
    (he : ∀ h, Γ.g.field h ≠ .eikonal) (j : FreeLoop (Term.base k R)) :
    virtFree (Term.base k R) j = decide (j.1 = u) := by
  have heik : eikCoord (Term.base k R).route j.1 = false := by
    have := he ((Term.base k R).route.coord j.1)
    simp [eikCoord, this]
  have hR : (Term.base k R).route = R := rfl
  by_cases hj : j.1 = u
  · have ht : tgtLoop (Term.base k R) j.1 = false := by
      rw [tgtLoop, List.any_eq_false]
      intro e _ h
      simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, hR, hj] at h
      exact h.2 (hu e h.1)
    rw [virtFree, ht, heik]
    simp [hj]
  · have hne : R.loopCoeff h0 j.1 ≠ 0 ∨ R.loopCoeff h2 j.1 ≠ 0 := by
      by_contra hcon
      simp only [not_or, not_not] at hcon
      obtain ⟨x, y, z, e⟩ := hspan (R.coord u)
      obtain ⟨x', y', z', e'⟩ := hspan (R.coord j.1)
      have a1 := e u
      have a2 := e' u
      have a3 := e' j.1
      rw [R.coord_loop, hu _ t0, hu _ t2] at a1 a2
      rw [R.coord_loop, hcon.1, hcon.2] at a3
      simp only [Pi.single_eq_same, mul_zero, zero_add] at a1 a3
      rw [Pi.single_eq_of_ne (fun h => hj h.symm)] at a2
      simp only [mul_zero, zero_add] at a2
      rcases mul_eq_zero.1 a2.symm with hz | hz
      · rw [hz, zero_mul] at a3
        exact one_ne_zero a3
      · rw [hz, mul_zero] at a1
        exact one_ne_zero a1
    have ht : tgtLoop (Term.base k R) j.1 = true := by
      rcases hne with h | h
      · exact List.any_eq_true.2 ⟨h0, List.mem_finRange _, by simp [hR, t0, h]⟩
      · exact List.any_eq_true.2 ⟨h2, List.mem_finRange _, by simp [hR, t2, h]⟩
    simp [virtFree, ht, hj]

/-- **[R.15a.3.E.h2y22c]** `catEarsVertexLeftFG` has no cut line. -/
theorem cutReps_catEarsVertexLeftFG (f g : Fin nf) : cutReps (Γ := catEarsVertexLeftFG f g) = [] := by
  rw [cutReps, List.filter_eq_nil_iff]
  intro h _
  fin_cases h <;> simp [Canon.isCut]

/-- **[R.15a.3.E.h2y22c]** `catEarsVertexRightFG` has no cut line. -/
theorem cutReps_catEarsVertexRightFG (f g : Fin nf) :
    cutReps (Γ := catEarsVertexRightFG f g) = [] := by
  rw [cutReps, List.filter_eq_nil_iff]
  intro h _
  fin_cases h <;> simp [Canon.isCut]

/-- **[R.15a.3.E.h2y22d] N1, left vertex:** on every labelling and routing, a loop on which no target
half-edge depends is the only virtual loop. -/
theorem n1L_virtFree (f g : Fin nf) (σV : Equiv.Perm (Fin (catEarsVertexLeftFG f g).g.nV))
    (σH : Equiv.Perm (Fin (catEarsVertexLeftFG f g).g.nH)) (k : Kin nf)
    (R : MomentumRouting ((catEarsVertexLeftFG f g).relabel σV σH))
    (u : Fin ((catEarsVertexLeftFG f g).relabel σV σH).g.loops)
    (hu : ∀ e, ((catEarsVertexLeftFG f g).relabel σV σH).g.kind
      (((catEarsVertexLeftFG f g).relabel σV σH).g.vtx e) = .target → R.loopCoeff e u = 0)
    (j : FreeLoop (Term.base k R)) : virtFree (Term.base k R) j = decide (j.1 = u) := by
  obtain ⟨-, -, -, hall⟩ := n1L_legRouting f g R.unrelabel
  refine virtFree_base_eq_decide k R u (σH 0) (σH 2) (R.loopCoeff (σH 10)) ?_ ?_ (fun h => ?_) hu
    (fun h => ?_) j
  · simp [CutGraph.relabel]
  · simp [CutGraph.relabel]
  · obtain ⟨h', rfl⟩ := σH.surjective h
    exact hall h'
  · obtain ⟨h', rfl⟩ := σH.surjective h
    have : ∀ h : Fin 14, (catEarsVertexLeftFG f g).g.field h ≠ .eikonal := fun h => by
      fin_cases h <;> simp
    simpa [CutGraph.relabel] using this h'

/-- **[R.15a.3.E.h2y22d] N1, right vertex** (as [R.15a.3.E.h2y22d] `n1L_virtFree`). -/
theorem n1R_virtFree (f g : Fin nf) (σV : Equiv.Perm (Fin (catEarsVertexRightFG f g).g.nV))
    (σH : Equiv.Perm (Fin (catEarsVertexRightFG f g).g.nH)) (k : Kin nf)
    (R : MomentumRouting ((catEarsVertexRightFG f g).relabel σV σH))
    (u : Fin ((catEarsVertexRightFG f g).relabel σV σH).g.loops)
    (hu : ∀ e, ((catEarsVertexRightFG f g).relabel σV σH).g.kind
      (((catEarsVertexRightFG f g).relabel σV σH).g.vtx e) = .target → R.loopCoeff e u = 0)
    (j : FreeLoop (Term.base k R)) : virtFree (Term.base k R) j = decide (j.1 = u) := by
  obtain ⟨-, -, -, hall⟩ := n1R_legRouting f g R.unrelabel
  refine virtFree_base_eq_decide k R u (σH 0) (σH 2) (R.loopCoeff (σH 10)) ?_ ?_ (fun h => ?_) hu
    (fun h => ?_) j
  · simp [CutGraph.relabel]
  · simp [CutGraph.relabel]
  · obtain ⟨h', rfl⟩ := σH.surjective h
    exact hall h'
  · obtain ⟨h', rfl⟩ := σH.surjective h
    have : ∀ h : Fin 14, (catEarsVertexRightFG f g).g.field h ≠ .eikonal := fun h => by
      fin_cases h <;> simp
    simpa [CutGraph.relabel] using this h'

end DISFact.CtGraphs
