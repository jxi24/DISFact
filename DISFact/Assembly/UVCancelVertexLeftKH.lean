import DISFact.Assembly.UVCancelVertexLeftKG

/-!
# [R.15a.3.p3.A6.2] Step (d), part 2: the two hard maps agree at `m = 0`

The hard-cut kinematics [GE.E14m] of `t₁ ∈ approxTerm {0, 3} b` and `t₂ ∈ approxTerm {0, 3} t₀`
(`t₀ ∈ approxTerm {0} b`) coincide at vanishing free minus components: same routing, same `q`,
same solve loops, line `7` has `l_T`-coefficient `0` and the same factor-term momentum in both.
So the σ sums and the pole data of the two `hG` inputs of h5zz33 agree.
-/

open Filter Topology Polynomial

namespace DISFact

namespace GE

variable {nf : ℕ} {Γ : CutGraph nf}

/-- **[R.15a.3.p3.A6.2]** The solved momenta [GE.E14c] at vanishing free minus components depend on
the term only through the routing, `q`, the solve loops and the `l_T` coefficients of the cut lines. -/
theorem assembleD_congr_zero (t t' : Term Γ) (hr : t.route = t'.route) (hq : t.kin.q = t'.kin.q)
    (hs : solveLoops t = solveLoops t') (dir : Fin Γ.g.loops → ℤ)
    (hlt : ∀ i, ltCoeff t dir ((cutReps (Γ := Γ)).get i) = ltCoeff t' dir ((cutReps (Γ := Γ)).get i))
    (lsq : ℝ) (ℓ : LoopMomenta Γ) :
    assembleD t dir lsq ℓ 0 = assembleD t' dir lsq ℓ 0 := by
  have hc : cutLoop t = cutLoop t' := by funext j; simp only [cutLoop, hs]
  have hM : cutMat t = cutMat t' := by funext i i'; simp only [cutMat, hs, hr]
  have hF : freePart t ℓ 0 = freePart t' ℓ 0 := by funext j; simp [freePart]
  have hS : cutSolve t dir lsq ℓ 0 = cutSolve t' dir lsq ℓ 0 := by
    simp only [cutSolve, hM, hF, cutTarget, hr, hq, hlt]
  funext j
  simp [assembleD, hc, hs, hS]

/-- **[R.15a.3.p3.A6.2]** Congruence of the hard-cut kinematics [GE.E14m] at vanishing free minus
components: same data as `assembleD_congr_zero`, the same hard loop and hard cut line, equal plus
coefficients and equal factor-term momenta of the hard cut line. -/
theorem hardMap_congr_zero (t t' : Term Γ) (hr : t.route = t'.route) (hq : t.kin.q = t'.kin.q)
    (hs : solveLoops t = solveLoops t') (dir : Fin Γ.g.loops → ℤ)
    (hlt : ∀ i, ltCoeff t dir ((cutReps (Γ := Γ)).get i) = ltCoeff t' dir ((cutReps (Γ := Γ)).get i))
    {k : Fin Γ.g.loops} {i : Fin (cutReps (Γ := Γ)).length}
    (hk : t.hardPlus = some k) (hk' : t'.hardPlus = some k)
    (hi : hardCut t k = some i) (hi' : hardCut t' k = some i)
    (hα : plusCoeff t k ((cutReps (Γ := Γ)).get i) = plusCoeff t' k ((cutReps (Γ := Γ)).get i))
    (hfp : ∀ L, t.factorTerm.propMom ((cutReps (Γ := Γ)).get i) L =
      t'.factorTerm.propMom ((cutReps (Γ := Γ)).get i) L)
    (lsq : ℝ) (ℓ : LoopMomenta Γ) :
    hardMap t dir lsq ℓ 0 = hardMap t' dir lsq ℓ 0 := by
  have hA := assembleD_congr_zero t t' hr hq hs dir hlt lsq ℓ
  have hc : cutLoop t = cutLoop t' := by funext j; simp only [cutLoop, hs]
  have hM : cutMat t = cutMat t' := by funext i i'; simp only [cutMat, hs, hr]
  have hsl : cutSlope t dir lsq (assembleD t' dir lsq ℓ 0) k =
      cutSlope t' dir lsq (assembleD t' dir lsq ℓ 0) k := by
    simp only [cutSlope, hM, cutTarget, hr, hq, hlt]
  simp only [hardMap, hk, hk', hi, hi', hA, hα, hfp, hlt, hc, hs, hsl, hr]

end GE

variable {th : QCDTheory}

/-- **[R.15a.3.p3.A6.2] Step (d)(i): the hard maps of `t₁` and `t₂` agree at `m = 0`** (momenta and
Jacobian factor). In particular the σ sums `targetFactor t₁ σ (hardMap tᵢ … 0).1 0` of the two `hG`
inputs coincide, and the frame conditions of `hgood` at `m = 0` hold for `hardMap t₂`. -/
theorem vertexLeft_hardMap_zero_eq (f : Fin th.nf) {b t₀ t₁ t₂ : GE.Term (CtGraphs.vertexLeft f)}
    (hR : GE.routing (CtGraphs.vertexLeft f) = some b.route) (hl : ∀ h, b.lsub h = GE.MomSub.id _)
    (h₀ : t₀ ∈ (approxTerm {0} b).support) (h₁ : t₁ ∈ (approxTerm {0, 3} b).support)
    (h₂ : t₂ ∈ (approxTerm {0, 3} t₀).support)
    (dir : Fin (CtGraphs.vertexLeft f).g.loops → ℤ) (lsq : ℝ)
    (ℓ : LoopMomenta (CtGraphs.vertexLeft f)) :
    GE.hardMap t₁ dir lsq ℓ 0 = GE.hardMap t₂ dir lsq ℓ 0 := by
  obtain ⟨-, hc0, hc1⟩ := vertexLeft_routing_eq f hR
  have r0 := approxTerm_support_fields _ b t₀ h₀
  have r1 := approxTerm_support_fields _ b t₁ h₁
  have r2 := approxTerm_support_fields _ t₀ t₂ h₂
  have hR₀ : GE.routing (CtGraphs.vertexLeft f) = some t₀.route := by rw [r0.1]; exact hR
  have hr : t₁.route = t₂.route := by rw [r1.1, r2.1, r0.1]
  have hq : t₁.kin.q = t₂.kin.q := by rw [r1.2.2.1, r2.2.2.1, r0.2.2.1]
  have hs : GE.solveLoops t₁ = GE.solveLoops t₂ := by
    rw [GE.vertexLeft_solveLoops f t₁ (by rw [r1.1]; exact hc0) (by rw [r1.1]; exact hc1),
      GE.vertexLeft_solveLoops f t₂ (by rw [← hr, r1.1]; exact hc0) (by rw [← hr, r1.1]; exact hc1)]
  have hlt : ∀ i, GE.ltCoeff t₁ dir ((GE.cutReps (Γ := CtGraphs.vertexLeft f)).get i) =
      GE.ltCoeff t₂ dir ((GE.cutReps (Γ := CtGraphs.vertexLeft f)).get i) := fun i => by
    rw [GE.vertexLeft_cutReps_get f i, (vertexLeft_ltCoeff_hard f h₁ dir).2,
      (vertexLeft_ltCoeff_hard f h₂ dir).2]
  obtain ⟨i, hi⟩ := vertexLeft_hardCut_approx f hR hl h₁
  obtain ⟨i', hi'⟩ := vertexLeft_hardCut_approx₂ f hR hl h₀ h₂
  have hii : i' = i := by
    have hlen : (GE.cutReps (Γ := CtGraphs.vertexLeft f)).length = 1 := by
      rw [GE.vertexLeft_cutReps f]; rfl
    exact Fin.ext (by have := i.isLt; have := i'.isLt; omega)
  rw [hii] at hi'
  have hout : (CtGraphs.vertexLeft f).g.vtx 7 ∉ ({0, 3} : Finset (Fin 5)) ∧
      (CtGraphs.vertexLeft f).g.vtx ((CtGraphs.vertexLeft f).g.pair 7) ∉ ({0, 3} : Finset (Fin 5)) := by
    simp (config := {decide := true})
  have hout0 : (CtGraphs.vertexLeft f).g.vtx 7 ∉ ({0} : Finset (Fin 5)) ∧
      (CtGraphs.vertexLeft f).g.vtx ((CtGraphs.vertexLeft f).g.pair 7) ∉ ({0} : Finset (Fin 5)) := by
    simp (config := {decide := true})
  have hl1 : t₁.lsub 7 = (hardSub b.route {0, 3}).comp (GE.MomSub.id _) := by
    rw [approxTerm_support_lsub _ b t₁ h₁]
    simp only [momProj]
    rw [if_pos hout, hl 7]
  have hl2 : t₂.lsub 7 = (hardSub t₀.route {0, 3}).comp ((hardSub b.route {0}).comp (GE.MomSub.id _)) := by
    rw [approxTerm_support_lsub _ t₀ t₂ h₂]
    simp only [momProj]
    rw [if_pos hout, approxTerm_support_lsub _ b t₀ h₀]
    simp only [momProj]
    rw [if_pos hout0, hl 7]
  have hin := vertexLeft_mem_inflowLoops f b.route hc0 hc1
  have hap : ∀ L, (t₁.lsub 7).apply L = (t₂.lsub 7).apply L := fun L => by
    funext j
    rw [hl1, hl2, hardSub_comp_id_apply_of_all b.route {0, 3} hin L j, GE.MomSub.apply_comp,
      hardSub_apply, r0.1, if_pos (hin j), GE.MomSub.apply_comp, GE.MomSub.id_apply, hardSub_apply]
    split_ifs <;> rfl
  have hfp : ∀ L, t₁.factorTerm.propMom 7 L = t₂.factorTerm.propMom 7 L := fun L => by
    have hq' : t₁.factorTerm.kin.q = t₂.factorTerm.kin.q := by
      simp only [GE.Term.factorTerm, approxTerm_support_leadingPower _ _ t₁ h₁,
        approxTerm_support_leadingPower _ _ t₂ h₂, r1.2.2.1, r2.2.2.1, r0.2.2.1]
    change GE.lineMomentum t₁.route t₁.factorTerm.kin.q 7 ((t₁.lsub 7).apply L) =
      GE.lineMomentum t₂.route t₂.factorTerm.kin.q 7 ((t₂.lsub 7).apply L)
    rw [hr, hq', hap]
  refine GE.hardMap_congr_zero t₁ t₂ hr hq hs dir hlt (vertexLeft_hardPlus_approx f hR h₁)
    (vertexLeft_hardPlus_approx f hR₀ h₂) hi hi' ?_ (fun L => by rw [GE.vertexLeft_cutReps_get f i]; exact hfp L) lsq ℓ
  rw [GE.vertexLeft_cutReps_get f i, ← GE.plusCoeff_factorTerm, ← GE.plusCoeff_factorTerm t₂]
  simp only [GE.plusCoeff, hfp]

/-- **[R.15a.3.p3.A6.2] Step (d)(i), frame form:** at `m = 0` the frame momenta of `hgood`
(`vertexLeftFrameL f t₁`) are the hard-cut momenta of `t₂`, so the non-degeneracy conditions of
`hgood` at `m = 0` are conditions on `t₂`'s own hard map (the input of h5zz33 for `t₂`). -/
theorem vertexLeftFrameL_zero_eq (f : Fin th.nf) {b t₀ t₁ t₂ : GE.Term (CtGraphs.vertexLeft f)}
    (hR : GE.routing (CtGraphs.vertexLeft f) = some b.route) (hl : ∀ h, b.lsub h = GE.MomSub.id _)
    (h₀ : t₀ ∈ (approxTerm {0} b).support) (h₁ : t₁ ∈ (approxTerm {0, 3} b).support)
    (h₂ : t₂ ∈ (approxTerm {0, 3} t₀).support)
    (bb : {k // k ≠ (⟨1, by simp [FGraph.loops]⟩ : Fin (CtGraphs.vertexLeft f).g.loops)} →
      LF.Momentum) (lp tt : ℝ) :
    vertexLeftFrameL f t₁ bb lp tt 0 =
      (GE.hardMap t₂ (Pi.single ⟨1, by simp [FGraph.loops]⟩ 1) (-tt)
        (Function.update (GE.withHard ⟨1, by simp [FGraph.loops]⟩ bb lp 0) ⟨1, by simp [FGraph.loops]⟩
          ((GE.withHard ⟨1, by simp [FGraph.loops]⟩ bb lp 0 ⟨1, by simp [FGraph.loops]⟩).1, 0)) 0).1 := by
  unfold vertexLeftFrameL
  rw [vertexLeft_hardMap_zero_eq f hR hl h₀ h₁ h₂]

/-- **[R.15a.3.p3.A6.2] Step (d)(i), σ sums:** the target factors in the `hG` inputs of h5zz33 for
`t₁` (at `hardMap t₁ … 0`) and `t₂` (at `hardMap t₂ … 0`) agree. -/
theorem vertexLeft_targetFactor_hardMap_zero (f : Fin th.nf)
    {b t₀ t₁ t₂ : GE.Term (CtGraphs.vertexLeft f)}
    (hR : GE.routing (CtGraphs.vertexLeft f) = some b.route) (hl : ∀ h, b.lsub h = GE.MomSub.id _)
    (h₀ : t₀ ∈ (approxTerm {0} b).support) (h₁ : t₁ ∈ (approxTerm {0, 3} b).support)
    (h₂ : t₂ ∈ (approxTerm {0, 3} t₀).support) (t : GE.Term (CtGraphs.vertexLeft f))
    (σ : GE.Assign (CtGraphs.vertexLeft f)) (dir : Fin (CtGraphs.vertexLeft f).g.loops → ℤ)
    (lsq : ℝ) (ℓ : LoopMomenta (CtGraphs.vertexLeft f)) (v : Fin (CtGraphs.vertexLeft f).g.nV) :
    GE.targetFactor t σ (GE.hardMap t₂ dir lsq ℓ 0).1 v =
      GE.targetFactor t σ (GE.hardMap t₁ dir lsq ℓ 0).1 v := by
  rw [vertexLeft_hardMap_zero_eq f hR hl h₀ h₁ h₂]

end DISFact
