import DISFact.Assembly.RouteEval

/-!
# [R.15a.3.p2.v56] The evaluator core at the cut data in the old variables `(l⁺, l_T)`

Archived 2026-12-23 (B99 A-4d): [GE.E30b] no longer uses `assembleD`, `cutJac`, `hardMap`. The forms of
[R.15a.3.p2.v56b], [R.15a.3.p2.v56d], [R.15a.3.p2.v56e] for the old maps are kept here with suffix `Plus`; the live ones are in
`RelabelTermEval.lean` and `RouteEval.lean`.
-/

namespace DISFact.GE

section Core

variable {nf : ℕ}
variable {G : CutGraph nf} {n : ℕ}

/-- **[R.15a.3.p2.v56b]** [GE.E14c] for given cut lines `g` and solve loops `S`. -/
noncomputable def coreAssemblePlus (t : Term G) (g : Fin n → Fin G.g.nH) (S : List (Fin G.g.loops))
    (dir : Fin G.g.loops → ℤ) (lsq : ℝ) (ℓ : LoopMomenta G)
    (m : {j : Fin G.g.loops // S.contains j = false} → ℝ) : FullLoop G :=
  let L0 : FullLoop G := fun j =>
    ⟨(ℓ j).1, if h : S.contains j = true then 0 else m ⟨j, by simpa using h⟩, (ℓ j).2⟩
  fun j => ⟨(ℓ j).1,
    if h : S.contains j = true then
      (if hi : S.idxOf j < n then
        Matrix.mulVec (coreMat t g S)⁻¹ (fun i => cutTarget t dir lsq L0 (g i) -
          (lineMomentum t.route t.kin.q (g i) L0).minus) ⟨_, hi⟩ else 0)
    else m ⟨j, by simpa using h⟩, (ℓ j).2⟩

/-- **[R.15a.3.p2.v56d]** [GE.E14a] for given cut lines `g` and solve loops `S`. -/
noncomputable def coreJacPlus (t : Term G) (g : Fin n → Fin G.g.nH) (S : List (Fin G.g.loops))
    (ℓ : LoopMomenta G) : ℝ :=
  (∏ i, if t.hardPlus.bind (coreHardCut t g) = some i then 1 else LF.cutFactor
      (lineMomentum t.route t.kin.q (g i) (fullOf ℓ 0)).plus) * |(coreMat t g S).det|⁻¹

/-- **[R.15a.3.p2.v56e]** [GE.E14m] for given cut lines `g` and solve loops `S`. -/
noncomputable def coreHardMapPlus (t : Term G) (g : Fin n → Fin G.g.nH) (S : List (Fin G.g.loops))
    (dir : Fin G.g.loops → ℤ) (lsq : ℝ) (ℓ : LoopMomenta G)
    (m : {j : Fin G.g.loops // S.contains j = false} → ℝ) : FullLoop G × ℝ :=
  let L := coreAssemblePlus t g S dir lsq ℓ m
  match t.hardPlus with
  | none => (L, 1)
  | some k =>
    match coreHardCut t g k with
    | none => (L, 0)
    | some i =>
      let h := g i
      let L0 : FullLoop G := Function.update L k ⟨0, (L k).minus, (L k).perp⟩
      let p0 := t.factorTerm.propMom h L0
      let α := plusCoeff t k h
      let khat : ℝ :=
        ((‖p0.perp‖ ^ 2 - (ltCoeff t dir h).re ^ 2 * lsq) / (2 * p0.minus) - p0.plus) / α
      let slope : ℝ :=
        if S.contains k then
          (if hi : S.idxOf k < n then
            Matrix.mulVec (coreMat t g S)⁻¹ (fun i =>
              (cutTarget t dir lsq L (g i) / (lineMomentum t.route t.kin.q (g i) L).plus) *
                (-(t.route.loopCoeff (g i) k : ℝ))) ⟨_, hi⟩ else 0)
        else 0
      (Function.update L k ⟨khat, (L k).minus, (L k).perp⟩,
        |(t.route.loopCoeff h k : ℝ)| * Real.pi * (if 0 < p0.minus then 1 else 0) * |slope| /
          (|α| * |p0.minus|))

/-- **[R.15a.3.p2.v56g1]** [GE.E14c] is [R.15a.3.p2.v56b] at the cut data of the term. -/
theorem assembleD_eq_core (t : Term G) (dir : Fin G.g.loops → ℤ) (lsq : ℝ) (ℓ : LoopMomenta G)
    (m : FreeLoop t → ℝ) : assembleD t dir lsq ℓ m =
      coreAssemblePlus t (cutReps (Γ := G)).get (solveLoops t) dir lsq ℓ m := by
  unfold assembleD coreAssemblePlus cutSolve
  rw [cutMat_eq_core]
  rfl

/-- **[R.15a.3.p2.v56g3]** [GE.E14a] is [R.15a.3.p2.v56d] at the cut data of the term. -/
theorem cutJac_eq_core (t : Term G) (ℓ : LoopMomenta G) :
    cutJac t ℓ = coreJacPlus t (cutReps (Γ := G)).get (solveLoops t) ℓ := by
  unfold cutJac coreJacPlus hardCutOf
  rw [cutMat_eq_core, show hardCut t = coreHardCut t (cutReps (Γ := G)).get from
    funext (hardCut_eq_core t)]

/-- **[R.15a.3.p2.v56g4]** [GE.E14m] is [R.15a.3.p2.v56e] at the cut data of the term. -/
theorem hardMap_eq_core (t : Term G) (dir : Fin G.g.loops → ℤ) (lsq : ℝ) (ℓ : LoopMomenta G)
    (m : FreeLoop t → ℝ) : hardMap t dir lsq ℓ m =
      coreHardMapPlus t (cutReps (Γ := G)).get (solveLoops t) dir lsq ℓ m := by
  unfold hardMap coreHardMapPlus
  rw [assembleD_eq_core]
  cases t.hardPlus with
  | none => rfl
  | some k =>
    dsimp only
    rw [hardCut_eq_core]
    cases coreHardCut t (cutReps (Γ := G)).get k with
    | none => rfl
    | some i =>
      unfold cutSlope
      rw [cutMat_eq_core]
      rfl

end Core

section Flip

variable {nf : ℕ} {Γ : CutGraph nf} {R R' : MomentumRouting Γ} (L : LoopFlip R R') {t : Term Γ} (ht : t.route = R)
include ht

/-- **[R.15a.3.p2.v77e]** The on-shell minus target [GE.E28] of a cut line transports. -/
theorem LoopFlip.cutTarget_term (dir : Fin Γ.g.loops → ℤ) (lsq : ℝ) (ℓ : FullLoop Γ) (h : Fin Γ.g.nH) :
    cutTarget (L.term t) dir lsq ℓ h = cutTarget t (L.dirOf dir) lsq (L.mom ℓ) h := by
  have h1 : lineMomentum (L.term t).route (L.term t).kin.q h ℓ =
      lineMomentum t.route t.kin.q h (L.mom ℓ) := by
    subst ht; exact L.lineMomentum_eq _ _ _
  simp only [cutTarget, h1, L.ltCoeff_term ht]

end Flip

end DISFact.GE
