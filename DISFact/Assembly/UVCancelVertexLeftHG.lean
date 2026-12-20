import DISFact.Assembly.UVCancelVertexLeftNum

/-!
# R.15a.3.p3 (k = 2): the A5 integrand hypotheses `hG`, `hdeg` per factor term

[R.15a.3.p3.h5zz47] `S₁` of [R.15a.3.p3.h5zz19] lives on `t₁.factorTerm`, `S₂` on `t₂.factorTerm`.
Instead of identifying the two hard maps, [R.15a.3.p3.h5zz33] is applied to each term separately:
with the gluon coefficient `c = c₀ / den(p₄)` and line `5` unshifted, `S₁` (resp. `S₂`) is
`P(m) / (den p₂ · den p₄)`, `n = 2` (`P` constant for `S₁`).
-/

namespace DISFact

open Polynomial

/-- **[R.15a.3.p3.h5zz47]** The Feynman denominators of `S₁`, `S₂` that depend on the free minus
component: lines `2` (`3 → 1`) and `4` (the gluon). Line `5` (`1 → 4`) has both ends outside
`A = {0, 3}` and carries the inflow loop `1`, so it sees `l̂` (slope `0`, `hx` of [R.15a.3.p3.h5zz33]
fails for it); its denominator is a constant factor. -/
def vertexLeftDenLines {th : QCDTheory} (f : Fin th.nf) : Fin 2 → Fin (CtGraphs.vertexLeft f).g.nH :=
  ![2, 4]

/-- **[R.15a.3.p3.h5zz47]** A line with free slope `0` has the same squared momentum at every point
of the hard-cut fibre ([R.15a.3.p3.h5zz43]). -/
theorem sqD_hardMap_of_freeSlope_zero {nf : ℕ} {Γ : CutGraph nf} (t : GE.Term Γ)
    [Unique (GE.FreeLoop t)] (dir : Fin Γ.g.loops → ℤ) (lsq : ℝ) (ℓ : LoopMomenta Γ) (e : Bool)
    {k : Fin Γ.g.loops} {i : Fin (GE.cutReps (Γ := Γ)).length} (hk : t.hardPlus = some k)
    (hi : GE.hardCut t k = some i)
    (hfree : ∀ (i : Fin (GE.cutReps (Γ := Γ)).length) (j : Fin Γ.g.loops), GE.cutLoop t j = false →
      t.route.loopCoeff ((GE.cutReps (Γ := Γ)).get i) j = 0)
    (hlsub : ∀ j', GE.cutLoop t j' = false →
      ∑ j, (t.route.loopCoeff ((GE.cutReps (Γ := Γ)).get i) j : ℝ) *
        (t.lsub ((GE.cutReps (Γ := Γ)).get i) j j').minus = 0)
    (h : Fin Γ.g.nH) (hs : GE.freeSlope t h (default : GE.FreeLoop t).1 = 0) (m : GE.FreeLoop t → ℝ) :
    GE.sqD t ⟨dir, (GE.hardMap t dir lsq ℓ m).1, lsq, e⟩ h =
      GE.sqD t ⟨dir, (GE.hardMap t dir lsq ℓ 0).1, lsq, e⟩ h := by
  have hp : t.propMom h (GE.hardMap t dir lsq ℓ m).1 = t.propMom h (GE.hardMap t dir lsq ℓ 0).1 := by
    rw [GE.propMom_hardMap_minusShift t dir lsq ℓ hk hi hfree hlsub m h, hs, LC.minusShift_mul_zero]
  simp only [GE.sqD, hp]

/-- **[R.15a.3.p3.h5zz47]** With the slopes of lines `5`, `7` zero, `N₁` is constant in `m`. -/
theorem vertexLeftN1_eval_const (q d : ℂ) (k P p2 p5 p7 : LC) (ab : ℂ × ℂ) (x : ℝ) :
    (vertexLeftN1 q d k P p2 p5 p7 0 0 ab).eval (x : ℂ) =
      (vertexLeftN1 q d k P p2 p5 p7 0 0 ab).eval ((0 : ℝ) : ℂ) := by
  simp only [vertexLeftN1, eval_mul, eval_add, eval_sub, eval_C, lcTr4Poly_eval, lcTr6Poly_eval,
    mul_zero]

/-- **[R.15a.3.p3.h5zz47] `hG` for `S₁`** ([R.15a.3.p3.h5zz33] with [R.15a.3.p3.h5zz44], `n = 2`):
with the gluon coefficient `c₀ / den(p₄)` and the slopes of lines `5`, `7` zero, `S₁` at the hard-cut
kinematics is a constant over `den(p₂) den(p₄)`. -/
theorem vertexLeftS1_hG {th : QCDTheory} (f : Fin th.nf) (t : GE.Term (CtGraphs.vertexLeft f))
    [Unique (GE.FreeLoop t)] (dir : Fin (CtGraphs.vertexLeft f).g.loops → ℤ) (lsq : ℝ)
    (ℓ : LoopMomenta (CtGraphs.vertexLeft f)) (e : Bool) {k₀ : Fin (CtGraphs.vertexLeft f).g.loops}
    {i : Fin (GE.cutReps (Γ := CtGraphs.vertexLeft f)).length} (hk : t.hardPlus = some k₀)
    (hi : GE.hardCut t k₀ = some i)
    (hfree : ∀ (i : Fin (GE.cutReps (Γ := CtGraphs.vertexLeft f)).length)
      (j : Fin (CtGraphs.vertexLeft f).g.loops), GE.cutLoop t j = false →
      t.route.loopCoeff ((GE.cutReps (Γ := CtGraphs.vertexLeft f)).get i) j = 0)
    (hlsub : ∀ j', GE.cutLoop t j' = false →
      ∑ j, (t.route.loopCoeff ((GE.cutReps (Γ := CtGraphs.vertexLeft f)).get i) j : ℝ) *
        (t.lsub ((GE.cutReps (Γ := CtGraphs.vertexLeft f)).get i) j j').minus = 0)
    (hs5 : GE.freeSlope t 5 (default : GE.FreeLoop t).1 = 0)
    (hs7 : GE.freeSlope t 7 (default : GE.FreeLoop t).1 = 0)
    (η : ℝ) (d c₀ : ℂ) (k : LC) (ab : ℂ × ℂ) (m : GE.FreeLoop t → ℝ) :
    vertexLeftS1 f t ⟨dir, (GE.hardMap t dir lsq ℓ m).1, lsq, e⟩ η d
        (c₀ * (Model.SM.feynmanDenom true
          (GE.sqD t ⟨dir, (GE.hardMap t dir lsq ℓ m).1, lsq, e⟩ 4) η)⁻¹) k ab =
      (C (c₀ * (Model.SM.feynmanDenom true
          (GE.sqD t ⟨dir, (GE.hardMap t dir lsq ℓ 0).1, lsq, e⟩ 5) η)⁻¹ *
        (vertexLeftN1 (t.kin.charge f) d k t.kin.projectorP
          (t.propMom 2 (GE.hardMap t dir lsq ℓ 0).1) (t.propMom 5 (GE.hardMap t dir lsq ℓ 0).1)
          (t.propMom 7 (GE.hardMap t dir lsq ℓ 0).1) 0 0 ab).eval ((0 : ℝ) : ℂ))).eval
          ((m default : ℝ) : ℂ) /
        ∏ j, Model.SM.feynmanDenom true
          (GE.sqD t ⟨dir, (GE.hardMap t dir lsq ℓ m).1, lsq, e⟩ (vertexLeftDenLines f j)) η := by
  rw [vertexLeftS1_hardMap f t dir lsq ℓ hk hi hfree hlsub m _ rfl, hs5, hs7,
    vertexLeftN1_eval_const,
    sqD_hardMap_of_freeSlope_zero t dir lsq ℓ e hk hi hfree hlsub 5 hs5 m]
  simp only [Fin.prod_univ_two, vertexLeftDenLines, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons, eval_C, div_eq_mul_inv, mul_inv]
  ring

/-- **[R.15a.3.p3.h5zz47] `hdeg` for `S₁`** (`n = 2`): a constant numerator. -/
theorem vertexLeftS1_hdeg (a : ℂ) : (C a).natDegree + 1 ≤ 2 := by
  rw [natDegree_C]; omega

/-- **[R.15a.3.p3.h5zz47] `hG` for `S₂`** ([R.15a.3.p3.h5zz33] with [R.15a.3.p3.h5zz45], `n = 2`):
as `vertexLeftS1_hG`, numerator `C (c₀ / den(p₅)) · N₂` (`N₂`'s `λ` reads `H.lsq`, `H.dir` only). -/
theorem vertexLeftS2_hG {th : QCDTheory} (f : Fin th.nf) (t : GE.Term (CtGraphs.vertexLeft f))
    [Unique (GE.FreeLoop t)] (dir : Fin (CtGraphs.vertexLeft f).g.loops → ℤ) (lsq : ℝ)
    (ℓ : LoopMomenta (CtGraphs.vertexLeft f)) {k₀ : Fin (CtGraphs.vertexLeft f).g.loops}
    {i : Fin (GE.cutReps (Γ := CtGraphs.vertexLeft f)).length} (hk : t.hardPlus = some k₀)
    (hi : GE.hardCut t k₀ = some i)
    (hfree : ∀ (i : Fin (GE.cutReps (Γ := CtGraphs.vertexLeft f)).length)
      (j : Fin (CtGraphs.vertexLeft f).g.loops), GE.cutLoop t j = false →
      t.route.loopCoeff ((GE.cutReps (Γ := CtGraphs.vertexLeft f)).get i) j = 0)
    (hlsub : ∀ j', GE.cutLoop t j' = false →
      ∑ j, (t.route.loopCoeff ((GE.cutReps (Γ := CtGraphs.vertexLeft f)).get i) j : ℝ) *
        (t.lsub ((GE.cutReps (Γ := CtGraphs.vertexLeft f)).get i) j j').minus = 0)
    (hs5 : GE.freeSlope t 5 (default : GE.FreeLoop t).1 = 0)
    (hs7 : GE.freeSlope t 7 (default : GE.FreeLoop t).1 = 0)
    (η : ℝ) (d c₀ : ℂ) (k : LC) (ab : ℂ × ℂ) (hins : ∀ h, t.ins h = 1)
    (h5 : GE.ltCoeff t dir 5 = 0) (h7 : GE.ltCoeff t dir 7 = 0) (m : GE.FreeLoop t → ℝ) :
    vertexLeftS2 f t ⟨dir, (GE.hardMap t dir lsq ℓ m).1, lsq, false⟩ η d
        (c₀ * (Model.SM.feynmanDenom true
          (GE.sqD t ⟨dir, (GE.hardMap t dir lsq ℓ m).1, lsq, false⟩ 4) η)⁻¹) k ab =
      (C (c₀ * (Model.SM.feynmanDenom true
          (GE.sqD t ⟨dir, (GE.hardMap t dir lsq ℓ 0).1, lsq, false⟩ 5) η)⁻¹) *
        vertexLeftN2 (t.kin.charge f) d
          ((lsq : ℂ) * (GE.ltCoeff t dir 4 * GE.ltCoeff t dir 2 / (d - 2))) k t.kin.projectorP
          (t.propMom 2 (GE.hardMap t dir lsq ℓ 0).1) (t.propMom 5 (GE.hardMap t dir lsq ℓ 0).1)
          (t.propMom 7 (GE.hardMap t dir lsq ℓ 0).1)
          (GE.freeSlope t 2 (default : GE.FreeLoop t).1) 0 0 ab).eval ((m default : ℝ) : ℂ) /
        ∏ j, Model.SM.feynmanDenom true
          (GE.sqD t ⟨dir, (GE.hardMap t dir lsq ℓ m).1, lsq, false⟩ (vertexLeftDenLines f j)) η := by
  rw [vertexLeftS2_hardMap f t dir lsq ℓ hk hi hfree hlsub m
    ⟨dir, (GE.hardMap t dir lsq ℓ m).1, lsq, false⟩ rfl rfl η d
    (c₀ * (Model.SM.feynmanDenom true
      (GE.sqD t ⟨dir, (GE.hardMap t dir lsq ℓ m).1, lsq, false⟩ 4) η)⁻¹) k ab hins h5 h7, hs5, hs7,
    sqD_hardMap_of_freeSlope_zero t dir lsq ℓ false hk hi hfree hlsub 5 hs5 m]
  simp only [Fin.prod_univ_two, vertexLeftDenLines, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons, eval_mul, eval_C, div_eq_mul_inv, mul_inv]
  ring

end DISFact
