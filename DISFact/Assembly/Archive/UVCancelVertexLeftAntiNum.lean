import DISFact.Assembly.Archive.UVPlusValues
import DISFact.Assembly.UVCancelVertexLeftAntiS2
import DISFact.Assembly.Archive.UVCancelVertexLeftHG

/-!
# [R.15a.3.p3] `S₁`, `S₂` of the antiquark graph at the hard-cut kinematics (B62, route (Q))

[R.15a.3.p3.h5zz44] and [R.15a.3.p3.h5zz45] on `vertexLeftQ true f`, from the Lean `ζ = +1` forms
(`antiVertexLeftS1_eq_form`, `antiVertexLeftS2_eq_form`): the numerators are `vertexLeftN1`,
`vertexLeftN2` at `(p₂, p₅, p₇) = (−p₆, −p₈, p₇)` with the slopes of the flipped lines negated.

**Archived 2026-12-23** (B99 A-4d): only about the old values in `(l⁺, l_T)` (`uvBarInputPlus` [R.15a.3.p2.v88b]), no longer the evaluator's.
-/

namespace DISFact

open Polynomial

variable {th : QCDTheory}

/-- **[R.15a.3.p3.q3]** Negation commutes with the minus shift (the shift negated). -/
theorem GE.lcNeg_minusShift_mul (p : LC) (m s : ℝ) :
    GE.lcNeg (p.minusShift (m * s)) = (GE.lcNeg p).minusShift (m * -s) := by
  simp only [GE.lcNeg, LC.minusShift, mul_neg, neg_add_rev]
  congr 1
  ring

/-- **[R.15a.3.p3.h5zz44]** [R.15a.3.p3.h5zz44] on the antiquark graph `vertexLeftQ true f`:
`S₁ = c · N₁(m) / (den p₈ · den p₆)` with `N₁` at `(p₂, p₅, p₇) = (−p₆, −p₈, p₇)`, slopes `(−s₈, s₇)`. -/
theorem antiVertexLeftS1_hardMap (f : Fin th.nf) (t : GE.Term (CtGraphs.vertexLeftQ true f))
    [Unique (GE.FreeLoop t)] (dir : Fin (CtGraphs.vertexLeftQ true f).g.loops → ℤ) (lsq : ℝ)
    (ℓ : LoopMomenta (CtGraphs.vertexLeftQ true f)) {k₀ : Fin (CtGraphs.vertexLeftQ true f).g.loops}
    {i : Fin (GE.cutReps (Γ := CtGraphs.vertexLeftQ true f)).length} (hk : t.hardPlus = some k₀)
    (hi : GE.hardCut t k₀ = some i)
    (hfree : ∀ (i : Fin (GE.cutReps (Γ := CtGraphs.vertexLeftQ true f)).length)
      (j : Fin (CtGraphs.vertexLeftQ true f).g.loops), GE.cutLoop t j = false →
      t.route.loopCoeff ((GE.cutReps (Γ := CtGraphs.vertexLeftQ true f)).get i) j = 0)
    (hlsub : ∀ j', GE.cutLoop t j' = false →
      ∑ j, (t.route.loopCoeff ((GE.cutReps (Γ := CtGraphs.vertexLeftQ true f)).get i) j : ℝ) *
        (t.lsub ((GE.cutReps (Γ := CtGraphs.vertexLeftQ true f)).get i) j j').minus = 0)
    (m : GE.FreeLoop t → ℝ) (H : GE.HardSplit (CtGraphs.vertexLeftQ true f))
    (hH : H.loops = (GE.hardMap t dir lsq ℓ m).1) (η : ℝ) (d c : ℂ) (k : LC) (ab : ℂ × ℂ) :
    antiVertexLeftS1 f t H η d c k ab =
      c * (vertexLeftN1 (t.kin.charge f) d k t.kin.projectorP
          (GE.lcNeg (t.propMom 6 (GE.hardMap t dir lsq ℓ 0).1))
          (GE.lcNeg (t.propMom 8 (GE.hardMap t dir lsq ℓ 0).1))
          (t.propMom 7 (GE.hardMap t dir lsq ℓ 0).1)
          (-GE.freeSlope t 8 (default : GE.FreeLoop t).1)
          (GE.freeSlope t 7 (default : GE.FreeLoop t).1) ab).eval ((m default : ℝ) : ℂ) *
        ((Model.SM.feynmanDenom true (GE.sqD t H 8) η)⁻¹ *
          (Model.SM.feynmanDenom true (GE.sqD t H 6) η)⁻¹) := by
  have e := fun h => GE.propMom_hardMap_minusShift t dir lsq ℓ hk hi hfree hlsub m h
  rw [antiVertexLeftS1_eq_form, hH, e 6, e 7, e 8, GE.lcNeg_minusShift_mul,
    GE.lcNeg_minusShift_mul, vertexLeftS1Form, LC.dot_wilsonDir_left]
  simp only [vertexLeftN1, eval_mul, eval_add, eval_sub, eval_C, lcTr4Poly_eval, lcTr6Poly_eval,
    LC.minusShift_mul_zero]
  simp only [LC.minusShift]
  ring

/-- **[R.15a.3.p3.h5zz45]** [R.15a.3.p3.h5zz45] on the antiquark graph `vertexLeftQ true f`:
`S₂ = c · N₂(m) / (den p₈ · den p₆)` with `N₂` at `(p₂, p₅, p₇) = (−p₆, −p₈, p₇)`, slopes
`(−s₆, −s₈, s₇)`, `λ = l_reg² · ltCoeff 4 · (−ltCoeff 6) / (d − 2)`. -/
theorem antiVertexLeftS2_hardMap (f : Fin th.nf) (t : GE.Term (CtGraphs.vertexLeftQ true f))
    [Unique (GE.FreeLoop t)] (dir : Fin (CtGraphs.vertexLeftQ true f).g.loops → ℤ) (lsq : ℝ)
    (ℓ : LoopMomenta (CtGraphs.vertexLeftQ true f)) {k₀ : Fin (CtGraphs.vertexLeftQ true f).g.loops}
    {i : Fin (GE.cutReps (Γ := CtGraphs.vertexLeftQ true f)).length} (hk : t.hardPlus = some k₀)
    (hi : GE.hardCut t k₀ = some i)
    (hfree : ∀ (i : Fin (GE.cutReps (Γ := CtGraphs.vertexLeftQ true f)).length)
      (j : Fin (CtGraphs.vertexLeftQ true f).g.loops), GE.cutLoop t j = false →
      t.route.loopCoeff ((GE.cutReps (Γ := CtGraphs.vertexLeftQ true f)).get i) j = 0)
    (hlsub : ∀ j', GE.cutLoop t j' = false →
      ∑ j, (t.route.loopCoeff ((GE.cutReps (Γ := CtGraphs.vertexLeftQ true f)).get i) j : ℝ) *
        (t.lsub ((GE.cutReps (Γ := CtGraphs.vertexLeftQ true f)).get i) j j').minus = 0)
    (m : GE.FreeLoop t → ℝ) (H : GE.HardSplit (CtGraphs.vertexLeftQ true f))
    (hH : H.loops = (GE.hardMap t dir lsq ℓ m).1) (hx : H.extra = false) (η : ℝ) (d c : ℂ)
    (k : LC) (ab : ℂ × ℂ) (hins : ∀ h, t.ins h = 1) (hres : ∀ e, t.res e = none) (h8 : GE.ltCoeff t H.dir 8 = 0)
    (h7 : GE.ltCoeff t H.dir 7 = 0) :
    antiVertexLeftS2 f t H η d c k ab =
      c * (vertexLeftN2 (t.kin.charge f) d
          ((H.lsq : ℂ) * (GE.ltCoeff t H.dir 4 * -GE.ltCoeff t H.dir 6 / (d - 2))) k
          t.kin.projectorP
          (GE.lcNeg (t.propMom 6 (GE.hardMap t dir lsq ℓ 0).1))
          (GE.lcNeg (t.propMom 8 (GE.hardMap t dir lsq ℓ 0).1))
          (t.propMom 7 (GE.hardMap t dir lsq ℓ 0).1)
          (-GE.freeSlope t 6 (default : GE.FreeLoop t).1)
          (-GE.freeSlope t 8 (default : GE.FreeLoop t).1)
          (GE.freeSlope t 7 (default : GE.FreeLoop t).1) ab).eval ((m default : ℝ) : ℂ) *
        ((Model.SM.feynmanDenom true (GE.sqD t H 8) η)⁻¹ *
          (Model.SM.feynmanDenom true (GE.sqD t H 6) η)⁻¹) := by
  have e := fun h => GE.propMom_hardMap_minusShift t dir lsq ℓ hk hi hfree hlsub m h
  rw [antiVertexLeftS2_eq_form f t H hx η d c k ab hins hres h8 h7, hH, e 6, e 7, e 8,
    GE.lcNeg_minusShift_mul, GE.lcNeg_minusShift_mul]
  simp only [vertexLeftS2Form, vertexLeftN2, eval_mul, eval_add, eval_sub, eval_C, lcTr4Poly_eval,
    lcTr6Poly_eval, lcTr8Poly_eval, LC.minusShift_mul_zero]
  ring

/-- **[R.15a.3.p3.h5zz47]** The `m`-dependent denominator lines of the antiquark graph: the outer
quark line `6` and the gluon `4` (`vertexLeftDenLines` with `2 ↦ 6`). -/
def antiVertexLeftDenLines (f : Fin th.nf) : Fin 2 → Fin (CtGraphs.vertexLeftQ true f).g.nH :=
  ![6, 4]

/-- **[R.15a.3.p3.h5zz47]** `hG` for `S₁` on the antiquark graph `vertexLeftQ true f` (as
`vertexLeftS1_hG`; slopes of lines `8`, `7` zero, denominators `den(p₆) den(p₄)`). -/
theorem antiVertexLeftS1_hG (f : Fin th.nf) (t : GE.Term (CtGraphs.vertexLeftQ true f))
    [Unique (GE.FreeLoop t)] (dir : Fin (CtGraphs.vertexLeftQ true f).g.loops → ℤ) (lsq : ℝ)
    (ℓ : LoopMomenta (CtGraphs.vertexLeftQ true f)) {k₀ : Fin (CtGraphs.vertexLeftQ true f).g.loops}
    {i : Fin (GE.cutReps (Γ := CtGraphs.vertexLeftQ true f)).length} (hk : t.hardPlus = some k₀)
    (hi : GE.hardCut t k₀ = some i)
    (hfree : ∀ (i : Fin (GE.cutReps (Γ := CtGraphs.vertexLeftQ true f)).length)
      (j : Fin (CtGraphs.vertexLeftQ true f).g.loops), GE.cutLoop t j = false →
      t.route.loopCoeff ((GE.cutReps (Γ := CtGraphs.vertexLeftQ true f)).get i) j = 0)
    (hlsub : ∀ j', GE.cutLoop t j' = false →
      ∑ j, (t.route.loopCoeff ((GE.cutReps (Γ := CtGraphs.vertexLeftQ true f)).get i) j : ℝ) *
        (t.lsub ((GE.cutReps (Γ := CtGraphs.vertexLeftQ true f)).get i) j j').minus = 0)
    (hs8 : GE.freeSlope t 8 (default : GE.FreeLoop t).1 = 0)
    (hs7 : GE.freeSlope t 7 (default : GE.FreeLoop t).1 = 0)
    (e : Bool) (η : ℝ) (d c₀ : ℂ) (k : LC) (ab : ℂ × ℂ) (m : GE.FreeLoop t → ℝ) :
    antiVertexLeftS1 f t ⟨dir, (GE.hardMap t dir lsq ℓ m).1, lsq, e⟩ η d
        (c₀ * (Model.SM.feynmanDenom true (GE.sqD t ⟨dir, (GE.hardMap t dir lsq ℓ m).1, lsq, e⟩ 4) η)⁻¹) k ab =
      (C (c₀ * (Model.SM.feynmanDenom true (GE.sqD t ⟨dir, (GE.hardMap t dir lsq ℓ 0).1, lsq, e⟩ 8) η)⁻¹ *
        (vertexLeftN1 (t.kin.charge f) d k t.kin.projectorP
          (GE.lcNeg (t.propMom 6 (GE.hardMap t dir lsq ℓ 0).1))
          (GE.lcNeg (t.propMom 8 (GE.hardMap t dir lsq ℓ 0).1))
          (t.propMom 7 (GE.hardMap t dir lsq ℓ 0).1) 0 0 ab).eval ((0 : ℝ) : ℂ))).eval
          ((m default : ℝ) : ℂ) /
        ∏ j, Model.SM.feynmanDenom true (GE.sqD t ⟨dir, (GE.hardMap t dir lsq ℓ m).1, lsq, e⟩ (antiVertexLeftDenLines f j)) η := by
  rw [antiVertexLeftS1_hardMap f t dir lsq ℓ hk hi hfree hlsub m _ rfl, hs8, hs7, neg_zero,
    vertexLeftN1_eval_const,
    sqD_hardMap_of_freeSlope_zero t dir lsq ℓ e hk hi hfree hlsub 8 hs8 m]
  simp only [Fin.prod_univ_two, antiVertexLeftDenLines, Matrix.cons_val_zero, Matrix.cons_val_one,
    eval_C, div_eq_mul_inv, mul_inv]
  ring

/-- **[R.15a.3.p3.h5zz47]** `hG` for `S₂` on the antiquark graph `vertexLeftQ true f` (as
`vertexLeftS2_hG`; `λ` with `ltCoeff 4 · (−ltCoeff 6)`, slope `−s₆`). -/
theorem antiVertexLeftS2_hG (f : Fin th.nf) (t : GE.Term (CtGraphs.vertexLeftQ true f))
    [Unique (GE.FreeLoop t)] (dir : Fin (CtGraphs.vertexLeftQ true f).g.loops → ℤ) (lsq : ℝ)
    (ℓ : LoopMomenta (CtGraphs.vertexLeftQ true f)) {k₀ : Fin (CtGraphs.vertexLeftQ true f).g.loops}
    {i : Fin (GE.cutReps (Γ := CtGraphs.vertexLeftQ true f)).length} (hk : t.hardPlus = some k₀)
    (hi : GE.hardCut t k₀ = some i)
    (hfree : ∀ (i : Fin (GE.cutReps (Γ := CtGraphs.vertexLeftQ true f)).length)
      (j : Fin (CtGraphs.vertexLeftQ true f).g.loops), GE.cutLoop t j = false →
      t.route.loopCoeff ((GE.cutReps (Γ := CtGraphs.vertexLeftQ true f)).get i) j = 0)
    (hlsub : ∀ j', GE.cutLoop t j' = false →
      ∑ j, (t.route.loopCoeff ((GE.cutReps (Γ := CtGraphs.vertexLeftQ true f)).get i) j : ℝ) *
        (t.lsub ((GE.cutReps (Γ := CtGraphs.vertexLeftQ true f)).get i) j j').minus = 0)
    (hs8 : GE.freeSlope t 8 (default : GE.FreeLoop t).1 = 0)
    (hs7 : GE.freeSlope t 7 (default : GE.FreeLoop t).1 = 0)
    (η : ℝ) (d c₀ : ℂ) (k : LC) (ab : ℂ × ℂ) (hins : ∀ h, t.ins h = 1) (hres : ∀ e, t.res e = none)
    (h8 : GE.ltCoeff t dir 8 = 0) (h7 : GE.ltCoeff t dir 7 = 0) (m : GE.FreeLoop t → ℝ) :
    antiVertexLeftS2 f t ⟨dir, (GE.hardMap t dir lsq ℓ m).1, lsq, false⟩ η d
        (c₀ * (Model.SM.feynmanDenom true (GE.sqD t ⟨dir, (GE.hardMap t dir lsq ℓ m).1, lsq, false⟩ 4) η)⁻¹) k ab =
      (C (c₀ * (Model.SM.feynmanDenom true (GE.sqD t ⟨dir, (GE.hardMap t dir lsq ℓ 0).1, lsq, false⟩ 8) η)⁻¹) *
        vertexLeftN2 (t.kin.charge f) d
          ((lsq : ℂ) * (GE.ltCoeff t dir 4 * -GE.ltCoeff t dir 6 / (d - 2))) k t.kin.projectorP
          (GE.lcNeg (t.propMom 6 (GE.hardMap t dir lsq ℓ 0).1))
          (GE.lcNeg (t.propMom 8 (GE.hardMap t dir lsq ℓ 0).1))
          (t.propMom 7 (GE.hardMap t dir lsq ℓ 0).1)
          (-GE.freeSlope t 6 (default : GE.FreeLoop t).1) 0 0 ab).eval ((m default : ℝ) : ℂ) /
        ∏ j, Model.SM.feynmanDenom true
          (GE.sqD t ⟨dir, (GE.hardMap t dir lsq ℓ m).1, lsq, false⟩ (antiVertexLeftDenLines f j)) η := by
  rw [antiVertexLeftS2_hardMap f t dir lsq ℓ hk hi hfree hlsub m ⟨dir, (GE.hardMap t dir lsq ℓ m).1, lsq, false⟩ rfl rfl η d
    (c₀ * (Model.SM.feynmanDenom true (GE.sqD t ⟨dir, (GE.hardMap t dir lsq ℓ m).1, lsq, false⟩ 4) η)⁻¹) k ab hins hres h8 h7, hs8, hs7,
    neg_zero, sqD_hardMap_of_freeSlope_zero t dir lsq ℓ false hk hi hfree hlsub 8 hs8 m]
  simp only [Fin.prod_univ_two, antiVertexLeftDenLines, Matrix.cons_val_zero, Matrix.cons_val_one,
    eval_mul, eval_C, div_eq_mul_inv, mul_inv]
  ring

end DISFact
