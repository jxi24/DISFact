import DISFact.Assembly.Archive.UVPlusValues
import DISFact.Assembly.Archive.UVCancelVertexLeftAntiHG
import DISFact.Assembly.Archive.UVCancelVertexLeftKF

/-!
# [R.15a.3.p3] A6.1 on the antiquark graph: `S₁`, `S₂` with a moving gluon momentum (B62, route (Q))

[R.15a.3.p3.A6.1] `vertexLeftS1_hardMap_k`, `vertexLeftS2_hardMap_k` on `vertexLeftQ true f`, from
the Lean `ζ = +1` forms (`antiVertexLeftS1_eq_form`, `antiVertexLeftS2_eq_form`): the numerators are
`vertexLeftN1k`, `vertexLeftN2k` at `(p₂, p₅, p₇) = (−p₆, −p₈, p₇)` with the slopes of the flipped
lines negated (lines `6, 4, 8` in place of vertexLeft's `2, 4, 5`).

**Archived 2026-12-23** (B99 A-4d): only about the old values in `(l⁺, l_T)` (`uvBarInputPlus` [R.15a.3.p2.v88b]), no longer the evaluator's.
-/

namespace DISFact

open Polynomial

variable {th : QCDTheory}

/-- **[R.15a.3.p3.A6.1]** [R.15a.3.p3.A6.1] `S₁` with `k = p₄` on the antiquark graph
`vertexLeftQ true f`: `S₁ = c · N₁ₖ(m) / (den p₈ · den p₆)`, `N₁ₖ` at `(p₂, p₅, p₇) = (−p₆, −p₈, p₇)`,
slopes `(s₄, −s₈, s₇)`. -/
theorem antiVertexLeftS1_hardMap_k (f : Fin th.nf) (t : GE.Term (CtGraphs.vertexLeftQ true f))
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
    (hH : H.loops = (GE.hardMap t dir lsq ℓ m).1) (η : ℝ) (d c : ℂ) (ab : ℂ × ℂ) :
    antiVertexLeftS1 f t H η d c (t.propMom 4 H.loops) ab =
      c * (vertexLeftN1k (t.kin.charge f) d (t.propMom 4 (GE.hardMap t dir lsq ℓ 0).1)
          t.kin.projectorP
          (GE.lcNeg (t.propMom 6 (GE.hardMap t dir lsq ℓ 0).1))
          (GE.lcNeg (t.propMom 8 (GE.hardMap t dir lsq ℓ 0).1))
          (t.propMom 7 (GE.hardMap t dir lsq ℓ 0).1)
          (GE.freeSlope t 4 (default : GE.FreeLoop t).1)
          (-GE.freeSlope t 8 (default : GE.FreeLoop t).1)
          (GE.freeSlope t 7 (default : GE.FreeLoop t).1) ab).eval ((m default : ℝ) : ℂ) *
        ((Model.SM.feynmanDenom true (GE.sqD t H 8) η)⁻¹ *
          (Model.SM.feynmanDenom true (GE.sqD t H 6) η)⁻¹) := by
  have e := fun h => GE.propMom_hardMap_minusShift t dir lsq ℓ hk hi hfree hlsub m h
  rw [antiVertexLeftS1_eq_form, hH, e 4, e 6, e 7, e 8, GE.lcNeg_minusShift_mul,
    GE.lcNeg_minusShift_mul, vertexLeftS1Form, LC.dot_wilsonDir_left]
  simp only [vertexLeftN1k, eval_mul, eval_add, eval_sub, eval_C, lcTr4Poly_eval, lcTr6Poly_eval,
    LC.minusShift_mul_zero]
  simp only [LC.minusShift]
  ring

/-- **[R.15a.3.p3.A6.1]** [R.15a.3.p3.A6.1] `S₂` with `k = p₄` on the antiquark graph
`vertexLeftQ true f`: `S₂ = c · N₂ₖ(m) / (den p₈ · den p₆)`, `N₂ₖ` at `(p₂, p₅, p₇) = (−p₆, −p₈, p₇)`,
slopes `(s₄, −s₆, −s₈, s₇)`, `λ = l_reg² · ltCoeff 4 · (−ltCoeff 6) / (d − 2)`. -/
theorem antiVertexLeftS2_hardMap_k (f : Fin th.nf) (t : GE.Term (CtGraphs.vertexLeftQ true f))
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
    (ab : ℂ × ℂ) (hins : ∀ h, t.ins h = 1) (hres : ∀ e, t.res e = none) (h8 : GE.ltCoeff t H.dir 8 = 0)
    (h7 : GE.ltCoeff t H.dir 7 = 0) :
    antiVertexLeftS2 f t H η d c (t.propMom 4 H.loops) ab =
      c * (vertexLeftN2k (t.kin.charge f) d
          ((H.lsq : ℂ) * (GE.ltCoeff t H.dir 4 * -GE.ltCoeff t H.dir 6 / (d - 2)))
          (t.propMom 4 (GE.hardMap t dir lsq ℓ 0).1) t.kin.projectorP
          (GE.lcNeg (t.propMom 6 (GE.hardMap t dir lsq ℓ 0).1))
          (GE.lcNeg (t.propMom 8 (GE.hardMap t dir lsq ℓ 0).1))
          (t.propMom 7 (GE.hardMap t dir lsq ℓ 0).1)
          (GE.freeSlope t 4 (default : GE.FreeLoop t).1)
          (-GE.freeSlope t 6 (default : GE.FreeLoop t).1)
          (-GE.freeSlope t 8 (default : GE.FreeLoop t).1)
          (GE.freeSlope t 7 (default : GE.FreeLoop t).1) ab).eval ((m default : ℝ) : ℂ) *
        ((Model.SM.feynmanDenom true (GE.sqD t H 8) η)⁻¹ *
          (Model.SM.feynmanDenom true (GE.sqD t H 6) η)⁻¹) := by
  have e := fun h => GE.propMom_hardMap_minusShift t dir lsq ℓ hk hi hfree hlsub m h
  rw [antiVertexLeftS2_eq_form f t H hx η d c _ ab hins hres h8 h7, hH, e 4, e 6, e 7, e 8,
    GE.lcNeg_minusShift_mul, GE.lcNeg_minusShift_mul]
  simp only [vertexLeftS2Form, vertexLeftN2k, eval_mul, eval_add, eval_sub, eval_C, lcTr4Poly_eval,
    lcTr6Poly_eval, lcTr8Poly_eval, LC.minusShift_mul_zero]
  ring

/-- **[R.15a.3.p3.h5zz48]** `hG` for `S₁` with `k = p₄` on the antiquark graph `vertexLeftQ true f`
(`vertexLeftS1_hG_k` with lines `8, 6` for `5, 2`): numerator `C (c₀ / den p₈) · N₁ₖ`. -/
theorem antiVertexLeftS1_hG_k (f : Fin th.nf) (t : GE.Term (CtGraphs.vertexLeftQ true f))
    [Unique (GE.FreeLoop t)] (dir : Fin (CtGraphs.vertexLeftQ true f).g.loops → ℤ) (lsq : ℝ)
    (ℓ : LoopMomenta (CtGraphs.vertexLeftQ true f)) (e : Bool)
    {k₀ : Fin (CtGraphs.vertexLeftQ true f).g.loops}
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
    (η : ℝ) (d c₀ : ℂ) (ab : ℂ × ℂ) (m : GE.FreeLoop t → ℝ) :
    antiVertexLeftS1 f t ⟨dir, (GE.hardMap t dir lsq ℓ m).1, lsq, e⟩ η d
        (c₀ * (Model.SM.feynmanDenom true
          (GE.sqD t ⟨dir, (GE.hardMap t dir lsq ℓ m).1, lsq, e⟩ 4) η)⁻¹)
        (t.propMom 4 (GE.hardMap t dir lsq ℓ m).1) ab =
      (C (c₀ * (Model.SM.feynmanDenom true
          (GE.sqD t ⟨dir, (GE.hardMap t dir lsq ℓ 0).1, lsq, e⟩ 8) η)⁻¹) *
        vertexLeftN1k (t.kin.charge f) d (t.propMom 4 (GE.hardMap t dir lsq ℓ 0).1)
          t.kin.projectorP
          (GE.lcNeg (t.propMom 6 (GE.hardMap t dir lsq ℓ 0).1))
          (GE.lcNeg (t.propMom 8 (GE.hardMap t dir lsq ℓ 0).1))
          (t.propMom 7 (GE.hardMap t dir lsq ℓ 0).1)
          (GE.freeSlope t 4 (default : GE.FreeLoop t).1) 0 0 ab).eval ((m default : ℝ) : ℂ) /
        ∏ j, Model.SM.feynmanDenom true
          (GE.sqD t ⟨dir, (GE.hardMap t dir lsq ℓ m).1, lsq, e⟩ (antiVertexLeftDenLines f j)) η := by
  rw [antiVertexLeftS1_hardMap_k f t dir lsq ℓ hk hi hfree hlsub m
      ⟨dir, (GE.hardMap t dir lsq ℓ m).1, lsq, e⟩ rfl, hs8, hs7, neg_zero,
    sqD_hardMap_of_freeSlope_zero t dir lsq ℓ e hk hi hfree hlsub 8 hs8 m]
  simp only [Fin.prod_univ_two, antiVertexLeftDenLines, Matrix.cons_val_zero, Matrix.cons_val_one,
    eval_mul, eval_C, div_eq_mul_inv, mul_inv]
  ring

/-- **[R.15a.3.p3.h5zz48]** `hG` for `S₂` with `k = p₄` on the antiquark graph `vertexLeftQ true f`
(`vertexLeftS2_hG_k` with lines `8, 6` for `5, 2`; `λ` with `ltCoeff 4 · (−ltCoeff 6)`, slope
`−s₆`): numerator `C (c₀ / den p₈) · N₂ₖ`. -/
theorem antiVertexLeftS2_hG_k (f : Fin th.nf) (t : GE.Term (CtGraphs.vertexLeftQ true f))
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
    (η : ℝ) (d c₀ : ℂ) (ab : ℂ × ℂ) (hins : ∀ h, t.ins h = 1) (hres : ∀ e, t.res e = none)
    (h8 : GE.ltCoeff t dir 8 = 0) (h7 : GE.ltCoeff t dir 7 = 0) (m : GE.FreeLoop t → ℝ) :
    antiVertexLeftS2 f t ⟨dir, (GE.hardMap t dir lsq ℓ m).1, lsq, false⟩ η d
        (c₀ * (Model.SM.feynmanDenom true
          (GE.sqD t ⟨dir, (GE.hardMap t dir lsq ℓ m).1, lsq, false⟩ 4) η)⁻¹)
        (t.propMom 4 (GE.hardMap t dir lsq ℓ m).1) ab =
      (C (c₀ * (Model.SM.feynmanDenom true
          (GE.sqD t ⟨dir, (GE.hardMap t dir lsq ℓ 0).1, lsq, false⟩ 8) η)⁻¹) *
        vertexLeftN2k (t.kin.charge f) d
          ((lsq : ℂ) * (GE.ltCoeff t dir 4 * -GE.ltCoeff t dir 6 / (d - 2)))
          (t.propMom 4 (GE.hardMap t dir lsq ℓ 0).1) t.kin.projectorP
          (GE.lcNeg (t.propMom 6 (GE.hardMap t dir lsq ℓ 0).1))
          (GE.lcNeg (t.propMom 8 (GE.hardMap t dir lsq ℓ 0).1))
          (t.propMom 7 (GE.hardMap t dir lsq ℓ 0).1)
          (GE.freeSlope t 4 (default : GE.FreeLoop t).1)
          (-GE.freeSlope t 6 (default : GE.FreeLoop t).1) 0 0 ab).eval ((m default : ℝ) : ℂ) /
        ∏ j, Model.SM.feynmanDenom true
          (GE.sqD t ⟨dir, (GE.hardMap t dir lsq ℓ m).1, lsq, false⟩
            (antiVertexLeftDenLines f j)) η := by
  rw [antiVertexLeftS2_hardMap_k f t dir lsq ℓ hk hi hfree hlsub m
      ⟨dir, (GE.hardMap t dir lsq ℓ m).1, lsq, false⟩ rfl rfl η d
      (c₀ * (Model.SM.feynmanDenom true
        (GE.sqD t ⟨dir, (GE.hardMap t dir lsq ℓ m).1, lsq, false⟩ 4) η)⁻¹) ab hins hres h8 h7, hs8, hs7,
    neg_zero, sqD_hardMap_of_freeSlope_zero t dir lsq ℓ false hk hi hfree hlsub 8 hs8 m]
  simp only [Fin.prod_univ_two, antiVertexLeftDenLines, Matrix.cons_val_zero, Matrix.cons_val_one,
    eval_mul, eval_C, div_eq_mul_inv, mul_inv]
  ring

/-- **[R.15a.3.p3.h5zz48]** `antiVertexLeftS1_hG_k` on an approximated term (`hs8`, `hs7` from
`vertexLeftQ_approxTerm_freeSlope`). -/
theorem antiVertexLeftS1_hG_approx_k (f : Fin th.nf) (t₀ : GE.Term (CtGraphs.vertexLeftQ true f))
    (u : GE.Term (CtGraphs.vertexLeftQ true f)) (hu : u ∈ (approxTerm {0, 3} t₀).support)
    [Unique (GE.FreeLoop u.factorTerm)] (dir : Fin (CtGraphs.vertexLeftQ true f).g.loops → ℤ)
    (lsq : ℝ) (ℓ : LoopMomenta (CtGraphs.vertexLeftQ true f)) (e : Bool)
    {k₀ : Fin (CtGraphs.vertexLeftQ true f).g.loops}
    {i : Fin (GE.cutReps (Γ := CtGraphs.vertexLeftQ true f)).length}
    (hk : u.factorTerm.hardPlus = some k₀) (hi : GE.hardCut u.factorTerm k₀ = some i)
    (hfree : ∀ (i : Fin (GE.cutReps (Γ := CtGraphs.vertexLeftQ true f)).length)
      (j : Fin (CtGraphs.vertexLeftQ true f).g.loops), GE.cutLoop u.factorTerm j = false →
      u.factorTerm.route.loopCoeff ((GE.cutReps (Γ := CtGraphs.vertexLeftQ true f)).get i) j = 0)
    (hlsub : ∀ j', GE.cutLoop u.factorTerm j' = false →
      ∑ j, (u.factorTerm.route.loopCoeff
          ((GE.cutReps (Γ := CtGraphs.vertexLeftQ true f)).get i) j : ℝ) *
        (u.factorTerm.lsub ((GE.cutReps (Γ := CtGraphs.vertexLeftQ true f)).get i) j j').minus = 0)
    (η : ℝ) (d c₀ : ℂ) (ab : ℂ × ℂ) (m : GE.FreeLoop u.factorTerm → ℝ) :
    antiVertexLeftS1 f u.factorTerm ⟨dir, (GE.hardMap u.factorTerm dir lsq ℓ m).1, lsq, e⟩ η d
        (c₀ * (Model.SM.feynmanDenom true
          (GE.sqD u.factorTerm ⟨dir, (GE.hardMap u.factorTerm dir lsq ℓ m).1, lsq, e⟩ 4) η)⁻¹)
        (u.factorTerm.propMom 4 (GE.hardMap u.factorTerm dir lsq ℓ m).1) ab =
      (C (c₀ * (Model.SM.feynmanDenom true
          (GE.sqD u.factorTerm ⟨dir, (GE.hardMap u.factorTerm dir lsq ℓ 0).1, lsq, e⟩ 8) η)⁻¹) *
        vertexLeftN1k (u.factorTerm.kin.charge f) d
          (u.factorTerm.propMom 4 (GE.hardMap u.factorTerm dir lsq ℓ 0).1)
          u.factorTerm.kin.projectorP
          (GE.lcNeg (u.factorTerm.propMom 6 (GE.hardMap u.factorTerm dir lsq ℓ 0).1))
          (GE.lcNeg (u.factorTerm.propMom 8 (GE.hardMap u.factorTerm dir lsq ℓ 0).1))
          (u.factorTerm.propMom 7 (GE.hardMap u.factorTerm dir lsq ℓ 0).1)
          (GE.freeSlope u.factorTerm 4 (default : GE.FreeLoop u.factorTerm).1) 0 0 ab).eval
          ((m default : ℝ) : ℂ) /
        ∏ j, Model.SM.feynmanDenom true
          (GE.sqD u.factorTerm ⟨dir, (GE.hardMap u.factorTerm dir lsq ℓ m).1, lsq, e⟩
            (antiVertexLeftDenLines f j)) η :=
  antiVertexLeftS1_hG_k f u.factorTerm dir lsq ℓ e hk hi hfree hlsub
    (vertexLeftQ_approxTerm_freeSlope true f t₀ u hu 8
      (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))) _)
    (vertexLeftQ_approxTerm_freeSlope true f t₀ u hu 7
      (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)) _) η d c₀ ab m

/-- **[R.15a.3.p3.h5zz48]** `antiVertexLeftS2_hG_k` on an approximated term (`hs8`, `hs7` from
`vertexLeftQ_approxTerm_freeSlope`). -/
theorem antiVertexLeftS2_hG_approx_k (f : Fin th.nf) (t₀ : GE.Term (CtGraphs.vertexLeftQ true f))
    (u : GE.Term (CtGraphs.vertexLeftQ true f)) (hu : u ∈ (approxTerm {0, 3} t₀).support)
    [Unique (GE.FreeLoop u.factorTerm)] (dir : Fin (CtGraphs.vertexLeftQ true f).g.loops → ℤ)
    (lsq : ℝ) (ℓ : LoopMomenta (CtGraphs.vertexLeftQ true f))
    {k₀ : Fin (CtGraphs.vertexLeftQ true f).g.loops}
    {i : Fin (GE.cutReps (Γ := CtGraphs.vertexLeftQ true f)).length}
    (hk : u.factorTerm.hardPlus = some k₀) (hi : GE.hardCut u.factorTerm k₀ = some i)
    (hfree : ∀ (i : Fin (GE.cutReps (Γ := CtGraphs.vertexLeftQ true f)).length)
      (j : Fin (CtGraphs.vertexLeftQ true f).g.loops), GE.cutLoop u.factorTerm j = false →
      u.factorTerm.route.loopCoeff ((GE.cutReps (Γ := CtGraphs.vertexLeftQ true f)).get i) j = 0)
    (hlsub : ∀ j', GE.cutLoop u.factorTerm j' = false →
      ∑ j, (u.factorTerm.route.loopCoeff
          ((GE.cutReps (Γ := CtGraphs.vertexLeftQ true f)).get i) j : ℝ) *
        (u.factorTerm.lsub ((GE.cutReps (Γ := CtGraphs.vertexLeftQ true f)).get i) j j').minus = 0)
    (η : ℝ) (d c₀ : ℂ) (ab : ℂ × ℂ) (hins : ∀ h, u.factorTerm.ins h = 1) (hres : ∀ e, u.factorTerm.res e = none)
    (h8 : GE.ltCoeff u.factorTerm dir 8 = 0) (h7 : GE.ltCoeff u.factorTerm dir 7 = 0)
    (m : GE.FreeLoop u.factorTerm → ℝ) :
    antiVertexLeftS2 f u.factorTerm ⟨dir, (GE.hardMap u.factorTerm dir lsq ℓ m).1, lsq, false⟩ η d
        (c₀ * (Model.SM.feynmanDenom true
          (GE.sqD u.factorTerm ⟨dir, (GE.hardMap u.factorTerm dir lsq ℓ m).1, lsq, false⟩ 4) η)⁻¹)
        (u.factorTerm.propMom 4 (GE.hardMap u.factorTerm dir lsq ℓ m).1) ab =
      (C (c₀ * (Model.SM.feynmanDenom true
          (GE.sqD u.factorTerm ⟨dir, (GE.hardMap u.factorTerm dir lsq ℓ 0).1, lsq, false⟩ 8) η)⁻¹) *
        vertexLeftN2k (u.factorTerm.kin.charge f) d
          ((lsq : ℂ) * (GE.ltCoeff u.factorTerm dir 4 * -GE.ltCoeff u.factorTerm dir 6 / (d - 2)))
          (u.factorTerm.propMom 4 (GE.hardMap u.factorTerm dir lsq ℓ 0).1)
          u.factorTerm.kin.projectorP
          (GE.lcNeg (u.factorTerm.propMom 6 (GE.hardMap u.factorTerm dir lsq ℓ 0).1))
          (GE.lcNeg (u.factorTerm.propMom 8 (GE.hardMap u.factorTerm dir lsq ℓ 0).1))
          (u.factorTerm.propMom 7 (GE.hardMap u.factorTerm dir lsq ℓ 0).1)
          (GE.freeSlope u.factorTerm 4 (default : GE.FreeLoop u.factorTerm).1)
          (-GE.freeSlope u.factorTerm 6 (default : GE.FreeLoop u.factorTerm).1) 0 0 ab).eval
          ((m default : ℝ) : ℂ) /
        ∏ j, Model.SM.feynmanDenom true
          (GE.sqD u.factorTerm ⟨dir, (GE.hardMap u.factorTerm dir lsq ℓ m).1, lsq, false⟩
            (antiVertexLeftDenLines f j)) η :=
  antiVertexLeftS2_hG_k f u.factorTerm dir lsq ℓ hk hi hfree hlsub
    (vertexLeftQ_approxTerm_freeSlope true f t₀ u hu 8
      (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))) _)
    (vertexLeftQ_approxTerm_freeSlope true f t₀ u hu 7
      (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)) _) η d c₀ ab hins hres h8 h7 m

/-- **[R.15a.3.p3.A6.2]** `T₁V` pre-integrand of the antiquark graph with `S₁` factored out of the
σ sum (`vertexLeft_preIntegrandD_T1V_S1`; the antiquark σ sum carries `γ⁺[σ 0, σ 1]`). -/
theorem antiVertexLeft_preIntegrandD_T1V_S1 (f : Fin th.nf)
    {b t₀ t₁ t₂ : GE.Term (CtGraphs.vertexLeftQ true f)}
    (hb : b.pairProj = []) (hpdf : b.kin.pdf = none) (h₀ : t₀ ∈ (approxTerm {0} b).support)
    (h₁ : t₁ ∈ (approxTerm {0, 3} b).support) (h₂ : t₂ ∈ (approxTerm {0, 3} t₀).support)
    (H : GE.HardSplit (CtGraphs.vertexLeftQ true f)) (η : ℝ) (d c : ℂ) (k : LC)
    (hins : ∀ h, t₁.ins h = 1) (hres : ∀ e, t₁.res e = none) (h8 : GE.ltCoeff t₁.factorTerm H.dir 8 = 0)
    (h7 : GE.ltCoeff t₁.factorTerm H.dir 7 = 0)
    (hg : GE.gluonTermsD t₁.factorTerm H η 4 = [(c, .lin [(1, [Chain.Atom.vec (GE.cvec wilsonDir)])],
          .lin (GE.fsmul (-1) (GE.momLine t₁.factorTerm H 4 k)))]) :
    GE.preIntegrandD t₁ H η d =
      1 / ((Nat.factorial (CtGraphs.vertexLeftQ true f).g.nV : ℂ) *
          (Nat.factorial (CtGraphs.vertexLeftQ true f).g.nH : ℂ)) * (1 / (4 * Real.pi : ℂ)) *
        (-1 : ℂ) ^ GE.closedFermionLoops (Γ := CtGraphs.vertexLeftQ true f) *
        (∑ σ ∈ Finset.univ.filter (fun σ : GE.Assign (CtGraphs.vertexLeftQ true f) => GE.tgtSpinOnly σ),
          GE.colorFactorD t₁ σ * GE.targetFactor t₁ σ H.loops 0 *
            DiracModel4.γ (GE.cvec ⟨0, 1, 0⟩)
              (GE.spin4 ((CtGraphs.vertexLeftQ true f).g.field 0) (σ 0).1)
              (GE.spin4 ((CtGraphs.vertexLeftQ true f).g.field 1) (σ 1).1)) *
        antiVertexLeftS1 f t₁.factorTerm H η d c k
          (GE.photonSplit d t₁.factorTerm.kin.projectorP t₁.factorTerm.kin.q t₁.kin.Q t₁.kin.i) := by
  rw [antiVertexLeft_preIntegrandD_T1V_scalar f hb hpdf h₀ h₁ h₂ H η d c k hins hres h8 h7 hg,
    mul_assoc _ _ (antiVertexLeftS1 f t₁.factorTerm H η d c k
      (GE.photonSplit d t₁.factorTerm.kin.projectorP t₁.factorTerm.kin.q t₁.kin.Q t₁.kin.i)),
    Finset.sum_mul, ← sub_eq_zero, ← mul_sub, ← Finset.sum_sub_distrib]
  refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun σ _ => ?_)
  rw [sub_eq_zero]
  have hD : GE.D4.γ = DiracModel4.γ := rfl
  simp only [antiVertexLeftS1, Matrix.smul_apply, smul_eq_mul, hD]
  ring

/-- **[R.15a.3.p3.A6.2]** `T₀T₁V` pre-integrand of the antiquark graph with `S₂ / 2` factored out of
the σ sum (`vertexLeft_preIntegrandD_T0T1V_S2`, same σ sum as `antiVertexLeft_preIntegrandD_T1V_S1`). -/
theorem antiVertexLeft_preIntegrandD_T0T1V_S2 (f : Fin th.nf)
    {b t₀ t₁ t₂ : GE.Term (CtGraphs.vertexLeftQ true f)}
    (hb : b.pairProj = []) (hpdf : b.kin.pdf = none) (h₀ : t₀ ∈ (approxTerm {0} b).support)
    (h₁ : t₁ ∈ (approxTerm {0, 3} b).support) (h₂ : t₂ ∈ (approxTerm {0, 3} t₀).support)
    (H : GE.HardSplit (CtGraphs.vertexLeftQ true f)) (hx : H.extra = false) (η : ℝ) (d c : ℂ)
    (k : LC) (hins₁ : ∀ h, t₁.ins h = 1) (hres₁ : ∀ e, t₁.res e = none) (hins₂ : ∀ h, t₂.ins h = 1) (hres₂ : ∀ e, t₂.res e = none)
    (h8 : GE.ltCoeff t₂.factorTerm H.dir 8 = 0) (h7 : GE.ltCoeff t₂.factorTerm H.dir 7 = 0)
    (hg : GE.gluonTermsD t₂.factorTerm H η 4 = [(c, .lin [(1, [Chain.Atom.vec (GE.cvec wilsonDir)])],
          .lin (GE.fsmul (-1) (GE.momLine t₂.factorTerm H 4 k)))]) :
    GE.preIntegrandD t₂ H η d =
      1 / ((Nat.factorial (CtGraphs.vertexLeftQ true f).g.nV : ℂ) *
          (Nat.factorial (CtGraphs.vertexLeftQ true f).g.nH : ℂ)) * (1 / (4 * Real.pi : ℂ)) *
        (-1 : ℂ) ^ GE.closedFermionLoops (Γ := CtGraphs.vertexLeftQ true f) *
        (∑ σ ∈ Finset.univ.filter (fun σ : GE.Assign (CtGraphs.vertexLeftQ true f) => GE.tgtSpinOnly σ),
          GE.colorFactorD t₁ σ * GE.targetFactor t₁ σ H.loops 0 *
            DiracModel4.γ (GE.cvec ⟨0, 1, 0⟩)
              (GE.spin4 ((CtGraphs.vertexLeftQ true f).g.field 0) (σ 0).1)
              (GE.spin4 ((CtGraphs.vertexLeftQ true f).g.field 1) (σ 1).1)) *
        (antiVertexLeftS2 f t₂.factorTerm H η d c k
          (GE.photonSplit d t₁.factorTerm.kin.projectorP t₁.factorTerm.kin.q t₁.kin.Q t₁.kin.i) / 2) := by
  rw [antiVertexLeft_preIntegrandD_T0T1V_scalar f hb hpdf h₀ h₁ h₂ H hx η d c k hins₁ hres₁ hins₂ hres₂ h8 h7
      hg,
    mul_assoc _ _ (antiVertexLeftS2 f t₂.factorTerm H η d c k
      (GE.photonSplit d t₁.factorTerm.kin.projectorP t₁.factorTerm.kin.q t₁.kin.Q t₁.kin.i) / 2),
    Finset.sum_mul, ← sub_eq_zero, ← mul_sub, ← Finset.sum_sub_distrib]
  refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun σ _ => ?_)
  rw [sub_eq_zero]
  have hD : GE.D4.γ = DiracModel4.γ := rfl
  simp only [antiVertexLeftS2, Matrix.smul_apply, smul_eq_mul, hD]
  ring

/-- **[R.15a.3.p3.A6.2]** `S₁` of the antiquark graph along a minus-shift family
(`vertexLeftS1_shift_k` with `(p₂, p₅, p₇) = (−p₆, −p₈, p₇)`, slopes `(s₄, −s₈, s₇)`). -/
theorem antiVertexLeftS1_shift_k (f : Fin th.nf) (t : GE.Term (CtGraphs.vertexLeftQ true f))
    {ι : Type*} [Unique ι] (L : (ι → ℝ) → GE.FullLoop (CtGraphs.vertexLeftQ true f))
    (s : Fin (CtGraphs.vertexLeftQ true f).g.nH → ℝ)
    (hsh : ∀ m h, t.propMom h (L m) = (t.propMom h (L 0)).minusShift (m default * s h))
    (m : ι → ℝ) (H : GE.HardSplit (CtGraphs.vertexLeftQ true f)) (hH : H.loops = L m) (η : ℝ)
    (d c : ℂ) (ab : ℂ × ℂ) :
    antiVertexLeftS1 f t H η d c (t.propMom 4 H.loops) ab =
      c * (vertexLeftN1k (t.kin.charge f) d (t.propMom 4 (L 0)) t.kin.projectorP
          (GE.lcNeg (t.propMom 6 (L 0))) (GE.lcNeg (t.propMom 8 (L 0))) (t.propMom 7 (L 0))
          (s 4) (-s 8) (s 7) ab).eval ((m default : ℝ) : ℂ) *
        ((Model.SM.feynmanDenom true (GE.sqD t H 8) η)⁻¹ *
          (Model.SM.feynmanDenom true (GE.sqD t H 6) η)⁻¹) := by
  have e := fun h => hsh m h
  rw [antiVertexLeftS1_eq_form, hH, e 4, e 6, e 7, e 8, GE.lcNeg_minusShift_mul,
    GE.lcNeg_minusShift_mul, vertexLeftS1Form, LC.dot_wilsonDir_left]
  simp only [vertexLeftN1k, eval_mul, eval_add, eval_sub, eval_C, lcTr4Poly_eval, lcTr6Poly_eval,
    LC.minusShift_mul_zero]
  simp only [LC.minusShift]
  ring

/-- **[R.15a.3.p3.A6.2]** `S₂` of the antiquark graph along a minus-shift family
(`vertexLeftS2_shift_k` with `(p₂, p₅, p₇) = (−p₆, −p₈, p₇)`, slopes `(s₄, −s₆, −s₈, s₇)`). -/
theorem antiVertexLeftS2_shift_k (f : Fin th.nf) (t : GE.Term (CtGraphs.vertexLeftQ true f))
    {ι : Type*} [Unique ι] (L : (ι → ℝ) → GE.FullLoop (CtGraphs.vertexLeftQ true f))
    (s : Fin (CtGraphs.vertexLeftQ true f).g.nH → ℝ)
    (hsh : ∀ m h, t.propMom h (L m) = (t.propMom h (L 0)).minusShift (m default * s h))
    (m : ι → ℝ) (H : GE.HardSplit (CtGraphs.vertexLeftQ true f)) (hH : H.loops = L m)
    (hx : H.extra = false) (η : ℝ) (d c : ℂ) (ab : ℂ × ℂ) (hins : ∀ h, t.ins h = 1) (hres : ∀ e, t.res e = none)
    (h8 : GE.ltCoeff t H.dir 8 = 0) (h7 : GE.ltCoeff t H.dir 7 = 0) :
    antiVertexLeftS2 f t H η d c (t.propMom 4 H.loops) ab =
      c * (vertexLeftN2k (t.kin.charge f) d
          ((H.lsq : ℂ) * (GE.ltCoeff t H.dir 4 * -GE.ltCoeff t H.dir 6 / (d - 2)))
          (t.propMom 4 (L 0)) t.kin.projectorP
          (GE.lcNeg (t.propMom 6 (L 0))) (GE.lcNeg (t.propMom 8 (L 0))) (t.propMom 7 (L 0))
          (s 4) (-s 6) (-s 8) (s 7) ab).eval ((m default : ℝ) : ℂ) *
        ((Model.SM.feynmanDenom true (GE.sqD t H 8) η)⁻¹ *
          (Model.SM.feynmanDenom true (GE.sqD t H 6) η)⁻¹) := by
  have e := fun h => hsh m h
  rw [antiVertexLeftS2_eq_form f t H hx η d c _ ab hins hres h8 h7, hH, e 4, e 6, e 7, e 8,
    GE.lcNeg_minusShift_mul, GE.lcNeg_minusShift_mul]
  simp only [vertexLeftS2Form, vertexLeftN2k, eval_mul, eval_add, eval_sub, eval_C, lcTr4Poly_eval,
    lcTr6Poly_eval, lcTr8Poly_eval, LC.minusShift_mul_zero]
  ring

/-- **[R.15a.3.p3.A6.2]** `hG` for `S₁` of the antiquark graph along a minus-shift family
(`vertexLeftS1_hG_shift_k`, slopes of lines `8`, `7` zero). -/
theorem antiVertexLeftS1_hG_shift_k (f : Fin th.nf) (t : GE.Term (CtGraphs.vertexLeftQ true f))
    {ι : Type*} [Unique ι] (L : (ι → ℝ) → GE.FullLoop (CtGraphs.vertexLeftQ true f))
    (s : Fin (CtGraphs.vertexLeftQ true f).g.nH → ℝ)
    (hsh : ∀ m h, t.propMom h (L m) = (t.propMom h (L 0)).minusShift (m default * s h))
    (hs8 : s 8 = 0) (hs7 : s 7 = 0) (dir : Fin (CtGraphs.vertexLeftQ true f).g.loops → ℤ)
    (lsq : ℝ) (e : Bool) (η : ℝ) (d c₀ : ℂ) (ab : ℂ × ℂ) (m : ι → ℝ) :
    antiVertexLeftS1 f t ⟨dir, L m, lsq, e⟩ η d
        (c₀ * (Model.SM.feynmanDenom true (GE.sqD t ⟨dir, L m, lsq, e⟩ 4) η)⁻¹)
        (t.propMom 4 (L m)) ab =
      (C (c₀ * (Model.SM.feynmanDenom true (GE.sqD t ⟨dir, L 0, lsq, e⟩ 8) η)⁻¹) *
        vertexLeftN1k (t.kin.charge f) d (t.propMom 4 (L 0)) t.kin.projectorP
          (GE.lcNeg (t.propMom 6 (L 0))) (GE.lcNeg (t.propMom 8 (L 0))) (t.propMom 7 (L 0))
          (s 4) 0 0 ab).eval ((m default : ℝ) : ℂ) /
        ∏ j, Model.SM.feynmanDenom true
          (GE.sqD t ⟨dir, L m, lsq, e⟩ (antiVertexLeftDenLines f j)) η := by
  rw [antiVertexLeftS1_shift_k f t L s hsh m ⟨dir, L m, lsq, e⟩ rfl, hs8, hs7, neg_zero,
    sqD_shift_of_slope_zero t L s hsh dir lsq e 8 hs8 m]
  simp only [Fin.prod_univ_two, antiVertexLeftDenLines, Matrix.cons_val_zero, Matrix.cons_val_one,
    eval_mul, eval_C, div_eq_mul_inv, mul_inv]
  ring

/-- **[R.15a.3.p3.A6.2]** `hG` for `S₂` of the antiquark graph along a minus-shift family
(`vertexLeftS2_hG_shift_k`, slopes of lines `8`, `7` zero). -/
theorem antiVertexLeftS2_hG_shift_k (f : Fin th.nf) (t : GE.Term (CtGraphs.vertexLeftQ true f))
    {ι : Type*} [Unique ι] (L : (ι → ℝ) → GE.FullLoop (CtGraphs.vertexLeftQ true f))
    (s : Fin (CtGraphs.vertexLeftQ true f).g.nH → ℝ)
    (hsh : ∀ m h, t.propMom h (L m) = (t.propMom h (L 0)).minusShift (m default * s h))
    (hs8 : s 8 = 0) (hs7 : s 7 = 0) (dir : Fin (CtGraphs.vertexLeftQ true f).g.loops → ℤ)
    (lsq : ℝ) (η : ℝ) (d c₀ : ℂ) (ab : ℂ × ℂ) (hins : ∀ h, t.ins h = 1) (hres : ∀ e, t.res e = none)
    (h8 : GE.ltCoeff t dir 8 = 0) (h7 : GE.ltCoeff t dir 7 = 0) (m : ι → ℝ) :
    antiVertexLeftS2 f t ⟨dir, L m, lsq, false⟩ η d
        (c₀ * (Model.SM.feynmanDenom true (GE.sqD t ⟨dir, L m, lsq, false⟩ 4) η)⁻¹)
        (t.propMom 4 (L m)) ab =
      (C (c₀ * (Model.SM.feynmanDenom true (GE.sqD t ⟨dir, L 0, lsq, false⟩ 8) η)⁻¹) *
        vertexLeftN2k (t.kin.charge f) d
          ((lsq : ℂ) * (GE.ltCoeff t dir 4 * -GE.ltCoeff t dir 6 / (d - 2)))
          (t.propMom 4 (L 0)) t.kin.projectorP
          (GE.lcNeg (t.propMom 6 (L 0))) (GE.lcNeg (t.propMom 8 (L 0))) (t.propMom 7 (L 0))
          (s 4) (-s 6) 0 0 ab).eval ((m default : ℝ) : ℂ) /
        ∏ j, Model.SM.feynmanDenom true
          (GE.sqD t ⟨dir, L m, lsq, false⟩ (antiVertexLeftDenLines f j)) η := by
  rw [antiVertexLeftS2_shift_k f t L s hsh m ⟨dir, L m, lsq, false⟩ rfl rfl η d
      (c₀ * (Model.SM.feynmanDenom true (GE.sqD t ⟨dir, L m, lsq, false⟩ 4) η)⁻¹) ab hins hres h8 h7,
    hs8, hs7, neg_zero, sqD_shift_of_slope_zero t L s hsh dir lsq false 8 hs8 m]
  simp only [Fin.prod_univ_two, antiVertexLeftDenLines, Matrix.cons_val_zero, Matrix.cons_val_one,
    eval_mul, eval_C, div_eq_mul_inv, mul_inv]
  ring

/-- **[R.15a.3.p3.A6.2]** `vertexLeft_gluonTermsD_line34_factorTerm` over `vertexLeftQ a f` (the gluon
line `4`–`9`, its side and pairing do not depend on `a`): the single K-gluon term of `u.factorTerm`
with coefficient `c₀ / den(p₄)`, `c₀ = sideConj(−i) / (n·(−p₄))`, and `k = p₄`. -/
theorem vertexLeftQ_gluonTermsD_line34_factorTerm (a : Bool) (f : Fin th.nf)
    {b u : GE.Term (CtGraphs.vertexLeftQ a f)}
    (hu : u ∈ (approxTerm {0, 3} b).support) (hg : b.gnum 4 ≠ .kGluon)
    (H : GE.HardSplit (CtGraphs.vertexLeftQ a f)) (η : ℝ) :
    GE.gluonTermsD u.factorTerm H η 4 =
      [(Chain.sideConj true (-Complex.I) *
          (1 / (LC.dot wilsonDir (GE.lcNeg (u.factorTerm.propMom 4 H.loops)) : ℂ)) *
          (Model.SM.feynmanDenom true (GE.sqD u.factorTerm H 4) η)⁻¹,
        .lin [(1, [Chain.Atom.vec (GE.cvec wilsonDir)])],
        .lin (GE.fsmul (-1) (GE.momLine u.factorTerm H 4 (u.factorTerm.propMom 4 H.loops))))] := by
  obtain ⟨g9, g4⟩ := vertexLeftQ_gnum a f hu
  have hp : (CtGraphs.vertexLeftQ a f).g.pair 4 = 9 := rfl
  have hc : GE.Canon.isCut (CtGraphs.vertexLeftQ a f) 4 = false := rfl
  have hs : (CtGraphs.vertexLeftQ a f).side ((CtGraphs.vertexLeftQ a f).g.vtx 4) = true := rfl
  have hg1 : u.factorTerm.gnum 4 ≠ .kGluon := g4 ▸ hg
  have hg9 : u.factorTerm.gnum ((CtGraphs.vertexLeftQ a f).g.pair 4) = .kGluon := hp ▸ g9
  rw [GE.gluonTermsD_kGluon_pair u.factorTerm H η 4 hc hg1 hg9, hs, div_eq_mul_inv,
    mul_right_comm]

end DISFact
