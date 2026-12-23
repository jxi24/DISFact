import DISFact.Assembly.Archive.UVPlusValues
import DISFact.Assembly.UVCancelVertexLeftNum

/-!
# R.15a.3.p3 (k = 2): the A5 integrand hypotheses `hG`, `hdeg` per factor term

[R.15a.3.p3.h5zz47] `S₁` of [R.15a.3.p3.h5zz19] lives on `t₁.factorTerm`, `S₂` on `t₂.factorTerm`.
Instead of identifying the two hard maps, [R.15a.3.p3.h5zz33] is applied to each term separately:
with the gluon coefficient `c = c₀ / den(p₄)` and line `5` unshifted, `S₁` (resp. `S₂`) is
`P(m) / (den p₂ · den p₄)`, `n = 2` (`P` constant for `S₁`).

**Archived 2026-12-23** (B99 A-4d): only about the old values in `(l⁺, l_T)` (`uvBarInputPlus` [R.15a.3.p2.v88b]), no longer the evaluator's.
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
    (η : ℝ) (d c₀ : ℂ) (k : LC) (ab : ℂ × ℂ) (hins : ∀ h, t.ins h = 1) (hres : ∀ e, t.res e = none)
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
      (GE.sqD t ⟨dir, (GE.hardMap t dir lsq ℓ m).1, lsq, false⟩ 4) η)⁻¹) k ab hins hres h5 h7, hs5, hs7,
    sqD_hardMap_of_freeSlope_zero t dir lsq ℓ false hk hi hfree hlsub 5 hs5 m]
  simp only [Fin.prod_univ_two, vertexLeftDenLines, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons, eval_mul, eval_C, div_eq_mul_inv, mul_inv]
  ring

/-! ### (i) The slopes of lines `5`, `7` vanish on the approximated terms -/

variable {th : QCDTheory}

/-- **[R.15a.3.p3.h5zz48]** With the canonical coordinates of `vertexLeft` (loop `0` on half-edge `1`,
loop `1` on the gluon half-edge `4`), both loops are inflow loops of `A = {0, 3}`: loop `0` through the
`A`–`H` half-edge `10` (target line `0`–`2`), loop `1` through the gluon end `9`. -/
theorem vertexLeft_mem_inflowLoops (f : Fin th.nf) (R : GE.MomentumRouting (CtGraphs.vertexLeft f))
    (hc0 : R.coord ⟨0, by simp [FGraph.loops]⟩ = 1) (hc1 : R.coord ⟨1, by simp [FGraph.loops]⟩ = 4)
    (j : Fin (CtGraphs.vertexLeft f).g.loops) : j ∈ inflowLoops R {0, 3} := by
  simp only [inflowLoops, Finset.mem_filter, Finset.mem_univ, true_and]
  obtain ⟨v, hv⟩ := j
  have hv2 : v < 2 := by simpa [FGraph.loops] using hv
  interval_cases v
  · refine ⟨10, by simp (config := {decide := true}) [hardAttach], ?_⟩
    have p := congrFun (R.pair_loop 1) ⟨0, hv⟩
    have a := congrFun (R.coord_loop ⟨0, hv⟩) ⟨0, hv⟩
    rw [hc0, Pi.single_eq_same] at a
    change R.loopCoeff 10 _ = -R.loopCoeff 1 _ at p
    rw [p, a]
    norm_num
  · refine ⟨9, by simp (config := {decide := true}) [hardAttach], ?_⟩
    have p := congrFun (R.pair_loop 4) ⟨1, hv⟩
    have a := congrFun (R.coord_loop ⟨1, hv⟩) ⟨1, hv⟩
    rw [hc1, Pi.single_eq_same] at a
    change R.loopCoeff 9 _ = -R.loopCoeff 4 _ at p
    rw [p, a]
    norm_num

/-- **[R.15a.3.p3.h5zz48]** On every term of `approxTerm {0, 3} t` the substitutions of lines `5`
(`1 → 4`) and `7` (`4 → 2`) have zero minus entries: both ends lie outside `A = {0, 3}`, so
[RG.11.d5] composes them with the hard-part substitution, collinear on both (inflow) loops. -/
theorem vertexLeft_approxTerm_lsub_minus (f : Fin th.nf) (t : GE.Term (CtGraphs.vertexLeft f))
    (hc0 : t.route.coord ⟨0, by simp [FGraph.loops]⟩ = 1)
    (hc1 : t.route.coord ⟨1, by simp [FGraph.loops]⟩ = 4) :
    ∀ u ∈ (approxTerm {0, 3} t).support, ∀ h ∈ ({5, 7} : Finset (Fin 12)), ∀ j k,
      (u.lsub h j k).minus = 0 := by
  intro u hu h hh j k
  rw [approxTerm_support_lsub _ t u hu]
  have hin := vertexLeft_mem_inflowLoops f t.route hc0 hc1 j
  have hout : (CtGraphs.vertexLeft f).g.vtx h ∉ ({0, 3} : Finset (Fin 5)) ∧
      (CtGraphs.vertexLeft f).g.vtx ((CtGraphs.vertexLeft f).g.pair h) ∉
        ({0, 3} : Finset (Fin 5)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hh
    rcases hh with rfl | rfl <;> simp (config := {decide := true})
  simp only [momProj]
  rw [ite_cond_eq_true _ _ (eq_true hout)]
  simp only [GE.MomSub.comp]
  refine Finset.sum_eq_zero fun m _ => ?_
  by_cases hjm : j = m
  · subst hjm
    simp [hardSub, hin, GE.CompScale.collinear]
  · simp [hardSub, hjm]

/-- **[R.15a.3.p3.h5zz48] `hs5`, `hs7` of [R.15a.3.p3.h5zz47]:** on the factor term of every term
of `approxTerm {0, 3} t`, lines `5` and `7` have free slope `0` in every loop. -/
theorem vertexLeft_approxTerm_freeSlope (f : Fin th.nf) (t : GE.Term (CtGraphs.vertexLeft f))
    (hc0 : t.route.coord ⟨0, by simp [FGraph.loops]⟩ = 1)
    (hc1 : t.route.coord ⟨1, by simp [FGraph.loops]⟩ = 4) :
    ∀ u ∈ (approxTerm {0, 3} t).support, ∀ h ∈ ({5, 7} : Finset (Fin 12)), ∀ j',
      GE.freeSlope u.factorTerm h j' = 0 := by
  intro u hu h hh j'
  refine Finset.sum_eq_zero fun j _ => ?_
  change _ * (u.lsub h j j').minus = 0
  rw [vertexLeft_approxTerm_lsub_minus f t hc0 hc1 u hu h hh j j', mul_zero]

/-- **[R.15a.3.p3.h5zz48] `hG` for `S₁` on an approximated term** ([R.15a.3.p3.h5zz47] with `hs5`,
`hs7` discharged by `vertexLeft_approxTerm_freeSlope`). -/
theorem vertexLeftS1_hG_approx (f : Fin th.nf) (t₀ : GE.Term (CtGraphs.vertexLeft f))
    (hc0 : t₀.route.coord ⟨0, by simp [FGraph.loops]⟩ = 1)
    (hc1 : t₀.route.coord ⟨1, by simp [FGraph.loops]⟩ = 4)
    (u : GE.Term (CtGraphs.vertexLeft f)) (hu : u ∈ (approxTerm {0, 3} t₀).support)
    [Unique (GE.FreeLoop u.factorTerm)] (dir : Fin (CtGraphs.vertexLeft f).g.loops → ℤ) (lsq : ℝ)
    (ℓ : LoopMomenta (CtGraphs.vertexLeft f)) (e : Bool) {k₀ : Fin (CtGraphs.vertexLeft f).g.loops}
    {i : Fin (GE.cutReps (Γ := CtGraphs.vertexLeft f)).length} (hk : u.factorTerm.hardPlus = some k₀)
    (hi : GE.hardCut u.factorTerm k₀ = some i)
    (hfree : ∀ (i : Fin (GE.cutReps (Γ := CtGraphs.vertexLeft f)).length)
      (j : Fin (CtGraphs.vertexLeft f).g.loops), GE.cutLoop u.factorTerm j = false →
      u.factorTerm.route.loopCoeff ((GE.cutReps (Γ := CtGraphs.vertexLeft f)).get i) j = 0)
    (hlsub : ∀ j', GE.cutLoop u.factorTerm j' = false →
      ∑ j, (u.factorTerm.route.loopCoeff ((GE.cutReps (Γ := CtGraphs.vertexLeft f)).get i) j : ℝ) *
        (u.factorTerm.lsub ((GE.cutReps (Γ := CtGraphs.vertexLeft f)).get i) j j').minus = 0)
    (η : ℝ) (d c₀ : ℂ) (k : LC) (ab : ℂ × ℂ) (m : GE.FreeLoop u.factorTerm → ℝ) :
    vertexLeftS1 f u.factorTerm ⟨dir, (GE.hardMap u.factorTerm dir lsq ℓ m).1, lsq, e⟩ η d
        (c₀ * (Model.SM.feynmanDenom true
          (GE.sqD u.factorTerm ⟨dir, (GE.hardMap u.factorTerm dir lsq ℓ m).1, lsq, e⟩ 4) η)⁻¹) k ab =
      (C (c₀ * (Model.SM.feynmanDenom true
          (GE.sqD u.factorTerm ⟨dir, (GE.hardMap u.factorTerm dir lsq ℓ 0).1, lsq, e⟩ 5) η)⁻¹ *
        (vertexLeftN1 (u.factorTerm.kin.charge f) d k u.factorTerm.kin.projectorP
          (u.factorTerm.propMom 2 (GE.hardMap u.factorTerm dir lsq ℓ 0).1)
          (u.factorTerm.propMom 5 (GE.hardMap u.factorTerm dir lsq ℓ 0).1)
          (u.factorTerm.propMom 7 (GE.hardMap u.factorTerm dir lsq ℓ 0).1) 0 0 ab).eval
            ((0 : ℝ) : ℂ))).eval ((m default : ℝ) : ℂ) /
        ∏ j, Model.SM.feynmanDenom true
          (GE.sqD u.factorTerm ⟨dir, (GE.hardMap u.factorTerm dir lsq ℓ m).1, lsq, e⟩
            (vertexLeftDenLines f j)) η :=
  vertexLeftS1_hG f u.factorTerm dir lsq ℓ e hk hi hfree hlsub
    (vertexLeft_approxTerm_freeSlope f t₀ hc0 hc1 u hu 5 (by decide) _)
    (vertexLeft_approxTerm_freeSlope f t₀ hc0 hc1 u hu 7 (by decide) _) η d c₀ k ab m

/-- **[R.15a.3.p3.h5zz48] `hG` for `S₂` on an approximated term** ([R.15a.3.p3.h5zz47] with `hs5`,
`hs7` discharged by `vertexLeft_approxTerm_freeSlope`). -/
theorem vertexLeftS2_hG_approx (f : Fin th.nf) (t₀ : GE.Term (CtGraphs.vertexLeft f))
    (hc0 : t₀.route.coord ⟨0, by simp [FGraph.loops]⟩ = 1)
    (hc1 : t₀.route.coord ⟨1, by simp [FGraph.loops]⟩ = 4)
    (u : GE.Term (CtGraphs.vertexLeft f)) (hu : u ∈ (approxTerm {0, 3} t₀).support)
    [Unique (GE.FreeLoop u.factorTerm)] (dir : Fin (CtGraphs.vertexLeft f).g.loops → ℤ) (lsq : ℝ)
    (ℓ : LoopMomenta (CtGraphs.vertexLeft f)) {k₀ : Fin (CtGraphs.vertexLeft f).g.loops}
    {i : Fin (GE.cutReps (Γ := CtGraphs.vertexLeft f)).length} (hk : u.factorTerm.hardPlus = some k₀)
    (hi : GE.hardCut u.factorTerm k₀ = some i)
    (hfree : ∀ (i : Fin (GE.cutReps (Γ := CtGraphs.vertexLeft f)).length)
      (j : Fin (CtGraphs.vertexLeft f).g.loops), GE.cutLoop u.factorTerm j = false →
      u.factorTerm.route.loopCoeff ((GE.cutReps (Γ := CtGraphs.vertexLeft f)).get i) j = 0)
    (hlsub : ∀ j', GE.cutLoop u.factorTerm j' = false →
      ∑ j, (u.factorTerm.route.loopCoeff ((GE.cutReps (Γ := CtGraphs.vertexLeft f)).get i) j : ℝ) *
        (u.factorTerm.lsub ((GE.cutReps (Γ := CtGraphs.vertexLeft f)).get i) j j').minus = 0)
    (η : ℝ) (d c₀ : ℂ) (k : LC) (ab : ℂ × ℂ) (hins : ∀ h, u.factorTerm.ins h = 1) (hres : ∀ e, u.factorTerm.res e = none)
    (h5 : GE.ltCoeff u.factorTerm dir 5 = 0) (h7 : GE.ltCoeff u.factorTerm dir 7 = 0)
    (m : GE.FreeLoop u.factorTerm → ℝ) :
    vertexLeftS2 f u.factorTerm ⟨dir, (GE.hardMap u.factorTerm dir lsq ℓ m).1, lsq, false⟩ η d
        (c₀ * (Model.SM.feynmanDenom true
          (GE.sqD u.factorTerm ⟨dir, (GE.hardMap u.factorTerm dir lsq ℓ m).1, lsq, false⟩ 4)
            η)⁻¹) k ab =
      (C (c₀ * (Model.SM.feynmanDenom true
          (GE.sqD u.factorTerm ⟨dir, (GE.hardMap u.factorTerm dir lsq ℓ 0).1, lsq, false⟩ 5)
            η)⁻¹) *
        vertexLeftN2 (u.factorTerm.kin.charge f) d
          ((lsq : ℂ) * (GE.ltCoeff u.factorTerm dir 4 * GE.ltCoeff u.factorTerm dir 2 / (d - 2))) k
          u.factorTerm.kin.projectorP
          (u.factorTerm.propMom 2 (GE.hardMap u.factorTerm dir lsq ℓ 0).1)
          (u.factorTerm.propMom 5 (GE.hardMap u.factorTerm dir lsq ℓ 0).1)
          (u.factorTerm.propMom 7 (GE.hardMap u.factorTerm dir lsq ℓ 0).1)
          (GE.freeSlope u.factorTerm 2 (default : GE.FreeLoop u.factorTerm).1) 0 0 ab).eval
            ((m default : ℝ) : ℂ) /
        ∏ j, Model.SM.feynmanDenom true
          (GE.sqD u.factorTerm ⟨dir, (GE.hardMap u.factorTerm dir lsq ℓ m).1, lsq, false⟩
            (vertexLeftDenLines f j)) η :=
  vertexLeftS2_hG f u.factorTerm dir lsq ℓ hk hi hfree hlsub
    (vertexLeft_approxTerm_freeSlope f t₀ hc0 hc1 u hu 5 (by decide) _)
    (vertexLeft_approxTerm_freeSlope f t₀ hc0 hc1 u hu 7 (by decide) _) η d c₀ k ab hins hres h5 h7 m

/-! ### (ii) `hdeg` for `S₂`: only line `2` is shifted -/

/-- **[R.15a.3.p3.h5zz49]** Weight of a slope: `0` for an unshifted vector, `1` otherwise. -/
noncomputable def slopeWt (s : ℝ) : ℕ := if s = 0 then 0 else 1

/-- **[R.15a.3.p3.h5zz49]** -/
@[simp] theorem slopeWt_zero : slopeWt 0 = 0 := by simp [slopeWt]

/-- **[R.15a.3.p3.h5zz49]** -/
@[simp] theorem slopeWt_le_one (s : ℝ) : slopeWt s ≤ 1 := by
  unfold slopeWt; split_ifs <;> omega

/-- **[R.15a.3.p3.h5zz49]** `lcDotPoly` has degree at most the number of shifted factors. -/
theorem lcDotPoly_natDegree_wt (p q : LC) (s u : ℝ) :
    (lcDotPoly p q s u).natDegree ≤ slopeWt s + slopeWt u := by
  have h1 := lcDotPoly_natDegree p q s u
  unfold slopeWt
  split_ifs with hs hu hu
  · subst hs hu; simp [lcDotPoly]
  all_goals omega

/-- **[R.15a.3.p3.h5zz49]** Product bound used for the trace polynomials. -/
theorem natDegree_mul_le_wt (p r : ℂ[X]) (x y W : ℕ) (h1 : p.natDegree ≤ x) (h2 : r.natDegree ≤ y)
    (h3 : x + y ≤ W) : (p * r).natDegree ≤ W :=
  (natDegree_mul_le_of_le h1 h2).trans h3

/-- **[R.15a.3.p3.h5zz49]** `lcTr4Poly` has degree at most the number of shifted vectors. -/
theorem lcTr4Poly_natDegree_wt (a b c e : LC) (sa sb sc se : ℝ) :
    (lcTr4Poly a b c e sa sb sc se).natDegree ≤
      slopeWt sa + slopeWt sb + slopeWt sc + slopeWt se := by
  have hd := lcDotPoly_natDegree_wt
  unfold lcTr4Poly
  refine (natDegree_C_mul_le _ _).trans ?_
  refine (natDegree_add_le _ _).trans (max_le ((natDegree_sub_le _ _).trans (max_le ?_ ?_)) ?_) <;>
  exact natDegree_mul_le_wt _ _ _ _ _ (hd ..) (hd ..) (by omega)

/-- **[R.15a.3.p3.h5zz49]** `lcTr6Poly` has degree at most the number of shifted vectors. -/
theorem lcTr6Poly_natDegree_wt (a b c e f g : LC) (sa sb sc se sf sg : ℝ) :
    (lcTr6Poly a b c e f g sa sb sc se sf sg).natDegree ≤
      slopeWt sa + slopeWt sb + slopeWt sc + slopeWt se + slopeWt sf + slopeWt sg := by
  have hd := lcDotPoly_natDegree_wt
  have h4 := lcTr4Poly_natDegree_wt
  unfold lcTr6Poly
  refine (natDegree_add_le _ _).trans (max_le ((natDegree_sub_le _ _).trans (max_le
    ((natDegree_add_le _ _).trans (max_le ((natDegree_sub_le _ _).trans (max_le ?_ ?_)) ?_))
      ?_)) ?_) <;>
  exact natDegree_mul_le_wt _ _ _ _ _ (hd ..) (h4 ..) (by omega)

/-- **[R.15a.3.p3.h5zz49]** `lcTr8Poly` has degree at most the number of shifted vectors. -/
theorem lcTr8Poly_natDegree_wt (a b c e f g h i : LC) (sa sb sc se sf sg sh si : ℝ) :
    (lcTr8Poly a b c e f g h i sa sb sc se sf sg sh si).natDegree ≤
      slopeWt sa + slopeWt sb + slopeWt sc + slopeWt se + slopeWt sf + slopeWt sg + slopeWt sh +
        slopeWt si := by
  have hd := lcDotPoly_natDegree_wt
  have h6 := lcTr6Poly_natDegree_wt
  unfold lcTr8Poly
  refine (natDegree_add_le _ _).trans (max_le ((natDegree_sub_le _ _).trans (max_le
    ((natDegree_add_le _ _).trans (max_le ((natDegree_sub_le _ _).trans (max_le
    ((natDegree_add_le _ _).trans (max_le ((natDegree_sub_le _ _).trans (max_le ?_ ?_)) ?_))
      ?_)) ?_)) ?_)) ?_) <;>
  exact natDegree_mul_le_wt _ _ _ _ _ (hd ..) (h6 ..) (by omega)

/-- **[R.15a.3.p3.h5zz49]** With lines `5`, `7` unshifted, `vertexLeftN2` has degree at most one:
the only shifted vector `p₂` occurs once in every monomial of each trace. -/
theorem vertexLeftN2_natDegree_le_one (q d lam : ℂ) (k P p2 p5 p7 : LC) (s2 : ℝ) (ab : ℂ × ℂ) :
    (vertexLeftN2 q d lam k P p2 p5 p7 s2 0 0 ab).natDegree ≤ 1 := by
  have hA : ∀ p r : ℂ[X], p.natDegree ≤ 1 → r.natDegree ≤ 1 → (p + r).natDegree ≤ 1 :=
    fun _ _ h1 h2 => natDegree_add_le_of_degree_le h1 h2
  have hS : ∀ p r : ℂ[X], p.natDegree ≤ 1 → r.natDegree ≤ 1 → (p - r).natDegree ≤ 1 :=
    fun _ _ h1 h2 => natDegree_sub_le_of_le h1 h2
  have hC : ∀ (a : ℂ) (p : ℂ[X]), p.natDegree ≤ 1 → (C a * p).natDegree ≤ 1 :=
    fun _ _ h => (natDegree_C_mul_le _ _).trans h
  have h4 : ∀ {a b c e : LC} {sa sb sc se : ℝ},
      slopeWt sa + slopeWt sb + slopeWt sc + slopeWt se ≤ 1 →
      (lcTr4Poly a b c e sa sb sc se).natDegree ≤ 1 :=
    fun h => (lcTr4Poly_natDegree_wt ..).trans h
  have h6 : ∀ {a b c e f g : LC} {sa sb sc se sf sg : ℝ},
      slopeWt sa + slopeWt sb + slopeWt sc + slopeWt se + slopeWt sf + slopeWt sg ≤ 1 →
      (lcTr6Poly a b c e f g sa sb sc se sf sg).natDegree ≤ 1 :=
    fun h => (lcTr6Poly_natDegree_wt ..).trans h
  have h8 : ∀ {a b c e f g h i : LC} {sa sb sc se sf sg sh si : ℝ},
      slopeWt sa + slopeWt sb + slopeWt sc + slopeWt se + slopeWt sf + slopeWt sg + slopeWt sh +
        slopeWt si ≤ 1 →
      (lcTr8Poly a b c e f g h i sa sb sc se sf sg sh si).natDegree ≤ 1 :=
    fun h => (lcTr8Poly_natDegree_wt ..).trans h
  have w := slopeWt_le_one s2
  unfold vertexLeftN2
  exact hA _ _ (hC _ _ (hC _ _ (hA _ _ (hC _ _ (hA _ _ (hS _ _ (hC _ _ (h6 (by simpa using w)))
      (hC _ _ (h6 (by simpa using w)))) (hC _ _ (h6 (by simpa using w)))))
    (hC _ _ (hA _ _ (hA _ _ (hS _ _ (hA _ _ (hA _ _ (hS _ _ (hA _ _ (hC _ _ (h4 (by simp)))
      (hC _ _ (h4 (by simp)))) (hC _ _ (h6 (by simp)))) (hC _ _ (h6 (by simp))))
      (hC _ _ (h6 (by simp)))) (hC _ _ (h6 (by simp)))) (hC _ _ (h6 (by simp))))
      (hC _ _ (h6 (by simp))))))))
    (hC _ _ (hC _ _ (hA _ _ (hC _ _ (h8 (by simpa using w))) (hC _ _ (hS _ _ (hS _ _
      (hA _ _ (hC _ _ (h6 (by simp))) (hC _ _ (h6 (by simp)))) (h8 (by simp))) (h8 (by simp)))))))

/-- **[R.15a.3.p3.h5zz49] `hdeg` for `S₂`** (`n = 2`, [R.15a.3.p3.h5zz33]): the numerator
`C (c₀ / den₅) · N₂(s₂, 0, 0)` of `vertexLeftS2_hG` has degree at most one. -/
theorem vertexLeftS2_hdeg (a q d lam : ℂ) (k P p2 p5 p7 : LC) (s2 : ℝ) (ab : ℂ × ℂ) :
    (C a * vertexLeftN2 q d lam k P p2 p5 p7 s2 0 0 ab).natDegree + 1 ≤ 2 := by
  have := (natDegree_C_mul_le a _).trans (vertexLeftN2_natDegree_le_one q d lam k P p2 p5 p7 s2 ab)
  omega

/-! ### (iii), (iv) `hx`, `hinj` for lines `2`, `4` off the plus-degenerate set -/

/-- **[R.15a.3.p3.h5zz50]** Loop `1` (the gluon) enters the gluon half-edge `4` with coefficient
`1` and the quark half-edge `2` (`3 → 1`) with `−1` (conservation at vertex `3`, no loop `1` on the
target line `0`–`3`). -/
theorem vertexLeft_loopCoeff_two_four (f : Fin th.nf) (R : GE.MomentumRouting (CtGraphs.vertexLeft f))
    (hc0 : R.coord ⟨0, by simp [FGraph.loops]⟩ = 1) (hc1 : R.coord ⟨1, by simp [FGraph.loops]⟩ = 4) :
    R.loopCoeff 4 ⟨1, by simp [FGraph.loops]⟩ = 1 ∧ R.loopCoeff 2 ⟨1, by simp [FGraph.loops]⟩ = -1 := by
  have c := congrFun (R.coord_loop ⟨1, by simp [FGraph.loops]⟩) ⟨1, by simp [FGraph.loops]⟩
  rw [hc1, Pi.single_eq_same] at c
  have z := vertexLeft_loopCoeff_one_eq_zero f R hc0 0 (by decide)
  have p0 := congrFun (R.pair_loop 0) ⟨1, by simp [FGraph.loops]⟩
  have e3 := congrFun (R.cons_loop 3) ⟨1, by simp [FGraph.loops]⟩
  change R.loopCoeff 3 _ = -R.loopCoeff 0 _ at p0
  simp (config := {decide := true}) [FGraph.halfEdgesAt, Finset.sum_filter, Fin.sum_univ_succ]
    at e3
  exact ⟨c, by omega⟩

/-- **[R.15a.3.p3.h5zz50]** On the factor term of every term of `approxTerm {0, 3} t`, with `t`'s
line substitutions of minus column `1` the unit vector on lines `2`, `4` (`vertexLeft_lsub_col_base`,
`vertexLeft_lsub_col_approx0`), the free loop `1` has slope `1` on line `4` and `−1`
on line `2`: both lines have an end in `A = {0, 3}`, so [RG.11.d5] keeps their substitutions. -/
theorem vertexLeft_approxTerm_freeSlope_two_four (f : Fin th.nf)
    (t : GE.Term (CtGraphs.vertexLeft f))
    (hc0 : t.route.coord ⟨0, by simp [FGraph.loops]⟩ = 1)
    (hc1 : t.route.coord ⟨1, by simp [FGraph.loops]⟩ = 4)
    (hl : ∀ h ∈ ({2, 4} : Finset (Fin 12)), ∀ j,
      (t.lsub h j ⟨1, by simp [FGraph.loops]⟩).minus = if j = ⟨1, by simp [FGraph.loops]⟩ then 1 else 0) :
    ∀ u ∈ (approxTerm {0, 3} t).support,
      GE.freeSlope u.factorTerm 4 ⟨1, by simp [FGraph.loops]⟩ = 1 ∧
        GE.freeSlope u.factorTerm 2 ⟨1, by simp [FGraph.loops]⟩ = -1 := by
  intro u hu
  have hr := (approxTerm_support_fields _ t u hu).1
  have hls := approxTerm_support_lsub _ t u hu
  have key : ∀ h : Fin 12, h ∈ ({2, 4} : Finset (Fin 12)) →
      GE.freeSlope u.factorTerm h ⟨1, by simp [FGraph.loops]⟩ =
        (t.route.loopCoeff h ⟨1, by simp [FGraph.loops]⟩ : ℝ) := by
    intro h hh
    have hin : ¬((CtGraphs.vertexLeft f).g.vtx h ∉ ({0, 3} : Finset (Fin 5)) ∧
        (CtGraphs.vertexLeft f).g.vtx ((CtGraphs.vertexLeft f).g.pair h) ∉
          ({0, 3} : Finset (Fin 5))) := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hh
      rcases hh with rfl | rfl <;> simp (config := {decide := true})
    change ∑ j, (u.route.loopCoeff h j : ℝ) * (u.lsub h j _).minus = _
    rw [hr, hls]
    simp only [momProj]
    rw [ite_cond_eq_false _ _ (eq_false hin)]
    simp only [hl h hh, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  obtain ⟨c4, c2⟩ := vertexLeft_loopCoeff_two_four f t.route hc0 hc1
  rw [key 4 (by decide), key 2 (by decide), c4, c2]
  norm_num

/-- **[R.15a.3.p3.h5zz50]** Two light-front poles with nonzero, distinct `x` are distinct
(their imaginary parts `−η/(2x)` differ). -/
theorem LF.lfPole_injective_two (x E : Fin 2 → ℝ) (η : ℝ) (hη : η ≠ 0) (hx : ∀ j, x j ≠ 0)
    (hne : x 0 ≠ x 1) : Function.Injective fun j => LF.lfPole (x j) 0 (E j) η := by
  intro a b hab
  have him := congrArg Complex.im hab
  simp only [LF.lfPole_im] at him
  have hab' : x a = x b := by
    have ha := hx a
    have hb := hx b
    field_simp at him
    linarith
  fin_cases a <;> fin_cases b
  · rfl
  · exact absurd hab' hne
  · exact absurd hab'.symm hne
  · rfl

/-- **[R.15a.3.p3.h5zz50] `hx` and `hinj` of [R.15a.3.p3.h5zz33] for `S₁`, `S₂`** (lines `2`, `4`,
free loop `1`): they hold at any momenta `L` where `p₄⁺ ≠ 0`, `p₂⁺ ≠ 0` and `p₂⁺ + p₄⁺ ≠ 0`
(`x₂ = −p₂⁺`, `x₄ = p₄⁺`). The excluded set is the plus-degenerate set of the a.e. wrapper. -/
theorem vertexLeft_hx_hinj (f : Fin th.nf) (t : GE.Term (CtGraphs.vertexLeft f))
    (hc0 : t.route.coord ⟨0, by simp [FGraph.loops]⟩ = 1)
    (hc1 : t.route.coord ⟨1, by simp [FGraph.loops]⟩ = 4)
    (hl : ∀ h ∈ ({2, 4} : Finset (Fin 12)), ∀ j,
      (t.lsub h j ⟨1, by simp [FGraph.loops]⟩).minus = if j = ⟨1, by simp [FGraph.loops]⟩ then 1 else 0)
    (u : GE.Term (CtGraphs.vertexLeft f))
    (hu : u ∈ (approxTerm {0, 3} t).support) (L : GE.FullLoop (CtGraphs.vertexLeft f))
    (E : Fin 2 → ℝ) (η : ℝ) (hη : η ≠ 0)
    (h4 : (u.factorTerm.propMom 4 L).plus ≠ 0) (h2 : (u.factorTerm.propMom 2 L).plus ≠ 0)
    (h24 : (u.factorTerm.propMom 2 L).plus + (u.factorTerm.propMom 4 L).plus ≠ 0) :
    (∀ j, (u.factorTerm.propMom (vertexLeftDenLines f j) L).plus *
        GE.freeSlope u.factorTerm (vertexLeftDenLines f j) ⟨1, by simp [FGraph.loops]⟩ ≠ 0) ∧
      Function.Injective fun j => LF.lfPole
        ((u.factorTerm.propMom (vertexLeftDenLines f j) L).plus *
          GE.freeSlope u.factorTerm (vertexLeftDenLines f j) ⟨1, by simp [FGraph.loops]⟩) 0 (E j) η := by
  obtain ⟨s4, s2⟩ := vertexLeft_approxTerm_freeSlope_two_four f t hc0 hc1 hl u hu
  have hx : ∀ j, (u.factorTerm.propMom (vertexLeftDenLines f j) L).plus *
      GE.freeSlope u.factorTerm (vertexLeftDenLines f j) ⟨1, by simp [FGraph.loops]⟩ ≠ 0 := by
    intro j
    fin_cases j
    · simp only [vertexLeftDenLines, Fin.zero_eta, Matrix.cons_val_zero]
      rw [s2]; simpa using h2
    · simp only [vertexLeftDenLines, Fin.mk_one, Matrix.cons_val_one, Matrix.head_cons,
        Matrix.cons_val_zero]
      rw [s4]; simpa using h4
  refine ⟨hx, LF.lfPole_injective_two _ E η hη hx ?_⟩
  simp only [vertexLeftDenLines, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  rw [s2, s4]
  intro h
  exact h24 (by linarith)

/-- **[R.15a.3.p3.h5zz50]** The column hypothesis of `vertexLeft_approxTerm_freeSlope_two_four` for
a term with identity substitutions (the base term `b` of `t₁ ∈ approxTerm {0, 3} b`). -/
theorem vertexLeft_lsub_col_base (f : Fin th.nf) (t : GE.Term (CtGraphs.vertexLeft f))
    (hl : ∀ h, t.lsub h = GE.MomSub.id _) :
    ∀ h ∈ ({2, 4} : Finset (Fin 12)), ∀ j,
      (t.lsub h j ⟨1, by simp [FGraph.loops]⟩).minus = if j = ⟨1, by simp [FGraph.loops]⟩ then 1 else 0 := by
  intro h _ j
  rw [hl]
  by_cases hj : j = ⟨1, by simp [FGraph.loops]⟩ <;> simp [GE.MomSub.id, hj]

/-- **[R.15a.3.p3.h5zz50]** The column hypothesis for `t₀ ∈ approxTerm {0} b` (`b` with identity
substitutions, canonical coordinates): lines `2`, `4` see `hardSub b.route {0}`, which keeps loop `1`
(no `{0}`–`H` line carries loop `1`). -/
theorem vertexLeft_lsub_col_approx0 (f : Fin th.nf) (b : GE.Term (CtGraphs.vertexLeft f))
    (hc0 : b.route.coord ⟨0, by simp [FGraph.loops]⟩ = 1)
    (hl : ∀ h, b.lsub h = GE.MomSub.id _) :
    ∀ t ∈ (approxTerm {0} b).support, ∀ h ∈ ({2, 4} : Finset (Fin 12)), ∀ j,
      (t.lsub h j ⟨1, by simp [FGraph.loops]⟩).minus = if j = ⟨1, by simp [FGraph.loops]⟩ then 1 else 0 := by
  intro t ht h hh j
  have hnot : (⟨1, by simp [FGraph.loops]⟩ : Fin (CtGraphs.vertexLeft f).g.loops) ∉
      inflowLoops b.route {0} := by
    simp only [inflowLoops, Finset.mem_filter, Finset.mem_univ, true_and, not_exists, not_and,
      not_not]
    intro h' hh'
    have hA : h' ∈ ({0, 3, 1, 10, 7, 11} : Finset (Fin 12)) := by
      revert hh'
      fin_cases h' <;> simp (config := {decide := true}) [hardAttach]
    exact vertexLeft_loopCoeff_one_eq_zero f b.route hc0 h' hA
  have hout : (CtGraphs.vertexLeft f).g.vtx h ∉ ({0} : Finset (Fin 5)) ∧
      (CtGraphs.vertexLeft f).g.vtx ((CtGraphs.vertexLeft f).g.pair h) ∉ ({0} : Finset (Fin 5)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hh
    rcases hh with rfl | rfl <;> simp (config := {decide := true})
  rw [approxTerm_support_lsub _ b t ht]
  simp only [momProj]
  rw [ite_cond_eq_true _ _ (eq_true hout), hl]
  simp only [GE.MomSub.comp]
  rw [Finset.sum_eq_single ⟨1, by simp [FGraph.loops]⟩
    (fun m _ hm => by simp [GE.MomSub.id, hm]) (by simp)]
  by_cases hj : j = ⟨1, by simp [FGraph.loops]⟩
  · subst hj; simp [hardSub, hnot, GE.MomSub.id]
  · simp [hardSub, hj, GE.MomSub.id]

end DISFact
