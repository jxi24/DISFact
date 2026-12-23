import DISFact.Assembly.Archive.UVCancelVertexLeftA6Hbar
import DISFact.Assembly.Archive.UVPlusValues
import DISFact.Assembly.Archive.UVCancelVertexLeftK
import DISFact.Assembly.UVCancelVertexLeftA6Res

/-!
# [R.15a.3.p3.A6.2] `S₁`, `S₂` and the target factor at the hard map of the term

`uvBarInputPlus t₁` evaluates `preIntegrandD t₁` at `hardMap t₁`, while `preIntegrandD t₁` reads the line
momenta of `t₁.factorTerm` ([R.15a.3.p3.A6.2] `vertexLeft_preIntegrandD_T1V_S1`). `hardMap t₁` is not
`hardMap t₁.factorTerm` (the exact cut solve reads `t₁.kin`), but the momenta of `t₁.factorTerm` at
`hardMap t₁` are still minus shifts ([R.15a.3.p3.A6.2] `GE.propMom_factorTerm_hardMap_minusShift`).
Here the `_hardMap_k` / `_hG_k` lemmas of `UVCancelVertexLeftK` are restated for an abstract family
of loop momenta `L m` whose line momenta are minus shifts `p_h(L 0).minusShift (m · s_h)`; both
`hardMap t` with `t.propMom` and `hardMap t` with `t.factorTerm.propMom` are instances.
The target factor at vertex `0` does not move with `m` (the target legs carry no free loop).

**Archived 2026-12-23** (B99 A-4d): only about the old values in `(l⁺, l_T)` (`uvBarInputPlus` [R.15a.3.p2.v88b]), no longer the evaluator's.
-/

namespace DISFact

open Polynomial

namespace GE

variable {nf : ℕ} {Γ : CutGraph nf}

/-- **[R.15a.3.p3.A6.2]** `zlin` [GE.2a] reads only the entries with nonzero coefficient. -/
theorem zlin_congr_nonzero {n : ℕ} (c : Fin n → ℤ) {v v' : Fin n → LC}
    (h : ∀ j, c j ≠ 0 → v j = v' j) : zlin c v = zlin c v' := by
  have key : ∀ j, (c j : ℝ) * (v j).plus = (c j : ℝ) * (v' j).plus ∧
      (c j : ℝ) * (v j).minus = (c j : ℝ) * (v' j).minus ∧
      (c j : ℝ) • (v j).perp = (c j : ℝ) • (v' j).perp := by
    intro j
    by_cases hj : c j = 0
    · simp [hj]
    · rw [h j hj]; exact ⟨rfl, rfl, rfl⟩
  simp only [zlin]
  rw [Finset.sum_congr rfl fun j _ => (key j).1, Finset.sum_congr rfl fun j _ => (key j).2.1,
    Finset.sum_congr rfl fun j _ => (key j).2.2]

/-- **[R.15a.3.p3.A6.2]** The target amplitude on a list of half-edges [GE.E11] reads the loop
momenta only through the vertex momenta of those half-edges. -/
theorem targetFactorOn_congr_loop (t : Term Γ) (σ : Assign Γ) {ℓ ℓ' : FullLoop Γ}
    (hs : List (Fin Γ.g.nH)) (h : ∀ x ∈ hs, t.vertexMom x ℓ = t.vertexMom x ℓ') :
    targetFactorOn t σ ℓ hs = targetFactorOn t σ ℓ' hs := by
  unfold targetFactorOn
  dsimp only
  congr 1
  funext j
  rw [h _ (List.get_mem _ _)]

/-- **[R.15a.3.p3.A6.2] `targetFactor_congr_loop`:** the target factor [GE.E11] at `vT` reads the loop
momenta only through the vertex momenta of the half-edges at `vT`. -/
theorem targetFactor_congr_loop (t : Term Γ) (σ : Assign Γ) {ℓ ℓ' : FullLoop Γ} (vT : Fin Γ.g.nV)
    (h : ∀ x, Γ.g.vtx x = vT → t.vertexMom x ℓ = t.vertexMom x ℓ') :
    targetFactor t σ ℓ vT = targetFactor t σ ℓ' vT :=
  targetFactorOn_congr_loop t σ _ fun x hx => h x (by
    have hx' := (mem_targetFactorEdges t vT x).1 hx
    simpa [hList] using hx')

end GE

variable {th : QCDTheory}

/-- **[R.15a.3.p3.A6.2] The target factor of `t` on the hard-cut fibre of `u`** does not move with
`m`: the free loop of `u` is loop `1`, which the target legs `0`, `1` of `t` do not carry. -/
theorem vertexLeft_targetFactor_hardMap_of (f : Fin th.nf) (t u : GE.Term (CtGraphs.vertexLeft f))
    (htc0 : t.route.coord ⟨0, by simp [FGraph.loops]⟩ = 1)
    (hc0 : u.route.coord ⟨0, by simp [FGraph.loops]⟩ = 1)
    (hc1 : u.route.coord ⟨1, by simp [FGraph.loops]⟩ = 4)
    (hv : t.vsub 0 = GE.MomSub.id _) [Unique (GE.FreeLoop u)]
    (dir : Fin (CtGraphs.vertexLeft f).g.loops → ℤ) (lsq : ℝ)
    (ℓ : LoopMomenta (CtGraphs.vertexLeft f)) {k₀ : Fin (CtGraphs.vertexLeft f).g.loops}
    {i : Fin (GE.cutReps (Γ := CtGraphs.vertexLeft f)).length} (hk : u.hardPlus = some k₀)
    (hi : GE.hardCut u k₀ = some i)
    (hfree : ∀ (i : Fin (GE.cutReps (Γ := CtGraphs.vertexLeft f)).length)
      (j : Fin (CtGraphs.vertexLeft f).g.loops), GE.cutLoop u j = false →
      u.route.loopCoeff ((GE.cutReps (Γ := CtGraphs.vertexLeft f)).get i) j = 0)
    (hlsub : ∀ j', GE.cutLoop u j' = false →
      ∑ j, (u.route.loopCoeff ((GE.cutReps (Γ := CtGraphs.vertexLeft f)).get i) j : ℝ) *
        (u.lsub ((GE.cutReps (Γ := CtGraphs.vertexLeft f)).get i) j j').minus = 0)
    (σ : GE.Assign (CtGraphs.vertexLeft f)) (m : GE.FreeLoop u → ℝ) :
    GE.targetFactor t σ (GE.hardMap u dir lsq ℓ m).1 0 =
      GE.targetFactor t σ (GE.hardMap u dir lsq ℓ 0).1 0 := by
  refine GE.targetFactor_congr_loop t σ 0 fun x hx => ?_
  have hx01 : x = 0 ∨ x = 1 :=
    GE.vertexLeft_target_halfEdge f x (by rw [hx]; rfl)
  have hx' : x ∈ ({0, 3, 1, 10, 7, 11} : Finset (Fin 12)) := by
    rcases hx01 with h | h <;> subst h <;> simp
  rw [GE.Term.vertexMom, GE.Term.vertexMom, hx, hv, GE.MomSub.id_apply, GE.MomSub.id_apply]
  simp only [GE.lineMomentum, GE.hardMap_eq_freeShift u dir lsq ℓ hk hi hfree hlsub m]
  congr 1
  refine GE.zlin_congr_nonzero _ fun j hj => ?_
  have hs : GE.freeShift u m j = 0 := by
    unfold GE.freeShift
    split_ifs with hc
    · rfl
    · exfalso
      have hj1 := (GE.vertexLeft_cutLoop_eq_false_iff f u hc0 hc1 j).1 (by simpa using hc)
      subst hj1
      exact hj (vertexLeft_loopCoeff_one_eq_zero f t.route htc0 x hx')
  rw [hs, add_zero]

/-- **[R.15a.3.p3.A6.2] The target factor at the hard map does not move with `m`:** on
`vertexLeft` with the canonical coordinates and the identity substitution at the target vertex `0`,
the target legs `0`, `1` carry no loop `1` ([R.15a.3.p3.h5zz38]), and the free loop is loop `1`, so
their vertex momenta are the same at every point of the hard-cut fibre. -/
theorem vertexLeft_targetFactor_hardMap (f : Fin th.nf) (t : GE.Term (CtGraphs.vertexLeft f))
    (hc0 : t.route.coord ⟨0, by simp [FGraph.loops]⟩ = 1)
    (hc1 : t.route.coord ⟨1, by simp [FGraph.loops]⟩ = 4)
    (hv : t.vsub 0 = GE.MomSub.id _) [Unique (GE.FreeLoop t)]
    (dir : Fin (CtGraphs.vertexLeft f).g.loops → ℤ) (lsq : ℝ)
    (ℓ : LoopMomenta (CtGraphs.vertexLeft f)) {k₀ : Fin (CtGraphs.vertexLeft f).g.loops}
    {i : Fin (GE.cutReps (Γ := CtGraphs.vertexLeft f)).length} (hk : t.hardPlus = some k₀)
    (hi : GE.hardCut t k₀ = some i)
    (hfree : ∀ (i : Fin (GE.cutReps (Γ := CtGraphs.vertexLeft f)).length)
      (j : Fin (CtGraphs.vertexLeft f).g.loops), GE.cutLoop t j = false →
      t.route.loopCoeff ((GE.cutReps (Γ := CtGraphs.vertexLeft f)).get i) j = 0)
    (hlsub : ∀ j', GE.cutLoop t j' = false →
      ∑ j, (t.route.loopCoeff ((GE.cutReps (Γ := CtGraphs.vertexLeft f)).get i) j : ℝ) *
        (t.lsub ((GE.cutReps (Γ := CtGraphs.vertexLeft f)).get i) j j').minus = 0)
    (σ : GE.Assign (CtGraphs.vertexLeft f)) (m : GE.FreeLoop t → ℝ) :
    GE.targetFactor t σ (GE.hardMap t dir lsq ℓ m).1 0 =
      GE.targetFactor t σ (GE.hardMap t dir lsq ℓ 0).1 0 := by
  refine GE.targetFactor_congr_loop t σ 0 fun x hx => ?_
  have hx01 : x = 0 ∨ x = 1 :=
    GE.vertexLeft_target_halfEdge f x (by rw [hx]; rfl)
  have hx' : x ∈ ({0, 3, 1, 10, 7, 11} : Finset (Fin 12)) := by
    rcases hx01 with h | h <;> subst h <;> simp
  rw [GE.Term.vertexMom, GE.Term.vertexMom, hx, hv, GE.MomSub.id_apply, GE.MomSub.id_apply]
  simp only [GE.lineMomentum, GE.hardMap_eq_freeShift t dir lsq ℓ hk hi hfree hlsub m]
  congr 1
  refine GE.zlin_congr_nonzero _ fun j hj => ?_
  have hs : GE.freeShift t m j = 0 := by
    unfold GE.freeShift
    split_ifs with hc
    · rfl
    · exfalso
      have hj1 := (GE.vertexLeft_cutLoop_eq_false_iff f t hc0 hc1 j).1 (by simpa using hc)
      subst hj1
      exact hj (vertexLeft_loopCoeff_one_eq_zero f t.route hc0 x hx')
  rw [hs, add_zero]

/-! ### `S₁`, `S₂` along an abstract minus-shift family -/

/-- **[R.15a.3.p3.A6.2] `S₁` along a minus-shift family** ([R.15a.3.p3.A6.1]
`vertexLeftS1_hardMap_k` for any loop momenta `L m` whose line momenta are the minus shifts
`p_h(L 0).minusShift (m · s_h)`; instances: `hardMap t` with `t.propMom`, and `hardMap t` with
`t.factorTerm.propMom`). -/
theorem vertexLeftS1_shift_k (f : Fin th.nf) (t : GE.Term (CtGraphs.vertexLeft f))
    {ι : Type*} [Unique ι] (L : (ι → ℝ) → GE.FullLoop (CtGraphs.vertexLeft f))
    (s : Fin (CtGraphs.vertexLeft f).g.nH → ℝ)
    (hsh : ∀ m h, t.propMom h (L m) = (t.propMom h (L 0)).minusShift (m default * s h))
    (m : ι → ℝ) (H : GE.HardSplit (CtGraphs.vertexLeft f)) (hH : H.loops = L m) (η : ℝ) (d c : ℂ)
    (ab : ℂ × ℂ) :
    vertexLeftS1 f t H η d c (t.propMom 4 H.loops) ab =
      c * (vertexLeftN1k (t.kin.charge f) d (t.propMom 4 (L 0)) t.kin.projectorP
          (t.propMom 2 (L 0)) (t.propMom 5 (L 0)) (t.propMom 7 (L 0)) (s 4) (s 5) (s 7) ab).eval
          ((m default : ℝ) : ℂ) *
        ((Model.SM.feynmanDenom true (GE.sqD t H 5) η)⁻¹ *
          (Model.SM.feynmanDenom true (GE.sqD t H 2) η)⁻¹) := by
  have e := fun h => hsh m h
  rw [vertexLeftS1_eq, hH, e 2, e 4, e 5, e 7, LC.dot_wilsonDir_left]
  simp only [vertexLeftN1k, eval_mul, eval_add, eval_sub, eval_C, lcTr4Poly_eval, lcTr6Poly_eval,
    LC.minusShift_mul_zero]
  simp only [LC.minusShift]
  ring

/-- **[R.15a.3.p3.A6.2] `S₂` along a minus-shift family** ([R.15a.3.p3.A6.1]
`vertexLeftS2_hardMap_k` for an abstract minus-shift family `L`). -/
theorem vertexLeftS2_shift_k (f : Fin th.nf) (t : GE.Term (CtGraphs.vertexLeft f))
    {ι : Type*} [Unique ι] (L : (ι → ℝ) → GE.FullLoop (CtGraphs.vertexLeft f))
    (s : Fin (CtGraphs.vertexLeft f).g.nH → ℝ)
    (hsh : ∀ m h, t.propMom h (L m) = (t.propMom h (L 0)).minusShift (m default * s h))
    (m : ι → ℝ) (H : GE.HardSplit (CtGraphs.vertexLeft f)) (hH : H.loops = L m)
    (hx : H.extra = false) (η : ℝ) (d c : ℂ) (ab : ℂ × ℂ) (hins : ∀ h, t.ins h = 1) (hres : ∀ e, t.res e = none)
    (h5 : GE.ltCoeff t H.dir 5 = 0) (h7 : GE.ltCoeff t H.dir 7 = 0) :
    vertexLeftS2 f t H η d c (t.propMom 4 H.loops) ab =
      c * (vertexLeftN2k (t.kin.charge f) d
          ((H.lsq : ℂ) * (GE.ltCoeff t H.dir 4 * GE.ltCoeff t H.dir 2 / (d - 2)))
          (t.propMom 4 (L 0)) t.kin.projectorP
          (t.propMom 2 (L 0)) (t.propMom 5 (L 0)) (t.propMom 7 (L 0))
          (s 4) (s 2) (s 5) (s 7) ab).eval ((m default : ℝ) : ℂ) *
        ((Model.SM.feynmanDenom true (GE.sqD t H 5) η)⁻¹ *
          (Model.SM.feynmanDenom true (GE.sqD t H 2) η)⁻¹) := by
  have e := fun h => hsh m h
  rw [vertexLeftS2_eq f t H hx η d c _ ab hins hres h5 h7, hH, e 2, e 4, e 5, e 7, vertexLeftC2]
  simp only [vertexLeftN2k, eval_mul, eval_add, eval_sub, eval_C, lcTr4Poly_eval, lcTr6Poly_eval,
    lcTr8Poly_eval, LC.minusShift_mul_zero]
  ring

/-- **[R.15a.3.p3.A6.2]** Along a minus-shift family, a line with slope `0` has a constant
squared momentum ([R.15a.3.p3.h5zz47] `sqD_hardMap_of_freeSlope_zero` for an abstract family). -/
theorem sqD_shift_of_slope_zero {nf : ℕ} {Γ : CutGraph nf} (t : GE.Term Γ)
    {ι : Type*} [Unique ι] (L : (ι → ℝ) → GE.FullLoop Γ) (s : Fin Γ.g.nH → ℝ)
    (hsh : ∀ m h, t.propMom h (L m) = (t.propMom h (L 0)).minusShift (m default * s h))
    (dir : Fin Γ.g.loops → ℤ) (lsq : ℝ) (e : Bool) (h : Fin Γ.g.nH) (hs : s h = 0) (m : ι → ℝ) :
    GE.sqD t ⟨dir, L m, lsq, e⟩ h = GE.sqD t ⟨dir, L 0, lsq, e⟩ h := by
  have hp : t.propMom h (L m) = t.propMom h (L 0) := by
    rw [hsh m h, hs, LC.minusShift_mul_zero]
  simp only [GE.sqD, hp]

/-- **[R.15a.3.p3.A6.2] `hG` for `S₁` along a minus-shift family** ([R.15a.3.p3.h5zz48]
`vertexLeftS1_hG_k` for an abstract family `L`, slopes of lines `5`, `7` zero). -/
theorem vertexLeftS1_hG_shift_k (f : Fin th.nf) (t : GE.Term (CtGraphs.vertexLeft f))
    {ι : Type*} [Unique ι] (L : (ι → ℝ) → GE.FullLoop (CtGraphs.vertexLeft f))
    (s : Fin (CtGraphs.vertexLeft f).g.nH → ℝ)
    (hsh : ∀ m h, t.propMom h (L m) = (t.propMom h (L 0)).minusShift (m default * s h))
    (hs5 : s 5 = 0) (hs7 : s 7 = 0) (dir : Fin (CtGraphs.vertexLeft f).g.loops → ℤ) (lsq : ℝ)
    (e : Bool) (η : ℝ) (d c₀ : ℂ) (ab : ℂ × ℂ) (m : ι → ℝ) :
    vertexLeftS1 f t ⟨dir, L m, lsq, e⟩ η d
        (c₀ * (Model.SM.feynmanDenom true (GE.sqD t ⟨dir, L m, lsq, e⟩ 4) η)⁻¹)
        (t.propMom 4 (L m)) ab =
      (C (c₀ * (Model.SM.feynmanDenom true (GE.sqD t ⟨dir, L 0, lsq, e⟩ 5) η)⁻¹) *
        vertexLeftN1k (t.kin.charge f) d (t.propMom 4 (L 0)) t.kin.projectorP
          (t.propMom 2 (L 0)) (t.propMom 5 (L 0)) (t.propMom 7 (L 0)) (s 4) 0 0 ab).eval
          ((m default : ℝ) : ℂ) /
        ∏ j, Model.SM.feynmanDenom true
          (GE.sqD t ⟨dir, L m, lsq, e⟩ (vertexLeftDenLines f j)) η := by
  rw [vertexLeftS1_shift_k f t L s hsh m ⟨dir, L m, lsq, e⟩ rfl, hs5, hs7,
    sqD_shift_of_slope_zero t L s hsh dir lsq e 5 hs5 m]
  simp only [Fin.prod_univ_two, vertexLeftDenLines, Matrix.cons_val_zero, Matrix.cons_val_one,
    eval_mul, eval_C, div_eq_mul_inv, mul_inv]
  ring

/-- **[R.15a.3.p3.A6.2] `hG` for `S₂` along a minus-shift family** ([R.15a.3.p3.h5zz48]
`vertexLeftS2_hG_k` for an abstract family `L`, slopes of lines `5`, `7` zero). -/
theorem vertexLeftS2_hG_shift_k (f : Fin th.nf) (t : GE.Term (CtGraphs.vertexLeft f))
    {ι : Type*} [Unique ι] (L : (ι → ℝ) → GE.FullLoop (CtGraphs.vertexLeft f))
    (s : Fin (CtGraphs.vertexLeft f).g.nH → ℝ)
    (hsh : ∀ m h, t.propMom h (L m) = (t.propMom h (L 0)).minusShift (m default * s h))
    (hs5 : s 5 = 0) (hs7 : s 7 = 0) (dir : Fin (CtGraphs.vertexLeft f).g.loops → ℤ) (lsq : ℝ)
    (η : ℝ) (d c₀ : ℂ) (ab : ℂ × ℂ) (hins : ∀ h, t.ins h = 1) (hres : ∀ e, t.res e = none)
    (h5 : GE.ltCoeff t dir 5 = 0) (h7 : GE.ltCoeff t dir 7 = 0) (m : ι → ℝ) :
    vertexLeftS2 f t ⟨dir, L m, lsq, false⟩ η d
        (c₀ * (Model.SM.feynmanDenom true (GE.sqD t ⟨dir, L m, lsq, false⟩ 4) η)⁻¹)
        (t.propMom 4 (L m)) ab =
      (C (c₀ * (Model.SM.feynmanDenom true (GE.sqD t ⟨dir, L 0, lsq, false⟩ 5) η)⁻¹) *
        vertexLeftN2k (t.kin.charge f) d
          ((lsq : ℂ) * (GE.ltCoeff t dir 4 * GE.ltCoeff t dir 2 / (d - 2)))
          (t.propMom 4 (L 0)) t.kin.projectorP
          (t.propMom 2 (L 0)) (t.propMom 5 (L 0)) (t.propMom 7 (L 0))
          (s 4) (s 2) 0 0 ab).eval ((m default : ℝ) : ℂ) /
        ∏ j, Model.SM.feynmanDenom true
          (GE.sqD t ⟨dir, L m, lsq, false⟩ (vertexLeftDenLines f j)) η := by
  rw [vertexLeftS2_shift_k f t L s hsh m ⟨dir, L m, lsq, false⟩ rfl rfl η d
      (c₀ * (Model.SM.feynmanDenom true (GE.sqD t ⟨dir, L m, lsq, false⟩ 4) η)⁻¹) ab hins hres h5 h7,
    hs5, hs7, sqD_shift_of_slope_zero t L s hsh dir lsq false 5 hs5 m]
  simp only [Fin.prod_univ_two, vertexLeftDenLines, Matrix.cons_val_zero, Matrix.cons_val_one,
    eval_mul, eval_C, div_eq_mul_inv, mul_inv]
  ring

/-! ### The gluon line `3`–`4` of the factor term -/

/-- **[R.15a.3.p3.A6.2] `hg` of [R.15a.3.p3.A6.2] `vertexLeft_preIntegrandD_T1V_S1` on the factor
term** ([R.15a.3.p3.h5z9] `vertexLeft_gluonTermsD_line34` read with `u.factorTerm`, which has the same
gluon numerators): the single K-gluon term with coefficient `c₀ / den(p₄)`,
`c₀ = sideConj(−i) / (n·(−p₄))`, and `k = p₄`. -/
theorem vertexLeft_gluonTermsD_line34_factorTerm (f : Fin th.nf) {b u : GE.Term (CtGraphs.vertexLeft f)}
    (hu : u ∈ (approxTerm {0, 3} b).support) (hg : b.gnum 4 ≠ .kGluon)
    (H : GE.HardSplit (CtGraphs.vertexLeft f)) (η : ℝ) :
    GE.gluonTermsD u.factorTerm H η 4 =
      [(Chain.sideConj true (-Complex.I) *
          (1 / (LC.dot wilsonDir (GE.lcNeg (u.factorTerm.propMom 4 H.loops)) : ℂ)) *
          (Model.SM.feynmanDenom true (GE.sqD u.factorTerm H 4) η)⁻¹,
        .lin [(1, [Chain.Atom.vec (GE.cvec wilsonDir)])],
        .lin (GE.fsmul (-1) (GE.momLine u.factorTerm H 4 (u.factorTerm.propMom 4 H.loops))))] := by
  obtain ⟨g9, g4⟩ := vertexLeft_gnum f hu
  have hp : (CtGraphs.vertexLeft f).g.pair 4 = 9 := rfl
  have hc : GE.Canon.isCut (CtGraphs.vertexLeft f) 4 = false := rfl
  have hs : (CtGraphs.vertexLeft f).side ((CtGraphs.vertexLeft f).g.vtx 4) = true := rfl
  have hg1 : u.factorTerm.gnum 4 ≠ .kGluon := g4 ▸ hg
  have hg9 : u.factorTerm.gnum ((CtGraphs.vertexLeft f).g.pair 4) = .kGluon := hp ▸ g9
  rw [GE.gluonTermsD_kGluon_pair u.factorTerm H η 4 hc hg1 hg9, hs, div_eq_mul_inv,
    mul_right_comm]

/-- **[R.15a.3.p3.A6.2]** `n·(−p)` does not see a minus shift of `p` (`n·p = p⁺`), so the
coefficient `c₀` of the K-gluon term is constant along a minus-shift family. -/
theorem dot_wilsonDir_lcNeg_minusShift (p : LC) (x : ℝ) :
    LC.dot wilsonDir (GE.lcNeg (p.minusShift x)) = LC.dot wilsonDir (GE.lcNeg p) := by
  rw [LC.dot_wilsonDir_left, LC.dot_wilsonDir_left]
  rfl

/-! ### `T₁V` pre-integrand on the hard-cut fibre of `t₁` -/

/-- **[R.15a.3.p3.A6.2] `T₁V` pre-integrand at `hardMap t₁`** (steps (a)–(c) of B62's A6 plan):
on the hard-cut fibre of `t₁`, `preIntegrandD t₁ = K · (∑σ …)(m = 0) · (C a · N₁ₖ).eval m / ∏ den`,
with the σ sum and `a = c₀ / den(p₅)` constant in `m`, and `N₁ₖ` of degree at most one
([R.15a.3.p3.A6.1] `vertexLeftS1k_hdeg`): the `hG` input of [R.15a.3.p3.h5zz33] for `t₁`. -/
theorem vertexLeft_preIntegrandD_T1V_hardMap (f : Fin th.nf)
    {b t₀ t₁ t₂ : GE.Term (CtGraphs.vertexLeft f)}
    (hb : b.pairProj = []) (hpdf : b.kin.pdf = none) (h₀ : t₀ ∈ (approxTerm {0} b).support)
    (h₁ : t₁ ∈ (approxTerm {0, 3} b).support) (h₂ : t₂ ∈ (approxTerm {0, 3} t₀).support)
    (hgn : b.gnum 4 ≠ .kGluon)
    (hc0 : t₁.route.coord ⟨0, by simp [FGraph.loops]⟩ = 1)
    (hc1 : t₁.route.coord ⟨1, by simp [FGraph.loops]⟩ = 4)
    (hv : t₁.vsub 0 = GE.MomSub.id _) [Unique (GE.FreeLoop t₁)]
    (dir : Fin (CtGraphs.vertexLeft f).g.loops → ℤ) (lsq : ℝ)
    (ℓ : LoopMomenta (CtGraphs.vertexLeft f)) {k₀ : Fin (CtGraphs.vertexLeft f).g.loops}
    {i : Fin (GE.cutReps (Γ := CtGraphs.vertexLeft f)).length} (hk : t₁.hardPlus = some k₀)
    (hi : GE.hardCut t₁ k₀ = some i)
    (hfree : ∀ (i : Fin (GE.cutReps (Γ := CtGraphs.vertexLeft f)).length)
      (j : Fin (CtGraphs.vertexLeft f).g.loops), GE.cutLoop t₁ j = false →
      t₁.route.loopCoeff ((GE.cutReps (Γ := CtGraphs.vertexLeft f)).get i) j = 0)
    (hlsub : ∀ j', GE.cutLoop t₁ j' = false →
      ∑ j, (t₁.route.loopCoeff ((GE.cutReps (Γ := CtGraphs.vertexLeft f)).get i) j : ℝ) *
        (t₁.lsub ((GE.cutReps (Γ := CtGraphs.vertexLeft f)).get i) j j').minus = 0)
    (hins : ∀ h, t₁.ins h = 1) (hres : ∀ e, t₁.res e = none) (h5 : GE.ltCoeff t₁.factorTerm dir 5 = 0)
    (h7 : GE.ltCoeff t₁.factorTerm dir 7 = 0)
    (hs5 : GE.freeSlope t₁ 5 (default : GE.FreeLoop t₁).1 = 0)
    (hs7 : GE.freeSlope t₁ 7 (default : GE.FreeLoop t₁).1 = 0)
    (e : Bool) (η : ℝ) (d : ℂ) (m : GE.FreeLoop t₁ → ℝ) :
    GE.preIntegrandD t₁ ⟨dir, (GE.hardMap t₁ dir lsq ℓ m).1, lsq, e⟩ η d =
      1 / ((Nat.factorial (CtGraphs.vertexLeft f).g.nV : ℂ) *
          (Nat.factorial (CtGraphs.vertexLeft f).g.nH : ℂ)) * (1 / (4 * Real.pi : ℂ)) *
        (-1 : ℂ) ^ GE.closedFermionLoops (Γ := CtGraphs.vertexLeft f) *
        (∑ σ ∈ Finset.univ.filter (fun σ : GE.Assign (CtGraphs.vertexLeft f) => GE.tgtSpinOnly σ),
          GE.colorFactorD t₁ σ * GE.targetFactor t₁ σ (GE.hardMap t₁ dir lsq ℓ 0).1 0 *
            DiracModel4.γ (GE.cvec ⟨0, 1, 0⟩)
              (GE.spin4 ((CtGraphs.vertexLeft f).g.field 1) (σ 1).1)
              (GE.spin4 ((CtGraphs.vertexLeft f).g.field 0) (σ 0).1)) *
        ((C (Chain.sideConj true (-Complex.I) *
            (1 / (LC.dot wilsonDir (GE.lcNeg (t₁.factorTerm.propMom 4 (GE.hardMap t₁ dir lsq ℓ 0).1)) : ℂ)) *
            (Model.SM.feynmanDenom true
              (GE.sqD t₁.factorTerm ⟨dir, (GE.hardMap t₁ dir lsq ℓ 0).1, lsq, e⟩ 5) η)⁻¹) *
          vertexLeftN1k (t₁.factorTerm.kin.charge f) d
            (t₁.factorTerm.propMom 4 (GE.hardMap t₁ dir lsq ℓ 0).1) t₁.factorTerm.kin.projectorP
            (t₁.factorTerm.propMom 2 (GE.hardMap t₁ dir lsq ℓ 0).1)
            (t₁.factorTerm.propMom 5 (GE.hardMap t₁ dir lsq ℓ 0).1)
            (t₁.factorTerm.propMom 7 (GE.hardMap t₁ dir lsq ℓ 0).1)
            (GE.freeSlope t₁ 4 (default : GE.FreeLoop t₁).1) 0 0
            (GE.photonSplit d t₁.factorTerm.kin.projectorP t₁.factorTerm.kin.q t₁.kin.Q
              t₁.kin.i)).eval ((m default : ℝ) : ℂ) /
          ∏ j, Model.SM.feynmanDenom true
            (GE.sqD t₁.factorTerm ⟨dir, (GE.hardMap t₁ dir lsq ℓ m).1, lsq, e⟩
              (vertexLeftDenLines f j)) η) := by
  have hsh : ∀ (m' : GE.FreeLoop t₁ → ℝ) h,
      t₁.factorTerm.propMom h ((fun m'' => (GE.hardMap t₁ dir lsq ℓ m'').1) m') =
        (t₁.factorTerm.propMom h ((fun m'' => (GE.hardMap t₁ dir lsq ℓ m'').1) 0)).minusShift
          (m' default * (fun h => GE.freeSlope t₁ h (default : GE.FreeLoop t₁).1) h) :=
    fun m' h => GE.propMom_factorTerm_hardMap_minusShift t₁ dir lsq ℓ hk hi hfree hlsub m' h
  have hG := vertexLeftS1_hG_shift_k f t₁.factorTerm (fun m'' => (GE.hardMap t₁ dir lsq ℓ m'').1)
    (fun h => GE.freeSlope t₁ h (default : GE.FreeLoop t₁).1) hsh hs5 hs7 dir lsq e η d
    (Chain.sideConj true (-Complex.I) *
      (1 / (LC.dot wilsonDir (GE.lcNeg (t₁.factorTerm.propMom 4 (GE.hardMap t₁ dir lsq ℓ 0).1)) : ℂ)))
    (GE.photonSplit d t₁.factorTerm.kin.projectorP t₁.factorTerm.kin.q t₁.kin.Q t₁.kin.i) m
  have hdot : LC.dot wilsonDir (GE.lcNeg (t₁.factorTerm.propMom 4 (GE.hardMap t₁ dir lsq ℓ m).1)) =
      LC.dot wilsonDir (GE.lcNeg (t₁.factorTerm.propMom 4 (GE.hardMap t₁ dir lsq ℓ 0).1)) := by
    rw [hsh m 4, dot_wilsonDir_lcNeg_minusShift]
  have hT := fun σ => vertexLeft_targetFactor_hardMap f t₁ hc0 hc1 hv dir lsq ℓ hk hi hfree hlsub σ m
  have hP := vertexLeft_preIntegrandD_T1V_S1 f hb hpdf h₀ h₁ h₂
    ⟨dir, (GE.hardMap t₁ dir lsq ℓ m).1, lsq, e⟩ η d _ _ hins hres h5 h7
    (vertexLeft_gluonTermsD_line34_factorTerm f h₁ hgn ⟨dir, (GE.hardMap t₁ dir lsq ℓ m).1, lsq, e⟩ η)
  rw [hP]
  dsimp only at hG ⊢
  rw [hdot, hG]
  simp only [hT]

/-- **[R.15a.3.p3.A6.2] `T₀T₁V` pre-integrand at `hardMap t₂`** (the `t₂` analogue of
`vertexLeft_preIntegrandD_T1V_hardMap`): `preIntegrandD t₂ = K · (∑σ …)(m = 0) · (C a · N₂ₖ).eval m
/ ∏ den / 2`, with the same σ sum (of `t₁`) evaluated on the hard-cut fibre of `t₂`. -/
theorem vertexLeft_preIntegrandD_T0T1V_hardMap (f : Fin th.nf)
    {b t₀ t₁ t₂ : GE.Term (CtGraphs.vertexLeft f)} (hres : ∀ e, t₁.res e = none)
    (hb : b.pairProj = []) (hpdf : b.kin.pdf = none) (h₀ : t₀ ∈ (approxTerm {0} b).support)
    (h₁ : t₁ ∈ (approxTerm {0, 3} b).support) (h₂ : t₂ ∈ (approxTerm {0, 3} t₀).support)
    (hgn : t₀.gnum 4 ≠ .kGluon)
    (htc0 : t₁.route.coord ⟨0, by simp [FGraph.loops]⟩ = 1)
    (hc0 : t₂.route.coord ⟨0, by simp [FGraph.loops]⟩ = 1)
    (hc1 : t₂.route.coord ⟨1, by simp [FGraph.loops]⟩ = 4)
    (hv : t₁.vsub 0 = GE.MomSub.id _) [Unique (GE.FreeLoop t₂)]
    (dir : Fin (CtGraphs.vertexLeft f).g.loops → ℤ) (lsq : ℝ)
    (ℓ : LoopMomenta (CtGraphs.vertexLeft f)) {k₀ : Fin (CtGraphs.vertexLeft f).g.loops}
    {i : Fin (GE.cutReps (Γ := CtGraphs.vertexLeft f)).length} (hk : t₂.hardPlus = some k₀)
    (hi : GE.hardCut t₂ k₀ = some i)
    (hfree : ∀ (i : Fin (GE.cutReps (Γ := CtGraphs.vertexLeft f)).length)
      (j : Fin (CtGraphs.vertexLeft f).g.loops), GE.cutLoop t₂ j = false →
      t₂.route.loopCoeff ((GE.cutReps (Γ := CtGraphs.vertexLeft f)).get i) j = 0)
    (hlsub : ∀ j', GE.cutLoop t₂ j' = false →
      ∑ j, (t₂.route.loopCoeff ((GE.cutReps (Γ := CtGraphs.vertexLeft f)).get i) j : ℝ) *
        (t₂.lsub ((GE.cutReps (Γ := CtGraphs.vertexLeft f)).get i) j j').minus = 0)
    (hins₁ : ∀ h, t₁.ins h = 1) (hres₁ : ∀ e, t₁.res e = none) (hins₂ : ∀ h, t₂.ins h = 1) (hres₂ : ∀ e, t₂.res e = none)
    (h5 : GE.ltCoeff t₂.factorTerm dir 5 = 0) (h7 : GE.ltCoeff t₂.factorTerm dir 7 = 0)
    (hs5 : GE.freeSlope t₂ 5 (default : GE.FreeLoop t₂).1 = 0)
    (hs7 : GE.freeSlope t₂ 7 (default : GE.FreeLoop t₂).1 = 0)
    (η : ℝ) (d : ℂ) (m : GE.FreeLoop t₂ → ℝ) :
    GE.preIntegrandD t₂ ⟨dir, (GE.hardMap t₂ dir lsq ℓ m).1, lsq, false⟩ η d =
      1 / ((Nat.factorial (CtGraphs.vertexLeft f).g.nV : ℂ) *
          (Nat.factorial (CtGraphs.vertexLeft f).g.nH : ℂ)) * (1 / (4 * Real.pi : ℂ)) *
        (-1 : ℂ) ^ GE.closedFermionLoops (Γ := CtGraphs.vertexLeft f) *
        (∑ σ ∈ Finset.univ.filter (fun σ : GE.Assign (CtGraphs.vertexLeft f) => GE.tgtSpinOnly σ),
          GE.colorFactorD t₁ σ * GE.targetFactor t₁ σ (GE.hardMap t₂ dir lsq ℓ 0).1 0 *
            DiracModel4.γ (GE.cvec ⟨0, 1, 0⟩)
              (GE.spin4 ((CtGraphs.vertexLeft f).g.field 1) (σ 1).1)
              (GE.spin4 ((CtGraphs.vertexLeft f).g.field 0) (σ 0).1)) *
        (((C (Chain.sideConj true (-Complex.I) *
            (1 / (LC.dot wilsonDir (GE.lcNeg (t₂.factorTerm.propMom 4 (GE.hardMap t₂ dir lsq ℓ 0).1)) : ℂ)) *
            (Model.SM.feynmanDenom true
              (GE.sqD t₂.factorTerm ⟨dir, (GE.hardMap t₂ dir lsq ℓ 0).1, lsq, false⟩ 5) η)⁻¹) *
          vertexLeftN2k (t₂.factorTerm.kin.charge f) d
            ((lsq : ℂ) * (GE.ltCoeff t₂.factorTerm dir 4 * GE.ltCoeff t₂.factorTerm dir 2 / (d - 2)))
            (t₂.factorTerm.propMom 4 (GE.hardMap t₂ dir lsq ℓ 0).1) t₂.factorTerm.kin.projectorP
            (t₂.factorTerm.propMom 2 (GE.hardMap t₂ dir lsq ℓ 0).1)
            (t₂.factorTerm.propMom 5 (GE.hardMap t₂ dir lsq ℓ 0).1)
            (t₂.factorTerm.propMom 7 (GE.hardMap t₂ dir lsq ℓ 0).1)
            (GE.freeSlope t₂ 4 (default : GE.FreeLoop t₂).1)
            (GE.freeSlope t₂ 2 (default : GE.FreeLoop t₂).1) 0 0
            (GE.photonSplit d t₁.factorTerm.kin.projectorP t₁.factorTerm.kin.q t₁.kin.Q
              t₁.kin.i)).eval ((m default : ℝ) : ℂ) /
          ∏ j, Model.SM.feynmanDenom true
            (GE.sqD t₂.factorTerm ⟨dir, (GE.hardMap t₂ dir lsq ℓ m).1, lsq, false⟩
              (vertexLeftDenLines f j)) η) / 2) := by
  have hsh : ∀ (m' : GE.FreeLoop t₂ → ℝ) h,
      t₂.factorTerm.propMom h ((fun m'' => (GE.hardMap t₂ dir lsq ℓ m'').1) m') =
        (t₂.factorTerm.propMom h ((fun m'' => (GE.hardMap t₂ dir lsq ℓ m'').1) 0)).minusShift
          (m' default * (fun h => GE.freeSlope t₂ h (default : GE.FreeLoop t₂).1) h) :=
    fun m' h => GE.propMom_factorTerm_hardMap_minusShift t₂ dir lsq ℓ hk hi hfree hlsub m' h
  have hG := vertexLeftS2_hG_shift_k f t₂.factorTerm (fun m'' => (GE.hardMap t₂ dir lsq ℓ m'').1)
    (fun h => GE.freeSlope t₂ h (default : GE.FreeLoop t₂).1) hsh hs5 hs7 dir lsq η d
    (Chain.sideConj true (-Complex.I) *
      (1 / (LC.dot wilsonDir (GE.lcNeg (t₂.factorTerm.propMom 4 (GE.hardMap t₂ dir lsq ℓ 0).1)) : ℂ)))
    (GE.photonSplit d t₁.factorTerm.kin.projectorP t₁.factorTerm.kin.q t₁.kin.Q t₁.kin.i)
    hins₂ hres₂ h5 h7 m
  have hdot : LC.dot wilsonDir (GE.lcNeg (t₂.factorTerm.propMom 4 (GE.hardMap t₂ dir lsq ℓ m).1)) =
      LC.dot wilsonDir (GE.lcNeg (t₂.factorTerm.propMom 4 (GE.hardMap t₂ dir lsq ℓ 0).1)) := by
    rw [hsh m 4, dot_wilsonDir_lcNeg_minusShift]
  have hT := fun σ =>
    vertexLeft_targetFactor_hardMap_of f t₁ t₂ htc0 hc0 hc1 hv dir lsq ℓ hk hi hfree hlsub σ m
  have hP := vertexLeft_preIntegrandD_T0T1V_S2 f hb hpdf h₀ h₁ h₂
    ⟨dir, (GE.hardMap t₂ dir lsq ℓ m).1, lsq, false⟩ rfl η d _ _ hins₁ hres₁ hins₂ hres₂ h5 h7
    (vertexLeft_gluonTermsD_line34_factorTerm f h₂ hgn
      ⟨dir, (GE.hardMap t₂ dir lsq ℓ m).1, lsq, false⟩ η)
  rw [hP]
  dsimp only at hG ⊢
  rw [hdot, hG]
  simp only [hT]

end DISFact
