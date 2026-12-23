import DISFact.Assembly.Archive.UVPlusValues
import DISFact.Assembly.Archive.UVCancelVertexLeftAntiNum

/-!
# [R.15a.3.p3] `hG`, `hx`, `hinj` of the antiquark graph on approximated terms (B62, route (Q))

[R.15a.3.p3.h5zz48] and [R.15a.3.p3.h5zz50] on `vertexLeftQ true f`. The vertices, pairing and
sides of `vertexLeftQ a f` do not depend on `a`, so the inflow and substitution facts hold over `Q`;
the anti graph uses the den lines `6`, `4` (`antiVertexLeftDenLines`) and the zero-slope lines `8`, `7`.

**Archived 2026-12-23** (B99 A-4d): only about the old values in `(l⁺, l_T)` (`uvBarInputPlus` [R.15a.3.p2.v88b]), no longer the evaluator's.
-/

namespace DISFact

open Polynomial

variable {th : QCDTheory}

/-- **[R.15a.3.p3.h5zz48]** Over `Q`: on every term of `approxTerm {0, 3} t` the substitutions of
lines `5`, `7`, `8` (both ends outside `A = {0, 3}`) have zero minus entries (all loops are inflow
loops, `inflowLoops_vertexLeftQ_targetVertex`). -/
theorem vertexLeftQ_approxTerm_lsub_minus (a : Bool) (f : Fin th.nf)
    (t : GE.Term (CtGraphs.vertexLeftQ a f)) :
    ∀ u ∈ (approxTerm {0, 3} t).support,
      ∀ h ∈ ({5, 7, 8} : Finset (Fin (CtGraphs.vertexLeftQ a f).g.nH)), ∀ j k,
      (u.lsub h j k).minus = 0 := by
  intro u hu h hh j k
  rw [approxTerm_support_lsub _ t u hu]
  have hin : j ∈ inflowLoops t.route {0, 3} := by
    rw [CtGraphs.inflowLoops_vertexLeftQ_targetVertex a f t.route]; exact Finset.mem_univ j
  have hout : (CtGraphs.vertexLeftQ a f).g.vtx h ∉ ({0, 3} : Finset (Fin 5)) ∧
      (CtGraphs.vertexLeftQ a f).g.vtx ((CtGraphs.vertexLeftQ a f).g.pair h) ∉
        ({0, 3} : Finset (Fin 5)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hh
    rcases hh with rfl | rfl | rfl <;> simp (config := {decide := true})
  simp only [momProj]
  rw [ite_cond_eq_true _ _ (eq_true hout)]
  simp only [GE.MomSub.comp]
  refine Finset.sum_eq_zero fun m _ => ?_
  by_cases hjm : j = m
  · subst hjm
    simp [hardSub, hin, GE.CompScale.collinear]
  · simp [hardSub, hjm]

/-- **[R.15a.3.p3.h5zz48]** Over `Q`: on the factor term of every term of `approxTerm {0, 3} t`,
lines `5`, `7`, `8` have free slope `0` in every loop. -/
theorem vertexLeftQ_approxTerm_freeSlope (a : Bool) (f : Fin th.nf)
    (t : GE.Term (CtGraphs.vertexLeftQ a f)) :
    ∀ u ∈ (approxTerm {0, 3} t).support,
      ∀ h ∈ ({5, 7, 8} : Finset (Fin (CtGraphs.vertexLeftQ a f).g.nH)), ∀ j',
      GE.freeSlope u.factorTerm h j' = 0 := by
  intro u hu h hh j'
  refine Finset.sum_eq_zero fun j _ => ?_
  change _ * (u.lsub h j j').minus = 0
  rw [vertexLeftQ_approxTerm_lsub_minus a f t u hu h hh j j', mul_zero]

/-- **[R.15a.3.p3.h5zz48] `hG` for `S₁` on an approximated term of the antiquark graph**
(`antiVertexLeftS1_hG` with `hs8`, `hs7` discharged by `vertexLeftQ_approxTerm_freeSlope`). -/
theorem antiVertexLeftS1_hG_approx (f : Fin th.nf) (t₀ : GE.Term (CtGraphs.vertexLeftQ true f))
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
    (η : ℝ) (d c₀ : ℂ) (k : LC) (ab : ℂ × ℂ) (m : GE.FreeLoop u.factorTerm → ℝ) :
    antiVertexLeftS1 f u.factorTerm ⟨dir, (GE.hardMap u.factorTerm dir lsq ℓ m).1, lsq, e⟩ η d
        (c₀ * (Model.SM.feynmanDenom true
          (GE.sqD u.factorTerm ⟨dir, (GE.hardMap u.factorTerm dir lsq ℓ m).1, lsq, e⟩ 4) η)⁻¹) k ab =
      (C (c₀ * (Model.SM.feynmanDenom true
          (GE.sqD u.factorTerm ⟨dir, (GE.hardMap u.factorTerm dir lsq ℓ 0).1, lsq, e⟩ 8) η)⁻¹ *
        (vertexLeftN1 (u.factorTerm.kin.charge f) d k u.factorTerm.kin.projectorP
          (GE.lcNeg (u.factorTerm.propMom 6 (GE.hardMap u.factorTerm dir lsq ℓ 0).1))
          (GE.lcNeg (u.factorTerm.propMom 8 (GE.hardMap u.factorTerm dir lsq ℓ 0).1))
          (u.factorTerm.propMom 7 (GE.hardMap u.factorTerm dir lsq ℓ 0).1) 0 0 ab).eval
            ((0 : ℝ) : ℂ))).eval ((m default : ℝ) : ℂ) /
        ∏ j, Model.SM.feynmanDenom true
          (GE.sqD u.factorTerm ⟨dir, (GE.hardMap u.factorTerm dir lsq ℓ m).1, lsq, e⟩
            (antiVertexLeftDenLines f j)) η :=
  antiVertexLeftS1_hG f u.factorTerm dir lsq ℓ hk hi hfree hlsub
    (vertexLeftQ_approxTerm_freeSlope true f t₀ u hu 8 (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))) _)
    (vertexLeftQ_approxTerm_freeSlope true f t₀ u hu 7 (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)) _) e η d c₀ k ab m

/-- **[R.15a.3.p3.h5zz48] `hG` for `S₂` on an approximated term of the antiquark graph**
(`antiVertexLeftS2_hG` with `hs8`, `hs7` discharged by `vertexLeftQ_approxTerm_freeSlope`). -/
theorem antiVertexLeftS2_hG_approx (f : Fin th.nf) (t₀ : GE.Term (CtGraphs.vertexLeftQ true f))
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
    (η : ℝ) (d c₀ : ℂ) (k : LC) (ab : ℂ × ℂ) (hins : ∀ h, u.factorTerm.ins h = 1) (hres : ∀ e, u.factorTerm.res e = none)
    (h8 : GE.ltCoeff u.factorTerm dir 8 = 0) (h7 : GE.ltCoeff u.factorTerm dir 7 = 0)
    (m : GE.FreeLoop u.factorTerm → ℝ) :
    antiVertexLeftS2 f u.factorTerm ⟨dir, (GE.hardMap u.factorTerm dir lsq ℓ m).1, lsq, false⟩ η d
        (c₀ * (Model.SM.feynmanDenom true
          (GE.sqD u.factorTerm ⟨dir, (GE.hardMap u.factorTerm dir lsq ℓ m).1, lsq, false⟩ 4)
            η)⁻¹) k ab =
      (C (c₀ * (Model.SM.feynmanDenom true
          (GE.sqD u.factorTerm ⟨dir, (GE.hardMap u.factorTerm dir lsq ℓ 0).1, lsq, false⟩ 8)
            η)⁻¹) *
        vertexLeftN2 (u.factorTerm.kin.charge f) d
          ((lsq : ℂ) * (GE.ltCoeff u.factorTerm dir 4 * -GE.ltCoeff u.factorTerm dir 6 / (d - 2))) k
          u.factorTerm.kin.projectorP
          (GE.lcNeg (u.factorTerm.propMom 6 (GE.hardMap u.factorTerm dir lsq ℓ 0).1))
          (GE.lcNeg (u.factorTerm.propMom 8 (GE.hardMap u.factorTerm dir lsq ℓ 0).1))
          (u.factorTerm.propMom 7 (GE.hardMap u.factorTerm dir lsq ℓ 0).1)
          (-GE.freeSlope u.factorTerm 6 (default : GE.FreeLoop u.factorTerm).1) 0 0 ab).eval
            ((m default : ℝ) : ℂ) /
        ∏ j, Model.SM.feynmanDenom true
          (GE.sqD u.factorTerm ⟨dir, (GE.hardMap u.factorTerm dir lsq ℓ m).1, lsq, false⟩
            (antiVertexLeftDenLines f j)) η :=
  antiVertexLeftS2_hG f u.factorTerm dir lsq ℓ hk hi hfree hlsub
    (vertexLeftQ_approxTerm_freeSlope true f t₀ u hu 8 (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))) _)
    (vertexLeftQ_approxTerm_freeSlope true f t₀ u hu 7 (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)) _) η d c₀ k ab hins hres h8 h7 m

/-- **[R.15a.3.p3.h5zz50]** On the antiquark graph, loop `1` (the gluon) enters the gluon half-edge
`4` with coefficient `1` and the quark half-edge `6` (`1 → 3`, the pair of `2`) with `+1`
(`vertexLeft_loopCoeff_two_four` on the transported routing, `loopCoeff 6 = −loopCoeff 2`). -/
theorem antiVertexLeft_loopCoeff_six_four (f : Fin th.nf)
    (R : GE.MomentumRouting (CtGraphs.vertexLeftQ true f))
    (hc0 : R.coord ⟨0, by simp [FGraph.loops]⟩ = 1) (hc1 : R.coord ⟨1, by simp [FGraph.loops]⟩ = 4) :
    R.loopCoeff 4 ⟨1, by simp [FGraph.loops]⟩ = 1 ∧ R.loopCoeff 6 ⟨1, by simp [FGraph.loops]⟩ = 1 := by
  obtain ⟨c4, c2⟩ := vertexLeft_loopCoeff_two_four f
    (CtGraphs.routingOfFieldMap (CtGraphs.vertexLeft f) _ R) hc0 hc1
  have p2 := congrFun (R.pair_loop 2) ⟨1, by simp [FGraph.loops]⟩
  change R.loopCoeff 6 _ = -R.loopCoeff 2 _ at p2
  exact ⟨c4, by rw [p2, neg_eq_iff_eq_neg]; exact c2⟩

/-- **[R.15a.3.p3.h5zz50]** Antiquark graph: on the factor term of every term of
`approxTerm {0, 3} t`, with `t`'s minus column `1` the unit vector on lines `6`, `4`, the free loop
`1` has slope `1` on line `4` and `+1` on line `6` (both lines have an end in `A = {0, 3}`). -/
theorem antiVertexLeft_approxTerm_freeSlope_six_four (f : Fin th.nf)
    (t : GE.Term (CtGraphs.vertexLeftQ true f))
    (hc0 : t.route.coord ⟨0, by simp [FGraph.loops]⟩ = 1)
    (hc1 : t.route.coord ⟨1, by simp [FGraph.loops]⟩ = 4)
    (hl : ∀ h ∈ ({6, 4} : Finset (Fin (CtGraphs.vertexLeftQ true f).g.nH)), ∀ j,
      (t.lsub h j ⟨1, by simp [FGraph.loops]⟩).minus = if j = ⟨1, by simp [FGraph.loops]⟩ then 1 else 0) :
    ∀ u ∈ (approxTerm {0, 3} t).support,
      GE.freeSlope u.factorTerm 4 ⟨1, by simp [FGraph.loops]⟩ = 1 ∧
        GE.freeSlope u.factorTerm 6 ⟨1, by simp [FGraph.loops]⟩ = 1 := by
  intro u hu
  have hr := (approxTerm_support_fields _ t u hu).1
  have hls := approxTerm_support_lsub _ t u hu
  have key : ∀ h : Fin (CtGraphs.vertexLeftQ true f).g.nH,
      h ∈ ({6, 4} : Finset (Fin (CtGraphs.vertexLeftQ true f).g.nH)) →
      GE.freeSlope u.factorTerm h ⟨1, by simp [FGraph.loops]⟩ =
        (t.route.loopCoeff h ⟨1, by simp [FGraph.loops]⟩ : ℝ) := by
    intro h hh
    have hin : ¬((CtGraphs.vertexLeftQ true f).g.vtx h ∉ ({0, 3} : Finset (Fin 5)) ∧
        (CtGraphs.vertexLeftQ true f).g.vtx ((CtGraphs.vertexLeftQ true f).g.pair h) ∉
          ({0, 3} : Finset (Fin 5))) := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hh
      rcases hh with rfl | rfl <;> simp (config := {decide := true})
    change ∑ j, (u.route.loopCoeff h j : ℝ) * (u.lsub h j _).minus = _
    rw [hr, hls]
    simp only [momProj]
    rw [ite_cond_eq_false _ _ (eq_false hin)]
    simp only [hl h hh, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  obtain ⟨c4, c6⟩ := antiVertexLeft_loopCoeff_six_four f t.route hc0 hc1
  rw [key 4 (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)),
    key 6 (Finset.mem_insert_self _ _), c4, c6]
  norm_num

/-- **[R.15a.3.p3.h5zz50] `hx` and `hinj` of [R.15a.3.p3.h5zz33] for the antiquark `S₁`, `S₂`**
(lines `6`, `4`, free loop `1`): they hold where `p₄⁺ ≠ 0`, `p₆⁺ ≠ 0` and `p₆⁺ ≠ p₄⁺`
(`x₆ = p₆⁺`, `x₄ = p₄⁺`; with `p₆ = −p₂` this is the plus-degenerate set of `vertexLeft`). -/
theorem antiVertexLeft_hx_hinj (f : Fin th.nf) (t : GE.Term (CtGraphs.vertexLeftQ true f))
    (hc0 : t.route.coord ⟨0, by simp [FGraph.loops]⟩ = 1)
    (hc1 : t.route.coord ⟨1, by simp [FGraph.loops]⟩ = 4)
    (hl : ∀ h ∈ ({6, 4} : Finset (Fin (CtGraphs.vertexLeftQ true f).g.nH)), ∀ j,
      (t.lsub h j ⟨1, by simp [FGraph.loops]⟩).minus = if j = ⟨1, by simp [FGraph.loops]⟩ then 1 else 0)
    (u : GE.Term (CtGraphs.vertexLeftQ true f))
    (hu : u ∈ (approxTerm {0, 3} t).support) (L : GE.FullLoop (CtGraphs.vertexLeftQ true f))
    (E : Fin 2 → ℝ) (η : ℝ) (hη : η ≠ 0)
    (h4 : (u.factorTerm.propMom 4 L).plus ≠ 0) (h6 : (u.factorTerm.propMom 6 L).plus ≠ 0)
    (h64 : (u.factorTerm.propMom 6 L).plus ≠ (u.factorTerm.propMom 4 L).plus) :
    (∀ j, (u.factorTerm.propMom (antiVertexLeftDenLines f j) L).plus *
        GE.freeSlope u.factorTerm (antiVertexLeftDenLines f j) ⟨1, by simp [FGraph.loops]⟩ ≠ 0) ∧
      Function.Injective fun j => LF.lfPole
        ((u.factorTerm.propMom (antiVertexLeftDenLines f j) L).plus *
          GE.freeSlope u.factorTerm (antiVertexLeftDenLines f j) ⟨1, by simp [FGraph.loops]⟩) 0 (E j) η := by
  obtain ⟨s4, s6⟩ := antiVertexLeft_approxTerm_freeSlope_six_four f t hc0 hc1 hl u hu
  have hx : ∀ j, (u.factorTerm.propMom (antiVertexLeftDenLines f j) L).plus *
      GE.freeSlope u.factorTerm (antiVertexLeftDenLines f j) ⟨1, by simp [FGraph.loops]⟩ ≠ 0 := by
    intro j
    fin_cases j
    · simp only [antiVertexLeftDenLines, Fin.zero_eta, Matrix.cons_val_zero]
      rw [s6]; simpa using h6
    · simp only [antiVertexLeftDenLines, Fin.mk_one, Matrix.cons_val_one, Matrix.head_cons,
        Matrix.cons_val_zero]
      rw [s4]; simpa using h4
  refine ⟨hx, LF.lfPole_injective_two _ E η hη hx ?_⟩
  simp only [antiVertexLeftDenLines, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  rw [s6, s4]
  simpa using h64

/-- **[R.15a.3.p3.h5zz50]** Over `Q`: the column hypothesis on lines `6`, `4` for a term with
identity substitutions. -/
theorem vertexLeftQ_lsub_col_base (a : Bool) (f : Fin th.nf) (t : GE.Term (CtGraphs.vertexLeftQ a f))
    (hl : ∀ h, t.lsub h = GE.MomSub.id _) :
    ∀ h : Fin (CtGraphs.vertexLeftQ a f).g.nH, ∀ j,
      (t.lsub h j ⟨1, by simp [FGraph.loops]⟩).minus = if j = ⟨1, by simp [FGraph.loops]⟩ then 1 else 0 := by
  intro h j
  rw [hl]
  by_cases hj : j = ⟨1, by simp [FGraph.loops]⟩ <;> simp [GE.MomSub.id, hj]

/-- **[R.15a.3.p3.h5zz50]** Antiquark graph: the column hypothesis on lines `6`, `4` for
`t₀ ∈ approxTerm {0} b` (`b` with identity substitutions, canonical coordinates). -/
theorem antiVertexLeft_lsub_col_approx0 (f : Fin th.nf) (b : GE.Term (CtGraphs.vertexLeftQ true f))
    (hc0 : b.route.coord ⟨0, by simp [FGraph.loops]⟩ = 1)
    (hl : ∀ h, b.lsub h = GE.MomSub.id _) :
    ∀ t ∈ (approxTerm {0} b).support,
      ∀ h ∈ ({6, 4} : Finset (Fin (CtGraphs.vertexLeftQ true f).g.nH)), ∀ j,
      (t.lsub h j ⟨1, by simp [FGraph.loops]⟩).minus = if j = ⟨1, by simp [FGraph.loops]⟩ then 1 else 0 := by
  intro t ht h hh j
  have hnot : (⟨1, by simp [FGraph.loops]⟩ : Fin (CtGraphs.vertexLeftQ true f).g.loops) ∉
      inflowLoops b.route {0} := by
    simp only [inflowLoops, Finset.mem_filter, Finset.mem_univ, true_and, not_exists, not_and,
      not_not]
    intro h' hh'
    have hA : h' ∈ ({0, 3, 1, 10, 7, 11} : Finset (Fin 12)) := by
      revert hh'
      fin_cases h' <;> simp (config := {decide := true}) [hardAttach]
    exact vertexLeft_loopCoeff_one_eq_zero f
      (CtGraphs.routingOfFieldMap (CtGraphs.vertexLeft f) _ b.route) hc0 h' hA
  have hout : (CtGraphs.vertexLeftQ true f).g.vtx h ∉ ({0} : Finset (Fin 5)) ∧
      (CtGraphs.vertexLeftQ true f).g.vtx ((CtGraphs.vertexLeftQ true f).g.pair h) ∉
        ({0} : Finset (Fin 5)) := by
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
