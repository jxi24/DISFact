import DISFact.Assembly.Archive.UVPlusValues
import DISFact.Assembly.Archive.UVCancelVertexLeftKH
import DISFact.Assembly.Archive.UVCancelVertexLeftAntiKF

/-!
# [R.15a.3.p3.A6.1] Step (d)(ii) on `vertexLeft`: the compensator inputs of `t₁`, `t₂` as `twoPoleG`

`GE.uvBarInput_isBigO_twoPoleG` instantiated for `t₁ ∈ approxTerm {0, 3} b` (KG wrapper
`vertexLeft_preIntegrandD_T1V_hardMap'`, `γ = 0`, `Re ε < 1`), UV loop `1`, denominator lines
`vertexLeftDenLines = ![2, 4]`, and the generic three-limit steps A6.5.

**Archived 2026-12-23** (B99 A-4d): only about the old values in `(l⁺, l_T)` (`uvBarInputPlus` [R.15a.3.p2.v88b]), no longer the evaluator's.
-/

open Filter Topology Polynomial

namespace DISFact

variable {th : QCDTheory}

/-- **[R.15a.3.p3.A6.1]** On `vertexLeft`, `ltCoeff` of lines `2`, `4` of the factor term of
`t₁ ∈ approxTerm {0, 3} b` at `dir = Pi.single 1 1` squares to `1` (loop `1` runs through both lines
with coefficient `∓1`). -/
theorem vertexLeft_ltCoeff_sq_T1V (f : Fin th.nf) {b t₀ t₁ t₂ : GE.Term (CtGraphs.vertexLeft f)}
    (hR : GE.routing (CtGraphs.vertexLeft f) = some b.route)
    (hb : b.pairProj = []) (hbl : ∀ h, b.lsub h = GE.MomSub.id _)
    (h₀ : t₀ ∈ (approxTerm {0} b).support)
    (h₁ : t₁ ∈ (approxTerm {0, 3} b).support) (h₂ : t₂ ∈ (approxTerm {0, 3} t₀).support)
    (j : Fin 2) :
    GE.ltCoeff t₁.factorTerm
        (Pi.single (⟨1, by simp [FGraph.loops]⟩ : Fin (CtGraphs.vertexLeft f).g.loops) 1)
        (vertexLeftDenLines f j) ^ 2 = 1 := by
  obtain ⟨-, hc0, hc1⟩ := vertexLeft_routing_eq f hR
  obtain ⟨l4, l2⟩ := vertexLeft_loopCoeff_two_four f b.route hc0 hc1
  have e : GE.ltCoeff t₁.factorTerm = GE.ltCoeff t₁ := rfl
  rw [e]
  fin_cases j
  · change GE.ltCoeff t₁ _ 2 ^ 2 = 1
    rw [(vertexLeft_ltCoeff_single f hb hbl h₀ h₁ h₂ _ 2 (by decide)).2, l2]
    norm_num
  · change GE.ltCoeff t₁ _ 4 ^ 2 = 1
    rw [(vertexLeft_ltCoeff_single f hb hbl h₀ h₁ h₂ _ 4 (by decide)).2, l4]
    norm_num

/-- **[R.15a.3.p3.A6.1]** On `vertexLeft`, loop `1` does not run through the target line `0`–`3`
(half-edge `3`): conservation at vertex `3` with the coefficients `−1`, `1` on lines `2`, `4`. -/
theorem vertexLeft_loopCoeff_three_one (f : Fin th.nf) (R : GE.MomentumRouting (CtGraphs.vertexLeft f))
    (hc0 : R.coord ⟨0, by simp [FGraph.loops]⟩ = 1) (hc1 : R.coord ⟨1, by simp [FGraph.loops]⟩ = 4) :
    R.loopCoeff 3 ⟨1, by simp [FGraph.loops]⟩ = 0 := by
  obtain ⟨l4, l2⟩ := vertexLeft_loopCoeff_two_four f R hc0 hc1
  have cv := congrFun (R.cons_loop 3) ⟨1, by simp [FGraph.loops]⟩
  simp only [FGraph.halfEdgesAt, Finset.sum_apply, Finset.sum_filter, Fin.sum_univ_succ,
    Fin.sum_univ_zero] at cv
  simp at cv
  omega

/-- **[R.15a.3.p3.A6.1]** `vertexLeft_ltCoeff_sq_T1V` for `t₂ ∈ approxTerm {0, 3} t₀`. -/
theorem vertexLeft_ltCoeff_sq_T0T1V (f : Fin th.nf) {b t₀ t₁ t₂ : GE.Term (CtGraphs.vertexLeft f)}
    (hR : GE.routing (CtGraphs.vertexLeft f) = some b.route)
    (hb : b.pairProj = []) (hbl : ∀ h, b.lsub h = GE.MomSub.id _)
    (h₀ : t₀ ∈ (approxTerm {0} b).support)
    (h₁ : t₁ ∈ (approxTerm {0, 3} b).support) (h₂ : t₂ ∈ (approxTerm {0, 3} t₀).support)
    (j : Fin 2) :
    GE.ltCoeff t₂.factorTerm
        (Pi.single (⟨1, by simp [FGraph.loops]⟩ : Fin (CtGraphs.vertexLeft f).g.loops) 1)
        (vertexLeftDenLines f j) ^ 2 = 1 := by
  obtain ⟨-, hc0, hc1⟩ := vertexLeft_routing_eq f hR
  obtain ⟨l4, l2⟩ := vertexLeft_loopCoeff_two_four f b.route hc0 hc1
  have l3 := vertexLeft_loopCoeff_three_one f b.route hc0 hc1
  have e : GE.ltCoeff t₂.factorTerm = GE.ltCoeff t₂ := rfl
  rw [e]
  fin_cases j
  · change GE.ltCoeff t₂ _ 2 ^ 2 = 1
    rw [(vertexLeft_ltCoeff_single f hb hbl h₀ h₁ h₂ _ 2 (by decide)).1]
    simp [l3, l2]
  · change GE.ltCoeff t₂ _ 4 ^ 2 = 1
    rw [(vertexLeft_ltCoeff_single f hb hbl h₀ h₁ h₂ _ 4 (by decide)).1]
    simp [l3, l4]

/-- **[R.15a.3.p3.A6.1]** On `vertexLeftQ a f`, the plus component of the `p₂` slot
`cond a (−p₆) p₂` does not see a transverse update of a loop. -/
theorem vertexLeftQ_p2_update_perp_plus (a : Bool) (f : Fin th.nf) (t : GE.Term (CtGraphs.vertexLeftQ a f))
    (L : GE.FullLoop (CtGraphs.vertexLeftQ a f)) (u : Fin (CtGraphs.vertexLeftQ a f).g.loops)
    (w : EuclideanSpace ℝ (Fin 2)) :
    (cond a (GE.lcNeg (t.propMom 6 (Function.update L u ⟨(L u).plus, (L u).minus, w⟩)))
      (t.propMom 2 (Function.update L u ⟨(L u).plus, (L u).minus, w⟩))).plus =
      (cond a (GE.lcNeg (t.propMom 6 L)) (t.propMom 2 L)).plus := by
  cases a
  · exact GE.propMom_update_perp_plus t 2 L u w
  · show -(t.propMom 6 _).plus = -(t.propMom 6 L).plus
    rw [GE.propMom_update_perp_plus t 6 L u w]

/-- **[R.15a.3.p3.A6.1]** On `vertexLeftQ a f`, the `p₅` slot `cond a (−p₈) p₅` does not see a
transverse update of loop `u` when line `cond a 8 5` has no `u⊥` coefficient. -/
theorem vertexLeftQ_p5_update_perp (a : Bool) (f : Fin th.nf) (t : GE.Term (CtGraphs.vertexLeftQ a f))
    (L : GE.FullLoop (CtGraphs.vertexLeftQ a f)) (u : Fin (CtGraphs.vertexLeftQ a f).g.loops)
    (w : EuclideanSpace ℝ (Fin 2))
    (hc : ∑ j, (t.route.loopCoeff (cond a 8 5) j : ℝ) * (t.lsub (cond a 8 5) j u).perp = 0) :
    cond a (GE.lcNeg (t.propMom 8 (Function.update L u ⟨(L u).plus, (L u).minus, w⟩)))
      (t.propMom 5 (Function.update L u ⟨(L u).plus, (L u).minus, w⟩)) =
      cond a (GE.lcNeg (t.propMom 8 L)) (t.propMom 5 L) := by
  cases a
  · exact GE.propMom_update_perp_of_coeff_zero t 5 L u w hc
  · exact congrArg GE.lcNeg (GE.propMom_update_perp_of_coeff_zero t 8 L u w hc)

/-- **[R.15a.3.p3.A6.1]** On `vertexLeftQ a f`, the `p₅` slot `cond a (−p₈) p₅` is transverse-free
when line `cond a 8 5` is. -/
theorem vertexLeftQ_p5_perp (a : Bool) (f : Fin th.nf) (t : GE.Term (CtGraphs.vertexLeftQ a f))
    (L : GE.FullLoop (CtGraphs.vertexLeftQ a f)) (h : (t.propMom (cond a 8 5) L).perp = 0) :
    (cond a (GE.lcNeg (t.propMom 8 L)) (t.propMom 5 L)).perp = 0 := by
  cases a
  · exact h
  · show -(t.propMom 8 L).perp = 0
    rw [show (t.propMom 8 L).perp = 0 from h, neg_zero]

/-- **[R.15a.3.p3.A6.1] `vertexLeft_uvBarInput_T1V_isBigO` over `vertexLeftQ fl f`** (both flavours: line
`cond fl 8 5`, `(p₂, p₅) = cond fl (−p₆, −p₈) (p₂, p₅)`, `vertexLeftQSpin`, `vertexLeftQDenLines`). -/
theorem vertexLeftQ_uvBarInput_T1V_isBigO (fl : Bool) (f : Fin th.nf)
    {b t₀ t₁ t₂ : GE.Term (CtGraphs.vertexLeftQ fl f)}
    (hR : GE.routing (CtGraphs.vertexLeftQ fl f) = some b.route) (hl : ∀ h, b.lsub h = GE.MomSub.id _)
    (hvb : ∀ v, b.vsub v = GE.MomSub.id _) (hinsb : ∀ h, b.ins h = 1) (hresb : ∀ e, b.res e = none)
    (hb : b.pairProj = []) (hpdf : b.kin.pdf = none) (h₀ : t₀ ∈ (approxTerm {0} b).support)
    (h₁ : t₁ ∈ (approxTerm {0, 3} b).support) (h₂ : t₂ ∈ (approxTerm {0, 3} t₀).support)
    (hgn : b.gnum 4 ≠ .kGluon) [Unique (GE.FreeLoop t₁)]
    (u : Fin (CtGraphs.vertexLeftQ fl f).g.loops) (hu1 : u = ⟨1, by simp [FGraph.loops]⟩)
    (ℓ : LoopMomenta (CtGraphs.vertexLeftQ fl f)) {ε : ℂ} (hε : ε.re < 1)
    (hc : ∀ j, GE.ltCoeff t₁.factorTerm (Pi.single u 1) (vertexLeftQDenLines fl f j) ^ 2 = 1)
    (H : GE.FullLoop (CtGraphs.vertexLeftQ fl f))
    (hH : H = (GE.hardMap t₁ (Pi.single u 1) 0 (Function.update ℓ u ((ℓ u).1, 0)) 0).1)
    (J : ℂ) (hJ : J = (((GE.hardMap t₁ (Pi.single u 1) 0 (Function.update ℓ u ((ℓ u).1, 0)) 0).2 : ℝ) : ℂ))
    (x a : Fin 2 → ℝ)
    (hxdef : ∀ j, x j = (t₁.factorTerm.propMom (vertexLeftQDenLines fl f j) H).plus *
        GE.freeSlope t₁ (vertexLeftQDenLines fl f j) (default : GE.FreeLoop t₁).1)
    (hadef : ∀ j, a j = -(GE.sqD t₁.factorTerm ⟨Pi.single u 1, H, 0, false⟩ (vertexLeftQDenLines fl f j)).re)
    (hx0 : x 0 ≠ 0) (hx1 : x 1 ≠ 0) (hx : x 0 ≠ x 1)
    (A : ℂ) (hA : A = 1 / ((Nat.factorial (CtGraphs.vertexLeftQ fl f).g.nV : ℂ) *
          (Nat.factorial (CtGraphs.vertexLeftQ fl f).g.nH : ℂ)) * (1 / (4 * Real.pi : ℂ)) *
        (-1 : ℂ) ^ GE.closedFermionLoops (Γ := CtGraphs.vertexLeftQ fl f) *
        (∑ σ ∈ Finset.univ.filter (fun σ : GE.Assign (CtGraphs.vertexLeftQ fl f) => GE.tgtSpinOnly σ),
          GE.colorFactorD t₁ σ * GE.targetFactor t₁ σ H 0 *
            vertexLeftQSpin fl f σ))
    (w : ℂ) (hw : w = Chain.sideConj true (-Complex.I) *
        (1 / (LC.dot wilsonDir (GE.lcNeg (t₁.factorTerm.propMom 4 H)) : ℂ)))
    (p5 : ℂ) (hp5 : p5 = GE.sqD t₁.factorTerm ⟨Pi.single u 1, H, 0, false⟩ (cond fl 8 5)) (hp5ne : p5 ≠ 0)
    (N : ℂ[X]) (hN : N = vertexLeftN1k (t₁.factorTerm.kin.charge f) (4 - 2 * ε)
        (t₁.factorTerm.propMom 4 H) t₁.factorTerm.kin.projectorP
        (cond fl (GE.lcNeg (t₁.factorTerm.propMom 6 H)) (t₁.factorTerm.propMom 2 H))
        (cond fl (GE.lcNeg (t₁.factorTerm.propMom 8 H)) (t₁.factorTerm.propMom 5 H)) (t₁.factorTerm.propMom 7 H)
        (GE.freeSlope t₁ 4 (default : GE.FreeLoop t₁).1) 0 0
        (GE.photonSplit (4 - 2 * ε) t₁.factorTerm.kin.projectorP t₁.factorTerm.kin.q t₁.kin.Q
          t₁.kin.i))
    (hN1 : N.coeff 1 = 0) (h5perp : (t₁.factorTerm.propMom (cond fl 8 5) H).perp = 0)
    (h7perp : (t₁.factorTerm.propMom 7 H).perp = 0) :
    Asymptotics.IsBigO atTop (fun tt : ℝ => GE.uvBarInputPlus t₁ u ℓ ε tt -
      ((2 * Real.pi : ℂ) ^ (4 * (CtGraphs.vertexLeftQ fl f).g.loops))⁻¹ *
          (GE.cutJac t₁ (Function.update ℓ u ((ℓ u).1, 0)) : ℂ) *
        ((∏ j, (2 * ((x j : ℝ) : ℂ)))⁻¹ * (2 * Real.pi * Complex.I *
          twoPoleG (fun j => (x j : ℂ)) (fun j => (a j : ℂ))
            (J * (A * (w * p5⁻¹) * N.coeff 0)) 0 0
            (Finset.univ.filter fun j => x j < 0) (tt : ℂ)⁻¹)))
      fun tt : ℝ => (tt ^ 2)⁻¹ := by
  subst hu1 hJ
  obtain ⟨-, hc0, hc1⟩ := vertexLeftQ_routing_eq fl f hR
  have hr1 := (approxTerm_support_fields _ b t₁ h₁).1
  have hc0' : t₁.route.coord ⟨0, by simp [FGraph.loops]⟩ = 1 := by rw [hr1]; exact hc0
  have hc1' : t₁.route.coord ⟨1, by simp [FGraph.loops]⟩ = 4 := by rw [hr1]; exact hc1
  obtain ⟨i, hi⟩ := vertexLeftQ_hardCut_approx fl f hR hl h₁
  have hNdeg : N.natDegree ≤ 1 := by rw [hN]; exact vertexLeftN1k_natDegree_le_one _ _ _ _ _ _ _ _ _
  have h01 : (⟨0, by simp [FGraph.loops]⟩ : Fin (CtGraphs.vertexLeftQ fl f).g.loops) ≠
      ⟨1, by simp [FGraph.loops]⟩ := by
    intro h; simp [Fin.ext_iff] at h
  have hu : ∀ i, t₁.route.loopCoeff ((GE.cutReps (Γ := CtGraphs.vertexLeftQ fl f)).get i)
      ⟨1, by simp [FGraph.loops]⟩ = 0 := fun i => by
    rw [GE.vertexLeftQ_cutReps_get fl f i]
    exact vertexLeftQ_loopCoeff_one_eq_zero fl f t₁.route hc0' 7 (by decide)
  have hp : ∀ i (L : GE.FullLoop (CtGraphs.vertexLeftQ fl f)) (w : EuclideanSpace ℝ (Fin 2)),
      t₁.factorTerm.propMom ((GE.cutReps (Γ := CtGraphs.vertexLeftQ fl f)).get i)
          (Function.update L ⟨1, by simp [FGraph.loops]⟩
            ⟨(L ⟨1, by simp [FGraph.loops]⟩).plus, (L ⟨1, by simp [FGraph.loops]⟩).minus, w⟩) =
        t₁.factorTerm.propMom ((GE.cutReps (Γ := CtGraphs.vertexLeftQ fl f)).get i) L := fun i L w => by
    rw [GE.vertexLeftQ_cutReps_get fl f i, vertexLeftQ_propMom_seven fl f b hc0 hl t₁ h₁,
      vertexLeftQ_propMom_seven fl f b hc0 hl t₁ h₁, Function.update_of_ne h01]
  -- the hard map at `(lsq, v)` is `H` with loop `1`'s transverse entry `v`
  have hHv : ∀ (lsq : ℝ) (v : EuclideanSpace ℝ (Fin 2)),
      (GE.hardMap t₁ (Pi.single ⟨1, by simp [FGraph.loops]⟩ 1) lsq
        (Function.update ℓ ⟨1, by simp [FGraph.loops]⟩ ((ℓ ⟨1, by simp [FGraph.loops]⟩).1, v)) 0).1 =
        Function.update H ⟨1, by simp [FGraph.loops]⟩
          ⟨(H ⟨1, by simp [FGraph.loops]⟩).plus, (H ⟨1, by simp [FGraph.loops]⟩).minus, v⟩ := by
    intro lsq v
    have e : Function.update ℓ ⟨1, by simp [FGraph.loops]⟩ ((ℓ ⟨1, by simp [FGraph.loops]⟩).1, v) =
        Function.update (Function.update ℓ ⟨1, by simp [FGraph.loops]⟩
          ((ℓ ⟨1, by simp [FGraph.loops]⟩).1, 0)) ⟨1, by simp [FGraph.loops]⟩
          (((Function.update ℓ ⟨1, by simp [FGraph.loops]⟩
            ((ℓ ⟨1, by simp [FGraph.loops]⟩).1, 0)) ⟨1, by simp [FGraph.loops]⟩).1, v) := by
      simp
    rw [e, vertexLeftQ_hardMap_update_perp fl f hR hl h₁, vertexLeftQ_hardMap_lsq fl f b t₁ h₁ _ lsq, ← hH]
  have hH0 : Function.update H ⟨1, by simp [FGraph.loops]⟩
      ⟨(H ⟨1, by simp [FGraph.loops]⟩).plus, (H ⟨1, by simp [FGraph.loops]⟩).minus, 0⟩ = H := by
    rw [← hHv 0 0, hH]
  have hpm : ∀ (h : Fin (CtGraphs.vertexLeftQ fl f).g.nH) (v : EuclideanSpace ℝ (Fin 2)),
      (∑ j, (t₁.factorTerm.route.loopCoeff h j : ℝ) *
        (t₁.factorTerm.lsub h j ⟨1, by simp [FGraph.loops]⟩).perp) = 0 →
      t₁.factorTerm.propMom h (Function.update H ⟨1, by simp [FGraph.loops]⟩
        ⟨(H ⟨1, by simp [FGraph.loops]⟩).plus, (H ⟨1, by simp [FGraph.loops]⟩).minus, v⟩) =
      t₁.factorTerm.propMom h H := fun h v hc =>
    GE.propMom_update_perp_of_coeff_zero _ h H _ v hc
  have hlt : GE.ltCoeff t₁.factorTerm = GE.ltCoeff t₁ := rfl
  have hz5 : GE.ltCoeff t₁.factorTerm (Pi.single ⟨1, by simp [FGraph.loops]⟩ 1) (cond fl 8 5) = 0 := by
    rw [hlt]; exact (vertexLeftQ_ltCoeff_hard fl f h₁ _).1
  have hc5 : (∑ j, (t₁.factorTerm.route.loopCoeff (cond fl 8 5) j : ℝ) *
      (t₁.factorTerm.lsub (cond fl 8 5) j ⟨1, by simp [FGraph.loops]⟩).perp) = 0 := by
    have h := hz5
    rw [GE.ltCoeff_single] at h
    exact_mod_cast h
  have hp4 : ∀ v : EuclideanSpace ℝ (Fin 2), ∃ w' : EuclideanSpace ℝ (Fin 2),
      t₁.factorTerm.propMom 4 (Function.update H ⟨1, by simp [FGraph.loops]⟩
        ⟨(H ⟨1, by simp [FGraph.loops]⟩).plus, (H ⟨1, by simp [FGraph.loops]⟩).minus, v⟩) =
      ⟨(t₁.factorTerm.propMom 4 H).plus, (t₁.factorTerm.propMom 4 H).minus, w'⟩ := fun v => by
    rw [GE.propMom_update_perp, hH0]
    exact ⟨_, rfl⟩
  have hv0 : t₁.vsub 0 = GE.MomSub.id _ := (vertexLeftQ_vsub_zero_approx fl f (by simp) h₁).trans (hvb 0)
  have hT : ∀ (σ : GE.Assign (CtGraphs.vertexLeftQ fl f)) (v : EuclideanSpace ℝ (Fin 2)),
      GE.targetFactor t₁ σ (Function.update H ⟨1, by simp [FGraph.loops]⟩
        ⟨(H ⟨1, by simp [FGraph.loops]⟩).plus, (H ⟨1, by simp [FGraph.loops]⟩).minus, v⟩) 0 =
      GE.targetFactor t₁ σ H 0 := fun σ v => by
    refine GE.targetFactor_congr_loop t₁ σ 0 fun x hx => ?_
    have hx01 : x = 0 ∨ x = 1 := GE.vertexLeftQ_target_halfEdge fl f x (by rw [hx]; rfl)
    have hx' : x ∈ ({0, 3, 1, 10, 7, 11} : Finset (Fin 12)) := by
      rcases hx01 with h | h <;> subst h <;> simp
    rw [GE.Term.vertexMom, GE.Term.vertexMom, hx, hv0, GE.MomSub.id_apply, GE.MomSub.id_apply]
    simp only [GE.lineMomentum]
    have hz : GE.zlin (t₁.route.loopCoeff x) (Function.update H ⟨1, by simp [FGraph.loops]⟩
        ⟨(H ⟨1, by simp [FGraph.loops]⟩).plus, (H ⟨1, by simp [FGraph.loops]⟩).minus, v⟩) =
        GE.zlin (t₁.route.loopCoeff x) H := GE.zlin_congr_nonzero _ fun j hj => by
      have hj1 : j ≠ ⟨1, by simp [FGraph.loops]⟩ := by
        rintro rfl; exact hj (vertexLeftQ_loopCoeff_one_eq_zero fl f t₁.route hc0' x hx')
      exact Function.update_of_ne hj1 _ _
    rw [hz]
  have hP : t₁.factorTerm.kin.projectorP.perp = 0 := by
    simp [GE.Kin.projectorP, GE.Term.factorTerm, approxTerm_support_leadingPower _ b t₁ h₁]
  have hN2 : ∀ (p2 p2' : LC), p2.plus = p2'.plus → ∀ (q d : ℂ) (k P p5 p7 : LC) (sk s5 s7 : ℝ)
      (ab : ℂ × ℂ), vertexLeftN1k q d k P p2 p5 p7 sk s5 s7 ab =
        vertexLeftN1k q d k P p2' p5 p7 sk s5 s7 ab := fun p2 p2' h _ _ _ _ _ _ _ _ _ _ => by
    simp only [vertexLeftN1k, h]
  refine GE.uvBarInput_isBigO_twoPoleG t₁ (GE.vertexLeftQ_virtFree fl f t₁ hc0' hc1') _ ℓ hε
    (vertexLeftQ_hardPlus_approx fl f hR h₁) hi (GE.vertexLeftQ_hfree fl f t₁ hc0' hc1')
    (GE.vertexLeftQ_hlsub fl f t₁ hc0' hc1'
      (vertexLeftQ_approxTerm_lsub_minus fl f b t₁ h₁ 7 (by simp) _ _) i) hu hp
    (fun lsq m => vertexLeftQ_hardMap_lsq fl f b t₁ h₁ _ lsq _ m) (vertexLeftQDenLines fl f) hc x a
    (fun j => by rw [← hH]; exact hxdef j) (fun j => by rw [← hH]; exact hadef j) hx0 hx1 hx
    (α := fun η => A * (w * (Model.SM.feynmanDenom true p5 η)⁻¹) * N.coeff 0)
    (((GE.tendsto_feynmanDenom_inv true _ hp5ne).const_mul _).const_mul _ |>.mul_const _) ?_
  intro lsq v η _ m
  rw [vertexLeftQ_preIntegrandD_T1V_hardMap' fl f hR hl hvb hinsb hresb hb hpdf h₀ h₁ h₂ hgn _ lsq _ true η
      (4 - 2 * ε) m,
    GE.sqD_hardMap_update_perp_of_ltCoeff_zero t₁ _ lsq ℓ _ v 0 hu hp lsq true (cond fl 8 5) hz5,
    vertexLeftQ_hardMap_lsq fl f b t₁ h₁ _ lsq (Function.update ℓ _ (_, 0)) 0, ← hH, hHv lsq v]
  obtain ⟨w', hw'⟩ := hp4 v
  have hd : LC.dot wilsonDir (GE.lcNeg ⟨(t₁.factorTerm.propMom 4 H).plus,
      (t₁.factorTerm.propMom 4 H).minus, w'⟩) =
      LC.dot wilsonDir (GE.lcNeg (t₁.factorTerm.propMom 4 H)) := by
    simp [LC.dot, wilsonDir, GE.lcNeg]
  have h5t : GE.sqD t₁.factorTerm ⟨Pi.single ⟨1, by simp [FGraph.loops]⟩ 1, H, 0, true⟩ (cond fl 8 5) = p5 := by
    rw [hp5]; rfl
  simp only [hT]
  rw [hw', hd, hN2 _ _ (vertexLeftQ_p2_update_perp_plus fl f _ H _ v),
    vertexLeftQ_p5_update_perp fl f _ H _ v hc5,
    hpm 7 v (by
      have h := (vertexLeftQ_ltCoeff_hard fl f h₁ (Pi.single ⟨1, by simp [FGraph.loops]⟩ 1)).2
      rw [← hlt, GE.ltCoeff_single] at h
      exact_mod_cast h),
    vertexLeftN1k_perp _ _ _ _ _ _ _ _ _ _ _ _ hP (vertexLeftQ_p5_perp fl f _ H h5perp) h7perp, ← hN, ← hA, ← hw, h5t,
    GE.C_mul_eq_linear N hNdeg, hN1, mul_zero, C_0, zero_mul, add_zero]
  simp only [eval_C]
  ring

/-- **[R.15a.3.p3.A6.1] KH.d step 4 for `t₁ ∈ approxTerm {0, 3} b`:** the compensator input
[GE.E30a] of `t₁` (UV loop `1`) is the old-frame `twoPoleG` value at `1/tt` with
`α₀ = J A w N.coeff 0 / p₅²`, `β = γ = 0`, up to `O(tt⁻²)` (`Re ε < 1`): the new KH
`GE.uvBarInput_isBigO_twoPoleG` with `hG` from the KG wrapper at `(l_reg², v)`, whose prefactor is
the one at `H` (line `5`, `p₇`, `p₂⁺`, the Wilson factor and the target legs do not see loop `1`'s
transverse momentum; `N1k` does not read `k⊥` when `P⊥ = p₅⊥ = p₇⊥ = 0`). -/
theorem vertexLeft_uvBarInput_T1V_isBigO (f : Fin th.nf)
    {b t₀ t₁ t₂ : GE.Term (CtGraphs.vertexLeft f)}
    (hR : GE.routing (CtGraphs.vertexLeft f) = some b.route) (hl : ∀ h, b.lsub h = GE.MomSub.id _)
    (hvb : ∀ v, b.vsub v = GE.MomSub.id _) (hinsb : ∀ h, b.ins h = 1) (hresb : ∀ e, b.res e = none)
    (hb : b.pairProj = []) (hpdf : b.kin.pdf = none) (h₀ : t₀ ∈ (approxTerm {0} b).support)
    (h₁ : t₁ ∈ (approxTerm {0, 3} b).support) (h₂ : t₂ ∈ (approxTerm {0, 3} t₀).support)
    (hgn : b.gnum 4 ≠ .kGluon) [Unique (GE.FreeLoop t₁)]
    (u : Fin (CtGraphs.vertexLeft f).g.loops) (hu1 : u = ⟨1, by simp [FGraph.loops]⟩)
    (ℓ : LoopMomenta (CtGraphs.vertexLeft f)) {ε : ℂ} (hε : ε.re < 1)
    (hc : ∀ j, GE.ltCoeff t₁.factorTerm (Pi.single u 1) (vertexLeftDenLines f j) ^ 2 = 1)
    (H : GE.FullLoop (CtGraphs.vertexLeft f))
    (hH : H = (GE.hardMap t₁ (Pi.single u 1) 0 (Function.update ℓ u ((ℓ u).1, 0)) 0).1)
    (J : ℂ) (hJ : J = (((GE.hardMap t₁ (Pi.single u 1) 0 (Function.update ℓ u ((ℓ u).1, 0)) 0).2 : ℝ) : ℂ))
    (x a : Fin 2 → ℝ)
    (hxdef : ∀ j, x j = (t₁.factorTerm.propMom (vertexLeftDenLines f j) H).plus *
        GE.freeSlope t₁ (vertexLeftDenLines f j) (default : GE.FreeLoop t₁).1)
    (hadef : ∀ j, a j = -(GE.sqD t₁.factorTerm ⟨Pi.single u 1, H, 0, false⟩ (vertexLeftDenLines f j)).re)
    (hx0 : x 0 ≠ 0) (hx1 : x 1 ≠ 0) (hx : x 0 ≠ x 1)
    (A : ℂ) (hA : A = 1 / ((Nat.factorial (CtGraphs.vertexLeft f).g.nV : ℂ) *
          (Nat.factorial (CtGraphs.vertexLeft f).g.nH : ℂ)) * (1 / (4 * Real.pi : ℂ)) *
        (-1 : ℂ) ^ GE.closedFermionLoops (Γ := CtGraphs.vertexLeft f) *
        (∑ σ ∈ Finset.univ.filter (fun σ : GE.Assign (CtGraphs.vertexLeft f) => GE.tgtSpinOnly σ),
          GE.colorFactorD t₁ σ * GE.targetFactor t₁ σ H 0 *
            DiracModel4.γ (GE.cvec ⟨0, 1, 0⟩)
              (GE.spin4 ((CtGraphs.vertexLeft f).g.field 1) (σ 1).1)
              (GE.spin4 ((CtGraphs.vertexLeft f).g.field 0) (σ 0).1)))
    (w : ℂ) (hw : w = Chain.sideConj true (-Complex.I) *
        (1 / (LC.dot wilsonDir (GE.lcNeg (t₁.factorTerm.propMom 4 H)) : ℂ)))
    (p5 : ℂ) (hp5 : p5 = GE.sqD t₁.factorTerm ⟨Pi.single u 1, H, 0, false⟩ 5) (hp5ne : p5 ≠ 0)
    (N : ℂ[X]) (hN : N = vertexLeftN1k (t₁.factorTerm.kin.charge f) (4 - 2 * ε)
        (t₁.factorTerm.propMom 4 H) t₁.factorTerm.kin.projectorP
        (t₁.factorTerm.propMom 2 H) (t₁.factorTerm.propMom 5 H) (t₁.factorTerm.propMom 7 H)
        (GE.freeSlope t₁ 4 (default : GE.FreeLoop t₁).1) 0 0
        (GE.photonSplit (4 - 2 * ε) t₁.factorTerm.kin.projectorP t₁.factorTerm.kin.q t₁.kin.Q
          t₁.kin.i))
    (hN1 : N.coeff 1 = 0) (h5perp : (t₁.factorTerm.propMom 5 H).perp = 0)
    (h7perp : (t₁.factorTerm.propMom 7 H).perp = 0) :
    Asymptotics.IsBigO atTop (fun tt : ℝ => GE.uvBarInputPlus t₁ u ℓ ε tt -
      ((2 * Real.pi : ℂ) ^ (4 * (CtGraphs.vertexLeft f).g.loops))⁻¹ *
          (GE.cutJac t₁ (Function.update ℓ u ((ℓ u).1, 0)) : ℂ) *
        ((∏ j, (2 * ((x j : ℝ) : ℂ)))⁻¹ * (2 * Real.pi * Complex.I *
          twoPoleG (fun j => (x j : ℂ)) (fun j => (a j : ℂ))
            (J * (A * (w * p5⁻¹) * N.coeff 0)) 0 0
            (Finset.univ.filter fun j => x j < 0) (tt : ℂ)⁻¹)))
      fun tt : ℝ => (tt ^ 2)⁻¹ := by
  letI : Unique (GE.FreeLoop (Γ := CtGraphs.vertexLeftQ false f) t₁) := ‹Unique (GE.FreeLoop t₁)›
  exact vertexLeftQ_uvBarInput_T1V_isBigO false f hR hl hvb hinsb hresb hb hpdf h₀ h₁ h₂ hgn u hu1 ℓ hε hc H hH
    J hJ x a hxdef hadef hx0 hx1 hx A hA w hw p5 hp5 hp5ne N hN hN1 h5perp h7perp

/-- **[R.15a.3.p3.A6.1]** The `l_reg²`-coefficient of `vertexLeftN2k` at `s₅ = s₇ = 0` (the part of
`vertexLeftN2k` multiplying `lam`; a constant polynomial). -/
noncomputable def vertexLeftN2kLam (q d : ℂ) (P p5 p7 : LC) (ab : ℂ × ℂ) : ℂ[X] :=
  let K : ℂ := Complex.I * q * (Complex.I * ((4 * Real.pi : ℝ) : ℂ)) * Complex.I *
    (Complex.I * q) * Complex.I * (Complex.I * ((4 * Real.pi : ℝ) : ℂ))
  let nb : LC := ⟨1, 0, 0⟩
  let nP : LC := ⟨0, √2, 0⟩
  let nM : LC := ⟨(√2)⁻¹, 0, 0⟩
  C (-ab.1) * (C (1 / 2 : ℂ) * (C K * (C (2 * (d - 2)) * lcTr4Poly p5 p7 wilsonDir nb 0 0 0 0 +
      C ((d - 2) * (d - 4)) * lcTr4Poly p7 p5 wilsonDir nb 0 0 0 0 -
      C 2 * lcTr6Poly p5 p7 nP nM wilsonDir nb 0 0 0 0 0 0 +
      C 2 * lcTr6Poly nP p7 p5 nM wilsonDir nb 0 0 0 0 0 0 +
      C (d - 2) * lcTr6Poly p7 nP p5 nM wilsonDir nb 0 0 0 0 0 0 -
      C 2 * lcTr6Poly p5 p7 nM nP wilsonDir nb 0 0 0 0 0 0 +
      C 2 * lcTr6Poly nM p7 p5 nP wilsonDir nb 0 0 0 0 0 0 +
      C (d - 2) * lcTr6Poly p7 nM p5 nP wilsonDir nb 0 0 0 0 0 0))) +
  C ab.2 * (C (1 / 2 : ℂ) * (C K * (C 2 * lcTr6Poly P p7 P p5 wilsonDir nb 0 0 0 0 0 0 +
      C (d - 2) * lcTr6Poly P p7 p5 P wilsonDir nb 0 0 0 0 0 0 -
      lcTr8Poly P p7 nP p5 P nM wilsonDir nb 0 0 0 0 0 0 0 0 -
      lcTr8Poly P p7 nM p5 P nP wilsonDir nb 0 0 0 0 0 0 0 0)))

/-- **[R.15a.3.p3.A6.1]** `vertexLeftN2k` is affine in `lam`. -/
theorem vertexLeftN2k_eq_lam (q d lam : ℂ) (k P p2 p5 p7 : LC) (sk s2 : ℝ) (ab : ℂ × ℂ) :
    vertexLeftN2k q d lam k P p2 p5 p7 sk s2 0 0 ab =
      vertexLeftN2k q d 0 k P p2 p5 p7 sk s2 0 0 ab + C lam * vertexLeftN2kLam q d P p5 p7 ab := by
  simp only [vertexLeftN2k, vertexLeftN2kLam, map_mul, zero_mul, map_zero]
  ring

/-- **[R.15a.3.p3.A6.1]** `vertexLeftN2kLam` is a constant polynomial. -/
theorem vertexLeftN2kLam_eq_C (q d : ℂ) (P p5 p7 : LC) (ab : ℂ × ℂ) :
    vertexLeftN2kLam q d P p5 p7 ab = C ((vertexLeftN2kLam q d P p5 p7 ab).coeff 0) := by
  refine Polynomial.eq_C_of_natDegree_le_zero ?_
  have hA : ∀ p r : ℂ[X], p.natDegree ≤ 0 → r.natDegree ≤ 0 → (p + r).natDegree ≤ 0 :=
    fun _ _ h1 h2 => natDegree_add_le_of_degree_le h1 h2
  have hS : ∀ p r : ℂ[X], p.natDegree ≤ 0 → r.natDegree ≤ 0 → (p - r).natDegree ≤ 0 :=
    fun _ _ h1 h2 => natDegree_sub_le_of_le h1 h2
  have hC : ∀ (a : ℂ) (p : ℂ[X]), p.natDegree ≤ 0 → (C a * p).natDegree ≤ 0 :=
    fun _ _ h => (natDegree_C_mul_le _ _).trans h
  have h4 : ∀ a b c e : LC, (lcTr4Poly a b c e 0 0 0 0).natDegree ≤ 0 :=
    fun a b c e => (lcTr4Poly_natDegree_wt a b c e 0 0 0 0).trans (by simp)
  have h6 : ∀ a b c e f g : LC, (lcTr6Poly a b c e f g 0 0 0 0 0 0).natDegree ≤ 0 :=
    fun a b c e f g => (lcTr6Poly_natDegree_wt a b c e f g 0 0 0 0 0 0).trans (by simp)
  have h8 : ∀ a b c e f g h i : LC, (lcTr8Poly a b c e f g h i 0 0 0 0 0 0 0 0).natDegree ≤ 0 :=
    fun a b c e f g h i => (lcTr8Poly_natDegree_wt a b c e f g h i 0 0 0 0 0 0 0 0).trans (by simp)
  simp only [vertexLeftN2kLam]
  repeat (first | with_reducible exact h4 .. | with_reducible exact h6 .. |
    with_reducible exact h8 .. | with_reducible refine hC _ _ ?_ |
    with_reducible refine hA _ _ ?_ ?_ | with_reducible refine hS _ _ ?_ ?_)

/-- **[R.15a.3.p3.A6.5] Step (d)(iv), generic:** if two families of compensator inputs are, for
large `s`, constants times `twoPoleG` at `1/s` (step (ii)), then the three limits of
[R.15a.3.p3.h5k] `hbar` follow from the equality of the values (`twoPoleG_zero`) and of the
derivatives (`hasDerivAt_twoPoleG`) at `0` (the A6.5 comparison). -/
theorem three_limits_twoPoleG {F₁ F₂ : ℂ → ℝ → ℂ} (K₁ K₂ : ℂ → ℂ) (x₁ a₁ x₂ a₂ : ℂ → Fin 2 → ℂ)
    (α₁ β₁ γ₁ α₂ β₂ γ₂ : ℂ → ℂ) (S₁ S₂ : ℂ → Finset (Fin 2))
    (hx₁ : ∀ ε, x₁ ε 0 ≠ x₁ ε 1) (hx₂ : ∀ ε, x₂ ε 0 ≠ x₂ ε 1)
    (h₁ : ∀ ε, ∀ᶠ s : ℝ in atTop,
      F₁ ε s = K₁ ε * twoPoleG (x₁ ε) (a₁ ε) (α₁ ε) (β₁ ε) (γ₁ ε) (S₁ ε) ((s : ℂ))⁻¹)
    (h₂ : ∀ ε, ∀ᶠ s : ℝ in atTop,
      F₂ ε s = K₂ ε * twoPoleG (x₂ ε) (a₂ ε) (α₂ ε) (β₂ ε) (γ₂ ε) (S₂ ε) ((s : ℂ))⁻¹)
    (h0 : ∀ ε, K₁ ε * ∑ j ∈ S₁ ε, x₁ ε j.rev * (2 * x₁ ε j * γ₁ ε + β₁ ε) / (x₁ ε j.rev - x₁ ε j) =
      K₂ ε * ∑ j ∈ S₂ ε, x₂ ε j.rev * (2 * x₂ ε j * γ₂ ε + β₂ ε) / (x₂ ε j.rev - x₂ ε j))
    (hd : ∀ ε, K₁ ε * (∑ j ∈ S₁ ε, (x₁ ε j.rev * (2 * x₁ ε j * α₁ ε + β₁ ε * a₁ ε j) *
          (x₁ ε j.rev - x₁ ε j) - x₁ ε j.rev * (2 * x₁ ε j * γ₁ ε + β₁ ε) *
          (a₁ ε j * x₁ ε j.rev - a₁ ε j.rev * x₁ ε j)) / (x₁ ε j.rev - x₁ ε j) ^ 2) =
      K₂ ε * (∑ j ∈ S₂ ε, (x₂ ε j.rev * (2 * x₂ ε j * α₂ ε + β₂ ε * a₂ ε j) *
          (x₂ ε j.rev - x₂ ε j) - x₂ ε j.rev * (2 * x₂ ε j * γ₂ ε + β₂ ε) *
          (a₂ ε j * x₂ ε j.rev - a₂ ε j.rev * x₂ ε j)) / (x₂ ε j.rev - x₂ ε j) ^ 2)) :
    ∃ L A : ℂ → ℂ,
      (∀ ε, Tendsto (F₁ ε) atTop (𝓝 (L ε))) ∧
      (∀ ε, Tendsto (fun s : ℝ => (s : ℂ) * (F₁ ε s - L ε)) atTop (𝓝 (A ε))) ∧
      ∀ ε, Tendsto (fun s : ℝ => (s : ℂ) * (F₁ ε s - F₂ ε s)) atTop (𝓝 0) := by
  refine three_limits_of_comp_inv_deriv
    (fun ε y => K₁ ε * twoPoleG (x₁ ε) (a₁ ε) (α₁ ε) (β₁ ε) (γ₁ ε) (S₁ ε) y)
    (fun ε y => K₂ ε * twoPoleG (x₂ ε) (a₂ ε) (α₂ ε) (β₂ ε) (γ₂ ε) (S₂ ε) y) h₁ h₂
    (fun ε => (differentiableAt_twoPoleG _ _ (hx₁ ε) _ _ _ _).const_mul _)
    (fun ε => (differentiableAt_twoPoleG _ _ (hx₂ ε) _ _ _ _).const_mul _)
    (fun ε => by simpa only [twoPoleG_zero] using h0 ε) (fun ε => ?_)
  rw [((hasDerivAt_twoPoleG _ _ (hx₁ ε) _ _ _ _).const_mul (K₁ ε)).deriv,
    ((hasDerivAt_twoPoleG _ _ (hx₂ ε) _ _ _ _).const_mul (K₂ ε)).deriv]
  exact hd ε

end DISFact
