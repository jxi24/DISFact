import DISFact.Assembly.Archive.UVPlusValues
import DISFact.Assembly.Archive.UVCancelVertexLeftAntiK
import DISFact.Assembly.Archive.UVCancelVertexLeftZeroQ
import DISFact.Assembly.Archive.UVCancelVertexLeftKG
import DISFact.Assembly.UVCancelVertexLeftKHAvg

/-!
# [R.15a.3.p3.A6.2] KF on the antiquark graph (B62, route (Q))

The target factor at the hard map over `vertexLeftQ a f` and the `T₁V`, `T₀T₁V` pre-integrands at
the hard map of the antiquark graph `vertexLeftQ true f` (`UVCancelVertexLeftKF` with the
`UVCancelVertexLeftAntiK` lemmas).

**Archived 2026-12-23** (B99 A-4d): only about the old values in `(l⁺, l_T)` (`uvBarInputPlus` [R.15a.3.p2.v88b]), no longer the evaluator's.
-/

namespace DISFact

open Polynomial

variable {th : QCDTheory}


/-- **[R.15a.3.p3.A6.2] The target factor of `t` on the hard-cut fibre of `u`, over `vertexLeftQ a f`** does not move with
`m`: the free loop of `u` is loop `1`, which the target legs `0`, `1` of `t` do not carry. -/
theorem vertexLeftQ_targetFactor_hardMap_of (a : Bool) (f : Fin th.nf) (t u : GE.Term (CtGraphs.vertexLeftQ a f))
    (htc0 : t.route.coord ⟨0, by simp [FGraph.loops]⟩ = 1)
    (hc0 : u.route.coord ⟨0, by simp [FGraph.loops]⟩ = 1)
    (hc1 : u.route.coord ⟨1, by simp [FGraph.loops]⟩ = 4)
    (hv : t.vsub 0 = GE.MomSub.id _) [Unique (GE.FreeLoop u)]
    (dir : Fin (CtGraphs.vertexLeftQ a f).g.loops → ℤ) (lsq : ℝ)
    (ℓ : LoopMomenta (CtGraphs.vertexLeftQ a f)) {k₀ : Fin (CtGraphs.vertexLeftQ a f).g.loops}
    {i : Fin (GE.cutReps (Γ := CtGraphs.vertexLeftQ a f)).length} (hk : u.hardPlus = some k₀)
    (hi : GE.hardCut u k₀ = some i)
    (hfree : ∀ (i : Fin (GE.cutReps (Γ := CtGraphs.vertexLeftQ a f)).length)
      (j : Fin (CtGraphs.vertexLeftQ a f).g.loops), GE.cutLoop u j = false →
      u.route.loopCoeff ((GE.cutReps (Γ := CtGraphs.vertexLeftQ a f)).get i) j = 0)
    (hlsub : ∀ j', GE.cutLoop u j' = false →
      ∑ j, (u.route.loopCoeff ((GE.cutReps (Γ := CtGraphs.vertexLeftQ a f)).get i) j : ℝ) *
        (u.lsub ((GE.cutReps (Γ := CtGraphs.vertexLeftQ a f)).get i) j j').minus = 0)
    (σ : GE.Assign (CtGraphs.vertexLeftQ a f)) (m : GE.FreeLoop u → ℝ) :
    GE.targetFactor t σ (GE.hardMap u dir lsq ℓ m).1 0 =
      GE.targetFactor t σ (GE.hardMap u dir lsq ℓ 0).1 0 := by
  refine GE.targetFactor_congr_loop t σ 0 fun x hx => ?_
  have hx01 : x = 0 ∨ x = 1 :=
    GE.vertexLeftQ_target_halfEdge a f x (by rw [hx]; rfl)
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
      have hj1 := (GE.vertexLeftQ_cutLoop_eq_false_iff a f u hc0 hc1 j).1 (by simpa using hc)
      subst hj1
      exact hj (vertexLeftQ_loopCoeff_one_eq_zero a f t.route htc0 x hx')
  rw [hs, add_zero]


/-- **[R.15a.3.p3.A6.2] `T₁V` pre-integrand at `hardMap t₁`, antiquark graph** (`vertexLeft_preIntegrandD_T1V_hardMap` on `vertexLeftQ true f`: `N₁ₖ` at `(−p₆, −p₈, p₇)`, `den p₈`, σ order `γ⁺[σ 0, σ 1]`) (steps (a)–(c) of B62's A6 plan):
on the hard-cut fibre of `t₁`, `preIntegrandD t₁ = K · (∑σ …)(m = 0) · (C a · N₁ₖ).eval m / ∏ den`,
with the σ sum and `a = c₀ / den(p₅)` constant in `m`, and `N₁ₖ` of degree at most one
([R.15a.3.p3.A6.1] `vertexLeftS1k_hdeg`): the `hG` input of [R.15a.3.p3.h5zz33] for `t₁`. -/
theorem antiVertexLeft_preIntegrandD_T1V_hardMap (f : Fin th.nf)
    {b t₀ t₁ t₂ : GE.Term (CtGraphs.vertexLeftQ true f)}
    (hb : b.pairProj = []) (hpdf : b.kin.pdf = none) (h₀ : t₀ ∈ (approxTerm {0} b).support)
    (h₁ : t₁ ∈ (approxTerm {0, 3} b).support) (h₂ : t₂ ∈ (approxTerm {0, 3} t₀).support)
    (hgn : b.gnum 4 ≠ .kGluon)
    (hc0 : t₁.route.coord ⟨0, by simp [FGraph.loops]⟩ = 1)
    (hc1 : t₁.route.coord ⟨1, by simp [FGraph.loops]⟩ = 4)
    (hv : t₁.vsub 0 = GE.MomSub.id _) [Unique (GE.FreeLoop t₁)]
    (dir : Fin (CtGraphs.vertexLeftQ true f).g.loops → ℤ) (lsq : ℝ)
    (ℓ : LoopMomenta (CtGraphs.vertexLeftQ true f)) {k₀ : Fin (CtGraphs.vertexLeftQ true f).g.loops}
    {i : Fin (GE.cutReps (Γ := CtGraphs.vertexLeftQ true f)).length} (hk : t₁.hardPlus = some k₀)
    (hi : GE.hardCut t₁ k₀ = some i)
    (hfree : ∀ (i : Fin (GE.cutReps (Γ := CtGraphs.vertexLeftQ true f)).length)
      (j : Fin (CtGraphs.vertexLeftQ true f).g.loops), GE.cutLoop t₁ j = false →
      t₁.route.loopCoeff ((GE.cutReps (Γ := CtGraphs.vertexLeftQ true f)).get i) j = 0)
    (hlsub : ∀ j', GE.cutLoop t₁ j' = false →
      ∑ j, (t₁.route.loopCoeff ((GE.cutReps (Γ := CtGraphs.vertexLeftQ true f)).get i) j : ℝ) *
        (t₁.lsub ((GE.cutReps (Γ := CtGraphs.vertexLeftQ true f)).get i) j j').minus = 0)
    (hins : ∀ h, t₁.ins h = 1) (hres : ∀ e, t₁.res e = none) (h8 : GE.ltCoeff t₁.factorTerm dir 8 = 0)
    (h7 : GE.ltCoeff t₁.factorTerm dir 7 = 0)
    (hs8 : GE.freeSlope t₁ 8 (default : GE.FreeLoop t₁).1 = 0)
    (hs7 : GE.freeSlope t₁ 7 (default : GE.FreeLoop t₁).1 = 0)
    (e : Bool) (η : ℝ) (d : ℂ) (m : GE.FreeLoop t₁ → ℝ) :
    GE.preIntegrandD t₁ ⟨dir, (GE.hardMap t₁ dir lsq ℓ m).1, lsq, e⟩ η d =
      1 / ((Nat.factorial (CtGraphs.vertexLeftQ true f).g.nV : ℂ) *
          (Nat.factorial (CtGraphs.vertexLeftQ true f).g.nH : ℂ)) * (1 / (4 * Real.pi : ℂ)) *
        (-1 : ℂ) ^ GE.closedFermionLoops (Γ := CtGraphs.vertexLeftQ true f) *
        (∑ σ ∈ Finset.univ.filter (fun σ : GE.Assign (CtGraphs.vertexLeftQ true f) => GE.tgtSpinOnly σ),
          GE.colorFactorD t₁ σ * GE.targetFactor t₁ σ (GE.hardMap t₁ dir lsq ℓ 0).1 0 *
            DiracModel4.γ (GE.cvec ⟨0, 1, 0⟩)
              (GE.spin4 ((CtGraphs.vertexLeftQ true f).g.field 0) (σ 0).1)
              (GE.spin4 ((CtGraphs.vertexLeftQ true f).g.field 1) (σ 1).1)) *
        ((C (Chain.sideConj true (-Complex.I) *
            (1 / (LC.dot wilsonDir (GE.lcNeg (t₁.factorTerm.propMom 4 (GE.hardMap t₁ dir lsq ℓ 0).1)) : ℂ)) *
            (Model.SM.feynmanDenom true
              (GE.sqD t₁.factorTerm ⟨dir, (GE.hardMap t₁ dir lsq ℓ 0).1, lsq, e⟩ 8) η)⁻¹) *
          vertexLeftN1k (t₁.factorTerm.kin.charge f) d
            (t₁.factorTerm.propMom 4 (GE.hardMap t₁ dir lsq ℓ 0).1) t₁.factorTerm.kin.projectorP
            (GE.lcNeg (t₁.factorTerm.propMom 6 (GE.hardMap t₁ dir lsq ℓ 0).1))
            (GE.lcNeg (t₁.factorTerm.propMom 8 (GE.hardMap t₁ dir lsq ℓ 0).1))
            (t₁.factorTerm.propMom 7 (GE.hardMap t₁ dir lsq ℓ 0).1)
            (GE.freeSlope t₁ 4 (default : GE.FreeLoop t₁).1) 0 0
            (GE.photonSplit d t₁.factorTerm.kin.projectorP t₁.factorTerm.kin.q t₁.kin.Q
              t₁.kin.i)).eval ((m default : ℝ) : ℂ) /
          ∏ j, Model.SM.feynmanDenom true
            (GE.sqD t₁.factorTerm ⟨dir, (GE.hardMap t₁ dir lsq ℓ m).1, lsq, e⟩
              (antiVertexLeftDenLines f j)) η) := by
  have hsh : ∀ (m' : GE.FreeLoop t₁ → ℝ) h,
      t₁.factorTerm.propMom h ((fun m'' => (GE.hardMap t₁ dir lsq ℓ m'').1) m') =
        (t₁.factorTerm.propMom h ((fun m'' => (GE.hardMap t₁ dir lsq ℓ m'').1) 0)).minusShift
          (m' default * (fun h => GE.freeSlope t₁ h (default : GE.FreeLoop t₁).1) h) :=
    fun m' h => GE.propMom_factorTerm_hardMap_minusShift t₁ dir lsq ℓ hk hi hfree hlsub m' h
  have hG := antiVertexLeftS1_hG_shift_k f t₁.factorTerm (fun m'' => (GE.hardMap t₁ dir lsq ℓ m'').1)
    (fun h => GE.freeSlope t₁ h (default : GE.FreeLoop t₁).1) hsh hs8 hs7 dir lsq e η d
    (Chain.sideConj true (-Complex.I) *
      (1 / (LC.dot wilsonDir (GE.lcNeg (t₁.factorTerm.propMom 4 (GE.hardMap t₁ dir lsq ℓ 0).1)) : ℂ)))
    (GE.photonSplit d t₁.factorTerm.kin.projectorP t₁.factorTerm.kin.q t₁.kin.Q t₁.kin.i) m
  have hdot : LC.dot wilsonDir (GE.lcNeg (t₁.factorTerm.propMom 4 (GE.hardMap t₁ dir lsq ℓ m).1)) =
      LC.dot wilsonDir (GE.lcNeg (t₁.factorTerm.propMom 4 (GE.hardMap t₁ dir lsq ℓ 0).1)) := by
    rw [hsh m 4, dot_wilsonDir_lcNeg_minusShift]
  have hT := fun σ => vertexLeftQ_targetFactor_hardMap_of true f t₁ t₁ hc0 hc0 hc1 hv dir lsq ℓ hk hi hfree hlsub σ m
  have hP := antiVertexLeft_preIntegrandD_T1V_S1 f hb hpdf h₀ h₁ h₂
    ⟨dir, (GE.hardMap t₁ dir lsq ℓ m).1, lsq, e⟩ η d _ _ hins hres h8 h7
    (vertexLeftQ_gluonTermsD_line34_factorTerm true f h₁ hgn ⟨dir, (GE.hardMap t₁ dir lsq ℓ m).1, lsq, e⟩ η)
  rw [hP]
  dsimp only at hG ⊢
  rw [hdot, hG]
  simp only [hT]



/-- **[R.15a.3.p3.A6.2] `T₀T₁V` pre-integrand at `hardMap t₂`, antiquark graph** (`vertexLeft_preIntegrandD_T0T1V_hardMap` on `vertexLeftQ true f`) (the `t₂` analogue of
`vertexLeft_preIntegrandD_T1V_hardMap`): `preIntegrandD t₂ = K · (∑σ …)(m = 0) · (C a · N₂ₖ).eval m
/ ∏ den / 2`, with the same σ sum (of `t₁`) evaluated on the hard-cut fibre of `t₂`. -/
theorem antiVertexLeft_preIntegrandD_T0T1V_hardMap (f : Fin th.nf)
    {b t₀ t₁ t₂ : GE.Term (CtGraphs.vertexLeftQ true f)} (hres : ∀ e, t₁.res e = none)
    (hb : b.pairProj = []) (hpdf : b.kin.pdf = none) (h₀ : t₀ ∈ (approxTerm {0} b).support)
    (h₁ : t₁ ∈ (approxTerm {0, 3} b).support) (h₂ : t₂ ∈ (approxTerm {0, 3} t₀).support)
    (hgn : t₀.gnum 4 ≠ .kGluon)
    (htc0 : t₁.route.coord ⟨0, by simp [FGraph.loops]⟩ = 1)
    (hc0 : t₂.route.coord ⟨0, by simp [FGraph.loops]⟩ = 1)
    (hc1 : t₂.route.coord ⟨1, by simp [FGraph.loops]⟩ = 4)
    (hv : t₁.vsub 0 = GE.MomSub.id _) [Unique (GE.FreeLoop t₂)]
    (dir : Fin (CtGraphs.vertexLeftQ true f).g.loops → ℤ) (lsq : ℝ)
    (ℓ : LoopMomenta (CtGraphs.vertexLeftQ true f)) {k₀ : Fin (CtGraphs.vertexLeftQ true f).g.loops}
    {i : Fin (GE.cutReps (Γ := CtGraphs.vertexLeftQ true f)).length} (hk : t₂.hardPlus = some k₀)
    (hi : GE.hardCut t₂ k₀ = some i)
    (hfree : ∀ (i : Fin (GE.cutReps (Γ := CtGraphs.vertexLeftQ true f)).length)
      (j : Fin (CtGraphs.vertexLeftQ true f).g.loops), GE.cutLoop t₂ j = false →
      t₂.route.loopCoeff ((GE.cutReps (Γ := CtGraphs.vertexLeftQ true f)).get i) j = 0)
    (hlsub : ∀ j', GE.cutLoop t₂ j' = false →
      ∑ j, (t₂.route.loopCoeff ((GE.cutReps (Γ := CtGraphs.vertexLeftQ true f)).get i) j : ℝ) *
        (t₂.lsub ((GE.cutReps (Γ := CtGraphs.vertexLeftQ true f)).get i) j j').minus = 0)
    (hins₁ : ∀ h, t₁.ins h = 1) (hres₁ : ∀ e, t₁.res e = none) (hins₂ : ∀ h, t₂.ins h = 1) (hres₂ : ∀ e, t₂.res e = none)
    (h8 : GE.ltCoeff t₂.factorTerm dir 8 = 0) (h7 : GE.ltCoeff t₂.factorTerm dir 7 = 0)
    (hs8 : GE.freeSlope t₂ 8 (default : GE.FreeLoop t₂).1 = 0)
    (hs7 : GE.freeSlope t₂ 7 (default : GE.FreeLoop t₂).1 = 0)
    (η : ℝ) (d : ℂ) (m : GE.FreeLoop t₂ → ℝ) :
    GE.preIntegrandD t₂ ⟨dir, (GE.hardMap t₂ dir lsq ℓ m).1, lsq, false⟩ η d =
      1 / ((Nat.factorial (CtGraphs.vertexLeftQ true f).g.nV : ℂ) *
          (Nat.factorial (CtGraphs.vertexLeftQ true f).g.nH : ℂ)) * (1 / (4 * Real.pi : ℂ)) *
        (-1 : ℂ) ^ GE.closedFermionLoops (Γ := CtGraphs.vertexLeftQ true f) *
        (∑ σ ∈ Finset.univ.filter (fun σ : GE.Assign (CtGraphs.vertexLeftQ true f) => GE.tgtSpinOnly σ),
          GE.colorFactorD t₁ σ * GE.targetFactor t₁ σ (GE.hardMap t₂ dir lsq ℓ 0).1 0 *
            DiracModel4.γ (GE.cvec ⟨0, 1, 0⟩)
              (GE.spin4 ((CtGraphs.vertexLeftQ true f).g.field 0) (σ 0).1)
              (GE.spin4 ((CtGraphs.vertexLeftQ true f).g.field 1) (σ 1).1)) *
        (((C (Chain.sideConj true (-Complex.I) *
            (1 / (LC.dot wilsonDir (GE.lcNeg (t₂.factorTerm.propMom 4 (GE.hardMap t₂ dir lsq ℓ 0).1)) : ℂ)) *
            (Model.SM.feynmanDenom true
              (GE.sqD t₂.factorTerm ⟨dir, (GE.hardMap t₂ dir lsq ℓ 0).1, lsq, false⟩ 8) η)⁻¹) *
          vertexLeftN2k (t₂.factorTerm.kin.charge f) d
            ((lsq : ℂ) * (GE.ltCoeff t₂.factorTerm dir 4 * -GE.ltCoeff t₂.factorTerm dir 6 / (d - 2)))
            (t₂.factorTerm.propMom 4 (GE.hardMap t₂ dir lsq ℓ 0).1) t₂.factorTerm.kin.projectorP
            (GE.lcNeg (t₂.factorTerm.propMom 6 (GE.hardMap t₂ dir lsq ℓ 0).1))
            (GE.lcNeg (t₂.factorTerm.propMom 8 (GE.hardMap t₂ dir lsq ℓ 0).1))
            (t₂.factorTerm.propMom 7 (GE.hardMap t₂ dir lsq ℓ 0).1)
            (GE.freeSlope t₂ 4 (default : GE.FreeLoop t₂).1)
            (-GE.freeSlope t₂ 6 (default : GE.FreeLoop t₂).1) 0 0
            (GE.photonSplit d t₁.factorTerm.kin.projectorP t₁.factorTerm.kin.q t₁.kin.Q
              t₁.kin.i)).eval ((m default : ℝ) : ℂ) /
          ∏ j, Model.SM.feynmanDenom true
            (GE.sqD t₂.factorTerm ⟨dir, (GE.hardMap t₂ dir lsq ℓ m).1, lsq, false⟩
              (antiVertexLeftDenLines f j)) η) / 2) := by
  have hsh : ∀ (m' : GE.FreeLoop t₂ → ℝ) h,
      t₂.factorTerm.propMom h ((fun m'' => (GE.hardMap t₂ dir lsq ℓ m'').1) m') =
        (t₂.factorTerm.propMom h ((fun m'' => (GE.hardMap t₂ dir lsq ℓ m'').1) 0)).minusShift
          (m' default * (fun h => GE.freeSlope t₂ h (default : GE.FreeLoop t₂).1) h) :=
    fun m' h => GE.propMom_factorTerm_hardMap_minusShift t₂ dir lsq ℓ hk hi hfree hlsub m' h
  have hG := antiVertexLeftS2_hG_shift_k f t₂.factorTerm (fun m'' => (GE.hardMap t₂ dir lsq ℓ m'').1)
    (fun h => GE.freeSlope t₂ h (default : GE.FreeLoop t₂).1) hsh hs8 hs7 dir lsq η d
    (Chain.sideConj true (-Complex.I) *
      (1 / (LC.dot wilsonDir (GE.lcNeg (t₂.factorTerm.propMom 4 (GE.hardMap t₂ dir lsq ℓ 0).1)) : ℂ)))
    (GE.photonSplit d t₁.factorTerm.kin.projectorP t₁.factorTerm.kin.q t₁.kin.Q t₁.kin.i)
    hins₂ hres₂ h8 h7 m
  have hdot : LC.dot wilsonDir (GE.lcNeg (t₂.factorTerm.propMom 4 (GE.hardMap t₂ dir lsq ℓ m).1)) =
      LC.dot wilsonDir (GE.lcNeg (t₂.factorTerm.propMom 4 (GE.hardMap t₂ dir lsq ℓ 0).1)) := by
    rw [hsh m 4, dot_wilsonDir_lcNeg_minusShift]
  have hT := fun σ =>
    vertexLeftQ_targetFactor_hardMap_of true f t₁ t₂ htc0 hc0 hc1 hv dir lsq ℓ hk hi hfree hlsub σ m
  have hP := antiVertexLeft_preIntegrandD_T0T1V_S2 f hb hpdf h₀ h₁ h₂
    ⟨dir, (GE.hardMap t₂ dir lsq ℓ m).1, lsq, false⟩ rfl η d _ _ hins₁ hres₁ hins₂ hres₂ h8 h7
    (vertexLeftQ_gluonTermsD_line34_factorTerm true f h₂ hgn
      ⟨dir, (GE.hardMap t₂ dir lsq ℓ m).1, lsq, false⟩ η)
  rw [hP]
  dsimp only at hG ⊢
  rw [hdot, hG]
  simp only [hT]

/-- **[R.15a.3.p3.h5zz53]** Over `vertexLeftQ a f`: ** `hk` of `vertexLeft_hbar`:** every approximated term of a base term `b`
(routing `= b.route`) has `hardPlus = some 0`: `hardPlus` is `targetLoop b` (inherited,
[RG.11.d13c]), the single cut line `7` gives `(solveLoops b).head?`, and `solveLoops b = [0]`
([R.15a.3.p3.h5zz37]). -/
theorem vertexLeftQ_hardPlus_approx (a : Bool) (f : Fin th.nf) {b t₁ : GE.Term (CtGraphs.vertexLeftQ a f)}
    {A : Finset (Fin (CtGraphs.vertexLeftQ a f).g.nV)}
    (hR : GE.routing (CtGraphs.vertexLeftQ a f) = some b.route) (h₁ : t₁ ∈ (approxTerm A b).support) :
    t₁.hardPlus = some ⟨0, by simp [FGraph.loops]⟩ := by
  obtain ⟨-, hc0, hc1⟩ := vertexLeftQ_routing_eq a f hR
  rw [(approxTerm_support_fields _ b t₁ h₁).2.1, targetLoop, GE.vertexLeftQ_solveLoops a f b hc0 hc1]
  simp [GE.vertexLeftQ_cutReps a f]

/-- **[R.15a.3.p3.h5zz53]** Over `vertexLeftQ a f`: ** `hi` of `vertexLeft_hbar`:** the hard cut [GE.E14n] of `t₁` for loop `0`
exists: the only cut line is `7` (`cutReps = [7]`) and its loop-`0` plus coefficient is `−1 ≠ 0`. -/
theorem vertexLeftQ_hardCut_approx (a : Bool) (f : Fin th.nf) {b t₁ : GE.Term (CtGraphs.vertexLeftQ a f)}
    (hR : GE.routing (CtGraphs.vertexLeftQ a f) = some b.route) (hl : ∀ h, b.lsub h = GE.MomSub.id _)
    (h₁ : t₁ ∈ (approxTerm {0, 3} b).support) :
    ∃ i, GE.hardCut t₁ ⟨0, by simp [FGraph.loops]⟩ = some i := by
  obtain ⟨-, hc0, hc1⟩ := vertexLeftQ_routing_eq a f hR
  have hp := vertexLeftQ_plusCoeff_seven a f b hc0 hc1 hl t₁ h₁
  simp only [GE.hardCut]
  generalize hL : GE.cutReps (Γ := CtGraphs.vertexLeftQ a f) = L
  rw [GE.vertexLeftQ_cutReps a f] at hL
  subst hL
  simp [List.finRange_succ, hp]

/-- **[R.15a.3.p3.A6.2]** Over `vertexLeftQ a f`: on a term of `approxTerm A b` with `0 ∈ A`, the vertex substitution at the
target vertex `0` is the one of `b`. -/
theorem vertexLeftQ_vsub_zero_approx (a : Bool) (f : Fin th.nf) {A : Finset (Fin (CtGraphs.vertexLeftQ a f).g.nV)}
    (hA : (0 : Fin (CtGraphs.vertexLeftQ a f).g.nV) ∈ A) {b u : GE.Term (CtGraphs.vertexLeftQ a f)}
    (hu : u ∈ (approxTerm A b).support) : u.vsub 0 = b.vsub 0 := by
  rw [(approxTerm_support_subs A b u hu).1]
  simp [momProj, hA]

/-- **[R.15a.3.p3.A6.2]** Over `vertexLeftQ a f`: The gluon mark at `4` survives the approximation on `{0}`. -/
theorem vertexLeftQ_gnum_zero (a : Bool) (f : Fin th.nf) {b t₀ : GE.Term (CtGraphs.vertexLeftQ a f)}
    (h₀ : t₀ ∈ (approxTerm {0} b).support) : t₀.gnum 4 = b.gnum 4 := by
  rw [(vertexLeftQ_approxTerm a f b).1, Finsupp.support_single _ one_ne_zero,
    Finset.mem_singleton] at h₀
  subst h₀
  simp (config := {decide := true}) [addPair, kGluonsExcept, hardAttach, onShellHard, momProj]


/-- **[R.15a.3.p3.A6.2]** Over `vertexLeftQ a f`: ** `hi` for `t₂ ∈ approxTerm {0, 3} t₀`** (`t₀ ∈ approxTerm {0} b`): the hard
cut of `t₂` for loop `0` exists (line `7`, plus coefficient `−1`). -/
theorem vertexLeftQ_hardCut_approx₂ (a : Bool) (f : Fin th.nf) {b t₀ t₂ : GE.Term (CtGraphs.vertexLeftQ a f)}
    (hR : GE.routing (CtGraphs.vertexLeftQ a f) = some b.route) (hl : ∀ h, b.lsub h = GE.MomSub.id _)
    (h₀ : t₀ ∈ (approxTerm {0} b).support) (h₂ : t₂ ∈ (approxTerm {0, 3} t₀).support) :
    ∃ i, GE.hardCut t₂ ⟨0, by simp [FGraph.loops]⟩ = some i := by
  obtain ⟨-, hc0, hc1⟩ := vertexLeftQ_routing_eq a f hR
  have r0 := (approxTerm_support_fields _ b t₀ h₀).1
  have hr2 := (approxTerm_support_fields _ t₀ t₂ h₂).1
  have hout0 : (CtGraphs.vertexLeftQ a f).g.vtx 7 ∉ ({0} : Finset (Fin 5)) ∧
      (CtGraphs.vertexLeftQ a f).g.vtx ((CtGraphs.vertexLeftQ a f).g.pair 7) ∉ ({0} : Finset (Fin 5)) := by
    simp (config := {decide := true})
  have hout : (CtGraphs.vertexLeftQ a f).g.vtx 7 ∉ ({0, 3} : Finset (Fin 5)) ∧
      (CtGraphs.vertexLeftQ a f).g.vtx ((CtGraphs.vertexLeftQ a f).g.pair 7) ∉ ({0, 3} : Finset (Fin 5)) := by
    simp (config := {decide := true})
  have hd : ∀ j k, (t₂.factorTerm.lsub 7 j k).plus = if j = k then 1 else 0 := by
    intro j k
    change (t₂.lsub 7 j k).plus = _
    rw [approxTerm_support_lsub _ t₀ t₂ h₂]
    simp only [momProj]
    rw [if_pos hout]
    refine hardSub_comp_plus_of_plusDiag _ _ _ (fun j k => ?_) j k
    rw [approxTerm_support_lsub _ b t₀ h₀]
    simp only [momProj]
    rw [if_pos hout0, hl 7]
    exact hardSub_comp_id_plus _ _ j k
  have hp : GE.plusCoeff t₂ ⟨0, by simp [FGraph.loops]⟩ 7 = -1 := by
    rw [← GE.plusCoeff_factorTerm]
    simp only [GE.plusCoeff, GE.propMom_plus_of_plusDiag _ 7 hd]
    change ∑ j, (t₂.route.loopCoeff 7 j : ℝ) * _ + _ - (∑ j, (t₂.route.loopCoeff 7 j : ℝ) * _ + _) = _
    rw [hr2, r0, vertexLeftQ_sum_loops a f, vertexLeftQ_sum_loops a f,
      GE.vertexLeftQ_loopCoeff_seven a f b.route hc0,
      vertexLeftQ_loopCoeff_one_eq_zero a f b.route hc0 7 (by decide)]
    simp
  simp only [GE.hardCut]
  generalize hL : GE.cutReps (Γ := CtGraphs.vertexLeftQ a f) = L
  rw [GE.vertexLeftQ_cutReps a f] at hL
  subst hL
  simp [List.finRange_succ, hp]

/-- **[R.15a.3.p3.A6.2]** Antiquark graph `vertexLeftQ true f`: ** `vertexLeft_preIntegrandD_T1V_hardMap` from the base term**: the routing
hypotheses of the `t₁` lemma follow from the canonical routing of `b` (`vertexLeft_routing_eq`),
`b.lsub = id`, `b.vsub = id`, `b.ins = 1` (all true for `GE.Term.base`). -/
theorem antiVertexLeft_preIntegrandD_T1V_hardMap' (f : Fin th.nf)
    {b t₀ t₁ t₂ : GE.Term (CtGraphs.vertexLeftQ true f)}
    (hR : GE.routing (CtGraphs.vertexLeftQ true f) = some b.route) (hl : ∀ h, b.lsub h = GE.MomSub.id _)
    (hvb : ∀ v, b.vsub v = GE.MomSub.id _) (hinsb : ∀ h, b.ins h = 1) (hresb : ∀ e, b.res e = none)
    (hb : b.pairProj = []) (hpdf : b.kin.pdf = none) (h₀ : t₀ ∈ (approxTerm {0} b).support)
    (h₁ : t₁ ∈ (approxTerm {0, 3} b).support) (h₂ : t₂ ∈ (approxTerm {0, 3} t₀).support)
    (hgn : b.gnum 4 ≠ .kGluon) [Unique (GE.FreeLoop t₁)]
    (dir : Fin (CtGraphs.vertexLeftQ true f).g.loops → ℤ) (lsq : ℝ)
    (ℓ : LoopMomenta (CtGraphs.vertexLeftQ true f))
    (e : Bool) (η : ℝ) (d : ℂ) (m : GE.FreeLoop t₁ → ℝ) :
    GE.preIntegrandD t₁ ⟨dir, (GE.hardMap t₁ dir lsq ℓ m).1, lsq, e⟩ η d =
      1 / ((Nat.factorial (CtGraphs.vertexLeftQ true f).g.nV : ℂ) *
          (Nat.factorial (CtGraphs.vertexLeftQ true f).g.nH : ℂ)) * (1 / (4 * Real.pi : ℂ)) *
        (-1 : ℂ) ^ GE.closedFermionLoops (Γ := CtGraphs.vertexLeftQ true f) *
        (∑ σ ∈ Finset.univ.filter (fun σ : GE.Assign (CtGraphs.vertexLeftQ true f) => GE.tgtSpinOnly σ),
          GE.colorFactorD t₁ σ * GE.targetFactor t₁ σ (GE.hardMap t₁ dir lsq ℓ 0).1 0 *
            DiracModel4.γ (GE.cvec ⟨0, 1, 0⟩)
              (GE.spin4 ((CtGraphs.vertexLeftQ true f).g.field 0) (σ 0).1)
              (GE.spin4 ((CtGraphs.vertexLeftQ true f).g.field 1) (σ 1).1)) *
        ((C (Chain.sideConj true (-Complex.I) *
            (1 / (LC.dot wilsonDir (GE.lcNeg (t₁.factorTerm.propMom 4 (GE.hardMap t₁ dir lsq ℓ 0).1)) : ℂ)) *
            (Model.SM.feynmanDenom true
              (GE.sqD t₁.factorTerm ⟨dir, (GE.hardMap t₁ dir lsq ℓ 0).1, lsq, e⟩ 8) η)⁻¹) *
          vertexLeftN1k (t₁.factorTerm.kin.charge f) d
            (t₁.factorTerm.propMom 4 (GE.hardMap t₁ dir lsq ℓ 0).1) t₁.factorTerm.kin.projectorP
            (GE.lcNeg (t₁.factorTerm.propMom 6 (GE.hardMap t₁ dir lsq ℓ 0).1))
            (GE.lcNeg (t₁.factorTerm.propMom 8 (GE.hardMap t₁ dir lsq ℓ 0).1))
            (t₁.factorTerm.propMom 7 (GE.hardMap t₁ dir lsq ℓ 0).1)
            (GE.freeSlope t₁ 4 (default : GE.FreeLoop t₁).1) 0 0
            (GE.photonSplit d t₁.factorTerm.kin.projectorP t₁.factorTerm.kin.q t₁.kin.Q
              t₁.kin.i)).eval ((m default : ℝ) : ℂ) /
          ∏ j, Model.SM.feynmanDenom true
            (GE.sqD t₁.factorTerm ⟨dir, (GE.hardMap t₁ dir lsq ℓ m).1, lsq, e⟩
              (antiVertexLeftDenLines f j)) η) := by
  obtain ⟨-, hc0, hc1⟩ := vertexLeftQ_routing_eq true f hR
  have hr1 := (approxTerm_support_fields _ b t₁ h₁).1
  have hc0' : t₁.route.coord ⟨0, by simp [FGraph.loops]⟩ = 1 := by rw [hr1]; exact hc0
  have hc1' : t₁.route.coord ⟨1, by simp [FGraph.loops]⟩ = 4 := by rw [hr1]; exact hc1
  obtain ⟨i, hi⟩ := vertexLeftQ_hardCut_approx true f hR hl h₁
  have hs := vertexLeftQ_approxTerm_freeSlope true f b t₁ h₁
  exact antiVertexLeft_preIntegrandD_T1V_hardMap f hb hpdf h₀ h₁ h₂ hgn hc0' hc1'
    ((vertexLeftQ_vsub_zero_approx true f (by simp) h₁).trans (hvb 0)) dir lsq ℓ
    (vertexLeftQ_hardPlus_approx true f hR h₁) hi (GE.vertexLeftQ_hfree true f t₁ hc0' hc1')
    (GE.vertexLeftQ_hlsub true f t₁ hc0' hc1'
      (vertexLeftQ_approxTerm_lsub_minus true f b t₁ h₁ 7 (by simp) _ _) i)
    (fun h => by rw [approxTerm_support_ins _ b t₁ h₁]; exact hinsb h)
    (fun e => by rw [approxTerm_support_res _ b t₁ h₁]; exact hresb e)
    (vertexLeftQ_ltCoeff_hard true f h₁ dir).1 (vertexLeftQ_ltCoeff_hard true f h₁ dir).2
    (hs 8 (by simp) _) (hs 7 (by simp) _) e η d m


/-- **[R.15a.3.p3.A6.2]** Antiquark graph `vertexLeftQ true f`: ** `vertexLeft_preIntegrandD_T0T1V_hardMap` from the base term**: as
`vertexLeft_preIntegrandD_T1V_hardMap'`, for `t₂ ∈ approxTerm {0, 3} t₀` (hard cut of `t₂`:
`vertexLeft_hardCut_approx₂`). -/
theorem antiVertexLeft_preIntegrandD_T0T1V_hardMap' (f : Fin th.nf)
    {b t₀ t₁ t₂ : GE.Term (CtGraphs.vertexLeftQ true f)} (hres : ∀ e, t₁.res e = none)
    (hR : GE.routing (CtGraphs.vertexLeftQ true f) = some b.route) (hl : ∀ h, b.lsub h = GE.MomSub.id _)
    (hvb : ∀ v, b.vsub v = GE.MomSub.id _) (hinsb : ∀ h, b.ins h = 1) (hresb : ∀ e, b.res e = none)
    (hb : b.pairProj = []) (hpdf : b.kin.pdf = none) (h₀ : t₀ ∈ (approxTerm {0} b).support)
    (h₁ : t₁ ∈ (approxTerm {0, 3} b).support) (h₂ : t₂ ∈ (approxTerm {0, 3} t₀).support)
    (hgn : b.gnum 4 ≠ .kGluon) [Unique (GE.FreeLoop t₂)]
    (dir : Fin (CtGraphs.vertexLeftQ true f).g.loops → ℤ) (lsq : ℝ)
    (ℓ : LoopMomenta (CtGraphs.vertexLeftQ true f))
    (η : ℝ) (d : ℂ) (m : GE.FreeLoop t₂ → ℝ) :
    GE.preIntegrandD t₂ ⟨dir, (GE.hardMap t₂ dir lsq ℓ m).1, lsq, false⟩ η d =
      1 / ((Nat.factorial (CtGraphs.vertexLeftQ true f).g.nV : ℂ) *
          (Nat.factorial (CtGraphs.vertexLeftQ true f).g.nH : ℂ)) * (1 / (4 * Real.pi : ℂ)) *
        (-1 : ℂ) ^ GE.closedFermionLoops (Γ := CtGraphs.vertexLeftQ true f) *
        (∑ σ ∈ Finset.univ.filter (fun σ : GE.Assign (CtGraphs.vertexLeftQ true f) => GE.tgtSpinOnly σ),
          GE.colorFactorD t₁ σ * GE.targetFactor t₁ σ (GE.hardMap t₂ dir lsq ℓ 0).1 0 *
            DiracModel4.γ (GE.cvec ⟨0, 1, 0⟩)
              (GE.spin4 ((CtGraphs.vertexLeftQ true f).g.field 0) (σ 0).1)
              (GE.spin4 ((CtGraphs.vertexLeftQ true f).g.field 1) (σ 1).1)) *
        (((C (Chain.sideConj true (-Complex.I) *
            (1 / (LC.dot wilsonDir (GE.lcNeg (t₂.factorTerm.propMom 4 (GE.hardMap t₂ dir lsq ℓ 0).1)) : ℂ)) *
            (Model.SM.feynmanDenom true
              (GE.sqD t₂.factorTerm ⟨dir, (GE.hardMap t₂ dir lsq ℓ 0).1, lsq, false⟩ 8) η)⁻¹) *
          vertexLeftN2k (t₂.factorTerm.kin.charge f) d
            ((lsq : ℂ) * (GE.ltCoeff t₂.factorTerm dir 4 * -GE.ltCoeff t₂.factorTerm dir 6 / (d - 2)))
            (t₂.factorTerm.propMom 4 (GE.hardMap t₂ dir lsq ℓ 0).1) t₂.factorTerm.kin.projectorP
            (GE.lcNeg (t₂.factorTerm.propMom 6 (GE.hardMap t₂ dir lsq ℓ 0).1))
            (GE.lcNeg (t₂.factorTerm.propMom 8 (GE.hardMap t₂ dir lsq ℓ 0).1))
            (t₂.factorTerm.propMom 7 (GE.hardMap t₂ dir lsq ℓ 0).1)
            (GE.freeSlope t₂ 4 (default : GE.FreeLoop t₂).1)
            (-GE.freeSlope t₂ 6 (default : GE.FreeLoop t₂).1) 0 0
            (GE.photonSplit d t₁.factorTerm.kin.projectorP t₁.factorTerm.kin.q t₁.kin.Q
              t₁.kin.i)).eval ((m default : ℝ) : ℂ) /
          ∏ j, Model.SM.feynmanDenom true
            (GE.sqD t₂.factorTerm ⟨dir, (GE.hardMap t₂ dir lsq ℓ m).1, lsq, false⟩
              (antiVertexLeftDenLines f j)) η) / 2) := by
  obtain ⟨-, hc0, hc1⟩ := vertexLeftQ_routing_eq true f hR
  have r0 := (approxTerm_support_fields _ b t₀ h₀).1
  have hr1 := (approxTerm_support_fields _ b t₁ h₁).1
  have hr2 := (approxTerm_support_fields _ t₀ t₂ h₂).1
  have hR₀ : GE.routing (CtGraphs.vertexLeftQ true f) = some t₀.route := by rw [r0]; exact hR
  have hc0₀ : t₀.route.coord ⟨0, by simp [FGraph.loops]⟩ = 1 := by rw [r0]; exact hc0
  have hc1₀ : t₀.route.coord ⟨1, by simp [FGraph.loops]⟩ = 4 := by rw [r0]; exact hc1
  have htc0 : t₁.route.coord ⟨0, by simp [FGraph.loops]⟩ = 1 := by rw [hr1]; exact hc0
  have hc0' : t₂.route.coord ⟨0, by simp [FGraph.loops]⟩ = 1 := by rw [hr2]; exact hc0₀
  have hc1' : t₂.route.coord ⟨1, by simp [FGraph.loops]⟩ = 4 := by rw [hr2]; exact hc1₀
  obtain ⟨i, hi⟩ := vertexLeftQ_hardCut_approx₂ true f hR hl h₀ h₂
  have hs := vertexLeftQ_approxTerm_freeSlope true f t₀ t₂ h₂
  exact antiVertexLeft_preIntegrandD_T0T1V_hardMap (hres := hres) f hb hpdf h₀ h₁ h₂
    (by rw [vertexLeftQ_gnum_zero true f h₀]; exact hgn) htc0 hc0' hc1'
    ((vertexLeftQ_vsub_zero_approx true f (by simp) h₁).trans (hvb 0)) dir lsq ℓ
    (vertexLeftQ_hardPlus_approx true f hR₀ h₂) hi (GE.vertexLeftQ_hfree true f t₂ hc0' hc1')
    (GE.vertexLeftQ_hlsub true f t₂ hc0' hc1'
      (vertexLeftQ_approxTerm_lsub_minus true f t₀ t₂ h₂ 7 (by simp) _ _) i)
    (fun h => by rw [approxTerm_support_ins _ b t₁ h₁]; exact hinsb h)
    (fun e => by rw [approxTerm_support_res _ b t₁ h₁]; exact hresb e)
    (fun h => by rw [approxTerm_support_ins _ t₀ t₂ h₂, approxTerm_support_ins _ b t₀ h₀]; exact hinsb h)
    (fun e => by rw [approxTerm_support_res _ t₀ t₂ h₂, approxTerm_support_res _ b t₀ h₀]; exact hresb e)
    (vertexLeftQ_ltCoeff_hard true f h₂ dir).1 (vertexLeftQ_ltCoeff_hard true f h₂ dir).2
    (hs 8 (by simp) _) (hs 7 (by simp) _) η d m


/-- **[R.15a.3.p3.A6.2]** On `vertexLeftQ a f`, the hard-cut kinematics of `u ∈ approxTerm {0, 3} t` (and
its Jacobian factor) does not depend on `l_reg²`: only line `7` is cut and it has no `l_T`
([R.15a.3.p3.h5zk]). Holds for `t₁` and `t₂`. -/
theorem vertexLeftQ_hardMap_lsq (a : Bool) (f : Fin th.nf) (t : GE.Term (CtGraphs.vertexLeftQ a f))
    (u : GE.Term (CtGraphs.vertexLeftQ a f))
    (hu : u ∈ (approxTerm {0, 3} t).support) (dir : Fin (CtGraphs.vertexLeftQ a f).g.loops → ℤ)
    (lsq : ℝ) (ℓ : LoopMomenta (CtGraphs.vertexLeftQ a f)) (m : GE.FreeLoop u → ℝ) :
    GE.hardMap u dir lsq ℓ m = GE.hardMap u dir 0 ℓ m := by
  refine GE.hardMap_lsq_of_ltCoeff u dir lsq ℓ m fun i => ?_
  have key : ∀ x ∈ GE.cutReps (Γ := CtGraphs.vertexLeftQ a f), x = 7 := by
    rw [GE.vertexLeftQ_cutReps a f]; simp
  rw [key _ (List.get_mem _ _)]
  exact (vertexLeftQ_ltCoeff_hard a f hu dir).2

/-- **[R.15a.3.p3.A6.1] KH.a on `vertexLeftQ a f`:** for `t₁ ∈ approxTerm {0, 3} b` the hard map [GE.E14m]
at `ℓ` with loop `1`'s transverse momentum replaced by `v` is the one at `ℓ` with that replacement in
its momenta and the same Jacobian factor (the cut line `7` sees only `ℓ₀⁺` and `q`). With
`vertexLeft_hardMap_lsq`, the Jacobian factor and `k̂⁺` do not depend on `(l_reg², v)`. -/
theorem vertexLeftQ_hardMap_update_perp (a : Bool) (f : Fin th.nf) {b t₁ : GE.Term (CtGraphs.vertexLeftQ a f)}
    (hR : GE.routing (CtGraphs.vertexLeftQ a f) = some b.route) (hl : ∀ h, b.lsub h = GE.MomSub.id _)
    (h₁ : t₁ ∈ (approxTerm {0, 3} b).support) (dir : Fin (CtGraphs.vertexLeftQ a f).g.loops → ℤ)
    (lsq : ℝ) (ℓ : LoopMomenta (CtGraphs.vertexLeftQ a f)) (v : EuclideanSpace ℝ (Fin 2))
    (m : GE.FreeLoop t₁ → ℝ) :
    GE.hardMap t₁ dir lsq (Function.update ℓ ⟨1, by simp [FGraph.loops]⟩
        ((ℓ ⟨1, by simp [FGraph.loops]⟩).1, v)) m =
      (Function.update (GE.hardMap t₁ dir lsq ℓ m).1 ⟨1, by simp [FGraph.loops]⟩
          ⟨((GE.hardMap t₁ dir lsq ℓ m).1 ⟨1, by simp [FGraph.loops]⟩).plus,
            ((GE.hardMap t₁ dir lsq ℓ m).1 ⟨1, by simp [FGraph.loops]⟩).minus, v⟩,
        (GE.hardMap t₁ dir lsq ℓ m).2) := by
  obtain ⟨-, hc0, hc1⟩ := vertexLeftQ_routing_eq a f hR
  have hr1 := (approxTerm_support_fields _ b t₁ h₁).1
  have hc0' : t₁.route.coord ⟨0, by simp [FGraph.loops]⟩ = 1 := by rw [hr1]; exact hc0
  have h01 : (⟨0, by simp [FGraph.loops]⟩ : Fin (CtGraphs.vertexLeftQ a f).g.loops) ≠
      ⟨1, by simp [FGraph.loops]⟩ := by
    intro h; simp [Fin.ext_iff] at h
  refine GE.hardMap_update_perp t₁ dir lsq ℓ _ v m (fun i => ?_) (fun i L w => ?_)
  · rw [GE.vertexLeftQ_cutReps_get a f i]
    exact vertexLeftQ_loopCoeff_one_eq_zero a f t₁.route hc0' 7 (by decide)
  · rw [GE.vertexLeftQ_cutReps_get a f i, vertexLeftQ_propMom_seven a f b hc0 hl t₁ h₁,
      vertexLeftQ_propMom_seven a f b hc0 hl t₁ h₁, Function.update_of_ne h01]


/-- **[R.15a.3.p3.A6.2]** The two denominator lines of the `T₁V` / `T₀T₁V` numerator form over
`vertexLeftQ a f` (`vertexLeftDenLines`, `antiVertexLeftDenLines`). -/
def vertexLeftQDenLines : (a : Bool) → (f : Fin th.nf) → Fin 2 → Fin (CtGraphs.vertexLeftQ a f).g.nH
  | false, f => vertexLeftDenLines f
  | true, f => antiVertexLeftDenLines f

/-- **[R.15a.3.p3.A6.2]** The target spinor factor of the σ sum over `vertexLeftQ a f`:
`γ⁺[σ 1, σ 0]` on the quark graph, `γ⁺[σ 0, σ 1]` on the antiquark graph. -/
noncomputable def vertexLeftQSpin : (a : Bool) → (f : Fin th.nf) → GE.Assign (CtGraphs.vertexLeftQ a f) → ℂ
  | false, f, σ => DiracModel4.γ (GE.cvec ⟨0, 1, 0⟩)
      (GE.spin4 ((CtGraphs.vertexLeftQ false f).g.field 1) (σ 1).1)
      (GE.spin4 ((CtGraphs.vertexLeftQ false f).g.field 0) (σ 0).1)
  | true, f, σ => DiracModel4.γ (GE.cvec ⟨0, 1, 0⟩)
      (GE.spin4 ((CtGraphs.vertexLeftQ true f).g.field 0) (σ 0).1)
      (GE.spin4 ((CtGraphs.vertexLeftQ true f).g.field 1) (σ 1).1)

/-- **[R.15a.3.p3.A6.2] `vertexLeft_preIntegrandD_T1V_hardMap'` over `vertexLeftQ a f`** (both flavours: line `cond a 8 5`, `(p₂, p₅) = cond a (−p₆, −p₈) (p₂, p₅)`, `vertexLeftQSpin`, `vertexLeftQDenLines`); from the base term: the routing
hypotheses of the `t₁` lemma follow from the canonical routing of `b` (`vertexLeft_routing_eq`),
`b.lsub = id`, `b.vsub = id`, `b.ins = 1` (all true for `GE.Term.base`). -/
theorem vertexLeftQ_preIntegrandD_T1V_hardMap' (a : Bool) (f : Fin th.nf)
    {b t₀ t₁ t₂ : GE.Term (CtGraphs.vertexLeftQ a f)}
    (hR : GE.routing (CtGraphs.vertexLeftQ a f) = some b.route) (hl : ∀ h, b.lsub h = GE.MomSub.id _)
    (hvb : ∀ v, b.vsub v = GE.MomSub.id _) (hinsb : ∀ h, b.ins h = 1) (hresb : ∀ e, b.res e = none)
    (hb : b.pairProj = []) (hpdf : b.kin.pdf = none) (h₀ : t₀ ∈ (approxTerm {0} b).support)
    (h₁ : t₁ ∈ (approxTerm {0, 3} b).support) (h₂ : t₂ ∈ (approxTerm {0, 3} t₀).support)
    (hgn : b.gnum 4 ≠ .kGluon) [Unique (GE.FreeLoop t₁)]
    (dir : Fin (CtGraphs.vertexLeftQ a f).g.loops → ℤ) (lsq : ℝ)
    (ℓ : LoopMomenta (CtGraphs.vertexLeftQ a f))
    (e : Bool) (η : ℝ) (d : ℂ) (m : GE.FreeLoop t₁ → ℝ) :
    GE.preIntegrandD t₁ ⟨dir, (GE.hardMap t₁ dir lsq ℓ m).1, lsq, e⟩ η d =
      1 / ((Nat.factorial (CtGraphs.vertexLeftQ a f).g.nV : ℂ) *
          (Nat.factorial (CtGraphs.vertexLeftQ a f).g.nH : ℂ)) * (1 / (4 * Real.pi : ℂ)) *
        (-1 : ℂ) ^ GE.closedFermionLoops (Γ := CtGraphs.vertexLeftQ a f) *
        (∑ σ ∈ Finset.univ.filter (fun σ : GE.Assign (CtGraphs.vertexLeftQ a f) => GE.tgtSpinOnly σ),
          GE.colorFactorD t₁ σ * GE.targetFactor t₁ σ (GE.hardMap t₁ dir lsq ℓ 0).1 0 *
            vertexLeftQSpin a f σ) *
        ((C (Chain.sideConj true (-Complex.I) *
            (1 / (LC.dot wilsonDir (GE.lcNeg (t₁.factorTerm.propMom 4 (GE.hardMap t₁ dir lsq ℓ 0).1)) : ℂ)) *
            (Model.SM.feynmanDenom true
              (GE.sqD t₁.factorTerm ⟨dir, (GE.hardMap t₁ dir lsq ℓ 0).1, lsq, e⟩ (cond a 8 5)) η)⁻¹) *
          vertexLeftN1k (t₁.factorTerm.kin.charge f) d
            (t₁.factorTerm.propMom 4 (GE.hardMap t₁ dir lsq ℓ 0).1) t₁.factorTerm.kin.projectorP
            (cond a (GE.lcNeg (t₁.factorTerm.propMom 6 (GE.hardMap t₁ dir lsq ℓ 0).1))
              (t₁.factorTerm.propMom 2 (GE.hardMap t₁ dir lsq ℓ 0).1))
            (cond a (GE.lcNeg (t₁.factorTerm.propMom 8 (GE.hardMap t₁ dir lsq ℓ 0).1))
              (t₁.factorTerm.propMom 5 (GE.hardMap t₁ dir lsq ℓ 0).1))
            (t₁.factorTerm.propMom 7 (GE.hardMap t₁ dir lsq ℓ 0).1)
            (GE.freeSlope t₁ 4 (default : GE.FreeLoop t₁).1) 0 0
            (GE.photonSplit d t₁.factorTerm.kin.projectorP t₁.factorTerm.kin.q t₁.kin.Q
              t₁.kin.i)).eval ((m default : ℝ) : ℂ) /
          ∏ j, Model.SM.feynmanDenom true
            (GE.sqD t₁.factorTerm ⟨dir, (GE.hardMap t₁ dir lsq ℓ m).1, lsq, e⟩
              (vertexLeftQDenLines a f j)) η) := by
  cases a
  · letI : Unique (GE.FreeLoop (Γ := CtGraphs.vertexLeft f) t₁) := ‹Unique (GE.FreeLoop t₁)›
    exact vertexLeft_preIntegrandD_T1V_hardMap' f hR hl hvb hinsb hresb hb hpdf h₀ h₁ h₂ hgn dir lsq ℓ e η d m
  · exact antiVertexLeft_preIntegrandD_T1V_hardMap' f hR hl hvb hinsb hresb hb hpdf h₀ h₁ h₂ hgn dir lsq ℓ e η d m

/-- **[R.15a.3.p3.A6.2] `vertexLeft_preIntegrandD_T0T1V_hardMap'` over `vertexLeftQ a f`** (both flavours: line
`cond a 8 5`, `(p₂, p₅) = cond a (−p₆, −p₈) (p₂, p₅)`, `l_T` coefficient `cond a (−lt₆) lt₂`, slope
`cond a (−s₆) s₂`, `vertexLeftQSpin`, `vertexLeftQDenLines`). -/
theorem vertexLeftQ_preIntegrandD_T0T1V_hardMap' (a : Bool) (f : Fin th.nf)
    {b t₀ t₁ t₂ : GE.Term (CtGraphs.vertexLeftQ a f)} (hres : ∀ e, t₁.res e = none)
    (hR : GE.routing (CtGraphs.vertexLeftQ a f) = some b.route) (hl : ∀ h, b.lsub h = GE.MomSub.id _)
    (hvb : ∀ v, b.vsub v = GE.MomSub.id _) (hinsb : ∀ h, b.ins h = 1) (hresb : ∀ e, b.res e = none)
    (hb : b.pairProj = []) (hpdf : b.kin.pdf = none) (h₀ : t₀ ∈ (approxTerm {0} b).support)
    (h₁ : t₁ ∈ (approxTerm {0, 3} b).support) (h₂ : t₂ ∈ (approxTerm {0, 3} t₀).support)
    (hgn : b.gnum 4 ≠ .kGluon) [Unique (GE.FreeLoop t₂)]
    (dir : Fin (CtGraphs.vertexLeftQ a f).g.loops → ℤ) (lsq : ℝ)
    (ℓ : LoopMomenta (CtGraphs.vertexLeftQ a f))
    (η : ℝ) (d : ℂ) (m : GE.FreeLoop t₂ → ℝ) :
    GE.preIntegrandD t₂ ⟨dir, (GE.hardMap t₂ dir lsq ℓ m).1, lsq, false⟩ η d =
      1 / ((Nat.factorial (CtGraphs.vertexLeftQ a f).g.nV : ℂ) *
          (Nat.factorial (CtGraphs.vertexLeftQ a f).g.nH : ℂ)) * (1 / (4 * Real.pi : ℂ)) *
        (-1 : ℂ) ^ GE.closedFermionLoops (Γ := CtGraphs.vertexLeftQ a f) *
        (∑ σ ∈ Finset.univ.filter (fun σ : GE.Assign (CtGraphs.vertexLeftQ a f) => GE.tgtSpinOnly σ),
          GE.colorFactorD t₁ σ * GE.targetFactor t₁ σ (GE.hardMap t₂ dir lsq ℓ 0).1 0 *
            vertexLeftQSpin a f σ) *
        (((C (Chain.sideConj true (-Complex.I) *
            (1 / (LC.dot wilsonDir (GE.lcNeg (t₂.factorTerm.propMom 4 (GE.hardMap t₂ dir lsq ℓ 0).1)) : ℂ)) *
            (Model.SM.feynmanDenom true
              (GE.sqD t₂.factorTerm ⟨dir, (GE.hardMap t₂ dir lsq ℓ 0).1, lsq, false⟩ (cond a 8 5)) η)⁻¹) *
          vertexLeftN2k (t₂.factorTerm.kin.charge f) d
            ((lsq : ℂ) * (GE.ltCoeff t₂.factorTerm dir 4 *
              cond a (-GE.ltCoeff t₂.factorTerm dir 6) (GE.ltCoeff t₂.factorTerm dir 2) / (d - 2)))
            (t₂.factorTerm.propMom 4 (GE.hardMap t₂ dir lsq ℓ 0).1) t₂.factorTerm.kin.projectorP
            (cond a (GE.lcNeg (t₂.factorTerm.propMom 6 (GE.hardMap t₂ dir lsq ℓ 0).1))
              (t₂.factorTerm.propMom 2 (GE.hardMap t₂ dir lsq ℓ 0).1))
            (cond a (GE.lcNeg (t₂.factorTerm.propMom 8 (GE.hardMap t₂ dir lsq ℓ 0).1))
              (t₂.factorTerm.propMom 5 (GE.hardMap t₂ dir lsq ℓ 0).1))
            (t₂.factorTerm.propMom 7 (GE.hardMap t₂ dir lsq ℓ 0).1)
            (GE.freeSlope t₂ 4 (default : GE.FreeLoop t₂).1)
            (cond a (-GE.freeSlope t₂ 6 (default : GE.FreeLoop t₂).1)
              (GE.freeSlope t₂ 2 (default : GE.FreeLoop t₂).1)) 0 0
            (GE.photonSplit d t₁.factorTerm.kin.projectorP t₁.factorTerm.kin.q t₁.kin.Q
              t₁.kin.i)).eval ((m default : ℝ) : ℂ) /
          ∏ j, Model.SM.feynmanDenom true
            (GE.sqD t₂.factorTerm ⟨dir, (GE.hardMap t₂ dir lsq ℓ m).1, lsq, false⟩
              (vertexLeftQDenLines a f j)) η) / 2) := by
  cases a
  · letI : Unique (GE.FreeLoop (Γ := CtGraphs.vertexLeft f) t₂) := ‹Unique (GE.FreeLoop t₂)›
    exact vertexLeft_preIntegrandD_T0T1V_hardMap' (hres := hres) f hR hl hvb hinsb hresb hb hpdf h₀ h₁ h₂ hgn dir lsq ℓ η d m
  · exact antiVertexLeft_preIntegrandD_T0T1V_hardMap' (hres := hres) f hR hl hvb hinsb hresb hb hpdf h₀ h₁ h₂ hgn dir lsq ℓ η d m

end DISFact
