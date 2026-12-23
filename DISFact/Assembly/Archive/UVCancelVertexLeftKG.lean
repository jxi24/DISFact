import DISFact.Assembly.Archive.UVPlusValues
import DISFact.Assembly.Archive.UVCancelVertexLeftKF

/-!
# [R.15a.3.p3.A6.2] The `hG` inputs of h5zz33 with the routing hypotheses discharged

Step (d) of B62's A6 plan, first part: the two pre-integrand lemmas
`vertexLeft_preIntegrandD_T1V_hardMap`, `vertexLeft_preIntegrandD_T0T1V_hardMap` with the explicit
routing hypotheses (coordinates, `hk`, `hi`, `hfree`, `hlsub`, `hins`, `ltCoeff`, free slopes)
discharged from the base term `b` (canonical routing, identity substitutions and insertions).

**Archived 2026-12-23** (B99 A-4d): only about the old values in `(l⁺, l_T)` (`uvBarInputPlus` [R.15a.3.p2.v88b]), no longer the evaluator's.
-/

open Filter Topology Polynomial

namespace DISFact

variable {th : QCDTheory}

/-- **[R.15a.3.p3.A6.2]** On a term of `approxTerm A b` with `0 ∈ A`, the vertex substitution at the
target vertex `0` is the one of `b`. -/
theorem vertexLeft_vsub_zero_approx (f : Fin th.nf) {A : Finset (Fin (CtGraphs.vertexLeft f).g.nV)}
    (hA : (0 : Fin (CtGraphs.vertexLeft f).g.nV) ∈ A) {b u : GE.Term (CtGraphs.vertexLeft f)}
    (hu : u ∈ (approxTerm A b).support) : u.vsub 0 = b.vsub 0 := by
  rw [(approxTerm_support_subs A b u hu).1]
  simp [momProj, hA]

/-- **[R.15a.3.p3.A6.2]** The gluon mark at `4` survives the approximation on `{0}`. -/
theorem vertexLeft_gnum_zero (f : Fin th.nf) {b t₀ : GE.Term (CtGraphs.vertexLeft f)}
    (h₀ : t₀ ∈ (approxTerm {0} b).support) : t₀.gnum 4 = b.gnum 4 := by
  rw [(vertexLeft_approxTerm f b).1, Finsupp.support_single _ one_ne_zero,
    Finset.mem_singleton] at h₀
  subst h₀
  simp (config := {decide := true}) [addPair, kGluonsExcept, hardAttach, onShellHard, momProj]

/-- **[R.15a.3.p3.A6.2] `vertexLeft_preIntegrandD_T1V_hardMap` from the base term**: the routing
hypotheses of the `t₁` lemma follow from the canonical routing of `b` (`vertexLeft_routing_eq`),
`b.lsub = id`, `b.vsub = id`, `b.ins = 1` (all true for `GE.Term.base`). -/
theorem vertexLeft_preIntegrandD_T1V_hardMap' (f : Fin th.nf)
    {b t₀ t₁ t₂ : GE.Term (CtGraphs.vertexLeft f)}
    (hR : GE.routing (CtGraphs.vertexLeft f) = some b.route) (hl : ∀ h, b.lsub h = GE.MomSub.id _)
    (hvb : ∀ v, b.vsub v = GE.MomSub.id _) (hinsb : ∀ h, b.ins h = 1) (hresb : ∀ e, b.res e = none)
    (hb : b.pairProj = []) (hpdf : b.kin.pdf = none) (h₀ : t₀ ∈ (approxTerm {0} b).support)
    (h₁ : t₁ ∈ (approxTerm {0, 3} b).support) (h₂ : t₂ ∈ (approxTerm {0, 3} t₀).support)
    (hgn : b.gnum 4 ≠ .kGluon) [Unique (GE.FreeLoop t₁)]
    (dir : Fin (CtGraphs.vertexLeft f).g.loops → ℤ) (lsq : ℝ)
    (ℓ : LoopMomenta (CtGraphs.vertexLeft f))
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
  obtain ⟨-, hc0, hc1⟩ := vertexLeft_routing_eq f hR
  have hr1 := (approxTerm_support_fields _ b t₁ h₁).1
  have hc0' : t₁.route.coord ⟨0, by simp [FGraph.loops]⟩ = 1 := by rw [hr1]; exact hc0
  have hc1' : t₁.route.coord ⟨1, by simp [FGraph.loops]⟩ = 4 := by rw [hr1]; exact hc1
  obtain ⟨i, hi⟩ := vertexLeft_hardCut_approx f hR hl h₁
  have hs := vertexLeft_approxTerm_freeSlope f b hc0 hc1 t₁ h₁
  exact vertexLeft_preIntegrandD_T1V_hardMap f hb hpdf h₀ h₁ h₂ hgn hc0' hc1'
    ((vertexLeft_vsub_zero_approx f (by simp) h₁).trans (hvb 0)) dir lsq ℓ
    (vertexLeft_hardPlus_approx f hR h₁) hi (GE.vertexLeft_hfree f t₁ hc0' hc1')
    (GE.vertexLeft_hlsub f t₁ hc0' hc1'
      (vertexLeft_approxTerm_lsub_minus f b hc0 hc1 t₁ h₁ 7 (by decide) _ _) i)
    (fun h => by rw [approxTerm_support_ins _ b t₁ h₁]; exact hinsb h)
    (fun e => by rw [approxTerm_support_res _ b t₁ h₁]; exact hresb e)
    (vertexLeft_ltCoeff_hard f h₁ dir).1 (vertexLeft_ltCoeff_hard f h₁ dir).2
    (hs 5 (by decide) _) (hs 7 (by decide) _) e η d m

/-- **[R.15a.3.p3.A6.2]** The hard-part substitution after a substitution with identity plus
entries has identity plus entries. -/
theorem hardSub_comp_plus_of_plusDiag {nf : ℕ} {Γ : CutGraph nf} (ρ : GE.MomentumRouting Γ)
    (A : Finset (Fin Γ.g.nV)) (σ : GE.MomSub Γ)
    (hσ : ∀ j k, (σ j k).plus = if j = k then 1 else 0) (j k : Fin Γ.g.loops) :
    ((hardSub ρ A).comp σ j k).plus = if j = k then 1 else 0 := by
  simp only [GE.MomSub.comp, hσ, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, hardSub]
  by_cases hjk : j = k <;> simp [hjk, apply_ite GE.CompScale.plus, GE.CompScale.collinear]

/-- **[R.15a.3.p3.A6.2] `hi` for `t₂ ∈ approxTerm {0, 3} t₀`** (`t₀ ∈ approxTerm {0} b`): the hard
cut of `t₂` for loop `0` exists (line `7`, plus coefficient `−1`). -/
theorem vertexLeft_hardCut_approx₂ (f : Fin th.nf) {b t₀ t₂ : GE.Term (CtGraphs.vertexLeft f)}
    (hR : GE.routing (CtGraphs.vertexLeft f) = some b.route) (hl : ∀ h, b.lsub h = GE.MomSub.id _)
    (h₀ : t₀ ∈ (approxTerm {0} b).support) (h₂ : t₂ ∈ (approxTerm {0, 3} t₀).support) :
    ∃ i, GE.hardCut t₂ ⟨0, by simp [FGraph.loops]⟩ = some i := by
  obtain ⟨-, hc0, hc1⟩ := vertexLeft_routing_eq f hR
  have r0 := (approxTerm_support_fields _ b t₀ h₀).1
  have hr2 := (approxTerm_support_fields _ t₀ t₂ h₂).1
  have hout0 : (CtGraphs.vertexLeft f).g.vtx 7 ∉ ({0} : Finset (Fin 5)) ∧
      (CtGraphs.vertexLeft f).g.vtx ((CtGraphs.vertexLeft f).g.pair 7) ∉ ({0} : Finset (Fin 5)) := by
    simp (config := {decide := true})
  have hout : (CtGraphs.vertexLeft f).g.vtx 7 ∉ ({0, 3} : Finset (Fin 5)) ∧
      (CtGraphs.vertexLeft f).g.vtx ((CtGraphs.vertexLeft f).g.pair 7) ∉ ({0, 3} : Finset (Fin 5)) := by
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
    rw [hr2, r0, vertexLeft_sum_loops f, vertexLeft_sum_loops f,
      GE.vertexLeft_loopCoeff_seven f b.route hc0,
      vertexLeft_loopCoeff_one_eq_zero f b.route hc0 7 (by decide)]
    simp
  simp only [GE.hardCut]
  generalize hL : GE.cutReps (Γ := CtGraphs.vertexLeft f) = L
  rw [GE.vertexLeft_cutReps f] at hL
  subst hL
  simp [List.finRange_succ, hp]

/-- **[R.15a.3.p3.A6.2] `vertexLeft_preIntegrandD_T0T1V_hardMap` from the base term**: as
`vertexLeft_preIntegrandD_T1V_hardMap'`, for `t₂ ∈ approxTerm {0, 3} t₀` (hard cut of `t₂`:
`vertexLeft_hardCut_approx₂`). -/
theorem vertexLeft_preIntegrandD_T0T1V_hardMap' (f : Fin th.nf)
    {b t₀ t₁ t₂ : GE.Term (CtGraphs.vertexLeft f)} (hres : ∀ e, t₁.res e = none)
    (hR : GE.routing (CtGraphs.vertexLeft f) = some b.route) (hl : ∀ h, b.lsub h = GE.MomSub.id _)
    (hvb : ∀ v, b.vsub v = GE.MomSub.id _) (hinsb : ∀ h, b.ins h = 1) (hresb : ∀ e, b.res e = none)
    (hb : b.pairProj = []) (hpdf : b.kin.pdf = none) (h₀ : t₀ ∈ (approxTerm {0} b).support)
    (h₁ : t₁ ∈ (approxTerm {0, 3} b).support) (h₂ : t₂ ∈ (approxTerm {0, 3} t₀).support)
    (hgn : b.gnum 4 ≠ .kGluon) [Unique (GE.FreeLoop t₂)]
    (dir : Fin (CtGraphs.vertexLeft f).g.loops → ℤ) (lsq : ℝ)
    (ℓ : LoopMomenta (CtGraphs.vertexLeft f))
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
  obtain ⟨-, hc0, hc1⟩ := vertexLeft_routing_eq f hR
  have r0 := (approxTerm_support_fields _ b t₀ h₀).1
  have hr1 := (approxTerm_support_fields _ b t₁ h₁).1
  have hr2 := (approxTerm_support_fields _ t₀ t₂ h₂).1
  have hR₀ : GE.routing (CtGraphs.vertexLeft f) = some t₀.route := by rw [r0]; exact hR
  have hc0₀ : t₀.route.coord ⟨0, by simp [FGraph.loops]⟩ = 1 := by rw [r0]; exact hc0
  have hc1₀ : t₀.route.coord ⟨1, by simp [FGraph.loops]⟩ = 4 := by rw [r0]; exact hc1
  have htc0 : t₁.route.coord ⟨0, by simp [FGraph.loops]⟩ = 1 := by rw [hr1]; exact hc0
  have hc0' : t₂.route.coord ⟨0, by simp [FGraph.loops]⟩ = 1 := by rw [hr2]; exact hc0₀
  have hc1' : t₂.route.coord ⟨1, by simp [FGraph.loops]⟩ = 4 := by rw [hr2]; exact hc1₀
  obtain ⟨i, hi⟩ := vertexLeft_hardCut_approx₂ f hR hl h₀ h₂
  have hs := vertexLeft_approxTerm_freeSlope f t₀ hc0₀ hc1₀ t₂ h₂
  exact vertexLeft_preIntegrandD_T0T1V_hardMap (hres := hres) f hb hpdf h₀ h₁ h₂
    (by rw [vertexLeft_gnum_zero f h₀]; exact hgn) htc0 hc0' hc1'
    ((vertexLeft_vsub_zero_approx f (by simp) h₁).trans (hvb 0)) dir lsq ℓ
    (vertexLeft_hardPlus_approx f hR₀ h₂) hi (GE.vertexLeft_hfree f t₂ hc0' hc1')
    (GE.vertexLeft_hlsub f t₂ hc0' hc1'
      (vertexLeft_approxTerm_lsub_minus f t₀ hc0₀ hc1₀ t₂ h₂ 7 (by decide) _ _) i)
    (fun h => by rw [approxTerm_support_ins _ b t₁ h₁]; exact hinsb h)
    (fun e => by rw [approxTerm_support_res _ b t₁ h₁]; exact hresb e)
    (fun h => by rw [approxTerm_support_ins _ t₀ t₂ h₂, approxTerm_support_ins _ b t₀ h₀]; exact hinsb h)
    (fun e => by rw [approxTerm_support_res _ t₀ t₂ h₂, approxTerm_support_res _ b t₀ h₀]; exact hresb e)
    (vertexLeft_ltCoeff_hard f h₂ dir).1 (vertexLeft_ltCoeff_hard f h₂ dir).2
    (hs 5 (by decide) _) (hs 7 (by decide) _) η d m

/-- **[R.15a.3.p3.A6.2]** A base term [GE.12a] satisfies the helper hypotheses of the KF wrappers
(identity substitutions, insertions `1`, no K-gluon mark, no pair projection). -/
theorem term_base_kf_hyps {nf : ℕ} {Γ : CutGraph nf} (k : GE.Kin nf) (R : GE.MomentumRouting Γ) :
    (∀ h, (GE.Term.base k R).lsub h = GE.MomSub.id Γ) ∧
      (∀ v, (GE.Term.base k R).vsub v = GE.MomSub.id Γ) ∧ (∀ h, (GE.Term.base k R).ins h = 1) ∧
      (∀ h, (GE.Term.base k R).gnum h ≠ .kGluon) ∧ (GE.Term.base k R).pairProj = [] :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => by simp [GE.Term.base], rfl⟩

end DISFact
