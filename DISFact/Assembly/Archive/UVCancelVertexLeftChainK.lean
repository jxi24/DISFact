import DISFact.Assembly.Archive.UVPlusValues
import DISFact.Assembly.Archive.UVCancelVertexLeftKI
import DISFact.Assembly.UVCancelVertexLeftChain

/-!
# [R.15a.3.p3] The chain term `t₂ = T_{0}(T_{0,3} b)` of `vertexLeft` as a `T₁V`-shaped term

[R.15a.3.p3.h5zz63] `vertexLeft_chain_term` writes `t₂ ∈ T_{0} t₁`, `t₁ ∈ T_{0,3} b`, as `t₁` with an
extra `hardSub {0}` at vertex `3` and on the half-edges `2`, `4`, `6`, `9`. Those half-edges and vertex
`3` are not touched by `momProj {0, 3}` (one end in `{0, 3}`), so `t₂` is itself a term of
`T_{0,3} b'` for the base `b' = vertexLeftChainBase f b` that carries the extra `hardSub {0}`
already. Every `T₁V` lemma stated for an arbitrary base (KF) then applies to `t₂`; the hypotheses
that need `b.lsub = id` (the hard cut) are read off `t₁`. (B62, "Step 5 (A)", carry-over item (2), (3).)

**Archived 2026-12-23** (B99 A-4d): only about the old values in `(l⁺, l_T)` (`uvBarInputPlus` [R.15a.3.p2.v88b]), no longer the evaluator's.
-/

open Filter Topology Polynomial

namespace DISFact

variable {th : QCDTheory}

/-- **[R.15a.3.p3.h5zz65] Base of the chain term:** `b` with the extra target projection
`hardSub {0}` at vertex `3` and on the half-edges `2`, `4`, `6`, `9` (the shape of
[R.15a.3.p3.h5zz63]). -/
def vertexLeftChainBase (f : Fin th.nf) (b : GE.Term (CtGraphs.vertexLeft f)) :
    GE.Term (CtGraphs.vertexLeft f) :=
  { b with
    vsub := fun v => if v = 3 then (hardSub b.route {0}).comp (b.vsub v) else b.vsub v
    lsub := fun h => if h ∈ ({2, 4, 6, 9} : Finset (Fin 12)) then
      (hardSub b.route {0}).comp (b.lsub h) else b.lsub h }

/-- **[R.15a.3.p3.h5zz65]** Fields of the chain base that agree with `b`. -/
theorem vertexLeftChainBase_fields (f : Fin th.nf) (b : GE.Term (CtGraphs.vertexLeft f)) :
    (vertexLeftChainBase f b).route = b.route ∧ (vertexLeftChainBase f b).pairProj = b.pairProj ∧
      (vertexLeftChainBase f b).kin = b.kin ∧ (vertexLeftChainBase f b).gnum = b.gnum ∧
      (vertexLeftChainBase f b).ins = b.ins ∧ (vertexLeftChainBase f b).vsub 0 = b.vsub 0 :=
  ⟨rfl, rfl, rfl, rfl, rfl, if_neg (t := (hardSub b.route {0}).comp (b.vsub 0)) (by decide : (0 : Fin 5) ≠ 3)⟩

/-- **[R.15a.3.p3.h5zz65] The chain term is a `T₁V` term of the chain base:** for `t₁ ∈ T_{0,3} b`
and `t₂ ∈ T_{0} t₁` (base term without pair projection), `t₂ ∈ T_{0,3} (vertexLeftChainBase f b)`. -/
theorem vertexLeft_chain_mem_base (f : Fin th.nf) {b t₁ t₂ : GE.Term (CtGraphs.vertexLeft f)}
    (hb : b.pairProj = []) (h₁ : t₁ ∈ (approxTerm {0, 3} b).support)
    (h₂ : t₂ ∈ (approxTerm {0} t₁).support) :
    t₂ ∈ (approxTerm {0, 3} (vertexLeftChainBase f b)).support := by
  rw [vertexLeft_chain_term f hb h₁ h₂]
  have e₁ := (vertexLeft_approxTerm f b).2
  rw [e₁, Finsupp.support_single _ one_ne_zero, Finset.mem_singleton] at h₁
  subst h₁
  rw [(vertexLeft_approxTerm f (vertexLeftChainBase f b)).2,
    Finsupp.support_single _ one_ne_zero, Finset.mem_singleton]
  simp only [vertexLeftChainBase, addPair, kGluonsExcept, onShellHard, momProj, targetLoop]
  congr 1
  · funext v; fin_cases v <;> simp
  · funext h; fin_cases h <;> simp

/-- **[R.15a.3.p3.h5zz65] The hard cut of the chain term** (from `t₁`, whose line `7` it shares):
`hardCut t₂ 0` is defined. -/
theorem vertexLeft_hardCut_chain (f : Fin th.nf) {b t₁ t₂ : GE.Term (CtGraphs.vertexLeft f)}
    (hR : GE.routing (CtGraphs.vertexLeft f) = some b.route) (hl : ∀ h, b.lsub h = GE.MomSub.id _)
    (hb : b.pairProj = []) (h₁ : t₁ ∈ (approxTerm {0, 3} b).support)
    (h₂ : t₂ ∈ (approxTerm {0} t₁).support) :
    ∃ i, GE.hardCut t₂ ⟨0, by simp [FGraph.loops]⟩ = some i := by
  obtain ⟨-, hc0, hc1⟩ := vertexLeft_routing_eq f hR
  have h7 : GE.plusCoeff t₂ ⟨0, by simp [FGraph.loops]⟩ 7 =
      GE.plusCoeff t₁ ⟨0, by simp [FGraph.loops]⟩ 7 := by
    obtain rfl := vertexLeft_chain_term f hb h₁ h₂
    simp (config := {decide := true}) [GE.plusCoeff, GE.Term.propMom]
  have hp := h7.trans (vertexLeft_plusCoeff_seven f b hc0 hc1 hl t₁ h₁)
  simp only [GE.hardCut]
  generalize hL : GE.cutReps (Γ := CtGraphs.vertexLeft f) = L
  rw [GE.vertexLeft_cutReps f] at hL
  subst hL
  simp [List.finRange_succ, hp]

set_option maxHeartbeats 800000 in
/-- **[R.15a.3.p3.h5zz66] Pre-integrand of the chain term at its hard-cut kinematics**
(B62 "Step 5 (A)", carry-over (2)): `vertexLeft_preIntegrandD_T1V_hardMap'` for
`t₂ = T_{0}(T_{0,3} b)`: the `T₁V` factor form, read with `t₂`'s own momenta
(so `p₂ ↦ p̂₂`), from [R.15a.3.p3.A6.2] `vertexLeft_preIntegrandD_T1V_hardMap` at the chain base. -/
theorem vertexLeft_preIntegrandD_chain_hardMap' (f : Fin th.nf)
    {b t₁ t₂ : GE.Term (CtGraphs.vertexLeft f)}
    (hR : GE.routing (CtGraphs.vertexLeft f) = some b.route) (hl : ∀ h, b.lsub h = GE.MomSub.id _)
    (hvb : ∀ v, b.vsub v = GE.MomSub.id _) (hinsb : ∀ h, b.ins h = 1) (hresb : ∀ e, b.res e = none)
    (hb : b.pairProj = []) (hpdf : b.kin.pdf = none)
    (h₁ : t₁ ∈ (approxTerm {0, 3} b).support) (h₂ : t₂ ∈ (approxTerm {0} t₁).support)
    (hgn : b.gnum 4 ≠ .kGluon) [Unique (GE.FreeLoop t₂)]
    (dir : Fin (CtGraphs.vertexLeft f).g.loops → ℤ) (lsq : ℝ)
    (ℓ : LoopMomenta (CtGraphs.vertexLeft f))
    (e : Bool) (η : ℝ) (d : ℂ) (m : GE.FreeLoop t₂ → ℝ) :
    GE.preIntegrandD t₂ ⟨dir, (GE.hardMap t₂ dir lsq ℓ m).1, lsq, e⟩ η d =
      1 / ((Nat.factorial (CtGraphs.vertexLeft f).g.nV : ℂ) *
          (Nat.factorial (CtGraphs.vertexLeft f).g.nH : ℂ)) * (1 / (4 * Real.pi : ℂ)) *
        (-1 : ℂ) ^ GE.closedFermionLoops (Γ := CtGraphs.vertexLeft f) *
        (∑ σ ∈ Finset.univ.filter (fun σ : GE.Assign (CtGraphs.vertexLeft f) => GE.tgtSpinOnly σ),
          GE.colorFactorD t₂ σ * GE.targetFactor t₂ σ (GE.hardMap t₂ dir lsq ℓ 0).1 0 *
            DiracModel4.γ (GE.cvec ⟨0, 1, 0⟩)
              (GE.spin4 ((CtGraphs.vertexLeft f).g.field 1) (σ 1).1)
              (GE.spin4 ((CtGraphs.vertexLeft f).g.field 0) (σ 0).1)) *
        ((C (Chain.sideConj true (-Complex.I) *
            (1 / (LC.dot wilsonDir (GE.lcNeg (t₂.factorTerm.propMom 4 (GE.hardMap t₂ dir lsq ℓ 0).1)) : ℂ)) *
            (Model.SM.feynmanDenom true
              (GE.sqD t₂.factorTerm ⟨dir, (GE.hardMap t₂ dir lsq ℓ 0).1, lsq, e⟩ 5) η)⁻¹) *
          vertexLeftN1k (t₂.factorTerm.kin.charge f) d
            (t₂.factorTerm.propMom 4 (GE.hardMap t₂ dir lsq ℓ 0).1) t₂.factorTerm.kin.projectorP
            (t₂.factorTerm.propMom 2 (GE.hardMap t₂ dir lsq ℓ 0).1)
            (t₂.factorTerm.propMom 5 (GE.hardMap t₂ dir lsq ℓ 0).1)
            (t₂.factorTerm.propMom 7 (GE.hardMap t₂ dir lsq ℓ 0).1)
            (GE.freeSlope t₂ 4 (default : GE.FreeLoop t₂).1) 0 0
            (GE.photonSplit d t₂.factorTerm.kin.projectorP t₂.factorTerm.kin.q t₂.kin.Q
              t₂.kin.i)).eval ((m default : ℝ) : ℂ) /
          ∏ j, Model.SM.feynmanDenom true
            (GE.sqD t₂.factorTerm ⟨dir, (GE.hardMap t₂ dir lsq ℓ m).1, lsq, e⟩
              (vertexLeftDenLines f j)) η) := by
  have hm := vertexLeft_chain_mem_base f hb h₁ h₂
  obtain ⟨eR, eP, eK, eG, eI, eV⟩ := vertexLeftChainBase_fields f b
  have hb' : (vertexLeftChainBase f b).pairProj = [] := eP.trans hb
  have hpdf' : (vertexLeftChainBase f b).kin.pdf = none := by rw [eK]; exact hpdf
  have hgn' : (vertexLeftChainBase f b).gnum 4 ≠ .kGluon := by rw [eG]; exact hgn
  obtain ⟨t₀, h₀⟩ : ∃ t₀, t₀ ∈ (approxTerm {0} (vertexLeftChainBase f b)).support :=
    ⟨_, by rw [(vertexLeft_approxTerm f _).1, Finsupp.support_single _ one_ne_zero]
           exact Finset.mem_singleton_self _⟩
  obtain ⟨t₃, h₃⟩ : ∃ t₃, t₃ ∈ (approxTerm {0, 3} t₀).support :=
    ⟨_, by rw [(vertexLeft_approxTerm f _).2, Finsupp.support_single _ one_ne_zero]
           exact Finset.mem_singleton_self _⟩
  obtain ⟨-, hc0, hc1⟩ := vertexLeft_routing_eq f hR
  have hr1 : t₂.route = (vertexLeftChainBase f b).route := (approxTerm_support_fields _ _ t₂ hm).1
  have hc0' : t₂.route.coord ⟨0, by simp [FGraph.loops]⟩ = 1 := by
    rw [hr1, (vertexLeftChainBase_fields f b).1]; exact hc0
  have hc1' : t₂.route.coord ⟨1, by simp [FGraph.loops]⟩ = 4 := by
    rw [hr1, (vertexLeftChainBase_fields f b).1]; exact hc1
  have hcb0 : (vertexLeftChainBase f b).route.coord ⟨0, by simp [FGraph.loops]⟩ = 1 := by
    rw [(vertexLeftChainBase_fields f b).1]; exact hc0
  have hcb1 : (vertexLeftChainBase f b).route.coord ⟨1, by simp [FGraph.loops]⟩ = 4 := by
    rw [(vertexLeftChainBase_fields f b).1]; exact hc1
  have hR' : GE.routing (CtGraphs.vertexLeft f) = some (vertexLeftChainBase f b).route := by
    rw [(vertexLeftChainBase_fields f b).1]; exact hR
  obtain ⟨i, hi⟩ := vertexLeft_hardCut_chain f hR hl hb h₁ h₂
  have hs := vertexLeft_approxTerm_freeSlope f (vertexLeftChainBase f b) hcb0 hcb1 t₂ hm
  have hv0 : t₂.vsub 0 = GE.MomSub.id _ := by
    rw [vertexLeft_vsub_zero_approx f (by simp) hm, eV]
    exact hvb 0
  exact vertexLeft_preIntegrandD_T1V_hardMap f (b := vertexLeftChainBase f b) hb' hpdf' h₀ hm h₃ hgn'
    hc0' hc1' hv0 dir lsq ℓ
    (vertexLeft_hardPlus_approx f hR' hm) hi (GE.vertexLeft_hfree f t₂ hc0' hc1')
    (GE.vertexLeft_hlsub f t₂ hc0' hc1'
      (vertexLeft_approxTerm_lsub_minus f _ hcb0 hcb1 t₂ hm 7 (by decide) _ _) i)
    (fun h => by rw [approxTerm_support_ins _ _ t₂ hm, eI]; exact hinsb h)
    (fun e => by rw [approxTerm_support_res _ _ t₂ hm]; exact hresb e)
    (vertexLeft_ltCoeff_hard f hm dir).1 (vertexLeft_ltCoeff_hard f hm dir).2
    (hs 5 (by decide) _) (hs 7 (by decide) _) e η d m

/-- **[R.15a.3.p3.h5zz65]** `vertexLeftChainBase` over `vertexLeftQ a f`. -/
def vertexLeftQChainBase (a : Bool) (f : Fin th.nf) (b : GE.Term (CtGraphs.vertexLeftQ a f)) :
    GE.Term (CtGraphs.vertexLeftQ a f) :=
  { b with
    vsub := fun v => if v = 3 then (hardSub b.route {0}).comp (b.vsub v) else b.vsub v
    lsub := fun h => if h ∈ ({2, 4, 6, 9} : Finset (Fin 12)) then
      (hardSub b.route {0}).comp (b.lsub h) else b.lsub h }

/-- **[R.15a.3.p3.h5zz65]** `vertexLeftChainBase_fields` over `vertexLeftQ a f`. -/
theorem vertexLeftQChainBase_fields (a : Bool) (f : Fin th.nf) (b : GE.Term (CtGraphs.vertexLeftQ a f)) :
    (vertexLeftQChainBase a f b).route = b.route ∧ (vertexLeftQChainBase a f b).pairProj = b.pairProj ∧
      (vertexLeftQChainBase a f b).kin = b.kin ∧ (vertexLeftQChainBase a f b).gnum = b.gnum ∧
      (vertexLeftQChainBase a f b).ins = b.ins ∧ (vertexLeftQChainBase a f b).vsub 0 = b.vsub 0 :=
  ⟨rfl, rfl, rfl, rfl, rfl, if_neg (t := (hardSub b.route {0}).comp (b.vsub 0)) (by decide : (0 : Fin 5) ≠ 3)⟩

/-- **[R.15a.3.p3.h5zz65]** `vertexLeft_chain_mem_base` over `vertexLeftQ a f`. -/
theorem vertexLeftQ_chain_mem_base (a : Bool) (f : Fin th.nf) {b t₁ t₂ : GE.Term (CtGraphs.vertexLeftQ a f)}
    (hb : b.pairProj = []) (h₁ : t₁ ∈ (approxTerm {0, 3} b).support)
    (h₂ : t₂ ∈ (approxTerm {0} t₁).support) :
    t₂ ∈ (approxTerm {0, 3} (vertexLeftQChainBase a f b)).support := by
  rw [vertexLeftQ_chain_term a f hb h₁ h₂]
  have e₁ := (vertexLeftQ_approxTerm a f b).2
  rw [e₁, Finsupp.support_single _ one_ne_zero, Finset.mem_singleton] at h₁
  subst h₁
  rw [(vertexLeftQ_approxTerm a f (vertexLeftQChainBase a f b)).2,
    Finsupp.support_single _ one_ne_zero, Finset.mem_singleton]
  simp only [vertexLeftQChainBase, addPair, kGluonsExcept, onShellHard, momProj, targetLoop]
  congr 1
  · funext v; fin_cases v <;> simp
  · funext h; fin_cases h <;> simp

/-- **[R.15a.3.p3.h5zz65]** `vertexLeft_hardCut_chain` over `vertexLeftQ a f`. -/
theorem vertexLeftQ_hardCut_chain (a : Bool) (f : Fin th.nf) {b t₁ t₂ : GE.Term (CtGraphs.vertexLeftQ a f)}
    (hR : GE.routing (CtGraphs.vertexLeftQ a f) = some b.route) (hl : ∀ h, b.lsub h = GE.MomSub.id _)
    (hb : b.pairProj = []) (h₁ : t₁ ∈ (approxTerm {0, 3} b).support)
    (h₂ : t₂ ∈ (approxTerm {0} t₁).support) :
    ∃ i, GE.hardCut t₂ ⟨0, by simp [FGraph.loops]⟩ = some i := by
  obtain ⟨-, hc0, hc1⟩ := vertexLeftQ_routing_eq a f hR
  have h7 : GE.plusCoeff t₂ ⟨0, by simp [FGraph.loops]⟩ 7 =
      GE.plusCoeff t₁ ⟨0, by simp [FGraph.loops]⟩ 7 := by
    obtain rfl := vertexLeftQ_chain_term a f hb h₁ h₂
    simp (config := {decide := true}) [GE.plusCoeff, GE.Term.propMom]
  have hp := h7.trans (vertexLeftQ_plusCoeff_seven a f b hc0 hc1 hl t₁ h₁)
  simp only [GE.hardCut]
  generalize hL : GE.cutReps (Γ := CtGraphs.vertexLeftQ a f) = L
  rw [GE.vertexLeftQ_cutReps a f] at hL
  subst hL
  simp [List.finRange_succ, hp]

set_option maxHeartbeats 800000 in
/-- **[R.15a.3.p3.h5zz66]** `vertexLeft_preIntegrandD_chain_hardMap'` over `vertexLeftQ a f` (line `cond a 8 5`,
`(p₂, p₅) = cond a (−p₆, −p₈) (p₂, p₅)`, `vertexLeftQSpin`, `vertexLeftQDenLines`). -/
theorem vertexLeftQ_preIntegrandD_chain_hardMap' (a : Bool) (f : Fin th.nf)
    {b t₁ t₂ : GE.Term (CtGraphs.vertexLeftQ a f)}
    (hR : GE.routing (CtGraphs.vertexLeftQ a f) = some b.route) (hl : ∀ h, b.lsub h = GE.MomSub.id _)
    (hvb : ∀ v, b.vsub v = GE.MomSub.id _) (hinsb : ∀ h, b.ins h = 1) (hresb : ∀ e, b.res e = none)
    (hb : b.pairProj = []) (hpdf : b.kin.pdf = none)
    (h₁ : t₁ ∈ (approxTerm {0, 3} b).support) (h₂ : t₂ ∈ (approxTerm {0} t₁).support)
    (hgn : b.gnum 4 ≠ .kGluon) [Unique (GE.FreeLoop t₂)]
    (dir : Fin (CtGraphs.vertexLeftQ a f).g.loops → ℤ) (lsq : ℝ)
    (ℓ : LoopMomenta (CtGraphs.vertexLeftQ a f))
    (e : Bool) (η : ℝ) (d : ℂ) (m : GE.FreeLoop t₂ → ℝ) :
    GE.preIntegrandD t₂ ⟨dir, (GE.hardMap t₂ dir lsq ℓ m).1, lsq, e⟩ η d =
      1 / ((Nat.factorial (CtGraphs.vertexLeftQ a f).g.nV : ℂ) *
          (Nat.factorial (CtGraphs.vertexLeftQ a f).g.nH : ℂ)) * (1 / (4 * Real.pi : ℂ)) *
        (-1 : ℂ) ^ GE.closedFermionLoops (Γ := CtGraphs.vertexLeftQ a f) *
        (∑ σ ∈ Finset.univ.filter (fun σ : GE.Assign (CtGraphs.vertexLeftQ a f) => GE.tgtSpinOnly σ),
          GE.colorFactorD t₂ σ * GE.targetFactor t₂ σ (GE.hardMap t₂ dir lsq ℓ 0).1 0 *
            vertexLeftQSpin a f σ) *
        ((C (Chain.sideConj true (-Complex.I) *
            (1 / (LC.dot wilsonDir (GE.lcNeg (t₂.factorTerm.propMom 4 (GE.hardMap t₂ dir lsq ℓ 0).1)) : ℂ)) *
            (Model.SM.feynmanDenom true
              (GE.sqD t₂.factorTerm ⟨dir, (GE.hardMap t₂ dir lsq ℓ 0).1, lsq, e⟩ (cond a 8 5)) η)⁻¹) *
          vertexLeftN1k (t₂.factorTerm.kin.charge f) d
            (t₂.factorTerm.propMom 4 (GE.hardMap t₂ dir lsq ℓ 0).1) t₂.factorTerm.kin.projectorP
            (cond a (GE.lcNeg (t₂.factorTerm.propMom 6 (GE.hardMap t₂ dir lsq ℓ 0).1))
              (t₂.factorTerm.propMom 2 (GE.hardMap t₂ dir lsq ℓ 0).1))
            (cond a (GE.lcNeg (t₂.factorTerm.propMom 8 (GE.hardMap t₂ dir lsq ℓ 0).1))
              (t₂.factorTerm.propMom 5 (GE.hardMap t₂ dir lsq ℓ 0).1))
            (t₂.factorTerm.propMom 7 (GE.hardMap t₂ dir lsq ℓ 0).1)
            (GE.freeSlope t₂ 4 (default : GE.FreeLoop t₂).1) 0 0
            (GE.photonSplit d t₂.factorTerm.kin.projectorP t₂.factorTerm.kin.q t₂.kin.Q
              t₂.kin.i)).eval ((m default : ℝ) : ℂ) /
          ∏ j, Model.SM.feynmanDenom true
            (GE.sqD t₂.factorTerm ⟨dir, (GE.hardMap t₂ dir lsq ℓ m).1, lsq, e⟩
              (vertexLeftQDenLines a f j)) η) := by
  cases a
  · let _ : Unique (GE.FreeLoop (Γ := CtGraphs.vertexLeft f) t₂) := ‹Unique (GE.FreeLoop t₂)›
    exact vertexLeft_preIntegrandD_chain_hardMap' f hR hl hvb hinsb hresb hb hpdf h₁ h₂ hgn dir lsq ℓ e η d m
  · have hm := vertexLeftQ_chain_mem_base true f hb h₁ h₂
    obtain ⟨eR, eP, eK, eG, eI, eV⟩ := vertexLeftQChainBase_fields true f b
    have hb' : (vertexLeftQChainBase true f b).pairProj = [] := eP.trans hb
    have hpdf' : (vertexLeftQChainBase true f b).kin.pdf = none := by rw [eK]; exact hpdf
    have hgn' : (vertexLeftQChainBase true f b).gnum 4 ≠ .kGluon := by rw [eG]; exact hgn
    obtain ⟨t₀, h₀⟩ : ∃ t₀, t₀ ∈ (approxTerm {0} (vertexLeftQChainBase true f b)).support :=
      ⟨_, by rw [(vertexLeftQ_approxTerm true f _).1, Finsupp.support_single _ one_ne_zero]
             exact Finset.mem_singleton_self _⟩
    obtain ⟨t₃, h₃⟩ : ∃ t₃, t₃ ∈ (approxTerm {0, 3} t₀).support :=
      ⟨_, by rw [(vertexLeftQ_approxTerm true f _).2, Finsupp.support_single _ one_ne_zero]
             exact Finset.mem_singleton_self _⟩
    obtain ⟨-, hc0, hc1⟩ := vertexLeftQ_routing_eq true f hR
    have hr1 : t₂.route = (vertexLeftQChainBase true f b).route := (approxTerm_support_fields _ _ t₂ hm).1
    have hc0' : t₂.route.coord ⟨0, by simp [FGraph.loops]⟩ = 1 := by
      rw [hr1, (vertexLeftQChainBase_fields true f b).1]; exact hc0
    have hc1' : t₂.route.coord ⟨1, by simp [FGraph.loops]⟩ = 4 := by
      rw [hr1, (vertexLeftQChainBase_fields true f b).1]; exact hc1
    have hcb0 : (vertexLeftQChainBase true f b).route.coord ⟨0, by simp [FGraph.loops]⟩ = 1 := by
      rw [(vertexLeftQChainBase_fields true f b).1]; exact hc0
    have hcb1 : (vertexLeftQChainBase true f b).route.coord ⟨1, by simp [FGraph.loops]⟩ = 4 := by
      rw [(vertexLeftQChainBase_fields true f b).1]; exact hc1
    have hR' : GE.routing (CtGraphs.vertexLeftQ true f) = some (vertexLeftQChainBase true f b).route := by
      rw [(vertexLeftQChainBase_fields true f b).1]; exact hR
    obtain ⟨i, hi⟩ := vertexLeftQ_hardCut_chain true f hR hl hb h₁ h₂
    have hs := vertexLeftQ_approxTerm_freeSlope true f (vertexLeftQChainBase true f b) t₂ hm
    have hv0 : t₂.vsub 0 = GE.MomSub.id _ := by
      rw [vertexLeftQ_vsub_zero_approx true f (by simp) hm, eV]
      exact hvb 0
    exact antiVertexLeft_preIntegrandD_T1V_hardMap f (b := vertexLeftQChainBase true f b) hb' hpdf' h₀ hm h₃ hgn'
      hc0' hc1' hv0 dir lsq ℓ
      (vertexLeftQ_hardPlus_approx true f hR' hm) hi (GE.vertexLeftQ_hfree true f t₂ hc0' hc1')
      (GE.vertexLeftQ_hlsub true f t₂ hc0' hc1'
        (vertexLeftQ_approxTerm_lsub_minus true f _ t₂ hm 7 (by simp) _ _) i)
      (fun h => by rw [approxTerm_support_ins _ _ t₂ hm, eI]; exact hinsb h)
      (fun e => by rw [approxTerm_support_res _ _ t₂ hm]; exact hresb e)
      (vertexLeftQ_ltCoeff_hard true f hm dir).1 (vertexLeftQ_ltCoeff_hard true f hm dir).2
      (hs 8 (by simp) _) (hs 7 (by simp) _) e η d m

/-- **[R.15a.3.p3.h5zz65]** The chain base `vertexLeftQChainBase a f b` leaves line `7` unsubstituted. -/
theorem vertexLeftQChainBase_lsub_seven (a : Bool) (f : Fin th.nf) (b : GE.Term (CtGraphs.vertexLeftQ a f))
    (hl7 : b.lsub 7 = GE.MomSub.id _) : (vertexLeftQChainBase a f b).lsub 7 = GE.MomSub.id _ := by
  change (if (7 : Fin 12) ∈ ({2, 4, 6, 9} : Finset (Fin 12)) then
    (hardSub b.route {0}).comp (b.lsub 7) else b.lsub 7) = _
  rw [if_neg (by decide), hl7]

/-- **[R.15a.3.p3.A6.1]** `vertexLeft_propMom_seven'` over `vertexLeftQ a f` (only line `7` of `b` unsubstituted). -/
theorem vertexLeftQ_propMom_seven' (a : Bool) (f : Fin th.nf) (b : GE.Term (CtGraphs.vertexLeftQ a f))
    (hc0 : b.route.coord ⟨0, by simp [FGraph.loops]⟩ = 1)
    (hl7b : b.lsub 7 = GE.MomSub.id _) (t₁ : GE.Term (CtGraphs.vertexLeftQ a f))
    (h₁ : t₁ ∈ (approxTerm {0, 3} b).support) (L : GE.FullLoop (CtGraphs.vertexLeftQ a f)) :
    t₁.factorTerm.propMom 7 L =
      ⟨-(L ⟨0, by simp [FGraph.loops]⟩).plus + (b.route.qCoeff 7 : ℝ) * t₁.factorTerm.kin.q.plus,
        (b.route.qCoeff 7 : ℝ) * t₁.factorTerm.kin.q.minus,
        (b.route.qCoeff 7 : ℝ) • t₁.factorTerm.kin.q.perp⟩ := by
  have hr := (approxTerm_support_fields _ b t₁ h₁).1
  have hout : (CtGraphs.vertexLeftQ a f).g.vtx 7 ∉ ({0, 3} : Finset (Fin 5)) ∧
      (CtGraphs.vertexLeftQ a f).g.vtx ((CtGraphs.vertexLeftQ a f).g.pair 7) ∉ ({0, 3} : Finset (Fin 5)) := by
    simp (config := {decide := true})
  have hl7 : t₁.lsub 7 = (hardSub b.route {0, 3}).comp (GE.MomSub.id _) := by
    rw [approxTerm_support_lsub _ b t₁ h₁]
    simp only [momProj]
    rw [if_pos hout, hl7b]
  have c70 := GE.vertexLeftQ_loopCoeff_seven a f b.route hc0
  have c71 := vertexLeft_loopCoeff_one_eq_zero f
    (CtGraphs.routingOfFieldMap (CtGraphs.vertexLeft f) _ b.route) hc0 7 (by decide)
  have ha := hardSub_comp_id_apply_of_all b.route {0, 3}
    (fun j => by rw [CtGraphs.inflowLoops_vertexLeftQ_targetVertex a f b.route];
                 exact Finset.mem_univ j) L
  change GE.lineMomentum t₁.route t₁.factorTerm.kin.q 7 ((t₁.lsub 7).apply L) = _
  rw [hl7, hr]
  simp only [GE.lineMomentum, GE.lcAdd, GE.zlin, GE.lcZsmul, ha, mul_zero, smul_zero,
    Finset.sum_const_zero, zero_add]
  rw [vertexLeftQ_sum_loops a f]
  change _ = (⟨-(L ⟨0, by simp [FGraph.loops]⟩).plus + _, _, _⟩ : LC)
  rw [c70, show b.route.loopCoeff 7 ⟨1, by simp [FGraph.loops]⟩ = 0 from c71]
  push_cast
  ring_nf

/-- **[R.15a.3.p3.A6.1]** `vertexLeft_hardMap_update_perp'` over `vertexLeftQ a f` (general base, only line `7` unsubstituted). -/
theorem vertexLeftQ_hardMap_update_perp' (a : Bool) (f : Fin th.nf) {b t₁ : GE.Term (CtGraphs.vertexLeftQ a f)}
    (hc0 : b.route.coord ⟨0, by simp [FGraph.loops]⟩ = 1) (hl7 : b.lsub 7 = GE.MomSub.id _)
    (h₁ : t₁ ∈ (approxTerm {0, 3} b).support) (dir : Fin (CtGraphs.vertexLeftQ a f).g.loops → ℤ)
    (lsq : ℝ) (ℓ : LoopMomenta (CtGraphs.vertexLeftQ a f)) (v : EuclideanSpace ℝ (Fin 2))
    (m : GE.FreeLoop t₁ → ℝ) :
    GE.hardMap t₁ dir lsq (Function.update ℓ ⟨1, by simp [FGraph.loops]⟩
        ((ℓ ⟨1, by simp [FGraph.loops]⟩).1, v)) m =
      (Function.update (GE.hardMap t₁ dir lsq ℓ m).1 ⟨1, by simp [FGraph.loops]⟩
          ⟨((GE.hardMap t₁ dir lsq ℓ m).1 ⟨1, by simp [FGraph.loops]⟩).plus,
            ((GE.hardMap t₁ dir lsq ℓ m).1 ⟨1, by simp [FGraph.loops]⟩).minus, v⟩,
        (GE.hardMap t₁ dir lsq ℓ m).2) := by
  have hr1 := (approxTerm_support_fields _ b t₁ h₁).1
  have hc0' : t₁.route.coord ⟨0, by simp [FGraph.loops]⟩ = 1 := by rw [hr1]; exact hc0
  have h01 : (⟨0, by simp [FGraph.loops]⟩ : Fin (CtGraphs.vertexLeftQ a f).g.loops) ≠
      ⟨1, by simp [FGraph.loops]⟩ := by
    intro h; simp [Fin.ext_iff] at h
  refine GE.hardMap_update_perp t₁ dir lsq ℓ _ v m (fun i => ?_) (fun i L w => ?_)
  · rw [GE.vertexLeftQ_cutReps_get a f i]
    exact vertexLeftQ_loopCoeff_one_eq_zero a f t₁.route hc0' 7 (by decide)
  · rw [GE.vertexLeftQ_cutReps_get a f i, vertexLeftQ_propMom_seven' a f b hc0 hl7 t₁ h₁,
      vertexLeftQ_propMom_seven' a f b hc0 hl7 t₁ h₁, Function.update_of_ne h01]

/-- **[R.15a.3.p3.A6.1] KH.d step 0 over `vertexLeftQ a f`:** `vertexLeft_chain_hardMap_update_perp` for both flavours. -/
theorem vertexLeftQ_chain_hardMap_update_perp (a : Bool) (f : Fin th.nf)
    {b t₁ t₂ : GE.Term (CtGraphs.vertexLeftQ a f)}
    (hR : GE.routing (CtGraphs.vertexLeftQ a f) = some b.route) (hl : ∀ h, b.lsub h = GE.MomSub.id _)
    (hb : b.pairProj = []) (h₁ : t₁ ∈ (approxTerm {0, 3} b).support)
    (h₂ : t₂ ∈ (approxTerm {0} t₁).support) (dir : Fin (CtGraphs.vertexLeftQ a f).g.loops → ℤ)
    (lsq : ℝ) (ℓ : LoopMomenta (CtGraphs.vertexLeftQ a f)) (v : EuclideanSpace ℝ (Fin 2))
    (m : GE.FreeLoop t₂ → ℝ) :
    GE.hardMap t₂ dir lsq (Function.update ℓ ⟨1, by simp [FGraph.loops]⟩
        ((ℓ ⟨1, by simp [FGraph.loops]⟩).1, v)) m =
      (Function.update (GE.hardMap t₂ dir lsq ℓ m).1 ⟨1, by simp [FGraph.loops]⟩
          ⟨((GE.hardMap t₂ dir lsq ℓ m).1 ⟨1, by simp [FGraph.loops]⟩).plus,
            ((GE.hardMap t₂ dir lsq ℓ m).1 ⟨1, by simp [FGraph.loops]⟩).minus, v⟩,
        (GE.hardMap t₂ dir lsq ℓ m).2) := by
  obtain ⟨-, hc0, -⟩ := vertexLeftQ_routing_eq a f hR
  exact vertexLeftQ_hardMap_update_perp' (b := vertexLeftQChainBase a f b) a f
    ((vertexLeftQChainBase_fields a f b).1 ▸ hc0) (vertexLeftQChainBase_lsub_seven a f b (hl 7))
    (vertexLeftQ_chain_mem_base a f hb h₁ h₂) dir lsq ℓ v m

set_option maxHeartbeats 1000000 in
/-- **[R.15a.3.p3.A6.1] `vertexLeft_uvBarInput_chain_isBigO` over `vertexLeftQ fl f`** (both flavours, as
`vertexLeftQ_uvBarInput_T1V_isBigO` at the chain base `vertexLeftQChainBase fl f b`). -/
theorem vertexLeftQ_uvBarInput_chain_isBigO (fl : Bool) (f : Fin th.nf)
    {b t₁ t₂ : GE.Term (CtGraphs.vertexLeftQ fl f)}
    (hR : GE.routing (CtGraphs.vertexLeftQ fl f) = some b.route) (hl : ∀ h, b.lsub h = GE.MomSub.id _)
    (hvb : ∀ v, b.vsub v = GE.MomSub.id _) (hinsb : ∀ h, b.ins h = 1) (hresb : ∀ e, b.res e = none)
    (hb : b.pairProj = []) (hpdf : b.kin.pdf = none)
    (h₁ : t₁ ∈ (approxTerm {0, 3} b).support) (h₂ : t₂ ∈ (approxTerm {0} t₁).support)
    (hgn : b.gnum 4 ≠ .kGluon) [Unique (GE.FreeLoop t₂)]
    (u : Fin (CtGraphs.vertexLeftQ fl f).g.loops) (hu1 : u = ⟨1, by simp [FGraph.loops]⟩)
    (ℓ : LoopMomenta (CtGraphs.vertexLeftQ fl f)) {ε : ℂ} (hε : ε.re < 1)
    (hc : ∀ j, GE.ltCoeff t₂.factorTerm (Pi.single u 1) (vertexLeftQDenLines fl f j) ^ 2 = 1)
    (H : GE.FullLoop (CtGraphs.vertexLeftQ fl f))
    (hH : H = (GE.hardMap t₂ (Pi.single u 1) 0 (Function.update ℓ u ((ℓ u).1, 0)) 0).1)
    (J : ℂ) (hJ : J = (((GE.hardMap t₂ (Pi.single u 1) 0 (Function.update ℓ u ((ℓ u).1, 0)) 0).2 : ℝ) : ℂ))
    (x a : Fin 2 → ℝ)
    (hxdef : ∀ j, x j = (t₂.factorTerm.propMom (vertexLeftQDenLines fl f j) H).plus *
        GE.freeSlope t₂ (vertexLeftQDenLines fl f j) (default : GE.FreeLoop t₂).1)
    (hadef : ∀ j, a j = -(GE.sqD t₂.factorTerm ⟨Pi.single u 1, H, 0, false⟩ (vertexLeftQDenLines fl f j)).re)
    (hx0 : x 0 ≠ 0) (hx1 : x 1 ≠ 0) (hx : x 0 ≠ x 1)
    (A : ℂ) (hA : A = 1 / ((Nat.factorial (CtGraphs.vertexLeftQ fl f).g.nV : ℂ) *
          (Nat.factorial (CtGraphs.vertexLeftQ fl f).g.nH : ℂ)) * (1 / (4 * Real.pi : ℂ)) *
        (-1 : ℂ) ^ GE.closedFermionLoops (Γ := CtGraphs.vertexLeftQ fl f) *
        (∑ σ ∈ Finset.univ.filter (fun σ : GE.Assign (CtGraphs.vertexLeftQ fl f) => GE.tgtSpinOnly σ),
          GE.colorFactorD t₂ σ * GE.targetFactor t₂ σ H 0 *
            vertexLeftQSpin fl f σ))
    (w : ℂ) (hw : w = Chain.sideConj true (-Complex.I) *
        (1 / (LC.dot wilsonDir (GE.lcNeg (t₂.factorTerm.propMom 4 H)) : ℂ)))
    (p5 : ℂ) (hp5 : p5 = GE.sqD t₂.factorTerm ⟨Pi.single u 1, H, 0, false⟩ (cond fl 8 5)) (hp5ne : p5 ≠ 0)
    (N : ℂ[X]) (hN : N = vertexLeftN1k (t₂.factorTerm.kin.charge f) (4 - 2 * ε)
        (t₂.factorTerm.propMom 4 H) t₂.factorTerm.kin.projectorP
        (cond fl (GE.lcNeg (t₂.factorTerm.propMom 6 H)) (t₂.factorTerm.propMom 2 H))
        (cond fl (GE.lcNeg (t₂.factorTerm.propMom 8 H)) (t₂.factorTerm.propMom 5 H)) (t₂.factorTerm.propMom 7 H)
        (GE.freeSlope t₂ 4 (default : GE.FreeLoop t₂).1) 0 0
        (GE.photonSplit (4 - 2 * ε) t₂.factorTerm.kin.projectorP t₂.factorTerm.kin.q t₂.kin.Q
          t₂.kin.i))
    (hN1 : N.coeff 1 = 0) (h5perp : (t₂.factorTerm.propMom (cond fl 8 5) H).perp = 0)
    (h7perp : (t₂.factorTerm.propMom 7 H).perp = 0) :
    Asymptotics.IsBigO atTop (fun tt : ℝ => GE.uvBarInputPlus t₂ u ℓ ε tt -
      ((2 * Real.pi : ℂ) ^ (4 * (CtGraphs.vertexLeftQ fl f).g.loops))⁻¹ *
          (GE.cutJac t₂ (Function.update ℓ u ((ℓ u).1, 0)) : ℂ) *
        ((∏ j, (2 * ((x j : ℝ) : ℂ)))⁻¹ * (2 * Real.pi * Complex.I *
          twoPoleG (fun j => (x j : ℂ)) (fun j => (a j : ℂ))
            (J * (A * (w * p5⁻¹) * N.coeff 0)) 0 0
            (Finset.univ.filter fun j => x j < 0) (tt : ℂ)⁻¹)))
      fun tt : ℝ => (tt ^ 2)⁻¹ := by
  subst hu1 hJ
  have hm := vertexLeftQ_chain_mem_base fl f hb h₁ h₂
  obtain ⟨-, hc0, hc1⟩ := vertexLeftQ_routing_eq fl f hR
  have hr1 : t₂.route = (vertexLeftQChainBase fl f b).route := (approxTerm_support_fields _ _ t₂ hm).1
  have hc0' : t₂.route.coord ⟨0, by simp [FGraph.loops]⟩ = 1 := by
    rw [hr1, (vertexLeftQChainBase_fields fl f b).1]; exact hc0
  have hc1' : t₂.route.coord ⟨1, by simp [FGraph.loops]⟩ = 4 := by
    rw [hr1, (vertexLeftQChainBase_fields fl f b).1]; exact hc1
  have hcb0 : (vertexLeftQChainBase fl f b).route.coord ⟨0, by simp [FGraph.loops]⟩ = 1 := by
    rw [(vertexLeftQChainBase_fields fl f b).1]; exact hc0
  have hR' : GE.routing (CtGraphs.vertexLeftQ fl f) = some (vertexLeftQChainBase fl f b).route := by
    rw [(vertexLeftQChainBase_fields fl f b).1]; exact hR
  have hl7 := vertexLeftQChainBase_lsub_seven fl f b (hl 7)
  obtain ⟨i, hi⟩ := vertexLeftQ_hardCut_chain fl f hR hl hb h₁ h₂
  have hNdeg : N.natDegree ≤ 1 := by rw [hN]; exact vertexLeftN1k_natDegree_le_one _ _ _ _ _ _ _ _ _
  have h01 : (⟨0, by simp [FGraph.loops]⟩ : Fin (CtGraphs.vertexLeftQ fl f).g.loops) ≠
      ⟨1, by simp [FGraph.loops]⟩ := by
    intro h; simp [Fin.ext_iff] at h
  have hu : ∀ i, t₂.route.loopCoeff ((GE.cutReps (Γ := CtGraphs.vertexLeftQ fl f)).get i)
      ⟨1, by simp [FGraph.loops]⟩ = 0 := fun i => by
    rw [GE.vertexLeftQ_cutReps_get fl f i]
    exact vertexLeftQ_loopCoeff_one_eq_zero fl f t₂.route hc0' 7 (by decide)
  have hp : ∀ i (L : GE.FullLoop (CtGraphs.vertexLeftQ fl f)) (w : EuclideanSpace ℝ (Fin 2)),
      t₂.factorTerm.propMom ((GE.cutReps (Γ := CtGraphs.vertexLeftQ fl f)).get i)
          (Function.update L ⟨1, by simp [FGraph.loops]⟩
            ⟨(L ⟨1, by simp [FGraph.loops]⟩).plus, (L ⟨1, by simp [FGraph.loops]⟩).minus, w⟩) =
        t₂.factorTerm.propMom ((GE.cutReps (Γ := CtGraphs.vertexLeftQ fl f)).get i) L := fun i L w => by
    rw [GE.vertexLeftQ_cutReps_get fl f i, vertexLeftQ_propMom_seven' fl f _ hcb0 hl7 t₂ hm,
      vertexLeftQ_propMom_seven' fl f _ hcb0 hl7 t₂ hm, Function.update_of_ne h01]
  -- the hard map at `(lsq, v)` is `H` with loop `1`'s transverse entry `v`
  have hHv : ∀ (lsq : ℝ) (v : EuclideanSpace ℝ (Fin 2)),
      (GE.hardMap t₂ (Pi.single ⟨1, by simp [FGraph.loops]⟩ 1) lsq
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
    rw [e, vertexLeftQ_chain_hardMap_update_perp fl f hR hl hb h₁ h₂, vertexLeftQ_hardMap_lsq fl f _ t₂ hm _ lsq, ← hH]
  have hH0 : Function.update H ⟨1, by simp [FGraph.loops]⟩
      ⟨(H ⟨1, by simp [FGraph.loops]⟩).plus, (H ⟨1, by simp [FGraph.loops]⟩).minus, 0⟩ = H := by
    rw [← hHv 0 0, hH]
  have hpm : ∀ (h : Fin (CtGraphs.vertexLeftQ fl f).g.nH) (v : EuclideanSpace ℝ (Fin 2)),
      (∑ j, (t₂.factorTerm.route.loopCoeff h j : ℝ) *
        (t₂.factorTerm.lsub h j ⟨1, by simp [FGraph.loops]⟩).perp) = 0 →
      t₂.factorTerm.propMom h (Function.update H ⟨1, by simp [FGraph.loops]⟩
        ⟨(H ⟨1, by simp [FGraph.loops]⟩).plus, (H ⟨1, by simp [FGraph.loops]⟩).minus, v⟩) =
      t₂.factorTerm.propMom h H := fun h v hc =>
    GE.propMom_update_perp_of_coeff_zero _ h H _ v hc
  have hlt : GE.ltCoeff t₂.factorTerm = GE.ltCoeff t₂ := rfl
  have hz5 : GE.ltCoeff t₂.factorTerm (Pi.single ⟨1, by simp [FGraph.loops]⟩ 1) (cond fl 8 5) = 0 := by
    rw [hlt]; exact (vertexLeftQ_ltCoeff_hard fl f hm _).1
  have hc5 : (∑ j, (t₂.factorTerm.route.loopCoeff (cond fl 8 5) j : ℝ) *
      (t₂.factorTerm.lsub (cond fl 8 5) j ⟨1, by simp [FGraph.loops]⟩).perp) = 0 := by
    have h := hz5
    rw [GE.ltCoeff_single] at h
    exact_mod_cast h
  have hp4 : ∀ v : EuclideanSpace ℝ (Fin 2), ∃ w' : EuclideanSpace ℝ (Fin 2),
      t₂.factorTerm.propMom 4 (Function.update H ⟨1, by simp [FGraph.loops]⟩
        ⟨(H ⟨1, by simp [FGraph.loops]⟩).plus, (H ⟨1, by simp [FGraph.loops]⟩).minus, v⟩) =
      ⟨(t₂.factorTerm.propMom 4 H).plus, (t₂.factorTerm.propMom 4 H).minus, w'⟩ := fun v => by
    rw [GE.propMom_update_perp, hH0]
    exact ⟨_, rfl⟩
  have hv0 : t₂.vsub 0 = GE.MomSub.id _ := (vertexLeftQ_vsub_zero_approx fl f (by simp) hm).trans
    ((vertexLeftQChainBase_fields fl f b).2.2.2.2.2.trans (hvb 0))
  have hT : ∀ (σ : GE.Assign (CtGraphs.vertexLeftQ fl f)) (v : EuclideanSpace ℝ (Fin 2)),
      GE.targetFactor t₂ σ (Function.update H ⟨1, by simp [FGraph.loops]⟩
        ⟨(H ⟨1, by simp [FGraph.loops]⟩).plus, (H ⟨1, by simp [FGraph.loops]⟩).minus, v⟩) 0 =
      GE.targetFactor t₂ σ H 0 := fun σ v => by
    refine GE.targetFactor_congr_loop t₂ σ 0 fun x hx => ?_
    have hx01 : x = 0 ∨ x = 1 := GE.vertexLeftQ_target_halfEdge fl f x (by rw [hx]; rfl)
    have hx' : x ∈ ({0, 3, 1, 10, 7, 11} : Finset (Fin 12)) := by
      rcases hx01 with h | h <;> subst h <;> simp
    rw [GE.Term.vertexMom, GE.Term.vertexMom, hx, hv0, GE.MomSub.id_apply, GE.MomSub.id_apply]
    simp only [GE.lineMomentum]
    have hz : GE.zlin (t₂.route.loopCoeff x) (Function.update H ⟨1, by simp [FGraph.loops]⟩
        ⟨(H ⟨1, by simp [FGraph.loops]⟩).plus, (H ⟨1, by simp [FGraph.loops]⟩).minus, v⟩) =
        GE.zlin (t₂.route.loopCoeff x) H := GE.zlin_congr_nonzero _ fun j hj => by
      have hj1 : j ≠ ⟨1, by simp [FGraph.loops]⟩ := by
        rintro rfl; exact hj (vertexLeftQ_loopCoeff_one_eq_zero fl f t₂.route hc0' x hx')
      exact Function.update_of_ne hj1 _ _
    rw [hz]
  have hP : t₂.factorTerm.kin.projectorP.perp = 0 := by
    simp [GE.Kin.projectorP, GE.Term.factorTerm, approxTerm_support_leadingPower _ _ t₂ hm]
  have hN2 : ∀ (p2 p2' : LC), p2.plus = p2'.plus → ∀ (q d : ℂ) (k P p5 p7 : LC) (sk s5 s7 : ℝ)
      (ab : ℂ × ℂ), vertexLeftN1k q d k P p2 p5 p7 sk s5 s7 ab =
        vertexLeftN1k q d k P p2' p5 p7 sk s5 s7 ab := fun p2 p2' h _ _ _ _ _ _ _ _ _ _ => by
    simp only [vertexLeftN1k, h]
  refine GE.uvBarInput_isBigO_twoPoleG t₂ (GE.vertexLeftQ_virtFree fl f t₂ hc0' hc1') _ ℓ hε
    (vertexLeftQ_hardPlus_approx fl f hR' hm) hi (GE.vertexLeftQ_hfree fl f t₂ hc0' hc1')
    (GE.vertexLeftQ_hlsub fl f t₂ hc0' hc1'
      (vertexLeftQ_approxTerm_lsub_minus fl f _ t₂ hm 7 (by simp) _ _) i) hu hp
    (fun lsq m => vertexLeftQ_hardMap_lsq fl f _ t₂ hm _ lsq _ m) (vertexLeftQDenLines fl f) hc x a
    (fun j => by rw [← hH]; exact hxdef j) (fun j => by rw [← hH]; exact hadef j) hx0 hx1 hx
    (α := fun η => A * (w * (Model.SM.feynmanDenom true p5 η)⁻¹) * N.coeff 0)
    (((GE.tendsto_feynmanDenom_inv true _ hp5ne).const_mul _).const_mul _ |>.mul_const _) ?_
  intro lsq v η _ m
  rw [vertexLeftQ_preIntegrandD_chain_hardMap' fl f hR hl hvb hinsb hresb hb hpdf h₁ h₂ hgn _ lsq _ true η
      (4 - 2 * ε) m,
    GE.sqD_hardMap_update_perp_of_ltCoeff_zero t₂ _ lsq ℓ _ v 0 hu hp lsq true (cond fl 8 5) hz5,
    vertexLeftQ_hardMap_lsq fl f _ t₂ hm _ lsq (Function.update ℓ _ (_, 0)) 0, ← hH, hHv lsq v]
  obtain ⟨w', hw'⟩ := hp4 v
  have hd : LC.dot wilsonDir (GE.lcNeg ⟨(t₂.factorTerm.propMom 4 H).plus,
      (t₂.factorTerm.propMom 4 H).minus, w'⟩) =
      LC.dot wilsonDir (GE.lcNeg (t₂.factorTerm.propMom 4 H)) := by
    simp [LC.dot, wilsonDir, GE.lcNeg]
  have h5t : GE.sqD t₂.factorTerm ⟨Pi.single ⟨1, by simp [FGraph.loops]⟩ 1, H, 0, true⟩ (cond fl 8 5) = p5 := by
    rw [hp5]; rfl
  simp only [hT]
  rw [hw', hd, hN2 _ _ (vertexLeftQ_p2_update_perp_plus fl f _ H _ v),
    vertexLeftQ_p5_update_perp fl f _ H _ v hc5,
    hpm 7 v (by
      have h := (vertexLeftQ_ltCoeff_hard fl f hm (Pi.single ⟨1, by simp [FGraph.loops]⟩ 1)).2
      rw [← hlt, GE.ltCoeff_single] at h
      exact_mod_cast h),
    vertexLeftN1k_perp _ _ _ _ _ _ _ _ _ _ _ _ hP (vertexLeftQ_p5_perp fl f _ H h5perp) h7perp, ← hN, ← hA, ← hw, h5t,
    GE.C_mul_eq_linear N hNdeg, hN1, mul_zero, C_0, zero_mul, add_zero]
  simp only [eval_C]
  ring

set_option maxHeartbeats 800000 in
/-- **[R.15a.3.p3.A6.1] KH.d step 0: KH.a for the chain term** `t₂′ ∈ T_{0} t₁`, `t₁ ∈ T_{0,3} b`
(through `t₂′ ∈ T_{0,3} (vertexLeftChainBase f b)`), UV loop `1`. -/
theorem vertexLeft_chain_hardMap_update_perp (f : Fin th.nf)
    {b t₁ t₂ : GE.Term (CtGraphs.vertexLeft f)}
    (hR : GE.routing (CtGraphs.vertexLeft f) = some b.route) (hl : ∀ h, b.lsub h = GE.MomSub.id _)
    (hb : b.pairProj = []) (h₁ : t₁ ∈ (approxTerm {0, 3} b).support)
    (h₂ : t₂ ∈ (approxTerm {0} t₁).support) (dir : Fin (CtGraphs.vertexLeft f).g.loops → ℤ)
    (lsq : ℝ) (ℓ : LoopMomenta (CtGraphs.vertexLeft f)) (v : EuclideanSpace ℝ (Fin 2))
    (m : GE.FreeLoop t₂ → ℝ) :
    GE.hardMap t₂ dir lsq (Function.update ℓ ⟨1, by simp [FGraph.loops]⟩
        ((ℓ ⟨1, by simp [FGraph.loops]⟩).1, v)) m =
      (Function.update (GE.hardMap t₂ dir lsq ℓ m).1 ⟨1, by simp [FGraph.loops]⟩
          ⟨((GE.hardMap t₂ dir lsq ℓ m).1 ⟨1, by simp [FGraph.loops]⟩).plus,
            ((GE.hardMap t₂ dir lsq ℓ m).1 ⟨1, by simp [FGraph.loops]⟩).minus, v⟩,
        (GE.hardMap t₂ dir lsq ℓ m).2) := by
  exact vertexLeftQ_chain_hardMap_update_perp false f hR hl hb h₁ h₂ dir lsq ℓ v m

set_option maxHeartbeats 1000000 in
/-- **[R.15a.3.p3.A6.1] KH.d step 4 for the chain term** `t₂ = T_{0}(T_{0,3} b)` (through
`t₂ ∈ T_{0,3} (vertexLeftChainBase f b)`): `vertexLeft_uvBarInput_T1V_isBigO` with `t₂`'s own
momenta and slopes ([R.15a.3.p3.h5zz67] in the `O(tt⁻²)` form of the new KH). -/
theorem vertexLeft_uvBarInput_chain_isBigO (f : Fin th.nf)
    {b t₁ t₂ : GE.Term (CtGraphs.vertexLeft f)}
    (hR : GE.routing (CtGraphs.vertexLeft f) = some b.route) (hl : ∀ h, b.lsub h = GE.MomSub.id _)
    (hvb : ∀ v, b.vsub v = GE.MomSub.id _) (hinsb : ∀ h, b.ins h = 1) (hresb : ∀ e, b.res e = none)
    (hb : b.pairProj = []) (hpdf : b.kin.pdf = none)
    (h₁ : t₁ ∈ (approxTerm {0, 3} b).support) (h₂ : t₂ ∈ (approxTerm {0} t₁).support)
    (hgn : b.gnum 4 ≠ .kGluon) [Unique (GE.FreeLoop t₂)]
    (u : Fin (CtGraphs.vertexLeft f).g.loops) (hu1 : u = ⟨1, by simp [FGraph.loops]⟩)
    (ℓ : LoopMomenta (CtGraphs.vertexLeft f)) {ε : ℂ} (hε : ε.re < 1)
    (hc : ∀ j, GE.ltCoeff t₂.factorTerm (Pi.single u 1) (vertexLeftDenLines f j) ^ 2 = 1)
    (H : GE.FullLoop (CtGraphs.vertexLeft f))
    (hH : H = (GE.hardMap t₂ (Pi.single u 1) 0 (Function.update ℓ u ((ℓ u).1, 0)) 0).1)
    (J : ℂ) (hJ : J = (((GE.hardMap t₂ (Pi.single u 1) 0 (Function.update ℓ u ((ℓ u).1, 0)) 0).2 : ℝ) : ℂ))
    (x a : Fin 2 → ℝ)
    (hxdef : ∀ j, x j = (t₂.factorTerm.propMom (vertexLeftDenLines f j) H).plus *
        GE.freeSlope t₂ (vertexLeftDenLines f j) (default : GE.FreeLoop t₂).1)
    (hadef : ∀ j, a j = -(GE.sqD t₂.factorTerm ⟨Pi.single u 1, H, 0, false⟩ (vertexLeftDenLines f j)).re)
    (hx0 : x 0 ≠ 0) (hx1 : x 1 ≠ 0) (hx : x 0 ≠ x 1)
    (A : ℂ) (hA : A = 1 / ((Nat.factorial (CtGraphs.vertexLeft f).g.nV : ℂ) *
          (Nat.factorial (CtGraphs.vertexLeft f).g.nH : ℂ)) * (1 / (4 * Real.pi : ℂ)) *
        (-1 : ℂ) ^ GE.closedFermionLoops (Γ := CtGraphs.vertexLeft f) *
        (∑ σ ∈ Finset.univ.filter (fun σ : GE.Assign (CtGraphs.vertexLeft f) => GE.tgtSpinOnly σ),
          GE.colorFactorD t₂ σ * GE.targetFactor t₂ σ H 0 *
            DiracModel4.γ (GE.cvec ⟨0, 1, 0⟩)
              (GE.spin4 ((CtGraphs.vertexLeft f).g.field 1) (σ 1).1)
              (GE.spin4 ((CtGraphs.vertexLeft f).g.field 0) (σ 0).1)))
    (w : ℂ) (hw : w = Chain.sideConj true (-Complex.I) *
        (1 / (LC.dot wilsonDir (GE.lcNeg (t₂.factorTerm.propMom 4 H)) : ℂ)))
    (p5 : ℂ) (hp5 : p5 = GE.sqD t₂.factorTerm ⟨Pi.single u 1, H, 0, false⟩ 5) (hp5ne : p5 ≠ 0)
    (N : ℂ[X]) (hN : N = vertexLeftN1k (t₂.factorTerm.kin.charge f) (4 - 2 * ε)
        (t₂.factorTerm.propMom 4 H) t₂.factorTerm.kin.projectorP
        (t₂.factorTerm.propMom 2 H) (t₂.factorTerm.propMom 5 H) (t₂.factorTerm.propMom 7 H)
        (GE.freeSlope t₂ 4 (default : GE.FreeLoop t₂).1) 0 0
        (GE.photonSplit (4 - 2 * ε) t₂.factorTerm.kin.projectorP t₂.factorTerm.kin.q t₂.kin.Q
          t₂.kin.i))
    (hN1 : N.coeff 1 = 0) (h5perp : (t₂.factorTerm.propMom 5 H).perp = 0)
    (h7perp : (t₂.factorTerm.propMom 7 H).perp = 0) :
    Asymptotics.IsBigO atTop (fun tt : ℝ => GE.uvBarInputPlus t₂ u ℓ ε tt -
      ((2 * Real.pi : ℂ) ^ (4 * (CtGraphs.vertexLeft f).g.loops))⁻¹ *
          (GE.cutJac t₂ (Function.update ℓ u ((ℓ u).1, 0)) : ℂ) *
        ((∏ j, (2 * ((x j : ℝ) : ℂ)))⁻¹ * (2 * Real.pi * Complex.I *
          twoPoleG (fun j => (x j : ℂ)) (fun j => (a j : ℂ))
            (J * (A * (w * p5⁻¹) * N.coeff 0)) 0 0
            (Finset.univ.filter fun j => x j < 0) (tt : ℂ)⁻¹)))
      fun tt : ℝ => (tt ^ 2)⁻¹ := by
  letI : Unique (GE.FreeLoop (Γ := CtGraphs.vertexLeftQ false f) t₂) := ‹Unique (GE.FreeLoop t₂)›
  exact vertexLeftQ_uvBarInput_chain_isBigO false f hR hl hvb hinsb hresb hb hpdf h₁ h₂ hgn u hu1 ℓ hε hc H hH
    J hJ x a hxdef hadef hx0 hx1 hx A hA w hw p5 hp5 hp5ne N hN hN1 h5perp h7perp

end DISFact
