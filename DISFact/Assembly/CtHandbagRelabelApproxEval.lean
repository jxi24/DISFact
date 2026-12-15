import DISFact.Assembly.CtHandbagRelabelPair
import DISFact.Assembly.PartnerIdentityProjectedR

/-!
# Value at fixed loop momenta of the approximated terms along relabellings ([R.15a.3.p2i.r1])

[GE.E29] of the approximated base term [R.15a.3.p2i.r1.h23] of a labelling of a counterterm handbag
equals that of the approximated base term of the handbag with the pulled-back routing (B63,
Claude session 8): the `hardPlus` analogue of [R.15a.3.p2i.h45].
-/

namespace DISFact.CtGraphs

open DISFact.GE MeasureTheory

variable {nf : ℕ}

/-- **[R.15a.3.p2i.r1.h61]** [R.15a.3.p2j.h210] (`hardMap_congr_of_oneCut`) with the hypothesis on
the hard cut line's momentum only at loop momenta that agree on the loop. -/
theorem hardMap_congr_of_oneCut_eq {Γ Γ' : CutGraph nf} (t : Term Γ) (t' : Term Γ')
    (c : Fin Γ.g.nH) (c' : Fin Γ'.g.nH) (j0 : Fin Γ.g.loops) (j0' : Fin Γ'.g.loops)
    (hj : ∀ j, j = j0) (hj' : ∀ j, j = j0') (hc : cutReps (Γ := Γ) = [c])
    (hc' : cutReps (Γ := Γ') = [c'])
    (ha : t.route.loopCoeff c j0 = 1 ∨ t.route.loopCoeff c j0 = -1)
    (heik : eikCoord t.route j0 = false) (heik' : eikCoord t'.route j0' = false)
    (hp : t.hardPlus = some j0) (hp' : t'.hardPlus = some j0')
    (hα : plusCoeff t j0 c ≠ 0) (hαe : plusCoeff t j0 c = plusCoeff t' j0' c')
    (hca : t.route.loopCoeff c j0 = t'.route.loopCoeff c' j0')
    (hcq : t.route.qCoeff c = t'.route.qCoeff c') (hq : t.kin.q = t'.kin.q)
    (hp0 : ∀ L L', L j0 = L' j0' → t.propMom c L = t'.propMom c' L')
    (ℓ : LoopMomenta Γ) (ℓ' : LoopMomenta Γ') (hℓ : ℓ j0 = ℓ' j0') :
    (hardMap t 0 0 ℓ 0).2 = (hardMap t' 0 0 ℓ' 0).2 ∧
      (hardMap t 0 0 ℓ 0).1 j0 = (hardMap t' 0 0 ℓ' 0).1 j0' := by
  have hne : t.route.loopCoeff c j0 ≠ 0 := by rcases ha with h | h <;> simp [h]
  have hne' : t'.route.loopCoeff c' j0' ≠ 0 := hca ▸ hne
  obtain ⟨i, hi⟩ := hardCut_isSome_of_oneCut t c hc j0 hα
  obtain ⟨i', hi'⟩ := hardCut_isSome_of_oneCut t' c' hc' j0' (hαe ▸ hα)
  obtain ⟨hlm, hL⟩ := assembleD_loop_congr_of_oneCut t t' c c' j0 j0' hj hj' hc hc' ha heik
    heik' hca hcq hq ℓ ℓ' hℓ
  have hs := solveLoops_eq_of_oneCut t c j0 hj hc hne heik
  have hs' := solveLoops_eq_of_oneCut t' c' j0' hj' hc' hne' heik'
  have hcl : cutLoop t j0 = true := by simp [cutLoop, hs]
  have hcl' : cutLoop t' j0' = true := by simp [cutLoop, hs']
  have hidx : (solveLoops t).idxOf j0 < (cutReps (Γ := Γ)).length := by simp [hs, hc]
  have hidx' : (solveLoops t').idxOf j0' < (cutReps (Γ := Γ')).length := by simp [hs', hc']
  have hct : cutTarget t 0 0 (assembleD t 0 0 ℓ 0) c =
      cutTarget t' 0 0 (assembleD t' 0 0 ℓ' 0) c' := by
    simp only [cutTarget, hlm, mul_zero, zero_div]
  have hp0' : t.propMom c (Function.update (assembleD t 0 0 ℓ 0) j0
        ⟨0, (assembleD t 0 0 ℓ 0 j0).minus, (assembleD t 0 0 ℓ 0 j0).perp⟩) =
      t'.propMom c' (Function.update (assembleD t' 0 0 ℓ' 0) j0'
        ⟨0, (assembleD t' 0 0 ℓ' 0 j0').minus, (assembleD t' 0 0 ℓ' 0 j0').perp⟩) :=
    hp0 _ _ (by simp only [Function.update_self]; rw [hL])
  unfold hardMap
  simp only [hp, hp', hi, hi', hcl, hcl', dif_pos hidx, dif_pos hidx', if_true,
    cutReps_get_of_oneCut c hc, cutReps_get_of_oneCut c' hc',
    cutSlope_of_oneCut t c j0 hj hc hne heik, cutSlope_of_oneCut t' c' j0' hj' hc' hne' heik']
  rw [hp0', hαe, hct, hlm, hca, hL]
  simp

/-- **[R.15a.3.p2i.r1.h62] Term-generic `hardPlus` analogue of [R.15a.3.p2i.h20]**: for a one-cut,
one-loop routing, two terms of a graph and of its relabelling with corresponding routings,
propagator momenta and `hardPlus` loop, and equal pre-integrands at equal loop momenta, have the
same [GE.E29] at fixed loop momenta. -/
theorem termEvalDAt_unrelabel_oneCut_hardPlus {Γ : CutGraph nf} {σV : Equiv.Perm (Fin Γ.g.nV)}
    {σH : Equiv.Perm (Fin Γ.g.nH)} (t₀ : Term Γ) (tR : Term (Γ.relabel σV σH))
    (R : MomentumRouting (Γ.relabel σV σH)) (hr : tR.route = R) (hr₀ : t₀.route = R.unrelabel)
    (hkin : tR.kin = t₀.kin) (c : Fin Γ.g.nH) (j0 : Fin Γ.g.loops) (hj : ∀ j, j = j0)
    (hc : cutReps (Γ := Γ) = [c])
    (ha : R.loopCoeff (σH c) j0 = 1 ∨ R.loopCoeff (σH c) j0 = -1)
    (heik : eikCoord R j0 = false)
    (hpR : tR.hardPlus = some j0) (hp₀ : t₀.hardPlus = some j0)
    (hα : plusCoeff t₀ j0 c ≠ 0)
    (hprop : ∀ (h : Fin Γ.g.nH) (L : FullLoop Γ), tR.propMom (σH h) L = t₀.propMom h L)
    (ℓ : LoopMomenta Γ) (η : ℝ) (ε : ℂ)
    (hpre : ∀ L : FullLoop Γ, preIntegrandD tR ⟨0, L, 0, true⟩ η (4 - 2 * ε) =
      preIntegrandD t₀ ⟨0, L, 0, true⟩ η (4 - 2 * ε)) :
    termEvalDAt tR false 0 0 ℓ η ε = termEvalDAt t₀ false 0 0 ℓ η ε := by
  have hαe : plusCoeff tR j0 (σH c) = plusCoeff t₀ j0 c := by
    unfold plusCoeff
    exact congrArg₂ (· - ·) (congrArg LC.plus (hprop c _)) (congrArg LC.plus (hprop c _))
  have hcR := cutReps_relabel_singleton (σV := σV) (σH := σH) hc
  have haR : tR.route.loopCoeff (σH c) j0 = 1 ∨ tR.route.loopCoeff (σH c) j0 = -1 := hr ▸ ha
  have haR' := haR
  have heikR : eikCoord tR.route j0 = false := hr ▸ heik
  have heik₀ : eikCoord t₀.route j0 = false := by
    rw [hr₀, ← eikCoord_unrelabel]; exact heik
  have hca : tR.route.loopCoeff (σH c) j0 = t₀.route.loopCoeff c j0 := by rw [hr, hr₀]; rfl
  have hcq : tR.route.qCoeff (σH c) = t₀.route.qCoeff c := by rw [hr, hr₀]; rfl
  have ha₀ : t₀.route.loopCoeff c j0 = 1 ∨ t₀.route.loopCoeff c j0 = -1 := hca ▸ haR'
  obtain ⟨h2, h1⟩ := hardMap_congr_of_oneCut_eq tR t₀ (σH c) c j0 j0 hj hj hcR hc haR heikR
    heik₀ hpR hp₀ (hαe ▸ hα) hαe hca hcq (congrArg Kin.q hkin)
    (fun L L' hL => by
      have : L = L' := funext fun j => (hj j) ▸ hL
      subst this
      exact hprop c L) ℓ ℓ rfl
  have hL1 : (hardMap tR 0 0 ℓ 0).1 = (hardMap t₀ 0 0 ℓ 0).1 :=
    funext fun j => (hj j) ▸ h1
  rw [termEvalDAt_of_oneCut_hardPlus tR (σH c) j0 hj hcR haR heikR hpR (hαe ▸ hα) ℓ η ε,
    termEvalDAt_of_oneCut_hardPlus t₀ c j0 hj hc ha₀ heik₀ hp₀ hα ℓ η ε, h2]
  erw [hL1, hpre]
  rfl

/-- **[R.15a.3.p2i.r1.h63] [GE.E29] of the approximated terms along a relabelling**: the `hardPlus`
analogue of [R.15a.3.p2i.h45], from [R.15a.3.p2i.r1.h62] and [R.15a.3.p2i.r1.h60]. -/
theorem termEvalDAt_approx_ctHandbag_relabel (f : Fin nf) {Γ : CutGraph nf}
    (hΓ : Γ = ctCurrentLeft f ∨ Γ = ctCurrentRight f ∨ Γ = ctQuarkLeft f ∨ Γ = ctQuarkRight f ∨
      Γ = antiCtCurrentLeft f ∨ Γ = antiCtCurrentRight f ∨ Γ = antiCtQuarkLeft f ∨
      Γ = antiCtQuarkRight f)
    {σV : Equiv.Perm (Fin Γ.g.nV)} {σH : Equiv.Perm (Fin Γ.g.nH)}
    (k : Kin nf) (hk : k.pdf = none) (R : MomentumRouting (Γ.relabel σV σH))
    (A : Finset (Fin Γ.g.nV)) (hl hr : Fin Γ.g.nH)
    (c : Fin Γ.g.nH) (j0 : Fin Γ.g.loops) (hj : ∀ j, j = j0)
    (hc : cutReps (Γ := Γ) = [c])
    (ha : R.loopCoeff (σH c) j0 = 1 ∨ R.loopCoeff (σH c) j0 = -1)
    (heik : eikCoord R j0 = false)
    (hp₀ : (addPair (.quark hl hr) (kGluonsExcept A ∅
        (onShellHard (momProj A (Term.base k R.unrelabel))))).hardPlus = some j0)
    (hα : plusCoeff (addPair (.quark hl hr) (kGluonsExcept A ∅
        (onShellHard (momProj A (Term.base k R.unrelabel))))) j0 c ≠ 0)
    (ℓ : LoopMomenta Γ) (η : ℝ) (ε : ℂ) :
    termEvalDAt (addPair (Γ := Γ.relabel σV σH) (.quark (σH hl) (σH hr))
        (kGluonsExcept (Γ := Γ.relabel σV σH) (A.map σV.toEmbedding) ∅
          (onShellHard (momProj (Γ := Γ.relabel σV σH) (A.map σV.toEmbedding)
            (Term.base k R))))) false 0 0 ℓ η ε =
      termEvalDAt (addPair (.quark hl hr) (kGluonsExcept A ∅
        (onShellHard (momProj A (Term.base k R.unrelabel))))) false 0 0 ℓ η ε :=
  termEvalDAt_unrelabel_oneCut_hardPlus _ _ R rfl rfl rfl c j0 hj hc ha heik
    ((hardPlus_approx_relabel k R A hl hr).trans hp₀) hp₀ hα
    (fun h L => propMom_approx_relabel k R A hl hr h L) ℓ η ε
    (fun L => preIntegrandD_approx_ctHandbag_relabel f hΓ k hk R A hl hr ⟨0, L, 0, true⟩ η _)

open Filter Topology in
/-- **[R.15a.3.p2i.r1.h64] The dim-reg value of the approximated expression of a tree DIS graph**
([GE.17], [GE.15d], [RG.11.d8]; approximator analogue of [R.15a.3.p2j.h9]): for a region with one
quark attachment on each side, `T_A` of the DIS expression is the single approximated base term. -/
theorem evalD_approx_disExpr_of_tree {th : QCDTheory} (D : DimReg) (ct : CounterTerms th.nf)
    (T : TargetSubgraph th.nf) {Γ : CutGraph th.nf} (i : StructFn) (x Q μ : ℝ)
    {R : MomentumRouting Γ} (hR : routing Γ = some R) (hS : hardShape R = .tree)
    (hu : uvSubsOf R = []) (A : Finset (Fin Γ.g.nV)) (hl hr : Fin Γ.g.nH)
    (hAl : (quarkAttach Γ A true).toList = [hl]) (hAr : (quarkAttach Γ A false).toList = [hr])
    (hO : onShellInsertion (Term.base (disKin th ct T i x Q μ) R) = false) (ε : ℂ) :
    evalD D (Finsupp.linearCombination ℂ (approxTerm A) (disExpr th ct T Γ i x Q μ)) ε =
      ctCoeff (Term.base (disKin th ct T i x Q μ) R) ε *
        FR.couplingFactor μ ε (Γ.g.gPower - 2 * ctOrderSum (Γ := Γ)) *
        limUnder (𝓝[>] (0 : ℝ)) fun η : ℝ =>
          ∫ ℓ : LoopMomenta Γ, termEvalDAt (addPair (.quark hl hr) (kGluonsExcept A ∅
            (onShellHard (momProj A (Term.base (disKin th ct T i x Q μ) R))))) false 0 0 ℓ η ε
          ∂pinMeasure (pinPlus (addPair (.quark hl hr) (kGluonsExcept A ∅
            (onShellHard (momProj A (Term.base (disKin th ct T i x Q μ) R)))))) := by
  rw [disExpr, hR]
  simp only
  rw [hu, base_with_uvSub_nil, Finsupp.linearCombination_single, one_smul]
  unfold approxTerm
  rw [hAl, hAr]
  simp only
  rw [evalD_single, termEvalD_of_pdfCt_none _ _ rfl, one_smul]
  set t := addPair (.quark hl hr) (kGluonsExcept A ∅
    (onShellHard (momProj A (Term.base (disKin th ct T i x Q μ) R)))) with ht
  have hO' : onShellInsertion t = false := hO
  have hS' : hardShape t.route = .tree := hS
  have hP : t.pdfCt = none := rfl
  unfold termEvalDBare
  rw [hP, hO', hS']
  simp only [Option.isSome_none, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
  rfl

set_option maxHeartbeats 1000000 in
open Filter Topology in
/-- **[R.15a.3.p2i.r1.h65] Value of the approximated expression of a relabelled handbag**
(approximator analogue of [R.15a.3.p2i.h50]): given, for every routing of the handbag, the
`hardPlus` loop and a nonzero plus coefficient of the cut line in the approximated term at the
region `A` (one quark attachment per side), and routing independence of its integral
([R.15a.3.p2i.h23]), `T_{σV A}` of a labelling has the dim-reg value of `T_A` of the handbag. -/
theorem evalD_approx_relabel_of_handbag {th : QCDTheory} (D : DimReg) (ct : CounterTerms th.nf)
    (T : TargetSubgraph th.nf) (f : Fin th.nf) {Γ : CutGraph th.nf}
    (hΓ : Γ = ctCurrentLeft f ∨ Γ = ctCurrentRight f ∨ Γ = ctQuarkLeft f ∨ Γ = ctQuarkRight f ∨
      Γ = antiCtCurrentLeft f ∨ Γ = antiCtCurrentRight f ∨ Γ = antiCtQuarkLeft f ∨
      Γ = antiCtQuarkRight f)
    (c h0 : Fin Γ.g.nH) (hL : Γ.g.loops = 1) (hc : cutReps (Γ := Γ) = [c])
    (ha : ∀ (R : MomentumRouting Γ) j, R.loopCoeff c j = 1 ∨ R.loopCoeff c j = -1)
    (heik : ∀ (R : MomentumRouting Γ) j, eikCoord R j = false)
    (hne : ∀ (R : MomentumRouting Γ) j, R.loopCoeff h0 j ≠ 0)
    (hT : Γ.g.kind (Γ.g.vtx h0) = .target) (hfix : Γ.g.pair h0 ≠ h0)
    (hwf : Γ.g.WellFormed) (hV : 0 < Γ.g.nV) (hq : ∑ v, qSource Γ v = 0)
    (hW : Canon.hasCutWilson Γ = false)
    (hOn : ∀ (k : Kin th.nf) (R : MomentumRouting Γ), onShellInsertion (Term.base k R) = false)
    (A : Finset (Fin Γ.g.nV)) (hl hr : Fin Γ.g.nH)
    (hAl : quarkAttach Γ A true = {hl}) (hAr : quarkAttach Γ A false = {hr})
    (hp : ∀ (k : Kin th.nf) (R : MomentumRouting Γ) j, (addPair (.quark hl hr) (kGluonsExcept A ∅
        (onShellHard (momProj A (Term.base k R))))).hardPlus = some j)
    (hα : ∀ (k : Kin th.nf) (R : MomentumRouting Γ) j, plusCoeff (addPair (.quark hl hr)
        (kGluonsExcept A ∅ (onShellHard (momProj A (Term.base k R))))) j c ≠ 0)
    (hInt : ∀ k : Kin th.nf, k.pdf = none → ∀ (R R' : MomentumRouting Γ) (η : ℝ) (ε : ℂ),
      ∫ ℓ, termEvalDAt (addPair (.quark hl hr) (kGluonsExcept A ∅
          (onShellHard (momProj A (Term.base k R))))) false 0 0 ℓ η ε =
        ∫ ℓ, termEvalDAt (addPair (.quark hl hr) (kGluonsExcept A ∅
          (onShellHard (momProj A (Term.base k R'))))) false 0 0 ℓ η ε)
    (σV : Equiv.Perm (Fin Γ.g.nV)) (σH : Equiv.Perm (Fin Γ.g.nH))
    (i : StructFn) (x Q μ : ℝ) (ε : ℂ) :
    evalD D (Finsupp.linearCombination ℂ
        (approxTerm (Γ := Γ.relabel σV σH) (A.map σV.toEmbedding))
        (disExpr th ct T (Γ.relabel σV σH) i x Q μ)) ε =
      evalD D (Finsupp.linearCombination ℂ (approxTerm A) (disExpr th ct T Γ i x Q μ)) ε := by
  let k := disKin th ct T i x Q μ
  have hk : k.pdf = none := rfl
  let j0 : Fin Γ.g.loops := ⟨0, by omega⟩
  have hj0 : ∀ j, j = j0 := fun j => loop_eq_of_loops_one hL j j0
  obtain ⟨R0, hR0⟩ := exists_routing_of_canonical Γ hW (canonicalRouting_isSome Γ hwf hV hq)
  obtain ⟨R, hR⟩ := exists_routing_relabel hwf hV hq hW σV σH
  have hS0 := hardShape_eq_tree_of R0 hL h0 hT (hne R0)
  have hS : hardShape R = .tree :=
    (hardShape_unrelabel R).trans (hardShape_eq_tree_of R.unrelabel hL h0 hT (hne R.unrelabel))
  have hu0 := uvSubsOf_eq_nil_of_target' R0 h0 hT hfix (hne R0)
  have hu : uvSubsOf R = [] := uvSubsOf_eq_nil_of_target' R (σH h0)
    (by erw [relabel_vtx, relabel_kind]; exact hT)
    (by erw [relabel_pair]; exact fun h => hfix (σH.injective h)) (hne R.unrelabel)
  have h1 := (CutGraph.relabelIso Γ σV σH).quarkAttach_map A true
  have h2 := (CutGraph.relabelIso Γ σV σH).quarkAttach_map A false
  rw [hAl] at h1
  rw [hAr] at h2
  have h1' : (quarkAttach (Γ.relabel σV σH) (A.map σV.toEmbedding) true).toList = [σH hl] := by
    erw [h1, Finset.map_singleton, Finset.toList_singleton]
    rfl
  have h2' :
      (quarkAttach (Γ.relabel σV σH) (A.map σV.toEmbedding) false).toList = [σH hr] := by
    erw [h2, Finset.map_singleton, Finset.toList_singleton]
    rfl
  have h10 : (quarkAttach Γ A true).toList = [hl] := by rw [hAl, Finset.toList_singleton]
  have h20 : (quarkAttach Γ A false).toList = [hr] := by rw [hAr, Finset.toList_singleton]
  rw [evalD_approx_disExpr_of_tree D ct T i x Q μ hR hS hu _ (σH hl) (σH hr) h1' h2'
      (by rw [onShellInsertion_unrelabel]; exact hOn _ _) ε,
    evalD_approx_disExpr_of_tree D ct T i x Q μ hR0 hS0 hu0 A hl hr h10 h20 (hOn _ _) ε,
    ctCoeff_relabel Γ σV σH (Term.base k R) (Term.base k R0) rfl, couplingFactor_relabel]
  refine congrArg₂ (· * ·) rfl (congrArg (limUnder (𝓝[>] (0 : ℝ))) (funext fun η => ?_))
  rw [pinMeasure_of_none _ (pinPlus_dis _ hk), pinMeasure_of_none _ (pinPlus_dis _ hk)]
  refine (integral_congr_ae (ae_of_all _ fun ℓ => termEvalDAt_approx_ctHandbag_relabel f hΓ k hk R
    A hl hr c j0 hj0 hc (ha R.unrelabel j0) ((eikCoord_unrelabel R j0).trans
      (heik R.unrelabel j0)) (hp k R.unrelabel j0) (hα k R.unrelabel j0) ℓ η ε)).trans ?_
  exact hInt k hk R.unrelabel R0 η ε

end DISFact.CtGraphs
