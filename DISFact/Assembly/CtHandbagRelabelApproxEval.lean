import DISFact.Assembly.CtHandbagRelabelPair
import DISFact.Assembly.PartnerIdentityProjectedR
import DISFact.Assembly.PartnerIdentityProjectedLimit
import DISFact.Assembly.PartnerIdentityAntiProjectedCompare
import DISFact.Assembly.PartnerIdentityRegroup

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
    (hqFactor : t.factorTerm.kin.q = t'.factorTerm.kin.q)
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
  have hp0' : t.factorTerm.propMom c (Function.update (assembleD t 0 0 ℓ 0) j0
        ⟨0, (assembleD t 0 0 ℓ 0 j0).minus, (assembleD t 0 0 ℓ 0 j0).perp⟩) =
      t'.factorTerm.propMom c' (Function.update (assembleD t' 0 0 ℓ' 0) j0'
        ⟨0, (assembleD t' 0 0 ℓ' 0 j0').minus, (assembleD t' 0 0 ℓ' 0 j0').perp⟩) :=
    factorPropMom_eq t t' c c' _ _ hcq hq hqFactor (hp0 _ _ (by simp only [Function.update_self]; rw [hL]))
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
    (hkin : tR.kin = t₀.kin) (hkinFactor : tR.factorTerm.kin = t₀.factorTerm.kin)
    (c : Fin Γ.g.nH) (j0 : Fin Γ.g.loops) (hj : ∀ j, j = j0)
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
    heik₀ hpR hp₀ (hαe ▸ hα) hαe hca hcq (congrArg Kin.q hkin) (congrArg Kin.q hkinFactor)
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
  termEvalDAt_unrelabel_oneCut_hardPlus _ _ R rfl rfl rfl rfl c j0 hj hc ha heik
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

/-- **[GE.12.h4]** The factor term [GE.12.h1] of the approximated base term is the approximated
base term at the factor kinematics [GE.E14m.h2]. -/
theorem factorTerm_target_base {Γ : CutGraph nf} (k : Kin nf) (R : MomentumRouting Γ)
    (A : Finset (Fin Γ.g.nV)) (hl hr : Fin Γ.g.nH) :
    (addPair (.quark hl hr) (kGluonsExcept A ∅
      (onShellHard (momProj A (Term.base k R))))).factorTerm =
    addPair (.quark hl hr) (kGluonsExcept A ∅
      (onShellHard (momProj A (Term.base (factorKin k) R)))) := rfl

/-- **[GE.8a.h1]** Two line momenta with the same photon coefficient that agree at one photon
momentum agree at every photon momentum. -/
theorem lineMomentum_congr_q {Γ : CutGraph nf} (R R' : MomentumRouting Γ) (q q' : LC)
    (h h' : Fin Γ.g.nH) (L L' : FullLoop Γ) (hc : R.qCoeff h = R'.qCoeff h')
    (he : lineMomentum R q h L = lineMomentum R' q h' L') :
    lineMomentum R q' h L = lineMomentum R' q' h' L' := by
  unfold lineMomentum at *
  rw [hc] at he ⊢
  simp only [lcAdd, lcZsmul, LC.mk.injEq] at he ⊢
  obtain ⟨h1, h2, h3⟩ := he
  exact ⟨by linarith, by linarith, by rw [add_right_cancel h3]⟩

/-- **[R.15a.3.p2i.r1.h66] Routing independence of the integral of an approximated handbag term**
([R.15a.3.p2i.h23], [R.15a.3.p2j.h234]): for two routings with the same `q` coefficient of the
cut line `c`, the integrals of [GE.E29] of `T_A` agree, given the `hardPlus` data, the collinear
cut momentum and a pre-integrand that depends only on the momenta of the half-edges `S` (whose
coefficients are affine in those of `c`) and on the cut momentum. -/
theorem integral_termEvalDAt_approx_eq {Γ : CutGraph nf} (k : Kin nf) (A : Finset (Fin Γ.g.nV))
    (hl hr c : Fin Γ.g.nH) (j0 : Fin Γ.g.loops) (hj : ∀ j, j = j0)
    (hc : cutReps (Γ := Γ) = [c])
    (ha : ∀ (R : MomentumRouting Γ) j, R.loopCoeff c j = 1 ∨ R.loopCoeff c j = -1)
    (heik : ∀ (R : MomentumRouting Γ) j, eikCoord R j = false)
    (hp : ∀ (R : MomentumRouting Γ) j, (addPair (.quark hl hr) (kGluonsExcept A ∅
        (onShellHard (momProj A (Term.base k R))))).hardPlus = some j)
    (hα : ∀ (R : MomentumRouting Γ) j, plusCoeff (addPair (.quark hl hr) (kGluonsExcept A ∅
        (onShellHard (momProj A (Term.base k R))))) j c = R.loopCoeff c j)
    (hpc : ∀ (R : MomentumRouting Γ) L, (addPair (.quark hl hr) (kGluonsExcept A ∅
        (onShellHard (momProj A (Term.base k R))))).propMom c L =
          lineMomentum R k.q c (fun j => ⟨(L j).plus, 0, 0⟩))
    (S : Finset (Fin Γ.g.nH)) (a b : Fin Γ.g.nH → ℤ)
    (hco : ∀ (R : MomentumRouting Γ) h, h ∈ S →
      R.loopCoeff h j0 = a h * R.loopCoeff c j0 ∧ R.qCoeff h = a h * R.qCoeff c + b h)
    (hF : ∀ (R R' : MomentumRouting Γ) (L L' : FullLoop Γ) (η : ℝ) (d : ℂ),
      (∀ h ∈ S, lineMomentum R k.q h L = lineMomentum R' k.q h L') →
      lineMomentum R k.q c (fun j => ⟨(L j).plus, 0, 0⟩) =
        lineMomentum R' k.q c (fun j => ⟨(L' j).plus, 0, 0⟩) →
      lineMomentum R (factorKin k).q c (fun j => ⟨(L j).plus, 0, 0⟩) =
        lineMomentum R' (factorKin k).q c (fun j => ⟨(L' j).plus, 0, 0⟩) →
      R.qCoeff c = R'.qCoeff c →
      preIntegrandD (addPair (.quark hl hr) (kGluonsExcept A ∅
          (onShellHard (momProj A (Term.base k R))))) ⟨0, L, 0, true⟩ η d =
        preIntegrandD (addPair (.quark hl hr) (kGluonsExcept A ∅
          (onShellHard (momProj A (Term.base k R'))))) ⟨0, L', 0, true⟩ η d)
    (R R' : MomentumRouting Γ) (hq : R.qCoeff c = R'.qCoeff c) (η : ℝ) (ε : ℂ) :
    ∫ ℓ, termEvalDAt (addPair (.quark hl hr) (kGluonsExcept A ∅
        (onShellHard (momProj A (Term.base k R))))) false 0 0 ℓ η ε =
      ∫ ℓ, termEvalDAt (addPair (.quark hl hr) (kGluonsExcept A ∅
        (onShellHard (momProj A (Term.base k R'))))) false 0 0 ℓ η ε := by
  refine integral_eq_of_lfMom_eq R R' k.q c j0 hj (ha R j0) (ha R' j0) _ _ fun ℓ ℓ' hm => ?_
  set s : ℤ := R.loopCoeff c j0 * R'.loopCoeff c j0 with hs_def
  have hss : s * s = 1 := by
    rcases ha R j0 with h | h <;> rcases ha R' j0 with h' | h' <;> simp [s, h, h']
  have hca : R.loopCoeff c j0 = s * R'.loopCoeff c j0 := by
    rcases ha R j0 with h | h <;> rcases ha R' j0 with h' | h' <;> simp [s, h, h']
  have hℓ : ℓ j0 = (s : ℝ) • ℓ' j0 := by
    rw [lfMom_eq R k.q c j0 hj, lfMom_eq R' k.q c j0 hj, hq] at hm
    have hm' := add_right_cancel hm
    rcases ha R j0 with h | h <;> rcases ha R' j0 with h' | h' <;> simp [s, h, h'] at hm' ⊢ <;>
      first | exact hm' | (rw [← hm', neg_neg]) | exact neg_eq_iff_eq_neg.mp hm' |
        exact (neg_eq_iff_eq_neg.mp hm'.symm).symm
  have hrt : ∀ ρ : MomentumRouting Γ, (addPair (.quark hl hr) (kGluonsExcept A ∅
      (onShellHard (momProj A (Term.base k ρ))))).route = ρ := fun ρ => by
    simp [addPair, kGluonsExcept, onShellHard, momProj, Term.base]
  have hkq : ∀ ρ : MomentumRouting Γ, (addPair (.quark hl hr) (kGluonsExcept A ∅
      (onShellHard (momProj A (Term.base k ρ))))).kin = k := fun ρ => by
    simp [addPair, kGluonsExcept, onShellHard, momProj, Term.base]
  have hα' : ∀ ρ : MomentumRouting Γ, plusCoeff (addPair (.quark hl hr) (kGluonsExcept A ∅
      (onShellHard (momProj A (Term.base k ρ))))) j0 c ≠ 0 := fun ρ => by
    rw [hα]; rcases ha ρ j0 with h | h <;> simp [h]
  have hαe : plusCoeff (addPair (.quark hl hr) (kGluonsExcept A ∅
      (onShellHard (momProj A (Term.base k R))))) j0 c = s * plusCoeff (addPair (.quark hl hr)
        (kGluonsExcept A ∅ (onShellHard (momProj A (Term.base k R'))))) j0 c := by
    rw [hα, hα, hca]
    exact Int.cast_mul _ _
  have hp0 : ∀ L L', (L j0).plus = 0 → (L' j0).plus = 0 →
      (addPair (.quark hl hr) (kGluonsExcept A ∅
        (onShellHard (momProj A (Term.base k R))))).propMom c L = (addPair (.quark hl hr)
          (kGluonsExcept A ∅ (onShellHard (momProj A (Term.base k R'))))).propMom c L' := by
    intro L L' h1 h2
    rw [hpc, hpc]
    exact lineMomentum_congr_oneLoop_sign R R' k.q c c j0 j0 hj hj s hss hca hq _ _
      (by simp [lcZsmul, h1, h2])
  obtain ⟨h2eq, hLeq⟩ := hardMap_congr_of_oneCut_sign (addPair (.quark hl hr) (kGluonsExcept A ∅
      (onShellHard (momProj A (Term.base k R))))) (addPair (.quark hl hr)
        (kGluonsExcept A ∅ (onShellHard (momProj A (Term.base k R'))))) c c j0 j0 hj hj hc hc
    (by rw [hrt]; exact ha R j0) (by rw [hrt]; exact heik R j0) (by rw [hrt]; exact heik R' j0)
    (hp R j0) (hp R' j0) s hss (hα' R) hαe (by rw [hrt, hrt]; exact hca) (by rw [hrt, hrt]; exact hq)
    (by rw [hkq, hkq]) rfl hp0 ℓ ℓ' hℓ
  have hS : ∀ h ∈ S, lineMomentum R k.q h (hardMap (addPair (.quark hl hr) (kGluonsExcept A ∅
      (onShellHard (momProj A (Term.base k R))))) 0 0 ℓ 0).1 = lineMomentum R' k.q h
        (hardMap (addPair (.quark hl hr) (kGluonsExcept A ∅
          (onShellHard (momProj A (Term.base k R'))))) 0 0 ℓ' 0).1 := by
    intro h hh
    obtain ⟨e1, e2⟩ := hco R h hh
    obtain ⟨e1', e2'⟩ := hco R' h hh
    exact lineMomentum_congr_oneLoop_sign R R' k.q h h j0 j0 hj hj s hss
      (by rw [e1, e1', hca]; ring) (by rw [e2, e2', hq]) _ _ hLeq
  have hcut := lineMomentum_congr_oneLoop_sign R R' k.q c c j0 j0 hj hj s hss hca hq
    (fun j => (⟨((hardMap (addPair (.quark hl hr) (kGluonsExcept A ∅
      (onShellHard (momProj A (Term.base k R))))) 0 0 ℓ 0).1 j).plus, 0, 0⟩ : LC))
    (fun j => (⟨((hardMap (addPair (.quark hl hr) (kGluonsExcept A ∅
      (onShellHard (momProj A (Term.base k R'))))) 0 0 ℓ' 0).1 j).plus, 0, 0⟩ : LC))
    (by simp [hLeq, lcZsmul])
  have hcutF := lineMomentum_congr_oneLoop_sign R R' (factorKin k).q c c j0 j0 hj hj s hss hca hq
    (fun j => (⟨((hardMap (addPair (.quark hl hr) (kGluonsExcept A ∅
      (onShellHard (momProj A (Term.base k R))))) 0 0 ℓ 0).1 j).plus, 0, 0⟩ : LC))
    (fun j => (⟨((hardMap (addPair (.quark hl hr) (kGluonsExcept A ∅
      (onShellHard (momProj A (Term.base k R'))))) 0 0 ℓ' 0).1 j).plus, 0, 0⟩ : LC))
    (by simp [hLeq, lcZsmul])
  rw [termEvalDAt_of_oneCut_hardPlus _ c j0 hj hc (by rw [hrt]; exact ha R j0)
      (by rw [hrt]; exact heik R j0) (hp R j0) (hα' R) ℓ η ε,
    termEvalDAt_of_oneCut_hardPlus _ c j0 hj hc (by rw [hrt]; exact ha R' j0)
      (by rw [hrt]; exact heik R' j0) (hp R' j0) (hα' R') ℓ' η ε, h2eq,
    hF R R' _ _ η _ hS hcut hcutF hq]

set_option maxHeartbeats 1000000 in
-- The labelled and canonical projected DIS expressions require dependent routing reductions.
open Filter Topology in
/-- **[P4.h7.h73]** A projected DIS tree value transports across a relabelling if its
fixed-loop evaluator transports to the pulled-back routing and its integral is routing independent
for the permitted photon coefficients. -/
theorem evalD_approx_relabel_of_tree {th : QCDTheory} (D : DimReg) (ct : CounterTerms th.nf)
    (T : TargetSubgraph th.nf) {Γ : CutGraph th.nf}
    (h0 : Fin Γ.g.nH) (hL : Γ.g.loops = 1)
    (hne : ∀ (R : MomentumRouting Γ) j, R.loopCoeff h0 j ≠ 0)
    (hT : Γ.g.kind (Γ.g.vtx h0) = .target) (hfix : Γ.g.pair h0 ≠ h0)
    (hwf : Γ.g.WellFormed) (hV : 0 < Γ.g.nV) (hq : ∑ v, qSource Γ v = 0)
    (hW : Canon.hasCutWilson Γ = false)
    (hOn : ∀ (k : Kin th.nf) (R : MomentumRouting Γ), onShellInsertion (Term.base k R) = false)
    (A : Finset (Fin Γ.g.nV)) (hl hr : Fin Γ.g.nH)
    (hAl : quarkAttach Γ A true = {hl}) (hAr : quarkAttach Γ A false = {hr})
    (hD : Γ.IsDIS) (hg : Γ.g.gPower ≤ 2) (hA : Γ.IsRegion A)
    (hInt : ∀ k : Kin th.nf, k.pdf = none → ∀ (R R' : MomentumRouting Γ),
      R.qCoeff h0 = 0 → R'.qCoeff h0 = 0 → ∀ (η : ℝ) (ε : ℂ),
      ∫ ℓ, termEvalDAt (addPair (.quark hl hr) (kGluonsExcept A ∅
          (onShellHard (momProj A (Term.base k R))))) false 0 0 ℓ η ε =
        ∫ ℓ, termEvalDAt (addPair (.quark hl hr) (kGluonsExcept A ∅
          (onShellHard (momProj A (Term.base k R'))))) false 0 0 ℓ η ε)
    (σV : Equiv.Perm (Fin Γ.g.nV)) (σH : Equiv.Perm (Fin Γ.g.nH))
    (htransport : ∀ k : Kin th.nf, k.pdf = none →
      ∀ (R : MomentumRouting (Γ.relabel σV σH)) (ℓ : LoopMomenta Γ) (η : ℝ) (ε : ℂ),
        termEvalDAt (addPair (Γ := Γ.relabel σV σH) (.quark (σH hl) (σH hr))
          (kGluonsExcept (Γ := Γ.relabel σV σH) (A.map σV.toEmbedding) ∅
            (onShellHard (momProj (Γ := Γ.relabel σV σH) (A.map σV.toEmbedding)
              (Term.base k R))))) false 0 0 ℓ η ε =
        termEvalDAt (addPair (.quark hl hr) (kGluonsExcept A ∅
          (onShellHard (momProj A (Term.base k R.unrelabel))))) false 0 0 ℓ η ε)
    (i : StructFn) (x Q μ : ℝ) (ε : ℂ) :
    evalD D (Finsupp.linearCombination ℂ
        (approxTerm (Γ := Γ.relabel σV σH) (A.map σV.toEmbedding))
        (disExpr th ct T (Γ.relabel σV σH) i x Q μ)) ε =
      evalD D (Finsupp.linearCombination ℂ (approxTerm A) (disExpr th ct T Γ i x Q μ)) ε := by
  let k := disKin th ct T i x Q μ
  have hk : k.pdf = none := rfl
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
  refine (integral_congr_ae (ae_of_all _ fun ℓ => htransport k hk R ℓ η ε)).trans ?_
  have hq0 : R0.qCoeff h0 = 0 := routing_qAvoids_regionUnion hD hg R0 hR0 h0
    ((CutGraph.mem_regionUnion _).mpr ⟨⟨A, hA⟩, hA.target_mem _ hT⟩)
  have hq1 : R.qCoeff (σH h0) = 0 := routing_qAvoids_regionUnion (hD.relabel σV σH)
    (by rw [CutGraph.gPower_relabel]; exact hg) R hR (σH h0)
    ((CutGraph.mem_regionUnion _).mpr ⟨⟨A.map σV.toEmbedding,
      (CutGraph.relabelIso Γ σV σH).isRegion_map hA⟩, by
        erw [relabel_vtx]; exact Finset.mem_map_of_mem _ (hA.target_mem _ hT)⟩)
  exact hInt k hk R.unrelabel R0 hq1 hq0 η ε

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
    (hD : Γ.IsDIS) (hg : Γ.g.gPower ≤ 2) (hA : Γ.IsRegion A)
    (hInt : ∀ k : Kin th.nf, k.pdf = none → ∀ (R R' : MomentumRouting Γ),
      R.qCoeff h0 = 0 → R'.qCoeff h0 = 0 → ∀ (η : ℝ) (ε : ℂ),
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
  let j0 : Fin Γ.g.loops := ⟨0, by omega⟩
  have hj0 : ∀ j, j = j0 := fun j => loop_eq_of_loops_one hL j j0
  refine evalD_approx_relabel_of_tree D ct T h0 hL hne hT hfix hwf hV hq hW hOn A hl hr
    hAl hAr hD hg hA hInt σV σH (fun k hk R ℓ η' ε' => ?_) i x Q μ ε
  exact termEvalDAt_approx_ctHandbag_relabel f hΓ k hk R A hl hr c j0 hj0 hc
    (ha R.unrelabel j0) ((eikCoord_unrelabel R j0).trans (heik R.unrelabel j0))
    (hp k R.unrelabel j0) (hα k R.unrelabel j0) ℓ η' ε'

set_option maxHeartbeats 1000000 in
/-- **[R.15a.3.p2i.r1.h67] `T_{0}` of a labelling of the ctCurrentLeft handbag** ([R.15a.3.p2i.r1.h65]
with [R.15a.3.p2i.r1.h66] and the data of [R.15a.3.p2j.h199]–[h201]). -/
theorem evalD_approx_relabel_ctCurrentLeft {th : QCDTheory} (D : DimReg) (ct : CounterTerms th.nf)
    (T : TargetSubgraph th.nf) (f : Fin th.nf) (σV : Equiv.Perm (Fin (ctCurrentLeft f).g.nV))
    (σH : Equiv.Perm (Fin (ctCurrentLeft f).g.nH)) (i : StructFn) (x Q μ : ℝ) (ε : ℂ) :
    evalD D (Finsupp.linearCombination ℂ
        (approxTerm (Γ := (ctCurrentLeft f).relabel σV σH)
          (({0} : Finset (Fin (ctCurrentLeft f).g.nV)).map σV.toEmbedding))
        (disExpr th ct T ((ctCurrentLeft f).relabel σV σH) i x Q μ)) ε =
      evalD D (Finsupp.linearCombination ℂ (approxTerm {0})
        (disExpr th ct T (ctCurrentLeft f) i x Q μ)) ε := by
  have hD := ctCurrentLeft_mem_disGraphs f
  simp only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hD
  have hj := loop_eq_of_loops_one (Γ := ctCurrentLeft f) (by simp [FGraph.loops])
  have ha : ∀ (R : MomentumRouting (ctCurrentLeft f)) j, R.loopCoeff 2 j = 1 ∨ R.loopCoeff 2 j = -1 :=
    fun R j => by
      have := loopCoeff_eq_pm_one R j 0 (loopCoeff_pm_ctCurrentLeft f R j)
      rwa [(coeff_ctCurrentLeft f R).2.2.1 j] at this
  have hvb : ∀ (k : Kin th.nf) (ρ : MomentumRouting (ctCurrentLeft f)) (h : Fin (ctCurrentLeft f).g.nH)
      (L : FullLoop (ctCurrentLeft f)), (Term.base k ρ).vertexMom h L = lineMomentum ρ k.q h L := by
    intro k ρ h L
    simp [Term.vertexMom, Term.base, MomSub.id_apply]
  refine evalD_approx_relabel_of_handbag D ct T f (Or.inl rfl) 2 0 (by simp [FGraph.loops])
    (cutReps_ctHandbags f).1 ha (eikCoord_ctHandbags f).1 (fun R j => loopCoeff_ne_zero_of_pm R j 0 (loopCoeff_pm_ctCurrentLeft f R j))
    rfl (by simp (config := {decide := true})) hD.1.wf (Nat.zero_lt_succ _)
    (by simp [qSource, Fin.sum_univ_succ]) rfl (fun k R => onShellInsertion_ctCurrentLeft f k R) {0} 0 1
    ?_ ?_ (fun k R j => hardPlus_target_ctCurrentLeft f k R j)
    (fun k R j => by rw [plusCoeff_target_ctCurrentLeft]; rcases ha R j with h | h <;> simp [h])
    hD.1 hD.2.le (isRegion_ctCurrentLeft f) ?_ σV σH i x Q μ ε
  · ext h; fin_cases h <;>
      simp only [quarkAttach, Finset.mem_filter, CutGraph.attachments, Finset.mem_univ, true_and,
        Finset.mem_singleton, Finset.mem_insert] <;>
      simp [CutGraph.isQuarkLike]
  · ext h; fin_cases h <;>
      simp only [quarkAttach, Finset.mem_filter, CutGraph.attachments, Finset.mem_univ, true_and,
        Finset.mem_singleton, Finset.mem_insert] <;>
      simp [CutGraph.isQuarkLike]
  · intro k hk R R' hq0 hq0' η ε
    have hq2 : ∀ ρ : MomentumRouting (ctCurrentLeft f), ρ.qCoeff 0 = 0 → ρ.qCoeff 2 = 1 := fun ρ h => by
      have := (coeff_ctCurrentLeft f ρ).2.2.2
      omega
    refine integral_termEvalDAt_approx_eq k {0} 0 1 2 ⟨0, by simp [FGraph.loops]⟩ (hj · _)
      (cutReps_ctHandbags f).1 ha (eikCoord_ctHandbags f).1 (fun R j => hardPlus_target_ctCurrentLeft f k R j)
      (fun R j => plusCoeff_target_ctCurrentLeft f k R j) (fun R L => propMom_two_target_ctCurrentLeft f k R L)
      {0, 1} (fun h => if h = 1 then -1 else 1) (fun h => if h = 1 then 1 else -1) ?_ ?_ R R'
      ((hq2 R hq0).trans (hq2 R' hq0').symm) η ε
    · intro ρ h hh
      obtain ⟨C1, Q1, C3, Q3⟩ := coeff_ctCurrentLeft f ρ
      simp only [Finset.mem_insert, Finset.mem_singleton] at hh
      rcases hh with rfl | rfl <;> refine ⟨?_, ?_⟩ <;> simp [C1, C3, Q1, Q3] <;> ring
    · intro ρ ρ' L L' η d hS hcut hcutF hqc
      rw [preIntegrandD_ctCurrentLeft_target f k hk ρ _ rfl, preIntegrandD_ctCurrentLeft_target f k hk ρ' _ rfl]
      dsimp only
      rw [hvb, hvb, hvb, hvb, hS 0 (by simp), hS 1 (by simp), factorTerm_target_base, factorTerm_target_base,
        propMom_two_target_ctCurrentLeft, propMom_two_target_ctCurrentLeft, hcutF]

set_option maxHeartbeats 1000000 in
/-- **[R.15a.3.p2i.r1.h68] `T_{0}` of a labelling of the ctCurrentRight handbag** ([R.15a.3.p2i.r1.h65]
with [R.15a.3.p2i.r1.h66] and the data of [R.15a.3.p2j.h198]). -/
theorem evalD_approx_relabel_ctCurrentRight {th : QCDTheory} (D : DimReg) (ct : CounterTerms th.nf)
    (T : TargetSubgraph th.nf) (f : Fin th.nf) (σV : Equiv.Perm (Fin (ctCurrentRight f).g.nV))
    (σH : Equiv.Perm (Fin (ctCurrentRight f).g.nH)) (i : StructFn) (x Q μ : ℝ) (ε : ℂ) :
    evalD D (Finsupp.linearCombination ℂ
        (approxTerm (Γ := (ctCurrentRight f).relabel σV σH)
          (({0} : Finset (Fin (ctCurrentRight f).g.nV)).map σV.toEmbedding))
        (disExpr th ct T ((ctCurrentRight f).relabel σV σH) i x Q μ)) ε =
      evalD D (Finsupp.linearCombination ℂ (approxTerm {0})
        (disExpr th ct T (ctCurrentRight f) i x Q μ)) ε := by
  have hD := ctCurrentRight_mem_disGraphs f
  simp only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hD
  have hj := loop_eq_of_loops_one (Γ := ctCurrentRight f) (by simp [FGraph.loops])
  have ha : ∀ (R : MomentumRouting (ctCurrentRight f)) j, R.loopCoeff 2 j = 1 ∨ R.loopCoeff 2 j = -1 :=
    fun R j => by
      have := loopCoeff_eq_pm_one R j 0 (loopCoeff_pm_ctCurrentRight f R j)
      rwa [(coeff_ctCurrentRight f R).2.2.1 j] at this
  have hvb : ∀ (k : Kin th.nf) (ρ : MomentumRouting (ctCurrentRight f)) (h : Fin (ctCurrentRight f).g.nH)
      (L : FullLoop (ctCurrentRight f)), (Term.base k ρ).vertexMom h L = lineMomentum ρ k.q h L := by
    intro k ρ h L
    simp [Term.vertexMom, Term.base, MomSub.id_apply]
  refine evalD_approx_relabel_of_handbag D ct T f (Or.inr (Or.inl rfl)) 2 0 (by simp [FGraph.loops])
    (cutReps_ctHandbags f).2.1 ha (eikCoord_ctHandbags f).2.1 (fun R j => loopCoeff_ne_zero_of_pm R j 0 (loopCoeff_pm_ctCurrentRight f R j))
    rfl (by simp (config := {decide := true})) hD.1.wf (Nat.zero_lt_succ _)
    (by simp [qSource, Fin.sum_univ_succ]) rfl (fun k R => onShellInsertion_ctCurrentRight f k R) {0} 0 1
    ?_ ?_ (fun k R j => hardPlus_target_ctCurrentRight f k R j)
    (fun k R j => by rw [plusCoeff_target_ctCurrentRight]; rcases ha R j with h | h <;> simp [h])
    hD.1 hD.2.le (isRegion_ctCurrentRight f) ?_ σV σH i x Q μ ε
  · ext h; fin_cases h <;>
      simp only [quarkAttach, Finset.mem_filter, CutGraph.attachments, Finset.mem_univ, true_and,
        Finset.mem_singleton, Finset.mem_insert] <;>
      simp [CutGraph.isQuarkLike]
  · ext h; fin_cases h <;>
      simp only [quarkAttach, Finset.mem_filter, CutGraph.attachments, Finset.mem_univ, true_and,
        Finset.mem_singleton, Finset.mem_insert] <;>
      simp [CutGraph.isQuarkLike]
  · intro k hk R R' hq0 hq0' η ε
    have hq2 : ∀ ρ : MomentumRouting (ctCurrentRight f), ρ.qCoeff 0 = 0 → ρ.qCoeff 2 = 1 := fun ρ h => by
      have := (coeff_ctCurrentRight f ρ).2.2.2
      omega
    refine integral_termEvalDAt_approx_eq k {0} 0 1 2 ⟨0, by simp [FGraph.loops]⟩ (hj · _)
      (cutReps_ctHandbags f).2.1 ha (eikCoord_ctHandbags f).2.1 (fun R j => hardPlus_target_ctCurrentRight f k R j)
      (fun R j => plusCoeff_target_ctCurrentRight f k R j) (fun R L => propMom_two_target_ctCurrentRight f k R L)
      {0, 1} (fun h => if h = 1 then -1 else 1) (fun h => if h = 1 then 1 else -1) ?_ ?_ R R'
      ((hq2 R hq0).trans (hq2 R' hq0').symm) η ε
    · intro ρ h hh
      obtain ⟨C1, Q1, C3, Q3⟩ := coeff_ctCurrentRight f ρ
      simp only [Finset.mem_insert, Finset.mem_singleton] at hh
      rcases hh with rfl | rfl <;> refine ⟨?_, ?_⟩ <;> simp [C1, C3, Q1, Q3] <;> ring
    · intro ρ ρ' L L' η d hS hcut hcutF hqc
      rw [preIntegrandD_ctCurrentRight_target f k hk ρ _ rfl, preIntegrandD_ctCurrentRight_target f k hk ρ' _ rfl]
      dsimp only
      rw [hvb, hvb, hvb, hvb, hS 0 (by simp), hS 1 (by simp), factorTerm_target_base, factorTerm_target_base,
        propMom_two_target_ctCurrentRight, propMom_two_target_ctCurrentRight, hcutF]

set_option maxHeartbeats 1000000 in
/-- **[R.15a.3.p2i.r1.h69] `T_{0}` of a labelling of the antiCtCurrentLeft handbag** ([R.15a.3.p2i.r1.h65]
with [R.15a.3.p2i.r1.h66] and the data of [R.15a.3.p2m] (mirrors of [R.15a.3.p2j.h199]–[h201])). -/
theorem evalD_approx_relabel_antiCtCurrentLeft {th : QCDTheory} (D : DimReg) (ct : CounterTerms th.nf)
    (T : TargetSubgraph th.nf) (f : Fin th.nf) (σV : Equiv.Perm (Fin (antiCtCurrentLeft f).g.nV))
    (σH : Equiv.Perm (Fin (antiCtCurrentLeft f).g.nH)) (i : StructFn) (x Q μ : ℝ) (ε : ℂ) :
    evalD D (Finsupp.linearCombination ℂ
        (approxTerm (Γ := (antiCtCurrentLeft f).relabel σV σH)
          (({0} : Finset (Fin (antiCtCurrentLeft f).g.nV)).map σV.toEmbedding))
        (disExpr th ct T ((antiCtCurrentLeft f).relabel σV σH) i x Q μ)) ε =
      evalD D (Finsupp.linearCombination ℂ (approxTerm {0})
        (disExpr th ct T (antiCtCurrentLeft f) i x Q μ)) ε := by
  have hD := antiCtCurrentLeft_mem_disGraphs f
  simp only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hD
  have hj := loop_eq_of_loops_one (Γ := antiCtCurrentLeft f) (by simp [FGraph.loops])
  have ha : ∀ (R : MomentumRouting (antiCtCurrentLeft f)) j, R.loopCoeff 2 j = 1 ∨ R.loopCoeff 2 j = -1 :=
    fun R j => by
      have := loopCoeff_eq_pm_one R j 0 (loopCoeff_pm_antiCtCurrentLeft f R j)
      rwa [(coeff_antiCtCurrentLeft f R).2.2.1 j] at this
  have hvb : ∀ (k : Kin th.nf) (ρ : MomentumRouting (antiCtCurrentLeft f)) (h : Fin (antiCtCurrentLeft f).g.nH)
      (L : FullLoop (antiCtCurrentLeft f)), (Term.base k ρ).vertexMom h L = lineMomentum ρ k.q h L := by
    intro k ρ h L
    simp [Term.vertexMom, Term.base, MomSub.id_apply]
  refine evalD_approx_relabel_of_handbag D ct T f (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) 2 0 (by simp [FGraph.loops])
    (cut_data_antiCtCurrent f).2.2.1 ha (eikCoord_antiCtHandbags f).1 (fun R j => loopCoeff_ne_zero_of_pm R j 0 (loopCoeff_pm_antiCtCurrentLeft f R j))
    rfl (by simp (config := {decide := true})) hD.1.wf (Nat.zero_lt_succ _)
    (by simp [qSource, Fin.sum_univ_succ]) rfl (fun k R => onShellInsertion_antiCtCurrentLeft f k R) {0} 0 1
    ?_ ?_ (fun k R j => hardPlus_target_antiCtCurrentLeft f k R j)
    (fun k R j => by rw [plusCoeff_target_antiCtCurrentLeft]; rcases ha R j with h | h <;> simp [h])
    hD.1 hD.2.le ((CutGraph.isRegion_dual_fields (ctCurrentLeft f) _).mpr (isRegion_ctCurrentLeft f)) ?_ σV σH i x Q μ ε
  · ext h; fin_cases h <;>
      simp only [quarkAttach, Finset.mem_filter, CutGraph.attachments, Finset.mem_univ, true_and,
        Finset.mem_singleton, Finset.mem_insert] <;>
      simp [CutGraph.isQuarkLike, FieldKind.dual]
  · ext h; fin_cases h <;>
      simp only [quarkAttach, Finset.mem_filter, CutGraph.attachments, Finset.mem_univ, true_and,
        Finset.mem_singleton, Finset.mem_insert] <;>
      simp [CutGraph.isQuarkLike, FieldKind.dual]
  · intro k hk R R' hq0 hq0' η ε
    have hq2 : ∀ ρ : MomentumRouting (antiCtCurrentLeft f), ρ.qCoeff 0 = 0 → ρ.qCoeff 2 = 1 := fun ρ h => by
      have := (coeff_antiCtCurrentLeft f ρ).2.2.2
      omega
    refine integral_termEvalDAt_approx_eq k {0} 0 1 2 ⟨0, by simp [FGraph.loops]⟩ (hj · _)
      (cut_data_antiCtCurrent f).2.2.1 ha (eikCoord_antiCtHandbags f).1 (fun R j => hardPlus_target_antiCtCurrentLeft f k R j)
      (fun R j => plusCoeff_target_antiCtCurrentLeft f k R j) (fun R L => propMom_two_target_antiCtCurrentLeft f k R L)
      {0, 1} (fun h => if h = 1 then -1 else 1) (fun h => if h = 1 then 1 else -1) ?_ ?_ R R'
      ((hq2 R hq0).trans (hq2 R' hq0').symm) η ε
    · intro ρ h hh
      obtain ⟨C1, Q1, C3, Q3⟩ := coeff_antiCtCurrentLeft f ρ
      simp only [Finset.mem_insert, Finset.mem_singleton] at hh
      rcases hh with rfl | rfl <;> refine ⟨?_, ?_⟩ <;> simp [C1, C3, Q1, Q3] <;> ring
    · intro ρ ρ' L L' η d hS hcut hcutF hqc
      rw [preIntegrandD_antiCtCurrentLeft_target f k hk ρ _ rfl, preIntegrandD_antiCtCurrentLeft_target f k hk ρ' _ rfl]
      dsimp only
      rw [hvb, hvb, hvb, hvb, hS 0 (by simp), hS 1 (by simp), factorTerm_target_base, factorTerm_target_base,
        propMom_two_target_antiCtCurrentLeft, propMom_two_target_antiCtCurrentLeft, hcutF]

set_option maxHeartbeats 1000000 in
/-- **[R.15a.3.p2i.r1.h70] `T_{0}` of a labelling of the antiCtCurrentRight handbag** ([R.15a.3.p2i.r1.h65]
with [R.15a.3.p2i.r1.h66] and the data of [R.15a.3.p2m] (mirrors of [R.15a.3.p2j.h198])). -/
theorem evalD_approx_relabel_antiCtCurrentRight {th : QCDTheory} (D : DimReg) (ct : CounterTerms th.nf)
    (T : TargetSubgraph th.nf) (f : Fin th.nf) (σV : Equiv.Perm (Fin (antiCtCurrentRight f).g.nV))
    (σH : Equiv.Perm (Fin (antiCtCurrentRight f).g.nH)) (i : StructFn) (x Q μ : ℝ) (ε : ℂ) :
    evalD D (Finsupp.linearCombination ℂ
        (approxTerm (Γ := (antiCtCurrentRight f).relabel σV σH)
          (({0} : Finset (Fin (antiCtCurrentRight f).g.nV)).map σV.toEmbedding))
        (disExpr th ct T ((antiCtCurrentRight f).relabel σV σH) i x Q μ)) ε =
      evalD D (Finsupp.linearCombination ℂ (approxTerm {0})
        (disExpr th ct T (antiCtCurrentRight f) i x Q μ)) ε := by
  have hD := antiCtCurrentRight_mem_disGraphs f
  simp only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hD
  have hj := loop_eq_of_loops_one (Γ := antiCtCurrentRight f) (by simp [FGraph.loops])
  have ha : ∀ (R : MomentumRouting (antiCtCurrentRight f)) j, R.loopCoeff 2 j = 1 ∨ R.loopCoeff 2 j = -1 :=
    fun R j => by
      have := loopCoeff_eq_pm_one R j 0 (loopCoeff_pm_antiCtCurrentRight f R j)
      rwa [(coeff_antiCtCurrentRight f R).2.2.1 j] at this
  have hvb : ∀ (k : Kin th.nf) (ρ : MomentumRouting (antiCtCurrentRight f)) (h : Fin (antiCtCurrentRight f).g.nH)
      (L : FullLoop (antiCtCurrentRight f)), (Term.base k ρ).vertexMom h L = lineMomentum ρ k.q h L := by
    intro k ρ h L
    simp [Term.vertexMom, Term.base, MomSub.id_apply]
  refine evalD_approx_relabel_of_handbag D ct T f (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))) 2 0 (by simp [FGraph.loops])
    (cut_data_antiCtCurrent f).2.2.2 ha (eikCoord_antiCtHandbags f).2.1 (fun R j => loopCoeff_ne_zero_of_pm R j 0 (loopCoeff_pm_antiCtCurrentRight f R j))
    rfl (by simp (config := {decide := true})) hD.1.wf (Nat.zero_lt_succ _)
    (by simp [qSource, Fin.sum_univ_succ]) rfl (fun k R => onShellInsertion_antiCtCurrentRight f k R) {0} 0 1
    ?_ ?_ (fun k R j => hardPlus_target_antiCtCurrentRight f k R j)
    (fun k R j => by rw [plusCoeff_target_antiCtCurrentRight]; rcases ha R j with h | h <;> simp [h])
    hD.1 hD.2.le ((CutGraph.isRegion_dual_fields (ctCurrentRight f) _).mpr (isRegion_ctCurrentRight f)) ?_ σV σH i x Q μ ε
  · ext h; fin_cases h <;>
      simp only [quarkAttach, Finset.mem_filter, CutGraph.attachments, Finset.mem_univ, true_and,
        Finset.mem_singleton, Finset.mem_insert] <;>
      simp [CutGraph.isQuarkLike, FieldKind.dual]
  · ext h; fin_cases h <;>
      simp only [quarkAttach, Finset.mem_filter, CutGraph.attachments, Finset.mem_univ, true_and,
        Finset.mem_singleton, Finset.mem_insert] <;>
      simp [CutGraph.isQuarkLike, FieldKind.dual]
  · intro k hk R R' hq0 hq0' η ε
    have hq2 : ∀ ρ : MomentumRouting (antiCtCurrentRight f), ρ.qCoeff 0 = 0 → ρ.qCoeff 2 = 1 := fun ρ h => by
      have := (coeff_antiCtCurrentRight f ρ).2.2.2
      omega
    refine integral_termEvalDAt_approx_eq k {0} 0 1 2 ⟨0, by simp [FGraph.loops]⟩ (hj · _)
      (cut_data_antiCtCurrent f).2.2.2 ha (eikCoord_antiCtHandbags f).2.1 (fun R j => hardPlus_target_antiCtCurrentRight f k R j)
      (fun R j => plusCoeff_target_antiCtCurrentRight f k R j) (fun R L => propMom_two_target_antiCtCurrentRight f k R L)
      {0, 1} (fun h => if h = 1 then -1 else 1) (fun h => if h = 1 then 1 else -1) ?_ ?_ R R'
      ((hq2 R hq0).trans (hq2 R' hq0').symm) η ε
    · intro ρ h hh
      obtain ⟨C1, Q1, C3, Q3⟩ := coeff_antiCtCurrentRight f ρ
      simp only [Finset.mem_insert, Finset.mem_singleton] at hh
      rcases hh with rfl | rfl <;> refine ⟨?_, ?_⟩ <;> simp [C1, C3, Q1, Q3] <;> ring
    · intro ρ ρ' L L' η d hS hcut hcutF hqc
      rw [preIntegrandD_antiCtCurrentRight_target f k hk ρ _ rfl, preIntegrandD_antiCtCurrentRight_target f k hk ρ' _ rfl]
      dsimp only
      rw [hvb, hvb, hvb, hvb, hS 0 (by simp), hS 1 (by simp), factorTerm_target_base, factorTerm_target_base,
        propMom_two_target_antiCtCurrentRight, propMom_two_target_antiCtCurrentRight, hcutF]


set_option maxHeartbeats 1000000 in
/-- **[R.15a.3.p2i.r1.h71] `T_{03}` of a labelling of the ctQuarkLeft handbag** ([R.15a.3.p2i.r1.h65]
with [R.15a.3.p2i.r1.h66] and the data of [R.15a.3.p2j.h181]–[h182]). -/
theorem evalD_approx_relabel_ctQuarkLeft {th : QCDTheory} (D : DimReg) (ct : CounterTerms th.nf)
    (T : TargetSubgraph th.nf) (f : Fin th.nf) (σV : Equiv.Perm (Fin (ctQuarkLeft f).g.nV))
    (σH : Equiv.Perm (Fin (ctQuarkLeft f).g.nH)) (i : StructFn) (x Q μ : ℝ) (ε : ℂ) :
    evalD D (Finsupp.linearCombination ℂ
        (approxTerm (Γ := (ctQuarkLeft f).relabel σV σH)
          (({0, 3} : Finset (Fin (ctQuarkLeft f).g.nV)).map σV.toEmbedding))
        (disExpr th ct T ((ctQuarkLeft f).relabel σV σH) i x Q μ)) ε =
      evalD D (Finsupp.linearCombination ℂ (approxTerm {0, 3})
        (disExpr th ct T (ctQuarkLeft f) i x Q μ)) ε := by
  have hD := ctQuarkLeft_mem_disGraphs f
  simp only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hD
  have hj := loop_eq_of_loops_one (Γ := ctQuarkLeft f) (by simp [FGraph.loops])
  have ha : ∀ (R : MomentumRouting (ctQuarkLeft f)) j, R.loopCoeff 2 j = 1 ∨ R.loopCoeff 2 j = -1 :=
    fun R j => by
      have := loopCoeff_eq_pm_one R j 0 (loopCoeff_pm_ctQuarkLeft f R j)
      rwa [(coeff_ctQuarkLeft f R).2.2.1 j] at this
  have hvb : ∀ (k : Kin th.nf) (ρ : MomentumRouting (ctQuarkLeft f)) (h : Fin (ctQuarkLeft f).g.nH)
      (L : FullLoop (ctQuarkLeft f)), (Term.base k ρ).vertexMom h L = lineMomentum ρ k.q h L := by
    intro k ρ h L
    simp [Term.vertexMom, Term.base, MomSub.id_apply]
  have he : ∀ (k : Kin th.nf) (ρ : MomentumRouting (ctQuarkLeft f)) (L : FullLoop (ctQuarkLeft f)),
      (pairTermLeft f k ρ).propMom 6 L = lineMomentum ρ k.q 6 L := by
    intro k ρ L
    have e2 : (pairTermLeft f k ρ).propMom 6 L = (Term.base k ρ).propMom 6 L := by
      simp only [Term.propMom, momProj, addPair, kGluonsExcept, onShellHard]
      split_ifs with hc <;> first | rfl | exact absurd hc (by simp)
    rw [e2]
    simp only [Term.propMom, Term.base, MomSub.id_apply]
  have hco : ∀ (ρ : MomentumRouting (ctQuarkLeft f)),
      (∀ j, ρ.loopCoeff 1 j = -ρ.loopCoeff 0 j) ∧ ρ.qCoeff 1 = -ρ.qCoeff 0 ∧
      (∀ j, ρ.loopCoeff 0 j = ρ.loopCoeff 2 j) ∧ ρ.qCoeff 0 = ρ.qCoeff 2 + -1 ∧
      (∀ j, ρ.loopCoeff 6 j = ρ.loopCoeff 0 j) ∧ ρ.qCoeff 6 = ρ.qCoeff 0 := fun ρ => by
    exact coeff_ctQuarkLeft f ρ
  refine evalD_approx_relabel_of_handbag D ct T f (Or.inr (Or.inr (Or.inl rfl))) 2 0 (by simp [FGraph.loops])
    (cutReps_ctHandbags f).2.2.1 ha (eikCoord_ctHandbags f).2.2.1 (fun R j => loopCoeff_ne_zero_of_pm R j 0 (loopCoeff_pm_ctQuarkLeft f R j))
    rfl (by simp (config := {decide := true})) hD.1.wf (Nat.zero_lt_succ _)
    (by simp [qSource, Fin.sum_univ_succ]) rfl (fun k R => onShellInsertion_ctQuarkLeft f k R) {0, 3} 6 1
    ?_ ?_ (fun k R j => hardPlus_pairTermLeft f k R j)
    (fun k R j => by rw [plusCoeff_pairTermLeft]; rcases ha R j with h | h <;> simp [h])
    hD.1 hD.2.le (isRegion_ctQuarkLeft_pair f) ?_ σV σH i x Q μ ε
  · ext h; fin_cases h <;>
      simp only [quarkAttach, Finset.mem_filter, CutGraph.attachments, Finset.mem_univ, true_and,
        Finset.mem_singleton, Finset.mem_insert] <;>
      simp [CutGraph.isQuarkLike, FieldKind.dual]
  · ext h; fin_cases h <;>
      simp only [quarkAttach, Finset.mem_filter, CutGraph.attachments, Finset.mem_univ, true_and,
        Finset.mem_singleton, Finset.mem_insert] <;>
      simp [CutGraph.isQuarkLike, FieldKind.dual]
  · intro k hk R R' hq0 hq0' η ε
    have hq2 : ∀ ρ : MomentumRouting (ctQuarkLeft f), ρ.qCoeff 0 = 0 → ρ.qCoeff 2 = 1 := fun ρ h => by
      have := (hco ρ).2.2.2.1
      omega
    refine integral_termEvalDAt_approx_eq k {0, 3} 6 1 2 ⟨0, by simp [FGraph.loops]⟩ (hj · _)
      (cutReps_ctHandbags f).2.2.1 ha (eikCoord_ctHandbags f).2.2.1 (fun R j => hardPlus_pairTermLeft f k R j)
      (fun R j => plusCoeff_pairTermLeft f k R j) (fun R L => propMom_two_pairTermLeft f k R L)
      {0, 1, 6} (fun h => if h = 1 ∨ h = 1 then -1 else 1)
      (fun h => if h = 1 ∨ h = 1 then 1 else -1) ?_ ?_ R R'
      ((hq2 R hq0).trans (hq2 R' hq0').symm) η ε
    · intro ρ h hh
      obtain ⟨C1, Q1, C3, Q3, C6, Q6⟩ := hco ρ
      simp only [Finset.mem_insert, Finset.mem_singleton] at hh
      rcases hh with rfl | rfl | rfl <;> refine ⟨?_, ?_⟩ <;> simp [C1, C3, Q1, Q3, C6, Q6] <;> ring
    · intro ρ ρ' L L' η d hS hcut hcutF hqc
      rw [preIntegrandD_ctQuarkLeft_pair f k hk ρ _ rfl, preIntegrandD_ctQuarkLeft_pair f k hk ρ' _ rfl]
      dsimp only
      have h6F : lineMomentum ρ (factorKin k).q 6 L = lineMomentum ρ' (factorKin k).q 6 L' := by
        refine lineMomentum_congr_q ρ ρ' k.q _ 6 6 L L' ?_ (hS 6 (by simp))
        obtain ⟨-, -, -, Q3, -, Qa⟩ := hco ρ
        obtain ⟨-, -, -, Q3', -, Qa'⟩ := hco ρ'
        rw [Qa, Qa', Q3, Q3', hqc]
      have heF : ∀ (ρ : MomentumRouting (ctQuarkLeft f)) (L : FullLoop (ctQuarkLeft f)),
          (pairTermLeft f k ρ).factorTerm.propMom 6 L = lineMomentum ρ (factorKin k).q 6 L :=
        fun ρ L => he (factorKin k) ρ L
      have hP2F : ∀ (ρ : MomentumRouting (ctQuarkLeft f)) (L : FullLoop (ctQuarkLeft f)),
          (pairTermLeft f k ρ).factorTerm.propMom 2 L =
            lineMomentum ρ (factorKin k).q 2 (fun j => ⟨(L j).plus, 0, 0⟩) :=
        fun ρ L => propMom_two_pairTermLeft f (factorKin k) ρ L
      rw [heF, heF, hvb, hvb, hvb, hvb, hS 0 (by simp), hS 1 (by simp), h6F, hP2F, hP2F, hcutF]

set_option maxHeartbeats 1000000 in
/-- **[R.15a.3.p2i.r1.h72] `T_{03}` of a labelling of the ctQuarkRight handbag** ([R.15a.3.p2i.r1.h65]
with [R.15a.3.p2i.r1.h66] and the data of [R.15a.3.p2j.h185]–[h187]). -/
theorem evalD_approx_relabel_ctQuarkRight {th : QCDTheory} (D : DimReg) (ct : CounterTerms th.nf)
    (T : TargetSubgraph th.nf) (f : Fin th.nf) (σV : Equiv.Perm (Fin (ctQuarkRight f).g.nV))
    (σH : Equiv.Perm (Fin (ctQuarkRight f).g.nH)) (i : StructFn) (x Q μ : ℝ) (ε : ℂ) :
    evalD D (Finsupp.linearCombination ℂ
        (approxTerm (Γ := (ctQuarkRight f).relabel σV σH)
          (({0, 3} : Finset (Fin (ctQuarkRight f).g.nV)).map σV.toEmbedding))
        (disExpr th ct T ((ctQuarkRight f).relabel σV σH) i x Q μ)) ε =
      evalD D (Finsupp.linearCombination ℂ (approxTerm {0, 3})
        (disExpr th ct T (ctQuarkRight f) i x Q μ)) ε := by
  have hD := ctQuarkRight_mem_disGraphs f
  simp only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hD
  have hj := loop_eq_of_loops_one (Γ := ctQuarkRight f) (by simp [FGraph.loops])
  have ha : ∀ (R : MomentumRouting (ctQuarkRight f)) j, R.loopCoeff 2 j = 1 ∨ R.loopCoeff 2 j = -1 :=
    fun R j => by
      have := loopCoeff_eq_pm_one R j 0 (loopCoeff_pm_ctQuarkRight f R j)
      rwa [(coeff_ctQuarkRight f R).2.2.1 j] at this
  have hvb : ∀ (k : Kin th.nf) (ρ : MomentumRouting (ctQuarkRight f)) (h : Fin (ctQuarkRight f).g.nH)
      (L : FullLoop (ctQuarkRight f)), (Term.base k ρ).vertexMom h L = lineMomentum ρ k.q h L := by
    intro k ρ h L
    simp [Term.vertexMom, Term.base, MomSub.id_apply]
  have he : ∀ (k : Kin th.nf) (ρ : MomentumRouting (ctQuarkRight f)) (L : FullLoop (ctQuarkRight f)),
      (pairTermRight f k ρ).propMom 4 L = lineMomentum ρ k.q 4 L := by
    intro k ρ L
    have e2 : (pairTermRight f k ρ).propMom 4 L = (Term.base k ρ).propMom 4 L := by
      simp only [Term.propMom, momProj, addPair, kGluonsExcept, onShellHard]
      split_ifs with hc <;> first | rfl | exact absurd hc (by simp)
    rw [e2]
    simp only [Term.propMom, Term.base, MomSub.id_apply]
  have hco : ∀ (ρ : MomentumRouting (ctQuarkRight f)),
      (∀ j, ρ.loopCoeff 1 j = -ρ.loopCoeff 0 j) ∧ ρ.qCoeff 1 = -ρ.qCoeff 0 ∧
      (∀ j, ρ.loopCoeff 0 j = ρ.loopCoeff 2 j) ∧ ρ.qCoeff 0 = ρ.qCoeff 2 + -1 ∧
      (∀ j, ρ.loopCoeff 4 j = ρ.loopCoeff 0 j) ∧ ρ.qCoeff 4 = ρ.qCoeff 0 := fun ρ => by
    exact coeff_ctQuarkRight f ρ
  refine evalD_approx_relabel_of_handbag D ct T f (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) 2 0 (by simp [FGraph.loops])
    (cutReps_ctHandbags f).2.2.2 ha (eikCoord_ctHandbags f).2.2.2 (fun R j => loopCoeff_ne_zero_of_pm R j 0 (loopCoeff_pm_ctQuarkRight f R j))
    rfl (by simp (config := {decide := true})) hD.1.wf (Nat.zero_lt_succ _)
    (by simp [qSource, Fin.sum_univ_succ]) rfl (fun k R => onShellInsertion_ctQuarkRight f k R) {0, 3} 0 7
    ?_ ?_ (fun k R j => hardPlus_pairTermRight f k R j)
    (fun k R j => by rw [plusCoeff_pairTermRight]; rcases ha R j with h | h <;> simp [h])
    hD.1 hD.2.le (isRegion_ctQuarkRight_pair f) ?_ σV σH i x Q μ ε
  · ext h; fin_cases h <;>
      simp only [quarkAttach, Finset.mem_filter, CutGraph.attachments, Finset.mem_univ, true_and,
        Finset.mem_singleton, Finset.mem_insert] <;>
      simp [CutGraph.isQuarkLike, FieldKind.dual]
  · ext h; fin_cases h <;>
      simp only [quarkAttach, Finset.mem_filter, CutGraph.attachments, Finset.mem_univ, true_and,
        Finset.mem_singleton, Finset.mem_insert] <;>
      simp [CutGraph.isQuarkLike, FieldKind.dual]
  · intro k hk R R' hq0 hq0' η ε
    have hq2 : ∀ ρ : MomentumRouting (ctQuarkRight f), ρ.qCoeff 0 = 0 → ρ.qCoeff 2 = 1 := fun ρ h => by
      have := (hco ρ).2.2.2.1
      omega
    refine integral_termEvalDAt_approx_eq k {0, 3} 0 7 2 ⟨0, by simp [FGraph.loops]⟩ (hj · _)
      (cutReps_ctHandbags f).2.2.2 ha (eikCoord_ctHandbags f).2.2.2 (fun R j => hardPlus_pairTermRight f k R j)
      (fun R j => plusCoeff_pairTermRight f k R j) (fun R L => propMom_two_pairTermRight f k R L)
      {0, 1, 4} (fun h => if h = 1 ∨ h = 1 then -1 else 1)
      (fun h => if h = 1 ∨ h = 1 then 1 else -1) ?_ ?_ R R'
      ((hq2 R hq0).trans (hq2 R' hq0').symm) η ε
    · intro ρ h hh
      obtain ⟨C1, Q1, C3, Q3, C6, Q6⟩ := hco ρ
      simp only [Finset.mem_insert, Finset.mem_singleton] at hh
      rcases hh with rfl | rfl | rfl <;> refine ⟨?_, ?_⟩ <;> simp [C1, C3, Q1, Q3, C6, Q6] <;> ring
    · intro ρ ρ' L L' η d hS hcut hcutF hqc
      rw [preIntegrandD_ctQuarkRight_pair f k hk ρ _ rfl, preIntegrandD_ctQuarkRight_pair f k hk ρ' _ rfl]
      dsimp only
      have h4F : lineMomentum ρ (factorKin k).q 4 L = lineMomentum ρ' (factorKin k).q 4 L' := by
        refine lineMomentum_congr_q ρ ρ' k.q _ 4 4 L L' ?_ (hS 4 (by simp))
        obtain ⟨-, -, -, Q3, -, Qa⟩ := hco ρ
        obtain ⟨-, -, -, Q3', -, Qa'⟩ := hco ρ'
        rw [Qa, Qa', Q3, Q3', hqc]
      have heF : ∀ (ρ : MomentumRouting (ctQuarkRight f)) (L : FullLoop (ctQuarkRight f)),
          (pairTermRight f k ρ).factorTerm.propMom 4 L = lineMomentum ρ (factorKin k).q 4 L :=
        fun ρ L => he (factorKin k) ρ L
      have hP2F : ∀ (ρ : MomentumRouting (ctQuarkRight f)) (L : FullLoop (ctQuarkRight f)),
          (pairTermRight f k ρ).factorTerm.propMom 2 L =
            lineMomentum ρ (factorKin k).q 2 (fun j => ⟨(L j).plus, 0, 0⟩) :=
        fun ρ L => propMom_two_pairTermRight f (factorKin k) ρ L
      rw [heF, heF, hvb, hvb, hvb, hvb, hS 0 (by simp), hS 1 (by simp), h4F, hP2F, hP2F, hcutF]

set_option maxHeartbeats 1000000 in
/-- **[R.15a.3.p2i.r1.h73] `T_{03}` of a labelling of the antiCtQuarkLeft handbag** ([R.15a.3.p2i.r1.h65]
with [R.15a.3.p2i.r1.h66] and the data of [R.15a.3.p2m] (mirrors of [R.15a.3.p2j.h181]–[h182])). -/
theorem evalD_approx_relabel_antiCtQuarkLeft {th : QCDTheory} (D : DimReg) (ct : CounterTerms th.nf)
    (T : TargetSubgraph th.nf) (f : Fin th.nf) (σV : Equiv.Perm (Fin (antiCtQuarkLeft f).g.nV))
    (σH : Equiv.Perm (Fin (antiCtQuarkLeft f).g.nH)) (i : StructFn) (x Q μ : ℝ) (ε : ℂ) :
    evalD D (Finsupp.linearCombination ℂ
        (approxTerm (Γ := (antiCtQuarkLeft f).relabel σV σH)
          (({0, 3} : Finset (Fin (antiCtQuarkLeft f).g.nV)).map σV.toEmbedding))
        (disExpr th ct T ((antiCtQuarkLeft f).relabel σV σH) i x Q μ)) ε =
      evalD D (Finsupp.linearCombination ℂ (approxTerm {0, 3})
        (disExpr th ct T (antiCtQuarkLeft f) i x Q μ)) ε := by
  have hD := antiCtQuarkLeft_mem_disGraphs f
  simp only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hD
  have hj := loop_eq_of_loops_one (Γ := antiCtQuarkLeft f) (by simp [FGraph.loops])
  have ha : ∀ (R : MomentumRouting (antiCtQuarkLeft f)) j, R.loopCoeff 2 j = 1 ∨ R.loopCoeff 2 j = -1 :=
    fun R j => by
      have := loopCoeff_eq_pm_one R j 0 (loopCoeff_pm_antiCtQuarkLeft f R j)
      rwa [(coeff_antiCtQuarkLeft f R).2.2.1 j] at this
  have hvb : ∀ (k : Kin th.nf) (ρ : MomentumRouting (antiCtQuarkLeft f)) (h : Fin (antiCtQuarkLeft f).g.nH)
      (L : FullLoop (antiCtQuarkLeft f)), (Term.base k ρ).vertexMom h L = lineMomentum ρ k.q h L := by
    intro k ρ h L
    simp [Term.vertexMom, Term.base, MomSub.id_apply]
  have he : ∀ (k : Kin th.nf) (ρ : MomentumRouting (antiCtQuarkLeft f)) (L : FullLoop (antiCtQuarkLeft f)),
      (antiPairTermLeft f k ρ).propMom 3 L = lineMomentum ρ k.q 3 L := by
    intro k ρ L
    have e2 : (antiPairTermLeft f k ρ).propMom 3 L = (Term.base k ρ).propMom 3 L := by
      simp only [Term.propMom, momProj, addPair, kGluonsExcept, onShellHard]
      split_ifs with hc <;> first | rfl | exact absurd hc (by simp)
    rw [e2]
    simp only [Term.propMom, Term.base, MomSub.id_apply]
  have hco : ∀ (ρ : MomentumRouting (antiCtQuarkLeft f)),
      (∀ j, ρ.loopCoeff 1 j = -ρ.loopCoeff 0 j) ∧ ρ.qCoeff 1 = -ρ.qCoeff 0 ∧
      (∀ j, ρ.loopCoeff 0 j = ρ.loopCoeff 2 j) ∧ ρ.qCoeff 0 = ρ.qCoeff 2 + -1 ∧
      (∀ j, ρ.loopCoeff 3 j = -ρ.loopCoeff 0 j) ∧ ρ.qCoeff 3 = -ρ.qCoeff 0 := fun ρ => by
    obtain ⟨C1, Q1, C3, Q3, C6, Q6⟩ := coeff_ctQuarkLeft f (routingOfDualFields (ctQuarkLeft f) ρ)
    exact ⟨C1, Q1, C3, Q3, fun j => (congrFun (ρ.pair_loop 6) j).trans (by simp only [Pi.neg_apply]; exact congrArg Neg.neg (C6 j)),
      (ρ.pair_q 6).trans (congrArg Neg.neg Q6)⟩
  refine evalD_approx_relabel_of_handbag D ct T f (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))) 2 0 (by simp [FGraph.loops])
    (cut_data_antiCtQuark f).2.2.1 ha (eikCoord_antiCtHandbags f).2.2.1 (fun R j => loopCoeff_ne_zero_of_pm R j 0 (loopCoeff_pm_antiCtQuarkLeft f R j))
    rfl (by simp (config := {decide := true})) hD.1.wf (Nat.zero_lt_succ _)
    (by simp [qSource, Fin.sum_univ_succ]) rfl (fun k R => onShellInsertion_antiCtQuarkLeft f k R) {0, 3} 6 1
    ?_ ?_ (fun k R j => hardPlus_antiPairTermLeft f k R j)
    (fun k R j => by rw [plusCoeff_antiPairTermLeft]; rcases ha R j with h | h <;> simp [h])
    hD.1 hD.2.le ((CutGraph.isRegion_dual_fields (ctQuarkLeft f) _).mpr (isRegion_ctQuarkLeft_pair f)) ?_ σV σH i x Q μ ε
  · ext h; fin_cases h <;>
      simp only [quarkAttach, Finset.mem_filter, CutGraph.attachments, Finset.mem_univ, true_and,
        Finset.mem_singleton, Finset.mem_insert] <;>
      simp [CutGraph.isQuarkLike, FieldKind.dual]
  · ext h; fin_cases h <;>
      simp only [quarkAttach, Finset.mem_filter, CutGraph.attachments, Finset.mem_univ, true_and,
        Finset.mem_singleton, Finset.mem_insert] <;>
      simp [CutGraph.isQuarkLike, FieldKind.dual]
  · intro k hk R R' hq0 hq0' η ε
    have hq2 : ∀ ρ : MomentumRouting (antiCtQuarkLeft f), ρ.qCoeff 0 = 0 → ρ.qCoeff 2 = 1 := fun ρ h => by
      have := (hco ρ).2.2.2.1
      omega
    refine integral_termEvalDAt_approx_eq k {0, 3} 6 1 2 ⟨0, by simp [FGraph.loops]⟩ (hj · _)
      (cut_data_antiCtQuark f).2.2.1 ha (eikCoord_antiCtHandbags f).2.2.1 (fun R j => hardPlus_antiPairTermLeft f k R j)
      (fun R j => plusCoeff_antiPairTermLeft f k R j) (fun R L => propMom_two_antiPairTermLeft f k R L)
      {0, 1, 3} (fun h => if h = 1 ∨ h = 3 then -1 else 1)
      (fun h => if h = 1 ∨ h = 3 then 1 else -1) ?_ ?_ R R'
      ((hq2 R hq0).trans (hq2 R' hq0').symm) η ε
    · intro ρ h hh
      obtain ⟨C1, Q1, C3, Q3, C6, Q6⟩ := hco ρ
      simp only [Finset.mem_insert, Finset.mem_singleton] at hh
      rcases hh with rfl | rfl | rfl <;> refine ⟨?_, ?_⟩ <;> simp [C1, C3, Q1, Q3, C6, Q6] <;> ring
    · intro ρ ρ' L L' η d hS hcut hcutF hqc
      rw [preIntegrandD_antiCtQuarkLeft_pair f k hk ρ _ rfl, preIntegrandD_antiCtQuarkLeft_pair f k hk ρ' _ rfl]
      dsimp only
      have h3F : lineMomentum ρ (factorKin k).q 3 L = lineMomentum ρ' (factorKin k).q 3 L' := by
        refine lineMomentum_congr_q ρ ρ' k.q _ 3 3 L L' ?_ (hS 3 (by simp))
        obtain ⟨-, -, -, Q3, -, Qa⟩ := hco ρ
        obtain ⟨-, -, -, Q3', -, Qa'⟩ := hco ρ'
        rw [Qa, Qa', Q3, Q3', hqc]
      have heF : ∀ (ρ : MomentumRouting (antiCtQuarkLeft f)) (L : FullLoop (antiCtQuarkLeft f)),
          (antiPairTermLeft f k ρ).factorTerm.propMom 3 L = lineMomentum ρ (factorKin k).q 3 L :=
        fun ρ L => he (factorKin k) ρ L
      have hP2F : ∀ (ρ : MomentumRouting (antiCtQuarkLeft f)) (L : FullLoop (antiCtQuarkLeft f)),
          (antiPairTermLeft f k ρ).factorTerm.propMom 2 L =
            lineMomentum ρ (factorKin k).q 2 (fun j => ⟨(L j).plus, 0, 0⟩) :=
        fun ρ L => propMom_two_antiPairTermLeft f (factorKin k) ρ L
      rw [heF, heF, hvb, hvb, hvb, hvb, hS 0 (by simp), hS 1 (by simp), h3F, hP2F, hP2F, hcutF]

set_option maxHeartbeats 1000000 in
/-- **[R.15a.3.p2i.r1.h74] `T_{03}` of a labelling of the antiCtQuarkRight handbag** ([R.15a.3.p2i.r1.h65]
with [R.15a.3.p2i.r1.h66] and the data of [R.15a.3.p2m] (mirrors of [R.15a.3.p2j.h185]–[h187])). -/
theorem evalD_approx_relabel_antiCtQuarkRight {th : QCDTheory} (D : DimReg) (ct : CounterTerms th.nf)
    (T : TargetSubgraph th.nf) (f : Fin th.nf) (σV : Equiv.Perm (Fin (antiCtQuarkRight f).g.nV))
    (σH : Equiv.Perm (Fin (antiCtQuarkRight f).g.nH)) (i : StructFn) (x Q μ : ℝ) (ε : ℂ) :
    evalD D (Finsupp.linearCombination ℂ
        (approxTerm (Γ := (antiCtQuarkRight f).relabel σV σH)
          (({0, 3} : Finset (Fin (antiCtQuarkRight f).g.nV)).map σV.toEmbedding))
        (disExpr th ct T ((antiCtQuarkRight f).relabel σV σH) i x Q μ)) ε =
      evalD D (Finsupp.linearCombination ℂ (approxTerm {0, 3})
        (disExpr th ct T (antiCtQuarkRight f) i x Q μ)) ε := by
  have hD := antiCtQuarkRight_mem_disGraphs f
  simp only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hD
  have hj := loop_eq_of_loops_one (Γ := antiCtQuarkRight f) (by simp [FGraph.loops])
  have ha : ∀ (R : MomentumRouting (antiCtQuarkRight f)) j, R.loopCoeff 2 j = 1 ∨ R.loopCoeff 2 j = -1 :=
    fun R j => by
      have := loopCoeff_eq_pm_one R j 0 (loopCoeff_pm_antiCtQuarkRight f R j)
      rwa [(coeff_antiCtQuarkRight f R).2.2.1 j] at this
  have hvb : ∀ (k : Kin th.nf) (ρ : MomentumRouting (antiCtQuarkRight f)) (h : Fin (antiCtQuarkRight f).g.nH)
      (L : FullLoop (antiCtQuarkRight f)), (Term.base k ρ).vertexMom h L = lineMomentum ρ k.q h L := by
    intro k ρ h L
    simp [Term.vertexMom, Term.base, MomSub.id_apply]
  have he : ∀ (k : Kin th.nf) (ρ : MomentumRouting (antiCtQuarkRight f)) (L : FullLoop (antiCtQuarkRight f)),
      (antiPairTermRight f k ρ).propMom 7 L = lineMomentum ρ k.q 7 L := by
    intro k ρ L
    have e2 : (antiPairTermRight f k ρ).propMom 7 L = (Term.base k ρ).propMom 7 L := by
      simp only [Term.propMom, momProj, addPair, kGluonsExcept, onShellHard]
      split_ifs with hc <;> first | rfl | exact absurd hc (by simp)
    rw [e2]
    simp only [Term.propMom, Term.base, MomSub.id_apply]
  have hco : ∀ (ρ : MomentumRouting (antiCtQuarkRight f)),
      (∀ j, ρ.loopCoeff 1 j = -ρ.loopCoeff 0 j) ∧ ρ.qCoeff 1 = -ρ.qCoeff 0 ∧
      (∀ j, ρ.loopCoeff 0 j = ρ.loopCoeff 2 j) ∧ ρ.qCoeff 0 = ρ.qCoeff 2 + -1 ∧
      (∀ j, ρ.loopCoeff 7 j = -ρ.loopCoeff 0 j) ∧ ρ.qCoeff 7 = -ρ.qCoeff 0 := fun ρ => by
    obtain ⟨C1, Q1, C3, Q3, C6, Q6⟩ := coeff_ctQuarkRight f (routingOfDualFields (ctQuarkRight f) ρ)
    exact ⟨C1, Q1, C3, Q3, fun j => (congrFun (ρ.pair_loop 4) j).trans (by simp only [Pi.neg_apply]; exact congrArg Neg.neg (C6 j)),
      (ρ.pair_q 4).trans (congrArg Neg.neg Q6)⟩
  refine evalD_approx_relabel_of_handbag D ct T f (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))) 2 0 (by simp [FGraph.loops])
    (cut_data_antiCtQuark f).2.2.2 ha (eikCoord_antiCtHandbags f).2.2.2 (fun R j => loopCoeff_ne_zero_of_pm R j 0 (loopCoeff_pm_antiCtQuarkRight f R j))
    rfl (by simp (config := {decide := true})) hD.1.wf (Nat.zero_lt_succ _)
    (by simp [qSource, Fin.sum_univ_succ]) rfl (fun k R => onShellInsertion_antiCtQuarkRight f k R) {0, 3} 0 7
    ?_ ?_ (fun k R j => hardPlus_antiPairTermRight f k R j)
    (fun k R j => by rw [plusCoeff_antiPairTermRight]; rcases ha R j with h | h <;> simp [h])
    hD.1 hD.2.le ((CutGraph.isRegion_dual_fields (ctQuarkRight f) _).mpr (isRegion_ctQuarkRight_pair f)) ?_ σV σH i x Q μ ε
  · ext h; fin_cases h <;>
      simp only [quarkAttach, Finset.mem_filter, CutGraph.attachments, Finset.mem_univ, true_and,
        Finset.mem_singleton, Finset.mem_insert] <;>
      simp [CutGraph.isQuarkLike, FieldKind.dual]
  · ext h; fin_cases h <;>
      simp only [quarkAttach, Finset.mem_filter, CutGraph.attachments, Finset.mem_univ, true_and,
        Finset.mem_singleton, Finset.mem_insert] <;>
      simp [CutGraph.isQuarkLike, FieldKind.dual]
  · intro k hk R R' hq0 hq0' η ε
    have hq2 : ∀ ρ : MomentumRouting (antiCtQuarkRight f), ρ.qCoeff 0 = 0 → ρ.qCoeff 2 = 1 := fun ρ h => by
      have := (hco ρ).2.2.2.1
      omega
    refine integral_termEvalDAt_approx_eq k {0, 3} 0 7 2 ⟨0, by simp [FGraph.loops]⟩ (hj · _)
      (cut_data_antiCtQuark f).2.2.2 ha (eikCoord_antiCtHandbags f).2.2.2 (fun R j => hardPlus_antiPairTermRight f k R j)
      (fun R j => plusCoeff_antiPairTermRight f k R j) (fun R L => propMom_two_antiPairTermRight f k R L)
      {0, 1, 7} (fun h => if h = 1 ∨ h = 7 then -1 else 1)
      (fun h => if h = 1 ∨ h = 7 then 1 else -1) ?_ ?_ R R'
      ((hq2 R hq0).trans (hq2 R' hq0').symm) η ε
    · intro ρ h hh
      obtain ⟨C1, Q1, C3, Q3, C6, Q6⟩ := hco ρ
      simp only [Finset.mem_insert, Finset.mem_singleton] at hh
      rcases hh with rfl | rfl | rfl <;> refine ⟨?_, ?_⟩ <;> simp [C1, C3, Q1, Q3, C6, Q6] <;> ring
    · intro ρ ρ' L L' η d hS hcut hcutF hqc
      rw [preIntegrandD_antiCtQuarkRight_pair f k hk ρ _ rfl, preIntegrandD_antiCtQuarkRight_pair f k hk ρ' _ rfl]
      dsimp only
      have h7F : lineMomentum ρ (factorKin k).q 7 L = lineMomentum ρ' (factorKin k).q 7 L' := by
        refine lineMomentum_congr_q ρ ρ' k.q _ 7 7 L L' ?_ (hS 7 (by simp))
        obtain ⟨-, -, -, Q3, -, Qa⟩ := hco ρ
        obtain ⟨-, -, -, Q3', -, Qa'⟩ := hco ρ'
        rw [Qa, Qa', Q3, Q3', hqc]
      have heF : ∀ (ρ : MomentumRouting (antiCtQuarkRight f)) (L : FullLoop (antiCtQuarkRight f)),
          (antiPairTermRight f k ρ).factorTerm.propMom 7 L = lineMomentum ρ (factorKin k).q 7 L :=
        fun ρ L => he (factorKin k) ρ L
      have hP2F : ∀ (ρ : MomentumRouting (antiCtQuarkRight f)) (L : FullLoop (antiCtQuarkRight f)),
          (antiPairTermRight f k ρ).factorTerm.propMom 2 L =
            lineMomentum ρ (factorKin k).q 2 (fun j => ⟨(L j).plus, 0, 0⟩) :=
        fun ρ L => propMom_two_antiPairTermRight f (factorKin k) ρ L
      rw [heF, heF, hvb, hvb, hvb, hvb, hS 0 (by simp), hS 1 (by simp), h7F, hP2F, hP2F, hcutF]

end DISFact.CtGraphs
