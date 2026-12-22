import DISFact.Assembly.CtHandbagRelabelRouting
import DISFact.Assembly.UVCatEarsFreeLoop

/-!
# Several-chain pre-integrand under relabelling ([R.15a.3.E.h2p1]–[R.15a.3.E.h2p8])

The counterterm cat's ears have two open quark chains through the target, so their
pre-integrand [GE.E26] is the several-chain pre-integrand [GE.E26b]. Without gluon half-edges its
chain matrices, chain entries and photon counts transport along a relabelling; with the chains,
the colour factor, the target factor and the closed-loop count transported, so does [GE.E26]
(the `hpre` input of [R.15a.3.E.h2o13], [R.15a.3.E.h2o17]).
-/

namespace DISFact.GE

variable {nf : ℕ} {Γ : CutGraph nf}
  {σV : Equiv.Perm (Fin Γ.g.nV)} {σH : Equiv.Perm (Fin Γ.g.nH)}

/-- **[R.15a.3.E.h2p1]** Without gluon half-edges the several-chain matrix [GE.E24q] has no gluon
sections. -/
theorem chainMatMD_eq_of_noGluon (t : Term Γ) (H : HardSplit Γ) (η : ℝ) (d : ℂ)
    (pm : PhotonMode) (hs : List (Fin Γ.g.nH)) (μT : Fin Γ.g.nH → Fin 4) (ρ : Option (Fin 4))
    (hg : ∀ h, Γ.g.field h ≠ .gluon) :
    chainMatMD t H η d pm hs μT ρ = flatMatD H d (match ρ with
      | none => chainLineD t H η pm hs []
      | some r => photonSubst Γ.g.nH r (chainLineD t H η pm hs [])) := by
  cases ρ <;> simp [chainMatMD, chainGluonReps, innerGluonReps, tgtGluonReps, gluonReps_eq_nil hg]

/-- **[R.15a.3.E.h2p2]** Without gluon half-edges, the several-chain matrix [GE.E24q] of a
relabelled base term along a transported chain is that of the pulled-back routing. -/
theorem chainMatMD_base_unrelabel_of_noGluon (k : Kin nf) (R : MomentumRouting (Γ.relabel σV σH))
    (H : HardSplit (Γ.relabel σV σH)) (η : ℝ) (d : ℂ) (pm : PhotonMode)
    (hs : List (Fin Γ.g.nH)) (μT : Fin Γ.g.nH → Fin 4) (μT' : Fin Γ.g.nH → Fin 4)
    (ρ : Option (Fin 4)) (hg : ∀ h, Γ.g.field h ≠ .gluon) :
    chainMatMD (Term.base k R) H η d pm (hs.map σH) μT ρ =
      chainMatMD (Term.base k R.unrelabel) ⟨H.dir, H.loops, H.lsq, H.extra⟩ η d pm hs μT' ρ := by
  refine (chainMatMD_eq_of_noGluon (Term.base k R) H η d pm (hs.map σH) μT ρ
      (fun h => hg (σH.symm h) : ∀ h, (Γ.relabel σV σH).g.field h ≠ .gluon)).trans
    (Eq.trans ?_ (chainMatMD_eq_of_noGluon (Term.base k R.unrelabel)
      ⟨H.dir, H.loops, H.lsq, H.extra⟩ η d pm hs μT' ρ hg).symm)
  simp only [chainLineD]
  erw [chainElemsD_nil_unrelabel]
  cases ρ <;> rfl

/-- **[R.15a.3.E.h2p3]** The chain entry [GE.E24r] at the transported assignment along a
transported chain is unchanged. -/
theorem chainEntryD_unrelabel (M : Matrix (Fin 4) (Fin 4) ℂ) (σ : Assign Γ)
    (hs : List (Fin Γ.g.nH)) :
    chainEntryD M (fun h => σ (σH.symm h) : Assign (Γ.relabel σV σH)) (hs.map σH) =
      chainEntryD M σ hs := by
  unfold chainEntryD
  erw [List.head?_map, List.getLast?_map]
  cases hs.head? with
  | none => rfl
  | some h0 =>
  cases hs.getLast? with
  | none => rfl
  | some hk =>
  have e1 := spin4_unrelabel (σV := σV) (σH := σH) σ (Γ.g.pair hk)
  have e2 := spin4_unrelabel (σV := σV) (σH := σH) σ h0
  rw [← relabel_pair] at e1
  exact congrArg₂ (fun a b => M a b) e1 e2

/-- **[R.15a.3.E.h2p4]** The photon count [GE.E24s] of a transported chain is unchanged. -/
theorem photonCount_unrelabel (hs : List (Fin Γ.g.nH)) :
    photonCount (Γ := Γ.relabel σV σH) (hs.map σH) = photonCount (Γ := Γ) hs := by
  unfold photonCount
  cases hs with
  | nil => rfl
  | cons a l =>
  change (List.filter _ (l.map σH)).length = _
  erw [List.filter_map, List.length_map]
  congr 2
  funext h
  change (match (Γ.relabel σV σH).g.kind ((Γ.relabel σV σH).g.vtx (σH h)) with
    | .current _ => true | .ctCurrent _ _ => true | _ => false) = _
  rw [relabel_vtx, relabel_kind]
  rfl

/-- **[R.15a.3.E.h2p5b]** `List.any` is invariant under permutation. -/
theorem perm_any_eq {α : Type*} {l l' : List α} (hp : l.Perm l') (p : α → Bool) :
    l.any p = l'.any p := by
  rw [List.any_eq, List.any_eq]
  simp only [hp.mem_iff]

/-- **[R.15a.3.E.h2p5a]** Congruence for the several-chain amplitude [GE.E24t]: equal
kinematics, equal products of chain entries for each photon mode and slot, equal photon-count
tests. -/
theorem multiChainAmpD_congr {Γ₁ Γ₂ : CutGraph nf} (t₁ : Term Γ₁) (t₂ : Term Γ₂)
    (H₁ : HardSplit Γ₁) (H₂ : HardSplit Γ₂) (η : ℝ) (d : ℂ)
    (hss₁ : List (List (Fin Γ₁.g.nH))) (hss₂ : List (List (Fin Γ₂.g.nH)))
    (σ₁ : Assign Γ₁) (σ₂ : Assign Γ₂) (hk : t₁.kin = t₂.kin)
    (hE : ∀ pm ρ, (hss₁.map fun hs => chainEntryD (chainMatMD t₁ H₁ η d pm hs
        (fun h => spin4 (Γ₁.g.field h) (σ₁ h).1) ρ) σ₁ hs).prod =
      (hss₂.map fun hs => chainEntryD (chainMatMD t₂ H₂ η d pm hs
        (fun h => spin4 (Γ₂.g.field h) (σ₂ h).1) ρ) σ₂ hs).prod)
    (hP : (hss₁.any fun hs => decide (2 ≤ photonCount (Γ := Γ₁) hs)) =
      hss₂.any fun hs => decide (2 ≤ photonCount (Γ := Γ₂) hs)) :
    multiChainAmpD t₁ H₁ η d hss₁ σ₁ = multiChainAmpD t₂ H₂ η d hss₂ σ₂ := by
  unfold multiChainAmpD
  simp only [hk, hE, hP]

/-- **[R.15a.3.E.h2p5]** Without gluon half-edges, the several-chain amplitude [GE.E24t] of a
relabelled base term at transported chains and assignment is that of the pulled-back routing. -/
theorem multiChainAmpD_base_unrelabel_of_noGluon (k : Kin nf)
    (R : MomentumRouting (Γ.relabel σV σH)) (H : HardSplit (Γ.relabel σV σH)) (η : ℝ) (d : ℂ)
    (hss : List (List (Fin Γ.g.nH))) (hss₁ : List (List (Fin (Γ.relabel σV σH).g.nH)))
    (hp : hss₁.Perm (hss.map (List.map σH))) (σ : Assign Γ) (hg : ∀ h, Γ.g.field h ≠ .gluon) :
    multiChainAmpD (Term.base k R) H η d hss₁
        (fun h => σ (σH.symm h) : Assign (Γ.relabel σV σH)) =
      multiChainAmpD (Term.base k R.unrelabel) ⟨H.dir, H.loops, H.lsq, H.extra⟩ η d hss σ := by
  refine multiChainAmpD_congr _ _ _ _ _ _ _ _ _ _ rfl (fun pm ρ => ?_) ?_
  · refine ((hp.map _).prod_eq).trans ?_
    erw [List.map_map]
    congr 1
    refine List.map_congr_left fun hs _ => ?_
    simp only [Function.comp_apply]
    refine (congrArg (fun M => chainEntryD M (fun h => σ (σH.symm h) : Assign (Γ.relabel σV σH))
      (hs.map σH)) (chainMatMD_base_unrelabel_of_noGluon k R H η d pm hs _
        (fun h => spin4 (Γ.g.field h) (σ h).1) ρ hg)).trans ?_
    exact chainEntryD_unrelabel _ σ hs
  · refine (perm_any_eq hp _).trans ?_
    erw [List.any_map]
    congr 1
    funext hs
    simp only [Function.comp_apply]
    erw [photonCount_unrelabel]

/-- **[R.15a.3.E.h2p6]** The pre-integrand [GE.E26] of a relabelled base term with several open
chains (no single open chain [GE.E24], no gluon half-edges, unique target) equals that of the
pulled-back routing once the chains (up to order), the colour factor [GE.E25], the target factor
and the closed-loop count transport. -/
theorem preIntegrandD_unrelabel_multiChain (k : Kin nf) (hk : k.pdf = none)
    (R : MomentumRouting (Γ.relabel σV σH)) (H : HardSplit (Γ.relabel σV σH)) (η : ℝ) (d : ℂ)
    {vT : Fin Γ.g.nV} {hss : List (List (Fin Γ.g.nH))}
    {hss₁ : List (List (Fin (Γ.relabel σV σH).g.nH))} (hp : hss₁.Perm (hss.map (List.map σH)))
    (ht : ∀ v, Γ.g.kind v = .target ↔ v = vT)
    (ho : openChain (Term.base k R) = none) (ho' : openChain (Term.base k R.unrelabel) = none)
    (hm : openChains (Term.base k R) = some hss₁)
    (hm' : openChains (Term.base k R.unrelabel) = some hss)
    (hg : ∀ h, Γ.g.field h ≠ .gluon)
    (hz : closedFermionLoops (Γ := Γ.relabel σV σH) = closedFermionLoops (Γ := Γ))
    (hcol : ∀ σ : Assign Γ, colorFactorD (Term.base k R)
        (fun h => σ (σH.symm h) : Assign (Γ.relabel σV σH)) =
      colorFactorD (Term.base k R.unrelabel) σ)
    (htgt : ∀ σ : Assign Γ, targetFactor (Term.base k R)
        (fun h => σ (σH.symm h) : Assign (Γ.relabel σV σH)) H.loops (σV vT) =
      targetFactor (Term.base k R.unrelabel) σ H.loops vT) :
    preIntegrandD (Term.base k R) H η d =
      preIntegrandD (Term.base k R.unrelabel) ⟨H.dir, H.loops, H.lsq, H.extra⟩ η d := by
  have hf1 := findTarget_relabel (σV := σV) (σH := σH) ht
  have hf2 : ((List.finRange Γ.g.nV).find? fun v => Γ.g.kind v == .target) = some vT :=
    find?_eq_some_of_unique (List.mem_finRange _) (by simp [(ht vT).2 rfl])
      (fun v _ hv => (ht v).1 (by simpa using hv))
  have hp1 : (Term.base k R).kin.pdf.isSome = false := by simp [Term.base, hk]
  have hp2 : (Term.base k R.unrelabel).kin.pdf.isSome = false := by simp [Term.base, hk]
  unfold preIntegrandD
  simp only [hp1, hp2, Bool.false_eq_true, ↓reduceIte]
  rw [ho, ho', hf1, hf2]
  dsimp only
  unfold preIntegrandMCD
  rw [hm, hm', hf1, hf2]
  dsimp only
  rw [hz, sum_assign_unrelabel]
  refine congrArg₂ (· * ·) rfl (Finset.sum_congr rfl fun σ _ => ?_)
  simp only [Term.factorTerm_base]
  rw [hcol σ, htgt σ]
  exact congrArg (fun x => _ * x)
    (multiChainAmpD_base_unrelabel_of_noGluon k R H η d hss hss₁ hp σ hg)

private theorem filter_perm_map' {α β : Type*} {l : List α} {l' : List β}
    {e : α → β} {p : α → Bool} {p' : β → Bool} (hl : l'.Perm (l.map e))
    (hp : ∀ a, p' (e a) = p a) : (l'.filter p').Perm ((l.filter p).map e) := by
  refine (hl.filter p').trans ?_
  rw [List.filter_map]
  exact (List.Perm.of_eq (congrArg (List.map e) (List.filter_congr fun a _ => hp a)))

/-- **[R.15a.3.E.h2p7]** No single open chain [GE.E24] when the target does not have exactly two
quark-like legs (the cat's ears have four). -/
theorem openChain_eq_none_of_legs (t : Term Γ) {vT : Fin Γ.g.nV}
    (hf : ((List.finRange Γ.g.nV).find? fun v => Γ.g.kind v == .target) = some vT)
    (hl : ((hList Γ vT).filter fun h =>
      match Γ.g.field h with | .quark _ | .antiquark _ => true | _ => false).length ≠ 2) :
    openChain t = none := by
  unfold openChain
  rw [hf]
  dsimp only
  split
  · rfl
  · simp only [Bool.and_eq_true, beq_iff_eq, ite_eq_right_iff, reduceCtorEq, imp_false]
    intro h
    exact absurd h.1.1.1.1.1 hl

/-- **[R.15a.3.E.h2p8]** [R.15a.3.E.h2p7] in every labelling: with a unique target, the count of
quark-like target legs is relabelling invariant. -/
theorem openChain_relabel_eq_none_of_legs (t : Term (Γ.relabel σV σH)) {vT : Fin Γ.g.nV}
    (ht : ∀ v, Γ.g.kind v = .target ↔ v = vT)
    (hl : ((hList Γ vT).filter fun h =>
      match Γ.g.field h with | .quark _ | .antiquark _ => true | _ => false).length ≠ 2) :
    openChain t = none := by
  refine openChain_eq_none_of_legs t (findTarget_relabel ht) ?_
  have hlen := (filter_perm_map' (hList_relabel_perm Γ σV σH vT)
    (p := fun h => match Γ.g.field h with | .quark _ | .antiquark _ => true | _ => false)
    (p' := fun h => match (Γ.relabel σV σH).g.field h with
      | .quark _ | .antiquark _ => true | _ => false)
    (fun h => by erw [relabel_field])).length_eq
  erw [List.length_map] at hlen
  rw [hlen]
  exact hl

end DISFact.GE
