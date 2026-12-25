import DISFact.Assembly.CtHandbagRelabelRouting
import DISFact.Assembly.UVCatEarsFreeLoop
import DISFact.Graphs.FermionOrder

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

/-- **[R.15a.3.E.h2p9a]** `findField` at a relabelled vertex with at most one half-edge of the
species (as main's [R.15a.3.p2i.h10], which is private). -/
theorem findField_unrelabel_of_le (v : Fin Γ.g.nV) (f : FieldKind nf)
    (hu : ((hList Γ v).filter fun h => Γ.g.field h = f).length ≤ 1) :
    findField (Γ.relabel σV σH) (σV v) f 0 = (findField Γ v f 0).map σH := by
  have h := filter_perm_map' (hList_relabel_perm Γ σV σH v)
    (p := fun h => decide (Γ.g.field h = f))
    (p' := fun h => decide ((Γ.relabel σV σH).g.field h = f))
    (fun a => by erw [relabel_field])
  unfold findField
  cases he : (hList Γ v).filter (fun h => decide (Γ.g.field h = f)) with
  | nil =>
    rw [he] at h
    rw [List.Perm.eq_nil h]
    rfl
  | cons a l =>
    cases l with
    | nil =>
      rw [he] at h
      rw [List.perm_singleton.mp h]
      rfl
    | cons b l =>
      rw [he] at hu
      simp at hu

/-- **[R.15a.3.E.h2p9b]** The next quark line transports when the quark slots are unique at the
non-target vertices (the walk stops at the target). -/
theorem nextQuark_unrelabel_of_nt
    (hu : ∀ v, Γ.g.kind v ≠ .target → ∀ f,
      ((hList Γ v).filter fun h => Γ.g.field h = .quark f).length ≤ 1)
    (a : Fin Γ.g.nH) :
    nextQuark (Γ := Γ.relabel σV σH) (σH a) = (nextQuark a).map σH := by
  unfold nextQuark
  dsimp only
  erw [relabel_pair, relabel_vtx, relabel_kind, relabel_field]
  split
  · rfl
  · rename_i hT
    cases Γ.g.field a with
    | quark f => exact findField_unrelabel_of_le _ _ (hu _ hT f)
    | _ => rfl

/-- **[R.15a.3.E.h2p9c]** [R.15a.3.E.h2p9b] along the walk [GE.E12a]. -/
theorem walkQuark_unrelabel_of_nt
    (hu : ∀ v, Γ.g.kind v ≠ .target → ∀ f,
      ((hList Γ v).filter fun h => Γ.g.field h = .quark f).length ≤ 1)
    (n : ℕ) (a : Fin Γ.g.nH) :
    walkQuark (Γ := Γ.relabel σV σH) n (σH a) = (walkQuark n a).map σH := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    simp only [walkQuark, nextQuark_unrelabel_of_nt hu]
    cases nextQuark a with
    | none => rfl
    | some b => exact congrArg (List.cons (σH b)) (ih b)

/-- **[R.15a.3.E.h2y13aa]** A condition symmetric under `pair` holds on the representatives
[GE.E24o] of the inner gluon lines iff it holds on all their half-edges. -/
theorem all_innerGluonReps_iff (hg : ∀ h, Γ.g.field h = .gluon → Γ.g.field (Γ.g.pair h) = .gluon)
    (P : Fin Γ.g.nH → Bool) (hP : ∀ h, P (Γ.g.pair h) = P h) :
    (innerGluonReps (Γ := Γ)).all P = true ↔ ∀ h, Γ.g.field h = .gluon → Γ.g.pair h ≠ h →
      Γ.g.kind (Γ.g.vtx h) ≠ .target → Γ.g.kind (Γ.g.vtx (Γ.g.pair h)) ≠ .target →
        P h = true := by
  have hm : ∀ h, h ∈ innerGluonReps (Γ := Γ) ↔ h < Γ.g.pair h ∧ Γ.g.field h = .gluon ∧
      Γ.g.kind (Γ.g.vtx h) ≠ .target ∧ Γ.g.kind (Γ.g.vtx (Γ.g.pair h)) ≠ .target := by
    intro h
    simp [innerGluonReps, gluonReps, and_assoc]
    tauto
  rw [List.all_eq_true]
  refine ⟨fun H h h1 h2 h3 h4 => ?_, fun H h hh => ?_⟩
  · rcases lt_or_gt_of_ne h2 with hl | hl
    · rw [← hP]
      exact H _ ((hm _).2 ⟨by rw [Γ.g.pair_invol]; exact hl, hg h h1, h4,
        by rw [Γ.g.pair_invol]; exact h3⟩)
    · exact H _ ((hm _).2 ⟨hl, h1, h3, h4⟩)
  · obtain ⟨h1, h2, h3, h4⟩ := (hm h).1 hh
    exact H h h2 h1.ne' h3 h4

/-- **[R.15a.3.E.h2y13aa]** [R.15a.3.E.h2p9] with gluons: if gluon half-edges pair with gluon
half-edges and there is at most one quark slot of each
flavour at every non-target vertex, the open chains [GE.E24n] of a relabelled base term are, up to order,
the half-edge images of those at the pulled-back routing. -/
theorem openChains_unrelabel_of_gluonPair (k : Kin nf) (R : MomentumRouting (Γ.relabel σV σH))
    {vT : Fin Γ.g.nV} {hss : List (List (Fin Γ.g.nH))}
    (ht : ∀ v, Γ.g.kind v = .target ↔ v = vT)
    (hu : ∀ v, Γ.g.kind v ≠ .target → ∀ f,
      ((hList Γ v).filter fun h => Γ.g.field h = .quark f).length ≤ 1)
    (hg : ∀ h, Γ.g.field h = .gluon → Γ.g.field (Γ.g.pair h) = .gluon)
    (ho : openChains (Term.base k R.unrelabel) = some hss) :
    ∃ hss₁, openChains (Term.base k R) = some hss₁ ∧ hss₁.Perm (hss.map (List.map σH)) := by
  have ht₀ : ((List.finRange Γ.g.nV).find? fun v => Γ.g.kind v == .target) = some vT :=
    find?_eq_some_of_unique (List.mem_finRange _) (by simp [(ht vT).2 rfl])
      (fun v _ hv => (ht v).1 (by simpa using hv))
  let isQuark {G : CutGraph nf} (h : Fin G.g.nH) : Bool :=
    match G.g.field h with | .quark _ => true | _ => false
  let isQuarkLeg {G : CutGraph nf} (h : Fin G.g.nH) : Bool :=
    match G.g.field h with | .quark _ | .antiquark _ => true | _ => false
  let validLeg {G : CutGraph nf} (h : Fin G.g.nH) : Bool :=
    match G.g.field h with
    | .quark _ | .antiquark _ => true
    | .gluon => !(G.g.kind (G.g.vtx (G.g.pair h)) == .target)
    | _ => false
  let endsAtTarget {G : CutGraph nf} (hs : List (Fin G.g.nH)) : Bool :=
    match hs.getLast? with
    | some hk => G.g.kind (G.g.vtx (G.g.pair hk)) == .target
    | none => false
  let onC {G : CutGraph nf} (hs : List (Fin G.g.nH)) (v : Fin G.g.nV) : Bool :=
    hs.tail.any fun h => G.g.vtx h == v
  let okKind {G : CutGraph nf} (v : Fin G.g.nV) : Bool :=
    match G.g.kind v with
    | .qqg _ | .current _ | .ctQuark _ _ | .ctCurrent _ _ => true
    | _ => false
  let guard (G : CutGraph nf) (v : Fin G.g.nV) (starts : List (Fin G.g.nH))
      (cs : List (List (Fin G.g.nH))) : Bool :=
    (!starts.isEmpty && ((hList G v).filter fun h => isQuarkLeg h).length == 2 * starts.length &&
        (hList G v).all fun h => validLeg h) && true &&
      k.pdf.isNone && cs.all (fun hs => endsAtTarget hs) &&
      (innerGluonReps (Γ := G)).all (fun h =>
        cs.any fun hs => onC hs (G.g.vtx h) && onC hs (G.g.vtx (G.g.pair h))) &&
      (List.finRange G.g.nV).all (fun v =>
        G.g.kind v == .target || (cs.any (fun hs => onC hs v) && okKind v))
  let starts₀ := (hList Γ vT).filter fun h => isQuark h
  let hss₀ := starts₀.map fun h0 => h0 :: walkQuark Γ.g.nH h0
  let starts₁ := (hList (Γ.relabel σV σH) (σV vT)).filter fun h => isQuark h
  let hss₁ := starts₁.map fun h0 => h0 :: walkQuark (Γ := Γ.relabel σV σH)
    (Γ.relabel σV σH).g.nH h0
  have hst : starts₁.Perm (starts₀.map σH) :=
    filter_perm_map' (hList_relabel_perm Γ σV σH vT) (fun h => by
      change isQuark (G := Γ.relabel σV σH) (σH h) = isQuark (G := Γ) h
      dsimp only [isQuark]
      erw [relabel_field])
  have hP : hss₁.Perm (hss₀.map (List.map σH)) := by
    refine (hst.map _).trans (List.Perm.of_eq ?_)
    erw [List.map_map, List.map_map]
    refine List.map_congr_left fun a _ => ?_
    exact congrArg (List.cons (σH a)) (walkQuark_unrelabel_of_nt hu _ a)
  have hie : ∀ {α : Type} (l : List α), l.isEmpty = (l.length == 0) := fun l => by
    cases l <;> rfl
  have hlen0 : starts₁.length = starts₀.length := by
    rw [hst.length_eq]; erw [List.length_map]
  have hlen : ((hList (Γ.relabel σV σH) (σV vT)).filter fun h => isQuarkLeg h).length =
      ((hList Γ vT).filter fun h => isQuarkLeg h).length := by
    have h := (filter_perm_map' (hList_relabel_perm Γ σV σH vT)
      (p := fun h => isQuarkLeg (G := Γ) h)
      (p' := fun h => isQuarkLeg (G := Γ.relabel σV σH) h) (fun h => by
        change isQuarkLeg (G := Γ.relabel σV σH) (σH h) = isQuarkLeg (G := Γ) h
        dsimp only [isQuarkLeg]
        erw [relabel_field])).length_eq
    erw [List.length_map] at h
    exact h
  have hlegs : ((hList (Γ.relabel σV σH) (σV vT)).all fun h => validLeg h) =
      (hList Γ vT).all fun h => validLeg h := by
    refine ((hList_relabel_perm Γ σV σH vT).all_eq).trans ?_
    erw [List.all_map]
    apply List.all_congr rfl
    intros
    change validLeg (G := Γ.relabel σV σH) (σH _) = validLeg (G := Γ) _
    dsimp only [validLeg]
    erw [relabel_field, relabel_pair, relabel_vtx, relabel_kind]
  have hend : (hss₁.all fun hs => endsAtTarget hs) = hss₀.all fun hs => endsAtTarget hs := by
    refine hP.all_eq.trans ?_
    erw [List.all_map]
    apply List.all_congr rfl
    intro hs
    change endsAtTarget (G := Γ.relabel σV σH) (hs.map σH) = endsAtTarget (G := Γ) hs
    dsimp only [endsAtTarget]
    erw [List.getLast?_map]
    cases hs.getLast? with
    | none => rfl
    | some h =>
      dsimp only [Option.map]
      erw [relabel_pair, relabel_vtx, relabel_kind]
  have hon : ∀ (hs : List (Fin Γ.g.nH)) (v : Fin Γ.g.nV),
      onC (G := Γ.relabel σV σH) (hs.map σH) (σV v) = onC (G := Γ) hs v := by
    intro hs v
    dsimp only [onC]
    erw [← List.map_tail, List.any_map]
    apply List.any_congr rfl
    intro h
    change ((Γ.relabel σV σH).g.vtx (σH h) == σV v) = (Γ.g.vtx h == v)
    erw [relabel_vtx]
    apply Bool.eq_iff_iff.mpr
    erw [beq_iff_eq, beq_iff_eq]
    exact σV.injective.eq_iff
  have hin : (innerGluonReps (Γ := Γ.relabel σV σH)).all (fun h =>
        hss₁.any fun hs => onC hs ((Γ.relabel σV σH).g.vtx h) &&
          onC hs ((Γ.relabel σV σH).g.vtx ((Γ.relabel σV σH).g.pair h))) =
      (innerGluonReps (Γ := Γ)).all (fun h =>
        hss₀.any fun hs => onC hs (Γ.g.vtx h) && onC hs (Γ.g.vtx (Γ.g.pair h))) := by
    apply Bool.eq_iff_iff.mpr
    rw [all_innerGluonReps_iff (Γ := Γ.relabel σV σH) (fun h h' => by
        obtain ⟨a, rfl⟩ := σH.surjective h
        erw [relabel_field] at h'
        erw [relabel_pair, relabel_field]
        exact hg a h') _ (fun h => by
        rw [(Γ.relabel σV σH).g.pair_invol]
        exact congrArg (List.any hss₁) (funext fun _ => Bool.and_comm _ _)),
      all_innerGluonReps_iff hg _ (fun h => by
        rw [Γ.g.pair_invol]
        exact congrArg (List.any hss₀) (funext fun _ => Bool.and_comm _ _))]
    have key : ∀ a, (hss₁.any fun hs => onC hs ((Γ.relabel σV σH).g.vtx (σH a)) &&
          onC hs ((Γ.relabel σV σH).g.vtx ((Γ.relabel σV σH).g.pair (σH a)))) =
        hss₀.any fun hs => onC hs (Γ.g.vtx a) && onC hs (Γ.g.vtx (Γ.g.pair a)) := by
      intro a
      rw [perm_any_eq hP]
      erw [relabel_pair, relabel_vtx, relabel_vtx, List.any_map]
      apply List.any_congr rfl
      intro hs
      exact congrArg₂ (· && ·) (hon hs _) (hon hs _)
    refine ⟨fun h a h1 h2 h3 h4 => ?_, fun h b h1 h2 h3 h4 => ?_⟩
    · rw [← key a]
      refine h (σH a) ?_ ?_ ?_ ?_
      · erw [relabel_field]; exact h1
      · erw [relabel_pair]; exact fun e => h2 (σH.injective e)
      · erw [relabel_vtx, relabel_kind]; exact h3
      · erw [relabel_pair, relabel_vtx, relabel_kind]; exact h4
    · obtain ⟨a, rfl⟩ := σH.surjective b
      rw [key a]
      erw [relabel_field] at h1
      erw [relabel_pair] at h2
      erw [relabel_vtx, relabel_kind] at h3
      erw [relabel_pair, relabel_vtx, relabel_kind] at h4
      exact h a h1 (fun e => h2 (congrArg σH e)) h3 h4
  have hvp : ∀ v, ((Γ.relabel σV σH).g.kind (σV v) == .target ||
        ((hss₁.any fun hs => onC hs (σV v)) && okKind (G := Γ.relabel σV σH) (σV v))) =
      (Γ.g.kind v == .target || ((hss₀.any fun hs => onC hs v) && okKind (G := Γ) v)) := by
    intro v
    have hany : ((hss₀.map (List.map σH)).any fun hs => onC (G := Γ.relabel σV σH) hs (σV v)) =
        hss₀.any fun hs => onC hs v := by
      rw [List.any_map]
      apply List.any_congr rfl
      intros
      exact hon _ v
    rw [perm_any_eq hP]
    erw [hany]
    dsimp only [okKind]
    erw [relabel_kind]
  have hcov : ((List.finRange (Γ.relabel σV σH).g.nV).all fun v =>
        (Γ.relabel σV σH).g.kind v == .target || ((hss₁.any fun hs => onC hs v) && okKind v)) =
      (List.finRange Γ.g.nV).all fun v =>
        Γ.g.kind v == .target || ((hss₀.any fun hs => onC hs v) && okKind v) := by
    apply Bool.eq_iff_iff.mpr
    simp only [List.all_eq_true, List.mem_finRange, true_implies]
    exact ⟨fun h v => hvp v ▸ h (σV v), fun h v => by
      obtain ⟨w, rfl⟩ := σV.surjective v
      rw [hvp]; exact h w⟩
  have hguard : guard (Γ.relabel σV σH) (σV vT) starts₁ hss₁ = guard Γ vT starts₀ hss₀ := by
    dsimp only [guard]
    rw [hie starts₁, hie starts₀, hlen0, hlen, hlegs, hend, hin, hcov]
  unfold openChains at ho ⊢
  rw [ht₀] at ho
  rw [findTarget_relabel ht]
  change (if guard Γ vT starts₀ hss₀ = true then some hss₀ else none) = some hss at ho
  change ∃ hss', (if guard (Γ.relabel σV σH) (σV vT) starts₁ hss₁ = true then some hss₁ else none)
    = some hss' ∧ _
  rw [hguard]
  split_ifs at ho with hC
  obtain rfl := Option.some.inj ho
  exact ⟨hss₁, ite_eq_left hC, hP⟩

/-- **[R.15a.3.E.h2p9]** Without gluon half-edges and with at most one quark slot of each
flavour at every non-target vertex, the open chains [GE.E24n] of a relabelled base term are, up to order,
the half-edge images of those at the pulled-back routing. -/
theorem openChains_unrelabel (k : Kin nf) (R : MomentumRouting (Γ.relabel σV σH))
    {vT : Fin Γ.g.nV} {hss : List (List (Fin Γ.g.nH))}
    (ht : ∀ v, Γ.g.kind v = .target ↔ v = vT)
    (hu : ∀ v, Γ.g.kind v ≠ .target → ∀ f,
      ((hList Γ v).filter fun h => Γ.g.field h = .quark f).length ≤ 1)
    (hg : ∀ h, Γ.g.field h ≠ .gluon)
    (ho : openChains (Term.base k R.unrelabel) = some hss) :
    ∃ hss₁, openChains (Term.base k R) = some hss₁ ∧ hss₁.Perm (hss.map (List.map σH)) :=
  openChains_unrelabel_of_gluonPair k R ht hu (fun h h' => absurd h' (hg h)) ho

/-- **[R.15a.3.E.h2p10]** [GE.E11] after B88 (A′): for a target with at least three legs and
distinct side/species keys, the ordered slots are transported by any relabelling (the three-leg
`targetFactorEdges_relabel_three` with `3 ≤ length`). -/
theorem targetFactorEdges_relabel_ge_three {Γ : CutGraph nf}
    (σV : Equiv.Perm (Fin Γ.g.nV)) (σH : Equiv.Perm (Fin Γ.g.nH))
    (t : Term Γ) (t' : Term (Γ.relabel σV σH)) (vT : Fin Γ.g.nV)
    (hlen : 3 ≤ (hList Γ vT).length)
    (hkey : ∀ a ∈ hList Γ vT, ∀ b ∈ hList Γ vT,
      targetLegOrderKey a = targetLegOrderKey b → a = b) :
    targetFactorEdges t' (σV vT) = (targetFactorEdges t vT).map σH := by
  have hp := hList_relabel_perm Γ σV σH vT
  have hlen' : 3 ≤ (hList (Γ.relabel σV σH) (σV vT)).length := by
    have h1 : (hList (Γ.relabel σV σH) (σV vT)).length = (hList Γ vT).length :=
      hp.length_eq.trans (List.length_map (as := hList Γ vT) σH)
    rw [h1]; exact hlen
  simp only [targetFactorEdges, hlen, hlen', ite_true]
  let le {G : CutGraph nf} (a b : Fin G.g.nH) : Bool :=
    decide (targetLegOrderKey (Γ := G) a ≤ targetLegOrderKey b)
  have sorted {G : CutGraph nf} (xs : List (Fin G.g.nH)) :
      (xs.mergeSort (le (G := G))).Pairwise (fun a b => le (G := G) a b = true) := by
    apply List.pairwise_mergeSort
    · intro a b c
      simp only [le, decide_eq_true_eq]
      exact le_trans
    · intro a b
      simp only [le, Bool.or_eq_true, decide_eq_true_eq]
      exact le_total _ _
  refine List.Perm.eq_of_pairwise (le := fun a b => le (G := Γ.relabel σV σH) a b = true)
    ?_ (sorted _) (List.pairwise_map.mpr ?_) ?_
  · intro a b ha hb hab hba
    obtain ⟨a, rfl⟩ := σH.surjective a
    obtain ⟨b', hb', rfl⟩ := List.mem_map.mp hb
    have ha' : a ∈ hList Γ vT := by
      obtain ⟨a', ha', he⟩ := List.mem_map.mp (hp.mem_iff.mp (List.mem_mergeSort.mp ha))
      exact (σH.injective he) ▸ ha'
    simp only [le, decide_eq_true_eq, targetLegOrderKey_relabel] at hab hba
    exact congrArg σH (hkey a ha' b' (List.mem_mergeSort.mp hb') (le_antisymm hab hba))
  · exact (sorted (hList Γ vT)).imp fun h => by
      simpa only [le, targetLegOrderKey_relabel] using h
  · exact (List.mergeSort_perm _ _).trans (hp.trans ((List.mergeSort_perm _ _).map σH).symm)

/-- **[R.15a.3.E.h2p11]** The target amplitude [GE.E11] of a relabelled base term on the image
of an ordered leg list, at the transported assignment, equals that of the pulled-back routing on
the list. -/
theorem targetFactorOn_base_unrelabel_map (k : Kin nf) (R : MomentumRouting (Γ.relabel σV σH))
    (σ : Assign Γ) (L : FullLoop (Γ.relabel σV σH)) (hs : List (Fin Γ.g.nH)) :
    targetFactorOn (Term.base k R) (fun h' => σ (σH.symm h') : Assign (Γ.relabel σV σH)) L
        (hs.map σH) = targetFactorOn (Term.base k R.unrelabel) σ L hs := by
  have hm : ∀ h, (Term.base k R).vertexMom (σH h) L =
      (Term.base k R.unrelabel).vertexMom h L := fun h => by
    simp only [Term.vertexMom, Term.base, MomSub.id_apply]
    exact (congrArg (lineMomentum R.unrelabel k.q h) (MomSub.id_apply (Γ := Γ) L)).symm
  have hsd : ∀ h, (Γ.relabel σV σH).side ((Γ.relabel σV σH).g.vtx
      ((Γ.relabel σV σH).g.pair (σH h))) = Γ.side (Γ.g.vtx (Γ.g.pair h)) := fun h => by
    erw [relabel_pair, relabel_vtx, relabel_side]
  have hf : ∀ h, (Γ.relabel σV σH).g.field (σH h) = Γ.g.field h := fun h => by
    erw [relabel_field]
  have hb : (Term.base k R).blobMap = none := rfl
  have hb' : (Term.base k R.unrelabel).blobMap = none := rfl
  have amp_congr : ∀ {l l' : List (FieldKind nf × Bool)} (e : l = l')
      (m : Fin l.length → LC) (m' : Fin l'.length → LC)
      (s : (j : Fin l.length) → (l.get j).1.spinIdx) (s' : (j : Fin l'.length) → (l'.get j).1.spinIdx)
      (c : (j : Fin l.length) → (l.get j).1.colorIdx)
      (c' : (j : Fin l'.length) → (l'.get j).1.colorIdx),
      (∀ j, m j = m' (Fin.cast (congrArg List.length e) j)) →
      (∀ j, HEq (s j) (s' (Fin.cast (congrArg List.length e) j))) →
      (∀ j, HEq (c j) (c' (Fin.cast (congrArg List.length e) j))) →
      k.T.amp l m s c = k.T.amp l' m' s' c' := by
    intro l l' e
    subst e
    intro m m' s s' c c' hm hs hc
    congr 1
    · funext j; exact hm j
    · funext j; exact eq_of_heq (hs j)
    · funext j; exact eq_of_heq (hc j)
  have hge : ∀ (i : ℕ) (hi : i < (hs.map σH).length),
      ((hs.map σH : List (Fin (Γ.relabel σV σH).g.nH))[i]'hi) =
        σH (hs[i]'(by simpa using hi)) := fun i hi => List.getElem_map _
  unfold targetFactorOn
  dsimp only
  refine amp_congr ?_ _ _ _ _ _ _ ?_ ?_ ?_
  · clear hge
    induction hs with
    | nil => rfl
    | cons a t ih => exact congrArg₂ List.cons (Prod.ext (hf a) (hsd a)) ih
  · intro j
    simp only [hb, hb', reduceCtorEq, ite_false, List.get_eq_getElem, Fin.val_cast]
    erw [hge, hsd, hm]
  · intro j
    refine (cast_heq _ _).trans (HEq.trans ?_ (cast_heq _ _).symm)
    refine congr_arg_heq (fun x => (σ x).1) ?_
    simp only [List.get_eq_getElem, Fin.val_cast]
    erw [hge]
    exact σH.symm_apply_apply _
  · intro j
    refine (cast_heq _ _).trans (HEq.trans ?_ (cast_heq _ _).symm)
    refine congr_arg_heq (fun x => toColorIdx (Γ.g.field x) (σ x).2) ?_
    simp only [List.get_eq_getElem, Fin.val_cast]
    erw [hge]
    exact σH.symm_apply_apply _

/-- **[R.15a.3.E.h2p12]** The `htgt` input of [R.15a.3.E.h2p6] for a target with at least three
legs and distinct side/species keys ([R.15a.3.E.h2p10], [R.15a.3.E.h2p11]). -/
theorem targetFactor_unrelabel_of_keys (k : Kin nf) (R : MomentumRouting (Γ.relabel σV σH))
    (σ : Assign Γ) (L : FullLoop (Γ.relabel σV σH)) (vT : Fin Γ.g.nV)
    (hlen : 3 ≤ (hList Γ vT).length)
    (hkey : ∀ a ∈ hList Γ vT, ∀ b ∈ hList Γ vT,
      targetLegOrderKey a = targetLegOrderKey b → a = b) :
    targetFactor (Term.base k R) (fun h' => σ (σH.symm h') : Assign (Γ.relabel σV σH)) L
        (σV vT) = targetFactor (Term.base k R.unrelabel) σ L vT := by
  have he := targetFactorEdges_relabel_ge_three σV σH (Term.base k R.unrelabel) (Term.base k R) vT
    hlen hkey
  unfold targetFactor
  rw [fermionOrderSign_relabel σV σH _ _ vT he, he]
  exact congrArg (_ * ·) (targetFactorOn_base_unrelabel_map k R σ L _)

/-- **[R.15a.3.E.h2p13] `hpre` from slot facts**: for a graph with a unique target, no gluon, unique
species slots off the target, no PDF operator or eikonal vertex, acyclic quark walks, four or more
quark-like target legs with distinct side/species keys and open chains [GE.E24n] at the pulled-back
routing, the pre-integrand [GE.E26] of a relabelled base term equals that of the pulled-back routing
([R.15a.3.E.h2p6] with [R.15a.3.E.h2p8], [R.15a.3.E.h2p9], [R.15a.3.E.h2p12]; the target vertex colour
factor is `1`). -/
theorem preIntegrandD_unrelabel_of_slots (k : Kin nf) (hk : k.pdf = none)
    (R : MomentumRouting (Γ.relabel σV σH)) (L : FullLoop Γ) (η : ℝ) (d : ℂ) {vT : Fin Γ.g.nV}
    (ht : ∀ v, Γ.g.kind v = .target ↔ v = vT)
    (hu : ∀ v, Γ.g.kind v ≠ .target → ∀ f',
      ((hList Γ v).filter fun h => Γ.g.field h = f').length ≤ 1)
    (hop : ∀ v, isPdfOp (Γ := Γ) v = false) (heik : ∀ v, Γ.g.kind v ≠ .eikonalG)
    (hg : ∀ h, Γ.g.field h ≠ .gluon)
    (hl : ((hList Γ vT).filter fun h =>
      match Γ.g.field h with | .quark _ | .antiquark _ => true | _ => false).length ≠ 2)
    (hm : ∃ hss, openChains (Term.base k R.unrelabel) = some hss)
    (hacyc : ∀ h : Fin Γ.g.nH, h ∉ walkQuark Γ.g.nH h)
    (hfix : ∀ h, Γ.g.pair h ≠ h)
    (hsym : ∀ (σ : Assign Γ) h, pairColorFactor σ (Γ.g.pair h) = pairColorFactor σ h)
    (hlen : 3 ≤ (hList Γ vT).length)
    (hkey : ∀ a ∈ hList Γ vT, ∀ b ∈ hList Γ vT,
      targetLegOrderKey a = targetLegOrderKey b → a = b) :
    preIntegrandD (Term.base k R) ⟨0, L, 0, true⟩ η d =
      preIntegrandD (Term.base k R.unrelabel) ⟨0, L, 0, true⟩ η d := by
  obtain ⟨hss, hm'⟩ := hm
  have hu' : ∀ v, Γ.g.kind v ≠ .target → ∀ f,
      ((hList Γ v).filter fun h => Γ.g.field h = .quark f).length ≤ 1 :=
    fun v hv _ => hu v hv _
  obtain ⟨hss₁, hm1, hp⟩ := openChains_unrelabel (σV := σV) k R ht hu' hg hm'
  have hz : closedFermionLoops (Γ := Γ.relabel σV σH) = closedFermionLoops (Γ := Γ) := by
    have hacyc' : ∀ h : Fin (Γ.relabel σV σH).g.nH,
        h ∉ walkQuark (Γ.relabel σV σH).g.nH h := by
      intro h
      obtain ⟨a, rfl⟩ := σH.surjective h
      erw [walkQuark_unrelabel_of_nt hu']
      intro hm
      obtain ⟨b, hb, he⟩ := List.mem_map.mp hm
      exact hacyc a (σH.injective he ▸ hb)
    have hzero (G : CutGraph nf) (ha : ∀ h : Fin G.g.nH, h ∉ walkQuark G.g.nH h) :
        closedFermionLoops (Γ := G) = 0 := by
      unfold closedFermionLoops
      rw [filter_eq_nil_of_none]
      · rfl
      · intro h _
        simp [ha h]
    rw [hzero _ hacyc', hzero _ hacyc]
  have hf2 : ((List.finRange Γ.g.nV).find? fun v => Γ.g.kind v == .target) = some vT :=
    find?_eq_some_of_unique (List.mem_finRange _) (by simp [(ht vT).2 rfl])
      (fun v _ hv => (ht v).1 (by simpa using hv))
  refine preIntegrandD_unrelabel_multiChain k hk R ⟨0, L, 0, true⟩ η d hp ht
    (openChain_relabel_eq_none_of_legs _ ht hl) (openChain_eq_none_of_legs _ hf2 hl) hm1 hm' hg hz
    (fun σ => ?_) (fun σ => targetFactor_unrelabel_of_keys k R σ _ vT hlen hkey)
  refine (colorFactorD_eq_prod _ _).trans (Eq.trans ?_ (colorFactorD_eq_prod _ σ).symm)
  rw [prod_pairColorFactor_unrelabel σ hfix (hsym σ)]
  congr 1
  refine (Fintype.prod_equiv σV _ _ fun v => ?_).symm
  by_cases hv : Γ.g.kind v = .target
  · have hv' : (Γ.relabel σV σH).g.kind (σV v) = .target := by
      erw [relabel_kind]; exact hv
    simp only [vertexColorFactor, hv, hv', if_true]
  · exact (vertexColorFactor_unrelabel _ _ rfl σ v (hop v) (heik v) (hu v hv)).symm

end DISFact.GE
