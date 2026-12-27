import DISFact.Assembly.RelabelPairPre
import DISFact.Assembly.WitnessStruckVirtual

/-!
# [R.15a.3.p3.s65]–[R.15a.3.p3.s71] The pre-integrand transports along a relabelling, terms with residue rules (B95)

Versions of [R.15a.3.p2.v59j]–[R.15a.3.p2.v61c] for terms with any residue rules [GE.11g]: the rules are pulled back by
[R.15a.3.p2.v49a]. The conditions on the gluon line are those of the term without its rules ([R.15a.3.p2.v59r]).
-/

namespace DISFact.GE

open Chain

variable {nf : ℕ} {Γ : CutGraph nf} {σV : Equiv.Perm (Fin Γ.g.nV)} {σH : Equiv.Perm (Fin Γ.g.nH)}

/-- **[R.15a.3.p3.s65]** The quark line [GE.E22] of any term transports. -/
theorem quarkLineD_unrelabel_res (t : Term (Γ.relabel σV σH)) (H : HardSplit (Γ.relabel σV σH)) (η : ℝ)
    (h : Fin Γ.g.nH) : quarkLineD t H η (σH h) = quarkLineD t.unrelabel H.unrelabel η h := by
  have h1 : (Γ.relabel σV σH).g.pair (σH h) = σH (Γ.g.pair h) := by
    rw [relabel_pair]
  have hp : ∀ a, t.propMom (σH a) H.loops = t.unrelabel.propMom a H.loops := fun _ => rfl
  have hl : ∀ a, ltCoeff t H.dir (σH a) = ltCoeff t.unrelabel H.dir a := fun _ => rfl
  have hi : ∀ a, t.ins (σH a) = t.unrelabel.ins a := fun _ => rfl
  have hr : t.unrelabel.res h = (t.res (σH h)).map LineRes.unrelabel := rfl
  simp only [quarkLineD, h1, relabel_vtx, relabel_kind, relabel_side, isCut_relabel, sqD, momLine, hr, hi]
  rcases t.res (σH h) with _ | _ | _ | g
  rotate_left 3
  · obtain ⟨g, rfl⟩ := σH.surjective g
    simp only [Option.map_some, LineRes.unrelabel, Equiv.symm_apply_apply]
    cases Γ.side (Γ.g.vtx h) <;> simp only [Bool.false_eq_true, ite_true, ite_false, hp, hl] <;> rfl
  all_goals cases Γ.side (Γ.g.vtx h) <;> simp only [Bool.false_eq_true, ite_true, ite_false, hp, hl] <;> rfl

/-- **[R.15a.3.p3.s66]** The line matrix [GE.E10a] of any term transports. -/
theorem quarkLineMat_unrelabel_res (t : Term (Γ.relabel σV σH)) (L : FullLoop Γ) (η : ℝ) (h : Fin Γ.g.nH) :
    quarkLineMat t L η (σH h) = quarkLineMat t.unrelabel L η h := by
  have hp : ∀ a, t.propMom (σH a) L = t.unrelabel.propMom a L := fun _ => rfl
  have hi : ∀ a, t.ins (σH a) = t.unrelabel.ins a := fun _ => rfl
  have hr : t.unrelabel.res h = (t.res (σH h)).map LineRes.unrelabel := rfl
  simp only [quarkLineMat, relabel_pair, relabel_vtx, relabel_kind, relabel_side, isCut_relabel, hi, hr]
  rcases t.res (σH h) with _ | _ | _ | g
  rotate_left 3
  · obtain ⟨g, rfl⟩ := σH.surjective g
    simp only [Option.map_some, LineRes.unrelabel, Equiv.symm_apply_apply]
    cases Γ.side (Γ.g.vtx h) <;> simp only [Bool.false_eq_true, ite_true, ite_false, hp] <;> rfl
  all_goals cases Γ.side (Γ.g.vtx h) <;> simp only [Bool.false_eq_true, ite_true, ite_false, hp] <;> rfl

/-- **[R.15a.3.p3.s67]** The chain factors [GE.E24f] transport (as [R.15a.3.p2.v59p]). -/
theorem chainElemsD_rel_res (t : Term (Γ.relabel σV σH))
    (H : HardSplit (Γ.relabel σV σH)) (η : ℝ) (pm : PhotonMode) {r r' : Fin Γ.g.nH}
    {x y z : ℂ × GEnd × GEnd} {e : Equiv.Perm ℕ} {s : ℂ} (h1 : EndRel e s x.2.1 y.2.1)
    (h2 : EndRel e s x.2.2 y.2.2) (hz : Oriented σH r r' y z) (he : e r = r')
    (he0 : e Γ.g.nH = Γ.g.nH) (hr : Γ.g.pair r ≠ r) (hs : List (Fin Γ.g.nH))
    (hff : ∀ v, findField (Γ.relabel σV σH) (σV v) .gluon 0 = (findField Γ v .gluon 0).map σH)
    (hv : ∀ ho ∈ hs.tail,
      (∃ f, Γ.g.kind (Γ.g.vtx ho) = .current f ∧ findField Γ (Γ.g.vtx ho) .gluon 0 = none) ∨
      ∃ f g, Γ.g.kind (Γ.g.vtx ho) = .qqg f ∧ findField Γ (Γ.g.vtx ho) .gluon 0 = some g ∧
        (r = g ∨ Γ.g.pair r = g) ∧ Γ.g.kind (Γ.g.vtx (Γ.g.pair g)) ≠ .eikonalG) :
    ERel e (chainSg s hs) (chainElemsD t.unrelabel H.unrelabel η pm hs [(r, x)])
      (chainElemsD (Γ := Γ.relabel σV σH) t H η pm (hs.map σH) [(r', z)]) := by
  have hq : ∀ h, FRel e 1 (quarkLineD t.unrelabel H.unrelabel η h)
      (quarkLineD (Γ := Γ.relabel σV σH) t H η (σH h)) := fun h => by
    rw [quarkLineD_unrelabel_res t]
    exact FRel.refl _ fun a ha k hk => absurd hk (quarkLineD_noIdx _ _ _ _ a ha k)
  cases hs with
  | nil => exact .nil
  | cons h0 rest =>
    have key : ∀ l : List (Fin Γ.g.nH), (∀ ho ∈ l, ho ∈ rest) →
        ERel e (l.flatMap fun ho => [1, vSg s (Γ.g.vtx ho)])
          (l.flatMap fun ho => [quarkLineD t.unrelabel H.unrelabel η ho,
            vertexLineD t.unrelabel pm [(r, x)] (Γ.g.vtx ho) ++
              ctVertexLineD t.unrelabel H.unrelabel pm ho])
          ((l.map σH).flatMap fun ho => [quarkLineD (Γ := Γ.relabel σV σH) t H η ho,
            vertexLineD (Γ := Γ.relabel σV σH) t pm [(r', z)] ((Γ.relabel σV σH).g.vtx ho) ++
              ctVertexLineD (Γ := Γ.relabel σV σH) t H pm ho]) := by
      intro l
      induction l with
      | nil => intro _; exact .nil
      | cons a l ih =>
        intro hl
        have ha := hv a (hl a List.mem_cons_self)
        have hct : ctVertexLineD t.unrelabel H.unrelabel pm a = [] := by
          rcases ha with ⟨f, hk, -⟩ | ⟨f, g, hk, -⟩ <;> simp [ctVertexLineD, hk]
        have hct' : ctVertexLineD (Γ := Γ.relabel σV σH) t H pm (σH a) = [] := by
          rcases ha with ⟨f, hk, -⟩ | ⟨f, g, hk, -⟩ <;>
            simp only [ctVertexLineD, relabel_vtx, relabel_kind, hk]
        have hve := vertexLineD_rel t pm h1 h2 hz he he0 hr (hff _) ha
        refine .cons (hq a) (.cons ?_ (ih fun b hb => hl b (List.mem_cons_of_mem _ hb)))
        rw [hct, hct', List.append_nil, List.append_nil, relabel_vtx]
        exact hve
    have hk := key rest.reverse fun a ha => List.mem_reverse.1 ha
    rw [List.map_reverse] at hk
    exact hk.append (.cons (hq h0) .nil)

/-- **[R.15a.3.p3.s69]** The chain matrix [GE.E24l] and the matrix of its hard part [GE.E24x] transport, whichever end of the
gluon line is the representative (as [R.15a.3.p2.v59t]). -/
theorem chainMats_unrelabel_res (t : Term (Γ.relabel σV σH)) {r : Fin Γ.g.nH} (ho : OneGluonLine Γ r)
    (hf : FlipTerm (t.withRes fun _ => none) r) (H : HardSplit (Γ.relabel σV σH)) (hx : H.extra = true) (η : ℝ) (d : ℂ)
    (pm : PhotonMode) (hs : List (Fin Γ.g.nH))
    (hff : ∀ v, findField (Γ.relabel σV σH) (σV v) .gluon 0 = (findField Γ v .gluon 0).map σH)
    (hv : ChainVerts r hs) (hsg : (chainSg (Γ := Γ) (-1) hs).prod = 1) (μT μT' : Fin Γ.g.nH → Fin 4) :
    chainMatTD (Γ := Γ.relabel σV σH) t H η d pm (hs.map σH) μT = chainMatTD t.unrelabel H.unrelabel η d pm hs μT' ∧
      pairHardMatD (Γ := Γ.relabel σV σH) t H η d pm (hs.map σH) μT =
        pairHardMatD t.unrelabel H.unrelabel η d pm hs μT' := by
  obtain ⟨r', hr', hi, ht⟩ := ho.relabel (σV := σV) (σH := σH)
  obtain ⟨e, he, he0⟩ := exists_label_perm r r'
  have hO := gluonTermsD_oriented (t.withRes fun _ => none) ho hf hr' H η e
  have K : ∀ x z, (∃ y, EntRel e x y ∧ Oriented σH r r' y z) → z.1 = x.1 ∧ ∃ s : ℂ, (s = 1 ∨ s = -1) ∧
      ERel e (chainSg (Γ := Γ) s hs) (chainElemsD t.unrelabel H.unrelabel η pm hs [(r, x)])
        (chainElemsD (Γ := Γ.relabel σV σH) t H η pm (hs.map σH) [(r', z)]) := by
    rintro x z ⟨y, ⟨s, hs1, hc, h1, h2⟩, hz⟩
    refine ⟨?_, s, hs1, chainElemsD_rel_res t H η pm h1 h2 hz he he0 (ho.fix r) hs hff hv⟩
    rcases hz with ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h] <;> exact hc
  constructor
  · refine (chainMatTD_one (Γ := Γ.relabel σV σH) t hi ht H η d pm _ μT).trans
      (Eq.trans ?_ (chainMatTD_one t.unrelabel ho.inner ho.tgt H.unrelabel η d pm hs μT').symm)
    refine (FRel.flatMatD H.unrelabel H hx hx rfl d one_ne_zero (FRel.flatMap (e := e) hO fun x z h => ?_)).trans (one_smul _ _)
    obtain ⟨hc, s, hs1, hE⟩ := K x z h
    refine hE.line ?_ (congrArg (fun c : ℂ => [c].prod) hc)
    rcases hs1 with h | h <;> rw [h]
    exacts [List.prod_eq_one (chainSg_one hs), hsg]
  · refine (pairHardMatD_one (Γ := Γ.relabel σV σH) t hi ht H η d pm _ μT).trans
      (Eq.trans ?_ (pairHardMatD_one t.unrelabel ho.inner ho.tgt H.unrelabel η d pm hs μT').symm)
    refine (FRel.flatMatD H.unrelabel H hx hx rfl d one_ne_zero (FRel.flatMap (e := e) hO fun x z h => ?_)).trans (one_smul _ _)
    obtain ⟨hc, s, hs1, hE⟩ := K x z h
    refine (hE.drop 1).dropLast.line ?_ (congrArg (fun c : ℂ => [c].prod) hc)
    rcases hs1 with h | h <;> rw [h]
    exacts [List.prod_eq_one fun c hc => chainSg_one hs c (List.mem_of_mem_drop (List.mem_of_mem_dropLast hc)),
      chainSg_inner_prod hsg]

/-- **[R.15a.3.p3.s70]** The pre-integrand [GE.E26] of an unprojected term transports (as [R.15a.3.p2.v59x]). -/
theorem preIntegrandD_unrelabel_res (t : Term (Γ.relabel σV σH)) {vT : Fin Γ.g.nV}
    {r : Fin Γ.g.nH} {hs : List (Fin Γ.g.nH)} (hG : OneGluonChain Γ vT r hs) (hf : FlipTerm (t.withRes fun _ => none) r)
    (hpdf : t.kin.pdf = none) (hpp : t.pairProj = []) (hb : t.blobMap = none)
    (hvs : t.vsub (σV vT) = MomSub.id _) (H : HardSplit (Γ.relabel σV σH)) (hx : H.extra = true)
    (η : ℝ) (d : ℂ) :
    preIntegrandD t H η d = preIntegrandD t.unrelabel H.unrelabel η d := by
  have hpp' : t.unrelabel.pairProj = [] := congrArg (List.map PairProj.unrelabel) hpp
  obtain ⟨a, ha⟩ := hG.start
  have h2 : openChain t.unrelabel = some hs :=
    (openChain_eq_base _ hpp').trans (hG.chain _ _ hpdf)
  have h1 : openChain t = some (hs.map σH) :=
    (openChain_eq_base t hpp).trans (openChain_unrelabel t.kin t.route hG.target ha
      (fun v f => (hG.slots v).2.2 (.quark f)) (hG.chain _ _ hpdf))
  have hf1 := findTarget_relabel (σV := σV) (σH := σH) hG.target
  have hf2 : ((List.finRange Γ.g.nV).find? fun v => Γ.g.kind v == .target) = some vT :=
    find?_eq_some_of_unique (List.mem_finRange _) (by simp [(hG.target vT).2 rfl])
      (fun v _ hv => (hG.target v).1 (by simpa using hv))
  obtain ⟨a', c', hp, ha', hc'⟩ := hG.legs
  unfold preIntegrandD
  have hp1 : t.kin.pdf.isSome = false := by simp [hpdf]
  have hp2 : t.unrelabel.kin.pdf.isSome = false := hp1
  simp only [hp1, hp2, Bool.false_eq_true, ↓reduceIte]
  rw [h1, h2, hf1, hf2]
  dsimp only
  erw [List.head?_map, List.getLast?_map]
  cases hs.head? with
  | none => rfl
  | some h0 =>
  cases hs.getLast? with
  | none => rfl
  | some hk' =>
  rw [hG.loops]
  split
  rotate_left
  · rename_i hne
    exact (hne _ _ rfl rfl).elim
  rename_i h0' hk'' e1 e2
  obtain rfl : σH h0 = h0' := Option.some.inj e1
  obtain rfl : σH hk' = hk'' := Option.some.inj e2
  rw [sum_assign_unrelabel]
  refine congrArg₂ (· * ·) rfl (Finset.sum_congr rfl fun σ _ => ?_)
  rw [colorFactorD_unrelabel_slots hG.slots hG.line.fix hG.colour t.unrelabel.factorTerm
      t.factorTerm rfl σ,
    targetFactor_unrelabel_term t σ H.loops hb hvs hp ha' hc']
  refine congrArg₂ (· * ·) rfl ?_
  beta_reduce
  have hf' : FlipTerm (t.factorTerm.withRes fun _ => none) r := ⟨hf.res, hf.lsub, hf.gnum, hf.mark⟩
  have hM := fun pm => (chainMats_unrelabel_res t.factorTerm hG.line hf' H hx η d pm hs
    hG.gluonSlot hG.verts hG.sign
    (fun h => spin4 ((Γ.relabel σV σH).g.field h) (σ (σH.symm h)).1)
    (fun h => spin4 (Γ.g.field h) (σ h).1)).1
  have key : ∀ (A₁ A₂ B₁ B₂ : Matrix (Fin 4) (Fin 4) ℂ) (i j i' j' : Fin 4) (c₁ c₂ : ℂ),
      A₁ = B₁ → A₂ = B₂ → i = i' → j = j' →
        ((-c₁) • A₁ + c₂ • A₂) i j = ((-c₁) • B₁ + c₂ • B₂) i' j' := by
    rintro _ _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl
    rfl
  exact key _ _ _ _ _ _ _ _ _ _ (hM .metric) (hM .momenta)
    (by simp only [CutGraph.relabel]; repeat erw [Equiv.symm_apply_apply])
    (by simp only [CutGraph.relabel]; repeat erw [Equiv.symm_apply_apply])

/-- **[R.15a.3.p3.s66]** The spin part of the pair projection [GE.E24v] transports (as [R.15a.3.p2i.r1.h53]). -/
theorem pairSpinFactor_unrelabel_res (t : Term (Γ.relabel σV σH)) (L : FullLoop Γ) (η : ℝ) (sp sp₀ : Fin Γ.g.nH → Fin 4)
    (hsp : ∀ h, sp (σH h) = sp₀ h) (a b : Fin Γ.g.nH) :
    pairSpinFactor t L η sp (pairFlow (Γ := Γ.relabel σV σH) (.quark (σH a) (σH b))) =
      pairSpinFactor t.unrelabel L η sp₀ (pairFlow (.quark a b)) := by
  have key : ∀ x y : Fin Γ.g.nH, pairSpinFactor t L η sp (.quark (σH x) (σH y)) =
      pairSpinFactor t.unrelabel L η sp₀ (.quark x y) := fun x y => by
    simp only [pairSpinFactor, relabel_pair, hsp, quarkLineMat_unrelabel_res]
  simp only [pairFlow, relabel_field]
  cases Γ.g.field a <;> exact key _ _

/-- **[R.15a.3.p3.s71]** The target-line pre-integrand [GE.E26d] transports (as [R.15a.3.p2.v61c]). -/
theorem preIntegrandPPT_unrelabel_res (t : Term (Γ.relabel σV σH)) {vT : Fin Γ.g.nV}
    {r : Fin Γ.g.nH} {hs : List (Fin Γ.g.nH)} (hG : OneGluonChain Γ vT r hs) (hf : FlipTerm (t.withRes fun _ => none) r)
    {hl hr : Fin Γ.g.nH} (hpp : t.pairProj = [.quark (σH hl) (σH hr)]) (hb : t.blobMap = none)
    (hvs : t.vsub (σV vT) = MomSub.id _) (H : HardSplit (Γ.relabel σV σH)) (hx : H.extra = true)
    (η : ℝ) (d : ℂ) :
    preIntegrandPPT t H η d (hs.map σH) (σV vT) =
      preIntegrandPPT t.unrelabel H.unrelabel η d hs vT := by
  have hp₀ : t.unrelabel.pairProj = [.quark hl hr] :=
    (congrArg (List.map PairProj.unrelabel) hpp).trans
      (congrArg (fun p => [p]) (PairProj.unrelabel_quark hl hr))
  obtain ⟨a', c', hp, ha', hc'⟩ := hG.legs
  have hf' : FlipTerm (t.factorTerm.withRes fun _ => none) r := ⟨hf.res, hf.lsub, hf.gnum, hf.mark⟩
  unfold preIntegrandPPT
  rw [hpp, hp₀]
  erw [List.head?_map, List.getLast?_map]
  cases hs.head? with
  | none => rfl
  | some h0 =>
  cases hs.getLast? with
  | none => rfl
  | some hk =>
  dsimp only [Option.map]
  rw [hG.loops, sum_assign_unrelabel]
  refine congrArg₂ (· * ·) rfl (Finset.sum_congr rfl fun σ _ => ?_)
  rw [colorFactorD_unrelabel_slots hG.slots hG.line.fix hG.colour t.unrelabel.factorTerm
      t.factorTerm rfl σ,
    targetFactor_unrelabel_term t σ H.loops hb hvs hp ha' hc']
  refine congrArg₂ (· * ·) rfl (Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_)
  have hM := fun pm => (chainMats_unrelabel_res t.factorTerm hG.line hf' H hx η d pm hs
    hG.gluonSlot hG.verts hG.sign
    (fun h => spin4 ((Γ.relabel σV σH).g.field h) (σ (σH.symm h)).1)
    (fun h => spin4 (Γ.g.field h) (σ h).1)).2
  refine congrArg₂ (· * ·) ?_ ?_
  · erw [hM .metric, hM .momenta]
    rfl
  · refine pairSpinFactor_unrelabel_res t H.loops η _ _ (fun h => ?_) hl hr
    erw [relabel_pair]
    by_cases e2 : h = Γ.g.pair h0
    · subst e2
      erw [Function.update_self, Function.update_self]
    erw [Function.update_of_ne (σH.injective.ne e2), Function.update_of_ne e2]
    by_cases e1 : h = hk
    · subst e1
      erw [Function.update_self, Function.update_self]
    erw [Function.update_of_ne (σH.injective.ne e1), Function.update_of_ne e1]
    have key : ∀ x, x = h → spin4 (Γ.g.field x) (σ x).1 = spin4 (Γ.g.field h) (σ h).1 := by
      rintro _ rfl
      rfl
    exact key _ (σH.symm_apply_apply h)

/-- **[R.15a.3.p3.s71]** The pre-integrand of a term with a pair projection on the target lines transports
(as [R.15a.3.p2.v63]). -/
theorem preIntegrandD_unrelabel_res_pair (t : Term (Γ.relabel σV σH)) {vT : Fin Γ.g.nV}
    {r : Fin Γ.g.nH} {hs : List (Fin Γ.g.nH)} (hG : OneGluonChain Γ vT r hs) (hf : FlipTerm (t.withRes fun _ => none) r)
    (hpdf : t.kin.pdf = none) {hl hr : Fin Γ.g.nH}
    (hpp : t.pairProj = [.quark (σH hl) (σH hr)])
    (hin : pairOnTargets hs [.quark hl hr] = true)
    (hb : t.blobMap = none) (hvs : t.vsub (σV vT) = MomSub.id _)
    (H : HardSplit (Γ.relabel σV σH)) (hx : H.extra = true) (η : ℝ) (d : ℂ) :
    preIntegrandD t H η d = preIntegrandD t.unrelabel H.unrelabel η d := by
  have hp₀ : t.unrelabel.pairProj = [.quark hl hr] :=
    (congrArg (List.map PairProj.unrelabel) hpp).trans
      (congrArg (fun p => [p]) (PairProj.unrelabel_quark hl hr))
  obtain ⟨a, ha⟩ := hG.start
  have h2 : openChain { t.unrelabel with pairProj := [] } = some hs :=
    (openChain_eq_base _ rfl).trans (hG.chain _ _ hpdf)
  have h1 : openChain { t with pairProj := [] } = some (hs.map σH) :=
    (openChain_eq_base _ rfl).trans (openChain_unrelabel t.kin t.route hG.target ha
      (fun v f => (hG.slots v).2.2 (.quark f)) (hG.chain _ _ hpdf))
  have hc₀ : pairChain t.unrelabel = some hs := by
    unfold pairChain
    rw [h2, hp₀]
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, hin, Bool.true_or]
  have hcR : pairChain t = some (hs.map σH) := by
    unfold pairChain
    rw [h1, hpp]
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
    erw [pairOnTargets_relabel, hin]
    rfl
  have hf1 := findTarget_relabel (σV := σV) (σH := σH) hG.target
  have hf2 : ((List.finRange Γ.g.nV).find? fun v => Γ.g.kind v == .target) = some vT :=
    find?_eq_some_of_unique (List.mem_finRange _) (by simp [(hG.target vT).2 rfl])
      (fun v _ hv => (hG.target v).1 (by simpa using hv))
  rw [preIntegrandD_of_pairProj t hpdf (by simp [hpp]),
    preIntegrandD_of_pairProj t.unrelabel hpdf (by simp [hp₀])]
  unfold preIntegrandPPD
  rw [hcR, hc₀, hf1, hf2]
  dsimp only
  rw [hpp, hp₀]
  erw [pairOnTargets_relabel]
  rw [hin]
  exact preIntegrandPPT_unrelabel_res t hG hf hpp hb hvs H hx η d

end DISFact.GE
