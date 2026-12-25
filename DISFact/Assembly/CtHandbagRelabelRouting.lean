import DISFact.Graphs.QuarkReturns
import DISFact.Assembly.CtHandbagRelabel
import DISFact.Assembly.PartnerIdentityMomenta
import DISFact.Graphs.TreePdfCollins

/-!
# Counterterm handbag data under relabelling ([R.15a.3.p2i])

Transport the routing tests, fermion chain, assignment sum and one-cut integration
data used by the dimensionally regularized evaluator.
-/

namespace DISFact.GE

variable {nf : ℕ} {Γ : CutGraph nf}
  {σV : Equiv.Perm (Fin Γ.g.nV)} {σH : Equiv.Perm (Fin Γ.g.nH)}

/-- **[R.15a.3.p2i.h3]** The on-shell insertion test is invariant under pullback of the routing. -/
theorem onShellInsertion_unrelabel (k : Kin nf) (R : MomentumRouting (Γ.relabel σV σH)) :
    onShellInsertion (Term.base k R) = onShellInsertion (Term.base k R.unrelabel) := by
  apply Bool.eq_iff_iff.mpr
  simp only [onShellInsertion, Term.base, Bool.and_eq_true, List.any_eq_true,
    List.mem_finRange, true_and]
  constructor
  · rintro ⟨h, ha, h', hb, hs⟩
    obtain ⟨a, rfl⟩ := σH.surjective h
    obtain ⟨b, rfl⟩ := σH.surjective h'
    refine ⟨a, ?_, b, ?_, ?_⟩
    · simpa only [isCut_relabel, relabel_pair, relabel_vtx, relabel_kind, relabel_field] using ha
    · simpa only [isCut_relabel, relabel_field] using hb
    · simpa only [relabel_pair, MomentumRouting.unrelabel] using! hs
  · rintro ⟨a, ha, b, hb, hs⟩
    refine ⟨σH a, ?_, σH b, ?_, ?_⟩
    · simpa only [isCut_relabel, relabel_pair, relabel_vtx, relabel_kind, relabel_field] using ha
    · simpa only [isCut_relabel, relabel_field] using hb
    · simpa only [relabel_pair, MomentumRouting.unrelabel] using! hs

/-- **[R.15a.3.p2i.h4]** The hard shape, including its distinguished coordinate in the one-hard-loop
case, is invariant under pullback of the routing. -/
theorem hardShape_unrelabel (R : MomentumRouting (Γ.relabel σV σH)) :
    hardShape R = hardShape R.unrelabel := by
  have hr : (targetRows R).rank = (targetRows R.unrelabel).rank := by
    rw [targetRows_unrelabel]
    exact Matrix.rank_submatrix _ _ _
  have hf (c : Fin Γ.g.loops → ℤ) :
      ((List.finRange Γ.g.loops).find? fun j => c j != 0 && !eikCoord R j) =
        ((List.finRange Γ.g.loops).find? fun j => c j != 0 && !eikCoord R.unrelabel j) := by
    apply List.find?_congr
    intro j _
    rw [eikCoord_unrelabel]
  have hp (c : Fin Γ.g.loops → ℤ) :
      ((List.finRange Γ.g.loops).find? fun j => c j != 0 && eikCoord R j && tgtCarriesLoop R) =
        ((List.finRange Γ.g.loops).find? fun j =>
          c j != 0 && eikCoord R.unrelabel j && tgtCarriesLoop R.unrelabel) := by
    apply List.find?_congr
    intro j _
    rw [eikCoord_unrelabel, tgtCarriesLoop_unrelabel]
  unfold hardShape
  rw [hardDirs_unrelabel, hr]
  rcases hardDirs R.unrelabel with _ | ⟨c, _ | _⟩
  · rfl
  · dsimp only
    erw [hp c, hf c]
    all_goals
      cases (List.finRange Γ.g.loops).find? (fun j =>
        c j != 0 && eikCoord R.unrelabel j && tgtCarriesLoop R.unrelabel) <;>
      cases (List.finRange Γ.g.loops).find? (fun j => c j != 0 && !eikCoord R.unrelabel j) <;> rfl
  · rfl

/-- **[R.15a.3.p2i.h5]** Relabelling preserves the coupling factor of the bare dim-reg value. -/
theorem couplingFactor_relabel (μ : ℝ) (ε : ℂ) :
    FR.couplingFactor μ ε ((Γ.relabel σV σH).g.gPower -
      2 * ctOrderSum (Γ := Γ.relabel σV σH)) =
    FR.couplingFactor μ ε (Γ.g.gPower - 2 * ctOrderSum (Γ := Γ)) := by
  rw [CutGraph.gPower_relabel, ctOrderSum_relabel]

/-- **[R.15a.3.p2i.h6]** The pinned plus component agrees with that of the pulled-back routing. -/
theorem pinPlus_unrelabel (k : Kin nf) (R : MomentumRouting (Γ.relabel σV σH)) :
    pinPlus (Term.base k R) = pinPlus (Term.base k R.unrelabel) := by
  funext j
  have he := eikCoord_unrelabel R j
  obtain ⟨h, hh⟩ := σH.surjective (R.coord j)
  have hc : R.unrelabel.coord j = h := by
    change σH.symm (R.coord j) = h
    rw [← hh, Equiv.symm_apply_apply]
  have hq : R.unrelabel.qCoeff h = R.qCoeff (σH h) := rfl
  simp only [pinPlus, Term.base]
  cases k.pdf with
  | none => rfl
  | some p =>
    simp only [he, hc, ← hh, side_vtx_relabel, hq]


/-- **[R.15a.3.p2i.h7]** For a target with two legs, one attached on each side of the cut, the
target legs [GE.E11] read left before right (B66 (A)), and those of a labelling are the images of
the original ones. -/
theorem targetFactorEdges_relabel_two (t : Term Γ) (t' : Term (Γ.relabel σV σH))
    (vT : Fin Γ.g.nV) {a c : Fin Γ.g.nH} (hp : (hList Γ vT).Perm [a, c])
    (ha : Γ.side (Γ.g.vtx (Γ.g.pair a)) = true) (hc : Γ.side (Γ.g.vtx (Γ.g.pair c)) = false) :
    targetFactorEdges t vT = [a, c] ∧ targetFactorEdges t' (σV vT) = [σH a, σH c] := by
  have hl : (hList Γ vT).length = 2 := by simpa using hp.length_eq
  have hp' : (hList (Γ.relabel σV σH) (σV vT)).Perm [σH a, σH c] :=
    (hList_relabel_perm Γ σV σH vT).trans (hp.map σH)
  have hl' : (hList (Γ.relabel σV σH) (σV vT)).length = 2 := by rw [hp'.length_eq]; rfl
  constructor
  · simp only [targetFactorEdges, hl, show ¬ ((3 : ℕ) ≤ 2) by decide,
      Bool.false_eq_true, ite_false, beq_self_eq_true, Bool.or_true, ite_true]
    exact filter_append_of_perm_pair hp _ ha hc
  · simp only [targetFactorEdges, hl', show ¬ ((3 : ℕ) ≤ 2) by decide,
      Bool.false_eq_true, ite_false, beq_self_eq_true, Bool.or_true, ite_true]
    refine filter_append_of_perm_pair hp' _ ?_ ?_
    · erw [relabel_pair, relabel_vtx, relabel_side]; exact ha
    · erw [relabel_pair, relabel_vtx, relabel_side]; exact hc

/-- **[R.15a.3.p2i.h8]** The target factor [GE.E11] of a relabelled base term at the transported
assignment equals that of the pulled-back routing, for a target with one leg on each side of the
cut (B66 (A)). -/
theorem targetFactor_unrelabel_two (k : Kin nf) (R : MomentumRouting (Γ.relabel σV σH))
    (σ : Assign Γ) (L : FullLoop (Γ.relabel σV σH)) (vT : Fin Γ.g.nV) {a c : Fin Γ.g.nH}
    (hp : (hList Γ vT).Perm [a, c])
    (ha : Γ.side (Γ.g.vtx (Γ.g.pair a)) = true) (hc : Γ.side (Γ.g.vtx (Γ.g.pair c)) = false) :
    targetFactor (Term.base k R) (fun h' => σ (σH.symm h') : Assign (Γ.relabel σV σH)) L
        (σV vT) = targetFactor (Term.base k R.unrelabel) σ L vT := by
  obtain ⟨h1, h2⟩ :=
    targetFactorEdges_relabel_two (Term.base k R.unrelabel) (Term.base k R) vT hp ha hc
  have key : ∀ (x0 x1 : Fin Γ.g.nH) (s0 s1 : Bool) (m : Fin 2 → LC), x0 = a → x1 = c →
      s0 = Γ.side (Γ.g.vtx (Γ.g.pair a)) → s1 = Γ.side (Γ.g.vtx (Γ.g.pair c)) →
      m = ![if Γ.side (Γ.g.vtx (Γ.g.pair a)) then (Term.base k R.unrelabel).vertexMom a L
            else lcNeg ((Term.base k R.unrelabel).vertexMom a L),
          if Γ.side (Γ.g.vtx (Γ.g.pair c)) then (Term.base k R.unrelabel).vertexMom c L
            else lcNeg ((Term.base k R.unrelabel).vertexMom c L)] →
      k.T.amp [(Γ.g.field x0, s0), (Γ.g.field x1, s1)] m
        (Fin.cons (σ x0).1 (Fin.cons (σ x1).1 finZeroElim))
        (Fin.cons (toColorIdx _ (σ x0).2) (Fin.cons (toColorIdx _ (σ x1).2) finZeroElim)) =
      targetFactorOn (Term.base k R.unrelabel) σ L [a, c] := by
    rintro _ _ _ _ _ rfl rfl rfl rfl rfl
    exact (targetFactorOn_pair k R.unrelabel σ _ _ _).symm
  have hm : ∀ h, (Term.base k R).vertexMom (σH h) L =
      (Term.base k R.unrelabel).vertexMom h L := fun h => by
    simp only [Term.vertexMom, Term.base, MomSub.id_apply]
    exact (congrArg (lineMomentum R.unrelabel k.q h) (MomSub.id_apply (Γ := Γ) L)).symm
  have hs : ∀ h, (Γ.relabel σV σH).side ((Γ.relabel σV σH).g.vtx
      ((Γ.relabel σV σH).g.pair (σH h))) = Γ.side (Γ.g.vtx (Γ.g.pair h)) := fun h => by
    erw [relabel_pair, relabel_vtx, relabel_side]
  refine (targetFactor_eq_on_of_edges h2 (Nat.le_succ 2) _ L).trans
    (Eq.trans ?_ (targetFactor_eq_on_of_edges h1 (Nat.le_succ 2) σ L).symm)
  refine (targetFactorOn_pair k R _ L _ _).trans ?_
  refine key _ _ _ _ _ (σH.symm_apply_apply a) (σH.symm_apply_apply c) (hs a) (hs c) ?_
  funext j
  fin_cases j
  · show (if _ then _ else _) = (if _ then _ else _)
    erw [hs a, hm a]
  · show (if _ then _ else _) = (if _ then _ else _)
    erw [hs c, hm c]

/-- **[R.15a.3.p2i.h9]** Filtering commutes with transport of a list up to permutation. -/
private theorem filter_perm_map {α β : Type*} {l : List α} {l' : List β}
    {e : α → β} {p : α → Bool} {p' : β → Bool} (hl : l'.Perm (l.map e))
    (hp : ∀ a, p' (e a) = p a) : (l'.filter p').Perm ((l.filter p).map e) := by
  refine (hl.filter p').trans ?_
  rw [List.filter_map]
  exact (List.Perm.of_eq (congrArg (List.map e) (List.filter_congr fun a _ => hp a)))

/-- **[R.15a.3.p2i.h10]** Transport of the first half-edge of a species when its slot is unique. -/
private theorem findField_unrelabel (v : Fin Γ.g.nV) (f : FieldKind nf)
    (hu : ((hList Γ v).filter fun h => Γ.g.field h = f).length ≤ 1) :
    findField (Γ.relabel σV σH) (σV v) f 0 = (findField Γ v f 0).map σH := by
  have h := filter_perm_map (hList_relabel_perm Γ σV σH v)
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

/-- **[R.15a.3.p2i.h11]** The next quark line transports when the quark slots are unique. -/
theorem nextQuark_unrelabel
    (hu : ∀ v f, ((hList Γ v).filter fun h => Γ.g.field h = .quark f).length ≤ 1)
    (a : Fin Γ.g.nH) :
    nextQuark (Γ := Γ.relabel σV σH) (σH a) = (nextQuark a).map σH := by
  unfold nextQuark
  dsimp only
  erw [relabel_pair, relabel_vtx, relabel_kind, relabel_field]
  split
  · rfl
  · cases Γ.g.field a with
    | quark f => exact findField_unrelabel _ _ (hu _ f)
    | _ => rfl

/-- **[R.15a.3.p2i.h12]** The fermion walk transports when the quark slots are unique. -/
theorem walkQuark_unrelabel
    (hu : ∀ v f, ((hList Γ v).filter fun h => Γ.g.field h = .quark f).length ≤ 1)
    (n : ℕ) (a : Fin Γ.g.nH) :
    walkQuark (Γ := Γ.relabel σV σH) n (σH a) = (walkQuark n a).map σH := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    simp only [walkQuark, nextQuark_unrelabel hu]
    cases nextQuark a with
    | none => rfl
    | some b => exact congrArg (List.cons (σH b)) (ih b)

/-- **[R.15a.3.p2i.h13]** A unique target keeps its label under transport. -/
theorem findTarget_relabel {vT : Fin Γ.g.nV}
    (ht : ∀ v, Γ.g.kind v = .target ↔ v = vT) :
    ((List.finRange (Γ.relabel σV σH).g.nV).find?
      fun v => (Γ.relabel σV σH).g.kind v == .target) = some (σV vT) := by
  refine find?_eq_some_of_unique (List.mem_finRange _) ?_ ?_
  · erw [relabel_kind]
    simp [(ht vT).2 rfl]
  · intro v _ hv
    obtain ⟨w, rfl⟩ := σV.surjective v
    erw [relabel_kind] at hv
    exact congrArg σV ((ht w).1 (by simpa using hv))

/-- **[R.15a.3.p2i.h14]** Relabelling preserves a successful open chain with unique quark slots
and a unique target and starting leg. -/
theorem openChain_unrelabel (k : Kin nf) (R : MomentumRouting (Γ.relabel σV σH))
    {vT : Fin Γ.g.nV} {a : Fin Γ.g.nH} {hs : List (Fin Γ.g.nH)}
    (ht : ∀ v, Γ.g.kind v = .target ↔ v = vT)
    (ha : ((hList Γ vT).filter fun h =>
      match Γ.g.field h with | .quark _ => true | _ => false) = [a])
    (hu : ∀ v f, ((hList Γ v).filter fun h => Γ.g.field h = .quark f).length ≤ 1)
    (ho : openChain (Term.base k R.unrelabel) = some hs) :
    openChain (Term.base k R) = some (hs.map σH) := by
  let isQuark : FieldKind nf → Bool := fun | .quark _ => true | _ => false
  let isQuarkLeg : FieldKind nf → Bool := fun | .quark _ | .antiquark _ => true | _ => false
  have ht₀ : ((List.finRange Γ.g.nV).find? fun v => Γ.g.kind v == .target) = some vT :=
    find?_eq_some_of_unique (List.mem_finRange _) (by simp [(ht vT).2 rfl])
      (fun v _ hv => (ht v).1 (by simpa using hv))
  have haf : (hList Γ vT).find? (fun h => isQuark (Γ.g.field h)) = some a := by
    rw [← List.head?_filter, show _ = [a] from ha]
    rfl
  have haf' : (hList (Γ.relabel σV σH) (σV vT)).find?
      (fun h => isQuark ((Γ.relabel σV σH).g.field h)) = some (σH a) := by
    have h := filter_perm_map (hList_relabel_perm Γ σV σH vT)
      (p := fun h => isQuark (Γ.g.field h))
      (p' := fun h => isQuark ((Γ.relabel σV σH).g.field h))
      (fun h => by erw [relabel_field])
    rw [show _ = [a] from ha] at h
    rw [← List.head?_filter, List.perm_singleton.mp h]
    rfl
  have hlen := (filter_perm_map (hList_relabel_perm Γ σV σH vT)
    (p := fun h => isQuarkLeg (Γ.g.field h))
    (p' := fun h => isQuarkLeg ((Γ.relabel σV σH).g.field h))
    (fun h => by erw [relabel_field])).length_eq
  erw [List.length_map] at hlen
  have hall : ∀ (p : Fin Γ.g.nV → Bool) (p' : Fin (Γ.relabel σV σH).g.nV → Bool),
      (∀ v, p' (σV v) = p v) →
      (List.finRange (Γ.relabel σV σH).g.nV).all p' = (List.finRange Γ.g.nV).all p := by
    intro p p' hp
    apply Bool.eq_iff_iff.mpr
    simp only [List.all_eq_true, List.mem_finRange, true_implies]
    exact ⟨fun h v => hp v ▸ h (σV v), fun h v => by
      obtain ⟨w, rfl⟩ := σV.surjective v
      rw [hp]; exact h w⟩
  let validLeg {G : CutGraph nf} (h : Fin G.g.nH) : Bool :=
    match G.g.field h with
    | .quark _ | .antiquark _ => true
    | .gluon => !(G.g.kind (G.g.vtx (G.g.pair h)) == .target)
    | _ => false
  let endsAtTarget {G : CutGraph nf} (o : Option (Fin G.g.nH)) : Bool :=
    match o with
    | some h => G.g.kind (G.g.vtx (G.g.pair h)) == .target
    | none => false
  let covers {G : CutGraph nf} (w : List (Fin G.g.nH)) (v : Fin G.g.nV) : Bool :=
    G.g.kind v == .target || ((w.any fun h => G.g.vtx h == v) &&
      (match G.g.kind v with
       | .qqg _ | .current _ | .ctQuark _ _ | .ctCurrent _ _ => true
       | _ => false))
  let w := walkQuark Γ.g.nH a
  have hlegs : (hList (Γ.relabel σV σH) (σV vT)).all validLeg = (hList Γ vT).all validLeg := by
    refine ((hList_relabel_perm Γ σV σH vT).all_eq).trans ?_
    erw [List.all_map]
    apply List.all_congr rfl
    intro h
    change validLeg (G := Γ.relabel σV σH) (σH h) = validLeg (G := Γ) h
    dsimp only [validLeg]
    erw [relabel_field, relabel_pair, relabel_vtx, relabel_kind]
  have hend : endsAtTarget (G := Γ.relabel σV σH) (σH a :: w.map σH).getLast? =
      endsAtTarget (G := Γ) (a :: w).getLast? := by
    rw [← List.map_cons, List.getLast?_map]
    cases (a :: w).getLast? with
    | none => rfl
    | some h =>
      dsimp only [endsAtTarget, Option.map]
      erw [relabel_pair, relabel_vtx, relabel_kind]
  have hcover : (List.finRange (Γ.relabel σV σH).g.nV).all (covers (w.map σH)) =
      (List.finRange Γ.g.nV).all (covers w) := by
    apply hall
    intro v
    have hon : (w.map σH).any (fun h => (Γ.relabel σV σH).g.vtx h == σV v) =
        w.any (fun h => Γ.g.vtx h == v) := by
      rw [List.any_map]
      apply List.any_congr rfl
      intro h
      dsimp only [Function.comp_apply]
      erw [relabel_vtx]
      apply Bool.eq_iff_iff.mpr
      erw [beq_iff_eq, beq_iff_eq]
      exact σV.injective.eq_iff
    dsimp only [covers]
    erw [relabel_kind, hon]
  let guard (G : CutGraph nf) (v : Fin G.g.nV) (h : Fin G.g.nH)
      (tail : List (Fin G.g.nH)) : Bool :=
    ((hList G v).filter fun e => isQuarkLeg (G.g.field e)).length == 2 &&
      (hList G v).all validLeg && true && k.pdf.isNone &&
      endsAtTarget (G := G) (h :: tail).getLast? &&
      (List.finRange G.g.nV).all (covers tail)
  have hg : guard (Γ.relabel σV σH) (σV vT) (σH a) (w.map σH) = guard Γ vT a w := by
    dsimp only [guard]
    erw [hlen, hlegs, hend, hcover]
  simp only [openChain, ht₀] at ho
  erw [haf] at ho
  simp only [openChain, findTarget_relabel ht]
  erw [haf']
  dsimp only
  erw [walkQuark_unrelabel hu]
  change (if guard Γ vT a w then some (a :: w) else none) = some hs at ho
  change (if guard (Γ.relabel σV σH) (σV vT) (σH a) (w.map σH)
    then some (σH a :: w.map σH) else none) = some (hs.map σH)
  erw [hg]
  split at ho
  · rename_i hguard
    erw [ite_eq_left hguard]
    exact congrArg (Option.map (List.map σH)) ho
  · contradiction

/-- **[RG.11.d12b]** Relabelling reorders the left-to-right cut representatives. -/
theorem cutReps_relabel_perm :
    (cutReps (Γ := Γ.relabel σV σH)).Perm ((cutReps (Γ := Γ)).map σH) := by
  let p (G : CutGraph nf) (h : Fin G.g.nH) :=
    Canon.isCut G h && G.side (G.g.vtx h) && G.g.field h != .eikonal
  have h : (List.finRange (Γ.relabel σV σH).g.nH).Perm ((List.finRange Γ.g.nH).map σH) := by
    apply (List.perm_ext_iff_of_nodup (List.nodup_finRange _) ((List.nodup_finRange _).map
      σH.injective)).mpr
    intro h
    obtain ⟨a, rfl⟩ := σH.surjective h
    exact iff_of_true (List.mem_finRange _) (List.mem_map_of_mem (List.mem_finRange _))
  exact filter_perm_map h (p := p Γ) (p' := p (Γ.relabel σV σH)) (fun a => by
    dsimp only [p]
    erw [isCut_relabel, relabel_vtx, relabel_side, relabel_field])

/-- **[R.15a.3.p2i.h15]** A single physical cut keeps its left-to-right orientation under
relabelling. -/
theorem cutReps_relabel_singleton {c : Fin Γ.g.nH} (hc : cutReps (Γ := Γ) = [c]) :
    cutReps (Γ := Γ.relabel σV σH) = [σH c] := by
  have e := cutReps_relabel_perm (Γ := Γ) (σV := σV) (σH := σH)
  rw [hc] at e
  exact List.perm_singleton.mp e

/-- **[R.15a.3.p2i.h16]** A transported assignment has the original spin index on each leg. -/
theorem spin4_unrelabel (σ : Assign Γ) (h : Fin Γ.g.nH) :
    spin4 ((Γ.relabel σV σH).g.field (σH h))
      ((fun h' => σ (σH.symm h') : Assign (Γ.relabel σV σH)) (σH h)).1 =
    spin4 (Γ.g.field h) (σ h).1 := by
  change spin4 (Γ.g.field (σH.symm (σH h))) (σ (σH.symm (σH h))).1 = _
  rw [Equiv.symm_apply_apply]

/-- **[R.15a.3.p2i.h17]** Relabelling transports the spin restriction in the DIS assignment sum. -/
theorem tgtSpinOnly_unrelabel (σ : Assign Γ) :
    tgtSpinOnly (fun h' => σ (σH.symm h') : Assign (Γ.relabel σV σH)) ↔ tgtSpinOnly σ := by
  unfold tgtSpinOnly
  constructor
  · intro H h hk
    exact (spin4_unrelabel (σV := σV) (σH := σH) σ h).symm.trans
      (H (σH h) (by erw [relabel_vtx, relabel_kind]; exact hk))
  · intro H h' hk
    obtain ⟨h, rfl⟩ := σH.surjective h'
    exact (spin4_unrelabel (σV := σV) σ h).trans
      (H h (by erw [relabel_vtx, relabel_kind] at hk; exact hk))

/-- **[R.15a.3.p2i.h18]** The assignment sum can be reindexed along the half-edge permutation. -/
theorem sum_assign_unrelabel (F : Assign (Γ.relabel σV σH) → ℂ) :
    ∑ σ ∈ Finset.univ.filter (fun σ : Assign (Γ.relabel σV σH) => tgtSpinOnly σ), F σ =
      ∑ σ ∈ Finset.univ.filter (fun σ : Assign Γ => tgtSpinOnly σ),
        F (fun h => σ (σH.symm h)) := by
  classical
  rw [Finset.sum_filter, Finset.sum_filter]
  refine (Fintype.sum_equiv (Equiv.piCongrLeft' (fun h => HIdx Γ h) σH :
    Assign Γ ≃ Assign (Γ.relabel σV σH)) _ _ (fun σ => ?_)).symm
  change (if tgtSpinOnly σ then F (fun h => σ (σH.symm h)) else 0) = _
  have h := tgtSpinOnly_unrelabel (σV := σV) (σH := σH) σ
  split_ifs with h₁ h₂ h₂
  · rfl
  · exact (h₂ (h.2 h₁)).elim
  · exact (h₁ (h.1 h₂)).elim
  · rfl

/-- **[R.15a.3.p2i.h19]** The one-cut minus solve produces the same loop momenta before
and after pulling back a relabelled routing. -/
theorem assembleD_unrelabel_oneCut (k : Kin nf) (R : MomentumRouting (Γ.relabel σV σH))
    (c : Fin Γ.g.nH) (j₀ : Fin Γ.g.loops) (hj : ∀ j, j = j₀)
    (hc : cutReps (Γ := Γ) = [c]) (ha : R.loopCoeff (σH c) j₀ ≠ 0)
    (heik : eikCoord R j₀ = false) (ℓ : LoopMomenta Γ) :
    assembleD (Term.base k R) 0 0 ℓ 0 = assembleD (Term.base k R.unrelabel) 0 0 ℓ 0 := by
  have h₁ := lineMomentum_assembleD_of_oneCut (Term.base k R) (σH c) j₀ hj
    (cutReps_relabel_singleton hc) ha heik 0 ℓ 0
  have h₂ := lineMomentum_assembleD_of_oneCut (Term.base k R.unrelabel) c j₀ hj hc ha
    ((eikCoord_unrelabel R j₀).symm.trans heik) 0 ℓ 0
  have hcut : lineMomentum R k.q (σH c) (assembleD (Term.base k R) 0 0 ℓ 0) =
      lineMomentum R k.q (σH c) (assembleD (Γ := Γ) (Term.base k R.unrelabel) 0 0 ℓ 0) :=
    h₁.trans h₂.symm
  have hm := congrArg LC.minus hcut
  have hsum (g : Fin Γ.g.loops → ℝ) : ∑ j, g j = g j₀ :=
    Fintype.sum_eq_single j₀ (fun j h => (h (hj j)).elim)
  simp only [lineMomentum, lcAdd, zlin, lcZsmul] at hm
  erw [hsum, hsum] at hm
  have hm' := mul_left_cancel₀ (show (R.loopCoeff (σH c) j₀ : ℝ) ≠ 0 by exact_mod_cast ha)
    (add_right_cancel hm)
  funext j
  rw [hj j]
  exact congrArg (fun m => LC.mk (ℓ j₀).1 m (ℓ j₀).2) hm'

/-- **[R.15a.3.p2i.h20]** Once the one-cut pre-integrand transports at fixed loop momenta,
the cut Jacobian and solved momenta give transport of [GE.E29]. -/
theorem termEvalDAt_unrelabel_oneCut (k : Kin nf) (R : MomentumRouting (Γ.relabel σV σH))
    (c : Fin Γ.g.nH) (j₀ : Fin Γ.g.loops) (hj : ∀ j, j = j₀)
    (hc : cutReps (Γ := Γ) = [c])
    (ha : R.loopCoeff (σH c) j₀ = 1 ∨ R.loopCoeff (σH c) j₀ = -1)
    (heik : eikCoord R j₀ = false) (ℓ : LoopMomenta Γ) (η : ℝ) (ε : ℂ)
    (hpre : ∀ L : FullLoop Γ,
      preIntegrandD (Term.base k R) ⟨0, L, 0, true⟩ η (4 - 2 * ε) =
      preIntegrandD (Term.base k R.unrelabel) ⟨0, L, 0, true⟩ η (4 - 2 * ε)) :
    termEvalDAt (Term.base k R) false 0 0 ℓ η ε =
      termEvalDAt (Term.base k R.unrelabel) false 0 0 ℓ η ε := by
  have hne : R.loopCoeff (σH c) j₀ ≠ 0 := by
    rcases ha with h | h <;> simp [h]
  erw [termEvalDAt_base_of_oneCut k R (σH c) j₀ hj (cutReps_relabel_singleton hc) ha heik,
    termEvalDAt_base_of_oneCut k R.unrelabel c j₀ hj hc ha
      ((eikCoord_unrelabel R j₀).symm.trans heik),
    assembleD_unrelabel_oneCut k R c j₀ hj hc hne heik, hpre]
  rfl

/-- **[R.15a.3.p2i.h21]** Each line colour factor at a transported assignment is the
original line's factor. -/
theorem pairColorFactor_unrelabel (σ : Assign Γ) (h : Fin Γ.g.nH) :
    pairColorFactor (fun e => σ (σH.symm e) : Assign (Γ.relabel σV σH)) (σH h) =
      pairColorFactor σ h := by
  have hcol (e : Fin Γ.g.nH) :
      col3 ((Γ.relabel σV σH).g.field (σH e)) (σ (σH.symm (σH e))).2 =
        col3 (Γ.g.field e) (σ e).2 := by
    change col3 (Γ.g.field (σH.symm (σH e))) (σ (σH.symm (σH e))).2 = _
    rw [Equiv.symm_apply_apply]
  have hadj (e : Fin Γ.g.nH) :
      adjOf ((Γ.relabel σV σH).g.field (σH e)) (σ (σH.symm (σH e))).2 =
        adjOf (Γ.g.field e) (σ e).2 := by
    change adjOf (Γ.g.field (σH.symm (σH e))) (σ (σH.symm (σH e))).2 = _
    rw [Equiv.symm_apply_apply]
  unfold pairColorFactor
  erw [relabel_pair, hcol, hcol, hadj, hadj, relabel_field]

/-- **[R.15a.3.p2i.h22]** The product over line colour factors transports even when a
permutation swaps the lesser and greater labels of a pair. -/
theorem prod_pairColorFactor_unrelabel (σ : Assign Γ) (hfix : ∀ h, Γ.g.pair h ≠ h)
    (hsym : ∀ h, pairColorFactor σ (Γ.g.pair h) = pairColorFactor σ h) :
    ∏ h ∈ Finset.univ.filter (fun h : Fin (Γ.relabel σV σH).g.nH =>
      h < (Γ.relabel σV σH).g.pair h),
        pairColorFactor (fun e => σ (σH.symm e) : Assign (Γ.relabel σV σH)) h =
      ∏ h ∈ Finset.univ.filter (fun h : Fin Γ.g.nH => h < Γ.g.pair h), pairColorFactor σ h := by
  rw [prod_filter_lt_pair _ Γ.g.pair_invol hfix _ hsym (pairColorFactor_mul_self σ)]
  refine (prod_filter_lt_pair _ (Γ.relabel σV σH).g.pair_invol (fun y => ?_) _
    (fun y => ?_) (pairColorFactor_mul_self _)).trans
    (Fintype.prod_equiv σH _ _ fun h => (pairColorFactor_unrelabel (σV := σV) σ h).symm).symm
  · obtain ⟨h, rfl⟩ := σH.surjective y
    erw [relabel_pair]
    exact fun e => hfix h (σH.injective e)
  · obtain ⟨h, rfl⟩ := σH.surjective y
    erw [relabel_pair, pairColorFactor_unrelabel, pairColorFactor_unrelabel, hsym]

open MeasureTheory in
/-- **[R.15a.3.p2i.h23]** The affine change of loop variables preserves the integral
when the integrands agree at matching light-front cut momenta. -/
theorem integral_eq_of_lfMom_eq (R R' : MomentumRouting Γ) (q : LC) (c : Fin Γ.g.nH)
    (j₀ : Fin Γ.g.loops) (hj : ∀ j, j = j₀)
    (ha : R.loopCoeff c j₀ = 1 ∨ R.loopCoeff c j₀ = -1)
    (ha' : R'.loopCoeff c j₀ = 1 ∨ R'.loopCoeff c j₀ = -1)
    (F F' : LoopMomenta Γ → ℂ)
    (hF : ∀ ℓ ℓ', lfMom R q c ℓ = lfMom R' q c ℓ' → F ℓ = F' ℓ') :
    ∫ ℓ, F ℓ = ∫ ℓ', F' ℓ' := by
  let s : ℝ := (R'.loopCoeff c j₀ * R.loopCoeff c j₀ : ℤ)
  let w : LF.Momentum :=
    (↑(R'.loopCoeff c j₀ * (R.qCoeff c - R'.qCoeff c)) : ℝ) • (q.plus, q.perp)
  have hs : s = 1 ∨ s = -1 := by
    rcases ha with h | h <;> rcases ha' with h' | h' <;> simp [s, h, h']
  have hmatch (ℓ : LoopMomenta Γ) :
      lfMom R q c ℓ = lfMom R' q c (fun _ => s • ℓ j₀ + w) := by
    rw [lfMom_eq R q c j₀ hj, lfMom_eq R' q c j₀ hj]
    rcases ha with h | h <;> rcases ha' with h' | h' <;>
      simp only [s, w, h, h'] <;> push_cast <;> module
  exact (integral_congr_ae (ae_of_all _ fun ℓ => hF ℓ _ (hmatch ℓ))).trans
    (integral_comp_affine_loop j₀ hj j₀ hj F' s hs w)

/-- **[R.15a.3.p2i.h27]** Transport of any half-edge of a species when its slot is unique. -/
private theorem findField_unrelabel_of_le_one (v : Fin Γ.g.nV) (f : FieldKind nf) (n : ℕ)
    (hu : ((hList Γ v).filter fun h => Γ.g.field h = f).length ≤ 1) :
    findField (Γ.relabel σV σH) (σV v) f n = (findField Γ v f n).map σH := by
  cases n with
  | zero => exact findField_unrelabel v f hu
  | succ n =>
    have h := filter_perm_map (hList_relabel_perm Γ σV σH v)
      (p := fun h => decide (Γ.g.field h = f))
      (p' := fun h => decide ((Γ.relabel σV σH).g.field h = f))
      (fun a => by erw [relabel_field])
    have hl := h.length_eq.trans (List.length_map ..)
    unfold findField
    rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
    rfl

/-- **[R.15a.3.p2i.h28]** The slot half-edges [GE.E6b] of a vertex transport when every
species occurs at most once there. -/
theorem slotHE_unrelabel (v : Fin Γ.g.nV) (l : List (FieldKind nf)) (i : ℕ)
    (hu : ∀ f, ((hList Γ v).filter fun h => Γ.g.field h = f).length ≤ 1) :
    slotHE (Γ.relabel σV σH) (σV v) l i = (slotHE Γ v l i).map σH := by
  unfold slotHE
  cases l[i]? with
  | none => rfl
  | some f => exact findField_unrelabel_of_le_one v _ _ (hu _)

/-- **[R.15a.3.p2i.h29]** The vertex colour factor [GE.E33ab.t27] at a transported assignment
is the original one, at a vertex that is neither a PDF operator nor an eikonal vertex and
carries each species at most once. -/
theorem vertexColorFactor_unrelabel (t : Term Γ) (t' : Term (Γ.relabel σV σH))
    (hkin : t'.kin = t.kin) (σ : Assign Γ) (v : Fin Γ.g.nV) (hop : isPdfOp (Γ := Γ) v = false)
    (heik : Γ.g.kind v ≠ .eikonalG)
    (hu : ∀ f, ((hList Γ v).filter fun h => Γ.g.field h = f).length ≤ 1) :
    vertexColorFactor t' (fun e => σ (σH.symm e) : Assign (Γ.relabel σV σH)) (σV v) =
      vertexColorFactor t σ v := by
  have hop' : isPdfOp (Γ := Γ.relabel σV σH) (σV v) = false := by
    unfold isPdfOp at hop ⊢
    rw [relabel_kind]
    exact hop
  have hcol (e : Fin Γ.g.nH) :
      col3 ((Γ.relabel σV σH).g.field (σH e)) (σ (σH.symm (σH e))).2 =
        col3 (Γ.g.field e) (σ e).2 := by
    change col3 (Γ.g.field (σH.symm (σH e))) (σ (σH.symm (σH e))).2 = _
    rw [Equiv.symm_apply_apply]
  have hadj (e : Fin Γ.g.nH) :
      adjOf ((Γ.relabel σV σH).g.field (σH e)) (σ (σH.symm (σH e))).2 =
        adjOf (Γ.g.field e) (σ e).2 := by
    change adjOf (Γ.g.field (σH.symm (σH e))) (σ (σH.symm (σH e))).2 = _
    rw [Equiv.symm_apply_apply]
  unfold vertexColorFactor
  rw [relabel_kind, relabel_side, hop', hop, hkin]
  simp only [heik, ite_false, Bool.false_eq_true]
  split_ifs with ht
  · rfl
  cases Model.SM.slotKinds (Γ.g.kind v) with
  | none => rfl
  | some l =>
    dsimp only
    rw [slotHE_unrelabel v l 1 hu, slotHE_unrelabel v l 0 hu]
    generalize Model.SM.lineRule (V := Fin 4 → ℂ) ⟨nf, t.kin.charge, t.kin.gaugeParam⟩
      (4 * Real.pi) 1 0 (Γ.side v) (Γ.g.kind v) (fun _ => 0) (fun _ => 0) 0 = L
    rcases L with _ | ⟨_, colF⟩
    · -- no fermion-line rule: the bosonic colour part [N.R3c] (B85 (A))
      cases Model.SM.bosonColor (Γ.g.kind v) with
      | none => cases slotHE Γ v l 1 <;> cases slotHE Γ v l 0 <;> rfl
      | some c =>
        cases slotHE Γ v l 1 <;> cases slotHE Γ v l 0 <;>
        · show c _ = c _
          congr 1
          funext i
          rw [slotHE_unrelabel v l i hu]
          cases slotHE Γ v l i with
          | none => rfl
          | some h => exact hadj h
    cases slotHE Γ v l 1 <;> cases slotHE Γ v l 0 <;> try rfl
    show colF _ _ _ = colF _ _ _
    refine congr (congr (congrArg colF ?_) (hcol _)) (hcol _)
    funext i
    rw [slotHE_unrelabel v l i hu]
    cases slotHE Γ v l i with
    | none => rfl
    | some h => exact hadj h

/-- **[R.15a.3.p2i.h35]** The propagator momentum [GE.12c] of a relabelled base term on the image of a half-edge is that of the pulled-back routing. -/
theorem propMom_base_unrelabel (k : Kin nf) (R : MomentumRouting (Γ.relabel σV σH))
    (h : Fin Γ.g.nH) (L : FullLoop Γ) :
    (Term.base k R).propMom (σH h) L = (Term.base k R.unrelabel).propMom h L := by
  simp only [Term.propMom, Term.base]
  rfl

/-- **[R.15a.3.p2i.h36]** The regulated coefficient [GE.E21a] transports along the half-edge permutation. -/
theorem ltCoeff_base_unrelabel (k : Kin nf) (R : MomentumRouting (Γ.relabel σV σH))
    (dir : Fin Γ.g.loops → ℤ) (h : Fin Γ.g.nH) :
    ltCoeff (Term.base k R) dir (σH h) = ltCoeff (Term.base k R.unrelabel) dir h := by
  simp only [ltCoeff]
  erw [propMom_base_unrelabel (σV := σV) k R h (fun _ => ⟨0, 0, 0⟩),
    propMom_base_unrelabel (σV := σV) k R h
      (fun j => ⟨0, 0, ((dir j : ℤ) : ℝ) • EuclideanSpace.single 0 1⟩)]

/-- **[R.15a.3.p2i.h37]** The quark line [GE.E22] of a relabelled base term on the image of a half-edge is that of the pulled-back routing. -/
theorem quarkLineD_base_unrelabel (k : Kin nf) (R : MomentumRouting (Γ.relabel σV σH))
    (H : HardSplit (Γ.relabel σV σH)) (η : ℝ) (ho : Fin Γ.g.nH) :
    quarkLineD (Term.base k R) H η (σH ho) = quarkLineD (Term.base k R.unrelabel) ⟨H.dir, H.loops, H.lsq, H.extra⟩ η ho := by
  have hpo := propMom_base_unrelabel (σV := σV) k R ho H.loops
  have hlo := ltCoeff_base_unrelabel (σV := σV) k R H.dir ho
  simp only [quarkLineD, relabel_pair, relabel_vtx, relabel_kind, relabel_side, isCut_relabel,
    sqD, momLine]
  cases hs : Γ.side (Γ.g.vtx ho) <;>
    simp only [Bool.false_eq_true, ite_true, ite_false, hpo, hlo] <;> rfl

/-- **[R.15a.3.p2i.h38]** The counterterm vertex line [GE.E24i] transports along the half-edge permutation. -/
theorem ctVertexLineD_base_unrelabel (k : Kin nf) (R : MomentumRouting (Γ.relabel σV σH))
    (H : HardSplit (Γ.relabel σV σH)) (pm : PhotonMode) (ho : Fin Γ.g.nH) :
    ctVertexLineD (Term.base k R) H pm (σH ho) =
      ctVertexLineD (Term.base k R.unrelabel) ⟨H.dir, H.loops, H.lsq, H.extra⟩ pm ho := by
  have hvo : (Term.base k R).vertexMom (σH ho) H.loops =
      (Term.base k R.unrelabel).vertexMom ho H.loops := by
    simp only [Term.vertexMom, Term.base]
    rfl
  have hlo := ltCoeff_base_unrelabel (σV := σV) k R H.dir ho
  simp only [ctVertexLineD, relabel_vtx, relabel_kind, relabel_side, momLine]
  cases Γ.g.kind (Γ.g.vtx ho) <;> (try simp only [hvo, hlo]) <;> rfl

/-- **[R.15a.3.p2i.h39]** Without gluon terms, the vertex line [GE.E24c] transports along the vertex permutation. -/
theorem vertexLineD_nil_unrelabel (k : Kin nf) (R : MomentumRouting (Γ.relabel σV σH))
    (pm : PhotonMode) (v : Fin Γ.g.nV) :
    vertexLineD (Term.base k R) pm [] (σV v) = vertexLineD (Term.base k R.unrelabel) pm [] v := by
  simp only [vertexLineD, relabel_kind, relabel_side, List.find?_nil]
  rcases Γ.g.kind v <;> try rfl
  all_goals (congr 1; repeat' split)
  all_goals rfl

/-- **[R.15a.3.p2i.h40]** Without gluon terms, the chain factors [GE.E24f] along the transported flow are those of the pulled-back routing. -/
theorem chainElemsD_nil_unrelabel (k : Kin nf) (R : MomentumRouting (Γ.relabel σV σH))
    (H : HardSplit (Γ.relabel σV σH)) (η : ℝ) (pm : PhotonMode) (hs : List (Fin Γ.g.nH)) :
    chainElemsD (Term.base k R) H η pm (hs.map σH) [] =
      chainElemsD (Term.base k R.unrelabel) ⟨H.dir, H.loops, H.lsq, H.extra⟩ η pm hs [] := by
  cases hs with
  | nil => rfl
  | cons h0 rest =>
    show chainElemsD (Term.base k R) H η pm (σH h0 :: rest.map σH) [] = _
    simp only [chainElemsD]
    erw [← List.map_reverse, List.flatMap_map]
    simp only [quarkLineD_base_unrelabel, ctVertexLineD_base_unrelabel,
      relabel_vtx, vertexLineD_nil_unrelabel]


/-- **[R.15a.3.p2i.h41]** A graph without gluon half-edges has no gluon representatives [GE.E24a]. -/
theorem gluonReps_eq_nil (hg : ∀ h, Γ.g.field h ≠ .gluon) : gluonReps (Γ := Γ) = [] := by
  simp only [gluonReps, List.filter_eq_nil_iff, Bool.and_eq_true, beq_iff_eq, not_and]
  exact fun h _ _ => hg h

/-- **[R.15a.3.p2i.h42]** Without gluon half-edges, the chain matrix [GE.E24l] is the matrix of the bare chain line. -/
theorem chainMatTD_eq_of_noGluon (t : Term Γ) (H : HardSplit Γ) (η : ℝ) (d : ℂ)
    (pm : PhotonMode) (hs : List (Fin Γ.g.nH)) (μT : Fin Γ.g.nH → Fin 4)
    (hg : ∀ h, Γ.g.field h ≠ .gluon) :
    chainMatTD t H η d pm hs μT = flatMatD H d (chainLineD t H η pm hs []) := by
  simp [chainMatTD, innerGluonReps, tgtGluonReps, gluonReps_eq_nil hg]

/-- **[R.15a.3.p2i.h43]** Without gluon half-edges, the chain matrix [GE.E24l] of a relabelled base term along the transported flow is that of the pulled-back routing. -/
theorem chainMatTD_base_unrelabel_of_noGluon (k : Kin nf) (R : MomentumRouting (Γ.relabel σV σH))
    (H : HardSplit (Γ.relabel σV σH)) (η : ℝ) (d : ℂ) (pm : PhotonMode)
    (hs : List (Fin Γ.g.nH)) (μT : Fin Γ.g.nH → Fin 4) (μT' : Fin Γ.g.nH → Fin 4)
    (hg : ∀ h, Γ.g.field h ≠ .gluon) :
    chainMatTD (Term.base k R) H η d pm (hs.map σH) μT =
      chainMatTD (Term.base k R.unrelabel) ⟨H.dir, H.loops, H.lsq, H.extra⟩ η d pm hs μT' := by
  have e1 := chainMatTD_eq_of_noGluon (Term.base k R) H η d pm (hs.map σH) μT
    (fun h => hg (σH.symm h) : ∀ h, (Γ.relabel σV σH).g.field h ≠ .gluon)
  have e2 := chainMatTD_eq_of_noGluon (Term.base k R.unrelabel) ⟨H.dir, H.loops, H.lsq, H.extra⟩
    η d pm hs μT' hg
  refine e1.trans (Eq.trans ?_ e2.symm)
  simp only [chainLineD]
  erw [chainElemsD_nil_unrelabel]
  rfl

end DISFact.GE

namespace DISFact.CtGraphs

open DISFact.GE

/-- **[R.15a.3.p2i.h24]** A counterterm handbag has at most one quark slot of each
flavour at every vertex. -/
private theorem quarkSlots_ctHandbag {nf : ℕ} (f : Fin nf) {Γ : CutGraph nf}
    (hΓ : Γ = ctCurrentLeft f ∨ Γ = ctCurrentRight f ∨ Γ = ctQuarkLeft f ∨ Γ = ctQuarkRight f ∨
      Γ = antiCtCurrentLeft f ∨ Γ = antiCtCurrentRight f ∨ Γ = antiCtQuarkLeft f ∨
      Γ = antiCtQuarkRight f) :
    ∀ v f', ((hList Γ v).filter fun h => Γ.g.field h = .quark f').length ≤ 1 := by
  rcases hΓ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    intro v f' <;> fin_cases v <;> by_cases hf : f = f' <;>
    simp (config := {decide := true}) [hList, List.finRange_succ, FieldKind.dual, hf]

/-- **[R.15a.3.p2i.h25]** The open chain of every relabelled counterterm handbag is the
half-edge image of the chain at its pulled-back routing. -/
theorem openChain_ctHandbag_relabel {nf : ℕ} (f : Fin nf) {Γ : CutGraph nf}
    (hΓ : Γ = ctCurrentLeft f ∨ Γ = ctCurrentRight f ∨ Γ = ctQuarkLeft f ∨ Γ = ctQuarkRight f ∨
      Γ = antiCtCurrentLeft f ∨ Γ = antiCtCurrentRight f ∨ Γ = antiCtQuarkLeft f ∨
      Γ = antiCtQuarkRight f)
    {σV : Equiv.Perm (Fin Γ.g.nV)} {σH : Equiv.Perm (Fin Γ.g.nH)}
    (k : Kin nf) (hk : k.pdf = none) (R : MomentumRouting (Γ.relabel σV σH)) :
    ∃ hs, openChain (Term.base k R.unrelabel) = some hs ∧
      openChain (Term.base k R) = some (hs.map σH) := by
  have hn : 0 < Γ.g.nV := by
    rcases hΓ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  let vT : Fin Γ.g.nV := ⟨0, hn⟩
  have ht : ∀ v, Γ.g.kind v = .target ↔ v = vT := by
    dsimp only [vT]
    rcases hΓ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      intro v <;> fin_cases v <;> simp (config := {decide := true})
  have ha : ∃ a, ((hList Γ vT).filter fun h =>
      match Γ.g.field h with | .quark _ => true | _ => false) = [a] := by
    dsimp only [vT]
    rcases hΓ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (config := {decide := true}) [hList, List.finRange_succ, List.filter, FieldKind.dual]
  have ho : ∃ hs, openChain (Term.base k R.unrelabel) = some hs := by
    rcases hΓ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (config := {decide := true}) [openChain, Term.base, hList, walkQuark, nextQuark,
        findField, List.finRange_succ, List.find?, List.filter, FieldKind.dual, hk]
  obtain ⟨a, ha⟩ := ha
  obtain ⟨hs, ho⟩ := ho
  exact ⟨hs, ho, openChain_unrelabel k R ht ha (quarkSlots_ctHandbag f hΓ) ho⟩

/-- **[R.15a.3.p2i.h26]** No walk in a counterterm handbag returns to its initial half-edge,
so the closed-loop count vanishes in every labelling. -/
theorem closedFermionLoops_ctHandbag_relabel {nf : ℕ} (f : Fin nf) {Γ : CutGraph nf}
    (hΓ : Γ = ctCurrentLeft f ∨ Γ = ctCurrentRight f ∨ Γ = ctQuarkLeft f ∨ Γ = ctQuarkRight f ∨
      Γ = antiCtCurrentLeft f ∨ Γ = antiCtCurrentRight f ∨ Γ = antiCtQuarkLeft f ∨
      Γ = antiCtQuarkRight f)
    (σV : Equiv.Perm (Fin Γ.g.nV)) (σH : Equiv.Perm (Fin Γ.g.nH)) :
    closedFermionLoops (Γ := Γ.relabel σV σH) = 0 ∧ closedFermionLoops (Γ := Γ) = 0 := by
  have hacyclic : ∀ h : Fin Γ.g.nH, h ∉ walkQuark Γ.g.nH h := by
    rcases hΓ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      intro h <;> fin_cases h <;> simp (config := {decide := true})
        [walkQuark, nextQuark, findField, hList, List.finRange_succ, List.filter, FieldKind.dual]
  have hacyclic' : ∀ h : Fin (Γ.relabel σV σH).g.nH, h ∉ walkQuark (Γ.relabel σV σH).g.nH h := by
    intro h
    obtain ⟨a, rfl⟩ := σH.surjective h
    erw [walkQuark_unrelabel (quarkSlots_ctHandbag f hΓ)]
    intro hm
    obtain ⟨b, hb, he⟩ := List.mem_map.mp hm
    exact hacyclic a (σH.injective he ▸ hb)
  have hz : closedFermionLoops (Γ := Γ) = 0 := by
    rcases hΓ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    iterate 4 exact closedFermionLoops_eq_zero_of_oneWay (a := false) hacyclic rfl
    iterate 4 exact closedFermionLoops_eq_zero_of_oneWay (a := true) hacyclic rfl
  exact ⟨(closedFermionLoops_relabel_of_acyclic σV σH hacyclic' hacyclic).trans hz, hz⟩

/-- **[R.15a.3.p2i.h34]** A list whose image is duplicate-free has at most one element of
each image value. -/
private theorem filter_length_le_one_of_nodup {α β : Type*} [DecidableEq β] (l : List α)
    (g : α → β) (hn : (l.map g).Nodup) (b : β) :
    (l.filter fun a => g a = b).length ≤ 1 := by
  have h := List.nodup_iff_count_le_one.mp hn b
  rw [List.count_eq_length_filter, List.filter_map, List.length_map] at h
  exact (congrArg List.length (List.filter_congr fun a _ => by
    by_cases hab : g a = b <;> simp [hab])).le.trans h

/-- **[R.15a.3.p2i.h30]** Each line colour factor of a counterterm handbag is symmetric in
the two half-edges of the line. -/
theorem pairColorFactor_pair_ctHandbag {nf : ℕ} (f : Fin nf) {Γ : CutGraph nf}
    (hΓ : Γ = ctCurrentLeft f ∨ Γ = ctCurrentRight f ∨ Γ = ctQuarkLeft f ∨ Γ = ctQuarkRight f ∨
      Γ = antiCtCurrentLeft f ∨ Γ = antiCtCurrentRight f ∨ Γ = antiCtQuarkLeft f ∨
      Γ = antiCtQuarkRight f)
    (σ : Assign Γ) (h : Fin Γ.g.nH) :
    pairColorFactor σ (Γ.g.pair h) = pairColorFactor σ h := by
  rcases hΓ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    unfold pairColorFactor <;> fin_cases h <;> simp [FieldKind.dual] <;>
    split_ifs <;> simp_all [eq_comm]

/-- **[R.15a.3.p2i.h31]** The line part of the colour factor [GE.E25] of a relabelled
counterterm handbag at the transported assignment is that of the handbag. -/
theorem prod_pairColorFactor_ctHandbag_relabel {nf : ℕ} (f : Fin nf) {Γ : CutGraph nf}
    (hΓ : Γ = ctCurrentLeft f ∨ Γ = ctCurrentRight f ∨ Γ = ctQuarkLeft f ∨ Γ = ctQuarkRight f ∨
      Γ = antiCtCurrentLeft f ∨ Γ = antiCtCurrentRight f ∨ Γ = antiCtQuarkLeft f ∨
      Γ = antiCtQuarkRight f)
    (σV : Equiv.Perm (Fin Γ.g.nV)) (σH : Equiv.Perm (Fin Γ.g.nH)) (σ : Assign Γ) :
    ∏ h ∈ Finset.univ.filter (fun h : Fin (Γ.relabel σV σH).g.nH =>
      h < (Γ.relabel σV σH).g.pair h),
        pairColorFactor (fun e => σ (σH.symm e) : Assign (Γ.relabel σV σH)) h =
      ∏ h ∈ Finset.univ.filter (fun h : Fin Γ.g.nH => h < Γ.g.pair h), pairColorFactor σ h := by
  refine prod_pairColorFactor_unrelabel σ (fun h => ?_) (pairColorFactor_pair_ctHandbag f hΓ σ)
  rcases hΓ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    fin_cases h <;> simp (config := {decide := true})

/-- **[R.15a.3.p2i.h32]** Every vertex of a counterterm handbag carries each species at most
once, and none is a PDF operator or an eikonal vertex. -/
theorem slots_ctHandbag {nf : ℕ} (f : Fin nf) {Γ : CutGraph nf}
    (hΓ : Γ = ctCurrentLeft f ∨ Γ = ctCurrentRight f ∨ Γ = ctQuarkLeft f ∨ Γ = ctQuarkRight f ∨
      Γ = antiCtCurrentLeft f ∨ Γ = antiCtCurrentRight f ∨ Γ = antiCtQuarkLeft f ∨
      Γ = antiCtQuarkRight f) (v : Fin Γ.g.nV) :
    isPdfOp (Γ := Γ) v = false ∧ Γ.g.kind v ≠ .eikonalG ∧
      ∀ f', ((hList Γ v).filter fun h => Γ.g.field h = f').length ≤ 1 := by
  have hn : ((hList Γ v).map Γ.g.field).Nodup := by
    rcases hΓ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      fin_cases v <;> simp (config := {decide := true}) [hList, List.finRange_succ, FieldKind.dual]
  refine ⟨?_, ?_, filter_length_le_one_of_nodup _ _ hn⟩ <;>
    rcases hΓ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    fin_cases v <;> simp (config := {decide := true}) [isPdfOp]

/-- **[R.15a.3.p2i.h33]** The colour factor [GE.E25] of a relabelled counterterm handbag at
the transported assignment is that of the handbag. -/
theorem colorFactorD_ctHandbag_relabel {nf : ℕ} (f : Fin nf) {Γ : CutGraph nf}
    (hΓ : Γ = ctCurrentLeft f ∨ Γ = ctCurrentRight f ∨ Γ = ctQuarkLeft f ∨ Γ = ctQuarkRight f ∨
      Γ = antiCtCurrentLeft f ∨ Γ = antiCtCurrentRight f ∨ Γ = antiCtQuarkLeft f ∨
      Γ = antiCtQuarkRight f)
    (σV : Equiv.Perm (Fin Γ.g.nV)) (σH : Equiv.Perm (Fin Γ.g.nH))
    (t : Term Γ) (t' : Term (Γ.relabel σV σH)) (hkin : t'.kin = t.kin) (σ : Assign Γ) :
    colorFactorD t' (fun e => σ (σH.symm e) : Assign (Γ.relabel σV σH)) = colorFactorD t σ := by
  refine (colorFactorD_eq_prod t' _).trans (Eq.trans ?_ (colorFactorD_eq_prod t σ).symm)
  rw [prod_pairColorFactor_ctHandbag_relabel f hΓ]
  congr 1
  refine (Fintype.prod_equiv σV _ _ fun v => ?_).symm
  obtain ⟨hop, heik, hu⟩ := slots_ctHandbag f hΓ v
  exact (vertexColorFactor_unrelabel t t' hkin σ v hop heik hu).symm

/-- **[R.15a.3.p2i.h44]** The pre-integrand [GE.E26] of a relabelled counterterm handbag equals that of the pulled-back routing at the same hard split. -/
theorem preIntegrandD_ctHandbag_relabel {nf : ℕ} (f : Fin nf) {Γ : CutGraph nf}
    (hΓ : Γ = ctCurrentLeft f ∨ Γ = ctCurrentRight f ∨ Γ = ctQuarkLeft f ∨ Γ = ctQuarkRight f ∨
      Γ = antiCtCurrentLeft f ∨ Γ = antiCtCurrentRight f ∨ Γ = antiCtQuarkLeft f ∨
      Γ = antiCtQuarkRight f)
    {σV : Equiv.Perm (Fin Γ.g.nV)} {σH : Equiv.Perm (Fin Γ.g.nH)}
    (k : Kin nf) (hk : k.pdf = none) (R : MomentumRouting (Γ.relabel σV σH))
    (H : HardSplit (Γ.relabel σV σH)) (η : ℝ) (d : ℂ) :
    preIntegrandD (Term.base k R) H η d =
      preIntegrandD (Term.base k R.unrelabel) ⟨H.dir, H.loops, H.lsq, H.extra⟩ η d := by
  have hn : 0 < Γ.g.nV := by
    rcases hΓ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  let vT : Fin Γ.g.nV := ⟨0, hn⟩
  have ht : ∀ v, Γ.g.kind v = .target ↔ v = vT := by
    dsimp only [vT]
    rcases hΓ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      intro v <;> fin_cases v <;> simp (config := {decide := true})
  have hT : ∃ a c, (hList Γ vT).Perm [a, c] ∧ Γ.side (Γ.g.vtx (Γ.g.pair a)) = true ∧
      Γ.side (Γ.g.vtx (Γ.g.pair c)) = false := by
    dsimp only [vT]
    rcases hΓ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨_, _, .refl _, by simp (config := {decide := true}), by simp (config := {decide := true})⟩
  obtain ⟨a, c, hp, ha, hc⟩ := hT
  have hg : ∀ h, Γ.g.field h ≠ .gluon := by
    rcases hΓ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      intro h <;> fin_cases h <;> simp (config := {decide := true}) [FieldKind.dual]
  obtain ⟨hs, h1, h2⟩ := openChain_ctHandbag_relabel f hΓ (σV := σV) k hk R
  obtain ⟨hz1, hz2⟩ := closedFermionLoops_ctHandbag_relabel f hΓ σV σH
  have hf1 := findTarget_relabel (σV := σV) (σH := σH) ht
  have hf2 : ((List.finRange Γ.g.nV).find? fun v => Γ.g.kind v == .target) = some vT :=
    find?_eq_some_of_unique (List.mem_finRange _) (by simp [(ht vT).2 rfl])
      (fun v _ hv => (ht v).1 (by simpa using hv))
  unfold preIntegrandD
  have hp1 : (Term.base k R).kin.pdf.isSome = false := by simp [Term.base, hk]
  have hp2 : (Term.base k R.unrelabel).kin.pdf.isSome = false := by simp [Term.base, hk]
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
  rw [hz1, hz2]
  split
  rotate_left
  · rename_i hne
    exact (hne _ _ rfl rfl).elim
  rename_i h0' hk'' e1 e2
  obtain rfl : σH h0 = h0' := Option.some.inj e1
  obtain rfl : σH hk' = hk'' := Option.some.inj e2
  rw [sum_assign_unrelabel]
  refine congrArg₂ (· * ·) rfl (Finset.sum_congr rfl fun σ _ => ?_)
  simp only [Term.factorTerm_base]
  rw [colorFactorD_ctHandbag_relabel f hΓ σV σH (Term.base k R.unrelabel) (Term.base k R) rfl σ,
    targetFactor_unrelabel_two k R σ H.loops vT hp ha hc]
  refine congrArg₂ (· * ·) rfl ?_
  beta_reduce
  have hM := fun pm => chainMatTD_base_unrelabel_of_noGluon (σV := σV) k R H η d pm hs
    (fun h => spin4 ((Γ.relabel σV σH).g.field h) (σ (σH.symm h)).1)
    (fun h => spin4 (Γ.g.field h) (σ h).1) hg
  have key : ∀ (A₁ A₂ B₁ B₂ : Matrix (Fin 4) (Fin 4) ℂ) (i j i' j' : Fin 4) (c₁ c₂ : ℂ),
      A₁ = B₁ → A₂ = B₂ → i = i' → j = j' →
        ((-c₁) • A₁ + c₂ • A₂) i j = ((-c₁) • B₁ + c₂ • B₂) i' j' := by
    rintro _ _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl
    rfl
  exact key _ _ _ _ _ _ _ _ _ _ (hM .metric) (hM .momenta)
    (by simp only [CutGraph.relabel]; repeat erw [Equiv.symm_apply_apply])
    (by simp only [CutGraph.relabel]; repeat erw [Equiv.symm_apply_apply])

/-- **[R.15a.3.p2i.h45]** [GE.E29] of a relabelled counterterm handbag at fixed loop momenta
equals that of the pulled-back routing, for a one-cut, one-loop routing. -/
theorem termEvalDAt_ctHandbag_relabel {nf : ℕ} (f : Fin nf) {Γ : CutGraph nf}
    (hΓ : Γ = ctCurrentLeft f ∨ Γ = ctCurrentRight f ∨ Γ = ctQuarkLeft f ∨ Γ = ctQuarkRight f ∨
      Γ = antiCtCurrentLeft f ∨ Γ = antiCtCurrentRight f ∨ Γ = antiCtQuarkLeft f ∨
      Γ = antiCtQuarkRight f)
    {σV : Equiv.Perm (Fin Γ.g.nV)} {σH : Equiv.Perm (Fin Γ.g.nH)}
    (k : Kin nf) (hk : k.pdf = none) (R : MomentumRouting (Γ.relabel σV σH))
    (c : Fin Γ.g.nH) (j₀ : Fin Γ.g.loops) (hj : ∀ j, j = j₀)
    (hc : cutReps (Γ := Γ) = [c])
    (ha : R.loopCoeff (σH c) j₀ = 1 ∨ R.loopCoeff (σH c) j₀ = -1)
    (heik : eikCoord R j₀ = false) (ℓ : LoopMomenta Γ) (η : ℝ) (ε : ℂ) :
    termEvalDAt (Term.base k R) false 0 0 ℓ η ε =
      termEvalDAt (Term.base k R.unrelabel) false 0 0 ℓ η ε :=
  termEvalDAt_unrelabel_oneCut k R c j₀ hj hc ha heik ℓ η ε fun L =>
    preIntegrandD_ctHandbag_relabel f hΓ k hk R ⟨0, L, 0, true⟩ η (4 - 2 * ε)

end DISFact.CtGraphs
