import DISFact.Assembly.RelabelChainMat

/-!
# [R.15a.3.p2.v59u]–[R.15a.3.p2.v59x] The pre-integrand of an unprojected term transports (V6)

`preIntegrandD_unrelabel_oneGluon`: [GE.E26] of a term of `Γ.relabel σV σH` without pair projection
equals that of the pulled-back term, for a graph with one gluon line, not at the target, a two-leg
target and one open chain. This is `hpre` of [R.15a.3.p2.v58] on the unprojected terms.
-/

namespace DISFact.GE

open Chain

variable {nf : ℕ} {Γ : CutGraph nf} {σV : Equiv.Perm (Fin Γ.g.nV)} {σH : Equiv.Perm (Fin Γ.g.nH)}

/-- **[R.15a.3.p2.v59u]** The colour factor [GE.E25] transports if every vertex carries each species
at most once and the line colour factors are symmetric (general form of [R.15a.3.p2i.h33]). -/
theorem colorFactorD_unrelabel_slots
    (hsl : ∀ v, isPdfOp (Γ := Γ) v = false ∧ Γ.g.kind v ≠ .eikonalG ∧
      ∀ f, ((hList Γ v).filter fun h => Γ.g.field h = f).length ≤ 1)
    (hfix : ∀ h, Γ.g.pair h ≠ h)
    (hsym : ∀ (σ : Assign Γ) h, pairColorFactor σ (Γ.g.pair h) = pairColorFactor σ h)
    (t : Term Γ) (t' : Term (Γ.relabel σV σH)) (hkin : t'.kin = t.kin) (σ : Assign Γ) :
    colorFactorD t' (fun e => σ (σH.symm e) : Assign (Γ.relabel σV σH)) = colorFactorD t σ := by
  refine (colorFactorD_eq_prod t' _).trans (Eq.trans ?_ (colorFactorD_eq_prod t σ).symm)
  rw [prod_pairColorFactor_unrelabel σ hfix (hsym σ)]
  congr 1
  refine (Fintype.prod_equiv σV _ _ fun v => ?_).symm
  obtain ⟨hop, heik, hu⟩ := hsl v
  exact (vertexColorFactor_unrelabel t t' hkin σ v hop heik hu).symm

/-- **[R.15a.3.p2.v59v]** The target factor [GE.E11] of a term whose target vertex is not
substituted and whose blob argument is not mapped is that of the base term. -/
theorem targetFactor_eq_base {Γ : CutGraph nf} (t : Term Γ) (σ : Assign Γ) (L : FullLoop Γ)
    (vT : Fin Γ.g.nV) (hb : t.blobMap = none) (hs : t.vsub vT = MomSub.id Γ) :
    targetFactor t σ L vT = targetFactor (Term.base t.kin t.route) σ L vT := by
  have hm : ∀ h ∈ targetFactorEdges t vT,
      t.vertexMom h L = (Term.base t.kin t.route).vertexMom h L := by
    intro h hh
    have hv : Γ.g.vtx h = vT := by
      simpa [hList] using (mem_targetFactorEdges t vT h).1 hh
    simp only [Term.vertexMom, hv, hs]
    rfl
  unfold targetFactor
  rw [show targetFactorEdges (Term.base t.kin t.route) vT = targetFactorEdges t vT from rfl]
  refine congrArg (fermionOrderSign t vT * ·) ?_
  revert hm
  generalize targetFactorEdges t vT = l
  intro hm
  unfold targetFactorOn
  dsimp only
  refine congrArg (fun m => t.kin.T.amp _ m _ _) (funext fun j => ?_)
  rw [hm _ (List.get_mem _ _), hb]
  rfl

/-- **[R.15a.3.p2.v59v]** The target factor [GE.E11] transports for such a term and a target with
one leg on each side of the cut. -/
theorem targetFactor_unrelabel_term (t : Term (Γ.relabel σV σH)) (σ : Assign Γ) (L : FullLoop Γ)
    {vT : Fin Γ.g.nV} (hb : t.blobMap = none) (hs : t.vsub (σV vT) = MomSub.id _)
    {a c : Fin Γ.g.nH} (hp : (hList Γ vT).Perm [a, c])
    (ha : Γ.side (Γ.g.vtx (Γ.g.pair a)) = true) (hc : Γ.side (Γ.g.vtx (Γ.g.pair c)) = false) :
    targetFactor t (fun h' => σ (σH.symm h') : Assign (Γ.relabel σV σH)) L (σV vT) =
      targetFactor t.unrelabel σ L vT := by
  have hb' : t.unrelabel.blobMap = none := congrArg (Option.map σH.symm) hb
  exact (targetFactor_eq_base t _ L _ hb hs).trans
    ((targetFactor_unrelabel_two t.kin t.route σ L vT hp ha hc).trans
      (targetFactor_eq_base t.unrelabel σ L vT hb' hs).symm)

/-- **[R.15a.3.p2.v59w]** Without pair projections the open chain [GE.E24] is that of the base
term. -/
theorem openChain_eq_base {Γ : CutGraph nf} (t : Term Γ) (hp : t.pairProj = []) :
    openChain t = openChain (Term.base t.kin t.route) := by
  unfold openChain
  rw [hp]
  rfl

/-- **[R.15a.3.p2.v59w]** Relabelling-invariant facts on a graph with one open chain `hs` and one
gluon line (representative `r`) that joins two of its vertices; checked on each vertex skeleton. -/
structure OneGluonChain (Γ : CutGraph nf) (vT : Fin Γ.g.nV) (r : Fin Γ.g.nH)
    (hs : List (Fin Γ.g.nH)) : Prop where
  line : OneGluonLine Γ r
  target : ∀ v, Γ.g.kind v = .target ↔ v = vT
  legs : ∃ a c, (hList Γ vT).Perm [a, c] ∧ Γ.side (Γ.g.vtx (Γ.g.pair a)) = true ∧
    Γ.side (Γ.g.vtx (Γ.g.pair c)) = false
  start : ∃ a, ((hList Γ vT).filter fun h =>
    match Γ.g.field h with | .quark _ => true | _ => false) = [a]
  slots : ∀ v, isPdfOp (Γ := Γ) v = false ∧ Γ.g.kind v ≠ .eikonalG ∧
    ∀ f, ((hList Γ v).filter fun h => Γ.g.field h = f).length ≤ 1
  colour : ∀ (σ : Assign Γ) h, pairColorFactor σ (Γ.g.pair h) = pairColorFactor σ h
  acyclic : ∀ h : Fin Γ.g.nH, h ∉ walkQuark Γ.g.nH h
  verts : ChainVerts r hs
  sign : (chainSg (Γ := Γ) (-1) hs).prod = 1
  chain : ∀ (k : Kin nf) (R : MomentumRouting Γ), k.pdf = none →
    openChain (Term.base k R) = some hs

/-- **[R.15a.3.p2.v59w]** No closed fermion loop, in every labelling. -/
theorem OneGluonChain.loops {vT : Fin Γ.g.nV} {r : Fin Γ.g.nH} {hs : List (Fin Γ.g.nH)}
    (hG : OneGluonChain Γ vT r hs) :
    closedFermionLoops (Γ := Γ.relabel σV σH) = closedFermionLoops (Γ := Γ) := by
  have hz : ∀ G : CutGraph nf, (∀ h : Fin G.g.nH, h ∉ walkQuark G.g.nH h) →
      closedFermionLoops (Γ := G) = 0 := by
    intro G ha
    unfold closedFermionLoops
    rw [List.filter_eq_nil_iff.2 (fun h _ => by simp [ha h])]
    rfl
  rw [hz Γ hG.acyclic, hz (Γ.relabel σV σH) fun h => ?_]
  obtain ⟨a, rfl⟩ := σH.surjective h
  erw [walkQuark_unrelabel fun v f => (hG.slots v).2.2 (.quark f)]
  intro hm
  obtain ⟨b, hb, he⟩ := List.mem_map.mp hm
  exact hG.acyclic a (σH.injective he ▸ hb)

/-- **[R.15a.3.p2.v59w]** The gluon slot of every vertex transports. -/
theorem OneGluonChain.gluonSlot {vT : Fin Γ.g.nV} {r : Fin Γ.g.nH} {hs : List (Fin Γ.g.nH)}
    (hG : OneGluonChain Γ vT r hs) (v : Fin Γ.g.nV) :
    findField (Γ.relabel σV σH) (σV v) .gluon 0 = (findField Γ v .gluon 0).map σH := by
  have h := slotHE_unrelabel (σV := σV) (σH := σH) v [.gluon] 0 (hG.slots v).2.2
  simpa [slotHE, slotField] using h

/-- **[R.15a.3.p2.v59x] `hpre` on the unprojected terms:** the pre-integrand [GE.E26] of a term of
the relabelled graph without pair projection is that of the pulled-back term, for a graph with one
open chain and one gluon line on it, whichever end of the gluon line is the representative. -/
theorem preIntegrandD_unrelabel_oneGluon (t : Term (Γ.relabel σV σH)) {vT : Fin Γ.g.nV}
    {r : Fin Γ.g.nH} {hs : List (Fin Γ.g.nH)} (hG : OneGluonChain Γ vT r hs) (hf : FlipTerm t r)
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
  have hf' : FlipTerm t.factorTerm r := ⟨hf.res, hf.lsub, hf.gnum, hf.mark⟩
  have hM := fun pm => chainMatTD_unrelabel_oneGluon t.factorTerm hG.line hf' H hx η d pm hs
    hG.gluonSlot hG.verts hG.sign
    (fun h => spin4 ((Γ.relabel σV σH).g.field h) (σ (σH.symm h)).1)
    (fun h => spin4 (Γ.g.field h) (σ h).1)
  have key : ∀ (A₁ A₂ B₁ B₂ : Matrix (Fin 4) (Fin 4) ℂ) (i j i' j' : Fin 4) (c₁ c₂ : ℂ),
      A₁ = B₁ → A₂ = B₂ → i = i' → j = j' →
        ((-c₁) • A₁ + c₂ • A₂) i j = ((-c₁) • B₁ + c₂ • B₂) i' j' := by
    rintro _ _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl
    rfl
  exact key _ _ _ _ _ _ _ _ _ _ (hM .metric) (hM .momenta)
    (by simp only [CutGraph.relabel]; repeat erw [Equiv.symm_apply_apply])
    (by simp only [CutGraph.relabel]; repeat erw [Equiv.symm_apply_apply])

end DISFact.GE
