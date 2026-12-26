import DISFact.Assembly.QuarkLoopsRelabel
import DISFact.Assembly.OrderTwoLadderTop
import DISFact.Assembly.OrderOneRelabelWilson

/-!
# [P4.h11.c2] The pre-integrand of the PDF ladder

Chain, colour and Dirac matrix of the PDF ladder on every labelling, and the pre-integrand as a function of
the line momenta only: it transports along a relabelling, does not depend on the routing, and is even in the
regulated direction.
-/

namespace DISFact

variable {nf : ℕ}

namespace GE

open OrderOne

variable {Γ : CutGraph nf} {σV : Equiv.Perm (Fin Γ.g.nV)} {σH : Equiv.Perm (Fin Γ.g.nH)}

/-- **[P4.h11.c2.g1]** Without target gluons every gluon line is an inner one. -/
theorem gluonReps_eq_inner (ht : tgtGluonReps (Γ := Γ) = []) :
    gluonReps (Γ := Γ) = innerGluonReps (Γ := Γ) := by
  unfold innerGluonReps
  refine (List.filter_eq_self.2 fun h hh => ?_).symm
  by_contra hn
  have hm : h ∈ tgtGluonReps (Γ := Γ) := by
    unfold tgtGluonReps
    exact List.mem_filter.2 ⟨hh, by simpa [or_iff_not_imp_left] using hn⟩
  rw [ht] at hm
  exact List.not_mem_nil hm

/-- **[P4.h11.c2.g2]** The PDF matrix [GE.E32f] with one inner gluon line and no target gluon. -/
theorem pdfMatD_one (u : Term Γ) {r : Fin Γ.g.nH} (hi : innerGluonReps (Γ := Γ) = [r])
    (ht : tgtGluonReps (Γ := Γ) = []) (H : HardSplit Γ) (η : ℝ) (d : ℂ)
    (hs₁ hs₂ : List (Fin Γ.g.nH)) (s : ℂ) :
    pdfMatD u H η d hs₁ hs₂ s = flatMatD H d
      ((gluonTermsD u H η r).flatMap fun x => pdfLineD u H η hs₁ hs₂ s [(r, x)]) := by
  unfold pdfMatD
  rw [gluonReps_eq_inner ht, hi]
  simp only [List.map_cons, List.map_nil, sections_one_flatMap]

/-- **[P4.h11.c2.g3] The PDF matrix [GE.E32f] transports** along a relabelling of a graph with one gluon
line and no Wilson emission, whichever end of the gluon line is the representative. -/
theorem pdfMatD_unrelabel_oneGluon (t : Term (Γ.relabel σV σH)) {r : Fin Γ.g.nH}
    (ho : OneGluonLine Γ r) (hf : FlipTerm t r) (H : HardSplit (Γ.relabel σV σH))
    (hx : H.extra = true) (η : ℝ) (d : ℂ) (hs₁ hs₂ : List (Fin Γ.g.nH)) (s : ℂ)
    (hff : ∀ v, findField (Γ.relabel σV σH) (σV v) .gluon 0 = (findField Γ v .gluon 0).map σH)
    (hv₁ : ChainVerts r hs₁) (hv₂ : ChainVerts r hs₂)
    (hsg : (chainSg (Γ := Γ) (-1) hs₂ ++ [1] ++ chainSg (Γ := Γ) (-1) hs₁).prod = 1)
    (hnE : ∀ v, Γ.g.kind v ≠ .eikonalG) :
    pdfMatD (Γ := Γ.relabel σV σH) t H η d (hs₁.map σH) (hs₂.map σH) s =
      pdfMatD t.unrelabel H.unrelabel η d hs₁ hs₂ s := by
  obtain ⟨r', hr', hi, ht⟩ := ho.relabel (σV := σV) (σH := σH)
  obtain ⟨e, he, he0⟩ := exists_label_perm r r'
  have hE : (List.finRange Γ.g.nV).filter (fun v => Γ.g.kind v == .eikonalG) = [] :=
    List.filter_eq_nil_iff.2 fun v _ => by simpa using hnE v
  have hE' : (List.finRange (Γ.relabel σV σH).g.nV).filter
      (fun v => (Γ.relabel σV σH).g.kind v == .eikonalG) = [] :=
    List.filter_eq_nil_iff.2 fun v _ => by
      obtain ⟨a, rfl⟩ := σV.surjective v
      rw [relabel_kind]
      simpa using hnE a
  refine (pdfMatD_one (Γ := Γ.relabel σV σH) t hi ht H η d _ _ s).trans
    (Eq.trans ?_ (pdfMatD_one t.unrelabel ho.inner ho.tgt H.unrelabel η d hs₁ hs₂ s).symm)
  refine (FRel.flatMatD H.unrelabel H hx hx rfl d one_ne_zero (FRel.flatMap (e := e)
    (gluonTermsD_oriented t ho hf hr' H η e) fun x z h => ?_)).trans (one_smul _ _)
  obtain ⟨y, ⟨s', hs', hc, h1, h2⟩, hz⟩ := h
  have hc' : z.1 = x.1 := by rcases hz with ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h] <;> exact hc
  have hJ : ERel e [1] [pdfJunction s] [pdfJunction s] :=
    .cons (FRel.refl _ (by simp [pdfJunction])) .nil
  have hL := ((chainElemsD_rel t hf.res H η .metric h1 h2 hz he he0 (ho.fix r) hs₂ hff hv₂).append
    hJ).append (chainElemsD_rel t hf.res H η .metric h1 h2 hz he he0 (ho.fix r) hs₁ hff hv₁)
  unfold pdfLineD
  rw [hE, hE']
  refine hL.line ?_ ?_
  · rcases hs' with h | h <;> rw [h]
    · refine List.prod_eq_one fun c hc => ?_
      rcases List.mem_append.1 hc with hc | hc
      · rcases List.mem_append.1 hc with hc | hc
        · exact chainSg_one hs₂ c hc
        · exact List.mem_singleton.1 hc
      · exact chainSg_one hs₁ c hc
    · exact hsg
  · simp [hc']

/-- **[P4.h11.c2.g4]** The colour factor [GE.E25] of a PDF graph without Wilson emission transports. -/
theorem colorFactorD_unrelabel_pdf
    (hsl : ∀ v, (∃ b, Γ.g.kind v = .pdfOp b ∧ ∃ e p,
        (hList Γ v).filter (fun h => decide (Γ.g.field h = .eikonal)) = [e] ∧
        (hList Γ v).filter (fun h => Γ.g.field h != .eikonal) = [p]) ∨
      (isPdfOp (Γ := Γ) v = false ∧ Γ.g.kind v ≠ .eikonalG ∧
        ∀ f, ((hList Γ v).filter fun h => Γ.g.field h = f).length ≤ 1))
    (hfix : ∀ h, Γ.g.pair h ≠ h)
    (hsym : ∀ (σ : Assign Γ) h, pairColorFactor σ (Γ.g.pair h) = pairColorFactor σ h)
    (t : Term Γ) (t' : Term (Γ.relabel σV σH)) (hkin : t'.kin = t.kin) (σ : Assign Γ) :
    colorFactorD t' (fun e => σ (σH.symm e) : Assign (Γ.relabel σV σH)) = colorFactorD t σ := by
  refine (colorFactorD_eq_prod t' _).trans (Eq.trans ?_ (colorFactorD_eq_prod t σ).symm)
  rw [prod_pairColorFactor_unrelabel σ hfix (hsym σ)]
  congr 1
  refine (Fintype.prod_equiv σV _ _ fun v => ?_).symm
  rcases hsl v with ⟨b, hk, e, p, h0, h1⟩ | ⟨hop, heik, hu⟩
  · have h0' := filter_relabel_single (σV := σV) (σH := σH) (fun g => decide (g = .eikonal)) v h0
    have h1' := filter_relabel_single (σV := σV) (σH := σH) (fun g => g != .eikonal) v h1
    have f0 : findField Γ v .eikonal 0 = some e := by unfold findField; rw [h0]; rfl
    have f0' : findField (Γ.relabel σV σH) (σV v) .eikonal 0 = some (σH e) := by
      unfold findField
      exact congrArg (fun l => l[0]?) h0'
    refine (vertexColorFactor_op t σ hk f0 h1).trans (Eq.trans ?_
      (vertexColorFactor_op t' _ ((relK (σV := σV) (σH := σH) v).trans hk) f0' h1').symm)
    exact (if_congr (Iff.of_eq (congrArg₂ (· = ·) (col3_relabel (σV := σV) (σH := σH) σ e).1
      (col3_relabel (σV := σV) (σH := σH) σ p).1)) rfl rfl).symm
  · exact (vertexColorFactor_unrelabel t t' hkin σ v hop heik hu).symm

/-- **[P4.h11.c2.g5]** The chain [GE.E32] of a PDF graph with a two-leg target, from the two operators `vA`,
`vB`, the quark half-edges `qA`, `qB` and their walks. -/
theorem pdfChain_of_walks (t : Term Γ) {a : Parton nf} {ξ : ℝ} (hk : t.kin.pdf = some (a, ξ))
    (ha : a ≠ .gluon) (hp : t.pairProj = []) {vT vA vB : Fin Γ.g.nV} {qA qB lA lB : Fin Γ.g.nH}
    {wA wB : List (Fin Γ.g.nH)} (hT : ∀ v, Γ.g.kind v = .target ↔ v = vT)
    (h2 : (hList Γ vT).length = 2)
    (hop : ∀ v, isPdfOp (Γ := Γ) v = true ↔ v = vA ∨ v = vB) (hAB : vA ≠ vB)
    (hkA : Γ.g.kind vA = .pdfOp a) (hkB : Γ.g.kind vB = .pdfOp a)
    (hqA : (hList Γ vT).filter (fun h => match Γ.g.field h with | .quark _ => true | _ => false) =
      [qA])
    (hqB : (hList Γ vB).filter (fun h => match Γ.g.field h with | .quark _ => true | _ => false) =
      [qB])
    (hwA : walkQuark (Γ := Γ) Γ.g.nH qA = wA) (hwB : walkQuark (Γ := Γ) Γ.g.nH qB = wB)
    (hlA : (qA :: wA).getLast?.getD qA = lA) (hlB : (qB :: wB).getLast?.getD qB = lB)
    (hvA : Γ.g.vtx (Γ.g.pair lA) = vA) (hvB : Γ.g.vtx (Γ.g.pair lB) = vT)
    (hall : ∀ v, Γ.g.kind v = .target ∨ isPdfOp (Γ := Γ) v = true ∨
      ((wA ++ wB).any (fun h => Γ.g.vtx h == v) = true ∧ ∃ f, Γ.g.kind v = .qqg f)) :
    pdfChain t = some (qA :: wA, qB :: wB, 1) := by
  have hT' : ((List.finRange Γ.g.nV).find? fun v => Γ.g.kind v == .target) = some vT :=
    find?_eq_some_of_unique (List.mem_finRange _) (by simp [(hT vT).2 rfl])
      (fun v _ hv => (hT v).1 (by simpa using hv))
  have hmem : ∀ y, y ∈ (List.finRange Γ.g.nV).filter (fun v => isPdfOp (Γ := Γ) v) ↔
      y = vA ∨ y = vB := by
    intro y
    simp only [List.mem_filter, List.mem_finRange, true_and]
    exact hop y
  have hlen : ((List.finRange Γ.g.nV).filter (fun v => isPdfOp (Γ := Γ) v)).length = 2 := by
    have hperm : ((List.finRange Γ.g.nV).filter (fun v => isPdfOp (Γ := Γ) v)).Perm [vA, vB] :=
      (List.perm_ext_iff_of_nodup ((List.nodup_finRange _).filter _) (by simp [hAB])).2 fun y => by
        rw [hmem]; simp
    rw [hperm.length_eq]; rfl
  have hfind : ((List.finRange Γ.g.nV).filter (fun v => isPdfOp (Γ := Γ) v)).find?
      (fun v => v != vA) = some vB := by
    refine find?_eq_some_of_unique ((hmem _).2 (Or.inr rfl)) (by simp [hAB.symm]) ?_
    intro y hy hy1
    rcases (hmem y).1 hy with rfl | rfl
    · simp at hy1
    · rfl
  have f1 : (hList Γ vT).find? (fun h => match Γ.g.field h with | .quark _ => true | _ => false) =
      some qA := by rw [← List.head?_filter, hqA]; rfl
  have f2 : (hList Γ vB).find? (fun h => match Γ.g.field h with | .quark _ => true | _ => false) =
      some qB := by rw [← List.head?_filter, hqB]; rfl
  cases a with
  | gluon => exact absurd rfl ha
  | quark g =>
    unfold pdfChain
    simp only [hk, hT']
    erw [f1]
    simp only [hwA, hlA, hvA, hfind]
    erw [f2]
    simp only [hwB, hlB]
    refine if_pos ?_
    simp only [Bool.and_eq_true]
    refine ⟨⟨⟨⟨⟨⟨by simp [h2], by simp [hp]⟩, by simp [hlen]⟩, by simp [hkA]⟩, by simp [hkB]⟩,
      by simp [hvB, (hT vT).2 rfl]⟩, List.all_eq_true.2 fun v _ => ?_⟩
    rcases hall v with h | h | ⟨h, f, h'⟩
    · simp [h]
    · simp [h]
    · simp only [List.tail_cons, h, h', Bool.true_and, Bool.or_true]
  | antiquark g =>
    unfold pdfChain
    simp only [hk, hT', antiquarkOpSign]
    erw [f1]
    simp only [hwA, hlA, hvA, hfind]
    erw [f2]
    simp only [hwB, hlB]
    refine if_pos ?_
    simp only [Bool.and_eq_true]
    refine ⟨⟨⟨⟨⟨⟨by simp [h2], by simp [hp]⟩, by simp [hlen]⟩, by simp [hkA]⟩, by simp [hkB]⟩,
      by simp [hvB, (hT vT).2 rfl]⟩, List.all_eq_true.2 fun v _ => ?_⟩
    rcases hall v with h | h | ⟨h, f, h'⟩
    · simp [h]
    · simp [h]
    · simp only [List.tail_cons, h, h', Bool.true_and, Bool.or_true]

/-- **[P4.h11.c2.g6]** Without uncut Wilson lines the eikonal propagators [GE.E32d] are `1`. -/
theorem eikLinesD_eq_one (t : Term Γ) (H : HardSplit Γ) (η : ℝ)
    (hc : ∀ h, Γ.g.field h = .eikonal → Canon.isCut Γ h = true) : eikLinesD t H η = 1 := by
  unfold eikLinesD
  refine Finset.prod_eq_one fun h hh => ?_
  rw [if_pos (hc h (by simpa using (Finset.mem_filter.1 hh).2.2))]

/-- **[P4.h11.c2.g7]** No closed fermion loop and no return across the cut [GE.E12b] in any labelling,
if the quark line crosses the cut in one direction only. -/
theorem closedFermionLoops_relabel_zero
    (hu : ∀ v f, ((hList Γ v).filter fun h => Γ.g.field h = .quark f).length ≤ 1)
    (ha : ∀ h : Fin Γ.g.nH, h ∉ walkQuark Γ.g.nH h) {a : Bool} (hc : noSideStep Γ a = true) :
    closedFermionLoops (Γ := Γ.relabel σV σH) = 0 :=
  (closedFermionLoops_relabel σV σH fun v _ f => hu v f).trans
    (closedFermionLoops_eq_zero_of_oneWay ha hc)

section Route

variable (k : Kin nf) (R R' : MomentumRouting Γ) (c c' : Fin Γ.g.loops → ℤ) (L L' : FullLoop Γ)
  (lsq : ℝ) (hp : ∀ h, (Term.base k R).propMom h L = (Term.base k R').propMom h L')
  (hl : ∀ h, ltCoeff (Term.base k R) c h = ltCoeff (Term.base k R') c' h)
include hp hl

/-- **[P4.h11.c2.g8]** Chain factors [GE.E24f] at equal line momenta and regulated coefficients. -/
theorem chainElemsD_congr_dir (η : ℝ) (pm : PhotonMode) (hs : List (Fin Γ.g.nH))
    (ch : List (Fin Γ.g.nH × (ℂ × GEnd × GEnd))) :
    chainElemsD (Term.base k R) ⟨c, L, lsq, true⟩ η pm hs ch =
      chainElemsD (Term.base k R') ⟨c', L', lsq, true⟩ η pm hs ch := by
  have hv : ∀ h, (Term.base k R).vertexMom h L = (Term.base k R').vertexMom h L' := fun h => by
    rw [Term.vertexMom_base, Term.vertexMom_base]; exact hp h
  cases hs with
  | nil => rfl
  | cons h0 rest =>
    simp only [chainElemsD, quarkLineD, ctVertexLineD, sqD, momLine, hl, hp, hv]
    rfl

/-- **[P4.h11.c2.g9]** The PDF matrix [GE.E32f] at equal line momenta and regulated coefficients. -/
theorem pdfMatD_congr_dir (η : ℝ) (d : ℂ) (hs₁ hs₂ : List (Fin Γ.g.nH)) (s : ℂ) :
    pdfMatD (Term.base k R) ⟨c, L, lsq, true⟩ η d hs₁ hs₂ s =
      pdfMatD (Term.base k R') ⟨c', L', lsq, true⟩ η d hs₁ hs₂ s := by
  have hg : ∀ h, gluonTermsD (Term.base k R) ⟨c, L, lsq, true⟩ η h =
      gluonTermsD (Term.base k R') ⟨c', L', lsq, true⟩ η h := fun h => by
    have hv : ∀ h, (Term.base k R).vertexMom h L = (Term.base k R').vertexMom h L' := fun h => by
      rw [Term.vertexMom_base, Term.vertexMom_base]; exact hp h
    have hw : ∀ h, vtxLtCoeff (Term.base k R) c h = vtxLtCoeff (Term.base k R') c' h := fun h => by
      rw [vtxLtCoeff_eq_ltCoeff _ _ _ rfl, vtxLtCoeff_eq_ltCoeff _ _ _ rfl]; exact hl h
    simp only [gluonTermsD, sqD, momLine, vtxLine, vtxLineRev, hl, hp, hv, hw]
    rfl
  have hc : pdfLineD (Term.base k R) ⟨c, L, lsq, true⟩ η hs₁ hs₂ s =
      pdfLineD (Term.base k R') ⟨c', L', lsq, true⟩ η hs₁ hs₂ s := by
    funext ch
    simp only [pdfLineD, chainElemsD_congr_dir k R R' c c' L L' lsq hp hl]
  unfold pdfMatD
  simp_rw [hg, hc]
  rfl

end Route

/-- **[P4.h11.c2.g10]** The PDF matrix [GE.E32f] with one cut gluon is even in the regulated direction. -/
theorem pdfMatD_neg_dir (t : Term Γ) {r : Fin Γ.g.nH} (hi : innerGluonReps (Γ := Γ) = [r])
    (ht : tgtGluonReps (Γ := Γ) = []) (H : HardSplit Γ) (hx : H.extra = true) (η : ℝ) (d : ℂ)
    (hs₁ hs₂ : List (Fin Γ.g.nH)) (s : ℂ)
    (hg : ∀ H' : HardSplit Γ, gluonTermsD t H' η r = [(-1, .label, .label)]) :
    pdfMatD t H.negDir η d hs₁ hs₂ s = pdfMatD t H η d hs₁ hs₂ s := by
  rw [pdfMatD_one t hi ht, pdfMatD_one t hi ht, hg, hg]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
  have hch : ∀ e ∈ [(r, ((-1 : ℂ), GEnd.label, GEnd.label))], e.2.2.1 = .label ∧ e.2.2.2 = .label := by
    intro e he
    rw [List.mem_singleton.1 he]
    exact ⟨rfl, rfl⟩
  have hL : pdfLineD t H.negDir η hs₁ hs₂ s [(r, (-1, .label, .label))] =
      flipLT (pdfLineD t H η hs₁ hs₂ s [(r, (-1, .label, .label))]) := by
    unfold pdfLineD
    rw [flipLT_fsmul, flipLT_foldr, List.map_append, List.map_append,
      chainElemsD_neg_dir t H η .metric hs₁ hch, chainElemsD_neg_dir t H η .metric hs₂ hch]
    simp only [List.map_cons, List.map_nil]
    rw [show flipLT (pdfJunction s) = pdfJunction s from flipLT_single rfl _]
  rw [hL]
  exact flatMatD_flipLT H H.negDir hx hx rfl d _

end GE

namespace OrderTwo

open CutGraph GE CtGraphs OrderOne

variable (f : Fin nf) (anti : Bool)

/-- **[P4.h11.c2.d1]** The PDF ladder with its data written out, for the finite checks. -/
abbrev pdfLit (f : Fin nf) (anti : Bool) : CutGraph nf where
  g :=
    { nV := 5
      nH := 12
      vtx := ![0, 0, 1, 1, 2, 2, 3, 3, 3, 4, 4, 4]
      kind := ![.target, .pdfOp (ladderParton f anti), .pdfOp (ladderParton f anti), .qqg f, .qqg f]
      pair := ![7, 9, 5, 6, 10, 2, 3, 0, 11, 1, 4, 8]
      pair_invol := by decide
      field := fun h =>
        let x : FieldKind nf := (![.quark f, .antiquark f, .eikonal, .antiquark f, .quark f,
          .eikonal, .quark f, .antiquark f, .gluon, .quark f, .antiquark f, .gluon] :
            Fin 12 → FieldKind nf) h
        if anti then x.dual else x }
  side := ![true, true, false, true, false]

/-- **[P4.h11.c2.d1a]** The literal graph is the PDF ladder. -/
theorem pdfLit_eq : pdfLit f anti = pdfLadder f anti := rfl

/-- **[P4.h11.c2.d2]** The two pieces of the PDF chain [GE.E32]: `[x₁, x₂]` from the target to the first
operator, `[y₁, y₂]` from the second operator to the target. -/
def pdfEnds (anti : Bool) : (Fin 12 × Fin 12) × (Fin 12 × Fin 12) :=
  cond anti ((1, 10), (3, 7)) ((0, 6), (4, 9))

/-- **[P4.h11.c2.s1]** The gluon line of the PDF ladder. -/
theorem pdfLit_oneGluonLine : OneGluonLine (pdfLit f anti) (8 : Fin 12) where
  inner := by
    refine eq_singleton_of_mem_iff (((List.nodup_finRange _).filter _).filter _) fun x => ?_
    refine (mem_innerGluonReps_iff x).trans ?_
    cases anti <;> fin_cases x <;> simp (config := {decide := true}) [FieldKind.dual]
  tgt := by
    refine List.eq_nil_iff_forall_not_mem.2 fun x hx => ?_
    rw [mem_tgtGluonReps_iff] at hx
    revert hx
    cases anti <;> fin_cases x <;> simp (config := {decide := true}) [FieldKind.dual]
  sym := by cases anti <;> intro h <;> fin_cases h <;> simp [FieldKind.dual]
  fix := by intro h; fin_cases h <;> simp (config := {decide := true})

/-- **[P4.h11.c2.s2]** Each vertex of the PDF ladder carries each species at most once. -/
theorem pdfLit_slots (v : Fin 5) (g : FieldKind nf) :
    ((hList (pdfLit f anti) v).filter fun h => (pdfLit f anti).g.field h = g).length ≤ 1 := by
  refine slots_of_nodup ?_ g
  cases anti <;> fin_cases v <;>
    simp (config := {decide := true}) [hList, List.finRange_succ, FieldKind.dual]

/-- **[P4.h11.c2.s3]** The operator vertices of the PDF ladder carry one Wilson end and one parton. -/
theorem pdfLit_colourSlots (v : Fin 5) :
    (∃ b, (pdfLit f anti).g.kind v = .pdfOp b ∧ ∃ e p,
        (hList (pdfLit f anti) v).filter (fun h => decide ((pdfLit f anti).g.field h = .eikonal)) = [e] ∧
        (hList (pdfLit f anti) v).filter (fun h => (pdfLit f anti).g.field h != .eikonal) = [p]) ∨
      (isPdfOp (Γ := pdfLit f anti) v = false ∧ (pdfLit f anti).g.kind v ≠ .eikonalG ∧
        ∀ g, ((hList (pdfLit f anti) v).filter fun h => (pdfLit f anti).g.field h = g).length ≤ 1) := by
  have hs := pdfLit_slots f anti v
  have hv : ∀ v : Fin 5, v = 1 ∨ v = 2 ∨ (v = 0 ∨ v = 3 ∨ v = 4) := by decide
  rcases hv v with rfl | rfl | hv
  · refine .inl ⟨ladderParton f anti, rfl, (2 : Fin 12), (3 : Fin 12), ?_, ?_⟩ <;> cases anti <;> rfl
  · refine .inl ⟨ladderParton f anti, rfl, (5 : Fin 12), (4 : Fin 12), ?_, ?_⟩ <;> cases anti <;> rfl
  · refine .inr ⟨?_, ?_, hs⟩
    · rcases hv with rfl | rfl | rfl <;> rfl
    · rcases hv with rfl | rfl | rfl <;> simp

/-- **[P4.h11.c2.s4]** The line colour factors of the PDF ladder are symmetric. -/
theorem pdfLit_colour (σ : Assign (pdfLit f anti)) (h : Fin 12) :
    pairColorFactor σ ((pdfLit f anti).g.pair h) = pairColorFactor σ h := by
  cases anti <;> unfold pairColorFactor <;> fin_cases h <;> simp [FieldKind.dual] <;>
    split_ifs <;> simp_all [eq_comm]

/-- **[P4.h11.c2.s5]** The walks [GE.E12a] of the PDF ladder. -/
theorem pdfLit_walks :
    walkQuark (Γ := pdfLit f anti) 12 (pdfEnds anti).1.1 = [(pdfEnds anti).1.2] ∧
      walkQuark (Γ := pdfLit f anti) 12 (pdfEnds anti).2.1 = [(pdfEnds anti).2.2] := by
  cases anti <;> constructor <;> simp (config := {decide := true})
    [pdfEnds, walkQuark, nextQuark, findField, hList, List.finRange_succ, List.filter, FieldKind.dual]

/-- **[P4.h11.c2.s6]** No quark walk of the PDF ladder is closed. -/
theorem pdfLit_acyclic (h : Fin 12) : h ∉ walkQuark (Γ := pdfLit f anti) 12 h := by
  cases anti <;> fin_cases h <;> simp (config := {decide := true})
    [walkQuark, nextQuark, findField, hList, List.finRange_succ, List.filter, FieldKind.dual]

/-- **[P4.h11.c2.s7]** Vertices and signs along the two pieces of the chain. -/
theorem pdfLit_verts :
    ChainVerts (Γ := pdfLit f anti) (8 : Fin 12) [(pdfEnds anti).1.1, (pdfEnds anti).1.2] ∧
      ChainVerts (Γ := pdfLit f anti) (8 : Fin 12) [(pdfEnds anti).2.1, (pdfEnds anti).2.2] ∧
      (chainSg (Γ := pdfLit f anti) (-1) [(pdfEnds anti).2.1, (pdfEnds anti).2.2] ++ [1] ++
        chainSg (Γ := pdfLit f anti) (-1) [(pdfEnds anti).1.1, (pdfEnds anti).1.2]).prod = 1 := by
  cases anti <;> refine ⟨?_, ?_, ?_⟩ <;> simp (config := {decide := true})
    [ChainVerts, chainSg, vSg, pdfEnds, findField, hList, List.finRange_succ, List.filter,
      FieldKind.dual]

/-- **[P4.h11.c2.s8]** The quark legs from which the two pieces start. -/
theorem pdfLit_starts :
    (hList (pdfLit f anti) (0 : Fin 5)).filter (fun h =>
        match (pdfLit f anti).g.field h with | .quark _ => true | _ => false) =
          [(pdfEnds anti).1.1] ∧
      (hList (pdfLit f anti) (cond anti 1 2 : Fin 5)).filter (fun h =>
        match (pdfLit f anti).g.field h with | .quark _ => true | _ => false) =
          [(pdfEnds anti).2.1] := by
  cases anti <;> constructor <;> simp (config := {decide := true})
    [pdfEnds, hList, List.finRange_succ, List.filter, FieldKind.dual]

/-- **[P4.h11.c2.s9]** The kinds of the vertices of the PDF ladder. -/
theorem pdfLit_kinds (v : Fin 5) :
    ((pdfLit f anti).g.kind v = .target ↔ v = 0) ∧
      (isPdfOp (Γ := pdfLit f anti) v = true ↔ v = (cond anti 2 1 : Fin 5) ∨ v = (cond anti 1 2 : Fin 5)) ∧
      ((pdfLit f anti).g.kind v = .target ∨ isPdfOp (Γ := pdfLit f anti) v = true ∨
        (([(pdfEnds anti).1.2] ++ [(pdfEnds anti).2.2]).any
          (fun h : Fin 12 => (pdfLit f anti).g.vtx h == v) = true ∧
            ∃ g, (pdfLit f anti).g.kind v = .qqg g)) := by
  cases anti <;> fin_cases v <;> simp (config := {decide := true}) [isPdfOp, pdfEnds]

variable {f anti} {σV : Equiv.Perm (Fin (pdfLit f anti).g.nV)}
  {σH : Equiv.Perm (Fin (pdfLit f anti).g.nH)}

set_option maxHeartbeats 1600000 in
/-- **[P4.h11.c2.s10]** The chain [GE.E32] of a labelling of the PDF ladder. -/
theorem pdfChain_ladder_relabel (t : Term ((pdfLit f anti).relabel σV σH)) {ξ : ℝ}
    (hk : t.kin.pdf = some (ladderParton f anti, ξ)) (hp : t.pairProj = []) :
    pdfChain t = some ([σH (pdfEnds anti).1.1, σH (pdfEnds anti).1.2],
      [σH (pdfEnds anti).2.1, σH (pdfEnds anti).2.2], 1) := by
  have hu : ∀ v g, ((hList (pdfLit f anti) v).filter
      fun h => (pdfLit f anti).g.field h = .quark g).length ≤ 1 := fun v g => pdfLit_slots f anti v _
  have hw := pdfLit_walks f anti
  have hs := pdfLit_starts f anti
  have hq : ∀ (v : Fin 5) (x : Fin 12),
      (hList (pdfLit f anti) v).filter (fun h =>
        match (pdfLit f anti).g.field h with | .quark _ => true | _ => false) = [x] →
      (hList ((pdfLit f anti).relabel σV σH) (σV v)).filter (fun h =>
        match ((pdfLit f anti).relabel σV σH).g.field h with
        | .quark _ => true | _ => false) = [σH x] := fun v x hl =>
    filter_relabel_single (σV := σV) (σH := σH)
      (fun g : FieldKind nf => match g with | .quark _ => true | _ => false) v hl
  have hvp : ∀ e : Fin 12, ((pdfLit f anti).relabel σV σH).g.vtx
      (((pdfLit f anti).relabel σV σH).g.pair (σH e)) =
      σV ((pdfLit f anti).g.vtx ((pdfLit f anti).g.pair e)) :=
    fun e => relVP (Γ := pdfLit f anti) (σV := σV) (σH := σH) e
  have hk1 : ∀ y, ∃ v : Fin 5, σV v = y := σV.surjective
  refine pdfChain_of_walks t hk (by cases anti <;> simp [ladderParton]) hp
    (vT := σV (0 : Fin 5)) (vA := σV (cond anti 2 1 : Fin 5)) (vB := σV (cond anti 1 2 : Fin 5))
    (lA := σH (pdfEnds anti).1.2) (lB := σH (pdfEnds anti).2.2)
    ?_ ?_ ?_ ?_ ?_ ?_ (hq _ _ hs.1) (hq _ _ hs.2) ?_ ?_ rfl rfl ?_ ?_ ?_
  · intro y
    obtain ⟨v, rfl⟩ := hk1 y
    exact (Iff.of_eq (congrArg (· = VertexKind.target) (relK (Γ := pdfLit f anti) (σV := σV) (σH := σH) v))).trans
      ((pdfLit_kinds f anti v).1.trans σV.injective.eq_iff.symm)
  · exact ((hList_relabel_perm (pdfLit f anti) σV σH (0 : Fin 5)).length_eq.trans
      (List.length_map _)).trans (by cases anti <;> rfl)
  · intro y
    obtain ⟨v, rfl⟩ := hk1 y
    exact (Iff.of_eq (congrArg (· = true) (isPdfOp_relabel (Γ := pdfLit f anti) (σV := σV) (σH := σH) v))).trans
      ((pdfLit_kinds f anti v).2.1.trans (or_congr σV.injective.eq_iff.symm σV.injective.eq_iff.symm))
  · refine σV.injective.ne ?_
    cases anti
    · exact (show (1 : Fin 5) ≠ 2 by decide)
    · exact (show (2 : Fin 5) ≠ 1 by decide)
  · exact (relK _).trans (by cases anti <;> rfl)
  · exact (relK _).trans (by cases anti <;> rfl)
  · exact (walkQuark_unrelabel hu _ _).trans (congrArg (List.map σH) hw.1)
  · exact (walkQuark_unrelabel hu _ _).trans (congrArg (List.map σH) hw.2)
  · exact (hvp _).trans (congrArg σV (by cases anti <;> rfl))
  · exact (hvp _).trans (congrArg σV (by cases anti <;> rfl))
  · intro y
    obtain ⟨v, rfl⟩ := hk1 y
    rcases (pdfLit_kinds f anti v).2.2 with h | h | ⟨h, g, h'⟩
    · exact .inl ((relK (Γ := pdfLit f anti) (σV := σV) (σH := σH) v).trans h)
    · exact .inr (.inl ((isPdfOp_relabel (Γ := pdfLit f anti) (σV := σV) (σH := σH) v).trans h))
    · refine .inr (.inr ⟨?_, g, (relK (Γ := pdfLit f anti) (σV := σV) (σH := σH) v).trans h'⟩)
      rw [List.any_eq_true] at h ⊢
      obtain ⟨x, hx, hxv⟩ := h
      refine ⟨σH x, ?_, ?_⟩
      · rcases List.mem_cons.1 hx with rfl | hx
        · exact List.mem_cons_self
        · rw [List.mem_singleton.1 hx]
          exact List.mem_cons_of_mem _ (List.mem_singleton_self _)
      · exact beq_iff_eq.2 ((relV (Γ := pdfLit f anti) (σV := σV) (σH := σH) x).trans (congrArg σV (beq_iff_eq.1 hxv)))

set_option maxHeartbeats 1600000 in
/-- **[P4.h11.c2.s11]** The pre-integrand [GE.E26a] of a labelling of the PDF ladder, term by term. -/
theorem pdfLadder_pre_eq (k : Kin nf) {ξ : ℝ} (hk : k.pdf = some (ladderParton f anti, ξ))
    (R : MomentumRouting ((pdfLit f anti).relabel σV σH))
    (H : HardSplit ((pdfLit f anti).relabel σV σH)) (η : ℝ) (d : ℂ) :
    preIntegrandD (Term.base k R) H η d =
      1 / ((Nat.factorial 5 : ℂ) * (Nat.factorial 12 : ℂ)) *
        ∑ σ ∈ Finset.univ.filter
            (fun σ : Assign ((pdfLit f anti).relabel σV σH) => tgtSpinOnly σ),
          colorFactorD (Term.base k R) σ * targetFactor (Term.base k R) σ H.loops (σV (0 : Fin 5)) *
            pdfMatD (Term.base k R) H η d [σH (pdfEnds anti).1.1, σH (pdfEnds anti).1.2]
              [σH (pdfEnds anti).2.1, σH (pdfEnds anti).2.2] 1
              (spin4 (((pdfLit f anti).relabel σV σH).g.field
                  (((pdfLit f anti).relabel σV σH).g.pair (σH (pdfEnds anti).2.2)))
                (σ (((pdfLit f anti).relabel σV σH).g.pair (σH (pdfEnds anti).2.2))).1)
              (spin4 (((pdfLit f anti).relabel σV σH).g.field (σH (pdfEnds anti).1.1))
                (σ (σH (pdfEnds anti).1.1)).1) := by
  have hc := pdfChain_ladder_relabel (σV := σV) (σH := σH) (Term.base k R) hk rfl
  have ht : ((List.finRange ((pdfLit f anti).relabel σV σH).g.nV).find?
      fun v => ((pdfLit f anti).relabel σV σH).g.kind v == .target) = some (σV (0 : Fin 5)) :=
    findTarget_relabel (Γ := pdfLit f anti) (vT := (0 : Fin 5)) fun v => (pdfLit_kinds f anti v).1
  have h3 : pdfGluonLegTarget (Γ := (pdfLit f anti).relabel σV σH) (σV (0 : Fin 5)) = false :=
    (pdfGluonLegTarget_relabel (Γ := pdfLit f anti) (0 : Fin 5)).trans (by
      cases anti <;> rfl)
  have hE : eikLinesD (Term.base k R) H η = 1 := by
    refine eikLinesD_eq_one _ _ _ fun h hh => ?_
    obtain ⟨e, rfl⟩ := σH.surjective h
    refine (isCut_relabel (Γ := pdfLit f anti) (σV := σV) (σH := σH) e).trans ?_
    have hh' : (pdfLit f anti).g.field e = .eikonal := (relF e).symm.trans hh
    revert hh'
    change Fin 12 at e
    cases anti <;> fin_cases e <;> simp (config := {decide := true}) [Canon.isCut, FieldKind.dual]
  have hF : closedFermionLoops (Γ := (pdfLit f anti).relabel σV σH) = 0 :=
    closedFermionLoops_relabel_zero (fun v g => pdfLit_slots f anti v _) (pdfLit_acyclic f anti)
      (a := anti) (by cases anti <;> rfl)
  unfold preIntegrandD
  rw [if_pos (by rw [show (Term.base k R).kin = k from rfl, hk]; rfl)]
  unfold pdfPreIntegrandD
  rw [hc, ht]
  simp only [List.head?_cons, List.getLast?_cons_cons, List.getLast?_singleton, Term.factorTerm_base,
    h3, hE, hF, Bool.false_eq_true, ite_false, pow_zero, mul_one]
  rfl

set_option maxHeartbeats 1600000 in
/-- **[P4.h11.c2.s12] The pre-integrand of the PDF ladder transports** along a relabelling. -/
theorem pdfLadder_pre_unrelabel (k : Kin nf) {ξ : ℝ} (hk : k.pdf = some (ladderParton f anti, ξ))
    (R : MomentumRouting ((pdfLit f anti).relabel σV σH))
    (H : HardSplit ((pdfLit f anti).relabel σV σH)) (hx : H.extra = true) (η : ℝ) (d : ℂ) :
    preIntegrandD (Term.base k R) H η d =
      preIntegrandD (Term.base k R.unrelabel) H.unrelabel η d := by
  have h0 := pdfLadder_pre_eq (f := f) (anti := anti) (σV := Equiv.refl _) (σH := Equiv.refl _)
    k hk R.unrelabel H.unrelabel η d
  refine (pdfLadder_pre_eq k hk R H η d).trans (Eq.trans ?_ h0.symm)
  rw [sum_assign_unrelabel]
  have key : ∀ (σ : Assign (pdfLit f anti)) (h x : Fin 12), x = h →
      spin4 ((pdfLit f anti).g.field x) (σ x).1 = spin4 ((pdfLit f anti).g.field h) (σ h).1 := by
    rintro σ h _ rfl
    rfl
  obtain ⟨v1, v2, hsg⟩ := pdfLit_verts f anti
  have hff : ∀ v, findField ((pdfLit f anti).relabel σV σH) (σV v) .gluon 0 =
      (findField (pdfLit f anti) v .gluon 0).map σH := fun v => by
    have h := slotHE_unrelabel (σV := σV) (σH := σH) v [.gluon] 0 (pdfLit_slots f anti v)
    simpa [slotHE, slotField] using h
  have hM := pdfMatD_unrelabel_oneGluon (Term.base k R) (pdfLit_oneGluonLine f anti)
    ⟨fun _ => rfl, rfl, fun _ => by simp [Term.unrelabel, Term.base], by
      simp [Term.unrelabel, Term.base]⟩ H hx η d _ _ 1 hff v1 v2 hsg
    (fun v => by fin_cases v <;> simp)
  have hpr : ((pdfLit f anti).relabel σV σH).g.pair (σH (pdfEnds anti).2.2) =
      σH ((pdfLit f anti).g.pair (pdfEnds anti).2.2) := relabel_pair ..
  refine congrArg₂ (· * ·) rfl (Finset.sum_congr rfl fun σ _ => ?_)
  refine congrArg₂ (· * ·) (congrArg₂ (· * ·) ?_ ?_) ?_
  · exact colorFactorD_unrelabel_pdf (pdfLit_colourSlots f anti) (pdfLit_oneGluonLine f anti).fix
      (pdfLit_colour f anti) (Term.base k R.unrelabel) (Term.base k R) rfl σ
  · exact targetFactor_unrelabel_two (Γ := pdfLit f anti) k R σ H.loops (0 : Fin 5) (a := (0 : Fin 12))
      (c := (1 : Fin 12)) (.refl _) rfl rfl
  · rw [hpr]
    have key2 : ∀ (A B : Matrix (Fin 4) (Fin 4) ℂ) (i i' j j' : Fin 4), A = B → i = i' → j = j' →
        A i j = B i' j' := by
      rintro _ _ _ _ _ _ rfl rfl rfl
      rfl
    exact key2 _ _ _ _ _ _ hM (key σ _ _ (σH.symm_apply_apply _)) (key σ _ _ (σH.symm_apply_apply _))

set_option maxHeartbeats 1600000 in
/-- **[P4.h11.c2.s13] The pre-integrand of the PDF ladder depends on the line momenta only**, not on the
routing or on the sign of the regulated direction. -/
theorem pdfLadder_pre_congr (k : Kin nf) {ξ : ℝ} (hk : k.pdf = some (ladderParton f anti, ξ))
    (R R' : MomentumRouting (pdfLit f anti)) (c c' : Fin (pdfLit f anti).g.loops → ℤ)
    (L L' : FullLoop (pdfLit f anti)) (lsq : ℝ)
    (hp : ∀ h, lineMomentum R k.q h L = lineMomentum R' k.q h L')
    (hl : (∀ h, ltCoeff (Term.base k R) c h = ltCoeff (Term.base k R') c' h) ∨
      ∀ h, ltCoeff (Term.base k R) c h = -ltCoeff (Term.base k R') c' h) (η : ℝ) (d : ℂ) :
    preIntegrandD (Term.base k R) ⟨c, L, lsq, true⟩ η d =
      preIntegrandD (Term.base k R') ⟨c', L', lsq, true⟩ η d := by
  have hp' : ∀ h, (Term.base k R).propMom h L = (Term.base k R').propMom h L' := fun h => by
    simp only [Term.propMom, Term.base, MomSub.id_apply]; exact hp h
  have hv : ∀ h, (Term.base k R).vertexMom h L = (Term.base k R').vertexMom h L' := hp'
  have hM : ∀ hs₁ hs₂ s, pdfMatD (Term.base k R) ⟨c, L, lsq, true⟩ η d hs₁ hs₂ s =
      pdfMatD (Term.base k R') ⟨c', L', lsq, true⟩ η d hs₁ hs₂ s := by
    intro hs₁ hs₂ s
    rcases hl with hl | hl
    · exact pdfMatD_congr_dir k R R' c c' L L' lsq hp' hl η d hs₁ hs₂ s
    · refine (pdfMatD_congr_dir k R R' c (-c') L L' lsq hp'
        (fun h => (hl h).trans (ltCoeff_neg_dir _ _ _).symm) η d hs₁ hs₂ s).trans ?_
      exact pdfMatD_neg_dir (Term.base k R') (pdfLit_oneGluonLine f anti).inner
        (pdfLit_oneGluonLine f anti).tgt ⟨c', L', lsq, true⟩ rfl η d hs₁ hs₂ s fun H' =>
          gluonTermsD_cut_base (Term.base k R') H' η (k := k) (R := R') (by cases anti <;> rfl) rfl rfl
  have h1 := pdfLadder_pre_eq (f := f) (anti := anti) (σV := Equiv.refl _) (σH := Equiv.refl _)
    k hk R ⟨c, L, lsq, true⟩ η d
  have h2 := pdfLadder_pre_eq (f := f) (anti := anti) (σV := Equiv.refl _) (σH := Equiv.refl _)
    k hk R' ⟨c', L', lsq, true⟩ η d
  refine h1.trans (Eq.trans ?_ h2.symm)
  refine congrArg₂ (· * ·) rfl (Finset.sum_congr rfl fun σ _ => ?_)
  refine congrArg₂ (· * ·) (congrArg₂ (· * ·) rfl ?_) ?_
  · exact targetFactor_route (Term.base k R) R' L L' hv σ (0 : Fin 5)
  · exact congrFun (congrFun (hM _ _ _) _) _

end OrderTwo

end DISFact
