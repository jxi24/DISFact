import DISFact.Assembly.CtHandbagRelabelValue
import DISFact.Assembly.HardKernelRealPair
import DISFact.Assembly.UVCatEarsRelabelPre

/-!
# The real-emission values do not depend on the labelling (P4.h13)

For a graph `realG` and any relabelling `σ` of its vertices and half-edges, the two-particle value [G.37.E33] is the same
(`pair_relabel_*`): the numerator is transported (`numerator_unrelabel`; the gluon's label changes, the contracted words do
not), and if the first cut half-edge [GE.E14f] is the gluon's, the integration variable is `1 − y`.
-/

namespace DISFact.HardKernelReal

open Complex Set MeasureTheory _root_.DISFact.GE _root_.DISFact.PartonicEval _root_.DISFact.CtGraphs
  _root_.DISFact.OrderTwo

variable {nf : ℕ} {Γ : CutGraph nf} {σV : Equiv.Perm (Fin Γ.g.nV)} {σH : Equiv.Perm (Fin Γ.g.nH)}

/-! ### Changing the gluon label of a word -/

/-- **[P4.h13.l1]** Replace the label `8` by `m`. -/
def setLab (m : ℕ) : Chain.Atom (Fin 4 → ℂ) → Chain.Atom (Fin 4 → ℂ)
  | .idx j => if j = 8 then .idx m else .idx j
  | a => a

/-- **[P4.h13.l1]** The same on the words of a flat line. -/
def relab (m : ℕ) (u : Chain.FTerm (Fin 4 → ℂ)) : Chain.FTerm (Fin 4 → ℂ) := (u.1, u.2.map (setLab m))

/-- **[P4.h13.l2]** Products. -/
theorem map_fmul (m : ℕ) (ts us : List (Chain.FTerm (Fin 4 → ℂ))) :
    (GE.fmul ts us).map (relab m) = GE.fmul (ts.map (relab m)) (us.map (relab m)) := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    simp only [GE.fmul, List.flatMap_cons, List.map_append, List.map_cons, List.map_map] at ih ⊢
    rw [ih]
    congr 1
    refine List.map_congr_left fun u _ => ?_
    simp [relab]

/-- **[P4.h13.l2]** Products of factors. -/
theorem map_foldr_fmul (m : ℕ) (E : List (List (Chain.FTerm (Fin 4 → ℂ)))) :
    (E.map (List.map (relab m))).foldr GE.fmul fone = (E.foldr GE.fmul fone).map (relab m) := by
  induction E with
  | nil => rfl
  | cons e E ih => rw [List.map_cons, List.foldr_cons, ih, List.foldr_cons, map_fmul]

/-- **[P4.h13.l2]** Scalar multiples. -/
theorem map_fsmul (m : ℕ) (c : ℂ) (ts : List (Chain.FTerm (Fin 4 → ℂ))) :
    (GE.fsmul c ts).map (relab m) = GE.fsmul c (ts.map (relab m)) := by
  simp [GE.fsmul, relab]

/-- **[P4.h13.l3]** Quark lines carry no label. -/
theorem quarkLineD_relab (t : Term Γ) (hins : ∀ h, t.ins h = 1) (H : HardSplit Γ) (η : ℝ) (ho : Fin Γ.g.nH)
    (m : ℕ) : (quarkLineD t H η ho).map (relab m) = quarkLineD t H η ho := by
  have key : ∀ N : List (Chain.FTerm (Fin 4 → ℂ)), N.map (relab m) = N →
      (GE.fmul (matLine (t.ins (Γ.g.pair ho))) (GE.fmul N (matLine (t.ins ho)))).map (relab m) =
        GE.fmul (matLine (t.ins (Γ.g.pair ho))) (GE.fmul N (matLine (t.ins ho))) := by
    intro N hN
    have h1 : (fone : List (Chain.FTerm (Fin 4 → ℂ))).map (relab m) = fone := rfl
    rw [hins, hins, matLine_one, map_fmul, map_fmul, hN, h1]
  have hv : ∀ (c : ℂ) (h : Fin Γ.g.nH) (v : LC),
      (GE.fsmul c (momLine t H h v)).map (relab m) = GE.fsmul c (momLine t H h v) := by
    intro c h v; rw [map_fsmul]; rfl
  have hv1 : ∀ (h : Fin Γ.g.nH) (v : LC), (momLine t H h v).map (relab m) = momLine t H h v :=
    fun _ _ => rfl
  have ho1 : ∀ c : ℂ, (GE.fsmul c (fone : List (Chain.FTerm (Fin 4 → ℂ)))).map (relab m) =
      GE.fsmul c fone := by intro c; rw [map_fsmul]; rfl
  unfold quarkLineD
  refine key _ ?_
  split_ifs
  · rfl
  · split
    · exact ho1 _
    · exact hv1 _ _
  · split
    · exact ho1 _
    · exact hv1 _ _
  · split
    · exact ho1 _
    · exact hv _ _ _
    · exact hv _ _ _

/-- **[P4.h13.l4]** A current vertex, as a list. -/
theorem vertexLineD_current (t : Term Γ) (ch : List (Fin Γ.g.nH × (ℂ × GEnd × GEnd))) {v : Fin Γ.g.nV}
    {f : Fin nf} (hk : Γ.g.kind v = .current f) :
    vertexLineD t .metric ch v = [(Chain.sideConj (Γ.side v) (I * (t.kin.charge f : ℂ)), [.idx Γ.g.nH])] := by
  simp [vertexLineD, hk, Model.SM.lineRule, fsmul]

/-- **[P4.h13.l4]** A quark–gluon vertex, as a list. -/
theorem vertexLineD_qqg (t : Term Γ) {v : Fin Γ.g.nV} {hg r : Fin Γ.g.nH} {f : Fin nf} (c : ℂ)
    (hk : Γ.g.kind v = .qqg f) (hf : findField Γ v .gluon 0 = some hg)
    (hr : (r == hg || Γ.g.pair r == hg) = true)
    (hn : Γ.g.kind (Γ.g.vtx (Γ.g.pair hg)) ≠ .eikonalG) :
    vertexLineD t .metric [(r, (c, .label, .label))] v =
      [(Chain.sideConj (Γ.side v) (I * (4 * Real.pi : ℝ)), [.idx (r : ℕ)])] := by
  simp only [vertexLineD, hk, Model.SM.lineRule, hf, List.find?_cons, hr, ite_eq_right hn,
    ite_self, fsmul, List.map_cons, List.map_nil, mul_one]
  rfl

/-- **[P4.h13.l5]** Vertices the transport applies to: currents, and quark–gluon vertices of the gluon line `r`. -/
def GoodVtx (r : Fin Γ.g.nH) (v : Fin Γ.g.nV) : Prop :=
  (∃ f, Γ.g.kind v = .current f) ∨ ∃ f g, Γ.g.kind v = .qqg f ∧ findField Γ v .gluon 0 = some g ∧
    (g = r ∨ g = Γ.g.pair r) ∧ Γ.g.kind (Γ.g.vtx (Γ.g.pair g)) ≠ .eikonalG ∧
    ((hList Γ v).filter fun h => Γ.g.field h = .gluon).length ≤ 1

/-- **[P4.h13.l6]** The vertex line of a relabelled graph. -/
theorem vertexLineD_unrelabel_lab (k : Kin nf) (R : MomentumRouting (Γ.relabel σV σH)) {r : Fin Γ.g.nH}
    (hr8 : (r : ℕ) = 8) (hn8 : Γ.g.nH ≠ 8) {r' : Fin (Γ.relabel σV σH).g.nH} (hr' : r' = σH r ∨ r' = σH (Γ.g.pair r)) (c : ℂ)
    {v : Fin Γ.g.nV} (hv : GoodVtx r v) :
    vertexLineD (Term.base k R) .metric
        [(r', (c, .label, .label))] (σV v) =
      (vertexLineD (Term.base k R.unrelabel) .metric [(r, (c, .label, .label))] v).map
        (relab (r' : ℕ)) := by
  rcases hv with ⟨f, hk⟩ | ⟨f, g, hk, hf, hg, hn, hu⟩
  · rw [vertexLineD_current (f := f) _ _ hk,
      vertexLineD_current (f := f) _ _ ((relabel_kind _ σV σH v).trans hk), relabel_side]
    simp only [List.map_cons, List.map_nil, relab, setLab, hn8, ite_false]
    rfl
  · have hf' : findField (Γ.relabel σV σH) (σV v) .gluon 0 = some (σH g) := by
      rw [findField_unrelabel_of_le v .gluon hu, hf]; rfl
    have hrg : (r == g || Γ.g.pair r == g) = true := by
      rcases hg with rfl | rfl <;> simp
    have hrg' : (r' == (σH g : Fin (Γ.relabel σV σH).g.nH) ||
        (Γ.relabel σV σH).g.pair r' == (σH g : Fin (Γ.relabel σV σH).g.nH)) = true := by
      refine (Bool.or_eq_true _ _).mpr ?_
      rcases hr' with rfl | rfl <;> rcases hg with rfl | rfl
      · exact .inl (beq_iff_eq.2 rfl)
      · exact .inr (beq_iff_eq.2 (relabel_pair _ σV σH _))
      · exact .inr (beq_iff_eq.2 ((relabel_pair _ σV σH _).trans
          (congrArg σH (Γ.g.pair_invol _))))
      · exact .inl (beq_iff_eq.2 rfl)
    have hn' : (Γ.relabel σV σH).g.kind ((Γ.relabel σV σH).g.vtx ((Γ.relabel σV σH).g.pair (σH g))) ≠
        .eikonalG := by
      erw [relabel_pair, relabel_vtx, relabel_kind]; exact hn
    rw [vertexLineD_qqg (f := f) _ c hk hf hrg hn,
      vertexLineD_qqg (f := f) _ c ((relabel_kind _ σV σH v).trans hk) hf' hrg' hn', relabel_side]
    simp only [List.map_cons, List.map_nil, relab, setLab, hr8, ite_true]

/-- **[P4.h13.l6]** No counterterm line at these vertices. -/
theorem ctVertexLineD_good (t : Term Γ) (H : HardSplit Γ) {ho r : Fin Γ.g.nH} (hv : GoodVtx r (Γ.g.vtx ho)) :
    ctVertexLineD t H .metric ho = [] := by
  rcases hv with ⟨f, hk⟩ | ⟨f, g, hk, -⟩ <;> simp [ctVertexLineD, hk]

/-- **[P4.h13.l7]** `flatMap` along a transported list. -/
theorem flatMap_map_congr {α β γ δ : Type*} (s : α → β) (F : α → List γ) (F' : β → List δ) (φ : γ → δ) :
    ∀ l : List α, (∀ a ∈ l, F' (s a) = (F a).map φ) → (l.map s).flatMap F' = (l.flatMap F).map φ
  | [], _ => rfl
  | a :: l, h => by
    rw [List.map_cons, List.flatMap_cons, List.flatMap_cons, List.map_append, h a (List.mem_cons_self ..),
      flatMap_map_congr s F F' φ l fun b hb => h b (List.mem_cons_of_mem _ hb)]

/-- **[P4.h13.l8] The chain of a relabelled graph** is the chain with the gluon's label changed. -/
theorem chainLineD_unrelabel_lab (k : Kin nf) (R : MomentumRouting (Γ.relabel σV σH))
    (H : HardSplit (Γ.relabel σV σH)) (η : ℝ) {r : Fin Γ.g.nH} (hr8 : (r : ℕ) = 8) (hn8 : Γ.g.nH ≠ 8)
    {r' : Fin (Γ.relabel σV σH).g.nH} (hr' : r' = σH r ∨ r' = σH (Γ.g.pair r)) (c : ℂ) (h0 : Fin Γ.g.nH)
    (hs : List (Fin Γ.g.nH)) (hv : ∀ h ∈ hs, GoodVtx r (Γ.g.vtx h)) :
    chainLineD (Term.base k R) H η .metric (σH h0 :: hs.map σH)
        [(r', (c, .label, .label))] =
      (chainLineD (Term.base k R.unrelabel) ⟨H.dir, H.loops, H.lsq, H.extra⟩ η .metric (h0 :: hs)
        [(r, (c, .label, .label))]).map (relab (r' : ℕ)) := by
  have hq : ∀ h, quarkLineD (Term.base k R) H η (σH h) = (quarkLineD (Term.base k R.unrelabel)
      ⟨H.dir, H.loops, H.lsq, H.extra⟩ η h).map (relab (r' : ℕ)) := fun h => by
    rw [quarkLineD_relab _ (fun _ => rfl)]
    exact quarkLineD_base_unrelabel k R H η h
  have hE : chainElemsD (Term.base k R) H η .metric (σH h0 :: hs.map σH)
        [(r', (c, .label, .label))] =
      (chainElemsD (Term.base k R.unrelabel) ⟨H.dir, H.loops, H.lsq, H.extra⟩ η .metric (h0 :: hs)
        [(r, (c, .label, .label))]).map (List.map (relab (r' : ℕ))) := by
    simp only [chainElemsD]
    rw [List.map_append]
    refine congrArg₂ (· ++ ·) ?_ (congrArg (fun x => [x]) (hq h0))
    refine (congrArg (List.flatMap _) (List.map_reverse (f := σH) (l := hs)).symm).trans ?_
    refine flatMap_map_congr _ _ _ _ _ fun h hh => ?_
    have hg := hv h (List.mem_reverse.1 hh)
    have e1 : vertexLineD (Term.base k R) .metric
        [(r', (c, .label, .label))] ((Γ.relabel σV σH).g.vtx (σH h)) =
        (vertexLineD (Term.base k R.unrelabel) .metric [(r, (c, .label, .label))] (Γ.g.vtx h)).map
          (relab (r' : ℕ)) :=
      (congrArg _ (relabel_vtx _ σV σH h)).trans
        (vertexLineD_unrelabel_lab k R hr8 hn8 hr' c hg)
    have e2 : ctVertexLineD (Term.base k R) H .metric (σH h) = [] :=
      (ctVertexLineD_base_unrelabel k R H .metric h).trans (ctVertexLineD_good _ _ hg)
    simp only [List.map_cons, List.map_nil]
    rw [hq h, e1, e2, ctVertexLineD_good _ _ hg, List.append_nil, List.append_nil]
  simp only [chainLineD, List.map_cons, List.map_nil]
  rw [hE, map_foldr_fmul, map_fsmul]

/-! ### Contracted words do not depend on the label -/

open Chain in
/-- **[P4.h13.l9]** -/
theorem label_left (H : HardSplit Γ) (d C : ℂ) (p a b q c : Fin 4 → ℂ) (m : ℕ) :
    flatMatD H d [(C, [.vec p, .vec a, .idx m, .vec b, .vec q, .vec c, .idx m])] = flatMatD H d [(C, [.vec p, .vec a, .idx 8, .vec b, .vec q, .vec c, .idx 8])] := by
  by_cases hC : C = 0 <;> cases hx : H.extra <;>
    simp [flatMatD, hC, hx, uncrossSplitEps, uncrossSplit, cdrTermEps, cdrTerm, toWord,
      wsum, Atom.vecOf, ltCount, labelFree, DiracWord.prod, rules_γ, Atom.isLT, LPoly.zeroW,
      List.countP_cons, List.findSome?_cons, elimN, pickLabel, List.filterMap, innermost, Atom.label?,
      elimTerm, splitPair, splitAux, Atom.hasLabel, cpair, cpairRev, mul_assoc]

open Chain in
/-- **[P4.h13.l9]** -/
theorem label_right (H : HardSplit Γ) (d C : ℂ) (p a b q c : Fin 4 → ℂ) (m : ℕ) :
    flatMatD H d [(C, [.idx m, .vec c, .vec q, .vec b, .idx m, .vec a, .vec p])] = flatMatD H d [(C, [.idx 8, .vec c, .vec q, .vec b, .idx 8, .vec a, .vec p])] := by
  by_cases hC : C = 0 <;> cases hx : H.extra <;>
    simp [flatMatD, hC, hx, uncrossSplitEps, uncrossSplit, cdrTermEps, cdrTerm, toWord,
      wsum, Atom.vecOf, ltCount, labelFree, DiracWord.prod, rules_γ, Atom.isLT, LPoly.zeroW,
      List.countP_cons, List.findSome?_cons, elimN, pickLabel, List.filterMap, innermost, Atom.label?,
      elimTerm, splitPair, splitAux, Atom.hasLabel, cpair, cpairRev, mul_assoc]

open Chain in
/-- **[P4.h13.l9]** -/
theorem label_struck (H : HardSplit Γ) (d C : ℂ) (p a b q c : Fin 4 → ℂ) (m : ℕ) :
    flatMatD H d [(C, [.vec p, .vec a, .idx m, .vec b, .idx m, .vec c, .vec p])] = flatMatD H d [(C, [.vec p, .vec a, .idx 8, .vec b, .idx 8, .vec c, .vec p])] := by
  by_cases hC : C = 0 <;> cases hx : H.extra <;>
    simp [flatMatD, hC, hx, uncrossSplitEps, uncrossSplit, cdrTermEps, cdrTerm, toWord,
      wsum, Atom.vecOf, ltCount, labelFree, DiracWord.prod, rules_γ, Atom.isLT, LPoly.zeroW,
      List.countP_cons, List.findSome?_cons, elimN, pickLabel, List.filterMap, innermost, Atom.label?,
      elimTerm, splitPair, splitAux, Atom.hasLabel, cpair, cpairRev, mul_assoc]

/-! ### Contraction, chain and loops of a relabelled graph -/

/-- **[P4.h13.l10]** Distinct species: at most one half-edge per species. -/
theorem filter_length_le_one {α β : Type*} [DecidableEq β] (l : List α) (g : α → β) (hn : (l.map g).Nodup)
    (b : β) : (l.filter fun a => g a = b).length ≤ 1 := by
  have h := List.nodup_iff_count_le_one.mp hn b
  rw [List.count_eq_length_filter, List.filter_map, List.length_map] at h
  exact (congrArg List.length (List.filter_congr fun a _ => by
    by_cases hab : g a = b <;> simp [hab])).le.trans h

/-- **[P4.h13.l11]** The colour and spin contraction [G.37.E27] of a relabelled graph. -/
theorem quarkContraction_unrelabel (t : Term Γ) (t' : Term (Γ.relabel σV σH)) (hkin : t'.kin = t.kin)
    (hop : ∀ v, isPdfOp (Γ := Γ) v = false) (heik : ∀ v, Γ.g.kind v ≠ .eikonalG)
    (hu : ∀ v f, ((hList Γ v).filter fun h => Γ.g.field h = f).length ≤ 1)
    (hfix : ∀ h, Γ.g.pair h ≠ h)
    (hsym : ∀ (σ : Assign Γ) h, pairColorFactor σ (Γ.g.pair h) = pairColorFactor σ h)
    (a b : Fin Γ.g.nH) (M : Matrix (Fin 4) (Fin 4) ℂ) :
    quarkContraction t' (σH a) (σH b) M = quarkContraction t a b M := by
  have hcol : ∀ σ : Assign Γ, colorFactorD t' (fun e => σ (σH.symm e) : Assign (Γ.relabel σV σH)) =
      colorFactorD t σ := by
    intro σ
    refine (colorFactorD_eq_prod t' _).trans (Eq.trans ?_ (colorFactorD_eq_prod t σ).symm)
    rw [prod_pairColorFactor_unrelabel (σV := σV) σ hfix (hsym σ)]
    congr 1
    refine (Fintype.prod_equiv σV _ _ fun v => ?_).symm
    exact (vertexColorFactor_unrelabel t t' hkin σ v (hop v) (heik v) (hu v)).symm
  have hc3 : ∀ (σ : Assign Γ) (e : Fin Γ.g.nH),
      col3 ((Γ.relabel σV σH).g.field (σH e)) (σ (σH.symm (σH e))).2 = col3 (Γ.g.field e) (σ e).2 := by
    intro σ e
    change col3 (Γ.g.field (σH.symm (σH e))) (σ (σH.symm (σH e))).2 = _
    rw [Equiv.symm_apply_apply]
  unfold quarkContraction
  rw [sum_assign_unrelabel]
  refine Finset.sum_congr rfl fun σ _ => ?_
  dsimp only
  have s1 := spin4_unrelabel (σV := σV) (σH := σH) σ a
  have s2 := spin4_unrelabel (σV := σV) (σH := σH) σ b
  dsimp only at s1 s2
  erw [hcol σ, s1, s2, hc3 σ a, hc3 σ b]

/-- **[P4.h13.l12]** The exponent of a graph without closed quark walks is `0`.
Old → new (Q-CUTSIGN (a), project lead 2026-12-25): new hypothesis `hc`, the quark lines cross the cut in
one direction only; a returning line gives the exponent [GE.E12b] a `1`. -/
theorem closedFermionLoops_zero {G : CutGraph nf} (ha : ∀ h : Fin G.g.nH, h ∉ walkQuark G.g.nH h)
    {a : Bool} (hc : noSideStep G a = true) : closedFermionLoops (Γ := G) = 0 :=
  closedFermionLoops_eq_zero_of_oneWay ha hc

/-- **[P4.h13.l12]** -/
theorem acyclic_relabel (hu : ∀ v f, ((hList Γ v).filter fun h => Γ.g.field h = .quark f).length ≤ 1)
    (ha : ∀ h : Fin Γ.g.nH, h ∉ walkQuark Γ.g.nH h) :
    ∀ h : Fin (Γ.relabel σV σH).g.nH, h ∉ walkQuark (Γ.relabel σV σH).g.nH h := by
  intro h
  obtain ⟨a, rfl⟩ := σH.surjective h
  erw [walkQuark_unrelabel hu]
  intro hm
  obtain ⟨b, hb, he⟩ := List.mem_map.mp hm
  exact ha a (σH.injective he ▸ hb)

/-- **[P4.h13.l13]** The external insertion test of a relabelled graph. -/
theorem externalInsertion_unrelabel (R : MomentumRouting (Γ.relabel σV σH)) :
    externalInsertion R = externalInsertion R.unrelabel := by
  apply Bool.eq_iff_iff.mpr
  simp only [externalInsertion, Bool.and_eq_true, List.any_eq_true, List.mem_finRange, true_and]
  constructor
  · rintro ⟨h, ha, h', hb, hs⟩
    obtain ⟨a, rfl⟩ := σH.surjective h
    obtain ⟨b, rfl⟩ := σH.surjective h'
    refine ⟨a, ?_, b, ?_, ?_⟩
    · simpa only [isCut_relabel, relabel_pair, relabel_vtx, relabel_kind, relabel_field] using ha
    · simpa only [relabel_vtx, relabel_kind, relabel_field] using hb
    · simpa only [relabel_pair, MomentumRouting.unrelabel] using! hs
  · rintro ⟨a, ha, b, hb, hs⟩
    refine ⟨σH a, ?_, σH b, ?_, ?_⟩
    · simpa only [isCut_relabel, relabel_pair, relabel_vtx, relabel_kind, relabel_field] using ha
    · simpa only [relabel_vtx, relabel_kind, relabel_field] using hb
    · simpa only [relabel_pair, MomentumRouting.unrelabel] using! hs

/-- **[P4.h13.l14]** [G.37.E25] when the target legs are found by side. -/
theorem externalPoint_unique (R : MomentumRouting Γ) (q : LC) {a b : Fin Γ.g.nH} {k : Fin Γ.g.loops}
    (hT : ∀ h, Γ.g.kind (Γ.g.vtx h) = .target ↔ h = a ∨ h = b)
    (ha : Γ.side (Γ.g.vtx (Γ.g.pair a)) = true) (hb : Γ.side (Γ.g.vtx (Γ.g.pair b)) = false)
    (hk : (List.finRange Γ.g.loops).find? (fun k => R.loopCoeff a k == 1 || R.loopCoeff a k == -1) =
      some k) :
    PartonicEval.externalPoint R q =
      some (a, b, pinExternal R q (momentum 1) a k fun _ => ⟨0, 0, 0⟩) := by
  have hm : ∀ h, h ∈ ((List.finRange Γ.g.nH).filter fun h => Γ.g.kind (Γ.g.vtx h) == .target) ↔
      h = a ∨ h = b := fun h => by
    rw [List.mem_filter, beq_iff_eq, hT]; simp
  have f1 : ((List.finRange Γ.g.nH).filter fun h => Γ.g.kind (Γ.g.vtx h) == .target).find?
      (fun h => Γ.side (Γ.g.vtx (Γ.g.pair h))) = some a :=
    find?_eq_some_of_unique ((hm a).2 (.inl rfl)) ha fun h hh hs => by
      rcases (hm h).1 hh with rfl | rfl
      · rfl
      · rw [hb] at hs; cases hs
  have f2 : ((List.finRange Γ.g.nH).filter fun h => Γ.g.kind (Γ.g.vtx h) == .target).find?
      (fun h => !Γ.side (Γ.g.vtx (Γ.g.pair h))) = some b :=
    find?_eq_some_of_unique ((hm b).2 (.inr rfl)) (by rw [hb]; rfl) fun h hh hs => by
      rcases (hm h).1 hh with rfl | rfl
      · rw [ha] at hs; cases hs
      · rfl
  simp only [PartonicEval.externalPoint]
  rw [f1, f2]
  simp only [Option.bind_eq_bind, Option.bind_some, hk]
  rfl

/-! ### The numerator of a relabelled graph -/

section Real

variable {f : Fin nf} {p : Fin 12 → Fin 12} {hp : ∀ h, p (p h) = h} {sx sy : Bool}

/-- **[P4.h13.m1]** The vertices of `realG` carry each species once. -/
theorem slots_real (v : Fin 5) (g : FieldKind nf) :
    ((hList (realG f p hp sx sy) v).filter fun h => (realG f p hp sx sy).g.field h = g).length ≤ 1 := by
  refine filter_length_le_one _ _ ?_ g
  fin_cases v <;> simp [hList, List.finRange_succ]

/-- **[P4.h13.m1]** The vertices of the half-edges `2, …, 11`. -/
theorem goodVtx_real (hp8 : p 8 = 11) (hp11 : p 11 = 8) (h : Fin 12) (h0 : h ≠ 0) (h1 : h ≠ 1) :
    GoodVtx (Γ := realG f p hp sx sy) (8 : Fin 12) ((realG f p hp sx sy).g.vtx h) := by
  have e3 : findField (realG f p hp sx sy) (3 : Fin 5) .gluon 0 = some (8 : Fin 12) := by
    simp (config := {decide := true}) [findField, hList, List.finRange_succ]
  have e4 : findField (realG f p hp sx sy) (4 : Fin 5) .gluon 0 = some (11 : Fin 12) := by
    simp (config := {decide := true}) [findField, hList, List.finRange_succ]
  have g3 : GoodVtx (Γ := realG f p hp sx sy) (8 : Fin 12) (3 : Fin 5) :=
    .inr ⟨f, (8 : Fin 12), rfl, e3, .inl rfl, by
      change (realG f p hp sx sy).g.kind ((realG f p hp sx sy).g.vtx (p 8)) ≠ _
      rw [hp8]; simp, slots_real _ _⟩
  have g4 : GoodVtx (Γ := realG f p hp sx sy) (8 : Fin 12) (4 : Fin 5) :=
    .inr ⟨f, (11 : Fin 12), rfl, e4, .inr hp8.symm, by
      change (realG f p hp sx sy).g.kind ((realG f p hp sx sy).g.vtx (p 11)) ≠ _
      rw [hp11]; simp, slots_real _ _⟩
  fin_cases h
  · exact absurd rfl h0
  · exact absurd rfl h1
  · exact .inl ⟨f, rfl⟩
  · exact .inl ⟨f, rfl⟩
  · exact .inl ⟨f, rfl⟩
  · exact .inl ⟨f, rfl⟩
  · exact g3
  · exact g3
  · exact g3
  · exact g4
  · exact g4
  · exact g4

/-- **[P4.h13.m2]** What the transport of the numerator needs from a graph `realG`: the chain `0, h₁, …, h₄`, no
closed loop, and words whose contraction does not depend on the gluon label. -/
structure ChainData (f : Fin nf) (p : Fin 12 → Fin 12) (hp : ∀ h, p (p h) = h) (sx sy : Bool)
    (h1 h2 h3 h4 : Fin 12) : Prop where
  p8 : p 8 = 11
  p11 : p 11 = 8
  p4 : p h4 = 1
  cut8 : sx ≠ sy
  off : ∀ h ∈ [h1, h2, h3, h4], h ≠ 0 ∧ h ≠ 1
  oc : ∀ (k : Kin nf), k.pdf = none → ∀ R : MomentumRouting (realG f p hp sx sy),
    openChain (Term.base k R) = some [(0 : Fin 12), h1, h2, h3, h4]
  acyc : ∀ h : Fin 12, h ∉ walkQuark (Γ := realG f p hp sx sy) 12 h
  fix : ∀ h, p h ≠ h
  sym : ∀ (σ : Assign (realG f p hp sx sy)) (h : Fin 12),
    pairColorFactor σ (p h) = pairColorFactor σ h
  word : ∀ (k : Kin nf) (R : MomentumRouting (realG f p hp sx sy)) (H : HardSplit (realG f p hp sx sy)),
    H.dir = 0 → ∀ d : ℂ, ∃ C w,
      Lead (chainLineD (Term.base k R) H 0 .metric [(0 : Fin 12), h1, h2, h3, h4]
        [((8 : Fin 12), (-1, .label, .label))]) C w ∧
      ∀ m : ℕ, m ≠ 12 → flatMatD H d [(C, w.map (setLab m))] = flatMatD H d [(C, w)] ∧
        flatMatD H d [(C, (w.map (setLab m)).map (photonSub 12))] =
          flatMatD H d [(C, w.map (photonSub 12))]

/-- **[P4.h13.m3] The numerator [G.37.E28] of a relabelled graph** is that of the pulled-back routing. -/
theorem numerator_unrelabel {h1 h2 h3 h4 : Fin 12} (D : ChainData f p hp sx sy h1 h2 h3 h4)
    (σV : Equiv.Perm (Fin (realG f p hp sx sy).g.nV)) (σH : Equiv.Perm (Fin (realG f p hp sx sy).g.nH))
    (k : Kin nf) (hk : k.pdf = none) (R : MomentumRouting ((realG f p hp sx sy).relabel σV σH))
    (H : HardSplit ((realG f p hp sx sy).relabel σV σH)) (hH : H.dir = 0) (d : ℂ) :
    quarkDISNumerator (Term.base k R) H 0 d =
      quarkDISNumerator (Term.base k R.unrelabel) ⟨H.dir, H.loops, H.lsq, H.extra⟩ 0 d := by
  have hcut8 : Canon.isCut (realG f p hp sx sy) (8 : Fin 12) = true := by
    have h := D.cut8
    have h8 := D.p8
    simp [Canon.isCut, h8, h]
  have hcut11 : Canon.isCut (realG f p hp sx sy) (11 : Fin 12) = true := by
    have h := D.cut8.symm
    have h8 := D.p11
    simp [Canon.isCut, h8, h]
  have hT : ∀ v : Fin 5, (realG f p hp sx sy).g.kind v = .target ↔ v = 0 := by
    intro v; fin_cases v <;> simp
  have hoc := D.oc k hk R.unrelabel
  have hoc' := openChain_unrelabel k R (vT := (0 : Fin 5)) (a := (0 : Fin 12)) hT
    (by simp (config := {decide := true}) [hList, List.finRange_succ, List.filter])
    (fun v g => slots_real v _) hoc
  have hgf : ∀ h : Fin 12, (realG f p hp sx sy).g.field h = .gluon ↔ h = 8 ∨ h = 11 := by
    intro h; fin_cases h <;> simp
  have hgr : gluonReps (Γ := realG f p hp sx sy) = [(8 : Fin 12)] := by
    refine filter_eq_singleton_of_unique (List.nodup_finRange _) (List.mem_finRange _) ?_ ?_
    · have : (8 : Fin 12) < p 8 := by rw [D.p8]; decide
      simpa using this
    · intro h _ hh
      rw [Bool.and_eq_true, decide_eq_true_iff, beq_iff_eq] at hh
      rcases (hgf h).1 hh.2 with rfl | rfl
      · rfl
      · have : (11 : Fin 12) < p 11 := hh.1
        rw [D.p11] at this; exact absurd this (by decide)
  obtain ⟨r', hr', hgr'⟩ : ∃ r' : Fin ((realG f p hp sx sy).relabel σV σH).g.nH,
      (r' = σH (8 : Fin 12) ∨ r' = σH ((realG f p hp sx sy).g.pair (8 : Fin 12))) ∧
      gluonReps (Γ := (realG f p hp sx sy).relabel σV σH) =
        [r'] := by
    have hne : σH (8 : Fin 12) ≠ σH (11 : Fin 12) := fun e => by
      have := σH.injective e; exact absurd this (by simp)
    have p8' : ((realG f p hp sx sy).relabel σV σH).g.pair (σH (8 : Fin 12)) = σH (11 : Fin 12) :=
      (relabel_pair _ σV σH _).trans (congrArg σH D.p8)
    have p11' : ((realG f p hp sx sy).relabel σV σH).g.pair (σH (11 : Fin 12)) = σH (8 : Fin 12) :=
      (relabel_pair _ σV σH _).trans (congrArg σH D.p11)
    have fl : ∀ h : Fin (realG f p hp sx sy).g.nH, ((realG f p hp sx sy).relabel σV σH).g.field (σH h) = .gluon ↔
        h = (8 : Fin 12) ∨ h = (11 : Fin 12) := fun h => by
      rw [relabel_field]; exact hgf h
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · refine ⟨σH (8 : Fin 12), .inl rfl, ?_⟩
      refine filter_eq_singleton_of_unique (List.nodup_finRange _) (List.mem_finRange _) ?_ ?_
      · rw [Bool.and_eq_true, decide_eq_true_iff, beq_iff_eq]
        exact ⟨by rw [p8']; exact hlt, (fl _).2 (.inl rfl)⟩
      · intro h _ hh
        obtain ⟨h, rfl⟩ := σH.surjective h
        rw [Bool.and_eq_true, decide_eq_true_iff, beq_iff_eq] at hh
        rcases (fl h).1 hh.2 with rfl | rfl
        · rfl
        · rw [p11'] at hh; exact absurd hh.1 (not_lt.2 hlt.le)
    · refine ⟨σH (11 : Fin 12), .inr (congrArg σH D.p8.symm), ?_⟩
      refine filter_eq_singleton_of_unique (List.nodup_finRange _) (List.mem_finRange _) ?_ ?_
      · rw [Bool.and_eq_true, decide_eq_true_iff, beq_iff_eq]
        exact ⟨by rw [p11']; exact hlt, (fl _).2 (.inr rfl)⟩
      · intro h _ hh
        obtain ⟨h, rfl⟩ := σH.surjective h
        rw [Bool.and_eq_true, decide_eq_true_iff, beq_iff_eq] at hh
        rcases (fl h).1 hh.2 with rfl | rfl
        · rw [p8'] at hh; exact absurd hh.1 (not_lt.2 hlt.le)
        · rfl
  have hcutr : Canon.isCut ((realG f p hp sx sy).relabel σV σH) r' = true := by
    rcases hr' with rfl | rfl
    · exact (isCut_relabel _ σV σH _).trans hcut8
    · refine (isCut_relabel _ σV σH _).trans ?_
      rw [show (realG f p hp sx sy).g.pair (8 : Fin 12) = (11 : Fin 12) from D.p8]; exact hcut11
  have hgt := gluonTermsD_cut (Term.base k R.unrelabel) ⟨H.dir, H.loops, H.lsq, H.extra⟩ 0 hcut8 fun _ => rfl
  have hgt' := gluonTermsD_cut (Term.base k R) H 0 hcutr fun _ => rfl
  obtain ⟨C, w, hL, hw⟩ := D.word k R.unrelabel ⟨H.dir, H.loops, H.lsq, H.extra⟩ hH d
  obtain ⟨w1, w2⟩ := hw (r' : ℕ) (by have := r'.isLt; exact ne_of_lt this)
  have hL' : Lead (chainLineD (Term.base k R) H 0 .metric
      [σH (0 : Fin 12), σH h1, σH h2, σH h3, σH h4]
      [(r', (-1, .label, .label))]) C
      (w.map (setLab (r' : ℕ))) := by
    have e := chainLineD_unrelabel_lab k R H 0 (r := (8 : Fin 12)) rfl (by simp) hr' (-1) (0 : Fin 12)
      [h1, h2, h3, h4] fun h hh => goodVtx_real D.p8 D.p11 h (D.off h hh).1 (D.off h hh).2
    have h := hL.map (List.map (setLab (r' : ℕ)))
    exact e ▸ h
  have hz' := closedFermionLoops_relabel_of_acyclic σV σH (acyclic_relabel (σV := σV) (σH := σH)
    (fun v g => slots_real v (.quark g)) D.acyc) D.acyc
  rw [quarkDISNumerator_eq _ H 0 d hoc' hgr' hgt' hL', quarkDISNumerator_eq _ _ 0 d hoc hgr hgt hL, hz']
  have e4 : ((realG f p hp sx sy).relabel σV σH).g.pair (σH h4) = σH (1 : Fin 12) :=
    (relabel_pair _ σV σH _).trans (congrArg σH D.p4)
  have e4' : (realG f p hp sx sy).g.pair h4 = (1 : Fin 12) := D.p4
  have hcon := quarkContraction_unrelabel (σV := σV) (σH := σH) (Term.base k R.unrelabel) (Term.base k R) rfl
    (fun v => by fin_cases v <;> rfl) (fun v => by fin_cases v <;> simp) (fun v g => slots_real v g)
    D.fix (fun σ h => D.sym σ h) (0 : Fin 12) (1 : Fin 12)
  rw [e4, e4', hcon]
  congr 2
  change _ • flatMatD (Γ := realG f p hp sx sy) ⟨H.dir, H.loops, H.lsq, H.extra⟩ d [(C, w.map (setLab (r' : ℕ)))] +
    _ • flatMatD (Γ := realG f p hp sx sy) ⟨H.dir, H.loops, H.lsq, H.extra⟩ d
      [(C, (w.map (setLab (r' : ℕ))).map (photonSub 12))] = _
  rw [w1, w2]
  rfl

end Real

end DISFact.HardKernelReal
