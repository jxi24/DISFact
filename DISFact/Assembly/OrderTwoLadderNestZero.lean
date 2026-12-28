import DISFact.Assembly.HardKernelRealNestedClass
import DISFact.Assembly.HardKernelRegionRealRungClass
import DISFact.Assembly.RelabelPairList
import DISFact.Graphs.KGluonHardEnd
import DISFact.Graphs.LowOrderBubble

/-!
# [P4.h13.reg.c.z] The region terms of the rung with a K-gluon across the cut

Every term with `T_{T,x}` or `T_{T,y}` on the rung contains the product `l̸̂ Ŝ̸` of the K-gluon slash and the next quark line.
Both momenta are projected on the plus direction, so the product is `0` and the pre-integrand is `0` at every `η`.
-/

namespace DISFact.RegionReal

open Complex Chain MeasureTheory Filter Topology _root_.DISFact.GE _root_.DISFact.PartonicEval _root_.DISFact.CtGraphs
  _root_.DISFact.OrderTwo _root_.DISFact.HardKernelReal

/-! ### Words -/

section Words

variable {nf : ℕ} {Γ : CutGraph nf} (H : HardSplit Γ) {d : ℂ}

/-- **[P4.h13.reg.c.z.a1]** Two slashed momenta along the plus direction multiply to `0`. -/
theorem gamma_plus_mul (A B : ℝ) : DiracModel4.γ (cvec ⟨A, 0, 0⟩) * DiracModel4.γ (cvec ⟨B, 0, 0⟩) = 0 := by
  have dec : ∀ a : ℝ, cvec (⟨a, 0, 0⟩ : LC) = (a : ℂ) • cvec ⟨1, 0, 0⟩ := fun a => cvec_of_collinear rfl rfl
  have hn : DiracModel4.g (cvec ⟨1, 0, 0⟩) (cvec ⟨1, 0, 0⟩) = 0 := by rw [g_cvec]; simp [LC.dot]
  rw [dec A, dec B, map_smul, map_smul, smul_mul_assoc, mul_smul_comm, slash_sq_zero hn, smul_zero, smul_zero]

/-- **[P4.h13.reg.c.z.a2]** A flat line is `0` if each word with a nonzero coefficient has the matrix `0`. -/
theorem flatMatD_zero_of_words (hx : H.extra = true) (ts : List (FTerm (Fin 4 → ℂ)))
    (h : ∀ x ∈ ts, x.1 ≠ 0 → rawMat H d [(x.1, x.2)] = some 0) : flatMatD H d ts = 0 := by
  have := flatMatD_words_of_ne H hx d (ts.map fun x => (x.1, x.2, 0)) (by
    intro x hx' h0
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx'
    simpa using h y hy h0)
  simpa [List.map_map, Function.comp_def] using this

variable (k : ℂ) {a b : Fin 4 → ℂ} (hab : DiracModel4.γ a * DiracModel4.γ b = 0) (P c e g : Fin 4 → ℂ) (n : ℕ)

include hab in
/-- **[P4.h13.reg.c.z.a3]** Words that begin with two vectors whose slashes multiply to `0`. -/
theorem rawMat_head :
    rawMat H d [(k, [.vec a, .vec b, .idx n, .vec c, .idx n])] = some 0 ∧
    rawMat H d [(k, [.vec a, .vec b, .vec P, .vec c, .vec e])] = some 0 ∧
    rawMat H d [(k, [.vec a, .vec b, .vec P, .vec c, .vec e, .vec g])] = some 0 := by
  have h' : ∀ X, DiracModel4.γ a * (DiracModel4.γ b * X) = 0 := fun X => by
    rw [← mul_assoc, hab, zero_mul]
  refine ⟨?_, ?_, ?_⟩ <;>
  simp [rawMat, uncrossSplitEps, cdrTermEps, toWord, wsum, Atom.vecOf, ltCount, labelFree,
    DiracWord.prod, rules_γ, Atom.isLT, LPoly.zeroW, List.findSome?_cons, elimN, pickLabel,
    List.filterMap, innermost, Atom.label?, elimTerm, splitPair, splitAux, Atom.hasLabel, cpair, cpairRev, mul_assoc, h']

include hab in
/-- **[P4.h13.reg.c.z.a4]** Words that end with two vectors whose slashes multiply to `0`, or have one more vector. -/
theorem rawMat_tail :
    rawMat H d [(k, [.idx n, .vec c, .idx n, .vec a, .vec b])] = some 0 ∧
    rawMat H d [(k, [.vec P, .vec c, .vec e, .vec a, .vec b])] = some 0 ∧
    rawMat H d [(k, [.vec P, .vec c, .vec e, .vec a, .vec b, .vec g])] = some 0 := by
  have h' : ∀ X, DiracModel4.γ a * (DiracModel4.γ b * X) = 0 := fun X => by
    rw [← mul_assoc, hab, zero_mul]
  refine ⟨?_, ?_, ?_⟩ <;>
  simp [rawMat, uncrossSplitEps, cdrTermEps, toWord, wsum, Atom.vecOf, ltCount, labelFree,
    DiracWord.prod, rules_γ, Atom.isLT, LPoly.zeroW, List.findSome?_cons, elimN, pickLabel,
    List.filterMap, innermost, Atom.label?, elimTerm, splitPair, splitAux, Atom.hasLabel, cpair, cpairRev, mul_assoc, hab, h']

variable (t : Term Γ) (hx : H.extra = true) (v l s s' u w p₁ q p₂ : ℂ) (S N : Fin 4 → ℂ)

/-- **[P4.h13.reg.c.z.a5]** The flat line of a slashed momentum without `l̸_T`. -/
def pureLine (v : ℂ) (a : Fin 4 → ℂ) : List (FTerm (Fin 4 → ℂ)) := [(v, [.vec a]), (0, [.lT])]

include hab hx in
/-- **[P4.h13.reg.c.z.a6]** The hard piece with the K-gluon next to a projected line, at its left or right end. -/
theorem flatMatD_hard_zero (pm : PhotonMode) :
    flatMatD H d (fmul (pureLine v a) (fmul (pureLine l b) (fmul [(p₁, [photonAtom t pm])] (fmul (pureLine q c)
      (fmul [(p₂, [photonAtom t pm])] fone))))) = 0 ∧
    flatMatD H d (fmul [(p₁, [photonAtom t pm])] (fmul (pureLine q c) (fmul [(p₂, [photonAtom t pm])]
      (fmul (pureLine v a) (fmul (pureLine l b) fone))))) = 0 := by
  constructor <;> refine flatMatD_zero_of_words H hx _ ?_ <;> cases pm <;>
    simp only [pureLine, fmul, fone, photonAtom, List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil, List.cons_append,
      List.nil_append, List.append_nil, List.forall_mem_cons, zero_mul, mul_zero, ne_eq, not_true_eq_false, false_implies,
      List.not_mem_nil, implies_true, and_true]
  · exact fun _ => (rawMat_head H _ hab 0 _ 0 0 _).1
  · exact fun _ => (rawMat_head H _ hab _ _ _ 0 0).2.1
  · exact fun _ => (rawMat_tail H _ hab 0 _ 0 0 _).1
  · exact fun _ => (rawMat_tail H _ hab _ _ _ 0 0).2.1

/-- **[P4.h13.reg.c.z.a7]** A word with one `l̸_T` has the matrix `0`. -/
theorem rawMat_lT (w : List (Atom (Fin 4 → ℂ))) (h : ltCount w = 1) : rawMat H d [(k, w)] = some 0 := by
  rw [rawMat_odd H d k (by rw [h]), smul_zero]

include hab hx in
/-- **[P4.h13.reg.c.z.a8]** The outer piece of a chain cut at `(1, 3)`. -/
theorem flatMatD_outer_zero :
    flatMatD H d (fmul (fmul [(1, [])] (fmul (pureLine v a) (fmul (pureLine l b) fone))) (fmul gPlusLine
      (fmul [(s, [.vec S]), (s', [.lT])] (fmul [(u, [.vec N])] (fmul [(1, [])] fone))))) = 0 ∧
    flatMatD H d (fmul (fmul [(1, [])] (fmul [(u, [.vec N])] (fmul [(s, [.vec S]), (s', [.lT])] fone))) (fmul gPlusLine
      (fmul (pureLine v a) (fmul (pureLine l b) (fmul [(1, [])] fone))))) = 0 := by
  constructor <;> refine flatMatD_zero_of_words H hx _ ?_ <;>
    simp only [pureLine, fmul, fone, gPlusLine, List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil, List.cons_append,
      List.nil_append, List.append_nil, List.forall_mem_cons, zero_mul, mul_zero, ne_eq, not_true_eq_false, false_implies,
      List.not_mem_nil, implies_true, and_true, true_and]
  · exact ⟨fun _ => (rawMat_head H _ hab _ _ _ 0 0).2.1, fun _ => rawMat_lT H _ _ rfl⟩
  · exact ⟨fun _ => (rawMat_tail H _ hab _ _ _ 0 0).2.1, fun _ => rawMat_lT H _ _ rfl⟩

include hab hx in
/-- **[P4.h13.reg.c.z.a9]** The middle piece of a chain cut at `(0, 4)` and `(1, 3)`. -/
theorem flatMatD_mid_zero :
    flatMatD H d (fmul (fmul (pureLine v a) (fmul (pureLine l b) fone)) (fmul gPlusLine
      (fmul (fmul [(s, [.vec S]), (s', [.lT])] (fmul [(u, [.vec N])] fone)) gMinusLine))) = 0 ∧
    flatMatD H d (fmul (fmul [(u, [.vec N])] (fmul [(s, [.vec S]), (s', [.lT])] fone)) (fmul gPlusLine
      (fmul (fmul (pureLine v a) (fmul (pureLine l b) fone)) gMinusLine))) = 0 := by
  constructor <;> refine flatMatD_zero_of_words H hx _ ?_ <;>
    simp only [pureLine, fmul, fone, gPlusLine, gMinusLine, List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil,
      List.cons_append, List.nil_append, List.append_nil, List.forall_mem_cons, zero_mul, mul_zero, ne_eq, not_true_eq_false,
      false_implies, List.not_mem_nil, implies_true, and_true, true_and]
  · exact ⟨fun _ => (rawMat_head H _ hab _ _ _ _ 0).2.2, fun _ => rawMat_lT H _ _ rfl⟩
  · exact ⟨fun _ => (rawMat_tail H _ hab _ _ _ _ 0).2.2, fun _ => rawMat_lT H _ _ rfl⟩

end Words

/-! ### Pieces of the chain -/

section Pieces

variable {nf : ℕ} {Γ : CutGraph nf}

/-- **[P4.h13.reg.c.z.b1]** The pre-integrand [GE.E26e] is `0` if the amplitude of the pieces is `0`. -/
theorem preIntegrandPPN_zero (t : Term Γ) (H : HardSplit Γ) (η : ℝ) (d : ℂ)
    {hs : List (Fin Γ.g.nH)} (vT : Fin Γ.g.nV) {cs : List (ℕ × ℕ)} {h0 hk r : Fin Γ.g.nH}
    (hcs : pairCuts hs t.pairProj = some cs) (hh : hs.head? = some h0) (hl : hs.getLast? = some hk)
    (hi : innerGluonReps (Γ := Γ) = [r]) (ht : tgtGluonReps (Γ := Γ) = []) {e : ℂ × GEnd × GEnd}
    (hg : gluonTermsD t.factorTerm H η r = [e])
    (hz : ∀ pm a b, pairNestAmpD H d (pairPieceLines t.factorTerm H η pm hs cs [(r, e)]) a b = 0) :
    preIntegrandPPN t H η d hs vT = 0 := by
  unfold preIntegrandPPN
  rw [hcs, hh, hl]
  dsimp only
  rw [hi, ht, List.map_cons, List.map_nil, hg]
  refine (congrArg _ (Finset.sum_eq_zero fun σ _ => ?_)).trans (mul_zero _)
  have hsec : (([[e].map fun x => (r, x)] : List (List (Fin Γ.g.nH × _))).sections).map
      (fun ch => ch ++ [].map (tgtGluonEntry fun h => spin4 (Γ.g.field h) (σ h).1)) = [[(r, e)]] := by
    simp [List.sections]
  rw [hsec]
  simp [hz]

/-- **[P4.h13.reg.c.z.b2]** The pieces [GE.E24z2] of a chain of five lines cut at `(1, 3)`, and at `(0, 4)`, `(1, 3)`. -/
theorem pairPieceLines_rung (t : Term Γ) (H : HardSplit Γ) (η : ℝ) (pm : PhotonMode) (h0 h1 h2 h3 h4 : Fin Γ.g.nH)
    (ch : List (Fin Γ.g.nH × (ℂ × GEnd × GEnd))) :
    let V := fun ho => vertexLineD t pm ch (Γ.g.vtx ho) ++ ctVertexLineD t H pm ho
    let L := quarkLineD t H η
    pairPieceLines t H η pm [h0, h1, h2, h3, h4] [(1, 3)] ch =
      [fmul (V h3) (fmul (L h2) (fmul (V h2) fone)),
       fmul (fmul (L h4) (fmul (V h4) (fmul (L h3) fone))) (fmul gPlusLine (fmul (L h1) (fmul (V h1) (fmul (L h0) fone))))] ∧
    pairPieceLines t H η pm [h0, h1, h2, h3, h4] [(0, 4), (1, 3)] ch =
      [fmul (V h3) (fmul (L h2) (fmul (V h2) fone)),
       fmul (fmul (V h4) (fmul (L h3) fone)) (fmul gPlusLine (fmul (fmul (L h1) (fmul (V h1) fone)) gMinusLine)),
       fmul (fmul (L h4) fone) (fmul gPlusLine (fmul (L h0) fone))] := by
  intro V L; exact ⟨rfl, rfl⟩

/-- **[P4.h13.reg.c.z.b3]** The amplitude [GE.E24z4] is `0` if one of the pieces is `0`. -/
theorem pairNestAmpD_zero (H : HardSplit Γ) (d : ℂ) (a b : Fin 4) {h m o : List (FTerm (Fin 4 → ℂ))} :
    (flatMatD H d h = 0 → pairNestAmpD H d [h, o] a b = 0) ∧ (flatMatD H d o = 0 → pairNestAmpD H d [h, o] a b = 0) ∧
      (flatMatD H d m = 0 → pairNestAmpD H d [h, m, o] a b = 0) := by
  refine ⟨fun e => ?_, fun e => ?_, fun e => ?_⟩ <;> simp [pairNestAmpD, e]

end Pieces

/-! ### The rung -/

section Rung

variable {nf : ℕ} {f : Fin nf} {R : MomentumRouting (ladderG f)}

/-- **[P4.h13.reg.c.z.d1]** What every term of a chain of approximators keeps: routing, no residue rule, no insertion, the same
substitution at both ends of the gluon, and the full momenta at the target. -/
structure RungCore (R : MomentumRouting (ladderG f)) (u : Term (ladderG f)) : Prop where
  route : u.route = R
  ins : ∀ h, u.ins h = 1
  res : ∀ h, u.res h = none
  lsub : u.lsub (11 : Fin 12) = u.lsub (8 : Fin 12)
  gnum : ∀ h, u.gnum h ≠ .transverse
  blob : u.blobMap = none
  vsub : u.vsub (0 : Fin 5) = MomSub.id _

/-- **[P4.h13.reg.c.z.c1]** The base term with any UV entries. -/
theorem RungCore.base (K : Kin nf) (l : List (UVSub (ladderG f))) : RungCore R { Term.base K R with uvSub := l } where
  route := rfl
  ins _ := rfl
  res _ := rfl
  lsub := rfl
  gnum _ := by simp [Term.base]
  blob := rfl
  vsub := rfl

/-- **[P4.h13.reg.c.z.c2]** The numerator marks of a region term. -/
theorem region_gnum {Γ : CutGraph nf} (q : PairProj Γ) (A : Finset (Fin Γ.g.nV)) (u : Term Γ) (h : Fin Γ.g.nH) :
    (h ∉ hardAttach Γ A → (pairRegionTerm q A u).gnum h = u.gnum h) ∧
      (h ∈ hardAttach Γ A → Γ.g.field h = .gluon → (pairRegionTerm q A u).gnum h = .kGluon) := by
  constructor
  · intro hh
    simp [pairRegionTerm, addPair, kGluonsExcept, onShellHard, momProj, hh]
  · intro hh hf
    simp [pairRegionTerm, addPair, kGluonsExcept, hh, hf]

/-- **[P4.h13.reg.c.z.c3]** The class [P4.h13.reg.c.z.d1] is stable under the approximators whose set contains the target. -/
theorem RungCore.step {u : Term (ladderG f)} (h : RungCore R u) {A : Finset (Fin 5)} (h0 : (0 : Fin 5) ∈ A)
    (q : PairProj (ladderG f)) : RungCore R (pairRegionTerm (Γ := ladderG f) q A u) where
  route := h.route
  ins := h.ins
  res := h.res
  lsub := by
    simp only [pairRegionTerm, addPair, kGluonsExcept, onShellHard, momProj, h.lsub]
    exact if_congr and_comm rfl rfl
  gnum x := by
    simp only [pairRegionTerm, addPair, kGluonsExcept, onShellHard, momProj]
    split_ifs
    · simp
    · exact h.gnum x
  blob := h.blob
  vsub := by
    simp only [pairRegionTerm, addPair, kGluonsExcept, onShellHard, momProj]
    exact (ite_eq_left h0).trans h.vsub

/-- **[P4.h13.reg.c.z.d2]** A term with the K-gluon mark at `m`, whose hard vertex, next quark line `e` and hard cut line see only
the plus components of the loop momenta. -/
structure RungNull (R : MomentumRouting (ladderG f)) (m m' e : Fin 12) (u : Term (ladderG f)) : Prop extends RungCore R u where
  mark : u.gnum m = .kGluon
  other : u.gnum m' = .feynman
  line : ∀ L i, ((u.lsub e).apply L i).minus = 0 ∧ ((u.lsub e).apply L i).perp = 0
  cut : ∀ L i, ((u.lsub (2 : Fin 12)).apply L i).minus = 0 ∧ ((u.lsub (2 : Fin 12)).apply L i).perp = 0
  vert : ∀ L i, ((u.vsub ((ladderG f).g.vtx m)).apply L i).minus = 0 ∧ ((u.vsub ((ladderG f).g.vtx m)).apply L i).perp = 0

/-- **[P4.h13.reg.c.z.c4]** A line or vertex of the hard part sees only the plus components, and keeps this property. -/
theorem region_plus {Γ : CutGraph nf} (q : PairProj Γ) (A : Finset (Fin Γ.g.nV)) (u : Term Γ) (L : FullLoop Γ) (i : Fin Γ.g.loops) :
    (∀ e, (((u.lsub e).apply L i).minus = 0 ∧ ((u.lsub e).apply L i).perp = 0) ∨
        ((Γ.g.vtx e ∉ A ∧ Γ.g.vtx (Γ.g.pair e) ∉ A) ∧ i ∈ inflowLoops u.route A) →
      (((pairRegionTerm q A u).lsub e).apply L i).minus = 0 ∧ (((pairRegionTerm q A u).lsub e).apply L i).perp = 0) ∧
    ∀ v, (((u.vsub v).apply L i).minus = 0 ∧ ((u.vsub v).apply L i).perp = 0) ∨ (v ∉ A ∧ i ∈ inflowLoops u.route A) →
      (((pairRegionTerm q A u).vsub v).apply L i).minus = 0 ∧ (((pairRegionTerm q A u).vsub v).apply L i).perp = 0 := by
  refine ⟨fun e h => ?_, fun v h => ?_⟩
  · rw [pairRegionTerm_lsub_apply]
    split_ifs with hc
    · exact ⟨rfl, rfl⟩
    · exact h.resolve_right hc
  · rw [pairRegionTerm_vsub_apply]
    split_ifs with hc
    · exact ⟨rfl, rfl⟩
    · exact h.resolve_right hc

/-- **[P4.h13.reg.c.z.c5]** The approximator that marks the gluon. -/
theorem RungCore.null {u : Term (ladderG f)} (h : RungCore R u) {A : Finset (Fin 5)} (h0 : (0 : Fin 5) ∈ A)
    (q : PairProj (ladderG f)) {m m' e : Fin 12} (hu : u.gnum m' = .feynman)
    (hm : m ∈ hardAttach (ladderG f) A) (hf : (ladderG f).g.field m = .gluon) (hm' : m' ∉ hardAttach (ladderG f) A)
    (he : (ladderG f).g.vtx e ∉ A ∧ (ladderG f).g.vtx ((ladderG f).g.pair e) ∉ A)
    (h2 : (ladderG f).g.vtx (2 : Fin 12) ∉ A ∧ (ladderG f).g.vtx ((ladderG f).g.pair (2 : Fin 12)) ∉ A)
    (hin : ∀ i, i ∈ inflowLoops R A) : RungNull R m m' e (pairRegionTerm (Γ := ladderG f) q A u) where
  toRungCore := h.step h0 q
  mark := (region_gnum q A u m).2 hm hf
  other := ((region_gnum q A u m').1 hm').trans hu
  line L i := (region_plus q A u L i).1 e (.inr ⟨he, by rw [h.route]; exact hin i⟩)
  cut L i := (region_plus q A u L i).1 _ (.inr ⟨h2, by rw [h.route]; exact hin i⟩)
  vert L i := (region_plus q A u L i).2 _ (.inr ⟨(Finset.mem_filter.1 hm).2.1, by rw [h.route]; exact hin i⟩)

/-- **[P4.h13.reg.c.z.c6]** The outer approximator `T_{T}` keeps the class [P4.h13.reg.c.z.d2]. -/
theorem RungNull.step {m m' e : Fin 12} {u : Term (ladderG f)} (h : RungNull R m m' e u) (q : PairProj (ladderG f))
    (hm : m ∉ hardAttach (ladderG f) ({0} : Finset (Fin 5))) (hm' : m' ∉ hardAttach (ladderG f) ({0} : Finset (Fin 5))) :
    RungNull R m m' e (pairRegionTerm (Γ := ladderG f) q ({0} : Finset (Fin 5)) u) where
  toRungCore := h.toRungCore.step (Finset.mem_singleton_self _) q
  mark := ((region_gnum q _ u m).1 hm).trans h.mark
  other := ((region_gnum q _ u m').1 hm').trans h.other
  line L i := (region_plus q _ u L i).1 e (.inl (h.line L i))
  cut L i := (region_plus q _ u L i).1 _ (.inl (h.cut L i))
  vert L i := (region_plus q _ u L i).2 _ (.inl (h.vert L i))

/-- **[P4.h13.reg.c.z.c7]** The momentum of a line from plus components only. -/
theorem lineMomentum_plus {Γ : CutGraph nf} (R : MomentumRouting Γ) (q : LC) (e : Fin Γ.g.nH) (M : FullLoop Γ)
    (h : ∀ i, (M i).minus = 0 ∧ (M i).perp = 0) :
    (lineMomentum R q e M).minus = R.qCoeff e * q.minus ∧ (lineMomentum R q e M).perp = (R.qCoeff e : ℝ) • q.perp := by
  simp [lineMomentum, zlin, lcAdd, lcZsmul, fun i => (h i).1, fun i => (h i).2]

/-- **[P4.h13.reg.c.z.c8]** Both loops enter the hard part of `{T, x}` and of `{T, y}`. -/
theorem inflow_rung {k j : Fin (ladderG f).g.loops} (h : LoopRoute R (2 : Fin 12) (8 : Fin 12) k j) (i : Fin (ladderG f).g.loops) :
    i ∈ inflowLoops R ({0, 3} : Finset (Fin 5)) ∧ i ∈ inflowLoops R ({0, 4} : Finset (Fin 5)) := by
  refine ⟨h.inflow_pair (.inl rfl) rfl (c := 1) (.inr rfl) (by decide) i, ?_⟩
  rcases h.all i with rfl | rfl
  · refine Finset.mem_filter.2 ⟨Finset.mem_univ _, (7 : Fin 12), Finset.mem_filter.2 ⟨Finset.mem_univ _,
      (by decide : (3 : Fin 5) ∉ ({0, 4} : Finset (Fin 5))), (by decide : (0 : Fin 5) ∈ ({0, 4} : Finset (Fin 5)))⟩, ?_⟩
    have h1 : R.loopCoeff (7 : Fin 12) i = -R.loopCoeff (0 : Fin 12) i := (flow_loop f R i).pair 0
    rw [h1]
    rcases h.pk with e | e <;> rw [e] <;> decide
  · refine Finset.mem_filter.2 ⟨Finset.mem_univ _, (8 : Fin 12), Finset.mem_filter.2 ⟨Finset.mem_univ _,
      (by decide : (3 : Fin 5) ∉ ({0, 4} : Finset (Fin 5))), (by decide : (4 : Fin 5) ∈ ({0, 4} : Finset (Fin 5)))⟩, ?_⟩
    rcases h.gj with e | e <;> rw [e] <;> decide

/-- **[P4.h13.reg.c.z.c9]** No external momentum on the lines next to the target and to the gluon. -/
theorem q_rung (h0 : R.qCoeff (0 : Fin 12) = 0) (h8 : R.qCoeff (8 : Fin 12) = 0) :
    R.qCoeff (11 : Fin 12) = 0 ∧ R.qCoeff (4 : Fin 12) = 0 ∧ R.qCoeff (6 : Fin 12) = 0 := by
  obtain ⟨pr, v0, v1, v2, v3, v4⟩ := flow_q f R
  have p0 := pr 0
  have p1 := pr 1
  have p4 := pr 4
  have p8 := pr 8
  simp at p0 p1 p4 p8 v0 v3 v4
  refine ⟨?_, ?_, ?_⟩ <;> linarith

/-- **[P4.h13.reg.c.z.c10]** The K-marked cut gluon, with the marked end at the vertex `x`. As [P4.h13.reg.c.q.a2]. -/
theorem gluonTermsD_markLeft (t : Term (ladderG f)) (H : HardSplit (ladderG f)) (η : ℝ)
    (g8 : t.gnum (8 : Fin 12) = .kGluon) {W : ℝ}
    (hv : ∀ L, (t.vertexMom (8 : Fin 12) L).perp = 0) (hW : t.vertexMom (8 : Fin 12) H.loops = ⟨W, 0, 0⟩) :
    gluonTermsD t H η (8 : Fin 12) = [(-(1 / (W : ℂ)), .lin [(1, [.vec (cvec ⟨W, 0, 0⟩)]), (0, [.lT])],
      .lin [(1, [.vec (cvec wilsonDir)])])] := by
  have hcut : Canon.isCut (ladderG f) (8 : Fin 12) = true := rfl
  have hz : vtxLtCoeff t H.dir (8 : Fin 12) = 0 := by
    unfold vtxLtCoeff
    dsimp only
    rw [hv, hv]
    simp
  have hd : LC.dot wilsonDir ⟨W, 0, 0⟩ = W := by simp [LC.dot, wilsonDir]
  unfold gluonTermsD
  dsimp only
  rw [ite_eq_left hcut, g8]
  dsimp only
  unfold vtxLine
  rw [hz, hW, hd]

/-- **[P4.h13.reg.c.z.c11]** The momenta of a term of the class [P4.h13.reg.c.z.d2], and their coefficients of `l̸_T`. -/
theorem RungNull.mom {m m' e : Fin 12} {t : Term (ladderG f)} (h : RungNull R m m' e t) (qe : R.qCoeff e = 0)
    (qm : R.qCoeff m = 0) (L : FullLoop (ladderG f)) (dir : Fin (ladderG f).g.loops → ℤ) :
    (∃ B : ℝ, t.factorTerm.propMom e L = ⟨B, 0, 0⟩) ∧ ltCoeff t.factorTerm dir e = 0 ∧
      ltCoeff t.factorTerm dir (2 : Fin 12) = 0 ∧ (∀ M, (t.factorTerm.vertexMom m M).perp = 0) ∧
      ∃ W : ℝ, t.factorTerm.vertexMom m L = ⟨W, 0, 0⟩ := by
  obtain rfl := h.route
  have a1 := fun M => lineMomentum_plus t.route t.factorTerm.kin.q e _ (h.line M)
  have a2 := fun M => lineMomentum_plus t.route t.factorTerm.kin.q (2 : Fin 12) _ (h.cut M)
  have a3 := fun M => lineMomentum_plus t.route t.factorTerm.kin.q m _ (h.vert M)
  simp only [Kin.q_perp, smul_zero] at a1 a2 a3
  simp only [qe, qm, Int.cast_zero, zero_mul] at a1 a3
  have lt : ∀ e', (∀ M, (t.factorTerm.propMom e' M).perp = 0) → ltCoeff t.factorTerm dir e' = 0 := by
    intro e' h'
    unfold ltCoeff
    dsimp only
    rw [h', h']
    simp
  have ext : ∀ {v : LC}, v.minus = 0 ∧ v.perp = 0 → ∃ B : ℝ, v = ⟨B, 0, 0⟩ := by
    rintro ⟨a, b, c⟩ ⟨rfl, rfl⟩
    exact ⟨a, rfl⟩
  exact ⟨ext (a1 L), lt e fun M => (a1 M).2, lt _ fun M => (a2 M).2, fun M => (a3 M).2, ext (a3 L)⟩

/-- **[P4.h13.reg.c.z.c12]** The pre-integrand of a term on the rung is `0` if the amplitude of its pieces is `0`. -/
theorem preIntegrandD_rung_zero (t : Term (ladderG f)) (hpdf : t.kin.pdf = none) (H : HardSplit (ladderG f)) (η : ℝ) (d : ℂ)
    {cs : List (ℕ × ℕ)} (hcs : pairCuts (Γ := ladderG f) [(0 : Fin 12), 6, 2, 4, 9] t.pairProj = some cs)
    (hon : pairOnTargets (Γ := ladderG f) [(0 : Fin 12), 6, 2, 4, 9] t.pairProj = false) {e : ℂ × GEnd × GEnd}
    (hg : gluonTermsD t.factorTerm H η (8 : Fin 12) = [e])
    (hz : ∀ pm a b, pairNestAmpD H d (pairPieceLines (Γ := ladderG f) t.factorTerm H η pm [(0 : Fin 12), 6, 2, 4, 9] cs
      [((8 : Fin 12), e)]) a b = 0) : preIntegrandD t H η d = 0 := by
  have hG := ladderG_oneGluonChain f
  have hne : t.pairProj ≠ [] := by
    intro h
    rw [h] at hcs
    exact absurd hcs (by simp [pairCuts])
  have hT : (List.finRange (ladderG f).g.nV).find? (fun v => (ladderG f).g.kind v == .target) = some (0 : Fin 5) := by
    simp (config := {decide := true}) [List.finRange_succ]
  have hoc : openChain { t with pairProj := [] } = some [(0 : Fin 12), 6, 2, 4, 9] :=
    (openChain_eq_base _ rfl).trans (hG.chain _ _ hpdf)
  rw [preIntegrandD_eq_PPD t hpdf hne, preIntegrandPPD_of_not_pairOnTargets _ _ _ (pairChain_of_pairCuts t _ cs hoc hcs) hT hon H η d]
  exact preIntegrandPPN_zero t H η d (0 : Fin 5) hcs rfl rfl hG.line.inner hG.line.tgt hg hz

/-- **[P4.h13.reg.c.z.c13]** The cut positions of the pairs that occur on the rung. -/
theorem rung_cuts (f : Fin nf) :
    (pairCuts (Γ := ladderG f) [(0 : Fin 12), 6, 2, 4, 9] [.quark (6 : Fin 12) (1 : Fin 12)] = some [(1, 4)] ∧
      pairOnTargets (Γ := ladderG f) [(0 : Fin 12), 6, 2, 4, 9] [.quark (6 : Fin 12) (1 : Fin 12)] = false) ∧
    (pairCuts (Γ := ladderG f) [(0 : Fin 12), 6, 2, 4, 9] [.quark (0 : Fin 12) (10 : Fin 12)] = some [(0, 3)] ∧
      pairOnTargets (Γ := ladderG f) [(0 : Fin 12), 6, 2, 4, 9] [.quark (0 : Fin 12) (10 : Fin 12)] = false) ∧
    (pairCuts (Γ := ladderG f) [(0 : Fin 12), 6, 2, 4, 9] [.quark (6 : Fin 12) (10 : Fin 12)] = some [(1, 3)] ∧
      pairOnTargets (Γ := ladderG f) [(0 : Fin 12), 6, 2, 4, 9] [.quark (6 : Fin 12) (10 : Fin 12)] = false) ∧
    pairCuts (Γ := ladderG f) [(0 : Fin 12), 6, 2, 4, 9]
      [.quark (0 : Fin 12) (1 : Fin 12), .quark (6 : Fin 12) (10 : Fin 12)] = some [(0, 4), (1, 3)] ∧
    pairOnTargets (Γ := ladderG f) [(0 : Fin 12), 6, 2, 4, 9]
      [.quark (0 : Fin 12) (1 : Fin 12), .quark (6 : Fin 12) (10 : Fin 12)] = false := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;>
    simp (config := {decide := true}) [pairCuts, pairPos, pairFlow, pairPosAt, pairNested, pairOnTargets]

set_option maxHeartbeats 1600000 in
/-- **[P4.h13.reg.c.z.x] The K-gluon marked at `y`:** the pre-integrand of every term with `T_{T,x}` is `0` at every `η`. -/
theorem RungNull.preIntegrandD_x {t : Term (ladderG f)} (h : RungNull R 11 8 4 t) (q11 : R.qCoeff (11 : Fin 12) = 0)
    (q4 : R.qCoeff (4 : Fin 12) = 0) (hpdf : t.kin.pdf = none)
    (hp : t.pairProj = [.quark (6 : Fin 12) (1 : Fin 12)] ∨ t.pairProj = [.quark (6 : Fin 12) (10 : Fin 12)] ∨
      t.pairProj = [.quark (0 : Fin 12) (1 : Fin 12), .quark (6 : Fin 12) (10 : Fin 12)])
    (H : HardSplit (ladderG f)) (hx : H.extra = true) (η : ℝ) (d : ℂ) : preIntegrandD t H η d = 0 := by
  obtain ⟨⟨B, mS⟩, tS, tQ, hv, W, hW⟩ := h.mom q4 q11 H.loops H.dir
  have hins : ∀ h, t.factorTerm.ins h = 1 := h.ins
  have hres : ∀ h, t.factorTerm.res h = none := h.res
  have hgt := gluonTermsD_nest rfl rfl t.factorTerm H η h.other h.mark hv hW
  have LS := line_prop t.factorTerm hins hres H η (ho := (4 : Fin 12)) rfl rfl
  have LQ := line_cut t.factorTerm hins hres H η (ho := (2 : Fin 12)) rfl rfl rfl
  have LT := line_prop t.factorTerm hins hres H η (ho := (6 : Fin 12)) rfl rfl
  have T0 := line_target t.factorTerm hins H η (ho := (0 : Fin 12)) rfl
  have T1 := line_target t.factorTerm hins H η (ho := (9 : Fin 12)) rfl
  rw [mS, tS, mul_zero] at LS
  rw [tQ, mul_zero] at LQ
  set e : ℂ × GEnd × GEnd := (-(1 / (W : ℂ)), .lin [(1, [.vec (cvec wilsonDir)])],
      .lin (fsmul (-1) [(1, [.vec (cvec ⟨-W, 0, 0⟩)]), (-0, [.lT])])) with he
  have V1 := fun pm => vertex_current t.factorTerm H pm [((8 : Fin 12), e)] (ho := (2 : Fin 12)) (f := f) rfl
  have V2 := fun pm => vertex_current t.factorTerm H pm [((8 : Fin 12), e)] (ho := (4 : Fin 12)) (f := f) rfl
  have VY := fun pm => vertex_lin t.factorTerm H pm (ho := (9 : Fin 12)) (hg := (11 : Fin 12)) (r := (8 : Fin 12)) (f := f)
    (-(1 / (W : ℂ))) (e1 := e.2.1) (e2 := e.2.2) rfl
    (by simp (config := {decide := true}) [findField, hList, List.finRange_succ]) rfl rfl
  have VX := fun pm => vertex_lin t.factorTerm H pm (ho := (6 : Fin 12)) (hg := (8 : Fin 12)) (r := (8 : Fin 12)) (f := f)
    (-(1 / (W : ℂ))) (e1 := e.2.1) (e2 := e.2.2) rfl
    (by simp (config := {decide := true}) [findField, hList, List.finRange_succ]) rfl rfl
  have pv : ∀ s : ℂ, fsmul s (fsmul (-1) [(1, [Atom.vec (cvec ⟨-W, 0, 0⟩)]), (-0, [.lT])]) = pureLine (s * (-1)) (cvec ⟨-W, 0, 0⟩) := by
    intro s; simp [fsmul, pureLine]
  have pw : ∀ s : ℂ, fsmul s [(1, [Atom.vec (cvec wilsonDir)])] = [(s, [.vec (cvec wilsonDir)])] := by
    intro s; simp [fsmul]
  rw [pv] at VY
  rw [pw] at VX
  have hab := gamma_plus_mul (-W) B
  obtain ⟨⟨c1, o1⟩, -, ⟨c2, o2⟩, c3, o3⟩ := rung_cuts f
  rcases hp with hp | hp | hp
  · refine preIntegrandD_rung_zero t hpdf H η d (hp ▸ c1) (hp ▸ o1) hgt fun pm a b => ?_
    refine (congrArg (fun z => pairNestAmpD H d z a b) (pairPieceLines_outer t.factorTerm H η pm (0 : Fin 12) 6 2 4 9 _).1).trans ?_
    dsimp only
    refine (pairNestAmpD_zero (m := []) H d a b).1 ?_
    refine (congrArg (flatMatD H d) (congrArg₂ fmul (VY pm) (congrArg₂ fmul LS (congrArg₂ fmul (V2 pm)
      (congrArg₂ fmul LQ (congrArg₂ fmul (V1 pm) rfl)))))).trans ?_
    exact (flatMatD_hard_zero H hab _ t.factorTerm hx _ _ _ _ _ pm).1
  · refine preIntegrandD_rung_zero t hpdf H η d (hp ▸ c2) (hp ▸ o2) hgt fun pm a b => ?_
    refine (congrArg (fun z => pairNestAmpD H d z a b) (pairPieceLines_rung t.factorTerm H η pm (0 : Fin 12) 6 2 4 9 _).1).trans ?_
    dsimp only
    refine (pairNestAmpD_zero (m := []) H d a b).2.1 ?_
    refine (congrArg (flatMatD H d) (congrArg₂ fmul (congrArg₂ fmul T1 (congrArg₂ fmul (VY pm) (congrArg₂ fmul LS rfl)))
      (congrArg₂ fmul rfl (congrArg₂ fmul LT (congrArg₂ fmul (VX pm) (congrArg₂ fmul T0 rfl)))))).trans ?_
    exact (flatMatD_outer_zero H hab hx _ _ _ _ _ _ _).1
  · refine preIntegrandD_rung_zero t hpdf H η d (hp ▸ c3) (hp ▸ o3) hgt fun pm a b => ?_
    refine (congrArg (fun z => pairNestAmpD H d z a b) (pairPieceLines_rung t.factorTerm H η pm (0 : Fin 12) 6 2 4 9 _).2).trans ?_
    dsimp only
    refine (pairNestAmpD_zero H d a b).2.2 ?_
    refine (congrArg (flatMatD H d) (congrArg₂ fmul (congrArg₂ fmul (VY pm) (congrArg₂ fmul LS rfl))
      (congrArg₂ fmul rfl (congrArg₂ fmul (congrArg₂ fmul LT (congrArg₂ fmul (VX pm) rfl)) rfl)))).trans ?_
    exact (flatMatD_mid_zero H hab hx _ _ _ _ _ _ _).1

set_option maxHeartbeats 1600000 in
/-- **[P4.h13.reg.c.z.y] The K-gluon marked at `x`:** the pre-integrand of every term with `T_{T,y}` is `0` at every `η`. -/
theorem RungNull.preIntegrandD_y {t : Term (ladderG f)} (h : RungNull R 8 11 6 t) (q8 : R.qCoeff (8 : Fin 12) = 0)
    (q6 : R.qCoeff (6 : Fin 12) = 0) (hpdf : t.kin.pdf = none)
    (hp : t.pairProj = [.quark (0 : Fin 12) (10 : Fin 12)] ∨ t.pairProj = [.quark (6 : Fin 12) (10 : Fin 12)] ∨
      t.pairProj = [.quark (0 : Fin 12) (1 : Fin 12), .quark (6 : Fin 12) (10 : Fin 12)])
    (H : HardSplit (ladderG f)) (hx : H.extra = true) (η : ℝ) (d : ℂ) : preIntegrandD t H η d = 0 := by
  obtain ⟨⟨B, mS⟩, tS, tQ, hv, W, hW⟩ := h.mom q6 q8 H.loops H.dir
  have hins : ∀ h, t.factorTerm.ins h = 1 := h.ins
  have hres : ∀ h, t.factorTerm.res h = none := h.res
  have hgt := gluonTermsD_markLeft t.factorTerm H η h.mark hv hW
  have LS := line_prop t.factorTerm hins hres H η (ho := (6 : Fin 12)) rfl rfl
  have LQ := line_cut t.factorTerm hins hres H η (ho := (2 : Fin 12)) rfl rfl rfl
  have LT := line_prop t.factorTerm hins hres H η (ho := (4 : Fin 12)) rfl rfl
  have T0 := line_target t.factorTerm hins H η (ho := (0 : Fin 12)) rfl
  have T1 := line_target t.factorTerm hins H η (ho := (9 : Fin 12)) rfl
  rw [mS, tS, mul_zero] at LS
  rw [tQ, mul_zero] at LQ
  set e : ℂ × GEnd × GEnd := (-(1 / (W : ℂ)), .lin [(1, [.vec (cvec ⟨W, 0, 0⟩)]), (0, [.lT])],
      .lin [(1, [.vec (cvec wilsonDir)])]) with he
  have V1 := fun pm => vertex_current t.factorTerm H pm [((8 : Fin 12), e)] (ho := (2 : Fin 12)) (f := f) rfl
  have V2 := fun pm => vertex_current t.factorTerm H pm [((8 : Fin 12), e)] (ho := (4 : Fin 12)) (f := f) rfl
  have VY := fun pm => vertex_lin t.factorTerm H pm (ho := (9 : Fin 12)) (hg := (11 : Fin 12)) (r := (8 : Fin 12)) (f := f)
    (-(1 / (W : ℂ))) (e1 := e.2.1) (e2 := e.2.2) rfl
    (by simp (config := {decide := true}) [findField, hList, List.finRange_succ]) rfl rfl
  have VX := fun pm => vertex_lin t.factorTerm H pm (ho := (6 : Fin 12)) (hg := (8 : Fin 12)) (r := (8 : Fin 12)) (f := f)
    (-(1 / (W : ℂ))) (e1 := e.2.1) (e2 := e.2.2) rfl
    (by simp (config := {decide := true}) [findField, hList, List.finRange_succ]) rfl rfl
  have pv : ∀ s : ℂ, fsmul s [(1, [Atom.vec (cvec ⟨W, 0, 0⟩)]), (0, [.lT])] = pureLine s (cvec ⟨W, 0, 0⟩) := by
    intro s; simp [fsmul, pureLine]
  have pw : ∀ s : ℂ, fsmul s [(1, [Atom.vec (cvec wilsonDir)])] = [(s, [.vec (cvec wilsonDir)])] := by
    intro s; simp [fsmul]
  rw [pv] at VX
  rw [pw] at VY
  have hab := gamma_plus_mul B W
  obtain ⟨-, ⟨c1, o1⟩, ⟨c2, o2⟩, c3, o3⟩ := rung_cuts f
  rcases hp with hp | hp | hp
  · refine preIntegrandD_rung_zero t hpdf H η d (hp ▸ c1) (hp ▸ o1) hgt fun pm a b => ?_
    refine (congrArg (fun z => pairNestAmpD H d z a b) (pairPieceLines_outer t.factorTerm H η pm (0 : Fin 12) 6 2 4 9 _).2).trans ?_
    dsimp only
    refine (pairNestAmpD_zero (m := []) H d a b).1 ?_
    refine (congrArg (flatMatD H d) (congrArg₂ fmul (V2 pm) (congrArg₂ fmul LQ (congrArg₂ fmul (V1 pm)
      (congrArg₂ fmul LS (congrArg₂ fmul (VX pm) rfl)))))).trans ?_
    exact (flatMatD_hard_zero H hab _ t.factorTerm hx _ _ _ _ _ pm).2
  · refine preIntegrandD_rung_zero t hpdf H η d (hp ▸ c2) (hp ▸ o2) hgt fun pm a b => ?_
    refine (congrArg (fun z => pairNestAmpD H d z a b) (pairPieceLines_rung t.factorTerm H η pm (0 : Fin 12) 6 2 4 9 _).1).trans ?_
    dsimp only
    refine (pairNestAmpD_zero (m := []) H d a b).2.1 ?_
    refine (congrArg (flatMatD H d) (congrArg₂ fmul (congrArg₂ fmul T1 (congrArg₂ fmul (VY pm) (congrArg₂ fmul LT rfl)))
      (congrArg₂ fmul rfl (congrArg₂ fmul LS (congrArg₂ fmul (VX pm) (congrArg₂ fmul T0 rfl)))))).trans ?_
    exact (flatMatD_outer_zero H hab hx _ _ _ _ _ _ _).2
  · refine preIntegrandD_rung_zero t hpdf H η d (hp ▸ c3) (hp ▸ o3) hgt fun pm a b => ?_
    refine (congrArg (fun z => pairNestAmpD H d z a b) (pairPieceLines_rung t.factorTerm H η pm (0 : Fin 12) 6 2 4 9 _).2).trans ?_
    dsimp only
    refine (pairNestAmpD_zero H d a b).2.2 ?_
    refine (congrArg (flatMatD H d) (congrArg₂ fmul (congrArg₂ fmul (VY pm) (congrArg₂ fmul LT rfl))
      (congrArg₂ fmul rfl (congrArg₂ fmul (congrArg₂ fmul LS (congrArg₂ fmul (VX pm) rfl)) rfl)))).trans ?_
    exact (flatMatD_mid_zero H hab hx _ _ _ _ _ _ _).2

end Rung

/-! ### Labellings -/

section Labelled

variable {th : QCDTheory}

/-- **[P4.h13.reg.c.z.e1]** Approximators applied one after the other on a labelling, the last one of the list first. -/
noncomputable def approxChain {Γ : CutGraph th.nf} (σV : Equiv.Perm (Fin Γ.g.nV)) (σH : Equiv.Perm (Fin Γ.g.nH))
    (L : List (Finset (Fin Γ.g.nV))) (e : GraphExpr (Γ.relabel σV σH)) : GraphExpr (Γ.relabel σV σH) :=
  L.foldr (fun A e => Finsupp.linearCombination ℂ (approxTerm (Γ := Γ.relabel σV σH) (A.map σV.toEmbedding)) e) e

/-- **[P4.h13.reg.c.z.e2]** The term of the representative for a list of regions with their quark pairs. -/
noncomputable def regionChain {nf : ℕ} {Γ : CutGraph nf} (L : List (Finset (Fin Γ.g.nV) × Fin Γ.g.nH × Fin Γ.g.nH)) (u : Term Γ) :
    Term Γ :=
  L.foldr (fun x u => pairRegionTerm (.quark x.2.1 x.2.2) x.1 u) u

/-- **[P4.h13.reg.c.z.e3]** A list of approximators applied to the DIS expression of a labelling is one term. As
[P4.h13.reg.g4.h1], for any number of approximators. -/
theorem approxChain_eq_single {Γ : CutGraph th.nf} {σV : Equiv.Perm (Fin Γ.g.nV)} {σH : Equiv.Perm (Fin Γ.g.nH)}
    (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf) (i : StructFn) (x Q μ : ℝ) {R' : MomentumRouting (Γ.relabel σV σH)}
    (hR : routing (Γ.relabel σV σH) = some R') :
    ∃ l : List (UVSub Γ), ∀ L : List (Finset (Fin Γ.g.nV) × Fin Γ.g.nH × Fin Γ.g.nH),
      (∀ y ∈ L, quarkAttach Γ y.1 true = {y.2.1} ∧ quarkAttach Γ y.1 false = {y.2.2}) →
      ∃ t : Term (Γ.relabel σV σH), approxChain σV σH (L.map Prod.fst) (disExpr th ct T (Γ.relabel σV σH) i x Q μ) =
          Finsupp.single t 1 ∧ t.pdfCt = none ∧ t.kin = disKin th ct T i x Q μ ∧
        t.unrelabel = regionChain L { Term.base (disKin th ct T i x Q μ) R'.unrelabel with uvSub := l } := by
  have q : ∀ (A : Finset (Fin Γ.g.nV)) (s : Bool) (e : Fin Γ.g.nH), quarkAttach Γ A s = {e} →
      quarkAttach (Γ.relabel σV σH) (A.map σV.toEmbedding) s = {σH e} := fun A s e h => by
    rw [quarkAttach_relabel, h, Finset.map_singleton]; rfl
  let b₀ : Term (Γ.relabel σV σH) := { Term.base (disKin th ct T i x Q μ) R' with uvSub := uvSubsOf R' }
  refine ⟨b₀.unrelabel.uvSub, fun L => ?_⟩
  induction L with
  | nil => exact fun _ => ⟨b₀, disExpr_eq_single_of_routing ct T i x Q μ hR, rfl, rfl, rfl⟩
  | cons y L ih =>
    intro hL
    obtain ⟨t, h1, h2, h3, h4⟩ := ih fun z hz => hL z (List.mem_cons_of_mem _ hz)
    obtain ⟨a1, a2⟩ := hL y List.mem_cons_self
    have he := approxTerm_eq_quark (G := Γ.relabel σV σH) (y.1.map σV.toEmbedding) t (q _ true _ a1) (q _ false _ a2)
    refine ⟨pairRegionTerm (Γ := Γ.relabel σV σH) (.quark (σH y.2.1) (σH y.2.2)) (y.1.map σV.toEmbedding) t, ?_, h2, h3, ?_⟩
    · refine (congrArg (Finsupp.linearCombination ℂ (approxTerm (Γ := Γ.relabel σV σH) (y.1.map σV.toEmbedding))) h1).trans ?_
      rw [Finsupp.linearCombination_single, one_smul]
      exact he
    · refine (unrelabel_of_mem_approxTerm a1 a2 (t := t) (by
        rw [he]; exact Finsupp.mem_support_iff.2 (by erw [Finsupp.single_eq_same]; exact one_ne_zero))).trans ?_
      rw [h4]
      rfl

/-- **[P4.h13.reg.c.z.e4]** A term without PDF counterterm and on-shell insertion whose pre-integrand is `0` has the value `0`.
As [R.15c.1.h60], for the splits that the evaluator uses. -/
theorem termEvalDBare_zero {nf : ℕ} {Γ : CutGraph nf} (t : Term Γ) (hct : t.pdfCt = none) (hon : onShellInsertion t = false)
    (h0 : ∀ H : HardSplit Γ, H.extra = true → ∀ η d, preIntegrandD t H η d = 0) (ε : ℂ) :
    termEvalDBare radialDimReg t ε = 0 := by
  have hA : ∀ hard dir lsq ℓ η ε, termEvalDAt t hard dir lsq ℓ η ε = 0 := by
    intro hard dir lsq ℓ η ε
    have : ∀ L, preIntegrandD t ⟨dir, L, lsq, true⟩ η (4 - 2 * ε) = 0 := fun L => h0 _ rfl _ _
    simp only [termEvalDAt, this, mul_zero, LF.minusValue_zero]
  have hB : ∀ hard dir lsq ℓ η ε, termEvalDBlobAt t hard dir lsq ℓ η ε = 0 := by
    intro hard dir lsq ℓ η ε
    have : ∀ L, preIntegrandD t ⟨dir, L, lsq, true⟩ η (4 - 2 * ε) = 0 := fun L => h0 _ rfl _ _
    simp only [termEvalDBlobAt, this, mul_zero, LF.minusValue_zero]
  have hI : ∀ s, radialDimReg.integral s 2 (fun _ _ => (0 : ℂ)) = 0 := fun s => congrFun (DR.splitDR_zero_fun 2) s
  unfold termEvalDBare
  rw [hct, hon]
  simp only [Option.isSome_none, Bool.or_self, Bool.false_eq_true, ite_false]
  refine mul_eq_zero_of_right _ ?_
  split
  · simp only [hA, MeasureTheory.integral_zero]
    exact tendsto_const_nhds.limUnder_eq
  · have hv : ∀ j c b η ε, hardValueOne radialDimReg t j c b η ε = 0 := by
      intro j c b η ε
      unfold hardValueOne
      split
      · simp only [hA, hI]
      split
      · split_ifs
        · simp only [hB, DR.lebesgueDR_zero, MeasureTheory.integral_zero]
        · simp only [hB, hI, MeasureTheory.integral_zero]
      simp only [hardValue, hardPlusIntegrand, hardIntegrand, hA, hI, DR.endpointDR,
        DR.endpointRegAny_zero_fun, List.map_const', List.sum_replicate, smul_zero]
    simp only [hv, MeasureTheory.integral_zero]
    exact DR.limCont_zero ε
  · rfl

/-- **[P4.h13.reg.c.z.e5]** The quark lines that attach to the four regions of the rung. -/
theorem quarkAttach_ladder (f : Fin th.nf) :
    (quarkAttach (ladderG f) ({0} : Finset (Fin 5)) true = {(0 : Fin 12)} ∧
      quarkAttach (ladderG f) ({0} : Finset (Fin 5)) false = {(1 : Fin 12)}) ∧
    (quarkAttach (ladderG f) ({0, 3} : Finset (Fin 5)) true = {(6 : Fin 12)} ∧
      quarkAttach (ladderG f) ({0, 3} : Finset (Fin 5)) false = {(1 : Fin 12)}) ∧
    (quarkAttach (ladderG f) ({0, 4} : Finset (Fin 5)) true = {(0 : Fin 12)} ∧
      quarkAttach (ladderG f) ({0, 4} : Finset (Fin 5)) false = {(10 : Fin 12)}) ∧
    (quarkAttach (ladderG f) ({0, 3, 4} : Finset (Fin 5)) true = {(6 : Fin 12)} ∧
      quarkAttach (ladderG f) ({0, 3, 4} : Finset (Fin 5)) false = {(10 : Fin 12)}) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;>
  · refine Finset.ext fun e => (mem_quarkAttach_real _ _ e).trans (Iff.trans ?_ Finset.mem_singleton.symm)
    change Fin 12 at e
    fin_cases e <;> simp (config := {decide := true}) [CutGraph.isQuarkLike]

/-- **[P4.h13.reg.c.z.e6]** The skeleton numbering of the rung. -/
theorem ladderG_hasSkel (f : Fin th.nf) : HasSkel (ladderG f) (id : Fin 5 → Fin 5) (OrderTwoShape.ladder.flav f f)
    (OrderTwoShape.ladder.next false) OrderTwoShape.ladder.joined
    ![true, true, false, OrderTwoShape.ladder.sides.1, OrderTwoShape.ladder.sides.2] := by
  have key : ∀ (Γ : CutGraph th.nf) (h : OrderTwoShape.ladder.graph f f false = Γ),
      HasSkel Γ (cast (congrArg (fun G : CutGraph th.nf => Fin 5 → Fin G.g.nV) h) (id : Fin 5 → Fin 5))
        (OrderTwoShape.ladder.flav f f) (OrderTwoShape.ladder.next false) OrderTwoShape.ladder.joined
        ![true, true, false, OrderTwoShape.ladder.sides.1, OrderTwoShape.ladder.sides.2] := by
    rintro _ rfl
    exact repGraph_hasSkel _ _ _ _ _ _ _ _ _ (by decide) (by decide) rfl rfl
  exact key _ (graph_eq f f).1

/-- **[P4.h13.reg.c.z.e7]** The four region sets. -/
theorem skelSet_id : skelSet (id : Fin 5 → Fin 5) (false, false) = {0} ∧ skelSet (id : Fin 5 → Fin 5) (true, false) = {0, 3} ∧
    skelSet (id : Fin 5 → Fin 5) (false, true) = {0, 4} ∧ skelSet (id : Fin 5 → Fin 5) (true, true) = {0, 3, 4} := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

/-- **[P4.h13.reg.c.z.e8]** A list of approximators on a labelling of the rung has the value `0` if its term on the
representative is in one of the classes [P4.h13.reg.c.z.d2] and has the pre-integrand `0`. -/
theorem evalD_chain_zero (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf) (i : StructFn) (x Q μ : ℝ) (f : Fin th.nf)
    (σV : Equiv.Perm (Fin (ladderG f).g.nV)) (σH : Equiv.Perm (Fin (ladderG f).g.nH))
    (L : List (Finset (Fin 5) × Fin 12 × Fin 12))
    (hL : ∀ y ∈ L, quarkAttach (ladderG f) y.1 true = {y.2.1} ∧ quarkAttach (ladderG f) y.1 false = {y.2.2})
    (hN : ∀ (R : MomentumRouting (ladderG f)) (k j : Fin (ladderG f).g.loops), LoopRoute R (2 : Fin 12) (8 : Fin 12) k j →
      R.qCoeff (8 : Fin 12) = 0 → ∀ (K : Kin th.nf) (l : List (UVSub (ladderG f))), K.pdf = none →
        let u := regionChain (Γ := ladderG f) L { Term.base K R with uvSub := l }
        (RungNull R 11 8 4 u ∨ RungNull R 8 11 6 u) ∧ u.pairProj ≠ [] ∧
          ∀ H : HardSplit (ladderG f), H.extra = true → ∀ η d, preIntegrandD u H η d = 0) (ε : ℂ) :
    evalD radialDimReg (approxChain (Γ := ladderG f) σV σH (L.map Prod.fst)
      (disExpr th ct T ((ladderG f).relabel σV σH) i x Q μ)) ε = 0 := by
  have hD := (isDIS_real f).1
  have hsum : ∑ v, qSource (ladderG f) v = 0 := by
    have key : ∀ g : Fin 5 → ℤ, g 0 + g 1 + g 2 + g 3 + g 4 = 0 → ∑ v, g v = 0 := fun g h => by
      rw [Fin.sum_univ_five]; exact h
    exact key (qSource (ladderG f)) rfl
  obtain ⟨R', hR'⟩ := exists_routing_relabel hD.wf (Nat.succ_pos 4) hsum
    (Canon.hasCutWilson_eq_false_of_isDIS hD.toIsDISBase) σV σH
  obtain ⟨k, j, hLR⟩ := exists_loopRoute_ladder σV σH hR'
  have hq0 := qCoeff_gluon hD rfl (.inl rfl) (R₁ := skelRegion hD.wf (ladderG_hasSkel f) ⟨(true, false), by decide⟩)
    skelSet_id.2.1 σV σH hR'
  obtain ⟨l, hl⟩ := approxChain_eq_single (Γ := ladderG f) (σV := σV) (σH := σH) ct T i x Q μ hR'
  obtain ⟨t, h1, h2, h3, h4⟩ := hl L hL
  obtain ⟨n1, n2, n4⟩ := hN R'.unrelabel k j hLR hq0 (disKin th ct T i x Q μ) l rfl
  rw [← h4] at n1 n2 n4
  have core : RungCore R'.unrelabel t.unrelabel := n1.elim (·.toRungCore) (·.toRungCore)
  have hf : FlipTerm t (8 : Fin 12) := by
    refine ⟨fun y => ?_, core.lsub, core.gnum, fun hm => ?_⟩
    · obtain ⟨y, rfl⟩ := σH.surjective y
      exact Option.map_eq_none_iff.mp (core.res y)
    · have m8 : t.unrelabel.gnum (8 : Fin 12) = .kGluon := hm.1
      have m11 : t.unrelabel.gnum (11 : Fin 12) = .kGluon := hm.2
      rcases n1 with n | n
      · rw [n.other] at m8; cases m8
      · rw [n.other] at m11; cases m11
  have hpp : t.pairProj ≠ [] := by
    intro h
    exact n2 (by change t.pairProj.map _ = []; rw [h]; rfl)
  have hb : t.blobMap = none := Option.map_eq_none_iff.mp core.blob
  refine (congrFun (congrArg (evalD radialDimReg) h1) ε).trans ?_
  rw [evalD_single, one_smul, termEvalD_of_pdfCt_none _ _ h2]
  refine termEvalDBare_zero t h2 ?_ (fun H hx η d => ?_) ε
  · exact (onShellInsertion_unrelabel_term t).trans (insertions_ladder f R'.unrelabel _ core.route).2
  · rw [preIntegrandD_unrelabel_oneGluon_list t (ladderG_oneGluonChain f) hf (by rw [h3]; rfl) hpp hb core.vsub H hx η d]
    exact n4 _ hx η d

/-- **[P4.h13.reg.c.z.e9]** The terms with `T_{T,x}` and with `T_{T,y}` are in the classes [P4.h13.reg.c.z.d2]. -/
theorem rungNull_xy {nf : ℕ} {f : Fin nf} {R : MomentumRouting (ladderG f)} {k j : Fin (ladderG f).g.loops}
    (h : LoopRoute R (2 : Fin 12) (8 : Fin 12) k j) {u : Term (ladderG f)} (hu : RungCore R u)
    (g8 : u.gnum (8 : Fin 12) = .feynman) (g11 : u.gnum (11 : Fin 12) = .feynman) (q : PairProj (ladderG f)) :
    RungNull R 11 8 4 (pairRegionTerm (Γ := ladderG f) q ({0, 3} : Finset (Fin 5)) u) ∧
      RungNull R 8 11 6 (pairRegionTerm (Γ := ladderG f) q ({0, 4} : Finset (Fin 5)) u) := by
  have hm : ∀ (A : Finset (Fin 5)) (e : Fin 12), e ∈ hardAttach (ladderG f) A ↔
      (ladderG f).g.vtx e ∉ A ∧ (ladderG f).g.vtx ((ladderG f).g.pair e) ∈ A := fun A e =>
    mem_hardAttach_iff (Γ := ladderG f) A e
  constructor
  · exact hu.null (by decide) q g8 ((hm _ _).2 ⟨(by decide : (4 : Fin 5) ∉ ({0, 3} : Finset (Fin 5))),
      (by decide : (3 : Fin 5) ∈ ({0, 3} : Finset (Fin 5)))⟩) rfl
      (fun hh => ((hm _ _).1 hh).1 (by decide : (3 : Fin 5) ∈ ({0, 3} : Finset (Fin 5))))
      ⟨(by decide : (2 : Fin 5) ∉ ({0, 3} : Finset (Fin 5))), (by decide : (4 : Fin 5) ∉ ({0, 3} : Finset (Fin 5)))⟩
      ⟨(by decide : (1 : Fin 5) ∉ ({0, 3} : Finset (Fin 5))), (by decide : (2 : Fin 5) ∉ ({0, 3} : Finset (Fin 5)))⟩
      fun i => (inflow_rung h i).1
  · exact hu.null (by decide) q g11 ((hm _ _).2 ⟨(by decide : (3 : Fin 5) ∉ ({0, 4} : Finset (Fin 5))),
      (by decide : (4 : Fin 5) ∈ ({0, 4} : Finset (Fin 5)))⟩) rfl
      (fun hh => ((hm _ _).1 hh).1 (by decide : (4 : Fin 5) ∈ ({0, 4} : Finset (Fin 5))))
      ⟨(by decide : (3 : Fin 5) ∉ ({0, 4} : Finset (Fin 5))), (by decide : (1 : Fin 5) ∉ ({0, 4} : Finset (Fin 5)))⟩
      ⟨(by decide : (1 : Fin 5) ∉ ({0, 4} : Finset (Fin 5))), (by decide : (2 : Fin 5) ∉ ({0, 4} : Finset (Fin 5)))⟩
      fun i => (inflow_rung h i).2

/-- **[P4.h13.reg.c.z.e10]** The marks that `T_{T}` and `T_{T,x,y}` leave alone. -/
theorem gluon_not_hard (f : Fin th.nf) (A : Finset (Fin 5)) (hA : (3 : Fin 5) ∈ A ↔ (4 : Fin 5) ∈ A) :
    (8 : Fin 12) ∉ hardAttach (ladderG f) A ∧ (11 : Fin 12) ∉ hardAttach (ladderG f) A :=
  ⟨fun hh => ((mem_hardAttach_iff (Γ := ladderG f) A (8 : Fin 12)).1 hh).1
      (hA.2 ((mem_hardAttach_iff (Γ := ladderG f) A (8 : Fin 12)).1 hh).2),
    fun hh => ((mem_hardAttach_iff (Γ := ladderG f) A (11 : Fin 12)).1 hh).1
      (hA.1 ((mem_hardAttach_iff (Γ := ladderG f) A (11 : Fin 12)).1 hh).2)⟩

variable (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf) (i : StructFn) (x Q μ : ℝ) (f : Fin th.nf)
  (σV : Equiv.Perm (Fin (ladderG f).g.nV)) (σH : Equiv.Perm (Fin (ladderG f).g.nH)) (ε : ℂ)

/-- **[P4.h13.reg.c.z.X] The terms of the rung with `T_{T,x}` are `0`** at every `ε`, on every labelling, for `F₁` and `F₂`:
`T_{T,x} Γ`, `T_{T,x} T_{T,x,y} Γ`, `T_{T} T_{T,x} Γ` and `T_{T} T_{T,x} T_{T,x,y} Γ`. -/
theorem evalD_rung_x (L : List (Finset (Fin 5)))
    (hL : L ∈ ([[{0, 3}], [{0, 3}, {0, 3, 4}], [{0}, {0, 3}], [{0}, {0, 3}, {0, 3, 4}]] : List (List (Finset (Fin 5))))) :
    evalD radialDimReg (approxChain (Γ := ladderG f) σV σH L (disExpr th ct T ((ladderG f).relabel σV σH) i x Q μ)) ε = 0 := by
  obtain ⟨a0, ax, ay, at'⟩ := quarkAttach_ladder f
  have n0 := gluon_not_hard f {0} (by decide)
  have nt := gluon_not_hard f {0, 3, 4} (by decide)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hL
  rcases hL with rfl | rfl | rfl | rfl
  · refine evalD_chain_zero ct T i x Q μ f σV σH [({0, 3}, 6, 1)] (by simpa using ax) (fun R k j h q8 K l hK => ?_) ε
    have N := (rungNull_xy h (RungCore.base K l) rfl rfl (.quark (6 : Fin 12) (1 : Fin 12))).1
    exact ⟨.inl N, addPair_pairProj_ne_nil _ _, fun H hx η d =>
      N.preIntegrandD_x (q_rung h.q0 q8).1 (q_rung h.q0 q8).2.1 hK (.inl rfl) H hx η d⟩
  · refine evalD_chain_zero ct T i x Q μ f σV σH [({0, 3}, 6, 1), ({0, 3, 4}, 6, 10)] (by simpa using ⟨ax, at'⟩)
      (fun R k j h q8 K l hK => ?_) ε
    have N := (rungNull_xy h ((RungCore.base K l).step (A := {0, 3, 4}) (by decide) (.quark (6 : Fin 12) (10 : Fin 12)))
      ((region_gnum _ _ _ _).1 nt.1) ((region_gnum _ _ _ _).1 nt.2) (.quark (6 : Fin 12) (1 : Fin 12))).1
    exact ⟨.inl N, addPair_pairProj_ne_nil _ _, fun H hx η d =>
      N.preIntegrandD_x (q_rung h.q0 q8).1 (q_rung h.q0 q8).2.1 hK (.inr (.inl rfl)) H hx η d⟩
  · refine evalD_chain_zero ct T i x Q μ f σV σH [({0}, 0, 1), ({0, 3}, 6, 1)] (by simpa using ⟨a0, ax⟩)
      (fun R k j h q8 K l hK => ?_) ε
    have N := ((rungNull_xy h (RungCore.base K l) rfl rfl (.quark (6 : Fin 12) (1 : Fin 12))).1).step
      (.quark (0 : Fin 12) (1 : Fin 12)) n0.2 n0.1
    exact ⟨.inl N, addPair_pairProj_ne_nil _ _, fun H hx η d =>
      N.preIntegrandD_x (q_rung h.q0 q8).1 (q_rung h.q0 q8).2.1 hK (.inl rfl) H hx η d⟩
  · refine evalD_chain_zero ct T i x Q μ f σV σH [({0}, 0, 1), ({0, 3}, 6, 1), ({0, 3, 4}, 6, 10)] (by simpa using ⟨a0, ax, at'⟩)
      (fun R k j h q8 K l hK => ?_) ε
    have N := ((rungNull_xy h ((RungCore.base K l).step (A := {0, 3, 4}) (by decide) (.quark (6 : Fin 12) (10 : Fin 12)))
      ((region_gnum _ _ _ _).1 nt.1) ((region_gnum _ _ _ _).1 nt.2) (.quark (6 : Fin 12) (1 : Fin 12))).1).step
      (.quark (0 : Fin 12) (1 : Fin 12)) n0.2 n0.1
    exact ⟨.inl N, addPair_pairProj_ne_nil _ _, fun H hx η d =>
      N.preIntegrandD_x (q_rung h.q0 q8).1 (q_rung h.q0 q8).2.1 hK (.inr (.inr rfl)) H hx η d⟩

/-- **[P4.h13.reg.c.z.Y] The terms of the rung with `T_{T,y}` are `0`** at every `ε`, on every labelling, for `F₁` and `F₂`:
`T_{T,y} Γ`, `T_{T,y} T_{T,x,y} Γ`, `T_{T} T_{T,y} Γ` and `T_{T} T_{T,y} T_{T,x,y} Γ`. -/
theorem evalD_rung_y (L : List (Finset (Fin 5)))
    (hL : L ∈ ([[{0, 4}], [{0, 4}, {0, 3, 4}], [{0}, {0, 4}], [{0}, {0, 4}, {0, 3, 4}]] : List (List (Finset (Fin 5))))) :
    evalD radialDimReg (approxChain (Γ := ladderG f) σV σH L (disExpr th ct T ((ladderG f).relabel σV σH) i x Q μ)) ε = 0 := by
  obtain ⟨a0, ax, ay, at'⟩ := quarkAttach_ladder f
  have n0 := gluon_not_hard f {0} (by decide)
  have nt := gluon_not_hard f {0, 3, 4} (by decide)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hL
  rcases hL with rfl | rfl | rfl | rfl
  · refine evalD_chain_zero ct T i x Q μ f σV σH [({0, 4}, 0, 10)] (by simpa using ay) (fun R k j h q8 K l hK => ?_) ε
    have N := (rungNull_xy h (RungCore.base K l) rfl rfl (.quark (0 : Fin 12) (10 : Fin 12))).2
    exact ⟨.inr N, addPair_pairProj_ne_nil _ _, fun H hx η d =>
      N.preIntegrandD_y q8 (q_rung h.q0 q8).2.2 hK (.inl rfl) H hx η d⟩
  · refine evalD_chain_zero ct T i x Q μ f σV σH [({0, 4}, 0, 10), ({0, 3, 4}, 6, 10)] (by simpa using ⟨ay, at'⟩)
      (fun R k j h q8 K l hK => ?_) ε
    have N := (rungNull_xy h ((RungCore.base K l).step (A := {0, 3, 4}) (by decide) (.quark (6 : Fin 12) (10 : Fin 12)))
      ((region_gnum _ _ _ _).1 nt.1) ((region_gnum _ _ _ _).1 nt.2) (.quark (0 : Fin 12) (10 : Fin 12))).2
    exact ⟨.inr N, addPair_pairProj_ne_nil _ _, fun H hx η d =>
      N.preIntegrandD_y q8 (q_rung h.q0 q8).2.2 hK (.inr (.inl rfl)) H hx η d⟩
  · refine evalD_chain_zero ct T i x Q μ f σV σH [({0}, 0, 1), ({0, 4}, 0, 10)] (by simpa using ⟨a0, ay⟩)
      (fun R k j h q8 K l hK => ?_) ε
    have N := ((rungNull_xy h (RungCore.base K l) rfl rfl (.quark (0 : Fin 12) (10 : Fin 12))).2).step
      (.quark (0 : Fin 12) (1 : Fin 12)) n0.1 n0.2
    exact ⟨.inr N, addPair_pairProj_ne_nil _ _, fun H hx η d =>
      N.preIntegrandD_y q8 (q_rung h.q0 q8).2.2 hK (.inl rfl) H hx η d⟩
  · refine evalD_chain_zero ct T i x Q μ f σV σH [({0}, 0, 1), ({0, 4}, 0, 10), ({0, 3, 4}, 6, 10)] (by simpa using ⟨a0, ay, at'⟩)
      (fun R k j h q8 K l hK => ?_) ε
    have N := ((rungNull_xy h ((RungCore.base K l).step (A := {0, 3, 4}) (by decide) (.quark (6 : Fin 12) (10 : Fin 12)))
      ((region_gnum _ _ _ _).1 nt.1) ((region_gnum _ _ _ _).1 nt.2) (.quark (0 : Fin 12) (10 : Fin 12))).2).step
      (.quark (0 : Fin 12) (1 : Fin 12)) n0.1 n0.2
    exact ⟨.inr N, addPair_pairProj_ne_nil _ _, fun H hx η d =>
      N.preIntegrandD_y q8 (q_rung h.q0 q8).2.2 hK (.inr (.inr rfl)) H hx η d⟩

end Labelled


end DISFact.RegionReal
