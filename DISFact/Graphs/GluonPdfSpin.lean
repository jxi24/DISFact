import DISFact.Graphs.GluonPdfPre

/-! # [G.38] The representative gluon tree and its transverse reduction under D1 -/

namespace DISFact.GE
variable {nf : ℕ}
open GluonNet

/-- **[G.38]** Target ends on the two operator propagators. -/
private noncomputable def treeEnds (a b : Fin 4) : List (Piece 6) :=
  [⟨1, [], [(2, .vec [(1, [.vec (Chain.basisSlot a)])])]⟩,
   ⟨1, [], [(4, .vec [(1, [.vec (Chain.basisSlot b)])])]⟩]

set_option maxRecDepth 4096 in
/-- **[G.38]** One metric yields the scalar product of the target slots. -/
private theorem treeMetric (H : HardSplit (pdfTree (.gluon : Parton nf))) (d c : ℂ)
    (a b : Fin 4) :
    contract? H d [2,4] [⟨c, [(2,4)], []⟩] (treeEnds a b) =
      some ⟨c * DiracModel4.g (Chain.basisSlot a) (Chain.basisSlot b), fun _ => none⟩ := by
  change some (⟨(c * (1 * (1 * 1))) * (0 + 1 * 1 *
    DiracModel4.g (Chain.basisSlot a) (Chain.basisSlot b)), fun _ => none⟩ :
    GluonNetResult (pdfTree (.gluon : Parton nf))) = _
  simp

set_option maxRecDepth 4096 in
/-- **[G.38]** A linear pair produces two independent scalar paths. -/
private theorem treeLinear (H : HardSplit (pdfTree (.gluon : Parton nf))) (d c : ℂ)
    (a b : Fin 4) (u v : GluonNetLine) (x y : ℂ)
    (hu : scalar? H.lsq u [(1, [.vec (Chain.basisSlot a)])] = some x)
    (hv : scalar? H.lsq v [(1, [.vec (Chain.basisSlot b)])] = some y) :
    contract? H d [2,4] [⟨c, [], [(2,.vec u), (4,.vec v)]⟩] (treeEnds a b) =
      some ⟨c * x * y, fun _ => none⟩ := by
  let G := pdfTree (.gluon : Parton nf)
  let init : GluonNetResult G := ⟨c * (1 * (1 * 1)), fun _ => none⟩
  change ((consume? H.lsq d 2 init
    [(2,.vec u), (2,.vec [(1, [.vec (Chain.basisSlot a)])])]).bind fun p =>
    (consume? H.lsq d 4 p
    [(4,.vec v), (4,.vec [(1, [.vec (Chain.basisSlot b)])])]).bind fun q => some q) = _
  simp [consume?, hu, hv, init]
  rfl

/-- **[G.38]** A target basis slot reads the Cartesian component. -/
noncomputable def treeSlot (q : LC) (a : Fin 4) : ℂ :=
  DiracModel4.g (cvec q) (Chain.basisSlot a)

/-- **[G.38]** The regulated direction is orthogonal to target slots. -/
private theorem treeScalar (l : ℝ) (q : LC) (a : Fin 4) (c : ℂ) :
    scalar? l [(1, [.vec (cvec q)]), (c, [.lT])] [(1, [.vec (Chain.basisSlot a)])] =
      some (treeSlot q a) := by
  change some (0 + 1 * 1 * treeSlot q a + c * 1 * 0) = _
  simp

/-- **[G.38]** A single vector contracted against the target. -/
private theorem treeScalarOne (l : ℝ) (q : LC) (a : Fin 4) :
    scalar? l [(1, [.vec (cvec q)])] [(1, [.vec (Chain.basisSlot a)])] =
      some (treeSlot q a) := by
  change some (0 + 1 * 1 * treeSlot q a) = _
  simp

/-- **[G.38]** Tree spin kernel, with the full longitudinal terms before D1. -/
noncomputable def treeSpin (K : ℂ) (p q : LC) (w : ℂ) (a b : Fin 4) : ℂ :=
  let n := treeSlot wilsonDir
  let m := treeSlot ⟨1,0,0⟩
  (-K) * DiracModel4.g (Chain.basisSlot a) (Chain.basisSlot b) +
  K * n a * m b + K * m a * n b + treeSlot q a * n b + n a * treeSlot p b +
    w * n a * n b

/-- **[G.38]** There is no quark line in the gluon tree. -/
private theorem treeNoQuark (t : Term (pdfTree (.gluon : Parton nf)))
    (H : HardSplit (pdfTree (.gluon : Parton nf))) (η : ℝ) (d : ℂ)
    (σ : Assign (pdfTree (.gluon : Parton nf))) (net : GluonNetResult (pdfTree (.gluon : Parton nf))) :
    gluonPdfFermions t H η d σ net = 1 := by
  change (1 : ℂ) * 1 = 1
  simp

set_option maxRecDepth 4096 in
set_option maxHeartbeats 300000 in
/-- **[G.38]** Evaluate the six contractions on arbitrary target slots. -/
theorem lorentzNetD_tree_value (t : Term (pdfTree (.gluon : Parton nf)))
    (H : HardSplit (pdfTree (.gluon : Parton nf))) (η K : ℝ) (d : ℂ)
    (splitH : H.extra = true ∨ ∀ j, H.dir j = 0)
    (σ : Assign (pdfTree (.gluon : Parton nf))) :
    lorentzNetD t H η d σ K 2 4 =
      some (treeSpin K ⟨0,0,(lcNeg (t.propMom 2 H.loops)).perp⟩
        ⟨0,0,(t.propMom 4 H.loops).perp⟩
        (gluonOpDot (lcNeg (t.propMom 2 H.loops)) (t.propMom 4 H.loops)
          (ltCoeff t H.dir 2) (ltCoeff t H.dir 4) H.lsq / K) (σ 0).1 (σ 1).1) := by
  have h : (H.extra || (List.finRange (pdfTree (.gluon : Parton nf)).g.loops).all
      fun i => H.dir i == 0) = true := by
    rcases splitH with h | h <;> simp [h]
  unfold lorentzNetD gluonNetChoices?
  rw [h]
  simp only [guard, ↓reduceIte, pure_bind, bind_pure_comp, Option.map_eq_map]
  have inner : innerGluonReps (Γ := pdfTree (.gluon : Parton nf)) = [] := rfl
  rw [inner]
  let G := pdfTree (.gluon : Parton nf)
  have hv : (List.finRange G.g.nV).filter (fun v => G.g.kind v == .ggg) = [] := rfl
  have hh : (List.finRange G.g.nH).filter (fun i =>
      G.g.field i == .gluon && !(G.g.kind (G.g.vtx i) == .target)) = [2,4] := rfl
  rw [hv, hh]
  simp only [List.mapM_nil, gluonOpTerms, gluonOpExpansion,
    gluonOpTransverse, List.mapM_cons, GluonNet.pair?, Option.pure_def, Option.bind_eq_bind,
    Option.bind_some, List.sections, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.map_cons, List.map_nil, List.cons_append, List.nil_append]
  have f2 : fixedVertex G 2 = [] := rfl
  have f4 : fixedVertex G 4 = [] := rfl
  have ends (μ : Fin G.g.nH → Fin 4) :
      targetEnd G μ 2 ++ targetEnd G μ 4 = treeEnds (μ 0) (μ 1) := rfl
  dsimp [G] at f2 f4 ends
  simp only [f2, f4, ends, List.nil_append]
  rw [treeMetric H d _ _ _,
    treeLinear H d _ _ _ _ _ _ _ (treeScalarOne _ wilsonDir _) (treeScalarOne _ ⟨1,0,0⟩ _),
    treeLinear H d _ _ _ _ _ _ _ (treeScalarOne _ ⟨1,0,0⟩ _) (treeScalarOne _ wilsonDir _),
    treeLinear H d _ _ _ _ _ _ _ (treeScalar _ _ _ _) (treeScalarOne _ wilsonDir _),
    treeLinear H d _ _ _ _ _ _ _ (treeScalarOne _ wilsonDir _) (treeScalar _ _ _ _),
    treeLinear H d _ _ _ _ _ _ _ (treeScalarOne _ wilsonDir _) (treeScalarOne _ wilsonDir _)]
  simp [treeNoQuark, treeSpin, add_assoc]
  rfl

/-- **[G2.g1]** D1 on each covariant target slot eliminates all five
longitudinal terms and the time and longitudinal parts of the metric. -/
theorem treeSpin_transverse (K : ℂ) (p q : LC) (w : ℂ) (M : Fin 4 → Fin 4 → ℂ)
    (left : ∀ b, M 0 b = M 3 b) (right : ∀ a, M a 0 = M a 3) :
    (∑ a, ∑ b, M a b * treeSpin K p q w a b) = K * (M 1 1 + M 2 2) := by
  have hn : treeSlot wilsonDir 3 = -treeSlot wilsonDir 0 ∧
      treeSlot wilsonDir 1 = 0 ∧ treeSlot wilsonDir 2 = 0 := by
    simp [treeSlot, DiracModel4.g, Chain.basisSlot, cvec, wilsonDir,
      LC.toMink, DiracModel4.η, div_eq_mul_inv]
  have hg (a b : Fin 4) :
      DiracModel4.g (Chain.basisSlot a) (Chain.basisSlot b) =
        if a = b then DiracModel4.η a else 0 := by
    fin_cases a <;> fin_cases b <;>
      simp [DiracModel4.g, Chain.basisSlot, DiracModel4.η]
  simp [Fin.sum_univ_four, treeSpin, hg, DiracModel4.η, hn.1, hn.2.1, hn.2.2, left, right]
  ring

/-- **[G2.g1]** Matrix at the two target legs for a fixed adjoint colour. -/
noncomputable def treeTarget (t : Term (pdfTree (.gluon : Parton nf)))
    (H : HardSplit (pdfTree (.gluon : Parton nf))) (c : Fin 8) (a b : Fin 4) : ℂ :=
  targetFactor t (treeGluonAssign nf (c,a,b)) H.loops 0

/-- **[G2.g1]** The actual representative tree sum reduces to the transverse
trace under the two slot equalities of D1. -/
theorem gluonOpPre_tree_trace (t : Term (pdfTree (.gluon : Parton nf)))
    (H : HardSplit (pdfTree (.gluon : Parton nf))) (η ξ : ℝ) (d : ℂ)
    (pdf : t.kin.pdf = some (.gluon, ξ)) (gauge : t.kin.gaugeParam = 1)
    (splitH : H.extra = true ∨ ∀ j, H.dir j = 0)
    (left : ∀ c b, treeTarget t H c 0 b = treeTarget t H c 3 b)
    (right : ∀ c a, treeTarget t H c a 0 = treeTarget t H c a 3) :
    gluonOpPre t H η d = some (1 / ((Nat.factorial 3 : ℂ) * (Nat.factorial 6 : ℂ)) *
      (((ξ * t.kin.T.Pplus : ℝ) : ℂ) * ∑ c, (treeTarget t H c 1 1 + treeTarget t H c 2 2))) := by
  rw [gluonOpPre_tree_sum t H η ξ d pdf gauge splitH]
  simp only [Fintype.sum_prod_type, lorentzNetD_tree_value _ _ _ _ _ splitH,
    Option.map_some, Option.getD_some]
  refine congrArg some (congrArg
    (fun z : ℂ => 1 / ((Nat.factorial 3 : ℂ) * (Nat.factorial 6 : ℂ)) * z) ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  let u := t.factorTerm
  exact treeSpin_transverse _ ⟨0,0,(lcNeg (u.propMom 2 H.loops)).perp⟩
    ⟨0,0,(u.propMom 4 H.loops).perp⟩
    (gluonOpDot (lcNeg (u.propMom 2 H.loops)) (u.propMom 4 H.loops)
      (ltCoeff u H.dir 2) (ltCoeff u H.dir 4) H.lsq / (↑(ξ * t.kin.T.Pplus) : ℂ))
    (treeTarget t H c) (left c) (right c)

end DISFact.GE
