import DISFact.Graphs.GluonPdfPre

/-! # [G.38] The representative gluon tree and its transverse reduction under D1 -/

namespace DISFact.GE.GluonNet

variable {nf : ℕ} {Γ : CutGraph nf}

/-- **[G.38]** A target vector on one half-edge. -/
noncomputable def targetPiece {n : ℕ} (i : Fin n) (a : Fin 4) : Piece n :=
  ⟨1, [], [(i, .vec [(1, [.vec (Chain.basisSlot a)])])]⟩

/-- **[G.38]** Single metric link in either enumeration of two target legs. -/
theorem metric_pair (H : HardSplit Γ) (d c : ℂ) (i j : Fin Γ.g.nH) (h : i ≠ j)
    (a b : Fin 4) (rev : Bool) :
    contract? H d (if rev then [j,i] else [i,j]) [⟨c, [(i,j)], []⟩]
      (if rev then [targetPiece j b, targetPiece i a] else [targetPiece i a, targetPiece j b]) =
      some ⟨c * DiracModel4.g (Chain.basisSlot a) (Chain.basisSlot b), fun _ => none⟩ := by
  have sc (a b : Fin 4) : scalar? H.lsq [(1, [.vec (Chain.basisSlot a)])]
      [(1, [.vec (Chain.basisSlot b)])] =
        some (DiracModel4.g (Chain.basisSlot a) (Chain.basisSlot b)) := by
    change some (0 + 1 * 1 * DiracModel4.g (Chain.basisSlot a) (Chain.basisSlot b)) = _
    simp
  cases rev <;>
    simp [contract?, targetPiece, covers, ports, components, List.eraseDups_cons,
      List.count_cons, h, Ne.symm h, guard, List.foldlM_cons, consume?, sc]
  simp [DiracModel4.g, mul_comm]

/-- **[G.38]** Two scalar paths, independent of the enumeration of the target legs. -/
theorem linear_pair (H : HardSplit Γ) (d c : ℂ) (i j : Fin Γ.g.nH) (h : i ≠ j)
    (a b : Fin 4) (rev : Bool) (u v : GluonNetLine) (x y : ℂ)
    (hu : scalar? H.lsq u [(1, [.vec (Chain.basisSlot a)])] = some x)
    (hv : scalar? H.lsq v [(1, [.vec (Chain.basisSlot b)])] = some y) :
    contract? H d (if rev then [j,i] else [i,j]) [⟨c, [], [(i,.vec u), (j,.vec v)]⟩]
      (if rev then [targetPiece j b, targetPiece i a] else [targetPiece i a, targetPiece j b]) =
      some ⟨c * x * y, fun _ => none⟩ := by
  cases rev <;>
    simp [contract?, targetPiece, covers, ports, components, List.eraseDups_cons,
      List.count_cons, h, Ne.symm h, guard, List.foldlM_cons, consume?, hu, hv, mul_right_comm]


end DISFact.GE.GluonNet

namespace DISFact.GE
open GluonNet
variable {nf : ℕ} {Γ : CutGraph nf}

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

set_option maxHeartbeats 600000 in
/-- **[G.38]** Evaluate the operator on a pair of target legs independently
of the relative order of their half-edge numbers. -/
theorem lorentzNetD_pair_value (t : Term Γ) (H : HardSplit Γ) (η K : ℝ) (d : ℂ)
    (splitH : H.extra = true ∨ ∀ j, H.dir j = 0) (σ : Assign Γ)
    (i j : Fin Γ.g.nH) (hne : i ≠ j) (a b : Fin 4) (rev : Bool)
    (inner : innerGluonReps (Γ := Γ) = [])
    (hv : (List.finRange Γ.g.nV).filter (fun v => Γ.g.kind v == .ggg) = [])
    (hq : (List.finRange Γ.g.nH).filter (fun h =>
      match Γ.g.field h with | .quark _ => true | _ => false) = [])
    (hh : (List.finRange Γ.g.nH).filter (fun h =>
      Γ.g.field h == .gluon && !(Γ.g.kind (Γ.g.vtx h) == .target)) =
        if rev then [j,i] else [i,j])
    (hf : (if rev then [j,i] else [i,j]).flatMap (fixedVertex Γ) = [])
    (he : (if rev then [j,i] else [i,j]).flatMap
      (targetEnd Γ fun h => spin4 (Γ.g.field h) (σ h).1) =
        if rev then [targetPiece j b, targetPiece i a] else [targetPiece i a, targetPiece j b]) :
    lorentzNetD t H η d σ K i j =
      some (treeSpin K ⟨0,0,(lcNeg (t.propMom i H.loops)).perp⟩
        ⟨0,0,(t.propMom j H.loops).perp⟩
        (gluonOpDot (lcNeg (t.propMom i H.loops)) (t.propMom j H.loops)
          (ltCoeff t H.dir i) (ltCoeff t H.dir j) H.lsq / K) a b) := by
  have h : (H.extra || (List.finRange Γ.g.loops).all fun k => H.dir k == 0) = true := by
    rcases splitH with h | h <;> simp [h]
  have noQ (net : GluonNetResult Γ) : gluonPdfFermions t H η d σ net = 1 := by
    unfold gluonPdfFermions
    erw [hq]
    simp
  unfold lorentzNetD gluonNetChoices?
  simp only [h, inner, hv, hh, hf, he]
  simp only [guard, ↓reduceIte, pure_bind, bind_pure_comp, Option.map_eq_map]
  simp only [List.mapM_nil, gluonOpTerms, gluonOpExpansion,
    gluonOpTransverse, List.mapM_cons, GluonNet.pair?, Option.pure_def, Option.bind_eq_bind,
    Option.bind_some, List.sections, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.map_cons, List.map_nil, List.cons_append, List.nil_append]
  rw [metric_pair H d _ i j hne a b rev,
    linear_pair H d _ i j hne a b rev _ _ _ _ (treeScalarOne _ wilsonDir _) (treeScalarOne _ ⟨1,0,0⟩ _),
    linear_pair H d _ i j hne a b rev _ _ _ _ (treeScalarOne _ ⟨1,0,0⟩ _) (treeScalarOne _ wilsonDir _),
    linear_pair H d _ i j hne a b rev _ _ _ _ (treeScalar _ _ _ _) (treeScalarOne _ wilsonDir _),
    linear_pair H d _ i j hne a b rev _ _ _ _ (treeScalarOne _ wilsonDir _) (treeScalar _ _ _ _),
    linear_pair H d _ i j hne a b rev _ _ _ _ (treeScalarOne _ wilsonDir _) (treeScalarOne _ wilsonDir _)]
  simp [noQ, treeSpin, add_assoc]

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
  exact lorentzNetD_pair_value t H η K d splitH σ 2 4 (by change (2 : Fin 6) ≠ 4; decide)
    (σ 0).1 (σ 1).1 false rfl rfl rfl rfl rfl rfl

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
