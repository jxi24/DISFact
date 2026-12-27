import DISFact.Assembly.PartnerIdentityAntiChain

/-!
# Antiquark handbag index sums and bare pre-integrands (B63)
-/

namespace DISFact

open GE

namespace CtGraphs

variable {nf : ℕ}

/-- **[R.15a.3.p2m.h45] Target amplitude of an antiquark handbag** at the leg momenta `m0` (antiquark, left)
and `m1` (quark, right), Dirac labels `x.2.1`, `x.2.2` and the common colour `x.1`. -/
noncomputable def antiHandbagAmp (k : Kin nf) (f : Fin nf) (m0 m1 : LC) (x : Fin 3 × Fin 4 × Fin 4) :
    ℂ :=
  k.T.amp [(.antiquark f, true), (.quark f, false)] ![m0, m1]
    (Fin.cons x.2.1 (Fin.cons x.2.2 finZeroElim)) (Fin.cons x.1 (Fin.cons x.1 finZeroElim))

/-- **[R.15a.3.p2m.h46]** The colour factor [GE.E25] of [R.15a.3.c10]: the `δ`s of its lines and
of its non-target vertices. -/
theorem colorFactorD_antiCtCurrentLeft (f : Fin nf) (k : Kin nf) (R : MomentumRouting (antiCtCurrentLeft f))
    (σ : Assign (antiCtCurrentLeft f)) :
    colorFactorD (Term.base k R) σ = if colAt σ 0 = colAt σ 3 ∧
        colAt σ 1 = colAt σ 4 ∧
        colAt σ 2 = colAt σ 5 ∧
        colAt σ 2 = colAt σ 3 ∧
        colAt σ 4 = colAt σ 5 then 1 else 0 := by
  simp (config := {decide := true}) [colorFactorD, Fin.prod_univ_succ, Finset.prod_filter,
    isPdfOp, findField, hList, List.finRange_succ, Term.base, slotHE, Model.SM.slotKinds,
    Model.SM.lineRule, slotField, Matrix.one_apply, FieldKind.dual]
  have c0 : col3 (FieldKind.antiquark f) (σ 0).2 = colAt σ 0 := rfl
  have c1 : col3 (FieldKind.quark f) (σ 1).2 = colAt σ 1 := rfl
  have c2 : col3 (FieldKind.antiquark f) (σ 2).2 = colAt σ 2 := rfl
  have c3 : col3 (FieldKind.quark f) (σ 3).2 = colAt σ 3 := rfl
  have c4 : col3 (FieldKind.antiquark f) (σ 4).2 = colAt σ 4 := rfl
  have c5 : col3 (FieldKind.quark f) (σ 5).2 = colAt σ 5 := rfl
  simp only [c0, c1, c2, c3, c4, c5]
  split_ifs <;> grind

/-- **[R.15a.3.p2m.h47]** The colour factor [GE.E25] of [R.15a.3.c11]: the `δ`s of its lines and
of its non-target vertices. -/
theorem colorFactorD_antiCtCurrentRight (f : Fin nf) (k : Kin nf) (R : MomentumRouting (antiCtCurrentRight f))
    (σ : Assign (antiCtCurrentRight f)) :
    colorFactorD (Term.base k R) σ = if colAt σ 0 = colAt σ 3 ∧
        colAt σ 1 = colAt σ 4 ∧
        colAt σ 2 = colAt σ 5 ∧
        colAt σ 2 = colAt σ 3 ∧
        colAt σ 4 = colAt σ 5 then 1 else 0 := by
  simp (config := {decide := true}) [colorFactorD, Fin.prod_univ_succ, Finset.prod_filter,
    isPdfOp, findField, hList, List.finRange_succ, Term.base, slotHE, Model.SM.slotKinds,
    Model.SM.lineRule, slotField, Matrix.one_apply, FieldKind.dual]
  have c0 : col3 (FieldKind.antiquark f) (σ 0).2 = colAt σ 0 := rfl
  have c1 : col3 (FieldKind.quark f) (σ 1).2 = colAt σ 1 := rfl
  have c2 : col3 (FieldKind.antiquark f) (σ 2).2 = colAt σ 2 := rfl
  have c3 : col3 (FieldKind.quark f) (σ 3).2 = colAt σ 3 := rfl
  have c4 : col3 (FieldKind.antiquark f) (σ 4).2 = colAt σ 4 := rfl
  have c5 : col3 (FieldKind.quark f) (σ 5).2 = colAt σ 5 := rfl
  simp only [c0, c1, c2, c3, c4, c5]
  split_ifs <;> grind

/-- **[R.15a.3.p2m.h48]** The colour factor [GE.E25] of [R.15a.3.c12]: the `δ`s of its lines and
of its non-target vertices. -/
theorem colorFactorD_antiCtQuarkLeft (f : Fin nf) (k : Kin nf) (R : MomentumRouting (antiCtQuarkLeft f))
    (σ : Assign (antiCtQuarkLeft f)) :
    colorFactorD (Term.base k R) σ = if colAt σ 0 = colAt σ 7 ∧
        colAt σ 1 = colAt σ 4 ∧
        colAt σ 2 = colAt σ 5 ∧
        colAt σ 3 = colAt σ 6 ∧
        colAt σ 2 = colAt σ 3 ∧
        colAt σ 4 = colAt σ 5 ∧
        colAt σ 6 = colAt σ 7 then 1 else 0 := by
  simp (config := {decide := true}) [colorFactorD, Fin.prod_univ_succ, Finset.prod_filter,
    isPdfOp, findField, hList, List.finRange_succ, Term.base, slotHE, Model.SM.slotKinds,
    Model.SM.lineRule, slotField, Matrix.one_apply, FieldKind.dual]
  have c0 : col3 (FieldKind.antiquark f) (σ 0).2 = colAt σ 0 := rfl
  have c1 : col3 (FieldKind.quark f) (σ 1).2 = colAt σ 1 := rfl
  have c2 : col3 (FieldKind.antiquark f) (σ 2).2 = colAt σ 2 := rfl
  have c3 : col3 (FieldKind.quark f) (σ 3).2 = colAt σ 3 := rfl
  have c4 : col3 (FieldKind.antiquark f) (σ 4).2 = colAt σ 4 := rfl
  have c5 : col3 (FieldKind.quark f) (σ 5).2 = colAt σ 5 := rfl
  have c6 : col3 (FieldKind.antiquark f) (σ 6).2 = colAt σ 6 := rfl
  have c7 : col3 (FieldKind.quark f) (σ 7).2 = colAt σ 7 := rfl
  simp only [c0, c1, c2, c3, c4, c5, c6, c7]
  by_cases hc : colAt σ 0 = colAt σ 7 ∧ colAt σ 1 = colAt σ 4 ∧ colAt σ 2 = colAt σ 5 ∧ colAt σ 3 = colAt σ 6 ∧ colAt σ 2 = colAt σ 3 ∧ colAt σ 4 = colAt σ 5 ∧ colAt σ 6 = colAt σ 7
  · obtain ⟨p07, p14, p25, p36, p23, p45, p67⟩ := hc
    have a1 : colAt σ 1 = colAt σ 0 := by grind
    have a2 : colAt σ 2 = colAt σ 0 := by grind
    have a3 : colAt σ 3 = colAt σ 0 := by grind
    have a4 : colAt σ 4 = colAt σ 0 := by grind
    have a5 : colAt σ 5 = colAt σ 0 := by grind
    have a6 : colAt σ 6 = colAt σ 0 := by grind
    have a7 : colAt σ 7 = colAt σ 0 := by grind
    simp only [a1, a2, a3, a4, a5, a6, a7]
    simp
  · rw [ite_eq_right hc]
    by_contra hne
    apply hc
    simp only [ne_eq, mul_eq_zero, ite_eq_right_iff, not_or, not_imp, one_ne_zero,
      not_false_eq_true, and_true, imp_false, not_not] at hne
    grind

/-- **[R.15a.3.p2m.h49]** The colour factor [GE.E25] of [R.15a.3.c13]: the `δ`s of its lines and
of its non-target vertices. -/
theorem colorFactorD_antiCtQuarkRight (f : Fin nf) (k : Kin nf) (R : MomentumRouting (antiCtQuarkRight f))
    (σ : Assign (antiCtQuarkRight f)) :
    colorFactorD (Term.base k R) σ = if colAt σ 0 = colAt σ 3 ∧
        colAt σ 1 = colAt σ 6 ∧
        colAt σ 2 = colAt σ 5 ∧
        colAt σ 4 = colAt σ 7 ∧
        colAt σ 2 = colAt σ 3 ∧
        colAt σ 4 = colAt σ 5 ∧
        colAt σ 6 = colAt σ 7 then 1 else 0 := by
  simp (config := {decide := true}) [colorFactorD, Fin.prod_univ_succ, Finset.prod_filter,
    isPdfOp, findField, hList, List.finRange_succ, Term.base, slotHE, Model.SM.slotKinds,
    Model.SM.lineRule, slotField, Matrix.one_apply, FieldKind.dual]
  have c0 : col3 (FieldKind.antiquark f) (σ 0).2 = colAt σ 0 := rfl
  have c1 : col3 (FieldKind.quark f) (σ 1).2 = colAt σ 1 := rfl
  have c2 : col3 (FieldKind.antiquark f) (σ 2).2 = colAt σ 2 := rfl
  have c3 : col3 (FieldKind.quark f) (σ 3).2 = colAt σ 3 := rfl
  have c4 : col3 (FieldKind.antiquark f) (σ 4).2 = colAt σ 4 := rfl
  have c5 : col3 (FieldKind.quark f) (σ 5).2 = colAt σ 5 := rfl
  have c6 : col3 (FieldKind.antiquark f) (σ 6).2 = colAt σ 6 := rfl
  have c7 : col3 (FieldKind.quark f) (σ 7).2 = colAt σ 7 := rfl
  simp only [c0, c1, c2, c3, c4, c5, c6, c7]
  by_cases hc : colAt σ 0 = colAt σ 3 ∧ colAt σ 1 = colAt σ 6 ∧ colAt σ 2 = colAt σ 5 ∧ colAt σ 4 = colAt σ 7 ∧ colAt σ 2 = colAt σ 3 ∧ colAt σ 4 = colAt σ 5 ∧ colAt σ 6 = colAt σ 7
  · obtain ⟨p03, p16, p25, p47, p23, p45, p67⟩ := hc
    have a1 : colAt σ 1 = colAt σ 0 := by grind
    have a2 : colAt σ 2 = colAt σ 0 := by grind
    have a3 : colAt σ 3 = colAt σ 0 := by grind
    have a4 : colAt σ 4 = colAt σ 0 := by grind
    have a5 : colAt σ 5 = colAt σ 0 := by grind
    have a6 : colAt σ 6 = colAt σ 0 := by grind
    have a7 : colAt σ 7 = colAt σ 0 := by grind
    simp only [a1, a2, a3, a4, a5, a6, a7]
    simp
  · rw [ite_eq_right hc]
    by_contra hne
    apply hc
    simp only [ne_eq, mul_eq_zero, ite_eq_right_iff, not_or, not_imp, one_ne_zero,
      not_false_eq_true, and_true, imp_false, not_not] at hne
    grind

set_option linter.constructorNameAsVariable false in
/-- **[R.15a.3.p2m.h50] Index sum of the left `ctCurrent` handbag** ([GE.E26], precedent
[GE.E33w.h24]): for a matrix `N` independent of the assignment, the sum over the assignments with
spin labels only at the target reduces to colour and Dirac labels of the target legs. -/
theorem sum_antiCtCurrentLeft (f : Fin nf) (k : Kin nf) (hk : k.pdf = none)
    (R : MomentumRouting (antiCtCurrentLeft f)) (L : FullLoop (antiCtCurrentLeft f))
    (N : Matrix (Fin 4) (Fin 4) ℂ) :
    ∑ σ ∈ Finset.univ.filter (fun σ : Assign (antiCtCurrentLeft f) => tgtSpinOnly σ),
      colorFactorD (Term.base k R) σ * targetFactor (Term.base k R) σ L 0 *
        N (spin4 ((antiCtCurrentLeft f).g.field 0) (σ 0).1)
          (spin4 ((antiCtCurrentLeft f).g.field 1) (σ 1).1) =
      ∑ x : Fin 3 × Fin 4 × Fin 4,
        antiHandbagAmp k f ((Term.base k R).vertexMom 0 L) (lcNeg ((Term.base k R).vertexMom 1 L)) x *
          N x.2.1 x.2.2 := by
  let φ : Fin 3 × Fin 4 × Fin 4 → Assign (antiCtCurrentLeft f) := fun x h =>
    treeIdx ((antiCtCurrentLeft f).g.field h) (![x.2.1, x.2.2, 0, 0, 0, 0] h) x.1
  symm
  have hval : ∀ x, antiHandbagAmp k f ((Term.base k R).vertexMom 0 L)
      (lcNeg ((Term.base k R).vertexMom 1 L)) x * N x.2.1 x.2.2 =
      colorFactorD (Term.base k R) (φ x) * targetFactor (Term.base k R) (φ x) L 0 *
        N (spin4 ((antiCtCurrentLeft f).g.field 0) (φ x 0).1)
          (spin4 ((antiCtCurrentLeft f).g.field 1) (φ x 1).1) := by
    intro x
    have h1 : colorFactorD (Term.base k R) (φ x) = 1 :=
      (colorFactorD_antiCtCurrentLeft f k R (φ x)).trans (ite_eq_left ⟨rfl, rfl, rfl, rfl, rfl⟩)
    have h2 : targetFactor (Term.base k R) (φ x) L 0 = antiHandbagAmp k f
        ((Term.base k R).vertexMom 0 L) (lcNeg ((Term.base k R).vertexMom 1 L)) x := by
      have he : targetFactorEdges (Term.base k R) 0 = [0, 1] := by
        simp (config := {decide := true}) [targetFactorEdges, hList, List.finRange_succ,
          Term.base, hk, FieldKind.dual] <;> rfl
      rw [targetFactor_eq_on_of_edges he (by simp)]
      dsimp only [targetFactorOn]
      congr 1
      · funext j
        fin_cases j <;> rfl
      all_goals funext j; fin_cases j <;> rfl
    rw [h1, one_mul, h2]
    rfl
  refine Finset.sum_bij_ne_zero (fun x _ _ => φ x) ?_ ?_ ?_ ?_
  · intro x _ _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    intro h hh
    fin_cases h <;> first | rfl | exact absurd rfl hh
  · intro x _ _ y _ _ hxy
    have h0 : (x.2.1, x.1) = (y.2.1, y.1) := congrFun hxy 0
    have h1 : (x.2.2, x.1) = (y.2.2, y.1) := congrFun hxy 1
    simp only [Prod.mk.injEq] at h0 h1
    exact Prod.ext h0.2 (Prod.ext h0.1 h1.1)
  · intro σ hσ hne
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
    have hcf : colorFactorD (Term.base k R) σ ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hne)
    rw [colorFactorD_antiCtCurrentLeft] at hcf
    obtain ⟨e03, e14, e25, e23, e45⟩ : colAt σ 0 = colAt σ 3 ∧ colAt σ 1 = colAt σ 4 ∧
        colAt σ 2 = colAt σ 5 ∧ colAt σ 2 = colAt σ 3 ∧ colAt σ 4 = colAt σ 5 := by
      by_contra h; exact hcf (ite_eq_right h)
    have s2 : @Eq (Fin 4) (σ 2).1 0 := hσ 2 (by simp)
    have s3 : @Eq (Fin 4) (σ 3).1 0 := hσ 3 (by simp)
    have s4 : @Eq (Fin 4) (σ 4).1 0 := hσ 4 (by simp)
    have s5 : @Eq (Fin 4) (σ 5).1 0 := hσ 5 (by simp)
    have hφ : φ ((σ 0).2, (σ 0).1, (σ 1).1) = σ := by
      funext h
      fin_cases h
      · rfl
      · exact Prod.ext rfl (e03.trans (e23.symm.trans (e25.trans (e45.symm.trans e14.symm))))
      · exact Prod.ext s2.symm (e03.trans e23.symm)
      · exact Prod.ext s3.symm e03
      · exact Prod.ext s4.symm (e03.trans (e23.symm.trans (e25.trans e45.symm)))
      · exact Prod.ext s5.symm (e03.trans (e23.symm.trans e25))
    refine ⟨_, Finset.mem_univ _, ?_, hφ⟩
    rw [hval, hφ]
    exact hne
  · intro x _ _
    exact hval x

set_option linter.constructorNameAsVariable false in
/-- **[R.15a.3.p2m.h51] Index sum of [R.15a.3.c11]** ([GE.E26], precedent
[GE.E33w.h24]): for a matrix `N` independent of the assignment, the sum over the assignments with
spin labels only at the target reduces to colour and Dirac labels of the target legs. -/
theorem sum_antiCtCurrentRight (f : Fin nf) (k : Kin nf) (hk : k.pdf = none)
    (R : MomentumRouting (antiCtCurrentRight f)) (L : FullLoop (antiCtCurrentRight f))
    (N : Matrix (Fin 4) (Fin 4) ℂ) :
    ∑ σ ∈ Finset.univ.filter (fun σ : Assign (antiCtCurrentRight f) => tgtSpinOnly σ),
      colorFactorD (Term.base k R) σ * targetFactor (Term.base k R) σ L 0 *
        N (spin4 ((antiCtCurrentRight f).g.field 0) (σ 0).1)
          (spin4 ((antiCtCurrentRight f).g.field 1) (σ 1).1) =
      ∑ x : Fin 3 × Fin 4 × Fin 4,
        antiHandbagAmp k f ((Term.base k R).vertexMom 0 L) (lcNeg ((Term.base k R).vertexMom 1 L)) x *
          N x.2.1 x.2.2 := by
  let φ : Fin 3 × Fin 4 × Fin 4 → Assign (antiCtCurrentRight f) := fun x h =>
    treeIdx ((antiCtCurrentRight f).g.field h) (![x.2.1, x.2.2, 0, 0, 0, 0] h) x.1
  symm
  have hval : ∀ x, antiHandbagAmp k f ((Term.base k R).vertexMom 0 L)
      (lcNeg ((Term.base k R).vertexMom 1 L)) x * N x.2.1 x.2.2 =
      colorFactorD (Term.base k R) (φ x) * targetFactor (Term.base k R) (φ x) L 0 *
        N (spin4 ((antiCtCurrentRight f).g.field 0) (φ x 0).1)
          (spin4 ((antiCtCurrentRight f).g.field 1) (φ x 1).1) := by
    intro x
    have h1 : colorFactorD (Term.base k R) (φ x) = 1 :=
      (colorFactorD_antiCtCurrentRight f k R (φ x)).trans (ite_eq_left ⟨rfl, rfl, rfl, rfl, rfl⟩)
    have h2 : targetFactor (Term.base k R) (φ x) L 0 = antiHandbagAmp k f
        ((Term.base k R).vertexMom 0 L) (lcNeg ((Term.base k R).vertexMom 1 L)) x := by
      have he : targetFactorEdges (Term.base k R) 0 = [0, 1] := by
        simp (config := {decide := true}) [targetFactorEdges, hList, List.finRange_succ,
          Term.base, hk, FieldKind.dual] <;> rfl
      rw [targetFactor_eq_on_of_edges he (by simp)]
      dsimp only [targetFactorOn]
      congr 1
      · funext j
        fin_cases j <;> rfl
      all_goals funext j; fin_cases j <;> rfl
    rw [h1, one_mul, h2]
    rfl
  refine Finset.sum_bij_ne_zero (fun x _ _ => φ x) ?_ ?_ ?_ ?_
  · intro x _ _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    intro h hh
    fin_cases h <;> first | rfl | exact absurd rfl hh
  · intro x _ _ y _ _ hxy
    have h0 : (x.2.1, x.1) = (y.2.1, y.1) := congrFun hxy 0
    have h1 : (x.2.2, x.1) = (y.2.2, y.1) := congrFun hxy 1
    simp only [Prod.mk.injEq] at h0 h1
    exact Prod.ext h0.2 (Prod.ext h0.1 h1.1)
  · intro σ hσ hne
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
    have hcf : colorFactorD (Term.base k R) σ ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hne)
    rw [colorFactorD_antiCtCurrentRight] at hcf
    obtain ⟨p03, p14, p25, p23, p45⟩ : colAt σ 0 = colAt σ 3 ∧ colAt σ 1 = colAt σ 4 ∧ colAt σ 2 = colAt σ 5 ∧ colAt σ 2 = colAt σ 3 ∧ colAt σ 4 = colAt σ 5 := by
      by_contra h; exact hcf (ite_eq_right h)
    have s2 : @Eq (Fin 4) (σ 2).1 0 := hσ 2 (by simp)
    have s3 : @Eq (Fin 4) (σ 3).1 0 := hσ 3 (by simp)
    have s4 : @Eq (Fin 4) (σ 4).1 0 := hσ 4 (by simp)
    have s5 : @Eq (Fin 4) (σ 5).1 0 := hσ 5 (by simp)
    have hφ : φ ((σ 0).2, (σ 0).1, (σ 1).1) = σ := by
      funext h
      fin_cases h
      · rfl
      · exact Prod.ext rfl (show colAt σ 0 = colAt σ 1 by grind)
      · exact Prod.ext s2.symm (show colAt σ 0 = colAt σ 2 by grind)
      · exact Prod.ext s3.symm (show colAt σ 0 = colAt σ 3 by grind)
      · exact Prod.ext s4.symm (show colAt σ 0 = colAt σ 4 by grind)
      · exact Prod.ext s5.symm (show colAt σ 0 = colAt σ 5 by grind)
    refine ⟨_, Finset.mem_univ _, ?_, hφ⟩
    rw [hval, hφ]
    exact hne
  · intro x _ _
    exact hval x

set_option linter.constructorNameAsVariable false in
/-- **[R.15a.3.p2m.h52] Index sum of [R.15a.3.c12]** ([GE.E26], precedent
[GE.E33w.h24]): for a matrix `N` independent of the assignment, the sum over the assignments with
spin labels only at the target reduces to colour and Dirac labels of the target legs. -/
theorem sum_antiCtQuarkLeft (f : Fin nf) (k : Kin nf) (hk : k.pdf = none)
    (R : MomentumRouting (antiCtQuarkLeft f)) (L : FullLoop (antiCtQuarkLeft f))
    (N : Matrix (Fin 4) (Fin 4) ℂ) :
    ∑ σ ∈ Finset.univ.filter (fun σ : Assign (antiCtQuarkLeft f) => tgtSpinOnly σ),
      colorFactorD (Term.base k R) σ * targetFactor (Term.base k R) σ L 0 *
        N (spin4 ((antiCtQuarkLeft f).g.field 0) (σ 0).1)
          (spin4 ((antiCtQuarkLeft f).g.field 1) (σ 1).1) =
      ∑ x : Fin 3 × Fin 4 × Fin 4,
        antiHandbagAmp k f ((Term.base k R).vertexMom 0 L) (lcNeg ((Term.base k R).vertexMom 1 L)) x *
          N x.2.1 x.2.2 := by
  let φ : Fin 3 × Fin 4 × Fin 4 → Assign (antiCtQuarkLeft f) := fun x h =>
    treeIdx ((antiCtQuarkLeft f).g.field h) (![x.2.1, x.2.2, 0, 0, 0, 0, 0, 0] h) x.1
  symm
  have hval : ∀ x, antiHandbagAmp k f ((Term.base k R).vertexMom 0 L)
      (lcNeg ((Term.base k R).vertexMom 1 L)) x * N x.2.1 x.2.2 =
      colorFactorD (Term.base k R) (φ x) * targetFactor (Term.base k R) (φ x) L 0 *
        N (spin4 ((antiCtQuarkLeft f).g.field 0) (φ x 0).1)
          (spin4 ((antiCtQuarkLeft f).g.field 1) (φ x 1).1) := by
    intro x
    have h1 : colorFactorD (Term.base k R) (φ x) = 1 :=
      (colorFactorD_antiCtQuarkLeft f k R (φ x)).trans (ite_eq_left ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
    have h2 : targetFactor (Term.base k R) (φ x) L 0 = antiHandbagAmp k f
        ((Term.base k R).vertexMom 0 L) (lcNeg ((Term.base k R).vertexMom 1 L)) x := by
      have he : targetFactorEdges (Term.base k R) 0 = [0, 1] := by
        simp (config := {decide := true}) [targetFactorEdges, hList, List.finRange_succ,
          Term.base, hk, FieldKind.dual] <;> rfl
      rw [targetFactor_eq_on_of_edges he (by simp)]
      dsimp only [targetFactorOn]
      congr 1
      · funext j
        fin_cases j <;> rfl
      all_goals funext j; fin_cases j <;> rfl
    rw [h1, one_mul, h2]
    rfl
  refine Finset.sum_bij_ne_zero (fun x _ _ => φ x) ?_ ?_ ?_ ?_
  · intro x _ _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    intro h hh
    fin_cases h <;> first | rfl | exact absurd rfl hh
  · intro x _ _ y _ _ hxy
    have h0 : (x.2.1, x.1) = (y.2.1, y.1) := congrFun hxy 0
    have h1 : (x.2.2, x.1) = (y.2.2, y.1) := congrFun hxy 1
    simp only [Prod.mk.injEq] at h0 h1
    exact Prod.ext h0.2 (Prod.ext h0.1 h1.1)
  · intro σ hσ hne
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
    have hcf : colorFactorD (Term.base k R) σ ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hne)
    rw [colorFactorD_antiCtQuarkLeft] at hcf
    obtain ⟨p07, p14, p25, p36, p23, p45, p67⟩ : colAt σ 0 = colAt σ 7 ∧ colAt σ 1 = colAt σ 4 ∧ colAt σ 2 = colAt σ 5 ∧ colAt σ 3 = colAt σ 6 ∧ colAt σ 2 = colAt σ 3 ∧ colAt σ 4 = colAt σ 5 ∧ colAt σ 6 = colAt σ 7 := by
      by_contra h; exact hcf (ite_eq_right h)
    have s2 : @Eq (Fin 4) (σ 2).1 0 := hσ 2 (by simp)
    have s3 : @Eq (Fin 4) (σ 3).1 0 := hσ 3 (by simp)
    have s4 : @Eq (Fin 4) (σ 4).1 0 := hσ 4 (by simp)
    have s5 : @Eq (Fin 4) (σ 5).1 0 := hσ 5 (by simp)
    have s6 : @Eq (Fin 4) (σ 6).1 0 := hσ 6 (by simp)
    have s7 : @Eq (Fin 4) (σ 7).1 0 := hσ 7 (by simp)
    have hφ : φ ((σ 0).2, (σ 0).1, (σ 1).1) = σ := by
      funext h
      fin_cases h
      · rfl
      · exact Prod.ext rfl (show colAt σ 0 = colAt σ 1 by grind)
      · exact Prod.ext s2.symm (show colAt σ 0 = colAt σ 2 by grind)
      · exact Prod.ext s3.symm (show colAt σ 0 = colAt σ 3 by grind)
      · exact Prod.ext s4.symm (show colAt σ 0 = colAt σ 4 by grind)
      · exact Prod.ext s5.symm (show colAt σ 0 = colAt σ 5 by grind)
      · exact Prod.ext s6.symm (show colAt σ 0 = colAt σ 6 by grind)
      · exact Prod.ext s7.symm (show colAt σ 0 = colAt σ 7 by grind)
    refine ⟨_, Finset.mem_univ _, ?_, hφ⟩
    rw [hval, hφ]
    exact hne
  · intro x _ _
    exact hval x

set_option linter.constructorNameAsVariable false in
/-- **[R.15a.3.p2m.h53] Index sum of [R.15a.3.c13]** ([GE.E26], precedent
[GE.E33w.h24]): for a matrix `N` independent of the assignment, the sum over the assignments with
spin labels only at the target reduces to colour and Dirac labels of the target legs. -/
theorem sum_antiCtQuarkRight (f : Fin nf) (k : Kin nf) (hk : k.pdf = none)
    (R : MomentumRouting (antiCtQuarkRight f)) (L : FullLoop (antiCtQuarkRight f))
    (N : Matrix (Fin 4) (Fin 4) ℂ) :
    ∑ σ ∈ Finset.univ.filter (fun σ : Assign (antiCtQuarkRight f) => tgtSpinOnly σ),
      colorFactorD (Term.base k R) σ * targetFactor (Term.base k R) σ L 0 *
        N (spin4 ((antiCtQuarkRight f).g.field 0) (σ 0).1)
          (spin4 ((antiCtQuarkRight f).g.field 1) (σ 1).1) =
      ∑ x : Fin 3 × Fin 4 × Fin 4,
        antiHandbagAmp k f ((Term.base k R).vertexMom 0 L) (lcNeg ((Term.base k R).vertexMom 1 L)) x *
          N x.2.1 x.2.2 := by
  let φ : Fin 3 × Fin 4 × Fin 4 → Assign (antiCtQuarkRight f) := fun x h =>
    treeIdx ((antiCtQuarkRight f).g.field h) (![x.2.1, x.2.2, 0, 0, 0, 0, 0, 0] h) x.1
  symm
  have hval : ∀ x, antiHandbagAmp k f ((Term.base k R).vertexMom 0 L)
      (lcNeg ((Term.base k R).vertexMom 1 L)) x * N x.2.1 x.2.2 =
      colorFactorD (Term.base k R) (φ x) * targetFactor (Term.base k R) (φ x) L 0 *
        N (spin4 ((antiCtQuarkRight f).g.field 0) (φ x 0).1)
          (spin4 ((antiCtQuarkRight f).g.field 1) (φ x 1).1) := by
    intro x
    have h1 : colorFactorD (Term.base k R) (φ x) = 1 :=
      (colorFactorD_antiCtQuarkRight f k R (φ x)).trans (ite_eq_left ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
    have h2 : targetFactor (Term.base k R) (φ x) L 0 = antiHandbagAmp k f
        ((Term.base k R).vertexMom 0 L) (lcNeg ((Term.base k R).vertexMom 1 L)) x := by
      have he : targetFactorEdges (Term.base k R) 0 = [0, 1] := by
        simp (config := {decide := true}) [targetFactorEdges, hList, List.finRange_succ,
          Term.base, hk, FieldKind.dual] <;> rfl
      rw [targetFactor_eq_on_of_edges he (by simp)]
      dsimp only [targetFactorOn]
      congr 1
      · funext j
        fin_cases j <;> rfl
      all_goals funext j; fin_cases j <;> rfl
    rw [h1, one_mul, h2]
    rfl
  refine Finset.sum_bij_ne_zero (fun x _ _ => φ x) ?_ ?_ ?_ ?_
  · intro x _ _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    intro h hh
    fin_cases h <;> first | rfl | exact absurd rfl hh
  · intro x _ _ y _ _ hxy
    have h0 : (x.2.1, x.1) = (y.2.1, y.1) := congrFun hxy 0
    have h1 : (x.2.2, x.1) = (y.2.2, y.1) := congrFun hxy 1
    simp only [Prod.mk.injEq] at h0 h1
    exact Prod.ext h0.2 (Prod.ext h0.1 h1.1)
  · intro σ hσ hne
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
    have hcf : colorFactorD (Term.base k R) σ ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hne)
    rw [colorFactorD_antiCtQuarkRight] at hcf
    obtain ⟨p03, p16, p25, p47, p23, p45, p67⟩ : colAt σ 0 = colAt σ 3 ∧ colAt σ 1 = colAt σ 6 ∧ colAt σ 2 = colAt σ 5 ∧ colAt σ 4 = colAt σ 7 ∧ colAt σ 2 = colAt σ 3 ∧ colAt σ 4 = colAt σ 5 ∧ colAt σ 6 = colAt σ 7 := by
      by_contra h; exact hcf (ite_eq_right h)
    have s2 : @Eq (Fin 4) (σ 2).1 0 := hσ 2 (by simp)
    have s3 : @Eq (Fin 4) (σ 3).1 0 := hσ 3 (by simp)
    have s4 : @Eq (Fin 4) (σ 4).1 0 := hσ 4 (by simp)
    have s5 : @Eq (Fin 4) (σ 5).1 0 := hσ 5 (by simp)
    have s6 : @Eq (Fin 4) (σ 6).1 0 := hσ 6 (by simp)
    have s7 : @Eq (Fin 4) (σ 7).1 0 := hσ 7 (by simp)
    have hφ : φ ((σ 0).2, (σ 0).1, (σ 1).1) = σ := by
      funext h
      fin_cases h
      · rfl
      · exact Prod.ext rfl (show colAt σ 0 = colAt σ 1 by grind)
      · exact Prod.ext s2.symm (show colAt σ 0 = colAt σ 2 by grind)
      · exact Prod.ext s3.symm (show colAt σ 0 = colAt σ 3 by grind)
      · exact Prod.ext s4.symm (show colAt σ 0 = colAt σ 4 by grind)
      · exact Prod.ext s5.symm (show colAt σ 0 = colAt σ 5 by grind)
      · exact Prod.ext s6.symm (show colAt σ 0 = colAt σ 6 by grind)
      · exact Prod.ext s7.symm (show colAt σ 0 = colAt σ 7 by grind)
    refine ⟨_, Finset.mem_univ _, ?_, hφ⟩
    rw [hval, hφ]
    exact hne
  · intro x _ _
    exact hval x

set_option maxHeartbeats 1500000 in
/-- **[R.15a.3.p2m.h54] Pre-integrand of the left `ctCurrent` handbag** [GE.E26] at regulated
direction `0`. -/
theorem preIntegrandD_antiCtCurrentLeft (f : Fin nf) (k : Kin nf) (hk : k.pdf = none)
    (R : MomentumRouting (antiCtCurrentLeft f)) (H : HardSplit (antiCtCurrentLeft f)) (hH : H.dir = 0)
    (η : ℝ) (d : ℂ) :
    preIntegrandD (Term.base k R) H η d =
      1 / ((Nat.factorial 3 : ℂ) * (Nat.factorial 6 : ℂ)) * (1 / (4 * Real.pi : ℂ)) *
        ∑ x : Fin 3 × Fin 4 × Fin 4,
          antiHandbagAmp k f ((Term.base k R).vertexMom 0 H.loops)
              (lcNeg ((Term.base k R).vertexMom 1 H.loops)) x *
            (((k.charge f : ℂ) ^ 2) • handbagMat k d ((Term.base k R).propMom 2 H.loops))
              x.2.1 x.2.2 := by
  obtain ⟨Rother, _, _⟩ := routing_antiCtCurrentRight f
  have hkin : (Term.base k R).kin = k := rfl
  have hfind : (List.finRange (antiCtCurrentLeft f).g.nV).find?
      (fun v => (antiCtCurrentLeft f).g.kind v == .target) = some 0 := by
    simp (config := {decide := true}) [List.finRange_succ, List.find?]
  have hcl := (cut_data_antiCtCurrent f).1
  have hM : ∀ μ μ' : Fin 6 → Fin 4,
      (-(photonSplit d k.projectorP k.q k.Q k.i).1) •
          chainMatTD (Term.base k R) H η d .metric [1, 5, 3] μ +
        (photonSplit d k.projectorP k.q k.Q k.i).2 •
          chainMatTD (Term.base k R) H η d .momenta [1, 5, 3] μ' =
      ((k.charge f : ℂ) ^ 2) • handbagMat k d ((Term.base k R).propMom 2 H.loops) := by
    intro μ μ'
    rw [chainMatTD_antiCtCurrentLeft f k R H hH, chainMatTD_antiCtCurrentLeft f k R H hH, handbagMat,
      smul_add, smul_smul, smul_smul, smul_smul, smul_smul, mul_comm ((k.charge f : ℂ) ^ 2),
      mul_comm ((k.charge f : ℂ) ^ 2)]
  simp only [preIntegrandD, Term.factorTerm_base, hkin, hk, Option.isSome_none, Bool.false_eq_true, ite_false,
    (openChain_antiCtCurrent f k hk R Rother).1, hfind, hcl, List.head?_cons, List.getLast?_cons_cons,
    List.getLast?_singleton, hM, pow_zero, mul_one]
  rw [← sum_antiCtCurrentLeft f k hk R H.loops]
  rfl

set_option maxHeartbeats 1500000 in
/-- **[R.15a.3.p2m.h55] Pre-integrand of the right `ctCurrent` handbag** [GE.E26] at regulated
direction `0`. -/
theorem preIntegrandD_antiCtCurrentRight (f : Fin nf) (k : Kin nf) (hk : k.pdf = none)
    (R : MomentumRouting (antiCtCurrentRight f)) (H : HardSplit (antiCtCurrentRight f)) (hH : H.dir = 0)
    (η : ℝ) (d : ℂ) :
    preIntegrandD (Term.base k R) H η d =
      1 / ((Nat.factorial 3 : ℂ) * (Nat.factorial 6 : ℂ)) * (1 / (4 * Real.pi : ℂ)) *
        ∑ x : Fin 3 × Fin 4 × Fin 4,
          antiHandbagAmp k f ((Term.base k R).vertexMom 0 H.loops)
              (lcNeg ((Term.base k R).vertexMom 1 H.loops)) x *
            (((k.charge f : ℂ) ^ 2) • handbagMat k d ((Term.base k R).propMom 2 H.loops))
              x.2.1 x.2.2 := by
  obtain ⟨Rother, _, _⟩ := routing_antiCtCurrentLeft f
  have hkin : (Term.base k R).kin = k := rfl
  have hfind : (List.finRange (antiCtCurrentRight f).g.nV).find?
      (fun v => (antiCtCurrentRight f).g.kind v == .target) = some 0 := by
    simp (config := {decide := true}) [List.finRange_succ, List.find?]
  have hcl := (cut_data_antiCtCurrent f).2.1
  have hM : ∀ μ μ' : Fin 6 → Fin 4,
      (-(photonSplit d k.projectorP k.q k.Q k.i).1) •
          chainMatTD (Term.base k R) H η d .metric [1, 5, 3] μ +
        (photonSplit d k.projectorP k.q k.Q k.i).2 •
          chainMatTD (Term.base k R) H η d .momenta [1, 5, 3] μ' =
      ((k.charge f : ℂ) ^ 2) • handbagMat k d ((Term.base k R).propMom 2 H.loops) := by
    intro μ μ'
    rw [chainMatTD_antiCtCurrentRight f k R H hH, chainMatTD_antiCtCurrentRight f k R H hH, handbagMat,
      smul_add, smul_smul, smul_smul, smul_smul, smul_smul, mul_comm ((k.charge f : ℂ) ^ 2),
      mul_comm ((k.charge f : ℂ) ^ 2)]
  simp only [preIntegrandD, Term.factorTerm_base, hkin, hk, Option.isSome_none, Bool.false_eq_true, ite_false,
    (openChain_antiCtCurrent f k hk Rother R).2, hfind, hcl, List.head?_cons, List.getLast?_cons_cons,
    List.getLast?_singleton, hM, pow_zero, mul_one]
  rw [← sum_antiCtCurrentRight f k hk R H.loops]
  rfl

set_option maxHeartbeats 1500000 in
/-- **[R.15a.3.p2m.h56] Pre-integrand of the left `ctQuark` handbag** [GE.E26] at regulated
direction `0`. -/
theorem preIntegrandD_antiCtQuarkLeft (f : Fin nf) (k : Kin nf) (hk : k.pdf = none)
    (R : MomentumRouting (antiCtQuarkLeft f)) (H : HardSplit (antiCtQuarkLeft f)) (hH : H.dir = 0)
    (η : ℝ) (d : ℂ) :
    preIntegrandD (Term.base k R) H η d =
      1 / ((Nat.factorial 4 : ℂ) * (Nat.factorial 8 : ℂ)) * (1 / (4 * Real.pi : ℂ)) *
        ∑ x : Fin 3 × Fin 4 × Fin 4,
          antiHandbagAmp k f ((Term.base k R).vertexMom 0 H.loops)
              (lcNeg ((Term.base k R).vertexMom 1 H.loops)) x *
            ((-((k.charge f : ℂ) ^ 2) * selfRatio true ((Term.base k R).propMom 3 H.loops) η) •
              handbagMat k d ((Term.base k R).propMom 2 H.loops))
              x.2.1 x.2.2 := by
  obtain ⟨Rother, _, _⟩ := routing_antiCtQuarkRight f
  have hkin : (Term.base k R).kin = k := rfl
  have hfind : (List.finRange (antiCtQuarkLeft f).g.nV).find?
      (fun v => (antiCtQuarkLeft f).g.kind v == .target) = some 0 := by
    simp (config := {decide := true}) [List.finRange_succ, List.find?]
  have hcl := (cut_data_antiCtQuark f).1
  have hM : ∀ μ μ' : Fin 8 → Fin 4,
      (-(photonSplit d k.projectorP k.q k.Q k.i).1) •
          chainMatTD (Term.base k R) H η d .metric [1, 5, 3, 7] μ +
        (photonSplit d k.projectorP k.q k.Q k.i).2 •
          chainMatTD (Term.base k R) H η d .momenta [1, 5, 3, 7] μ' =
      (-((k.charge f : ℂ) ^ 2) * selfRatio true ((Term.base k R).propMom 3 H.loops) η) •
        handbagMat k d ((Term.base k R).propMom 2 H.loops) := by
    intro μ μ'
    simp only [selfRatio]
    rw [chainMatTD_antiCtQuarkLeft f k R H hH, chainMatTD_antiCtQuarkLeft f k R H hH]
    set c : ℂ := -((k.charge f : ℂ) ^ 2) * ((LC.dot ((Term.base k R).propMom 3 H.loops) ((Term.base k R).propMom 3 H.loops) : ℝ) /
      Model.SM.feynmanDenom true (LC.dot ((Term.base k R).propMom 3 H.loops) ((Term.base k R).propMom 3 H.loops) : ℝ) η)
    rw [handbagMat,
      smul_add, smul_smul, smul_smul, smul_smul, smul_smul, mul_comm c, mul_comm c]
  simp only [preIntegrandD, Term.factorTerm_base, hkin, hk, Option.isSome_none, Bool.false_eq_true, ite_false,
    (openChain_antiCtQuark f k hk R Rother).1, hfind, hcl, List.head?_cons, List.getLast?_cons_cons,
    List.getLast?_singleton, hM, pow_zero, mul_one]
  rw [← sum_antiCtQuarkLeft f k hk R H.loops]
  rfl

set_option maxHeartbeats 1500000 in
/-- **[R.15a.3.p2m.h57] Pre-integrand of the right `ctQuark` handbag** [GE.E26] at regulated
direction `0`. -/
theorem preIntegrandD_antiCtQuarkRight (f : Fin nf) (k : Kin nf) (hk : k.pdf = none)
    (R : MomentumRouting (antiCtQuarkRight f)) (H : HardSplit (antiCtQuarkRight f)) (hH : H.dir = 0)
    (η : ℝ) (d : ℂ) :
    preIntegrandD (Term.base k R) H η d =
      1 / ((Nat.factorial 4 : ℂ) * (Nat.factorial 8 : ℂ)) * (1 / (4 * Real.pi : ℂ)) *
        ∑ x : Fin 3 × Fin 4 × Fin 4,
          antiHandbagAmp k f ((Term.base k R).vertexMom 0 H.loops)
              (lcNeg ((Term.base k R).vertexMom 1 H.loops)) x *
            ((-((k.charge f : ℂ) ^ 2) * selfRatio false ((Term.base k R).propMom 7 H.loops) η) •
              handbagMat k d ((Term.base k R).propMom 2 H.loops))
              x.2.1 x.2.2 := by
  obtain ⟨Rother, _, _⟩ := routing_antiCtQuarkLeft f
  have hkin : (Term.base k R).kin = k := rfl
  have hfind : (List.finRange (antiCtQuarkRight f).g.nV).find?
      (fun v => (antiCtQuarkRight f).g.kind v == .target) = some 0 := by
    simp (config := {decide := true}) [List.finRange_succ, List.find?]
  have hcl := (cut_data_antiCtQuark f).2.1
  have hM : ∀ μ μ' : Fin 8 → Fin 4,
      (-(photonSplit d k.projectorP k.q k.Q k.i).1) •
          chainMatTD (Term.base k R) H η d .metric [1, 7, 5, 3] μ +
        (photonSplit d k.projectorP k.q k.Q k.i).2 •
          chainMatTD (Term.base k R) H η d .momenta [1, 7, 5, 3] μ' =
      (-((k.charge f : ℂ) ^ 2) * selfRatio false ((Term.base k R).propMom 7 H.loops) η) •
        handbagMat k d ((Term.base k R).propMom 2 H.loops) := by
    intro μ μ'
    simp only [selfRatio]
    rw [chainMatTD_antiCtQuarkRight f k R H hH, chainMatTD_antiCtQuarkRight f k R H hH]
    set c : ℂ := -((k.charge f : ℂ) ^ 2) * ((LC.dot ((Term.base k R).propMom 7 H.loops) ((Term.base k R).propMom 7 H.loops) : ℝ) /
      Model.SM.feynmanDenom false (LC.dot ((Term.base k R).propMom 7 H.loops) ((Term.base k R).propMom 7 H.loops) : ℝ) η)
    rw [handbagMat,
      smul_add, smul_smul, smul_smul, smul_smul, smul_smul, mul_comm c, mul_comm c]
  simp only [preIntegrandD, Term.factorTerm_base, hkin, hk, Option.isSome_none, Bool.false_eq_true, ite_false,
    (openChain_antiCtQuark f k hk Rother R).2, hfind, hcl, List.head?_cons, List.getLast?_cons_cons,
    List.getLast?_singleton, hM, pow_zero, mul_one]
  rw [← sum_antiCtQuarkRight f k hk R H.loops]
  rfl

/-- **[R.15a.3.p2m.h60]** The fixed-regulator ratio for the left bare antiquark handbags. -/
theorem preIntegrandD_antiCtQuarkLeft_eq (f : Fin nf) (k : Kin nf) (hk : k.pdf = none)
    (R : MomentumRouting (antiCtQuarkLeft f)) (R' : MomentumRouting (antiCtCurrentLeft f))
    (H : HardSplit (antiCtQuarkLeft f)) (H' : HardSplit (antiCtCurrentLeft f)) (hH : H.dir = 0) (hH' : H'.dir = 0)
    (hm0 : (Term.base k R).vertexMom 0 H.loops = (Term.base k R').vertexMom 0 H'.loops)
    (hm1 : (Term.base k R).vertexMom 1 H.loops = (Term.base k R').vertexMom 1 H'.loops)
    (hcut : (Term.base k R).propMom 2 H.loops = (Term.base k R').propMom 2 H'.loops)
    (η : ℝ) (d : ℂ) :
    preIntegrandD (Term.base k R) H η d =
      (Nat.factorial 3 * Nat.factorial 6 : ℂ) / (Nat.factorial 4 * Nat.factorial 8) *
        (-selfRatio true ((Term.base k R).propMom 3 H.loops) η) *
          preIntegrandD (Term.base k R') H' η d := by
  rw [preIntegrandD_antiCtQuarkLeft f k hk R H hH, preIntegrandD_antiCtCurrentLeft f k hk R' H' hH', hm0, hm1, hcut]
  simp only [Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [Nat.factorial, Nat.succ_eq_add_one]
  push_cast
  ring

/-- **[R.15a.3.p2m.h61]** The fixed-regulator ratio for the right bare antiquark handbags. -/
theorem preIntegrandD_antiCtQuarkRight_eq (f : Fin nf) (k : Kin nf) (hk : k.pdf = none)
    (R : MomentumRouting (antiCtQuarkRight f)) (R' : MomentumRouting (antiCtCurrentRight f))
    (H : HardSplit (antiCtQuarkRight f)) (H' : HardSplit (antiCtCurrentRight f)) (hH : H.dir = 0) (hH' : H'.dir = 0)
    (hm0 : (Term.base k R).vertexMom 0 H.loops = (Term.base k R').vertexMom 0 H'.loops)
    (hm1 : (Term.base k R).vertexMom 1 H.loops = (Term.base k R').vertexMom 1 H'.loops)
    (hcut : (Term.base k R).propMom 2 H.loops = (Term.base k R').propMom 2 H'.loops)
    (η : ℝ) (d : ℂ) :
    preIntegrandD (Term.base k R) H η d =
      (Nat.factorial 3 * Nat.factorial 6 : ℂ) / (Nat.factorial 4 * Nat.factorial 8) *
        (-selfRatio false ((Term.base k R).propMom 7 H.loops) η) *
          preIntegrandD (Term.base k R') H' η d := by
  rw [preIntegrandD_antiCtQuarkRight f k hk R H hH, preIntegrandD_antiCtCurrentRight f k hk R' H' hH', hm0, hm1, hcut]
  simp only [Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [Nat.factorial, Nat.succ_eq_add_one]
  push_cast
  ring

end CtGraphs

end DISFact
