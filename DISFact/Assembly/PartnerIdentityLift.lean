import DISFact.Assembly.PartnerIdentityChain
import DISFact.Graphs.TreePdfCollins

/-!
# Lifting the chain identity to the pre-integrand ([R.15a.3.p2j], B61 step 2)

Colour factors [GE.E25] of the four counterterm handbags and the reduction of the index sum of the
pre-integrand [GE.E26] (for a chain matrix independent of the assignment) to the colour and Dirac
labels of the two target legs (precedent [GE.E33w.h24]).
-/

namespace DISFact

variable {nf : ℕ}

namespace CtGraphs

open DISFact.GE

/-- **[R.15a.3.p2j.h36] Target amplitude of a handbag** at the leg momenta `m0` (quark, left)
and `m1` (antiquark, right), Dirac labels `x.2.1`, `x.2.2` and the common colour `x.1`. -/
noncomputable def handbagAmp (k : Kin nf) (f : Fin nf) (m0 m1 : LC) (x : Fin 3 × Fin 4 × Fin 4) :
    ℂ :=
  k.T.amp [(.quark f, true), (.antiquark f, false)] ![m0, m1]
    (Fin.cons x.2.1 (Fin.cons x.2.2 finZeroElim)) (Fin.cons x.1 (Fin.cons x.1 finZeroElim))

/-- **[R.15a.3.p2j.h38] Fundamental colour label** of half-edge `h` under the assignment `σ`
([GE.E3a]). -/
def colAt {Γ : CutGraph nf} (σ : Assign Γ) (h : Fin Γ.g.nH) : Fin 3 :=
  col3 (Γ.g.field h) (σ h).2

/-- **[R.15a.3.p2j.h39]** The colour factor [GE.E25] of [R.15a.3.c1]: the `δ`s of its lines and
of its non-target vertices. -/
theorem colorFactorD_ctCurrentLeft (f : Fin nf) (k : Kin nf) (R : MomentumRouting (ctCurrentLeft f))
    (σ : Assign (ctCurrentLeft f)) :
    colorFactorD (Term.base k R) σ = if colAt σ 0 = colAt σ 3 ∧
        colAt σ 1 = colAt σ 4 ∧
        colAt σ 2 = colAt σ 5 ∧
        colAt σ 2 = colAt σ 3 ∧
        colAt σ 4 = colAt σ 5 then 1 else 0 := by
  simp (config := {decide := true}) [colorFactorD, Fin.prod_univ_succ, Finset.prod_filter,
    isPdfOp, findField, hList, List.finRange_succ, Term.base, slotHE, Model.SM.slotKinds,
    Model.SM.lineRule, slotField, Matrix.one_apply]
  have c0 : col3 (FieldKind.quark f) (σ 0).2 = colAt σ 0 := rfl
  have c1 : col3 (FieldKind.antiquark f) (σ 1).2 = colAt σ 1 := rfl
  have c2 : col3 (FieldKind.quark f) (σ 2).2 = colAt σ 2 := rfl
  have c3 : col3 (FieldKind.antiquark f) (σ 3).2 = colAt σ 3 := rfl
  have c4 : col3 (FieldKind.quark f) (σ 4).2 = colAt σ 4 := rfl
  have c5 : col3 (FieldKind.antiquark f) (σ 5).2 = colAt σ 5 := rfl
  simp only [c0, c1, c2, c3, c4, c5]
  split_ifs <;> grind

/-- **[R.15a.3.p2j.h40]** The colour factor [GE.E25] of [R.15a.3.c2]: the `δ`s of its lines and
of its non-target vertices. -/
theorem colorFactorD_ctCurrentRight (f : Fin nf) (k : Kin nf) (R : MomentumRouting (ctCurrentRight f))
    (σ : Assign (ctCurrentRight f)) :
    colorFactorD (Term.base k R) σ = if colAt σ 0 = colAt σ 3 ∧
        colAt σ 1 = colAt σ 4 ∧
        colAt σ 2 = colAt σ 5 ∧
        colAt σ 2 = colAt σ 3 ∧
        colAt σ 4 = colAt σ 5 then 1 else 0 := by
  simp (config := {decide := true}) [colorFactorD, Fin.prod_univ_succ, Finset.prod_filter,
    isPdfOp, findField, hList, List.finRange_succ, Term.base, slotHE, Model.SM.slotKinds,
    Model.SM.lineRule, slotField, Matrix.one_apply]
  have c0 : col3 (FieldKind.quark f) (σ 0).2 = colAt σ 0 := rfl
  have c1 : col3 (FieldKind.antiquark f) (σ 1).2 = colAt σ 1 := rfl
  have c2 : col3 (FieldKind.quark f) (σ 2).2 = colAt σ 2 := rfl
  have c3 : col3 (FieldKind.antiquark f) (σ 3).2 = colAt σ 3 := rfl
  have c4 : col3 (FieldKind.quark f) (σ 4).2 = colAt σ 4 := rfl
  have c5 : col3 (FieldKind.antiquark f) (σ 5).2 = colAt σ 5 := rfl
  simp only [c0, c1, c2, c3, c4, c5]
  split_ifs <;> grind

/-- **[R.15a.3.p2j.h41]** The colour factor [GE.E25] of [R.15a.3.c3]: the `δ`s of its lines and
of its non-target vertices. -/
theorem colorFactorD_ctQuarkLeft (f : Fin nf) (k : Kin nf) (R : MomentumRouting (ctQuarkLeft f))
    (σ : Assign (ctQuarkLeft f)) :
    colorFactorD (Term.base k R) σ = if colAt σ 0 = colAt σ 7 ∧
        colAt σ 1 = colAt σ 4 ∧
        colAt σ 2 = colAt σ 5 ∧
        colAt σ 3 = colAt σ 6 ∧
        colAt σ 2 = colAt σ 3 ∧
        colAt σ 4 = colAt σ 5 ∧
        colAt σ 6 = colAt σ 7 then 1 else 0 := by
  simp (config := {decide := true}) [colorFactorD, Fin.prod_univ_succ, Finset.prod_filter,
    isPdfOp, findField, hList, List.finRange_succ, Term.base, slotHE, Model.SM.slotKinds,
    Model.SM.lineRule, slotField, Matrix.one_apply]
  have c0 : col3 (FieldKind.quark f) (σ 0).2 = colAt σ 0 := rfl
  have c1 : col3 (FieldKind.antiquark f) (σ 1).2 = colAt σ 1 := rfl
  have c2 : col3 (FieldKind.quark f) (σ 2).2 = colAt σ 2 := rfl
  have c3 : col3 (FieldKind.antiquark f) (σ 3).2 = colAt σ 3 := rfl
  have c4 : col3 (FieldKind.quark f) (σ 4).2 = colAt σ 4 := rfl
  have c5 : col3 (FieldKind.antiquark f) (σ 5).2 = colAt σ 5 := rfl
  have c6 : col3 (FieldKind.quark f) (σ 6).2 = colAt σ 6 := rfl
  have c7 : col3 (FieldKind.antiquark f) (σ 7).2 = colAt σ 7 := rfl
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

/-- **[R.15a.3.p2j.h42]** The colour factor [GE.E25] of [R.15a.3.c4]: the `δ`s of its lines and
of its non-target vertices. -/
theorem colorFactorD_ctQuarkRight (f : Fin nf) (k : Kin nf) (R : MomentumRouting (ctQuarkRight f))
    (σ : Assign (ctQuarkRight f)) :
    colorFactorD (Term.base k R) σ = if colAt σ 0 = colAt σ 3 ∧
        colAt σ 1 = colAt σ 6 ∧
        colAt σ 2 = colAt σ 5 ∧
        colAt σ 4 = colAt σ 7 ∧
        colAt σ 2 = colAt σ 3 ∧
        colAt σ 4 = colAt σ 5 ∧
        colAt σ 6 = colAt σ 7 then 1 else 0 := by
  simp (config := {decide := true}) [colorFactorD, Fin.prod_univ_succ, Finset.prod_filter,
    isPdfOp, findField, hList, List.finRange_succ, Term.base, slotHE, Model.SM.slotKinds,
    Model.SM.lineRule, slotField, Matrix.one_apply]
  have c0 : col3 (FieldKind.quark f) (σ 0).2 = colAt σ 0 := rfl
  have c1 : col3 (FieldKind.antiquark f) (σ 1).2 = colAt σ 1 := rfl
  have c2 : col3 (FieldKind.quark f) (σ 2).2 = colAt σ 2 := rfl
  have c3 : col3 (FieldKind.antiquark f) (σ 3).2 = colAt σ 3 := rfl
  have c4 : col3 (FieldKind.quark f) (σ 4).2 = colAt σ 4 := rfl
  have c5 : col3 (FieldKind.antiquark f) (σ 5).2 = colAt σ 5 := rfl
  have c6 : col3 (FieldKind.quark f) (σ 6).2 = colAt σ 6 := rfl
  have c7 : col3 (FieldKind.antiquark f) (σ 7).2 = colAt σ 7 := rfl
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
/-- **[R.15a.3.p2j.h43] Index sum of the left `ctCurrent` handbag** ([GE.E26], precedent
[GE.E33w.h24]): for a matrix `N` independent of the assignment, the sum over the assignments with
spin labels only at the target reduces to colour and Dirac labels of the target legs. -/
theorem sum_ctCurrentLeft (f : Fin nf) (k : Kin nf) (hk : k.pdf = none)
    (R : MomentumRouting (ctCurrentLeft f)) (L : FullLoop (ctCurrentLeft f))
    (N : Matrix (Fin 4) (Fin 4) ℂ) :
    ∑ σ ∈ Finset.univ.filter (fun σ : Assign (ctCurrentLeft f) => tgtSpinOnly σ),
      colorFactorD (Term.base k R) σ * targetFactor (Term.base k R) σ L 0 *
        N (spin4 ((ctCurrentLeft f).g.field 1) (σ 1).1)
          (spin4 ((ctCurrentLeft f).g.field 0) (σ 0).1) =
      ∑ x : Fin 3 × Fin 4 × Fin 4,
        handbagAmp k f ((Term.base k R).vertexMom 0 L) (lcNeg ((Term.base k R).vertexMom 1 L)) x *
          N x.2.2 x.2.1 := by
  let φ : Fin 3 × Fin 4 × Fin 4 → Assign (ctCurrentLeft f) := fun x h =>
    treeIdx ((ctCurrentLeft f).g.field h) (![x.2.1, x.2.2, 0, 0, 0, 0] h) x.1
  symm
  have hval : ∀ x, handbagAmp k f ((Term.base k R).vertexMom 0 L)
      (lcNeg ((Term.base k R).vertexMom 1 L)) x * N x.2.2 x.2.1 =
      colorFactorD (Term.base k R) (φ x) * targetFactor (Term.base k R) (φ x) L 0 *
        N (spin4 ((ctCurrentLeft f).g.field 1) (φ x 1).1)
          (spin4 ((ctCurrentLeft f).g.field 0) (φ x 0).1) := by
    intro x
    have h1 : colorFactorD (Term.base k R) (φ x) = 1 :=
      (colorFactorD_ctCurrentLeft f k R (φ x)).trans (ite_eq_left ⟨rfl, rfl, rfl, rfl, rfl⟩)
    have h2 : targetFactor (Term.base k R) (φ x) L 0 = handbagAmp k f
        ((Term.base k R).vertexMom 0 L) (lcNeg ((Term.base k R).vertexMom 1 L)) x := by
      have he : targetFactorEdges (Term.base k R) 0 = [0, 1] := by
        simp (config := {decide := true}) [targetFactorEdges, hList, List.finRange_succ,
          Term.base, hk] <;> rfl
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
    rw [colorFactorD_ctCurrentLeft] at hcf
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
/-- **[R.15a.3.p2j.h44] Index sum of [R.15a.3.c2]** ([GE.E26], precedent
[GE.E33w.h24]): for a matrix `N` independent of the assignment, the sum over the assignments with
spin labels only at the target reduces to colour and Dirac labels of the target legs. -/
theorem sum_ctCurrentRight (f : Fin nf) (k : Kin nf) (hk : k.pdf = none)
    (R : MomentumRouting (ctCurrentRight f)) (L : FullLoop (ctCurrentRight f))
    (N : Matrix (Fin 4) (Fin 4) ℂ) :
    ∑ σ ∈ Finset.univ.filter (fun σ : Assign (ctCurrentRight f) => tgtSpinOnly σ),
      colorFactorD (Term.base k R) σ * targetFactor (Term.base k R) σ L 0 *
        N (spin4 ((ctCurrentRight f).g.field 1) (σ 1).1)
          (spin4 ((ctCurrentRight f).g.field 0) (σ 0).1) =
      ∑ x : Fin 3 × Fin 4 × Fin 4,
        handbagAmp k f ((Term.base k R).vertexMom 0 L) (lcNeg ((Term.base k R).vertexMom 1 L)) x *
          N x.2.2 x.2.1 := by
  let φ : Fin 3 × Fin 4 × Fin 4 → Assign (ctCurrentRight f) := fun x h =>
    treeIdx ((ctCurrentRight f).g.field h) (![x.2.1, x.2.2, 0, 0, 0, 0] h) x.1
  symm
  have hval : ∀ x, handbagAmp k f ((Term.base k R).vertexMom 0 L)
      (lcNeg ((Term.base k R).vertexMom 1 L)) x * N x.2.2 x.2.1 =
      colorFactorD (Term.base k R) (φ x) * targetFactor (Term.base k R) (φ x) L 0 *
        N (spin4 ((ctCurrentRight f).g.field 1) (φ x 1).1)
          (spin4 ((ctCurrentRight f).g.field 0) (φ x 0).1) := by
    intro x
    have h1 : colorFactorD (Term.base k R) (φ x) = 1 :=
      (colorFactorD_ctCurrentRight f k R (φ x)).trans (ite_eq_left ⟨rfl, rfl, rfl, rfl, rfl⟩)
    have h2 : targetFactor (Term.base k R) (φ x) L 0 = handbagAmp k f
        ((Term.base k R).vertexMom 0 L) (lcNeg ((Term.base k R).vertexMom 1 L)) x := by
      have he : targetFactorEdges (Term.base k R) 0 = [0, 1] := by
        simp (config := {decide := true}) [targetFactorEdges, hList, List.finRange_succ,
          Term.base, hk] <;> rfl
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
    rw [colorFactorD_ctCurrentRight] at hcf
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
/-- **[R.15a.3.p2j.h45] Index sum of [R.15a.3.c3]** ([GE.E26], precedent
[GE.E33w.h24]): for a matrix `N` independent of the assignment, the sum over the assignments with
spin labels only at the target reduces to colour and Dirac labels of the target legs. -/
theorem sum_ctQuarkLeft (f : Fin nf) (k : Kin nf) (hk : k.pdf = none)
    (R : MomentumRouting (ctQuarkLeft f)) (L : FullLoop (ctQuarkLeft f))
    (N : Matrix (Fin 4) (Fin 4) ℂ) :
    ∑ σ ∈ Finset.univ.filter (fun σ : Assign (ctQuarkLeft f) => tgtSpinOnly σ),
      colorFactorD (Term.base k R) σ * targetFactor (Term.base k R) σ L 0 *
        N (spin4 ((ctQuarkLeft f).g.field 1) (σ 1).1)
          (spin4 ((ctQuarkLeft f).g.field 0) (σ 0).1) =
      ∑ x : Fin 3 × Fin 4 × Fin 4,
        handbagAmp k f ((Term.base k R).vertexMom 0 L) (lcNeg ((Term.base k R).vertexMom 1 L)) x *
          N x.2.2 x.2.1 := by
  let φ : Fin 3 × Fin 4 × Fin 4 → Assign (ctQuarkLeft f) := fun x h =>
    treeIdx ((ctQuarkLeft f).g.field h) (![x.2.1, x.2.2, 0, 0, 0, 0, 0, 0] h) x.1
  symm
  have hval : ∀ x, handbagAmp k f ((Term.base k R).vertexMom 0 L)
      (lcNeg ((Term.base k R).vertexMom 1 L)) x * N x.2.2 x.2.1 =
      colorFactorD (Term.base k R) (φ x) * targetFactor (Term.base k R) (φ x) L 0 *
        N (spin4 ((ctQuarkLeft f).g.field 1) (φ x 1).1)
          (spin4 ((ctQuarkLeft f).g.field 0) (φ x 0).1) := by
    intro x
    have h1 : colorFactorD (Term.base k R) (φ x) = 1 :=
      (colorFactorD_ctQuarkLeft f k R (φ x)).trans (ite_eq_left ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
    have h2 : targetFactor (Term.base k R) (φ x) L 0 = handbagAmp k f
        ((Term.base k R).vertexMom 0 L) (lcNeg ((Term.base k R).vertexMom 1 L)) x := by
      have he : targetFactorEdges (Term.base k R) 0 = [0, 1] := by
        simp (config := {decide := true}) [targetFactorEdges, hList, List.finRange_succ,
          Term.base, hk] <;> rfl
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
    rw [colorFactorD_ctQuarkLeft] at hcf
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
/-- **[R.15a.3.p2j.h46] Index sum of [R.15a.3.c4]** ([GE.E26], precedent
[GE.E33w.h24]): for a matrix `N` independent of the assignment, the sum over the assignments with
spin labels only at the target reduces to colour and Dirac labels of the target legs. -/
theorem sum_ctQuarkRight (f : Fin nf) (k : Kin nf) (hk : k.pdf = none)
    (R : MomentumRouting (ctQuarkRight f)) (L : FullLoop (ctQuarkRight f))
    (N : Matrix (Fin 4) (Fin 4) ℂ) :
    ∑ σ ∈ Finset.univ.filter (fun σ : Assign (ctQuarkRight f) => tgtSpinOnly σ),
      colorFactorD (Term.base k R) σ * targetFactor (Term.base k R) σ L 0 *
        N (spin4 ((ctQuarkRight f).g.field 1) (σ 1).1)
          (spin4 ((ctQuarkRight f).g.field 0) (σ 0).1) =
      ∑ x : Fin 3 × Fin 4 × Fin 4,
        handbagAmp k f ((Term.base k R).vertexMom 0 L) (lcNeg ((Term.base k R).vertexMom 1 L)) x *
          N x.2.2 x.2.1 := by
  let φ : Fin 3 × Fin 4 × Fin 4 → Assign (ctQuarkRight f) := fun x h =>
    treeIdx ((ctQuarkRight f).g.field h) (![x.2.1, x.2.2, 0, 0, 0, 0, 0, 0] h) x.1
  symm
  have hval : ∀ x, handbagAmp k f ((Term.base k R).vertexMom 0 L)
      (lcNeg ((Term.base k R).vertexMom 1 L)) x * N x.2.2 x.2.1 =
      colorFactorD (Term.base k R) (φ x) * targetFactor (Term.base k R) (φ x) L 0 *
        N (spin4 ((ctQuarkRight f).g.field 1) (φ x 1).1)
          (spin4 ((ctQuarkRight f).g.field 0) (φ x 0).1) := by
    intro x
    have h1 : colorFactorD (Term.base k R) (φ x) = 1 :=
      (colorFactorD_ctQuarkRight f k R (φ x)).trans (ite_eq_left ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
    have h2 : targetFactor (Term.base k R) (φ x) L 0 = handbagAmp k f
        ((Term.base k R).vertexMom 0 L) (lcNeg ((Term.base k R).vertexMom 1 L)) x := by
      have he : targetFactorEdges (Term.base k R) 0 = [0, 1] := by
        simp (config := {decide := true}) [targetFactorEdges, hList, List.finRange_succ,
          Term.base, hk] <;> rfl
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
    rw [colorFactorD_ctQuarkRight] at hcf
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

/-- **[R.15a.3.p2j.h47] Projected Born matrix of a handbag** [GE.E23b]: the photon split of
[GE.E26] applied to the photon matrices [R.15a.3.p2j.h22] of the cut momentum `v`. -/
noncomputable def handbagMat (k : Kin nf) (d : ℂ) (v : LC) : Matrix (Fin 4) (Fin 4) ℂ :=
  (-(photonSplit d k.projectorP k.q k.Q k.i).1) • photonChainMat d (cvec k.projectorP) (cvec v) .metric +
    (photonSplit d k.projectorP k.q k.Q k.i).2 • photonChainMat d (cvec k.projectorP) (cvec v) .momenta

/-- **[GE.E14m.h2]** Kinematics of the factor term obtained by the on-shell projection. -/
abbrev factorKin (k : Kin nf) : Kin nf :=
  { k with leadingPower := k.leadingPower || true }

/-- **[R.15a.3.p2j.h52] The ratio `k²/(k² ± iη)`** of the `ctQuark` vertex and propagator
([R.15a.3.p1]; `b` the side of the propagator, `Model.SM.feynmanDenom`). -/
noncomputable def selfRatio (b : Bool) (v : LC) (η : ℝ) : ℂ :=
  (LC.dot v v : ℝ) / Model.SM.feynmanDenom b (LC.dot v v : ℝ) η

/-- **[R.15a.3.p2j.h48] Pre-integrand of the left `ctCurrent` handbag** [GE.E26] at regulated
direction `0`. -/
theorem preIntegrandD_ctCurrentLeft (f : Fin nf) (k : Kin nf) (hk : k.pdf = none)
    (R : MomentumRouting (ctCurrentLeft f)) (H : HardSplit (ctCurrentLeft f)) (hH : H.dir = 0)
    (η : ℝ) (d : ℂ) :
    preIntegrandD (Term.base k R) H η d =
      1 / ((Nat.factorial 3 : ℂ) * (Nat.factorial 6 : ℂ)) * (1 / (4 * Real.pi : ℂ)) *
        ∑ x : Fin 3 × Fin 4 × Fin 4,
          handbagAmp k f ((Term.base k R).vertexMom 0 H.loops)
              (lcNeg ((Term.base k R).vertexMom 1 H.loops)) x *
            (((k.charge f : ℂ) ^ 2) • handbagMat k d ((Term.base k R).propMom 2 H.loops))
              x.2.2 x.2.1 := by
  have hkin : (Term.base k R).kin = k := rfl
  have hfind : (List.finRange (ctCurrentLeft f).g.nV).find?
      (fun v => (ctCurrentLeft f).g.kind v == .target) = some 0 := by
    simp (config := {decide := true}) [List.finRange_succ, List.find?]
  have hcl : closedFermionLoops (Γ := ctCurrentLeft f) = 0 := by
    refine closedFermionLoops_of_uncut (a := false) rfl ?_
    simp (config := {decide := true}) [uncutFermionLoops, walkQuark, nextQuark, findField, hList,
      List.finRange_succ, Canon.isCut]
  have hM : ∀ μ μ' : Fin 6 → Fin 4,
      (-(photonSplit d k.projectorP k.q k.Q k.i).1) •
          chainMatTD (Term.base k R) H η d .metric [0, 2, 4] μ +
        (photonSplit d k.projectorP k.q k.Q k.i).2 •
          chainMatTD (Term.base k R) H η d .momenta [0, 2, 4] μ' =
      ((k.charge f : ℂ) ^ 2) • handbagMat k d ((Term.base k R).propMom 2 H.loops) := by
    intro μ μ'
    rw [chainMatTD_ctCurrentLeft f k R H hH, chainMatTD_ctCurrentLeft f k R H hH, handbagMat,
      smul_add, smul_smul, smul_smul, smul_smul, smul_smul, mul_comm ((k.charge f : ℂ) ^ 2),
      mul_comm ((k.charge f : ℂ) ^ 2)]
  simp only [preIntegrandD, Term.factorTerm_base, hkin, hk, Option.isSome_none, Bool.false_eq_true, ite_false,
    openChain_ctCurrentLeft f k hk R, hfind, hcl, List.head?_cons, List.getLast?_cons_cons,
    List.getLast?_singleton, hM, pow_zero, mul_one]
  rw [← sum_ctCurrentLeft f k hk R H.loops]
  rfl

/-- **[R.15a.3.p2j.h49] Pre-integrand of the right `ctCurrent` handbag** [GE.E26] at regulated
direction `0`. -/
theorem preIntegrandD_ctCurrentRight (f : Fin nf) (k : Kin nf) (hk : k.pdf = none)
    (R : MomentumRouting (ctCurrentRight f)) (H : HardSplit (ctCurrentRight f)) (hH : H.dir = 0)
    (η : ℝ) (d : ℂ) :
    preIntegrandD (Term.base k R) H η d =
      1 / ((Nat.factorial 3 : ℂ) * (Nat.factorial 6 : ℂ)) * (1 / (4 * Real.pi : ℂ)) *
        ∑ x : Fin 3 × Fin 4 × Fin 4,
          handbagAmp k f ((Term.base k R).vertexMom 0 H.loops)
              (lcNeg ((Term.base k R).vertexMom 1 H.loops)) x *
            (((k.charge f : ℂ) ^ 2) • handbagMat k d ((Term.base k R).propMom 2 H.loops))
              x.2.2 x.2.1 := by
  have hkin : (Term.base k R).kin = k := rfl
  have hfind : (List.finRange (ctCurrentRight f).g.nV).find?
      (fun v => (ctCurrentRight f).g.kind v == .target) = some 0 := by
    simp (config := {decide := true}) [List.finRange_succ, List.find?]
  have hcl : closedFermionLoops (Γ := ctCurrentRight f) = 0 := by
    refine closedFermionLoops_of_uncut (a := false) rfl ?_
    simp (config := {decide := true}) [uncutFermionLoops, walkQuark, nextQuark, findField, hList,
      List.finRange_succ, Canon.isCut]
  have hM : ∀ μ μ' : Fin 6 → Fin 4,
      (-(photonSplit d k.projectorP k.q k.Q k.i).1) •
          chainMatTD (Term.base k R) H η d .metric [0, 2, 4] μ +
        (photonSplit d k.projectorP k.q k.Q k.i).2 •
          chainMatTD (Term.base k R) H η d .momenta [0, 2, 4] μ' =
      ((k.charge f : ℂ) ^ 2) • handbagMat k d ((Term.base k R).propMom 2 H.loops) := by
    intro μ μ'
    rw [chainMatTD_ctCurrentRight f k R H hH, chainMatTD_ctCurrentRight f k R H hH, handbagMat,
      smul_add, smul_smul, smul_smul, smul_smul, smul_smul, mul_comm ((k.charge f : ℂ) ^ 2),
      mul_comm ((k.charge f : ℂ) ^ 2)]
  simp only [preIntegrandD, Term.factorTerm_base, hkin, hk, Option.isSome_none, Bool.false_eq_true, ite_false,
    openChain_ctCurrentRight f k hk R, hfind, hcl, List.head?_cons, List.getLast?_cons_cons,
    List.getLast?_singleton, hM, pow_zero, mul_one]
  rw [← sum_ctCurrentRight f k hk R H.loops]
  rfl

/-- **[R.15a.3.p2j.h50] Pre-integrand of the left `ctQuark` handbag** [GE.E26] at regulated
direction `0`. -/
theorem preIntegrandD_ctQuarkLeft (f : Fin nf) (k : Kin nf) (hk : k.pdf = none)
    (R : MomentumRouting (ctQuarkLeft f)) (H : HardSplit (ctQuarkLeft f)) (hH : H.dir = 0)
    (η : ℝ) (d : ℂ) :
    preIntegrandD (Term.base k R) H η d =
      1 / ((Nat.factorial 4 : ℂ) * (Nat.factorial 8 : ℂ)) * (1 / (4 * Real.pi : ℂ)) *
        ∑ x : Fin 3 × Fin 4 × Fin 4,
          handbagAmp k f ((Term.base k R).vertexMom 0 H.loops)
              (lcNeg ((Term.base k R).vertexMom 1 H.loops)) x *
            ((-((k.charge f : ℂ) ^ 2) * selfRatio true ((Term.base k R).propMom 6 H.loops) η) •
              handbagMat k d ((Term.base k R).propMom 2 H.loops))
              x.2.2 x.2.1 := by
  have hkin : (Term.base k R).kin = k := rfl
  have hfind : (List.finRange (ctQuarkLeft f).g.nV).find?
      (fun v => (ctQuarkLeft f).g.kind v == .target) = some 0 := by
    simp (config := {decide := true}) [List.finRange_succ, List.find?]
  have hcl : closedFermionLoops (Γ := ctQuarkLeft f) = 0 := by
    refine closedFermionLoops_of_uncut (a := false) rfl ?_
    simp (config := {decide := true}) [uncutFermionLoops, walkQuark, nextQuark, findField, hList,
      List.finRange_succ, Canon.isCut]
  have hM : ∀ μ μ' : Fin 8 → Fin 4,
      (-(photonSplit d k.projectorP k.q k.Q k.i).1) •
          chainMatTD (Term.base k R) H η d .metric [0, 6, 2, 4] μ +
        (photonSplit d k.projectorP k.q k.Q k.i).2 •
          chainMatTD (Term.base k R) H η d .momenta [0, 6, 2, 4] μ' =
      (-((k.charge f : ℂ) ^ 2) * selfRatio true ((Term.base k R).propMom 6 H.loops) η) •
        handbagMat k d ((Term.base k R).propMom 2 H.loops) := by
    intro μ μ'
    simp only [selfRatio]
    rw [chainMatTD_ctQuarkLeft f k R H hH, chainMatTD_ctQuarkLeft f k R H hH]
    set c : ℂ := -((k.charge f : ℂ) ^ 2) * ((LC.dot ((Term.base k R).propMom 6 H.loops) ((Term.base k R).propMom 6 H.loops) : ℝ) /
      Model.SM.feynmanDenom true (LC.dot ((Term.base k R).propMom 6 H.loops) ((Term.base k R).propMom 6 H.loops) : ℝ) η)
    rw [handbagMat,
      smul_add, smul_smul, smul_smul, smul_smul, smul_smul, mul_comm c, mul_comm c]
  simp only [preIntegrandD, Term.factorTerm_base, hkin, hk, Option.isSome_none, Bool.false_eq_true, ite_false,
    openChain_ctQuarkLeft f k hk R, hfind, hcl, List.head?_cons, List.getLast?_cons_cons,
    List.getLast?_singleton, hM, pow_zero, mul_one]
  rw [← sum_ctQuarkLeft f k hk R H.loops]
  rfl

/-- **[R.15a.3.p2j.h51] Pre-integrand of the right `ctQuark` handbag** [GE.E26] at regulated
direction `0`. -/
theorem preIntegrandD_ctQuarkRight (f : Fin nf) (k : Kin nf) (hk : k.pdf = none)
    (R : MomentumRouting (ctQuarkRight f)) (H : HardSplit (ctQuarkRight f)) (hH : H.dir = 0)
    (η : ℝ) (d : ℂ) :
    preIntegrandD (Term.base k R) H η d =
      1 / ((Nat.factorial 4 : ℂ) * (Nat.factorial 8 : ℂ)) * (1 / (4 * Real.pi : ℂ)) *
        ∑ x : Fin 3 × Fin 4 × Fin 4,
          handbagAmp k f ((Term.base k R).vertexMom 0 H.loops)
              (lcNeg ((Term.base k R).vertexMom 1 H.loops)) x *
            ((-((k.charge f : ℂ) ^ 2) * selfRatio false ((Term.base k R).propMom 4 H.loops) η) •
              handbagMat k d ((Term.base k R).propMom 2 H.loops))
              x.2.2 x.2.1 := by
  have hkin : (Term.base k R).kin = k := rfl
  have hfind : (List.finRange (ctQuarkRight f).g.nV).find?
      (fun v => (ctQuarkRight f).g.kind v == .target) = some 0 := by
    simp (config := {decide := true}) [List.finRange_succ, List.find?]
  have hcl : closedFermionLoops (Γ := ctQuarkRight f) = 0 := by
    refine closedFermionLoops_of_uncut (a := false) rfl ?_
    simp (config := {decide := true}) [uncutFermionLoops, walkQuark, nextQuark, findField, hList,
      List.finRange_succ, Canon.isCut]
  have hM : ∀ μ μ' : Fin 8 → Fin 4,
      (-(photonSplit d k.projectorP k.q k.Q k.i).1) •
          chainMatTD (Term.base k R) H η d .metric [0, 2, 4, 6] μ +
        (photonSplit d k.projectorP k.q k.Q k.i).2 •
          chainMatTD (Term.base k R) H η d .momenta [0, 2, 4, 6] μ' =
      (-((k.charge f : ℂ) ^ 2) * selfRatio false ((Term.base k R).propMom 4 H.loops) η) •
        handbagMat k d ((Term.base k R).propMom 2 H.loops) := by
    intro μ μ'
    simp only [selfRatio]
    rw [chainMatTD_ctQuarkRight f k R H hH, chainMatTD_ctQuarkRight f k R H hH]
    set c : ℂ := -((k.charge f : ℂ) ^ 2) * ((LC.dot ((Term.base k R).propMom 4 H.loops) ((Term.base k R).propMom 4 H.loops) : ℝ) /
      Model.SM.feynmanDenom false (LC.dot ((Term.base k R).propMom 4 H.loops) ((Term.base k R).propMom 4 H.loops) : ℝ) η)
    rw [handbagMat,
      smul_add, smul_smul, smul_smul, smul_smul, smul_smul, mul_comm c, mul_comm c]
  simp only [preIntegrandD, Term.factorTerm_base, hkin, hk, Option.isSome_none, Bool.false_eq_true, ite_false,
    openChain_ctQuarkRight f k hk R, hfind, hcl, List.head?_cons, List.getLast?_cons_cons,
    List.getLast?_singleton, hM, pow_zero, mul_one]
  rw [← sum_ctQuarkRight f k hk R H.loops]
  rfl

/-- **[R.15a.3.p2j.h53] The fixed-`η` pre-integrand identity, left side** (B61 step 2): at
regulated direction `0`, if the target legs and the cut lines of the two left handbags carry the
same momenta, the pre-integrand [GE.E26] of the `ctQuark` handbag is `−k²/(k² + iη)` times that
of its `ctCurrent` partner, up to the ratio of the labelling factors. -/
theorem preIntegrandD_ctQuarkLeft_eq (f : Fin nf) (k : Kin nf) (hk : k.pdf = none)
    (R : MomentumRouting (ctQuarkLeft f)) (R' : MomentumRouting (ctCurrentLeft f))
    (H : HardSplit (ctQuarkLeft f)) (H' : HardSplit (ctCurrentLeft f)) (hH : H.dir = 0) (hH' : H'.dir = 0)
    (hm0 : (Term.base k R).vertexMom 0 H.loops = (Term.base k R').vertexMom 0 H'.loops)
    (hm1 : (Term.base k R).vertexMom 1 H.loops = (Term.base k R').vertexMom 1 H'.loops)
    (hcut : (Term.base k R).propMom 2 H.loops = (Term.base k R').propMom 2 H'.loops)
    (η : ℝ) (d : ℂ) :
    preIntegrandD (Term.base k R) H η d =
      (Nat.factorial 3 * Nat.factorial 6 : ℂ) / (Nat.factorial 4 * Nat.factorial 8) *
        (-selfRatio true ((Term.base k R).propMom 6 H.loops) η) *
          preIntegrandD (Term.base k R') H' η d := by
  rw [preIntegrandD_ctQuarkLeft f k hk R H hH, preIntegrandD_ctCurrentLeft f k hk R' H' hH', hm0, hm1, hcut]
  simp only [Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [Nat.factorial, Nat.succ_eq_add_one]
  push_cast
  ring

/-- **[R.15a.3.p2j.h54] The fixed-`η` pre-integrand identity, right side** (B61 step 2): at
regulated direction `0`, if the target legs and the cut lines of the two right handbags carry the
same momenta, the pre-integrand [GE.E26] of the `ctQuark` handbag is `−k²/(k² − iη)` times that
of its `ctCurrent` partner, up to the ratio of the labelling factors. -/
theorem preIntegrandD_ctQuarkRight_eq (f : Fin nf) (k : Kin nf) (hk : k.pdf = none)
    (R : MomentumRouting (ctQuarkRight f)) (R' : MomentumRouting (ctCurrentRight f))
    (H : HardSplit (ctQuarkRight f)) (H' : HardSplit (ctCurrentRight f)) (hH : H.dir = 0) (hH' : H'.dir = 0)
    (hm0 : (Term.base k R).vertexMom 0 H.loops = (Term.base k R').vertexMom 0 H'.loops)
    (hm1 : (Term.base k R).vertexMom 1 H.loops = (Term.base k R').vertexMom 1 H'.loops)
    (hcut : (Term.base k R).propMom 2 H.loops = (Term.base k R').propMom 2 H'.loops)
    (η : ℝ) (d : ℂ) :
    preIntegrandD (Term.base k R) H η d =
      (Nat.factorial 3 * Nat.factorial 6 : ℂ) / (Nat.factorial 4 * Nat.factorial 8) *
        (-selfRatio false ((Term.base k R).propMom 4 H.loops) η) *
          preIntegrandD (Term.base k R') H' η d := by
  rw [preIntegrandD_ctQuarkRight f k hk R H hH, preIntegrandD_ctCurrentRight f k hk R' H' hH', hm0, hm1, hcut]
  simp only [Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [Nat.factorial, Nat.succ_eq_add_one]
  push_cast
  ring

end CtGraphs

end DISFact
