import DISFact.Assembly.UVCatEarsN1TreeAssign
import DISFact.Assembly.UVCtCurrentBorn

/-!
# [R.15a.3.p2.v192]–[R.15a.3.p2.v195] The label sum of `vertexLeft` is `C_F` times that of the handbag (B62 V11)

As [R.15a.3.E.h2n12a]–[R.15a.3.E.h2n12g], with the Born handbag in the place of tree cut 1.
-/

namespace DISFact.CtGraphs

open DISFact.GE

variable {nf : ℕ}

/-- **[R.15a.3.p2.v192a]** Extension of a handbag assignment to `vertexLeft` (legs `2, 4, 5` of the handbag are
`7, 10, 11`). -/
def vLExt (f : Fin nf) (τ : Assign (handbag f)) (a5 : HIdx (vertexLeft f) 5) (a6 : HIdx (vertexLeft f) 6)
    (a2 : HIdx (vertexLeft f) 2) (a4 : HIdx (vertexLeft f) 4) (a8 : HIdx (vertexLeft f) 8)
    (a9 : HIdx (vertexLeft f) 9) : Assign (vertexLeft f) := fun h =>
  match h with
  | ⟨0, _⟩ => τ 0 | ⟨1, _⟩ => τ 1 | ⟨2, _⟩ => a2 | ⟨3, _⟩ => τ 3
  | ⟨4, _⟩ => a4 | ⟨5, _⟩ => a5 | ⟨6, _⟩ => a6 | ⟨7, _⟩ => τ 2
  | ⟨8, _⟩ => a8 | ⟨9, _⟩ => a9 | ⟨10, _⟩ => τ 4 | ⟨11, _⟩ => τ 5
  | ⟨n + 12, hn⟩ => absurd hn (by simp)

/-- **[R.15a.3.p2.v192a]** Restriction to the handbag. -/
def vLRes (f : Fin nf) (σ : Assign (vertexLeft f)) : Assign (handbag f) := fun h =>
  match h with
  | ⟨0, _⟩ => σ 0 | ⟨1, _⟩ => σ 1 | ⟨2, _⟩ => σ 7 | ⟨3, _⟩ => σ 3 | ⟨4, _⟩ => σ 10 | ⟨5, _⟩ => σ 11
  | ⟨n + 6, hn⟩ => absurd hn (by simp)

/-- **[R.15a.3.p2.v192a]** Assignments of `vertexLeft` = handbag assignments × inner labels. -/
def vLEquiv (f : Fin nf) : Assign (handbag f) × (HIdx (vertexLeft f) 5 × HIdx (vertexLeft f) 6 ×
    HIdx (vertexLeft f) 2 × HIdx (vertexLeft f) 4 × HIdx (vertexLeft f) 8 × HIdx (vertexLeft f) 9) ≃
      Assign (vertexLeft f) where
  toFun p := vLExt f p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2
  invFun σ := (vLRes f σ, σ 5, σ 6, σ 2, σ 4, σ 8, σ 9)
  left_inv := by
    rintro ⟨τ, a⟩
    refine Prod.ext (funext fun h => ?_) rfl
    fin_cases h <;> rfl
  right_inv σ := by
    funext h
    fin_cases h <;> rfl

/-- **[R.15a.3.p2.v192b]** The target-spin filter on an extension. -/
theorem tgtSpinOnly_vLExt (f : Fin nf) (τ : Assign (handbag f)) (a5 : HIdx (vertexLeft f) 5)
    (a6 : HIdx (vertexLeft f) 6) (a2 : HIdx (vertexLeft f) 2) (a4 : HIdx (vertexLeft f) 4)
    (a8 : HIdx (vertexLeft f) 8) (a9 : HIdx (vertexLeft f) 9) :
    tgtSpinOnly (vLExt f τ a5 a6 a2 a4 a8 a9) ↔ tgtSpinOnly τ ∧
      (spin4 (.quark f) a5.1 = 0 ∧ spin4 (.antiquark f) a6.1 = 0 ∧ spin4 (.quark f) a2.1 = 0 ∧
      spin4 (.gluon : FieldKind nf) a4.1 = 0 ∧ spin4 (.antiquark f) a8.1 = 0 ∧
      spin4 (.gluon : FieldKind nf) a9.1 = 0) := by
  constructor
  · intro H
    refine ⟨fun h hh => ?_, H 5 (by simp), H 6 (by simp), H 2 (by simp), H 4 (by simp), H 8 (by simp),
      H 9 (by simp)⟩
    fin_cases h <;> first | exact absurd rfl hh | exact H 7 (by simp) | exact H 3 (by simp) |
      exact H 10 (by simp) | exact H 11 (by simp)
  · rintro ⟨H, h5, h6, h2, h4, h8, h9⟩ h hh
    fin_cases h <;> first | exact absurd rfl hh | exact h2 | exact h4 | exact h5 | exact h6 | exact h8 | exact h9 |
      exact H 2 (by simp) | exact H 3 (by simp) | exact H 4 (by simp) | exact H 5 (by simp)

/-- **[R.15a.3.p2.v193a]** Colour of the handbag without the left photon vertex. -/
noncomputable def bagColorRest {f : Fin nf} (τ : Assign (handbag f)) : ℂ :=
  (1 : Matrix (Fin 3) (Fin 3) ℂ) (col3 (.quark f) (τ 4).2) (col3 (.antiquark f) (τ 5).2) *
    (pairColorFactor τ 0 * pairColorFactor τ 1 * pairColorFactor τ 2)

/-- **[R.15a.3.p2.v193a]** Colour factor of the handbag, left photon vertex separate. -/
theorem colorFactorD_bag (f : Fin nf) (k : Kin nf) (R : MomentumRouting (handbag f)) (τ : Assign (handbag f)) :
    colorFactorD (Term.base k R) τ = bagColorRest τ *
      (1 : Matrix (Fin 3) (Fin 3) ℂ) (col3 (.quark f) (τ 2).2) (col3 (.antiquark f) (τ 3).2) := by
  rw [colorFactorD_eq_prod, Fin.prod_univ_three]
  have hp : (∏ h ∈ Finset.univ.filter (fun h : Fin (handbag f).g.nH => h < (handbag f).g.pair h),
      pairColorFactor τ h) = pairColorFactor τ 0 * pairColorFactor τ 1 * pairColorFactor τ 2 := by
    simp [Finset.prod_filter, Fin.prod_univ_succ, mul_assoc]
  have v0 : vertexColorFactor (Term.base k R) τ 0 = 1 := rfl
  have v1 : vertexColorFactor (Term.base k R) τ 1 =
      (1 : Matrix (Fin 3) (Fin 3) ℂ) (col3 (.quark f) (τ 2).2) (col3 (.antiquark f) (τ 3).2) := by
    simp [vertexColorFactor, slotHE, hList, findField, List.finRange_succ,
      Model.SM.lineRule, Model.SM.slotKinds, isPdfOp, Matrix.cons_val, slotField]
    rfl
  have v2 : vertexColorFactor (Term.base k R) τ 2 =
      (1 : Matrix (Fin 3) (Fin 3) ℂ) (col3 (.quark f) (τ 4).2) (col3 (.antiquark f) (τ 5).2) := by
    simp [vertexColorFactor, slotHE, hList, findField, List.finRange_succ,
      Model.SM.lineRule, Model.SM.slotKinds, isPdfOp, Matrix.cons_val, slotField]
    rfl
  rw [hp, v0, v1, v2, bagColorRest]
  ring

/-- **[R.15a.3.p2.v193b]** Vertex colour factors of an extension. -/
theorem vL_vertexColor (f : Fin nf) (k : Kin nf) (R : MomentumRouting (vertexLeft f)) (τ : Assign (handbag f))
    (a5 : HIdx (vertexLeft f) 5) (a6 : HIdx (vertexLeft f) 6) (a2 : HIdx (vertexLeft f) 2)
    (a4 : HIdx (vertexLeft f) 4) (a8 : HIdx (vertexLeft f) 8) (a9 : HIdx (vertexLeft f) 9) :
    vertexColorFactor (Term.base k R) (vLExt f τ a5 a6 a2 a4 a8 a9) 1 =
      (1 : Matrix (Fin 3) (Fin 3) ℂ) (col3 (.quark f) a5.2) (col3 (.antiquark f) a6.2) ∧
    vertexColorFactor (Term.base k R) (vLExt f τ a5 a6 a2 a4 a8 a9) 3 =
      Model.SM.qqg_color (fun _ => adjOf (.gluon : FieldKind nf) a4.2) (col3 (.quark f) a2.2)
        (col3 (.antiquark f) (τ 3).2) ∧
    vertexColorFactor (Term.base k R) (vLExt f τ a5 a6 a2 a4 a8 a9) 4 =
      Model.SM.qqg_color (fun _ => adjOf (.gluon : FieldKind nf) a9.2) (col3 (.quark f) (τ 2).2)
        (col3 (.antiquark f) a8.2) ∧
    vertexColorFactor (Term.base k R) (vLExt f τ a5 a6 a2 a4 a8 a9) 2 =
      (1 : Matrix (Fin 3) (Fin 3) ℂ) (col3 (.quark f) (τ 4).2) (col3 (.antiquark f) (τ 5).2) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals
    simp [vertexColorFactor, slotHE, hList, findField, List.finRange_succ,
      Model.SM.lineRule, Model.SM.slotKinds, isPdfOp, Matrix.cons_val, slotField, Model.SM.qqg_color]
    rfl

/-- **[R.15a.3.p2.v193c]** Colour factor of an extension. -/
theorem colorFactorD_vLExt (f : Fin nf) (k : Kin nf) (R : MomentumRouting (vertexLeft f)) (τ : Assign (handbag f))
    (a5 : HIdx (vertexLeft f) 5) (a6 : HIdx (vertexLeft f) 6) (a2 : HIdx (vertexLeft f) 2)
    (a4 : HIdx (vertexLeft f) 4) (a8 : HIdx (vertexLeft f) 8) (a9 : HIdx (vertexLeft f) 9) :
    colorFactorD (Term.base k R) (vLExt f τ a5 a6 a2 a4 a8 a9) =
      bagColorRest τ * n1Color (col3 (.quark f) (τ 2).2) (col3 (.antiquark f) (τ 3).2)
        (col3 (.quark f) a5.2) (col3 (.antiquark f) a6.2) (col3 (.quark f) a2.2)
        (adjOf (.gluon : FieldKind nf) a4.2) (col3 (.antiquark f) a8.2) (adjOf (.gluon : FieldKind nf) a9.2) := by
  obtain ⟨v1, v3, v4, v2⟩ := vL_vertexColor f k R τ a5 a6 a2 a4 a8 a9
  have v0 : vertexColorFactor (Term.base k R) (vLExt f τ a5 a6 a2 a4 a8 a9) 0 = 1 := rfl
  rw [colorFactorD_eq_prod, Fin.prod_univ_five]
  have hp : (∏ h ∈ Finset.univ.filter (fun h : Fin (vertexLeft f).g.nH => h < (vertexLeft f).g.pair h),
      pairColorFactor (vLExt f τ a5 a6 a2 a4 a8 a9) h) =
      (pairColorFactor (vLExt f τ a5 a6 a2 a4 a8 a9) 0 * pairColorFactor (vLExt f τ a5 a6 a2 a4 a8 a9) 1 *
        pairColorFactor (vLExt f τ a5 a6 a2 a4 a8 a9) 7) *
      (pairColorFactor (vLExt f τ a5 a6 a2 a4 a8 a9) 5 * pairColorFactor (vLExt f τ a5 a6 a2 a4 a8 a9) 2 *
        pairColorFactor (vLExt f τ a5 a6 a2 a4 a8 a9) 4) := by
    simp [Finset.prod_filter, Fin.prod_univ_succ]
    ring
  have p0 : pairColorFactor (vLExt f τ a5 a6 a2 a4 a8 a9) 0 = pairColorFactor τ 0 := rfl
  have p1 : pairColorFactor (vLExt f τ a5 a6 a2 a4 a8 a9) 1 = pairColorFactor τ 1 := rfl
  have p2 : pairColorFactor (vLExt f τ a5 a6 a2 a4 a8 a9) 7 = pairColorFactor τ 2 := rfl
  have pA : pairColorFactor (vLExt f τ a5 a6 a2 a4 a8 a9) 5 =
      if col3 (.quark f) a5.2 = col3 (.antiquark f) a8.2 then 1 else 0 := rfl
  have pB : pairColorFactor (vLExt f τ a5 a6 a2 a4 a8 a9) 2 =
      if col3 (.quark f) a2.2 = col3 (.antiquark f) a6.2 then 1 else 0 := rfl
  have pg : pairColorFactor (vLExt f τ a5 a6 a2 a4 a8 a9) 4 =
      if adjOf (.gluon : FieldKind nf) a4.2 = adjOf (.gluon : FieldKind nf) a9.2 then 1 else 0 := rfl
  rw [hp, v0, v1, v2, v3, v4, p0, p1, p2, pA, pB, pg, n1Color, bagColorRest]
  simp only [eq_comm (a := col3 (.quark f) a2.2)]
  ring

/-- **[R.15a.3.p2.v194] The label sum of `vertexLeft` over the inner half-edges** gives `C_F` times the handbag
summand (as [R.15a.3.E.h2n12f]). -/
theorem vL_sum_assign (f : Fin nf) (k k' : Kin nf) (R : MomentumRouting (vertexLeft f))
    (R' : MomentumRouting (handbag f)) (F : Assign (vertexLeft f) → ℂ) (F' : Assign (handbag f) → ℂ)
    (hF : ∀ τ a5 a6 a2 a4 a8 a9, F (vLExt f τ a5 a6 a2 a4 a8 a9) = F' τ) :
    ∑ σ ∈ Finset.univ.filter (fun σ : Assign (vertexLeft f) => tgtSpinOnly σ), colorFactorD (Term.base k R) σ * F σ =
      FR.CF * ∑ τ ∈ Finset.univ.filter (fun τ : Assign (handbag f) => tgtSpinOnly τ),
        colorFactorD (Term.base k' R') τ * F' τ := by
  classical
  rw [Finset.sum_filter, Finset.sum_filter, ← Equiv.sum_comp (vLEquiv f), Fintype.sum_prod_type,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  have hc := colorFactorD_bag f k' R' τ
  by_cases hτ : tgtSpinOnly τ
  · have hs := n1_label_sum (Equiv.refl _ : HIdx (vertexLeft f) 5 ≃ Fin 4 × Fin 3)
      (Equiv.refl _ : HIdx (vertexLeft f) 6 ≃ Fin 4 × Fin 3)
      (Equiv.refl _ : HIdx (vertexLeft f) 2 ≃ Fin 4 × Fin 3)
      (Equiv.refl _ : HIdx (vertexLeft f) 4 ≃ Fin 4 × Model.SM.Adj)
      (Equiv.refl _ : HIdx (vertexLeft f) 8 ≃ Fin 4 × Fin 3)
      (Equiv.refl _ : HIdx (vertexLeft f) 9 ≃ Fin 4 × Model.SM.Adj)
      (col3 (.quark f) (τ 2).2) (col3 (.antiquark f) (τ 3).2) (bagColorRest τ) (F' τ)
    rw [ite_eq_left_of_eq_true _ _ (eq_true hτ), hc]
    refine Eq.trans ?_ (hs.trans (by ring))
    simp only [Fintype.sum_prod_type (α₁ := HIdx (vertexLeft f) _)]
    refine Finset.sum_congr rfl fun a5 _ => Finset.sum_congr rfl fun a6 _ => Finset.sum_congr rfl fun a2 _ =>
      Finset.sum_congr rfl fun a4 _ => Finset.sum_congr rfl fun a8 _ => Finset.sum_congr rfl fun a9 _ => ?_
    have h1 := tgtSpinOnly_vLExt f τ a5 a6 a2 a4 a8 a9
    have h2 := colorFactorD_vLExt f k R τ a5 a6 a2 a4 a8 a9
    change (if tgtSpinOnly (vLExt f τ a5 a6 a2 a4 a8 a9) then
      colorFactorD (Term.base k R) (vLExt f τ a5 a6 a2 a4 a8 a9) * F (vLExt f τ a5 a6 a2 a4 a8 a9) else 0) = _
    rw [h2, hF]
    exact if_congr (h1.trans (and_iff_right hτ)) rfl rfl
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hτ), mul_zero]
    refine Finset.sum_eq_zero fun a _ => ite_eq_right_of_eq_false _ _ (eq_false fun h => hτ ?_)
    exact ((tgtSpinOnly_vLExt f τ _ _ _ _ _ _).1 h).1

/-- **[R.15a.3.p2.v195a]** The target factor of an extension: that of a handbag term with the same target-leg momenta. -/
theorem targetFactor_vLExt (f : Fin nf) (t : Term (vertexLeft f)) (t' : Term (handbag f)) (hk : t.kin = t'.kin)
    (hb : t.blobMap = none) (hb' : t'.blobMap = none) (L : FullLoop (vertexLeft f)) (L' : FullLoop (handbag f))
    (h0 : t.vertexMom 0 L = t'.vertexMom 0 L') (h1 : t.vertexMom 1 L = t'.vertexMom 1 L') (τ : Assign (handbag f))
    (a5 : HIdx (vertexLeft f) 5) (a6 : HIdx (vertexLeft f) 6) (a2 : HIdx (vertexLeft f) 2)
    (a4 : HIdx (vertexLeft f) 4) (a8 : HIdx (vertexLeft f) 8) (a9 : HIdx (vertexLeft f) 9) :
    targetFactor t (vLExt f τ a5 a6 a2 a4 a8 a9) L 0 = targetFactor t' τ L' 0 := by
  have e1 : targetFactorEdges t 0 = [0, 1] := by
    have hl : hList (vertexLeft f) 0 = [0, 1] := by simp (config := {decide := true}) [hList, List.finRange_succ]
    exact targetFactorEdges_opposite (List.Perm.of_eq hl) rfl rfl
  have e2 : targetFactorEdges t' 0 = [0, 1] := by
    have hl : hList (handbag f) 0 = [0, 1] := by simp (config := {decide := true}) [hList, List.finRange_succ]
    exact targetFactorEdges_opposite (List.Perm.of_eq hl) rfl rfl
  rw [targetFactor_eq_on_of_edges e1 (by simp), targetFactor_eq_on_of_edges e2 (by simp)]
  unfold targetFactorOn
  simp only [hk, hb, hb', reduceCtorEq, ite_false]
  congr 1
  · funext j; fin_cases j <;> first | exact h0 | exact congrArg lcNeg h1 | simp [h0, h1]
  · funext j; fin_cases j <;> rfl
  · funext j; fin_cases j <;> rfl

/-- **[R.15a.3.p2.v195b]** A handbag term and loop momenta with given target-leg momenta `m`, `−m`. -/
theorem exists_handbag_point (f : Fin nf) (k : Kin nf) (m : LC) :
    ∃ (R : MomentumRouting (handbag f)) (L : FullLoop (handbag f)),
      (Term.base k R).vertexMom 0 L = m ∧ (Term.base k R).vertexMom 1 L = lcNeg m := by
  obtain ⟨R, -, -, -⟩ := routing_bornHandbag f
  let j0 : Fin (handbag f).g.loops := ⟨0, by simp [FGraph.loops]⟩
  have hj : ∀ j, j = j0 := fun j => loop_eq_of_loops_one (by simp [FGraph.loops]) j j0
  have ha : R.loopCoeff 0 j0 = 1 ∨ R.loopCoeff 0 j0 = -1 :=
    loopCoeff_eq_pm_one R j0 0 (loopCoeff_pm_bornHandbag f R j0)
  have hs : ((R.loopCoeff 0 j0 : ℤ) : ℝ) * R.loopCoeff 0 j0 = 1 := by
    rcases ha with h | h <;> rw [h] <;> norm_num
  obtain ⟨C1, C2, -, -⟩ := coeff_bornHandbag f R
  have hU : (Finset.univ : Finset (Fin (handbag f).g.loops)) = {j0} := by ext j; simp [hj j]
  let s : ℝ := R.loopCoeff 0 j0
  let r : ℝ := R.qCoeff 0
  have hm : ∀ y x : ℝ, s * (s * (y - r * x)) + r * x = y := fun y x => by
    linear_combination (y - r * x) * hs
  have hv : ∀ y x : EuclideanSpace ℝ (Fin 2), s • (s • (y - r • x)) + r • x = y := fun y x => by
    rw [smul_smul, hs, one_smul, sub_add_cancel]
  let L : FullLoop (handbag f) := fun _ =>
    ⟨s * (m.plus - r * k.q.plus), s * (m.minus - r * k.q.minus), s • (m.perp - r • k.q.perp)⟩
  have h0 : lineMomentum R k.q 0 L = m := by
    simp only [lineMomentum, lcAdd, zlin, lcZsmul, hU, Finset.sum_singleton]
    change (⟨s * (s * (m.plus - r * k.q.plus)) + r * k.q.plus, s * (s * (m.minus - r * k.q.minus)) + r * k.q.minus,
      s • (s • (m.perp - r • k.q.perp)) + r • k.q.perp⟩ : LC) = m
    rw [hm, hm, hv]
  have h1 : lineMomentum R k.q 1 L = lcNeg (lineMomentum R k.q 0 L) := by
    simp only [lineMomentum, lcAdd, zlin, lcZsmul, lcNeg, hU, Finset.sum_singleton, C1, C2, Int.cast_neg, neg_mul,
      neg_smul, neg_add]
  have hb : ∀ h, (Term.base k R).vertexMom h L = lineMomentum R k.q h L := fun h => by
    simp only [Term.vertexMom, Term.base, MomSub.id_apply]
  exact ⟨R, L, (hb 0).trans h0, (hb 1).trans (h1.trans (congrArg lcNeg h0))⟩

/-- **[R.15a.3.p2.v195] The label sum of `vertexLeft`**, colour times target factor times the entries of a matrix `N`:
`C_F` times the handbag sum at the target-leg momentum `m`. -/
theorem vL_sum_amp (f : Fin nf) (t t' : Term (vertexLeft f)) (hb : t.blobMap = none) (L : FullLoop (vertexLeft f))
    (m : LC) (h0 : t.vertexMom 0 L = m) (h1 : t.vertexMom 1 L = lcNeg m) (N : Matrix (Fin 4) (Fin 4) ℂ) :
    ∑ σ ∈ Finset.univ.filter (fun σ : Assign (vertexLeft f) => tgtSpinOnly σ),
      colorFactorD t' σ * targetFactor t σ L 0 *
        N (spin4 ((vertexLeft f).g.field 1) (σ 1).1) (spin4 ((vertexLeft f).g.field 0) (σ 0).1) =
      FR.CF * ∑ x : Fin 3 × Fin 4 × Fin 4, handbagAmp t.kin f m m x * N x.2.2 x.2.1 := by
  obtain ⟨R', L', e0, e1⟩ := exists_handbag_point f t.kin m
  have hs := (sum_bornHandbag f (Term.base t.kin R') (Term.base t.kin { R' with }) (Term.base t.kin R')
    (Term.base t.kin { R' with }) rfl rfl L' L' N).1
  rw [e0, e1, lcNeg_lcNeg_eq] at hs
  refine Eq.trans ?_ (congrArg (FR.CF * ·) hs)
  have h := vL_sum_assign f t'.kin t.kin t'.route R'
    (fun σ => targetFactor t σ L 0 *
      N (spin4 (FieldKind.antiquark f) (σ 1).1) (spin4 (FieldKind.quark f) (σ 0).1))
    (fun τ => targetFactor (Term.base t.kin R') τ L' 0 *
      N (spin4 (FieldKind.antiquark f) (τ 1).1) (spin4 (FieldKind.quark f) (τ 0).1))
    (fun τ a5 a6 a2 a4 a8 a9 => by
      rw [targetFactor_vLExt f t (Term.base t.kin R') rfl hb rfl L L' (h0.trans e0.symm) (h1.trans e1.symm)]
      rfl)
  simp only [← mul_assoc] at h
  refine Eq.trans (Finset.sum_congr rfl fun σ _ => ?_) h
  rw [colorFactorD_congr t' (Term.base t'.kin t'.route) σ rfl]
  rfl

end DISFact.CtGraphs
