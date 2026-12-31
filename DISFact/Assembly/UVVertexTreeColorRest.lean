import DISFact.Assembly.UVVertexTreeColor

/-!
# [R.15a.3.p2.v200]–[R.15a.3.p2.v202] The label sums of `vertexRight`, `antiVertexLeft`, `antiVertexRight` (B62 V11)

As [R.15a.3.p2.v192]–[R.15a.3.p2.v195]: each is `C_F` times the sum of the Born handbag of the same flow, at the
target-leg momentum `m`, for any matrix `N` between the target spins.
-/

namespace DISFact.CtGraphs

open DISFact.GE

variable {nf : ℕ}

/-! ### `vertexRight` -/

/-- **[R.15a.3.p2.v200a]** Extension of a handbag assignment to `vertexRight`. -/
def vRExt (f : Fin nf) (τ : Assign (handbag f)) (b10 : HIdx (vertexRight f) 10) (b11 : HIdx (vertexRight f) 11) (b7 : HIdx (vertexRight f) 7) (b9 : HIdx (vertexRight f) 9) (b3 : HIdx (vertexRight f) 3) (b4 : HIdx (vertexRight f) 4) : Assign (vertexRight f) := fun h =>
  match h with
  | ⟨0, _⟩ => τ 0
  | ⟨1, _⟩ => τ 1
  | ⟨2, _⟩ => τ 4
  | ⟨3, _⟩ => b3
  | ⟨4, _⟩ => b4
  | ⟨5, _⟩ => τ 2
  | ⟨6, _⟩ => τ 3
  | ⟨7, _⟩ => b7
  | ⟨8, _⟩ => τ 5
  | ⟨9, _⟩ => b9
  | ⟨10, _⟩ => b10
  | ⟨11, _⟩ => b11
  | ⟨n + 12, hn⟩ => absurd hn (by simp)

/-- **[R.15a.3.p2.v200a]** Restriction to the handbag. -/
def vRRes (f : Fin nf) (σ : Assign (vertexRight f)) : Assign (handbag f) := fun h =>
  match h with
  | ⟨0, _⟩ => σ 0
  | ⟨1, _⟩ => σ 1
  | ⟨2, _⟩ => σ 5
  | ⟨3, _⟩ => σ 6
  | ⟨4, _⟩ => σ 2
  | ⟨5, _⟩ => σ 8
  | ⟨n + 6, hn⟩ => absurd hn (by simp)

/-- **[R.15a.3.p2.v200a]** Assignments of `vertexRight` = handbag assignments × inner labels. -/
def vREquiv (f : Fin nf) : Assign (handbag f) × (HIdx (vertexRight f) 10 × HIdx (vertexRight f) 11 × HIdx (vertexRight f) 7 × HIdx (vertexRight f) 9 × HIdx (vertexRight f) 3 × HIdx (vertexRight f) 4) ≃ Assign (vertexRight f) where
  toFun p := vRExt f p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2
  invFun σ := (vRRes f σ, σ 10, σ 11, σ 7, σ 9, σ 3, σ 4)
  left_inv := by
    rintro ⟨τ, a⟩
    refine Prod.ext (funext fun h => ?_) rfl
    fin_cases h <;> rfl
  right_inv σ := by
    funext h
    fin_cases h <;> rfl

/-- **[R.15a.3.p2.v200b]** The target-spin filter on an extension. -/
theorem tgtSpinOnly_vRExt (f : Fin nf) (τ : Assign (handbag f)) (b10 : HIdx (vertexRight f) 10) (b11 : HIdx (vertexRight f) 11) (b7 : HIdx (vertexRight f) 7) (b9 : HIdx (vertexRight f) 9) (b3 : HIdx (vertexRight f) 3) (b4 : HIdx (vertexRight f) 4) :
    tgtSpinOnly (vRExt f τ b10 b11 b7 b9 b3 b4) ↔ tgtSpinOnly τ ∧
      (spin4 (.quark f) b10.1 = 0 ∧ spin4 (.antiquark f) b11.1 = 0 ∧ spin4 (.quark f) b7.1 = 0 ∧ spin4 (.gluon : FieldKind nf) b9.1 = 0 ∧ spin4 (.antiquark f) b3.1 = 0 ∧ spin4 (.gluon : FieldKind nf) b4.1 = 0) := by
  constructor
  · intro H
    refine ⟨fun h hh => ?_, H 10 (by simp), H 11 (by simp), H 7 (by simp), H 9 (by simp), H 3 (by simp), H 4 (by simp)⟩
    fin_cases h <;> first | exact absurd rfl hh | exact H 5 (by simp) | exact H 6 (by simp) | exact H 2 (by simp) | exact H 8 (by simp)
  · rintro ⟨H, h10, h11, h7, h9, h3, h4⟩ h hh
    fin_cases h <;> first | exact absurd rfl hh | exact h10 | exact h11 | exact h7 | exact h9 | exact h3 | exact h4 |
      exact H 2 (by simp) | exact H 3 (by simp) | exact H 4 (by simp) | exact H 5 (by simp)

/-- **[R.15a.3.p2.v200c]** Colour of the handbag without the corrected photon vertex. -/
noncomputable def vRRest {f : Fin nf} (τ : Assign (handbag f)) : ℂ :=
  (1 : Matrix (Fin 3) (Fin 3) ℂ) (col3 (.quark f) (τ 2).2) (col3 (.antiquark f) (τ 3).2) *
    (pairColorFactor τ 0 * pairColorFactor τ 1 * pairColorFactor τ 2)

/-- **[R.15a.3.p2.v200c]** Colour factor of the handbag, the corrected photon vertex separate. -/
theorem colorFactorD_vRBag (f : Fin nf) (k : Kin nf) (R : MomentumRouting (handbag f)) (τ : Assign (handbag f)) :
    colorFactorD (Term.base k R) τ = vRRest τ * (1 : Matrix (Fin 3) (Fin 3) ℂ) (col3 (.quark f) (τ 4).2) (col3 (.antiquark f) (τ 5).2) := by
  rw [colorFactorD_eq_prod, Fin.prod_univ_three]
  have hp : (∏ h ∈ Finset.univ.filter (fun h : Fin (handbag f).g.nH => h < (handbag f).g.pair h),
      pairColorFactor τ h) = pairColorFactor τ 0 * pairColorFactor τ 1 * pairColorFactor τ 2 := by
    simp [Finset.prod_filter, Fin.prod_univ_succ, mul_assoc]
  have v0 : vertexColorFactor (Term.base k R) τ 0 = 1 := rfl
  have v1 : vertexColorFactor (Term.base k R) τ 2 = (1 : Matrix (Fin 3) (Fin 3) ℂ) (col3 (.quark f) (τ 4).2) (col3 (.antiquark f) (τ 5).2) := by
    simp [vertexColorFactor, slotHE, hList, findField, List.finRange_succ,
      Model.SM.lineRule, Model.SM.slotKinds, isPdfOp, Matrix.cons_val, slotField, Model.SM.qqg_color, FieldKind.dual]
    rfl
  have v2 : vertexColorFactor (Term.base k R) τ 1 = (1 : Matrix (Fin 3) (Fin 3) ℂ) (col3 (.quark f) (τ 2).2) (col3 (.antiquark f) (τ 3).2) := by
    simp [vertexColorFactor, slotHE, hList, findField, List.finRange_succ,
      Model.SM.lineRule, Model.SM.slotKinds, isPdfOp, Matrix.cons_val, slotField, Model.SM.qqg_color, FieldKind.dual]
    rfl
  rw [hp, v0, v1, v2, vRRest]
  ring

/-- **[R.15a.3.p2.v200d]** Colour factor of an extension. -/
theorem colorFactorD_vRExt (f : Fin nf) (k : Kin nf) (R : MomentumRouting (vertexRight f)) (τ : Assign (handbag f))
    (b10 : HIdx (vertexRight f) 10) (b11 : HIdx (vertexRight f) 11) (b7 : HIdx (vertexRight f) 7) (b9 : HIdx (vertexRight f) 9) (b3 : HIdx (vertexRight f) 3) (b4 : HIdx (vertexRight f) 4) :
    colorFactorD (Term.base k R) (vRExt f τ b10 b11 b7 b9 b3 b4) =
      vRRest τ * n1Color (col3 (.quark f) (τ 4).2) (col3 (.antiquark f) (τ 5).2) (col3 (.quark f) b10.2) (col3 (.antiquark f) b11.2) (col3 (.quark f) b7.2)
        (adjOf (.gluon : FieldKind nf) b9.2) (col3 (.antiquark f) b3.2) (adjOf (.gluon : FieldKind nf) b4.2) := by
  have v0 : vertexColorFactor (Term.base k R) (vRExt f τ b10 b11 b7 b9 b3 b4) 0 = 1 := rfl
  have vd : vertexColorFactor (Term.base k R) (vRExt f τ b10 b11 b7 b9 b3 b4) 2 = (1 : Matrix (Fin 3) (Fin 3) ℂ) (col3 (.quark f) b10.2) (col3 (.antiquark f) b11.2) := by
    simp [vertexColorFactor, slotHE, hList, findField, List.finRange_succ,
      Model.SM.lineRule, Model.SM.slotKinds, isPdfOp, Matrix.cons_val, slotField, Model.SM.qqg_color, FieldKind.dual]
    rfl
  have va : vertexColorFactor (Term.base k R) (vRExt f τ b10 b11 b7 b9 b3 b4) 4 =
      Model.SM.qqg_color (fun _ => adjOf (.gluon : FieldKind nf) b9.2) (col3 (.quark f) b7.2) (col3 (.antiquark f) (τ 5).2) := by
    simp [vertexColorFactor, slotHE, hList, findField, List.finRange_succ,
      Model.SM.lineRule, Model.SM.slotKinds, isPdfOp, Matrix.cons_val, slotField, Model.SM.qqg_color, FieldKind.dual]
    rfl
  have vb : vertexColorFactor (Term.base k R) (vRExt f τ b10 b11 b7 b9 b3 b4) 3 =
      Model.SM.qqg_color (fun _ => adjOf (.gluon : FieldKind nf) b4.2) (col3 (.quark f) (τ 4).2) (col3 (.antiquark f) b3.2) := by
    simp [vertexColorFactor, slotHE, hList, findField, List.finRange_succ,
      Model.SM.lineRule, Model.SM.slotKinds, isPdfOp, Matrix.cons_val, slotField, Model.SM.qqg_color, FieldKind.dual]
    rfl
  have vr : vertexColorFactor (Term.base k R) (vRExt f τ b10 b11 b7 b9 b3 b4) 1 = (1 : Matrix (Fin 3) (Fin 3) ℂ) (col3 (.quark f) (τ 2).2) (col3 (.antiquark f) (τ 3).2) := by
    simp [vertexColorFactor, slotHE, hList, findField, List.finRange_succ,
      Model.SM.lineRule, Model.SM.slotKinds, isPdfOp, Matrix.cons_val, slotField, Model.SM.qqg_color, FieldKind.dual]
    rfl
  rw [colorFactorD_eq_prod, Fin.prod_univ_five]
  have hp : (∏ h ∈ Finset.univ.filter (fun h : Fin (vertexRight f).g.nH => h < (vertexRight f).g.pair h),
      pairColorFactor (vRExt f τ b10 b11 b7 b9 b3 b4) h) =
      (pairColorFactor (vRExt f τ b10 b11 b7 b9 b3 b4) 0 * pairColorFactor (vRExt f τ b10 b11 b7 b9 b3 b4) 1 * pairColorFactor (vRExt f τ b10 b11 b7 b9 b3 b4) 5) *
      (pairColorFactor (vRExt f τ b10 b11 b7 b9 b3 b4) 3 * pairColorFactor (vRExt f τ b10 b11 b7 b9 b3 b4) 7 * pairColorFactor (vRExt f τ b10 b11 b7 b9 b3 b4) 4) := by
    simp [Finset.prod_filter, Fin.prod_univ_succ]
    ring
  have p0 : pairColorFactor (vRExt f τ b10 b11 b7 b9 b3 b4) 0 = pairColorFactor τ 0 := rfl
  have p1 : pairColorFactor (vRExt f τ b10 b11 b7 b9 b3 b4) 1 = pairColorFactor τ 1 := rfl
  have p2 : pairColorFactor (vRExt f τ b10 b11 b7 b9 b3 b4) 5 = pairColorFactor τ 2 := rfl
  have pA : pairColorFactor (vRExt f τ b10 b11 b7 b9 b3 b4) 3 = if col3 (.quark f) b10.2 = col3 (.antiquark f) b3.2 then 1 else 0 :=
    Eq.trans (show _ = if col3 (.antiquark f) b3.2 = col3 (.quark f) b10.2 then (1 : ℂ) else 0 from rfl) (if_congr eq_comm rfl rfl)
  have pB : pairColorFactor (vRExt f τ b10 b11 b7 b9 b3 b4) 7 = if col3 (.antiquark f) b11.2 = col3 (.quark f) b7.2 then 1 else 0 :=
    Eq.trans (show _ = if col3 (.quark f) b7.2 = col3 (.antiquark f) b11.2 then (1 : ℂ) else 0 from rfl) (if_congr eq_comm rfl rfl)
  have pg : pairColorFactor (vRExt f τ b10 b11 b7 b9 b3 b4) 4 = if adjOf (.gluon : FieldKind nf) b9.2 = adjOf (.gluon : FieldKind nf) b4.2 then 1 else 0 :=
    Eq.trans (show _ = if adjOf (.gluon : FieldKind nf) b4.2 = adjOf (.gluon : FieldKind nf) b9.2 then (1 : ℂ) else 0 from rfl) (if_congr eq_comm rfl rfl)
  rw [hp, v0, vd, va, vb, vr, p0, p1, p2, pA, pB, pg, n1Color, vRRest]
  ring

/-- **[R.15a.3.p2.v200e]** The label sum over the inner half-edges gives `C_F` times the handbag summand. -/
theorem vR_sum_assign (f : Fin nf) (k k' : Kin nf) (R : MomentumRouting (vertexRight f))
    (R' : MomentumRouting (handbag f)) (F : Assign (vertexRight f) → ℂ) (F' : Assign (handbag f) → ℂ)
    (hF : ∀ τ b10 b11 b7 b9 b3 b4, F (vRExt f τ b10 b11 b7 b9 b3 b4) = F' τ) :
    ∑ σ ∈ Finset.univ.filter (fun σ : Assign (vertexRight f) => tgtSpinOnly σ), colorFactorD (Term.base k R) σ * F σ =
      FR.CF * ∑ τ ∈ Finset.univ.filter (fun τ : Assign (handbag f) => tgtSpinOnly τ),
        colorFactorD (Term.base k' R') τ * F' τ := by
  classical
  rw [Finset.sum_filter, Finset.sum_filter, ← Equiv.sum_comp (vREquiv f), Fintype.sum_prod_type,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  have hc := colorFactorD_vRBag f k' R' τ
  by_cases hτ : tgtSpinOnly τ
  · have hs := n1_label_sum (Equiv.refl _ : HIdx (vertexRight f) 10 ≃ Fin 4 × Fin 3)
      (Equiv.refl _ : HIdx (vertexRight f) 11 ≃ Fin 4 × Fin 3)
      (Equiv.refl _ : HIdx (vertexRight f) 7 ≃ Fin 4 × Fin 3)
      (Equiv.refl _ : HIdx (vertexRight f) 9 ≃ Fin 4 × Model.SM.Adj)
      (Equiv.refl _ : HIdx (vertexRight f) 3 ≃ Fin 4 × Fin 3)
      (Equiv.refl _ : HIdx (vertexRight f) 4 ≃ Fin 4 × Model.SM.Adj)
      (col3 (.quark f) (τ 4).2) (col3 (.antiquark f) (τ 5).2) (vRRest τ) (F' τ)
    rw [ite_eq_left_of_eq_true _ _ (eq_true hτ), hc]
    refine Eq.trans ?_ (hs.trans (by ring))
    simp only [Fintype.sum_prod_type (α₁ := HIdx (vertexRight f) _)]
    refine Finset.sum_congr rfl fun b10 _ => Finset.sum_congr rfl fun b11 _ => Finset.sum_congr rfl fun b7 _ => Finset.sum_congr rfl fun b9 _ => Finset.sum_congr rfl fun b3 _ => Finset.sum_congr rfl fun b4 _ => ?_
    have h1 := tgtSpinOnly_vRExt f τ b10 b11 b7 b9 b3 b4
    have h2 := colorFactorD_vRExt f k R τ b10 b11 b7 b9 b3 b4
    change (if tgtSpinOnly (vRExt f τ b10 b11 b7 b9 b3 b4) then
      colorFactorD (Term.base k R) (vRExt f τ b10 b11 b7 b9 b3 b4) * F (vRExt f τ b10 b11 b7 b9 b3 b4) else 0) = _
    rw [h2, hF]
    exact if_congr (h1.trans (and_iff_right hτ)) rfl rfl
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hτ), mul_zero]
    refine Finset.sum_eq_zero fun a _ => ite_eq_right_of_eq_false _ _ (eq_false fun h => hτ ?_)
    exact ((tgtSpinOnly_vRExt f τ _ _ _ _ _ _).1 h).1

/-- **[R.15a.3.p2.v200f]** The target factor of an extension. -/
theorem targetFactor_vRExt (f : Fin nf) (t : Term (vertexRight f)) (t' : Term (handbag f)) (hk : t.kin = t'.kin)
    (hb : t.blobMap = none) (hb' : t'.blobMap = none) (L : FullLoop (vertexRight f)) (L' : FullLoop (handbag f))
    (h0 : t.vertexMom 0 L = t'.vertexMom 0 L') (h1 : t.vertexMom 1 L = t'.vertexMom 1 L') (τ : Assign (handbag f))
    (b10 : HIdx (vertexRight f) 10) (b11 : HIdx (vertexRight f) 11) (b7 : HIdx (vertexRight f) 7) (b9 : HIdx (vertexRight f) 9) (b3 : HIdx (vertexRight f) 3) (b4 : HIdx (vertexRight f) 4) :
    targetFactor t (vRExt f τ b10 b11 b7 b9 b3 b4) L 0 = targetFactor t' τ L' 0 := by
  have e1 : targetFactorEdges t 0 = [0, 1] := by
    have hl : hList (vertexRight f) 0 = [0, 1] := by simp (config := {decide := true}) [hList, List.finRange_succ]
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

/-- **[R.15a.3.p2.v200] The label sum of `vertexRight`**: `C_F` times the handbag sum at the target-leg momentum `m`. -/
theorem vR_sum_amp (f : Fin nf) (t t' : Term (vertexRight f)) (hb : t.blobMap = none) (L : FullLoop (vertexRight f))
    (m : LC) (h0 : t.vertexMom 0 L = m) (h1 : t.vertexMom 1 L = lcNeg m) (N : Matrix (Fin 4) (Fin 4) ℂ) :
    ∑ σ ∈ Finset.univ.filter (fun σ : Assign (vertexRight f) => tgtSpinOnly σ),
      colorFactorD t' σ * targetFactor t σ L 0 * N (spin4 ((vertexRight f).g.field 1) (σ 1).1) (spin4 ((vertexRight f).g.field 0) (σ 0).1) =
      FR.CF * ∑ x : Fin 3 × Fin 4 × Fin 4, handbagAmp t.kin f m m x * N x.2.2 x.2.1 := by
  obtain ⟨S, K, e0, e1⟩ := exists_handbag_point f t.kin m
  obtain ⟨R', L', e0', e1'⟩ : ∃ (R' : MomentumRouting (handbag f)) (L' : FullLoop (handbag f)),
      (Term.base t.kin R').vertexMom 0 L' = m ∧ (Term.base t.kin R').vertexMom 1 L' = lcNeg m :=
    ⟨{ S with }, K, e0, e1⟩
  have hs := (sum_bornHandbag f (Term.base t.kin R') (Term.base t.kin { S with }) (Term.base t.kin R') (Term.base t.kin { S with })
    rfl rfl L' K N).1
  rw [e0', e1', lcNeg_lcNeg_eq] at hs
  refine Eq.trans ?_ (congrArg (FR.CF * ·) hs)
  have h := vR_sum_assign f t'.kin t.kin t'.route R'
    (fun σ => targetFactor t σ L 0 * N (spin4 (FieldKind.antiquark f) (σ 1).1) (spin4 (FieldKind.quark f) (σ 0).1))
    (fun τ => targetFactor (Term.base t.kin R') τ L' 0 * N (spin4 (FieldKind.antiquark f) (τ 1).1) (spin4 (FieldKind.quark f) (τ 0).1))
    (fun τ b10 b11 b7 b9 b3 b4 => by
      rw [targetFactor_vRExt f t (Term.base t.kin R') rfl hb rfl L L' (h0.trans e0'.symm) (h1.trans e1'.symm)]
      rfl)
  simp only [← mul_assoc] at h
  refine Eq.trans (Finset.sum_congr rfl fun σ _ => ?_) h
  rw [colorFactorD_congr t' (Term.base t'.kin t'.route) σ rfl]
  rfl

/-! ### `antiVertexLeft` -/

/-- **[R.15a.3.p2.v201a]** Extension of a handbag assignment to `antiVertexLeft`. -/
def aLExt (f : Fin nf) (τ : Assign (antiHandbagB f)) (b6 : HIdx (antiVertexLeft f) 6) (b5 : HIdx (antiVertexLeft f) 5) (b8 : HIdx (antiVertexLeft f) 8) (b9 : HIdx (antiVertexLeft f) 9) (b2 : HIdx (antiVertexLeft f) 2) (b4 : HIdx (antiVertexLeft f) 4) : Assign (antiVertexLeft f) := fun h =>
  match h with
  | ⟨0, _⟩ => τ 0
  | ⟨1, _⟩ => τ 1
  | ⟨2, _⟩ => b2
  | ⟨3, _⟩ => τ 3
  | ⟨4, _⟩ => b4
  | ⟨5, _⟩ => b5
  | ⟨6, _⟩ => b6
  | ⟨7, _⟩ => τ 2
  | ⟨8, _⟩ => b8
  | ⟨9, _⟩ => b9
  | ⟨10, _⟩ => τ 4
  | ⟨11, _⟩ => τ 5
  | ⟨n + 12, hn⟩ => absurd hn (by simp)

/-- **[R.15a.3.p2.v201a]** Restriction to the handbag. -/
def aLRes (f : Fin nf) (σ : Assign (antiVertexLeft f)) : Assign (antiHandbagB f) := fun h =>
  match h with
  | ⟨0, _⟩ => σ 0
  | ⟨1, _⟩ => σ 1
  | ⟨2, _⟩ => σ 7
  | ⟨3, _⟩ => σ 3
  | ⟨4, _⟩ => σ 10
  | ⟨5, _⟩ => σ 11
  | ⟨n + 6, hn⟩ => absurd hn (by simp)

/-- **[R.15a.3.p2.v201a]** Assignments of `antiVertexLeft` = handbag assignments × inner labels. -/
def aLEquiv (f : Fin nf) : Assign (antiHandbagB f) × (HIdx (antiVertexLeft f) 6 × HIdx (antiVertexLeft f) 5 × HIdx (antiVertexLeft f) 8 × HIdx (antiVertexLeft f) 9 × HIdx (antiVertexLeft f) 2 × HIdx (antiVertexLeft f) 4) ≃ Assign (antiVertexLeft f) where
  toFun p := aLExt f p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2
  invFun σ := (aLRes f σ, σ 6, σ 5, σ 8, σ 9, σ 2, σ 4)
  left_inv := by
    rintro ⟨τ, a⟩
    refine Prod.ext (funext fun h => ?_) rfl
    fin_cases h <;> rfl
  right_inv σ := by
    funext h
    fin_cases h <;> rfl

/-- **[R.15a.3.p2.v201b]** The target-spin filter on an extension. -/
theorem tgtSpinOnly_aLExt (f : Fin nf) (τ : Assign (antiHandbagB f)) (b6 : HIdx (antiVertexLeft f) 6) (b5 : HIdx (antiVertexLeft f) 5) (b8 : HIdx (antiVertexLeft f) 8) (b9 : HIdx (antiVertexLeft f) 9) (b2 : HIdx (antiVertexLeft f) 2) (b4 : HIdx (antiVertexLeft f) 4) :
    tgtSpinOnly (aLExt f τ b6 b5 b8 b9 b2 b4) ↔ tgtSpinOnly τ ∧
      (spin4 (.quark f) b6.1 = 0 ∧ spin4 (.antiquark f) b5.1 = 0 ∧ spin4 (.quark f) b8.1 = 0 ∧ spin4 (.gluon : FieldKind nf) b9.1 = 0 ∧ spin4 (.antiquark f) b2.1 = 0 ∧ spin4 (.gluon : FieldKind nf) b4.1 = 0) := by
  constructor
  · intro H
    refine ⟨fun h hh => ?_, H 6 (by simp), H 5 (by simp), H 8 (by simp), H 9 (by simp), H 2 (by simp), H 4 (by simp)⟩
    fin_cases h <;> first | exact absurd rfl hh | exact H 7 (by simp) | exact H 3 (by simp) | exact H 10 (by simp) | exact H 11 (by simp)
  · rintro ⟨H, h6, h5, h8, h9, h2, h4⟩ h hh
    fin_cases h <;> first | exact absurd rfl hh | exact h6 | exact h5 | exact h8 | exact h9 | exact h2 | exact h4 |
      exact H 2 (by simp) | exact H 3 (by simp) | exact H 4 (by simp) | exact H 5 (by simp)

/-- **[R.15a.3.p2.v201c]** Colour of the handbag without the corrected photon vertex. -/
noncomputable def aLRest {f : Fin nf} (τ : Assign (antiHandbagB f)) : ℂ :=
  (1 : Matrix (Fin 3) (Fin 3) ℂ) (col3 (.quark f) (τ 5).2) (col3 (.antiquark f) (τ 4).2) *
    (pairColorFactor τ 0 * pairColorFactor τ 1 * pairColorFactor τ 2)

/-- **[R.15a.3.p2.v201c]** Colour factor of the handbag, the corrected photon vertex separate. -/
theorem colorFactorD_aLBag (f : Fin nf) (k : Kin nf) (R : MomentumRouting (antiHandbagB f)) (τ : Assign (antiHandbagB f)) :
    colorFactorD (Term.base k R) τ = aLRest τ * (1 : Matrix (Fin 3) (Fin 3) ℂ) (col3 (.quark f) (τ 3).2) (col3 (.antiquark f) (τ 2).2) := by
  rw [colorFactorD_eq_prod, Fin.prod_univ_three]
  have hp : (∏ h ∈ Finset.univ.filter (fun h : Fin (antiHandbagB f).g.nH => h < (antiHandbagB f).g.pair h),
      pairColorFactor τ h) = pairColorFactor τ 0 * pairColorFactor τ 1 * pairColorFactor τ 2 := by
    simp [Finset.prod_filter, Fin.prod_univ_succ, mul_assoc]
  have v0 : vertexColorFactor (Term.base k R) τ 0 = 1 := rfl
  have v1 : vertexColorFactor (Term.base k R) τ 1 = (1 : Matrix (Fin 3) (Fin 3) ℂ) (col3 (.quark f) (τ 3).2) (col3 (.antiquark f) (τ 2).2) := by
    simp [vertexColorFactor, slotHE, hList, findField, List.finRange_succ,
      Model.SM.lineRule, Model.SM.slotKinds, isPdfOp, Matrix.cons_val, slotField, Model.SM.qqg_color, FieldKind.dual]
    rfl
  have v2 : vertexColorFactor (Term.base k R) τ 2 = (1 : Matrix (Fin 3) (Fin 3) ℂ) (col3 (.quark f) (τ 5).2) (col3 (.antiquark f) (τ 4).2) := by
    simp [vertexColorFactor, slotHE, hList, findField, List.finRange_succ,
      Model.SM.lineRule, Model.SM.slotKinds, isPdfOp, Matrix.cons_val, slotField, Model.SM.qqg_color, FieldKind.dual]
    rfl
  rw [hp, v0, v1, v2, aLRest]
  ring

/-- **[R.15a.3.p2.v201d]** Colour factor of an extension. -/
theorem colorFactorD_aLExt (f : Fin nf) (k : Kin nf) (R : MomentumRouting (antiVertexLeft f)) (τ : Assign (antiHandbagB f))
    (b6 : HIdx (antiVertexLeft f) 6) (b5 : HIdx (antiVertexLeft f) 5) (b8 : HIdx (antiVertexLeft f) 8) (b9 : HIdx (antiVertexLeft f) 9) (b2 : HIdx (antiVertexLeft f) 2) (b4 : HIdx (antiVertexLeft f) 4) :
    colorFactorD (Term.base k R) (aLExt f τ b6 b5 b8 b9 b2 b4) =
      aLRest τ * n1Color (col3 (.quark f) (τ 3).2) (col3 (.antiquark f) (τ 2).2) (col3 (.quark f) b6.2) (col3 (.antiquark f) b5.2) (col3 (.quark f) b8.2)
        (adjOf (.gluon : FieldKind nf) b9.2) (col3 (.antiquark f) b2.2) (adjOf (.gluon : FieldKind nf) b4.2) := by
  have v0 : vertexColorFactor (Term.base k R) (aLExt f τ b6 b5 b8 b9 b2 b4) 0 = 1 := rfl
  have vd : vertexColorFactor (Term.base k R) (aLExt f τ b6 b5 b8 b9 b2 b4) 1 = (1 : Matrix (Fin 3) (Fin 3) ℂ) (col3 (.quark f) b6.2) (col3 (.antiquark f) b5.2) := by
    simp [vertexColorFactor, slotHE, hList, findField, List.finRange_succ,
      Model.SM.lineRule, Model.SM.slotKinds, isPdfOp, Matrix.cons_val, slotField, Model.SM.qqg_color, FieldKind.dual]
    rfl
  have va : vertexColorFactor (Term.base k R) (aLExt f τ b6 b5 b8 b9 b2 b4) 4 =
      Model.SM.qqg_color (fun _ => adjOf (.gluon : FieldKind nf) b9.2) (col3 (.quark f) b8.2) (col3 (.antiquark f) (τ 2).2) := by
    simp [vertexColorFactor, slotHE, hList, findField, List.finRange_succ,
      Model.SM.lineRule, Model.SM.slotKinds, isPdfOp, Matrix.cons_val, slotField, Model.SM.qqg_color, FieldKind.dual]
    rfl
  have vb : vertexColorFactor (Term.base k R) (aLExt f τ b6 b5 b8 b9 b2 b4) 3 =
      Model.SM.qqg_color (fun _ => adjOf (.gluon : FieldKind nf) b4.2) (col3 (.quark f) (τ 3).2) (col3 (.antiquark f) b2.2) := by
    simp [vertexColorFactor, slotHE, hList, findField, List.finRange_succ,
      Model.SM.lineRule, Model.SM.slotKinds, isPdfOp, Matrix.cons_val, slotField, Model.SM.qqg_color, FieldKind.dual]
    rfl
  have vr : vertexColorFactor (Term.base k R) (aLExt f τ b6 b5 b8 b9 b2 b4) 2 = (1 : Matrix (Fin 3) (Fin 3) ℂ) (col3 (.quark f) (τ 5).2) (col3 (.antiquark f) (τ 4).2) := by
    simp [vertexColorFactor, slotHE, hList, findField, List.finRange_succ,
      Model.SM.lineRule, Model.SM.slotKinds, isPdfOp, Matrix.cons_val, slotField, Model.SM.qqg_color, FieldKind.dual]
    rfl
  rw [colorFactorD_eq_prod, Fin.prod_univ_five]
  have hp : (∏ h ∈ Finset.univ.filter (fun h : Fin (antiVertexLeft f).g.nH => h < (antiVertexLeft f).g.pair h),
      pairColorFactor (aLExt f τ b6 b5 b8 b9 b2 b4) h) =
      (pairColorFactor (aLExt f τ b6 b5 b8 b9 b2 b4) 0 * pairColorFactor (aLExt f τ b6 b5 b8 b9 b2 b4) 1 * pairColorFactor (aLExt f τ b6 b5 b8 b9 b2 b4) 7) *
      (pairColorFactor (aLExt f τ b6 b5 b8 b9 b2 b4) 2 * pairColorFactor (aLExt f τ b6 b5 b8 b9 b2 b4) 5 * pairColorFactor (aLExt f τ b6 b5 b8 b9 b2 b4) 4) := by
    simp [Finset.prod_filter, Fin.prod_univ_succ]
    ring
  have p0 : pairColorFactor (aLExt f τ b6 b5 b8 b9 b2 b4) 0 = pairColorFactor τ 0 := rfl
  have p1 : pairColorFactor (aLExt f τ b6 b5 b8 b9 b2 b4) 1 = pairColorFactor τ 1 := rfl
  have p2 : pairColorFactor (aLExt f τ b6 b5 b8 b9 b2 b4) 7 = pairColorFactor τ 2 := rfl
  have pA : pairColorFactor (aLExt f τ b6 b5 b8 b9 b2 b4) 2 = if col3 (.quark f) b6.2 = col3 (.antiquark f) b2.2 then 1 else 0 :=
    Eq.trans (show _ = if col3 (.antiquark f) b2.2 = col3 (.quark f) b6.2 then (1 : ℂ) else 0 from rfl) (if_congr eq_comm rfl rfl)
  have pB : pairColorFactor (aLExt f τ b6 b5 b8 b9 b2 b4) 5 = if col3 (.antiquark f) b5.2 = col3 (.quark f) b8.2 then 1 else 0 := rfl
  have pg : pairColorFactor (aLExt f τ b6 b5 b8 b9 b2 b4) 4 = if adjOf (.gluon : FieldKind nf) b9.2 = adjOf (.gluon : FieldKind nf) b4.2 then 1 else 0 :=
    Eq.trans (show _ = if adjOf (.gluon : FieldKind nf) b4.2 = adjOf (.gluon : FieldKind nf) b9.2 then (1 : ℂ) else 0 from rfl) (if_congr eq_comm rfl rfl)
  rw [hp, v0, vd, va, vb, vr, p0, p1, p2, pA, pB, pg, n1Color, aLRest]
  ring

/-- **[R.15a.3.p2.v201e]** The label sum over the inner half-edges gives `C_F` times the handbag summand. -/
theorem aL_sum_assign (f : Fin nf) (k k' : Kin nf) (R : MomentumRouting (antiVertexLeft f))
    (R' : MomentumRouting (antiHandbagB f)) (F : Assign (antiVertexLeft f) → ℂ) (F' : Assign (antiHandbagB f) → ℂ)
    (hF : ∀ τ b6 b5 b8 b9 b2 b4, F (aLExt f τ b6 b5 b8 b9 b2 b4) = F' τ) :
    ∑ σ ∈ Finset.univ.filter (fun σ : Assign (antiVertexLeft f) => tgtSpinOnly σ), colorFactorD (Term.base k R) σ * F σ =
      FR.CF * ∑ τ ∈ Finset.univ.filter (fun τ : Assign (antiHandbagB f) => tgtSpinOnly τ),
        colorFactorD (Term.base k' R') τ * F' τ := by
  classical
  rw [Finset.sum_filter, Finset.sum_filter, ← Equiv.sum_comp (aLEquiv f), Fintype.sum_prod_type,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  have hc := colorFactorD_aLBag f k' R' τ
  by_cases hτ : tgtSpinOnly τ
  · have hs := n1_label_sum (Equiv.refl _ : HIdx (antiVertexLeft f) 6 ≃ Fin 4 × Fin 3)
      (Equiv.refl _ : HIdx (antiVertexLeft f) 5 ≃ Fin 4 × Fin 3)
      (Equiv.refl _ : HIdx (antiVertexLeft f) 8 ≃ Fin 4 × Fin 3)
      (Equiv.refl _ : HIdx (antiVertexLeft f) 9 ≃ Fin 4 × Model.SM.Adj)
      (Equiv.refl _ : HIdx (antiVertexLeft f) 2 ≃ Fin 4 × Fin 3)
      (Equiv.refl _ : HIdx (antiVertexLeft f) 4 ≃ Fin 4 × Model.SM.Adj)
      (col3 (.quark f) (τ 3).2) (col3 (.antiquark f) (τ 2).2) (aLRest τ) (F' τ)
    rw [ite_eq_left_of_eq_true _ _ (eq_true hτ), hc]
    refine Eq.trans ?_ (hs.trans (by ring))
    simp only [Fintype.sum_prod_type (α₁ := HIdx (antiVertexLeft f) _)]
    refine Finset.sum_congr rfl fun b6 _ => Finset.sum_congr rfl fun b5 _ => Finset.sum_congr rfl fun b8 _ => Finset.sum_congr rfl fun b9 _ => Finset.sum_congr rfl fun b2 _ => Finset.sum_congr rfl fun b4 _ => ?_
    have h1 := tgtSpinOnly_aLExt f τ b6 b5 b8 b9 b2 b4
    have h2 := colorFactorD_aLExt f k R τ b6 b5 b8 b9 b2 b4
    change (if tgtSpinOnly (aLExt f τ b6 b5 b8 b9 b2 b4) then
      colorFactorD (Term.base k R) (aLExt f τ b6 b5 b8 b9 b2 b4) * F (aLExt f τ b6 b5 b8 b9 b2 b4) else 0) = _
    rw [h2, hF]
    exact if_congr (h1.trans (and_iff_right hτ)) rfl rfl
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hτ), mul_zero]
    refine Finset.sum_eq_zero fun a _ => ite_eq_right_of_eq_false _ _ (eq_false fun h => hτ ?_)
    exact ((tgtSpinOnly_aLExt f τ _ _ _ _ _ _).1 h).1

/-- **[R.15a.3.p2.v201f]** The target factor of an extension. -/
theorem targetFactor_aLExt (f : Fin nf) (t : Term (antiVertexLeft f)) (t' : Term (antiHandbagB f)) (hk : t.kin = t'.kin)
    (hb : t.blobMap = none) (hb' : t'.blobMap = none) (L : FullLoop (antiVertexLeft f)) (L' : FullLoop (antiHandbagB f))
    (h0 : t.vertexMom 0 L = t'.vertexMom 0 L') (h1 : t.vertexMom 1 L = t'.vertexMom 1 L') (τ : Assign (antiHandbagB f))
    (b6 : HIdx (antiVertexLeft f) 6) (b5 : HIdx (antiVertexLeft f) 5) (b8 : HIdx (antiVertexLeft f) 8) (b9 : HIdx (antiVertexLeft f) 9) (b2 : HIdx (antiVertexLeft f) 2) (b4 : HIdx (antiVertexLeft f) 4) :
    targetFactor t (aLExt f τ b6 b5 b8 b9 b2 b4) L 0 = targetFactor t' τ L' 0 := by
  have e1 : targetFactorEdges t 0 = [0, 1] := by
    have hl : hList (antiVertexLeft f) 0 = [0, 1] := by simp (config := {decide := true}) [hList, List.finRange_succ]
    exact targetFactorEdges_opposite (List.Perm.of_eq hl) rfl rfl
  have e2 : targetFactorEdges t' 0 = [0, 1] := by
    have hl : hList (antiHandbagB f) 0 = [0, 1] := by simp (config := {decide := true}) [hList, List.finRange_succ]
    exact targetFactorEdges_opposite (List.Perm.of_eq hl) rfl rfl
  rw [targetFactor_eq_on_of_edges e1 (by simp), targetFactor_eq_on_of_edges e2 (by simp)]
  unfold targetFactorOn
  simp only [hk, hb, hb', reduceCtorEq, ite_false]
  congr 1
  · funext j; fin_cases j <;> first | exact h0 | exact congrArg lcNeg h1 | simp [h0, h1]
  · funext j; fin_cases j <;> rfl
  · funext j; fin_cases j <;> rfl

/-- **[R.15a.3.p2.v201] The label sum of `antiVertexLeft`**: `C_F` times the handbag sum at the target-leg momentum `m`. -/
theorem aL_sum_amp (f : Fin nf) (t t' : Term (antiVertexLeft f)) (hb : t.blobMap = none) (L : FullLoop (antiVertexLeft f))
    (m : LC) (h0 : t.vertexMom 0 L = m) (h1 : t.vertexMom 1 L = lcNeg m) (N : Matrix (Fin 4) (Fin 4) ℂ) :
    ∑ σ ∈ Finset.univ.filter (fun σ : Assign (antiVertexLeft f) => tgtSpinOnly σ),
      colorFactorD t' σ * targetFactor t σ L 0 * N (spin4 ((antiVertexLeft f).g.field 0) (σ 0).1) (spin4 ((antiVertexLeft f).g.field 1) (σ 1).1) =
      FR.CF * ∑ x : Fin 3 × Fin 4 × Fin 4, antiHandbagAmp t.kin f m m x * N x.2.1 x.2.2 := by
  obtain ⟨S, K, e0, e1⟩ := exists_handbag_point f t.kin m
  obtain ⟨R', L', e0', e1'⟩ : ∃ (R' : MomentumRouting (antiHandbagB f)) (L' : FullLoop (antiHandbagB f)),
      (Term.base t.kin R').vertexMom 0 L' = m ∧ (Term.base t.kin R').vertexMom 1 L' = lcNeg m :=
    ⟨{ S with }, K, e0, e1⟩
  have hs := (sum_bornHandbag f (Term.base t.kin S) (Term.base t.kin R') (Term.base t.kin S) (Term.base t.kin R')
    rfl rfl K L' N).2
  rw [e0', e1', lcNeg_lcNeg_eq] at hs
  refine Eq.trans ?_ (congrArg (FR.CF * ·) hs)
  have h := aL_sum_assign f t'.kin t.kin t'.route R'
    (fun σ => targetFactor t σ L 0 * N (spin4 (FieldKind.antiquark f) (σ 0).1) (spin4 (FieldKind.quark f) (σ 1).1))
    (fun τ => targetFactor (Term.base t.kin R') τ L' 0 * N (spin4 (FieldKind.antiquark f) (τ 0).1) (spin4 (FieldKind.quark f) (τ 1).1))
    (fun τ b6 b5 b8 b9 b2 b4 => by
      rw [targetFactor_aLExt f t (Term.base t.kin R') rfl hb rfl L L' (h0.trans e0'.symm) (h1.trans e1'.symm)]
      rfl)
  simp only [← mul_assoc] at h
  refine Eq.trans (Finset.sum_congr rfl fun σ _ => ?_) h
  rw [colorFactorD_congr t' (Term.base t'.kin t'.route) σ rfl]
  rfl

/-! ### `antiVertexRight` -/

/-- **[R.15a.3.p2.v202a]** Extension of a handbag assignment to `antiVertexRight`. -/
def aRExt (f : Fin nf) (τ : Assign (antiHandbagB f)) (b11 : HIdx (antiVertexRight f) 11) (b10 : HIdx (antiVertexRight f) 10) (b3 : HIdx (antiVertexRight f) 3) (b4 : HIdx (antiVertexRight f) 4) (b7 : HIdx (antiVertexRight f) 7) (b9 : HIdx (antiVertexRight f) 9) : Assign (antiVertexRight f) := fun h =>
  match h with
  | ⟨0, _⟩ => τ 0
  | ⟨1, _⟩ => τ 1
  | ⟨2, _⟩ => τ 4
  | ⟨3, _⟩ => b3
  | ⟨4, _⟩ => b4
  | ⟨5, _⟩ => τ 2
  | ⟨6, _⟩ => τ 3
  | ⟨7, _⟩ => b7
  | ⟨8, _⟩ => τ 5
  | ⟨9, _⟩ => b9
  | ⟨10, _⟩ => b10
  | ⟨11, _⟩ => b11
  | ⟨n + 12, hn⟩ => absurd hn (by simp)

/-- **[R.15a.3.p2.v202a]** Restriction to the handbag. -/
def aRRes (f : Fin nf) (σ : Assign (antiVertexRight f)) : Assign (antiHandbagB f) := fun h =>
  match h with
  | ⟨0, _⟩ => σ 0
  | ⟨1, _⟩ => σ 1
  | ⟨2, _⟩ => σ 5
  | ⟨3, _⟩ => σ 6
  | ⟨4, _⟩ => σ 2
  | ⟨5, _⟩ => σ 8
  | ⟨n + 6, hn⟩ => absurd hn (by simp)

/-- **[R.15a.3.p2.v202a]** Assignments of `antiVertexRight` = handbag assignments × inner labels. -/
def aREquiv (f : Fin nf) : Assign (antiHandbagB f) × (HIdx (antiVertexRight f) 11 × HIdx (antiVertexRight f) 10 × HIdx (antiVertexRight f) 3 × HIdx (antiVertexRight f) 4 × HIdx (antiVertexRight f) 7 × HIdx (antiVertexRight f) 9) ≃ Assign (antiVertexRight f) where
  toFun p := aRExt f p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2
  invFun σ := (aRRes f σ, σ 11, σ 10, σ 3, σ 4, σ 7, σ 9)
  left_inv := by
    rintro ⟨τ, a⟩
    refine Prod.ext (funext fun h => ?_) rfl
    fin_cases h <;> rfl
  right_inv σ := by
    funext h
    fin_cases h <;> rfl

/-- **[R.15a.3.p2.v202b]** The target-spin filter on an extension. -/
theorem tgtSpinOnly_aRExt (f : Fin nf) (τ : Assign (antiHandbagB f)) (b11 : HIdx (antiVertexRight f) 11) (b10 : HIdx (antiVertexRight f) 10) (b3 : HIdx (antiVertexRight f) 3) (b4 : HIdx (antiVertexRight f) 4) (b7 : HIdx (antiVertexRight f) 7) (b9 : HIdx (antiVertexRight f) 9) :
    tgtSpinOnly (aRExt f τ b11 b10 b3 b4 b7 b9) ↔ tgtSpinOnly τ ∧
      (spin4 (.quark f) b11.1 = 0 ∧ spin4 (.antiquark f) b10.1 = 0 ∧ spin4 (.quark f) b3.1 = 0 ∧ spin4 (.gluon : FieldKind nf) b4.1 = 0 ∧ spin4 (.antiquark f) b7.1 = 0 ∧ spin4 (.gluon : FieldKind nf) b9.1 = 0) := by
  constructor
  · intro H
    refine ⟨fun h hh => ?_, H 11 (by simp), H 10 (by simp), H 3 (by simp), H 4 (by simp), H 7 (by simp), H 9 (by simp)⟩
    fin_cases h <;> first | exact absurd rfl hh | exact H 5 (by simp) | exact H 6 (by simp) | exact H 2 (by simp) | exact H 8 (by simp)
  · rintro ⟨H, h11, h10, h3, h4, h7, h9⟩ h hh
    fin_cases h <;> first | exact absurd rfl hh | exact h11 | exact h10 | exact h3 | exact h4 | exact h7 | exact h9 |
      exact H 2 (by simp) | exact H 3 (by simp) | exact H 4 (by simp) | exact H 5 (by simp)

/-- **[R.15a.3.p2.v202c]** Colour of the handbag without the corrected photon vertex. -/
noncomputable def aRRest {f : Fin nf} (τ : Assign (antiHandbagB f)) : ℂ :=
  (1 : Matrix (Fin 3) (Fin 3) ℂ) (col3 (.quark f) (τ 3).2) (col3 (.antiquark f) (τ 2).2) *
    (pairColorFactor τ 0 * pairColorFactor τ 1 * pairColorFactor τ 2)

/-- **[R.15a.3.p2.v202c]** Colour factor of the handbag, the corrected photon vertex separate. -/
theorem colorFactorD_aRBag (f : Fin nf) (k : Kin nf) (R : MomentumRouting (antiHandbagB f)) (τ : Assign (antiHandbagB f)) :
    colorFactorD (Term.base k R) τ = aRRest τ * (1 : Matrix (Fin 3) (Fin 3) ℂ) (col3 (.quark f) (τ 5).2) (col3 (.antiquark f) (τ 4).2) := by
  rw [colorFactorD_eq_prod, Fin.prod_univ_three]
  have hp : (∏ h ∈ Finset.univ.filter (fun h : Fin (antiHandbagB f).g.nH => h < (antiHandbagB f).g.pair h),
      pairColorFactor τ h) = pairColorFactor τ 0 * pairColorFactor τ 1 * pairColorFactor τ 2 := by
    simp [Finset.prod_filter, Fin.prod_univ_succ, mul_assoc]
  have v0 : vertexColorFactor (Term.base k R) τ 0 = 1 := rfl
  have v1 : vertexColorFactor (Term.base k R) τ 2 = (1 : Matrix (Fin 3) (Fin 3) ℂ) (col3 (.quark f) (τ 5).2) (col3 (.antiquark f) (τ 4).2) := by
    simp [vertexColorFactor, slotHE, hList, findField, List.finRange_succ,
      Model.SM.lineRule, Model.SM.slotKinds, isPdfOp, Matrix.cons_val, slotField, Model.SM.qqg_color, FieldKind.dual]
    rfl
  have v2 : vertexColorFactor (Term.base k R) τ 1 = (1 : Matrix (Fin 3) (Fin 3) ℂ) (col3 (.quark f) (τ 3).2) (col3 (.antiquark f) (τ 2).2) := by
    simp [vertexColorFactor, slotHE, hList, findField, List.finRange_succ,
      Model.SM.lineRule, Model.SM.slotKinds, isPdfOp, Matrix.cons_val, slotField, Model.SM.qqg_color, FieldKind.dual]
    rfl
  rw [hp, v0, v1, v2, aRRest]
  ring

/-- **[R.15a.3.p2.v202d]** Colour factor of an extension. -/
theorem colorFactorD_aRExt (f : Fin nf) (k : Kin nf) (R : MomentumRouting (antiVertexRight f)) (τ : Assign (antiHandbagB f))
    (b11 : HIdx (antiVertexRight f) 11) (b10 : HIdx (antiVertexRight f) 10) (b3 : HIdx (antiVertexRight f) 3) (b4 : HIdx (antiVertexRight f) 4) (b7 : HIdx (antiVertexRight f) 7) (b9 : HIdx (antiVertexRight f) 9) :
    colorFactorD (Term.base k R) (aRExt f τ b11 b10 b3 b4 b7 b9) =
      aRRest τ * n1Color (col3 (.quark f) (τ 5).2) (col3 (.antiquark f) (τ 4).2) (col3 (.quark f) b11.2) (col3 (.antiquark f) b10.2) (col3 (.quark f) b3.2)
        (adjOf (.gluon : FieldKind nf) b4.2) (col3 (.antiquark f) b7.2) (adjOf (.gluon : FieldKind nf) b9.2) := by
  have v0 : vertexColorFactor (Term.base k R) (aRExt f τ b11 b10 b3 b4 b7 b9) 0 = 1 := rfl
  have vd : vertexColorFactor (Term.base k R) (aRExt f τ b11 b10 b3 b4 b7 b9) 2 = (1 : Matrix (Fin 3) (Fin 3) ℂ) (col3 (.quark f) b11.2) (col3 (.antiquark f) b10.2) := by
    simp [vertexColorFactor, slotHE, hList, findField, List.finRange_succ,
      Model.SM.lineRule, Model.SM.slotKinds, isPdfOp, Matrix.cons_val, slotField, Model.SM.qqg_color, FieldKind.dual]
    rfl
  have va : vertexColorFactor (Term.base k R) (aRExt f τ b11 b10 b3 b4 b7 b9) 3 =
      Model.SM.qqg_color (fun _ => adjOf (.gluon : FieldKind nf) b4.2) (col3 (.quark f) b3.2) (col3 (.antiquark f) (τ 4).2) := by
    simp [vertexColorFactor, slotHE, hList, findField, List.finRange_succ,
      Model.SM.lineRule, Model.SM.slotKinds, isPdfOp, Matrix.cons_val, slotField, Model.SM.qqg_color, FieldKind.dual]
    rfl
  have vb : vertexColorFactor (Term.base k R) (aRExt f τ b11 b10 b3 b4 b7 b9) 4 =
      Model.SM.qqg_color (fun _ => adjOf (.gluon : FieldKind nf) b9.2) (col3 (.quark f) (τ 5).2) (col3 (.antiquark f) b7.2) := by
    simp [vertexColorFactor, slotHE, hList, findField, List.finRange_succ,
      Model.SM.lineRule, Model.SM.slotKinds, isPdfOp, Matrix.cons_val, slotField, Model.SM.qqg_color, FieldKind.dual]
    rfl
  have vr : vertexColorFactor (Term.base k R) (aRExt f τ b11 b10 b3 b4 b7 b9) 1 = (1 : Matrix (Fin 3) (Fin 3) ℂ) (col3 (.quark f) (τ 3).2) (col3 (.antiquark f) (τ 2).2) := by
    simp [vertexColorFactor, slotHE, hList, findField, List.finRange_succ,
      Model.SM.lineRule, Model.SM.slotKinds, isPdfOp, Matrix.cons_val, slotField, Model.SM.qqg_color, FieldKind.dual]
    rfl
  rw [colorFactorD_eq_prod, Fin.prod_univ_five]
  have hp : (∏ h ∈ Finset.univ.filter (fun h : Fin (antiVertexRight f).g.nH => h < (antiVertexRight f).g.pair h),
      pairColorFactor (aRExt f τ b11 b10 b3 b4 b7 b9) h) =
      (pairColorFactor (aRExt f τ b11 b10 b3 b4 b7 b9) 0 * pairColorFactor (aRExt f τ b11 b10 b3 b4 b7 b9) 1 * pairColorFactor (aRExt f τ b11 b10 b3 b4 b7 b9) 5) *
      (pairColorFactor (aRExt f τ b11 b10 b3 b4 b7 b9) 7 * pairColorFactor (aRExt f τ b11 b10 b3 b4 b7 b9) 3 * pairColorFactor (aRExt f τ b11 b10 b3 b4 b7 b9) 4) := by
    simp [Finset.prod_filter, Fin.prod_univ_succ]
    ring
  have p0 : pairColorFactor (aRExt f τ b11 b10 b3 b4 b7 b9) 0 = pairColorFactor τ 0 := rfl
  have p1 : pairColorFactor (aRExt f τ b11 b10 b3 b4 b7 b9) 1 = pairColorFactor τ 1 := rfl
  have p2 : pairColorFactor (aRExt f τ b11 b10 b3 b4 b7 b9) 5 = pairColorFactor τ 2 := rfl
  have pA : pairColorFactor (aRExt f τ b11 b10 b3 b4 b7 b9) 7 = if col3 (.quark f) b11.2 = col3 (.antiquark f) b7.2 then 1 else 0 :=
    Eq.trans (show _ = if col3 (.antiquark f) b7.2 = col3 (.quark f) b11.2 then (1 : ℂ) else 0 from rfl) (if_congr eq_comm rfl rfl)
  have pB : pairColorFactor (aRExt f τ b11 b10 b3 b4 b7 b9) 3 = if col3 (.antiquark f) b10.2 = col3 (.quark f) b3.2 then 1 else 0 :=
    Eq.trans (show _ = if col3 (.quark f) b3.2 = col3 (.antiquark f) b10.2 then (1 : ℂ) else 0 from rfl) (if_congr eq_comm rfl rfl)
  have pg : pairColorFactor (aRExt f τ b11 b10 b3 b4 b7 b9) 4 = if adjOf (.gluon : FieldKind nf) b4.2 = adjOf (.gluon : FieldKind nf) b9.2 then 1 else 0 := rfl
  rw [hp, v0, vd, va, vb, vr, p0, p1, p2, pA, pB, pg, n1Color, aRRest]
  ring

/-- **[R.15a.3.p2.v202e]** The label sum over the inner half-edges gives `C_F` times the handbag summand. -/
theorem aR_sum_assign (f : Fin nf) (k k' : Kin nf) (R : MomentumRouting (antiVertexRight f))
    (R' : MomentumRouting (antiHandbagB f)) (F : Assign (antiVertexRight f) → ℂ) (F' : Assign (antiHandbagB f) → ℂ)
    (hF : ∀ τ b11 b10 b3 b4 b7 b9, F (aRExt f τ b11 b10 b3 b4 b7 b9) = F' τ) :
    ∑ σ ∈ Finset.univ.filter (fun σ : Assign (antiVertexRight f) => tgtSpinOnly σ), colorFactorD (Term.base k R) σ * F σ =
      FR.CF * ∑ τ ∈ Finset.univ.filter (fun τ : Assign (antiHandbagB f) => tgtSpinOnly τ),
        colorFactorD (Term.base k' R') τ * F' τ := by
  classical
  rw [Finset.sum_filter, Finset.sum_filter, ← Equiv.sum_comp (aREquiv f), Fintype.sum_prod_type,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  have hc := colorFactorD_aRBag f k' R' τ
  by_cases hτ : tgtSpinOnly τ
  · have hs := n1_label_sum (Equiv.refl _ : HIdx (antiVertexRight f) 11 ≃ Fin 4 × Fin 3)
      (Equiv.refl _ : HIdx (antiVertexRight f) 10 ≃ Fin 4 × Fin 3)
      (Equiv.refl _ : HIdx (antiVertexRight f) 3 ≃ Fin 4 × Fin 3)
      (Equiv.refl _ : HIdx (antiVertexRight f) 4 ≃ Fin 4 × Model.SM.Adj)
      (Equiv.refl _ : HIdx (antiVertexRight f) 7 ≃ Fin 4 × Fin 3)
      (Equiv.refl _ : HIdx (antiVertexRight f) 9 ≃ Fin 4 × Model.SM.Adj)
      (col3 (.quark f) (τ 5).2) (col3 (.antiquark f) (τ 4).2) (aRRest τ) (F' τ)
    rw [ite_eq_left_of_eq_true _ _ (eq_true hτ), hc]
    refine Eq.trans ?_ (hs.trans (by ring))
    simp only [Fintype.sum_prod_type (α₁ := HIdx (antiVertexRight f) _)]
    refine Finset.sum_congr rfl fun b11 _ => Finset.sum_congr rfl fun b10 _ => Finset.sum_congr rfl fun b3 _ => Finset.sum_congr rfl fun b4 _ => Finset.sum_congr rfl fun b7 _ => Finset.sum_congr rfl fun b9 _ => ?_
    have h1 := tgtSpinOnly_aRExt f τ b11 b10 b3 b4 b7 b9
    have h2 := colorFactorD_aRExt f k R τ b11 b10 b3 b4 b7 b9
    change (if tgtSpinOnly (aRExt f τ b11 b10 b3 b4 b7 b9) then
      colorFactorD (Term.base k R) (aRExt f τ b11 b10 b3 b4 b7 b9) * F (aRExt f τ b11 b10 b3 b4 b7 b9) else 0) = _
    rw [h2, hF]
    exact if_congr (h1.trans (and_iff_right hτ)) rfl rfl
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hτ), mul_zero]
    refine Finset.sum_eq_zero fun a _ => ite_eq_right_of_eq_false _ _ (eq_false fun h => hτ ?_)
    exact ((tgtSpinOnly_aRExt f τ _ _ _ _ _ _).1 h).1

/-- **[R.15a.3.p2.v202f]** The target factor of an extension. -/
theorem targetFactor_aRExt (f : Fin nf) (t : Term (antiVertexRight f)) (t' : Term (antiHandbagB f)) (hk : t.kin = t'.kin)
    (hb : t.blobMap = none) (hb' : t'.blobMap = none) (L : FullLoop (antiVertexRight f)) (L' : FullLoop (antiHandbagB f))
    (h0 : t.vertexMom 0 L = t'.vertexMom 0 L') (h1 : t.vertexMom 1 L = t'.vertexMom 1 L') (τ : Assign (antiHandbagB f))
    (b11 : HIdx (antiVertexRight f) 11) (b10 : HIdx (antiVertexRight f) 10) (b3 : HIdx (antiVertexRight f) 3) (b4 : HIdx (antiVertexRight f) 4) (b7 : HIdx (antiVertexRight f) 7) (b9 : HIdx (antiVertexRight f) 9) :
    targetFactor t (aRExt f τ b11 b10 b3 b4 b7 b9) L 0 = targetFactor t' τ L' 0 := by
  have e1 : targetFactorEdges t 0 = [0, 1] := by
    have hl : hList (antiVertexRight f) 0 = [0, 1] := by simp (config := {decide := true}) [hList, List.finRange_succ]
    exact targetFactorEdges_opposite (List.Perm.of_eq hl) rfl rfl
  have e2 : targetFactorEdges t' 0 = [0, 1] := by
    have hl : hList (antiHandbagB f) 0 = [0, 1] := by simp (config := {decide := true}) [hList, List.finRange_succ]
    exact targetFactorEdges_opposite (List.Perm.of_eq hl) rfl rfl
  rw [targetFactor_eq_on_of_edges e1 (by simp), targetFactor_eq_on_of_edges e2 (by simp)]
  unfold targetFactorOn
  simp only [hk, hb, hb', reduceCtorEq, ite_false]
  congr 1
  · funext j; fin_cases j <;> first | exact h0 | exact congrArg lcNeg h1 | simp [h0, h1]
  · funext j; fin_cases j <;> rfl
  · funext j; fin_cases j <;> rfl

/-- **[R.15a.3.p2.v202] The label sum of `antiVertexRight`**: `C_F` times the handbag sum at the target-leg momentum `m`. -/
theorem aR_sum_amp (f : Fin nf) (t t' : Term (antiVertexRight f)) (hb : t.blobMap = none) (L : FullLoop (antiVertexRight f))
    (m : LC) (h0 : t.vertexMom 0 L = m) (h1 : t.vertexMom 1 L = lcNeg m) (N : Matrix (Fin 4) (Fin 4) ℂ) :
    ∑ σ ∈ Finset.univ.filter (fun σ : Assign (antiVertexRight f) => tgtSpinOnly σ),
      colorFactorD t' σ * targetFactor t σ L 0 * N (spin4 ((antiVertexRight f).g.field 0) (σ 0).1) (spin4 ((antiVertexRight f).g.field 1) (σ 1).1) =
      FR.CF * ∑ x : Fin 3 × Fin 4 × Fin 4, antiHandbagAmp t.kin f m m x * N x.2.1 x.2.2 := by
  obtain ⟨S, K, e0, e1⟩ := exists_handbag_point f t.kin m
  obtain ⟨R', L', e0', e1'⟩ : ∃ (R' : MomentumRouting (antiHandbagB f)) (L' : FullLoop (antiHandbagB f)),
      (Term.base t.kin R').vertexMom 0 L' = m ∧ (Term.base t.kin R').vertexMom 1 L' = lcNeg m :=
    ⟨{ S with }, K, e0, e1⟩
  have hs := (sum_bornHandbag f (Term.base t.kin S) (Term.base t.kin R') (Term.base t.kin S) (Term.base t.kin R')
    rfl rfl K L' N).2
  rw [e0', e1', lcNeg_lcNeg_eq] at hs
  refine Eq.trans ?_ (congrArg (FR.CF * ·) hs)
  have h := aR_sum_assign f t'.kin t.kin t'.route R'
    (fun σ => targetFactor t σ L 0 * N (spin4 (FieldKind.antiquark f) (σ 0).1) (spin4 (FieldKind.quark f) (σ 1).1))
    (fun τ => targetFactor (Term.base t.kin R') τ L' 0 * N (spin4 (FieldKind.antiquark f) (τ 0).1) (spin4 (FieldKind.quark f) (τ 1).1))
    (fun τ b11 b10 b3 b4 b7 b9 => by
      rw [targetFactor_aRExt f t (Term.base t.kin R') rfl hb rfl L L' (h0.trans e0'.symm) (h1.trans e1'.symm)]
      rfl)
  simp only [← mul_assoc] at h
  refine Eq.trans (Finset.sum_congr rfl fun σ _ => ?_) h
  rw [colorFactorD_congr t' (Term.base t'.kin t'.route) σ rfl]
  rfl

end DISFact.CtGraphs
