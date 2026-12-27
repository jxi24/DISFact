import DISFact.Assembly.FermionOrderCatEars
import DISFact.Assembly.UVCatEarsN1Born
import DISFact.Assembly.UVCatEarsTreeSum
import DISFact.Foundations.ColorSU3

/-!
# [R.15a.3.E.h2n12] N1f: assignments and colour of the N1 skeletons against the tree cuts

An assignment of an N1 skeleton is one of the tree cut plus labels on the six inner half-edges; the sum over
those labels gives `C_F` times the tree colour factor.
-/

namespace DISFact.CtGraphs

open DISFact.GE

variable {nf : ℕ}

/-- **[R.15a.3.E.h2n12g]** Colour of the vertex correction at fixed labels: outer labels `x, y`. -/
noncomputable def n1Color (x y c4 c5 c8 : Fin 3) (a : Model.SM.Adj) (c12 : Fin 3) (b : Model.SM.Adj) : ℂ :=
  (1 : Matrix (Fin 3) (Fin 3) ℂ) c4 c5 * Model.SM.qqg_color (fun _ => a) c8 y * Model.SM.qqg_color (fun _ => b) x c12 *
    ((if c4 = c12 then 1 else 0) * (if c5 = c8 then 1 else 0) * (if a = b then 1 else 0))

/-- **[R.15a.3.E.h2n12g]** `Σ_a t^a t^a = C_F` in the form of [R.15a.3.E.h2n12f]. -/
theorem sum_n1Color (x y : Fin 3) :
    ∑ c4, ∑ c5, ∑ c8, ∑ a, ∑ c12, ∑ b, n1Color x y c4 c5 c8 a c12 b =
      FR.CF * (1 : Matrix (Fin 3) (Fin 3) ℂ) x y := by
  have h1 : ∑ c4, ∑ c5, ∑ c8, ∑ a, ∑ c12, ∑ b, n1Color x y c4 c5 c8 a c12 b =
      ∑ c, ∑ a, SU3.su3.t a x c * SU3.su3.t a c y := by
    refine Finset.sum_congr rfl fun c4 _ => ?_
    rw [Finset.sum_eq_single c4 (fun c5 _ h => by simp [n1Color, Matrix.one_apply, h.symm]) (by simp),
      Finset.sum_eq_single c4 (fun c8 _ h => by simp [n1Color, h.symm]) (by simp)]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_eq_single c4 (fun c12 _ h => by simp [n1Color, h.symm]) (by simp),
      Finset.sum_eq_single a (fun b _ h => by simp [n1Color, h.symm]) (by simp)]
    simp only [n1Color, Matrix.one_apply_eq, if_true, mul_one, one_mul]
    exact mul_comm _ _
  have h2 := congrFun (congrFun (SU3.su3.casimir_fundamental (by norm_num)) x) y
  rw [h1, Finset.sum_comm]
  simpa [Matrix.sum_apply, Matrix.mul_apply, FR.CF] using h2

/-- **[R.15a.3.E.h2n12g]** Sum over a spin fixed to `0`. -/
theorem sum_spin_zero {A α : Type*} [Fintype A] [Fintype α] (e : A ≃ Fin 4 × α) (G : α → ℂ) :
    ∑ a, (if (e a).1 = 0 then G (e a).2 else 0) = ∑ c, G c := by
  rw [Equiv.sum_comp e (fun p => if p.1 = 0 then G p.2 else 0), Fintype.sum_prod_type]
  simp

/-- **[R.15a.3.E.h2n12g]** The label sum over the inner half-edges of the vertex correction. -/
theorem n1_label_sum {A B C D E G : Type*} [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype E] [Fintype G]
    (e4 : A ≃ Fin 4 × Fin 3) (e5 : B ≃ Fin 4 × Fin 3) (e8 : C ≃ Fin 4 × Fin 3) (e10 : D ≃ Fin 4 × Model.SM.Adj)
    (e12 : E ≃ Fin 4 × Fin 3) (e13 : G ≃ Fin 4 × Model.SM.Adj) (x y : Fin 3) (W X : ℂ) :
    ∑ a4, ∑ a5, ∑ a8, ∑ a10, ∑ a12, ∑ a13,
      (if (e4 a4).1 = 0 ∧ (e5 a5).1 = 0 ∧ (e8 a8).1 = 0 ∧ (e10 a10).1 = 0 ∧ (e12 a12).1 = 0 ∧ (e13 a13).1 = 0 then
        W * n1Color x y (e4 a4).2 (e5 a5).2 (e8 a8).2 (e10 a10).2 (e12 a12).2 (e13 a13).2 * X else 0) =
      W * (FR.CF * (1 : Matrix (Fin 3) (Fin 3) ℂ) x y) * X := by
  simp only [ite_and, Finset.sum_ite_irrel, Finset.sum_const_zero]
  rw [← sum_n1Color]
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [← sum_spin_zero e4]
  refine Finset.sum_congr rfl fun a4 _ => if_congr Iff.rfl ?_ rfl
  rw [← sum_spin_zero e5]
  refine Finset.sum_congr rfl fun a5 _ => if_congr Iff.rfl ?_ rfl
  rw [← sum_spin_zero e8]
  refine Finset.sum_congr rfl fun a8 _ => if_congr Iff.rfl ?_ rfl
  rw [← sum_spin_zero e10]
  refine Finset.sum_congr rfl fun a10 _ => if_congr Iff.rfl ?_ rfl
  rw [← sum_spin_zero e12]
  refine Finset.sum_congr rfl fun a12 _ => if_congr Iff.rfl ?_ rfl
  rw [← sum_spin_zero e13]

/-- **[R.15a.3.E.h2n12h]** Colour of tree cut 1 without the photon vertex that N1 corrects; `a, b` the legs of
the other one. -/
noncomputable def treeColorRest {f g : Fin nf} (τ : Assign (catEarsFGCut1 f g)) (a b : Fin 8) : ℂ :=
  (1 : Matrix (Fin 3) (Fin 3) ℂ) (col3 _ (τ a).2) (col3 _ (τ b).2) *
    (pairColorFactor τ 0 * pairColorFactor τ 1 * pairColorFactor τ 2 * pairColorFactor τ 3)

/-- **[R.15a.3.E.h2n12h]** Colour factor of tree cut 1. -/
theorem colorFactorD_tree (f g : Fin nf) (k : Kin nf) (R : MomentumRouting (catEarsFGCut1 f g))
    (τ : Assign (catEarsFGCut1 f g)) : colorFactorD (Term.base k R) τ =
      (1 : Matrix (Fin 3) (Fin 3) ℂ) (col3 (.quark f) (τ 4).2) (col3 (.antiquark f) (τ 5).2) *
      (1 : Matrix (Fin 3) (Fin 3) ℂ) (col3 (.quark g) (τ 6).2) (col3 (.antiquark g) (τ 7).2) *
      (pairColorFactor τ 0 * pairColorFactor τ 1 * pairColorFactor τ 2 * pairColorFactor τ 3) := by
  rw [colorFactorD_eq_prod, Fin.prod_univ_three]
  have hp : (∏ h ∈ Finset.univ.filter (fun h : Fin (catEarsFGCut1 f g).g.nH =>
      h < (catEarsFGCut1 f g).g.pair h), pairColorFactor τ h) =
      pairColorFactor τ 0 * pairColorFactor τ 1 * pairColorFactor τ 2 * pairColorFactor τ 3 := by
    simp [Finset.prod_filter, Fin.prod_univ_succ, mul_assoc]
  have v0 : vertexColorFactor (Term.base k R) τ 0 = 1 := rfl
  have v1 : vertexColorFactor (Term.base k R) τ 1 =
      (1 : Matrix (Fin 3) (Fin 3) ℂ) (col3 (.quark f) (τ 4).2) (col3 (.antiquark f) (τ 5).2) := by
    simp [vertexColorFactor, slotHE, hList, findField, List.finRange_succ,
      Model.SM.lineRule, Model.SM.slotKinds, isPdfOp, Matrix.cons_val, slotField]
    rfl
  have v2 : vertexColorFactor (Term.base k R) τ 2 =
      (1 : Matrix (Fin 3) (Fin 3) ℂ) (col3 (.quark g) (τ 6).2) (col3 (.antiquark g) (τ 7).2) := by
    simp [vertexColorFactor, slotHE, hList, findField, List.finRange_succ,
      Model.SM.lineRule, Model.SM.slotKinds, isPdfOp, Matrix.cons_val, slotField]
    rfl
  rw [hp, v0, v1, v2, one_mul]

/-- **[R.15a.3.E.h2n12h]** Colour factor of tree cut 1, left photon vertex separate. -/
theorem colorFactorD_tree_4 (f g : Fin nf) (k : Kin nf) (R : MomentumRouting (catEarsFGCut1 f g))
    (τ : Assign (catEarsFGCut1 f g)) : colorFactorD (Term.base k R) τ = treeColorRest τ 6 7 *
      (1 : Matrix (Fin 3) (Fin 3) ℂ) (col3 (.quark f) (τ 4).2) (col3 (.antiquark f) (τ 5).2) := by
  have h : treeColorRest τ 6 7 = (1 : Matrix (Fin 3) (Fin 3) ℂ) (col3 (.quark g) (τ 6).2)
      (col3 (.antiquark g) (τ 7).2) *
      (pairColorFactor τ 0 * pairColorFactor τ 1 * pairColorFactor τ 2 * pairColorFactor τ 3) := rfl
  rw [colorFactorD_tree, h]; ring

/-- **[R.15a.3.E.h2n12h]** Colour factor of tree cut 1, right photon vertex separate. -/
theorem colorFactorD_tree_6 (f g : Fin nf) (k : Kin nf) (R : MomentumRouting (catEarsFGCut1 f g))
    (τ : Assign (catEarsFGCut1 f g)) : colorFactorD (Term.base k R) τ = treeColorRest τ 4 5 *
      (1 : Matrix (Fin 3) (Fin 3) ℂ) (col3 (.quark g) (τ 6).2) (col3 (.antiquark g) (τ 7).2) := by
  have h : treeColorRest τ 4 5 = (1 : Matrix (Fin 3) (Fin 3) ℂ) (col3 (.quark f) (τ 4).2)
      (col3 (.antiquark f) (τ 5).2) *
      (pairColorFactor τ 0 * pairColorFactor τ 1 * pairColorFactor τ 2 * pairColorFactor τ 3) := rfl
  rw [colorFactorD_tree, h]; ring

/-- **[R.15a.3.E.h2n12a]** Extension of a tree assignment to N1, vertex `L` (tree legs `4, 5` = legs `11, 9`). -/
def n1LExt (f g : Fin nf) (τ : Assign (catEarsFGCut1 f g)) (a4 : HIdx (catEarsVertexLeftFG f g) 4)
    (a5 : HIdx (catEarsVertexLeftFG f g) 5) (a8 : HIdx (catEarsVertexLeftFG f g) 8)
    (a10 : HIdx (catEarsVertexLeftFG f g) 10) (a12 : HIdx (catEarsVertexLeftFG f g) 12)
    (a13 : HIdx (catEarsVertexLeftFG f g) 13) : Assign (catEarsVertexLeftFG f g) := fun h =>
  match h with
  | ⟨0, _⟩ => τ 0 | ⟨1, _⟩ => τ 1 | ⟨2, _⟩ => τ 2 | ⟨3, _⟩ => τ 3
  | ⟨4, _⟩ => a4 | ⟨5, _⟩ => a5 | ⟨6, _⟩ => τ 6 | ⟨7, _⟩ => τ 7
  | ⟨8, _⟩ => a8 | ⟨9, _⟩ => τ 5 | ⟨10, _⟩ => a10 | ⟨11, _⟩ => τ 4 | ⟨12, _⟩ => a12 | ⟨13, _⟩ => a13
  | ⟨n + 14, hn⟩ => absurd hn (by simp)

/-- **[R.15a.3.E.h2n12a]** Restriction to the tree half-edges, vertex `L`. -/
def n1LRes (f g : Fin nf) (σ : Assign (catEarsVertexLeftFG f g)) : Assign (catEarsFGCut1 f g) :=
  fun h => match h with
  | ⟨0, _⟩ => σ 0 | ⟨1, _⟩ => σ 1 | ⟨2, _⟩ => σ 2 | ⟨3, _⟩ => σ 3
  | ⟨4, _⟩ => σ 11 | ⟨5, _⟩ => σ 9 | ⟨6, _⟩ => σ 6 | ⟨7, _⟩ => σ 7
  | ⟨n + 8, hn⟩ => absurd hn (by simp)

/-- **[R.15a.3.E.h2n12a]** Assignments of N1, vertex `L` = tree assignments × inner labels. -/
def n1LEquiv (f g : Fin nf) : Assign (catEarsFGCut1 f g) × (HIdx (catEarsVertexLeftFG f g) 4 ×
    HIdx (catEarsVertexLeftFG f g) 5 × HIdx (catEarsVertexLeftFG f g) 8 × HIdx (catEarsVertexLeftFG f g) 10 ×
    HIdx (catEarsVertexLeftFG f g) 12 × HIdx (catEarsVertexLeftFG f g) 13) ≃ Assign (catEarsVertexLeftFG f g) where
  toFun p := n1LExt f g p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2
  invFun σ := (n1LRes f g σ, σ 4, σ 5, σ 8, σ 10, σ 12, σ 13)
  left_inv := by
    rintro ⟨τ, a⟩
    refine Prod.ext (funext fun h => ?_) rfl
    fin_cases h <;> rfl
  right_inv σ := by
    funext h
    fin_cases h <;> rfl

/-- **[R.15a.3.E.h2n12b]** The target-spin filter on an extension, vertex `L`. -/
theorem tgtSpinOnly_n1LExt (f g : Fin nf) (τ : Assign (catEarsFGCut1 f g))
    (a4 : HIdx (catEarsVertexLeftFG f g) 4)
    (a5 : HIdx (catEarsVertexLeftFG f g) 5) (a8 : HIdx (catEarsVertexLeftFG f g) 8)
    (a10 : HIdx (catEarsVertexLeftFG f g) 10) (a12 : HIdx (catEarsVertexLeftFG f g) 12)
    (a13 : HIdx (catEarsVertexLeftFG f g) 13) :
    tgtSpinOnly (n1LExt f g τ a4 a5 a8 a10 a12 a13) ↔ tgtSpinOnly τ ∧
      (spin4 (.quark f) a4.1 = 0 ∧ spin4 (.antiquark f) a5.1 = 0 ∧ spin4 (.quark f) a8.1 = 0 ∧
      spin4 (.gluon : FieldKind nf) a10.1 = 0 ∧ spin4 (.antiquark f) a12.1 = 0 ∧
      spin4 (.gluon : FieldKind nf) a13.1 = 0) := by
  constructor
  · intro H
    refine ⟨fun h hh => ?_, H 4 (by simp), H 5 (by simp), H 8 (by simp), H 10 (by simp), H 12 (by simp),
      H 13 (by simp)⟩
    fin_cases h <;> first | exact absurd rfl hh | exact H 11 (by simp) | exact H 9 (by simp) |
      exact H 6 (by simp) | exact H 7 (by simp)
  · rintro ⟨H, h4, h5, h8, h10, h12, h13⟩ h hh
    fin_cases h <;> first | exact absurd rfl hh | exact h4 | exact h5 | exact h8 | exact h10 | exact h12 | exact h13 |
      exact H 4 (by simp) | exact H 5 (by simp) | exact H 6 (by simp) | exact H 7 (by simp)

/-- **[R.15a.3.E.h2n12c]** Vertex colour factors of an extension, vertex `L`. -/
theorem n1L_vertexColor (f g : Fin nf) (k : Kin nf) (R : MomentumRouting (catEarsVertexLeftFG f g))
    (τ : Assign (catEarsFGCut1 f g)) (a4 : HIdx (catEarsVertexLeftFG f g) 4)
    (a5 : HIdx (catEarsVertexLeftFG f g) 5) (a8 : HIdx (catEarsVertexLeftFG f g) 8)
    (a10 : HIdx (catEarsVertexLeftFG f g) 10) (a12 : HIdx (catEarsVertexLeftFG f g) 12)
    (a13 : HIdx (catEarsVertexLeftFG f g) 13) :
    vertexColorFactor (Term.base k R) (n1LExt f g τ a4 a5 a8 a10 a12 a13) 1 =
      (1 : Matrix (Fin 3) (Fin 3) ℂ) (col3 (.quark f) a4.2) (col3 (.antiquark f) a5.2) ∧
    vertexColorFactor (Term.base k R) (n1LExt f g τ a4 a5 a8 a10 a12 a13) 3 =
      Model.SM.qqg_color (fun _ => adjOf (.gluon : FieldKind nf) a10.2) (col3 (.quark f) a8.2)
        (col3 (.antiquark f) (τ 5).2) ∧
    vertexColorFactor (Term.base k R) (n1LExt f g τ a4 a5 a8 a10 a12 a13) 4 =
      Model.SM.qqg_color (fun _ => adjOf (.gluon : FieldKind nf) a13.2) (col3 (.quark f) (τ 4).2)
        (col3 (.antiquark f) a12.2) ∧
    vertexColorFactor (Term.base k R) (n1LExt f g τ a4 a5 a8 a10 a12 a13) 2 =
      (1 : Matrix (Fin 3) (Fin 3) ℂ) (col3 (.quark g) (τ 6).2) (col3 (.antiquark g) (τ 7).2) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [vertexColorFactor, slotHE, hList, findField, List.finRange_succ,
      Model.SM.lineRule, Model.SM.slotKinds, isPdfOp, Matrix.cons_val, slotField]
    rfl
  · simp [vertexColorFactor, slotHE, hList, findField, List.finRange_succ,
      Model.SM.lineRule, Model.SM.slotKinds, isPdfOp, Matrix.cons_val, slotField, Model.SM.qqg_color]
    rfl
  · simp [vertexColorFactor, slotHE, hList, findField, List.finRange_succ,
      Model.SM.lineRule, Model.SM.slotKinds, isPdfOp, Matrix.cons_val, slotField, Model.SM.qqg_color]
    rfl
  · simp [vertexColorFactor, slotHE, hList, findField, List.finRange_succ,
      Model.SM.lineRule, Model.SM.slotKinds, isPdfOp, Matrix.cons_val, slotField]
    rfl

/-- **[R.15a.3.E.h2n12d]** Colour factor of an extension, vertex `L`. -/
theorem colorFactorD_n1LExt (f g : Fin nf) (k : Kin nf) (R : MomentumRouting (catEarsVertexLeftFG f g))
    (τ : Assign (catEarsFGCut1 f g)) (a4 : HIdx (catEarsVertexLeftFG f g) 4)
    (a5 : HIdx (catEarsVertexLeftFG f g) 5) (a8 : HIdx (catEarsVertexLeftFG f g) 8)
    (a10 : HIdx (catEarsVertexLeftFG f g) 10) (a12 : HIdx (catEarsVertexLeftFG f g) 12)
    (a13 : HIdx (catEarsVertexLeftFG f g) 13) :
    colorFactorD (Term.base k R) (n1LExt f g τ a4 a5 a8 a10 a12 a13) =
      treeColorRest τ 6 7 * n1Color (col3 (.quark f) (τ 4).2) (col3 (.antiquark f) (τ 5).2)
        (col3 (.quark f) a4.2) (col3 (.antiquark f) a5.2) (col3 (.quark f) a8.2)
        (adjOf (.gluon : FieldKind nf) a10.2) (col3 (.antiquark f) a12.2) (adjOf (.gluon : FieldKind nf) a13.2) := by
  obtain ⟨v1, v3, v4, v2⟩ := n1L_vertexColor f g k R τ a4 a5 a8 a10 a12 a13
  have v0 : vertexColorFactor (Term.base k R) (n1LExt f g τ a4 a5 a8 a10 a12 a13) 0 = 1 := rfl
  rw [colorFactorD_eq_prod, Fin.prod_univ_five]
  have hp : (∏ h ∈ Finset.univ.filter (fun h : Fin (catEarsVertexLeftFG f g).g.nH =>
      h < (catEarsVertexLeftFG f g).g.pair h), pairColorFactor (n1LExt f g τ a4 a5 a8 a10 a12 a13) h) =
      (pairColorFactor (n1LExt f g τ a4 a5 a8 a10 a12 a13) 0 *
        pairColorFactor (n1LExt f g τ a4 a5 a8 a10 a12 a13) 1 *
        pairColorFactor (n1LExt f g τ a4 a5 a8 a10 a12 a13) 2 *
        pairColorFactor (n1LExt f g τ a4 a5 a8 a10 a12 a13) 3) *
      (pairColorFactor (n1LExt f g τ a4 a5 a8 a10 a12 a13) 4 *
        pairColorFactor (n1LExt f g τ a4 a5 a8 a10 a12 a13) 5 *
        pairColorFactor (n1LExt f g τ a4 a5 a8 a10 a12 a13) 10) := by
    simp [Finset.prod_filter, Fin.prod_univ_succ, mul_assoc]
  have p0 : pairColorFactor (n1LExt f g τ a4 a5 a8 a10 a12 a13) 0 = pairColorFactor τ 0 := rfl
  have p1 : pairColorFactor (n1LExt f g τ a4 a5 a8 a10 a12 a13) 1 = pairColorFactor τ 1 := rfl
  have p2 : pairColorFactor (n1LExt f g τ a4 a5 a8 a10 a12 a13) 2 = pairColorFactor τ 2 := rfl
  have p3 : pairColorFactor (n1LExt f g τ a4 a5 a8 a10 a12 a13) 3 = pairColorFactor τ 3 := rfl
  have pA : pairColorFactor (n1LExt f g τ a4 a5 a8 a10 a12 a13) 4 =
      if col3 (.quark f) a4.2 = col3 (.antiquark f) a12.2 then 1 else 0 := rfl
  have pB : pairColorFactor (n1LExt f g τ a4 a5 a8 a10 a12 a13) 5 =
      if col3 (.antiquark f) a5.2 = col3 (.quark f) a8.2 then 1 else 0 := rfl
  have pg : pairColorFactor (n1LExt f g τ a4 a5 a8 a10 a12 a13) 10 =
      if adjOf (.gluon : FieldKind nf) a10.2 = adjOf (.gluon : FieldKind nf) a13.2 then 1 else 0 := rfl
  have hG : treeColorRest τ 6 7 = (1 : Matrix (Fin 3) (Fin 3) ℂ) (col3 (.quark g) (τ 6).2)
      (col3 (.antiquark g) (τ 7).2) *
      (pairColorFactor τ 0 * pairColorFactor τ 1 * pairColorFactor τ 2 * pairColorFactor τ 3) := rfl
  rw [hp, v0, v1, v2, v3, v4, p0, p1, p2, p3, pA, pB, pg, hG, n1Color]
  ring

/-- **[R.15a.3.E.h2n12e]** Target factor of an extension, vertex `L`: that of the tree at loop momenta that give the
same target-leg momenta. -/
theorem targetFactor_n1LExt (f g : Fin nf) (k : Kin nf) (R : MomentumRouting (catEarsVertexLeftFG f g))
    (R' : MomentumRouting (catEarsFGCut1 f g)) (L : FullLoop (catEarsVertexLeftFG f g))
    (L' : FullLoop (catEarsFGCut1 f g))
    (h0 : (Term.base k R).propMom 0 L = (Term.base k R').propMom 0 L')
    (h1 : (Term.base k R).propMom 1 L = (Term.base k R').propMom 1 L')
    (h2 : (Term.base k R).propMom 2 L = (Term.base k R').propMom 2 L')
    (h3 : (Term.base k R).propMom 3 L = (Term.base k R').propMom 3 L')
    (τ : Assign (catEarsFGCut1 f g)) (a4 : HIdx (catEarsVertexLeftFG f g) 4)
    (a5 : HIdx (catEarsVertexLeftFG f g) 5) (a8 : HIdx (catEarsVertexLeftFG f g) 8)
    (a10 : HIdx (catEarsVertexLeftFG f g) 10) (a12 : HIdx (catEarsVertexLeftFG f g) 12)
    (a13 : HIdx (catEarsVertexLeftFG f g) 13) :
    targetFactor (Term.base k R) (n1LExt f g τ a4 a5 a8 a10 a12 a13) L 0 = targetFactor (Term.base k R') τ L' 0 := by
  have hf := f.isLt
  have hg := g.isLt
  have e1 : targetFactorEdges (Term.base k R) 0 = [0, 1, 2, 3] := by
    have hl : hList (catEarsVertexLeftFG f g) 0 = [0, 1, 2, 3] := by
      simp [hList, List.finRange_succ]
    simp only [targetFactorEdges, hl, List.length_cons, List.length_nil]
    rw [ite_eq_left_of_eq_true _ _ (by simp)]
    exact List.mergeSort_of_pairwise (by simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true, targetLegOrderKey]; simp; first | done | omega | (refine ⟨⟨by omega, by omega⟩, ?_, ?_⟩ <;> nlinarith))
  have e2 : targetFactorEdges (Term.base k R') 0 = [0, 1, 2, 3] := by
    have hl : hList (catEarsFGCut1 f g) 0 = [0, 1, 2, 3] := by
      simp [hList, List.finRange_succ]
    simp only [targetFactorEdges, hl, List.length_cons, List.length_nil]
    rw [ite_eq_left_of_eq_true _ _ (by simp)]
    exact List.mergeSort_of_pairwise (by simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true, targetLegOrderKey]; simp; first | done | omega | (refine ⟨⟨by omega, by omega⟩, ?_, ?_⟩ <;> nlinarith))
  unfold targetFactor
  rw [fermionOrderSign_catEarsVertexLeftFG f g _ e1, fermionOrderSign_catEarsFGCut1 f g _ e2, e1, e2]
  refine congrArg (fun z : ℂ => 1 * z) ?_
  unfold targetFactorOn
  have k1 : (Term.base k R).kin = k := rfl
  have k2 : (Term.base k R').kin = k := rfl
  have b1 : (Term.base k R).blobMap = none := rfl
  have b2 : (Term.base k R').blobMap = none := rfl
  simp only [k1, k2, b1, b2, reduceCtorEq, ite_false]
  congr 1
  · funext j; fin_cases j <;> first | exact h0 | exact h1 | exact congrArg lcNeg h2 | exact congrArg lcNeg h3 | simp [h0, h1, h2, h3]
  · funext j; fin_cases j <;> rfl
  · funext j; fin_cases j <;> rfl

/-- **[R.15a.3.E.h2n12f] The label sum of N1, vertex `L`, over the inner half-edges** gives `C_F` times the tree
summand: any function of the target labels, i.e. of the tree assignment, may multiply it. -/
theorem n1L_sum_assign (f g : Fin nf) (k : Kin nf) (R : MomentumRouting (catEarsVertexLeftFG f g))
    (R' : MomentumRouting (catEarsFGCut1 f g)) (F : Assign (catEarsVertexLeftFG f g) → ℂ)
    (F' : Assign (catEarsFGCut1 f g) → ℂ)
    (hF : ∀ τ a4 a5 a8 a10 a12 a13, F (n1LExt f g τ a4 a5 a8 a10 a12 a13) = F' τ) :
    ∑ σ ∈ Finset.univ.filter (fun σ : Assign (catEarsVertexLeftFG f g) => tgtSpinOnly σ),
        colorFactorD (Term.base k R) σ * F σ =
      FR.CF * ∑ τ ∈ Finset.univ.filter (fun τ : Assign (catEarsFGCut1 f g) => tgtSpinOnly τ),
        colorFactorD (Term.base k R') τ * F' τ := by
  classical
  rw [Finset.sum_filter, Finset.sum_filter, ← Equiv.sum_comp (n1LEquiv f g), Fintype.sum_prod_type,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  have hc : colorFactorD (Term.base k R') τ = treeColorRest τ 6 7 *
      (1 : Matrix (Fin 3) (Fin 3) ℂ) (col3 (.quark f) (τ 4).2) (col3 (.antiquark f) (τ 5).2) :=
    colorFactorD_tree_4 f g k R' τ
  by_cases hτ : tgtSpinOnly τ
  · have hs := n1_label_sum (Equiv.refl _ : HIdx (catEarsVertexLeftFG f g) 4 ≃ Fin 4 × Fin 3)
      (Equiv.refl _ : HIdx (catEarsVertexLeftFG f g) 5 ≃ Fin 4 × Fin 3)
      (Equiv.refl _ : HIdx (catEarsVertexLeftFG f g) 8 ≃ Fin 4 × Fin 3)
      (Equiv.refl _ : HIdx (catEarsVertexLeftFG f g) 10 ≃ Fin 4 × Model.SM.Adj)
      (Equiv.refl _ : HIdx (catEarsVertexLeftFG f g) 12 ≃ Fin 4 × Fin 3)
      (Equiv.refl _ : HIdx (catEarsVertexLeftFG f g) 13 ≃ Fin 4 × Model.SM.Adj)
      (col3 (.quark f) (τ 4).2) (col3 (.antiquark f) (τ 5).2) (treeColorRest τ 6 7) (F' τ)
    rw [ite_eq_left_of_eq_true _ _ (eq_true hτ), hc]
    refine Eq.trans ?_ (hs.trans (by ring))
    simp only [Fintype.sum_prod_type (α₁ := HIdx (catEarsVertexLeftFG f g) _)]
    refine Finset.sum_congr rfl fun a4 _ => Finset.sum_congr rfl fun a5 _ => Finset.sum_congr rfl fun a8 _ =>
      Finset.sum_congr rfl fun a10 _ => Finset.sum_congr rfl fun a12 _ => Finset.sum_congr rfl fun a13 _ => ?_
    have h1 := tgtSpinOnly_n1LExt f g τ a4 a5 a8 a10 a12 a13
    have h2 := colorFactorD_n1LExt f g k R τ a4 a5 a8 a10 a12 a13
    change (if tgtSpinOnly (n1LExt f g τ a4 a5 a8 a10 a12 a13) then
      colorFactorD (Term.base k R) (n1LExt f g τ a4 a5 a8 a10 a12 a13) * F (n1LExt f g τ a4 a5 a8 a10 a12 a13) else 0) = _
    rw [h2, hF]
    exact if_congr (h1.trans (and_iff_right hτ)) rfl rfl
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hτ), mul_zero]
    refine Finset.sum_eq_zero fun a _ => ite_eq_right_of_eq_false _ _ (eq_false fun h => hτ ?_)
    exact ((tgtSpinOnly_n1LExt f g τ _ _ _ _ _ _).1 h).1

/-- **[R.15a.3.E.h2n12a]** Extension of a tree assignment to N1, vertex `R` (tree legs `6, 7` = legs `11, 9`). -/
def n1RExt (f g : Fin nf) (τ : Assign (catEarsFGCut1 g f)) (a4 : HIdx (catEarsVertexRightFG f g) 6)
    (a5 : HIdx (catEarsVertexRightFG f g) 7) (a8 : HIdx (catEarsVertexRightFG f g) 8)
    (a10 : HIdx (catEarsVertexRightFG f g) 10) (a12 : HIdx (catEarsVertexRightFG f g) 12)
    (a13 : HIdx (catEarsVertexRightFG f g) 13) : Assign (catEarsVertexRightFG f g) := fun h =>
  match h with
  | ⟨0, _⟩ => τ 0 | ⟨1, _⟩ => τ 1 | ⟨2, _⟩ => τ 2 | ⟨3, _⟩ => τ 3
  | ⟨4, _⟩ => τ 4 | ⟨5, _⟩ => τ 5 | ⟨6, _⟩ => a4 | ⟨7, _⟩ => a5
  | ⟨8, _⟩ => a8 | ⟨9, _⟩ => τ 7 | ⟨10, _⟩ => a10 | ⟨11, _⟩ => τ 6 | ⟨12, _⟩ => a12 | ⟨13, _⟩ => a13
  | ⟨n + 14, hn⟩ => absurd hn (by simp)

/-- **[R.15a.3.E.h2n12a]** Restriction to the tree half-edges, vertex `R`. -/
def n1RRes (f g : Fin nf) (σ : Assign (catEarsVertexRightFG f g)) : Assign (catEarsFGCut1 g f) :=
  fun h => match h with
  | ⟨0, _⟩ => σ 0 | ⟨1, _⟩ => σ 1 | ⟨2, _⟩ => σ 2 | ⟨3, _⟩ => σ 3
  | ⟨4, _⟩ => σ 4 | ⟨5, _⟩ => σ 5 | ⟨6, _⟩ => σ 11 | ⟨7, _⟩ => σ 9
  | ⟨n + 8, hn⟩ => absurd hn (by simp)

/-- **[R.15a.3.E.h2n12a]** Assignments of N1, vertex `R` = tree assignments × inner labels. -/
def n1REquiv (f g : Fin nf) : Assign (catEarsFGCut1 g f) × (HIdx (catEarsVertexRightFG f g) 6 ×
    HIdx (catEarsVertexRightFG f g) 7 × HIdx (catEarsVertexRightFG f g) 8 × HIdx (catEarsVertexRightFG f g) 10 ×
    HIdx (catEarsVertexRightFG f g) 12 × HIdx (catEarsVertexRightFG f g) 13) ≃ Assign (catEarsVertexRightFG f g) where
  toFun p := n1RExt f g p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2
  invFun σ := (n1RRes f g σ, σ 6, σ 7, σ 8, σ 10, σ 12, σ 13)
  left_inv := by
    rintro ⟨τ, a⟩
    refine Prod.ext (funext fun h => ?_) rfl
    fin_cases h <;> rfl
  right_inv σ := by
    funext h
    fin_cases h <;> rfl

/-- **[R.15a.3.E.h2n12b]** The target-spin filter on an extension, vertex `R`. -/
theorem tgtSpinOnly_n1RExt (f g : Fin nf) (τ : Assign (catEarsFGCut1 g f))
    (a4 : HIdx (catEarsVertexRightFG f g) 6)
    (a5 : HIdx (catEarsVertexRightFG f g) 7) (a8 : HIdx (catEarsVertexRightFG f g) 8)
    (a10 : HIdx (catEarsVertexRightFG f g) 10) (a12 : HIdx (catEarsVertexRightFG f g) 12)
    (a13 : HIdx (catEarsVertexRightFG f g) 13) :
    tgtSpinOnly (n1RExt f g τ a4 a5 a8 a10 a12 a13) ↔ tgtSpinOnly τ ∧
      (spin4 (.quark f) a4.1 = 0 ∧ spin4 (.antiquark f) a5.1 = 0 ∧ spin4 (.quark f) a8.1 = 0 ∧
      spin4 (.gluon : FieldKind nf) a10.1 = 0 ∧ spin4 (.antiquark f) a12.1 = 0 ∧
      spin4 (.gluon : FieldKind nf) a13.1 = 0) := by
  constructor
  · intro H
    refine ⟨fun h hh => ?_, H 6 (by simp), H 7 (by simp), H 8 (by simp), H 10 (by simp), H 12 (by simp),
      H 13 (by simp)⟩
    fin_cases h <;> first | exact absurd rfl hh | exact H 4 (by simp) | exact H 5 (by simp) |
      exact H 11 (by simp) | exact H 9 (by simp)
  · rintro ⟨H, h4, h5, h8, h10, h12, h13⟩ h hh
    fin_cases h <;> first | exact absurd rfl hh | exact h4 | exact h5 | exact h8 | exact h10 | exact h12 | exact h13 |
      exact H 4 (by simp) | exact H 5 (by simp) | exact H 6 (by simp) | exact H 7 (by simp)

/-- **[R.15a.3.E.h2n12c]** Vertex colour factors of an extension, vertex `R`. -/
theorem n1R_vertexColor (f g : Fin nf) (k : Kin nf) (R : MomentumRouting (catEarsVertexRightFG f g))
    (τ : Assign (catEarsFGCut1 g f)) (a4 : HIdx (catEarsVertexRightFG f g) 6)
    (a5 : HIdx (catEarsVertexRightFG f g) 7) (a8 : HIdx (catEarsVertexRightFG f g) 8)
    (a10 : HIdx (catEarsVertexRightFG f g) 10) (a12 : HIdx (catEarsVertexRightFG f g) 12)
    (a13 : HIdx (catEarsVertexRightFG f g) 13) :
    vertexColorFactor (Term.base k R) (n1RExt f g τ a4 a5 a8 a10 a12 a13) 2 =
      (1 : Matrix (Fin 3) (Fin 3) ℂ) (col3 (.quark f) a4.2) (col3 (.antiquark f) a5.2) ∧
    vertexColorFactor (Term.base k R) (n1RExt f g τ a4 a5 a8 a10 a12 a13) 3 =
      Model.SM.qqg_color (fun _ => adjOf (.gluon : FieldKind nf) a10.2) (col3 (.quark f) a8.2)
        (col3 (.antiquark f) (τ 7).2) ∧
    vertexColorFactor (Term.base k R) (n1RExt f g τ a4 a5 a8 a10 a12 a13) 4 =
      Model.SM.qqg_color (fun _ => adjOf (.gluon : FieldKind nf) a13.2) (col3 (.quark f) (τ 6).2)
        (col3 (.antiquark f) a12.2) ∧
    vertexColorFactor (Term.base k R) (n1RExt f g τ a4 a5 a8 a10 a12 a13) 1 =
      (1 : Matrix (Fin 3) (Fin 3) ℂ) (col3 (.quark g) (τ 4).2) (col3 (.antiquark g) (τ 5).2) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [vertexColorFactor, slotHE, hList, findField, List.finRange_succ,
      Model.SM.lineRule, Model.SM.slotKinds, isPdfOp, Matrix.cons_val, slotField]
    rfl
  · simp [vertexColorFactor, slotHE, hList, findField, List.finRange_succ,
      Model.SM.lineRule, Model.SM.slotKinds, isPdfOp, Matrix.cons_val, slotField, Model.SM.qqg_color]
    rfl
  · simp [vertexColorFactor, slotHE, hList, findField, List.finRange_succ,
      Model.SM.lineRule, Model.SM.slotKinds, isPdfOp, Matrix.cons_val, slotField, Model.SM.qqg_color]
    rfl
  · simp [vertexColorFactor, slotHE, hList, findField, List.finRange_succ,
      Model.SM.lineRule, Model.SM.slotKinds, isPdfOp, Matrix.cons_val, slotField]
    rfl

/-- **[R.15a.3.E.h2n12d]** Colour factor of an extension, vertex `R`. -/
theorem colorFactorD_n1RExt (f g : Fin nf) (k : Kin nf) (R : MomentumRouting (catEarsVertexRightFG f g))
    (τ : Assign (catEarsFGCut1 g f)) (a4 : HIdx (catEarsVertexRightFG f g) 6)
    (a5 : HIdx (catEarsVertexRightFG f g) 7) (a8 : HIdx (catEarsVertexRightFG f g) 8)
    (a10 : HIdx (catEarsVertexRightFG f g) 10) (a12 : HIdx (catEarsVertexRightFG f g) 12)
    (a13 : HIdx (catEarsVertexRightFG f g) 13) :
    colorFactorD (Term.base k R) (n1RExt f g τ a4 a5 a8 a10 a12 a13) =
      treeColorRest τ 4 5 * n1Color (col3 (.quark f) (τ 6).2) (col3 (.antiquark f) (τ 7).2)
        (col3 (.quark f) a4.2) (col3 (.antiquark f) a5.2) (col3 (.quark f) a8.2)
        (adjOf (.gluon : FieldKind nf) a10.2) (col3 (.antiquark f) a12.2) (adjOf (.gluon : FieldKind nf) a13.2) := by
  obtain ⟨v1, v3, v4, v2⟩ := n1R_vertexColor f g k R τ a4 a5 a8 a10 a12 a13
  have v0 : vertexColorFactor (Term.base k R) (n1RExt f g τ a4 a5 a8 a10 a12 a13) 0 = 1 := rfl
  rw [colorFactorD_eq_prod, Fin.prod_univ_five]
  have hp : (∏ h ∈ Finset.univ.filter (fun h : Fin (catEarsVertexRightFG f g).g.nH =>
      h < (catEarsVertexRightFG f g).g.pair h), pairColorFactor (n1RExt f g τ a4 a5 a8 a10 a12 a13) h) =
      (pairColorFactor (n1RExt f g τ a4 a5 a8 a10 a12 a13) 0 *
        pairColorFactor (n1RExt f g τ a4 a5 a8 a10 a12 a13) 1 *
        pairColorFactor (n1RExt f g τ a4 a5 a8 a10 a12 a13) 2 *
        pairColorFactor (n1RExt f g τ a4 a5 a8 a10 a12 a13) 3) *
      (pairColorFactor (n1RExt f g τ a4 a5 a8 a10 a12 a13) 6 *
        pairColorFactor (n1RExt f g τ a4 a5 a8 a10 a12 a13) 7 *
        pairColorFactor (n1RExt f g τ a4 a5 a8 a10 a12 a13) 10) := by
    simp [Finset.prod_filter, Fin.prod_univ_succ, mul_assoc]
  have p0 : pairColorFactor (n1RExt f g τ a4 a5 a8 a10 a12 a13) 0 = pairColorFactor τ 0 := rfl
  have p1 : pairColorFactor (n1RExt f g τ a4 a5 a8 a10 a12 a13) 1 = pairColorFactor τ 1 := rfl
  have p2 : pairColorFactor (n1RExt f g τ a4 a5 a8 a10 a12 a13) 2 = pairColorFactor τ 2 := rfl
  have p3 : pairColorFactor (n1RExt f g τ a4 a5 a8 a10 a12 a13) 3 = pairColorFactor τ 3 := rfl
  have pA : pairColorFactor (n1RExt f g τ a4 a5 a8 a10 a12 a13) 6 =
      if col3 (.quark f) a4.2 = col3 (.antiquark f) a12.2 then 1 else 0 := rfl
  have pB : pairColorFactor (n1RExt f g τ a4 a5 a8 a10 a12 a13) 7 =
      if col3 (.antiquark f) a5.2 = col3 (.quark f) a8.2 then 1 else 0 := rfl
  have pg : pairColorFactor (n1RExt f g τ a4 a5 a8 a10 a12 a13) 10 =
      if adjOf (.gluon : FieldKind nf) a10.2 = adjOf (.gluon : FieldKind nf) a13.2 then 1 else 0 := rfl
  have hG : treeColorRest τ 4 5 = (1 : Matrix (Fin 3) (Fin 3) ℂ) (col3 (.quark g) (τ 4).2)
      (col3 (.antiquark g) (τ 5).2) *
      (pairColorFactor τ 0 * pairColorFactor τ 1 * pairColorFactor τ 2 * pairColorFactor τ 3) := rfl
  rw [hp, v0, v1, v2, v3, v4, p0, p1, p2, p3, pA, pB, pg, hG, n1Color]
  ring

/-- **[R.15a.3.E.h2n12e]** Target factor of an extension, vertex `R`: that of the tree at loop momenta that give the
same target-leg momenta. -/
theorem targetFactor_n1RExt (f g : Fin nf) (k : Kin nf) (R : MomentumRouting (catEarsVertexRightFG f g))
    (R' : MomentumRouting (catEarsFGCut1 g f)) (L : FullLoop (catEarsVertexRightFG f g))
    (L' : FullLoop (catEarsFGCut1 g f))
    (h0 : (Term.base k R).propMom 0 L = (Term.base k R').propMom 0 L')
    (h1 : (Term.base k R).propMom 1 L = (Term.base k R').propMom 1 L')
    (h2 : (Term.base k R).propMom 2 L = (Term.base k R').propMom 2 L')
    (h3 : (Term.base k R).propMom 3 L = (Term.base k R').propMom 3 L')
    (τ : Assign (catEarsFGCut1 g f)) (a4 : HIdx (catEarsVertexRightFG f g) 6)
    (a5 : HIdx (catEarsVertexRightFG f g) 7) (a8 : HIdx (catEarsVertexRightFG f g) 8)
    (a10 : HIdx (catEarsVertexRightFG f g) 10) (a12 : HIdx (catEarsVertexRightFG f g) 12)
    (a13 : HIdx (catEarsVertexRightFG f g) 13) :
    targetFactor (Term.base k R) (n1RExt f g τ a4 a5 a8 a10 a12 a13) L 0 = targetFactor (Term.base k R') τ L' 0 := by
  have hf := f.isLt
  have hg := g.isLt
  have e1 : targetFactorEdges (Term.base k R) 0 = [0, 1, 2, 3] := by
    have hl : hList (catEarsVertexRightFG f g) 0 = [0, 1, 2, 3] := by
      simp [hList, List.finRange_succ]
    simp only [targetFactorEdges, hl, List.length_cons, List.length_nil]
    rw [ite_eq_left_of_eq_true _ _ (by simp)]
    exact List.mergeSort_of_pairwise (by simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true, targetLegOrderKey]; simp; first | done | omega | (refine ⟨⟨by omega, by omega⟩, ?_, ?_⟩ <;> nlinarith))
  have e2 : targetFactorEdges (Term.base k R') 0 = [0, 1, 2, 3] := by
    have hl : hList (catEarsFGCut1 g f) 0 = [0, 1, 2, 3] := by
      simp [hList, List.finRange_succ]
    simp only [targetFactorEdges, hl, List.length_cons, List.length_nil]
    rw [ite_eq_left_of_eq_true _ _ (by simp)]
    exact List.mergeSort_of_pairwise (by simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true, targetLegOrderKey]; simp; first | done | omega | (refine ⟨⟨by omega, by omega⟩, ?_, ?_⟩ <;> nlinarith))
  unfold targetFactor
  rw [fermionOrderSign_catEarsVertexRightFG f g _ e1, fermionOrderSign_catEarsFGCut1 g f _ e2, e1, e2]
  refine congrArg (fun z : ℂ => 1 * z) ?_
  unfold targetFactorOn
  have k1 : (Term.base k R).kin = k := rfl
  have k2 : (Term.base k R').kin = k := rfl
  have b1 : (Term.base k R).blobMap = none := rfl
  have b2 : (Term.base k R').blobMap = none := rfl
  simp only [k1, k2, b1, b2, reduceCtorEq, ite_false]
  congr 1
  · funext j; fin_cases j <;> first | exact h0 | exact h1 | exact congrArg lcNeg h2 | exact congrArg lcNeg h3 | simp [h0, h1, h2, h3]
  · funext j; fin_cases j <;> rfl
  · funext j; fin_cases j <;> rfl

/-- **[R.15a.3.E.h2n12f] The label sum of N1, vertex `R`, over the inner half-edges** gives `C_F` times the tree
summand: any function of the target labels, i.e. of the tree assignment, may multiply it. -/
theorem n1R_sum_assign (f g : Fin nf) (k : Kin nf) (R : MomentumRouting (catEarsVertexRightFG f g))
    (R' : MomentumRouting (catEarsFGCut1 g f)) (F : Assign (catEarsVertexRightFG f g) → ℂ)
    (F' : Assign (catEarsFGCut1 g f) → ℂ)
    (hF : ∀ τ a4 a5 a8 a10 a12 a13, F (n1RExt f g τ a4 a5 a8 a10 a12 a13) = F' τ) :
    ∑ σ ∈ Finset.univ.filter (fun σ : Assign (catEarsVertexRightFG f g) => tgtSpinOnly σ),
        colorFactorD (Term.base k R) σ * F σ =
      FR.CF * ∑ τ ∈ Finset.univ.filter (fun τ : Assign (catEarsFGCut1 g f) => tgtSpinOnly τ),
        colorFactorD (Term.base k R') τ * F' τ := by
  classical
  rw [Finset.sum_filter, Finset.sum_filter, ← Equiv.sum_comp (n1REquiv f g), Fintype.sum_prod_type,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  have hc : colorFactorD (Term.base k R') τ = treeColorRest τ 4 5 *
      (1 : Matrix (Fin 3) (Fin 3) ℂ) (col3 (.quark f) (τ 6).2) (col3 (.antiquark f) (τ 7).2) :=
    colorFactorD_tree_6 g f k R' τ
  by_cases hτ : tgtSpinOnly τ
  · have hs := n1_label_sum (Equiv.refl _ : HIdx (catEarsVertexRightFG f g) 6 ≃ Fin 4 × Fin 3)
      (Equiv.refl _ : HIdx (catEarsVertexRightFG f g) 7 ≃ Fin 4 × Fin 3)
      (Equiv.refl _ : HIdx (catEarsVertexRightFG f g) 8 ≃ Fin 4 × Fin 3)
      (Equiv.refl _ : HIdx (catEarsVertexRightFG f g) 10 ≃ Fin 4 × Model.SM.Adj)
      (Equiv.refl _ : HIdx (catEarsVertexRightFG f g) 12 ≃ Fin 4 × Fin 3)
      (Equiv.refl _ : HIdx (catEarsVertexRightFG f g) 13 ≃ Fin 4 × Model.SM.Adj)
      (col3 (.quark f) (τ 6).2) (col3 (.antiquark f) (τ 7).2) (treeColorRest τ 4 5) (F' τ)
    rw [ite_eq_left_of_eq_true _ _ (eq_true hτ), hc]
    refine Eq.trans ?_ (hs.trans (by ring))
    simp only [Fintype.sum_prod_type (α₁ := HIdx (catEarsVertexRightFG f g) _)]
    refine Finset.sum_congr rfl fun a4 _ => Finset.sum_congr rfl fun a5 _ => Finset.sum_congr rfl fun a8 _ =>
      Finset.sum_congr rfl fun a10 _ => Finset.sum_congr rfl fun a12 _ => Finset.sum_congr rfl fun a13 _ => ?_
    have h1 := tgtSpinOnly_n1RExt f g τ a4 a5 a8 a10 a12 a13
    have h2 := colorFactorD_n1RExt f g k R τ a4 a5 a8 a10 a12 a13
    change (if tgtSpinOnly (n1RExt f g τ a4 a5 a8 a10 a12 a13) then
      colorFactorD (Term.base k R) (n1RExt f g τ a4 a5 a8 a10 a12 a13) * F (n1RExt f g τ a4 a5 a8 a10 a12 a13) else 0) = _
    rw [h2, hF]
    exact if_congr (h1.trans (and_iff_right hτ)) rfl rfl
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hτ), mul_zero]
    refine Finset.sum_eq_zero fun a _ => ite_eq_right_of_eq_false _ _ (eq_false fun h => hτ ?_)
    exact ((tgtSpinOnly_n1RExt f g τ _ _ _ _ _ _).1 h).1

end DISFact.CtGraphs
