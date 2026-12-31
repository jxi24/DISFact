import DISFact.Assembly.UVVertexTreeColorRest
import DISFact.Assembly.UVStruckPre

/-!
# [R.15a.3.p3.s47]–[R.15a.3.p3.s49] The label sums of the struck-line graphs (B95)

As [R.15a.3.p2.v200] for the vertex graphs: the inner labels give `Σ_a t^a t^a = C_F`, the rest is the handbag. The side
`s` of the loop vertices `3`, `4` is a variable, so one lemma covers both cuts of a flow.
-/

namespace DISFact.CtGraphs

open DISFact.GE

variable {nf : ℕ}

/-- **[R.15a.3.p3.s47]** Colour of the two gluon vertices on the cut line (quark flow), outer labels `x, y`. -/
noncomputable def struckColor (x y c11 c7 : Fin 3) (a : Model.SM.Adj) (c8 c4 : Fin 3) (b : Model.SM.Adj) : ℂ :=
  (1 : Matrix (Fin 3) (Fin 3) ℂ) x c11 * Model.SM.qqg_color (fun _ => a) c7 c8 * Model.SM.qqg_color (fun _ => b) c4 y *
    ((if c4 = c8 then 1 else 0) * (if b = a then 1 else 0) * (if c7 = c11 then 1 else 0))

/-- **[R.15a.3.p3.s47]** The same for the antiquark flow. -/
noncomputable def struckColorA (x y c11 c7 : Fin 3) (a : Model.SM.Adj) (c8 c4 : Fin 3) (b : Model.SM.Adj) : ℂ :=
  (1 : Matrix (Fin 3) (Fin 3) ℂ) c11 y * Model.SM.qqg_color (fun _ => a) c8 c7 * Model.SM.qqg_color (fun _ => b) x c4 *
    ((if c4 = c8 then 1 else 0) * (if b = a then 1 else 0) * (if c7 = c11 then 1 else 0))

/-- **[R.15a.3.p3.s47]** `Σ_a t^a t^a = C_F`, both flows. -/
theorem sum_struckColor (x y : Fin 3) :
    (∑ c11, ∑ c7, ∑ a, ∑ c8, ∑ c4, ∑ b, struckColor x y c11 c7 a c8 c4 b =
      FR.CF * (1 : Matrix (Fin 3) (Fin 3) ℂ) x y) ∧
    ∑ c11, ∑ c7, ∑ a, ∑ c8, ∑ c4, ∑ b, struckColorA x y c11 c7 a c8 c4 b =
      FR.CF * (1 : Matrix (Fin 3) (Fin 3) ℂ) x y := by
  have h2 := congrFun (congrFun (SU3.su3.casimir_fundamental (by norm_num)) x) y
  constructor
  · refine Eq.trans (b := ∑ a, ∑ c, SU3.su3.t a x c * SU3.su3.t a c y) ?_
      (by simpa [Matrix.sum_apply, Matrix.mul_apply, FR.CF] using h2)
    rw [Finset.sum_eq_single x (fun c5 _ h => by simp [struckColor, Matrix.one_apply, h.symm]) (by simp),
      Finset.sum_eq_single x (fun c8 _ h => by simp [struckColor, h]) (by simp)]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_eq_single c (fun c12 _ h => by simp [struckColor, h]) (by simp),
      Finset.sum_eq_single a (fun b _ h => by simp [struckColor, h]) (by simp)]
    simp only [struckColor, Matrix.one_apply_eq, if_true, mul_one, one_mul]
    rfl
  · refine Eq.trans (b := ∑ a, ∑ c, SU3.su3.t a x c * SU3.su3.t a c y) ?_
      (by simpa [Matrix.sum_apply, Matrix.mul_apply, FR.CF] using h2)
    rw [Finset.sum_eq_single y (fun c5 _ h => by simp [struckColorA, Matrix.one_apply, h]) (by simp),
      Finset.sum_eq_single y (fun c8 _ h => by simp [struckColorA, h]) (by simp)]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_eq_single c (fun c12 _ h => by simp [struckColorA, h]) (by simp),
      Finset.sum_eq_single a (fun b _ h => by simp [struckColorA, h]) (by simp)]
    simp only [struckColorA, Matrix.one_apply_eq, if_true, mul_one, one_mul]
    exact mul_comm _ _

/-- **[R.15a.3.p3.s47]** A sum over six inner labels with spins fixed to `0` (as [R.15a.3.E.h2n12g]). -/
theorem struck_label_sum {A B C D E G : Type*} [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype E] [Fintype G]
    (e1 : A ≃ Fin 4 × Fin 3) (e2 : B ≃ Fin 4 × Fin 3) (e3 : C ≃ Fin 4 × Model.SM.Adj) (e4 : D ≃ Fin 4 × Fin 3)
    (e5 : E ≃ Fin 4 × Fin 3) (e6 : G ≃ Fin 4 × Model.SM.Adj) (W X : ℂ)
    (K : Fin 3 → Fin 3 → Model.SM.Adj → Fin 3 → Fin 3 → Model.SM.Adj → ℂ) :
    ∑ a1, ∑ a2, ∑ a3, ∑ a4, ∑ a5, ∑ a6,
      (if (e1 a1).1 = 0 ∧ (e2 a2).1 = 0 ∧ (e3 a3).1 = 0 ∧ (e4 a4).1 = 0 ∧ (e5 a5).1 = 0 ∧ (e6 a6).1 = 0 then
        W * K (e1 a1).2 (e2 a2).2 (e3 a3).2 (e4 a4).2 (e5 a5).2 (e6 a6).2 * X else 0) =
      W * (∑ c1, ∑ c2, ∑ c3, ∑ c4, ∑ c5, ∑ c6, K c1 c2 c3 c4 c5 c6) * X := by
  simp only [ite_and, Finset.sum_ite_irrel, Finset.sum_const_zero]
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [← sum_spin_zero e1]
  refine Finset.sum_congr rfl fun a1 _ => if_congr Iff.rfl ?_ rfl
  rw [← sum_spin_zero e2]
  refine Finset.sum_congr rfl fun a2 _ => if_congr Iff.rfl ?_ rfl
  rw [← sum_spin_zero e3]
  refine Finset.sum_congr rfl fun a3 _ => if_congr Iff.rfl ?_ rfl
  rw [← sum_spin_zero e4]
  refine Finset.sum_congr rfl fun a4 _ => if_congr Iff.rfl ?_ rfl
  rw [← sum_spin_zero e5]
  refine Finset.sum_congr rfl fun a5 _ => if_congr Iff.rfl ?_ rfl
  rw [← sum_spin_zero e6]

/-- **[R.15a.3.p3.s48]** The quark-flow graph with the loop vertices on the side `s`: `selfEnergyCutLeft f` for
`s = true`, `selfEnergyCutRight f` for `s = false`. -/
abbrev struckQ (f : Fin nf) (s : Bool) : CutGraph nf := ⟨(selfEnergyCutLeft f).g, ![true, true, false, s, s]⟩

/-- **[R.15a.3.p3.s49]** The antiquark-flow graph with the loop vertices on the side `s`. -/
abbrev struckA (f : Fin nf) (s : Bool) : CutGraph nf := ⟨(antiSelfEnergyCutLeft f).g, ![true, true, false, s, s]⟩

/-- **[R.15a.3.p3.s48]** Extension of a handbag assignment to `struckQ`. -/
def sQExt (f : Fin nf) (s : Bool) (τ : Assign (handbag f)) (b11 : HIdx (struckQ f s) 11) (b7 : HIdx (struckQ f s) 7) (b9 : HIdx (struckQ f s) 9) (b8 : HIdx (struckQ f s) 8) (b4 : HIdx (struckQ f s) 4) (b6 : HIdx (struckQ f s) 6) : Assign (struckQ f s) := fun h =>
  match h with
  | ⟨0, _⟩ => τ 0
  | ⟨1, _⟩ => τ 1
  | ⟨2, _⟩ => τ 2
  | ⟨3, _⟩ => τ 3
  | ⟨4, _⟩ => b4
  | ⟨5, _⟩ => τ 5
  | ⟨6, _⟩ => b6
  | ⟨7, _⟩ => b7
  | ⟨8, _⟩ => b8
  | ⟨9, _⟩ => b9
  | ⟨10, _⟩ => τ 4
  | ⟨11, _⟩ => b11
  | ⟨n + 12, hn⟩ => absurd hn (by simp)

/-- **[R.15a.3.p3.s48]** Restriction to the handbag. -/
def sQRes (f : Fin nf) (s : Bool) (σ : Assign (struckQ f s)) : Assign (handbag f) := fun h =>
  match h with
  | ⟨0, _⟩ => σ 0
  | ⟨1, _⟩ => σ 1
  | ⟨2, _⟩ => σ 2
  | ⟨3, _⟩ => σ 3
  | ⟨4, _⟩ => σ 10
  | ⟨5, _⟩ => σ 5
  | ⟨n + 6, hn⟩ => absurd hn (by simp)

/-- **[R.15a.3.p3.s48]** Assignments of `struckQ` = handbag assignments × inner labels. -/
def sQEquiv (f : Fin nf) (s : Bool) : Assign (handbag f) × (HIdx (struckQ f s) 11 × HIdx (struckQ f s) 7 × HIdx (struckQ f s) 9 ×
    HIdx (struckQ f s) 8 × HIdx (struckQ f s) 4 × HIdx (struckQ f s) 6) ≃ Assign (struckQ f s) where
  toFun p := sQExt f s p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2
  invFun σ := (sQRes f s σ, σ 11, σ 7, σ 9, σ 8, σ 4, σ 6)
  left_inv := by
    rintro ⟨τ, a⟩
    refine Prod.ext (funext fun h => ?_) rfl
    fin_cases h <;> rfl
  right_inv σ := by
    funext h
    fin_cases h <;> rfl

/-- **[R.15a.3.p3.s48]** The target-spin filter on an extension. -/
theorem tgtSpinOnly_sQExt (f : Fin nf) (s : Bool) (τ : Assign (handbag f)) (b11 : HIdx (struckQ f s) 11) (b7 : HIdx (struckQ f s) 7) (b9 : HIdx (struckQ f s) 9) (b8 : HIdx (struckQ f s) 8) (b4 : HIdx (struckQ f s) 4) (b6 : HIdx (struckQ f s) 6) :
    tgtSpinOnly (sQExt f s τ b11 b7 b9 b8 b4 b6) ↔ tgtSpinOnly τ ∧
      (spin4 (.antiquark f) b11.1 = 0 ∧ spin4 (.quark f) b7.1 = 0 ∧ spin4 (.gluon : FieldKind nf) b9.1 = 0 ∧
        spin4 (.antiquark f) b8.1 = 0 ∧ spin4 (.quark f) b4.1 = 0 ∧ spin4 (.gluon : FieldKind nf) b6.1 = 0) := by
  constructor
  · intro H
    refine ⟨fun h hh => ?_, H 11 (by simp), H 7 (by simp), H 9 (by simp), H 8 (by simp), H 4 (by simp), H 6 (by simp)⟩
    fin_cases h <;> first | exact absurd rfl hh | exact H 2 (by simp) | exact H 3 (by simp) | exact H 10 (by simp) | exact H 5 (by simp)
  · rintro ⟨H, h11, h7, h9, h8, h4, h6⟩ h hh
    fin_cases h <;> first | exact absurd rfl hh | exact h11 | exact h7 | exact h9 | exact h8 | exact h4 | exact h6 |
      exact H 2 (by simp) | exact H 3 (by simp) | exact H 4 (by simp) | exact H 5 (by simp)

/-- **[R.15a.3.p3.s48]** Colour factor of an extension. -/
theorem colorFactorD_sQExt (f : Fin nf) (s : Bool) (k : Kin nf) (R : MomentumRouting (struckQ f s)) (τ : Assign (handbag f))
    (b11 : HIdx (struckQ f s) 11) (b7 : HIdx (struckQ f s) 7) (b9 : HIdx (struckQ f s) 9) (b8 : HIdx (struckQ f s) 8) (b4 : HIdx (struckQ f s) 4) (b6 : HIdx (struckQ f s) 6) :
    colorFactorD (Term.base k R) (sQExt f s τ b11 b7 b9 b8 b4 b6) =
      vRRest τ * struckColor (col3 (.quark f) (τ 4).2) (col3 (.antiquark f) (τ 5).2) (col3 (.antiquark f) b11.2) (col3 (.quark f) b7.2)
        (adjOf (.gluon : FieldKind nf) b9.2) (col3 (.antiquark f) b8.2) (col3 (.quark f) b4.2) (adjOf (.gluon : FieldKind nf) b6.2) := by
  have v0 : vertexColorFactor (Term.base k R) (sQExt f s τ b11 b7 b9 b8 b4 b6) 0 = 1 := rfl
  have v1 : vertexColorFactor (Term.base k R) (sQExt f s τ b11 b7 b9 b8 b4 b6) 1 = (1 : Matrix (Fin 3) (Fin 3) ℂ) (col3 (.quark f) (τ 2).2) (col3 (.antiquark f) (τ 3).2) := by
    simp [vertexColorFactor, slotHE, hList, findField, List.finRange_succ,
      Model.SM.lineRule, Model.SM.slotKinds, isPdfOp, Matrix.cons_val, slotField, Model.SM.qqg_color, FieldKind.dual]
    rfl
  have v2 : vertexColorFactor (Term.base k R) (sQExt f s τ b11 b7 b9 b8 b4 b6) 2 = (1 : Matrix (Fin 3) (Fin 3) ℂ) (col3 (.quark f) (τ 4).2) (col3 (.antiquark f) b11.2) := by
    simp [vertexColorFactor, slotHE, hList, findField, List.finRange_succ,
      Model.SM.lineRule, Model.SM.slotKinds, isPdfOp, Matrix.cons_val, slotField, Model.SM.qqg_color, FieldKind.dual]
    rfl
  have v3 : vertexColorFactor (Term.base k R) (sQExt f s τ b11 b7 b9 b8 b4 b6) 3 =
      Model.SM.qqg_color (fun _ => adjOf (.gluon : FieldKind nf) b6.2) (col3 (.quark f) b4.2) (col3 (.antiquark f) (τ 5).2) := by
    simp [vertexColorFactor, slotHE, hList, findField, List.finRange_succ,
      Model.SM.lineRule, Model.SM.slotKinds, isPdfOp, Matrix.cons_val, slotField, Model.SM.qqg_color, FieldKind.dual]
    rfl
  have v4 : vertexColorFactor (Term.base k R) (sQExt f s τ b11 b7 b9 b8 b4 b6) 4 =
      Model.SM.qqg_color (fun _ => adjOf (.gluon : FieldKind nf) b9.2) (col3 (.quark f) b7.2) (col3 (.antiquark f) b8.2) := by
    simp [vertexColorFactor, slotHE, hList, findField, List.finRange_succ,
      Model.SM.lineRule, Model.SM.slotKinds, isPdfOp, Matrix.cons_val, slotField, Model.SM.qqg_color, FieldKind.dual]
    rfl
  rw [colorFactorD_eq_prod, Fin.prod_univ_five]
  have hp : (∏ h ∈ Finset.univ.filter (fun h : Fin (struckQ f s).g.nH => h < (struckQ f s).g.pair h),
      pairColorFactor (sQExt f s τ b11 b7 b9 b8 b4 b6) h) =
      (pairColorFactor (sQExt f s τ b11 b7 b9 b8 b4 b6) 0 * pairColorFactor (sQExt f s τ b11 b7 b9 b8 b4 b6) 1 *
        pairColorFactor (sQExt f s τ b11 b7 b9 b8 b4 b6) 2) *
      (pairColorFactor (sQExt f s τ b11 b7 b9 b8 b4 b6) 4 * pairColorFactor (sQExt f s τ b11 b7 b9 b8 b4 b6) 6 *
        pairColorFactor (sQExt f s τ b11 b7 b9 b8 b4 b6) 7) := by
    simp [Finset.prod_filter, Fin.prod_univ_succ]
    ring
  have p0 : pairColorFactor (sQExt f s τ b11 b7 b9 b8 b4 b6) 0 = pairColorFactor τ 0 := rfl
  have p1 : pairColorFactor (sQExt f s τ b11 b7 b9 b8 b4 b6) 1 = pairColorFactor τ 1 := rfl
  have p2 : pairColorFactor (sQExt f s τ b11 b7 b9 b8 b4 b6) 2 = pairColorFactor τ 2 := rfl
  have p4 : pairColorFactor (sQExt f s τ b11 b7 b9 b8 b4 b6) 4 =
    if col3 (.quark f) b4.2 = col3 (.antiquark f) b8.2 then 1 else 0 := rfl
  have p6 : pairColorFactor (sQExt f s τ b11 b7 b9 b8 b4 b6) 6 =
    if adjOf (.gluon : FieldKind nf) b6.2 = adjOf (.gluon : FieldKind nf) b9.2 then 1 else 0 := rfl
  have p7 : pairColorFactor (sQExt f s τ b11 b7 b9 b8 b4 b6) 7 =
    if col3 (.quark f) b7.2 = col3 (.antiquark f) b11.2 then 1 else 0 := rfl
  rw [hp, v0, v1, v2, v3, v4, p0, p1, p2, p4, p6, p7, struckColor, vRRest]
  ring

/-- **[R.15a.3.p3.s48]** The label sum over the inner half-edges gives `C_F` times the handbag summand. -/
theorem sQ_sum_assign (f : Fin nf) (s : Bool) (k k' : Kin nf) (R : MomentumRouting (struckQ f s))
    (R' : MomentumRouting (handbag f)) (F : Assign (struckQ f s) → ℂ) (F' : Assign (handbag f) → ℂ)
    (hF : ∀ τ b11 b7 b9 b8 b4 b6, F (sQExt f s τ b11 b7 b9 b8 b4 b6) = F' τ) :
    ∑ σ ∈ Finset.univ.filter (fun σ : Assign (struckQ f s) => tgtSpinOnly σ), colorFactorD (Term.base k R) σ * F σ =
      FR.CF * ∑ τ ∈ Finset.univ.filter (fun τ : Assign (handbag f) => tgtSpinOnly τ),
        colorFactorD (Term.base k' R') τ * F' τ := by
  classical
  rw [Finset.sum_filter, Finset.sum_filter, ← Equiv.sum_comp (sQEquiv f s), Fintype.sum_prod_type,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  have hc := colorFactorD_vRBag f k' R' τ
  by_cases hτ : tgtSpinOnly τ
  · have hs := struck_label_sum (Equiv.refl _ : HIdx (struckQ f s) 11 ≃ Fin 4 × Fin 3)
      (Equiv.refl _ : HIdx (struckQ f s) 7 ≃ Fin 4 × Fin 3)
      (Equiv.refl _ : HIdx (struckQ f s) 9 ≃ Fin 4 × Model.SM.Adj)
      (Equiv.refl _ : HIdx (struckQ f s) 8 ≃ Fin 4 × Fin 3)
      (Equiv.refl _ : HIdx (struckQ f s) 4 ≃ Fin 4 × Fin 3)
      (Equiv.refl _ : HIdx (struckQ f s) 6 ≃ Fin 4 × Model.SM.Adj) (vRRest τ) (F' τ)
      (struckColor (col3 (.quark f) (τ 4).2) (col3 (.antiquark f) (τ 5).2))
    rw [(sum_struckColor _ _).1] at hs
    rw [ite_eq_left_of_eq_true _ _ (eq_true hτ), hc]
    refine Eq.trans ?_ (hs.trans (by ring))
    simp only [Fintype.sum_prod_type (α₁ := HIdx (struckQ f s) _)]
    refine Finset.sum_congr rfl fun b11 _ => Finset.sum_congr rfl fun b7 _ => Finset.sum_congr rfl fun b9 _ =>
      Finset.sum_congr rfl fun b8 _ => Finset.sum_congr rfl fun b4 _ => Finset.sum_congr rfl fun b6 _ => ?_
    have h1 := tgtSpinOnly_sQExt f s τ b11 b7 b9 b8 b4 b6
    have h2 := colorFactorD_sQExt f s k R τ b11 b7 b9 b8 b4 b6
    change (if tgtSpinOnly (sQExt f s τ b11 b7 b9 b8 b4 b6) then
      colorFactorD (Term.base k R) (sQExt f s τ b11 b7 b9 b8 b4 b6) * F (sQExt f s τ b11 b7 b9 b8 b4 b6) else 0) = _
    rw [h2, hF]
    exact if_congr (h1.trans (and_iff_right hτ)) rfl rfl
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hτ), mul_zero]
    refine Finset.sum_eq_zero fun a _ => ite_eq_right_of_eq_false _ _ (eq_false fun h => hτ ?_)
    exact ((tgtSpinOnly_sQExt f s τ _ _ _ _ _ _).1 h).1

/-- **[R.15a.3.p3.s48]** The target factor of an extension. -/
theorem targetFactor_sQExt (f : Fin nf) (s : Bool) (t : Term (struckQ f s)) (t' : Term (handbag f)) (hk : t.kin = t'.kin)
    (hb : t.blobMap = none) (hb' : t'.blobMap = none) (L : FullLoop (struckQ f s)) (L' : FullLoop (handbag f))
    (h0 : t.vertexMom 0 L = t'.vertexMom 0 L') (h1 : t.vertexMom 1 L = t'.vertexMom 1 L') (τ : Assign (handbag f))
    (b11 : HIdx (struckQ f s) 11) (b7 : HIdx (struckQ f s) 7) (b9 : HIdx (struckQ f s) 9) (b8 : HIdx (struckQ f s) 8) (b4 : HIdx (struckQ f s) 4) (b6 : HIdx (struckQ f s) 6) :
    targetFactor t (sQExt f s τ b11 b7 b9 b8 b4 b6) L 0 = targetFactor t' τ L' 0 := by
  have e1 : targetFactorEdges t 0 = [0, 1] := by
    have hl : hList (struckQ f s) 0 = [0, 1] := by simp (config := {decide := true}) [hList, List.finRange_succ]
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

/-- **[R.15a.3.p3.s48] The label sum of `struckQ`**, both cuts: `C_F` times the handbag sum at the target-leg momentum `m`. -/
theorem sQ_sum_amp (f : Fin nf) (s : Bool) (t t' : Term (struckQ f s)) (hb : t.blobMap = none) (L : FullLoop (struckQ f s))
    (m : LC) (h0 : t.vertexMom 0 L = m) (h1 : t.vertexMom 1 L = lcNeg m) (N : Matrix (Fin 4) (Fin 4) ℂ) :
    ∑ σ ∈ Finset.univ.filter (fun σ : Assign (struckQ f s) => tgtSpinOnly σ),
      colorFactorD t' σ * targetFactor t σ L 0 * N (spin4 ((struckQ f s).g.field 1) (σ 1).1) (spin4 ((struckQ f s).g.field 0) (σ 0).1) =
      FR.CF * ∑ x : Fin 3 × Fin 4 × Fin 4, handbagAmp t.kin f m m x * N x.2.2 x.2.1 := by
  obtain ⟨S, K, e0, e1⟩ := exists_handbag_point f t.kin m
  obtain ⟨R', L', e0', e1'⟩ : ∃ (R' : MomentumRouting (handbag f)) (L' : FullLoop (handbag f)),
      (Term.base t.kin R').vertexMom 0 L' = m ∧ (Term.base t.kin R').vertexMom 1 L' = lcNeg m :=
    ⟨{ S with }, K, e0, e1⟩
  have hs := (sum_bornHandbag f (Term.base t.kin R') (Term.base t.kin { S with }) (Term.base t.kin R') (Term.base t.kin { S with })
    rfl rfl L' K N).1
  rw [e0', e1', lcNeg_lcNeg_eq] at hs
  refine Eq.trans ?_ (congrArg (FR.CF * ·) hs)
  have h := sQ_sum_assign f s t'.kin t.kin t'.route R'
    (fun σ => targetFactor t σ L 0 * N (spin4 (FieldKind.antiquark f) (σ 1).1) (spin4 (FieldKind.quark f) (σ 0).1))
    (fun τ => targetFactor (Term.base t.kin R') τ L' 0 * N (spin4 (FieldKind.antiquark f) (τ 1).1) (spin4 (FieldKind.quark f) (τ 0).1))
    (fun τ b11 b7 b9 b8 b4 b6 => by
      rw [targetFactor_sQExt f s t (Term.base t.kin R') rfl hb rfl L L' (h0.trans e0'.symm) (h1.trans e1'.symm)]
      rfl)
  simp only [← mul_assoc] at h
  refine Eq.trans (Finset.sum_congr rfl fun σ _ => ?_) h
  rw [colorFactorD_congr t' (Term.base t'.kin t'.route) σ rfl]
  rfl

/-- **[R.15a.3.p3.s49]** Extension of a handbag assignment to `struckA`. -/
def sAExt (f : Fin nf) (s : Bool) (τ : Assign (antiHandbagB f)) (b11 : HIdx (struckA f s) 11) (b7 : HIdx (struckA f s) 7) (b9 : HIdx (struckA f s) 9) (b8 : HIdx (struckA f s) 8) (b4 : HIdx (struckA f s) 4) (b6 : HIdx (struckA f s) 6) : Assign (struckA f s) := fun h =>
  match h with
  | ⟨0, _⟩ => τ 0
  | ⟨1, _⟩ => τ 1
  | ⟨2, _⟩ => τ 2
  | ⟨3, _⟩ => τ 3
  | ⟨4, _⟩ => b4
  | ⟨5, _⟩ => τ 5
  | ⟨6, _⟩ => b6
  | ⟨7, _⟩ => b7
  | ⟨8, _⟩ => b8
  | ⟨9, _⟩ => b9
  | ⟨10, _⟩ => τ 4
  | ⟨11, _⟩ => b11
  | ⟨n + 12, hn⟩ => absurd hn (by simp)

/-- **[R.15a.3.p3.s49]** Restriction to the handbag. -/
def sARes (f : Fin nf) (s : Bool) (σ : Assign (struckA f s)) : Assign (antiHandbagB f) := fun h =>
  match h with
  | ⟨0, _⟩ => σ 0
  | ⟨1, _⟩ => σ 1
  | ⟨2, _⟩ => σ 2
  | ⟨3, _⟩ => σ 3
  | ⟨4, _⟩ => σ 10
  | ⟨5, _⟩ => σ 5
  | ⟨n + 6, hn⟩ => absurd hn (by simp)

/-- **[R.15a.3.p3.s49]** Assignments of `struckA` = handbag assignments × inner labels. -/
def sAEquiv (f : Fin nf) (s : Bool) : Assign (antiHandbagB f) × (HIdx (struckA f s) 11 × HIdx (struckA f s) 7 × HIdx (struckA f s) 9 ×
    HIdx (struckA f s) 8 × HIdx (struckA f s) 4 × HIdx (struckA f s) 6) ≃ Assign (struckA f s) where
  toFun p := sAExt f s p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2
  invFun σ := (sARes f s σ, σ 11, σ 7, σ 9, σ 8, σ 4, σ 6)
  left_inv := by
    rintro ⟨τ, a⟩
    refine Prod.ext (funext fun h => ?_) rfl
    fin_cases h <;> rfl
  right_inv σ := by
    funext h
    fin_cases h <;> rfl

/-- **[R.15a.3.p3.s49]** The target-spin filter on an extension. -/
theorem tgtSpinOnly_sAExt (f : Fin nf) (s : Bool) (τ : Assign (antiHandbagB f)) (b11 : HIdx (struckA f s) 11) (b7 : HIdx (struckA f s) 7) (b9 : HIdx (struckA f s) 9) (b8 : HIdx (struckA f s) 8) (b4 : HIdx (struckA f s) 4) (b6 : HIdx (struckA f s) 6) :
    tgtSpinOnly (sAExt f s τ b11 b7 b9 b8 b4 b6) ↔ tgtSpinOnly τ ∧
      (spin4 (.quark f) b11.1 = 0 ∧ spin4 (.antiquark f) b7.1 = 0 ∧ spin4 (.gluon : FieldKind nf) b9.1 = 0 ∧
        spin4 (.quark f) b8.1 = 0 ∧ spin4 (.antiquark f) b4.1 = 0 ∧ spin4 (.gluon : FieldKind nf) b6.1 = 0) := by
  constructor
  · intro H
    refine ⟨fun h hh => ?_, H 11 (by simp), H 7 (by simp), H 9 (by simp), H 8 (by simp), H 4 (by simp), H 6 (by simp)⟩
    fin_cases h <;> first | exact absurd rfl hh | exact H 2 (by simp) | exact H 3 (by simp) | exact H 10 (by simp) | exact H 5 (by simp)
  · rintro ⟨H, h11, h7, h9, h8, h4, h6⟩ h hh
    fin_cases h <;> first | exact absurd rfl hh | exact h11 | exact h7 | exact h9 | exact h8 | exact h4 | exact h6 |
      exact H 2 (by simp) | exact H 3 (by simp) | exact H 4 (by simp) | exact H 5 (by simp)

/-- **[R.15a.3.p3.s49]** Colour factor of an extension. -/
theorem colorFactorD_sAExt (f : Fin nf) (s : Bool) (k : Kin nf) (R : MomentumRouting (struckA f s)) (τ : Assign (antiHandbagB f))
    (b11 : HIdx (struckA f s) 11) (b7 : HIdx (struckA f s) 7) (b9 : HIdx (struckA f s) 9) (b8 : HIdx (struckA f s) 8) (b4 : HIdx (struckA f s) 4) (b6 : HIdx (struckA f s) 6) :
    colorFactorD (Term.base k R) (sAExt f s τ b11 b7 b9 b8 b4 b6) =
      aRRest τ * struckColorA (col3 (.quark f) (τ 5).2) (col3 (.antiquark f) (τ 4).2) (col3 (.quark f) b11.2) (col3 (.antiquark f) b7.2)
        (adjOf (.gluon : FieldKind nf) b9.2) (col3 (.quark f) b8.2) (col3 (.antiquark f) b4.2) (adjOf (.gluon : FieldKind nf) b6.2) := by
  have v0 : vertexColorFactor (Term.base k R) (sAExt f s τ b11 b7 b9 b8 b4 b6) 0 = 1 := rfl
  have v1 : vertexColorFactor (Term.base k R) (sAExt f s τ b11 b7 b9 b8 b4 b6) 1 = (1 : Matrix (Fin 3) (Fin 3) ℂ) (col3 (.quark f) (τ 3).2) (col3 (.antiquark f) (τ 2).2) := by
    simp [vertexColorFactor, slotHE, hList, findField, List.finRange_succ,
      Model.SM.lineRule, Model.SM.slotKinds, isPdfOp, Matrix.cons_val, slotField, Model.SM.qqg_color, FieldKind.dual]
    rfl
  have v2 : vertexColorFactor (Term.base k R) (sAExt f s τ b11 b7 b9 b8 b4 b6) 2 = (1 : Matrix (Fin 3) (Fin 3) ℂ) (col3 (.quark f) b11.2) (col3 (.antiquark f) (τ 4).2) := by
    simp [vertexColorFactor, slotHE, hList, findField, List.finRange_succ,
      Model.SM.lineRule, Model.SM.slotKinds, isPdfOp, Matrix.cons_val, slotField, Model.SM.qqg_color, FieldKind.dual]
    rfl
  have v3 : vertexColorFactor (Term.base k R) (sAExt f s τ b11 b7 b9 b8 b4 b6) 3 =
      Model.SM.qqg_color (fun _ => adjOf (.gluon : FieldKind nf) b6.2) (col3 (.quark f) (τ 5).2) (col3 (.antiquark f) b4.2) := by
    simp [vertexColorFactor, slotHE, hList, findField, List.finRange_succ,
      Model.SM.lineRule, Model.SM.slotKinds, isPdfOp, Matrix.cons_val, slotField, Model.SM.qqg_color, FieldKind.dual]
    rfl
  have v4 : vertexColorFactor (Term.base k R) (sAExt f s τ b11 b7 b9 b8 b4 b6) 4 =
      Model.SM.qqg_color (fun _ => adjOf (.gluon : FieldKind nf) b9.2) (col3 (.quark f) b8.2) (col3 (.antiquark f) b7.2) := by
    simp [vertexColorFactor, slotHE, hList, findField, List.finRange_succ,
      Model.SM.lineRule, Model.SM.slotKinds, isPdfOp, Matrix.cons_val, slotField, Model.SM.qqg_color, FieldKind.dual]
    rfl
  rw [colorFactorD_eq_prod, Fin.prod_univ_five]
  have hp : (∏ h ∈ Finset.univ.filter (fun h : Fin (struckA f s).g.nH => h < (struckA f s).g.pair h),
      pairColorFactor (sAExt f s τ b11 b7 b9 b8 b4 b6) h) =
      (pairColorFactor (sAExt f s τ b11 b7 b9 b8 b4 b6) 0 * pairColorFactor (sAExt f s τ b11 b7 b9 b8 b4 b6) 1 *
        pairColorFactor (sAExt f s τ b11 b7 b9 b8 b4 b6) 2) *
      (pairColorFactor (sAExt f s τ b11 b7 b9 b8 b4 b6) 4 * pairColorFactor (sAExt f s τ b11 b7 b9 b8 b4 b6) 6 *
        pairColorFactor (sAExt f s τ b11 b7 b9 b8 b4 b6) 7) := by
    simp [Finset.prod_filter, Fin.prod_univ_succ]
    ring
  have p0 : pairColorFactor (sAExt f s τ b11 b7 b9 b8 b4 b6) 0 = pairColorFactor τ 0 := rfl
  have p1 : pairColorFactor (sAExt f s τ b11 b7 b9 b8 b4 b6) 1 = pairColorFactor τ 1 := rfl
  have p2 : pairColorFactor (sAExt f s τ b11 b7 b9 b8 b4 b6) 2 = pairColorFactor τ 2 := rfl
  have p4 : pairColorFactor (sAExt f s τ b11 b7 b9 b8 b4 b6) 4 =
    if col3 (.antiquark f) b4.2 = col3 (.quark f) b8.2 then 1 else 0 := rfl
  have p6 : pairColorFactor (sAExt f s τ b11 b7 b9 b8 b4 b6) 6 =
    if adjOf (.gluon : FieldKind nf) b6.2 = adjOf (.gluon : FieldKind nf) b9.2 then 1 else 0 := rfl
  have p7 : pairColorFactor (sAExt f s τ b11 b7 b9 b8 b4 b6) 7 =
    if col3 (.antiquark f) b7.2 = col3 (.quark f) b11.2 then 1 else 0 := rfl
  rw [hp, v0, v1, v2, v3, v4, p0, p1, p2, p4, p6, p7, struckColorA, aRRest]
  ring

/-- **[R.15a.3.p3.s49]** The label sum over the inner half-edges gives `C_F` times the handbag summand. -/
theorem sA_sum_assign (f : Fin nf) (s : Bool) (k k' : Kin nf) (R : MomentumRouting (struckA f s))
    (R' : MomentumRouting (antiHandbagB f)) (F : Assign (struckA f s) → ℂ) (F' : Assign (antiHandbagB f) → ℂ)
    (hF : ∀ τ b11 b7 b9 b8 b4 b6, F (sAExt f s τ b11 b7 b9 b8 b4 b6) = F' τ) :
    ∑ σ ∈ Finset.univ.filter (fun σ : Assign (struckA f s) => tgtSpinOnly σ), colorFactorD (Term.base k R) σ * F σ =
      FR.CF * ∑ τ ∈ Finset.univ.filter (fun τ : Assign (antiHandbagB f) => tgtSpinOnly τ),
        colorFactorD (Term.base k' R') τ * F' τ := by
  classical
  rw [Finset.sum_filter, Finset.sum_filter, ← Equiv.sum_comp (sAEquiv f s), Fintype.sum_prod_type,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  have hc := colorFactorD_aRBag f k' R' τ
  by_cases hτ : tgtSpinOnly τ
  · have hs := struck_label_sum (Equiv.refl _ : HIdx (struckA f s) 11 ≃ Fin 4 × Fin 3)
      (Equiv.refl _ : HIdx (struckA f s) 7 ≃ Fin 4 × Fin 3)
      (Equiv.refl _ : HIdx (struckA f s) 9 ≃ Fin 4 × Model.SM.Adj)
      (Equiv.refl _ : HIdx (struckA f s) 8 ≃ Fin 4 × Fin 3)
      (Equiv.refl _ : HIdx (struckA f s) 4 ≃ Fin 4 × Fin 3)
      (Equiv.refl _ : HIdx (struckA f s) 6 ≃ Fin 4 × Model.SM.Adj) (aRRest τ) (F' τ)
      (struckColorA (col3 (.quark f) (τ 5).2) (col3 (.antiquark f) (τ 4).2))
    rw [(sum_struckColor _ _).2] at hs
    rw [ite_eq_left_of_eq_true _ _ (eq_true hτ), hc]
    refine Eq.trans ?_ (hs.trans (by ring))
    simp only [Fintype.sum_prod_type (α₁ := HIdx (struckA f s) _)]
    refine Finset.sum_congr rfl fun b11 _ => Finset.sum_congr rfl fun b7 _ => Finset.sum_congr rfl fun b9 _ =>
      Finset.sum_congr rfl fun b8 _ => Finset.sum_congr rfl fun b4 _ => Finset.sum_congr rfl fun b6 _ => ?_
    have h1 := tgtSpinOnly_sAExt f s τ b11 b7 b9 b8 b4 b6
    have h2 := colorFactorD_sAExt f s k R τ b11 b7 b9 b8 b4 b6
    change (if tgtSpinOnly (sAExt f s τ b11 b7 b9 b8 b4 b6) then
      colorFactorD (Term.base k R) (sAExt f s τ b11 b7 b9 b8 b4 b6) * F (sAExt f s τ b11 b7 b9 b8 b4 b6) else 0) = _
    rw [h2, hF]
    exact if_congr (h1.trans (and_iff_right hτ)) rfl rfl
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hτ), mul_zero]
    refine Finset.sum_eq_zero fun a _ => ite_eq_right_of_eq_false _ _ (eq_false fun h => hτ ?_)
    exact ((tgtSpinOnly_sAExt f s τ _ _ _ _ _ _).1 h).1

/-- **[R.15a.3.p3.s49]** The target factor of an extension. -/
theorem targetFactor_sAExt (f : Fin nf) (s : Bool) (t : Term (struckA f s)) (t' : Term (antiHandbagB f)) (hk : t.kin = t'.kin)
    (hb : t.blobMap = none) (hb' : t'.blobMap = none) (L : FullLoop (struckA f s)) (L' : FullLoop (antiHandbagB f))
    (h0 : t.vertexMom 0 L = t'.vertexMom 0 L') (h1 : t.vertexMom 1 L = t'.vertexMom 1 L') (τ : Assign (antiHandbagB f))
    (b11 : HIdx (struckA f s) 11) (b7 : HIdx (struckA f s) 7) (b9 : HIdx (struckA f s) 9) (b8 : HIdx (struckA f s) 8) (b4 : HIdx (struckA f s) 4) (b6 : HIdx (struckA f s) 6) :
    targetFactor t (sAExt f s τ b11 b7 b9 b8 b4 b6) L 0 = targetFactor t' τ L' 0 := by
  have e1 : targetFactorEdges t 0 = [0, 1] := by
    have hl : hList (struckA f s) 0 = [0, 1] := by simp (config := {decide := true}) [hList, List.finRange_succ]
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

/-- **[R.15a.3.p3.s49] The label sum of `struckA`**, both cuts: `C_F` times the handbag sum at the target-leg momentum `m`. -/
theorem sA_sum_amp (f : Fin nf) (s : Bool) (t t' : Term (struckA f s)) (hb : t.blobMap = none) (L : FullLoop (struckA f s))
    (m : LC) (h0 : t.vertexMom 0 L = m) (h1 : t.vertexMom 1 L = lcNeg m) (N : Matrix (Fin 4) (Fin 4) ℂ) :
    ∑ σ ∈ Finset.univ.filter (fun σ : Assign (struckA f s) => tgtSpinOnly σ),
      colorFactorD t' σ * targetFactor t σ L 0 * N (spin4 ((struckA f s).g.field 0) (σ 0).1) (spin4 ((struckA f s).g.field 1) (σ 1).1) =
      FR.CF * ∑ x : Fin 3 × Fin 4 × Fin 4, antiHandbagAmp t.kin f m m x * N x.2.1 x.2.2 := by
  obtain ⟨S, K, e0, e1⟩ := exists_handbag_point f t.kin m
  obtain ⟨R', L', e0', e1'⟩ : ∃ (R' : MomentumRouting (antiHandbagB f)) (L' : FullLoop (antiHandbagB f)),
      (Term.base t.kin R').vertexMom 0 L' = m ∧ (Term.base t.kin R').vertexMom 1 L' = lcNeg m :=
    ⟨{ S with }, K, e0, e1⟩
  have hs := (sum_bornHandbag f (Term.base t.kin S) (Term.base t.kin R') (Term.base t.kin S) (Term.base t.kin R')
    rfl rfl K L' N).2
  rw [e0', e1', lcNeg_lcNeg_eq] at hs
  refine Eq.trans ?_ (congrArg (FR.CF * ·) hs)
  have h := sA_sum_assign f s t'.kin t.kin t'.route R'
    (fun σ => targetFactor t σ L 0 * N (spin4 (FieldKind.antiquark f) (σ 0).1) (spin4 (FieldKind.quark f) (σ 1).1))
    (fun τ => targetFactor (Term.base t.kin R') τ L' 0 * N (spin4 (FieldKind.antiquark f) (τ 0).1) (spin4 (FieldKind.quark f) (τ 1).1))
    (fun τ b11 b7 b9 b8 b4 b6 => by
      rw [targetFactor_sAExt f s t (Term.base t.kin R') rfl hb rfl L L' (h0.trans e0'.symm) (h1.trans e1'.symm)]
      rfl)
  simp only [← mul_assoc] at h
  refine Eq.trans (Finset.sum_congr rfl fun σ _ => ?_) h
  rw [colorFactorD_congr t' (Term.base t'.kin t'.route) σ rfl]
  rfl

end DISFact.CtGraphs
