import DISFact.Assembly.WilsonTwoSlice
import DISFact.Assembly.WilsonTwoSort

/-!
# [P4.h12.b] Index sum of the DIS graph with two target K gluons

The colour and spin sum of `wilD` [P4.h12.b.d3a] over index assignments is the sum over the target labels with the colour matrices
`T^{a₂} T^{a₁}` along the quark flow [P4.h12.b.d9]. Model: `sum_adjacent` [P4.h8.w.h36].
-/

namespace DISFact

namespace OrderTwo

open _root_.DISFact.PdfTwo (wilG)
open _root_.DISFact.GE CtGraphs OrderOne

variable {nf : ℕ}

/-- **[P4.h12.b.d15]** Momenta of the left and of the right quark leg (into the hard part on the left, back into the target on the
right) for the placement `c` of the gluons. -/
noncomputable def twoLegs (c : Option Bool) (K g₁ g₂ : LC) : LC × LC :=
  match c with
  | some true => (lcSub (lcSub K g₁) g₂, K)
  | some false => (K, lcSub (lcSub K g₁) g₂)
  | none => (lcSub K g₁, lcSub K g₂)

/-- **[P4.h12.b.d16]** A condition that carries a nonzero indicator holds. -/
theorem of_ite_ne_zero {p : Prop} [Decidable p] (h : (if p then (1 : ℂ) else 0) ≠ 0) : p := by
  by_contra hn; exact h (ite_eq_right hn)

/-- **[P4.h12.b.d17]** Reindexing of an index sum whose summand vanishes off the image of an injective parametrization. -/
theorem sum_reindex {Γ : CutGraph nf} {α β : Type*} [Fintype α] [Fintype β] (E : α × β → Assign Γ) (hE : Function.Injective E) (G : Assign Γ → ℂ)
    (hs : ∀ z, tgtSpinOnly (E z)) (h0 : ∀ σ, tgtSpinOnly σ → G σ ≠ 0 → ∃ z, E z = σ) :
    ∑ σ ∈ Finset.univ.filter (fun σ : Assign Γ => tgtSpinOnly σ), G σ = ∑ x : α, ∑ m : β, G (E (x, m)) := by
  refine Eq.trans ?_ (Fintype.sum_prod_type (fun z : α × β => G (E z)))
  symm
  refine Finset.sum_bij_ne_zero (fun z _ _ => E z) ?_ ?_ ?_ ?_
  · intro z _ _; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hs z⟩
  · intro a _ _ b _ _ h; exact hE h
  · intro σ hσ hne
    obtain ⟨z, rfl⟩ := h0 σ (Finset.mem_filter.1 hσ).2 hne
    exact ⟨z, Finset.mem_univ _, hne, rfl⟩
  · intro z _ _; rfl

/-- **[P4.h12.b.dd1]** Slot order of the target legs. -/
def slotsD : Option Bool → List (Fin 14)
  | some true => [0, 12, 13, 1]
  | some false => [0, 1, 12, 13]
  | none => [0, 12, 1, 13]

/-- **[P4.h12.b.dd2]** Assignment of `wilD` with target labels `x` and colour `m` of the line between the two gluon
vertices. -/
def asgD (f : Fin nf) (anti : Bool) (c : Option Bool) (x : TwoIdx) (m : Fin 3) : Assign (wilD f anti (c.getD true) (c.getD false)) := fun h =>
  wardHIdx ((wilD f anti (c.getD true) (c.getD false)).g.field h) ((![x.2.1, x.2.2.1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, x.2.2.2.1, x.2.2.2.2] : Fin 14 → Fin 4) h) ((![x.1.1, x.1.2.1, x.1.1, x.1.1, x.1.2.1, x.1.2.1, m, x.1.1, 0, x.1.2.1, m, 0, 0, 0] : Fin 14 → Fin 3) h)
    ((![0, 0, 0, 0, 0, 0, 0, 0, x.1.2.2.1, 0, 0, x.1.2.2.2, x.1.2.2.1, x.1.2.2.2] : Fin 14 → Fin 8) h)

/-- **[P4.h12.b.d1]** Slot order [GE.E11] of the target of `wilD`. -/
theorem targetFactorEdges_wilD (f : Fin nf) (anti : Bool) (c : Option Bool) (t : Term (wilD f anti (c.getD true) (c.getD false))) :
    targetFactorEdges t (0 : Fin 5) = slotsD c := by
  have hf := f.isLt
  have k0 : targetLegOrderKey (Γ := wilD f anti (c.getD true) (c.getD false)) (0 : Fin 14) =
      if anti then 0 + (nf + f.val) else 0 + f.val := by rcases c with _ | _ | _ <;> cases anti <;> rfl
  have k1 : targetLegOrderKey (Γ := wilD f anti (c.getD true) (c.getD false)) (1 : Fin 14) =
      2 * nf + 4 + if anti then f.val else nf + f.val := by rcases c with _ | _ | _ <;> cases anti <;> rfl
  have k2 : targetLegOrderKey (Γ := wilD f anti (c.getD true) (c.getD false)) (12 : Fin 14) =
      (if c.getD true then 0 else 2 * nf + 4) + 2 * nf := by rcases c with _ | _ | _ <;> cases anti <;> rfl
  have k3 : targetLegOrderKey (Γ := wilD f anti (c.getD true) (c.getD false)) (13 : Fin 14) =
      (if c.getD false then 0 else 2 * nf + 4) + 2 * nf := by rcases c with _ | _ | _ <;> cases anti <;> rfl
  have hl : hList (wilD f anti (c.getD true) (c.getD false)) (0 : Fin 5) = ([0, 1, 12, 13] : List (Fin 14)) := by
    rcases c with _ | _ | _ <;> rfl
  have hperm : ∀ c : Option Bool, ([0, 1, 12, 13] : List (Fin 14)).Perm (slotsD c) := by
    intro c; rcases c with _ | _ | _ <;> decide
  have hsub : ([12, 13] : List (Fin 14)).Sublist [0, 1, 12, 13] := by decide
  refine targetFactorEdges_four t (0 : Fin 5) (by rw [hl]; rfl) (by rw [hl]; exact hperm c) ?_
  rw [hl]
  rcases c with _ | _ | _ <;>
    simp only [slotsD, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, k0, k1, k2, k3,
      Option.getD_none, Option.getD_some, ite_true, ite_false, Bool.false_eq_true]
  · refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_, List.Pairwise.nil⟩ <;>
      first | (intro x hx; exact absurd hx id) | (left; cases anti <;> simp <;> omega) | (right; exact ⟨rfl, hsub⟩) | (right; exact ⟨trivial, hsub⟩)
  · refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_, List.Pairwise.nil⟩ <;>
      first | (intro x hx; exact absurd hx id) | (right; exact ⟨rfl, hsub⟩) | (right; exact ⟨trivial, hsub⟩) | (left; cases anti <;> simp <;> omega)
  · refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_, List.Pairwise.nil⟩ <;>
      first | (intro x hx; exact absurd hx id) | (right; exact ⟨rfl, hsub⟩) | (right; exact ⟨trivial, hsub⟩) | (left; cases anti <;> simp <;> omega)

set_option maxHeartbeats 1000000 in
/-- **[P4.h12.b.d2]** Target factor of `wilD` on [P4.h12.b.dd2]. -/
theorem targetFactor_wilD (f : Fin nf) (anti : Bool) (c : Option Bool) (t : Term (wilD f anti (c.getD true) (c.getD false))) (hb : t.blobMap = none)
    (L : FullLoop (wilD f anti (c.getD true) (c.getD false))) {K g₁ g₂ : LC} (h0 : t.vertexMom (0 : Fin 14) L = (twoLegs c K g₁ g₂).1)
    (h1 : lcNeg (t.vertexMom (1 : Fin 14) L) = (twoLegs c K g₁ g₂).2)
    (h2 : (if c.getD true then t.vertexMom (12 : Fin 14) L else lcNeg (t.vertexMom (12 : Fin 14) L)) = g₁)
    (h3 : (if c.getD false then t.vertexMom (13 : Fin 14) L else lcNeg (t.vertexMom (13 : Fin 14) L)) = g₂)
    (x : TwoIdx) (m : Fin 3) : targetFactor t (asgD f anti c x m) L (0 : Fin 5) = twoAmpF t.kin.T f anti c K g₁ g₂ x := by
  have hch : ((hList (wilD f anti (c.getD true) (c.getD false)) (0 : Fin 5)).filter fun h =>
      match (wilD f anti (c.getD true) (c.getD false)).g.field h with | .quark _ => true | _ => false).length ≤ 1 := by
    rcases c with _ | _ | _ <;> cases anti <;> exact Nat.le_refl 1
  rw [targetFactor, fermionOrderSign_eq_one t _ hch, one_mul, targetFactorEdges_wilD f anti c t]
  rcases c with _ | _ | _ <;> cases anti <;>
    simp only [Option.getD_none, Option.getD_some, ite_true, ite_false, Bool.false_eq_true, twoLegs] at h0 h1 h2 h3 <;>
    simp only [slotsD, ite_true, ite_false, Bool.false_eq_true, targetFactorOn, hb, reduceCtorEq, twoAmpF, twoAmp] <;>
    congr 1 <;> funext j <;> fin_cases j <;> first | rfl | exact h0 | exact h1 | exact h2 | exact h3

set_option maxHeartbeats 1000000 in
/-- **[P4.h12.b.d3]** The labels are determined by the assignment. -/
theorem asgD_injective (f : Fin nf) (anti : Bool) (c : Option Bool) :
    Function.Injective fun z : TwoIdx × Fin 3 => asgD f anti c z.1 z.2 := by
  rintro ⟨⟨⟨a1, a2, a3, a4⟩, b1, b2, b3, b4⟩, m⟩ ⟨⟨⟨a1', a2', a3', a4'⟩, b1', b2', b3', b4'⟩, m'⟩ hxy
  have e0 := congrFun hxy (0 : Fin 14)
  have e1 := congrFun hxy (1 : Fin 14)
  have e2 := congrFun hxy (12 : Fin 14)
  have e3 := congrFun hxy (13 : Fin 14)
  have em := congrFun hxy (6 : Fin 14)
  have e0' : (b1, a1) = (b1', a1') := by cases anti <;> exact e0
  have e1' : (b2, a2) = (b2', a2') := by cases anti <;> exact e1
  have e2' : (b3, a3) = (b3', a3') := by cases anti <;> exact e2
  have e3' : (b4, a4) = (b4', a4') := by cases anti <;> exact e3
  have em' : m = m' := by rcases c with _ | _ | _ <;> cases anti <;> exact congrArg Prod.snd em
  simp only [Prod.mk.injEq] at e0' e1' e2' e3' ⊢
  exact ⟨⟨⟨e0'.2, e1'.2, e2'.2, e3'.2⟩, e0'.1, e1'.1, e2'.1, e3'.1⟩, em'⟩

/-- **[P4.h12.b.d4]** Only target half-edges carry a spin label. -/
theorem asgD_spin (f : Fin nf) (anti : Bool) (c : Option Bool) (x : TwoIdx) (m : Fin 3) : tgtSpinOnly (asgD f anti c x m) := by
  intro h hh
  rcases c with _ | _ | _ <;> cases anti <;> fin_cases h <;> first | rfl | exact absurd rfl hh

set_option maxHeartbeats 1000000 in
/-- **[P4.h12.b.d5a]** Vertex colours of `wilD`. -/
theorem vertexColor_wilD (f : Fin nf) (anti sx sy : Bool) (t : Term (wilD f anti sx sy)) (σ : Assign (wilD f anti sx sy)) :
    vertexColorFactor t σ (0 : Fin 5) = 1 ∧
    vertexColorFactor t σ (1 : Fin 5) = (if colAt σ (2 : Fin 14) = colAt σ (3 : Fin 14) then 1 else 0) ∧
    vertexColorFactor t σ (2 : Fin 5) = (if colAt σ (4 : Fin 14) = colAt σ (5 : Fin 14) then 1 else 0) ∧
    vertexColorFactor t σ (3 : Fin 5) = (if anti then Model.SM.eikonalColor (adjOf ((wilD f anti sx sy).g.field (8 : Fin 14)) (σ (8 : Fin 14)).2)
        (colAt σ (7 : Fin 14)) (colAt σ (6 : Fin 14)) else
      Model.SM.eikonalColor (adjOf ((wilD f anti sx sy).g.field (8 : Fin 14)) (σ (8 : Fin 14)).2) (colAt σ (6 : Fin 14)) (colAt σ (7 : Fin 14))) ∧
    vertexColorFactor t σ (4 : Fin 5) = (if anti then Model.SM.eikonalColor (adjOf ((wilD f anti sx sy).g.field (11 : Fin 14)) (σ (11 : Fin 14)).2)
        (colAt σ (10 : Fin 14)) (colAt σ (9 : Fin 14)) else
      Model.SM.eikonalColor (adjOf ((wilD f anti sx sy).g.field (11 : Fin 14)) (σ (11 : Fin 14)).2) (colAt σ (9 : Fin 14)) (colAt σ (10 : Fin 14))) := by
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩ <;> cases anti <;>
    simp (config := {decide := true}) only [vertexColorFactor, isPdfOp, findField, hList, List.finRange_succ, slotHE,
      Model.SM.slotKinds, Model.SM.lineRule, slotField, id] <;>
    first
    | rfl
    | simp (config := {decide := true}) [Matrix.one_apply, eq_comm, colAt, Model.SM.qqg_color, Model.SM.V_74_color, Model.SM.eikonalColor, FieldKind.dual]
  all_goals first | rfl | (split_ifs <;> first | rfl | (exfalso; simp_all))

/-- **[P4.h12.b.d5b]** The colour factor of `wilD` as its vertex colours and line deltas. -/
theorem colorFactorD_wilD (f : Fin nf) (anti sx sy : Bool) (t : Term (wilD f anti sx sy)) (σ : Assign (wilD f anti sx sy)) :
    colorFactorD t σ = (vertexColorFactor t σ (0 : Fin 5) * vertexColorFactor t σ (1 : Fin 5) * vertexColorFactor t σ (2 : Fin 5) *
        vertexColorFactor t σ (3 : Fin 5) * vertexColorFactor t σ (4 : Fin 5)) *
      (pairColorFactor σ (0 : Fin 14) * (pairColorFactor σ (1 : Fin 14) * (pairColorFactor σ (2 : Fin 14) *
        (pairColorFactor σ (5 : Fin 14) * (pairColorFactor σ (6 : Fin 14) * (pairColorFactor σ (8 : Fin 14) *
          pairColorFactor σ (11 : Fin 14))))))) := by
  have hrep : (Finset.univ.filter fun h : Fin (wilD f anti sx sy).g.nH => h < (wilD f anti sx sy).g.pair h) =
      ({0, 1, 2, 5, 6, 8, 11} : Finset (Fin 14)) := by
    change (Finset.univ.filter fun h : Fin 14 => h < (![3, 4, 7, 0, 1, 9, 10, 2, 12, 5, 6, 13, 8, 11] : Fin 14 → Fin 14) h) = _
    decide
  rw [colorFactorD_eq_prod, hrep]
  refine congrArg₂ (· * ·) (Fin.prod_univ_five _) ?_
  have hp : ∀ g : Fin 14 → ℂ, ∏ h ∈ ({0, 1, 2, 5, 6, 8, 11} : Finset (Fin 14)), g h =
      g 0 * (g 1 * (g 2 * (g 5 * (g 6 * (g 8 * g 11))))) := by
    intro g
    rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
  exact hp _

set_option maxHeartbeats 1000000 in
/-- **[P4.h12.b.d6a]** An assignment with a nonzero colour factor is one of [P4.h12.b.dd2]. -/
theorem exists_asgD (f : Fin nf) (anti : Bool) (c : Option Bool) (t : Term (wilD f anti (c.getD true) (c.getD false)))
    (σ : Assign (wilD f anti (c.getD true) (c.getD false))) (hσ : tgtSpinOnly σ) (h : colorFactorD t σ ≠ 0) :
    ∃ z : TwoIdx × Fin 3, asgD f anti c z.1 z.2 = σ := by
  obtain ⟨-, v1, v2, -, -⟩ := vertexColor_wilD f anti _ _ t σ
  rw [colorFactorD_wilD, v1, v2] at h
  simp only [mul_ne_zero_iff] at h
  obtain ⟨⟨⟨⟨⟨-, w1⟩, w2⟩, -⟩, -⟩, p0, p1, p2, p5, p6, p8, p11⟩ := h
  have w1 := of_ite_ne_zero w1
  have w2 := of_ite_ne_zero w2
  have q0 : colAt σ (0 : Fin 14) = colAt σ (3 : Fin 14) := by cases anti <;> exact of_ite_ne_zero p0
  have q1 : colAt σ (1 : Fin 14) = colAt σ (4 : Fin 14) := by cases anti <;> exact of_ite_ne_zero p1
  have q2 : colAt σ (2 : Fin 14) = colAt σ (7 : Fin 14) := by cases anti <;> exact of_ite_ne_zero p2
  have q5 : colAt σ (5 : Fin 14) = colAt σ (9 : Fin 14) := by cases anti <;> exact of_ite_ne_zero p5
  have q6 : colAt σ (6 : Fin 14) = colAt σ (10 : Fin 14) := by cases anti <;> exact of_ite_ne_zero p6
  have q8 : adjOf ((wilD f anti (c.getD true) (c.getD false)).g.field (8 : Fin 14)) (σ (8 : Fin 14)).2 =
      adjOf ((wilD f anti (c.getD true) (c.getD false)).g.field (12 : Fin 14)) (σ (12 : Fin 14)).2 := by
    cases anti <;> exact of_ite_ne_zero p8
  have q11 : adjOf ((wilD f anti (c.getD true) (c.getD false)).g.field (11 : Fin 14)) (σ (11 : Fin 14)).2 =
      adjOf ((wilD f anti (c.getD true) (c.getD false)).g.field (13 : Fin 14)) (σ (13 : Fin 14)).2 := by
    cases anti <;> exact of_ite_ne_zero p11
  cases anti
  · refine ⟨((((σ (0 : Fin 14)).2, (σ (1 : Fin 14)).2, (σ (12 : Fin 14)).2, (σ (13 : Fin 14)).2),
        (σ (0 : Fin 14)).1, (σ (1 : Fin 14)).1, (σ (12 : Fin 14)).1, (σ (13 : Fin 14)).1), (σ (6 : Fin 14)).2), ?_⟩
    funext h
    fin_cases h
    · rfl
    · rfl
    · exact Prod.ext (hσ (2 : Fin 14) (by simp)).symm (q0.trans w1.symm)
    · exact Prod.ext (hσ (3 : Fin 14) (by simp)).symm q0
    · exact Prod.ext (hσ (4 : Fin 14) (by simp)).symm q1
    · exact Prod.ext (hσ (5 : Fin 14) (by simp)).symm (q1.trans w2)
    · exact Prod.ext (hσ (6 : Fin 14) (by simp)).symm rfl
    · exact Prod.ext (hσ (7 : Fin 14) (by simp)).symm (q0.trans (w1.symm.trans q2))
    · exact Prod.ext (hσ (8 : Fin 14) (by simp)).symm (Fin.ext (congrArg Fin.val q8.symm))
    · exact Prod.ext (hσ (9 : Fin 14) (by simp)).symm (q1.trans (w2.trans q5))
    · exact Prod.ext (hσ (10 : Fin 14) (by simp)).symm q6
    · exact Prod.ext (hσ (11 : Fin 14) (by simp)).symm (Fin.ext (congrArg Fin.val q11.symm))
    · rfl
    · rfl
  · refine ⟨((((σ (0 : Fin 14)).2, (σ (1 : Fin 14)).2, (σ (12 : Fin 14)).2, (σ (13 : Fin 14)).2),
        (σ (0 : Fin 14)).1, (σ (1 : Fin 14)).1, (σ (12 : Fin 14)).1, (σ (13 : Fin 14)).1), (σ (6 : Fin 14)).2), ?_⟩
    funext h
    fin_cases h
    · rfl
    · rfl
    · exact Prod.ext (hσ (2 : Fin 14) (by simp)).symm (q0.trans w1.symm)
    · exact Prod.ext (hσ (3 : Fin 14) (by simp)).symm q0
    · exact Prod.ext (hσ (4 : Fin 14) (by simp)).symm q1
    · exact Prod.ext (hσ (5 : Fin 14) (by simp)).symm (q1.trans w2)
    · exact Prod.ext (hσ (6 : Fin 14) (by simp)).symm rfl
    · exact Prod.ext (hσ (7 : Fin 14) (by simp)).symm (q0.trans (w1.symm.trans q2))
    · exact Prod.ext (hσ (8 : Fin 14) (by simp)).symm (Fin.ext (congrArg Fin.val q8.symm))
    · exact Prod.ext (hσ (9 : Fin 14) (by simp)).symm (q1.trans (w2.trans q5))
    · exact Prod.ext (hσ (10 : Fin 14) (by simp)).symm q6
    · exact Prod.ext (hσ (11 : Fin 14) (by simp)).symm (Fin.ext (congrArg Fin.val q11.symm))
    · rfl
    · rfl

set_option maxHeartbeats 1600000 in
/-- **[P4.h12.b.d7a]** Colour factor of `wilD` on [P4.h12.b.dd2]. -/
theorem colorFactorD_asgD (f : Fin nf) (anti : Bool) (c : Option Bool) (t : Term (wilD f anti (c.getD true) (c.getD false)))
    (x : TwoIdx) (m : Fin 3) : colorFactorD t (asgD f anti c x m) =
      if anti then Model.SM.eikonalColor (adjOf (nf := 0) .gluon x.1.2.2.1) x.1.1 m * Model.SM.eikonalColor (adjOf (nf := 0) .gluon x.1.2.2.2) m x.1.2.1
      else Model.SM.eikonalColor (adjOf (nf := 0) .gluon x.1.2.2.2) x.1.2.1 m * Model.SM.eikonalColor (adjOf (nf := 0) .gluon x.1.2.2.1) m x.1.1 := by
  obtain ⟨v0, v1, v2, v3, v4⟩ := vertexColor_wilD f anti _ _ t (asgD f anti c x m)
  have p : ∀ h : Fin 14, h ∈ ({0, 1, 2, 5, 6, 8, 11} : Finset (Fin 14)) → pairColorFactor (asgD f anti c x m) h = 1 := by
    intro h hh
    simp only [Finset.mem_insert, Finset.mem_singleton] at hh
    rcases hh with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases anti <;> exact ite_eq_left rfl
  have a1 : colAt (asgD f anti c x m) (2 : Fin 14) = colAt (asgD f anti c x m) (3 : Fin 14) := by cases anti <;> rfl
  have a2 : colAt (asgD f anti c x m) (4 : Fin 14) = colAt (asgD f anti c x m) (5 : Fin 14) := by cases anti <;> rfl
  rw [colorFactorD_wilD, v0, v1, v2, v3, v4, ite_eq_left a1, ite_eq_left a2, p 0 (by decide), p 1 (by decide), p 2 (by decide),
    p 5 (by decide), p 6 (by decide), p 8 (by decide), p 11 (by decide)]
  simp only [one_mul, mul_one]
  cases anti
  · exact mul_comm _ _
  · rfl

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
/-- **[P4.h12.b.11] Index sum of the DIS graph with two target K gluons.** -/
theorem sum_wilD (f : Fin nf) (anti : Bool) (c : Option Bool) (t t' : Term (wilD f anti (c.getD true) (c.getD false)))
    (hb : t.blobMap = none) (L : FullLoop (wilD f anti (c.getD true) (c.getD false))) {K g₁ g₂ : LC}
    (h0 : t.vertexMom (0 : Fin 14) L = (twoLegs c K g₁ g₂).1) (h1 : lcNeg (t.vertexMom (1 : Fin 14) L) = (twoLegs c K g₁ g₂).2)
    (h2 : (if c.getD true then t.vertexMom (12 : Fin 14) L else lcNeg (t.vertexMom (12 : Fin 14) L)) = g₁)
    (h3 : (if c.getD false then t.vertexMom (13 : Fin 14) L else lcNeg (t.vertexMom (13 : Fin 14) L)) = g₂)
    (N : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℂ) :
    ∑ σ ∈ Finset.univ.filter (fun σ : Assign (wilD f anti (c.getD true) (c.getD false)) => tgtSpinOnly σ),
      colorFactorD t' σ * targetFactor t σ L (0 : Fin 5) *
        N (spin4 ((wilD f anti (c.getD true) (c.getD false)).g.field (0 : Fin 14)) (σ (0 : Fin 14)).1)
          (spin4 ((wilD f anti (c.getD true) (c.getD false)).g.field (1 : Fin 14)) (σ (1 : Fin 14)).1)
          (spin4 ((wilD f anti (c.getD true) (c.getD false)).g.field (12 : Fin 14)) (σ (12 : Fin 14)).1)
          (spin4 ((wilD f anti (c.getD true) (c.getD false)).g.field (13 : Fin 14)) (σ (13 : Fin 14)).1) =
      ∑ x : TwoIdx, twoColor anti x * twoAmpF t.kin.T f anti c K g₁ g₂ x * N x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 := by
  rw [sum_reindex (fun z => asgD f anti c z.1 z.2) (asgD_injective f anti c) _ (fun z => asgD_spin f anti c z.1 z.2)
    fun σ hσ hne => exists_asgD f anti c t' σ hσ (left_ne_zero_of_mul (left_ne_zero_of_mul hne))]
  refine Finset.sum_congr rfl fun x _ => ?_
  have e : ∀ m : Fin 3, colorFactorD t' (asgD f anti c x m) * targetFactor t (asgD f anti c x m) L (0 : Fin 5) *
        N (spin4 ((wilD f anti (c.getD true) (c.getD false)).g.field (0 : Fin 14)) (asgD f anti c x m (0 : Fin 14)).1)
          (spin4 ((wilD f anti (c.getD true) (c.getD false)).g.field (1 : Fin 14)) (asgD f anti c x m (1 : Fin 14)).1)
          (spin4 ((wilD f anti (c.getD true) (c.getD false)).g.field (12 : Fin 14)) (asgD f anti c x m (12 : Fin 14)).1)
          (spin4 ((wilD f anti (c.getD true) (c.getD false)).g.field (13 : Fin 14)) (asgD f anti c x m (13 : Fin 14)).1) =
      colorFactorD t' (asgD f anti c x m) * (twoAmpF t.kin.T f anti c K g₁ g₂ x * N x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2) := by
    intro m
    rw [targetFactor_wilD f anti c t hb L h0 h1 h2 h3, mul_assoc]
    cases anti <;> rfl
  refine (Finset.sum_congr rfl fun m _ => e m).trans ?_
  rw [← Finset.sum_mul, mul_assoc]
  refine congrArg (· * _) ?_
  cases anti
  · exact Finset.sum_congr rfl fun m _ => colorFactorD_asgD f false c t' x m
  · exact Finset.sum_congr rfl fun m _ => colorFactorD_asgD f true c t' x m

end OrderTwo

end DISFact
