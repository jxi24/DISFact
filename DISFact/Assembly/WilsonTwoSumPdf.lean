import DISFact.Assembly.WilsonTwoSumDis

/-!
# [P4.h12.b] Index sum of the PDF graph with two gluons on the Wilson line

The colour and spin sum of `wilG` [P4.h10.c.d43] is the same sum over target labels as for the DIS graph [P4.h12.b.11]: the two
Wilson generators in quark flow are `T^{a₂} T^{a₁}`, and the two signs of the antiquark Wilson line cancel.
-/

namespace DISFact

namespace OrderTwo

open _root_.DISFact.PdfTwo (wilG)
open _root_.DISFact.GE CtGraphs OrderOne

variable {nf : ℕ}

/-- **[P4.h12.b.gd1]** Slot order of the target legs. -/
def slotsG : Option Bool → List (Fin 14)
  | some true => [0, 2, 3, 1]
  | some false => [0, 1, 2, 3]
  | none => [0, 2, 1, 3]

/-- **[P4.h12.b.gd2]** Assignment of `wilG` with target labels `x` and colour `m` of the line between the two gluon
vertices. -/
def asgG (f : Fin nf) (anti : Bool) (c : Option Bool) (x : TwoIdx) (m : Fin 3) : Assign (wilG f anti c) := fun h =>
  wardHIdx ((wilG f anti c).g.field h) ((![x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : Fin 14 → Fin 4) h) ((if c.isSome then ![x.1.1, x.1.2.1, 0, 0, x.1.1, x.1.1, x.1.2.1, x.1.2.1, x.1.1, m, 0, m, x.1.2.1, 0] else ![x.1.1, x.1.2.1, 0, 0, x.1.1, x.1.1, x.1.2.1, x.1.2.1, x.1.1, m, 0, x.1.2.1, m, 0] : Fin 14 → Fin 3) h)
    ((![0, 0, x.1.2.2.1, x.1.2.2.2, 0, 0, 0, 0, 0, 0, x.1.2.2.1, 0, 0, x.1.2.2.2] : Fin 14 → Fin 8) h)

/-- **[P4.h12.b.g1]** Slot order [GE.E11] of the target of `wilG`. -/
theorem targetFactorEdges_wilG (f : Fin nf) (anti : Bool) (c : Option Bool) (t : Term (wilG f anti c)) :
    targetFactorEdges t (0 : Fin 5) = slotsG c := by
  have hf := f.isLt
  have k0 : targetLegOrderKey (Γ := wilG f anti c) (0 : Fin 14) =
      if anti then 0 + (nf + f.val) else 0 + f.val := by rcases c with _ | _ | _ <;> cases anti <;> rfl
  have k1 : targetLegOrderKey (Γ := wilG f anti c) (1 : Fin 14) =
      2 * nf + 4 + if anti then f.val else nf + f.val := by rcases c with _ | _ | _ <;> cases anti <;> rfl
  have k2 : targetLegOrderKey (Γ := wilG f anti c) (2 : Fin 14) =
      (if c.getD true then 0 else 2 * nf + 4) + 2 * nf := by rcases c with _ | _ | _ <;> cases anti <;> rfl
  have k3 : targetLegOrderKey (Γ := wilG f anti c) (3 : Fin 14) =
      (if c.getD false then 0 else 2 * nf + 4) + 2 * nf := by rcases c with _ | _ | _ <;> cases anti <;> rfl
  have hl : hList (wilG f anti c) (0 : Fin 5) = ([0, 1, 2, 3] : List (Fin 14)) := by
    rcases c with _ | _ | _ <;> rfl
  have hperm : ∀ c : Option Bool, ([0, 1, 2, 3] : List (Fin 14)).Perm (slotsG c) := by
    intro c; rcases c with _ | _ | _ <;> decide
  have hsub : ([2, 3] : List (Fin 14)).Sublist [0, 1, 2, 3] := by decide
  refine targetFactorEdges_four t (0 : Fin 5) (by rw [hl]; rfl) (by rw [hl]; exact hperm c) ?_
  rw [hl]
  rcases c with _ | _ | _ <;>
    simp only [slotsG, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, k0, k1, k2, k3,
      Option.getD_none, Option.getD_some, ite_true, ite_false, Bool.false_eq_true]
  · refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_, List.Pairwise.nil⟩ <;>
      first | (intro x hx; exact absurd hx id) | (left; cases anti <;> simp <;> omega) | (right; exact ⟨rfl, hsub⟩) | (right; exact ⟨trivial, hsub⟩)
  · refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_, List.Pairwise.nil⟩ <;>
      first | (intro x hx; exact absurd hx id) | (right; exact ⟨rfl, hsub⟩) | (right; exact ⟨trivial, hsub⟩) | (left; cases anti <;> simp <;> omega)
  · refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_, List.Pairwise.nil⟩ <;>
      first | (intro x hx; exact absurd hx id) | (right; exact ⟨rfl, hsub⟩) | (right; exact ⟨trivial, hsub⟩) | (left; cases anti <;> simp <;> omega)

set_option maxHeartbeats 1000000 in
/-- **[P4.h12.b.g2]** Target factor of `wilG` on [P4.h12.b.gd2]. -/
theorem targetFactor_wilG (f : Fin nf) (anti : Bool) (c : Option Bool) (t : Term (wilG f anti c)) (hb : t.blobMap = none)
    (L : FullLoop (wilG f anti c)) {K g₁ g₂ : LC} (h0 : t.vertexMom (0 : Fin 14) L = (twoLegs c K g₁ g₂).1)
    (h1 : lcNeg (t.vertexMom (1 : Fin 14) L) = (twoLegs c K g₁ g₂).2)
    (h2 : (if c.getD true then t.vertexMom (2 : Fin 14) L else lcNeg (t.vertexMom (2 : Fin 14) L)) = g₁)
    (h3 : (if c.getD false then t.vertexMom (3 : Fin 14) L else lcNeg (t.vertexMom (3 : Fin 14) L)) = g₂)
    (x : TwoIdx) (m : Fin 3) : targetFactor t (asgG f anti c x m) L (0 : Fin 5) = twoAmpF t.kin.T f anti c K g₁ g₂ x := by
  have hch : ((hList (wilG f anti c) (0 : Fin 5)).filter fun h =>
      match (wilG f anti c).g.field h with | .quark _ => true | _ => false).length ≤ 1 := by
    rcases c with _ | _ | _ <;> cases anti <;> exact Nat.le_refl 1
  rw [targetFactor, fermionOrderSign_eq_one t _ hch, one_mul, targetFactorEdges_wilG f anti c t]
  rcases c with _ | _ | _ <;> cases anti <;>
    simp only [Option.getD_none, Option.getD_some, ite_true, ite_false, Bool.false_eq_true, twoLegs] at h0 h1 h2 h3 <;>
    simp only [slotsG, ite_true, ite_false, Bool.false_eq_true, targetFactorOn, hb, reduceCtorEq, twoAmpF, twoAmp] <;>
    congr 1 <;> funext j <;> fin_cases j <;> first | rfl | exact h0 | exact h1 | exact h2 | exact h3

set_option maxHeartbeats 1000000 in
/-- **[P4.h12.b.g3]** The labels are determined by the assignment. -/
theorem asgG_injective (f : Fin nf) (anti : Bool) (c : Option Bool) :
    Function.Injective fun z : TwoIdx × Fin 3 => asgG f anti c z.1 z.2 := by
  rintro ⟨⟨⟨a1, a2, a3, a4⟩, b1, b2, b3, b4⟩, m⟩ ⟨⟨⟨a1', a2', a3', a4'⟩, b1', b2', b3', b4'⟩, m'⟩ hxy
  have e0 := congrFun hxy (0 : Fin 14)
  have e1 := congrFun hxy (1 : Fin 14)
  have e2 := congrFun hxy (2 : Fin 14)
  have e3 := congrFun hxy (3 : Fin 14)
  have em := congrFun hxy (9 : Fin 14)
  have e0' : (b1, a1) = (b1', a1') := by rcases c with _ | _ | _ <;> cases anti <;> exact e0
  have e1' : (b2, a2) = (b2', a2') := by rcases c with _ | _ | _ <;> cases anti <;> exact e1
  have e2' : (b3, a3) = (b3', a3') := by rcases c with _ | _ | _ <;> cases anti <;> exact e2
  have e3' : (b4, a4) = (b4', a4') := by rcases c with _ | _ | _ <;> cases anti <;> exact e3
  have em' : m = m' := by rcases c with _ | _ | _ <;> cases anti <;> exact congrArg Prod.snd em
  simp only [Prod.mk.injEq] at e0' e1' e2' e3' ⊢
  exact ⟨⟨⟨e0'.2, e1'.2, e2'.2, e3'.2⟩, e0'.1, e1'.1, e2'.1, e3'.1⟩, em'⟩

/-- **[P4.h12.b.g4]** Only target half-edges carry a spin label. -/
theorem asgG_spin (f : Fin nf) (anti : Bool) (c : Option Bool) (x : TwoIdx) (m : Fin 3) : tgtSpinOnly (asgG f anti c x m) := by
  intro h hh
  rcases c with _ | _ | _ <;> cases anti <;> fin_cases h <;> first | rfl | exact absurd rfl hh

/-- **[P4.h12.b.d18]** Half-edges at the Wilson vertex of gluon `2` towards the right quark leg and towards gluon `1`. -/
def wilEnd : Option Bool → Fin 14 × Fin 14
  | some _ => (12, 11)
  | none => (11, 12)

set_option maxHeartbeats 4000000 in
/-- **[P4.h12.b.g5a]** The Wilson generator at vertex `3` for the placement `none`, in quark flow. -/
theorem eikColor_wilGN3 (f : Fin nf) (anti : Bool) (σ : Assign (wilG f anti none)) :
    eikonalVertexColor σ (8 : Fin 14) (9 : Fin 14) (10 : Fin 14) =
      (if anti then -Model.SM.eikonalColor (adjOf ((wilG f anti none).g.field (10 : Fin 14)) (σ (10 : Fin 14)).2) (colAt σ (8 : Fin 14)) (colAt σ (9 : Fin 14))
      else Model.SM.eikonalColor (adjOf ((wilG f anti none).g.field (10 : Fin 14)) (σ (10 : Fin 14)).2) (colAt σ (9 : Fin 14)) (colAt σ (8 : Fin 14))) := by
  cases anti <;> simp only [eikonalVertexColor, Bool.false_eq_true, ite_false, ite_true]
  · change 1 * _ = _
    exact one_mul _
  · change (-1 : ℂ) * _ = _
    exact neg_one_mul _

set_option maxHeartbeats 4000000 in
/-- **[P4.h12.b.g5b]** The Wilson generator at vertex `4` for the placement `none`, in quark flow. -/
theorem eikColor_wilGN4 (f : Fin nf) (anti : Bool) (σ : Assign (wilG f anti none)) :
    eikonalVertexColor σ (11 : Fin 14) (12 : Fin 14) (13 : Fin 14) =
      (if anti then -Model.SM.eikonalColor (adjOf ((wilG f anti none).g.field (13 : Fin 14)) (σ (13 : Fin 14)).2) (colAt σ (12 : Fin 14)) (colAt σ (11 : Fin 14))
      else Model.SM.eikonalColor (adjOf ((wilG f anti none).g.field (13 : Fin 14)) (σ (13 : Fin 14)).2) (colAt σ (11 : Fin 14)) (colAt σ (12 : Fin 14))) := by
  cases anti <;> simp only [eikonalVertexColor, Bool.false_eq_true, ite_false, ite_true]
  · change 1 * _ = _
    exact one_mul _
  · change (-1 : ℂ) * _ = _
    exact neg_one_mul _

set_option maxHeartbeats 4000000 in
/-- **[P4.h12.b.g5c]** The Wilson generator at vertex `3` for the placement `(some false)`, in quark flow. -/
theorem eikColor_wilGR3 (f : Fin nf) (anti : Bool) (σ : Assign (wilG f anti (some false))) :
    eikonalVertexColor σ (8 : Fin 14) (9 : Fin 14) (10 : Fin 14) =
      (if anti then -Model.SM.eikonalColor (adjOf ((wilG f anti (some false)).g.field (10 : Fin 14)) (σ (10 : Fin 14)).2) (colAt σ (8 : Fin 14)) (colAt σ (9 : Fin 14))
      else Model.SM.eikonalColor (adjOf ((wilG f anti (some false)).g.field (10 : Fin 14)) (σ (10 : Fin 14)).2) (colAt σ (9 : Fin 14)) (colAt σ (8 : Fin 14))) := by
  cases anti <;> simp only [eikonalVertexColor, Bool.false_eq_true, ite_false, ite_true]
  · change 1 * _ = _
    exact one_mul _
  · change (-1 : ℂ) * _ = _
    exact neg_one_mul _

set_option maxHeartbeats 4000000 in
/-- **[P4.h12.b.g5d]** The Wilson generator at vertex `4` for the placement `(some false)`, in quark flow. -/
theorem eikColor_wilGR4 (f : Fin nf) (anti : Bool) (σ : Assign (wilG f anti (some false))) :
    eikonalVertexColor σ (11 : Fin 14) (12 : Fin 14) (13 : Fin 14) =
      (if anti then -Model.SM.eikonalColor (adjOf ((wilG f anti (some false)).g.field (13 : Fin 14)) (σ (13 : Fin 14)).2) (colAt σ (11 : Fin 14)) (colAt σ (12 : Fin 14))
      else Model.SM.eikonalColor (adjOf ((wilG f anti (some false)).g.field (13 : Fin 14)) (σ (13 : Fin 14)).2) (colAt σ (12 : Fin 14)) (colAt σ (11 : Fin 14))) := by
  cases anti <;> simp only [eikonalVertexColor, Bool.false_eq_true, ite_false, ite_true]
  · change 1 * _ = _
    exact one_mul _
  · change (-1 : ℂ) * _ = _
    exact neg_one_mul _

set_option maxHeartbeats 4000000 in
/-- **[P4.h12.b.g5e]** The Wilson generator at vertex `3` for the placement `(some true)`, in quark flow. -/
theorem eikColor_wilGL3 (f : Fin nf) (anti : Bool) (σ : Assign (wilG f anti (some true))) :
    eikonalVertexColor σ (8 : Fin 14) (9 : Fin 14) (10 : Fin 14) =
      (if anti then -Model.SM.eikonalColor (adjOf ((wilG f anti (some true)).g.field (10 : Fin 14)) (σ (10 : Fin 14)).2) (colAt σ (8 : Fin 14)) (colAt σ (9 : Fin 14))
      else Model.SM.eikonalColor (adjOf ((wilG f anti (some true)).g.field (10 : Fin 14)) (σ (10 : Fin 14)).2) (colAt σ (9 : Fin 14)) (colAt σ (8 : Fin 14))) := by
  cases anti <;> simp only [eikonalVertexColor, Bool.false_eq_true, ite_false, ite_true]
  · change 1 * _ = _
    exact one_mul _
  · change (-1 : ℂ) * _ = _
    exact neg_one_mul _

set_option maxHeartbeats 4000000 in
/-- **[P4.h12.b.g5f]** The Wilson generator at vertex `4` for the placement `(some true)`, in quark flow. -/
theorem eikColor_wilGL4 (f : Fin nf) (anti : Bool) (σ : Assign (wilG f anti (some true))) :
    eikonalVertexColor σ (11 : Fin 14) (12 : Fin 14) (13 : Fin 14) =
      (if anti then -Model.SM.eikonalColor (adjOf ((wilG f anti (some true)).g.field (13 : Fin 14)) (σ (13 : Fin 14)).2) (colAt σ (11 : Fin 14)) (colAt σ (12 : Fin 14))
      else Model.SM.eikonalColor (adjOf ((wilG f anti (some true)).g.field (13 : Fin 14)) (σ (13 : Fin 14)).2) (colAt σ (12 : Fin 14)) (colAt σ (11 : Fin 14))) := by
  cases anti <;> simp only [eikonalVertexColor, Bool.false_eq_true, ite_false, ite_true]
  · change 1 * _ = _
    exact one_mul _
  · change (-1 : ℂ) * _ = _
    exact neg_one_mul _

/-- **[P4.h12.b.g5]** Wilson generators of `wilG` in quark flow. -/
theorem eikonalVertexColor_wilG (f : Fin nf) (anti : Bool) (c : Option Bool) (σ : Assign (wilG f anti c)) :
    eikonalVertexColor σ (8 : Fin 14) (9 : Fin 14) (10 : Fin 14) = (if anti then -Model.SM.eikonalColor (adjOf ((wilG f anti c).g.field (10 : Fin 14)) (σ (10 : Fin 14)).2) (colAt σ (8 : Fin 14)) (colAt σ (9 : Fin 14))
      else Model.SM.eikonalColor (adjOf ((wilG f anti c).g.field (10 : Fin 14)) (σ (10 : Fin 14)).2) (colAt σ (9 : Fin 14)) (colAt σ (8 : Fin 14))) ∧
    eikonalVertexColor σ (11 : Fin 14) (12 : Fin 14) (13 : Fin 14) =
      (if anti then -Model.SM.eikonalColor (adjOf ((wilG f anti c).g.field (13 : Fin 14)) (σ (13 : Fin 14)).2) (colAt σ (wilEnd c).2) (colAt σ (wilEnd c).1)
      else Model.SM.eikonalColor (adjOf ((wilG f anti c).g.field (13 : Fin 14)) (σ (13 : Fin 14)).2) (colAt σ (wilEnd c).1) (colAt σ (wilEnd c).2)) := by
  rcases c with _ | _ | _
  · exact ⟨eikColor_wilGN3 f anti σ, eikColor_wilGN4 f anti σ⟩
  · exact ⟨eikColor_wilGR3 f anti σ, eikColor_wilGR4 f anti σ⟩
  · exact ⟨eikColor_wilGL3 f anti σ, eikColor_wilGL4 f anti σ⟩

set_option maxHeartbeats 1600000 in
/-- **[P4.h12.b.g6]** Vertex colours of `wilG`. -/
theorem vertexColor_wilG (f : Fin nf) (anti : Bool) (c : Option Bool) (t : Term (wilG f anti c)) (σ : Assign (wilG f anti c)) :
    vertexColorFactor t σ (0 : Fin 5) = 1 ∧
    vertexColorFactor t σ (1 : Fin 5) = (if colAt σ (5 : Fin 14) = colAt σ (4 : Fin 14) then 1 else 0) ∧
    vertexColorFactor t σ (2 : Fin 5) = (if colAt σ (7 : Fin 14) = colAt σ (6 : Fin 14) then 1 else 0) ∧
    vertexColorFactor t σ (3 : Fin 5) = eikonalVertexColor σ (8 : Fin 14) (9 : Fin 14) (10 : Fin 14) ∧
    vertexColorFactor t σ (4 : Fin 5) = eikonalVertexColor σ (11 : Fin 14) (12 : Fin 14) (13 : Fin 14) := by
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩
  · exact vertexColorFactor_op t σ (v := (1 : Fin 5)) rfl (e := (5 : Fin 14)) (p := (4 : Fin 14))
      (by rcases c with _ | _ | _ <;> cases anti <;> simp (config := {decide := true}) [findField, hList, List.finRange_succ, FieldKind.dual]) (by rcases c with _ | _ | _ <;> cases anti <;> rfl)
  · exact vertexColorFactor_op t σ (v := (2 : Fin 5)) rfl (e := (7 : Fin 14)) (p := (6 : Fin 14))
      (by rcases c with _ | _ | _ <;> cases anti <;> simp (config := {decide := true}) [findField, hList, List.finRange_succ, FieldKind.dual]) (by rcases c with _ | _ | _ <;> cases anti <;> rfl)
  · exact vertexColorFactor_emission t σ (v := (3 : Fin 5)) rfl
      (by rcases c with _ | _ | _ <;> cases anti <;> simp (config := {decide := true}) [findField, hList, List.finRange_succ, FieldKind.dual])
      (by rcases c with _ | _ | _ <;> cases anti <;> simp (config := {decide := true}) [findField, hList, List.finRange_succ, FieldKind.dual])
      (by rcases c with _ | _ | _ <;> cases anti <;> simp (config := {decide := true}) [findField, hList, List.finRange_succ, FieldKind.dual])
  · exact vertexColorFactor_emission t σ (v := (4 : Fin 5)) rfl
      (by rcases c with _ | _ | _ <;> cases anti <;> simp (config := {decide := true}) [findField, hList, List.finRange_succ, FieldKind.dual])
      (by rcases c with _ | _ | _ <;> cases anti <;> simp (config := {decide := true}) [findField, hList, List.finRange_succ, FieldKind.dual])
      (by rcases c with _ | _ | _ <;> cases anti <;> simp (config := {decide := true}) [findField, hList, List.finRange_succ, FieldKind.dual])

/-- **[P4.h12.b.g7]** The colour factor of `wilG` as its vertex colours and line deltas. -/
theorem colorFactorD_wilG (f : Fin nf) (anti : Bool) (c : Option Bool) (t : Term (wilG f anti c)) (σ : Assign (wilG f anti c)) :
    colorFactorD t σ = (vertexColorFactor t σ (0 : Fin 5) * vertexColorFactor t σ (1 : Fin 5) * vertexColorFactor t σ (2 : Fin 5) *
        vertexColorFactor t σ (3 : Fin 5) * vertexColorFactor t σ (4 : Fin 5)) *
      (pairColorFactor σ (0 : Fin 14) * (pairColorFactor σ (1 : Fin 14) * (pairColorFactor σ (2 : Fin 14) *
        (pairColorFactor σ (3 : Fin 14) * (pairColorFactor σ (5 : Fin 14) * (pairColorFactor σ (7 : Fin 14) *
          pairColorFactor σ (9 : Fin 14))))))) := by
  have hrep : (Finset.univ.filter fun h : Fin (wilG f anti c).g.nH => h < (wilG f anti c).g.pair h) =
      ({0, 1, 2, 3, 5, 7, 9} : Finset (Fin 14)) := by
    rcases c with _ | _ | _
    · change (Finset.univ.filter fun h : Fin 14 => h < (![4, 6, 10, 13, 0, 8, 1, 11, 5, 12, 2, 7, 9, 3] : Fin 14 → Fin 14) h) = _
      decide
    all_goals
      change (Finset.univ.filter fun h : Fin 14 => h < (![4, 6, 10, 13, 0, 8, 1, 12, 5, 11, 2, 9, 7, 3] : Fin 14 → Fin 14) h) = _
      decide
  rw [colorFactorD_eq_prod, hrep]
  refine congrArg₂ (· * ·) (Fin.prod_univ_five _) ?_
  have hp : ∀ g : Fin 14 → ℂ, ∏ h ∈ ({0, 1, 2, 3, 5, 7, 9} : Finset (Fin 14)), g h =
      g 0 * (g 1 * (g 2 * (g 3 * (g 5 * (g 7 * g 9))))) := by
    intro g
    rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
  exact hp _

set_option maxHeartbeats 1600000 in
/-- **[P4.h12.b.g8]** An assignment with a nonzero colour factor is one of [P4.h12.b.gd2]. -/
theorem exists_asgG (f : Fin nf) (anti : Bool) (c : Option Bool) (t : Term (wilG f anti c))
    (σ : Assign (wilG f anti c)) (hσ : tgtSpinOnly σ) (h : colorFactorD t σ ≠ 0) :
    ∃ z : TwoIdx × Fin 3, asgG f anti c z.1 z.2 = σ := by
  obtain ⟨-, v1, v2, -, -⟩ := vertexColor_wilG f anti c t σ
  rw [colorFactorD_wilG, v1, v2] at h
  simp only [mul_ne_zero_iff] at h
  obtain ⟨⟨⟨⟨⟨-, w1⟩, w2⟩, -⟩, -⟩, p0, p1, p2, p3, p5, p7, p9⟩ := h
  have w1 := of_ite_ne_zero w1
  have w2 := of_ite_ne_zero w2
  have q0 : colAt σ (0 : Fin 14) = colAt σ (4 : Fin 14) := by rcases c with _ | _ | _ <;> cases anti <;> exact of_ite_ne_zero p0
  have q1 : colAt σ (1 : Fin 14) = colAt σ (6 : Fin 14) := by rcases c with _ | _ | _ <;> cases anti <;> exact of_ite_ne_zero p1
  have q2 : adjOf ((wilG f anti c).g.field (2 : Fin 14)) (σ (2 : Fin 14)).2 = adjOf ((wilG f anti c).g.field (10 : Fin 14)) (σ (10 : Fin 14)).2 := by rcases c with _ | _ | _ <;> cases anti <;> exact of_ite_ne_zero p2
  have q3 : adjOf ((wilG f anti c).g.field (3 : Fin 14)) (σ (3 : Fin 14)).2 = adjOf ((wilG f anti c).g.field (13 : Fin 14)) (σ (13 : Fin 14)).2 := by rcases c with _ | _ | _ <;> cases anti <;> exact of_ite_ne_zero p3
  have q5 : colAt σ (5 : Fin 14) = colAt σ (8 : Fin 14) := by rcases c with _ | _ | _ <;> cases anti <;> exact of_ite_ne_zero p5
  rcases c with _ | _ | _ <;> cases anti
  · have q7 : colAt σ (7 : Fin 14) = colAt σ (11 : Fin 14) := of_ite_ne_zero p7
    have q9 : colAt σ (9 : Fin 14) = colAt σ (12 : Fin 14) := of_ite_ne_zero p9
    refine ⟨((((σ (0 : Fin 14)).2, (σ (1 : Fin 14)).2, (σ (2 : Fin 14)).2, (σ (3 : Fin 14)).2),
        (σ (0 : Fin 14)).1, (σ (1 : Fin 14)).1, (σ (2 : Fin 14)).1, (σ (3 : Fin 14)).1), (σ (9 : Fin 14)).2), ?_⟩
    funext h
    fin_cases h
    · rfl
    · rfl
    · rfl
    · rfl
    · exact Prod.ext (hσ (4 : Fin 14) (by simp)).symm q0
    · exact Prod.ext rfl (q0.trans w1.symm)
    · exact Prod.ext (hσ (6 : Fin 14) (by simp)).symm q1
    · exact Prod.ext rfl (q1.trans w2.symm)
    · exact Prod.ext rfl (q0.trans (w1.symm.trans q5))
    · exact Prod.ext rfl rfl
    · exact Prod.ext (hσ (10 : Fin 14) (by simp)).symm (Fin.ext (congrArg Fin.val q2))
    · exact Prod.ext rfl (q1.trans (w2.symm.trans q7))
    · exact Prod.ext rfl q9
    · exact Prod.ext (hσ (13 : Fin 14) (by simp)).symm (Fin.ext (congrArg Fin.val q3))
  · have q7 : colAt σ (7 : Fin 14) = colAt σ (11 : Fin 14) := of_ite_ne_zero p7
    have q9 : colAt σ (9 : Fin 14) = colAt σ (12 : Fin 14) := of_ite_ne_zero p9
    refine ⟨((((σ (0 : Fin 14)).2, (σ (1 : Fin 14)).2, (σ (2 : Fin 14)).2, (σ (3 : Fin 14)).2),
        (σ (0 : Fin 14)).1, (σ (1 : Fin 14)).1, (σ (2 : Fin 14)).1, (σ (3 : Fin 14)).1), (σ (9 : Fin 14)).2), ?_⟩
    funext h
    fin_cases h
    · rfl
    · rfl
    · rfl
    · rfl
    · exact Prod.ext (hσ (4 : Fin 14) (by simp)).symm q0
    · exact Prod.ext rfl (q0.trans w1.symm)
    · exact Prod.ext (hσ (6 : Fin 14) (by simp)).symm q1
    · exact Prod.ext rfl (q1.trans w2.symm)
    · exact Prod.ext rfl (q0.trans (w1.symm.trans q5))
    · exact Prod.ext rfl rfl
    · exact Prod.ext (hσ (10 : Fin 14) (by simp)).symm (Fin.ext (congrArg Fin.val q2))
    · exact Prod.ext rfl (q1.trans (w2.symm.trans q7))
    · exact Prod.ext rfl q9
    · exact Prod.ext (hσ (13 : Fin 14) (by simp)).symm (Fin.ext (congrArg Fin.val q3))
  · have q7 : colAt σ (7 : Fin 14) = colAt σ (12 : Fin 14) := of_ite_ne_zero p7
    have q9 : colAt σ (9 : Fin 14) = colAt σ (11 : Fin 14) := of_ite_ne_zero p9
    refine ⟨((((σ (0 : Fin 14)).2, (σ (1 : Fin 14)).2, (σ (2 : Fin 14)).2, (σ (3 : Fin 14)).2),
        (σ (0 : Fin 14)).1, (σ (1 : Fin 14)).1, (σ (2 : Fin 14)).1, (σ (3 : Fin 14)).1), (σ (9 : Fin 14)).2), ?_⟩
    funext h
    fin_cases h
    · rfl
    · rfl
    · rfl
    · rfl
    · exact Prod.ext (hσ (4 : Fin 14) (by simp)).symm q0
    · exact Prod.ext rfl (q0.trans w1.symm)
    · exact Prod.ext (hσ (6 : Fin 14) (by simp)).symm q1
    · exact Prod.ext rfl (q1.trans w2.symm)
    · exact Prod.ext rfl (q0.trans (w1.symm.trans q5))
    · exact Prod.ext rfl rfl
    · exact Prod.ext (hσ (10 : Fin 14) (by simp)).symm (Fin.ext (congrArg Fin.val q2))
    · exact Prod.ext rfl q9
    · exact Prod.ext rfl (q1.trans (w2.symm.trans q7))
    · exact Prod.ext (hσ (13 : Fin 14) (by simp)).symm (Fin.ext (congrArg Fin.val q3))
  · have q7 : colAt σ (7 : Fin 14) = colAt σ (12 : Fin 14) := of_ite_ne_zero p7
    have q9 : colAt σ (9 : Fin 14) = colAt σ (11 : Fin 14) := of_ite_ne_zero p9
    refine ⟨((((σ (0 : Fin 14)).2, (σ (1 : Fin 14)).2, (σ (2 : Fin 14)).2, (σ (3 : Fin 14)).2),
        (σ (0 : Fin 14)).1, (σ (1 : Fin 14)).1, (σ (2 : Fin 14)).1, (σ (3 : Fin 14)).1), (σ (9 : Fin 14)).2), ?_⟩
    funext h
    fin_cases h
    · rfl
    · rfl
    · rfl
    · rfl
    · exact Prod.ext (hσ (4 : Fin 14) (by simp)).symm q0
    · exact Prod.ext rfl (q0.trans w1.symm)
    · exact Prod.ext (hσ (6 : Fin 14) (by simp)).symm q1
    · exact Prod.ext rfl (q1.trans w2.symm)
    · exact Prod.ext rfl (q0.trans (w1.symm.trans q5))
    · exact Prod.ext rfl rfl
    · exact Prod.ext (hσ (10 : Fin 14) (by simp)).symm (Fin.ext (congrArg Fin.val q2))
    · exact Prod.ext rfl q9
    · exact Prod.ext rfl (q1.trans (w2.symm.trans q7))
    · exact Prod.ext (hσ (13 : Fin 14) (by simp)).symm (Fin.ext (congrArg Fin.val q3))
  · have q7 : colAt σ (7 : Fin 14) = colAt σ (12 : Fin 14) := of_ite_ne_zero p7
    have q9 : colAt σ (9 : Fin 14) = colAt σ (11 : Fin 14) := of_ite_ne_zero p9
    refine ⟨((((σ (0 : Fin 14)).2, (σ (1 : Fin 14)).2, (σ (2 : Fin 14)).2, (σ (3 : Fin 14)).2),
        (σ (0 : Fin 14)).1, (σ (1 : Fin 14)).1, (σ (2 : Fin 14)).1, (σ (3 : Fin 14)).1), (σ (9 : Fin 14)).2), ?_⟩
    funext h
    fin_cases h
    · rfl
    · rfl
    · rfl
    · rfl
    · exact Prod.ext (hσ (4 : Fin 14) (by simp)).symm q0
    · exact Prod.ext rfl (q0.trans w1.symm)
    · exact Prod.ext (hσ (6 : Fin 14) (by simp)).symm q1
    · exact Prod.ext rfl (q1.trans w2.symm)
    · exact Prod.ext rfl (q0.trans (w1.symm.trans q5))
    · exact Prod.ext rfl rfl
    · exact Prod.ext (hσ (10 : Fin 14) (by simp)).symm (Fin.ext (congrArg Fin.val q2))
    · exact Prod.ext rfl q9
    · exact Prod.ext rfl (q1.trans (w2.symm.trans q7))
    · exact Prod.ext (hσ (13 : Fin 14) (by simp)).symm (Fin.ext (congrArg Fin.val q3))
  · have q7 : colAt σ (7 : Fin 14) = colAt σ (12 : Fin 14) := of_ite_ne_zero p7
    have q9 : colAt σ (9 : Fin 14) = colAt σ (11 : Fin 14) := of_ite_ne_zero p9
    refine ⟨((((σ (0 : Fin 14)).2, (σ (1 : Fin 14)).2, (σ (2 : Fin 14)).2, (σ (3 : Fin 14)).2),
        (σ (0 : Fin 14)).1, (σ (1 : Fin 14)).1, (σ (2 : Fin 14)).1, (σ (3 : Fin 14)).1), (σ (9 : Fin 14)).2), ?_⟩
    funext h
    fin_cases h
    · rfl
    · rfl
    · rfl
    · rfl
    · exact Prod.ext (hσ (4 : Fin 14) (by simp)).symm q0
    · exact Prod.ext rfl (q0.trans w1.symm)
    · exact Prod.ext (hσ (6 : Fin 14) (by simp)).symm q1
    · exact Prod.ext rfl (q1.trans w2.symm)
    · exact Prod.ext rfl (q0.trans (w1.symm.trans q5))
    · exact Prod.ext rfl rfl
    · exact Prod.ext (hσ (10 : Fin 14) (by simp)).symm (Fin.ext (congrArg Fin.val q2))
    · exact Prod.ext rfl q9
    · exact Prod.ext rfl (q1.trans (w2.symm.trans q7))
    · exact Prod.ext (hσ (13 : Fin 14) (by simp)).symm (Fin.ext (congrArg Fin.val q3))

set_option maxHeartbeats 1000000 in
/-- **[P4.h12.b.g9]** Colour factor of `wilG` on [P4.h12.b.gd2]: the same as for the DIS graph [P4.h12.b.d7a]. -/
theorem colorFactorD_asgG (f : Fin nf) (anti : Bool) (c : Option Bool) (t : Term (wilG f anti c))
    (x : TwoIdx) (m : Fin 3) : colorFactorD t (asgG f anti c x m) =
      if anti then Model.SM.eikonalColor (adjOf (nf := 0) .gluon x.1.2.2.1) x.1.1 m * Model.SM.eikonalColor (adjOf (nf := 0) .gluon x.1.2.2.2) m x.1.2.1
      else Model.SM.eikonalColor (adjOf (nf := 0) .gluon x.1.2.2.2) x.1.2.1 m * Model.SM.eikonalColor (adjOf (nf := 0) .gluon x.1.2.2.1) m x.1.1 := by
  obtain ⟨v0, v1, v2, v3, v4⟩ := vertexColor_wilG f anti c t (asgG f anti c x m)
  obtain ⟨e3, e4⟩ := eikonalVertexColor_wilG f anti c (asgG f anti c x m)
  have p : ∀ h : Fin 14, h ∈ ({0, 1, 2, 3, 5, 7, 9} : Finset (Fin 14)) → pairColorFactor (asgG f anti c x m) h = 1 := by
    intro h hh
    simp only [Finset.mem_insert, Finset.mem_singleton] at hh
    rcases c with _ | _ | _ <;> rcases hh with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases anti <;> exact ite_eq_left rfl
  have a1 : colAt (asgG f anti c x m) (5 : Fin 14) = colAt (asgG f anti c x m) (4 : Fin 14) := by
    rcases c with _ | _ | _ <;> cases anti <;> rfl
  have a2 : colAt (asgG f anti c x m) (7 : Fin 14) = colAt (asgG f anti c x m) (6 : Fin 14) := by
    rcases c with _ | _ | _ <;> cases anti <;> rfl
  rw [colorFactorD_wilG, v0, v1, v2, v3, v4, e3, e4, ite_eq_left a1, ite_eq_left a2, p 0 (by decide), p 1 (by decide), p 2 (by decide),
    p 3 (by decide), p 5 (by decide), p 7 (by decide), p 9 (by decide)]
  simp only [one_mul, mul_one]
  cases anti
  · refine (mul_comm _ _).trans ?_
    rcases c with _ | _ | _ <;> rfl
  · refine (neg_mul_neg _ _).trans ?_
    rcases c with _ | _ | _ <;> rfl

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
/-- **[P4.h12.b.12] Index sum of the PDF graph with two gluons on the Wilson line:** the same sum over target labels as [P4.h12.b.11]. -/
theorem sum_wilG (f : Fin nf) (anti : Bool) (c : Option Bool) (t t' : Term (wilG f anti c))
    (hb : t.blobMap = none) (L : FullLoop (wilG f anti c)) {K g₁ g₂ : LC}
    (h0 : t.vertexMom (0 : Fin 14) L = (twoLegs c K g₁ g₂).1) (h1 : lcNeg (t.vertexMom (1 : Fin 14) L) = (twoLegs c K g₁ g₂).2)
    (h2 : (if c.getD true then t.vertexMom (2 : Fin 14) L else lcNeg (t.vertexMom (2 : Fin 14) L)) = g₁)
    (h3 : (if c.getD false then t.vertexMom (3 : Fin 14) L else lcNeg (t.vertexMom (3 : Fin 14) L)) = g₂)
    (N : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℂ) :
    ∑ σ ∈ Finset.univ.filter (fun σ : Assign (wilG f anti c) => tgtSpinOnly σ),
      colorFactorD t' σ * targetFactor t σ L (0 : Fin 5) *
        N (spin4 ((wilG f anti c).g.field (0 : Fin 14)) (σ (0 : Fin 14)).1)
          (spin4 ((wilG f anti c).g.field (1 : Fin 14)) (σ (1 : Fin 14)).1)
          (spin4 ((wilG f anti c).g.field (2 : Fin 14)) (σ (2 : Fin 14)).1)
          (spin4 ((wilG f anti c).g.field (3 : Fin 14)) (σ (3 : Fin 14)).1) =
      ∑ x : TwoIdx, twoColor anti x * twoAmpF t.kin.T f anti c K g₁ g₂ x * N x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 := by
  rw [sum_reindex (fun z => asgG f anti c z.1 z.2) (asgG_injective f anti c) _ (fun z => asgG_spin f anti c z.1 z.2)
    fun σ hσ hne => exists_asgG f anti c t' σ hσ (left_ne_zero_of_mul (left_ne_zero_of_mul hne))]
  refine Finset.sum_congr rfl fun x _ => ?_
  have e : ∀ m : Fin 3, colorFactorD t' (asgG f anti c x m) * targetFactor t (asgG f anti c x m) L (0 : Fin 5) *
        N (spin4 ((wilG f anti c).g.field (0 : Fin 14)) (asgG f anti c x m (0 : Fin 14)).1)
          (spin4 ((wilG f anti c).g.field (1 : Fin 14)) (asgG f anti c x m (1 : Fin 14)).1)
          (spin4 ((wilG f anti c).g.field (2 : Fin 14)) (asgG f anti c x m (2 : Fin 14)).1)
          (spin4 ((wilG f anti c).g.field (3 : Fin 14)) (asgG f anti c x m (3 : Fin 14)).1) =
      colorFactorD t' (asgG f anti c x m) * (twoAmpF t.kin.T f anti c K g₁ g₂ x * N x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2) := by
    intro m
    rw [targetFactor_wilG f anti c t hb L h0 h1 h2 h3, mul_assoc]
    rcases c with _ | _ | _ <;> cases anti <;> rfl
  refine (Finset.sum_congr rfl fun m _ => e m).trans ?_
  rw [← Finset.sum_mul, mul_assoc]
  refine congrArg (· * _) ?_
  cases anti
  · exact Finset.sum_congr rfl fun m _ => colorFactorD_asgG f false c t' x m
  · exact Finset.sum_congr rfl fun m _ => colorFactorD_asgG f true c t' x m

end OrderTwo

end DISFact
