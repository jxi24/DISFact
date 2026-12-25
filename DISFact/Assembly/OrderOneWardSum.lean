import DISFact.Assembly.OrderOneWardHard
import DISFact.Assembly.OrderOneWardH3

/-! # Index sums of the order-one representatives

The sums over colour and Dirac labels of the cut-adjacent DIS graph and of the one-emission Wilson
graph both reduce to one contraction of the three-leg target amplitude. Used for [P4.h8.m15]. -/

namespace DISFact

namespace OrderOne

open _root_.DISFact.GE CtGraphs MeasureTheory Filter Topology

variable {nf : ℕ}

/-- **[P4.h8.w.d15]** Labels of the three target legs: colours of the two quark legs and of the
gluon, Dirac labels of the quark legs, Lorentz label of the gluon. -/
abbrev WardIdx : Type := (Fin 3 × Fin 3 × Fin 8) × (Fin 4 × Fin 4 × Fin 4)

/-- **[P4.h8.w.d16]** Three-leg target amplitude of the representatives, with total momentum `K` and
gluon momentum `g`, in the slot order of [GE.E11]. -/
noncomputable def wardAmp (T : TargetSubgraph nf) (f : Fin nf) :
    Bool → Bool → LC → LC → WardIdx → ℂ
  | true, false, K, g, x => T.amp [(.quark f, true), (.gluon, true), (.antiquark f, false)]
      ![lcSub K g, g, K] (Fin.cons x.2.1 (Fin.cons x.2.2.2 (Fin.cons x.2.2.1 finZeroElim)))
      (Fin.cons x.1.1 (Fin.cons x.1.2.2 (Fin.cons x.1.2.1 finZeroElim)))
  | true, true, K, g, x => T.amp [(.antiquark f, true), (.gluon, true), (.quark f, false)]
      ![lcSub K g, g, K] (Fin.cons x.2.1 (Fin.cons x.2.2.2 (Fin.cons x.2.2.1 finZeroElim)))
      (Fin.cons x.1.1 (Fin.cons x.1.2.2 (Fin.cons x.1.2.1 finZeroElim)))
  | false, false, K, g, x => T.amp [(.quark f, true), (.antiquark f, false), (.gluon, false)]
      ![K, lcSub K g, g] (Fin.cons x.2.1 (Fin.cons x.2.2.1 (Fin.cons x.2.2.2 finZeroElim)))
      (Fin.cons x.1.1 (Fin.cons x.1.2.1 (Fin.cons x.1.2.2 finZeroElim)))
  | false, true, K, g, x => T.amp [(.antiquark f, true), (.quark f, false), (.gluon, false)]
      ![K, lcSub K g, g] (Fin.cons x.2.1 (Fin.cons x.2.2.1 (Fin.cons x.2.2.2 finZeroElim)))
      (Fin.cons x.1.1 (Fin.cons x.1.2.1 (Fin.cons x.1.2.2 finZeroElim)))

/-- **[P4.h8.w.d17]** Colour matrix element in quark-flow order ([P4.h8.h9], [P4.h8.h10]). -/
noncomputable def wardColor (anti : Bool) (x : WardIdx) : ℂ :=
  if anti then Model.SM.eikonalColor (adjOf (nf := 0) .gluon x.1.2.2) x.1.1 x.1.2.1
  else Model.SM.eikonalColor (adjOf (nf := 0) .gluon x.1.2.2) x.1.2.1 x.1.1

/-- **[P4.h8.w.d18]** Index of one half-edge from a Dirac, a fundamental and an adjoint label. -/
def wardHIdx : (fk : FieldKind nf) → Fin 4 → Fin 3 → Fin 8 → fk.spinIdx × evColor fk
  | .quark _, s, c, _ => (s, c)
  | .antiquark _, s, c, _ => (s, c)
  | .gluon, s, _, a => (s, a)
  | .ghost, _, _, a => ((), a)
  | .antighost, _, _, a => ((), a)
  | .eikonal, _, c, _ => ((), c)

/-- **[P4.h8.w.d19]** Assignment of the cut-adjacent graph with given target labels. -/
def adjAssign (f : Fin nf) (left anti : Bool) (x : WardIdx) :
    Assign (orderOneAdjacentGraph f left anti) := fun h =>
  wardHIdx ((orderOneAdjacentGraph f left anti).g.field h)
    ((![x.2.1, x.2.2.1, x.2.2.2, 0, 0, 0, 0, 0, 0, 0] : Fin 10 → Fin 4) h)
    ((![x.1.1, x.1.2.1, 0, x.1.1, x.1.1, x.1.2.1, x.1.2.1, x.1.1, x.1.2.1, 0] : Fin 10 → Fin 3) h)
    x.1.2.2

/-- **[P4.h8.w.d20]** Assignment of the Wilson graph with given target labels. -/
def wilsonAssign (f : Fin nf) (left anti : Bool) (x : WardIdx) :
    Assign (orderOneWilsonGraph f left anti) := fun h =>
  wardHIdx ((orderOneWilsonGraph f left anti).g.field h)
    ((![x.2.1, x.2.2.1, x.2.2.2, 0, 0, 0, 0, 0, 0, 0] : Fin 10 → Fin 4) h)
    ((![x.1.1, x.1.2.1, 0, x.1.1, x.1.1, x.1.2.1, x.1.2.1, x.1.1, x.1.2.1, 0] : Fin 10 → Fin 3) h)
    x.1.2.2

/-- **[P4.h8.w.h29]** Slot order [GE.E11] of a three-leg target with the legs of the
representatives. -/
theorem targetFactorEdges_three {Γ : CutGraph nf} (t : Term Γ) (v : Fin Γ.g.nV)
    {a b c : Fin Γ.g.nH} (h : (hList Γ v).Perm [a, b, c])
    (h1 : targetLegOrderKey (Γ := Γ) a < targetLegOrderKey b)
    (h2 : targetLegOrderKey (Γ := Γ) b < targetLegOrderKey c) :
    targetFactorEdges t v = [a, b, c] := by
  have hl : 3 ≤ (hList Γ v).length := by rw [h.length_eq]; rfl
  unfold targetFactorEdges
  simp only [hl, ite_true]
  have hs := List.pairwise_mergeSort
    (le := fun a b : Fin Γ.g.nH => decide (targetLegOrderKey a ≤ targetLegOrderKey b))
    (fun a b c h1 h2 => by simp only [decide_eq_true_eq] at *; omega)
    (fun a b => by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega) (hList Γ v)
  have hp := (List.mergeSort_perm (hList Γ v)
    (fun a b => decide (targetLegOrderKey (Γ := Γ) a ≤ targetLegOrderKey b))).trans h
  refine List.Perm.eq_of_pairwise (le := fun a b : Fin Γ.g.nH =>
    decide (targetLegOrderKey a ≤ targetLegOrderKey b)) ?_ hs ?_ hp
  · intro x y hx hy h3 h4
    have hx' := hp.mem_iff.1 hx
    simp only [List.mem_cons, List.not_mem_nil, or_false, decide_eq_true_eq] at *
    rcases hx' with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;> first | rfl | omega
  · simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, decide_eq_true_eq]
    refine ⟨?_, ?_, ?_, List.Pairwise.nil⟩
    · rintro x (rfl | rfl) <;> omega
    · rintro x rfl; omega
    · rintro x hx; exact absurd hx id

/-- **[P4.h8.w.d21]** Slot order of the target legs of the representatives. -/
def wardSlots (left : Bool) : List (Fin 10) := if left then [0, 2, 1] else [0, 1, 2]

/-- **[P4.h8.w.h30]** Slot order [GE.E11] at the cut-adjacent graph. -/
theorem targetFactorEdges_adjacent (f : Fin nf) (left anti : Bool)
    (t : Term (orderOneAdjacentGraph f left anti)) :
    targetFactorEdges t (0 : Fin 4) = wardSlots left := by
  have hf := f.isLt
  have k0 : targetLegOrderKey (Γ := orderOneAdjacentGraph f left anti) (0 : Fin 10) =
      if anti then 0 + (nf + f.val) else 0 + f.val := by cases left <;> cases anti <;> rfl
  have k1 : targetLegOrderKey (Γ := orderOneAdjacentGraph f left anti) (1 : Fin 10) =
      2 * nf + 4 + if anti then f.val else nf + f.val := by cases left <;> cases anti <;> rfl
  have k2 : targetLegOrderKey (Γ := orderOneAdjacentGraph f left anti) (2 : Fin 10) =
      (if left then 0 else 2 * nf + 4) + 2 * nf := by cases left <;> cases anti <;> rfl
  have hl : hList (orderOneAdjacentGraph f left anti) (0 : Fin 4) = ([0, 1, 2] : List (Fin 10)) := by
    simp (config := {decide := true}) [hList, List.finRange_succ] <;> rfl
  cases left
  · refine targetFactorEdges_three t (0 : Fin 4) (a := (0 : Fin 10)) (b := (1 : Fin 10))
      (c := (2 : Fin 10)) (by rw [hl]) ?_ ?_ <;>
    · simp only [k0, k1, k2]; cases anti <;> simp <;> omega
  · refine targetFactorEdges_three t (0 : Fin 4) (a := (0 : Fin 10)) (b := (2 : Fin 10))
      (c := (1 : Fin 10)) (by rw [hl]; exact (List.Perm.swap _ _ _).cons _) ?_ ?_ <;>
    · simp only [k0, k1, k2]; cases anti <;> simp <;> omega

/-- **[P4.h8.w.h31]** Slot order [GE.E11] at the Wilson graph. -/
theorem targetFactorEdges_wilson (f : Fin nf) (left anti : Bool)
    (t : Term (orderOneWilsonGraph f left anti)) :
    targetFactorEdges t (0 : Fin 4) = wardSlots left := by
  have hf := f.isLt
  have k0 : targetLegOrderKey (Γ := orderOneWilsonGraph f left anti) (0 : Fin 10) =
      if anti then 0 + (nf + f.val) else 0 + f.val := by cases left <;> cases anti <;> rfl
  have k1 : targetLegOrderKey (Γ := orderOneWilsonGraph f left anti) (1 : Fin 10) =
      2 * nf + 4 + if anti then f.val else nf + f.val := by cases left <;> cases anti <;> rfl
  have k2 : targetLegOrderKey (Γ := orderOneWilsonGraph f left anti) (2 : Fin 10) =
      (if left then 0 else 2 * nf + 4) + 2 * nf := by cases left <;> cases anti <;> rfl
  have hl : hList (orderOneWilsonGraph f left anti) (0 : Fin 4) = ([0, 1, 2] : List (Fin 10)) := by
    simp (config := {decide := true}) [hList, List.finRange_succ] <;> rfl
  cases left
  · refine targetFactorEdges_three t (0 : Fin 4) (a := (0 : Fin 10)) (b := (1 : Fin 10))
      (c := (2 : Fin 10)) (by rw [hl]) ?_ ?_ <;>
    · simp only [k0, k1, k2]; cases anti <;> simp <;> omega
  · refine targetFactorEdges_three t (0 : Fin 4) (a := (0 : Fin 10)) (b := (2 : Fin 10))
      (c := (1 : Fin 10)) (by rw [hl]; exact (List.Perm.swap _ _ _).cons _) ?_ ?_ <;>
    · simp only [k0, k1, k2]; cases anti <;> simp <;> omega

set_option maxHeartbeats 1000000 in
/-- **[P4.h8.w.h32]** Target factor of the cut-adjacent graph on [P4.h8.w.d19]. -/
theorem targetFactor_adjAssign (f : Fin nf) (left anti : Bool)
    (t : Term (orderOneAdjacentGraph f left anti)) (hb : t.blobMap = none)
    (L : FullLoop (orderOneAdjacentGraph f left anti)) {K g : LC}
    (h0 : t.vertexMom (0 : Fin 10) L = if left then lcSub K g else K)
    (h1 : lcNeg (t.vertexMom (1 : Fin 10) L) = if left then K else lcSub K g)
    (h2 : (if left then t.vertexMom (2 : Fin 10) L else lcNeg (t.vertexMom (2 : Fin 10) L)) = g)
    (x : WardIdx) :
    targetFactor t (adjAssign f left anti x) L (0 : Fin 4) = wardAmp t.kin.T f left anti K g x := by
  rw [targetFactor_eq_on_of_edges (targetFactorEdges_adjacent f left anti t) (by cases left <;> simp [wardSlots])]
  cases left <;> cases anti <;>
    simp only [ite_true, ite_false, Bool.false_eq_true] at h0 h1 h2 <;>
    simp only [wardSlots, ite_true, ite_false, Bool.false_eq_true, targetFactorOn, hb, reduceCtorEq,
      wardAmp] <;>
    congr 1 <;> funext j <;> fin_cases j <;> first | rfl | exact h0 | exact h1 | exact h2

set_option maxHeartbeats 1000000 in
/-- **[P4.h8.w.h33]** Target factor of the Wilson graph on [P4.h8.w.d20]. -/
theorem targetFactor_wilsonAssign (f : Fin nf) (left anti : Bool)
    (t : Term (orderOneWilsonGraph f left anti)) (hb : t.blobMap = none)
    (L : FullLoop (orderOneWilsonGraph f left anti)) {K g : LC}
    (h0 : t.vertexMom (0 : Fin 10) L = if left then lcSub K g else K)
    (h1 : lcNeg (t.vertexMom (1 : Fin 10) L) = if left then K else lcSub K g)
    (h2 : (if left then t.vertexMom (2 : Fin 10) L else lcNeg (t.vertexMom (2 : Fin 10) L)) = g)
    (x : WardIdx) :
    targetFactor t (wilsonAssign f left anti x) L (0 : Fin 4) =
      wardAmp t.kin.T f left anti K g x := by
  rw [targetFactor_eq_on_of_edges (targetFactorEdges_wilson f left anti t) (by cases left <;> simp [wardSlots])]
  cases left <;> cases anti <;>
    simp only [ite_true, ite_false, Bool.false_eq_true] at h0 h1 h2 <;>
    simp only [wardSlots, ite_true, ite_false, Bool.false_eq_true, targetFactorOn, hb, reduceCtorEq,
      wardAmp] <;>
    congr 1 <;> funext j <;> fin_cases j <;> first | rfl | exact h0 | exact h1 | exact h2

/-- **[P4.h8.w.h34]** Colour factor of the cut-adjacent graph on [P4.h8.w.d19]. -/
theorem colorFactorD_adjAssign (f : Fin nf) (left anti : Bool)
    (t : Term (orderOneAdjacentGraph f left anti)) (x : WardIdx) :
    colorFactorD t (adjAssign f left anti x) = wardColor anti x := by
  refine (orderOneWard_adjacentColor f left anti t (adjAssign f left anti x) x.1.1 x.1.2.1
    (adjOf (nf := 0) .gluon x.1.2.2) ?_ ?_ ?_ ?_).trans rfl
  · intro h hh
    simp only [Finset.mem_insert, Finset.mem_singleton] at hh
    rcases hh with rfl | rfl | rfl | rfl <;> cases anti <;> rfl
  · intro h hh
    simp only [Finset.mem_insert, Finset.mem_singleton] at hh
    rcases hh with rfl | rfl | rfl | rfl <;> cases anti <;> rfl
  · cases anti <;> rfl
  · cases anti <;> rfl

set_option maxHeartbeats 1000000 in
/-- **[P4.h8.w.h35]** Colour deltas of the cut-adjacent graph. -/
theorem col_eq_of_adjacent (f : Fin nf) (left anti : Bool)
    (t : Term (orderOneAdjacentGraph f left anti)) (σ : Assign (orderOneAdjacentGraph f left anti))
    (h : colorFactorD t σ ≠ 0) :
    (colAt σ (0 : Fin 10) = colAt σ (3 : Fin 10) ∧ colAt σ (3 : Fin 10) = colAt σ (4 : Fin 10) ∧
      colAt σ (4 : Fin 10) = colAt σ (7 : Fin 10)) ∧
    (colAt σ (1 : Fin 10) = colAt σ (6 : Fin 10) ∧ colAt σ (6 : Fin 10) = colAt σ (5 : Fin 10) ∧
      colAt σ (5 : Fin 10) = colAt σ (8 : Fin 10)) ∧
    adjOf ((orderOneAdjacentGraph f left anti).g.field (2 : Fin 10)) (σ (2 : Fin 10)).2 =
      adjOf ((orderOneAdjacentGraph f left anti).g.field (9 : Fin 10)) (σ (9 : Fin 10)).2 := by
  rw [colorFactorD_eq_prod] at h
  have hv := fun v => (Finset.prod_ne_zero_iff.1 (left_ne_zero_of_mul h)) v (Finset.mem_univ v)
  have hp := fun e he => (Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul h)) e
    (Finset.mem_filter.2 ⟨Finset.mem_univ e, he⟩)
  have p0 := hp (0 : Fin 10) (by change (0 : Fin 10) < 3; decide)
  have p1 := hp (1 : Fin 10) (by change (1 : Fin 10) < 6; decide)
  have p2 := hp (2 : Fin 10) (by change (2 : Fin 10) < 9; decide)
  have p4 := hp (4 : Fin 10) (by change (4 : Fin 10) < 7; decide)
  have p5 := hp (5 : Fin 10) (by change (5 : Fin 10) < 8; decide)
  have v1 := hv (1 : Fin 4)
  have v2 := hv (2 : Fin 4)
  have ifne : ∀ {p : Prop} [Decidable p], (if p then (1 : ℂ) else 0) ≠ 0 → p := by
    intro p _ h; by_contra hn; exact h (ite_eq_right hn)
  have q0 : colAt σ (0 : Fin 10) = colAt σ (3 : Fin 10) := by
    cases anti <;> exact ifne p0
  have q1 : colAt σ (1 : Fin 10) = colAt σ (6 : Fin 10) := by
    cases anti <;> exact ifne p1
  have q4 : colAt σ (4 : Fin 10) = colAt σ (7 : Fin 10) := by
    cases anti <;> exact ifne p4
  have q5 : colAt σ (5 : Fin 10) = colAt σ (8 : Fin 10) := by
    cases anti <;> exact ifne p5
  have q2 : adjOf ((orderOneAdjacentGraph f left anti).g.field (2 : Fin 10)) (σ (2 : Fin 10)).2 =
      adjOf ((orderOneAdjacentGraph f left anti).g.field (9 : Fin 10)) (σ (9 : Fin 10)).2 := by
    cases anti <;> exact ifne p2
  have w1 : colAt σ (3 : Fin 10) = colAt σ (4 : Fin 10) := by
    cases anti <;>
      simp (config := {decide := true}) [vertexColorFactor, isPdfOp, findField, hList,
        List.finRange_succ, slotHE, Model.SM.slotKinds, Model.SM.lineRule, slotField,
        Matrix.one_apply, FieldKind.dual] at v1 <;>
      first | exact ifne v1 | exact (ifne v1).symm
  have w2 : colAt σ (6 : Fin 10) = colAt σ (5 : Fin 10) := by
    cases anti <;>
      simp (config := {decide := true}) [vertexColorFactor, isPdfOp, findField, hList,
        List.finRange_succ, slotHE, Model.SM.slotKinds, Model.SM.lineRule, slotField,
        Matrix.one_apply, FieldKind.dual] at v2 <;>
      first | exact ifne v2 | exact (ifne v2).symm
  exact ⟨⟨q0, w1, q4⟩, ⟨q1, w2, q5⟩, q2⟩

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1000000 in
/-- **[P4.h8.w.h36]** Index sum of the cut-adjacent graph. -/
theorem sum_adjacent (f : Fin nf) (left anti : Bool)
    (t t' : Term (orderOneAdjacentGraph f left anti)) (hb : t.blobMap = none)
    (L : FullLoop (orderOneAdjacentGraph f left anti)) {K g : LC}
    (h0 : t.vertexMom (0 : Fin 10) L = if left then lcSub K g else K)
    (h1 : lcNeg (t.vertexMom (1 : Fin 10) L) = if left then K else lcSub K g)
    (h2 : (if left then t.vertexMom (2 : Fin 10) L else lcNeg (t.vertexMom (2 : Fin 10) L)) = g)
    (N : Fin 4 → Fin 4 → Fin 4 → ℂ) :
    ∑ σ ∈ Finset.univ.filter
        (fun σ : Assign (orderOneAdjacentGraph f left anti) => tgtSpinOnly σ),
      colorFactorD t' σ * targetFactor t σ L (0 : Fin 4) *
        N (spin4 ((orderOneAdjacentGraph f left anti).g.field (0 : Fin 10)) (σ (0 : Fin 10)).1)
          (spin4 ((orderOneAdjacentGraph f left anti).g.field (1 : Fin 10)) (σ (1 : Fin 10)).1)
          (spin4 ((orderOneAdjacentGraph f left anti).g.field (2 : Fin 10)) (σ (2 : Fin 10)).1) =
      ∑ x : WardIdx, wardColor anti x * wardAmp t.kin.T f left anti K g x *
        N x.2.1 x.2.2.1 x.2.2.2 := by
  have hu : ∀ x : WardIdx, x ∈ (Finset.univ : Finset WardIdx) := fun x => Finset.mem_univ x
  symm
  have hval : ∀ x : WardIdx, wardColor anti x * wardAmp t.kin.T f left anti K g x *
      N x.2.1 x.2.2.1 x.2.2.2 = colorFactorD t' (adjAssign f left anti x) *
        targetFactor t (adjAssign f left anti x) L (0 : Fin 4) *
        N (spin4 ((orderOneAdjacentGraph f left anti).g.field (0 : Fin 10))
            (adjAssign f left anti x (0 : Fin 10)).1)
          (spin4 ((orderOneAdjacentGraph f left anti).g.field (1 : Fin 10))
            (adjAssign f left anti x (1 : Fin 10)).1)
          (spin4 ((orderOneAdjacentGraph f left anti).g.field (2 : Fin 10))
            (adjAssign f left anti x (2 : Fin 10)).1) := by
    intro x
    rw [colorFactorD_adjAssign, targetFactor_adjAssign f left anti t hb L h0 h1 h2]
    cases anti <;> rfl
  refine Finset.sum_bij_ne_zero (fun x _ _ => adjAssign f left anti x) ?_ ?_ ?_ ?_
  · intro x _ _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    intro h hh
    cases anti <;> fin_cases h <;> first | rfl | exact absurd rfl hh
  · intro x _ _ y _ _ hxy
    have e0 := congrFun hxy (0 : Fin 10)
    have e1 := congrFun hxy (1 : Fin 10)
    have e2 := congrFun hxy (2 : Fin 10)
    obtain ⟨⟨a1, a2, a3⟩, b1, b2, b3⟩ := x
    obtain ⟨⟨a1', a2', a3'⟩, b1', b2', b3'⟩ := y
    have e0' : (b1, a1) = (b1', a1') := by cases anti <;> exact e0
    have e1' : (b2, a2) = (b2', a2') := by cases anti <;> exact e1
    have e2' : (b3, a3) = (b3', a3') := by cases anti <;> exact e2
    simp only [Prod.mk.injEq] at e0' e1' e2' ⊢
    exact ⟨⟨e0'.2, e1'.2, e2'.2⟩, e0'.1, e1'.1, e2'.1⟩
  · intro σ hσ hne
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
    have hcf : colorFactorD t' σ ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hne)
    obtain ⟨⟨c1, c2, c3⟩, ⟨d1, d2, d3⟩, ha⟩ := col_eq_of_adjacent f left anti t' σ hcf
    obtain ⟨x, hx⟩ : ∃ x : WardIdx, adjAssign f left anti x = σ := by
      cases anti
      · refine ⟨(((σ (0 : Fin 10)).2, (σ (1 : Fin 10)).2, (σ (2 : Fin 10)).2),
          (σ (0 : Fin 10)).1, (σ (1 : Fin 10)).1, (σ (2 : Fin 10)).1), ?_⟩
        funext h
        fin_cases h
        · rfl
        · rfl
        · rfl
        · exact Prod.ext (hσ (3 : Fin 10) (by simp)).symm c1
        · exact Prod.ext (hσ (4 : Fin 10) (by simp)).symm (c1.trans c2)
        · exact Prod.ext (hσ (5 : Fin 10) (by simp)).symm (d1.trans d2)
        · exact Prod.ext (hσ (6 : Fin 10) (by simp)).symm d1
        · exact Prod.ext (hσ (7 : Fin 10) (by simp)).symm (c1.trans (c2.trans c3))
        · exact Prod.ext (hσ (8 : Fin 10) (by simp)).symm (d1.trans (d2.trans d3))
        · exact Prod.ext (hσ (9 : Fin 10) (by simp)).symm (Fin.ext (congrArg Fin.val ha))
      · refine ⟨(((σ (0 : Fin 10)).2, (σ (1 : Fin 10)).2, (σ (2 : Fin 10)).2),
          (σ (0 : Fin 10)).1, (σ (1 : Fin 10)).1, (σ (2 : Fin 10)).1), ?_⟩
        funext h
        fin_cases h
        · rfl
        · rfl
        · rfl
        · exact Prod.ext (hσ (3 : Fin 10) (by simp)).symm c1
        · exact Prod.ext (hσ (4 : Fin 10) (by simp)).symm (c1.trans c2)
        · exact Prod.ext (hσ (5 : Fin 10) (by simp)).symm (d1.trans d2)
        · exact Prod.ext (hσ (6 : Fin 10) (by simp)).symm d1
        · exact Prod.ext (hσ (7 : Fin 10) (by simp)).symm (c1.trans (c2.trans c3))
        · exact Prod.ext (hσ (8 : Fin 10) (by simp)).symm (d1.trans (d2.trans d3))
        · exact Prod.ext (hσ (9 : Fin 10) (by simp)).symm (Fin.ext (congrArg Fin.val ha))
    subst hx
    exact ⟨x, hu x, fun h0 => hne ((hval x).symm.trans h0), rfl⟩
  · intro x _ _
    exact hval x

set_option maxHeartbeats 1000000 in
/-- **[P4.h8.w.h37]** Colour factor of the Wilson graph on an assignment: line and operator deltas
and the emission colour. -/
theorem colorFactorD_wilson_eq (f : Fin nf) (left anti : Bool)
    (t : Term (orderOneWilsonGraph f left anti)) (σ : Assign (orderOneWilsonGraph f left anti)) :
    colorFactorD t σ = (vertexColorFactor t σ (1 : Fin 4) * vertexColorFactor t σ (2 : Fin 4) *
        eikonalVertexColor σ (7 : Fin 10) (8 : Fin 10) (9 : Fin 10)) *
      (pairColorFactor σ (0 : Fin 10) * pairColorFactor σ (1 : Fin 10) *
        pairColorFactor σ (2 : Fin 10) * pairColorFactor σ (4 : Fin 10) *
        pairColorFactor σ (6 : Fin 10)) := by
  have hrep : (Finset.univ.filter fun h : Fin (orderOneWilsonGraph f left anti).g.nH =>
      h < (orderOneWilsonGraph f left anti).g.pair h) = ({0, 1, 2, 4, 6} : Finset (Fin 10)) := by
    change (Finset.univ.filter fun h : Fin 10 =>
      h < (![3, 5, 9, 0, 7, 1, 8, 4, 6, 2] : Fin 10 → Fin 10) h) = {0, 1, 2, 4, 6}
    decide
  have h0 : vertexColorFactor t σ (0 : Fin 4) = 1 := rfl
  have h3 : vertexColorFactor t σ (3 : Fin 4) =
      eikonalVertexColor σ (7 : Fin 10) (8 : Fin 10) (9 : Fin 10) :=
    vertexColorFactor_emission t σ (v := (3 : Fin 4)) rfl
      (by cases anti <;> simp (config := {decide := true}) [findField, hList, List.finRange_succ,
        FieldKind.dual])
      (by cases anti <;> simp (config := {decide := true}) [findField, hList, List.finRange_succ,
        FieldKind.dual])
      (by cases anti <;> simp (config := {decide := true}) [findField, hList, List.finRange_succ,
        FieldKind.dual])
  rw [colorFactorD_eq_prod, hrep]
  refine congrArg₂ (· * ·) ((Fin.prod_univ_four _).trans ?_) ?_
  · rw [h0, h3, one_mul]
  · have hp : ∀ g : Fin 10 → ℂ, ∏ h ∈ ({0, 1, 2, 4, 6} : Finset (Fin 10)), g h =
        g 0 * g 1 * g 2 * g 4 * g 6 := by
      intro g
      rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide),
        Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
      ring
    exact hp _

set_option maxHeartbeats 1000000 in
/-- **[P4.h8.w.h38]** Operator colour deltas of the Wilson graph. -/
theorem vertexColorFactor_wilson_op (f : Fin nf) (left anti : Bool)
    (t : Term (orderOneWilsonGraph f left anti)) (σ : Assign (orderOneWilsonGraph f left anti)) :
    vertexColorFactor t σ (1 : Fin 4) =
        (if colAt σ (4 : Fin 10) = colAt σ (3 : Fin 10) then 1 else 0) ∧
      vertexColorFactor t σ (2 : Fin 4) =
        (if colAt σ (6 : Fin 10) = colAt σ (5 : Fin 10) then 1 else 0) := by
  constructor
  · refine vertexColorFactor_op t σ (v := (1 : Fin 4)) rfl (e := (4 : Fin 10)) (p := (3 : Fin 10))
      (by cases anti <;> simp (config := {decide := true}) [findField, hList, List.finRange_succ,
        FieldKind.dual]) (by cases anti <;> rfl)
  · refine vertexColorFactor_op t σ (v := (2 : Fin 4)) rfl (e := (6 : Fin 10)) (p := (5 : Fin 10))
      (by cases anti <;> simp (config := {decide := true}) [findField, hList, List.finRange_succ,
        FieldKind.dual]) (by cases anti <;> rfl)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1000000 in
/-- **[P4.h8.w.h39]** Index sum of the Wilson graph; the antiquark orientation has the sign of
Q7. -/
theorem sum_wilson (f : Fin nf) (left anti : Bool)
    (t t' : Term (orderOneWilsonGraph f left anti)) (hb : t.blobMap = none)
    (L : FullLoop (orderOneWilsonGraph f left anti)) {K g : LC}
    (h0 : t.vertexMom (0 : Fin 10) L = if left then lcSub K g else K)
    (h1 : lcNeg (t.vertexMom (1 : Fin 10) L) = if left then K else lcSub K g)
    (h2 : (if left then t.vertexMom (2 : Fin 10) L else lcNeg (t.vertexMom (2 : Fin 10) L)) = g)
    (N : Fin 4 → Fin 4 → Fin 4 → ℂ) :
    ∑ σ ∈ Finset.univ.filter
        (fun σ : Assign (orderOneWilsonGraph f left anti) => tgtSpinOnly σ),
      colorFactorD t' σ * targetFactor t σ L (0 : Fin 4) *
        N (spin4 ((orderOneWilsonGraph f left anti).g.field (0 : Fin 10)) (σ (0 : Fin 10)).1)
          (spin4 ((orderOneWilsonGraph f left anti).g.field (1 : Fin 10)) (σ (1 : Fin 10)).1)
          (spin4 ((orderOneWilsonGraph f left anti).g.field (2 : Fin 10)) (σ (2 : Fin 10)).1) =
      (if anti then -1 else 1) * ∑ x : WardIdx, wardColor anti x *
        wardAmp t.kin.T f left anti K g x * N x.2.1 x.2.2.1 x.2.2.2 := by
  have ifne : ∀ {p : Prop} [Decidable p], (if p then (1 : ℂ) else 0) ≠ 0 → p := by
    intro p _ h; by_contra hn; exact h (ite_eq_right hn)
  have hu : ∀ x : WardIdx, x ∈ (Finset.univ : Finset WardIdx) := fun x => Finset.mem_univ x
  symm
  rw [Finset.mul_sum]
  have hcol : ∀ x : WardIdx, colorFactorD t' (wilsonAssign f left anti x) =
      (if anti then -1 else 1) * wardColor anti x := by
    intro x
    rw [colorFactorD_wilson_eq, (vertexColorFactor_wilson_op f left anti t' _).1,
      (vertexColorFactor_wilson_op f left anti t' _).2, orderOneWard_wilsonColor]
    have a1 : colAt (wilsonAssign f left anti x) (4 : Fin 10) =
        colAt (wilsonAssign f left anti x) (3 : Fin 10) := by cases anti <;> rfl
    have a2 : colAt (wilsonAssign f left anti x) (6 : Fin 10) =
        colAt (wilsonAssign f left anti x) (5 : Fin 10) := by cases anti <;> rfl
    have b0 : pairColorFactor (wilsonAssign f left anti x) (0 : Fin 10) = 1 := by
      cases anti <;> exact ite_eq_left rfl
    have b1 : pairColorFactor (wilsonAssign f left anti x) (1 : Fin 10) = 1 := by
      cases anti <;> exact ite_eq_left rfl
    have b2 : pairColorFactor (wilsonAssign f left anti x) (2 : Fin 10) = 1 := by
      cases anti <;> exact ite_eq_left rfl
    have b4 : pairColorFactor (wilsonAssign f left anti x) (4 : Fin 10) = 1 := by
      cases anti <;> exact ite_eq_left rfl
    have b6 : pairColorFactor (wilsonAssign f left anti x) (6 : Fin 10) = 1 := by
      cases anti <;> exact ite_eq_left rfl
    rw [ite_eq_left a1, ite_eq_left a2, b0, b1, b2, b4, b6]
    simp only [one_mul, mul_one]
    cases anti
    · exact (one_mul _).symm
    · exact (neg_one_mul _).symm
  have hval : ∀ x : WardIdx, (if anti then (-1 : ℂ) else 1) * (wardColor anti x *
      wardAmp t.kin.T f left anti K g x *
      N x.2.1 x.2.2.1 x.2.2.2) = colorFactorD t' (wilsonAssign f left anti x) *
        targetFactor t (wilsonAssign f left anti x) L (0 : Fin 4) *
        N (spin4 ((orderOneWilsonGraph f left anti).g.field (0 : Fin 10))
            (wilsonAssign f left anti x (0 : Fin 10)).1)
          (spin4 ((orderOneWilsonGraph f left anti).g.field (1 : Fin 10))
            (wilsonAssign f left anti x (1 : Fin 10)).1)
          (spin4 ((orderOneWilsonGraph f left anti).g.field (2 : Fin 10))
            (wilsonAssign f left anti x (2 : Fin 10)).1) := by
    intro x
    rw [hcol, targetFactor_wilsonAssign f left anti t hb L h0 h1 h2, ← mul_assoc, ← mul_assoc]
    cases anti <;> rfl
  refine Finset.sum_bij_ne_zero (fun x _ _ => wilsonAssign f left anti x) ?_ ?_ ?_ ?_
  · intro x _ _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    intro h hh
    cases anti <;> fin_cases h <;> first | rfl | exact absurd rfl hh
  · intro x _ _ y _ _ hxy
    have e0 := congrFun hxy (0 : Fin 10)
    have e1 := congrFun hxy (1 : Fin 10)
    have e2 := congrFun hxy (2 : Fin 10)
    obtain ⟨⟨a1, a2, a3⟩, b1, b2, b3⟩ := x
    obtain ⟨⟨a1', a2', a3'⟩, b1', b2', b3'⟩ := y
    have e0' : (b1, a1) = (b1', a1') := by cases anti <;> exact e0
    have e1' : (b2, a2) = (b2', a2') := by cases anti <;> exact e1
    have e2' : (b3, a3) = (b3', a3') := by cases anti <;> exact e2
    simp only [Prod.mk.injEq] at e0' e1' e2' ⊢
    exact ⟨⟨e0'.2, e1'.2, e2'.2⟩, e0'.1, e1'.1, e2'.1⟩
  · intro σ hσ hne
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
    have hcf : colorFactorD t' σ ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hne)
    rw [colorFactorD_wilson_eq, (vertexColorFactor_wilson_op f left anti t' _).1,
      (vertexColorFactor_wilson_op f left anti t' _).2] at hcf
    have hA := left_ne_zero_of_mul hcf
    have hB := right_ne_zero_of_mul hcf
    have w1 := ifne (left_ne_zero_of_mul (left_ne_zero_of_mul hA))
    have w2 := ifne (right_ne_zero_of_mul (left_ne_zero_of_mul hA))
    have p6 := right_ne_zero_of_mul hB
    have p4 := right_ne_zero_of_mul (left_ne_zero_of_mul hB)
    have p2 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hB))
    have p01 := left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hB))
    have p1 := right_ne_zero_of_mul p01
    have p0 := left_ne_zero_of_mul p01
    have q0 : colAt σ (0 : Fin 10) = colAt σ (3 : Fin 10) := by cases anti <;> exact ifne p0
    have q1 : colAt σ (1 : Fin 10) = colAt σ (5 : Fin 10) := by cases anti <;> exact ifne p1
    have q4 : colAt σ (4 : Fin 10) = colAt σ (7 : Fin 10) := by cases anti <;> exact ifne p4
    have q6 : colAt σ (6 : Fin 10) = colAt σ (8 : Fin 10) := by cases anti <;> exact ifne p6
    have ha : adjOf ((orderOneWilsonGraph f left anti).g.field (2 : Fin 10)) (σ (2 : Fin 10)).2 =
        adjOf ((orderOneWilsonGraph f left anti).g.field (9 : Fin 10)) (σ (9 : Fin 10)).2 := by
      cases anti <;> exact ifne p2
    obtain ⟨x, hx⟩ : ∃ x : WardIdx, wilsonAssign f left anti x = σ := by
      cases anti
      · refine ⟨(((σ (0 : Fin 10)).2, (σ (1 : Fin 10)).2, (σ (2 : Fin 10)).2),
          (σ (0 : Fin 10)).1, (σ (1 : Fin 10)).1, (σ (2 : Fin 10)).1), ?_⟩
        funext h
        fin_cases h
        · rfl
        · rfl
        · rfl
        · exact Prod.ext (hσ (3 : Fin 10) (by simp)).symm q0
        · exact Prod.ext rfl (q0.trans w1.symm)
        · exact Prod.ext (hσ (5 : Fin 10) (by simp)).symm q1
        · exact Prod.ext rfl (q1.trans w2.symm)
        · exact Prod.ext rfl (q0.trans (w1.symm.trans q4))
        · exact Prod.ext rfl (q1.trans (w2.symm.trans q6))
        · exact Prod.ext (hσ (9 : Fin 10) (by simp)).symm (Fin.ext (congrArg Fin.val ha))
      · refine ⟨(((σ (0 : Fin 10)).2, (σ (1 : Fin 10)).2, (σ (2 : Fin 10)).2),
          (σ (0 : Fin 10)).1, (σ (1 : Fin 10)).1, (σ (2 : Fin 10)).1), ?_⟩
        funext h
        fin_cases h
        · rfl
        · rfl
        · rfl
        · exact Prod.ext (hσ (3 : Fin 10) (by simp)).symm q0
        · exact Prod.ext rfl (q0.trans w1.symm)
        · exact Prod.ext (hσ (5 : Fin 10) (by simp)).symm q1
        · exact Prod.ext rfl (q1.trans w2.symm)
        · exact Prod.ext rfl (q0.trans (w1.symm.trans q4))
        · exact Prod.ext rfl (q1.trans (w2.symm.trans q6))
        · exact Prod.ext (hσ (9 : Fin 10) (by simp)).symm (Fin.ext (congrArg Fin.val ha))
    subst hx
    exact ⟨x, hu x, fun h0 => hne ((hval x).symm.trans h0), rfl⟩
  · intro x _ _
    exact hval x

end OrderOne

end DISFact
