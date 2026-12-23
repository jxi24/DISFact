import DISFact.Assembly.OrderOneWardSum
import DISFact.Assembly.OrderOneWardCut

/-! # The common three-leg integrand and explicit routings of the order-one Ward step

The contraction of the three-leg amplitude shared by the cut-adjacent DIS graph and the Wilson
graph, its pole regularity from [H3], and routings of the two graphs by the total momentum `K` and
the gluon momentum `g`. Used for [P4.h8.m15]. -/

namespace DISFact

namespace OrderOne

open _root_.DISFact.GE CtGraphs MeasureTheory Filter Topology

variable {nf : ℕ}

/-- **[P4.h8.w.d22]** Dirac and Lorentz projection of the target legs: `n·A` for the gluon and `γ⁺/2`
between the quark legs, read along the quark flow. -/
noncomputable def wardProj (anti : Bool) (s0 s1 μ : Fin 4) : ℂ :=
  DiracModel4.g (cvec wilsonDir) (Chain.basisSlot μ) *
    if anti then ((1 / 2 : ℂ) • D4.γ (cvec ⟨0, 1, 0⟩)) s0 s1
    else ((1 / 2 : ℂ) • D4.γ (cvec ⟨0, 1, 0⟩)) s1 s0

/-- **[P4.h8.w.d23]** Contracted three-leg amplitude at total momentum `K` and gluon momentum `g`. -/
noncomputable def wardSum (T : TargetSubgraph nf) (f : Fin nf) (left anti : Bool) (K g : LC) : ℂ :=
  ∑ x : WardIdx, wardColor anti x * wardAmp T f left anti K g x * wardProj anti x.2.1 x.2.2.1 x.2.2.2

/-- **[P4.h8.w.d24]** [P4.h8.w.d23] on the slice `K⁺ = A`. -/
noncomputable def wardSlice (T : TargetSubgraph nf) (f : Fin nf) (left anti : Bool) (A : ℝ)
    (y : WardVar) (s : ℝ) : ℂ :=
  wardSum T f left anti ⟨A, y.1.1, y.1.2⟩ ⟨s, y.2.1, y.2.2⟩

set_option maxRecDepth 8000 in
/-- **[P4.h8.w.h40]** The contracted amplitude on the slice satisfies the hypotheses of the pole
limit, from [H3]. -/
theorem exists_poleRegular_wardSlice (T : TargetSubgraph nf) (hT : T.CollinearScaling) (f : Fin nf)
    (left anti : Bool) {A : ℝ} (hA : 0 < A) (hAP : A < T.Pplus) :
    ∃ a α : ℝ, 0 < a ∧ 0 < α ∧ PoleRegular a α (wardSlice T f left anti A) := by
  have key : ∀ {legs : List (FieldKind nf × Bool)} {ks : LC → LC → Fin legs.length → LC}
      (_ : WardLegs T legs ks) (sp : WardIdx → (j : Fin legs.length) → (legs.get j).1.spinIdx)
      (co : WardIdx → (j : Fin legs.length) → (legs.get j).1.colorIdx)
      (_ : ∀ y s, wardSlice T f left anti A y s = ∑ x : WardIdx,
        (wardColor anti x * wardProj anti x.2.1 x.2.2.1 x.2.2.2) *
          sliceAmp T legs ks A (sp x) (co x) y s),
      ∃ a α : ℝ, 0 < a ∧ 0 < α ∧ PoleRegular a α (wardSlice T f left anti A) := by
    intro legs ks h sp co he
    obtain ⟨a, α, ha, hα, H⟩ := exists_poleRegular_sliceAmp hT h hA hAP
    refine ⟨a, α, ha, hα, ?_⟩
    have hs := PoleRegular.sum (a := a) (α := α) Finset.univ
      (fun x : WardIdx => wardColor anti x * wardProj anti x.2.1 x.2.2.1 x.2.2.2)
      (F := fun x => sliceAmp T legs ks A (sp x) (co x)) (fun x _ => H (sp x) (co x))
    have hf : wardSlice T f left anti A = _ := funext fun y => funext fun s => he y s
    rw [hf]
    exact hs
  cases left <;> cases anti
  · exact key (wardLegs_right T (.quark f) (.antiquark f))
      (fun x => Fin.cons x.2.1 (Fin.cons x.2.2.1 (Fin.cons x.2.2.2 finZeroElim)))
      (fun x => Fin.cons x.1.1 (Fin.cons x.1.2.1 (Fin.cons x.1.2.2 finZeroElim)))
      fun y s => by
        unfold wardSlice wardSum
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [mul_right_comm]
        rfl
  · exact key (wardLegs_right T (.antiquark f) (.quark f))
      (fun x => Fin.cons x.2.1 (Fin.cons x.2.2.1 (Fin.cons x.2.2.2 finZeroElim)))
      (fun x => Fin.cons x.1.1 (Fin.cons x.1.2.1 (Fin.cons x.1.2.2 finZeroElim)))
      fun y s => by
        unfold wardSlice wardSum
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [mul_right_comm]
        rfl
  · exact key (wardLegs_left T (.quark f) (.antiquark f))
      (fun x => Fin.cons x.2.1 (Fin.cons x.2.2.2 (Fin.cons x.2.2.1 finZeroElim)))
      (fun x => Fin.cons x.1.1 (Fin.cons x.1.2.2 (Fin.cons x.1.2.1 finZeroElim)))
      fun y s => by
        unfold wardSlice wardSum
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [mul_right_comm]
        rfl
  · exact key (wardLegs_left T (.antiquark f) (.quark f))
      (fun x => Fin.cons x.2.1 (Fin.cons x.2.2.2 (Fin.cons x.2.2.1 finZeroElim)))
      (fun x => Fin.cons x.1.1 (Fin.cons x.1.2.2 (Fin.cons x.1.2.1 finZeroElim)))
      fun y s => by
        unfold wardSlice wardSum
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [mul_right_comm]
        rfl

/-- **[P4.h8.w.h40a]** Unfolded forms of [P4.h8.w.d23] and [P4.h8.w.d24]. -/
theorem wardSum_eq (T : TargetSubgraph nf) (f : Fin nf) (left anti : Bool) (K g : LC) :
    wardSum T f left anti K g = ∑ x : WardIdx, wardColor anti x * wardAmp T f left anti K g x *
        wardProj anti x.2.1 x.2.2.1 x.2.2.2 ∧
      wardSlice T f left anti K.plus ((K.minus, K.perp), (g.minus, g.perp)) g.plus =
        wardSum T f left anti K g := ⟨rfl, rfl⟩

attribute [irreducible] wardSum wardSlice

/-! ### Routings by `K` and `g` -/

/-- **[P4.h8.w.d25]** Loop coefficients of the cut-adjacent graph for loop momenta `K`, `g`. -/
def adjCoeff (left : Bool) : Fin 10 → Fin 2 → ℤ :=
  if left then ![![1, -1], ![-1, 0], ![0, 1], ![-1, 1], ![1, -1], ![-1, 0], ![1, 0], ![-1, 1],
    ![1, 0], ![0, -1]]
  else ![![1, 0], ![-1, 1], ![0, -1], ![-1, 0], ![1, 0], ![-1, 1], ![1, -1], ![-1, 0], ![1, -1],
    ![0, 1]]

/-- **[P4.h8.w.d26]** Photon coefficients of the cut-adjacent graph. -/
def adjQ : Fin 10 → ℤ := ![0, 0, 0, 0, 1, -1, 0, -1, 1, 0]

/-- **[P4.h8.w.d27]** Loop coefficients of the Wilson graph for loop momenta `K`, `g`. -/
def wilsonCoeff (left : Bool) : Fin 10 → Fin 2 → ℤ :=
  if left then ![![1, -1], ![-1, 0], ![0, 1], ![-1, 1], ![1, -1], ![1, 0], ![-1, 0], ![-1, 1],
    ![1, 0], ![0, -1]]
  else ![![1, 0], ![-1, 1], ![0, -1], ![-1, 0], ![1, 0], ![1, -1], ![-1, 1], ![-1, 0], ![1, -1],
    ![0, 1]]

/-- **[P4.h8.w.h41a]** Both representatives have two loops. -/
theorem ward_loops (f : Fin nf) (left anti : Bool) :
    (orderOneAdjacentGraph f left anti).g.loops = 2 ∧
      (orderOneWilsonGraph f left anti).g.loops = 2 := by
  constructor <;> simp [FGraph.loops]

/-- **[P4.h8.w.d33]** Loop `0` (`K`) and loop `1` (`g`) of a two-loop graph. -/
def loopIx {N : ℕ} (h : N = 2) (j : Fin 2) : Fin N := Fin.cast h.symm j

/-- **[P4.h8.w.h41b]** The two loops are distinct. -/
theorem loopIx_ne {N : ℕ} (h : N = 2) : loopIx h 1 ≠ loopIx h 0 := by
  subst h; decide

/-- **[P4.h8.w.h41c]** Coordinate condition transported from two loops. -/
theorem coord_cast {N : ℕ} (h : N = 2) (c : Fin 10 → Fin 2 → ℤ) (e : Fin 2 → Fin 10)
    (hc : ∀ j, c (e j) = Pi.single j 1) (j : Fin N) :
    (fun k : Fin N => c (e (Fin.cast h j)) (Fin.cast h k)) = Pi.single j 1 := by
  subst h; exact hc j

/-- **[P4.h8.w.d28]** Routing of the cut-adjacent graph by `K` and `g`. -/
def adjRouting (f : Fin nf) (left anti : Bool) :
    MomentumRouting (orderOneAdjacentGraph f left anti) where
  loopCoeff := fun h k => adjCoeff left h (Fin.cast (ward_loops f left anti).1 k)
  qCoeff := adjQ
  pair_loop := by
    have h : ∀ h : Fin 10, adjCoeff left ((![3, 6, 9, 0, 7, 8, 1, 4, 5, 2] : Fin 10 → Fin 10) h) =
        -adjCoeff left h := by cases left <;> decide
    exact fun e => funext fun k => congrFun (h e) (Fin.cast (ward_loops f left anti).1 k)
  pair_q := by
    change ∀ h : Fin 10, adjQ ((![3, 6, 9, 0, 7, 8, 1, 4, 5, 2] : Fin 10 → Fin 10) h) = -adjQ h
    decide
  cons_loop := by
    have h : ∀ (v : Fin 4) (k : Fin 2), ∑ h ∈ Finset.univ.filter (fun h : Fin 10 =>
        (![0, 0, 0, 1, 1, 2, 2, 3, 3, 3] : Fin 10 → Fin 4) h = v), adjCoeff left h k = 0 := by
      cases left <;> decide
    intro v
    funext k
    rw [Finset.sum_apply]
    exact h v (Fin.cast (ward_loops f left anti).1 k)
  cons_q := by
    have h : ∀ v : Fin 4, ∑ h ∈ Finset.univ.filter (fun h : Fin 10 =>
        (![0, 0, 0, 1, 1, 2, 2, 3, 3, 3] : Fin 10 → Fin 4) h = v), adjQ h =
        (![0, 1, -1, 0] : Fin 4 → ℤ) v := by decide
    intro v
    refine (h v).trans ?_
    fin_cases v <;> simp [qSource, VertexKind.photonFlavor]
  coord := fun k => (if left then (![6, 2] : Fin 2 → Fin 10) else (![0, 9] : Fin 2 → Fin 10))
    (Fin.cast (ward_loops f left anti).1 k)
  coord_loop := by
    have h : ∀ j : Fin 2, adjCoeff left ((if left then (![6, 2] : Fin 2 → Fin 10)
        else (![0, 9] : Fin 2 → Fin 10)) j) = Pi.single j 1 := by cases left <;> decide
    exact fun j => coord_cast (ward_loops f left anti).1 _ _ h j

/-- **[P4.h8.w.d29]** Routing of the Wilson graph by `K` (on the cut Wilson line) and `g`. -/
def wilsonRouting (f : Fin nf) (left anti : Bool) :
    MomentumRouting (orderOneWilsonGraph f left anti) where
  loopCoeff := fun h k => wilsonCoeff left h (Fin.cast (ward_loops f left anti).2 k)
  qCoeff := fun _ => 0
  pair_loop := by
    have h : ∀ h : Fin 10, wilsonCoeff left
        ((![3, 5, 9, 0, 7, 1, 8, 4, 6, 2] : Fin 10 → Fin 10) h) = -wilsonCoeff left h := by
      cases left <;> decide
    exact fun e => funext fun k => congrFun (h e) (Fin.cast (ward_loops f left anti).2 k)
  pair_q := fun _ => rfl
  cons_loop := by
    have h : ∀ (v : Fin 4) (k : Fin 2), ∑ h ∈ Finset.univ.filter (fun h : Fin 10 =>
        (![0, 0, 0, 1, 1, 2, 2, 3, 3, 3] : Fin 10 → Fin 4) h = v), wilsonCoeff left h k = 0 := by
      cases left <;> decide
    intro v
    funext k
    rw [Finset.sum_apply]
    exact h v (Fin.cast (ward_loops f left anti).2 k)
  cons_q := by
    intro v
    rw [Finset.sum_const_zero]
    cases anti <;> fin_cases v <;> simp [qSource, VertexKind.photonFlavor]
  coord := fun k => (if left then (![8, 2] : Fin 2 → Fin 10) else (![4, 9] : Fin 2 → Fin 10))
    (Fin.cast (ward_loops f left anti).2 k)
  coord_loop := by
    have h : ∀ j : Fin 2, wilsonCoeff left ((if left then (![8, 2] : Fin 2 → Fin 10)
        else (![4, 9] : Fin 2 → Fin 10)) j) = Pi.single j 1 := by cases left <;> decide
    exact fun j => coord_cast (ward_loops f left anti).2 _ _ h j

/-- **[P4.h8.w.d30]** Combination `a K + b g + c q` of light-cone vectors. -/
noncomputable def lcComb (a b c : ℤ) (K g q : LC) : LC :=
  ⟨a * K.plus + b * g.plus + c * q.plus, a * K.minus + b * g.minus + c * q.minus,
    (a : ℝ) • K.perp + (b : ℝ) • g.perp + (c : ℝ) • q.perp⟩

/-- **[P4.h8.w.d34]** Loop momenta `K` and `g` of the two graphs. -/
def adjK (f : Fin nf) (left anti : Bool) : Fin 2 → Fin (orderOneAdjacentGraph f left anti).g.loops :=
  loopIx (ward_loops f left anti).1

/-- **[P4.h8.w.d35]** The same for the Wilson graph. -/
def wilK (f : Fin nf) (left anti : Bool) : Fin 2 → Fin (orderOneWilsonGraph f left anti).g.loops :=
  loopIx (ward_loops f left anti).2

/-- **[P4.h8.w.h41]** Line momenta in the two routings. -/
theorem lineMomentum_adjRouting (f : Fin nf) (left anti : Bool) (q : LC) (e : Fin 10)
    (L : FullLoop (orderOneAdjacentGraph f left anti)) :
    lineMomentum (adjRouting f left anti) q e L =
      lcComb (adjCoeff left e 0) (adjCoeff left e 1) (adjQ e) (L (adjK f left anti 0))
        (L (adjK f left anti 1)) q := by
  have hL := (ward_loops f left anti).1
  have hij : adjK f left anti 1 ≠ adjK f left anti 0 := loopIx_ne hL
  simp only [lineMomentum, lcAdd, zlin, lcZsmul, sum_two_loops hL hij]
  rfl

/-- **[P4.h8.w.h42]** Line momenta of the Wilson graph. -/
theorem lineMomentum_wilsonRouting (f : Fin nf) (left anti : Bool) (q : LC) (e : Fin 10)
    (L : FullLoop (orderOneWilsonGraph f left anti)) :
    lineMomentum (wilsonRouting f left anti) q e L =
      lcComb (wilsonCoeff left e 0) (wilsonCoeff left e 1) 0 (L (wilK f left anti 0))
        (L (wilK f left anti 1)) q := by
  have hL := (ward_loops f left anti).2
  have hij : wilK f left anti 1 ≠ wilK f left anti 0 := loopIx_ne hL
  simp only [lineMomentum, lcAdd, zlin, lcZsmul, sum_two_loops hL hij]
  rfl

/-- **[P4.h8.w.h43]** Target-leg momenta for the coefficients of the two routings. -/
theorem lcComb_target (left : Bool) (K g q : LC) :
    lcComb (if left then 1 else 1) (if left then -1 else 0) 0 K g q =
        (if left then lcSub K g else K) ∧
      lcNeg (lcComb (if left then -1 else -1) (if left then 0 else 1) 0 K g q) =
        (if left then K else lcSub K g) ∧
      (if left then lcComb 0 (if left then 1 else -1) 0 K g q
        else lcNeg (lcComb 0 (if left then 1 else -1) 0 K g q)) = g := by
  obtain ⟨Kp, Km, KT⟩ := K
  obtain ⟨gp, gm, gT⟩ := g
  cases left <;> refine ⟨?_, ?_, ?_⟩ <;>
    simp only [lcComb, lcNeg, lcSub, ite_true, ite_false, Bool.false_eq_true, LC.mk.injEq,
      Int.cast_one, Int.cast_neg, Int.cast_zero] <;>
    refine ⟨by ring, by ring, ?_⟩ <;> module

end OrderOne

end DISFact
