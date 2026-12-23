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
      (F := fun x => sliceAmp T legs ks A (sp x) (co x)) (fun x _ => H _ _)
    have hf : wardSlice T f left anti A = _ := funext fun y => funext fun s => he y s
    rw [hf]
    exact hs
  cases left <;> cases anti
  · exact key (wardLegs_right T (.quark f) (.antiquark f))
      (fun x => Fin.cons x.2.1 (Fin.cons x.2.2.1 (Fin.cons x.2.2.2 finZeroElim)))
      (fun x => Fin.cons x.1.1 (Fin.cons x.1.2.1 (Fin.cons x.1.2.2 finZeroElim)))
      fun y s => Finset.sum_congr rfl fun x _ => mul_right_comm _ _ _
  · exact key (wardLegs_right T (.antiquark f) (.quark f))
      (fun x => Fin.cons x.2.1 (Fin.cons x.2.2.1 (Fin.cons x.2.2.2 finZeroElim)))
      (fun x => Fin.cons x.1.1 (Fin.cons x.1.2.1 (Fin.cons x.1.2.2 finZeroElim)))
      fun y s => Finset.sum_congr rfl fun x _ => mul_right_comm _ _ _
  · exact key (wardLegs_left T (.quark f) (.antiquark f))
      (fun x => Fin.cons x.2.1 (Fin.cons x.2.2.2 (Fin.cons x.2.2.1 finZeroElim)))
      (fun x => Fin.cons x.1.1 (Fin.cons x.1.2.2 (Fin.cons x.1.2.1 finZeroElim)))
      fun y s => Finset.sum_congr rfl fun x _ => mul_right_comm _ _ _
  · exact key (wardLegs_left T (.antiquark f) (.quark f))
      (fun x => Fin.cons x.2.1 (Fin.cons x.2.2.2 (Fin.cons x.2.2.1 finZeroElim)))
      (fun x => Fin.cons x.1.1 (Fin.cons x.1.2.2 (Fin.cons x.1.2.1 finZeroElim)))
      fun y s => Finset.sum_congr rfl fun x _ => mul_right_comm _ _ _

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

/-- **[P4.h8.w.d28]** Routing of the cut-adjacent graph by `K` and `g`. -/
def adjRouting (f : Fin nf) (left anti : Bool) :
    MomentumRouting (orderOneAdjacentGraph f left anti) where
  loopCoeff := adjCoeff left
  qCoeff := adjQ
  pair_loop := by
    change ∀ h : Fin 10, adjCoeff left ((![3, 6, 9, 0, 7, 8, 1, 4, 5, 2] : Fin 10 → Fin 10) h) =
      -adjCoeff left h
    cases left <;> decide
  pair_q := by
    change ∀ h : Fin 10, adjQ ((![3, 6, 9, 0, 7, 8, 1, 4, 5, 2] : Fin 10 → Fin 10) h) = -adjQ h
    decide
  cons_loop := by
    change ∀ v : Fin 4, ∑ h ∈ Finset.univ.filter (fun h : Fin 10 =>
      (![0, 0, 0, 1, 1, 2, 2, 3, 3, 3] : Fin 10 → Fin 4) h = v), adjCoeff left h = 0
    cases left <;> decide
  cons_q := by
    have h : ∀ v : Fin 4, ∑ h ∈ Finset.univ.filter (fun h : Fin 10 =>
        (![0, 0, 0, 1, 1, 2, 2, 3, 3, 3] : Fin 10 → Fin 4) h = v), adjQ h =
        (![0, 1, -1, 0] : Fin 4 → ℤ) v := by decide
    intro v
    refine (h v).trans ?_
    fin_cases v <;> simp [qSource, VertexKind.photonFlavor]
  coord := if left then (![6, 2] : Fin 2 → Fin 10) else (![0, 9] : Fin 2 → Fin 10)
  coord_loop := by
    change ∀ j : Fin 2, adjCoeff left ((if left then (![6, 2] : Fin 2 → Fin 10)
      else (![0, 9] : Fin 2 → Fin 10)) j) = Pi.single j 1
    cases left <;> decide

/-- **[P4.h8.w.d29]** Routing of the Wilson graph by `K` (on the cut Wilson line) and `g`. -/
def wilsonRouting (f : Fin nf) (left anti : Bool) :
    MomentumRouting (orderOneWilsonGraph f left anti) where
  loopCoeff := wilsonCoeff left
  qCoeff := fun _ => 0
  pair_loop := by
    change ∀ h : Fin 10, wilsonCoeff left ((![3, 5, 9, 0, 7, 1, 8, 4, 6, 2] : Fin 10 → Fin 10) h) =
      -wilsonCoeff left h
    cases left <;> decide
  pair_q := fun _ => rfl
  cons_loop := by
    change ∀ v : Fin 4, ∑ h ∈ Finset.univ.filter (fun h : Fin 10 =>
      (![0, 0, 0, 1, 1, 2, 2, 3, 3, 3] : Fin 10 → Fin 4) h = v), wilsonCoeff left h = 0
    cases left <;> decide
  cons_q := by
    intro v
    rw [Finset.sum_const_zero]
    cases anti <;> fin_cases v <;> simp [qSource, VertexKind.photonFlavor]
  coord := if left then (![8, 2] : Fin 2 → Fin 10) else (![4, 9] : Fin 2 → Fin 10)
  coord_loop := by
    change ∀ j : Fin 2, wilsonCoeff left ((if left then (![8, 2] : Fin 2 → Fin 10)
      else (![4, 9] : Fin 2 → Fin 10)) j) = Pi.single j 1
    cases left <;> decide

/-- **[P4.h8.w.d30]** Combination `a K + b g + c q` of light-cone vectors. -/
noncomputable def lcComb (a b c : ℤ) (K g q : LC) : LC :=
  ⟨a * K.plus + b * g.plus + c * q.plus, a * K.minus + b * g.minus + c * q.minus,
    (a : ℝ) • K.perp + (b : ℝ) • g.perp + (c : ℝ) • q.perp⟩

/-- **[P4.h8.w.h41]** Line momenta in the two routings. -/
theorem lineMomentum_adjRouting (f : Fin nf) (left anti : Bool) (q : LC) (e : Fin 10)
    (L : FullLoop (orderOneAdjacentGraph f left anti)) :
    lineMomentum (adjRouting f left anti) q e L =
      lcComb (adjCoeff left e 0) (adjCoeff left e 1) (adjQ e) (L (0 : Fin 2)) (L (1 : Fin 2)) q := by
  have h1 := Fin.sum_univ_two fun j : Fin 2 => (adjCoeff left e j : ℝ) * (L j).plus
  have h2 := Fin.sum_univ_two fun j : Fin 2 => (adjCoeff left e j : ℝ) * (L j).minus
  have h3 := Fin.sum_univ_two fun j : Fin 2 => (adjCoeff left e j : ℝ) • (L j).perp
  exact congrArg₂ (fun (a : ℝ) (b : ℝ × EuclideanSpace ℝ (Fin 2)) => LC.mk a b.1 b.2)
    (congrArg (· + _) h1) (Prod.ext (congrArg (· + _) h2) (congrArg (· + _) h3))

/-- **[P4.h8.w.h42]** Line momenta of the Wilson graph. -/
theorem lineMomentum_wilsonRouting (f : Fin nf) (left anti : Bool) (q : LC) (e : Fin 10)
    (L : FullLoop (orderOneWilsonGraph f left anti)) :
    lineMomentum (wilsonRouting f left anti) q e L =
      lcComb (wilsonCoeff left e 0) (wilsonCoeff left e 1) 0 (L (0 : Fin 2)) (L (1 : Fin 2)) q := by
  have h1 := Fin.sum_univ_two fun j : Fin 2 => (wilsonCoeff left e j : ℝ) * (L j).plus
  have h2 := Fin.sum_univ_two fun j : Fin 2 => (wilsonCoeff left e j : ℝ) * (L j).minus
  have h3 := Fin.sum_univ_two fun j : Fin 2 => (wilsonCoeff left e j : ℝ) • (L j).perp
  exact congrArg₂ (fun (a : ℝ) (b : ℝ × EuclideanSpace ℝ (Fin 2)) => LC.mk a b.1 b.2)
    (congrArg (· + _) h1) (Prod.ext (congrArg (· + _) h2) (congrArg (· + _) h3))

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
    simp [lcComb, lcNeg, lcSub, LC.mk.injEq, sub_eq_add_neg] <;>
    first | done | (constructor <;> ring) | (refine ⟨by ring, by ring, ?_⟩; abel) | skip

end OrderOne

end DISFact
