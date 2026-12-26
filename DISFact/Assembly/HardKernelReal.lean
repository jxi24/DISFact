import DISFact.Assembly.OrderTwoMembers
import DISFact.Assembly.PartnerIdentityLift
import DISFact.Graphs.BridgeColor
import DISFact.Graphs.PartonicQuarkChain
import DISFact.Graphs.PartonicRealZ

/-!
# The labelled real-emission graphs of a quark target: numerators (P4.h13)

The four order-two DIS graphs with two cut lines and an open quark chain from the target ([P4.h10.a.d6] `ladder`,
`outer true false`, `outer false true`, `struck none`), as explicit graphs `realG`:
* `quarkContraction_real`: colour and spin contraction, `C_F/2 · tr(p̸ M)`;
* `numerator_ladder`, `numerator_outerLeft`, `numerator_outerRight`, `numerator_struck`: `quarkDISNumerator` [G.37.E28] on
  the two-particle phase space, for any photon weights `(a, b)` of [GE.E23b].
-/

namespace DISFact.HardKernelReal

open Complex _root_.DISFact.GE _root_.DISFact.PartonicEval _root_.DISFact.CtGraphs _root_.DISFact.OrderTwo

variable {nf : ℕ} {Γ : CutGraph nf}

/-! ### Labels of one half-edge -/

/-- **[P4.h13.d1]** The index of a half-edge with spin `s` and colour `c` (quark) or `A` (gluon). -/
def fillIdx : (k : FieldKind nf) → Fin 4 → Fin 3 → Model.SM.Adj → k.spinIdx × evColor k
  | .quark _, s, c, _ => (s, c)
  | .antiquark _, s, c, _ => (s, c)
  | .gluon, s, _, A => (s, Fin.cast (by norm_num) A)
  | .ghost, _, _, A => ((), Fin.cast (by norm_num) A)
  | .antighost, _, _, A => ((), Fin.cast (by norm_num) A)
  | .eikonal, _, c, _ => ((), c)

/-- **[P4.h13.d1]** Quark, antiquark or gluon. -/
def Coloured (f : Fin nf) (k : FieldKind nf) : Prop := k = .quark f ∨ k = .antiquark f ∨ k = .gluon

/-- **[P4.h13.d1]** The spin of `fillIdx`. -/
theorem spin4_fillIdx {f : Fin nf} {k : FieldKind nf} (hk : Coloured f k) (s : Fin 4) (c : Fin 3)
    (A : Model.SM.Adj) : spin4 k (fillIdx k s c A).1 = s := by
  rcases hk with rfl | rfl | rfl <;> rfl

/-- **[P4.h13.d1]** The colour of `fillIdx`. -/
theorem col3_fillIdx {f : Fin nf} {k : FieldKind nf} (hk : k = .quark f ∨ k = .antiquark f)
    (s : Fin 4) (c : Fin 3) (A : Model.SM.Adj) : col3 k (fillIdx k s c A).2 = c := by
  rcases hk with rfl | rfl <;> rfl

/-- **[P4.h13.d1]** The adjoint colour of `fillIdx`. -/
theorem adjOf_fillIdx {k : FieldKind nf} (hk : k = .gluon) (s : Fin 4) (c : Fin 3)
    (A : Model.SM.Adj) : adjOf k (fillIdx k s c A).2 = A := by
  subst hk; rfl

/-- **[P4.h13.d1]** An index is determined by its labels. -/
theorem eq_fillIdx {f : Fin nf} {k : FieldKind nf} (hk : Coloured f k) (x : k.spinIdx × evColor k)
    {s : Fin 4} {c : Fin 3} {A : Model.SM.Adj} (hs : spin4 k x.1 = s)
    (hc : k ≠ .gluon → col3 k x.2 = c) (hA : k = .gluon → adjOf k x.2 = A) :
    fillIdx k s c A = x := by
  subst hs
  rcases hk with rfl | rfl | rfl
  · rw [← hc (by simp)]; rfl
  · rw [← hc (by simp)]; rfl
  · rw [← hA rfl]; rfl

/-- **[P4.h13.d2]** Adjoint label of a half-edge. -/
def adjAt (σ : Assign Γ) (h : Fin Γ.g.nH) : Model.SM.Adj := adjOf (Γ.g.field h) (σ h).2

/-- **[P4.h13.d2]** The colour `δ` of a quark line. -/
theorem lineColor_quark {f : Fin nf} (σ : Assign Γ) {h : Fin Γ.g.nH}
    (hk : Γ.g.field h = .quark f ∨ Γ.g.field h = .antiquark f) :
    lineColor σ h = if colAt σ h = colAt σ (Γ.g.pair h) then 1 else 0 := by
  unfold lineColor colAt
  split
  · rfl
  · rfl
  all_goals rename_i e; exact absurd hk (by simp [e])

/-- **[P4.h13.d2]** The colour `δ` of a gluon line. -/
theorem lineColor_gluon (σ : Assign Γ) {h : Fin Γ.g.nH} (hk : Γ.g.field h = .gluon) :
    lineColor σ h = if adjAt σ h = adjAt σ (Γ.g.pair h) then 1 else 0 := by
  unfold lineColor adjAt
  split
  · rename_i e; rw [e] at hk; simp at hk
  · rename_i e; rw [e] at hk; simp at hk
  · rfl
  · rfl
  · rfl
  · rename_i e; rw [e] at hk; simp at hk

/-! ### The graphs -/

/-- **[P4.h13.g0]** Graph with the half-edges of [P4.h10.a.d4a], `p` its pairing: vertices target, left
current, right current, `x`, `y`; `x`, `y` on the sides `sx`, `sy`. -/
abbrev realG (f : Fin nf) (p : Fin 12 → Fin 12) (hp : ∀ h, p (p h) = h) (sx sy : Bool) :
    CutGraph nf where
  g :=
    { nV := 5
      nH := 12
      vtx := ![0, 0, 1, 1, 2, 2, 3, 3, 3, 4, 4, 4]
      kind := ![.target, .current f, .current f, .qqg f, .qqg f]
      pair := p
      pair_invol := hp
      field := ![.quark f, .antiquark f, .quark f, .antiquark f, .quark f, .antiquark f, .quark f,
        .antiquark f, .gluon, .quark f, .antiquark f, .gluon] }
  side := ![true, true, false, sx, sy]

/-- **[P4.h13.g1]** The rung `T x c | c' y T`. -/
abbrev ladderG (f : Fin nf) : CutGraph nf :=
  realG f ![7, 9, 5, 6, 10, 2, 3, 0, 11, 1, 4, 8] (by decide) true false

/-- **[P4.h13.g2]** The interference `T x c | y c' T`. -/
abbrev outerLeftG (f : Fin nf) : CutGraph nf :=
  realG f ![7, 4, 10, 6, 1, 9, 3, 0, 11, 5, 2, 8] (by decide) true false

/-- **[P4.h13.g3]** The interference `T c y | c' x T`. -/
abbrev outerRightG (f : Fin nf) : CutGraph nf :=
  realG f ![3, 6, 10, 0, 7, 9, 1, 4, 11, 5, 2, 8] (by decide) false true

/-- **[P4.h13.g4]** The struck line `T c x | y c' T`. -/
abbrev struckG (f : Fin nf) : CutGraph nf :=
  realG f ![3, 4, 7, 0, 1, 9, 10, 2, 11, 5, 6, 8] (by decide) true false

/-- **[P4.h13.g5]** The explicit graphs are the representatives of [P4.h10.a.d6]. -/
theorem graph_eq (f f' : Fin nf) :
    OrderTwoShape.ladder.graph f f' false = ladderG f ∧
    (OrderTwoShape.outer true false).graph f f' false = outerLeftG f ∧
    (OrderTwoShape.outer false true).graph f f' false = outerRightG f ∧
    (OrderTwoShape.struck none).graph f f' false = struckG f := by
  have hF : repField ![.quark f, .antiquark f] (fun _ => f) false =
      ![.quark f, .antiquark f, .quark f, .antiquark f, .quark f, .antiquark f, .quark f,
        .antiquark f, .gluon, .quark f, .antiquark f, .gluon] := by
    funext h; fin_cases h <;> rfl
  have key : ∀ (p : Fin 12 → Fin 12) (hp : ∀ h, p (p h) = h) (sx sy : Bool),
      repGraph p hp ![.quark f, .antiquark f] (fun _ => f) false sx sy = realG f p hp sx sy :=
    fun p hp sx sy => congrArg (fun F : Fin 12 → FieldKind nf => ({
      g :=
        { nV := 5
          nH := 12
          vtx := ![0, 0, 1, 1, 2, 2, 3, 3, 3, 4, 4, 4]
          kind := ![.target, .current f, .current f, .qqg f, .qqg f]
          pair := p
          pair_invol := hp
          field := F }
      side := ![true, true, false, sx, sy] } : CutGraph nf)) hF
  exact ⟨key _ _ _ _, key _ _ _ _, key _ _ _ _, key _ _ _ _⟩

/-! ### Colour -/

section Colour

variable (f : Fin nf) {p : Fin 12 → Fin 12} {hp : ∀ h, p (p h) = h} {sx sy : Bool}

/-- **[P4.h13.d3]** The fields of `realG`. -/
theorem field_real (h : Fin 12) :
    Coloured f ((realG f p hp sx sy).g.field h) ∧
      (h ≠ 8 → h ≠ 11 → (realG f p hp sx sy).g.field h = .quark f ∨
        (realG f p hp sx sy).g.field h = .antiquark f) ∧
      ((realG f p hp sx sy).g.field h = .gluon → h = 8 ∨ h = 11) := by
  fin_cases h <;> simp [Coloured]

set_option maxHeartbeats 800000 in
/-- **[P4.h13.d3]** The colour factors of the vertices of `realG`. -/
theorem vertexColor_real (t : Term (realG f p hp sx sy)) (σ : Assign (realG f p hp sx sy)) :
    vertexColor t σ (0 : Fin 5) = 1 ∧
    vertexColor t σ (1 : Fin 5) = (if colAt σ (2 : Fin 12) = colAt σ (3 : Fin 12) then 1 else 0) ∧
    vertexColor t σ (2 : Fin 5) = (if colAt σ (4 : Fin 12) = colAt σ (5 : Fin 12) then 1 else 0) ∧
    vertexColor t σ (3 : Fin 5) = SU3.su3.t (adjAt σ (8 : Fin 12)) (colAt σ (6 : Fin 12))
      (colAt σ (7 : Fin 12)) ∧
    vertexColor t σ (4 : Fin 5) = SU3.su3.t (adjAt σ (11 : Fin 12)) (colAt σ (9 : Fin 12))
      (colAt σ (10 : Fin 12)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [vertexColor]
  all_goals
    simp (config := {decide := true}) only [vertexColor, isPdfOp, findField, hList,
      List.finRange_succ, slotHE, Model.SM.slotKinds, Model.SM.lineRule, slotField, id]
    simp (config := {decide := true}) [Matrix.one_apply, List.finRange_succ]
    rfl

/-- **[P4.h13.d4]** Labels of the assignment with target spins `s`, `r`, line colours `i`, `j`, `l`
(classes `lab`) and gluon colour `A`. -/
def realAssign (lab : Fin 12 → Fin 3)
    (x : Fin 4 × Fin 4 × Fin 3 × Fin 3 × Fin 3 × Model.SM.Adj) : Assign (realG f p hp sx sy) :=
  fun h => fillIdx ((realG f p hp sx sy).g.field h)
    ((![x.1, x.2.1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : Fin 12 → Fin 4) h)
    ((![x.2.2.1, x.2.2.2.1, x.2.2.2.2.1] : Fin 3 → Fin 3) (lab h)) x.2.2.2.2.2

/-- **[P4.h13.d5a]** The colour sum `Σ_A Σ_j T^A_{ji} T^A_{lj} = 4/3 δ_{il}`. -/
theorem colour_sum_open (i l : Fin 3) : (∑ j : Fin 3, ∑ A : Model.SM.Adj,
    SU3.su3.t A j i * SU3.su3.t A l j) = if i = l then 4 / 3 else 0 := by
  have h := congrFun (congrFun SU3.casimir_fundamental l) i
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at h
  rw [Finset.sum_comm]
  refine Eq.trans (Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun j _ => mul_comm _ _) (h.trans ?_)
  by_cases e : i = l
  · rw [ite_eq_left e, ite_eq_left e.symm]; norm_num
  · rw [ite_eq_right e, ite_eq_right (Ne.symm e)]; norm_num

/-- **[P4.h13.d5]** The colour sum `Σ T^A_{ji} T^A_{lj} δ_{il} = tr(T^A T^A) = 4`. -/
theorem colour_sum : (∑ i : Fin 3, ∑ j : Fin 3, ∑ A : Model.SM.Adj,
    SU3.su3.t A j i * SU3.su3.t A i j) = 4 := by
  simp only [colour_sum_open, ite_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  norm_num

/-- **[P4.h13.d5b] Colour and spin sum** of a graph `realG` whose quark lines fall into the three colour classes `lab`
(before, between and after the two gluon vertices), for any function `F` of the target labels: `C_F` times the sum
over spins and one colour. -/
theorem colourSum_real (t : Term (realG f p hp sx sy)) (lab : Fin 12 → Fin 3) (b : Fin 12)
    (hb8 : b ≠ 8) (hb11 : b ≠ 11) (hb : lab b = 1) (h0 : lab 0 = 0) (h1 : lab 1 = 2)
    (hp8 : p 8 = 11) (hp11 : p 11 = 8) (hlab : ∀ h, lab (p h) = lab h) (h23 : lab 2 = lab 3)
    (h45 : lab 4 = lab 5)
    (hxy : (lab 6 = 1 ∧ lab 7 = 0 ∧ lab 9 = 2 ∧ lab 10 = 1) ∨
      (lab 6 = 2 ∧ lab 7 = 1 ∧ lab 9 = 1 ∧ lab 10 = 0))
    (hconn : ∀ c : Fin 12 → Fin 3, (∀ h, h ≠ 8 → h ≠ 11 → c h = c (p h)) → c 2 = c 3 → c 4 = c 5 →
      ∀ h, h ≠ 8 → h ≠ 11 → c h = (![c 0, c b, c 1] : Fin 3 → Fin 3) (lab h))
    (F : Fin 4 → Fin 4 → Fin 3 → Fin 3 → ℂ) :
    ∑ σ ∈ Finset.univ.filter (fun σ : Assign (realG f p hp sx sy) => tgtSpinOnly σ),
      colorFactorD t σ * F (spin4 (.quark f) (σ (0 : Fin 12)).1) (spin4 (.antiquark f) (σ (1 : Fin 12)).1)
        (col3 (.quark f) (σ (0 : Fin 12)).2) (col3 (.antiquark f) (σ (1 : Fin 12)).2) =
      4 / 3 * ∑ s, ∑ r, ∑ i, F s r i i := by
  classical
  have pne : ∀ h, h ≠ 8 → h ≠ 11 → p h ≠ 8 ∧ p h ≠ 11 := by
    intro h h8 h11
    constructor
    · intro e; apply h11; rw [← hp h, e, hp8]
    · intro e; apply h8; rw [← hp h, e, hp11]
  have colE : ∀ x h, h ≠ (8 : Fin 12) → h ≠ (11 : Fin 12) →
      colAt (realAssign f (p := p) (hp := hp) (sx := sx) (sy := sy) lab x) h =
        (![x.2.2.1, x.2.2.2.1, x.2.2.2.2.1] : Fin 3 → Fin 3) (lab h) := fun x h a b =>
    col3_fillIdx ((field_real f h).2.1 a b) _ _ _
  have adjE : ∀ x h, h = (8 : Fin 12) ∨ h = (11 : Fin 12) →
      adjAt (realAssign f (p := p) (hp := hp) (sx := sx) (sy := sy) lab x) h = x.2.2.2.2.2 := by
    rintro x h (rfl | rfl) <;> exact adjOf_fillIdx rfl _ _ _
  -- the value on the assignments `realAssign`
  have hval : ∀ x, colorFactorD t (realAssign f lab x) =
      SU3.su3.t x.2.2.2.2.2 x.2.2.2.1 x.2.2.1 * SU3.su3.t x.2.2.2.2.2 x.2.2.2.2.1 x.2.2.2.1 := by
    intro x
    obtain ⟨v0, v1, v2, v3, v4⟩ := vertexColor_real f t (realAssign f lab x)
    have hv := Fin.prod_univ_five (fun v : Fin 5 => vertexColor t (realAssign f lab x) v)
    have hl : (∏ h ∈ Finset.univ.filter (fun h : Fin 12 => h < p h),
        lineColor (realAssign f (p := p) (hp := hp) (sx := sx) (sy := sy) lab x) h) = 1 := by
      refine Finset.prod_eq_one fun h _ => ?_
      by_cases h8 : h = 8
      · subst h8
        rw [lineColor_gluon _ rfl]
        exact ite_eq_left ((adjE x 8 (.inl rfl)).trans (adjE x _ (.inr hp8)).symm)
      by_cases h11 : h = 11
      · subst h11
        rw [lineColor_gluon _ rfl]
        exact ite_eq_left ((adjE x 11 (.inr rfl)).trans (adjE x _ (.inl hp11)).symm)
      rw [lineColor_quark _ ((field_real f h).2.1 h8 h11)]
      refine ite_eq_left ((colE x h h8 h11).trans
        (Eq.trans ?_ (colE x (p h) (pne h h8 h11).1 (pne h h8 h11).2).symm))
      rw [hlab]
    rw [colorFactorD_eq_vertexLine]
    refine (congrArg₂ (· * ·) hv hl).trans ?_
    rw [v0, v1, v2, v3, v4, colE x 2 (by decide) (by decide), colE x 3 (by decide) (by decide),
      colE x 4 (by decide) (by decide), colE x 5 (by decide) (by decide),
      colE x 6 (by decide) (by decide), colE x 7 (by decide) (by decide),
      colE x 9 (by decide) (by decide), colE x 10 (by decide) (by decide),
      adjE x 8 (.inl rfl), adjE x 11 (.inr rfl), h23, h45, ite_eq_left rfl, ite_eq_left rfl]
    rcases hxy with ⟨e6, e7, e9, e10⟩ | ⟨e6, e7, e9, e10⟩ <;> rw [e6, e7, e9, e10] <;> simp [mul_comm]
  -- a nonzero colour factor fixes the classes
  have hzero : ∀ σ : Assign (realG f p hp sx sy), colorFactorD t σ ≠ 0 →
      (∀ h, h ≠ (8 : Fin 12) → h ≠ (11 : Fin 12) → colAt σ h =
        (![colAt σ (0 : Fin 12), colAt σ b, colAt σ (1 : Fin 12)] : Fin 3 → Fin 3) (lab h)) ∧
      adjAt σ (11 : Fin 12) = adjAt σ (8 : Fin 12) := by
    intro σ hne
    obtain ⟨-, v1, v2, -, -⟩ := vertexColor_real f t σ
    rw [colorFactorD_eq_vertexLine] at hne
    have hV := left_ne_zero_of_mul hne
    have hL := Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul hne)
    have c23 : colAt σ (2 : Fin 12) = colAt σ (3 : Fin 12) := by
      by_contra hc
      exact Finset.prod_ne_zero_iff.1 hV (1 : Fin 5) (Finset.mem_univ _) (v1.trans (ite_eq_right hc))
    have c45 : colAt σ (4 : Fin 12) = colAt σ (5 : Fin 12) := by
      by_contra hc
      exact Finset.prod_ne_zero_iff.1 hV (2 : Fin 5) (Finset.mem_univ _) (v2.trans (ite_eq_right hc))
    have hlt : ∀ h : Fin 12, h ≠ 8 → h ≠ 11 → h < p h → colAt σ h = colAt σ (p h) := by
      intro h h8 h11 hlt
      by_contra hc
      exact hL h (Finset.mem_filter.2 ⟨Finset.mem_univ _, hlt⟩)
        ((lineColor_quark σ ((field_real f h).2.1 h8 h11)).trans (ite_eq_right hc))
    have hcp : ∀ h : Fin 12, h ≠ 8 → h ≠ 11 → colAt σ h = colAt σ (p h) := by
      intro h h8 h11
      rcases lt_trichotomy h (p h) with hh | hh | hh
      · exact hlt h h8 h11 hh
      · exact congrArg _ hh
      · have := hlt (p h) (pne h h8 h11).1 (pne h h8 h11).2 (by rw [hp]; exact hh)
        rw [hp] at this
        exact this.symm
    refine ⟨hconn (colAt σ) hcp c23 c45, ?_⟩
    by_contra hc
    refine hL (8 : Fin 12) (Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩)
      ((lineColor_gluon σ rfl).trans (ite_eq_right ?_))
    · change (8 : Fin 12) < p 8
      rw [hp8]; decide
    · change ¬ adjAt σ (8 : Fin 12) = adjAt σ (p 8)
      rw [hp8]; exact fun e => hc e.symm
  let G : Fin 4 × Fin 4 × Fin 3 × Fin 3 × Fin 3 × Model.SM.Adj → ℂ := fun x =>
    SU3.su3.t x.2.2.2.2.2 x.2.2.2.1 x.2.2.1 * SU3.su3.t x.2.2.2.2.2 x.2.2.2.2.1 x.2.2.2.1 *
      F x.1 x.2.1 x.2.2.1 x.2.2.2.2.1
  have hsum : ∑ σ ∈ Finset.univ.filter (fun σ : Assign (realG f p hp sx sy) => tgtSpinOnly σ),
      colorFactorD t σ * F (spin4 (.quark f) (σ (0 : Fin 12)).1) (spin4 (.antiquark f) (σ (1 : Fin 12)).1)
        (col3 (.quark f) (σ (0 : Fin 12)).2) (col3 (.antiquark f) (σ (1 : Fin 12)).2) = ∑ x, G x := by
    rw [Finset.sum_filter]
    symm
    refine Fintype.sum_of_injective (realAssign f lab) ?_ _ _ ?_ ?_
    · intro x y hxy'
      have a0 := congrArg (fun σ : Assign (realG f p hp sx sy) => spin4 _ (σ (0 : Fin 12)).1) hxy'
      have a1 := congrArg (fun σ : Assign (realG f p hp sx sy) => spin4 _ (σ (1 : Fin 12)).1) hxy'
      have c0 := congrArg (fun σ : Assign (realG f p hp sx sy) => colAt σ (0 : Fin 12)) hxy'
      have cb := congrArg (fun σ : Assign (realG f p hp sx sy) => colAt σ b) hxy'
      have c1 := congrArg (fun σ : Assign (realG f p hp sx sy) => colAt σ (1 : Fin 12)) hxy'
      have g8 := congrArg (fun σ : Assign (realG f p hp sx sy) => adjAt σ (8 : Fin 12)) hxy'
      simp only [colE _ _ hb8 hb11, colE _ (0 : Fin 12) (by decide) (by decide),
        colE _ (1 : Fin 12) (by decide) (by decide), adjE _ (8 : Fin 12) (.inl rfl), h0, h1, hb]
        at c0 cb c1 g8
      have a0' : x.1 = y.1 := a0
      have a1' : x.2.1 = y.2.1 := a1
      have c0' : x.2.2.1 = y.2.2.1 := c0
      have cb' : x.2.2.2.1 = y.2.2.2.1 := cb
      have c1' : x.2.2.2.2.1 = y.2.2.2.2.1 := c1
      exact Prod.ext a0' (Prod.ext a1' (Prod.ext c0' (Prod.ext cb' (Prod.ext c1' g8))))
    · intro σ hσ
      by_contra hne
      have hs : tgtSpinOnly σ := by
        by_contra hs
        exact hne (ite_eq_right hs)
      rw [ite_eq_left hs] at hne
      have hc := left_ne_zero_of_mul hne
      obtain ⟨hcol, hadj⟩ := hzero σ hc
      refine hσ ⟨(spin4 _ (σ (0 : Fin 12)).1, spin4 _ (σ (1 : Fin 12)).1, colAt σ (0 : Fin 12),
        colAt σ b, colAt σ (1 : Fin 12), adjAt σ (8 : Fin 12)), ?_⟩
      funext h
      refine eq_fillIdx (field_real f h).1 (σ h) ?_ ?_ ?_
      · have hs' := hs h
        clear hcol hadj hc hne hσ hs hval hzero colE adjE
        fin_cases h
        · rfl
        · rfl
        all_goals exact hs' (by simp)
      · intro hg
        exact hcol h (fun e => hg (by subst e; rfl)) (fun e => hg (by subst e; rfl))
      · intro hg
        rcases (field_real f (p := p) (hp := hp) (sx := sx) (sy := sy) h).2.2 hg with rfl | rfl
        · rfl
        · exact hadj
    · intro x
      have hs : tgtSpinOnly (realAssign f (p := p) (hp := hp) (sx := sx) (sy := sy) lab x) := by
        intro h hh
        refine (spin4_fillIdx (field_real f h).1 _ _ _).trans ?_
        fin_cases h
        · exact absurd rfl hh
        · exact absurd rfl hh
        all_goals rfl
      rw [ite_eq_left hs, hval]
      have e0 := colE x (0 : Fin 12) (by decide) (by decide)
      have e1 := colE x (1 : Fin 12) (by decide) (by decide)
      rw [h0] at e0
      rw [h1] at e1
      have e0' : col3 (.quark f) (realAssign f (p := p) (hp := hp) (sx := sx) (sy := sy) lab x (0 : Fin 12)).2 =
          x.2.2.1 := e0
      have e1' : col3 (.antiquark f) (realAssign f (p := p) (hp := hp) (sx := sx) (sy := sy) lab x (1 : Fin 12)).2 =
          x.2.2.2.2.1 := e1
      rw [e0', e1']
      rfl
  rw [hsum]
  simp only [G, Fintype.sum_prod_type]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  have hk : ∀ l : Fin 3, (∑ j : Fin 3, ∑ A : Model.SM.Adj, SU3.su3.t A j i * SU3.su3.t A l j * F s r i l) =
      if i = l then 4 / 3 * F s r i l else 0 := by
    intro l
    simp only [← Finset.sum_mul, colour_sum_open]
    split_ifs <;> simp
  simp only [hk, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- **[P4.h13.d6] Colour and spin contraction** of a graph `realG` whose quark lines fall into the three
colour classes `lab` (before, between and after the two gluon vertices): `4/6 · tr(p̸ M)`. -/
theorem quarkContraction_real (t : Term (realG f p hp sx sy)) (lab : Fin 12 → Fin 3) (b : Fin 12)
    (hb8 : b ≠ 8) (hb11 : b ≠ 11) (hb : lab b = 1) (h0 : lab 0 = 0) (h1 : lab 1 = 2)
    (hp8 : p 8 = 11) (hp11 : p 11 = 8) (hlab : ∀ h, lab (p h) = lab h) (h23 : lab 2 = lab 3)
    (h45 : lab 4 = lab 5)
    (hxy : (lab 6 = 1 ∧ lab 7 = 0 ∧ lab 9 = 2 ∧ lab 10 = 1) ∨
      (lab 6 = 2 ∧ lab 7 = 1 ∧ lab 9 = 1 ∧ lab 10 = 0))
    (hconn : ∀ c : Fin 12 → Fin 3, (∀ h, h ≠ 8 → h ≠ 11 → c h = c (p h)) → c 2 = c 3 → c 4 = c 5 →
      ∀ h, h ≠ 8 → h ≠ 11 → c h = (![c 0, c b, c 1] : Fin 3 → Fin 3) (lab h))
    (M : Matrix (Fin 4) (Fin 4) ℂ) :
    quarkContraction t (0 : Fin 12) (1 : Fin 12) M =
      2 / 3 * (DiracModel4.γ (cvec (momentum 1)) * M).trace := by
  have h := colourSum_real f t lab b hb8 hb11 hb h0 h1 hp8 hp11 hlab h23 h45 hxy hconn
    fun s r i l => quarkDensity 1 s r i l * M r s
  unfold quarkContraction
  simp only [mul_assoc]
  refine h.trans ?_
  have hT : (DiracModel4.γ (cvec (momentum 1)) * M).trace =
      ∑ s, ∑ r, DiracModel4.slashM (cvec (momentum 1)) s r * M r s := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]; rfl
  rw [hT, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp only [quarkDensity, ite_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

end Colour

/-! ### The numerator from the chain -/

/-- **[P4.h13.e1]** Photon label to `p̸` ([G.37.E28], longitudinal part). -/
noncomputable def photonSub (n : ℕ) : Chain.Atom (Fin 4 → ℂ) → Chain.Atom (Fin 4 → ℂ)
  | .idx j => if j = n then .vec (cvec (momentum 1)) else .idx j
  | a => a

/-- **[P4.h13.e2]** A cut gluon line with Feynman numerators. -/
theorem gluonTermsD_cut (t : Term Γ) (H : HardSplit Γ) (η : ℝ) {h : Fin Γ.g.nH}
    (hc : Canon.isCut Γ h = true) (hg : ∀ h, t.gnum h = .feynman) :
    gluonTermsD t H η h = [(-1, .label, .label)] := by
  simp only [gluonTermsD, hc, ite_true, hg]

/-- **[P4.h13.e3]** [G.37.E28] for an open chain with one cut gluon line, in terms of the word of
[P4.h13.a5]. -/
theorem quarkDISNumerator_eq (t : Term Γ) (H : HardSplit Γ) (η : ℝ) (d : ℂ)
    {h0 h1 h2 h3 h4 r : Fin Γ.g.nH} {C : ℂ} {w : List (Chain.Atom (Fin 4 → ℂ))}
    (hoc : openChain t = some [h0, h1, h2, h3, h4]) (hgr : gluonReps (Γ := Γ) = [r])
    (hgt : gluonTermsD t H η r = [(-1, .label, .label)])
    (hL : Lead (chainLineD t H η .metric [h0, h1, h2, h3, h4] [(r, (-1, .label, .label))]) C w) :
    quarkDISNumerator t H η d =
      1 / ((Nat.factorial Γ.g.nV : ℂ) * (Nat.factorial Γ.g.nH : ℂ)) * (1 / (4 * Real.pi : ℂ)) *
        (-1 : ℂ) ^ closedFermionLoops (Γ := Γ) * quarkContraction t h0 (Γ.g.pair h4)
          ((-(photonSplit d (momentum 1) t.kin.q t.kin.Q t.kin.i).1) • flatMatD H d [(C, w)] +
            (photonSplit d (momentum 1) t.kin.q t.kin.Q t.kin.i).2 •
              flatMatD H d [(C, w.map (photonSub Γ.g.nH))]) := by
  have hch : (((gluonReps (Γ := Γ)).map fun h => (gluonTermsD t H η h).map fun x => (h, x)).sections.flatMap
      (chainLineD t H η .metric [h0, h1, h2, h3, h4])) =
      chainLineD t H η .metric [h0, h1, h2, h3, h4] [(r, (-1, .label, .label))] := by
    simp only [hgr, List.map_cons, List.map_nil, hgt, List.sections, List.flatMap_cons,
      List.flatMap_nil, List.append_nil]
  rw [← hL.flatMatD H d, ← (hL.map (List.map (photonSub Γ.g.nH))).flatMatD H d, ← hch]
  unfold quarkDISNumerator
  rw [hoc]
  rfl

end DISFact.HardKernelReal
