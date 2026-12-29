import DISFact.Assembly.WilsonTwoLoops
import DISFact.Assembly.WilsonTwoDisPre
import DISFact.Assembly.UVCatEarsChange
import DISFact.Assembly.UVCatEarsFreeLoop
import DISFact.Assembly.OrderOneMatch

/-!
# [P4.h12.b] Line momenta of the two-K-gluon graphs in any routing

In every routing the momenta of `wilD` [P4.h12.b.d3a] and `wilG` [P4.h10.c.d43] are integer combinations of the cut line (`K`) and
of the two gluon lines (`g₁`, `g₂`), and these three rows are unimodular. The value of a term with one cut line at fixed light-front
variables, for any number of loops.
-/

namespace DISFact

namespace OrderTwo

open _root_.DISFact.PdfTwo (wilG)
open _root_.DISFact.GE CtGraphs OrderOne MeasureTheory

variable {nf : ℕ}

/-! ### Rows -/

/-- **[P4.h12.b.r.d1]** Loop part of a line momentum as a light-cone vector. -/
noncomputable def zlc {Γ : CutGraph nf} (R : MomentumRouting Γ) (e : Fin Γ.g.nH) (L : FullLoop Γ) : LC :=
  ⟨zcomb R e fun x => (L x).plus, zcomb R e fun x => (L x).minus, zcomb R e fun x => (L x).perp⟩

/-- **[P4.h12.b.r.d2]** Every line is the combination `tab` of the lines `rows`. -/
def RowData {Γ : CutGraph nf} (R : MomentumRouting Γ) (rows : Fin 3 → Fin Γ.g.nH) (tab : Fin Γ.g.nH → Fin 3 → ℤ) : Prop :=
  ∀ h x, R.loopCoeff h x = ∑ i, tab h i * R.loopCoeff (rows i) x

/-- **[P4.h12.b.r.d3]** Integer combination of three light-cone vectors and the photon momentum. -/
noncomputable def lc3 (a : Fin 3 → ℤ) (b : ℤ) (X : Fin 3 → LC) (q : LC) : LC :=
  ⟨a 0 * (X 0).plus + a 1 * (X 1).plus + a 2 * (X 2).plus + b * q.plus,
    a 0 * (X 0).minus + a 1 * (X 1).minus + a 2 * (X 2).minus + b * q.minus,
    (a 0 : ℝ) • (X 0).perp + (a 1 : ℝ) • (X 1).perp + (a 2 : ℝ) • (X 2).perp + (b : ℝ) • q.perp⟩

/-- **[P4.h12.b.r1]** Loop parts of all lines from those of the three rows. -/
theorem RowData.zcomb {Γ : CutGraph nf} {R : MomentumRouting Γ} {rows : Fin 3 → Fin Γ.g.nH} {tab : Fin Γ.g.nH → Fin 3 → ℤ}
    (H : RowData R rows tab) {M : Type} [AddCommGroup M] [Module ℝ M] (h : Fin Γ.g.nH) (X : Fin Γ.g.loops → M) :
    OrderOne.zcomb R h X = (tab h 0 : ℝ) • OrderOne.zcomb R (rows 0) X + (tab h 1 : ℝ) • OrderOne.zcomb R (rows 1) X +
      (tab h 2 : ℝ) • OrderOne.zcomb R (rows 2) X := by
  unfold OrderOne.zcomb
  simp only [Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [H h x, Fin.sum_univ_three]
  push_cast
  module

/-- **[P4.h12.b.r2]** Line momenta from the three rows. -/
theorem RowData.lineMomentum {Γ : CutGraph nf} {R : MomentumRouting Γ} {rows : Fin 3 → Fin Γ.g.nH} {tab : Fin Γ.g.nH → Fin 3 → ℤ}
    (H : RowData R rows tab) (q : LC) (h : Fin Γ.g.nH) (L : FullLoop Γ) :
    GE.lineMomentum R q h L = lc3 (tab h) (R.qCoeff h) (fun i => zlc R (rows i) L) q := by
  have key : GE.lineMomentum R q h L = ⟨OrderOne.zcomb R h (fun x => (L x).plus) + R.qCoeff h * q.plus,
      OrderOne.zcomb R h (fun x => (L x).minus) + R.qCoeff h * q.minus,
      OrderOne.zcomb R h (fun x => (L x).perp) + (R.qCoeff h : ℝ) • q.perp⟩ := rfl
  rw [key, H.zcomb h, H.zcomb h, H.zcomb h]
  rfl

/-- **[P4.h12.b.r3]** The collinear projection of the loops projects every row. -/
theorem zlc_projLoops {Γ : CutGraph nf} (R : MomentumRouting Γ) (e : Fin Γ.g.nH) (L : FullLoop Γ) :
    zlc R e (projLoops L) = ⟨(zlc R e L).plus, 0, 0⟩ := by
  simp [zlc, projLoops, OrderOne.zcomb]

/-- **[P4.h12.b.r4]** Three rows that generate all lines are unimodular. -/
theorem RowData.abs_det {Γ : CutGraph nf} {R : MomentumRouting Γ} {rows : Fin 3 → Fin Γ.g.nH} {tab : Fin Γ.g.nH → Fin 3 → ℤ}
    (H : RowData R rows tab) (hL : Γ.g.loops = 3) (h : Γ.g.loops = 3) :
    |(Matrix.of fun i k : Fin 3 => (R.loopCoeff (rows i) (Fin.cast h.symm k) : ℝ)).det| = 1 := by
  let e : Fin 3 ≃ Fin Γ.g.loops := finCongr h.symm
  have h1 := abs_det_eq_one_of_comb R (fun i => rows (e.symm i)) (fun h' i => tab h' (e.symm i)) fun h' j => by
    rw [H h' j]
    exact (e.symm.sum_comp fun i => tab h' i * R.loopCoeff (rows i) j).symm
  rw [← Matrix.det_submatrix_equiv_self e] at h1
  convert h1 using 3
  ext i k
  simp [e]

/-- **[P4.h12.b.r5]** A line whose three neighbours at the target are the rows spans the loops: a nonzero row entry for each loop. -/
theorem RowData.targetSpans {Γ : CutGraph nf} {R : MomentumRouting Γ} {rows : Fin 3 → Fin Γ.g.nH} {tab : Fin Γ.g.nH → Fin 3 → ℤ}
    (H : RowData R rows tab)
    (hT : ∀ v : Fin 3 → ℚ, (∀ h, Γ.g.kind (Γ.g.vtx h) = .target → ∑ i, (tab h i : ℚ) * v i = 0) → v = 0) : TargetSpans R := by
  intro c hc
  have key : ∀ h, ∑ k, (R.loopCoeff h k : ℚ) * c k = ∑ i, (tab h i : ℚ) * ∑ k, (R.loopCoeff (rows i) k : ℚ) * c k := by
    intro h
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [H h k]
    push_cast
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hv := hT (fun i => ∑ k, (R.loopCoeff (rows i) k : ℚ) * c k) fun h ht => (key h).symm.trans (hc h ht)
  funext j
  have h1 := key (R.coord j)
  have h2 : ∑ i, (tab (R.coord j) i : ℚ) * ∑ k, (R.loopCoeff (rows i) k : ℚ) * c k = 0 :=
    Finset.sum_eq_zero fun i _ => by rw [show ∑ k, (R.loopCoeff (rows i) k : ℚ) * c k = 0 from congrFun hv i, mul_zero]
  rw [h2] at h1
  simpa [R.coord_loop, Pi.single_apply] using h1

/-! ### The tables -/

/-- **[P4.h12.b.r.d4]** Left quark leg, `x` gluon and `y` gluon leg (outgoing at the target) as combinations of `K`, `g₁`, `g₂`. -/
def legTab : Option Bool → (Fin 3 → ℤ) × (Fin 3 → ℤ) × (Fin 3 → ℤ)
  | some true => (![1, -1, -1], ![0, 1, 0], ![0, 0, 1])
  | some false => (![1, 0, 0], ![0, -1, 0], ![0, 0, -1])
  | none => (![1, -1, 0], ![0, 1, 0], ![0, 0, -1])

/-- **[P4.h12.b.r.d5]** All lines of `wilD`. -/
def tabD (c : Option Bool) (h : Fin 14) (i : Fin 3) : ℤ :=
  let a := (legTab c).1 i
  let b := (legTab c).2.1 i
  let d := (legTab c).2.2 i
  (![a, -(a + b + d), a, -a, a + b + d, -(a + b + d), a + b, -a, -b, a + b + d, -(a + b), -d, b, d] : Fin 14 → ℤ) h

/-- **[P4.h12.b.r.d6]** All lines of `wilG`. -/
def tabG (c : Option Bool) (h : Fin 14) (i : Fin 3) : ℤ :=
  let a := (legTab c).1 i
  let b := (legTab c).2.1 i
  let d := (legTab c).2.2 i
  (![a, -(a + b + d), b, d, -a, a, a + b + d, -(a + b + d), -a, a + b, -b,
    if c.isSome then -(a + b) else a + b + d, if c.isSome then a + b + d else -(a + b), -d] : Fin 14 → ℤ) h

/-- **[P4.h12.b.r.d7]** The cut line of `wilD`, left end. -/
def cutD : Option Bool → Fin 14
  | some true => 9
  | some false => 2
  | none => 6

/-- **[P4.h12.b.r.d8]** The cut Wilson line of `wilG`, left end. -/
def cutG : Option Bool → Fin 14
  | some true => 12
  | some false => 5
  | none => 9

/-- **[P4.h12.b.r.d9]** Lines with momentum `K`, `g₁`, `g₂` in `wilD`. -/
def rowsD (c : Option Bool) : Fin 3 → Fin 14 := ![cutD c, if c.getD true then 12 else 8, if c.getD false then 13 else 11]

/-- **[P4.h12.b.r.d10]** Lines with momentum `K`, `g₁`, `g₂` in `wilG`. -/
def rowsG (c : Option Bool) : Fin 3 → Fin 14 := ![cutG c, if c.getD true then 2 else 10, if c.getD false then 3 else 13]

/-- **[P4.h12.b.r6]** Flows of `wilD`. -/
theorem flow_wilD (f : Fin nf) (anti : Bool) (c : Option Bool) (S : Fin 14 → ℤ)
    (hS : IsFlow (wilD f anti (c.getD true) (c.getD false)) S) (h : Fin 14) : S h = ∑ i, tabD c h i * S (rowsD c i) := by
  obtain ⟨hp, hv⟩ := hS
  have p0 : S 3 = -S 0 := hp (0 : Fin 14)
  have p1 : S 4 = -S 1 := hp (1 : Fin 14)
  have p2 : S 7 = -S 2 := hp (2 : Fin 14)
  have p5 : S 9 = -S 5 := hp (5 : Fin 14)
  have p6 : S 10 = -S 6 := hp (6 : Fin 14)
  have p8 : S 12 = -S 8 := hp (8 : Fin 14)
  have p11 : S 13 = -S 11 := hp (11 : Fin 14)
  have s1 : (wilD f anti (c.getD true) (c.getD false)).g.halfEdgesAt (1 : Fin 5) = ({2, 3} : Finset (Fin 14)) := by
    ext e; fin_cases e <;> simp [FGraph.halfEdgesAt]
  have s2 : (wilD f anti (c.getD true) (c.getD false)).g.halfEdgesAt (2 : Fin 5) = ({4, 5} : Finset (Fin 14)) := by
    ext e; fin_cases e <;> simp [FGraph.halfEdgesAt]
  have s3 : (wilD f anti (c.getD true) (c.getD false)).g.halfEdgesAt (3 : Fin 5) = ({6, 7, 8} : Finset (Fin 14)) := by
    ext e; fin_cases e <;> simp [FGraph.halfEdgesAt]
  have s4 : (wilD f anti (c.getD true) (c.getD false)).g.halfEdgesAt (4 : Fin 5) = ({9, 10, 11} : Finset (Fin 14)) := by
    ext e; fin_cases e <;> simp [FGraph.halfEdgesAt]
  have v1 := hv (1 : Fin 5)
  have v2 := hv (2 : Fin 5)
  have v3 := hv (3 : Fin 5)
  have v4 := hv (4 : Fin 5)
  rw [s1, Finset.sum_pair (show (2 : Fin 14) ≠ 3 by decide)] at v1
  rw [s2, Finset.sum_pair (show (4 : Fin 14) ≠ 5 by decide)] at v2
  rw [s3, Finset.sum_insert (show (6 : Fin 14) ∉ ({7, 8} : Finset (Fin 14)) by decide),
    Finset.sum_pair (show (7 : Fin 14) ≠ 8 by decide)] at v3
  rw [s4, Finset.sum_insert (show (9 : Fin 14) ∉ ({10, 11} : Finset (Fin 14)) by decide),
    Finset.sum_pair (show (10 : Fin 14) ≠ 11 by decide)] at v4
  rw [Fin.sum_univ_three]
  have hc : h = 0 ∨ h = 1 ∨ h = 2 ∨ h = 3 ∨ h = 4 ∨ h = 5 ∨ h = 6 ∨ h = 7 ∨ h = 8 ∨ h = 9 ∨ h = 10 ∨ h = 11 ∨ h = 12 ∨ h = 13 := by
    fin_cases h <;> simp
  rcases c with _ | _ | _ <;>
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [tabD, legTab, rowsD, cutD] <;> linarith

/-- **[P4.h12.b.r7]** Flows of `wilG`. -/
theorem flow_wilG (f : Fin nf) (anti : Bool) (c : Option Bool) (S : Fin 14 → ℤ)
    (hS : IsFlow (wilG f anti c) S) (h : Fin 14) : S h = ∑ i, tabG c h i * S (rowsG c i) := by
  obtain ⟨hp, hv⟩ := hS
  have p0 : S 4 = -S 0 := by rcases c with _ | _ | _ <;> exact hp (0 : Fin 14)
  have p1 : S 6 = -S 1 := by rcases c with _ | _ | _ <;> exact hp (1 : Fin 14)
  have p2 : S 10 = -S 2 := by rcases c with _ | _ | _ <;> exact hp (2 : Fin 14)
  have p3 : S 13 = -S 3 := by rcases c with _ | _ | _ <;> exact hp (3 : Fin 14)
  have p5 : S 8 = -S 5 := by rcases c with _ | _ | _ <;> exact hp (5 : Fin 14)
  have p7 : S (if c.isSome then 12 else 11) = -S 7 := by rcases c with _ | _ | _ <;> exact hp (7 : Fin 14)
  have p9 : S (if c.isSome then 11 else 12) = -S 9 := by rcases c with _ | _ | _ <;> exact hp (9 : Fin 14)
  have s1 : (wilG f anti c).g.halfEdgesAt (1 : Fin 5) = ({4, 5} : Finset (Fin 14)) := by
    ext e; fin_cases e <;> simp [FGraph.halfEdgesAt]
  have s2 : (wilG f anti c).g.halfEdgesAt (2 : Fin 5) = ({6, 7} : Finset (Fin 14)) := by
    ext e; fin_cases e <;> simp [FGraph.halfEdgesAt]
  have s3 : (wilG f anti c).g.halfEdgesAt (3 : Fin 5) = ({8, 9, 10} : Finset (Fin 14)) := by
    ext e; fin_cases e <;> simp [FGraph.halfEdgesAt]
  have s4 : (wilG f anti c).g.halfEdgesAt (4 : Fin 5) = ({11, 12, 13} : Finset (Fin 14)) := by
    ext e; fin_cases e <;> simp [FGraph.halfEdgesAt]
  have v1 := hv (1 : Fin 5)
  have v2 := hv (2 : Fin 5)
  have v3 := hv (3 : Fin 5)
  have v4 := hv (4 : Fin 5)
  rw [s1, Finset.sum_pair (show (4 : Fin 14) ≠ 5 by decide)] at v1
  rw [s2, Finset.sum_pair (show (6 : Fin 14) ≠ 7 by decide)] at v2
  rw [s3, Finset.sum_insert (show (8 : Fin 14) ∉ ({9, 10} : Finset (Fin 14)) by decide),
    Finset.sum_pair (show (9 : Fin 14) ≠ 10 by decide)] at v3
  rw [s4, Finset.sum_insert (show (11 : Fin 14) ∉ ({12, 13} : Finset (Fin 14)) by decide),
    Finset.sum_pair (show (12 : Fin 14) ≠ 13 by decide)] at v4
  rw [Fin.sum_univ_three]
  have hc : h = 0 ∨ h = 1 ∨ h = 2 ∨ h = 3 ∨ h = 4 ∨ h = 5 ∨ h = 6 ∨ h = 7 ∨ h = 8 ∨ h = 9 ∨ h = 10 ∨ h = 11 ∨ h = 12 ∨ h = 13 := by
    fin_cases h <;> simp
  rcases c with _ | _ | _ <;> simp only [Option.isSome_none, Option.isSome_some, ite_true, ite_false, Bool.false_eq_true] at p7 p9 <;>
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [tabG, legTab, rowsG, cutG] <;> linarith

/-- **[P4.h12.b.r8]** Rows of `wilD` in any routing. -/
theorem rowData_wilD (f : Fin nf) (anti : Bool) (c : Option Bool) (R : MomentumRouting (wilD f anti (c.getD true) (c.getD false))) :
    RowData R (rowsD c) (tabD c) := fun h x => flow_wilD f anti c (fun e => R.loopCoeff e x) (isFlow_loop R x) h

/-- **[P4.h12.b.r9]** Rows of `wilG` in any routing. -/
theorem rowData_wilG (f : Fin nf) (anti : Bool) (c : Option Bool) (R : MomentumRouting (wilG f anti c)) :
    RowData R (rowsG c) (tabG c) := fun h x => flow_wilG f anti c (fun e => R.loopCoeff e x) (isFlow_loop R x) h

/-- **[P4.h12.b.r10]** Both graphs have three loops. -/
theorem loops_two (f : Fin nf) (anti : Bool) (c : Option Bool) :
    (wilD f anti (c.getD true) (c.getD false)).g.loops = 3 ∧ (wilG f anti c).g.loops = 3 := by
  constructor <;> simp [FGraph.loops]

/-- **[P4.h12.b.r11]** The target legs of `wilD` span the loops. -/
theorem targetSpans_wilD (f : Fin nf) (anti : Bool) (c : Option Bool)
    (R : MomentumRouting (wilD f anti (c.getD true) (c.getD false))) : TargetSpans R := by
  refine (rowData_wilD f anti c R).targetSpans fun v hv => ?_
  have h0 := hv (0 : Fin 14) rfl
  have h1 := hv (12 : Fin 14) rfl
  have h2 := hv (13 : Fin 14) rfl
  rw [Fin.sum_univ_three] at h0 h1 h2
  funext i
  rcases c with _ | _ | _ <;> simp [tabD, legTab] at h0 h1 h2 <;> fin_cases i <;> simp <;> linarith

/-- **[P4.h12.b.r12]** The target legs of `wilG` span the loops. -/
theorem targetSpans_wilG (f : Fin nf) (anti : Bool) (c : Option Bool) (R : MomentumRouting (wilG f anti c)) : TargetSpans R := by
  refine (rowData_wilG f anti c R).targetSpans fun v hv => ?_
  have h0 := hv (0 : Fin 14) rfl
  have h1 := hv (2 : Fin 14) rfl
  have h2 := hv (3 : Fin 14) rfl
  rw [Fin.sum_univ_three] at h0 h1 h2
  funext i
  rcases c with _ | _ | _ <;> simp [tabG, legTab] at h0 h1 h2 <;> fin_cases i <;> simp <;> linarith

/-- **[P4.h12.b.r13]** Photon coefficients of `wilD` without photon momentum on the target legs. -/
theorem qCoeff_wilD (f : Fin nf) (anti : Bool) (c : Option Bool) (R : MomentumRouting (wilD f anti (c.getD true) (c.getD false)))
    (hq : ∀ h, (wilD f anti (c.getD true) (c.getD false)).g.vtx h = (0 : Fin 5) → R.qCoeff h = 0) (e : Fin 14) :
    R.qCoeff e = (![0, 0, 1, 0, 0, -1, 1, -1, 0, 1, -1, 0, 0, 0] : Fin 14 → ℤ) e := by
  have q0 : R.qCoeff (0 : Fin 14) = 0 := hq (0 : Fin 14) rfl
  have q1 : R.qCoeff (1 : Fin 14) = 0 := hq (1 : Fin 14) rfl
  have q2 : R.qCoeff (12 : Fin 14) = 0 := hq (12 : Fin 14) rfl
  have q3 : R.qCoeff (13 : Fin 14) = 0 := hq (13 : Fin 14) rfl
  have p0 : R.qCoeff (3 : Fin 14) = -R.qCoeff (0 : Fin 14) := R.pair_q (0 : Fin 14)
  have p1 : R.qCoeff (4 : Fin 14) = -R.qCoeff (1 : Fin 14) := R.pair_q (1 : Fin 14)
  have p2 : R.qCoeff (7 : Fin 14) = -R.qCoeff (2 : Fin 14) := R.pair_q (2 : Fin 14)
  have p5 : R.qCoeff (9 : Fin 14) = -R.qCoeff (5 : Fin 14) := R.pair_q (5 : Fin 14)
  have p6 : R.qCoeff (10 : Fin 14) = -R.qCoeff (6 : Fin 14) := R.pair_q (6 : Fin 14)
  have p8 : R.qCoeff (12 : Fin 14) = -R.qCoeff (8 : Fin 14) := R.pair_q (8 : Fin 14)
  have p11 : R.qCoeff (13 : Fin 14) = -R.qCoeff (11 : Fin 14) := R.pair_q (11 : Fin 14)
  have s1 : (wilD f anti (c.getD true) (c.getD false)).g.halfEdgesAt (1 : Fin 5) = ({2, 3} : Finset (Fin 14)) := by
    ext e; fin_cases e <;> simp [FGraph.halfEdgesAt]
  have s2 : (wilD f anti (c.getD true) (c.getD false)).g.halfEdgesAt (2 : Fin 5) = ({4, 5} : Finset (Fin 14)) := by
    ext e; fin_cases e <;> simp [FGraph.halfEdgesAt]
  have s3 : (wilD f anti (c.getD true) (c.getD false)).g.halfEdgesAt (3 : Fin 5) = ({6, 7, 8} : Finset (Fin 14)) := by
    ext e; fin_cases e <;> simp [FGraph.halfEdgesAt]
  have v1 := R.cons_q (1 : Fin 5)
  have v2 := R.cons_q (2 : Fin 5)
  have v3 := R.cons_q (3 : Fin 5)
  rw [s1, Finset.sum_pair (show (2 : Fin 14) ≠ 3 by decide),
    show qSource (wilD f anti (c.getD true) (c.getD false)) (1 : Fin 5) = 1 from rfl] at v1
  rw [s2, Finset.sum_pair (show (4 : Fin 14) ≠ 5 by decide),
    show qSource (wilD f anti (c.getD true) (c.getD false)) (2 : Fin 5) = -1 from rfl] at v2
  rw [s3, Finset.sum_insert (show (6 : Fin 14) ∉ ({7, 8} : Finset (Fin 14)) by decide),
    Finset.sum_pair (show (7 : Fin 14) ≠ 8 by decide),
    show qSource (wilD f anti (c.getD true) (c.getD false)) (3 : Fin 5) = 0 from rfl] at v3
  have hc : e = 0 ∨ e = 1 ∨ e = 2 ∨ e = 3 ∨ e = 4 ∨ e = 5 ∨ e = 6 ∨ e = 7 ∨ e = 8 ∨ e = 9 ∨ e = 10 ∨ e = 11 ∨ e = 12 ∨ e = 13 := by
    fin_cases e <;> simp
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp <;> linarith

/-- **[P4.h12.b.r14]** Cut lines of the two graphs. -/
theorem cutReps_two (f : Fin nf) (anti : Bool) (c : Option Bool) :
    cutReps (Γ := wilD f anti (c.getD true) (c.getD false)) = [cutD c] ∧ cutReps (Γ := wilG f anti c) = [] := by
  constructor <;> rcases c with _ | _ | _ <;> cases anti <;> rfl

/-! ### One cut line, any number of loops -/

set_option maxHeartbeats 1000000 in
/-- **[P4.h12.b.r15] Value at fixed light-front variables of a `hardPlus` term with the single cut line `c`:** the integral over the
minus components of the other loops, at loop momenta where the cut line has the hard momentum [P4.h8.m.d8]. -/
theorem termEvalDAt_cut_free {Γ : CutGraph nf} (t : Term Γ) {c : Fin Γ.g.nH} {j : Fin Γ.g.loops} (hc : cutReps (Γ := Γ) = [c])
    (hsl : solveLoops t = [j]) (hp : t.hardPlus = some j) (htl : ∀ x, tgtLoop t x = true)
    (hs : t.route.loopCoeff c j = 1 ∨ t.route.loopCoeff c j = -1) (hqc : t.route.qCoeff c = 1)
    {qh : LC} (hqm : 0 < qh.minus) (hqT : qh.perp = 0)
    (hF : ∀ L, t.factorTerm.propMom c L = lineMomentum t.route qh c (fun x => ⟨(L x).plus, 0, 0⟩))
    (hα : plusCoeff t j c = t.route.loopCoeff c j) :
    ∃ Λ : LoopMomenta Γ → ({x : Fin Γ.g.loops // x ≠ j} → ℝ) → FullLoop Γ,
      (∀ ℓ m, (∀ x : {x : Fin Γ.g.loops // x ≠ j}, Λ ℓ m x.1 = ⟨(ℓ x.1).1, m x, (ℓ x.1).2⟩) ∧
        zlc t.route c (Λ ℓ m) = cutHat t.kin.q qh (zcomb t.route c ℓ)) ∧
      ∀ (ℓ : LoopMomenta Γ) (η : ℝ) (ε : ℂ), termEvalDAt t false 0 0 ℓ η ε = ((2 * Real.pi : ℂ) ^ (4 * Γ.g.loops))⁻¹ *
        ∫ m, (cutWeight t.kin.q qh (zcomb t.route c ℓ) : ℂ) * preIntegrandD t ⟨0, Λ ℓ m, 0, true⟩ η (4 - 2 * ε) := by
  set s : ℝ := (t.route.loopCoeff c j : ℝ) with hsd
  have hs1 : s = 1 ∨ s = -1 := by rcases hs with h | h <;> simp [hsd, h]
  have hss : s * s = 1 := by rcases hs1 with h | h <;> rw [h] <;> norm_num
  have hs0 : s ≠ 0 := fun h => by rw [h] at hss; simp at hss
  have hz : t.route.loopCoeff c j ≠ 0 := fun h => hs0 (by rw [hsd, h]; simp)
  obtain ⟨k, hk⟩ := hardCut_isSome_of_oneCut t c hc j (by rw [hα]; exact hs0)
  have hlm : ∀ (q : LC) (L : FullLoop Γ), lineMomentum t.route q c L = ⟨(zlc t.route c L).plus + q.plus,
      (zlc t.route c L).minus + q.minus, (zlc t.route c L).perp + q.perp⟩ := by
    intro q L
    have key : lineMomentum t.route q c L = ⟨zcomb t.route c (fun x => (L x).plus) + t.route.qCoeff c * q.plus,
        zcomb t.route c (fun x => (L x).minus) + t.route.qCoeff c * q.minus,
        zcomb t.route c (fun x => (L x).perp) + (t.route.qCoeff c : ℝ) • q.perp⟩ := rfl
    rw [key, hqc]
    simp [zlc]
  have hsplit : ∀ {M : Type} [AddCommGroup M] [Module ℝ M] (X Y : Fin Γ.g.loops → M), (∀ x, x ≠ j → X x = Y x) →
      zcomb t.route c X = zcomb t.route c Y + s • (X j - Y j) := by
    intro M _ _ X Y h
    unfold zcomb
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), ← Finset.add_sum_erase _ _ (Finset.mem_univ j),
      Finset.sum_congr rfl fun x hx => by rw [h x (Finset.ne_of_mem_erase hx)]]
    rw [smul_sub]
    abel
  -- the assembled loop momenta
  let L0 : LoopMomenta Γ → ({x : Fin Γ.g.loops // x ≠ j} → ℝ) → FullLoop Γ := fun ℓ m =>
    assembleD t 0 0 ℓ fun x => m (freeLoopEquivNe t hsl x)
  let Λ : LoopMomenta Γ → ({x : Fin Γ.g.loops // x ≠ j} → ℝ) → FullLoop Γ := fun ℓ m =>
    (hardMap t 0 0 ℓ fun x => m (freeLoopEquivNe t hsl x)).1
  have hκ : ∀ ℓ : LoopMomenta Γ, zcomb t.route c ℓ = (zcomb t.route c fun x => (ℓ x).1, zcomb t.route c fun x => (ℓ x).2) := by
    intro ℓ
    refine Prod.ext ?_ ?_ <;> simp [zcomb, Prod.fst_sum, Prod.snd_sum]
  have hA : ∀ ℓ m, (∀ x, x ≠ j → L0 ℓ m x = freeFull ℓ j m x) ∧ (L0 ℓ m j).plus = (ℓ j).1 ∧ (L0 ℓ m j).perp = (ℓ j).2 ∧
      (∀ x, (L0 ℓ m x).plus = (ℓ x).1) ∧ (∀ x, (L0 ℓ m x).perp = (ℓ x).2) ∧
      zcomb t.route c (fun x => (L0 ℓ m x).minus) =
        LF.onShellMinus ((zcomb t.route c ℓ).1 + t.kin.q.plus) ((zcomb t.route c ℓ).2 + t.kin.q.perp) - t.kin.q.minus := by
    intro ℓ m
    have h := assembleD_freeLoopEquivNe t c j hsl hc hz ℓ m
    have hx : ∀ x, x ≠ j → L0 ℓ m x = freeFull ℓ j m x := fun x hx => (congrFun h x).trans (by simp [hx])
    have hj := (congrFun h j).trans (ite_eq_left rfl)
    have hp1 : ∀ x, (L0 ℓ m x).plus = (ℓ x).1 := fun x => by
      by_cases h' : x = j
      · subst h'; exact congrArg LC.plus hj
      · exact congrArg LC.plus (hx x h')
    have hp2 : ∀ x, (L0 ℓ m x).perp = (ℓ x).2 := fun x => by
      by_cases h' : x = j
      · subst h'; exact congrArg LC.perp hj
      · exact congrArg LC.perp (hx x h')
    refine ⟨hx, hp1 j, hp2 j, hp1, hp2, ?_⟩
    have hmj := congrArg LC.minus hj
    rw [hlm] at hmj
    rw [hsplit (fun x => (L0 ℓ m x).minus) (fun x => (freeFull ℓ j m x).minus) fun x h' => congrArg LC.minus (hx x h')]
    have hf0 : (freeFull ℓ j m j).minus = 0 := by simp [freeFull]
    have hf1 : (zlc t.route c (freeFull ℓ j m)).plus = (zcomb t.route c ℓ).1 := by rw [hκ]; rfl
    have hf2 : (zlc t.route c (freeFull ℓ j m)).perp = (zcomb t.route c ℓ).2 := by rw [hκ]; rfl
    have hf3 : (zlc t.route c (freeFull ℓ j m)).minus = zcomb t.route c fun x => (freeFull ℓ j m x).minus := rfl
    dsimp only at hmj ⊢
    rw [hf1, hf2, hf3] at hmj
    rw [hf0, sub_zero, smul_eq_mul]
    have hmj' : (L0 ℓ m j).minus = _ := hmj
    rw [hmj', ← hsd, mul_div_cancel₀ _ hs0]
    ring
  have hup : ∀ ℓ m, t.factorTerm.propMom c (Function.update (L0 ℓ m) j ⟨0, (L0 ℓ m j).minus, (L0 ℓ m j).perp⟩) =
      ⟨(zcomb t.route c ℓ).1 - s * (ℓ j).1 + qh.plus, qh.minus, 0⟩ := by
    intro ℓ m
    rw [hF, hlm]
    have e1 : zcomb t.route c (fun x => (Function.update (L0 ℓ m) j ⟨0, (L0 ℓ m j).minus, (L0 ℓ m j).perp⟩ x).plus) =
        (zcomb t.route c ℓ).1 - s * (ℓ j).1 := by
      rw [hsplit _ (fun x => (ℓ x).1) fun x hx => by rw [Function.update_of_ne hx]; exact (hA ℓ m).2.2.2.1 x, Function.update_self,
        hκ, smul_eq_mul]
      ring
    have e2 : zcomb t.route c (fun _ => (0 : ℝ)) = 0 := by simp [zcomb]
    have e3 : zcomb t.route c (fun _ => (0 : EuclideanSpace ℝ (Fin 2))) = 0 := by simp [zcomb]
    simp only [zlc, e1, e2, e3, hqT, zero_add, add_zero]
  have hΛ : ∀ ℓ m, Λ ℓ m = Function.update (L0 ℓ m) j ⟨(-qh.plus - ((zcomb t.route c ℓ).1 - s * (ℓ j).1)) / s,
      (L0 ℓ m j).minus, (L0 ℓ m j).perp⟩ := by
    intro ℓ m
    have hu := hup ℓ m
    simp only [L0] at hu
    simp only [Λ, L0]
    unfold hardMap
    simp only [hp, hk, cutReps_get_of_oneCut c hc k, hu, ltCoeff, hα]
    refine congrArg (Function.update _ j) (congrArg (fun a => LC.mk a _ _) ?_)
    simp only [norm_zero]
    ring
  have hw : ∀ (ℓ : LoopMomenta Γ) (m : {x : Fin Γ.g.loops // x ≠ j} → ℝ), cutJac t ℓ * (hardMap t 0 0 ℓ fun x => m (freeLoopEquivNe t hsl x)).2 = cutWeight t.kin.q qh (zcomb t.route c ℓ) := by
    intro ℓ m
    have hb := congrArg LC.minus (hup ℓ m)
    rw [cutWeight_orderOneWard t c j k hc hsl hz hp hk ℓ _ qh.minus hqm hb, hα]
    have ha : |(t.route.loopCoeff c j : ℝ)| = 1 := by rcases hs1 with h | h <;> rw [← hsd, h] <;> norm_num
    have hl := hlm t.kin.q (L0 ℓ m)
    have g1 : (zlc t.route c (L0 ℓ m)).plus = (zcomb t.route c ℓ).1 := by
      rw [hκ]; exact congrArg (zcomb t.route c) (funext (hA ℓ m).2.2.2.1)
    have g2 : (zlc t.route c (L0 ℓ m)).perp = (zcomb t.route c ℓ).2 := by
      rw [hκ]; exact congrArg (zcomb t.route c) (funext (hA ℓ m).2.2.2.2.1)
    rw [g1, g2] at hl
    have ht : cutTarget t 0 0 (L0 ℓ m) c =
        LF.onShellMinus ((zcomb t.route c ℓ).1 + t.kin.q.plus) ((zcomb t.route c ℓ).2 + t.kin.q.perp) := by
      unfold cutTarget
      simp only [hl]
      simp
    have ht' := ht
    simp only [L0] at ht' hl
    rw [ha, one_mul, ht', hl]
    rfl
  refine ⟨Λ, fun ℓ m => ⟨fun x => ?_, ?_⟩, fun ℓ η ε => ?_⟩
  · rw [hΛ, Function.update_of_ne x.2, (hA ℓ m).1 x.1 x.2]
    simp [freeFull, x.2]
  · have e1 : zcomb t.route c (fun x => (Λ ℓ m x).plus) = -qh.plus := by
      rw [hsplit _ (fun x => (ℓ x).1) fun x hx => by rw [hΛ, Function.update_of_ne hx]; exact (hA ℓ m).2.2.2.1 x, hΛ,
        Function.update_self, hκ, smul_eq_mul]
      field_simp
      ring
    have e2 : zcomb t.route c (fun x => (Λ ℓ m x).minus) = zcomb t.route c fun x => (L0 ℓ m x).minus := by
      refine congrArg (zcomb t.route c) (funext fun x => ?_)
      rw [hΛ]
      by_cases h' : x = j
      · subst h'; rw [Function.update_self]
      · rw [Function.update_of_ne h']
    have e3 : zcomb t.route c (fun x => (Λ ℓ m x).perp) = (zcomb t.route c ℓ).2 := by
      rw [hκ]
      refine congrArg (zcomb t.route c) (funext fun x => ?_)
      rw [hΛ]
      by_cases h' : x = j
      · subst h'; rw [Function.update_self]; exact (hA ℓ m).2.2.1
      · rw [Function.update_of_ne h']; exact (hA ℓ m).2.2.2.2.1 x
    unfold zlc cutHat
    rw [e1, e2, e3, (hA ℓ m).2.2.2.2.2]
  · rw [termEvalDAt_of_virtFree t false 0 0 ℓ η ε (fun x => by simp [virtFree, htl])]
    simp only [Bool.false_eq_true, ite_false, mul_one]
    rw [mul_assoc, ← integral_const_mul, integral_freeLoop_eq t hsl]
    refine congrArg _ (integral_congr_ae (ae_of_all _ fun m => ?_))
    dsimp only
    rw [← mul_assoc, ← Complex.ofReal_mul, hw ℓ m]

end OrderTwo

end DISFact
