import DISFact.Assembly.HardKernelRealTopValue
import DISFact.Assembly.PdfChainGluonPre
import DISFact.Assembly.OrderTwoLadderValue

/-!
# [P4.h13.reg.c.v] The value of the one-gluon PDF graphs of the interference cuts

As [P4.h11.c2] for the PDF ladder: the routings have the cut Wilson line as one loop (pinned, `ξP⁺`), a target leg or
the gluon as the other. The value is the continued limit of the common integral [P4.h13.reg.c.u.d6].
-/

namespace DISFact.RegionReal

open Complex MeasureTheory Set Filter Topology _root_.DISFact.DR _root_.DISFact.OrderTwo _root_.DISFact.HardKernelReal
  _root_.DISFact.GE _root_.DISFact.CtGraphs

variable {nf : ℕ} {f : Fin nf} {b : Bool}

/-- **[P4.h13.reg.c.v.d1]** The pairing: `true` for the PDF graph of `outerLeftG`, `false` for that of `outerRightG`. -/
abbrev pw (b : Bool) : Fin 12 → Fin 12 :=
  bif b then ![9, 4, 10, 6, 1, 7, 3, 5, 11, 0, 2, 8] else ![2, 10, 0, 6, 9, 7, 3, 5, 11, 4, 1, 8]

/-- **[P4.h13.reg.c.v.d1]** It is an involution. -/
theorem hpw (b : Bool) : ∀ h, pw b (pw b h) = h := by cases b <;> decide

/-- **[P4.h13.reg.c.v.d2]** The two PDF graphs `wilsonLeftG`, `wilsonRightG`. -/
abbrev wG (f : Fin nf) (b : Bool) : CutGraph nf := wilsonG f (pw b) (hpw b) (!b) b

/-- **[P4.h13.reg.c.v.h1]** They are the graphs of [P4.h13.reg.c.y.d2]. -/
theorem wG_eq (f : Fin nf) : wG f true = wilsonLeftG f ∧ wG f false = wilsonRightG f := ⟨rfl, rfl⟩

/-- **[P4.h13.reg.c.v.d3]** Coefficient of a line on the target leg. -/
def wα : Fin 12 → ℤ := ![1, -1, -1, 1, 1, -1, -1, 1, 0, -1, 1, 0]

/-- **[P4.h13.reg.c.v.d3]** Coefficient of a line on the gluon. -/
def wβ (b : Bool) : Fin 12 → ℤ :=
  bif b then ![0, 0, 1, -1, 0, 0, 1, 0, -1, 0, -1, 1] else ![0, 0, 0, 0, -1, 1, 0, -1, 1, 1, 0, -1]

/-- **[P4.h13.reg.c.v.d4]** Left ends of the gluon and of the cut Wilson line. -/
def gl (b : Bool) : Fin 12 := bif b then 11 else 8

/-- **[P4.h13.reg.c.v.d4]** Left end of the cut Wilson line. -/
def wl (b : Bool) : Fin 12 := bif b then 3 else 7

/-- **[P4.h13.reg.c.v.h2]** A conserved flow is fixed by its values on the target leg and on the gluon. -/
theorem wil_flow_aux (y : Fin 12 → ℤ) (hp : ∀ h, y (pw b h) = -y h)
    (hc : ∀ v : Fin 5, ∑ h ∈ Finset.univ.filter (fun h : Fin 12 =>
      (![0, 0, 1, 1, 2, 2, 3, 3, 3, 4, 4, 4] : Fin 12 → Fin 5) h = v), y h = 0) (h : Fin 12) :
    y h = wα h * y 0 + wβ b h * y (gl b) := by
  have s0 : (Finset.univ.filter fun h : Fin 12 => (![0, 0, 1, 1, 2, 2, 3, 3, 3, 4, 4, 4] : Fin 12 → Fin 5) h = 0) = {0, 1} := by decide
  have s1 : (Finset.univ.filter fun h : Fin 12 => (![0, 0, 1, 1, 2, 2, 3, 3, 3, 4, 4, 4] : Fin 12 → Fin 5) h = 1) = {2, 3} := by decide
  have s2 : (Finset.univ.filter fun h : Fin 12 => (![0, 0, 1, 1, 2, 2, 3, 3, 3, 4, 4, 4] : Fin 12 → Fin 5) h = 2) = {4, 5} := by decide
  have s3 : (Finset.univ.filter fun h : Fin 12 => (![0, 0, 1, 1, 2, 2, 3, 3, 3, 4, 4, 4] : Fin 12 → Fin 5) h = 3) = {6, 7, 8} := by decide
  have s4 : (Finset.univ.filter fun h : Fin 12 => (![0, 0, 1, 1, 2, 2, 3, 3, 3, 4, 4, 4] : Fin 12 → Fin 5) h = 4) = {9, 10, 11} := by decide
  have e0 := hc 0
  have e1 := hc 1
  have e2 := hc 2
  have e3 := hc 3
  have e4 := hc 4
  rw [s0, Finset.sum_pair (by decide)] at e0
  rw [s1, Finset.sum_pair (by decide)] at e1
  rw [s2, Finset.sum_pair (by decide)] at e2
  rw [s3, Finset.sum_insert (by decide), Finset.sum_pair (by decide)] at e3
  rw [s4, Finset.sum_insert (by decide), Finset.sum_pair (by decide)] at e4
  cases b
  · have p0 : y 2 = -y 0 := hp 0
    have p1 : y 10 = -y 1 := hp 1
    have p3 : y 6 = -y 3 := hp 3
    have p4 : y 9 = -y 4 := hp 4
    have p5 : y 7 = -y 5 := hp 5
    have p8 : y 11 = -y 8 := hp 8
    fin_cases h <;> simp [wα, wβ, gl] <;> omega
  · have p0 : y 9 = -y 0 := hp 0
    have p1 : y 4 = -y 1 := hp 1
    have p2 : y 10 = -y 2 := hp 2
    have p3 : y 6 = -y 3 := hp 3
    have p5 : y 7 = -y 5 := hp 5
    have p8 : y 11 = -y 8 := hp 8
    fin_cases h <;> simp [wα, wβ, gl] <;> omega

/-- **[P4.h13.reg.c.v.h3]** The loop coefficients of a routing. -/
theorem wil_flow (R : MomentumRouting (wG f b)) (h : Fin 12) (i : Fin (wG f b).g.loops) :
    R.loopCoeff h i = wα h * R.loopCoeff (0 : Fin 12) i + wβ b h * R.loopCoeff (gl b) i :=
  wil_flow_aux (b := b) (fun h => R.loopCoeff h i) (fun h => (R.conserved i).pair h) (fun v => (R.conserved i).cons v) h

/-- **[P4.h13.reg.c.v.h4]** Two loops. -/
theorem wG_loops : (wG f b).g.loops = 2 := by simp [FGraph.loops]

/-- **[P4.h13.reg.c.v.d5]** The routings: loop `w` is the cut Wilson line, loop `s` a target leg (`e = 0`) or the gluon
(`e = 1`), up to the sign `a`. -/
structure WRoute (R : MomentumRouting (wG f b)) (w s : Fin (wG f b).g.loops) (a e : ℤ) : Prop where
  ne : w ≠ s
  all : ∀ i, i = w ∨ i = s
  ha : a = 1 ∨ a = -1
  hb : e = 0 ∨ e = 1
  pw : R.loopCoeff (0 : Fin 12) w = e
  ps : R.loopCoeff (0 : Fin 12) s = a
  gw : R.loopCoeff (gl b) w = e - 1
  gs : R.loopCoeff (gl b) s = a
  q : ∀ h, R.qCoeff h = 0
  co : R.coord w = wl b
  ew : eikCoord R w = true
  es : eikCoord R s = false

/-- **[P4.h13.reg.c.v.h5]** Every routing with the cut Wilson line as a loop and without `q` is of this form. -/
theorem exists_wRoute {R : MomentumRouting (wG f b)} {w : Fin (wG f b).g.loops}
    (hw : R.coord w = wl b) (hq : ∀ h, R.qCoeff h = 0) : ∃ s a e, WRoute R w s a e := by
  obtain ⟨s, hne, hall⟩ : ∃ s, w ≠ s ∧ ∀ i, i = w ∨ i = s := by
    obtain ⟨i0, i1, h01, ha⟩ := exists_two (wG_loops (f := f) (b := b))
    rcases ha w with rfl | rfl
    · exact ⟨i1, h01, ha⟩
    · exact ⟨i0, h01.symm, fun i => (ha i).symm⟩
  have hwα : wα (wl b) = 1 := by cases b <;> rfl
  have hwβ : wβ b (wl b) = -1 := by cases b <;> rfl
  have h2w : R.loopCoeff (wl b) w = 1 := by
    rw [← hw]; exact (congrFun (R.coord_loop w) w).trans (Pi.single_eq_same ..)
  have h2s : R.loopCoeff (wl b) s = 0 := by
    rw [← hw]; exact (congrFun (R.coord_loop w) s).trans (Pi.single_eq_of_ne hne.symm _)
  have hss' : R.loopCoeff (R.coord s) s = 1 := (congrFun (R.coord_loop s) s).trans (Pi.single_eq_same ..)
  have hsw' : R.loopCoeff (R.coord s) w = 0 := (congrFun (R.coord_loop s) w).trans (Pi.single_eq_of_ne hne _)
  have f2w := wil_flow R (wl b) w
  have f2s := wil_flow R (wl b) s
  rw [hwα, hwβ, h2w] at f2w
  rw [hwα, hwβ, h2s] at f2s
  have hE : ∀ e : Fin 12, (Canon.isCut (wG f b) e && (wG f b).g.field e == .eikonal) = true →
      e = wl b ∨ e = (wG f b).g.pair (wl b) := by
    intro e
    cases b <;> fin_cases e <;> simp (config := {decide := true}) [Canon.isCut, FieldKind.dual, wl]
  have es : eikCoord R s = false := by
    rw [Bool.eq_false_iff]
    intro h
    rcases hE (R.coord s) h with h | h
    · rw [h, h2s] at hss'; exact absurd hss' (by decide)
    · have := congrFun (R.pair_loop (wl b)) s
      rw [h] at hss'
      rw [hss'] at this
      have h3 : (1 : ℤ) = -R.loopCoeff (wl b) s := this
      rw [h2s] at h3
      exact absurd h3 (by decide)
  have ew : eikCoord R w = true := by
    unfold eikCoord
    rw [hw]
    cases b <;> rfl
  have ht : ∀ e : Fin 12, (wα e = 1 ∧ wβ b e = 0) ∨ (wα e = -1 ∧ wβ b e = 0) ∨ (wα e = 0 ∧ wβ b e = 1) ∨
      (wα e = 0 ∧ wβ b e = -1) ∨ (wα e = 1 ∧ wβ b e = -1) ∨ (wα e = -1 ∧ wβ b e = 1) := by cases b <;> decide
  have hss := (wil_flow R (R.coord s) s).symm.trans hss'
  have hsw := (wil_flow R (R.coord s) w).symm.trans hsw'
  refine ⟨s, R.loopCoeff (0 : Fin 12) s, R.loopCoeff (0 : Fin 12) w, hne, hall, ?_, ?_, rfl, rfl,
    by omega, by omega, hq, hw, ew, es⟩ <;>
  · rcases ht (R.coord s) with ⟨x, y⟩ | ⟨x, y⟩ | ⟨x, y⟩ | ⟨x, y⟩ | ⟨x, y⟩ | ⟨x, y⟩ <;>
      rw [x, y] at hss hsw <;> omega

namespace WRoute

variable {R : MomentumRouting (wG f b)} {w s : Fin (wG f b).g.loops} {a e : ℤ}

/-- **[P4.h13.reg.c.v.h6]** The coefficients of a line on the two loops. -/
theorem coeff (h : WRoute R w s a e) (x : Fin 12) :
    R.loopCoeff x w = wα x * e + wβ b x * (e - 1) ∧ R.loopCoeff x s = wα x * a + wβ b x * a :=
  ⟨by rw [wil_flow R x w, h.pw, h.gw], by rw [wil_flow R x s, h.ps, h.gs]⟩

/-- **[P4.h13.reg.c.v.h7]** The hard loop [GE.E27g] is the Wilson loop, along a direction without target legs. -/
theorem hardShape (h : WRoute R w s a e) : ∃ c, GE.hardShape R = .one w c ∧
    (c w = 1 ∨ c w = -1) ∧ c s = -(a * e) * c w := by
  have hT : ∀ c, annihTarget R c = decide (e * c w + a * c s = 0) := by
    intro c
    have hsum : ∀ y : Fin 12, (∑ i, R.loopCoeff y i * c i) = R.loopCoeff y w * c w +
        R.loopCoeff y s * c s := fun y =>
      Fintype.sum_eq_add w s h.ne fun i hi => ((h.all i).elim hi.1 hi.2).elim
    rw [Bool.eq_iff_iff, decide_eq_true_eq]
    unfold annihTarget
    rw [List.all_eq_true]
    constructor
    · intro H
      have h0 := H (0 : Fin 12) (List.mem_finRange _)
      rw [show ((wG f b).g.kind ((wG f b).g.vtx (0 : Fin 12)) != .target) = false
        from rfl, Bool.false_or, beq_iff_eq, hsum, h.pw, h.ps] at h0
      exact h0
    · intro hc y _
      change Fin 12 at y
      by_cases he : y = 0 ∨ y = 1
      · refine Bool.or_eq_true_iff.2 (.inr ?_)
        rw [beq_iff_eq, hsum]
        rcases he with rfl | rfl
        · rw [h.pw, h.ps]; exact hc
        · have h1 := h.coeff 1
          have z1 : wβ b 1 = 0 := by cases b <;> rfl
          have z2 : wα 1 = -1 := rfl
          rw [z1, z2] at h1
          have e1 : R.loopCoeff (1 : Fin 12) w = -1 * e + 0 * (e - 1) := h1.1
          have e2 : R.loopCoeff (1 : Fin 12) s = -1 * a + 0 * a := h1.2
          rw [e1, e2]
          linear_combination -hc
      · refine Bool.or_eq_true_iff.2 (.inl ?_)
        fin_cases y <;> first | exact absurd (.inl rfl) he | exact absurd (.inr rfl) he | rfl
  obtain ⟨c, hd, h2, h3⟩ : ∃ c : Fin (wG f b).g.loops → ℤ, hardDirs R = [c] ∧
      (c w = 1 ∨ c w = -1) ∧ c s = -(a * e) * c w :=
    hardDirs_two_rel (n := (wG f b).g.loops) (wG_loops (f := f) (b := b)) h.ne
      h.ha h.hb _ hT
  refine ⟨c, ?_, h2, h3⟩
  have ht : tgtCarriesLoop R = true := by
    unfold tgtCarriesLoop
    refine List.any_eq_true.2 ⟨(0 : Fin 12), List.mem_finRange _, ?_⟩
    refine (Bool.and_eq_true _ _).mpr ⟨rfl, List.any_eq_true.2 ⟨s, List.mem_finRange _, ?_⟩⟩
    rw [bne_iff_ne, h.ps]
    rcases h.ha with a | a <;> rw [a] <;> decide
  have hf : (List.finRange (wG f b).g.loops).find?
      (fun k => c k != 0 && eikCoord R k && tgtCarriesLoop R) = some w := by
    refine find?_eq_some_of_unique (List.mem_finRange _) ?_ fun i _ hi => ?_
    · rw [h.ew, ht, Bool.and_true, Bool.and_true, bne_iff_ne]
      rcases h2 with a | a <;> rw [a] <;> decide
    · refine (h.all i).resolve_right fun hi' => ?_
      rw [hi', h.es, Bool.and_false, Bool.false_and] at hi
      exact Bool.noConfusion hi
  unfold GE.hardShape
  rw [hd]
  dsimp only
  rw [hf]
  rfl

/-- **[P4.h13.reg.c.v.h8]** These graphs have no on-shell self-energy insertion [GE.E27b]. -/
theorem onShell (h : WRoute R w s a e) (k : Kin nf) : onShellInsertion (Term.base k R) = false := by
  rw [Bool.eq_false_iff]
  intro H
  unfold onShellInsertion at H
  simp only [List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true, Bool.or_eq_true,
    List.all_eq_true, true_implies] at H
  obtain ⟨y, ⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, y', ⟨c5, c6⟩, hs⟩ := H
  have hu : ∀ y : Fin 12, (!Canon.isCut (wG f b) y) = true →
      ((wG f b).g.kind ((wG f b).g.vtx y) != .target) = true →
      ((wG f b).g.kind ((wG f b).g.vtx ((wG f b).g.pair y)) != .target) = true →
      ((wG f b).g.field y != .eikonal) = true →
      wα y + wβ b y = 0 := by
    intro y
    cases b <;> fin_cases y <;> simp (config := {decide := true}) [Canon.isCut, FieldKind.dual, wα, wβ]
  have hc : ∀ y : Fin 12, Canon.isCut (wG f b) y = true →
      ((wG f b).g.field y != .eikonal) = true →
      (wα y = 0 ∧ (wβ b y = 1 ∨ wβ b y = -1)) := by
    intro y
    cases b <;> fin_cases y <;> simp (config := {decide := true}) [Canon.isCut, FieldKind.dual, wα, wβ]
  have h1 : R.loopCoeff y s = 0 := by
    rw [(h.coeff y).2, ← add_mul, hu y c1 c2 c3 c4, zero_mul]
  have h2 : R.loopCoeff y' s ≠ 0 := by
    obtain ⟨x, y⟩ := hc y' c5 c6
    rw [(h.coeff y').2, x]
    rcases y with y | y <;> rcases h.ha with z | z <;> rw [y, z] <;> decide
  rcases hs with ⟨hl, -⟩ | ⟨hl, -⟩
  · have hl := beq_iff_eq.1 (hl s)
    exact h2 (hl.symm.trans h1)
  · have hl := beq_iff_eq.1 (hl s)
    have hpl : R.loopCoeff ((wG f b).g.pair y') s = -R.loopCoeff y' s :=
      congrFun (R.pair_loop y') s
    have h3 : R.loopCoeff y s = -R.loopCoeff y' s := hl.trans hpl
    exact h2 (by omega)

/-- **[P4.h13.reg.c.v.h9]** The regulated coefficients [GE.E21a] along the hard direction. -/
theorem ltCoeff (h : WRoute R w s a e) (k : Kin nf) {c : Fin (wG f b).g.loops → ℤ}
    (hc : c s = -(a * e) * c w) (x : Fin 12) :
    GE.ltCoeff (Term.base k R) c x = ((-(c w) * wβ b x : ℤ) : ℂ) := by
  rw [ltCoeff_eq_sum _ _ _ rfl]
  refine congrArg (Int.cast : ℤ → ℂ) ?_
  refine (Fintype.sum_eq_add w s h.ne fun i hi => ((h.all i).elim hi.1 hi.2).elim).trans ?_
  change R.loopCoeff x w * c w + R.loopCoeff x s * c s = _
  rw [(h.coeff x).1, (h.coeff x).2, hc]
  rcases h.ha with z | z <;> rw [z] <;> ring

/-- **[P4.h13.reg.c.v.h10]** The pinned plus component [GE.E31] of the two loops. -/
theorem pin (h : WRoute R w s a e) (k : Kin nf) {par : Parton nf} {ξ : ℝ}
    (hk : k.pdf = some (par, ξ)) :
    pinPlus (Term.base k R) w = some (ξ * k.T.Pplus) ∧ pinPlus (Term.base k R) s = none := by
  have hk' : (Term.base k R).kin.pdf = some (par, ξ) := hk
  constructor
  · unfold pinPlus
    rw [hk']
    dsimp only
    rw [ite_eq_left (show eikCoord (Term.base k R).route w = true from h.ew),
      show (Term.base k R).route.coord w = (wl b) from h.co,
      show (Term.base k R).route.qCoeff (wl b) = 0 from h.q _,
      ite_eq_left (show (wG f b).side ((wG f b).g.vtx (wl b)) = true by cases b <;> rfl)]
    simp only [Int.cast_zero, zero_mul, sub_zero]
    rfl
  · unfold pinPlus
    rw [hk']
    dsimp only
    rw [ite_eq_right (show ¬ eikCoord (Term.base k R).route s = true by
      rw [show eikCoord (Term.base k R).route s = false from h.es]; exact Bool.false_ne_true)]

end WRoute

/-- **[P4.h13.reg.c.v.d6]** Loop momenta at the target leg `p = (P⁺, k⁻ + l⁻, P_T)` and the Wilson momentum
`k = (X, m, v)`. -/
noncomputable def wMom (w : Fin (wG f b).g.loops) (a e : ℤ) (X : ℝ) (P : LF.Momentum)
    (v : EuclideanSpace ℝ (Fin 2)) (ρ m : ℝ) : FullLoop (wG f b) := fun i =>
  if i = w then ⟨X, m, v⟩
  else ⟨a * (P.1 - e * X), a * (pdfGluonMinus X P v ρ - (e - 1) * m), (a : ℝ) • (P.2 - (e : ℝ) • v)⟩

/-- **[P4.h13.reg.c.v.h11]** The line momenta at [P4.h13.reg.c.v.d6] do not depend on the routing. -/
theorem WRoute.lineMom {R : MomentumRouting (wG f b)} {w s : Fin (wG f b).g.loops}
    {a e : ℤ} (h : WRoute R w s a e) (q : LC) (X : ℝ) (P : LF.Momentum)
    (v : EuclideanSpace ℝ (Fin 2)) (ρ m : ℝ) (x : Fin 12) :
    lineMomentum R q x (wMom w a e X P v ρ m) =
      ⟨wα x * P.1 + wβ b x * (P.1 - X),
        wα x * (m + pdfGluonMinus X P v ρ) +
          wβ b x * pdfGluonMinus X P v ρ,
        (wα x : ℝ) • P.2 + (wβ b x : ℝ) • (P.2 - v)⟩ := by
  have haa : (a : ℝ) * a = 1 := by rcases h.ha with z | z <;> rw [z] <;> norm_num
  have hw : wMom w a e X P v ρ m w = ⟨X, m, v⟩ := ite_eq_left rfl
  have hs : wMom w a e X P v ρ m s = ⟨a * (P.1 - e * X), a * (pdfGluonMinus X P v ρ - (e - 1) * m),
      (a : ℝ) • (P.2 - (e : ℝ) • v)⟩ := ite_eq_right h.ne.symm
  rw [lineMomentum_pinned R q h.ne h.all (h.q x), hw, hs, (h.coeff x).1, (h.coeff x).2]
  push_cast
  refine lc_ext' ?_ ?_ ?_ <;> dsimp only
  · linear_combination ((wα x : ℝ) + wβ b x) * (P.1 - e * X) * haa
  · linear_combination ((wα x : ℝ) + wβ b x) *
      (pdfGluonMinus X P v ρ - (e - 1) * m) * haa
  · rw [smul_smul, add_mul, mul_assoc, haa, mul_assoc, haa]
    module

end DISFact.RegionReal
