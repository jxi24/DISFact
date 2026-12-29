import DISFact.Assembly.WilsonOnePdfAnti

/-!
# [P4.h12.a.w] The value of the real quark–Wilson line PDF graphs, both flows

[P4.h13.reg.c.v] for the graphs `mixG f A b (!b)`: quark–gluon vertex on the side `b`, Wilson-line vertex on the other side of the cut. The value is
the continued limit of the common integral [P4.h13.reg.c.u.d6] with the tree density of the flow.
-/

namespace DISFact.WilsonOne

open Complex MeasureTheory Set Filter Topology _root_.DISFact.DR _root_.DISFact.OrderTwo _root_.DISFact.HardKernelReal
  _root_.DISFact.GE _root_.DISFact.CtGraphs

open _root_.DISFact.RegionReal hiding WRoute wMom exists_wRoute wInt wInt_eq integral_wInt

variable {nf : ℕ} {f : Fin nf} {A b : Bool}

/-- **[P4.h12.a.w.d1]** The real PDF graphs with one gluon between quark line and Wilson line. -/
abbrev rG (A : Bool) (f : Fin nf) (b : Bool) : CutGraph nf := PdfTwo.mixG f A b (!b)

/-- **[P4.h12.a.w.d2]** The tree density of the flow `A` (`true` for the antiquark) in the leg variables. -/
noncomputable def densA (A : Bool) (T : TargetSubgraph nf) (f : Fin nf) (p : ℝ) (y : LF.Momentum) : ℂ :=
  flowDensity (!A) T f ⟨p, y.1, y.2⟩

/-- **[P4.h12.a.w.h0]** It has support, continuity and decay from [H3], and vanishes at timelike momentum. -/
theorem ladderAmp_densA {T : TargetSubgraph nf} (hT : T.CollinearScaling) (A : Bool) (f : Fin nf) {X : ℝ} (hX : 0 < X) :
    LadderAmp hT.topPower X T.Pplus (densA A T f) ∧ ∀ p, X < p → ∀ y, densA A T f p y ≠ 0 → 2 * p * y.1 ≤ ‖y.2‖ ^ 2 := by
  cases A
  · exact ladderAmp_densW hT f hX
  constructor
  · have h := LadderAmp.sum (Finset.univ : Finset (Fin 3 × Fin 4 × Fin 4)) (X := X) (P := T.Pplus) hT.three_lt_topPower
      (fun c => ((1 / 2 : ℂ) • gammaPlus) c.2.1 c.2.2) fun c _ =>
        ladderAmp_of_H3 hT hX (.antiquark f) (.quark f) (Fin.cons c.2.1 (Fin.cons c.2.2 finZeroElim))
          (Fin.cons c.1 (Fin.cons c.1 finZeroElim))
    refine cast (congrArg _ (funext fun p => funext fun y => ?_)) h
    change _ = T.treeAntiquarkDensity f ⟨p, y.1, y.2⟩
    unfold TargetSubgraph.treeAntiquarkDensity
    simp only [Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _
  · intro p hp y hne
    change T.treeAntiquarkDensity f ⟨p, y.1, y.2⟩ ≠ 0 at hne
    unfold TargetSubgraph.treeAntiquarkDensity at hne
    obtain ⟨c, -, hc⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc
    obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hi
    have h := hT.spacelike _ _ _ _ (right_ne_zero_of_mul hj)
    have e : ∀ {M : Type} [AddCommMonoid M] (g : LC → M),
        (∑ j : Fin ([(.antiquark f, true), (.quark f, false)] : List (FieldKind nf × Bool)).length with
          (([(.antiquark f, true), (.quark f, false)] : List (FieldKind nf × Bool)).get j).2 = true,
            g ((![(⟨p, y.1, y.2⟩ : LC), ⟨p, y.1, y.2⟩] : Fin 2 → LC) j)) = g ⟨p, y.1, y.2⟩ := by
      intro M _ g
      rw [Finset.sum_filter]
      exact (Fin.sum_univ_two _).trans (by simp)
    rw [e LC.plus, e LC.minus, e LC.perp] at h
    simp only [LC.dot, real_inner_self_eq_norm_sq] at h
    linarith

/-- **[P4.h12.a.w.p]** The pre-integrand of the representative, both flows. -/
theorem realForm (A : Bool) (f : Fin nf) (b : Bool) (K : Kin nf) {ξ : ℝ} (hK : K.pdf = some (ladderParton f A, ξ))
    (hg : K.gaugeParam = 1) (R : MomentumRouting (rG A f b)) (H : HardSplit (rG A f b)) (hx : H.extra = true) (η : ℝ) (d : ℂ) {m : LC}
    (m0 : (Term.base K R).vertexMom (0 : Fin 12) H.loops = m) (m1 : (Term.base K R).vertexMom (1 : Fin 12) H.loops = lcNeg m) :
    preIntegrandD (Term.base K R) H η d = 1 / ((Nat.factorial 5 : ℂ) * (Nat.factorial 12 : ℂ)) *
      Model.SM.eikonalProp (!b) ((Term.base K R).propMom (gl b) H.loops).plus η *
        (wilsonFac (Term.base K R) H η (ql b) * (4 / 3 * flowDensity (!A) K.T f m)) := by
  cases A
  · cases b
    · refine (preIntegrandD_wilsonRight (Term.base K R) hK rfl (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) rfl H hx η d m0 m1).trans ?_
      rw [Term.factorTerm_base]; rfl
    · refine (preIntegrandD_wilsonLeft (Term.base K R) hK rfl (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) rfl H hx η d m0 m1).trans ?_
      rw [Term.factorTerm_base]; rfl
  refine (preIntegrandD_xA (m := b) (s := !b) K hK hg R H hx η d m0 m1).trans ?_
  have hp : (rG true f b).g.pair (ql b) = ae b := by cases b <;> rfl
  have e1 : ((Term.base K R).propMom (ae b) H.loops).plus = -((Term.base K R).propMom (ql b) H.loops).plus := by
    rw [← hp, propMom_pair_term _ _ rfl]
    rfl
  have e2 : sqD (Term.base K R) H (ae b) = sqD (Term.base K R) H (ql b) := by rw [← hp]; exact sqD_pair_term _ _ _ rfl
  have e3 : glCoeff (Term.base K R) H η (8 : Fin 12) = -1 := by
    unfold glCoeff
    exact if_pos (by cases b <;> rfl)
  have e4 : propFac (Term.base K R) H η (ae b) = propFac (Term.base K R) H η (ql b) := by
    unfold propFac
    rw [e2, show (rG true f b).side ((rG true f b).g.vtx (ae b)) = b by cases b <;> rfl,
      show (rG true f b).side ((rG true f b).g.vtx (ql b)) = b by cases b <;> rfl]
  rw [e1, e3, e4, show es (!b) = gl b by cases b <;> rfl]
  have h := coupling_pair b (((Term.base K R).propMom (ql b) H.loops).plus : ℂ) (propFac (Term.base K R) H η (ql b))
  unfold wilsonFac
  rw [← h, show flowDensity (!true) K.T f m = K.T.treeAntiquarkDensity f m from rfl]
  push_cast
  ring

/-- **[P4.h12.a.w.h3]** The loop coefficients of a routing. -/
theorem real_flow (R : MomentumRouting (rG A f b)) (h : Fin 12) (i : Fin (rG A f b).g.loops) :
    R.loopCoeff h i = wα h * R.loopCoeff (0 : Fin 12) i + wβ b h * R.loopCoeff (gl b) i := by
  cases b
  · exact wil_flow_aux (b := false) (fun h => R.loopCoeff h i) (fun h => (R.conserved i).pair h) (fun v => (R.conserved i).cons v) h
  · exact wil_flow_aux (b := true) (fun h => R.loopCoeff h i) (fun h => (R.conserved i).pair h) (fun v => (R.conserved i).cons v) h

/-- **[P4.h12.a.w.h4]** Two loops. -/
theorem rG_loops : (rG A f b).g.loops = 2 := by simp [FGraph.loops]

/-- **[P4.h12.a.w.d5]** The routings: loop `w` is the cut Wilson line, loop `s` a target leg (`e = 0`) or the gluon
(`e = 1`), up to the sign `a`. -/
structure WRoute (R : MomentumRouting (rG A f b)) (w s : Fin (rG A f b).g.loops) (a e : ℤ) : Prop where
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

/-- **[P4.h12.a.w.h5]** Every routing with the cut Wilson line as a loop and without `q` is of this form. -/
theorem exists_wRoute {R : MomentumRouting (rG A f b)} {w : Fin (rG A f b).g.loops}
    (hw : R.coord w = wl b) (hq : ∀ h, R.qCoeff h = 0) : ∃ s a e, WRoute R w s a e := by
  obtain ⟨s, hne, hall⟩ : ∃ s, w ≠ s ∧ ∀ i, i = w ∨ i = s := by
    obtain ⟨i0, i1, h01, ha⟩ := exists_two (rG_loops (f := f) (b := b))
    rcases ha w with rfl | rfl
    · exact ⟨i1, h01, ha⟩
    · exact ⟨i0, h01.symm, fun i => (ha i).symm⟩
  have hwα : wα (wl b) = 1 := by cases A <;> cases b <;> rfl
  have hwβ : wβ b (wl b) = -1 := by cases A <;> cases b <;> rfl
  have h2w : R.loopCoeff (wl b) w = 1 := by
    rw [← hw]; exact (congrFun (R.coord_loop w) w).trans (Pi.single_eq_same ..)
  have h2s : R.loopCoeff (wl b) s = 0 := by
    rw [← hw]; exact (congrFun (R.coord_loop w) s).trans (Pi.single_eq_of_ne hne.symm _)
  have hss' : R.loopCoeff (R.coord s) s = 1 := (congrFun (R.coord_loop s) s).trans (Pi.single_eq_same ..)
  have hsw' : R.loopCoeff (R.coord s) w = 0 := (congrFun (R.coord_loop s) w).trans (Pi.single_eq_of_ne hne _)
  have f2w := real_flow R (wl b) w
  have f2s := real_flow R (wl b) s
  rw [hwα, hwβ, h2w] at f2w
  rw [hwα, hwβ, h2s] at f2s
  have hE : ∀ e : Fin 12, (Canon.isCut (rG A f b) e && (rG A f b).g.field e == .eikonal) = true →
      e = wl b ∨ e = (rG A f b).g.pair (wl b) := by
    intro e
    cases A <;> cases b <;> fin_cases e <;> simp (config := {decide := true}) [Canon.isCut, FieldKind.dual, wl]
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
    cases A <;> cases b <;> rfl
  have ht : ∀ e : Fin 12, (wα e = 1 ∧ wβ b e = 0) ∨ (wα e = -1 ∧ wβ b e = 0) ∨ (wα e = 0 ∧ wβ b e = 1) ∨
      (wα e = 0 ∧ wβ b e = -1) ∨ (wα e = 1 ∧ wβ b e = -1) ∨ (wα e = -1 ∧ wβ b e = 1) := by cases b <;> decide
  have hss := (real_flow R (R.coord s) s).symm.trans hss'
  have hsw := (real_flow R (R.coord s) w).symm.trans hsw'
  refine ⟨s, R.loopCoeff (0 : Fin 12) s, R.loopCoeff (0 : Fin 12) w, hne, hall, ?_, ?_, rfl, rfl,
    by omega, by omega, hq, hw, ew, es⟩ <;>
  · rcases ht (R.coord s) with ⟨x, y⟩ | ⟨x, y⟩ | ⟨x, y⟩ | ⟨x, y⟩ | ⟨x, y⟩ | ⟨x, y⟩ <;>
      rw [x, y] at hss hsw <;> omega

namespace WRoute

variable {R : MomentumRouting (rG A f b)} {w s : Fin (rG A f b).g.loops} {a e : ℤ}

/-- **[P4.h12.a.w.h6]** The coefficients of a line on the two loops. -/
theorem coeff (h : WRoute R w s a e) (x : Fin 12) :
    R.loopCoeff x w = wα x * e + wβ b x * (e - 1) ∧ R.loopCoeff x s = wα x * a + wβ b x * a :=
  ⟨by rw [real_flow R x w, h.pw, h.gw], by rw [real_flow R x s, h.ps, h.gs]⟩

/-- **[P4.h12.a.w.h7]** The hard loop [GE.E27g] is the Wilson loop, along a direction without target legs. -/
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
      rw [show ((rG A f b).g.kind ((rG A f b).g.vtx (0 : Fin 12)) != .target) = false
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
          have z1 : wβ b 1 = 0 := by cases A <;> cases b <;> rfl
          have z2 : wα 1 = -1 := rfl
          rw [z1, z2] at h1
          have e1 : R.loopCoeff (1 : Fin 12) w = -1 * e + 0 * (e - 1) := h1.1
          have e2 : R.loopCoeff (1 : Fin 12) s = -1 * a + 0 * a := h1.2
          rw [e1, e2]
          linear_combination -hc
      · refine Bool.or_eq_true_iff.2 (.inl ?_)
        fin_cases y <;> first | exact absurd (.inl rfl) he | exact absurd (.inr rfl) he | rfl
  obtain ⟨c, hd, h2, h3⟩ : ∃ c : Fin (rG A f b).g.loops → ℤ, hardDirs R = [c] ∧
      (c w = 1 ∨ c w = -1) ∧ c s = -(a * e) * c w :=
    hardDirs_two_rel (n := (rG A f b).g.loops) (rG_loops (f := f) (b := b)) h.ne
      h.ha h.hb _ hT
  refine ⟨c, ?_, h2, h3⟩
  have ht : tgtCarriesLoop R = true := by
    unfold tgtCarriesLoop
    refine List.any_eq_true.2 ⟨(0 : Fin 12), List.mem_finRange _, ?_⟩
    refine (Bool.and_eq_true _ _).mpr ⟨rfl, List.any_eq_true.2 ⟨s, List.mem_finRange _, ?_⟩⟩
    rw [bne_iff_ne, h.ps]
    rcases h.ha with a | a <;> rw [a] <;> decide
  have hf : (List.finRange (rG A f b).g.loops).find?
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

/-- **[P4.h12.a.w.h8]** These graphs have no on-shell self-energy insertion [GE.E27b]. -/
theorem onShell (h : WRoute R w s a e) (k : Kin nf) : onShellInsertion (Term.base k R) = false := by
  rw [Bool.eq_false_iff]
  intro H
  unfold onShellInsertion at H
  simp only [List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true, Bool.or_eq_true,
    List.all_eq_true, true_implies] at H
  obtain ⟨y, ⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, y', ⟨c5, c6⟩, hs⟩ := H
  have hu : ∀ y : Fin 12, (!Canon.isCut (rG A f b) y) = true →
      ((rG A f b).g.kind ((rG A f b).g.vtx y) != .target) = true →
      ((rG A f b).g.kind ((rG A f b).g.vtx ((rG A f b).g.pair y)) != .target) = true →
      ((rG A f b).g.field y != .eikonal) = true →
      wα y + wβ b y = 0 := by
    intro y
    cases A <;> cases b <;> fin_cases y <;> simp (config := {decide := true}) [Canon.isCut, FieldKind.dual, wα, wβ]
  have hc : ∀ y : Fin 12, Canon.isCut (rG A f b) y = true →
      ((rG A f b).g.field y != .eikonal) = true →
      (wα y = 0 ∧ (wβ b y = 1 ∨ wβ b y = -1)) := by
    intro y
    cases A <;> cases b <;> fin_cases y <;> simp (config := {decide := true}) [Canon.isCut, FieldKind.dual, wα, wβ]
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
    have hpl : R.loopCoeff ((rG A f b).g.pair y') s = -R.loopCoeff y' s :=
      congrFun (R.pair_loop y') s
    have h3 : R.loopCoeff y s = -R.loopCoeff y' s := hl.trans hpl
    exact h2 (by omega)

/-- **[P4.h12.a.w.h9]** The regulated coefficients [GE.E21a] along the hard direction. -/
theorem ltCoeff (h : WRoute R w s a e) (k : Kin nf) {c : Fin (rG A f b).g.loops → ℤ}
    (hc : c s = -(a * e) * c w) (x : Fin 12) :
    GE.ltCoeff (Term.base k R) c x = ((-(c w) * wβ b x : ℤ) : ℂ) := by
  rw [ltCoeff_eq_sum _ _ _ rfl]
  refine congrArg (Int.cast : ℤ → ℂ) ?_
  refine (Fintype.sum_eq_add w s h.ne fun i hi => ((h.all i).elim hi.1 hi.2).elim).trans ?_
  change R.loopCoeff x w * c w + R.loopCoeff x s * c s = _
  rw [(h.coeff x).1, (h.coeff x).2, hc]
  rcases h.ha with z | z <;> rw [z] <;> ring

/-- **[P4.h12.a.w.h10]** The pinned plus component [GE.E31] of the two loops. -/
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
      ite_eq_left (show (rG A f b).side ((rG A f b).g.vtx (wl b)) = true by cases A <;> cases b <;> rfl)]
    simp only [Int.cast_zero, zero_mul, sub_zero]
    rfl
  · unfold pinPlus
    rw [hk']
    dsimp only
    rw [ite_eq_right (show ¬ eikCoord (Term.base k R).route s = true by
      rw [show eikCoord (Term.base k R).route s = false from h.es]; exact Bool.false_ne_true)]

end WRoute

/-- **[P4.h12.a.w.d6]** Loop momenta at the target leg `p = (P⁺, k⁻ + l⁻, P_T)` and the Wilson momentum
`k = (X, m, v)`. -/
noncomputable def wMom (w : Fin (rG A f b).g.loops) (a e : ℤ) (X : ℝ) (P : LF.Momentum)
    (v : EuclideanSpace ℝ (Fin 2)) (ρ m : ℝ) : FullLoop (rG A f b) := fun i =>
  if i = w then ⟨X, m, v⟩
  else ⟨a * (P.1 - e * X), a * (pdfGluonMinus X P v ρ - (e - 1) * m), (a : ℝ) • (P.2 - (e : ℝ) • v)⟩

/-- **[P4.h12.a.w.h11]** The line momenta at [P4.h12.a.w.d6] do not depend on the routing. -/
theorem WRoute.lineMom {R : MomentumRouting (rG A f b)} {w s : Fin (rG A f b).g.loops}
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

namespace WRoute

variable {R : MomentumRouting (rG A f b)} {w s : Fin (rG A f b).g.loops} {a e : ℤ}

/-- **[P4.h12.a.w.v1]** The target legs, the gluon and the uncut quark line. -/
theorem lines (h : WRoute R w s a e) (q : LC) (X : ℝ) (P : LF.Momentum) (v : EuclideanSpace ℝ (Fin 2)) (ρ m : ℝ) :
    lineMomentum R q (0 : Fin 12) (wMom w a e X P v ρ m) = ⟨P.1, m + pdfGluonMinus X P v ρ, P.2⟩ ∧
      lineMomentum R q (1 : Fin 12) (wMom w a e X P v ρ m) = lcNeg ⟨P.1, m + pdfGluonMinus X P v ρ, P.2⟩ ∧
      lineMomentum R q (gl b) (wMom w a e X P v ρ m) = ⟨P.1 - X, pdfGluonMinus X P v ρ, P.2 - v⟩ ∧
      lineMomentum R q (ql b) (wMom w a e X P v ρ m) = ⟨X, m, v⟩ := by
  have key : ∀ (x : Fin 12) (α β : ℤ), wα x = α → wβ b x = β → lineMomentum R q x (wMom w a e X P v ρ m) =
      ⟨α * P.1 + β * (P.1 - X), α * (m + pdfGluonMinus X P v ρ) + β * pdfGluonMinus X P v ρ,
        (α : ℝ) • P.2 + (β : ℝ) • (P.2 - v)⟩ := by
    rintro x _ _ rfl rfl
    exact h.lineMom q X P v ρ m x
  refine ⟨(key 0 1 0 rfl (by cases A <;> cases b <;> rfl)).trans (lc_ext' ?_ ?_ ?_),
    (key 1 (-1) 0 rfl (by cases A <;> cases b <;> rfl)).trans (lc_ext' ?_ ?_ ?_),
    (key (gl b) 0 1 (by cases A <;> cases b <;> rfl) (by cases A <;> cases b <;> rfl)).trans (lc_ext' ?_ ?_ ?_),
    (key (ql b) 1 (-1) (by cases A <;> cases b <;> rfl) (by cases A <;> cases b <;> rfl)).trans (lc_ext' ?_ ?_ ?_)⟩ <;>
    simp [lcNeg]

/-- **[P4.h12.a.w.v2]** The propagator of the uncut quark line. -/
theorem propFac_ql (h : WRoute R w s a e) (K : Kin nf) {c : Fin (rG A f b).g.loops → ℤ} (hc : c w = 1 ∨ c w = -1)
    (hcs : c s = -(a * e) * c w) (X : ℝ) (P : LF.Momentum) (v : EuclideanSpace ℝ (Fin 2)) (ρ m η : ℝ) :
    propFac (Term.base K R) ⟨c, wMom w a e X P v ρ m, -ρ ^ 2, true⟩ η (ql b) =
      Chain.sideConj b I / Model.SM.feynmanDenom b
        ((ladVirt X P.1 (m + pdfGluonMinus X P v ρ) P.2 v ρ : ℝ) : ℂ) η := by
  have hs : (rG A f b).side ((rG A f b).g.vtx (ql b)) = b := by cases A <;> cases b <;> rfl
  have hl : GE.ltCoeff (Term.base K R) c (ql b) ^ 2 = 1 := by
    rw [h.ltCoeff K hcs, show wβ b (ql b) = -1 by cases A <;> cases b <;> rfl]
    rcases hc with z | z <;> rw [z] <;> norm_num
  have hq : sqD (Term.base K R) ⟨c, wMom w a e X P v ρ m, -ρ ^ 2, true⟩ (ql b) =
      ((ladVirt X P.1 (m + pdfGluonMinus X P v ρ) P.2 v ρ : ℝ) : ℂ) := by
    unfold sqD
    dsimp only
    rw [propMom_base_eq, (h.lines K.q X P v ρ m).2.2.2, hl]
    unfold ladVirt LC.dot
    simp only [real_inner_self_eq_norm_sq, Prod.mk.eta]
    push_cast
    ring
  unfold propFac
  rw [hs, hq]

/-- **[P4.h12.a.w.v3] The pre-integrand** at the momenta of the routing. -/
theorem pre (h : WRoute R w s a e) (K : Kin nf) {ξ : ℝ} (hK : K.pdf = some (ladderParton f A, ξ)) (hg : K.gaugeParam = 1)
    {c : Fin (rG A f b).g.loops → ℤ} (hc : c w = 1 ∨ c w = -1)
    (hcs : c s = -(a * e) * c w) (X : ℝ) (P : LF.Momentum) (v : EuclideanSpace ℝ (Fin 2)) (ρ m η : ℝ) (d : ℂ) :
    preIntegrandD (Term.base K R) ⟨c, wMom w a e X P v ρ m, -ρ ^ 2, true⟩ η d =
      1 / ((Nat.factorial 5 : ℂ) * (Nat.factorial 12 : ℂ)) * Model.SM.eikonalProp (!b) (P.1 - X) η *
        (-(4 * Real.pi : ℂ) ^ 2 * (2 * X) * (Chain.sideConj b I / Model.SM.feynmanDenom b
          ((ladVirt X P.1 (m + pdfGluonMinus X P v ρ) P.2 v ρ : ℝ) : ℂ) η) *
            (4 / 3 * flowDensity (!A) K.T f ⟨P.1, m + pdfGluonMinus X P v ρ, P.2⟩)) := by
  obtain ⟨l0, l1, l2, l3⟩ := h.lines K.q X P v ρ m
  have pf := h.propFac_ql K hc hcs X P v ρ m η
  have g2 : ((Term.base K R).propMom (gl b) (wMom w a e X P v ρ m)).plus = P.1 - X :=
    congrArg LC.plus ((propMom_base_eq K R _ _).trans l2)
  have g3 : ((Term.base K R).propMom (ql b) (wMom w a e X P v ρ m)).plus = X :=
    congrArg LC.plus ((propMom_base_eq K R _ _).trans l3)
  refine (realForm A f b K hK hg R ⟨c, wMom w a e X P v ρ m, -ρ ^ 2, true⟩ rfl η d ((propMom_base_eq K R _ _).trans l0)
    ((propMom_base_eq K R _ _).trans l1)).trans ?_
  unfold wilsonFac
  dsimp only
  rw [g2, g3, pf]

end WRoute

/-- **[P4.h12.a.w.d8]** The integrand of the graph at the target leg `P = (p⁺, p_T)` and the Wilson
transverse momentum `v`; the Wilson `k⁻` is integrated. -/
noncomputable def wInt (K : Kin nf) (X : ℝ) (R : MomentumRouting (rG A f b))
    (w : Fin (rG A f b).g.loops) (a e : ℤ) (c : Fin (rG A f b).g.loops → ℤ) (η : ℝ) (ε : ℂ)
    (P : LF.Momentum) (v : EuclideanSpace ℝ (Fin 2)) (ρ : ℝ) : ℂ :=
  ((2 * Real.pi : ℂ) ^ (4 * (rG A f b).g.loops))⁻¹ * (2 * Real.pi : ℂ) ^ (2 * ε) *
    (LF.cutFactor (P.1 - X) : ℂ) *
    ∫ m : ℝ, preIntegrandD (Term.base K R) ⟨c, wMom w a e X P v ρ m, -ρ ^ 2, true⟩ η (4 - 2 * ε)
/-- **[P4.h12.a.w.v5]** The integrand is the common integrand [P4.h13.reg.c.u.d2]. -/
theorem wInt_eq (K : Kin nf) {ξ : ℝ} (hK : K.pdf = some (ladderParton f A, ξ)) (hg : K.gaugeParam = 1) (X : ℝ) {R : MomentumRouting (rG A f b)}
    {w s : Fin (rG A f b).g.loops} {a e : ℤ} (h : WRoute R w s a e) {c : Fin (rG A f b).g.loops → ℤ}
    (hc : c w = 1 ∨ c w = -1) (hcs : c s = -(a * e) * c w) (η : ℝ) (ε : ℂ) (P : LF.Momentum)
    (v : EuclideanSpace ℝ (Fin 2)) (ρ : ℝ) :
    wInt K X R w a e c η ε P v ρ = ∫ m : ℝ, wilKer b X η η (fun p y => densA A K.T f p y * wilConst b ε) P.1
      (m + pdfGluonMinus X (P.1, P.2) v ρ) P.2 v ρ := by
  unfold wInt
  rw [← integral_const_mul]
  refine integral_congr_ae (.of_forall fun m => ?_)
  dsimp only
  rw [h.pre K hK hg hc hcs, rG_loops]
  unfold wilKer wilConst loopNorm densA
  dsimp only
  rw [show 4 * 2 = 8 from rfl]
  ring

/-- **[P4.h12.a.w.v6]** A weight times a constant is a weight. -/
theorem ladderAmp_mul_const {σ₀ X P : ℝ} {B : ℝ → LF.Momentum → ℂ} (hB : LadderAmp σ₀ X P B) (c : ℂ) :
    LadderAmp σ₀ X P fun p y => B p y * c := by
  have h := LadderAmp.sum (Finset.univ : Finset Unit) (X := X) (P := P) hB.three_lt (fun _ => c) (B := fun _ => B) fun _ _ => hB
  simpa using h

/-- **[P4.h12.a.w.v7] The outer integral**, for `Re ε < 0`: Lemma E and Fubini. -/
theorem integral_wInt (K : Kin nf) {ξ : ℝ} (hK : K.pdf = some (ladderParton f A, ξ)) (hg : K.gaugeParam = 1) (hT : K.T.CollinearScaling) {X : ℝ} (hX : 0 < X)
    {R : MomentumRouting (rG A f b)} {w s : Fin (rG A f b).g.loops} {a e : ℤ} (h : WRoute R w s a e)
    {c : Fin (rG A f b).g.loops → ℤ} (hc : c w = 1 ∨ c w = -1) (hcs : c s = -(a * e) * c w) {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1)
    {ε : ℂ} (hε : ε.re < 0) (hε1 : ‖ε‖ < 1) :
    ∫ P : LF.Momentum, radialDimReg.integral (FR.transverseDim ε) 2 (fun v ρ => wInt K X R w a e c η ε P v ρ) =
      wilConst b ε * ∫ z : ℝ × LF.Momentum, wilPhi b X η η ε (densA A K.T f) z.1 z.2 := by
  have hε0 : ε ≠ 0 := fun e => by simp [e] at hε
  have hB := ladderAmp_mul_const (ladderAmp_densA hT A f hX).1 (wilConst b ε)
  have hae : ∀ᵐ P : LF.Momentum, P.1 ≠ K.T.Pplus :=
    (Measure.quasiMeasurePreserving_fst (μ := (volume : Measure ℝ))
      (ν := (volume : Measure (EuclideanSpace ℝ (Fin 2))))).ae (compl_mem_ae_iff.2 (measure_singleton _))
  have h1 : ∀ᵐ P : LF.Momentum, radialDimReg.integral (FR.transverseDim ε) 2 (fun v ρ => wInt K X R w a e c η ε P v ρ) =
      ∫ m : ℝ, wilPhi b X η η ε (fun p y => densA A K.T f p y * wilConst b ε) P.1 (m, P.2) := by
    filter_upwards [hae] with P hP
    rw [show (fun v ρ => wInt K X R w a e c η ε P v ρ) = _ from funext fun v => funext fun ρ => wInt_eq K hK hg X h hc hcs η ε P v ρ]
    exact splitDR_integral_wilKer hX hη hB hε0 hε1 hP P.2
  rw [integral_congr_ae h1]
  refine (wilPhi_fubini (integrable_wilPhi hX hη hη1 hB hε hε1)).1.trans ?_
  rw [← integral_const_mul]
  refine integral_congr_ae (.of_forall fun z => ?_)
  unfold wilPhi
  ring

variable {σV : Equiv.Perm (Fin (rG A f b).g.nV)} {σH : Equiv.Perm (Fin (rG A f b).g.nH)}

/-- **[P4.h12.a.w.h12]** The cut line that is no Wilson line: the gluon. -/
theorem real_cutReps : cutReps (Γ := rG A f b) = [gl b] := by
  have h : ∀ y : Fin 12, (Canon.isCut (rG A f b) y && (rG A f b).side ((rG A f b).g.vtx y) && (rG A f b).g.field y != .eikonal) =
      decide (y = gl b) := by
    intro y
    cases A <;> cases b <;> fin_cases y <;> rfl
  change ((List.finRange 12).filter fun y : Fin 12 => _) = _
  rw [List.filter_congr fun y _ => h y]
  cases A <;> cases b <;> decide

/-- **[P4.h12.a.w.v4]** The hard loop's value [GE.E29n] on a labelling. -/
theorem real_hardValueOne (D : DimReg) (K : Kin nf) {ξ : ℝ}
    (hK : K.pdf = some (ladderParton f A, ξ)) (hg : K.gaugeParam = 1)
    (R' : MomentumRouting ((rG A f b).relabel σV σH))
    (htr : ∀ H : HardSplit ((rG A f b).relabel σV σH), H.extra = true → ∀ (η : ℝ) (d : ℂ),
      preIntegrandD (Term.base K R') H η d = preIntegrandD (Term.base K R'.unrelabel) H.unrelabel η d) {w s : Fin (rG A f b).g.loops}
    {a e : ℤ} (h : WRoute R'.unrelabel w s a e) {c : Fin (rG A f b).g.loops → ℤ}
    (hc : c w = 1 ∨ c w = -1) (hcs : c s = -(a * e) * c w)
    (bf : {i : Fin (rG A f b).g.loops // i ≠ w} → LF.Momentum) (η : ℝ) (ε : ℂ) :
    hardValueOne D (Term.base K R') w c bf η ε =
      D.integral (FR.transverseDim ε) 2 fun v ρ =>
        wInt K (ξ * K.T.Pplus) R'.unrelabel w a e c η ε ((a : ℝ) • bf ⟨s, h.ne.symm⟩) v ρ := by
  have haa : (a : ℝ) * a = 1 := by rcases h.ha with z | z <;> rw [z] <;> norm_num
  have hcc : c w * c w = 1 := by rcases hc with z | z <;> rw [z] <;> norm_num
  have hpin : pinPlus (Term.base K R') w = some (ξ * K.T.Pplus) :=
    (congrFun (pinPlus_unrelabel K R') w).trans (h.pin K hK).1
  unfold hardValueOne
  rw [hpin]
  dsimp only
  refine congrArg _ (funext fun v => funext fun ρ => ?_)
  set X := ξ * K.T.Pplus
  set p := bf ⟨s, h.ne.symm⟩
  have hl : (GE.ltCoeff (Term.base K R') c (σH (gl b))).re ^ 2 = 1 := by
    have h1 : GE.ltCoeff (Term.base K R') c (σH (gl b)) = ((-(c w) * 1 : ℤ) : ℂ) := by
      have h2 := h.ltCoeff K hcs (gl b)
      rw [show wβ b (gl b) = 1 by cases A <;> cases b <;> rfl] at h2
      exact h2
    rw [h1, Complex.intCast_re]
    rcases hc with z | z <;> rw [z] <;> norm_num
  have hw : withHardDir (Γ := (rG A f b).relabel σV σH) w c bf X v w = (X, v) := dite_eq_left rfl
  have hs : withHardDir (Γ := (rG A f b).relabel σV σH) w c bf X v s =
      (p.1 + ((-(a * e) : ℤ) : ℝ) * X, p.2 + ((-(a * e) : ℤ) : ℝ) • v) := by
    refine (dite_eq_right h.ne.symm).trans ?_
    rw [show c w * c s = -(a * e) by rw [hcs]; linear_combination -(a * e) * hcc]
    rfl
  refine (termEvalDAt_pinned (Γ := (rG A f b).relabel σV σH) K R' h.ne h.all
    (cutReps_relabel_singleton (σV := σV) (σH := σH) real_cutReps) h.ha h.gs h.gw (h.q (gl b))
    ((eikCoord_unrelabel R' s).trans h.es) ((eikCoord_unrelabel R' w).trans h.ew) c hl ρ _ η ε).trans ?_
  have hplus : ((e - 1 : ℤ) : ℝ) * X + a * (p.1 + ((-(a * e) : ℤ) : ℝ) * X) = a * p.1 - X := by
    push_cast
    linear_combination -(e * X) * haa
  have hperp : ((e - 1 : ℤ) : ℝ) • v + (a : ℝ) • (p.2 + ((-(a * e) : ℤ) : ℝ) • v) =
      (a : ℝ) • p.2 - v := by
    push_cast
    rw [smul_add, smul_smul, show (a : ℝ) * -(a * e) = -e by linear_combination -e * haa]
    module
  have hL : ∀ m : ℝ, pinnedMom (Γ := (rG A f b).relabel σV σH) w s a (e - 1) ρ
      (withHardDir (Γ := (rG A f b).relabel σV σH) w c bf X v) m =
        wMom (f := f) (b := b) w a e X ((a : ℝ) • p) v ρ m := by
    intro m
    have e1 : pinnedMom (Γ := (rG A f b).relabel σV σH) w s a (e - 1) ρ
        (withHardDir (Γ := (rG A f b).relabel σV σH) w c bf X v) m w =
          ⟨(withHardDir (Γ := (rG A f b).relabel σV σH) w c bf X v w).1, m,
            (withHardDir (Γ := (rG A f b).relabel σV σH) w c bf X v w).2⟩ := ite_eq_left rfl
    have e2 := show pinnedMom (Γ := (rG A f b).relabel σV σH) w s a (e - 1) ρ
        (withHardDir (Γ := (rG A f b).relabel σV σH) w c bf X v) m s = _ from ite_eq_right h.ne.symm
    have g1 : wMom (f := f) (b := b) w a e X ((a : ℝ) • p) v ρ m w = ⟨X, m, v⟩ := ite_eq_left rfl
    have g2 := show wMom (f := f) (b := b) w a e X ((a : ℝ) • p) v ρ m s = _ from
      ite_eq_right h.ne.symm
    funext i
    rcases h.all i with hi | hi
    · rw [hi]
      exact e1.trans ((congrArg (fun z : LF.Momentum => (⟨z.1, m, z.2⟩ : LC)) hw).trans g1.symm)
    · rw [hi]
      refine e2.trans (Eq.trans ?_ g2.symm)
      rw [hw, hs]
      dsimp only
      rw [hplus, hperp]
      refine lc_ext' ?_ ?_ ?_ <;> dsimp only
      · change p.1 + _ = a * (a * p.1 - e * X)
        push_cast
        linear_combination -p.1 * haa
      · unfold pdfGluonMinus
        push_cast
        rfl
      · change p.2 + _ = (a : ℝ) • ((a : ℝ) • p.2 - (e : ℝ) • v)
        rw [smul_sub, smul_smul, haa, smul_smul]
        push_cast
        module
  unfold wInt
  rw [hw, hs]
  dsimp only
  rw [hplus]
  refine congrArg _ (congrArg _ (funext fun m => ?_))
  refine (htr _ rfl η _).trans ?_
  exact congrArg (fun L : FullLoop (rG A f b) => preIntegrandD (Term.base K R'.unrelabel)
    ⟨c, L, -ρ ^ 2, true⟩ η (4 - 2 * ε)) (hL m)
/-- **[P4.h12.a.w.h13]** The two graphs are PDF graphs of the quark. -/
theorem rG_isPDF : (rG A f b).IsPDF (ladderParton f A) := PdfTwo.mixG_isPDF f A b (!b)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1600000 in
/-- **[P4.h12.a.w.v8] The value of the PDF graph on a labelling**, if the pre-integrand transports. -/
theorem pdfGraphValue_rG_of_transport {th : QCDTheory} {f : Fin th.nf} {A b : Bool} (ct : CounterTerms th.nf)
    (hg : th.gaugeParam = 1) (T : TargetSubgraph th.nf) (hT : T.CollinearScaling)
    (σV : Equiv.Perm (Fin (rG A f b).g.nV)) (σH : Equiv.Perm (Fin (rG A f b).g.nH)) {ξ : ℝ} (hξ : 0 < ξ) (μ : ℝ)
    (htr : ∀ (K : Kin th.nf), K.pdf = some (ladderParton f A, ξ) → K.gaugeParam = 1 → ∀ (R' : MomentumRouting ((rG A f b).relabel σV σH))
      (H : HardSplit ((rG A f b).relabel σV σH)), H.extra = true → ∀ (η : ℝ) (d : ℂ),
        preIntegrandD (Term.base K R') H η d = preIntegrandD (Term.base K R'.unrelabel) H.unrelabel η d)
    {ε : ℂ} (hε : ‖ε‖ < 1) :
    pdfGraphValue th radialDimReg ct T (ladderParton f A) ((rG A f b).relabel σV σH) ξ μ ε =
      FR.couplingFactor μ ε 2 * limCont (wilU b (ξ * T.Pplus) (densA A T f) (wilConst b)) ε := by
  have hP : (rG A f b).IsPDF (ladderParton f A) := rG_isPDF
  have hPR := CutGraph.IsPDF.relabel hP σV σH
  have hw0 : Canon.cutWilson (rG A f b) (wl b) = true := by cases A <;> cases b <;> rfl
  obtain ⟨R', hR, ⟨w, hj⟩, hq⟩ := routing_pdf_cutWilson hPR (σH (wl b))
    ((Canon.cutWilson_relabel ..).trans hw0)
    ((side_vtx_relabel (Γ := rG A f b) (σV := σV) (σH := σH) (wl b)).trans (by cases A <;> cases b <;> rfl))
  have hj' : R'.unrelabel.coord w = wl b := (congrArg σH.symm hj).trans (σH.symm_apply_apply _)
  obtain ⟨s, a, e, h⟩ := exists_wRoute hj' fun x => hq (σH x)
  obtain ⟨c, hS, hc, hcs⟩ := h.hardShape
  set K := pdfKin th ct T (ladderParton f A) ξ μ with hKd
  have hK : K.pdf = some (ladderParton f A, ξ) := rfl
  have hX : 0 < ξ * T.Pplus := mul_pos hξ T.Pplus_pos
  have hB := ladderAmp_densA hT A f hX
  refine (pdfGraphValue_of_one radialDimReg ct T (ladderParton f A) hPR hR ((hardShape_unrelabel R').trans hS)
    (fun k => (onShellInsertion_unrelabel k R').trans (h.onShell k)) ξ μ ε).trans ?_
  rw [ctCoeff_relabel (rG A f b) σV σH (Term.base K R') (Term.base K R'.unrelabel) rfl, couplingFactor_relabel]
  have c1 : ctCoeff (Term.base K R'.unrelabel) ε = 1 := by
    unfold ctCoeff
    refine Finset.prod_eq_one fun v _ => ?_
    change Fin 5 at v
    fin_cases v <;> rfl
  have c2 : FR.couplingFactor μ ε ((rG A f b).g.gPower - 2 * ctOrderSum (Γ := rG A f b)) = FR.couplingFactor μ ε 2 := rfl
  rw [c1, c2, one_mul]
  refine congrArg _ ((limCont_wil b 1 hX hB.1 hB.2 (w₀ := 1) (C := wilConst b) (fun ε' hre hε' η hη hη1 => ?_) hε).trans
    (one_mul _))
  rw [one_mul, one_mul]
  refine (integral_pinned_loop (Γ := (rG A f b).relabel σV σH) (Term.base K R') h.ne h.all
    ((congrFun (pinPlus_unrelabel K R') s).trans (h.pin K hK).2) _
    (fun p => radialDimReg.integral (FR.transverseDim ε') 2 fun v ρ =>
      wInt K (ξ * K.T.Pplus) R'.unrelabel w a e c η ε' ((a : ℝ) • p) v ρ)
    fun bf => real_hardValueOne radialDimReg K hK hg R' (htr K hK hg R') h hc hcs bf η ε').trans ?_
  exact (integral_sign_smul h.ha fun P => radialDimReg.integral (FR.transverseDim ε') 2 fun v ρ =>
    wInt K (ξ * K.T.Pplus) R'.unrelabel w a e c η ε' P v ρ).trans
      (integral_wInt K hK hg hT hX h hc hcs hη hη1 hre hε')

/-- **[P4.h12.a.w] The value of the real PDF graphs** on every labelling, both flows, Feynman gauge. -/
theorem pdfGraphValue_rG {th : QCDTheory} (ct : CounterTerms th.nf) (hg : th.gaugeParam = 1) (T : TargetSubgraph th.nf)
    (hT : T.CollinearScaling) (A : Bool) (f : Fin th.nf) (b : Bool) (σV : Equiv.Perm (Fin (rG A f b).g.nV))
    (σH : Equiv.Perm (Fin (rG A f b).g.nH)) {ξ : ℝ} (hξ : 0 < ξ) (μ : ℝ) {ε : ℂ} (hε : ‖ε‖ < 1) :
    pdfGraphValue th radialDimReg ct T (ladderParton f A) ((rG A f b).relabel σV σH) ξ μ ε =
      FR.couplingFactor μ ε 2 * limCont (wilU b (ξ * T.Pplus) (densA A T f) (wilConst b)) ε :=
  pdfGraphValue_rG_of_transport ct hg T hT σV σH hξ μ (fun K hK hgp R' H _ η d => xG_pre_unrelabel K hK hgp R' H η d) hε

end DISFact.WilsonOne
