import DISFact.Assembly.WilsonOnePdfPre
import DISFact.Assembly.HardKernelRealPdfValue
import DISFact.Assembly.WilsonOneVertexSum
import DISFact.Assembly.WilsonOnePdfRelabel

/-!
# [P4.h12.a3.p] Routings of the virtual quark–Wilson line PDF graphs

The routings of `mixG f a s s` [P4.h10.c.d42] have the cut Wilson line as one loop `w` (pinned, `X = ξP⁺`), which carries the target leg, and
the gluon as the other loop `u` (free, the hard loop), for both flows `a` and both sides `s` of the cut. With the pre-integrand of the
representative this gives the kernel [P4.h12.a3.k.d1] at the momenta of the routing.
-/

namespace DISFact.WilsonOne

open Complex MeasureTheory Set Filter Topology _root_.DISFact.DR _root_.DISFact.OrderTwo _root_.DISFact.HardKernelReal
  _root_.DISFact.GE _root_.DISFact.CtGraphs _root_.DISFact.RegionReal

variable {nf : ℕ} {f : Fin nf} {a s : Bool}

/-- **[P4.h12.a3.p.d1]** The virtual PDF graphs: flow `a` (`true` for the antiquark), gluon on the side `s` of the cut. -/
abbrev vG (a : Bool) (f : Fin nf) (s : Bool) : CutGraph nf := PdfTwo.mixG f a s s

/-- **[P4.h12.a3.p.d2]** Left end of the cut Wilson line. -/
def vl (s : Bool) : Fin 12 := bif s then 7 else 3

/-- **[P4.h12.a3.p.h1]** The loop coefficients of a routing. -/
theorem v_flow (R : MomentumRouting (vG a f s)) (h : Fin 12) (i : Fin (vG a f s).g.loops) :
    R.loopCoeff h i = wα h * R.loopCoeff (0 : Fin 12) i + wβ s h * R.loopCoeff (gl s) i := by
  cases s
  · exact wil_flow_aux (b := false) (fun h => R.loopCoeff h i) (fun h => (R.conserved i).pair h) (fun v => (R.conserved i).cons v) h
  · exact wil_flow_aux (b := true) (fun h => R.loopCoeff h i) (fun h => (R.conserved i).pair h) (fun v => (R.conserved i).cons v) h

/-- **[P4.h12.a3.p.h2]** Two loops. -/
theorem vG_loops : (vG a f s).g.loops = 2 := by simp [FGraph.loops]

/-- **[P4.h12.a3.p.h3]** Off the target only the Wilson line is cut. -/
theorem vG_cut (y : Fin 12) : (Canon.isCut (vG a f s) y && (vG a f s).g.field y != .eikonal) = false := by
  cases s <;> cases a <;> fin_cases y <;> rfl

/-- **[P4.h12.a3.p.h4]** No cut line besides the Wilson line [GE.E14f]. -/
theorem vG_cutReps : cutReps (Γ := vG a f s) = [] := by
  refine List.filter_eq_nil_iff.2 fun y _ => ?_
  have h := vG_cut (f := f) (a := a) (s := s) y
  intro hy
  simp only [Bool.and_eq_true] at hy
  rw [Bool.and_eq_false_iff] at h
  rcases h with h | h
  · rw [hy.1.1] at h; exact Bool.noConfusion h
  · rw [hy.2] at h; exact Bool.noConfusion h

/-- **[P4.h12.a3.p.d4]** The routings: loop `w` is the cut Wilson line, loop `u` the gluon up to the sign `b` and a shift `e` by
the Wilson momentum. -/
structure VRoute (R : MomentumRouting (vG a f s)) (w u : Fin (vG a f s).g.loops) (b e : ℤ) : Prop where
  ne : w ≠ u
  all : ∀ i, i = w ∨ i = u
  hb : b = 1 ∨ b = -1
  he : e = 0 ∨ e = 1
  pw : R.loopCoeff (0 : Fin 12) w = 1
  pu : R.loopCoeff (0 : Fin 12) u = 0
  gw : R.loopCoeff (gl s) w = e
  gu : R.loopCoeff (gl s) u = b
  q : ∀ h, R.qCoeff h = 0
  co : R.coord w = vl s
  ew : eikCoord R w = true
  eu : eikCoord R u = false

/-- **[P4.h12.a3.p.h5]** Every routing with the cut Wilson line as a loop and without `q` is of this form. -/
theorem exists_vRoute {R : MomentumRouting (vG a f s)} {w : Fin (vG a f s).g.loops}
    (hw : R.coord w = vl s) (hq : ∀ h, R.qCoeff h = 0) : ∃ u b e, VRoute R w u b e := by
  obtain ⟨u, hne, hall⟩ : ∃ u, w ≠ u ∧ ∀ i, i = w ∨ i = u := by
    obtain ⟨i0, i1, h01, ha⟩ := exists_two (vG_loops (f := f) (a := a) (s := s))
    rcases ha w with rfl | rfl
    · exact ⟨i1, h01, ha⟩
    · exact ⟨i0, h01.symm, fun i => (ha i).symm⟩
  have hwα : wα (vl s) = 1 := by cases s <;> rfl
  have hwβ : wβ s (vl s) = 0 := by cases s <;> rfl
  have h2w : R.loopCoeff (vl s) w = 1 := by
    rw [← hw]; exact (congrFun (R.coord_loop w) w).trans (Pi.single_eq_same ..)
  have h2u : R.loopCoeff (vl s) u = 0 := by
    rw [← hw]; exact (congrFun (R.coord_loop w) u).trans (Pi.single_eq_of_ne hne.symm _)
  have huu' : R.loopCoeff (R.coord u) u = 1 := (congrFun (R.coord_loop u) u).trans (Pi.single_eq_same ..)
  have huw' : R.loopCoeff (R.coord u) w = 0 := (congrFun (R.coord_loop u) w).trans (Pi.single_eq_of_ne hne _)
  have f2w := v_flow R (vl s) w
  have f2u := v_flow R (vl s) u
  rw [hwα, hwβ, h2w] at f2w
  rw [hwα, hwβ, h2u] at f2u
  have p1 : R.loopCoeff (0 : Fin 12) w = 1 := by omega
  have p2 : R.loopCoeff (0 : Fin 12) u = 0 := by omega
  have hE : ∀ e : Fin 12, (Canon.isCut (vG a f s) e && (vG a f s).g.field e == .eikonal) = true →
      e = vl s ∨ e = (vG a f s).g.pair (vl s) := by
    intro e
    cases s <;> cases a <;> fin_cases e <;> simp (config := {decide := true}) [Canon.isCut, FieldKind.dual, vl]
  have eu : eikCoord R u = false := by
    rw [Bool.eq_false_iff]
    intro h
    rcases hE (R.coord u) h with h | h
    · rw [h, h2u] at huu'; exact absurd huu' (by decide)
    · have := congrFun (R.pair_loop (vl s)) u
      rw [h] at huu'
      rw [huu'] at this
      have h3 : (1 : ℤ) = -R.loopCoeff (vl s) u := this
      rw [h2u] at h3
      exact absurd h3 (by decide)
  have ew : eikCoord R w = true := by
    unfold eikCoord
    rw [hw]
    cases s <;> cases a <;> rfl
  have ht : ∀ e : Fin 12, (wα e = 1 ∧ wβ s e = 0) ∨ (wα e = -1 ∧ wβ s e = 0) ∨ (wα e = 0 ∧ wβ s e = 1) ∨
      (wα e = 0 ∧ wβ s e = -1) ∨ (wα e = 1 ∧ wβ s e = -1) ∨ (wα e = -1 ∧ wβ s e = 1) := by cases s <;> decide
  have huu := (v_flow R (R.coord u) u).symm.trans huu'
  have huw := (v_flow R (R.coord u) w).symm.trans huw'
  rw [p2] at huu
  rw [p1] at huw
  refine ⟨u, R.loopCoeff (gl s) u, R.loopCoeff (gl s) w, hne, hall, ?_, ?_, p1, p2, rfl, rfl, hq, hw, ew, eu⟩ <;>
  · rcases ht (R.coord u) with ⟨x, y⟩ | ⟨x, y⟩ | ⟨x, y⟩ | ⟨x, y⟩ | ⟨x, y⟩ | ⟨x, y⟩ <;>
      rw [x, y] at huu huw <;> omega

/-- **[P4.h12.a3.p.h6]** The Wilson-line propagator with the gluon momentum reversed. -/
theorem eikonalProp_neg (s : Bool) (x η : ℝ) : Model.SM.eikonalProp s (-x) η = Model.SM.eikonalProp (!s) x η := by
  cases s
  · simp only [Model.SM.eikonalProp, Chain.sideConj, Chain.i0Sign, Bool.false_eq_true, ↓reduceIte, Complex.star_def, conj_I, Bool.not_false]
    rw [← neg_div_neg_eq]
    congr 1 <;> push_cast <;> ring
  · simp only [Model.SM.eikonalProp, Chain.sideConj, Chain.i0Sign, Bool.false_eq_true, ↓reduceIte, Complex.star_def, conj_I, Bool.not_true]
    rw [← neg_div_neg_eq]
    congr 1
    push_cast; ring

/-- **[P4.h12.a3.p.d5]** The pre-integrand of the representative on every routing, in the form of [P4.h12.a3.g.l], [P4.h12.a3.g.r]. -/
def PreForm (a : Bool) (f : Fin nf) (s : Bool) : Prop :=
  ∀ (K : Kin nf) {ξ : ℝ}, K.pdf = some (ladderParton f a, ξ) → K.gaugeParam = 1 → ∀ (R : MomentumRouting (vG a f s))
    (H : HardSplit (vG a f s)), H.extra = true → ∀ (η : ℝ) (d : ℂ) {m : LC},
    (Term.base K R).vertexMom (0 : Fin 12) H.loops = m → (Term.base K R).vertexMom (1 : Fin 12) H.loops = lcNeg m →
    preIntegrandD (Term.base K R) H η d = 1 / ((Nat.factorial 5 : ℂ) * (Nat.factorial 12 : ℂ)) *
      Model.SM.eikonalProp s ((Term.base K R).propMom (es s) H.loops).plus η *
        (virGraphFac s (Term.base K R) H η (ql s) (8 : Fin 12) * (4 / 3 * flowDensity (!a) K.T f m))

/-- **[P4.h12.a3.p.h7]** The quark flow has this form. -/
theorem preForm_quark (f : Fin nf) (s : Bool) : PreForm false f s := by
  intro K ξ hK hg R H hx η d m m0 m1
  cases s
  · refine (preIntegrandD_virRightG (Term.base K R) hK rfl (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) rfl hg H hx η d m0 m1).trans ?_
    rw [Term.factorTerm_base]
    rfl
  · refine (preIntegrandD_virLeftG (Term.base K R) hK rfl (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) rfl hg H hx η d m0 m1).trans ?_
    rw [Term.factorTerm_base]
    rfl

namespace VRoute

variable {R : MomentumRouting (vG a f s)} {w u : Fin (vG a f s).g.loops} {b e : ℤ}

/-- **[P4.h12.a3.p.h8]** The coefficients of a line on the two loops. -/
theorem coeff (h : VRoute R w u b e) (x : Fin 12) :
    R.loopCoeff x w = wα x + wβ s x * e ∧ R.loopCoeff x u = wβ s x * b :=
  ⟨by rw [v_flow R x w, h.pw, h.gw, mul_one], by rw [v_flow R x u, h.pu, h.gu, mul_zero, zero_add]⟩

/-- **[P4.h12.a3.p.h9]** The hard loop [GE.E27g] is the gluon loop. -/
theorem hardShape (h : VRoute R w u b e) : GE.hardShape R = .one u (Pi.single u 1) := by
  have hT : ∀ c, annihTarget R c = decide (c w = 0) := by
    intro c
    have hsum : ∀ y : Fin 12, (∑ i, R.loopCoeff y i * c i) = R.loopCoeff y w * c w +
        R.loopCoeff y u * c u := fun y =>
      Fintype.sum_eq_add w u h.ne fun i hi => ((h.all i).elim hi.1 hi.2).elim
    rw [Bool.eq_iff_iff, decide_eq_true_eq]
    unfold annihTarget
    rw [List.all_eq_true]
    constructor
    · intro H
      have h0 := H (0 : Fin 12) (List.mem_finRange _)
      rw [show ((vG a f s).g.kind ((vG a f s).g.vtx (0 : Fin 12)) != .target) = false
        from rfl, Bool.false_or, beq_iff_eq, hsum, h.pw, h.pu] at h0
      omega
    · intro hc y _
      change Fin 12 at y
      by_cases he : y = 0 ∨ y = 1
      · refine Bool.or_eq_true_iff.2 (.inr ?_)
        have hz : wβ s y = 0 := by rcases he with rfl | rfl <;> cases s <;> rfl
        rw [beq_iff_eq, hsum, (h.coeff y).2, hc, hz]
        ring
      · refine Bool.or_eq_true_iff.2 (.inl ?_)
        fin_cases y <;> first | exact absurd (.inl rfl) he | exact absurd (.inr rfl) he | rfl
  have hd : hardDirs R = [Pi.single u 1] := hardDirs_two (n := (vG a f s).g.loops) (vG_loops (f := f) (a := a) (s := s)) h.ne _ hT
  have hk : ∀ k, (Pi.single u 1 : Fin (vG a f s).g.loops → ℤ) k ≠ 0 → k = u := fun k hk => by
    by_contra hn
    exact hk (Pi.single_eq_of_ne hn _)
  refine hardShape_of_hardDirs R _ u hd (fun k h0 => by rw [hk k h0]; exact h.eu) ?_
  refine find?_eq_some_of_unique (List.mem_finRange _) (by simp [h.eu]) fun i _ hi => ?_
  simp only [Bool.and_eq_true, bne_iff_ne] at hi
  exact hk i hi.1

/-- **[P4.h12.a3.p.h10]** These graphs have no on-shell self-energy insertion [GE.E27b]. -/
theorem onShell (k : Kin nf) : onShellInsertion (Term.base k R) = false := by
  rw [Bool.eq_false_iff]
  intro H
  unfold onShellInsertion at H
  simp only [List.any_eq_true, Bool.and_eq_true] at H
  obtain ⟨y, -, -, y', -, ⟨c5, c6⟩, -⟩ := H
  have h := vG_cut (f := f) (a := a) (s := s) y'
  rw [Bool.and_eq_false_iff] at h
  rcases h with h | h
  · rw [c5] at h; exact Bool.noConfusion h
  · rw [c6] at h; exact Bool.noConfusion h

/-- **[P4.h12.a3.p.h11]** The pinned plus component [GE.E31] of the two loops. -/
theorem pin (h : VRoute R w u b e) (k : Kin nf) {par : Parton nf} {ξ : ℝ} (hk : k.pdf = some (par, ξ)) :
    pinPlus (Term.base k R) w = some (ξ * k.T.Pplus) ∧ pinPlus (Term.base k R) u = none := by
  have hk' : (Term.base k R).kin.pdf = some (par, ξ) := hk
  constructor
  · unfold pinPlus
    rw [hk']
    dsimp only
    rw [ite_eq_left (show eikCoord (Term.base k R).route w = true from h.ew),
      show (Term.base k R).route.coord w = (vl s) from h.co,
      show (Term.base k R).route.qCoeff (vl s) = 0 from h.q _,
      ite_eq_left (show (vG a f s).side ((vG a f s).g.vtx (vl s)) = true by cases s <;> rfl)]
    simp only [Int.cast_zero, zero_mul, sub_zero]
    rfl
  · unfold pinPlus
    rw [hk']
    dsimp only
    rw [ite_eq_right (show ¬ eikCoord (Term.base k R).route u = true by
      rw [show eikCoord (Term.base k R).route u = false from h.eu]; exact Bool.false_ne_true)]

/-- **[P4.h12.a3.p.h12]** The momentum of a line from the target leg `p = L w` and the gluon momentum `l`. -/
theorem lineMom (h : VRoute R w u b e) (q : LC) (L : FullLoop (vG a f s)) (x : Fin 12) :
    lineMomentum R q x L =
      ⟨wα x * (L w).plus + wβ s x * (e * (L w).plus + b * (L u).plus),
        wα x * (L w).minus + wβ s x * (e * (L w).minus + b * (L u).minus),
        (wα x : ℝ) • (L w).perp + (wβ s x : ℝ) • ((e : ℝ) • (L w).perp + (b : ℝ) • (L u).perp)⟩ := by
  rw [lineMomentum_pinned R q h.ne h.all (h.q x), (h.coeff x).1, (h.coeff x).2]
  push_cast
  refine lc_ext' ?_ ?_ ?_ <;> dsimp only
  · ring
  · ring
  · module

/-- **[P4.h12.a3.p.h13]** The regulated coefficients [GE.E21a] along the gluon loop. -/
theorem ltCoeff (h : VRoute R w u b e) (k : Kin nf) (x : Fin 12) :
    GE.ltCoeff (Term.base k R) (Pi.single u 1) x = ((wβ s x * b : ℤ) : ℂ) := by
  rw [ltCoeff_eq_sum _ _ _ rfl]
  refine congrArg (Int.cast : ℤ → ℂ) ?_
  refine (Fintype.sum_eq_add w u h.ne fun i hi => ((h.all i).elim hi.1 hi.2).elim).trans ?_
  change R.loopCoeff x w * (Pi.single u 1 : Fin (vG a f s).g.loops → ℤ) w +
    R.loopCoeff x u * (Pi.single u 1 : Fin (vG a f s).g.loops → ℤ) u = _
  rw [(h.coeff x).2, Pi.single_eq_of_ne h.ne, Pi.single_eq_same, mul_zero, zero_add, mul_one]

set_option maxHeartbeats 1000000 in
/-- **[P4.h12.a3.p.k] The pre-integrand is the kernel** [P4.h12.a3.k.d1] at the target leg `(X, m, k_T)` and `l⁺ = y X`. -/
theorem pre (h : VRoute R w u b e) (hF : PreForm a f s) (K : Kin nf) {ξ : ℝ} (hK : K.pdf = some (ladderParton f a, ξ))
    (hg : K.gaugeParam = 1) (L : FullLoop (vG a f s)) {X y : ℝ} (hX : (L w).plus = X) (hy : e * X + b * (L u).plus = y * X)
    (ρ η : ℝ) (d : ℂ) :
    preIntegrandD (Term.base K R) ⟨Pi.single u 1, L, -ρ ^ 2, true⟩ η d =
      virFac * virKer s X η η (legDens (flowDensity (!a) K.T f) X) y (L w).minus (L w).perp
        (X * (e * (L w).minus + b * (L u).minus)) ((e : ℝ) • (L w).perp + (b : ℝ) • (L u).perp) ρ := by
  have key := fun x => h.lineMom K.q L x
  rw [hX, hy] at key
  have hbb : (b : ℂ) * b = 1 := by rcases h.hb with z | z <;> rw [z] <;> norm_num
  have l0 : lineMomentum R K.q (0 : Fin 12) L = ⟨X, (L w).minus, (L w).perp⟩ := by
    rw [key, show wα 0 = 1 from rfl, show wβ s 0 = 0 by cases s <;> rfl]
    refine lc_ext' ?_ ?_ ?_ <;> simp
  have l1 : lineMomentum R K.q (1 : Fin 12) L = lcNeg ⟨X, (L w).minus, (L w).perp⟩ := by
    rw [key, show wα 1 = -1 from rfl, show wβ s 1 = 0 by cases s <;> rfl]
    refine lc_ext' ?_ ?_ ?_ <;> simp [lcNeg]
  set lm : ℝ := e * (L w).minus + b * (L u).minus with hlm
  set lt : EuclideanSpace ℝ (Fin 2) := (e : ℝ) • (L w).perp + (b : ℝ) • (L u).perp with hlt
  have l2 : (lineMomentum R K.q (es s) L).plus = -(y * X) := by
    rw [key, show wα (es s) = 0 by cases s <;> rfl, show wβ s (es s) = -1 by cases s <;> rfl]
    simp
  have l3 : lineMomentum R K.q (ql s) L = ⟨(1 - y) * X, (L w).minus - lm, (L w).perp - lt⟩ := by
    rw [key, show wα (ql s) = 1 by cases s <;> rfl, show wβ s (ql s) = -1 by cases s <;> rfl]
    refine lc_ext' ?_ ?_ ?_ <;> dsimp only <;> push_cast
    · ring
    · ring
    · module
  have hg8 : wα 8 = 0 ∧ (wβ s 8 = 1 ∨ wβ s 8 = -1) := by cases s <;> exact ⟨rfl, by decide⟩
  have l4 : LC.dot (lineMomentum R K.q (8 : Fin 12) L) (lineMomentum R K.q (8 : Fin 12) L) = 2 * (y * X) * lm - ‖lt‖ ^ 2 := by
    rw [key, hg8.1]
    rcases hg8.2 with z | z <;> rw [z] <;> simp [LC.dot, real_inner_self_eq_norm_sq] <;> ring
  have s8 : sqD (Term.base K R) ⟨Pi.single u 1, L, -ρ ^ 2, true⟩ (8 : Fin 12) =
      ((2 * y * (X * lm) - (‖lt‖ ^ 2 + ρ ^ 2) : ℝ) : ℂ) := by
    unfold sqD
    dsimp only
    rw [propMom_base_eq, l4, h.ltCoeff K]
    have hz : ((wβ s 8 * b : ℤ) : ℂ) ^ 2 = 1 := by
      push_cast
      rcases hg8.2 with z | z <;> rw [z] <;> push_cast <;> linear_combination hbb
    rw [hz]
    push_cast
    ring
  have sq : sqD (Term.base K R) ⟨Pi.single u 1, L, -ρ ^ 2, true⟩ (ql s) =
      ((2 * (1 - y) * (X * (L w).minus - X * lm) - (‖(L w).perp - lt‖ ^ 2 + ρ ^ 2) : ℝ) : ℂ) := by
    unfold sqD
    dsimp only
    rw [propMom_base_eq, l3, h.ltCoeff K, show wβ s (ql s) = -1 by cases s <;> rfl]
    have hz : ((-1 * b : ℤ) : ℂ) ^ 2 = 1 := by push_cast; linear_combination hbb
    rw [hz]
    simp only [LC.dot, real_inner_self_eq_norm_sq]
    push_cast
    ring
  refine (hF K hK hg R ⟨Pi.single u 1, L, -ρ ^ 2, true⟩ rfl η d ((propMom_base_eq K R _ _).trans l0)
    ((propMom_base_eq K R _ _).trans l1)).trans ?_
  unfold virGraphFac
  dsimp only
  rw [s8, sq, propMom_base_eq, propMom_base_eq, l2, l3, eikonalProp_neg]
  unfold virKer virFac legDens
  dsimp only
  push_cast
  ring

end VRoute

end DISFact.WilsonOne
