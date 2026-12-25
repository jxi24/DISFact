import DISFact.Assembly.OrderTwoLadderPdfPre

/-!
# [P4.h11.c2] The value of the PDF ladder on every labelling

The routings of the PDF ladder have the cut Wilson line as one loop (pinned, `ξP⁺`) and a target leg or the
gluon as the other. The value is one explicit integral over the target leg `p` and the Wilson momentum
`k = (ξP⁺, k⁻, k_T)`, with the gluon `l = p − k` on shell; hence it does not depend on the labelling.
-/

namespace DISFact

variable {nf : ℕ}

namespace GE

open MeasureTheory

/-! ### One cut line and a pinned loop -/

/-- **[P4.h11.c2.v1]** An integral over a one-element family of reals. -/
theorem integral_fun_unique_real {ι : Type*} [iU : Unique ι] [iF : Fintype ι] (G : ℝ → ℂ) :
    ∫ b : ι → ℝ, G (b default) = ∫ p, G p := by
  have h : iF = Unique.fintype := Subsingleton.elim _ _
  subst h
  exact (volume_preserving_funUnique ι ℝ).integral_comp' G

variable {Γ : CutGraph nf}

/-- **[P4.h11.c2.v.d1]** Loop momenta with one cut line `B ℓ_w + A ℓ_s` (`A = ±1`): loop `w` at minus
component `m`, loop `s` solved from the on-shell condition in `d` dimensions. -/
noncomputable def pinnedMom (w s : Fin Γ.g.loops) (A B : ℤ) (ρ : ℝ) (ℓ : LoopMomenta Γ) (m : ℝ) :
    FullLoop Γ := fun i =>
  if i = w then ⟨(ℓ w).1, m, (ℓ w).2⟩
  else ⟨(ℓ s).1, A * (LF.onShellMinus (B * (ℓ w).1 + A * (ℓ s).1) ((B : ℝ) • (ℓ w).2 + (A : ℝ) • (ℓ s).2) +
    ρ ^ 2 / (2 * (B * (ℓ w).1 + A * (ℓ s).1)) - B * m), (ℓ s).2⟩

/-- **[P4.h11.c2.v2]** A line without `q` in a graph with two loops. -/
theorem lineMomentum_pinned (R : MomentumRouting Γ) (q : LC) {w s : Fin Γ.g.loops} (ne : w ≠ s)
    (all : ∀ i, i = w ∨ i = s) {x : Fin Γ.g.nH} (hq : R.qCoeff x = 0) (L : FullLoop Γ) :
    lineMomentum R q x L = ⟨R.loopCoeff x w * (L w).plus + R.loopCoeff x s * (L s).plus,
      R.loopCoeff x w * (L w).minus + R.loopCoeff x s * (L s).minus,
      (R.loopCoeff x w : ℝ) • (L w).perp + (R.loopCoeff x s : ℝ) • (L s).perp⟩ := by
  have h1 : ∀ g : Fin Γ.g.loops → ℝ, ∑ i, g i = g w + g s := fun g =>
    Fintype.sum_eq_add w s ne fun i hi => ((all i).elim hi.1 hi.2).elim
  have h2 : ∀ g : Fin Γ.g.loops → EuclideanSpace ℝ (Fin 2), ∑ i, g i = g w + g s := fun g =>
    Fintype.sum_eq_add w s ne fun i hi => ((all i).elim hi.1 hi.2).elim
  simp only [lineMomentum, zlin, lcAdd, lcZsmul, hq, h1, h2, Int.cast_zero, zero_mul, zero_smul,
    add_zero]

/-- **[P4.h11.c2.v3]** With one cut line the solve loop is its only loop that is not pinned. -/
theorem solveLoops_eq_of_pinned (t : Term Γ) {c₀ : Fin Γ.g.nH} {s : Fin Γ.g.loops}
    (hc : cutReps (Γ := Γ) = [c₀]) (hne : t.route.loopCoeff c₀ s ≠ 0)
    (es : eikCoord t.route s = false) (hz : ∀ j, j ≠ s → eikCoord t.route j = true) :
    solveLoops t = [s] := by
  have hj : ∀ j, eikCoord t.route j = false → j = s := fun j h =>
    by_contra fun h' => by rw [hz j h'] at h; exact Bool.noConfusion h
  rw [solveLoops_of_oneCut t hc]
  unfold solveStep
  cases hco : coordLoop t c₀ with
  | some j =>
    have h1 : eikCoord t.route j = false := by
      have := List.find?_some hco
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at this
      exact this.1.2
    simp [hj j h1]
  | none =>
    simp only [List.filterMap_cons, hco, List.filterMap_nil]
    split
    · rename_i j hj'
      have h1 : eikCoord t.route j = false := by
        have := List.find?_some hj'
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at this
        exact this.2
      rw [hj j h1]
      rfl
    · rename_i hnone
      exfalso
      rw [List.find?_eq_none] at hnone
      exact hnone s (List.mem_finRange _) (by simp [hne, es])

set_option maxHeartbeats 800000 in
/-- **[P4.h11.c2.v4] The value [GE.E29] of a base term with one cut line and a pinned loop `w`:** the minus
component of `w` is integrated by Lebesgue, that of `s` is on shell. -/
theorem termEvalDAt_pinned (k : Kin nf) (R : MomentumRouting Γ) {c₀ : Fin Γ.g.nH}
    {w s : Fin Γ.g.loops} (ne : w ≠ s) (all : ∀ i, i = w ∨ i = s) (hc : cutReps (Γ := Γ) = [c₀])
    {A B : ℤ} (hA : A = 1 ∨ A = -1) (hs : R.loopCoeff c₀ s = A) (hw : R.loopCoeff c₀ w = B)
    (hq : R.qCoeff c₀ = 0) (es : eikCoord R s = false) (ew : eikCoord R w = true)
    (dir : Fin Γ.g.loops → ℤ) (hl : (ltCoeff (Term.base k R) dir c₀).re ^ 2 = 1)
    (ρ : ℝ) (ℓ : LoopMomenta Γ) (η : ℝ) (ε : ℂ) :
    termEvalDAt (Term.base k R) true dir (-ρ ^ 2) ℓ η ε =
      ((2 * Real.pi : ℂ) ^ (4 * Γ.g.loops))⁻¹ * (2 * Real.pi : ℂ) ^ (2 * ε) *
        (LF.cutFactor (B * (ℓ w).1 + A * (ℓ s).1) : ℂ) *
        ∫ m : ℝ, preIntegrandD (Term.base k R) ⟨dir, pinnedMom w s A B ρ ℓ m, -ρ ^ 2, true⟩ η
          (4 - 2 * ε) := by
  have hA0 : (A : ℝ) ≠ 0 := by rcases hA with h | h <;> rw [h] <;> norm_num
  have hAA : (A : ℝ) * A = 1 := by rcases hA with h | h <;> rw [h] <;> norm_num
  have hsol : solveLoops (Term.base k R) = [s] :=
    solveLoops_eq_of_pinned _ hc (by change R.loopCoeff c₀ s ≠ 0; rw [hs]; rcases hA with h | h <;>
      rw [h] <;> decide) es fun j hj => by rw [(all j).resolve_right hj]; exact ew
  have hcs : cutLoop (Term.base k R) s = true := by simp [cutLoop, hsol]
  have hcw : cutLoop (Term.base k R) w = false := by simp [cutLoop, hsol, ne]
  letI : Unique (Fin (cutReps (Γ := Γ)).length) :=
    { default := ⟨0, by simp [hc]⟩
      uniq := fun i => Fin.ext (cutIdx_val_eq_zero c₀ hc i) }
  letI : Unique (FreeLoop (Term.base k R)) :=
    { default := ⟨w, hcw⟩
      uniq := fun i => Subtype.ext ((all i.1).resolve_right fun h => by
        have := i.2; rw [h, hcs] at this; exact Bool.noConfusion this) }
  have hv : ∀ j, virtFree (Term.base k R) j = false := fun j => by
    rw [Unique.eq_default j]
    change (!tgtLoop _ w && !eikCoord R w) = false
    rw [ew, Bool.not_true, Bool.and_false]
  have hmat : ∀ i i', cutMat (Term.base k R) i i' = (A : ℝ) := by
    intro i i'
    have h0 := cutIdx_val_eq_zero c₀ hc i'
    simp only [cutMat, hsol, h0, cutReps_get_of_oneCut c₀ hc i]
    exact congrArg (Int.cast : ℤ → ℝ) hs
  have hmom : ∀ L : FullLoop Γ, lineMomentum R k.q c₀ L = ⟨B * (L w).plus + A * (L s).plus,
      B * (L w).minus + A * (L s).minus, (B : ℝ) • (L w).perp + (A : ℝ) • (L s).perp⟩ := fun L => by
    rw [lineMomentum_pinned R k.q ne all hq L, hs, hw]
  have hJ : cutJac (Term.base k R) ℓ = LF.cutFactor (B * (ℓ w).1 + A * (ℓ s).1) := by
    have hh : hardCutOf (Term.base k R) = none := rfl
    rw [cutJac, hh, Matrix.det_unique, hmat, Fintype.prod_subsingleton _ default,
      cutTerm_of_subsingleton]
    simp only [reduceCtorEq, ite_false, cutReps_get_of_oneCut c₀ hc]
    rw [show (lineMomentum (Term.base k R).route (Term.base k R).kin.q c₀ (fullOf ℓ 0)).plus =
      B * (ℓ w).1 + A * (ℓ s).1 from congrArg LC.plus (hmom _)]
    rcases hA with h | h <;> simp [h]
  have hasm : ∀ m : FreeLoop (Term.base k R) → ℝ,
      assembleD (Term.base k R) dir (-ρ ^ 2) ℓ m = pinnedMom w s A B ρ ℓ (m default) := by
    intro m
    have hi : (solveLoops (Term.base k R)).idxOf s < (cutReps (Γ := Γ)).length := by simp [hsol, hc]
    have fw : freePart (Term.base k R) ℓ m w = ⟨(ℓ w).1, m default, (ℓ w).2⟩ := by
      unfold freePart
      rw [dif_neg (by rw [hcw]; exact Bool.false_ne_true)]
      rfl
    have fs : freePart (Term.base k R) ℓ m s = ⟨(ℓ s).1, 0, (ℓ s).2⟩ := by
      unfold freePart
      rw [dif_pos hcs]
    funext i
    rcases all i with rfl | rfl
    · unfold assembleD pinnedMom
      rw [dif_neg (by rw [hcw]; exact Bool.false_ne_true), if_pos rfl]
      rfl
    · unfold assembleD pinnedMom
      rw [dif_pos hcs, dif_pos hi, if_neg ne.symm]
      congr 1
      unfold cutSolve
      rw [inv_mulVec_of_subsingleton _ _ (by rw [hmat]; exact hA0), hmat,
        cutReps_get_of_oneCut c₀ hc, cutTerm_of_subsingleton]
      unfold cutTarget
      dsimp only
      rw [show lineMomentum (Term.base k R).route (Term.base k R).kin.q c₀
        (freePart (Term.base k R) ℓ m) = _ from hmom _, fw, fs, hl]
      dsimp only
      rw [div_eq_iff hA0]
      linear_combination -(LF.onShellMinus (B * (ℓ w).1 + A * (ℓ i).1)
        ((B : ℝ) • (ℓ w).2 + (A : ℝ) • (ℓ i).2) + ρ ^ 2 / (2 * (B * (ℓ w).1 + A * (ℓ i).1)) -
          B * m default) * hAA
  rw [termEvalDAt_of_virtFree _ _ _ _ _ _ _ hv, hJ]
  simp only [hardMap_of_none (Term.base k R) rfl, ite_true, Complex.ofReal_one, one_mul, hasm]
  refine congrArg _ ?_
  exact integral_fun_unique_real (ι := FreeLoop (Term.base k R)) fun m =>
    preIntegrandD (Term.base k R) ⟨dir, pinnedMom w s A B ρ ℓ m, -ρ ^ 2, true⟩ η (4 - 2 * ε)

end GE

namespace OrderTwo

open CutGraph GE CtGraphs MeasureTheory

variable {f : Fin nf} {anti : Bool}

/-! ### Routings -/

/-- **[P4.h11.c2.r1]** Every conserved flow on the PDF ladder is fixed by its values on the target leg `0`
and on the gluon `8`, as for the DIS ladder [P4.h11.c1.r1]. -/
theorem pdf_flow (R : MomentumRouting (pdfLit f anti)) (h : Fin 12) (i : Fin (pdfLit f anti).g.loops) :
    R.loopCoeff h i = (ladderFrame f anti).α h * R.loopCoeff (0 : Fin 12) i +
      (ladderFrame f anti).β h * R.loopCoeff (8 : Fin 12) i :=
  (ladderFrame f anti).eq (fun h => R.loopCoeff h i)
    ⟨fun h => (R.conserved i).pair h, fun v => (R.conserved i).cons v⟩ h

/-- **[P4.h11.c2.r2]** The routings of the PDF ladder: loop `w` is the cut Wilson line, loop `s` a target leg
(`b = 0`) or the gluon (`b = 1`), up to the sign `a`. -/
structure PdfRoute (R : MomentumRouting (pdfLit f anti)) (w s : Fin (pdfLit f anti).g.loops)
    (a b : ℤ) : Prop where
  ne : w ≠ s
  all : ∀ i, i = w ∨ i = s
  ha : a = 1 ∨ a = -1
  hb : b = 0 ∨ b = 1
  pw : R.loopCoeff (0 : Fin 12) w = b
  ps : R.loopCoeff (0 : Fin 12) s = a
  gw : R.loopCoeff (8 : Fin 12) w = b - 1
  gs : R.loopCoeff (8 : Fin 12) s = a
  q : ∀ h, R.qCoeff h = 0
  co : R.coord w = (2 : Fin 12)
  ew : eikCoord R w = true
  es : eikCoord R s = false

/-- **[P4.h11.c2.r3]** The Wilson ends of the PDF ladder. -/
theorem pdf_eikonal (e : Fin 12) (h : (Canon.isCut (pdfLit f anti) e &&
    (pdfLit f anti).g.field e == .eikonal) = true) : e = 2 ∨ e = 5 := by
  revert h
  cases anti <;> fin_cases e <;> simp (config := {decide := true}) [Canon.isCut, FieldKind.dual]

/-- **[P4.h11.c2.r4]** Every routing with the cut Wilson line as a loop and without `q` is of the form
[P4.h11.c2.r2]. -/
theorem exists_pdfRoute {R : MomentumRouting (pdfLit f anti)} {w : Fin (pdfLit f anti).g.loops}
    (hw : R.coord w = (2 : Fin 12)) (hq : ∀ h, R.qCoeff h = 0) : ∃ s a b, PdfRoute R w s a b := by
  obtain ⟨s, hne, hall⟩ : ∃ s, w ≠ s ∧ ∀ i, i = w ∨ i = s := by
    obtain ⟨i0, i1, h01, ha⟩ := exists_two (ladderRep_loops (f := f) (anti := anti))
    rcases ha w with rfl | rfl
    · exact ⟨i1, h01, ha⟩
    · exact ⟨i0, h01.symm, fun i => (ha i).symm⟩
  have h2 : ∀ i, R.loopCoeff (2 : Fin 12) i = Pi.single (M := fun _ => ℤ) w 1 i := fun i => by
    rw [← hw]; exact congrFun (R.coord_loop w) i
  have hs : ∀ i, R.loopCoeff (R.coord s) i = Pi.single (M := fun _ => ℤ) s 1 i := fun i =>
    congrFun (R.coord_loop s) i
  have f2 : ∀ i, R.loopCoeff (2 : Fin 12) i =
      1 * R.loopCoeff (0 : Fin 12) i + -1 * R.loopCoeff (8 : Fin 12) i := fun i => pdf_flow R 2 i
  have h2w : R.loopCoeff (2 : Fin 12) w = 1 := by rw [h2]; exact Pi.single_eq_same ..
  have h2s : R.loopCoeff (2 : Fin 12) s = 0 := by rw [h2]; exact Pi.single_eq_of_ne hne.symm _
  have f2w := f2 w
  have f2s := f2 s
  have es : eikCoord R s = false := by
    rw [Bool.eq_false_iff]
    intro h
    rcases pdf_eikonal (R.coord s) h with h | h
    · have := hs s
      rw [h, h2s] at this
      simp at this
    · have h5 : R.loopCoeff (5 : Fin 12) s = -1 * R.loopCoeff (0 : Fin 12) s +
        1 * R.loopCoeff (8 : Fin 12) s := pdf_flow R 5 s
      have := hs s
      rw [h, h5, Pi.single_eq_same] at this
      omega
  have ew : eikCoord R w = true := by
    unfold eikCoord
    rw [hw]
    cases anti <;> rfl
  have ht : ∀ e : Fin 12,
      ((![1, -1, 1, -1, 1, -1, 1, -1, 0, 1, -1, 0] : Fin 12 → ℤ) e = 1 ∧
        (![0, 0, -1, 1, -1, 1, -1, 0, 1, 0, 1, -1] : Fin 12 → ℤ) e = 0) ∨
      ((![1, -1, 1, -1, 1, -1, 1, -1, 0, 1, -1, 0] : Fin 12 → ℤ) e = -1 ∧
        (![0, 0, -1, 1, -1, 1, -1, 0, 1, 0, 1, -1] : Fin 12 → ℤ) e = 0) ∨
      ((![1, -1, 1, -1, 1, -1, 1, -1, 0, 1, -1, 0] : Fin 12 → ℤ) e = 0 ∧
        (![0, 0, -1, 1, -1, 1, -1, 0, 1, 0, 1, -1] : Fin 12 → ℤ) e = 1) ∨
      ((![1, -1, 1, -1, 1, -1, 1, -1, 0, 1, -1, 0] : Fin 12 → ℤ) e = 0 ∧
        (![0, 0, -1, 1, -1, 1, -1, 0, 1, 0, 1, -1] : Fin 12 → ℤ) e = -1) ∨
      ((![1, -1, 1, -1, 1, -1, 1, -1, 0, 1, -1, 0] : Fin 12 → ℤ) e = 1 ∧
        (![0, 0, -1, 1, -1, 1, -1, 0, 1, 0, 1, -1] : Fin 12 → ℤ) e = -1) ∨
      ((![1, -1, 1, -1, 1, -1, 1, -1, 0, 1, -1, 0] : Fin 12 → ℤ) e = -1 ∧
        (![0, 0, -1, 1, -1, 1, -1, 0, 1, 0, 1, -1] : Fin 12 → ℤ) e = 1) := by decide
  have hss : (![1, -1, 1, -1, 1, -1, 1, -1, 0, 1, -1, 0] : Fin 12 → ℤ) (R.coord s) *
      R.loopCoeff (0 : Fin 12) s + (![0, 0, -1, 1, -1, 1, -1, 0, 1, 0, 1, -1] : Fin 12 → ℤ)
        (R.coord s) * R.loopCoeff (8 : Fin 12) s = 1 :=
    ((pdf_flow R (R.coord s) s).symm.trans (hs s)).trans (Pi.single_eq_same ..)
  have hsw : (![1, -1, 1, -1, 1, -1, 1, -1, 0, 1, -1, 0] : Fin 12 → ℤ) (R.coord s) *
      R.loopCoeff (0 : Fin 12) w + (![0, 0, -1, 1, -1, 1, -1, 0, 1, 0, 1, -1] : Fin 12 → ℤ)
        (R.coord s) * R.loopCoeff (8 : Fin 12) w = 0 :=
    ((pdf_flow R (R.coord s) w).symm.trans (hs w)).trans (Pi.single_eq_of_ne hne _)
  refine ⟨s, R.loopCoeff (0 : Fin 12) s, R.loopCoeff (0 : Fin 12) w, hne, hall, ?_, ?_, rfl, rfl,
    by omega, by omega, hq, hw, ew, es⟩ <;>
  · rcases ht (R.coord s) with ⟨x, y⟩ | ⟨x, y⟩ | ⟨x, y⟩ | ⟨x, y⟩ | ⟨x, y⟩ | ⟨x, y⟩ <;>
      rw [x, y] at hss hsw <;> omega

/-- **[P4.h11.c2.r5]** The candidate directions [GE.E27d] with two loops and one target condition. -/
theorem hardDirs_two_rel {n : ℕ} (hn : n = 2) {w s : Fin n} (hne : w ≠ s) {a b : ℤ}
    (ha : a = 1 ∨ a = -1) (hb : b = 0 ∨ b = 1) (p : (Fin n → ℤ) → Bool)
    (hp : ∀ c, p c = decide (b * c w + a * c s = 0)) :
    ∃ c : Fin n → ℤ, ((List.finRange n).map (fun j => (Pi.single j 1 : Fin n → ℤ)) ++
      (List.finRange n).flatMap fun j => ((List.finRange n).filter fun k => decide (j < k)).flatMap
        fun k => [Pi.single j 1 - Pi.single k 1, Pi.single j 1 + Pi.single k 1]).filter p = [c] ∧
      (c w = 1 ∨ c w = -1) ∧ c s = -(a * b) * c w := by
  subst hn
  obtain rfl : p = fun c => decide (b * c w + a * c s = 0) := funext hp
  have key : ∀ k j : Fin 2, k ≠ j → (k = 0 ∧ j = 1) ∨ (k = 1 ∧ j = 0) := by decide
  rcases key w s hne with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases ha with rfl | rfl <;>
    rcases hb with rfl | rfl <;> first
      | exact ⟨Pi.single 0 1, by decide, by decide, by decide⟩
      | exact ⟨Pi.single 1 1, by decide, by decide, by decide⟩
      | exact ⟨Pi.single 0 1 - Pi.single 1 1, by decide, by decide, by decide⟩
      | exact ⟨Pi.single 0 1 + Pi.single 1 1, by decide, by decide, by decide⟩

namespace PdfRoute

variable {R : MomentumRouting (pdfLit f anti)} {w s : Fin (pdfLit f anti).g.loops} {a b : ℤ}

/-- **[P4.h11.c2.r6]** The coefficients of a line on the two loops. -/
theorem coeff (h : PdfRoute R w s a b) (x : Fin 12) :
    R.loopCoeff x w = (ladderFrame f anti).α x * b + (ladderFrame f anti).β x * (b - 1) ∧
      R.loopCoeff x s = (ladderFrame f anti).α x * a + (ladderFrame f anti).β x * a :=
  ⟨by rw [pdf_flow R x w, h.pw, h.gw], by rw [pdf_flow R x s, h.ps, h.gs]⟩

/-- **[P4.h11.c2.r7]** The hard loop [GE.E27g] is the Wilson loop, along a direction without target legs. -/
theorem hardShape (h : PdfRoute R w s a b) : ∃ c, GE.hardShape R = .one w c ∧
    (c w = 1 ∨ c w = -1) ∧ c s = -(a * b) * c w := by
  have hT : ∀ c, annihTarget R c = decide (b * c w + a * c s = 0) := by
    intro c
    have hsum : ∀ e : Fin 12, (∑ i, R.loopCoeff e i * c i) = R.loopCoeff e w * c w +
        R.loopCoeff e s * c s := fun e =>
      Fintype.sum_eq_add w s h.ne fun i hi => ((h.all i).elim hi.1 hi.2).elim
    rw [Bool.eq_iff_iff, decide_eq_true_eq]
    unfold annihTarget
    rw [List.all_eq_true]
    constructor
    · intro H
      have h0 := H (0 : Fin 12) (List.mem_finRange _)
      rw [show ((pdfLit f anti).g.kind ((pdfLit f anti).g.vtx (0 : Fin 12)) != .target) = false
        from rfl, Bool.false_or, beq_iff_eq, hsum, h.pw, h.ps] at h0
      exact h0
    · intro hc e _
      change Fin 12 at e
      by_cases he : e = 0 ∨ e = 1
      · refine Bool.or_eq_true_iff.2 (.inr ?_)
        rw [beq_iff_eq, hsum]
        rcases he with rfl | rfl
        · rw [h.pw, h.ps]; exact hc
        · have h1 := h.coeff 1
          have e1 : R.loopCoeff (1 : Fin 12) w = -1 * b + 0 * (b - 1) := h1.1
          have e2 : R.loopCoeff (1 : Fin 12) s = -1 * a + 0 * a := h1.2
          rw [e1, e2]
          linear_combination -hc
      · refine Bool.or_eq_true_iff.2 (.inl ?_)
        fin_cases e <;> first | exact absurd (.inl rfl) he | exact absurd (.inr rfl) he | rfl
  obtain ⟨c, hd, h2, h3⟩ : ∃ c : Fin (pdfLit f anti).g.loops → ℤ, hardDirs R = [c] ∧
      (c w = 1 ∨ c w = -1) ∧ c s = -(a * b) * c w :=
    hardDirs_two_rel (n := (pdfLit f anti).g.loops) (ladderRep_loops (f := f) (anti := anti)) h.ne
      h.ha h.hb _ hT
  refine ⟨c, ?_, h2, h3⟩
  have ht : tgtCarriesLoop R = true := by
    unfold tgtCarriesLoop
    refine List.any_eq_true.2 ⟨(0 : Fin 12), List.mem_finRange _, ?_⟩
    refine (Bool.and_eq_true _ _).mpr ⟨rfl, List.any_eq_true.2 ⟨s, List.mem_finRange _, ?_⟩⟩
    rw [bne_iff_ne, h.ps]
    rcases h.ha with a | a <;> rw [a] <;> decide
  have hf : (List.finRange (pdfLit f anti).g.loops).find?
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

/-- **[P4.h11.c2.r8]** The PDF ladder has no on-shell self-energy insertion [GE.E27b]. -/
theorem onShell (h : PdfRoute R w s a b) (k : Kin nf) : onShellInsertion (Term.base k R) = false := by
  rw [Bool.eq_false_iff]
  intro H
  unfold onShellInsertion at H
  simp only [List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true, Bool.or_eq_true,
    List.all_eq_true, true_implies] at H
  obtain ⟨e, ⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, e', ⟨c5, c6⟩, hs⟩ := H
  have hu : ∀ e : Fin 12, (!Canon.isCut (pdfLit f anti) e) = true →
      ((pdfLit f anti).g.kind ((pdfLit f anti).g.vtx e) != .target) = true →
      ((pdfLit f anti).g.kind ((pdfLit f anti).g.vtx ((pdfLit f anti).g.pair e)) != .target) = true →
      ((pdfLit f anti).g.field e != .eikonal) = true →
      (ladderFrame f anti).α e + (ladderFrame f anti).β e = 0 := by
    intro e
    unfold ladderFrame
    cases anti <;> fin_cases e <;> simp (config := {decide := true}) [Canon.isCut, FieldKind.dual]
  have hc : ∀ e : Fin 12, Canon.isCut (pdfLit f anti) e = true →
      ((pdfLit f anti).g.field e != .eikonal) = true →
      ((ladderFrame f anti).α e = 0 ∧ ((ladderFrame f anti).β e = 1 ∨ (ladderFrame f anti).β e = -1)) := by
    intro e
    unfold ladderFrame
    cases anti <;> fin_cases e <;> simp (config := {decide := true}) [Canon.isCut, FieldKind.dual]
  have h1 : R.loopCoeff e s = 0 := by
    rw [(h.coeff e).2, ← add_mul, hu e c1 c2 c3 c4, zero_mul]
  have h2 : R.loopCoeff e' s ≠ 0 := by
    obtain ⟨x, y⟩ := hc e' c5 c6
    rw [(h.coeff e').2, x]
    rcases y with y | y <;> rcases h.ha with z | z <;> rw [y, z] <;> decide
  rcases hs with ⟨hl, -⟩ | ⟨hl, -⟩
  · have hl := beq_iff_eq.1 (hl s)
    exact h2 (hl.symm.trans h1)
  · have hl := beq_iff_eq.1 (hl s)
    have hpl : R.loopCoeff ((pdfLit f anti).g.pair e') s = -R.loopCoeff e' s :=
      congrFun (R.pair_loop e') s
    have h3 : R.loopCoeff e s = -R.loopCoeff e' s := hl.trans hpl
    exact h2 (by omega)

/-- **[P4.h11.c2.r9]** The regulated coefficients [GE.E21a] along the hard direction. -/
theorem ltCoeff (h : PdfRoute R w s a b) (k : Kin nf) {c : Fin (pdfLit f anti).g.loops → ℤ}
    (hc : c s = -(a * b) * c w) (x : Fin 12) :
    GE.ltCoeff (Term.base k R) c x = ((-(c w) * (ladderFrame f anti).β x : ℤ) : ℂ) := by
  rw [ltCoeff_eq_sum _ _ _ rfl]
  refine congrArg (Int.cast : ℤ → ℂ) ?_
  refine (Fintype.sum_eq_add w s h.ne fun i hi => ((h.all i).elim hi.1 hi.2).elim).trans ?_
  change R.loopCoeff x w * c w + R.loopCoeff x s * c s = _
  rw [(h.coeff x).1, (h.coeff x).2, hc]
  rcases h.ha with z | z <;> rw [z] <;> ring

/-- **[P4.h11.c2.r10]** The pinned plus component [GE.E31] of the two loops. -/
theorem pin (h : PdfRoute R w s a b) (k : Kin nf) {par : Parton nf} {ξ : ℝ}
    (hk : k.pdf = some (par, ξ)) :
    pinPlus (Term.base k R) w = some (ξ * k.T.Pplus) ∧ pinPlus (Term.base k R) s = none := by
  have hk' : (Term.base k R).kin.pdf = some (par, ξ) := hk
  constructor
  · unfold pinPlus
    rw [hk']
    dsimp only
    rw [if_pos (show eikCoord (Term.base k R).route w = true from h.ew),
      show (Term.base k R).route.coord w = (2 : Fin 12) from h.co,
      show (Term.base k R).route.qCoeff (2 : Fin 12) = 0 from h.q _,
      if_pos (show (pdfLit f anti).side ((pdfLit f anti).g.vtx (2 : Fin 12)) = true from rfl)]
    simp only [Int.cast_zero, zero_mul, sub_zero]
    rfl
  · unfold pinPlus
    rw [hk']
    dsimp only
    rw [if_neg (show ¬ eikCoord (Term.base k R).route s = true by
      rw [show eikCoord (Term.base k R).route s = false from h.es]; exact Bool.false_ne_true)]

end PdfRoute

/-! ### The closed form -/

/-- **[P4.h11.c2.d3]** Minus component of the gluon `l = p − k` on shell, `l_reg² = −ρ²`. -/
noncomputable def pdfGluonMinus (X : ℝ) (P : LF.Momentum) (v : EuclideanSpace ℝ (Fin 2)) (ρ : ℝ) : ℝ :=
  LF.onShellMinus (P.1 - X) (P.2 - v) + ρ ^ 2 / (2 * (P.1 - X))

/-- **[P4.h11.c2.d4]** Loop momenta at the target leg `p = (P⁺, k⁻ + l⁻, P_T)` and the Wilson momentum
`k = (X, m, v)`. -/
noncomputable def pdfMom (w : Fin (pdfLit f anti).g.loops) (a b : ℤ) (X : ℝ) (P : LF.Momentum)
    (v : EuclideanSpace ℝ (Fin 2)) (ρ m : ℝ) : FullLoop (pdfLit f anti) := fun i =>
  if i = w then ⟨X, m, v⟩
  else ⟨a * (P.1 - b * X), a * (pdfGluonMinus X P v ρ - (b - 1) * m), (a : ℝ) • (P.2 - (b : ℝ) • v)⟩

/-- **[P4.h11.c2.v5]** The line momenta at [P4.h11.c2.d4] do not depend on the routing. -/
theorem PdfRoute.lineMom {R : MomentumRouting (pdfLit f anti)} {w s : Fin (pdfLit f anti).g.loops}
    {a b : ℤ} (h : PdfRoute R w s a b) (q : LC) (X : ℝ) (P : LF.Momentum)
    (v : EuclideanSpace ℝ (Fin 2)) (ρ m : ℝ) (x : Fin 12) :
    lineMomentum R q x (pdfMom w a b X P v ρ m) =
      ⟨(ladderFrame f anti).α x * P.1 + (ladderFrame f anti).β x * (P.1 - X),
        (ladderFrame f anti).α x * (m + pdfGluonMinus X P v ρ) +
          (ladderFrame f anti).β x * pdfGluonMinus X P v ρ,
        ((ladderFrame f anti).α x : ℝ) • P.2 + ((ladderFrame f anti).β x : ℝ) • (P.2 - v)⟩ := by
  have haa : (a : ℝ) * a = 1 := by rcases h.ha with z | z <;> rw [z] <;> norm_num
  have hw : pdfMom w a b X P v ρ m w = ⟨X, m, v⟩ := if_pos rfl
  have hs : pdfMom w a b X P v ρ m s = ⟨a * (P.1 - b * X), a * (pdfGluonMinus X P v ρ - (b - 1) * m),
      (a : ℝ) • (P.2 - (b : ℝ) • v)⟩ := if_neg h.ne.symm
  rw [lineMomentum_pinned R q h.ne h.all (h.q x), hw, hs, (h.coeff x).1, (h.coeff x).2]
  push_cast
  refine lc_ext' ?_ ?_ ?_ <;> dsimp only
  · linear_combination (((ladderFrame f anti).α x : ℝ) + (ladderFrame f anti).β x) * (P.1 - b * X) * haa
  · linear_combination (((ladderFrame f anti).α x : ℝ) + (ladderFrame f anti).β x) *
      (pdfGluonMinus X P v ρ - (b - 1) * m) * haa
  · rw [smul_smul, add_mul, mul_assoc, haa, mul_assoc, haa]
    module

/-- **[P4.h11.c2.d5]** The integrand of the PDF ladder at the target leg `P = (p⁺, p_T)` and the Wilson
transverse momentum `v`; the Wilson `k⁻` is integrated. -/
noncomputable def pdfInt (K : Kin nf) (X : ℝ) (R : MomentumRouting (pdfLit f anti))
    (w : Fin (pdfLit f anti).g.loops) (a b : ℤ) (c : Fin (pdfLit f anti).g.loops → ℤ) (η : ℝ) (ε : ℂ)
    (P : LF.Momentum) (v : EuclideanSpace ℝ (Fin 2)) (ρ : ℝ) : ℂ :=
  ((2 * Real.pi : ℂ) ^ (4 * (pdfLit f anti).g.loops))⁻¹ * (2 * Real.pi : ℂ) ^ (2 * ε) *
    (LF.cutFactor (P.1 - X) : ℂ) *
    ∫ m : ℝ, preIntegrandD (Term.base K R) ⟨c, pdfMom w a b X P v ρ m, -ρ ^ 2, true⟩ η (4 - 2 * ε)

/-- **[P4.h11.c2.v6] The integrand does not depend on the routing.** -/
theorem pdfInt_eq (K : Kin nf) {ξ : ℝ} (hK : K.pdf = some (ladderParton f anti, ξ)) (X : ℝ)
    {R R₂ : MomentumRouting (pdfLit f anti)} {w s w₂ s₂ : Fin (pdfLit f anti).g.loops}
    {a b a₂ b₂ : ℤ} (h : PdfRoute R w s a b) (h₂ : PdfRoute R₂ w₂ s₂ a₂ b₂)
    {c c₂ : Fin (pdfLit f anti).g.loops → ℤ} (hc : c w = 1 ∨ c w = -1) (hcs : c s = -(a * b) * c w)
    (hc₂ : c₂ w₂ = 1 ∨ c₂ w₂ = -1) (hcs₂ : c₂ s₂ = -(a₂ * b₂) * c₂ w₂) :
    pdfInt K X R w a b c = pdfInt K X R₂ w₂ a₂ b₂ c₂ := by
  funext η ε P v ρ
  unfold pdfInt
  refine congrArg _ (congrArg _ (funext fun m => ?_))
  refine pdfLadder_pre_congr K hK R R₂ c c₂ _ _ _
    (fun x => (h.lineMom K.q X P v ρ m x).trans (h₂.lineMom K.q X P v ρ m x).symm) ?_ η _
  have e1 := h.ltCoeff K hcs
  have e2 := h₂.ltCoeff K hcs₂
  rcases hc with z | z <;> rcases hc₂ with z₂ | z₂
  · exact .inl fun x => by rw [e1, e2, z, z₂]
  · exact .inr fun x => by rw [e1, e2, z, z₂]; push_cast; ring
  · exact .inr fun x => by rw [e1, e2, z, z₂]; push_cast; ring
  · exact .inl fun x => by rw [e1, e2, z, z₂]

/-- **[P4.h11.c2.d6]** The integral of the PDF ladder over `p` and `k`. -/
noncomputable def pdfValue (D : DimReg) (K : Kin nf) (X : ℝ) (R : MomentumRouting (pdfLit f anti))
    (w : Fin (pdfLit f anti).g.loops) (a b : ℤ) (c : Fin (pdfLit f anti).g.loops → ℤ) (η : ℝ) (ε : ℂ) :
    ℂ :=
  ∫ P : LF.Momentum, D.integral (FR.transverseDim ε) 2 fun v ρ => pdfInt K X R w a b c η ε P v ρ

variable {σV : Equiv.Perm (Fin (pdfLit f anti).g.nV)} {σH : Equiv.Perm (Fin (pdfLit f anti).g.nH)}

/-- **[P4.h11.c2.v7]** The cut line of the PDF ladder: the gluon. -/
theorem pdf_cutReps : cutReps (Γ := pdfLit f anti) = [(8 : Fin 12)] := by
  have h : ∀ e : Fin 12, (Canon.isCut (pdfLit f anti) e &&
      (pdfLit f anti).side ((pdfLit f anti).g.vtx e) && (pdfLit f anti).g.field e != .eikonal)
        = decide (e = 8) := by
    intro e
    cases anti <;> fin_cases e <;> rfl
  change ((List.finRange 12).filter fun e : Fin 12 => _) = _
  rw [List.filter_congr fun e _ => h e]
  decide

set_option maxHeartbeats 800000 in
/-- **[P4.h11.c2.v8]** The hard loop's value [GE.E29n] on a labelling. -/
theorem pdf_hardValueOne (D : DimReg) (K : Kin nf) {ξ : ℝ}
    (hK : K.pdf = some (ladderParton f anti, ξ))
    (R' : MomentumRouting ((pdfLit f anti).relabel σV σH)) {w s : Fin (pdfLit f anti).g.loops}
    {a b : ℤ} (h : PdfRoute R'.unrelabel w s a b) {c : Fin (pdfLit f anti).g.loops → ℤ}
    (hc : c w = 1 ∨ c w = -1) (hcs : c s = -(a * b) * c w)
    (bf : {i : Fin (pdfLit f anti).g.loops // i ≠ w} → LF.Momentum) (η : ℝ) (ε : ℂ) :
    hardValueOne D (Term.base K R') w c bf η ε =
      D.integral (FR.transverseDim ε) 2 fun v ρ =>
        pdfInt K (ξ * K.T.Pplus) R'.unrelabel w a b c η ε ((a : ℝ) • bf ⟨s, h.ne.symm⟩) v ρ := by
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
  have hl : (GE.ltCoeff (Term.base K R') c (σH (8 : Fin 12))).re ^ 2 = 1 := by
    have h1 : GE.ltCoeff (Term.base K R') c (σH (8 : Fin 12)) = ((-(c w) * 1 : ℤ) : ℂ) :=
      h.ltCoeff K hcs 8
    rw [h1, Complex.intCast_re]
    rcases hc with z | z <;> rw [z] <;> norm_num
  have hw : withHardDir (Γ := (pdfLit f anti).relabel σV σH) w c bf X v w = (X, v) := dif_pos rfl
  have hs : withHardDir (Γ := (pdfLit f anti).relabel σV σH) w c bf X v s =
      (p.1 + ((-(a * b) : ℤ) : ℝ) * X, p.2 + ((-(a * b) : ℤ) : ℝ) • v) := by
    refine (dif_neg h.ne.symm).trans ?_
    rw [show c w * c s = -(a * b) by rw [hcs]; linear_combination -(a * b) * hcc]
    rfl
  refine (termEvalDAt_pinned (Γ := (pdfLit f anti).relabel σV σH) K R' h.ne h.all
    (cutReps_relabel_singleton (σV := σV) (σH := σH) pdf_cutReps) h.ha h.gs h.gw (h.q (8 : Fin 12))
    ((eikCoord_unrelabel R' s).trans h.es) ((eikCoord_unrelabel R' w).trans h.ew) c hl ρ _ η ε).trans ?_
  have hplus : ((b - 1 : ℤ) : ℝ) * X + a * (p.1 + ((-(a * b) : ℤ) : ℝ) * X) = a * p.1 - X := by
    push_cast
    linear_combination -(b * X) * haa
  have hperp : ((b - 1 : ℤ) : ℝ) • v + (a : ℝ) • (p.2 + ((-(a * b) : ℤ) : ℝ) • v) =
      (a : ℝ) • p.2 - v := by
    push_cast
    rw [smul_add, smul_smul, show (a : ℝ) * -(a * b) = -b by linear_combination -b * haa]
    module
  have hL : ∀ m : ℝ, pinnedMom (Γ := (pdfLit f anti).relabel σV σH) w s a (b - 1) ρ
      (withHardDir (Γ := (pdfLit f anti).relabel σV σH) w c bf X v) m =
        pdfMom (f := f) (anti := anti) w a b X ((a : ℝ) • p) v ρ m := by
    intro m
    have e1 : pinnedMom (Γ := (pdfLit f anti).relabel σV σH) w s a (b - 1) ρ
        (withHardDir (Γ := (pdfLit f anti).relabel σV σH) w c bf X v) m w =
          ⟨(withHardDir (Γ := (pdfLit f anti).relabel σV σH) w c bf X v w).1, m,
            (withHardDir (Γ := (pdfLit f anti).relabel σV σH) w c bf X v w).2⟩ := if_pos rfl
    have e2 := show pinnedMom (Γ := (pdfLit f anti).relabel σV σH) w s a (b - 1) ρ
        (withHardDir (Γ := (pdfLit f anti).relabel σV σH) w c bf X v) m s = _ from if_neg h.ne.symm
    have g1 : pdfMom (f := f) (anti := anti) w a b X ((a : ℝ) • p) v ρ m w = ⟨X, m, v⟩ := if_pos rfl
    have g2 := show pdfMom (f := f) (anti := anti) w a b X ((a : ℝ) • p) v ρ m s = _ from
      if_neg h.ne.symm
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
      · change p.1 + _ = a * (a * p.1 - b * X)
        push_cast
        linear_combination -p.1 * haa
      · unfold pdfGluonMinus
        push_cast
        rfl
      · change p.2 + _ = (a : ℝ) • ((a : ℝ) • p.2 - (b : ℝ) • v)
        rw [smul_sub, smul_smul, haa, smul_smul]
        push_cast
        module
  unfold pdfInt
  rw [hw, hs]
  dsimp only
  rw [hplus]
  refine congrArg _ (congrArg _ (funext fun m => ?_))
  refine (pdfLadder_pre_unrelabel K hK R' _ rfl η _).trans ?_
  exact congrArg (fun L : FullLoop (pdfLit f anti) => preIntegrandD (Term.base K R'.unrelabel)
    ⟨c, L, -ρ ^ 2, true⟩ η (4 - 2 * ε)) (hL m)

/-- **[P4.h11.c2.v9a]** With two loops and `w` pinned, the outer integral is over one momentum. -/
theorem integral_pinned_loop {Γ : CutGraph nf} (t : Term Γ) {w s : Fin Γ.g.loops} (ne : w ≠ s)
    (all : ∀ i, i = w ∨ i = s) (hs : pinPlus t s = none)
    (F : ({i // i ≠ w} → LF.Momentum) → ℂ) (G : LF.Momentum → ℂ)
    (hFG : ∀ b, F b = G (b ⟨s, ne.symm⟩)) :
    ∫ b, F b ∂pinMeasure (fun i : {i // i ≠ w} => pinPlus t i.1) = ∫ p, G p := by
  rw [pinMeasure_of_none (fun i : {i // i ≠ w} => pinPlus t i.1) fun i => by
    rw [(all i.1).resolve_left i.2]; exact hs]
  letI : Unique {i // i ≠ w} :=
    ⟨⟨⟨s, ne.symm⟩⟩, fun i => Subtype.ext ((all i.1).resolve_left i.2)⟩
  simp only [hFG]
  exact integral_fun_unique G

/-- **[P4.h11.c2.v9]** Integrals over `p` do not see its sign. -/
theorem integral_sign_smul {a : ℤ} (ha : a = 1 ∨ a = -1) (F : LF.Momentum → ℂ) :
    ∫ p : LF.Momentum, F ((a : ℝ) • p) = ∫ p, F p := by
  rcases ha with rfl | rfl
  · simp only [Int.cast_one, one_smul]
  · simp only [Int.cast_neg, Int.cast_one, neg_smul, one_smul]
    have hm : MeasurePreserving (fun p : LF.Momentum => -p) volume volume :=
      (Measure.measurePreserving_neg (volume : Measure ℝ)).prod
        (Measure.measurePreserving_neg (volume : Measure (EuclideanSpace ℝ (Fin 2))))
    exact hm.integral_comp (MeasurableEquiv.neg LF.Momentum).measurableEmbedding F

/-- **[P4.h11.c2.d7]** Kinematic data of a PDF graph [GE.20]. -/
abbrev pdfKin (th : QCDTheory) (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf) (a : Parton th.nf)
    (ξ μ : ℝ) : Kin th.nf :=
  ⟨th.charge, th.gaugeParam, ct, T, .F2, ξ, μ, μ, some (a, ξ), false⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1600000 in
/-- **[P4.h11.c2.v10] The value of the PDF ladder on a labelling** as a continued limit of
[P4.h11.c2.d6]. This is the PDF side of [P4.h11.c3]. -/
theorem pdfGraphValue_ladder_closed {th : QCDTheory} {f : Fin th.nf} {anti : Bool} (D : DimReg)
    (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf)
    (σV : Equiv.Perm (Fin (pdfLit f anti).g.nV)) (σH : Equiv.Perm (Fin (pdfLit f anti).g.nH))
    (ξ μ : ℝ) :
    ∃ (R : MomentumRouting (pdfLit f anti)) (w s : Fin (pdfLit f anti).g.loops) (a b : ℤ)
      (c : Fin (pdfLit f anti).g.loops → ℤ), PdfRoute R w s a b ∧ (c w = 1 ∨ c w = -1) ∧
      c s = -(a * b) * c w ∧ ∀ ε : ℂ,
      pdfGraphValue th D ct T (ladderParton f anti) ((pdfLit f anti).relabel σV σH) ξ μ ε =
        ctCoeff (Term.base (pdfKin th ct T (ladderParton f anti) ξ μ) R) ε *
          FR.couplingFactor μ ε ((pdfLit f anti).g.gPower - 2 * ctOrderSum (Γ := pdfLit f anti)) *
          DR.limCont (pdfValue D (pdfKin th ct T (ladderParton f anti) ξ μ) (ξ * T.Pplus) R w a b c)
            ε := by
  have hP : (pdfLit f anti).IsPDF (ladderParton f anti) := pdfLadder_isPDF f anti
  have hPR := CutGraph.IsPDF.relabel hP σV σH
  have hw0 : Canon.cutWilson (pdfLit f anti) (2 : Fin 12) = true := by cases anti <;> rfl
  obtain ⟨R', hR, ⟨w, hj⟩, hq⟩ := routing_pdf_cutWilson hPR (σH (2 : Fin 12))
    ((Canon.cutWilson_relabel ..).trans hw0)
    ((side_vtx_relabel (Γ := pdfLit f anti) (σV := σV) (σH := σH) (2 : Fin 12)).trans rfl)
  have hj' : R'.unrelabel.coord w = (2 : Fin 12) :=
    (congrArg σH.symm hj).trans (σH.symm_apply_apply _)
  obtain ⟨s, a, b, h⟩ := exists_pdfRoute hj' fun x => hq (σH x)
  obtain ⟨c, hS, hc, hcs⟩ := h.hardShape
  refine ⟨R'.unrelabel, w, s, a, b, c, h, hc, hcs, fun ε => ?_⟩
  set K := pdfKin th ct T (ladderParton f anti) ξ μ with hKd
  have hK : K.pdf = some (ladderParton f anti, ξ) := rfl
  refine (pdfGraphValue_of_one D ct T (ladderParton f anti) hPR hR
    ((hardShape_unrelabel R').trans hS)
    (fun k => (onShellInsertion_unrelabel k R').trans (h.onShell k)) ξ μ ε).trans ?_
  rw [ctCoeff_relabel (pdfLit f anti) σV σH (Term.base K R') (Term.base K R'.unrelabel) rfl,
    couplingFactor_relabel]
  refine congrArg _ (congrArg (fun F => DR.limCont F ε) (funext fun η => funext fun ε' => ?_))
  refine (integral_pinned_loop (Γ := (pdfLit f anti).relabel σV σH) (Term.base K R') h.ne h.all
    ((congrFun (pinPlus_unrelabel K R') s).trans (h.pin K hK).2) _
    (fun p => D.integral (FR.transverseDim ε') 2 fun v ρ =>
      pdfInt K (ξ * K.T.Pplus) R'.unrelabel w a b c η ε' ((a : ℝ) • p) v ρ)
    fun bf => pdf_hardValueOne D K hK R' h hc hcs bf η ε').trans ?_
  exact integral_sign_smul h.ha fun P => D.integral (FR.transverseDim ε') 2 fun v ρ =>
    pdfInt K (ξ * K.T.Pplus) R'.unrelabel w a b c η ε' P v ρ

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
/-- **[P4.h11.c2.v11]** Two labellings of the PDF ladder have the same value, at every `ε` and for every
scheme `D`. -/
theorem pdfGraphValue_ladder_relabel_eq {th : QCDTheory} {f : Fin th.nf} {anti : Bool} (D : DimReg)
    (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf)
    (σV τV : Equiv.Perm (Fin (pdfLit f anti).g.nV)) (σH τH : Equiv.Perm (Fin (pdfLit f anti).g.nH))
    (ξ μ : ℝ) (ε : ℂ) :
    pdfGraphValue th D ct T (ladderParton f anti) ((pdfLit f anti).relabel σV σH) ξ μ ε =
      pdfGraphValue th D ct T (ladderParton f anti) ((pdfLit f anti).relabel τV τH) ξ μ ε := by
  obtain ⟨R, w, s, a, b, c, h, hc, hcs, h1⟩ :=
    pdfGraphValue_ladder_closed (f := f) (anti := anti) D ct T σV σH ξ μ
  obtain ⟨R₂, w₂, s₂, a₂, b₂, c₂, h₂, hc₂, hcs₂, h2⟩ :=
    pdfGraphValue_ladder_closed (f := f) (anti := anti) D ct T τV τH ξ μ
  refine (h1 ε).trans ((limCont_congr_mul (ctCoeff_base_route _ R R₂ ε) ?_).trans (h2 ε).symm)
  unfold pdfValue
  rw [pdfInt_eq _ rfl _ h h₂ hc hcs hc₂ hcs₂]

set_option linter.constructorNameAsVariable false in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
/-- **[P4.h11.c2.v12] Relabelling invariance of the PDF ladder**, at every `ε`: [P4.h11.c2] without its
hypotheses on the gauge parameter and the target. -/
theorem pdfGraphValue_ladder_of_mem {th : QCDTheory} {f : Fin th.nf} {anti : Bool} (D : DimReg)
    (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf) {Γ : CutGraph th.nf}
    (hΓ : Γ ∈ CtGraphs.labellings (pdfLadder f anti)) (ξ μ : ℝ) (ε : ℂ) :
    pdfGraphValue th D ct T (ladderParton f anti) Γ ξ μ ε =
      pdfGraphValue th D ct T (ladderParton f anti) (pdfLadder f anti) ξ μ ε := by
  obtain ⟨σV, σH, rfl⟩ := exists_relabel_of_mem hΓ
  exact pdfGraphValue_ladder_relabel_eq (f := f) (anti := anti) D ct T σV (Equiv.refl _) σH
    (Equiv.refl _) ξ μ ε

end OrderTwo

end DISFact
