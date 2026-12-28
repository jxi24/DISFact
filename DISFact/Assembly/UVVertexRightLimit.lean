import DISFact.Assembly.UVVertexRightPoint
import DISFact.Assembly.UVCancelVertexLeftFourTotal

/-!
# [R.15a.3.p2] The limits on the mirror of the Right vertex graphs (B62 V9.5, step r4)

`conj` passes through a `limUnder` only where the limit exists. On `vertexLeft f`, at the outer points of V9.2 and on every large circle
`‖v‖² = tt`, the damped `y` integral of the four terms `b`, `T_{0} b`, `T_{0,3} b`, `T_{0} T_{0,3} b` has its limit `δ → 0⁺`
([R.15a.3.p2.v232b]); the shell average has its limit `η → 0⁺`, and the input has its two limits `tt → ∞`.
-/

namespace DISFact

open Chain DISFact.GE CtGraphs MeasureTheory Filter Polynomial
open scoped Topology ComplexConjugate

variable {th : QCDTheory}

/-- **[R.15a.3.p2.v240]** A bare term on a Left vertex graph: no projection, no substitution, Feynman gluon at `ξ = 1`. -/
structure LeftBare {a : Bool} {f : Fin th.nf} (b : Term (vertexLeftQ a f)) : Prop where
  proj : b.pairProj = []
  pdf : b.kin.pdf = none
  ins : ∀ h, b.ins h = 1
  res : ∀ e, b.res e = none
  g4 : b.gnum (4 : Fin 12) = .feynman
  g9 : b.gnum (9 : Fin 12) = .feynman
  xi : b.kin.gaugeParam = 1
  vsub : b.vsub (0 : Fin 5) = MomSub.id _
  vsub4 : b.vsub (4 : Fin 5) = MomSub.id _
  lsub : ∀ h, b.lsub h = MomSub.id _
  hard : b.hardPlus = none

/-- **[R.15a.3.p2.v240a]** The routing facts of the frame on `vertexLeft f`. -/
structure LeftRouted {f : Fin th.nf} (b : Term (vertexLeft f)) (o u : Fin (vertexLeft f).g.loops) : Prop where
  centre : Centre (vertexLeftQFrame false f) b.route 1 o u
  q2 : b.route.qCoeff 2 = 0
  q4 : b.route.qCoeff 4 = 0
  q5 : b.route.qCoeff 5 = b.route.qCoeff 7

/-- **[R.15a.3.p2.v241]** [R.15a.3.p2.v232b] from the pre-integrand as a numerator over three linear denominators with poles apart. -/
theorem frameLimit_of_line {f : Fin th.nf} (t : Term (vertexLeft f)) {o u : Fin (12 / 2 + 1 - 5)}
    {ℓ : Fin (12 / 2 + 1 - 5) → LF.Momentum} {v : EuclideanSpace ℝ (Fin 2)} {η P : ℝ} {a b : Fin 3 → ℝ} {N : ℂ[X]}
    (ha : ∀ j, a j ≠ 0) (hab : ∀ i j, i ≠ j → a i * b j ≠ a j * b i) (hN : N.natDegree ≤ 2) (hη : 0 < η)
    (hE : ∀ y : ℝ, y ≠ 0 → framePre (a := false) (f := f) t o u ℓ v η P y =
      N.eval (y : ℂ) / ∏ j, ((a j : ℂ) * y + b j + ((1 : ℝ) * η : ℝ) * Complex.I)) :
    FrameLimit (a := false) (f := f) t o u ℓ v η P := by
  refine ⟨_, (LF.tendsto_line_damped (Or.inl rfl) ha hab N (Nat.succ_le_succ hN) hη).congr fun δ => ?_⟩
  refine integral_congr_ae ?_
  have h0 : ∀ᵐ y : ℝ, y ≠ 0 := compl_mem_ae_iff.mpr (measure_singleton _)
  filter_upwards [h0] with y hy
  rw [hE y hy]

/-- **[R.15a.3.p2.v241a]** The outer plus momentum of a region term on a Left vertex graph. -/
noncomputable def hardP {a : Bool} {f : Fin th.nf} (t : Term (vertexLeftQ a f)) (o : Fin (12 / 2 + 1 - 5)) : ℝ :=
  -(coefL t 7 o * (t.route.qCoeff (7 : Fin 12) * t.factorTerm.kin.q.plus))

/-- **[R.15a.3.p2.v241b]** The limit on all large circles, from the line form and [R.15a.3.p2.v100h]. -/
theorem frameLimit_eventually {f : Fin th.nf} (t : Term (vertexLeft f)) {o u : Fin (vertexLeft f).g.loops} (hne : o ≠ u)
    (hall : ∀ j, j = o ∨ j = u) {ℓ : LoopMomenta (vertexLeft f)} {P : ℝ} {a B c : Fin 3 → ℝ} {w : Fin 3 → EuclideanSpace ℝ (Fin 2)}
    {N : EuclideanSpace ℝ (Fin 2) → ℂ[X]} (ha : ∀ j, a j ≠ 0) (hP : LF.PolesApart a B c w) (hN : ∀ v, (N v).natDegree ≤ 2)
    (ea : (fun j => lineA t.factorTerm o u ℓ 0 P (vertexLeftLines j)) = a)
    (eb : (fun v j => lineB t.factorTerm o u ℓ v P 0 (vertexLeftLines j)) = LF.circleB B c w)
    (hE : ∀ v (η y : ℝ), y ≠ 0 → preIntegrandD t ⟨Pi.single u 1, frameLoops o u ℓ v P y, 0, true⟩ η (4 - 2 * 0) =
      (N v).eval (y : ℂ) / ∏ j, ((lineA t.factorTerm o u ℓ v P (vertexLeftLines j) : ℂ) * y +
        lineB t.factorTerm o u ℓ v P 0 (vertexLeftLines j) + ((1 : ℝ) * η : ℝ) * Complex.I)) :
    ∀ᶠ tt : ℝ in atTop, ∀ v : EuclideanSpace ℝ (Fin 2), ‖v‖ ^ 2 = tt → ∀ η : ℝ, 0 < η →
      FrameLimit (a := false) (f := f) t o u ℓ v η P := by
  filter_upwards [hP.eventually] with tt ht v hv η hη
  refine frameLimit_of_line t ha (ht v hv) (hN v) hη fun y hy => ?_
  refine (hE v η y hy).trans (congrArg _ (Finset.prod_congr rfl fun j _ => ?_))
  rw [← congrFun (congrFun eb v) j, ← congrFun ea j, lineA_frame t.factorTerm hne hall ℓ v P (vertexLeftLines j)]

/-- **[R.15a.3.p2.v242]** The limit `δ → 0⁺` for the exact term `b` on `vertexLeft f`. -/
theorem vertexLeft_frameLimit_exact (f : Fin th.nf) (b : Term (vertexLeft f)) (h : LeftBare (a := false) (f := f) b)
    {o u : Fin (vertexLeft f).g.loops} (R : LeftRouted b o u) (ℓ : LoopMomenta (vertexLeft f))
    (ho : VertexLeftOuter f b o u (ℓ o).1) (hi : VertexLeftInner f b o u (ℓ o).1 (ℓ u).1) :
    ∀ᶠ tt : ℝ in atTop, ∀ v : EuclideanSpace ℝ (Fin 2), ‖v‖ ^ 2 = tt → ∀ η : ℝ, 0 < η →
      FrameLimit (a := false) (f := f) b o u ℓ v η (exactPlus b 7 o ℓ) := by
  have hC := R.centre
  have hl : ∀ h, b.lsub h = MomSub.id (vertexLeft f) := h.lsub
  have hid : ∀ h L j, (b.factorTerm.lsub h).apply L j = L j := fun h' L j => by
    change (b.lsub h').apply L j = _
    rw [hl, MomSub.id_apply]
  have hid' : ∀ h L, (b.factorTerm.lsub h).apply L o = ⟨(L o).plus, 1 * (L o).minus, (1 : ℝ) • (L o).perp⟩ := fun h L => by
    rw [hid, one_mul, one_smul]
  have hF : ∀ x, (vertexLeftQFrame false f).β x = 0 → b.route.loopCoeff x u = 0 := by
    intro x hx
    have := (vertexLeftQFrame false f).eq _ (b.route.conserved u) x
    simpa [hC.cu, hx] using this
  have hcu : b.route.loopCoeff 7 u = 0 := hC.cu
  have h7 : plusSlope b u 7 = 0 := by
    simp only [plusSlope, h.lsub 7, MomSub.id]
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases hj : j = u
    · rw [hj, hcu]; simp
    · simp [hj]
  have h7' : ltCoeff b.factorTerm (Pi.single u 1) 7 = 0 := by
    rw [ltCoeff_eq_sum b.factorTerm _ 7 (h.lsub 7), Finset.sum_eq_single u (fun j _ hj => by simp [hj]) (by simp),
      show b.factorTerm.route.loopCoeff 7 u = 0 from hcu]
    simp
  obtain ⟨N, hN, -, -, hE⟩ := vertexLeft_preIntegrandD_line f b h.proj h.pdf h.ins h.res h.g4 h.g9 h.xi h.vsub hC.ne hC.all
    (hF 0 rfl) (hF 1 rfl) h7 h7' ℓ (exactPlus b 7 o ℓ) 0 (4 - 2 * 0) (Or.inr rfl)
  obtain ⟨ea, eb⟩ := vertexLeft_cross_denoms f b.factorTerm hC R.q2 R.q4 R.q5 1 (fun L => hid 4 L u) (fun L => hid 2 L u) (hid' 2)
    (fun L => hid 5 L u) (hid' 5) ℓ (exactPlus b 7 o ℓ)
  have ea' := ea.trans (show _ = ![2 * (ℓ u).1, 2 * ((ℓ u).1 + vertexLeftDelta f b o u (ℓ o).1 + vertexLeftE f b u),
    2 * ((ℓ u).1 + vertexLeftDelta f b o u (ℓ o).1)] by simp only [one_mul]; rfl)
  refine frameLimit_eventually b hC.ne hC.all (fun j => ?_) (LF.polesApart_three ho.2.1 ho.2.2.1 hi.1 (Or.inl ho.1)) hN ea' eb
    fun v η y _ => hE v η y
  fin_cases j
  exacts [mul_ne_zero two_ne_zero hi.1, mul_ne_zero two_ne_zero hi.2.2.2, mul_ne_zero two_ne_zero hi.2.2.1]

/-- **[R.15a.3.p2.v242a]** The constant of line `2` for the terms with `T_{0}` does not vanish. -/
theorem vertexLeft_hard_const (f : Fin th.nf) (b : Term (vertexLeft f)) {o u : Fin (vertexLeft f).g.loops} (R : LeftRouted b o u)
    (ℓ : LoopMomenta (vertexLeft f)) (ho : VertexLeftOuter f (vertexLeftT1 f b) o u (ℓ o).1) (hl : (ℓ u).1 ≠ 0) :
    2 * ((b.route.loopCoeff 7 o : ℝ) * -((b.route.loopCoeff 7 o : ℝ) *
      ((b.route.qCoeff 7 : ℝ) * (vertexLeftT1 f b).factorTerm.kin.q.plus))) *
        (0 * ((b.route.loopCoeff 7 o : ℝ) * (ℓ o).1) + (b.route.loopCoeff 2 u : ℝ) * (ℓ u).1) -
          ‖(0 * (b.route.loopCoeff 7 o : ℝ)) • (ℓ o).2‖ ^ 2 ≠ 0 := by
  have hx : ((b.route.loopCoeff 7 o : ℤ) : ℝ) * (b.route.loopCoeff 7 o : ℤ) = 1 := by
    have : b.route.loopCoeff 7 o = 1 ∨ b.route.loopCoeff 7 o = -1 := R.centre.co
    rcases this with h | h <;> rw [h] <;> norm_num
  have hs : ((b.route.loopCoeff 2 u : ℤ) : ℝ) ≠ 0 := by
    have : b.route.loopCoeff 2 u = 1 ∨ b.route.loopCoeff 2 u = -1 := R.centre.tu
    rcases this with h | h <;> rw [h] <;> norm_num
  have hP : ∀ x P : ℝ, x * x = 1 → x * -(x * P) = -P := fun x P h => by linear_combination -P * h
  rw [hP _ _ hx]
  simp only [zero_mul, zero_add, zero_smul, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero]
  exact mul_ne_zero (mul_ne_zero two_ne_zero (neg_ne_zero.mpr ho.2.2.2)) (mul_ne_zero hs hl)

/-- **[R.15a.3.p2.v243]** The limit `δ → 0⁺` for `T_{0} b` on `vertexLeft f`. -/
theorem vertexLeft_frameLimit_T0 (f : Fin th.nf) (b : Term (vertexLeft f)) (h : LeftBare (a := false) (f := f) b)
    {o u : Fin (vertexLeft f).g.loops} (R : LeftRouted b o u) (ℓ : LoopMomenta (vertexLeft f))
    (ho : VertexLeftOuter f (vertexLeftT1 f b) o u (ℓ o).1) (hi : VertexLeftInner f (vertexLeftT1 f b) o u (ℓ o).1 (ℓ u).1) :
    ∀ᶠ tt : ℝ in atTop, ∀ v : EuclideanSpace ℝ (Fin 2), ‖v‖ ^ 2 = tt → ∀ η : ℝ, 0 < η →
      FrameLimit (a := false) (f := f) (vertexLeftT0 f b) o u ℓ v η (hardP (a := false) (f := f) (vertexLeftT0 f b) o) := by
  have hC := R.centre
  have hs := vertexLeft_target_lsub f b h.lsub hC
  obtain ⟨g0, -, -, v0, -⟩ := vertexLeft_region_marks f (.quark 0 1) b
  have hF : ∀ x, (vertexLeftQFrame false f).β x = 0 → b.route.loopCoeff x u = 0 := by
    intro x hx
    have := (vertexLeftQFrame false f).eq _ (b.route.conserved u) x
    simpa [hC.cu, hx] using this
  have hsl := OneCut.slope_hard ((vertexLeftQ_oneCut false f b hC).region (.quark 0 1) {0}) (fun L => by
    refine ((hs 7 (by simp) L).1).trans ?_
    rw [zero_mul, zero_smul])
  obtain ⟨N, hN, -, -, hE⟩ := vertexLeft_preIntegrandD_target_line f (vertexLeftT0 f b)
    (by simp [vertexLeftT0, addPair, kGluonsExcept, onShellHard, momProj, h.proj]) h.pdf h.ins h.res
    ((congrFun g0 4).trans h.g4) ((congrFun g0 9).trans h.g9) h.xi (v0.trans h.vsub) hC.ne hC.all (hF 0 rfl) (hF 1 rfl) hsl.1 hsl.2 ℓ
    (hardP (a := false) (f := f) (vertexLeftT0 f b) o) 0 (4 - 2 * 0) (Or.inr rfl)
  obtain ⟨ea, eb⟩ := vertexLeft_cross_denoms f (vertexLeftT0 f b).factorTerm hC R.q2 R.q4 R.q5 0 (fun L => (hs 4 (by simp) L).2)
    (fun L => (hs 2 (by simp) L).2) (fun L => (hs 2 (by simp) L).1) (fun L => (hs 5 (by simp) L).2) (fun L => (hs 5 (by simp) L).1) ℓ
    (hardP (a := false) (f := f) (vertexLeftT0 f b) o)
  have ea' := ea.trans (show _ = ![2 * (ℓ u).1, 2 * ((ℓ u).1 + 0 + vertexLeftE f (vertexLeftT1 f b) u), 2 * ((ℓ u).1 + 0)] by
    simp only [zero_mul]; rfl)
  have hB := vertexLeft_hard_const f b R ℓ ho hi.1
  refine frameLimit_eventually (vertexLeftT0 f b) hC.ne hC.all (fun j => ?_)
    (LF.polesApart_three ho.2.1 (by rw [zero_add]; exact ho.2.1) hi.1 (Or.inr ⟨rfl, by simp, fun h' => hB h'.symm⟩)) hN ea' eb
    fun v η y _ => hE v η y
  fin_cases j
  exacts [mul_ne_zero two_ne_zero hi.1, mul_ne_zero two_ne_zero (by rw [add_zero]; exact hi.2.1),
    mul_ne_zero two_ne_zero (by rw [add_zero]; exact hi.1)]

/-- **[R.15a.3.p2.v244]** The substitutions of `T_{0,3} b` on `vertexLeft f`. -/
theorem vertexLeft_T1_lsub (f : Fin th.nf) (b : Term (vertexLeft f)) (hl : ∀ h, b.lsub h = MomSub.id _)
    {o u : Fin (vertexLeft f).g.loops} (R : LeftRouted b o u) (h : Fin 12) (L j) :
    ((vertexLeftT1 f b).lsub h).apply L j = if (h = 5 ∨ h = 7 ∨ h = 8 ∨ h = 11) then LC.collinearProj (L j) else L j := by
  obtain ⟨-, -, ia⟩ := vertexLeft_inflow f b.route R.centre
  unfold vertexLeftT1
  rw [pairRegionTerm_lsub_apply, hl, MomSub.id_apply]
  simp only [ia j, and_true]
  refine if_congr ?_ rfl rfl
  fin_cases h <;> simp

/-- **[R.15a.3.p2.v244a]** The limit `δ → 0⁺` for `T_{0,3} b` on `vertexLeft f`. -/
theorem vertexLeft_frameLimit_T1 (f : Fin th.nf) (b : Term (vertexLeft f)) (h : LeftBare (a := false) (f := f) b)
    {o u : Fin (vertexLeft f).g.loops} (R : LeftRouted b o u) (ℓ : LoopMomenta (vertexLeft f))
    (ho : VertexLeftOuter f (vertexLeftT1 f b) o u (ℓ o).1) (hi : VertexLeftInner f (vertexLeftT1 f b) o u (ℓ o).1 (ℓ u).1) :
    ∀ᶠ tt : ℝ in atTop, ∀ v : EuclideanSpace ℝ (Fin 2), ‖v‖ ^ 2 = tt → ∀ η : ℝ, 0 < η →
      FrameLimit (a := false) (f := f) (vertexLeftT1 f b) o u ℓ v η (hardP (a := false) (f := f) (vertexLeftT1 f b) o) := by
  have hC := R.centre
  have a1 := vertexLeft_T1_lsub f b h.lsub R
  have a1n : ∀ (h : Fin 12) L j, (h = 2 ∨ h = 4) → ((vertexLeftT1 f b).lsub h).apply L j = L j := by
    rintro h L j (rfl | rfl) <;> rw [a1] <;> simp
  have a1p : ∀ (h : Fin 12) L j, (h = 5 ∨ h = 7) → ((vertexLeftT1 f b).lsub h).apply L j = ⟨(L j).plus, 0, 0⟩ := by
    rintro h L j (rfl | rfl) <;> rw [a1] <;> simp [LC.collinearProj]
  obtain ⟨-, g4, g9, -, v1⟩ := vertexLeft_region_marks f (.quark 2 1) b
  have hE := vertexLeft_preIntegrandD_pair_line_vtx f (vertexLeftT1 f b)
    (by simp [vertexLeftT1, addPair, kGluonsExcept, onShellHard, momProj, h.proj]) h.pdf rfl h.ins h.res
    (by rw [show (vertexLeftT1 f b).gnum 4 = _ from g4, h.g4]; simp) g9 (v1.trans h.vsub) hC R.q2 R.q4 R.q5
    (fun L => a1p 7 L o (by simp)) (fun L j => a1p 5 L j (by simp)) (fun L => a1n 4 L u (by simp))
    (fun L j => congrArg LC.plus (a1n 2 L j (by simp)))
    (fun L => (pairRegionTerm_vsub_plus _ _ b 4 L u).trans ((congrArg (fun s : MomSub (vertexLeft f) => (s.apply L u).plus) h.vsub4).trans
      (congrArg (fun M : FullLoop (vertexLeft f) => (M u).plus) (MomSub.id_apply L)))) ℓ 0 (4 - 2 * 0)
  obtain ⟨ea, eb⟩ := vertexLeft_pair_denoms f (vertexLeftT1 f b).factorTerm hC R.q2 R.q4 R.q5 1
    (fun L => a1n 4 L u (by simp)) (fun L => a1n 2 L u (by simp)) (fun L => (a1n 2 L o (by simp)).trans (by rw [one_mul, one_smul]))
    (fun L => a1p 7 L o (by simp)) (fun L j => a1p 5 L j (by simp)) ℓ
  have ea' := ea.trans (show _ = ![2 * (ℓ u).1, 2 * vertexLeftE f (vertexLeftT1 f b) u,
    2 * ((ℓ u).1 + vertexLeftDelta f (vertexLeftT1 f b) o u (ℓ o).1)] by simp only [one_mul]; rfl)
  refine frameLimit_eventually (vertexLeftT1 f b) hC.ne hC.all (N := fun _ => vertexLeftPairNum f (vertexLeftT1 f b) o u ℓ (4 - 2 * 0))
    (fun j => ?_) (LF.polesApart_pair ho.2.1 hi.1 (Or.inl ho.1)) (fun _ => natDegree_linear_le.trans (by norm_num)) ea' eb hE
  fin_cases j
  exacts [mul_ne_zero two_ne_zero hi.1, mul_ne_zero two_ne_zero ho.2.1, mul_ne_zero two_ne_zero hi.2.2.1]

/-- **[R.15a.3.p2.v244b]** The substitutions of `T_{0} T_{0,3} b` on `vertexLeft f`. -/
theorem vertexLeft_T01_lsub (f : Fin th.nf) (b : Term (vertexLeft f)) (hl : ∀ h, b.lsub h = MomSub.id _)
    {o u : Fin (vertexLeft f).g.loops} (R : LeftRouted b o u) (h : Fin 12) (hh : h = 2 ∨ h = 4 ∨ h = 5 ∨ h = 7) (L) :
    ((vertexLeftT01 f b).lsub h).apply L o = ⟨(L o).plus, 0, 0⟩ ∧
      ((vertexLeftT01 f b).lsub h).apply L u = ((vertexLeftT1 f b).lsub h).apply L u := by
  obtain ⟨io, iu, -⟩ := vertexLeft_inflow f b.route R.centre
  have c0 : (vertexLeft f).g.vtx h ∉ ({0} : Finset (Fin 5)) ∧
      (vertexLeft f).g.vtx ((vertexLeft f).g.pair h) ∉ ({0} : Finset (Fin 5)) := by
    rcases hh with rfl | rfl | rfl | rfl <;> simp
  have hr : (vertexLeftT1 f b).route = b.route := rfl
  unfold vertexLeftT01
  rw [pairRegionTerm_lsub_apply, pairRegionTerm_lsub_apply, hr, ite_eq_left ⟨c0, io⟩, ite_eq_right fun h => iu h.2]
  refine ⟨?_, rfl⟩
  rw [vertexLeft_T1_lsub f b hl R]
  split_ifs <;> rfl

set_option maxHeartbeats 1600000 in
/-- **[R.15a.3.p2.v245]** The limit `δ → 0⁺` for `T_{0} T_{0,3} b` on `vertexLeft f`. -/
theorem vertexLeft_frameLimit_T01 (f : Fin th.nf) (b : Term (vertexLeft f)) (h : LeftBare (a := false) (f := f) b)
    {o u : Fin (vertexLeft f).g.loops} (R : LeftRouted b o u) (ℓ : LoopMomenta (vertexLeft f))
    (ho : VertexLeftOuter f (vertexLeftT1 f b) o u (ℓ o).1) (hi : VertexLeftInner f (vertexLeftT1 f b) o u (ℓ o).1 (ℓ u).1) :
    ∀ᶠ tt : ℝ in atTop, ∀ v : EuclideanSpace ℝ (Fin 2), ‖v‖ ^ 2 = tt → ∀ η : ℝ, 0 < η →
      FrameLimit (a := false) (f := f) (vertexLeftT01 f b) o u ℓ v η (hardP (a := false) (f := f) (vertexLeftT01 f b) o) := by
  have hC := R.centre
  have a1 := vertexLeft_T1_lsub f b h.lsub R
  have a2 := vertexLeft_T01_lsub f b h.lsub R
  have u4 : ∀ L, ((vertexLeftT01 f b).lsub 4).apply L u = L u := fun L => (a2 4 (by simp) L).2.trans (by rw [a1]; simp)
  have u2 : ∀ L, ((vertexLeftT01 f b).lsub 2).apply L u = L u := fun L => (a2 2 (by simp) L).2.trans (by rw [a1]; simp)
  have l5 : ∀ L j, ((vertexLeftT01 f b).lsub 5).apply L j = ⟨(L j).plus, 0, 0⟩ := fun L j => by
    rcases hC.all j with rfl | rfl
    · exact (a2 5 (by simp) L).1
    · exact (a2 5 (by simp) L).2.trans (by rw [a1]; simp [LC.collinearProj])
  have p2 : ∀ L j, (((vertexLeftT01 f b).lsub 2).apply L j).plus = (L j).plus := fun L j => by
    rcases hC.all j with rfl | rfl
    · rw [(a2 2 (by simp) L).1]
    · rw [u2]
  obtain ⟨-, g4, g9, -, v1⟩ := vertexLeft_region_marks f (.quark 2 1) b
  obtain ⟨g0, -, -, v0, -⟩ := vertexLeft_region_marks f (.quark 0 1) (vertexLeftT1 f b)
  have hE := vertexLeft_preIntegrandD_pair_line_vtx f (vertexLeftT01 f b)
    (by
      have h1 : (vertexLeftT1 f b).pairProj = [.quark 2 1] := addPair_of_nil _ h.proj
      exact (addPair_of_not_disjoint _ ((overlapsPair_of_single _ h1).trans rfl)).trans h1) h.pdf rfl h.ins h.res
    (by rw [show (vertexLeftT01 f b).gnum 4 = _ from (congrFun g0 4).trans g4, h.g4]; simp) ((congrFun g0 9).trans g9)
    (v0.trans (v1.trans h.vsub)) hC R.q2 R.q4 R.q5 (fun L => (a2 7 (by simp) L).1) l5 u4 p2
    (fun L => (pairRegionTerm_vsub_plus _ _ (vertexLeftT1 f b) 4 L u).trans ((pairRegionTerm_vsub_plus _ _ b 4 L u).trans
      ((congrArg (fun s : MomSub (vertexLeft f) => (s.apply L u).plus) h.vsub4).trans
      (congrArg (fun M : FullLoop (vertexLeft f) => (M u).plus) (MomSub.id_apply L))))) ℓ 0 (4 - 2 * 0)
  obtain ⟨ea, eb⟩ := vertexLeft_pair_denoms f (vertexLeftT01 f b).factorTerm hC R.q2 R.q4 R.q5 0 u4 u2
    (fun L => (a2 2 (by simp) L).1.trans (by rw [zero_mul, zero_smul])) (fun L => (a2 7 (by simp) L).1) l5 ℓ
  have ea' := ea.trans (show _ = ![2 * (ℓ u).1, 2 * vertexLeftE f (vertexLeftT1 f b) u, 2 * ((ℓ u).1 + 0)] by
    simp only [zero_mul]; rfl)
  have hB := vertexLeft_hard_const f b R ℓ ho hi.1
  refine frameLimit_eventually (vertexLeftT01 f b) hC.ne hC.all (N := fun _ => vertexLeftPairNum f (vertexLeftT01 f b) o u ℓ (4 - 2 * 0))
    (fun j => ?_) (LF.polesApart_pair ho.2.1 hi.1 (Or.inr ⟨rfl, by simp, fun h' => hB h'.symm⟩))
    (fun _ => natDegree_linear_le.trans (by norm_num)) ea' eb hE
  fin_cases j
  exacts [mul_ne_zero two_ne_zero hi.1, mul_ne_zero two_ne_zero ho.2.1, mul_ne_zero two_ne_zero (by rw [add_zero]; exact hi.1)]

/-! ### The limits `η → 0⁺` and `tt → ∞` -/

/-- **[R.15a.3.p2.v246]** The limits of the input [GE.E30a] of a term at `ε = 0`: the shell average as `η → 0⁺` on large circles, the input
and its `1/tt` part as `tt → ∞`. -/
structure InputLimits {nf : ℕ} {Γ : CutGraph nf} (t : Term Γ) (u : Fin Γ.g.loops) (ℓ : LoopMomenta Γ) : Prop where
  shell : ∀ᶠ tt in atTop, ∃ c, Tendsto (fun η => uvBarShell t u ℓ 0 tt η 0) (𝓝[>] 0) (𝓝 c)
  large : ∃ L A : ℂ, Tendsto (uvBarInput t u ℓ 0) atTop (𝓝 L) ∧
    Tendsto (fun tt : ℝ => (tt : ℂ) * (uvBarInput t u ℓ 0 tt - L)) atTop (𝓝 A)

/-- **[R.15a.3.p2.v246a]** From [R.15a.3.p2.v104b] and the limits of the shell value. -/
theorem InputLimits.of {nf : ℕ} {Γ : CutGraph nf} {t : Term Γ} {u : Fin Γ.g.loops} {ℓ : LoopMomenta Γ} {σ : ℝ} {a B c : Fin 3 → ℝ}
    {w : Fin 3 → EuclideanSpace ℝ (Fin 2)} {N : EuclideanSpace ℝ (Fin 2) → ℂ[X]} (h : ShellForm t u ℓ σ a B c w N) {L A : ℂ}
    (h0 : Tendsto (LF.shellSum σ a (LF.circleB B c w) N) atTop (𝓝 L))
    (h1 : Tendsto (fun tt : ℝ => (tt : ℂ) * (LF.shellSum σ a (LF.circleB B c w) N tt - L)) atTop (𝓝 A)) : InputLimits t u ℓ where
  shell := h.shell.mono fun _ h => ⟨_, h⟩
  large := ⟨L, A, h0.congr' (h.input.mono fun _ h => h.symm), h1.congr' (h.input.mono fun _ h => by dsimp only; rw [h])⟩

/-- **[R.15a.3.p2.v246b]** The same when the shell value vanishes for large `tt`. -/
theorem InputLimits.of_mul {nf : ℕ} {Γ : CutGraph nf} {t : Term Γ} {u : Fin Γ.g.loops} {ℓ : LoopMomenta Γ} {σ : ℝ} {a B c : Fin 3 → ℝ}
    {w : Fin 3 → EuclideanSpace ℝ (Fin 2)} {N : EuclideanSpace ℝ (Fin 2) → ℂ[X]} (h : ShellForm t u ℓ σ a B c w N) {A : ℂ}
    (h1 : Tendsto (fun tt : ℝ => (tt : ℂ) * LF.shellSum σ a (LF.circleB B c w) N tt) atTop (𝓝 A)) : InputLimits t u ℓ :=
  InputLimits.of h (LF.tendsto_zero_of_mul h1) (by simpa only [sub_zero] using h1)

/-- **[R.15a.3.p2.v247]** The limits for `b` on `vertexLeft f`. -/
theorem vertexLeft_inputLimits_exact (f : Fin th.nf) (b : Term (vertexLeft f)) (h : LeftBare (a := false) (f := f) b)
    {o u : Fin (vertexLeft f).g.loops} (R : LeftRouted b o u) (ℓ : LoopMomenta (vertexLeft f))
    (ho : VertexLeftOuter f b o u (ℓ o).1) (hi : VertexLeftInner f b o u (ℓ o).1 (ℓ u).1) : InputLimits b u ℓ := by
  have hl : ∀ h, b.lsub h = MomSub.id (vertexLeft f) := h.lsub
  have hid : ∀ h L j, (b.factorTerm.lsub h).apply L j = L j := fun h' L j => by
    change (b.lsub h').apply L j = _
    rw [hl, MomSub.id_apply]
  have hid' : ∀ h L, (b.factorTerm.lsub h).apply L o = ⟨(L o).plus, 1 * (L o).minus, (1 : ℝ) • (L o).perp⟩ := fun h L => by
    rw [hid, one_mul, one_smul]
  obtain ⟨B, w, N, h1, h2, h3⟩ := vertexLeft_shellForm_exact f b h.proj h.pdf h.ins h.res h.g4 h.g9 h.xi h.vsub h.lsub h.hard
    R.centre R.q2 R.q4 R.q5 ℓ ho hi
  obtain ⟨L, l0, l1⟩ := vertexLeft_tendsto_cross f b R.centre R.q2 R.q4 R.q5 1 (fun L => hid 4 L u) (fun L => hid 2 L u) (hid' 2)
    (fun L => hid 5 L u) (hid' 5) ℓ (fun v y => vertexLeft_cut_mom f b.factorTerm R.centre
      (g := fun k => ⟨k.plus, 1 * k.minus, (1 : ℝ) • k.perp⟩) (hid' 7) (rfl : ℓ o = ℓ o) v _ y) (one_mul _).symm rfl h1 h2 h3
  exact InputLimits.of h1 l0 l1

/-- **[R.15a.3.p2.v247a]** The limits for `T_{0} b`, `T_{0,3} b`, `T_{0} T_{0,3} b` on `vertexLeft f`. -/
theorem vertexLeft_inputLimits_regions (f : Fin th.nf) (b : Term (vertexLeft f)) (h : LeftBare (a := false) (f := f) b)
    {o u : Fin (vertexLeft f).g.loops} (R : LeftRouted b o u) (ℓ : LoopMomenta (vertexLeft f))
    (ho : VertexLeftOuter f (vertexLeftT1 f b) o u (ℓ o).1) (hi : VertexLeftInner f (vertexLeftT1 f b) o u (ℓ o).1 (ℓ u).1) :
    InputLimits (vertexLeftT0 f b) u ℓ ∧ InputLimits (vertexLeftT1 f b) u ℓ ∧ InputLimits (vertexLeftT01 f b) u ℓ := by
  have hs := vertexLeft_target_lsub f b h.lsub R.centre
  obtain ⟨⟨B, w, N, h1, h2, h3⟩, ⟨B', w', k1⟩, B₂, hB, k2⟩ := vertexLeft_shellForm_regions f b h.proj h.pdf h.ins h.res h.g4 h.g9 h.xi
    h.vsub h.lsub h.vsub4 R.centre R.q2 R.q4 R.q5 ℓ ho hi
  rw [vertexLeft_pairNum_eq] at k1 k2
  refine ⟨?_, InputLimits.of_mul k1 (LF.tendsto_mul_shellSum_linear B' w' _ _ k1.slope (LF.pair_scaled_ne ho.2.1 ho.1)),
    InputLimits.of_mul k2 (LF.tendsto_mul_shellSum_same _ _ k2.slope (by simp) hB)⟩
  obtain ⟨L, l0, l1⟩ := vertexLeft_tendsto_cross f (vertexLeftT0 f b) R.centre R.q2 R.q4 R.q5 0 (fun L => (hs 4 (by simp) L).2)
    (fun L => (hs 2 (by simp) L).2) (fun L => (hs 2 (by simp) L).1) (fun L => (hs 5 (by simp) L).2) (fun L => (hs 5 (by simp) L).1) ℓ
    (fun v y => vertexLeft_cut_mom f (vertexLeftT0 f b).factorTerm R.centre
      (g := fun k => ⟨k.plus, 0 * k.minus, (0 : ℝ) • k.perp⟩) (fun L => (hs 7 (by simp) L).1) (rfl : ℓ o = ℓ o) v _ y)
    (zero_mul _).symm rfl h1 h2 h3
  exact InputLimits.of h1 l0 l1

/-! ### `A₀` of a conjugate -/

/-- **[R.15a.3.p2.v248]** The shell average [GE.E30c] at `σ = 0` of a pointwise input that is a conjugate at `−v`. -/
theorem uvBarShell_conj {nf : ℕ} {Γ Γ' : CutGraph nf} {t : Term Γ} {t' : Term Γ'} {u : Fin Γ.g.loops} {u' : Fin Γ'.g.loops}
    {ℓ : LoopMomenta Γ} {ℓ' : LoopMomenta Γ'} {tt η : ℝ} (h0 : 0 ≤ tt)
    (h : ∀ v : EuclideanSpace ℝ (Fin 2), ‖v‖ ^ 2 = tt → uvBarPoint t u ℓ 0 0 v η = conj (uvBarPoint t' u' ℓ' 0 0 (-v) η)) :
    uvBarShell t u ℓ 0 tt η 0 = conj (uvBarShell t' u' ℓ' 0 tt η 0) := by
  set p : ℝ → EuclideanSpace ℝ (Fin 2) := fun φ => Real.sqrt tt • !₂[Real.cos φ, Real.sin φ] with hp
  have hn : ∀ φ, ‖p φ‖ ^ 2 = tt := fun φ => by
    rw [hp, EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_two, PiLp.smul_apply, smul_eq_mul, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination (Real.cos φ ^ 2 + Real.sin φ ^ 2) * Real.sq_sqrt h0 + tt * Real.cos_sq_add_sin_sq φ
  have hneg : ∀ φ, -p φ = p (φ + Real.pi) := fun φ => by
    ext i
    fin_cases i <;> simp [hp]
  have hper : Function.Periodic (fun φ => uvBarPoint t' u' ℓ' 0 0 (p φ) η) (2 * Real.pi) := fun φ => by
    simp only [hp, Real.cos_add_two_pi, Real.sin_add_two_pi]
  have e : ∀ {Γ₀ : CutGraph nf} (s : Term Γ₀) (w : Fin Γ₀.g.loops) (k : LoopMomenta Γ₀), uvBarShell s w k 0 tt η 0 =
      (2 * Real.pi : ℂ)⁻¹ * ∫ φ in (0 : ℝ)..(2 * Real.pi), uvBarPoint s w k 0 0 (p φ) η := fun s w k => by
    simp only [uvBarShell, mul_zero, neg_zero, sub_zero, mul_one, hp]
  have hs := hper.intervalIntegral_add_eq Real.pi 0
  rw [zero_add] at hs
  have hsh : ∫ φ in (0 : ℝ)..(2 * Real.pi), uvBarPoint t' u' ℓ' 0 0 (p (φ + Real.pi)) η =
      ∫ φ in (0 : ℝ)..(2 * Real.pi), uvBarPoint t' u' ℓ' 0 0 (p φ) η := by
    rw [intervalIntegral.integral_comp_add_right (fun φ => uvBarPoint t' u' ℓ' 0 0 (p φ) η), zero_add, add_comm (2 * Real.pi)]
    exact hs
  rw [e, e, ← hsh, map_mul]
  refine congrArg₂ _ (by simp only [map_inv₀, map_mul, map_ofNat, Complex.conj_ofReal]) ?_
  rw [← intervalIntegral.intervalIntegral_conj]
  refine intervalIntegral.integral_congr fun φ _ => ?_
  rw [h _ (hn φ), hneg]

/-- **[R.15a.3.p2.v249] `A₀` of a term whose pointwise input is a conjugate at `−v` on large circles**, if the limits of the other term
exist. -/
theorem uvLogCoeff_conj_of_point {nf : ℕ} {Γ Γ' : CutGraph nf} {t : Term Γ} {t' : Term Γ'} {u : Fin Γ.g.loops} {u' : Fin Γ'.g.loops}
    {ℓ : LoopMomenta Γ} {ℓ' : LoopMomenta Γ'} (g : InputLimits t' u' ℓ')
    (h : ∀ᶠ tt : ℝ in atTop, ∀ v : EuclideanSpace ℝ (Fin 2), ‖v‖ ^ 2 = tt → ∀ η : ℝ, 0 < η →
      uvBarPoint t u ℓ 0 0 v η = conj (uvBarPoint t' u' ℓ' 0 0 (-v) η)) :
    uvLogCoeff (uvBarInput t u ℓ 0) = conj (uvLogCoeff (uvBarInput t' u' ℓ' 0)) := by
  have he : ∀ᶠ tt in atTop, conj (uvBarInput t' u' ℓ' 0 tt) = uvBarInput t u ℓ 0 tt := by
    filter_upwards [h, g.shell, eventually_ge_atTop 0] with tt h1 ⟨c, hc⟩ h0
    rw [uvBarInput_zero, uvBarInput_zero, hc.limUnder_eq]
    refine (Tendsto.limUnder_eq (((Complex.continuous_conj.tendsto c).comp hc).congr' ?_)).symm
    filter_upwards [self_mem_nhdsWithin] with η hη
    exact (uvBarShell_conj h0 fun v hv => h1 v hv η hη).symm
  obtain ⟨L, A, l0, l1⟩ := g.large
  have c0 := (Complex.continuous_conj.tendsto L).comp l0
  have c1 := (Complex.continuous_conj.tendsto A).comp l1
  have e0 : uvLead (uvBarInput t u ℓ 0) = conj L := (c0.congr' he).limUnder_eq
  have e0' : uvLead (uvBarInput t' u' ℓ' 0) = L := l0.limUnder_eq
  rw [uvLogCoeff, uvLogCoeff, e0, e0', l1.limUnder_eq]
  refine (c1.congr' (he.mono fun tt h => ?_)).limUnder_eq
  simp only [Function.comp_apply, map_mul, map_sub, Complex.conj_ofReal]
  rw [h]

end DISFact
