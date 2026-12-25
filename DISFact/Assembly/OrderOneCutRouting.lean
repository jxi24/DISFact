import DISFact.Assembly.OrderOneRouting
import DISFact.Assembly.OrderOneWard

/-! # Two-loop terms with one cut line and an on-shell hard plus component

The value [GE.E29] of a two-loop `hardPlus` term with a single cut line as a function of the
cut-line momentum and one further loop, and its independence of the routing. Used for the projected
cut-adjacent term ([P4.h8.m12]). -/

namespace DISFact

namespace OrderOne

open Filter Topology MeasureTheory
open _root_.DISFact.GE CtGraphs

variable {nf : ℕ}

/-! ### Change of routing at a common cut line -/

/-- **[P4.h8.m.d7]** Loop part of a line momentum, for any component. -/
noncomputable def zcomb {Γ : CutGraph nf} {M : Type} [AddCommGroup M] [Module ℝ M]
    (R : MomentumRouting Γ) (e : Fin Γ.g.nH) (X : Fin Γ.g.loops → M) : M :=
  ∑ x, (R.loopCoeff e x : ℝ) • X x

/-- **[P4.h8.m.h10]** A sum over the two loops. -/
theorem sum_two_loops {N : ℕ} (hN : N = 2) {j i : Fin N} (hij : i ≠ j) {M : Type}
    [AddCommMonoid M] (g : Fin N → M) : ∑ k, g k = g j + g i := by
  have hu : (Finset.univ : Finset (Fin N)) = {j, i} := by
    symm
    refine Finset.eq_univ_of_card _ ?_
    rw [Finset.card_pair hij.symm, Fintype.card_fin, hN]
  rw [hu, Finset.sum_pair hij.symm]

/-- **[P4.h8.m.h11]** Dual flows of the cut line `c` and of the coordinate of loop `i`. -/
theorem flow_expand {Γ : CutGraph nf} (hL : Γ.g.loops = 2) {a b : Fin Γ.g.nH}
    (hdet : ∀ S, IsFlow Γ S → S a = 0 → S b = 0 → ∀ e, S e = 0) (R : MomentumRouting Γ)
    (c : Fin Γ.g.nH) {j i : Fin Γ.g.loops} (hij : i ≠ j) {s : ℤ} (hs : s * s = 1)
    (hc : R.loopCoeff c j = s) {S : Fin Γ.g.nH → ℤ} (hS : IsFlow Γ S) (e : Fin Γ.g.nH) :
    S e = S c * (s * R.loopCoeff e j) +
      S (R.coord i) * (R.loopCoeff e i - s * R.loopCoeff c i * R.loopCoeff e j) := by
  have cc : ∀ x y : Fin Γ.g.loops, R.loopCoeff (R.coord x) y = if y = x then 1 else 0 := by
    intro x y; rw [R.coord_loop, Pi.single_apply]
  have f1 : IsFlow Γ (fun e => s * R.loopCoeff e j) := by
    have h := (isFlow_loop R j).comb (isFlow_loop R j) s 0
    simpa using h
  have f2 : IsFlow Γ (fun e => R.loopCoeff e i - s * R.loopCoeff c i * R.loopCoeff e j) := by
    have h := (isFlow_loop R i).comb (isFlow_loop R j) 1 (-(s * R.loopCoeff c i))
    refine ⟨fun e => ?_, fun v => ?_⟩
    · have := h.1 e; linarith
    · have := h.2 v
      refine Eq.trans (Finset.sum_congr rfl fun e _ => ?_) this
      ring
  refine flow_basis hdet f1 f2 (c₀ := c) (c₁ := R.coord i) ?_ ?_ ?_ ?_ hS e
  · show s * R.loopCoeff c j = 1
    rw [hc, hs]
  · show s * R.loopCoeff (R.coord i) j = 0
    rw [cc, ite_eq_right hij.symm, mul_zero]
  · show R.loopCoeff c i - s * R.loopCoeff c i * R.loopCoeff c j = 0
    rw [hc]; linear_combination (-R.loopCoeff c i) * hs
  · show R.loopCoeff (R.coord i) i - s * R.loopCoeff c i * R.loopCoeff (R.coord i) j = 1
    rw [cc, cc, ite_eq_left rfl, ite_eq_right hij.symm]; ring

/-- **[P4.h8.m.h12]** Loop parts of all line momenta agree for two routings when the cut line's
agree and the other loops differ by a sign and a multiple of the cut line's. -/
theorem zcomb_change {Γ : CutGraph nf} (hL : Γ.g.loops = 2) {a b : Fin Γ.g.nH}
    (hdet : ∀ S, IsFlow Γ S → S a = 0 → S b = 0 → ∀ e, S e = 0) (R R' : MomentumRouting Γ)
    (c : Fin Γ.g.nH) {j i j' i' : Fin Γ.g.loops} (hij : i ≠ j) (hij' : i' ≠ j') {s s' : ℤ}
    (hs : s * s = 1) (hs' : s' * s' = 1) (hc : R.loopCoeff c j = s) (hc' : R'.loopCoeff c j' = s') :
    ∃ v u : ℤ, (u = 1 ∨ u = -1) ∧ ∀ (M : Type) [AddCommGroup M] [Module ℝ M]
      (X X' : Fin Γ.g.loops → M), zcomb R c X = zcomb R' c X' →
      X' i' = (u : ℝ) • X i + (v : ℝ) • zcomb R c X → ∀ e, zcomb R e X = zcomb R' e X' := by
  have cc : ∀ (Q : MomentumRouting Γ) (x y : Fin Γ.g.loops), Q.loopCoeff (Q.coord x) y =
      if y = x then 1 else 0 := by
    intro Q x y; rw [Q.coord_loop, Pi.single_apply]
  let e' := R'.coord i'
  let u : ℤ := R.loopCoeff e' i - s * R.loopCoeff c i * R.loopCoeff e' j
  let v : ℤ := s * R.loopCoeff e' j
  let C₁ : Fin Γ.g.nH → ℤ := fun e => R.loopCoeff e i - s * R.loopCoeff c i * R.loopCoeff e j
  have f2 : IsFlow Γ C₁ := by
    have h := (isFlow_loop R i).comb (isFlow_loop R j) 1 (-(s * R.loopCoeff c i))
    refine ⟨fun e => ?_, fun w => ?_⟩
    · have := h.1 e; simp only [C₁]; linarith
    · refine Eq.trans (Finset.sum_congr rfl fun e _ => ?_) (h.2 w)
      simp only [C₁]; ring
  refine ⟨v, u, ?_, ?_⟩
  · have h1 := flow_expand hL hdet R' c hij' hs' hc' f2 (R.coord i)
    have h0 : C₁ c = 0 := by
      simp only [C₁]; rw [hc]; linear_combination (-R.loopCoeff c i) * hs
    have h2 : C₁ (R.coord i) = 1 := by
      simp only [C₁]; rw [cc, cc, ite_eq_left rfl, ite_eq_right hij.symm]; ring
    rw [h0, h2, zero_mul, zero_add] at h1
    exact Int.isUnit_iff.1 (IsUnit.of_mul_eq_one _ h1.symm)
  · intro M _ _ X X' hK hX e
    have ex : ∀ x, R.loopCoeff e x = R.loopCoeff c x * (s' * R'.loopCoeff e j') +
        R.loopCoeff e' x * (R'.loopCoeff e i' - s' * R'.loopCoeff c i' * R'.loopCoeff e j') :=
      fun x => flow_expand hL hdet R' c hij' hs' hc' (isFlow_loop R x) e
    have eX : zcomb R e' X = X' i' := by
      have e1 : ∀ x, R.loopCoeff e' x = R.loopCoeff c x * v +
          (if x = i then 1 else 0) * u := by
        intro x
        have := flow_expand hL hdet R c hij hs hc (isFlow_loop R x) e'
        rw [cc] at this
        exact this
      rw [hX]
      unfold zcomb
      rw [sum_two_loops hL hij, sum_two_loops hL hij, e1 j, e1 i, ite_eq_left rfl,
        ite_eq_right hij.symm]
      push_cast
      module
    have hR : zcomb R e X = ((s' * R'.loopCoeff e j' : ℤ) : ℝ) • zcomb R c X +
        ((R'.loopCoeff e i' - s' * R'.loopCoeff c i' * R'.loopCoeff e j' : ℤ) : ℝ) •
          zcomb R e' X := by
      unfold zcomb
      rw [sum_two_loops hL hij, sum_two_loops hL hij, sum_two_loops hL hij, ex j, ex i]
      push_cast
      module
    have hs'' : ((s' : ℝ)) * s' = 1 := by exact_mod_cast hs'
    rw [hR, eX, hK]
    unfold zcomb
    rw [sum_two_loops hL hij', sum_two_loops hL hij', hc']
    push_cast
    have : ((s' : ℝ) * (R'.loopCoeff e j' : ℝ)) • ((s' : ℝ) • X' j' +
        (R'.loopCoeff c i' : ℝ) • X' i') = (R'.loopCoeff e j' : ℝ) • X' j' +
        ((s' : ℝ) * (R'.loopCoeff e j' : ℝ) * (R'.loopCoeff c i' : ℝ)) • X' i' := by
      rw [smul_add, smul_smul, smul_smul,
        show (s' : ℝ) * (R'.loopCoeff e j' : ℝ) * s' = R'.loopCoeff e j' by
          linear_combination (R'.loopCoeff e j' : ℝ) * hs'']
    rw [this]
    module

/-! ### The value of a two-loop term with one cut line -/

/-- **[P4.h8.m.d8]** Hard cut kinematics: cut-line loop momentum with the plus component fixed by the
hard mass shell and the minus component by the exact one (`q`, `q̂` the exact and the projected photon,
`κ` the light-front part). -/
noncomputable def cutHat (q qh : LC) (κ : LF.Momentum) : LC :=
  ⟨-qh.plus, LF.onShellMinus (κ.1 + q.plus) (κ.2 + q.perp) - q.minus, κ.2⟩

/-- **[P4.h8.m.d9]** Cut weight of [P4.h8.h11] as a function of the cut-line momentum. -/
noncomputable def cutWeight (q qh : LC) (κ : LF.Momentum) : ℝ :=
  Real.pi * |LF.onShellMinus (κ.1 + q.plus) (κ.2 + q.perp) / (κ.1 + q.plus)| / qh.minus

/-- **[P4.h8.m.d10]** Loop momenta from the cut-line loop momentum `K` and the other loop `ζ`. -/
noncomputable def cutLoops {N : ℕ} (j : Fin N) (s t : ℝ) (K ζ : LC) : Fin N → LC := fun x =>
  if x = j then ⟨s * (K.plus - t * ζ.plus), s * (K.minus - t * ζ.minus),
    s • (K.perp - t • ζ.perp)⟩ else ζ

/-- **[P4.h8.m.h13a]** One of two loops. -/
theorem eq_or_eq_of_two {N : ℕ} (hN : N = 2) {j i : Fin N} (hij : i ≠ j) (x : Fin N) :
    x = j ∨ x = i := by
  subst hN
  revert hij
  fin_cases j <;> fin_cases i <;> fin_cases x <;> simp

/-- **[P4.h8.m.h13b]** Line momentum of the cut line in a two-loop routing. -/
theorem lineMomentum_two_loops {Γ : CutGraph nf} (hL : Γ.g.loops = 2) (R : MomentumRouting Γ)
    {c : Fin Γ.g.nH} {j i : Fin Γ.g.loops} (hij : i ≠ j) (hqc : R.qCoeff c = 1) {s r : ℝ}
    (hs : (R.loopCoeff c j : ℝ) = s) (hr : (R.loopCoeff c i : ℝ) = r) (q : LC) (L : FullLoop Γ) :
    lineMomentum R q c L =
      ⟨s * (L j).plus + r * (L i).plus + q.plus, s * (L j).minus + r * (L i).minus + q.minus,
        s • (L j).perp + r • (L i).perp + q.perp⟩ := by
  simp only [lineMomentum, lcAdd, zlin, lcZsmul, hqc, sum_two_loops hL hij, Int.cast_one,
    one_mul, one_smul, hs, hr]

/-- **[P4.h8.m.h13c]** On-shell target of the cut line at given light-front variables. -/
theorem cutTarget_two_loops {Γ : CutGraph nf} (hL : Γ.g.loops = 2) (t : Term Γ)
    {c : Fin Γ.g.nH} {j i : Fin Γ.g.loops} (hij : i ≠ j) (hqc : t.route.qCoeff c = 1) {s r : ℝ}
    (hs : (t.route.loopCoeff c j : ℝ) = s) (hr : (t.route.loopCoeff c i : ℝ) = r)
    (ℓ : LoopMomenta Γ) (L : FullLoop Γ) (h1 : ∀ x, (L x).plus = (ℓ x).1)
    (h2 : ∀ x, (L x).perp = (ℓ x).2) :
    cutTarget t 0 0 L c = LF.onShellMinus (s * (ℓ j).1 + r * (ℓ i).1 + t.kin.q.plus)
      (s • (ℓ j).2 + r • (ℓ i).2 + t.kin.q.perp) := by
  unfold cutTarget
  simp only [lineMomentum_two_loops hL t.route hij hqc hs hr, mul_zero, zero_div, sub_zero, h1, h2]

/-- **[P4.h8.m.h13d]** Solved loop momenta [GE.E14c] of a two-loop term with the single cut line `c`
solved for loop `j`. -/
theorem assembleD_two_loops {Γ : CutGraph nf} (hL : Γ.g.loops = 2) (t : Term Γ)
    {c : Fin Γ.g.nH} {j i : Fin Γ.g.loops} (hij : i ≠ j) (hc : cutReps (Γ := Γ) = [c])
    (hsl : solveLoops t = [j]) (hqc : t.route.qCoeff c = 1) {s r : ℝ}
    (hs : (t.route.loopCoeff c j : ℝ) = s) (hr : (t.route.loopCoeff c i : ℝ) = r)
    (hss : s * s = 1) (hci : cutLoop t i = false) (ℓ : LoopMomenta Γ) (m : FreeLoop t → ℝ) :
    assembleD t 0 0 ℓ m j = ⟨(ℓ j).1,
        s * (LF.onShellMinus (s * (ℓ j).1 + r * (ℓ i).1 + t.kin.q.plus)
          (s • (ℓ j).2 + r • (ℓ i).2 + t.kin.q.perp) - t.kin.q.minus - r * m ⟨i, hci⟩), (ℓ j).2⟩ ∧
      assembleD t 0 0 ℓ m i = ⟨(ℓ i).1, m ⟨i, hci⟩, (ℓ i).2⟩ := by
  have hs0 : s ≠ 0 := fun h => by rw [h] at hss; simp at hss
  have hcj : cutLoop t j = true := by simp [cutLoop, hsl]
  constructor
  · letI uc : Unique (Fin (cutReps (Γ := Γ)).length) :=
      { default := ⟨0, by simp [hc]⟩
        uniq := fun k => Fin.ext (cutIdx_val_eq_zero c hc k) }
    have hidx : (solveLoops t).idxOf j < (cutReps (Γ := Γ)).length := by simp [hsl, hc]
    unfold assembleD
    simp only [hcj, dite_true, hidx]
    refine congrArg (fun y => LC.mk (ℓ j).1 y (ℓ j).2) ?_
    have hmat : ∀ k l, cutMat t k l = s := by
      intro k l
      simp only [cutMat, hsl, cutIdx_val_eq_zero c hc l, cutReps_get_of_oneCut c hc k]
      exact hs
    unfold cutSolve
    simp only [cutTerm_of_subsingleton]
    rw [inv_mulVec_of_subsingleton _ _ (by rw [hmat]; exact hs0), hmat,
      cutReps_get_of_oneCut c hc]
    rw [cutTarget_two_loops hL t hij hqc hs hr ℓ (freePart t ℓ m) (fun _ => rfl) (fun _ => rfl),
      lineMomentum_two_loops hL t.route hij hqc hs hr]
    have f1 : ((freePart t ℓ m) j).minus = 0 := by simp [freePart, hcj]
    have f2 : ((freePart t ℓ m) i).minus = m ⟨i, hci⟩ := by simp [freePart, hci]
    rw [f1, f2, div_eq_iff hs0]
    generalize LF.onShellMinus _ _ = on
    linear_combination (on - t.kin.q.minus - r * m ⟨i, hci⟩) * (-hss)
  · unfold assembleD
    simp only [hci, Bool.false_eq_true, dite_false]

/-- **[P4.h8.m.h13e]** Hard map and cut weight [GE.E14m] of a two-loop `hardPlus` term with the single
cut line `c`. -/
theorem hardMap_two_loops {Γ : CutGraph nf} (hL : Γ.g.loops = 2) (t : Term Γ)
    {c : Fin Γ.g.nH} {j i : Fin Γ.g.loops} (hij : i ≠ j) (hc : cutReps (Γ := Γ) = [c])
    (hsl : solveLoops t = [j]) (hp : t.hardPlus = some j) (hqc : t.route.qCoeff c = 1) {s r : ℝ}
    (hs : (t.route.loopCoeff c j : ℝ) = s) (hr : (t.route.loopCoeff c i : ℝ) = r)
    (hs1 : s = 1 ∨ s = -1) (hci : cutLoop t i = false) {qh : LC} (hqm : 0 < qh.minus)
    (hqT : qh.perp = 0)
    (hF : ∀ L, t.factorTerm.propMom c L = lineMomentum t.route qh c (fun x => ⟨(L x).plus, 0, 0⟩))
    (hα : plusCoeff t j c = s) (ℓ : LoopMomenta Γ) (m : FreeLoop t → ℝ) :
    cutJac t ℓ * (hardMap t 0 0 ℓ m).2 = cutWeight t.kin.q qh
        (s * (ℓ j).1 + r * (ℓ i).1, s • (ℓ j).2 + r • (ℓ i).2) ∧
      (hardMap t 0 0 ℓ m).1 = cutLoops j s r (cutHat t.kin.q qh
        (s * (ℓ j).1 + r * (ℓ i).1, s • (ℓ j).2 + r • (ℓ i).2)) ⟨(ℓ i).1, m ⟨i, hci⟩, (ℓ i).2⟩ := by
  have hss : s * s = 1 := by rcases hs1 with h | h <;> simp [h]
  have hs0 : s ≠ 0 := fun h => by rw [h] at hss; simp at hss
  obtain ⟨aj, ai⟩ := assembleD_two_loops hL t hij hc hsl hqc hs hr hss hci ℓ m
  obtain ⟨k, hk⟩ := hardCut_isSome_of_oneCut t c hc j (by rw [hα]; exact hs0)
  have hz : t.route.loopCoeff c j ≠ 0 := fun h => hs0 (by rw [← hs, h]; simp)
  have hp0 : t.factorTerm.propMom c (Function.update (assembleD t 0 0 ℓ m) j
      ⟨0, (assembleD t 0 0 ℓ m j).minus, (assembleD t 0 0 ℓ m j).perp⟩) =
      ⟨r * (ℓ i).1 + qh.plus, qh.minus, 0⟩ := by
    rw [hF, lineMomentum_two_loops hL t.route hij hqc hs hr]
    simp only [Function.update_self, Function.update_of_ne hij, ai, hqT, mul_zero, smul_zero,
      zero_add, add_zero]
  constructor
  · rw [cutWeight_orderOneWard t c j k hc hsl hz hp hk ℓ m qh.minus hqm (by rw [hp0]), hα,
      cutTarget_two_loops hL t hij hqc hs hr ℓ _ (fun _ => rfl) (fun _ => rfl),
      lineMomentum_two_loops hL t.route hij hqc hs hr]
    have ha : |s| = 1 := by rcases hs1 with h | h <;> simp [h]
    rw [ha, one_mul]
    rfl
  · unfold hardMap
    simp only [hp, hk, cutReps_get_of_oneCut c hc k, hp0, ltCoeff, hα]
    funext x
    rcases eq_or_eq_of_two hL hij x with rfl | rfl
    · rw [Function.update_self, aj]
      simp only [cutLoops, ite_true, cutHat]
      refine congr (congrArg₂ LC.mk ?_ rfl) ?_
      · rw [div_eq_iff hs0]
        simp only [norm_zero]
        linear_combination (-qh.plus - r * (ℓ i).1) * (-hss)
      · rw [add_sub_cancel_right, smul_smul, hss, one_smul]
    · rw [Function.update_of_ne hij, ai]
      simp only [cutLoops, ite_eq_right hij]

/-- **[P4.h8.m.h13f]** Integral over the single free minus component. -/
theorem integral_one_free {ι : Type} [Fintype ι] (i0 : ι) (hu : ∀ x, x = i0) (g : ℝ → ℂ) :
    ∫ m : ι → ℝ, g (m i0) = ∫ y : ℝ, g y := by
  letI uq : Unique ι := { default := i0, uniq := hu }
  have h : ‹Fintype ι› = Unique.fintype := Subsingleton.elim _ _
  subst h
  exact (volume_preserving_funUnique ι ℝ).integral_comp' g

/-- **[P4.h8.m.h13]** [GE.E29] of a two-loop `hardPlus` term with the single cut line `c`: an integral
over the free minus component of the cut weight times the pre-integrand at the hard kinematics. -/
theorem termEvalDAt_two_loop_cut {Γ : CutGraph nf} (hL : Γ.g.loops = 2) (t : Term Γ)
    {c : Fin Γ.g.nH} {j i : Fin Γ.g.loops} (hij : i ≠ j) (hc : cutReps (Γ := Γ) = [c])
    (hsl : solveLoops t = [j]) (hp : t.hardPlus = some j) (htl : ∀ x, tgtLoop t x = true)
    (hs : t.route.loopCoeff c j = 1 ∨ t.route.loopCoeff c j = -1) (hqc : t.route.qCoeff c = 1)
    {qh : LC} (hqm : 0 < qh.minus) (hqT : qh.perp = 0)
    (hF : ∀ L, t.factorTerm.propMom c L = lineMomentum t.route qh c (fun x => ⟨(L x).plus, 0, 0⟩))
    (hα : plusCoeff t j c = t.route.loopCoeff c j) (ℓ : LoopMomenta Γ) (η : ℝ) (ε : ℂ) :
    termEvalDAt t false 0 0 ℓ η ε = ((2 * Real.pi : ℂ) ^ (4 * Γ.g.loops))⁻¹ *
      ∫ y : ℝ, (cutWeight t.kin.q qh (zcomb t.route c ℓ) : ℂ) * preIntegrandD t
        ⟨0, cutLoops j (t.route.loopCoeff c j) (t.route.loopCoeff c i)
          (cutHat t.kin.q qh (zcomb t.route c ℓ)) ⟨(ℓ i).1, y, (ℓ i).2⟩, 0, true⟩ η
          (4 - 2 * ε) := by
  have hci : cutLoop t i = false := by simp [cutLoop, hsl, hij]
  have hcj : cutLoop t j = true := by simp [cutLoop, hsl]
  have hs1 : (t.route.loopCoeff c j : ℝ) = 1 ∨ (t.route.loopCoeff c j : ℝ) = -1 := by
    rcases hs with h | h <;> simp [h]
  have hκ : zcomb t.route c ℓ = ((t.route.loopCoeff c j : ℝ) * (ℓ j).1 +
      (t.route.loopCoeff c i : ℝ) * (ℓ i).1, (t.route.loopCoeff c j : ℝ) • (ℓ j).2 +
      (t.route.loopCoeff c i : ℝ) • (ℓ i).2) := by
    unfold zcomb
    rw [sum_two_loops hL hij]
    rfl
  have hM := fun m => hardMap_two_loops hL t hij hc hsl hp hqc rfl rfl hs1 hci hqm hqT hF hα ℓ m
  rw [← hκ] at hM
  let g : ℝ → ℂ := fun y => (cutWeight t.kin.q qh (zcomb t.route c ℓ) : ℂ) * preIntegrandD t
    ⟨0, cutLoops j (t.route.loopCoeff c j) (t.route.loopCoeff c i)
      (cutHat t.kin.q qh (zcomb t.route c ℓ)) ⟨(ℓ i).1, y, (ℓ i).2⟩, 0, true⟩ η (4 - 2 * ε)
  have hint : ∫ m : FreeLoop t → ℝ, g (m ⟨i, hci⟩) = ∫ y : ℝ, g y :=
    integral_one_free (⟨i, hci⟩ : FreeLoop t) (fun x => Subtype.ext
      ((eq_or_eq_of_two hL hij x.1).resolve_left fun h => by
        have := x.2; rw [h, hcj] at this; simp at this)) g
  rw [termEvalDAt_of_virtFree t false 0 0 ℓ η ε (fun x => by simp [virtFree, htl])]
  simp only [Bool.false_eq_true, ite_false, mul_one]
  rw [mul_assoc, ← integral_const_mul]
  refine congrArg _ (Eq.trans (integral_congr_ae (ae_of_all _ fun m => ?_)) hint)
  obtain ⟨w, l⟩ := hM m
  show (cutJac t ℓ : ℂ) * (((hardMap t 0 0 ℓ m).2 : ℂ) *
    preIntegrandD t ⟨0, (hardMap t 0 0 ℓ m).1, 0, true⟩ η (4 - 2 * ε)) = g (m ⟨i, hci⟩)
  rw [← mul_assoc, ← Complex.ofReal_mul, w, l]

/-- **[P4.h8.m.h14]** The loop momenta [P4.h8.m.d10] have cut-line loop momentum `K`. -/
theorem zcomb_cutLoops {Γ : CutGraph nf} (hL : Γ.g.loops = 2) (R : MomentumRouting Γ)
    {c : Fin Γ.g.nH} {j i : Fin Γ.g.loops} (hij : i ≠ j)
    (hs : R.loopCoeff c j = 1 ∨ R.loopCoeff c j = -1) (K ζ : LC) :
    let L := cutLoops j (R.loopCoeff c j) (R.loopCoeff c i) K ζ
    zcomb R c (fun x => (L x).plus) = K.plus ∧ zcomb R c (fun x => (L x).minus) = K.minus ∧
      zcomb R c (fun x => (L x).perp) = K.perp := by
  intro L
  have hss : (R.loopCoeff c j : ℝ) * R.loopCoeff c j = 1 := by rcases hs with h | h <;> simp [h]
  unfold zcomb
  simp only [sum_two_loops hL hij, L, cutLoops, ite_true, ite_eq_right hij, smul_eq_mul]
  refine ⟨?_, ?_, ?_⟩
  · linear_combination (K.plus - R.loopCoeff c i * ζ.plus) * hss
  · linear_combination (K.minus - R.loopCoeff c i * ζ.minus) * hss
  · rw [smul_smul, hss, one_smul, sub_add_cancel]

/-- **[P4.h8.m.h15]** The two loop variables as the cut-line momentum and the other loop. -/
theorem integral_cut_line {Γ : CutGraph nf} (hL : Γ.g.loops = 2) (R : MomentumRouting Γ)
    {c : Fin Γ.g.nH} {j i : Fin Γ.g.loops} (hij : i ≠ j)
    (hs : R.loopCoeff c j = 1 ∨ R.loopCoeff c j = -1) (F : LF.Momentum → LF.Momentum → ℂ) :
    ∫ ℓ : LoopMomenta Γ, F (zcomb R c ℓ) (ℓ i) =
      ∫ p : LF.Momentum × LF.Momentum, F p.1 p.2 := by
  obtain ⟨i1, i2⟩ := momentum_volume_invariant
  have hs' : (R.loopCoeff c j : ℝ) = 1 ∨ (R.loopCoeff c j : ℝ) = -1 := by
    rcases hs with h | h <;> simp [h]
  have key : ∀ {N : ℕ} (hN : N = 2) (j i : Fin N) (hij : i ≠ j) (G : LF.Momentum → LF.Momentum → ℂ),
      ∫ ℓ : Fin N → LF.Momentum, G (ℓ i) (ℓ j) =
        ∫ p : LF.Momentum × LF.Momentum, G p.1 p.2 := by
    intro N hN j i hij G
    subst hN
    have h := integral_two_loops (fun _ : Fin 2 => (volume : Measure LF.Momentum)) i G
    have e : 1 - i = j := by revert hij; fin_cases i <;> fin_cases j <;> simp
    rw [e] at h
    exact h
  have h1 : ∀ ℓ : LoopMomenta Γ, F (zcomb R c ℓ) (ℓ i) =
      (fun z y => F ((R.loopCoeff c j : ℝ) • y + (R.loopCoeff c i : ℝ) • z) z) (ℓ i) (ℓ j) := by
    intro ℓ
    unfold zcomb
    rw [sum_two_loops hL hij]
  simp only [h1]
  refine (key hL j i hij (fun z y => F ((R.loopCoeff c j : ℝ) • y +
    (R.loopCoeff c i : ℝ) • z) z)).trans ?_
  refine (integral_shear (E := LF.Momentum) (volume : Measure LF.Momentum)
    (volume : Measure LF.Momentum) _ hs' (fun z => (R.loopCoeff c i : ℝ) • z) (by fun_prop)
    (fun z y => F y z)).trans ?_
  exact integral_prod_swap (μ := (volume : Measure LF.Momentum))
    (ν := (volume : Measure LF.Momentum)) (fun p : LF.Momentum × LF.Momentum => F p.1 p.2)

/-- **[P4.h8.m.h16]** Sign and shift of one real variable. -/
theorem integral_sign_shift (u : ℝ) (hu : u = 1 ∨ u = -1) (a : ℝ) (g : ℝ → ℂ) :
    ∫ y : ℝ, g (u * y + a) = ∫ y : ℝ, g y := by
  rcases hu with rfl | rfl
  · simpa using integral_add_right_eq_self (μ := (volume : Measure ℝ)) g a
  · have h := integral_sub_left_eq_self g (volume : Measure ℝ) a
    refine Eq.trans (integral_congr_ae (ae_of_all _ fun y => ?_)) h
    exact congrArg g (by ring)

/-- **[P4.h8.m.h17] Routing independence of a two-loop `hardPlus` term with one cut line.** Two
terms with the formula [P4.h8.m.h13] at the same photon momenta, whose pre-integrands agree when the
loop parts of all line momenta do, have the same integral. -/
theorem integral_two_loop_cut_routing {Γ : CutGraph nf} (hL : Γ.g.loops = 2) {a b : Fin Γ.g.nH}
    (hdet : ∀ S, IsFlow Γ S → S a = 0 → S b = 0 → ∀ e, S e = 0) (R R' : MomentumRouting Γ)
    {c : Fin Γ.g.nH} {j i j' i' : Fin Γ.g.loops} (hij : i ≠ j) (hij' : i' ≠ j')
    (hs : R.loopCoeff c j = 1 ∨ R.loopCoeff c j = -1)
    (hs' : R'.loopCoeff c j' = 1 ∨ R'.loopCoeff c j' = -1) (q qh : LC)
    (V V' : LoopMomenta Γ → ℂ) (A : ℂ) (P P' : FullLoop Γ → ℂ)
    (hV : ∀ ℓ, V ℓ = A * ∫ y : ℝ, (cutWeight q qh (zcomb R c ℓ) : ℂ) *
      P (cutLoops j (R.loopCoeff c j) (R.loopCoeff c i) (cutHat q qh (zcomb R c ℓ))
        ⟨(ℓ i).1, y, (ℓ i).2⟩))
    (hV' : ∀ ℓ, V' ℓ = A * ∫ y : ℝ, (cutWeight q qh (zcomb R' c ℓ) : ℂ) *
      P' (cutLoops j' (R'.loopCoeff c j') (R'.loopCoeff c i') (cutHat q qh (zcomb R' c ℓ))
        ⟨(ℓ i').1, y, (ℓ i').2⟩))
    (hP : ∀ L L' : FullLoop Γ, (∀ e, zcomb R e (fun x => (L x).plus) =
        zcomb R' e (fun x => (L' x).plus) ∧ zcomb R e (fun x => (L x).minus) =
        zcomb R' e (fun x => (L' x).minus) ∧ zcomb R e (fun x => (L x).perp) =
        zcomb R' e (fun x => (L' x).perp)) → P L = P' L') :
    ∫ ℓ, V ℓ = ∫ ℓ, V' ℓ := by
  obtain ⟨i1, i2⟩ := momentum_volume_invariant
  have sq : ∀ s : ℤ, s = 1 ∨ s = -1 → s * s = 1 := by rintro s (rfl | rfl) <;> norm_num
  obtain ⟨v, u, hu, hch⟩ := zcomb_change hL hdet R R' c hij hij' (sq _ hs) (sq _ hs') rfl rfl
  have hu' : (u : ℝ) = 1 ∨ (u : ℝ) = -1 := by rcases hu with h | h <;> simp [h]
  let H : LF.Momentum → LF.Momentum → ℂ := fun κ z => A * ∫ y : ℝ, (cutWeight q qh κ : ℂ) *
    P (cutLoops j (R.loopCoeff c j) (R.loopCoeff c i) (cutHat q qh κ) ⟨z.1, y, z.2⟩)
  let H' : LF.Momentum → LF.Momentum → ℂ := fun κ z => A * ∫ y : ℝ, (cutWeight q qh κ : ℂ) *
    P' (cutLoops j' (R'.loopCoeff c j') (R'.loopCoeff c i') (cutHat q qh κ) ⟨z.1, y, z.2⟩)
  let sh : LF.Momentum → LF.Momentum := fun κ => (v : ℝ) • ((-qh.plus, κ.2) : LF.Momentum)
  have hH : ∀ κ z, H κ z = H' κ ((u : ℝ) • z + sh κ) := by
    intro κ z
    refine congrArg (A * ·) ?_
    refine Eq.trans ?_ (integral_sign_shift (u : ℝ) hu' ((v : ℝ) * (cutHat q qh κ).minus)
      (fun y => (cutWeight q qh κ : ℂ) * P' (cutLoops j' (R'.loopCoeff c j') (R'.loopCoeff c i')
        (cutHat q qh κ) ⟨((u : ℝ) • z + sh κ).1, y, ((u : ℝ) • z + sh κ).2⟩)))
    refine integral_congr_ae (ae_of_all _ fun y => congrArg _ (hP _ _ fun e => ?_))
    obtain ⟨p1, p2, p3⟩ := zcomb_cutLoops hL R hij hs (cutHat q qh κ) ⟨z.1, y, z.2⟩
    obtain ⟨p1', p2', p3'⟩ := zcomb_cutLoops hL R' hij' hs' (cutHat q qh κ)
      ⟨((u : ℝ) • z + sh κ).1, (u : ℝ) * y + (v : ℝ) * (cutHat q qh κ).minus,
        ((u : ℝ) • z + sh κ).2⟩
    refine ⟨hch ℝ _ _ (p1.trans p1'.symm) ?_ e, hch ℝ _ _ (p2.trans p2'.symm) ?_ e,
      hch _ _ _ (p3.trans p3'.symm) ?_ e⟩
    · rw [p1]
      simp only [cutLoops, ite_eq_right hij, ite_eq_right hij']
      rfl
    · rw [p2]
      simp only [cutLoops, ite_eq_right hij, ite_eq_right hij']
      rfl
    · rw [p3]
      simp only [cutLoops, ite_eq_right hij, ite_eq_right hij']
      rfl
  have e1 : ∫ ℓ, V ℓ = ∫ p : LF.Momentum × LF.Momentum, H p.1 p.2 := by
    refine Eq.trans ?_ (integral_cut_line hL R hij hs H)
    exact integral_congr_ae (ae_of_all _ fun ℓ => hV ℓ)
  have e2 : ∫ ℓ, V' ℓ = ∫ p : LF.Momentum × LF.Momentum, H' p.1 p.2 := by
    refine Eq.trans ?_ (integral_cut_line hL R' hij' hs' H')
    exact integral_congr_ae (ae_of_all _ fun ℓ => hV' ℓ)
  rw [e1, e2]
  simp only [hH]
  exact integral_shear (E := LF.Momentum) (volume : Measure LF.Momentum)
    (volume : Measure LF.Momentum) (u : ℝ) hu' sh (by fun_prop) H'

/-! ### Pre-integrands and momenta -/

/-- **[P4.h8.m.h18]** At zero hard direction the regulated coefficient [GE.E21a] vanishes. -/
theorem ltCoeff_zero {Γ : CutGraph nf} (t : Term Γ) (h : Fin Γ.g.nH) : ltCoeff t 0 h = 0 := by
  unfold ltCoeff
  simp

/-- **[P4.h8.m.h19]** The pair-projected pre-integrand [GE.E26d] of a graph with one target gluon
depends on the loop momenta through the propagator and vertex momenta. -/
theorem preIntegrandD_congr_momenta {Γ : CutGraph nf} {hT hH : Fin Γ.g.nH}
    (h1 : OneTargetGluon Γ hT hH) (t t' : Term Γ) (L L' : FullLoop Γ) (hpdf : t.kin.pdf = none)
    (hkin : t.kin = t'.kin) (hlp : t.leadingPower = t'.leadingPower) {p : PairProj Γ}
    (hpr : t.pairProj = [p]) (hpr' : t'.pairProj = [p]) {hs : List (Fin Γ.g.nH)}
    (hch : pairChain t = some hs) (hch' : pairChain t' = some hs)
    (hon : pairOnTargets hs [p] = true) (hins : t.ins = t'.ins) (hgn : t.gnum = t'.gnum)
    (hr : ∀ e, t.res e = none) (hr' : ∀ e, t'.res e = none) (hb : t.blobMap = t'.blobMap)
    (hp : ∀ e, t.propMom e L = t'.propMom e L') (hv : ∀ e, t.vertexMom e L = t'.vertexMom e L')
    (hpF : ∀ e, t.factorTerm.propMom e L = t'.factorTerm.propMom e L')
    (hvF : ∀ e, t.factorTerm.vertexMom e L = t'.factorTerm.vertexMom e L') (η : ℝ) (d : ℂ) :
    preIntegrandD t ⟨0, L, 0, true⟩ η d = preIntegrandD t' ⟨0, L', 0, true⟩ η d := by
  have hkF : t.factorTerm.kin = t'.factorTerm.kin := by simp only [Term.factorTerm, hkin, hlp]
  have hl : ∀ e, quarkLineD t.factorTerm ⟨0, L, 0, true⟩ η e =
      quarkLineD t'.factorTerm ⟨0, L', 0, true⟩ η e := by
    intro e
    have r1 : t.factorTerm.res e = none := hr e
    have r2 : t'.factorTerm.res e = none := hr' e
    have i1 : t.factorTerm.ins = t'.factorTerm.ins := hins
    unfold quarkLineD
    simp only [r1, r2, i1, momLine, sqD, ltCoeff_zero, hpF]
  have hct : ∀ pm e, ctVertexLineD t.factorTerm ⟨0, L, 0, true⟩ pm e =
      ctVertexLineD t'.factorTerm ⟨0, L', 0, true⟩ pm e := by
    intro pm e
    unfold ctVertexLineD
    simp only [momLine, ltCoeff_zero, hvF, hkF]
  have hvx : ∀ pm ch v, vertexLineD t.factorTerm pm ch v = vertexLineD t'.factorTerm pm ch v := by
    intro pm ch v
    unfold vertexLineD
    rw [hkF]
  have hen : ∀ μ e, tgtGluonKEntry t.factorTerm ⟨0, L, 0, true⟩ μ e =
      tgtGluonKEntry t'.factorTerm ⟨0, L', 0, true⟩ μ e := by
    intro μ e
    have g1 : t.factorTerm.gnum = t'.factorTerm.gnum := hgn
    unfold tgtGluonKEntry
    simp only [g1, hvF]
  have hen' : ∀ μ, tgtGluonKEntry t.factorTerm ⟨0, L, 0, true⟩ μ =
      tgtGluonKEntry t'.factorTerm ⟨0, L', 0, true⟩ μ := fun μ => funext (hen μ)
  have hce : ∀ pm ch, chainElemsD t.factorTerm ⟨0, L, 0, true⟩ η pm hs ch =
      chainElemsD t'.factorTerm ⟨0, L', 0, true⟩ η pm hs ch := by
    intro pm ch
    cases hs with
    | nil => rfl
    | cons h0 rest => simp only [chainElemsD, hl, hct, hvx]
  have hM : ∀ pm μ, pairHardMatD t.factorTerm ⟨0, L, 0, true⟩ η d pm hs μ =
      pairHardMatD t'.factorTerm ⟨0, L', 0, true⟩ η d pm hs μ := by
    intro pm μ
    unfold pairHardMatD
    simp only [(tgtGluonReps_of_one h1).2, List.map_nil, List.sections, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, List.nil_append, pairHardLineD, hen', hce]
    rfl
  have hq : ∀ e, quarkLineMat t L η e = quarkLineMat t' L' η e := by
    intro e
    unfold quarkLineMat
    simp only [hr, hr', hins, hp]
  have hsp : ∀ sp p, pairSpinFactor t L η sp p = pairSpinFactor t' L' η sp p := by
    intro sp p
    cases p with
    | quark a b => simp only [pairSpinFactor, hq]
    | gluon a b => rfl
  have htf : ∀ σ vT, targetFactor t σ L vT = targetFactor t' σ L' vT := by
    intro σ vT
    have he : targetFactorEdges t vT = targetFactorEdges t' vT := by
      unfold targetFactorEdges; rw [hkin]
    unfold targetFactor
    rw [fermionOrderSign_congr he, he]
    refine congrArg (_ * ·) ?_
    unfold targetFactorOn
    simp only [hv, hb, hkin]
  have hco : ∀ σ, colorFactorD t.factorTerm σ = colorFactorD t'.factorTerm σ := by
    intro σ
    unfold colorFactorD
    rw [hkF]
  refine (preIntegrandD_of_pairProj t hpdf (by simp [hpr]) _ η d).trans (Eq.trans ?_
    (preIntegrandD_of_pairProj t' (hkin ▸ hpdf) (by simp [hpr']) _ η d).symm)
  unfold preIntegrandPPD
  rw [hch, hch']
  cases hv : (List.finRange Γ.g.nV).find? (fun v => Γ.g.kind v == .target) with
  | none =>
    simp only [preIntegrandGD, openChainG_eq_none_of_pairProj t (by simp [hpr]),
      openChainG_eq_none_of_pairProj t' (by simp [hpr'])]
  | some vT =>
    simp only [hpr, hpr', hon, ite_true]
    unfold preIntegrandPPT
    rw [hpr, hpr']
    cases hs.head? with
    | none => rfl
    | some h0 =>
      cases hs.getLast? with
      | none => rfl
      | some hk =>
        simp only [hM, hsp, htf, hco, hkF]

/-- **[P4.h8.m.d11]** The projected term [RG.11.d8] of a base term with one quark pair projection. -/
noncomputable def projTerm {Γ : CutGraph nf} (p : PairProj Γ) (A : Finset (Fin Γ.g.nV)) (k : Kin nf)
    (R : MomentumRouting Γ) : Term Γ :=
  addPair p (kGluonsExcept A ∅ (onShellHard (momProj A (Term.base k R))))

/-- **[P4.h8.m.d12]** Collinear projection of all loop momenta. -/
def projLoops {N : ℕ} (L : Fin N → LC) : Fin N → LC := fun x => ⟨(L x).plus, 0, 0⟩

/-- **[P4.h8.m.h20]** If the target legs span the loops, every loop flows into the hard part. -/
theorem mem_inflowLoops_of_spans {Γ : CutGraph nf} {R : MomentumRouting Γ} (hsp : TargetSpans R)
    {A : Finset (Fin Γ.g.nV)} (hA : ∀ e, Γ.g.kind (Γ.g.vtx e) = .target →
      Γ.g.vtx e ∈ A ∧ Γ.g.vtx (Γ.g.pair e) ∉ A) (x : Fin Γ.g.loops) : x ∈ inflowLoops R A := by
  by_contra hx
  have h0 := hsp (Pi.single x 1) (fun e he => by
    have : R.loopCoeff e x = 0 := by
      by_contra hne
      refine hx (Finset.mem_filter.2 ⟨Finset.mem_univ _, Γ.g.pair e, ?_, ?_⟩)
      · refine Finset.mem_filter.2 ⟨Finset.mem_univ _, (hA e he).2, ?_⟩
        rw [Γ.g.pair_invol]
        exact (hA e he).1
      · rw [R.pair_loop, Pi.neg_apply]
        exact neg_ne_zero.2 hne
    simp [Pi.single_apply, this])
  simpa using congrFun h0 x

/-- **[P4.h8.m.h21]** Propagator and vertex momenta of the projected term [P4.h8.m.d11]. -/
theorem projTerm_momenta {Γ : CutGraph nf} (p : PairProj Γ) (A : Finset (Fin Γ.g.nV)) (k : Kin nf)
    (R : MomentumRouting Γ) (hin : ∀ x, x ∈ inflowLoops R A) (e : Fin Γ.g.nH) (L : FullLoop Γ) :
    (projTerm p A k R).propMom e L = lineMomentum R k.q e
        (if Γ.g.vtx e ∉ A ∧ Γ.g.vtx (Γ.g.pair e) ∉ A then projLoops L else L) ∧
      (projTerm p A k R).vertexMom e L = lineMomentum R k.q e
        (if Γ.g.vtx e ∈ A then L else projLoops L) := by
  have hs : ((hardSub R A).comp (MomSub.id Γ)).apply L = projLoops L := by
    rw [MomSub.apply_comp, MomSub.id_apply]
    funext x
    rw [hardSub_apply, ite_eq_left (hin x)]
    rfl
  constructor
  · unfold Term.propMom
    simp only [projTerm, addPair, kGluonsExcept, onShellHard, momProj, Term.base]
    split_ifs
    · rw [hs]
    · rw [MomSub.id_apply]
  · unfold Term.vertexMom
    simp only [projTerm, addPair, kGluonsExcept, onShellHard, momProj, Term.base]
    split_ifs
    · rw [MomSub.id_apply]
    · rw [hs]

/-- **[P4.h8.m.h22]** Line momenta agree when the loop parts and the photon coefficients do. -/
theorem lineMomentum_of_zcomb {Γ : CutGraph nf} (R R' : MomentumRouting Γ) (q : LC)
    (e : Fin Γ.g.nH) (L L' : FullLoop Γ) (hq : R.qCoeff e = R'.qCoeff e)
    (h1 : zcomb R e (fun x => (L x).plus) = zcomb R' e (fun x => (L' x).plus))
    (h2 : zcomb R e (fun x => (L x).minus) = zcomb R' e (fun x => (L' x).minus))
    (h3 : zcomb R e (fun x => (L x).perp) = zcomb R' e (fun x => (L' x).perp)) :
    lineMomentum R q e L = lineMomentum R' q e L' := by
  have key : ∀ (Q : MomentumRouting Γ) (M : FullLoop Γ), lineMomentum Q q e M =
      ⟨zcomb Q e (fun x => (M x).plus) + Q.qCoeff e * q.plus,
        zcomb Q e (fun x => (M x).minus) + Q.qCoeff e * q.minus,
        zcomb Q e (fun x => (M x).perp) + (Q.qCoeff e : ℝ) • q.perp⟩ := fun Q M => rfl
  rw [key, key, h1, h2, h3, hq]

/-- **[P4.h8.m.h23]** Solve loop [GE.E14g] of a term with one cut line. -/
theorem exists_solveLoops_single {Γ : CutGraph nf} (t : Term Γ) {c : Fin Γ.g.nH}
    (hc : cutReps (Γ := Γ) = [c]) (he : ∀ x, eikCoord t.route x = false)
    (hx : ∃ x, t.route.loopCoeff c x ≠ 0) :
    ∃ j, solveLoops t = [j] ∧ t.route.loopCoeff c j ≠ 0 := by
  rw [solveLoops_of_oneCut t hc]
  unfold solveStep
  cases hco : coordLoop t c with
  | some j =>
    have h := List.find?_some hco
    simp only [Bool.and_eq_true, bne_iff_ne] at h
    exact ⟨j, by simp, h.1.1⟩
  | none =>
    simp only [List.filterMap_cons, hco, List.filterMap_nil]
    split
    · rename_i j hj
      have h := List.find?_some hj
      simp only [Bool.and_eq_true, bne_iff_ne] at h
      exact ⟨j, by simp, h.1.1.1⟩
    · rename_i hn
      obtain ⟨x, hx⟩ := hx
      have h := List.find?_eq_none.1 hn x (List.mem_finRange x)
      simp [he, hx] at h

end OrderOne

end DISFact
