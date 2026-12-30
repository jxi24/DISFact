import DISFact.Assembly.NonVacuityVertexBoundRed
import DISFact.Assembly.NonVacuityStruckBound

/-!
# [P5.V.1.X9] First vertex order: the Born graph of the UV value
-/

namespace DISFact.NonVac

open Complex Filter Set Topology MeasureTheory _root_.DISFact.GE _root_.DISFact.CtGraphs _root_.DISFact.RegionReal
  _root_.DISFact.HardKernelReal _root_.DISFact.PartonicEval _root_.DISFact.OrderTwo NonVacuityPdf _root_.DISFact.CatEarsResidue

/-- **[P5.V.1.X9.h7]** The region part of the UV value as a multiple of the region term of the Born graph. -/
theorem vtxRes_born (nf : ℕ) (f : Fin nf) (e : ℝ) (i : StructFn) {x : ℝ} (hx : 0 < x) (hx1 : x < 1) (Q : ℝ) :
    vtxRes e i x = vtxK * (handbagConst * (4 * Real.pi * (e : ℂ) ^ 2) * (regCoef i x * regPsi nf f x Q 0)) := by
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  have f3 : ((Nat.factorial 3 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have f6 : ((Nat.factorial 6 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  rw [regPsi_born nf f hx hx1]
  unfold vtxK handbagConst vtxRes ladN wL
  rw [wN_facts.2]
  push_cast
  generalize ((Nat.factorial 3 : ℕ) : ℂ) = n3 at *
  generalize ((Nat.factorial 6 : ℕ) : ℂ) = n6 at *
  simp only [div_eq_mul_inv, mul_inv, one_mul]
  have e3 : n3 * n3⁻¹ = 1 := mul_inv_cancel₀ f3
  have e6 : n6 * n6⁻¹ = 1 := mul_inv_cancel₀ f6
  have ep : (Real.pi : ℂ) * (Real.pi : ℂ)⁻¹ = 1 := mul_inv_cancel₀ hpi
  generalize n3⁻¹ = m3 at *
  generalize n6⁻¹ = m6 at *
  generalize ((2 * Real.pi : ℂ) ^ 4)⁻¹ = P4
  generalize (Real.pi : ℂ)⁻¹ = q at *
  linear_combination -(FR.CF * ((Nat.factorial 5 : ℕ) : ℂ)⁻¹ * ((Nat.factorial 12 : ℕ) : ℂ)⁻¹ * P4 * (e : ℂ) ^ 2 *
    regCoef i x * (1 - (x : ℂ)) ^ 2 * wF) * (e3 * (n6 * m6 * Real.pi * q) + e6 * (Real.pi * q) + ep)

/-- **[P5.V.1.X9.18] The Born graph** minus its region term is `O(1/Q²)`. -/
theorem vtxDB_bound (th : QCDTheory) (f : Fin th.nf) (e : ℝ) (i : StructFn) {x : ℝ} (hx : 0 < x) (hx1 : x < 1) :
    ∃ C : ℝ, ∀ Q, 0 < Q → ‖vtxDB th.nf f e i x Q‖ ≤ C * Q ^ (-2 : ℝ) := by
  obtain ⟨A, hA, h1⟩ := struckF_small th.nf f i hx hx1
  obtain ⟨S, hS, h2⟩ := struckS_bounds th.nf f i hx hx1
  obtain ⟨c, hc, h3⟩ := cB_bounds i hx hx1
  refine ⟨‖vtxK * (handbagConst * (4 * Real.pi * (e : ℂ) ^ 2))‖ * (A + c * S), fun Q hQ => ?_⟩
  have hq : 0 < nq x Q := (struck_dens_props th.nf f i hx hx1 hQ).1
  have hQ2 : 0 < Q ^ 2 := by positivity
  obtain ⟨c1, c2⟩ := coef_edge (nonVacuityScheme th).ct f i x Q 1 (ε := 0) (by norm_num)
  have w1 : (vtxW th.nf f i x Q 0).1 = cA i x Q := by
    rw [← c1]; unfold struckA; rw [sub_zero, mul_one]; rfl
  have w2 : (vtxW th.nf f i x Q 0).2 * ((edgeQuarkTarget th.nf f).P.minus : ℂ) ^ 2 = cB i x Q 0 := by
    rw [← c2]; rfl
  have q1 : -(photonMom (edgeQuarkTarget th.nf f).Pplus (edgeQuarkTarget th.nf f).m x Q).plus = nx x Q := by
    change - -(nx x Q * 1) = _
    rw [neg_neg, mul_one]
  have q2 : (photonMom (edgeQuarkTarget th.nf f).Pplus (edgeQuarkTarget th.nf f).m x Q).minus = nq x Q := by
    change Q ^ 2 / (2 * nx x Q * 1) = _
    rw [mul_one]; rfl
  have key : vtxDB th.nf f e i x Q = vtxK * (handbagConst * (4 * Real.pi * (e : ℂ) ^ 2)) *
      (struckF th.nf f i x Q 0 + cB i x Q 0 * struckS th.nf f x Q 0) := by
    unfold vtxDB
    dsimp only
    rw [w1, w2, q1, q2, vtxRes_born th.nf f e i hx hx1 Q, outPsi_linear (struckDens_edge th.nf f) hq _ _ le_rfl]
    unfold struckF struckS
    ring
  have hr : Q ^ (-2 : ℝ) = (Q ^ 2)⁻¹ := by rw [Real.rpow_neg hQ.le, Real.rpow_two]
  rw [key, norm_mul, hr, mul_assoc ‖_‖ (A + c * S)]
  refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans ?_) (norm_nonneg _)
  rw [norm_mul]
  calc _ ≤ A / Q ^ 2 + c / Q ^ 2 * S := add_le_add (h1 Q hQ 0 le_rfl (by linarith))
        (mul_le_mul (h3 Q hQ).1 ((h2 Q hQ).1 0 le_rfl) (norm_nonneg _) (by positivity))
    _ = _ := by rw [div_eq_mul_inv, div_eq_mul_inv]; ring

/-- **[P5.V.1.X9.19]** The third condition of [P5.V.1.X9.17] holds. -/
theorem epsSmall_vtxDB (th : QCDTheory) (f : Fin th.nf) (e : ℝ) (i : StructFn) {x : ℝ} (hx : 0 < x) (hx1 : x < 1) :
    EpsSmall fun Q _ => vtxDB th.nf f e i x Q := by
  obtain ⟨C, hC⟩ := vtxDB_bound th f e i hx hx1
  exact ⟨1, one_pos, -2, 2, two_pos, fun _ _ => ⟨C, (eventually_gt_atTop 0).mono fun Q hQ _ _ _ => hC Q hQ⟩,
    fun _ _ => ⟨C, (eventually_gt_atTop 0).mono fun Q hQ _ _ _ => hC Q hQ⟩⟩

/-- **[P5.V.1.X9.20] What is left for the first vertex order:** the two exact cuts minus their region terms are small at `ε ≠ 0`
([P5.V.1.X9.d9]). Then the order has the bound [P5.V.1.X4]. -/
theorem orderBound_first_of_epsSmall (th : QCDTheory) (hξ : th.gaugeParam = 1) (f : Fin th.nf)
    (h : ∀ (i : StructFn) (x : ℝ), 0 < x → x < 1 → EpsSmall (vtxDR th.nf f (th.charge f) i x) ∧
      EpsSmall (vtxDV th.nf f (th.charge f) i x)) : OrderBound th f .vertexFirst :=
  (orderBound_vertex_of_exact f hξ).1 (exactVertexLimit_first th hξ f fun i x hx hx1 =>
    ⟨(h i x hx hx1).1, (h i x hx hx1).2, epsSmall_vtxDB th f (th.charge f) i hx hx1⟩)

end DISFact.NonVac
