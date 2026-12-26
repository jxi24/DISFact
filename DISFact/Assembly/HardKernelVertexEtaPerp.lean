import DISFact.Assembly.HardKernelVertexEta
import DISFact.DimReg.SplitUVTerms

/-!
# The virtual vertex at finite `i0` with physical transverse dimensions (P4.h13.reg.e)

The region evaluator [GE.E29n] has `r = 2` physical transverse dimensions, `l_T² = |v|² + ρ²`. The transverse integral at
finite `η` and the limit `η → 0⁺` are the same as at `r = 0` (`HardKernelVertexEta.lean`), for every `r ≥ 1`.
-/

namespace DISFact.HardKernelReal

open Complex Filter Topology MeasureTheory Set

/-- **[P4.h13.reg.e7a] Two tadpoles with complex masses** `a`, `b` in the slit plane, with `r ≥ 1` parallel dimensions,
at `2 − 2ε` dimensions: the same value as [P4.h13.reg.e5c]. -/
theorem radialDimReg_two_tadpoles_parallel {r : ℕ} (hr : 1 ≤ r) {a b : ℂ} (ha : a ∈ slitPlane) (hb : b ∈ slitPlane)
    {ε : ℂ} (h0 : ε ≠ 0) (h1 : ‖ε‖ < 1) (A B : ℂ) :
    radialDimReg.integral (FR.transverseDim ε) r
        (fun v ρ => A / (((‖v‖ ^ 2 + ρ ^ 2 : ℝ) : ℂ) + b) + B / (((‖v‖ ^ 2 + ρ ^ 2 : ℝ) : ℂ) + a)) =
      (Real.pi : ℂ) ^ (1 - ε) * Gamma ε * (A * b ^ (-ε) + B * a ^ (-ε)) := by
  have hs : FR.transverseDim ε / 2 = 1 - ε := by simp [FR.transverseDim]; ring
  obtain ⟨ga, va⟩ := DR.splitGood_propagatorIntegrandC hr 0 1 ha
  obtain ⟨gb, vb⟩ := DR.splitGood_propagatorIntegrandC hr 0 1 hb
  have g0 := DR.splitGood_zero r
  have v0 := DR.radialDimReg_linear_of_good g0 g0 1
  obtain ⟨gB, _⟩ := DR.SplitGood.add_smul ga g0 B
  have vB := DR.radialDimReg_linear_of_good ga g0 B
  have vA := DR.radialDimReg_linear_of_good gb gB A
  have hf : (fun (v : EuclideanSpace ℝ (Fin r)) (ρ : ℝ) =>
      A / (((‖v‖ ^ 2 + ρ ^ 2 : ℝ) : ℂ) + b) + B / (((‖v‖ ^ 2 + ρ ^ 2 : ℝ) : ℂ) + a)) =
      A • DR.propagatorIntegrandC r 0 b 1 + (B • DR.propagatorIntegrandC r 0 a 1 + 0) := by
    funext v ρ
    simp only [DR.propagatorIntegrandC, cpow_neg_one, add_zero, Pi.add_apply, Pi.smul_apply, smul_eq_mul, div_eq_mul_inv]
  rw [hf]
  have hG : Gamma (1 - FR.transverseDim ε / 2) ≠ 0 := by
    rw [hs, show (1 : ℂ) - (1 - ε) = ε by ring]; exact SE.Gamma_ne_zero_of_norm_lt_one h0 h1
  have an : AnalyticAt ℂ (fun s : ℂ => (Real.pi : ℂ) ^ (s / 2) * Gamma (1 - s / 2) *
      (A * b ^ (s / 2 - 1) + B * a ^ (s / 2 - 1))) (FR.transverseDim ε) :=
    ((analyticAt_const.cpow (by fun_prop) (ofReal_mem_slitPlane.mpr Real.pi_pos)).mul
      (DR.analyticAt_Gamma_comp (g := fun s : ℂ => 1 - s / 2) (by fun_prop) hG)).mul
      ((analyticAt_const.mul (analyticAt_const.cpow (by fun_prop) hb)).add
        (analyticAt_const.mul (analyticAt_const.cpow (by fun_prop) ha)))
  have key := DR.eq_of_codiscrete_of_analyticAt (DR.meromorphicNFOn_radialDimReg r
    (A • DR.propagatorIntegrandC r 0 b 1 + (B • DR.propagatorIntegrandC r 0 a 1 + 0))) an ?_
  · rw [key, hs, show (1 : ℂ) - (1 - ε) = ε by ring, show (1 : ℂ) - ε - 1 = -ε by ring]
  filter_upwards [va, vb, v0, vB, vA] with s ha' hb' h0' hB hA
  have ha2 : radialDimReg.integral s r (DR.propagatorIntegrandC r 0 a 1) = DR.tadpoleC s 1 a := ha'
  have hb2 : radialDimReg.integral s r (DR.propagatorIntegrandC r 0 b 1) = DR.tadpoleC s 1 b := hb'
  have h02 : radialDimReg.integral s r 0 = 0 := by
    rw [smul_zero, add_zero, one_mul] at h0'
    exact left_eq_add.1 h0'
  rw [hA, hB, ha2, hb2, h02, DR.tadpoleC, DR.tadpoleC, Gamma_one]
  ring

/-- **[P4.h13.reg.e7b] The transverse integral at finite `η`** with `r ≥ 1` physical dimensions, `l_T² = |v|² + ρ²`. -/
theorem radialDimReg_vertexM_eta_parallel {r : ℕ} (hr : 1 ≤ r) (s : Bool) {Q x : ℝ} (hQ : 0 < Q)
    (hx : x ∈ Ioo (0 : ℝ) 1) {ε : ℂ} (h0 : ε ≠ 0) (h1 : ‖ε‖ < 1) {η : ℝ} (hη : 0 < η) :
    radialDimReg.integral (FR.transverseDim ε) r
        (fun v ρ => ∫ lm : ℝ, vertexM s Q x (‖v‖ ^ 2 + ρ ^ 2) ε η lm) =
      -8 * Real.pi * sgI s * Q ^ 2 * (1 - ε) * ((Real.pi : ℂ) ^ (1 - ε) * Gamma ε) *
        vertexEta (Q ^ 2) ε (-(sgI s * η)) x := by
  obtain ⟨_, hi⟩ := etaShift_facts s hη
  have hf : (fun (v : EuclideanSpace ℝ (Fin r)) (ρ : ℝ) => ∫ lm : ℝ, vertexM s Q x (‖v‖ ^ 2 + ρ ^ 2) ε η lm) =
      fun v ρ => (-8 * Real.pi * sgI s * Q ^ 2 * (1 - ε) *
          -(vertexN2 (Q ^ 2) ε (-(sgI s * η)) x / ((x * (1 - x) * Q ^ 2 : ℝ) : ℂ))) /
            (((‖v‖ ^ 2 + ρ ^ 2 : ℝ) : ℂ) + (((x * (1 - x) * Q ^ 2 : ℝ) : ℂ) + -(sgI s * η))) +
        (-8 * Real.pi * sgI s * Q ^ 2 * (1 - ε) *
          (vertexN1 (Q ^ 2) ε (-(sgI s * η)) x / ((x * (1 - x) * Q ^ 2 : ℝ) : ℂ))) /
            (((‖v‖ ^ 2 + ρ ^ 2 : ℝ) : ℂ) + -(sgI s * η)) := by
    funext v ρ
    rw [integral_vertexM s _ hQ hx ε hη]
    ring
  rw [hf, radialDimReg_two_tadpoles_parallel hr (mem_slitPlane_iff.2 (Or.inr hi))
    (mem_slitPlane_iff.2 (Or.inr (by rwa [add_im, ofReal_im, zero_add]))) h0 h1, vertexEta]
  ring

/-- **[P4.h13.reg.e8a] Support of the `l⁻` integral** (left of the cut): it vanishes for `x < 0` and for `x > 1`, where all
poles lie on one side of the real axis. -/
theorem integral_vertexMinus_eq_zero {Q x : ℝ} (R : ℝ) (hQ : 0 < Q) (hx : x < 0 ∨ 1 < x) (ε : ℂ) {η : ℝ}
    (hη : 0 < η) : ∫ lm : ℝ, vertexMinus Q x R ε η lm = 0 := by
  let X : Fin 3 → ℝ := ![x, x - 1, x]
  let r : Fin 3 → ℝ := ![0, 0, 0]
  let E : Fin 3 → ℝ := ![R, R, R + x * Q ^ 2]
  have hx0 : x ≠ 0 := by
    rcases hx with h | h <;> [exact h.ne; exact (by linarith : (0 : ℝ) < x).ne']
  have hx1 : x - 1 ≠ 0 := by rcases hx with h | h <;> [exact (by linarith : x - 1 < 0).ne; exact (sub_pos.2 h).ne']
  have hX : ∀ j, X j ≠ 0 := by
    intro j; fin_cases j
    exacts [hx0, hx1, hx0]
  have hxC : (x : ℂ) ≠ 0 := by exact_mod_cast hx0
  have him : -η / (2 * x) ≠ -η / (2 * (x - 1)) := by
    intro h
    rw [div_eq_div_iff (mul_ne_zero two_ne_zero hx0) (mul_ne_zero two_ne_zero hx1)] at h
    exact hη.ne' (by linarith)
  have h01 : LF.lfPole (X 0) (r 0) (E 0) η ≠ LF.lfPole (X 1) (r 1) (E 1) η := by
    intro h
    have h' := congrArg Complex.im h
    rw [LF.lfPole_im, LF.lfPole_im] at h'
    exact him h'
  have h21 : LF.lfPole (X 2) (r 2) (E 2) η ≠ LF.lfPole (X 1) (r 1) (E 1) η := by
    intro h
    have h' := congrArg Complex.im h
    rw [LF.lfPole_im, LF.lfPole_im] at h'
    exact him h'
  have h02 : LF.lfPole (X 0) (r 0) (E 0) η ≠ LF.lfPole (X 2) (r 2) (E 2) η := by
    intro h
    have h' : -((0 : ℝ) : ℂ) + ((R : ℂ) - η * I) / (2 * x) =
        -((0 : ℝ) : ℂ) + (((R + x * Q ^ 2 : ℝ) : ℂ) - η * I) / (2 * x) := h
    have h2 := add_left_cancel h'
    rw [div_left_inj₀ (mul_ne_zero two_ne_zero hxC)] at h2
    have h3 : R = R + x * Q ^ 2 := ofReal_injective (sub_left_injective h2)
    exact mul_ne_zero hx0 (pow_pos hQ 2).ne' (by linarith)
  have hinj : Function.Injective fun j => LF.lfPole (X j) (r j) (E j) η := by
    intro i j h
    dsimp only at h
    fin_cases i <;> fin_cases j
    exacts [rfl, absurd h h01, absurd h h02, absurd h.symm h01, rfl, absurd h.symm h21, absurd h.symm h02,
      absurd h h21, rfl]
  let A1 : ℂ := 8 * (1 - ε) * (2 * Q ^ 2 + ε * Q ^ 2 * (2 * x) - 2 * x * Q ^ 2)
  let A0 : ℂ := 8 * (1 - ε) * (-Q ^ 4 + Q ^ 4 * x - ε * Q ^ 2 * R)
  have hdeg : (Polynomial.C A1 * Polynomial.X + Polynomial.C A0 : Polynomial ℂ).natDegree + 2 ≤ 3 := by
    have := Polynomial.natDegree_linear_le (a := A1) (b := A0)
    omega
  have hsign : (∀ j, 0 < X j) ∨ ∀ j, X j < 0 := by
    rcases hx with h | h
    · right; intro j; fin_cases j
      exacts [h, show x - 1 < 0 by linarith, h]
    · left; intro j; fin_cases j
      exacts [show 0 < x by linarith, show 0 < x - 1 by linarith, show 0 < x by linarith]
  rw [← LF.integral_lfLoop_eq_zero X r E η hη hX hinj _ hdeg hsign]
  congr 1
  funext t
  rw [Fin.prod_univ_three]
  simp only [vertexMinus, Model.SM.feynmanDenom, Chain.i0Sign, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_X, ite_true]
  refine congrArg₂ (· / ·) ?_ ?_
  · simp only [A1, A0]; ring
  · change _ = (2 * (x : ℂ) * ((t : ℂ) + ((0 : ℝ) : ℂ)) - R + η * I) *
      (2 * ((x - 1 : ℝ) : ℂ) * ((t : ℂ) + ((0 : ℝ) : ℂ)) - R + η * I) *
      (2 * (x : ℂ) * ((t : ℂ) + ((0 : ℝ) : ℂ)) - ((R + x * Q ^ 2 : ℝ) : ℂ) + η * I)
    push_cast; ring

/-- **[P4.h13.reg.e8b]** The support on either side of the cut. -/
theorem integral_vertexM_eq_zero (s : Bool) {Q x : ℝ} (R : ℝ) (hQ : 0 < Q) (hx : x < 0 ∨ 1 < x) (ε : ℂ) {η : ℝ}
    (hη : 0 < η) : ∫ lm : ℝ, vertexM s Q x R ε η lm = 0 := by
  cases s
  · simp only [vertexM, Bool.false_eq_true, ite_false]
    rw [integral_conj, integral_vertexMinus_eq_zero R hQ hx _ hη, map_zero]
  · simpa only [vertexM, ite_true] using integral_vertexMinus_eq_zero R hQ hx ε hη

/-- **[P4.h13.reg.e8c] The Lebesgue `l⁺` integral over `ℝ`** of the region evaluator reduces to `0 < x < 1`. -/
theorem integral_radialDimReg_vertexM_support (r : ℕ) (s : Bool) {Q : ℝ} (hQ : 0 < Q) (ε : ℂ) {η : ℝ}
    (hη : 0 < η) :
    ∫ x : ℝ, radialDimReg.integral (FR.transverseDim ε) r
        (fun v ρ => ∫ lm : ℝ, vertexM s Q x (‖v‖ ^ 2 + ρ ^ 2) ε η lm) =
      ∫ x in Ioo (0 : ℝ) 1, radialDimReg.integral (FR.transverseDim ε) r
        (fun v ρ => ∫ lm : ℝ, vertexM s Q x (‖v‖ ^ 2 + ρ ^ 2) ε η lm) := by
  have hz : ∀ z : ℂ, radialDimReg.integral z r 0 = 0 := by
    have v0 := DR.radialDimReg_linear_of_good (DR.splitGood_zero r) (DR.splitGood_zero r) 1
    intro z
    refine DR.eq_of_codiscrete_of_analyticAt (G := fun _ => 0) (DR.meromorphicNFOn_radialDimReg r 0) analyticAt_const ?_
    filter_upwards [v0] with w hw
    rw [smul_zero, add_zero, one_mul] at hw
    exact left_eq_add.1 hw
  rw [← integral_Icc_eq_integral_Ioo]
  refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_).symm
  have hx' : x < 0 ∨ 1 < x := by
    by_contra h
    push Not at h
    exact hx ⟨h.1, h.2⟩
  have hf : (fun (v : EuclideanSpace ℝ (Fin r)) (ρ : ℝ) => ∫ lm : ℝ, vertexM s Q x (‖v‖ ^ 2 + ρ ^ 2) ε η lm) = 0 := by
    funext v ρ
    exact integral_vertexM_eq_zero s _ hQ hx' ε hη
  rw [hf, hz]

/-- **[P4.h13.reg.e7] The limit `η → 0⁺`** [P4.h13.reg.e6] with `r ≥ 1` physical transverse dimensions, as in the region
evaluator [GE.E29n] (`r = 2`). -/
theorem tendsto_vertexFormFactor_parallel {r : ℕ} (hr : 1 ≤ r) (s : Bool) (μ : ℝ) {Q : ℝ} (hQ : 0 < Q) {ε : ℂ}
    (h0 : ε.re < 0) (h1 : ‖ε‖ < 1) :
    Tendsto (fun η : ℝ => 2 * (Real.pi : ℂ) * FR.loopFactor ε * FR.couplingSqFactor μ ε * FR.CF *
        ∫ x in Ioo (0 : ℝ) 1, radialDimReg.integral (FR.transverseDim ε) r
          (fun v ρ => ∫ lm : ℝ, vertexM s Q x (‖v‖ ^ 2 + ρ ^ 2) ε η lm)) (𝓝[>] 0)
      (𝓝 (-8 * Real.pi * sgI s * Q ^ 2 * (1 - ε) * PartonicV.vertexFormFactor radialDimReg μ (Q ^ 2) ε)) := by
  have hε : ε ≠ 0 := fun h => by simp [h] at h0
  refine (tendsto_vertexFormFactor s μ hQ h0 h1).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with η hη
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
  rw [radialDimReg_vertexM_eta s hQ hx hε h1 hη, radialDimReg_vertexM_eta_parallel hr s hQ hx hε h1 hη]

end DISFact.HardKernelReal
