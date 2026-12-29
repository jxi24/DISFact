import DISFact.Assembly.NonVacuityStruckBoundDens
import DISFact.Assembly.NonVacuityStruckAll
import DISFact.Assembly.NonVacuityLowAssembly

/-!
# [P5.V.1.S5] The struck-line limit is power suppressed

`struckLim_isBigO`: `struckLim = O(1/Q)` at fixed `0 < x < 1` and `μ`. (Its true size is `log Q/Q²`; any power is enough.)
`struck_family_bound`: the struck-line case of `FamilyBound` [P5.V.1.Z5.d1].
-/

namespace DISFact.NonVac

open Complex Filter Set Topology MeasureTheory Asymptotics

/-- **[P5.V.1.S5.e1]** From `a ≤ M/Q²` and `a ≤ M Q K^{1/2}` to a bound with a small power of `K/Q²`. -/
theorem interp_bound {a M Q K : ℝ} (ha : 0 ≤ a) (hM : 0 ≤ M) (hQ : 0 < Q) (hK : 0 < K) (h1 : a ≤ M / Q ^ 2)
    (h2 : a ≤ M * Q * K ^ (1 / 2 : ℝ)) : a ≤ M / Q * (1 / Q ^ 2) ^ (1 / 8 : ℝ) * K ^ (1 / 8 : ℝ) := by
  have hQ2 : 0 < Q ^ 2 := by positivity
  rw [mul_assoc, ← Real.mul_rpow (by positivity) hK.le]
  refine le_of_pow_le_pow_left₀ (n := 8) (by norm_num) (by positivity) ?_
  have e1 : ((1 / Q ^ 2 * K) ^ (1 / 8 : ℝ)) ^ 8 = 1 / Q ^ 2 * K := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  have e2 : (K ^ (1 / 2 : ℝ)) ^ 2 = K := by rw [← Real.sqrt_eq_rpow, Real.sq_sqrt hK.le]
  have a1 : a ^ 6 ≤ (M / Q ^ 2) ^ 6 := pow_le_pow_left₀ ha h1 6
  have a2 : a ^ 2 ≤ (M * Q * K ^ (1 / 2 : ℝ)) ^ 2 := pow_le_pow_left₀ ha h2 2
  calc a ^ 8 = a ^ 6 * a ^ 2 := by ring
    _ ≤ (M / Q ^ 2) ^ 6 * (M * Q * K ^ (1 / 2 : ℝ)) ^ 2 := mul_le_mul a1 a2 (by positivity) (by positivity)
    _ = (M / Q ^ 2) ^ 6 * ((M * Q) ^ 2 * K) := by rw [mul_pow (M * Q), e2]
    _ = (M / Q * (1 / Q ^ 2 * K) ^ (1 / 8 : ℝ)) ^ 8 := by rw [mul_pow (M / Q), e1]; field_simp

section Const

variable (nf : ℕ) (f : Fin nf) (i : StructFn) {x : ℝ} (hx : 0 < x) (hx1 : x < 1)

include hx hx1 in
/-- **[P5.V.1.S5.e2]** The constant term of the metric mode is `O(1/Q)`. -/
theorem mellinConst_struckF_le : ∃ C, 0 ≤ C ∧ ∀ Q, 1 ≤ Q →
    ‖mellinConst (struckF nf f i x Q) (2 * nq x Q)‖ ≤ C / Q := by
  obtain ⟨A, hA, h1⟩ := struckF_small nf f i hx hx1
  obtain ⟨H, hH, h2⟩ := struckF_holder nf f i hx hx1
  have hc : 1 ≤ 1 / x + 1 := by have : 0 ≤ 1 / x := by positivity
                                linarith
  refine ⟨8 * (2 * A + H) * (1 / x + 1), by positivity, fun Q hQ1 => ?_⟩
  have hQ : 0 < Q := by linarith
  have hQ2 : 0 < Q ^ 2 := by positivity
  obtain ⟨hq, hz⟩ := struck_dens_props nf f i hx hx1 hQ
  have hB : 0 < 2 * nq x Q := by linarith
  have hh : ∀ K, 0 < K → K < 2 * nq x Q → ‖struckF nf f i x Q K - struckF nf f i x Q 0‖ ≤
      (2 * A + H) / Q * (1 / Q ^ 2) ^ (1 / 8 : ℝ) * K ^ (1 / 8 : ℝ) := fun K hK hK2 => by
    refine interp_bound (norm_nonneg _) (by positivity) hQ hK ?_ ((h2 Q hQ1 K hK).trans ?_)
    · refine (norm_sub_le _ _).trans ((add_le_add (h1 Q hQ K hK.le hK2.le) (h1 Q hQ 0 le_rfl hB.le)).trans ?_)
      rw [← add_div]
      exact div_le_div_of_nonneg_right (by linarith) hQ2.le
    · gcongr
      linarith
  refine (norm_mellin_const_le hB (by norm_num : (0 : ℝ) < 1 / 8) (fun K hK => (hz K hK).2.2.2) hh).trans ?_
  have e : (1 / Q ^ 2) ^ (1 / 8 : ℝ) * (2 * nq x Q) ^ (1 / 8 : ℝ) ≤ 1 / x + 1 := by
    rw [← Real.mul_rpow (by positivity) hB.le]
    have h3 : 1 / Q ^ 2 * (2 * nq x Q) ≤ 1 / x + 1 := by
      rw [one_div_mul_eq_div, div_le_iff₀ hQ2]; exact (cutoff_bounds hx hx1 hQ1).2.1
    refine (Real.rpow_le_rpow (by positivity) h3 (by norm_num)).trans ?_
    conv_rhs => rw [← Real.rpow_one (1 / x + 1)]
    exact Real.rpow_le_rpow_of_exponent_le hc (by norm_num)
  calc _ = 8 * ((2 * A + H) / Q) * ((1 / Q ^ 2) ^ (1 / 8 : ℝ) * (2 * nq x Q) ^ (1 / 8 : ℝ)) := by ring
    _ ≤ 8 * ((2 * A + H) / Q) * (1 / x + 1) := by gcongr
    _ = _ := by ring

include hx hx1 in
/-- **[P5.V.1.S5.e3]** The constant term of the momenta mode is `O(Q)`. -/
theorem mellinConst_struckS_le : ∃ C, 0 ≤ C ∧ ∀ Q, 1 ≤ Q →
    ‖mellinConst (struckS nf f x Q) (2 * nq x Q)‖ ≤ C * Q := by
  obtain ⟨C, hC, h⟩ := struckS_bounds nf f .F1 hx hx1
  refine ⟨2 * C * (1 / x + 1), by positivity, fun Q hQ1 => ?_⟩
  have hQ : 0 < Q := by linarith
  obtain ⟨hq, hz⟩ := struck_dens_props nf f .F1 hx hx1 hQ
  refine (norm_mellin_const_le (by linarith) (by norm_num : (0 : ℝ) < 1 / 2) (fun K hK => (hz K hK).2.1)
    fun K hK _ => (h Q hQ).2 K hK).trans ?_
  have := mul_le_mul_of_nonneg_left (cutoff_bounds hx hx1 hQ1).2.2 hC
  calc _ = 2 * (C * (2 * nq x Q) ^ (1 / 2 : ℝ)) := by ring
    _ ≤ 2 * (C * ((1 / x + 1) * Q)) := by linarith
    _ = _ := by ring

include hx hx1 in
/-- **[P5.V.1.S5.t4] The struck-line limit is `O(1/Q)`** at fixed `x` and `μ`. -/
theorem struckLim_isBigO (e μ : ℝ) :
    (fun Q => struckLim e nf f i x Q μ) =O[atTop] powerScale 1 1 0 := by
  have hp : powerScale 1 1 0 = fun Q : ℝ => Q⁻¹ := by funext Q; simp [powerScale]
  rw [hp]
  obtain ⟨A, -, hF⟩ := struckF_small nf f i hx hx1
  obtain ⟨S, -, hS⟩ := struckS_bounds nf f i hx hx1
  obtain ⟨c, -, hc⟩ := cB_bounds i hx hx1
  obtain ⟨C₁, -, hM1⟩ := mellinConst_struckF_le nf f i hx hx1
  obtain ⟨C₂, -, hM2⟩ := mellinConst_struckS_le nf f hx hx1
  have ev := eventually_ge_atTop (1 : ℝ)
  have p2 : ∀ Q : ℝ, ‖(Q ^ 2)⁻¹‖ = (Q ^ 2)⁻¹ := fun Q => by rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  -- products of the scales
  have s1 : (fun Q : ℝ => (Q ^ 2)⁻¹ * Q) =O[atTop] fun Q : ℝ => Q⁻¹ :=
    IsBigO.of_bound 1 (ev.mono fun Q hQ => by
      have : (Q ^ 2)⁻¹ * Q = Q⁻¹ := by field_simp
      rw [this, one_mul])
  have s2 : (fun Q : ℝ => (Q ^ 2)⁻¹) =O[atTop] fun Q : ℝ => Q⁻¹ :=
    IsBigO.of_bound 1 (ev.mono fun Q hQ => by
      have h0 : 0 < Q := by linarith
      rw [p2, one_mul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 h0)]
      exact inv_anti₀ h0 (by nlinarith))
  -- the pieces
  have bF : (fun Q => struckF nf f i x Q 0) =O[atTop] fun Q : ℝ => (Q ^ 2)⁻¹ :=
    IsBigO.of_bound A (ev.mono fun Q hQ => by
      have h0 : 0 < Q := by linarith
      rw [p2, ← div_eq_mul_inv]
      exact hF Q h0 0 le_rfl (by linarith [(struck_dens_props nf f i hx hx1 h0).1]))
  have bS : (fun Q => struckS nf f x Q 0) =O[atTop] fun _ : ℝ => (1 : ℝ) :=
    IsBigO.of_bound S (ev.mono fun Q hQ => by
      rw [norm_one, mul_one]; exact (hS Q (by linarith)).1 0 le_rfl)
  have bB : (fun Q => cB i x Q 0) =O[atTop] fun Q : ℝ => (Q ^ 2)⁻¹ :=
    IsBigO.of_bound c (ev.mono fun Q hQ => by rw [p2, ← div_eq_mul_inv]; exact (hc Q (by linarith)).1)
  have bB' : (fun Q => deriv (cB i x Q) 0) =O[atTop] fun Q : ℝ => (Q ^ 2)⁻¹ :=
    IsBigO.of_bound c (ev.mono fun Q hQ => by rw [p2, ← div_eq_mul_inv]; exact (hc Q (by linarith)).2)
  have m1 : (fun Q => mellinConst (struckF nf f i x Q) (2 * nq x Q)) =O[atTop] fun Q : ℝ => Q⁻¹ :=
    IsBigO.of_bound C₁ (ev.mono fun Q hQ => by
      rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.2 (by linarith)), ← div_eq_mul_inv]; exact hM1 Q hQ)
  have m2 : (fun Q => mellinConst (struckS nf f x Q) (2 * nq x Q)) =O[atTop] fun Q : ℝ => Q :=
    IsBigO.of_bound C₂ (ev.mono fun Q hQ => by
      rw [Real.norm_eq_abs, abs_of_nonneg (by linarith)]; exact hM2 Q hQ)
  have bL : (fun Q => ((Real.log (2 * nq x Q) : ℝ) : ℂ)) =O[atTop] fun Q : ℝ => Q :=
    IsBigO.of_bound (2 * (1 / x + 1)) (ev.mono fun Q hQ => by
      obtain ⟨k1, -, k3⟩ := cutoff_bounds hx hx1 hQ
      have k0 : 1 ≤ 2 * nq x Q := (one_le_pow₀ hQ).trans k1
      rw [norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg k0), abs_of_nonneg (by linarith)]
      refine (Real.log_le_rpow_div (by linarith) (by norm_num : (0 : ℝ) < 1 / 2)).trans ?_
      calc _ = 2 * (2 * nq x Q) ^ (1 / 2 : ℝ) := by ring
        _ ≤ 2 * ((1 / x + 1) * Q) := by linarith
        _ = _ := by ring)
  have bT : (fun Q => struckF nf f i x Q 0 + cB i x Q 0 * struckS nf f x Q 0) =O[atTop] fun Q : ℝ => (Q ^ 2)⁻¹ :=
    bF.add ((bB.mul bS).congr_right fun Q => mul_one _)
  have b1 : (fun _ : ℝ => (1 : ℝ)) =O[atTop] fun Q : ℝ => Q :=
    IsBigO.of_bound 1 (ev.mono fun Q hQ => by
      rw [norm_one, one_mul, Real.norm_eq_abs, abs_of_nonneg (by linarith)]; exact hQ)
  have cst : ∀ k : ℂ, (fun _ : ℝ => k) =O[atTop] fun Q : ℝ => Q := fun k => (isBigO_const_const k one_ne_zero _).trans b1
  -- the sum
  have t1 := (m1.add ((bB.mul m2).trans s1)).const_mul_left (struckN (struckC e) 0)
  have t2 := (((bT.const_mul_left (struckN (struckC e) 0)).const_mul_left (Real.pi : ℂ)⁻¹).const_mul_left
    (deriv CatEarsResidue.poleFactor 0)).trans s2
  have t3 := ((((cst (deriv (fun ε => FR.couplingFactor μ ε 2 * struckN (struckC e) ε) 0)).sub
    (bL.const_mul_left (struckN (struckC e) 0))).mul bT).congr_right fun Q => mul_comm _ _).trans s1
  have t4 := (((bB'.mul bS).congr_right fun Q => mul_one _).const_mul_left (struckN (struckC e) 0)).trans s2
  exact t1.add ((t2.sub t3).sub t4)

end Const

/-- **[P5.V.1.S5] The struck-line case of `FamilyBound`** [P5.V.1.Z5.d1]: the cut sum of a struck-line forward graph has a
limit at every `Q > 0`, and the limit is power suppressed. -/
theorem struck_family_bound {th : QCDTheory} (hξ : th.gaugeParam = 1) (f : Fin th.nf) (i : StructFn)
    (x : Set.Ioo (0 : ℝ) 1) (μr : ℝ) (hμ : 0 < μr) (G : FGraph th.nf) {T p q y z : Fin G.nV}
    (H : HasQuarkOrder G f .struck T p q y z) :
    ∃ L : ℝ → ℂ, (∃ p > (0 : ℝ), ∃ N : ℕ, L =O[atTop] powerScale (edgeQuarkTarget th.nf f).m p N) ∧
      ∀ Q, 0 < Q → Tendsto (fun ε => ∑ s ∈ cutsOf th.nf 2 G,
        remainderValueDExt radialDimReg th (nonVacuityScheme th).ct (edgeQuarkTarget th.nf f) ⟨G, s⟩ i x Q μr ε)
          (𝓝[≠] 0) (𝓝 (L Q)) :=
  ⟨fun Q => struckLim (th.charge f) th.nf f i x Q μr,
    ⟨1, one_pos, 0, struckLim_isBigO th.nf f i x.2.1 x.2.2 (th.charge f) μr⟩,
    struck_limit f i hξ (nonVacuityScheme th) x.2.1 x.2.2 hμ H fun Q ε _ hs hc =>
      NonVacuityZero.remainder_eq_zero_of_not_cutSides _ f H hs hc i x Q μr ε⟩

end DISFact.NonVac
