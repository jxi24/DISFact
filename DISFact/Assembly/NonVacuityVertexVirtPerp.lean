import DISFact.Assembly.NonVacuityVertexVirtHard
import DISFact.Assembly.NonVacuityVertexVirtParam
import DISFact.Assembly.HardKernelVertexEtaPerp

/-!
# [P5.V.1.X5] The transverse integral of the exact virtual vertex cut at finite `η`

The integral over `(v, ρ)` in `2 - 2ε` dimensions of a monomial `∏ₗ ⟨eₗ, v⟩ ρ^{2m}` over the two denominators
`virtDn (c₁ kT)`, `virtDn (c₂ kT)`. It follows from the hard loop [P0.Ha], which holds for every admissible numerator, so no
exchange of the regulated integral with the Feynman parameter is needed. The poles are the factors `Γ(1 + ε - m - |S|/2)`.
-/

namespace DISFact.NonVac

open Complex Filter Set Topology MeasureTheory _root_.DISFact.DR

variable {K : ℕ}

/-- **[P5.V.1.X5.d21]** The centres of the two denominators, with the sign of [P0.H.d2]. -/
noncomputable def virtP (c₁ c₂ : ℝ) (kT : EuclideanSpace ℝ (Fin 2)) : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![-(c₁ • kT), -(c₂ • kT)]

/-- **[P5.V.1.X5.d22]** The masses of the two denominators. -/
noncomputable def virtMu (Δ₁ Δ₂ η : ℝ) : Fin 2 → ℂ := ![(Δ₁ : ℂ) - η * I, (Δ₂ : ℂ) - η * I]

/-- **[P5.V.1.X5.h20]** At finite `η` the masses are in the lower half plane. -/
theorem virtMu_mem (Δ₁ Δ₂ : ℝ) {η : ℝ} (hη : 0 < η) (i : Fin 2) : virtMu Δ₁ Δ₂ η i ∈ lowerSlit := by
  fin_cases i <;> exact Or.inl (by simp [virtMu, hη])

/-- **[P5.V.1.X5.d23]** The Feynman integral of the term `S`, in one parameter `τ`. -/
noncomputable def virtJ (e : Fin K → EuclideanSpace ℝ (Fin 2)) (c₁ c₂ Δ₁ Δ₂ η : ℝ) (kT : EuclideanSpace ℝ (Fin 2))
    (S : Finset (Fin K)) (w : ℂ) : ℂ :=
  ∫ τ in Ioo (0 : ℝ) 1, (∏ l ∈ Finset.univ \ S, (((τ * c₁ + (1 - τ) * c₂) * inner ℝ (e l) kT : ℝ) : ℂ)) *
    (((τ * Δ₁ + (1 - τ) * Δ₂ + τ * (1 - τ) * (c₁ - c₂) ^ 2 * ‖kT‖ ^ 2 : ℝ) : ℂ) - η * I) ^ w

/-- **[P5.V.1.X5.h21]** The simplex integral of the hard loop for two denominators is [P5.V.1.X5.d23]. -/
theorem hardLoopJ_two (e : Fin K → EuclideanSpace ℝ (Fin 2)) (c₁ c₂ Δ₁ Δ₂ : ℝ) {η : ℝ} (hη : 0 < η)
    (kT : EuclideanSpace ℝ (Fin 2)) (S : Finset (Fin K)) (a s : ℂ) :
    hardLoopJ a (virtP c₁ c₂ kT) (virtMu Δ₁ Δ₂ η) (fun _ => 1) e S s =
      virtJ e c₁ c₂ Δ₁ Δ₂ η kT S (((2 + S.card : ℕ) : ℂ) / 2 - hardLoopC 2 a (fun _ : Fin 2 => 1) s) := by
  have hb : ∀ i : Fin 2, 0 < ((fun _ => 1 : Fin 2 → ℂ) i).re := fun _ => by simp
  obtain ⟨hφm, hMm, Cφ, lo, hi, hlo, hφ, hM⟩ := hardLoop_simplex_hyps (virtP c₁ c₂ kT) (virtMu_mem Δ₁ Δ₂ hη) e S
  unfold hardLoopJ virtJ
  rw [integral_simplexMeasure_succ 0 (integrable_simplexPow hb hφm hMm hlo hφ hM _)]
  refine setIntegral_congr_fun measurableSet_Ioo fun τ _ => ?_
  simp only [simplexMeasure]
  rw [integral_dirac]
  have e0 : simplexSplit 0 (fun _ => (1 : ℝ)) τ 0 = τ := by
    simpa using simplexSplit_last_castSucc 0 (fun _ => (1 : ℝ)) τ
  have e1 : simplexSplit 0 (fun _ => (1 : ℝ)) τ 1 = 1 - τ := by
    simpa using simplexSplit_last 0 (fun _ => (1 : ℝ)) τ
  have hP : feynP (virtP c₁ c₂ kT) (simplexSplit 0 (fun _ => (1 : ℝ)) τ) = -((τ * c₁ + (1 - τ) * c₂) • kT) := by
    unfold feynP
    rw [Fin.sum_univ_two, e0, e1]
    simp only [virtP, Matrix.cons_val_zero, Matrix.cons_val_one]
    module
  have hMv : feynM (virtP c₁ c₂ kT) (virtMu Δ₁ Δ₂ η) (simplexSplit 0 (fun _ => (1 : ℝ)) τ) =
      ((τ * Δ₁ + (1 - τ) * Δ₂ + τ * (1 - τ) * (c₁ - c₂) ^ 2 * ‖kT‖ ^ 2 : ℝ) : ℂ) - η * I := by
    unfold feynM feynMassC
    rw [hP, Fin.sum_univ_two, Fin.sum_univ_two, e0, e1]
    simp only [virtP, virtMu, Matrix.cons_val_zero, Matrix.cons_val_one, norm_neg, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    push_cast
    ring
  rw [hMv]
  simp only [feynWeight, feynCoef, hP, sub_self, cpow_zero, Finset.prod_const_one, inner_neg_right, real_inner_smul_right,
    ofReal_neg, neg_neg, one_mul, ofReal_one]

/-- **[P5.V.1.X5.d24]** `Γ(z + m)/Γ(z)` as a polynomial. -/
noncomputable def risePoly (m : ℕ) (z : ℂ) : ℂ := ∏ i ∈ Finset.range m, (z + i)

/-- **[P5.V.1.X5.h22]** The quotient of Gamma functions. -/
theorem gamma_div_eq_risePoly (m : ℕ) {z : ℂ} (hz : ∀ n : ℕ, z ≠ -n) : Gamma (z + m) / Gamma z = risePoly m z := by
  have h0 := Gamma_ne_zero hz
  rw [div_eq_iff h0]
  induction m with
  | zero => simp [risePoly]
  | succ m ih =>
    have h1 : z + m ≠ 0 := fun h => hz m (by linear_combination h)
    rw [show z + ((m + 1 : ℕ) : ℂ) = (z + m) + 1 by push_cast; ring, Gamma_add_one _ h1, ih, risePoly, risePoly,
      Finset.prod_range_succ]
    ring

/-- **[P5.V.1.X5.d25] The value of the transverse integral** of the monomial `∏ₗ ⟨eₗ, v⟩ ρ^{2m}`. -/
noncomputable def virtPerp (m : ℕ) (e : Fin K → EuclideanSpace ℝ (Fin 2)) (c₁ c₂ Δ₁ Δ₂ η : ℝ)
    (kT : EuclideanSpace ℝ (Fin 2)) (ε : ℂ) : ℂ :=
  (Real.pi : ℂ) ^ (-ε) * risePoly m (-ε) * ∑ S ∈ (Finset.univ : Finset (Fin K)).powerset,
    sphereMoment e S * (Gamma (1 + S.card / 2) / 2) * Gamma (1 + ε - m - S.card / 2) *
      virtJ e c₁ c₂ Δ₁ Δ₂ η kT S (S.card / 2 + m - 1 - ε)

/-- **[P5.V.1.X5.h23]** A half integer shift of a small nonzero `ε` is not a pole of `Γ`. -/
theorem gamma_arg_ne {ε : ℂ} (h0 : ε ≠ 0) (h1 : ‖ε‖ < 1 / 2) (m j n : ℕ) : 1 + ε - m - j / 2 ≠ -(n : ℂ) := by
  intro h
  have h2 : ε = (((2 * m + j - 2 * n - 2 : ℤ) : ℝ) / 2 : ℝ) := by push_cast; linear_combination h
  rw [h2, norm_real, Real.norm_eq_abs, abs_div, abs_two, div_lt_div_iff_of_pos_right two_pos] at h1
  have h3 : |(2 * m + j - 2 * n - 2 : ℤ)| < 1 := by exact_mod_cast h1
  rw [Int.abs_lt_one_iff] at h3
  exact h0 (by rw [h2, h3]; simp)

set_option maxHeartbeats 1600000 in
/-- **[P5.V.1.X5.j1] The transverse integral at finite `η`:** for every `0 < |ε| < 1/2` the regulated integral of
`∏ₗ ⟨eₗ, v⟩ ρ^{2m} / (virtDn (c₁ kT) · virtDn (c₂ kT))` is [P5.V.1.X5.d25]. There is no exceptional set of `ε`.
The regulated integral is analytic at this dimension, and the integrand is good. -/
theorem radialDimReg_virt (m : ℕ) (e : Fin K → EuclideanSpace ℝ (Fin 2)) (c₁ c₂ Δ₁ Δ₂ : ℝ) {η : ℝ} (hη : 0 < η)
    (kT : EuclideanSpace ℝ (Fin 2)) {ε : ℂ} (h0 : ε ≠ 0) (h1 : ‖ε‖ < 1 / 2) :
    radialDimReg.integral (FR.transverseDim ε) 2 (fun v ρ => linProd e v * (ρ : ℂ) ^ (2 * m) /
        (virtDn (c₁ • kT) v ρ Δ₁ η * virtDn (c₂ • kT) v ρ Δ₂ η)) = virtPerp m e c₁ c₂ Δ₁ Δ₂ η kT ε ∧
    AnalyticAt ℂ (fun s => radialDimReg.integral s 2 (fun v ρ => linProd e v * (ρ : ℂ) ^ (2 * m) /
        (virtDn (c₁ • kT) v ρ Δ₁ η * virtDn (c₂ • kT) v ρ Δ₂ η))) (FR.transverseDim ε) ∧
    SplitGood 2 (fun v ρ => linProd e v * (ρ : ℂ) ^ (2 * m) /
        (virtDn (c₁ • kT) v ρ Δ₁ η * virtDn (c₂ • kT) v ρ Δ₂ η)) := by
  have hb : ∀ i : Fin 2, 0 < ((fun _ => 1 : Fin 2 → ℂ) i).re := fun _ => by simp
  have hμ := virtMu_mem Δ₁ Δ₂ hη
  have hf : (fun (v : EuclideanSpace ℝ (Fin 2)) (ρ : ℝ) => linProd e v * (ρ : ℂ) ^ (2 * m) /
      (virtDn (c₁ • kT) v ρ Δ₁ η * virtDn (c₂ • kT) v ρ Δ₂ η)) =
        hardLoopIntegrand ((2 * m : ℕ) : ℂ) (virtP c₁ c₂ kT) (virtMu Δ₁ Δ₂ η) (fun _ => 1) e := by
    funext v ρ
    have d1 : (ρ : ℂ) ^ 2 + massAt (virtP c₁ c₂ kT) (virtMu Δ₁ Δ₂ η) v 0 = virtDn (c₁ • kT) v ρ Δ₁ η := by
      change (ρ : ℂ) ^ 2 + (((‖v + -(c₁ • kT)‖ ^ 2 : ℝ) : ℂ) + ((Δ₁ : ℂ) - η * I)) = _
      rw [← sub_eq_add_neg v, virtDn]; push_cast; ring
    have d2 : (ρ : ℂ) ^ 2 + massAt (virtP c₁ c₂ kT) (virtMu Δ₁ Δ₂ η) v 1 = virtDn (c₂ • kT) v ρ Δ₂ η := by
      change (ρ : ℂ) ^ 2 + (((‖v + -(c₂ • kT)‖ ^ 2 : ℝ) : ℂ) + ((Δ₂ : ℂ) - η * I)) = _
      rw [← sub_eq_add_neg v, virtDn]; push_cast; ring
    rw [show hardLoopIntegrand ((2 * m : ℕ) : ℂ) (virtP c₁ c₂ kT) (virtMu Δ₁ Δ₂ η) (fun _ => 1) e v ρ =
      linProd e v * ((ρ : ℂ) ^ ((2 * m : ℕ) : ℂ) *
        ∏ i : Fin 2, ((ρ : ℂ) ^ 2 + massAt (virtP c₁ c₂ kT) (virtMu Δ₁ Δ₂ η) v i) ^ (-1 : ℂ)) from rfl,
      Fin.prod_univ_two, cpow_natCast, cpow_neg_one, cpow_neg_one, d1, d2, div_eq_mul_inv, mul_inv]
    ring
  let G : ℂ → ℂ := fun s => (Real.pi : ℂ) ^ ((s - 2) / 2) * risePoly m ((s - 2) / 2) *
    ∑ S ∈ (Finset.univ : Finset (Fin K)).powerset, sphereMoment e S * (Gamma (1 + S.card / 2) / 2) *
      Gamma (2 - s / 2 - m - S.card / 2) * hardLoopJ ((2 * m : ℕ) : ℂ) (virtP c₁ c₂ kT) (virtMu Δ₁ Δ₂ η) (fun _ => 1) e S s
  have hs : (2 : ℂ) - FR.transverseDim ε / 2 = 1 + ε := by simp [FR.transverseDim]; ring
  have hs2 : (FR.transverseDim ε - 2) / 2 = -ε := by simp [FR.transverseDim]; ring
  have hw : ∀ S : Finset (Fin K), ((2 + S.card : ℕ) : ℂ) / 2 - hardLoopC 2 ((2 * m : ℕ) : ℂ) (fun _ : Fin 2 => 1)
      (FR.transverseDim ε) = S.card / 2 + m - 1 - ε := fun S => by
    rw [hardLoopC, Fin.sum_univ_two, FR.transverseDim]
    push_cast
    ring
  have an : AnalyticAt ℂ G (FR.transverseDim ε) := by
    refine ((analyticAt_const.cpow (by fun_prop) (ofReal_mem_slitPlane.2 Real.pi_pos)).mul ?_).mul
      (Finset.analyticAt_fun_sum _ fun S _ => (analyticAt_const.mul ?_).mul
        ((differentiable_hardLoopJ _ _ hμ hb e S).analyticAt _))
    · unfold risePoly
      exact Finset.analyticAt_fun_prod _ fun i _ => by fun_prop
    · refine analyticAt_Gamma_comp (g := fun s : ℂ => 2 - s / 2 - m - S.card / 2) (by fun_prop) ?_
      refine Gamma_ne_zero fun n => ?_
      rw [hs]
      exact gamma_arg_ne h0 h1 m S.card n
  rw [hf]
  suffices hco : (fun s => radialDimReg.integral s 2
      (hardLoopIntegrand ((2 * m : ℕ) : ℂ) (virtP c₁ c₂ kT) (virtMu Δ₁ Δ₂ η) (fun _ => 1) e)) =ᶠ[codiscrete ℂ] G by
    have hev := ((meromorphicNFOn_radialDimReg 2 (hardLoopIntegrand ((2 * m : ℕ) : ℂ) (virtP c₁ c₂ kT) (virtMu Δ₁ Δ₂ η)
      (fun _ => 1) e) (mem_univ (FR.transverseDim ε))).eventuallyEq_nhdsNE_iff_eventuallyEq_nhds an.meromorphicNFAt).mp
        (mem_codiscrete_iff_forall_mem_nhdsNE.mp hco (FR.transverseDim ε))
    refine ⟨hev.eq_of_nhds.trans ?_, an.congr hev.symm, splitGood_hardLoop (by norm_num) _ _ hμ hb e⟩
    change (Real.pi : ℂ) ^ ((FR.transverseDim ε - 2) / 2) * risePoly m ((FR.transverseDim ε - 2) / 2) * _ = _
    rw [hs2]
    unfold virtPerp
    refine congrArg _ (Finset.sum_congr rfl fun S _ => ?_)
    rw [hs, hardLoopJ_two e c₁ c₂ Δ₁ Δ₂ hη, hw S]
  have hB : (∑ _i : Fin (1 + 1), (1 : ℂ)) = 2 := by simp
  filter_upwards [(splitDR_hardLoop (r := 2) (by norm_num) ((2 * m : ℕ) : ℂ) (virtP c₁ c₂ kT) hμ hb e).2,
    eventually_sub_not_mem_propagatorPoles 0 2 2, eventually_sub_not_mem_propagatorPoles ((2 * m : ℕ) : ℂ) 2 2] with s hv p1 p2
  have q1 : ∀ n : ℕ, (s - 2) / 2 ≠ -(n : ℂ) := fun n h => p1 (Or.inl (by
    rw [Gamma_eq_zero_iff]
    exact ⟨n, by push_cast; linear_combination h⟩))
  have q2 : ∀ n : ℕ, (2 : ℂ) - (s - 2 + 2 * m) / 2 ≠ -(n : ℂ) := fun n h => p2 (Or.inr (by
    rw [Gamma_eq_zero_iff]
    exact ⟨n, by push_cast; linear_combination h⟩))
  have g2 := Gamma_ne_zero q2
  have g1 := gamma_div_eq_risePoly m q1
  have hv' : radialDimReg.integral s 2 (hardLoopIntegrand ((2 * m : ℕ) : ℂ) (virtP c₁ c₂ kT) (virtMu Δ₁ Δ₂ η) (fun _ => 1) e) =
      _ := hv
  rw [hv']
  simp only [G, hardLoopPrefactor, hardLoopFull, hardLoopC, hB, Gamma_one, Finset.prod_const_one, div_one]
  rw [← g1]
  push_cast
  rw [show (s - 2) / 2 + (m : ℂ) = (s - 2 + 2 * m) / 2 by ring, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [show (2 + (S.card : ℂ)) / 2 = 1 + S.card / 2 by ring,
    show (2 : ℂ) - (s - 2 + 2 * m) / 2 - (1 + S.card / 2) = 2 - s / 2 - m - S.card / 2 by ring]
  generalize Gamma (2 - (s - 2 + 2 * (m : ℂ)) / 2) = g at g2
  generalize Gamma ((s - 2) / 2) = g'
  field_simp

/-- **[P5.V.1.X5.h24]** Lower bound of the bracket in `τ`. -/
theorem virtJ_bracket_ge {c₁ c₂ Δ₁ Δ₂ τ : ℝ} (kT : EuclideanSpace ℝ (Fin 2)) (h2 : 0 ≤ Δ₂) (hτ : τ ∈ Ioo (0 : ℝ) 1) :
    τ * Δ₁ ≤ τ * Δ₁ + (1 - τ) * Δ₂ + τ * (1 - τ) * (c₁ - c₂) ^ 2 * ‖kT‖ ^ 2 := by
  have h3 : 0 < 1 - τ := sub_pos.2 hτ.2
  have := mul_nonneg h3.le h2
  have := mul_nonneg (mul_nonneg (mul_pos hτ.1 h3).le (sq_nonneg (c₁ - c₂))) (sq_nonneg ‖kT‖)
  linarith

/-- **[P5.V.1.X5.j2] Bound of the parameter integral, uniform in `η`:** for `-1 < Re w ≤ 0`, `Δ₁ > 0`, `Δ₂ ≥ 0`. -/
theorem norm_virtJ_le (e : Fin K → EuclideanSpace ℝ (Fin 2)) (c₁ c₂ : ℝ) {Δ₁ Δ₂ : ℝ} (h1 : 0 < Δ₁) (h2 : 0 ≤ Δ₂) (η : ℝ)
    (kT : EuclideanSpace ℝ (Fin 2)) (S : Finset (Fin K)) {w : ℂ} (hw0 : w.re ≤ 0) (hw1 : -1 < w.re) {B : ℝ}
    (hB : ∀ τ ∈ Ioo (0 : ℝ) 1, ‖∏ l ∈ Finset.univ \ S, (((τ * c₁ + (1 - τ) * c₂) * inner ℝ (e l) kT : ℝ) : ℂ)‖ ≤ B) :
    ‖virtJ e c₁ c₂ Δ₁ Δ₂ η kT S w‖ ≤ B * (Real.exp (Real.pi * |w.im|) * (Δ₁ ^ w.re / (w.re + 1))) := by
  have hint : IntegrableOn (fun τ : ℝ => τ ^ w.re) (Ioo 0 1) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).1 (intervalIntegral.intervalIntegrable_rpow' hw1)
  have hval : ∫ τ in Ioo (0 : ℝ) 1, B * (Real.exp (Real.pi * |w.im|) * (Δ₁ ^ w.re * τ ^ w.re)) =
      B * (Real.exp (Real.pi * |w.im|) * (Δ₁ ^ w.re / (w.re + 1))) := by
    rw [integral_const_mul, integral_const_mul, integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le zero_le_one, integral_rpow (Or.inl hw1), Real.one_rpow,
      Real.zero_rpow (by linarith)]
    ring
  rw [← hval]
  refine norm_integral_le_of_norm_le (((hint.const_mul _).const_mul _).const_mul _)
    ((ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun τ hτ => ?_))
  have hp : 0 < τ * Δ₁ := mul_pos hτ.1 h1
  have hge := virtJ_bracket_ge (c₁ := c₁) (c₂ := c₂) (Δ₁ := Δ₁) kT h2 hτ
  rw [norm_mul]
  refine mul_le_mul (hB τ hτ) ((norm_cpow_sub_eta_le (hp.trans_le hge) η hw0).trans
    (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)) (norm_nonneg _) ((norm_nonneg _).trans (hB τ hτ))
  rw [← Real.mul_rpow h1.le hτ.1.le, mul_comm Δ₁ τ]
  exact Real.rpow_le_rpow_of_nonpos hp hge hw0

/-- **[P5.V.1.X5.j3] The limit `η → 0` of the parameter integral** at `-1 < Re w ≤ 0`, `Δ₁ > 0`, `Δ₂ ≥ 0`. -/
theorem tendsto_virtJ (e : Fin K → EuclideanSpace ℝ (Fin 2)) (c₁ c₂ : ℝ) {Δ₁ Δ₂ : ℝ} (h1 : 0 < Δ₁) (h2 : 0 ≤ Δ₂)
    (kT : EuclideanSpace ℝ (Fin 2)) (S : Finset (Fin K)) {w : ℂ} (hw0 : w.re ≤ 0) (hw1 : -1 < w.re) :
    Tendsto (fun η => virtJ e c₁ c₂ Δ₁ Δ₂ η kT S w) (𝓝[>] 0) (𝓝 (virtJ e c₁ c₂ Δ₁ Δ₂ 0 kT S w)) := by
  have hc : Continuous fun τ : ℝ => ∏ l ∈ Finset.univ \ S, (((τ * c₁ + (1 - τ) * c₂) * inner ℝ (e l) kT : ℝ) : ℂ) := by
    fun_prop
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).bddAbove_image hc.norm.continuousOn
  have hint : IntegrableOn (fun τ : ℝ => τ ^ w.re) (Ioo 0 1) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).1 (intervalIntegral.intervalIntegrable_rpow' hw1)
  refine tendsto_integral_filter_of_dominated_convergence
    (fun τ : ℝ => B * (Real.exp (Real.pi * |w.im|) * (Δ₁ ^ w.re * τ ^ w.re)))
    (Eventually.of_forall fun η => Measurable.aestronglyMeasurable (hc.measurable.mul (by fun_prop)))
    (Eventually.of_forall fun η => ?_) (((hint.const_mul _).const_mul _).const_mul _) ?_
  · refine (ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun τ hτ => ?_)
    have hp : 0 < τ * Δ₁ := mul_pos hτ.1 h1
    have hge := virtJ_bracket_ge (c₁ := c₁) (c₂ := c₂) (Δ₁ := Δ₁) kT h2 hτ
    have hBτ := hB ⟨τ, ⟨hτ.1.le, hτ.2.le⟩, rfl⟩
    rw [norm_mul]
    refine mul_le_mul hBτ ((norm_cpow_sub_eta_le (hp.trans_le hge) η hw0).trans
      (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)) (norm_nonneg _) ((norm_nonneg _).trans hBτ)
    rw [← Real.mul_rpow h1.le hτ.1.le, mul_comm Δ₁ τ]
    exact Real.rpow_le_rpow_of_nonpos hp hge hw0
  · refine (ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun τ hτ => ?_)
    have hd := (mul_pos hτ.1 h1).trans_le (virtJ_bracket_ge (c₁ := c₁) (c₂ := c₂) (Δ₁ := Δ₁) kT h2 hτ)
    refine tendsto_const_nhds.mul ?_
    generalize τ * Δ₁ + (1 - τ) * Δ₂ + τ * (1 - τ) * (c₁ - c₂) ^ 2 * ‖kT‖ ^ 2 = D at hd
    have hcη : ContinuousAt (fun η : ℝ => ((D : ℂ) - η * I) ^ w) 0 := by
      refine ContinuousAt.cpow (by fun_prop) continuousAt_const ?_
      simpa using ofReal_mem_slitPlane.2 hd
    exact hcη.tendsto.mono_left nhdsWithin_le_nhds

end DISFact.NonVac
