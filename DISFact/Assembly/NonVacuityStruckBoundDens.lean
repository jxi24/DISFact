import DISFact.Assembly.NonVacuityStruckBoundRep

/-!
# [P5.V.1.S5] Bounds of the struck-line densities, uniform in `Q ≥ 1`

`struckF = O(1/Q²)` on `0 ≤ K ≤ 2q⁻`, with a Hölder bound at `K = 0` that grows like `Q`. `struckS` is bounded and Hölder
at `K = 0`, uniformly in `Q`. The coefficients: `c_A - c_reg`, `c_B(0)`, `c_B'(0)` are `O(1/Q²)`.
-/

namespace DISFact.NonVac

open Complex Filter Set Topology MeasureTheory

/-! ### Kinematics and coefficients -/

/-- **[P5.V.1.S5.c1]** The cutoff `2q⁻` is of order `Q²`. -/
theorem cutoff_bounds {x Q : ℝ} (hx : 0 < x) (hx1 : x < 1) (hQ : 1 ≤ Q) :
    Q ^ 2 ≤ 2 * nq x Q ∧ 2 * nq x Q ≤ (1 / x + 1) * Q ^ 2 ∧ (2 * nq x Q) ^ (1 / 2 : ℝ) ≤ (1 / x + 1) * Q := by
  obtain ⟨n0, n1⟩ := nx_pos_le (Q := Q) hx
  obtain ⟨r1, -⟩ := nx_rel hx (by linarith : 0 < Q)
  have hQ2 : 1 ≤ Q ^ 2 := one_le_pow₀ hQ
  have e : 2 * nq x Q = Q ^ 2 / nx x Q := by unfold nq; field_simp
  have c1 : 1 ≤ 1 / x + 1 := by have : 0 ≤ 1 / x := by positivity
                                linarith
  have h2 : 2 * nq x Q ≤ (1 / x + 1) * Q ^ 2 := by
    rw [e, div_le_iff₀ n0]
    have h3 : Q ^ 2 * (x - nx x Q) = x * nx x Q ^ 2 := by rw [r1]; field_simp
    have h4 : Q ^ 2 = 1 / x * nx x Q * Q ^ 2 + nx x Q ^ 2 := by
      field_simp
      linear_combination h3
    have h5 : nx x Q ^ 2 ≤ nx x Q * Q ^ 2 := by nlinarith
    linarith
  refine ⟨?_, h2, ?_⟩
  · rw [e, le_div_iff₀ n0]
    nlinarith
  · rw [← Real.sqrt_eq_rpow]
    refine Real.sqrt_le_iff.2 ⟨by positivity, h2.trans ?_⟩
    rw [mul_pow]
    gcongr
    nlinarith

/-- **[P5.V.1.S5.c2]** The metric coefficient tends to the region coefficient, with an error `O(1/Q²)`. -/
theorem cA_bounds (i : StructFn) {x Q : ℝ} (hx : 0 < x) (hx1 : x < 1) (hQ : 0 < Q) :
    ‖cA i x Q‖ ≤ 1 ∧ ‖regCoef i x‖ ≤ 1 ∧ ‖cA i x Q - regCoef i x‖ ≤ 4 / Q ^ 2 := by
  obtain ⟨-, r2⟩ := nx_rel hx hQ
  have hQ2 : 0 < Q ^ 2 := by positivity
  cases i
  · simp only [cA, regCoef, sub_self, norm_zero]
    refine ⟨by norm_num, by norm_num, by positivity⟩
  · have e : npq x Q / (2 * npt x Q) = x * Q ^ 2 / (4 * x ^ 2 + Q ^ 2) := by
      unfold npt; rw [r2]; field_simp; ring
    have e' : cA .F2 x Q = ((x * Q ^ 2 / (4 * x ^ 2 + Q ^ 2) : ℝ) : ℂ) := by rw [← e]; simp [cA]
    have hd : 0 < 4 * x ^ 2 + Q ^ 2 := by positivity
    rw [e', show regCoef .F2 x = (x : ℂ) from rfl, ← ofReal_sub]
    simp only [norm_real, Real.norm_eq_abs]
    refine ⟨?_, by rw [abs_of_pos hx]; exact hx1.le, ?_⟩
    · rw [abs_of_nonneg (by positivity), div_le_one hd]
      nlinarith
    · rw [show x * Q ^ 2 / (4 * x ^ 2 + Q ^ 2) - x = -(4 * x ^ 3 / (4 * x ^ 2 + Q ^ 2)) by field_simp; ring, abs_neg,
        abs_of_nonneg (by positivity)]
      have : x ^ 3 ≤ 1 := pow_le_one₀ hx.le hx1.le
      exact div_le_div₀ (by norm_num) (by linarith) hQ2 (by nlinarith [sq_nonneg x])

/-- **[P5.V.1.S5.c3]** The momenta coefficient and its derivative at `ε = 0` are `O(1/Q²)`. -/
theorem cB_bounds (i : StructFn) {x : ℝ} (hx : 0 < x) (hx1 : x < 1) : ∃ c, 0 ≤ c ∧ ∀ Q, 0 < Q →
    ‖cB i x Q 0‖ ≤ c / Q ^ 2 ∧ ‖deriv (cB i x Q) 0‖ ≤ c / Q ^ 2 := by
  have key : ∃ φ : ℂ → ℂ, ∀ Q, 0 < Q → ∃ b : ℝ, |b| ≤ 2 / Q ^ 2 ∧ cB i x Q = fun ε => φ ε * (b : ℂ) := by
    have ht : ∀ Q, 0 < Q → npt x Q = 1 + Q ^ 2 / (4 * x ^ 2) := fun Q hQ => by
      unfold npt; rw [(nx_rel hx hQ).2]; field_simp; ring
    have x2 : x ^ 2 ≤ 1 := pow_le_one₀ hx.le hx1.le
    cases i
    · refine ⟨fun ε => 1 / (2 * (1 - ε)), fun Q hQ => ⟨1 / (4 * npt x Q), ?_, ?_⟩⟩
      · have hQ2 : 0 < Q ^ 2 := by positivity
        rw [ht Q hQ, abs_of_nonneg (by positivity), show 1 / (4 * (1 + Q ^ 2 / (4 * x ^ 2))) = x ^ 2 / (4 * x ^ 2 + Q ^ 2) by
          field_simp]
        exact div_le_div₀ (by norm_num) (by linarith) hQ2 (by nlinarith [sq_nonneg x])
      · funext ε; simp only [cB]; push_cast; ring
    · refine ⟨fun ε => (3 - 2 * ε) / (2 * (1 - ε)), fun Q hQ => ⟨npq x Q / (4 * npt x Q ^ 2), ?_, ?_⟩⟩
      · have hQ2 : 0 < Q ^ 2 := by positivity
        rw [ht Q hQ, (nx_rel hx hQ).2, abs_of_nonneg (by positivity),
          show Q ^ 2 / (2 * x) / (4 * (1 + Q ^ 2 / (4 * x ^ 2)) ^ 2) = 2 * x ^ 3 * Q ^ 2 / (4 * x ^ 2 + Q ^ 2) ^ 2 by
            field_simp; ring, div_le_div_iff₀ (by positivity) hQ2]
        have x3 : x ^ 3 ≤ 1 := pow_le_one₀ hx.le hx1.le
        have h1 : (Q ^ 2) ^ 2 ≤ (4 * x ^ 2 + Q ^ 2) ^ 2 := by gcongr; nlinarith [sq_nonneg x]
        nlinarith [mul_le_mul_of_nonneg_right x3 (sq_nonneg (Q ^ 2))]
      · funext ε; simp only [cB]; push_cast; ring
  obtain ⟨φ, h⟩ := key
  refine ⟨2 * (‖φ 0‖ + ‖deriv φ 0‖), by positivity, fun Q hQ => ?_⟩
  obtain ⟨b, hb, e⟩ := h Q hQ
  have hQ2 : 0 < Q ^ 2 := by positivity
  have hb' : ‖(b : ℂ)‖ ≤ 2 / Q ^ 2 := by rwa [norm_real, Real.norm_eq_abs]
  rw [e, deriv_mul_const_field]
  dsimp only
  rw [norm_mul, norm_mul, show 2 * (‖φ 0‖ + ‖deriv φ 0‖) / Q ^ 2 = (‖φ 0‖ + ‖deriv φ 0‖) * (2 / Q ^ 2) by ring]
  constructor <;> gcongr <;> linarith [norm_nonneg (φ 0), norm_nonneg (deriv φ 0)]

/-! ### The metric mode minus the region term -/

/-- **[P5.V.1.S5.d4]** The integral of `exp(-k_T²)`. -/
noncomputable def gI : ℝ := ∫ v : EuclideanSpace ℝ (Fin 2), Real.exp (-1 * ‖v‖ ^ 2)

/-- **[P5.V.1.S5.c4]** The dominating functions with an edge singularity. -/
theorem edge_dom {a b s : ℝ} (hab : a ≤ b) (hs : s < 1) :
    Integrable (fun z : ℝ × EuclideanSpace ℝ (Fin 2) =>
      (Ioo a b).indicator (fun t : ℝ => (t - a) ^ (-s)) z.1 * Real.exp (-1 * ‖z.2‖ ^ 2)) ∧
      ∫ z : ℝ × EuclideanSpace ℝ (Fin 2), (Ioo a b).indicator (fun t : ℝ => (t - a) ^ (-s)) z.1 * Real.exp (-1 * ‖z.2‖ ^ 2) =
        (b - a) ^ (1 - s) / (1 - s) * gI := by
  obtain ⟨h1, h2⟩ := integral_edge_pow hab hs
  rw [Measure.volume_eq_prod]
  refine ⟨h1.mul_prod NonVacuityZero.integrable_gauss, ?_⟩
  rw [integral_prod_mul (fun t => (Ioo a b).indicator (fun t : ℝ => (t - a) ^ (-s)) t)
    (fun v : EuclideanSpace ℝ (Fin 2) => Real.exp (-1 * ‖v‖ ^ 2)), h2]
  rfl

/-- **[P5.V.1.S5.c5]** `0 ≤ ∫ exp(-k_T²)`. -/
theorem gI_nonneg : 0 ≤ gI := integral_nonneg fun _ => (Real.exp_pos _).le

/-- **[P5.V.1.S5.c6]** Integrability of the metric integrand. -/
theorem integrable_bA (x q K : ℝ) : Integrable fun z => bW z * bA x q K z :=
  bW_integrable.2 (bA_props x q K).1 fun z => by
    rw [abs_of_nonneg ((bA_props x q K).2 z).1]; exact ((bA_props x q K).2 z).2

/-- **[P5.V.1.S5.t1] `struckF = O(1/Q²)`**, uniformly for `0 ≤ K ≤ 2q⁻`. -/
theorem struckF_small (nf : ℕ) (f : Fin nf) (i : StructFn) {x : ℝ} (hx : 0 < x) (hx1 : x < 1) :
    ∃ A, 0 ≤ A ∧ ∀ Q, 0 < Q → ∀ K, 0 ≤ K → K ≤ 2 * nq x Q → ‖struckF nf f i x Q K‖ ≤ A / Q ^ 2 := by
  have hD : 0 ≤ ∫ z, bD z := integral_nonneg fun z => mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
  refine ⟨48 * (∫ z, bD z) + 4 * (6 * |edgeNorm|), by positivity, fun Q hQ K hK hK2 => ?_⟩
  obtain ⟨a1, a2, a3⟩ := cA_bounds i hx hx1 hQ
  have hQ2 : 0 < Q ^ 2 := by positivity
  have hq : 0 < nq x Q := (struck_dens_props nf f i hx hx1 hQ).1
  have hg := gk_props.1 (x + x * K / Q ^ 2)
  have hR : ‖regPsi nf f x Q K‖ ≤ 6 * |edgeNorm| := by
    rw [regPsi_eq, norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg hg.1]
    exact mul_le_mul_of_nonneg_right hg.2 (abs_nonneg _)
  have hOR : ‖outPsi (edgeDens nf f) (nx x Q) (nq x Q) 1 0 K - regPsi nf f x Q K‖ ≤ 48 / Q ^ 2 * ∫ z, bD z := by
    have i2 : Integrable fun z => bW z * gk (x + x * K / Q ^ 2) :=
      bW_integrable.2 (C := 6) measurable_const fun _ => by rw [abs_of_nonneg hg.1]; exact hg.2
    rw [outPsi_rep nf f _ hq hK, regPsi_rep, ← ofReal_sub, norm_real, ← integral_sub (integrable_bA _ _ _) i2,
      ← integral_const_mul]
    refine norm_integral_le_of_norm_le (integrable_bD.const_mul _) (Eventually.of_forall fun z => ?_)
    obtain ⟨b1, -, b2, -⟩ := bW_bounds z
    rw [← mul_sub, Real.norm_eq_abs, abs_mul, abs_of_nonneg b1]
    rcases lt_or_ge z.1 0 with hz | hz
    · calc _ ≤ bW z * (48 / Q ^ 2 * (Real.exp |z.1| * Real.exp (‖z.2‖ ^ 2))) :=
            mul_le_mul_of_nonneg_left (bA_sub_reg hx hx1 hQ hK hK2 z hz) b1
        _ = 48 / Q ^ 2 * (bW z * (Real.exp |z.1| * Real.exp (‖z.2‖ ^ 2))) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left b2 (by positivity)
    · have : bW z = 0 := by unfold bW; rw [edgeProf_props.2.2.1 _ hz, mul_zero]
      rw [this, zero_mul]
      exact mul_nonneg (by positivity) (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
  have e : struckF nf f i x Q K = cA i x Q * (outPsi (edgeDens nf f) (nx x Q) (nq x Q) 1 0 K - regPsi nf f x Q K) +
      (cA i x Q - regCoef i x) * regPsi nf f x Q K := by unfold struckF; ring
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul]
  calc _ ≤ 1 * (48 / Q ^ 2 * ∫ z, bD z) + 4 / Q ^ 2 * (6 * |edgeNorm|) := by gcongr
    _ = _ := by ring

/-- **[P5.V.1.S5.t2] Hölder bound of `struckF` at `K = 0`**, with a constant of order `Q`. -/
theorem struckF_holder (nf : ℕ) (f : Fin nf) (i : StructFn) {x : ℝ} (hx : 0 < x) (hx1 : x < 1) :
    ∃ H, 0 ≤ H ∧ ∀ Q, 1 ≤ Q → ∀ K, 0 < K → ‖struckF nf f i x Q K - struckF nf f i x Q 0‖ ≤ H * Q * K ^ (1 / 2 : ℝ) := by
  have hG := gI_nonneg
  refine ⟨12 * (1 / x + 1) * gI + 9 * |edgeNorm|, by positivity, fun Q hQ1 K hK => ?_⟩
  have hQ : 0 < Q := by linarith
  obtain ⟨a1, a2, -⟩ := cA_bounds i hx hx1 hQ
  have hq : 0 < nq x Q := (struck_dens_props nf f i hx hx1 hQ).1
  obtain ⟨n0, -⟩ := nx_pos_le (Q := Q) hx
  obtain ⟨g1, g2, -⟩ := gk_props
  have hKr : 0 ≤ K ^ (1 / 2 : ℝ) := Real.rpow_nonneg hK.le _
  have hR : ‖regPsi nf f x Q K - regPsi nf f x Q 0‖ ≤ 9 * |edgeNorm| * Q * K ^ (1 / 2 : ℝ) := by
    rw [regPsi_eq, regPsi_eq, ← ofReal_sub, norm_real, Real.norm_eq_abs, ← sub_mul, abs_mul]
    have hp : 0 ≤ x * K / Q ^ 2 := by positivity
    have h1 := g2 (x + x * K / Q ^ 2) (x + x * 0 / Q ^ 2) (by linarith) (by simpa using hx)
    rw [show x + x * K / Q ^ 2 - (x + x * 0 / Q ^ 2) = x * K / Q ^ 2 by ring, abs_of_nonneg hp] at h1
    have h2 : |gk (x + x * K / Q ^ 2) - gk (x + x * 0 / Q ^ 2)| ≤ 6 :=
      abs_le.2 ⟨by linarith [(g1 (x + x * K / Q ^ 2)).1, (g1 (x + x * 0 / Q ^ 2)).2],
        by linarith [(g1 (x + x * K / Q ^ 2)).2, (g1 (x + x * 0 / Q ^ 2)).1]⟩
    have h3 : x * K / Q ^ 2 ≤ K := by
      rw [div_le_iff₀ (by positivity)]
      have : 1 ≤ Q ^ 2 := one_le_pow₀ hQ1
      nlinarith
    have h4 : |gk (x + x * K / Q ^ 2) - gk (x + x * 0 / Q ^ 2)| ≤ 9 * K ^ (1 / 2 : ℝ) := by
      refine (le_rpow_half (abs_nonneg _) h2 (h1.trans (by linarith : _ ≤ 12 * K))).trans ?_
      rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      rw [mul_pow, Real.sq_sqrt hK.le]; linarith
    calc _ ≤ 9 * K ^ (1 / 2 : ℝ) * |edgeNorm| := by gcongr
      _ = 9 * |edgeNorm| * 1 * K ^ (1 / 2 : ℝ) := by ring
      _ ≤ _ := by gcongr
  have hO : ‖outPsi (edgeDens nf f) (nx x Q) (nq x Q) 1 0 K - outPsi (edgeDens nf f) (nx x Q) (nq x Q) 1 0 0‖ ≤
      12 * (1 / x + 1) * gI * Q * K ^ (1 / 2 : ℝ) := by
    obtain ⟨d1, d2⟩ := edge_dom (a := -nq x Q) (b := 0) (s := 1 / 2) (by linarith) (by norm_num)
    rw [outPsi_rep nf f _ hq hK.le, outPsi_rep nf f _ hq le_rfl, ← ofReal_sub, norm_real,
      ← integral_sub (integrable_bA _ _ _) (integrable_bA _ _ _)]
    refine (norm_integral_le_of_norm_le (d1.const_mul (6 * K ^ (1 / 2 : ℝ))) (Eventually.of_forall fun z => ?_)).trans ?_
    · obtain ⟨b1, b2, -, -⟩ := bW_bounds z
      rw [← mul_sub, Real.norm_eq_abs, abs_mul, abs_of_nonneg b1]
      by_cases hz : z.1 ∈ Ioo (-nq x Q) 0
      · rw [indicator_of_mem hz, sub_neg_eq_add]
        have h0 : 0 < z.1 + nq x Q := by linarith [hz.1]
        calc _ ≤ Real.exp (-1 * ‖z.2‖ ^ 2) * (6 * K ^ (1 / 2 : ℝ) * (z.1 + nq x Q) ^ (-(1 / 2) : ℝ)) :=
              mul_le_mul b2 (bA_holder n0 hK.le z h0) (abs_nonneg _) (Real.exp_pos _).le
          _ = _ := by ring
      · rw [indicator_of_notMem hz, zero_mul, mul_zero]
        refine le_of_eq ?_
        rcases lt_or_ge z.1 0 with h | h
        · have h0 : ¬ 0 < z.1 + nq x Q := fun h' => hz ⟨by linarith, h⟩
          simp [bA, h0]
        · have : bW z = 0 := by unfold bW; rw [edgeProf_props.2.2.1 _ h, mul_zero]
          rw [this, zero_mul]
    · rw [integral_const_mul, d2]
      have h1 : (0 - -nq x Q) ^ (1 - 1 / 2 : ℝ) ≤ (1 / x + 1) * Q := by
        refine le_trans ?_ (cutoff_bounds hx hx1 hQ1).2.2
        rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num]
        exact Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num)
      calc _ ≤ 6 * K ^ (1 / 2 : ℝ) * ((1 / x + 1) * Q / (1 - 1 / 2) * gI) := by gcongr
        _ = _ := by ring
  have e : struckF nf f i x Q K - struckF nf f i x Q 0 =
      cA i x Q * (outPsi (edgeDens nf f) (nx x Q) (nq x Q) 1 0 K - outPsi (edgeDens nf f) (nx x Q) (nq x Q) 1 0 0) -
      regCoef i x * (regPsi nf f x Q K - regPsi nf f x Q 0) := by unfold struckF; ring
  rw [e]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, norm_mul]
  calc _ ≤ 1 * (12 * (1 / x + 1) * gI * Q * K ^ (1 / 2 : ℝ)) + 1 * (9 * |edgeNorm| * Q * K ^ (1 / 2 : ℝ)) := by gcongr
    _ = _ := by ring

/-! ### The momenta mode -/

/-- **[P5.V.1.S5.t3] `struckS` is bounded and Hölder at `K = 0`**, uniformly in `Q`. -/
theorem struckS_bounds (nf : ℕ) (f : Fin nf) (i : StructFn) {x : ℝ} (hx : 0 < x) (hx1 : x < 1) :
    ∃ C, 0 ≤ C ∧ ∀ Q, 0 < Q → (∀ K, 0 ≤ K → ‖struckS nf f x Q K‖ ≤ C) ∧
      ∀ K, 0 < K → ‖struckS nf f x Q K - struckS nf f x Q 0‖ ≤ C * K ^ (1 / 2 : ℝ) := by
  have hG := gI_nonneg
  refine ⟨24 * gI, by positivity, fun Q hQ => ?_⟩
  have hq : 0 < nq x Q := (struck_dens_props nf f i hx hx1 hQ).1
  obtain ⟨n0, n1⟩ := nx_pos_le (Q := Q) hx
  obtain ⟨g1, -, -⟩ := gk_props
  obtain ⟨p1, p2, -, -⟩ := edgeProf_props
  have g0 : ∀ t, 1 ≤ t → gk t = 0 := fun t ht => by
    unfold gk; split_ifs with h
    · rw [le_antisymm h.2 ht]; norm_num
    · rfl
  -- the integrand
  have e : ∀ (p : LF.Momentum) (K : ℝ), outH (edgeDens nf f) (nx x Q) (nq x Q) 0 1 p K =
      (((if 0 < p.1 - nx x Q then gk p.1 * (Real.exp (-2 * ‖p.2‖ ^ 2) *
        edgeProf ((K + ‖p.2‖ ^ 2) / (2 * (p.1 - nx x Q)) - nq x Q)) else 0) : ℝ) : ℂ) := fun p K => by
    unfold outH
    split_ifs with h
    · have : ((p.1 - nx x Q : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h.ne'
      rw [edgeDens_gk, zero_mul, zero_add, one_mul, mul_left_comm, ofReal_inv, inv_mul_cancel₀ this, mul_one]
    · simp
  have hE : ∀ p : LF.Momentum, Real.exp (-2 * ‖p.2‖ ^ 2) ≤ Real.exp (-1 * ‖p.2‖ ^ 2) := fun p =>
    Real.exp_le_exp.2 (by nlinarith [sq_nonneg ‖p.2‖])
  have hw : ∀ s : ℝ, s < 1 → (1 - nx x Q) ^ (1 - s) ≤ 1 := fun s hs =>
    Real.rpow_le_one (by linarith) (by linarith) (by linarith)
  constructor
  · intro K hK
    obtain ⟨d1, d2⟩ := edge_dom (a := nx x Q) (b := 1) (s := 0) (by linarith) (by norm_num)
    unfold struckS outPsi
    refine (norm_integral_le_of_norm_le (d1.const_mul 6) (Eventually.of_forall fun p => ?_)).trans ?_
    · rw [e, norm_real, Real.norm_eq_abs]
      by_cases hp : p.1 ∈ Ioo (nx x Q) 1
      · rw [ite_eq_left (sub_pos.2 hp.1), indicator_of_mem hp, neg_zero, Real.rpow_zero, one_mul,
          abs_of_nonneg (mul_nonneg (g1 _).1 (mul_nonneg (Real.exp_pos _).le (p1 _).1))]
        exact mul_le_mul (g1 _).2 ((mul_le_mul (hE p) (p1 _).2 (p1 _).1 (Real.exp_pos _).le).trans_eq (mul_one _))
          (mul_nonneg (Real.exp_pos _).le (p1 _).1) (by norm_num)
      · rw [indicator_of_notMem hp, zero_mul, mul_zero]
        split_ifs with h
        · rw [g0 _ (not_lt.1 fun h' => hp ⟨sub_pos.1 h, h'⟩)]; simp
        · simp
    · rw [integral_const_mul, d2]
      have := mul_le_mul_of_nonneg_right (hw 0 (by norm_num)) hG
      norm_num at this ⊢
      linarith
  · intro K hK
    obtain ⟨d1, d2⟩ := edge_dom (a := nx x Q) (b := 1) (s := 1 / 2) (by linarith) (by norm_num)
    have hKr : 0 ≤ K ^ (1 / 2 : ℝ) := Real.rpow_nonneg hK.le _
    unfold struckS outPsi
    rw [← integral_sub (integrable_outH (struckDens_edge nf f) hq hK.le) (integrable_outH (struckDens_edge nf f) hq le_rfl)]
    refine (norm_integral_le_of_norm_le (d1.const_mul (12 * K ^ (1 / 2 : ℝ))) (Eventually.of_forall fun p => ?_)).trans ?_
    · rw [e, e, ← ofReal_sub, norm_real, Real.norm_eq_abs]
      by_cases hp : p.1 ∈ Ioo (nx x Q) 1
      · have hX : 0 < p.1 - nx x Q := sub_pos.2 hp.1
        rw [ite_eq_left hX, ite_eq_left hX, indicator_of_mem hp, ← mul_sub, ← mul_sub, abs_mul, abs_mul,
          abs_of_nonneg (g1 _).1, abs_of_pos (Real.exp_pos _)]
        obtain ⟨X, hXe⟩ : ∃ X, X = p.1 - nx x Q := ⟨_, rfl⟩
        rw [← hXe] at hX ⊢
        have h1 := p2 ((K + ‖p.2‖ ^ 2) / (2 * X) - nq x Q) ((0 + ‖p.2‖ ^ 2) / (2 * X) - nq x Q)
        have h2 := p1 ((K + ‖p.2‖ ^ 2) / (2 * X) - nq x Q)
        have h3 := p1 ((0 + ‖p.2‖ ^ 2) / (2 * X) - nq x Q)
        rw [show (K + ‖p.2‖ ^ 2) / (2 * X) - nq x Q - ((0 + ‖p.2‖ ^ 2) / (2 * X) - nq x Q) = K / (2 * X) by ring,
          abs_of_nonneg (show 0 ≤ K / (2 * X) by positivity)] at h1
        have h4 : |edgeProf ((K + ‖p.2‖ ^ 2) / (2 * X) - nq x Q) - edgeProf ((0 + ‖p.2‖ ^ 2) / (2 * X) - nq x Q)| ≤
            2 * K ^ (1 / 2 : ℝ) * X ^ (-(1 / 2) : ℝ) := by
          refine (le_rpow_half (abs_nonneg _) (abs_le.2 ⟨by linarith [h2.1, h3.2], by linarith [h2.2, h3.1]⟩ : _ ≤ (1 : ℝ))
            h1).trans ?_
          rw [show (1 : ℝ) * (4 * (K / (2 * X))) = 2 * (K * X⁻¹) by field_simp; ring, Real.mul_rpow (by norm_num) (by positivity),
            Real.mul_rpow hK.le (by positivity), Real.inv_rpow hX.le, ← Real.rpow_neg hX.le, mul_assoc]
          have : (2 : ℝ) ^ (1 / 2 : ℝ) ≤ 2 := by
            conv_rhs => rw [← Real.rpow_one 2]
            exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          gcongr
        calc _ ≤ 6 * (Real.exp (-1 * ‖p.2‖ ^ 2) * (2 * K ^ (1 / 2 : ℝ) * X ^ (-(1 / 2) : ℝ))) :=
              mul_le_mul (g1 _).2 (mul_le_mul (hE p) h4 (abs_nonneg _) (Real.exp_pos _).le)
                (mul_nonneg (Real.exp_pos _).le (abs_nonneg _)) (by norm_num)
          _ = _ := by ring
      · rw [indicator_of_notMem hp, zero_mul, mul_zero]
        split_ifs with h
        · rw [g0 _ (not_lt.1 fun h' => hp ⟨sub_pos.1 h, h'⟩)]; simp
        · simp
    · rw [integral_const_mul, d2]
      calc _ ≤ 12 * K ^ (1 / 2 : ℝ) * (1 / (1 - 1 / 2) * gI) := by
            gcongr
            exact hw (1 / 2) (by norm_num)
        _ = _ := by ring

end DISFact.NonVac
