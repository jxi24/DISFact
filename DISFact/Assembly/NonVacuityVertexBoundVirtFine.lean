import DISFact.Assembly.NonVacuityVertexBoundVirtPt

/-!
# [P5.V.1.X10] The metric mode minus its two regions at a fixed target leg, `S` small against `q⁻`
-/

namespace DISFact.NonVac

open Complex Set MeasureTheory Filter Topology

set_option maxHeartbeats 12800000

/-- **[P5.V.1.X10.h33]** The algebra of the split: `V* / (2 q X² ε)` is the sum of the two regions at the mass `κ`. -/
theorem region_algebra {X q κ ε J P k : ℂ} (hX : X ≠ 0) (hq : q ≠ 0) (hε : ε ≠ 0) (hJ : -ε * (2 * X * q - κ) * J = P - k) :
    (2 * (1 - ε) ^ 2 * X ^ 3 * q ^ 2 * ((2 * X * q - κ) / (2 * X * q) * J) - (1 - ε) * X ^ 2 * q * (ε + 1 / 2) * P) / (2 * q * X ^ 2 * ε) =
      (1 - ε) ^ 2 / (2 * ε ^ 2) * k - (1 - ε) * (2 - ε + 2 * ε ^ 2) / (4 * ε ^ 2) * P := by
  have e : (2 * X * q - κ) * J = (k - P) / ε := by rw [eq_div_iff hε]; linear_combination -hJ
  rw [show (2 * X * q - κ) / (2 * X * q) * J = (2 * X * q - κ) * J / (2 * X * q) by ring, e]
  field_simp
  ring

/-- **[P5.V.1.X10.h34]** The coefficients of the split at `K⁺ → 0`, `K⁻ → q⁻`. -/
theorem coeff_split {d X q u T K h g g' : ℝ} (hd : 0 < d) (hd1 : d ≤ 1) (hX : d ≤ X) (hq : 1 ≤ q) (hu : 0 ≤ u) (hT : 0 ≤ T) (hK : 0 ≤ K)
    (eh : h = q - u) (eT : T = 2 * K * h) (h1 : X + K ≤ 1) (hh : q ≤ 2 * h) (hg : 0 ≤ g ∧ g ≤ 6)
    (hgg : |g - g'| ≤ 12 * ((1 + 1 / d) * ((1 + u + T) / q))) :
    |g / (2 * h * (X + K) ^ 2) - g' / (2 * q * X ^ 2)| ≤ (12 * (1 + 1 / d) / d ^ 2 + 18 / d ^ 4) * ((1 + u + T) / q ^ 2) := by
  have hq0 : 0 < q := by linarith
  have hh0 : 0 < h := by linarith
  have hX0 : 0 < X := by linarith
  have hp : d ≤ X + K := by linarith
  have X1 : X ≤ 1 := by linarith
  have K1 : K ≤ 1 := by linarith
  have e : g / (2 * h * (X + K) ^ 2) - g' / (2 * q * X ^ 2) = (g - g') / (2 * q * X ^ 2) +
      g * ((X ^ 2 * u - h * K * (2 * X + K)) / (2 * h * (X + K) ^ 2 * (q * X ^ 2))) := by
    rw [show u = q - h by linarith]
    have : X + K ≠ 0 := by linarith
    field_simp
    ring
  have b1 : |(g - g') / (2 * q * X ^ 2)| ≤ 12 * (1 + 1 / d) / d ^ 2 * ((1 + u + T) / q ^ 2) := by
    rw [abs_div, abs_of_pos (by positivity : 0 < 2 * q * X ^ 2)]
    calc _ ≤ 12 * ((1 + 1 / d) * ((1 + u + T) / q)) / (q * d ^ 2) := by
          gcongr
          nlinarith
      _ = _ := by field_simp
  have b2 : |(X ^ 2 * u - h * K * (2 * X + K)) / (2 * h * (X + K) ^ 2 * (q * X ^ 2))| ≤ 3 / d ^ 4 * ((1 + u + T) / q ^ 2) := by
    rw [abs_div, abs_of_pos (by positivity : 0 < 2 * h * (X + K) ^ 2 * (q * X ^ 2))]
    have n : |X ^ 2 * u - h * K * (2 * X + K)| ≤ 3 * (1 + u + T) := by
      have t1 : 0 ≤ X ^ 2 * u := by positivity
      have t2 : X ^ 2 * u ≤ 1 * u := by gcongr; exact pow_le_one₀ hX0.le X1
      have t3 : 0 ≤ h * K * (2 * X + K) := by positivity
      have t4 : h * K * (2 * X + K) ≤ h * K * 3 := by gcongr; linarith
      have t5 : h * K = T / 2 := by rw [eT]; ring
      rw [abs_le]; constructor <;> linarith
    calc _ ≤ 3 * (1 + u + T) / (q * d ^ 2 * (q * d ^ 2)) := by gcongr
      _ = _ := by field_simp
  rw [e, add_mul]
  refine (abs_add_le _ _).trans (add_le_add b1 ?_)
  rw [abs_mul, abs_of_nonneg hg.1]
  calc _ ≤ 6 * (3 / d ^ 4 * ((1 + u + T) / q ^ 2)) := by gcongr; exact hg.2
    _ = _ := by ring

/-- **[P5.V.1.X10.23] The metric mode is the sum of the two regions up to `O(1/q⁻)`,** at a fixed target leg with `S` small against `q⁻`. -/
theorem vP_fine {d δ : ℝ} (hd : 0 < d) (hd1 : d ≤ 1) (hδ : 0 < δ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (x X q u T K h : ℝ) (ε : ℂ), VKin d δ X q ε u T K h →
    d ≤ x → x < 1 → |X - x| ≤ 1 / (d * q) → 2 * (1 + u + T) ≤ d * q →
      ‖gk (X + K) * vP (vcA ε X q K h) (vnA ε X) (vwA ε X q K h) X q ε K h - gk x * vMz x X q ε u T‖ ≤
        C * (q ^ (1 / 16 : ℝ) / q * (1 + u + T) ^ 2 * (1 + (Real.sqrt u)⁻¹)) := by
  obtain ⟨C1, p1, h1⟩ := vJ_bounds hd hd1 hδ
  obtain ⟨C2, p2, h2⟩ := vA_fine
  obtain ⟨C3, p3, h3⟩ := vA_crude
  obtain ⟨D, hD⟩ : ∃ D, D = 1 + (Real.sqrt (2 * d))⁻¹ := ⟨_, rfl⟩
  have D1 : 1 ≤ D := by have : 0 ≤ (Real.sqrt (2 * d))⁻¹ := by positivity
                        linarith
  obtain ⟨E1, hE1⟩ : ∃ E, E = 2 * C2 * C1 + 8 * C1 + 6 * C2 * C1 + 5 * C3 * C1 + 2 * C2 * C1 := ⟨_, rfl⟩
  have E10 : 0 ≤ E1 := by rw [hE1]; positivity
  obtain ⟨E2, hE2⟩ : ∃ E, E = 12 * (1 + 1 / d) / d ^ 2 + 18 / d ^ 4 := ⟨_, rfl⟩
  have E20 : 0 ≤ E2 := by rw [hE2]; positivity
  refine ⟨6 / (d ^ 2 * δ) * (E1 * D) + E2 / δ * (6 * C1 * D) + 6 * (2 / δ ^ 2 * (d⁻¹ * (4 * D) * (1 + 1 / d))), by positivity,
    fun x X q u T K h ε H hx hx1 hXx hS => ?_⟩
  obtain ⟨f1, f2, f3, f4, f5, f6, f7⟩ := H.facts hd
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, b1, b2⟩ := H
  have hq : 0 < q := by linarith
  have hX : 0 < X := by linarith
  have hx0 : 0 < x := by linarith
  have X1 : X ≤ 1 := by linarith
  have K1 : K ≤ 1 := by linarith
  have hε : ε ≠ 0 := norm_pos_iff.1 (hδ.trans_le b1)
  obtain ⟨S, hSd⟩ : ∃ S, S = 1 + u + T := ⟨_, rfl⟩
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = q ^ (1 / 16 : ℝ) := ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V, V = 1 + (Real.sqrt u)⁻¹ := ⟨_, rfl⟩
  have s0 : 0 ≤ (Real.sqrt u)⁻¹ := by positivity
  have V1 : 1 ≤ V := by linarith
  have S1 : 1 ≤ S := by linarith
  have Z1 : 1 ≤ Z := by rw [hZ]; exact Real.one_le_rpow a2 (by norm_num)
  have hdq : d * q ≤ q := by nlinarith
  have uS : u ≤ S := by linarith
  have TS : T ≤ S := by linarith
  have h2h : q ≤ 2 * h := by linarith
  have Kq : K * q ≤ S := by nlinarith
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = T + 2 * (X + K) * u := ⟨_, rfl⟩
  rw [← hκ] at f1 f2 f3 f6 f7
  have hκ0 : 0 < κ := lt_of_lt_of_le (by positivity) f2
  obtain ⟨hJ, hP⟩ := h1 X q κ ε a1 X1 a2 hκ0 f3 b1 b2
  obtain ⟨g1, g2, g3⟩ := h2 ε X q K h (by linarith) ⟨hX.le, X1⟩ ⟨a5, K1⟩ a2 a6.le (by linarith)
  obtain ⟨-, g4, -, -⟩ := h3 ε X q K h (by linarith) ⟨hX.le, X1⟩ ⟨a5, K1⟩ a2 a6.le (by linarith)
  have hVκ : 1 + (Real.sqrt κ)⁻¹ ≤ D * V := by
    have : 0 ≤ (Real.sqrt (2 * d))⁻¹ := by positivity
    rw [hD, hV]; nlinarith
  rw [← hZ] at hJ hP
  have hJ' : ∀ j : Fin 3, ‖vJ κ (2 * X * q) j ε‖ ≤ C1 * (Z / q * (D * V)) := fun j => (hJ j).trans (by gcongr)
  have eJ := vJ_zero hκ0 (by positivity : 0 < 2 * X * q) ε
  have j0 := hJ' 0
  have j1 := hJ' 1
  have j2 := hJ' 2
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two] at j0 j1 j2
  obtain ⟨J, hJe⟩ : ∃ J, J = Z / q * (D * V) := ⟨_, rfl⟩
  have qJ : q * J = Z * (D * V) := by rw [hJe]; field_simp
  have J00 : 0 ≤ J := by rw [hJe]; positivity
  rw [← hJe] at j0 j1 j2
  have ZDV : Z ≤ Z * (D * V) := le_mul_of_one_le_right (by linarith) (one_le_mul_of_one_le_of_one_le D1 V1)
  have ZDV0 : 0 ≤ Z * (D * V) := by positivity
  obtain ⟨P, hPe⟩ : ∃ P, P = ((2 * X * q : ℝ) : ℂ) ^ (-ε) := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = vcA ε X q K h := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n, n = vnA ε X := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, w = vwA ε X q K h := ⟨_, rfl⟩
  rw [← hc] at g1 g2
  rw [← hw] at g3
  rw [← hn] at g4
  rw [← hPe] at hP eJ
  rw [← hc, ← hn, ← hw]
  obtain ⟨es, hes⟩ : ∃ z : ℂ, z = 2 * (1 - ε) ^ 2 * X ^ 3 * q ^ 2 := ⟨_, rfl⟩
  obtain ⟨ws, hws⟩ : ∃ z : ℂ, z = (1 - ε) * X ^ 2 * q * (ε + 1 / 2) := ⟨_, rfl⟩
  rw [← hes] at g2
  rw [← hws] at g3
  have Kq2 : K * q ^ 2 ≤ S * q := by nlinarith
  have uq : (q - h) * q ≤ S * q := by rw [a7, sub_sub_cancel]; gcongr
  have n1 : ‖1 - ε‖ ≤ 17 / 16 := (norm_sub_le _ _).trans (by rw [norm_one]; linarith)
  have nX : ‖(X : ℂ)‖ ≤ 1 := by rwa [norm_real, Real.norm_of_nonneg hX.le]
  have nq : ‖(q : ℂ)‖ = q := by rw [norm_real, Real.norm_of_nonneg hq.le]
  have nT : ‖(T : ℂ) / 4‖ ≤ S / 2 := by
    rw [norm_div, norm_real, Real.norm_of_nonneg a4, Complex.norm_ofNat]; linarith
  have nκ : ‖(κ : ℂ)‖ ≤ 4 * q := by rwa [norm_real, Real.norm_of_nonneg hκ0.le]
  have nQ : ‖((2 * X * q : ℝ) : ℂ)‖ ≤ 2 * q := by rw [norm_real, Real.norm_of_nonneg (by positivity)]; nlinarith
  have nes : ‖es‖ ≤ 4 * q ^ 2 * ‖(X : ℂ)‖ := by
    rw [hes, norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, norm_pow, Complex.norm_ofNat, nq]
    have t1 : ‖1 - ε‖ ^ 2 ≤ 2 := by
      calc _ ≤ (17 / 16 : ℝ) ^ 2 := by gcongr
        _ ≤ 2 := by norm_num
    have t2 : ‖(X : ℂ)‖ ^ 3 ≤ ‖(X : ℂ)‖ := by
      calc ‖(X : ℂ)‖ ^ 3 = ‖(X : ℂ)‖ ^ 2 * ‖(X : ℂ)‖ := by ring
        _ ≤ 1 * ‖(X : ℂ)‖ := by gcongr; exact pow_le_one₀ (norm_nonneg _) nX
        _ = _ := one_mul _
    calc _ ≤ 2 * 2 * ‖(X : ℂ)‖ * q ^ 2 := by gcongr
      _ = _ := by ring
  have nws : ‖ws‖ ≤ 2 * q := by
    rw [hws, norm_mul, norm_mul, norm_mul, norm_pow, nq]
    have t1 : ‖ε + 1 / 2‖ ≤ 1 := (norm_add_le _ _).trans (by norm_num; linarith)
    have t2 : ‖(X : ℂ)‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) nX
    calc _ ≤ 17 / 16 * 1 * q * 1 := by gcongr
      _ ≤ _ := by linarith
  -- the collinear and the hard part
  obtain ⟨Vs, hVs⟩ : ∃ z : ℂ, z = es * ((2 * X * q - κ) / (2 * X * q) * vJ κ (2 * X * q) 0 ε) - ws * P := ⟨_, rfl⟩
  have cX : (X : ℂ) ≠ 0 := by exact_mod_cast hX.ne'
  have cq : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have reg : Vs / (2 * q * X ^ 2 * ε) = (1 - ε) ^ 2 / (2 * ε ^ 2) * (κ : ℂ) ^ (-ε) - (1 - ε) * (2 - ε + 2 * ε ^ 2) / (4 * ε ^ 2) * P := by
    rw [hVs, hes, hws]
    exact region_algebra cX cq hε (by rw [← eJ]; push_cast; ring)
  have bW1 : ‖vW c n w ε κ (2 * X * q) T - Vs‖ ≤ E1 * D * (S * Z * V) := by
    have e : vW c n w ε κ (2 * X * q) T - Vs =
        (-(1 - 2 * ε) * c 0 0 + ε * (c 1 0 + c 2 0 / 2) - es) * vJ κ (2 * X * q) 0 ε + es * (κ / (2 * X * q)) * vJ κ (2 * X * q) 0 ε +
        ((-(1 - 2 * ε) * c 0 1 + ε * (c 1 1 + c 2 1 / 2)) * vJ κ (2 * X * q) 1 ε +
          (-(1 - 2 * ε) * c 0 2 + ε * (c 1 2 + c 2 2 / 2)) * vJ κ (2 * X * q) 2 ε) +
        T / 4 * n * (((2 * X * q : ℝ) : ℂ) * vJ κ (2 * X * q) 1 ε + κ * (vJ κ (2 * X * q) 0 ε - vJ κ (2 * X * q) 1 ε)) -
        ((w.1 + w.2 / 2) / 2 - ws) * P := by
      rw [hVs, hPe]; unfold vW
      simp only [Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two]
      push_cast
      field_simp
      ring
    have co : ∀ j : Fin 3, (∀ i, ‖c i j‖ ≤ C2 * (K * q ^ 2)) → ‖-(1 - 2 * ε) * c 0 j + ε * (c 1 j + c 2 j / 2)‖ ≤ 3 * (C2 * (S * q)) :=
      fun j hj => by
      have n1 : ‖-(1 - 2 * ε)‖ ≤ 2 := by
        rw [norm_neg]; refine (norm_sub_le _ _).trans ?_
        rw [norm_one, norm_mul, Complex.norm_ofNat]; linarith
      have hj' : ∀ i, ‖c i j‖ ≤ C2 * (S * q) := fun i => (hj i).trans (by gcongr)
      have n2 : ‖c 1 j + c 2 j / 2‖ ≤ 2 * (C2 * (S * q)) := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_div, Complex.norm_ofNat]
        linarith [hj' 1, hj' 2, norm_nonneg (c 2 j)]
      have e0 : 0 ≤ C2 * (S * q) := by positivity
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul]
      calc _ ≤ 2 * (C2 * (S * q)) + 1 / 16 * (2 * (C2 * (S * q))) := by gcongr; exact hj' 0
        _ ≤ _ := by linarith
    have t1 : ‖(-(1 - 2 * ε) * c 0 0 + ε * (c 1 0 + c 2 0 / 2) - es) * vJ κ (2 * X * q) 0 ε‖ ≤ C2 * (S * q + S * q) * (C1 * J) := by
      rw [norm_mul]; gcongr; exact g2.trans (by gcongr)
    have t2 : ‖es * (κ / (2 * X * q)) * vJ κ (2 * X * q) 0 ε‖ ≤ 8 * (S * q) * (C1 * J) := by
      rw [norm_mul, norm_mul, norm_div, norm_mul, norm_mul, nq, Complex.norm_ofNat]
      have nκ' : ‖(κ : ℂ)‖ ≤ 2 * S := by rw [norm_real, Real.norm_of_nonneg hκ0.le, hSd]; exact f6
      have hXn : 0 < ‖(X : ℂ)‖ := norm_pos_iff.2 cX
      have : ‖es‖ * (‖(κ : ℂ)‖ / (2 * ‖(X : ℂ)‖ * q)) ≤ 8 * (S * q) := by
        calc _ ≤ 4 * q ^ 2 * ‖(X : ℂ)‖ * (2 * S / (2 * ‖(X : ℂ)‖ * q)) := by gcongr
          _ = 4 * (S * q) := by field_simp
          _ ≤ _ := by gcongr; norm_num
      gcongr
    have t3 : ‖(-(1 - 2 * ε) * c 0 1 + ε * (c 1 1 + c 2 1 / 2)) * vJ κ (2 * X * q) 1 ε +
          (-(1 - 2 * ε) * c 0 2 + ε * (c 1 2 + c 2 2 / 2)) * vJ κ (2 * X * q) 2 ε‖ ≤ 6 * (C2 * (S * q)) * (C1 * J) := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul]
      calc _ ≤ 3 * (C2 * (S * q)) * (C1 * J) + 3 * (C2 * (S * q)) * (C1 * J) := by
            gcongr
            exacts [co 1 fun i => (g1 i).1, co 2 fun i => (g1 i).2]
        _ = _ := by ring
    have t4 : ‖(T : ℂ) / 4 * n * (((2 * X * q : ℝ) : ℂ) * vJ κ (2 * X * q) 1 ε + κ * (vJ κ (2 * X * q) 0 ε - vJ κ (2 * X * q) 1 ε))‖ ≤
        S / 2 * C3 * (10 * q * (C1 * J)) := by
      rw [norm_mul, norm_mul]
      have s : ‖((2 * X * q : ℝ) : ℂ) * vJ κ (2 * X * q) 1 ε + κ * (vJ κ (2 * X * q) 0 ε - vJ κ (2 * X * q) 1 ε)‖ ≤ 10 * q * (C1 * J) := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, norm_mul]
        calc _ ≤ 2 * q * (C1 * J) + 4 * q * (C1 * J + C1 * J) := by
              gcongr
              exact (norm_sub_le _ _).trans (add_le_add j0 j1)
          _ = _ := by ring
      gcongr
    have t5 : ‖((w.1 + w.2 / 2) / 2 - ws) * P‖ ≤ C2 * (S + S) * (C1 * Z) := by
      rw [norm_mul]; gcongr
      refine g3.trans ?_
      have : q - h ≤ S := by rw [a7, sub_sub_cancel]; exact uS
      gcongr
    rw [e]
    refine (norm_sub_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
      ((norm_add_le _ _).trans (add_le_add t1 t2)) t3)) t4)) t5).trans ?_)
    have r1 : C2 * (S + S) * (C1 * Z) ≤ 2 * C2 * C1 * S * (Z * (D * V)) := by
      calc _ = 2 * C2 * C1 * S * Z := by ring
        _ ≤ _ := by gcongr
    calc _ ≤ (2 * C2 * C1 + 8 * C1 + 6 * C2 * C1 + 5 * C3 * C1) * S * (q * J) + 2 * C2 * C1 * S * (Z * (D * V)) := by linarith
      _ = _ := by rw [qJ, hE1]; ring
  have bVs : ‖Vs‖ ≤ 6 * C1 * D * (q * Z * V) := by
    have r0 : ‖((2 * (X : ℂ) * q - κ) / (2 * X * q))‖ ≤ 1 := by
      rw [show (2 * (X : ℂ) * q - κ) / (2 * X * q) = (((2 * X * q - κ) / (2 * X * q) : ℝ) : ℂ) by push_cast; ring, norm_real, Real.norm_eq_abs,
        abs_of_nonneg, div_le_one (by positivity)]
      · linarith
      · have : κ ≤ 2 * X * q := by
          have : d * q ≤ X * q := by gcongr
          nlinarith
        exact div_nonneg (by linarith) (by positivity)
    have q2 : 0 ≤ q ^ 2 := by positivity
    have nes' : ‖es‖ ≤ 4 * q ^ 2 := nes.trans (by nlinarith)
    rw [hVs]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_mul]
    calc _ ≤ 4 * q ^ 2 * (1 * (C1 * J)) + 2 * q * (C1 * Z) := by gcongr
      _ ≤ 4 * q * C1 * (q * J) + 2 * q * C1 * (Z * (D * V)) := by
          have : 2 * q * C1 * Z ≤ 2 * q * C1 * (Z * (D * V)) := by gcongr
          nlinarith
      _ = _ := by rw [qJ]; ring
  -- powers of the two masses
  have hκκ : |κ - (T + 2 * x * u)| ≤ 2 * u * ((1 + 1 / d) * (S / q)) := by
    have e : κ - (T + 2 * x * u) = 2 * u * ((X - x) + K) := by rw [hκ]; ring
    rw [e, abs_mul, abs_of_nonneg (by positivity)]
    gcongr
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_nonneg a5]
    have k1 : K ≤ S / q := by rw [le_div_iff₀ hq]; exact Kq
    have k2 : 1 / (d * q) ≤ 1 / d * (S / q) := by
      rw [show 1 / d * (S / q) = S / (d * q) by field_simp]; gcongr
    linarith
  have bk : ‖(κ : ℂ) ^ (-ε) - ((T + 2 * x * u : ℝ) : ℂ) ^ (-ε)‖ ≤ d⁻¹ * (4 * D) * (1 + 1 / d) * (S ^ 2 * V / q) := by
    have hm : 0 < 2 * d * u := by positivity
    have l1 : 2 * d * u ≤ T + 2 * x * u := by nlinarith [mul_le_mul_of_nonneg_right hx a3.le]
    refine (cpow_sub_le hm f2 l1 S1 (by linarith) (by nlinarith) b2).trans ?_
    have i1 : 1 + (Real.sqrt (2 * d * u))⁻¹ ≤ D * V := by
      rw [Real.sqrt_mul (by positivity), mul_inv, hD, hV]
      have : 0 ≤ (Real.sqrt (2 * d))⁻¹ := by positivity
      nlinarith
    calc _ ≤ (2 * d * u)⁻¹ * (4 * S * (D * V)) * (2 * u * ((1 + 1 / d) * (S / q))) := by gcongr
      _ = _ := by field_simp
  -- the profile
  obtain ⟨gk0, gkL, -⟩ := gk_props
  have hgg : |gk (X + K) - gk x| ≤ 12 * ((1 + 1 / d) * ((1 + u + T) / q)) := by
    refine (gkL _ _ (by linarith) hx0).trans ?_
    gcongr
    rw [show X + K - x = (X - x) + K by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_nonneg a5, ← hSd]
    have k1 : K ≤ S / q := by rw [le_div_iff₀ hq]; exact Kq
    have k2 : 1 / (d * q) ≤ 1 / d * (S / q) := by
      rw [show 1 / d * (S / q) = S / (d * q) by field_simp]; gcongr
    linarith
  have cs := coeff_split hd hd1 a1 a2 a3.le a4 a5 a7 a8 a9 h2h (gk0 (X + K)) hgg
  rw [← hSd, ← hE2] at cs
  have cp : (X : ℂ) + K ≠ 0 := by rw [← ofReal_add]; exact_mod_cast (by linarith : X + K ≠ 0)
  have ch : (h : ℂ) ≠ 0 := by exact_mod_cast a6.ne'
  have fin : gk (X + K) * vP c n w X q ε K h - gk x * vMz x X q ε u T =
      gk (X + K) * ((vW c n w ε κ (2 * X * q) T - Vs) / (2 * h * ((X : ℂ) + K) ^ 2 * ε)) +
      ((gk (X + K) / (2 * h * (X + K) ^ 2) - gk x / (2 * q * X ^ 2) : ℝ) : ℂ) * (Vs / ε) +
      gk x * ((1 - ε) ^ 2 / (2 * ε ^ 2) * ((κ : ℂ) ^ (-ε) - ((T + 2 * x * u : ℝ) : ℂ) ^ (-ε))) := by
    have e : gk x * vMz x X q ε u T = gk x * (Vs / (2 * q * X ^ 2 * ε)) -
        gk x * ((1 - ε) ^ 2 / (2 * ε ^ 2) * ((κ : ℂ) ^ (-ε) - ((T + 2 * x * u : ℝ) : ℂ) ^ (-ε))) := by
      rw [reg, hPe]; unfold vMz; ring
    rw [e]
    unfold vP
    rw [f1, ← a8]
    push_cast
    field_simp
    ring
  have ng : ∀ t, ‖((gk t : ℝ) : ℂ)‖ ≤ 6 := fun t => by rw [norm_real, Real.norm_of_nonneg (gk0 t).1]; exact (gk0 t).2
  have r1 : ‖gk (X + K) * ((vW c n w ε κ (2 * X * q) T - Vs) / (2 * h * ((X : ℂ) + K) ^ 2 * ε))‖ ≤
      6 / (d ^ 2 * δ) * (E1 * D) * (Z / q * S * V) := by
    have hDn : q * (d ^ 2 * δ) ≤ ‖2 * (h : ℂ) * ((X : ℂ) + K) ^ 2 * ε‖ := by
      rw [norm_mul, norm_mul, norm_mul, norm_pow, Complex.norm_ofNat, norm_real, Real.norm_of_nonneg a6.le, ← ofReal_add, norm_real,
        Real.norm_of_nonneg (by positivity)]
      have : d ≤ X + K := by linarith
      rw [mul_assoc (2 * h)]
      gcongr
    rw [norm_mul, norm_div]
    calc _ ≤ 6 * (E1 * D * (S * Z * V) / (q * (d ^ 2 * δ))) := by gcongr; exact ng _
      _ = _ := by field_simp
  have r2 : ‖((gk (X + K) / (2 * h * (X + K) ^ 2) - gk x / (2 * q * X ^ 2) : ℝ) : ℂ) * (Vs / ε)‖ ≤ E2 / δ * (6 * C1 * D) * (Z / q * S * V) := by
    rw [norm_mul, norm_real, Real.norm_eq_abs, norm_div]
    calc _ ≤ E2 * (S / q ^ 2) * (6 * C1 * D * (q * Z * V) / δ) := by gcongr
      _ = _ := by field_simp
  have r3 : ‖gk x * ((1 - ε) ^ 2 / (2 * ε ^ 2) * ((κ : ℂ) ^ (-ε) - ((T + 2 * x * u : ℝ) : ℂ) ^ (-ε)))‖ ≤
      6 * (2 / δ ^ 2 * (d⁻¹ * (4 * D) * (1 + 1 / d))) * (S ^ 2 * V / q) := by
    have hδ2 : δ ^ 2 ≤ ‖ε‖ ^ 2 := by gcongr
    have c1 : ‖(1 - ε) ^ 2 / (2 * ε ^ 2)‖ ≤ 2 / δ ^ 2 := by
      rw [norm_div, norm_pow, norm_mul, norm_pow, Complex.norm_ofNat]
      have : ‖1 - ε‖ ^ 2 ≤ (17 / 16) ^ 2 := by gcongr
      exact div_le_div₀ (by norm_num) (by linarith) (by positivity) (by linarith [sq_nonneg ‖ε‖])
    rw [norm_mul, norm_mul]
    calc _ ≤ 6 * (2 / δ ^ 2 * (d⁻¹ * (4 * D) * (1 + 1 / d) * (S ^ 2 * V / q))) := by gcongr; exact ng _
      _ = _ := by ring
  rw [fin]
  refine ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add r1 r2)) r3)).trans ?_
  rw [← hSd, ← hV, ← hZ, add_mul, add_mul]
  have m1 : Z / q * S * V ≤ Z / q * S ^ 2 * V := by
    have : S ≤ S ^ 2 := by nlinarith
    gcongr
  have m2 : S ^ 2 * V / q ≤ Z / q * S ^ 2 * V := by
    calc S ^ 2 * V / q = 1 / q * S ^ 2 * V := by ring
      _ ≤ _ := by gcongr
  gcongr

end DISFact.NonVac
