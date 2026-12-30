import DISFact.Assembly.GenericVertexVirtPt

/-!
# [P5.G.v] The vertex virtual cut minus its regions, integrated over the target leg, for a general density

`gCut` is the integral of the exact cut in the variables `(k⁻, k_T)`; `gReg` is the integral of the two regions with the density at
`k⁺ = x`. Their difference is `O((q⁻)^{-β/4})`, where `β` is the Hölder exponent of H3 in `k⁺`.
-/

namespace DISFact.NonVac

open Complex Set MeasureTheory Filter Topology

set_option maxHeartbeats 3200000

variable {G : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → ℂ} {α M β : ℝ}

/-- **[P5.G.v.d13]** The exact cut at a fixed target leg `z = (k⁻, k_T)`, without `Γ(1+ε) B(1-ε, 1-ε)`; `k⁺ = X + k_T²/(2 K⁻)`,
`K⁻ = k⁻ + q⁻`. The coefficients `c`, `n`, `w` are those of a photon mode. -/
noncomputable def gE (G : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → ℂ) (c : ℝ → ℝ → Fin 3 → Fin 3 → ℂ) (n : ℝ → ℂ) (w : ℝ → ℝ → ℂ × ℂ) (X q : ℝ)
    (ε : ℂ) (z : LF.Momentum) : ℂ :=
  if 0 < z.1 + q then G (X + ‖z.2‖ ^ 2 / (2 * (z.1 + q))) z.1 z.2 *
    vP (c (‖z.2‖ ^ 2 / (2 * (z.1 + q))) (z.1 + q)) (n (‖z.2‖ ^ 2 / (2 * (z.1 + q)))) (w (‖z.2‖ ^ 2 / (2 * (z.1 + q))) (z.1 + q)) X q ε
      (‖z.2‖ ^ 2 / (2 * (z.1 + q))) (z.1 + q) else 0

/-- **[P5.G.v.d14]** The two regions at a fixed target leg, with the density at `k⁺ = x`. -/
noncomputable def gR (G : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → ℂ) (x X q : ℝ) (ε : ℂ) (z : LF.Momentum) : ℂ :=
  G x z.1 z.2 * gM X q ε (‖z.2‖ ^ 2 - 2 * x * z.1)

/-- **[P5.G.v.22]** The alternatives at a fixed leg: the density vanishes, or the kinematics [P5.G.v.d5] holds. -/
theorem gE_cases (hG : GenDens G α M) {d δ X q : ℝ} {ε : ℂ} (hd : 0 < d) (hX : d ≤ X) (hq : 1 ≤ q) (e1 : δ ≤ ‖ε‖) (e2 : ‖ε‖ ≤ 1 / 16)
    (z : LF.Momentum) (hz : 0 < z.1 + q) : G (X + ‖z.2‖ ^ 2 / (2 * (z.1 + q))) z.1 z.2 = 0 ∨
      GKin d δ X q ε (‖z.2‖ ^ 2 / (2 * (z.1 + q))) (z.1 + q) := by
  have hK : 0 ≤ ‖z.2‖ ^ 2 / (2 * (z.1 + q)) := by positivity
  rcases le_or_gt 1 (X + ‖z.2‖ ^ 2 / (2 * (z.1 + q))) with h | h
  · exact .inl (hG.edge _ _ _ h)
  rcases le_or_gt (gKap X q (‖z.2‖ ^ 2 / (2 * (z.1 + q))) (z.1 + q)) 0 with h1 | h1
  · refine .inl (hG.space _ _ _ (by linarith) ?_)
    have e : 2 * (‖z.2‖ ^ 2 / (2 * (z.1 + q))) * (z.1 + q) = ‖z.2‖ ^ 2 := by field_simp
    unfold gKap at h1
    rw [e, add_sub_cancel_right] at h1
    linarith
  · exact .inr ⟨hX, hq, hK, hz, h.le, h1, e1, e2⟩

/-- **[P5.G.v.23]** `S ≥ 1`, and the powers of `S` that are used. -/
theorem gS_pows (z : LF.Momentum) : 1 ≤ gS z.1 (‖z.2‖ ^ 2) ∧
    gS z.1 (‖z.2‖ ^ 2) ^ (-3 : ℝ) = gS z.1 (‖z.2‖ ^ 2) ^ (-(1 / 2) : ℝ) * gW z ∧ gS z.1 (‖z.2‖ ^ 2) ^ (-(1 / 2) : ℝ) ≤ 1 ∧
    gS z.1 (‖z.2‖ ^ 2) ^ (-5 : ℝ) * gS z.1 (‖z.2‖ ^ 2) ^ 2 ≤ gW z ∧
    gS z.1 (‖z.2‖ ^ 2) ^ (-5 : ℝ) * gS z.1 (‖z.2‖ ^ 2) ≤ gS z.1 (‖z.2‖ ^ 2) ^ (-(1 / 2) : ℝ) * gW z := by
  have S1 : 1 ≤ gS z.1 (‖z.2‖ ^ 2) := by unfold gS; nlinarith [abs_nonneg z.1, sq_nonneg ‖z.2‖]
  unfold gW
  obtain ⟨S, hS⟩ : ∃ S, S = gS z.1 (‖z.2‖ ^ 2) := ⟨_, rfl⟩
  rw [← hS] at S1 ⊢
  have S0 : 0 < S := by linarith
  refine ⟨S1, ?_, Real.rpow_le_one_of_one_le_of_nonpos S1 (by norm_num), ?_, ?_⟩
  · rw [← Real.rpow_add S0]; norm_num
  · rw [← Real.rpow_natCast, ← Real.rpow_add S0]
    exact Real.rpow_le_rpow_of_exponent_le S1 (by norm_num)
  · rw [← Real.rpow_add S0]
    nth_rewrite 2 [← Real.rpow_one S]
    rw [← Real.rpow_add S0]
    exact Real.rpow_le_rpow_of_exponent_le S1 (by norm_num)

/-- **[P5.G.v.24] The crude bound of the exact cut,** at every target leg. The decay of H3 up to `k⁺ = P⁺` is enough. -/
theorem gE_crude (hG : GenDens G α M) (hs : GenShift G β) {d δ C0 : ℝ} (hd : 0 < d) (hd1 : d ≤ 1) (hδ : 0 < δ) (hC : 0 ≤ C0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (X q : ℝ) (ε : ℂ) (c : ℝ → ℝ → Fin 3 → Fin 3 → ℂ) (n : ℝ → ℂ) (w : ℝ → ℝ → ℂ × ℂ), d ≤ X → 1 ≤ q → δ ≤ ‖ε‖ →
      ‖ε‖ ≤ 1 / 16 → (∀ K h, 0 ≤ K → K ≤ 1 → 0 ≤ h → h ≤ 1 / d * q → VBd C0 q (c K h) (n K) (w K h)) → ∀ z : LF.Momentum,
        ‖gE G c n w X q ε z‖ ≤ C * q ^ (1 / 16 : ℝ) * (gS z.1 (‖z.2‖ ^ 2) ^ (-(1 / 2) : ℝ) *
          (if 0 < z.1 + q then gW z * gU (gKz X q z) else 0) + q ^ (-3 : ℝ) * gH q z) := by
  obtain ⟨C1, p1, h1⟩ := gP_crude hd hd1 hδ hC
  obtain ⟨C2, p2, h2, -, -⟩ := dens_S hG hs hd
  obtain ⟨-, -, nW, nH⟩ := gWeights_nonneg
  refine ⟨C2 * C1 * 4 + C2 * C1 * (8 * (1 + (Real.sqrt d)⁻¹)), by positivity, fun X q ε c n w a1 a2 a3 a4 hB z => ?_⟩
  have hq : 0 < q := by linarith
  obtain ⟨S1, s3, -, -, -⟩ := gS_pows z
  have hU : 0 ≤ gU (gKz X q z) := by linarith [(gWeights_nonneg.1 (gKz X q z)).1]
  have rhs1 : 0 ≤ gS z.1 (‖z.2‖ ^ 2) ^ (-(1 / 2) : ℝ) * (if 0 < z.1 + q then gW z * gU (gKz X q z) else 0) := by
    refine mul_nonneg (Real.rpow_nonneg (by linarith) _) ?_
    split_ifs
    · exact mul_nonneg (nW z) hU
    · exact le_rfl
  have rhs2 : 0 ≤ q ^ (-3 : ℝ) * gH q z := mul_nonneg (by positivity) (nH q z hq)
  have Z0 : 0 ≤ q ^ (1 / 16 : ℝ) := by positivity
  by_cases hz : 0 < z.1 + q
  swap
  · unfold gE; rw [ite_eq_right hz, norm_zero]
    exact mul_nonneg (by positivity) (add_nonneg rhs1 rhs2)
  rcases gE_cases hG hd a1 a2 a3 a4 z hz with h0 | H
  · unfold gE; rw [ite_eq_left hz, h0, zero_mul, norm_zero]
    exact mul_nonneg (by positivity) (add_nonneg rhs1 rhs2)
  obtain ⟨-, f2, -, -⟩ := H.facts hd
  have hKK := H.hK
  have hXK := H.h1
  have hκ := H.kap
  have hP := h1 X q _ _ ε _ _ _ H (hB _ _ hKK (by linarith) hz.le f2)
  have hD := h2 (X + ‖z.2‖ ^ 2 / (2 * (z.1 + q))) z.1 z.2 (by linarith)
  have p3 : 0 ≤ gS z.1 (‖z.2‖ ^ 2) ^ (-3 : ℝ) := Real.rpow_nonneg (by linarith) _
  have hV0 : 0 ≤ gV (gKz X q z) := by unfold gV; positivity
  have eE : ‖gE G c n w X q ε z‖ ≤ C2 * gS z.1 (‖z.2‖ ^ 2) ^ (-3 : ℝ) * (C1 * (q ^ (1 / 16 : ℝ) * (q / (z.1 + q)) * gV (gKz X q z))) := by
    unfold gE; rw [ite_eq_left hz, norm_mul]
    exact mul_le_mul hD hP (norm_nonneg _) (by positivity)
  refine eE.trans ?_
  rcases le_or_gt (q / 2) (z.1 + q) with hh | hh
  · have r1 : q / (z.1 + q) ≤ 2 := by rw [div_le_iff₀ hz]; linarith
    have r2 := (gV_le hκ).1
    rw [← gKz] at r2
    rw [ite_eq_left hz] at rhs1 ⊢
    rw [s3]
    have t0 : 0 ≤ gS z.1 (‖z.2‖ ^ 2) ^ (-(1 / 2) : ℝ) * gW z := mul_nonneg (Real.rpow_nonneg (by linarith) _) (nW z)
    calc _ ≤ C2 * (gS z.1 (‖z.2‖ ^ 2) ^ (-(1 / 2) : ℝ) * gW z) * (C1 * (q ^ (1 / 16 : ℝ) * 2 * (2 * gU (gKz X q z)))) := by gcongr
      _ = C2 * C1 * 4 * q ^ (1 / 16 : ℝ) * (gS z.1 (‖z.2‖ ^ 2) ^ (-(1 / 2) : ℝ) * (gW z * gU (gKz X q z)) + 0) := by ring
      _ ≤ _ := by
          gcongr
          linarith [show 0 ≤ C2 * C1 * (8 * (1 + (Real.sqrt d)⁻¹)) by positivity]
  · have hT : ‖z.2‖ ^ 2 ≤ 2 * (z.1 + q) := by
      have : ‖z.2‖ ^ 2 / (2 * (z.1 + q)) ≤ 1 := by linarith
      rwa [div_le_iff₀ (by positivity), one_mul] at this
    have eH : gH q z = q / (z.1 + q) := by unfold gH; rw [ite_eq_left ⟨hz, hh, hT⟩]
    have hS : q / 2 ≤ gS z.1 (‖z.2‖ ^ 2) := by
      unfold gS; linarith [neg_le_abs z.1, sq_nonneg ‖z.2‖]
    have s8 : gS z.1 (‖z.2‖ ^ 2) ^ (-3 : ℝ) ≤ 8 * q ^ (-3 : ℝ) := by
      refine (Real.rpow_le_rpow_of_nonpos (by positivity) hS (by norm_num)).trans (le_of_eq ?_)
      rw [Real.div_rpow hq.le zero_le_two, show ((2 : ℝ) ^ (-3 : ℝ)) = 1 / 8 by
        rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg zero_le_two, Real.rpow_natCast]; norm_num]
      ring
    have hκd : d ≤ gKz X q z := by
      have e : gKz X q z = 2 * X * (q - (z.1 + q)) + 2 * (‖z.2‖ ^ 2 / (2 * (z.1 + q))) * q := by unfold gKz gKap; ring
      have g1 : X * (q / 2) ≤ X * (q - (z.1 + q)) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      have g2 : d * 1 ≤ X * q := mul_le_mul a1 a2 zero_le_one (by linarith)
      have g3 : 0 ≤ ‖z.2‖ ^ 2 / (2 * (z.1 + q)) * q := by positivity
      rw [e]; linarith
    have r2 : gV (gKz X q z) ≤ 1 + (Real.sqrt d)⁻¹ := by
      unfold gV
      have := inv_anti₀ (Real.sqrt_pos.2 hd) (Real.sqrt_le_sqrt hκd)
      linarith
    rw [eH] at rhs2 ⊢
    calc _ ≤ C2 * (8 * q ^ (-3 : ℝ)) * (C1 * (q ^ (1 / 16 : ℝ) * (q / (z.1 + q)) * (1 + (Real.sqrt d)⁻¹))) := by gcongr
      _ = C2 * C1 * (8 * (1 + (Real.sqrt d)⁻¹)) * q ^ (1 / 16 : ℝ) * (0 + q ^ (-3 : ℝ) * (q / (z.1 + q))) := by ring
      _ ≤ _ := by
          gcongr
          linarith [show 0 ≤ C2 * C1 * 4 by positivity]

/-- **[P5.G.v.25] The crude bound of the regions,** with a small power of `q⁻`. -/
theorem gR_crude (hG : GenDens G α M) (hs : GenShift G β) {d δ x : ℝ} (hd : 0 < d) (hdx : d ≤ x) (hdx1 : x ≤ 1 - d) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (X q r : ℝ) (ε : ℂ), d ≤ X → X ≤ 1 → 1 ≤ q → δ ≤ ‖ε‖ → ‖ε‖ ≤ r → r ≤ 1 / 16 → ∀ z : LF.Momentum,
      ‖gR G x X q ε z‖ ≤ C * q ^ r * (gS z.1 (‖z.2‖ ^ 2) ^ (-(1 / 2) : ℝ) * (gW z * gU (‖z.2‖ ^ 2 - 2 * x * z.1))) := by
  obtain ⟨C1, p1, h1⟩ := gM_bound hd hδ
  obtain ⟨C2, p2, -, h2, -⟩ := dens_S hG hs hd
  refine ⟨C2 * C1 * 2, by positivity, fun X q r ε a1 a2 a3 a4 a5 a6 z => ?_⟩
  obtain ⟨S1, -, -, -, s5⟩ := gS_pows z
  have hx : 0 < x := by linarith
  have hU : 0 ≤ gU (‖z.2‖ ^ 2 - 2 * x * z.1) := by linarith [(gWeights_nonneg.1 (‖z.2‖ ^ 2 - 2 * x * z.1)).1]
  have rhs : 0 ≤ gS z.1 (‖z.2‖ ^ 2) ^ (-(1 / 2) : ℝ) * (gW z * gU (‖z.2‖ ^ 2 - 2 * x * z.1)) :=
    mul_nonneg (Real.rpow_nonneg (by linarith) _) (mul_nonneg (gWeights_nonneg.2.2.1 z) hU)
  unfold gR
  rcases le_or_gt (‖z.2‖ ^ 2 - 2 * x * z.1) 0 with h | h
  · rw [hG.space x z.1 z.2 hx (by linarith), zero_mul, norm_zero]
    exact mul_nonneg (by positivity) rhs
  have hS : ‖z.2‖ ^ 2 - 2 * x * z.1 ≤ 4 * gS z.1 (‖z.2‖ ^ 2) := by
    unfold gS
    have : -(x * z.1) ≤ |z.1| := by
      calc _ ≤ |x * z.1| := neg_le_abs _
        _ = x * |z.1| := by rw [abs_mul, abs_of_pos hx]
        _ ≤ 1 * |z.1| := by gcongr; linarith
        _ = _ := one_mul _
    nlinarith [abs_nonneg z.1, sq_nonneg ‖z.2‖]
  have b := h1 X q _ _ r ε a1 a2 a3 h hS S1 a4 a5 a6
  have g := h2 x z.1 z.2 hdx hdx1
  have p5 : 0 ≤ gS z.1 (‖z.2‖ ^ 2) ^ (-5 : ℝ) := Real.rpow_nonneg (by linarith) _
  rw [norm_mul]
  calc _ ≤ C2 * gS z.1 (‖z.2‖ ^ 2) ^ (-5 : ℝ) * (C1 * (q ^ r * gS z.1 (‖z.2‖ ^ 2) * (2 * gU (‖z.2‖ ^ 2 - 2 * x * z.1)))) := by
        refine mul_le_mul g (b.trans ?_) (norm_nonneg _) (by positivity)
        gcongr; exact (gV_le h).1
    _ = C2 * C1 * 2 * q ^ r * (gS z.1 (‖z.2‖ ^ 2) ^ (-5 : ℝ) * gS z.1 (‖z.2‖ ^ 2) * gU (‖z.2‖ ^ 2 - 2 * x * z.1)) := by ring
    _ ≤ C2 * C1 * 2 * q ^ r * (gS z.1 (‖z.2‖ ^ 2) ^ (-(1 / 2) : ℝ) * gW z * gU (‖z.2‖ ^ 2 - 2 * x * z.1)) := by gcongr
    _ = _ := by ring

/-- **[P5.G.v.26] The bulk `S ≤ c q⁻`:** the exact cut minus the regions. The shift in `k⁺` uses `holder` of H3 at a fixed margin. -/
theorem bulk_bound (hG : GenDens G α M) (hs : GenShift G β) {d δ x : ℝ} (hd : 0 < d) (hdx : 2 * d ≤ x) (hdx1 : x ≤ 1 - 2 * d) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (X q : ℝ) (ε : ℂ), d ≤ X → X ≤ x → |X - x| ≤ 1 / (d * q) → 1 ≤ q → δ ≤ ‖ε‖ → ‖ε‖ ≤ β / 16 → ∀ z : LF.Momentum,
      2 * gS z.1 (‖z.2‖ ^ 2) ≤ d * q →
      ‖gE G (fun K h => vcA ε X q K h) (fun _ => vnA ε X) (fun K h => vwA ε X q K h) X q ε z - gR G x X q ε z‖ ≤
        C * q ^ (-(β / 4)) * gB x X q z := by
  have hd1 : d ≤ 1 := by linarith
  have b0 := hs.1
  have b1 := hs.2.1
  obtain ⟨C1, p1, h1⟩ := gP_fine hd hd1 hδ
  obtain ⟨C2, p2, -, h2, h3⟩ := dens_S hG hs hd
  obtain ⟨C4, p4, h4⟩ := gM_bound hd hδ
  obtain ⟨L, hL⟩ : ∃ L, L = 1 + 1 / d := ⟨_, rfl⟩
  have L1 : 1 ≤ L := by rw [hL]; linarith [show 0 < 1 / d by positivity]
  refine ⟨C2 * C1 * 2 + C2 * L * C4 * 2 + C2 * (32 / δ ^ 2) * (2 * L), by positivity, fun X q ε a1 a2 a3 a4 a5 a6 z hS => ?_⟩
  have e2 : ‖ε‖ ≤ 1 / 16 := by linarith
  have hq : 0 < q := by linarith
  have hX : 0 < X := by linarith
  have hx : 0 < x := by linarith
  obtain ⟨S1, -, -, s2, -⟩ := gS_pows z
  have nW := gWeights_nonneg.2.2.1 z
  obtain ⟨S, hSd⟩ : ∃ S, S = gS z.1 (‖z.2‖ ^ 2) := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T, T = ‖z.2‖ ^ 2 := ⟨_, rfl⟩
  have T0 : 0 ≤ T := by rw [hT]; positivity
  have uS : |z.1| ≤ S := by rw [hSd]; unfold gS; linarith [sq_nonneg ‖z.2‖]
  have TS : T ≤ S := by rw [hSd, hT]; unfold gS; linarith [abs_nonneg z.1]
  have TuS : T + 2 * |z.1| ≤ 2 * S := by rw [hSd, hT]; unfold gS; linarith [sq_nonneg ‖z.2‖]
  rw [← hSd] at S1 s2 hS
  have dq : d * q ≤ q := by nlinarith
  have hz : 0 < z.1 + q := by linarith [neg_le_abs z.1]
  have hzh : q ≤ 2 * (z.1 + q) := by linarith [neg_le_abs z.1]
  obtain ⟨K, hK⟩ : ∃ K, K = ‖z.2‖ ^ 2 / (2 * (z.1 + q)) := ⟨_, rfl⟩
  have K0 : 0 ≤ K := by rw [hK]; positivity
  have eTK : 2 * K * (z.1 + q) = T := by rw [hK, ← hT]; field_simp
  have KS : K ≤ S / q := by
    rw [hK, ← hT]
    calc _ ≤ T / q := by gcongr
      _ ≤ _ := by gcongr
  have Kd : K ≤ d / 2 := KS.trans (by rw [div_le_iff₀ hq]; linarith)
  have i1 : d ≤ X + K := by linarith
  have i2 : X + K ≤ 1 - d := by linarith
  have i3 : x ≤ 1 - d := by linarith
  have shift : |X + K - x| ≤ L * (S / q) := by
    rw [show X + K - x = (X - x) + K by ring, hL]
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_nonneg K0]
    have k2 : 1 / (d * q) ≤ 1 / d * (S / q) := by
      rw [show 1 / d * (S / q) = S / (d * q) by field_simp]; gcongr
    linarith
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = gKz X q z := ⟨_, rfl⟩
  obtain ⟨κ', hκ'⟩ : ∃ κ', κ' = ‖z.2‖ ^ 2 - 2 * x * z.1 := ⟨_, rfl⟩
  have eκ : κ = T - 2 * (X + K) * z.1 := by
    rw [hκ]; unfold gKz gKap; rw [← hK, eTK]; ring
  have U0 : 0 ≤ gU κ := by linarith [(gWeights_nonneg.1 κ).1]
  have U0' : 0 ≤ gU κ' := by linarith [(gWeights_nonneg.1 κ').1]
  have eB : gB x X q z = gW z * (gU κ + gU κ') := by unfold gB; rw [ite_eq_left hz, ← hκ, ← hκ']; ring
  have pb : ∀ y : ℝ, 0 ≤ y → y ≤ 1 → |y * z.1| ≤ |z.1| := fun y h0 h1 => by
    rw [abs_mul, abs_of_nonneg h0]; nlinarith [abs_nonneg z.1]
  have κS : κ ≤ 4 * S := by
    have := neg_le_abs ((X + K) * z.1)
    have := pb (X + K) (by linarith) (by linarith)
    rw [eκ]; linarith
  have κS' : κ' ≤ 4 * S := by
    have := neg_le_abs (x * z.1)
    have := pb x (by linarith) (by linarith)
    rw [hκ', ← hT]; linarith
  obtain ⟨P, hP⟩ : ∃ P, P = S ^ (-5 : ℝ) := ⟨_, rfl⟩
  have P0 : 0 ≤ P := by rw [hP]; exact Real.rpow_nonneg (by linarith) _
  rw [← hP] at s2
  obtain ⟨Y, hY⟩ : ∃ Y, Y = q ^ (-(β / 4)) := ⟨_, rfl⟩
  have Y0 : 0 ≤ Y := by rw [hY]; positivity
  have qle : ∀ a : ℝ, a ≤ -(β / 4) → q ^ a ≤ Y := fun a ha => by rw [hY]; exact Real.rpow_le_rpow_of_exponent_le a4 ha
  -- the density difference
  have hdiff : ‖G (X + K) z.1 z.2 - G x z.1 z.2‖ ≤ C2 * L * (S * q ^ (-β)) * P := by
    have h := h3 (X + K) x z.1 z.2 i1 i2 (by linarith) i3
    rw [← hSd, ← hP] at h
    refine h.trans ?_
    have : |X + K - x| ^ β ≤ L * (S * q ^ (-β)) := by
      calc _ ≤ (L * S * q⁻¹) ^ β := Real.rpow_le_rpow (abs_nonneg _) (shift.trans (le_of_eq (by ring))) b0.le
        _ = (L * S) ^ β * q ^ (-β) := by rw [Real.mul_rpow (by positivity) (by positivity), Real.inv_rpow hq.le, ← Real.rpow_neg hq.le]
        _ ≤ (L * S) ^ (1 : ℝ) * q ^ (-β) := by
            gcongr
            exact one_le_mul_of_one_le_of_one_le L1 S1
        _ = _ := by rw [Real.rpow_one]; ring
    calc _ ≤ C2 * (L * (S * q ^ (-β))) * P := by gcongr
      _ = _ := by ring
  have t2 : ∀ t, 0 < t → t ≤ 4 * S → ‖(G (X + K) z.1 z.2 - G x z.1 z.2) * gM X q ε t‖ ≤ C2 * L * C4 * 2 * (Y * (gW z * gU t)) := fun t ht ht' => by
    have b := h4 X q t S (β / 16) ε a1 (by linarith) a4 ht ht' S1 a5 a6 (by linarith)
    have qq : q ^ (-β) * q ^ (β / 16) ≤ Y := by rw [← Real.rpow_add hq]; exact qle _ (by linarith)
    have Ut : 0 ≤ gU t := by linarith [(gWeights_nonneg.1 t).1]
    rw [norm_mul]
    calc _ ≤ C2 * L * (S * q ^ (-β)) * P * (C4 * (q ^ (β / 16) * S * (2 * gU t))) := by
          refine mul_le_mul hdiff (b.trans ?_) (norm_nonneg _) (by positivity)
          gcongr; exact (gV_le ht).1
      _ = C2 * L * C4 * 2 * ((q ^ (-β) * q ^ (β / 16)) * ((P * S ^ 2) * gU t)) := by ring
      _ ≤ _ := by gcongr
  have eR : gR G x X q ε z = G x z.1 z.2 * gM X q ε κ' := by unfold gR; rw [← hκ']
  have eE : gE G (fun K h => vcA ε X q K h) (fun _ => vnA ε X) (fun K h => vwA ε X q K h) X q ε z =
      G (X + K) z.1 z.2 * vP (vcA ε X q K (z.1 + q)) (vnA ε X) (vwA ε X q K (z.1 + q)) X q ε K (z.1 + q) := by
    unfold gE; rw [ite_eq_left hz, ← hK]
  have zero1 : κ ≤ 0 → G (X + K) z.1 z.2 = 0 := fun h => hG.space _ _ _ (by linarith) (by rw [← hT]; linarith)
  have zero2 : κ' ≤ 0 → G x z.1 z.2 = 0 := fun h => hG.space _ _ _ hx (by linarith)
  have W0 : 0 ≤ Y * (gW z * gU κ) := by positivity
  have W0' : 0 ≤ Y * (gW z * gU κ') := by positivity
  have k1 : 0 ≤ C2 * C1 * 2 := by positivity
  have k2 : 0 ≤ C2 * L * C4 * 2 := by positivity
  have k3 : 0 ≤ C2 * (32 / δ ^ 2) * (2 * L) := by positivity
  have goal : (C2 * C1 * 2 + C2 * L * C4 * 2 + C2 * (32 / δ ^ 2) * (2 * L)) * Y * gB x X q z =
      (C2 * C1 * 2 + C2 * L * C4 * 2 + C2 * (32 / δ ^ 2) * (2 * L)) * (Y * (gW z * gU κ) + Y * (gW z * gU κ')) := by rw [eB]; ring
  rw [← hY, goal, eE, eR]
  rcases le_or_gt κ 0 with h | h
  · -- the exact density is zero: the region is a density difference
    rw [zero1 h, zero_mul]
    rcases le_or_gt κ' 0 with h' | h'
    · rw [zero2 h', zero_mul, sub_zero, norm_zero]; positivity
    · have := t2 κ' h' κS'
      rw [zero1 h, zero_sub, neg_mul] at this
      rw [zero_sub]
      nlinarith
  · have KIN : GKin d δ X q ε K (z.1 + q) := ⟨a1, a4, K0, hz, by linarith, by unfold gKz at hκ; rw [← hK] at hκ; rwa [← hκ], a5, e2⟩
    have f := h1 X q K (z.1 + q) ε KIN (by rw [add_sub_cancel_right, eTK, hT, ← hSd]; exact hS)
    have eK2 : gKap X q K (z.1 + q) = κ := by rw [hκ]; unfold gKz; rw [← hK]
    rw [add_sub_cancel_right, eTK, hT, ← hSd, eK2] at f
    have t1 : ‖G (X + K) z.1 z.2 * (vP (vcA ε X q K (z.1 + q)) (vnA ε X) (vwA ε X q K (z.1 + q)) X q ε K (z.1 + q) - gM X q ε κ)‖ ≤
        C2 * C1 * 2 * (Y * (gW z * gU κ)) := by
      have g := h2 (X + K) z.1 z.2 i1 i2
      rw [← hSd, ← hP] at g
      have qq : q ^ (1 / 16 : ℝ) / q ≤ Y := by
        rw [div_eq_mul_inv, ← Real.rpow_neg_one q, ← Real.rpow_add hq]; exact qle _ (by linarith)
      have PS : P * S ≤ gW z := le_trans (by gcongr; nlinarith) s2
      rw [norm_mul]
      calc _ ≤ C2 * P * (C1 * (q ^ (1 / 16 : ℝ) / q * S * (2 * gU κ))) := by
            refine mul_le_mul g (f.trans ?_) (norm_nonneg _) (by positivity)
            gcongr; exact (gV_le h).1
        _ = C2 * C1 * 2 * (q ^ (1 / 16 : ℝ) / q * ((P * S) * gU κ)) := by ring
        _ ≤ _ := by gcongr
    have t2' := t2 κ h κS
    rcases le_or_gt κ' 0 with h' | h'
    · rw [zero2 h', zero_mul, sub_zero]
      rw [zero2 h', sub_zero] at t2'
      have e : ∀ g v m : ℂ, g * v = g * (v - m) + g * m := fun g v m => by ring
      rw [e _ _ (gM X q ε κ)]
      refine (norm_add_le _ _).trans ?_
      nlinarith
    · have t3 : ‖G x z.1 z.2 * (gM X q ε κ - gM X q ε κ')‖ ≤ C2 * (32 / δ ^ 2) * (2 * L) * (Y * (gW z * gU κ) + Y * (gW z * gU κ')) := by
        have g := h2 x z.1 z.2 (by linarith) i3
        rw [← hSd, ← hP] at g
        have m := gM_sub hδ X q h h' κS κS' S1 a5 e2
        have dk : |κ - κ'| ^ (1 / 4 : ℝ) ≤ 2 * L * (S * Y) := by
          have e : κ - κ' = -2 * (X + K - x) * z.1 := by rw [eκ, hκ', ← hT]; ring
          have b : |κ - κ'| ≤ (2 * L * S ^ 2) * q⁻¹ := by
            rw [e, abs_mul, abs_mul, abs_neg, abs_two]
            calc _ ≤ 2 * (L * (S / q)) * S := by gcongr
              _ = _ := by ring
          have L2 : 1 ≤ 2 * L := by linarith
          calc _ ≤ ((2 * L * S ^ 2) * q⁻¹) ^ (1 / 4 : ℝ) := Real.rpow_le_rpow (abs_nonneg _) b (by norm_num)
            _ = (2 * L * S ^ 2) ^ (1 / 4 : ℝ) * q ^ (-(1 / 4) : ℝ) := by
                rw [Real.mul_rpow (by positivity) (by positivity), Real.inv_rpow hq.le, ← Real.rpow_neg hq.le]
            _ ≤ (2 * L * S) * Y := by
                gcongr
                · rw [Real.mul_rpow (by positivity) (by positivity)]
                  gcongr
                  · calc (2 * L) ^ (1 / 4 : ℝ) ≤ (2 * L) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le L2 (by norm_num)
                      _ = _ := Real.rpow_one _
                  · rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
                    calc S ^ (((2 : ℕ) : ℝ) * (1 / 4)) ≤ S ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le S1 (by norm_num)
                      _ = _ := Real.rpow_one _
                · exact qle _ (by linarith)
            _ = _ := by ring
        rw [norm_mul]
        calc _ ≤ C2 * P * (32 / δ ^ 2 * (S * (2 * L * (S * Y)) * (gU κ + gU κ'))) := by
              refine mul_le_mul g (m.trans ?_) (norm_nonneg _) (by positivity)
              gcongr
          _ = C2 * (32 / δ ^ 2) * (2 * L) * (Y * ((P * S ^ 2) * (gU κ + gU κ'))) := by ring
          _ ≤ C2 * (32 / δ ^ 2) * (2 * L) * (Y * (gW z * (gU κ + gU κ'))) := by gcongr
          _ = _ := by ring
      have e : ∀ g g' v m m' : ℂ, g * v - g' * m' = g * (v - m) + (g - g') * m + g' * (m - m') := fun g g' v m m' => by ring
      rw [e _ _ _ (gM X q ε κ) _]
      refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
      nlinarith

/-- **[P5.G.v.27] The exact virtual cut minus its regions at every target leg,** for `|ε| ≤ β/16`: a power of `q⁻` times weights whose
integrals do not depend on `q⁻`. -/
theorem point_bound (hG : GenDens G α M) (hs : GenShift G β) {d δ x : ℝ} (hd : 0 < d) (hdx : 2 * d ≤ x) (hdx1 : x ≤ 1 - 2 * d) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (X q : ℝ) (ε : ℂ), d ≤ X → X ≤ x → |X - x| ≤ 1 / (d * q) → 1 ≤ q → δ ≤ ‖ε‖ → ‖ε‖ ≤ β / 16 → ∀ z : LF.Momentum,
      ‖gE G (fun K h => vcA ε X q K h) (fun _ => vnA ε X) (fun K h => vwA ε X q K h) X q ε z - gR G x X q ε z‖ ≤
        C * q ^ (-(β / 4)) * gB x X q z + C * q ^ (-(β / 4) - 2) * gH q z := by
  have hd1 : d ≤ 1 := by linarith
  have b0 := hs.1
  have b1 := hs.2.1
  obtain ⟨C0, p0, hA⟩ := vA_crude_gen (L := 1 / d) (by positivity)
  obtain ⟨C1, p1, h1⟩ := bulk_bound hG hs hd hdx hdx1 hδ
  obtain ⟨C2, p2, h2⟩ := gE_crude hG hs hd hd1 hδ p0
  obtain ⟨C3, p3, h3⟩ := gR_crude hG hs (x := x) hd (by linarith) (by linarith) hδ
  obtain ⟨D, hD⟩ : ∃ D, D = (d / 2) ^ (-(1 / 2) : ℝ) := ⟨_, rfl⟩
  have D0 : 0 ≤ D := by rw [hD]; positivity
  refine ⟨C1 + C2 * D + C3 * D + C2, by positivity, fun X q ε a1 a2 a3 a4 a5 a6 z => ?_⟩
  have hq : 0 < q := by linarith
  have e2 : ‖ε‖ ≤ 1 / 16 := by linarith
  have hU := (gWeights_nonneg.1 (gKz X q z)).1
  have hU' := (gWeights_nonneg.1 (‖z.2‖ ^ 2 - 2 * x * z.1)).1
  have nW := gWeights_nonneg.2.2.1 z
  have nH := gWeights_nonneg.2.2.2 q z hq
  obtain ⟨A, hAd⟩ : ∃ A, A = if 0 < z.1 + q then gW z * gU (gKz X q z) else 0 := ⟨_, rfl⟩
  obtain ⟨A', hAd'⟩ : ∃ A', A' = gW z * gU (‖z.2‖ ^ 2 - 2 * x * z.1) := ⟨_, rfl⟩
  have A0 : 0 ≤ A := by
    rw [hAd]; split_ifs
    · exact mul_nonneg nW (by linarith)
    · exact le_rfl
  have A0' : 0 ≤ A' := by rw [hAd']; exact mul_nonneg nW (by linarith)
  have eB : gB x X q z = A + A' := by unfold gB; rw [hAd, hAd']
  have Y0 : 0 ≤ q ^ (-(β / 4)) := by positivity
  have Y0' : 0 ≤ q ^ (-(β / 4) - 2) := by positivity
  have hH : 0 ≤ q ^ (-(β / 4) - 2) * gH q z := mul_nonneg Y0' nH
  have hAA : 0 ≤ q ^ (-(β / 4)) * (A + A') := by positivity
  rcases le_or_gt (2 * gS z.1 (‖z.2‖ ^ 2)) (d * q) with h | h
  · refine (h1 X q ε a1 a2 a3 a4 a5 a6 z h).trans ?_
    rw [eB]
    have : 0 ≤ (C2 * D + C3 * D + C2) * (q ^ (-(β / 4)) * (A + A')) := by positivity
    have : 0 ≤ (C1 + C2 * D + C3 * D + C2) * (q ^ (-(β / 4) - 2) * gH q z) := by positivity
    linarith
  · have hS : gS z.1 (‖z.2‖ ^ 2) ^ (-(1 / 2) : ℝ) ≤ D * q ^ (-(1 / 2) : ℝ) := by
      rw [hD, ← Real.mul_rpow (by positivity) hq.le]
      exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by norm_num)
    have g1 := h2 X q ε (fun K h => vcA ε X q K h) (fun _ => vnA ε X) (fun K h => vwA ε X q K h) a1 a4 a5 e2
      (fun K h b1 b2 b3 b4 => hA ε X q K h (by linarith) ⟨by linarith, by linarith⟩ ⟨b1, b2⟩ a4 b3 b4) z
    have g2 := h3 X q (β / 16) ε a1 (by linarith) a4 a5 a6 (by linarith) z
    rw [← hAd] at g1
    rw [← hAd'] at g2
    have q1 : q ^ (1 / 16 : ℝ) * q ^ (-(1 / 2) : ℝ) ≤ q ^ (-(β / 4)) := by
      rw [← Real.rpow_add hq]; exact Real.rpow_le_rpow_of_exponent_le a4 (by linarith)
    have q2 : q ^ (β / 16) * q ^ (-(1 / 2) : ℝ) ≤ q ^ (-(β / 4)) := by
      rw [← Real.rpow_add hq]; exact Real.rpow_le_rpow_of_exponent_le a4 (by linarith)
    have q3 : q ^ (1 / 16 : ℝ) * q ^ (-3 : ℝ) ≤ q ^ (-(β / 4) - 2) := by
      rw [← Real.rpow_add hq]; exact Real.rpow_le_rpow_of_exponent_le a4 (by linarith)
    have u1 : ‖gE G (fun K h => vcA ε X q K h) (fun _ => vnA ε X) (fun K h => vwA ε X q K h) X q ε z‖ ≤
        C2 * D * (q ^ (-(β / 4)) * A) + C2 * (q ^ (-(β / 4) - 2) * gH q z) := by
      calc _ ≤ C2 * q ^ (1 / 16 : ℝ) * (D * q ^ (-(1 / 2) : ℝ) * A + q ^ (-3 : ℝ) * gH q z) := g1.trans (by gcongr)
        _ = C2 * D * ((q ^ (1 / 16 : ℝ) * q ^ (-(1 / 2) : ℝ)) * A) + C2 * ((q ^ (1 / 16 : ℝ) * q ^ (-3 : ℝ)) * gH q z) := by ring
        _ ≤ _ := by gcongr
    have u2 : ‖gR G x X q ε z‖ ≤ C3 * D * (q ^ (-(β / 4)) * A') := by
      calc _ ≤ C3 * q ^ (β / 16) * (D * q ^ (-(1 / 2) : ℝ) * A') := g2.trans (by gcongr)
        _ = C3 * D * ((q ^ (β / 16) * q ^ (-(1 / 2) : ℝ)) * A') := by ring
        _ ≤ _ := by gcongr
    refine (norm_sub_le _ _).trans ((add_le_add u1 u2).trans ?_)
    rw [eB]
    have v1 : 0 ≤ q ^ (-(β / 4)) * A := by positivity
    have v2 : 0 ≤ q ^ (-(β / 4)) * A' := by positivity
    have w1 : 0 ≤ (C1 + C3 * D + C2) * (q ^ (-(β / 4)) * A) := by positivity
    have w2 : 0 ≤ (C1 + C2 * D + C2) * (q ^ (-(β / 4)) * A') := by positivity
    have w3 : 0 ≤ (C1 + C2 * D + C3 * D) * (q ^ (-(β / 4) - 2) * gH q z) := by positivity
    linarith

end DISFact.NonVac
