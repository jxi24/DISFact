import DISFact.Assembly.NonVacuityVertexBoundVirtFine

/-!
# [P5.V.1.X10] The virtual vertex cut minus its region terms is small

The pointwise bounds of the closed form, integrated over `(k⁻, k_T)` with the weight of the witness. At the edge `K⁻ → 0` the support
`k_T² ≤ 2 K⁻` turns `1/K⁻` into `1/(|k_T| √K⁻)`, which is integrable.
-/

namespace DISFact.NonVac

open Complex Set MeasureTheory Filter Topology _root_.DISFact.GE NonVacuityPdf

set_option maxHeartbeats 3200000

/-! ### The dominating function -/

/-- **[P5.V.1.X10.d23]** The edge factor. -/
noncomputable def vHz (q : ℝ) (z : LF.Momentum) : ℝ := if 0 < z.1 + q then ‖z.2‖⁻¹ * (z.1 + q) ^ (-(1 / 2) : ℝ) else 0

/-- **[P5.V.1.X10.h36]** `exp(-k_T²)/|k_T|` is integrable in the plane. -/
theorem integrable_gauss_inv : Integrable fun v : EuclideanSpace ℝ (Fin 2) => ‖v‖⁻¹ * Real.exp (-1 * ‖v‖ ^ 2) := by
  have h := (integrable_fun_norm_addHaar (volume : Measure (EuclideanSpace ℝ (Fin 2))) (f := fun r : ℝ => r⁻¹ * Real.exp (-1 * r ^ 2))).2 (by
    have e : EqOn (fun r : ℝ => Real.exp (-1 * r ^ 2)) (fun r : ℝ => r ^ (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) - 1) •
        (r⁻¹ * Real.exp (-1 * r ^ 2))) (Ioi 0) := fun r hr => by
      have : r ≠ 0 := (mem_Ioi.1 hr).ne'
      simp only [finrank_euclideanSpace, Fintype.card_fin, Nat.add_one_sub_one, pow_one, smul_eq_mul]
      field_simp
    exact (integrableOn_congr_fun e measurableSet_Ioi).1 (integrable_exp_neg_mul_sq one_pos).integrableOn)
  exact h

/-- **[P5.V.1.X10.24]** The integral of the weight with the edge factor is bounded uniformly in `q⁻`. -/
theorem edge_weight : ∃ C : ℝ, 0 ≤ C ∧ ∀ q : ℝ, 0 < q → Integrable (fun z : LF.Momentum => bD z * (1 + vHz q z)) ∧
    ∫ z : LF.Momentum, bD z * (1 + vHz q z) ≤ C := by
  have hh : (-(1 / 2) : ℝ) = -(1 / 2 : ℝ) := rfl
  obtain ⟨c1, c2⟩ := integral_edge_pow (a := 0) (b := 1) (s := 1 / 2) zero_le_one (by norm_num)
  obtain ⟨E, hE⟩ : ∃ E : ℝ → ℝ, E = fun t => (Ioo (0 : ℝ) 1).indicator (fun t : ℝ => (t - 0) ^ (-(1 / 2 : ℝ))) t := ⟨_, rfl⟩
  have iE : Integrable E := by rw [hE]; exact c1
  obtain ⟨g, hg⟩ : ∃ g : EuclideanSpace ℝ (Fin 2) → ℝ, g = fun v => ‖v‖⁻¹ * Real.exp (-1 * ‖v‖ ^ 2) := ⟨_, rfl⟩
  have ig : Integrable g := by rw [hg]; exact integrable_gauss_inv
  have ie : Integrable fun u : ℝ => Real.exp (-|u|) := NonVacuityZero.integrable_exp_abs
  have g0 : ∀ v, 0 ≤ g v := fun v => by rw [hg]; positivity
  have E0 : ∀ t, 0 ≤ E t := fun t => by
    rw [hE]; refine indicator_nonneg (fun t ht => Real.rpow_nonneg ?_ _) t
    linarith [ht.1]
  refine ⟨(∫ z : LF.Momentum, bD z) + ((∫ t, E t) + ∫ u : ℝ, Real.exp (-|u|)) * ∫ v, g v,
    add_nonneg (integral_nonneg fun z => by unfold bD; positivity) (mul_nonneg (add_nonneg (integral_nonneg E0)
      (integral_nonneg fun u => (Real.exp_pos _).le)) (integral_nonneg g0)), fun q hq => ?_⟩
  have iEq : Integrable fun u : ℝ => E (u + q) := iE.comp_add_right q
  have iD : Integrable fun z : LF.Momentum => bD z + (E (z.1 + q) + Real.exp (-|z.1|)) * g z.2 := by
    refine integrable_bD.add ?_
    rw [Measure.volume_eq_prod]
    exact (iEq.add ie).mul_prod ig
  have bd : ∀ z : LF.Momentum, bD z * (1 + vHz q z) ≤ bD z + (E (z.1 + q) + Real.exp (-|z.1|)) * g z.2 := fun z => by
    rw [mul_add, mul_one]
    refine add_le_add le_rfl ?_
    have e1 : 0 ≤ Real.exp (-|z.1|) := (Real.exp_pos _).le
    unfold vHz
    split_ifs with h
    · have k : Real.exp (-|z.1|) * (z.1 + q) ^ (-(1 / 2) : ℝ) ≤ E (z.1 + q) + Real.exp (-|z.1|) := by
        have p0 : 0 ≤ (z.1 + q) ^ (-(1 / 2) : ℝ) := Real.rpow_nonneg h.le _
        rcases lt_or_ge (z.1 + q) 1 with h1 | h1
        · have : E (z.1 + q) = (z.1 + q) ^ (-(1 / 2) : ℝ) := by
            rw [hE]; dsimp only; rw [indicator_of_mem (show z.1 + q ∈ Ioo (0 : ℝ) 1 from ⟨h, h1⟩), sub_zero]
          rw [this]
          have : Real.exp (-|z.1|) ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 (abs_nonneg _))
          nlinarith
        · have : (z.1 + q) ^ (-(1 / 2) : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos h1 (by norm_num)
          nlinarith [E0 (z.1 + q)]
      calc bD z * (‖z.2‖⁻¹ * (z.1 + q) ^ (-(1 / 2) : ℝ)) = Real.exp (-|z.1|) * (z.1 + q) ^ (-(1 / 2) : ℝ) * g z.2 := by
            rw [hg]; unfold bD; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right k (g0 _)
    · rw [mul_zero]; exact mul_nonneg (add_nonneg (E0 _) e1) (g0 _)
  have h0 : ∀ z : LF.Momentum, 0 ≤ bD z * (1 + vHz q z) := fun z => by
    have : 0 ≤ vHz q z := by
      unfold vHz; split_ifs with h
      · exact mul_nonneg (by positivity) (Real.rpow_nonneg h.le _)
      · exact le_rfl
    unfold bD; positivity
  have ms : Measurable fun z : LF.Momentum => bD z * (1 + vHz q z) := by
    have m1 : Measurable (vHz q) := by
      unfold vHz
      exact Measurable.ite (measurableSet_lt measurable_const (by fun_prop)) (by fun_prop) measurable_const
    have m2 : Measurable (bD : LF.Momentum → ℝ) := by unfold bD; fun_prop
    exact m2.mul (m1.const_add 1)
  have i1 : Integrable fun z : LF.Momentum => bD z * (1 + vHz q z) :=
    iD.mono' ms.aestronglyMeasurable (Eventually.of_forall fun z => by rw [Real.norm_of_nonneg (h0 z)]; exact bd z)
  refine ⟨i1, (integral_mono i1 iD bd).trans (le_of_eq ?_)⟩
  have i3 : Integrable fun z : LF.Momentum => (E (z.1 + q) + Real.exp (-|z.1|)) * g z.2 := by
    rw [Measure.volume_eq_prod]; exact (iEq.add ie).mul_prod ig
  rw [integral_add integrable_bD i3]
  congr 1
  rw [Measure.volume_eq_prod, integral_prod_mul (fun u : ℝ => E (u + q) + Real.exp (-|u|)) g, integral_add iEq ie,
    integral_add_right_eq_self (μ := volume) E q]

/-! ### The pointwise bounds -/

/-- **[P5.V.1.X10.h37]** The integrand in `z` is the profile times [P5.V.1.X10.d21]. -/
theorem vZ_eq {c : ℂ → ℝ → ℝ → Fin 3 → Fin 3 → ℂ} {n : ℂ → ℝ → ℂ} {w : ℂ → ℝ → ℝ → ℂ × ℂ} (X q : ℝ) (ε : ℂ) {z : LF.Momentum}
    (hh : 0 < z.1 + q) (hz : 0 < ‖z.2‖) : vZ X q (vE c n w X q ε) z = gk (X + ‖z.2‖ ^ 2 / (2 * (z.1 + q))) *
      vP (c ε (‖z.2‖ ^ 2 / (2 * (z.1 + q))) (z.1 + q)) (n ε (‖z.2‖ ^ 2 / (2 * (z.1 + q)))) (w ε (‖z.2‖ ^ 2 / (2 * (z.1 + q))) (z.1 + q))
        X q ε (‖z.2‖ ^ 2 / (2 * (z.1 + q))) (z.1 + q) := by
  obtain ⟨h, hhe⟩ : ∃ h, h = z.1 + q := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K, K = ‖z.2‖ ^ 2 / (2 * h) := ⟨_, rfl⟩
  rw [← hhe] at hh
  have K0 : 0 < K := by rw [hK]; positivity
  have e : ‖z.2‖ ^ 2 / (2 * h ^ 2) = K / h := by rw [hK]; field_simp
  unfold vZ
  rw [← hhe, ite_eq_left hh, e, ← hK]
  unfold vE vP
  have c1 : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
  have c2 : (K : ℂ) ≠ 0 := by exact_mod_cast K0.ne'
  push_cast
  field_simp

/-- **[P5.V.1.X10.d24]** The weight function of the bounds. -/
noncomputable def vS (q : ℝ) (z : LF.Momentum) : ℝ := (1 + |z.1| + ‖z.2‖ ^ 2) ^ 2 * (1 + (Real.sqrt |z.1|)⁻¹) * (1 + vHz q z)

/-- **[P5.V.1.X10.h38]** At the edge `S ≥ c q⁻` the factor `q⁻/K⁻` is bounded by `S` and the edge factor. -/
theorem edge_ratio {d q h T : ℝ} (hd : 0 < d) (hq : 0 < q) (hh : 0 < h) {v S : ℝ} (hv : 0 < v) (hT : T = v ^ 2) (h1 : T ≤ 2 * h)
    (hS : d * q ≤ 2 * S) : q / h ≤ 4 / d * S * (v⁻¹ * h ^ (-(1 / 2) : ℝ)) := by
  have e : h ^ (-(1 / 2) : ℝ) = (Real.sqrt h)⁻¹ := by rw [Real.rpow_neg hh.le, ← Real.sqrt_eq_rpow]
  have s0 : 0 < Real.sqrt h := Real.sqrt_pos.2 hh
  have s2 : Real.sqrt h * Real.sqrt h = h := Real.mul_self_sqrt hh.le
  have hvs : v ≤ 2 * Real.sqrt h := by
    refine le_of_sq_le_sq ?_ (by positivity)
    nlinarith
  rw [e, div_le_iff₀ hh]
  have hq' : q ≤ 2 * S / d := by rw [le_div_iff₀ hd]; linarith
  have S0 : 0 ≤ 2 * S / d := hq.le.trans hq'
  refine hq'.trans ?_
  have k : 1 ≤ 2 * (v⁻¹ * (Real.sqrt h)⁻¹) * h := by
    have : 2 * (v⁻¹ * (Real.sqrt h)⁻¹) * h = 2 * Real.sqrt h / v := by
      nth_rewrite 2 [← s2]
      field_simp
    rw [this, le_div_iff₀ hv]; linarith
  calc 2 * S / d = 2 * S / d * 1 := (mul_one _).symm
    _ ≤ 2 * S / d * (2 * (v⁻¹ * (Real.sqrt h)⁻¹) * h) := by gcongr
    _ = _ := by ring

/-- **[P5.V.1.X10.25] The pointwise bound of any mode with bounded coefficients.** -/
theorem vZ_crude {d δ C0 : ℝ} (hd : 0 < d) (hd1 : d ≤ 1) (hδ : 0 < δ) (hC : 0 ≤ C0) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (X q : ℝ) (ε : ℂ) (c : ℂ → ℝ → ℝ → Fin 3 → Fin 3 → ℂ) (n : ℂ → ℝ → ℂ) (w : ℂ → ℝ → ℝ → ℂ × ℂ),
      (∀ K h, K ∈ Icc (0 : ℝ) 1 → 0 ≤ h → h ≤ q → VBd C0 q (c ε K h) (n ε K) (w ε K h)) → d ≤ X → X ≤ 1 → 1 ≤ q → δ ≤ ‖ε‖ → ‖ε‖ ≤ 1 / 16 →
      ∀ z : LF.Momentum, z.1 < 0 → 0 < ‖z.2‖ →
        ‖vZ X q (vE c n w X q ε) z‖ ≤ C * (q ^ (1 / 16 : ℝ) * vS q z) ∧
        (d * q < 2 * (1 + |z.1| + ‖z.2‖ ^ 2) → ‖vZ X q (vE c n w X q ε) z‖ ≤ C * (q ^ (1 / 16 : ℝ) / q * vS q z)) := by
  obtain ⟨C1, p1, h1⟩ := vP_crude hd hd1 hδ hC
  refine ⟨6 * C1 * (2 + 4 / d) * (1 + 2 / d), by positivity, fun X q ε c n w hB hX X1 hq e1 e2 z hz hv => ?_⟩
  have hq0 : 0 < q := by linarith
  have Z0 : 0 < q ^ (1 / 16 : ℝ) := Real.rpow_pos_of_pos hq0 _
  obtain ⟨S, hS⟩ : ∃ S, S = 1 + |z.1| + ‖z.2‖ ^ 2 := ⟨_, rfl⟩
  have S1 : 1 ≤ S := by rw [hS]; nlinarith [abs_nonneg z.1, sq_nonneg ‖z.2‖]
  obtain ⟨V, hV⟩ : ∃ V, V = 1 + (Real.sqrt |z.1|)⁻¹ := ⟨_, rfl⟩
  have V0 : 0 < V := by rw [hV]; positivity
  have H0 : 0 ≤ vHz q z := by
    unfold vHz; split_ifs with h
    · exact mul_nonneg (by positivity) (Real.rpow_nonneg h.le _)
    · exact le_rfl
  have eS : vS q z = S ^ 2 * V * (1 + vHz q z) := by unfold vS; rw [← hS, ← hV]
  have vS0 : 0 ≤ vS q z := by rw [eS]; positivity
  rw [← hS]
  -- one bound with one power of `S`
  have main : ‖vZ X q (vE c n w X q ε) z‖ ≤ 6 * C1 * (2 + 4 / d) * (q ^ (1 / 16 : ℝ) * (S * V * (1 + vHz q z))) := by
    by_cases hh : 0 < z.1 + q
    swap
    · unfold vZ; rw [ite_eq_right hh, norm_zero]; positivity
    rw [vZ_eq X q ε hh hv]
    obtain ⟨h, hhe⟩ : ∃ h, h = z.1 + q := ⟨_, rfl⟩
    obtain ⟨K, hK⟩ : ∃ K, K = ‖z.2‖ ^ 2 / (2 * h) := ⟨_, rfl⟩
    rw [← hhe] at hh ⊢
    rw [← hK]
    have K0 : 0 < K := by rw [hK]; positivity
    by_cases hp : X + K ≤ 1
    swap
    · have : gk (X + K) = 0 := by unfold gk; rw [ite_eq_right fun h => hp h.2]
      rw [this]; simp; positivity
    have eT : ‖z.2‖ ^ 2 = 2 * K * h := by rw [hK]; field_simp
    have kin : VKin d δ X q ε |z.1| (‖z.2‖ ^ 2) K h :=
      ⟨hX, hq, abs_pos.2 hz.ne, by positivity, K0.le, hh, by rw [hhe, abs_of_neg hz]; ring, eT, hp, e1, e2⟩
    have b := h1 X q _ _ K h ε _ _ _ kin (hB K h ⟨K0.le, by linarith⟩ hh.le (by linarith))
    have T2 : ‖z.2‖ ^ 2 ≤ 2 * h := (kin.facts hd).2.2.2.2.1
    have r : q / h ≤ (2 + 4 / d) * (S * (1 + vHz q z)) := by
      have eH : vHz q z = ‖z.2‖⁻¹ * h ^ (-(1 / 2) : ℝ) := by unfold vHz; rw [← hhe, ite_eq_left hh]
      have k0 : 0 ≤ 4 / d * (S * (1 + vHz q z)) := by positivity
      rcases le_total (2 * S) (d * q) with h2 | h2
      · have : |z.1| ≤ q / 2 := by
          have : |z.1| ≤ S := by rw [hS]; nlinarith [sq_nonneg ‖z.2‖]
          nlinarith
        have : q / h ≤ 2 := by rw [div_le_iff₀ hh, hhe]; rw [abs_of_neg hz] at this; linarith
        have : 1 ≤ S * (1 + vHz q z) := one_le_mul_of_one_le_of_one_le S1 (by linarith)
        nlinarith
      · refine (edge_ratio hd hq0 hh hv rfl T2 h2).trans ?_
        rw [← eH]
        have : 0 ≤ 2 * (S * (1 + vHz q z)) := by positivity
        have : 4 / d * S * vHz q z ≤ 4 / d * (S * (1 + vHz q z)) := by
          rw [mul_assoc]; gcongr; linarith
        linarith
    rw [norm_mul, norm_real, Real.norm_of_nonneg (gk_props.1 _).1]
    calc _ ≤ 6 * (C1 * (q ^ (1 / 16 : ℝ) * ((2 + 4 / d) * (S * (1 + vHz q z))) * V)) := by
          gcongr
          · exact (gk_props.1 _).2
          · exact b.trans (by rw [← hV]; gcongr)
      _ = _ := by ring
  have k1 : S * V * (1 + vHz q z) ≤ vS q z := by
    rw [eS]
    have : S ≤ S ^ 2 := by nlinarith
    gcongr
  have k2 : (1 : ℝ) ≤ 1 + 2 / d := le_add_of_nonneg_right (by positivity)
  have c0 : 0 ≤ 6 * C1 * (2 + 4 / d) := by positivity
  constructor
  · calc _ ≤ 6 * C1 * (2 + 4 / d) * (q ^ (1 / 16 : ℝ) * vS q z) := main.trans (by gcongr)
      _ = 6 * C1 * (2 + 4 / d) * 1 * (q ^ (1 / 16 : ℝ) * vS q z) := by ring
      _ ≤ _ := by gcongr
  · intro h2
    have k3 : 1 ≤ 2 / d * (S / q) := by
      rw [show 2 / d * (S / q) = 2 * S / (d * q) by field_simp, le_div_iff₀ (by positivity)]; linarith
    calc _ ≤ 6 * C1 * (2 + 4 / d) * (q ^ (1 / 16 : ℝ) * (S * V * (1 + vHz q z))) * 1 := by rw [mul_one]; exact main
      _ ≤ 6 * C1 * (2 + 4 / d) * (q ^ (1 / 16 : ℝ) * (S * V * (1 + vHz q z))) * (2 / d * (S / q)) := by gcongr
      _ = 6 * C1 * (2 + 4 / d) * (2 / d) * (q ^ (1 / 16 : ℝ) / q * vS q z) := by rw [eS]; ring
      _ ≤ _ := by gcongr; linarith

/-- **[P5.V.1.X10.26] The pointwise bound of the metric mode minus the two regions.** -/
theorem vZ_metric {d δ : ℝ} (hd : 0 < d) (hd1 : d ≤ 1) (hδ : 0 < δ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (x X q : ℝ) (ε : ℂ), d ≤ x → d ≤ 1 - x → d ≤ X → X ≤ x → |X - x| ≤ 1 / (d * q) → 1 ≤ q → δ ≤ ‖ε‖ → ‖ε‖ ≤ 1 / 16 →
      ∀ z : LF.Momentum, z.1 < 0 → 0 < ‖z.2‖ →
        ‖vZ X q (vE (fun ε K h => vcA ε X q K h) (fun ε _ => vnA ε X) (fun ε K h => vwA ε X q K h) X q ε) z -
          gk x * vMz x X q ε |z.1| (‖z.2‖ ^ 2)‖ ≤ C * (q ^ (1 / 16 : ℝ) / q * vS q z) := by
  obtain ⟨C3, p3, h3⟩ := vA_crude
  obtain ⟨C1, p1, h1⟩ := vZ_crude hd hd1 hδ p3
  obtain ⟨C2, p2, h2⟩ := vMz_bound hd hd1 hδ
  obtain ⟨C4, p4, h4⟩ := vP_fine hd hd1 hδ
  refine ⟨C1 + 6 * C2 * (2 / d) + C4, by positivity, fun x X q ε a1 a2 a3 a4 a5 hq e1 e2 z hz hv => ?_⟩
  have hq0 : 0 < q := by linarith
  have Z0 : 0 < q ^ (1 / 16 : ℝ) := Real.rpow_pos_of_pos hq0 _
  have X1 : X ≤ 1 := by linarith
  obtain ⟨S, hS⟩ : ∃ S, S = 1 + |z.1| + ‖z.2‖ ^ 2 := ⟨_, rfl⟩
  have S1 : 1 ≤ S := by rw [hS]; nlinarith [abs_nonneg z.1, sq_nonneg ‖z.2‖]
  obtain ⟨V, hV⟩ : ∃ V, V = 1 + (Real.sqrt |z.1|)⁻¹ := ⟨_, rfl⟩
  have V0 : 0 < V := by rw [hV]; positivity
  have H0 : 0 ≤ vHz q z := by
    unfold vHz; split_ifs with h
    · exact mul_nonneg (by positivity) (Real.rpow_nonneg h.le _)
    · exact le_rfl
  have eS : vS q z = S ^ 2 * V * (1 + vHz q z) := by unfold vS; rw [← hS, ← hV]
  have k1 : S ^ 2 * V ≤ vS q z := by rw [eS]; exact le_mul_of_one_le_right (by positivity) (by linarith)
  have vS0 : 0 ≤ vS q z := le_trans (by positivity) k1
  have R0 : 0 ≤ q ^ (1 / 16 : ℝ) / q * vS q z := by positivity
  rcases le_or_gt (2 * S) (d * q) with h5 | h5
  · have hu : |z.1| ≤ S := by rw [hS]; nlinarith [sq_nonneg ‖z.2‖]
    have hT : ‖z.2‖ ^ 2 ≤ S - 1 := by rw [hS]; linarith [abs_nonneg z.1]
    have hu2 : |z.1| ≤ q / 2 := by nlinarith
    have hz' : |z.1| = -z.1 := abs_of_neg hz
    have hh : 0 < z.1 + q := by linarith
    rw [vZ_eq X q ε hh hv]
    obtain ⟨h, hhe⟩ : ∃ h, h = z.1 + q := ⟨_, rfl⟩
    obtain ⟨K, hK⟩ : ∃ K, K = ‖z.2‖ ^ 2 / (2 * h) := ⟨_, rfl⟩
    rw [← hhe] at hh ⊢
    rw [← hK]
    have K0 : 0 < K := by rw [hK]; positivity
    have K1 : K ≤ d := by
      rw [hK, div_le_iff₀ (by positivity)]
      have : q ≤ 2 * h := by linarith
      nlinarith
    have eT : ‖z.2‖ ^ 2 = 2 * K * h := by rw [hK]; field_simp
    have kin : VKin d δ X q ε |z.1| (‖z.2‖ ^ 2) K h :=
      ⟨a3, hq, abs_pos.2 hz.ne, by positivity, K0.le, hh, by rw [hhe, hz']; ring, eT, by linarith, e1, e2⟩
    refine (h4 x X q _ _ K h ε kin a1 (by linarith) a5 (by rw [← hS]; exact h5)).trans ?_
    rw [← hS, ← hV]
    calc _ = C4 * (q ^ (1 / 16 : ℝ) / q * (S ^ 2 * V)) := by ring
      _ ≤ C4 * (q ^ (1 / 16 : ℝ) / q * vS q z) := by gcongr
      _ ≤ _ := by gcongr; linarith [(by positivity : 0 ≤ 6 * C2 * (2 / d))]
  · have b1 := (h1 X q ε (fun ε K h => vcA ε X q K h) (fun ε _ => vnA ε X) (fun ε K h => vwA ε X q K h)
      (fun K h k1 k2 k3 => h3 ε X q K h (by linarith) ⟨by linarith, X1⟩ k1 hq k2 k3) a3 X1 hq e1 e2 z hz hv).2
      (by rw [← hS]; exact h5)
    have b2 := h2 x X q |z.1| (‖z.2‖ ^ 2) ε a1 (by linarith) a3 X1 hq (abs_pos.2 hz.ne) (by positivity) e1 e2
    rw [← hS, ← hV] at b2
    have k3 : 1 ≤ 2 / d * (S / q) := by
      rw [show 2 / d * (S / q) = 2 * S / (d * q) by field_simp, le_div_iff₀ (by positivity)]; linarith
    have b3 : ‖gk x * vMz x X q ε |z.1| (‖z.2‖ ^ 2)‖ ≤ 6 * C2 * (2 / d) * (q ^ (1 / 16 : ℝ) / q * vS q z) := by
      rw [norm_mul, norm_real, Real.norm_of_nonneg (gk_props.1 _).1]
      calc _ ≤ 6 * (C2 * (q ^ (1 / 16 : ℝ) * S * V)) * 1 := by rw [mul_one]; gcongr; exact (gk_props.1 _).2
        _ ≤ 6 * (C2 * (q ^ (1 / 16 : ℝ) * S * V)) * (2 / d * (S / q)) := by gcongr
        _ = 6 * C2 * (2 / d) * (q ^ (1 / 16 : ℝ) / q * (S ^ 2 * V)) := by ring
        _ ≤ _ := by gcongr
    refine (norm_sub_le _ _).trans ((add_le_add b1 b3).trans ?_)
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (by linarith) R0

end DISFact.NonVac
