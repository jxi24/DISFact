import DISFact.Assembly.GenericVertexVirtFam

/-!
# [P5.G.v] `EpsSmall` for the vertex virtual cut of a general density

The closed form [P5.G.v.d21] holds for every density with `GenDens`. With [P5.G.v.37] this gives the falloff in `Q`.
-/

namespace DISFact.NonVac

open Complex Set MeasureTheory Filter Topology
open scoped ENNReal

set_option maxHeartbeats 6400000

variable {G : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → ℂ} {α M β : ℝ}

/-- **[P5.G.v.59] The weight at the target momentum is integrable:** `κ` is linear in `k_T²` with slope `X/K⁺`, which gives one power of
`K⁺`. -/
theorem integrable_gWt (hG : GenDens G α M) {X q : ℝ} (hX : 0 < X) (hq : 0 < q) : Integrable (gWt G X q) ∧ ∀ m, 0 ≤ gWt G X q m := by
  obtain ⟨D, D0, hD⟩ := hG.bdd hX
  have mv : Measurable fun m : LF.Momentum => vDens G X q m := by
    have m1 : Measurable fun m : LF.Momentum => ‖m.2‖ ^ 2 / (2 * (m.1 - X)) - q := by fun_prop
    have m2 : Measurable fun m : LF.Momentum => G m.1 (‖m.2‖ ^ 2 / (2 * (m.1 - X)) - q) m.2 :=
      hG.meas.comp (g := fun p : ℝ × ℝ × EuclideanSpace ℝ (Fin 2) => G p.1 p.2.1 p.2.2)
        (f := fun m : LF.Momentum => (m.1, ‖m.2‖ ^ 2 / (2 * (m.1 - X)) - q, m.2)) (measurable_fst.prodMk (m1.prodMk measurable_snd))
    exact Measurable.ite (measurableSet_lt measurable_const (by fun_prop)) m2 measurable_const
  have mw : Measurable (gWt G X q) := by
    have m1 : Measurable fun m : LF.Momentum => ‖m.2‖ ^ 2 - 2 * m.1 * (‖m.2‖ ^ 2 / (2 * (m.1 - X)) - q) := by fun_prop
    have m2 : Measurable fun m : LF.Momentum => m.1 - X := by fun_prop
    unfold gWt
    exact (mv.norm.mul (m1.pow_const _)).mul (m2.pow_const _)
  have n0 : ∀ m, 0 ≤ gWt G X q m := fun m => by
    rcases gDens_supp hG hX hq m with h | h
    · unfold gWt
      exact mul_nonneg (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg h.kap.le _)) (Real.rpow_nonneg h.K0.le _)
    · unfold gWt; rw [h, norm_zero, zero_mul, zero_mul]
  refine ⟨?_, n0⟩
  have pt : ∀ (p : ℝ) (v : EuclideanSpace ℝ (Fin 2)), ENNReal.ofReal (gWt G X q (p, v)) ≤ (Ioo X (X + 1)).indicator (fun p =>
      ENNReal.ofReal (D * (p - X) ^ (-(13 / 8) : ℝ))) p * ENNReal.ofReal (genPow (1 / 2) (2 * p * q - X / (p - X) * ‖v‖ ^ 2)) := fun p v => by
    rcases gDens_supp hG hX hq (p, v) with h | h
    · have hK := h.K0
      have hp := h.p1
      have hκ := h.kap
      dsimp only at hK hp hκ
      have e : ‖v‖ ^ 2 - 2 * p * (‖v‖ ^ 2 / (2 * (p - X)) - q) = 2 * p * q - X / (p - X) * ‖v‖ ^ 2 := by field_simp; ring
      rw [indicator_of_mem (show p ∈ Ioo X (X + 1) from ⟨by linarith, by linarith⟩), ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hg : ‖vDens G X q (p, v)‖ ≤ D := by
        unfold vDens; dsimp only; rw [ite_eq_left hK]; exact hD _ _ _ (by linarith)
      unfold gWt genPow
      dsimp only
      rw [e] at hκ ⊢
      rw [ite_eq_left hκ, show (1 / 2 / 2 - 1 : ℝ) = -(3 / 4) by norm_num]
      have k1 : 0 ≤ (p - X) ^ (-(13 / 8) : ℝ) := Real.rpow_nonneg hK.le _
      have k2 := Real.rpow_nonneg hκ.le (-(3 / 4) : ℝ)
      calc _ ≤ D * (2 * p * q - X / (p - X) * ‖v‖ ^ 2) ^ (-(3 / 4) : ℝ) * (p - X) ^ (-(13 / 8) : ℝ) := by gcongr
        _ = _ := by ring
    · unfold gWt; rw [h, norm_zero, zero_mul, zero_mul, ENNReal.ofReal_zero]; exact bot_le
  obtain ⟨C, hC⟩ : ∃ C, C = D * (4 * Real.pi / X * (1 + 2 * (X + 1) * q)) := ⟨_, rfl⟩
  have C0 : 0 ≤ C := by rw [hC]; positivity
  have int1 : ∀ p : ℝ, ∫⁻ v : EuclideanSpace ℝ (Fin 2), ENNReal.ofReal (gWt G X q (p, v)) ≤
      (Ioo X (X + 1)).indicator (fun p => ENNReal.ofReal (C * (p - X) ^ (-(5 / 8) : ℝ))) p := fun p => by
    refine (lintegral_mono (pt p)).trans ?_
    by_cases hp : p ∈ Ioo X (X + 1)
    swap
    · simp only [indicator_of_notMem hp, zero_mul, lintegral_zero, le_refl]
    rw [indicator_of_mem hp, indicator_of_mem hp, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hK : 0 < p - X := by linarith [hp.1]
    have hp0 : 0 < p := by linarith
    have r := lintegral_radial (A := 2 * p * q) (κ := X / (p - X)) (b := 1 / 2) (by positivity) (by norm_num)
    refine (mul_le_mul_right r _).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have a1 : |2 * p * q| ^ (1 / 2 / 2 : ℝ) ≤ 1 + 2 * (X + 1) * q := by
      rw [abs_of_pos (by positivity)]
      calc _ ≤ (1 + 2 * (X + 1) * q) ^ (1 / 2 / 2 : ℝ) := by
            refine Real.rpow_le_rpow (by positivity) ?_ (by norm_num)
            have : 2 * p * q ≤ 2 * (X + 1) * q := by have := hp.2.le; gcongr
            linarith
        _ ≤ (1 + 2 * (X + 1) * q) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith [show 0 < 2 * (X + 1) * q by positivity]) (by norm_num)
        _ = _ := Real.rpow_one _
    have a2 : (p - X) ^ (-(13 / 8) : ℝ) * (p - X) = (p - X) ^ (-(5 / 8) : ℝ) := by
      nth_rewrite 2 [← Real.rpow_one (p - X)]
      rw [← Real.rpow_add hK]; norm_num
    calc _ ≤ D * (p - X) ^ (-(13 / 8) : ℝ) * (2 * Real.pi / (X / (p - X) * (1 / 2)) * (1 + 2 * (X + 1) * q)) := by gcongr
      _ = D * (4 * Real.pi / X * (1 + 2 * (X + 1) * q)) * ((p - X) ^ (-(13 / 8) : ℝ) * (p - X)) := by field_simp; ring
      _ = _ := by rw [a2, hC]
  have fin : ∫⁻ p : ℝ, (Ioo X (X + 1)).indicator (fun p => ENNReal.ofReal (C * (p - X) ^ (-(5 / 8) : ℝ))) p < ∞ := by
    rw [lintegral_indicator measurableSet_Ioo]
    have h1 : IntegrableOn (fun t : ℝ => t ^ (-(5 / 8) : ℝ)) (Ioo 0 1) := (intervalIntegral.integrableOn_Ioo_rpow_iff one_pos).2 (by norm_num)
    have h2 : IntegrableOn (fun p : ℝ => C * (p - X) ^ (-(5 / 8) : ℝ)) (Ioo X (X + 1)) := by
      have h3 := (integrable_indicator_iff measurableSet_Ioo).2 h1
      have h4 := (h3.comp_sub_right X).const_mul C
      rw [← integrable_indicator_iff measurableSet_Ioo]
      refine h4.congr (Eventually.of_forall fun p => ?_)
      dsimp only
      by_cases hp : p ∈ Ioo X (X + 1)
      · rw [indicator_of_mem hp, indicator_of_mem (show p - X ∈ Ioo (0 : ℝ) 1 from ⟨by linarith [hp.1], by linarith [hp.2]⟩)]
      · rw [indicator_of_notMem hp, indicator_of_notMem (fun h => hp ⟨by linarith [h.1], by linarith [h.2]⟩), mul_zero]
    exact h2.lintegral_lt_top
  refine ⟨mw.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall n0), Measure.volume_eq_prod, lintegral_prod _ (by fun_prop)]
  exact (lintegral_mono int1).trans_lt fin

/-- **[P5.G.v.60]** The four families over the target leg and the parameters are integrable at each `ε`. -/
theorem gFams_integrable (hG : GenDens G α M) {X q : ℝ} (hX : 0 < X) (hq : 0 < q) (A B : ℂ) (Pp Pm : ℝ) {ε : ℂ} (hε : ‖ε‖ ≤ 1 / 8) :
    Integrable (fun v : LF.Momentum × ℝ => famJ G A B Pp Pm X q ε v.1 v.2) (volume.prod (volume.restrict (Ioo (0 : ℝ) 1))) ∧
    Integrable (fun v : LF.Momentum × (ℝ × ℝ) => famR G A B Pp Pm X q ε v.1 v.2.1 v.2.2) (volume.prod (volume.restrict vSq)) ∧
    Integrable (fun v : LF.Momentum × (ℝ × ℝ) => famH G A B Pp Pm X q ε v.1 v.2.1 v.2.2) (volume.prod (volume.restrict vSq)) ∧
    Integrable (fun v : LF.Momentum × (ℝ × ℝ) => famU G A B Pp Pm X q ε v.1 v.2.1 v.2.2) (volume.prod (volume.restrict vSq)) := by
  obtain ⟨CJ, -, hJ⟩ := gFamJ_bound G hX hq A B Pp Pm
  obtain ⟨CR, hR⟩ := gFamR_bound G hX hq A B Pp Pm
  obtain ⟨CH, hH⟩ := gFamH_bound G hX hq A B Pp Pm
  obtain ⟨CU, hU⟩ := gFamU_bound G hX hq A B Pp Pm
  obtain ⟨mJ, mR, mH, mU⟩ := gMeasurable_fams hG A B Pp Pm X q ε
  obtain ⟨iW, nW⟩ := integrable_gWt hG hX hq
  have i1 : IntegrableOn (virtOm (15 / 16)) (Ioo 0 1) := integrable_virtOm (by norm_num)
  have i2 : Integrable (fun r : ℝ × ℝ => virtOm (15 / 16) r.1 * virtOm (15 / 16) r.2) (volume.restrict vSq) := by
    unfold vSq
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
    exact Integrable.mul_prod i1 i1
  have hs : ∀ᵐ v ∂((volume : Measure LF.Momentum).prod (volume.restrict vSq)), v.2 ∈ vSq :=
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_vSq)
  have hs1 : ∀ᵐ v ∂((volume : Measure LF.Momentum).prod (volume.restrict (Ioo (0 : ℝ) 1))), v.2 ∈ Ioo (0 : ℝ) 1 :=
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioo)
  have zJ : ∀ m y, vDens G X q m = 0 → famJ G A B Pp Pm X q ε m y = 0 := fun m y h => by unfold famJ; rw [h, zero_mul]
  have zR : ∀ m y τ, vDens G X q m = 0 → famR G A B Pp Pm X q ε m y τ = 0 := fun m y τ h => by unfold famR; rw [h, zero_mul]
  have zH : ∀ m y τ, vDens G X q m = 0 → famH G A B Pp Pm X q ε m y τ = 0 := fun m y τ h => by unfold famH; rw [h, zero_mul]
  have zU : ∀ m y τ, vDens G X q m = 0 → famU G A B Pp Pm X q ε m y τ = 0 := fun m y τ h => by unfold famU; rw [h, zero_mul]
  have w0 : ∀ m, vDens G X q m = 0 → gWt G X q m = 0 := fun m h => by unfold gWt; rw [h, norm_zero, zero_mul, zero_mul]
  have g2 : Measurable fun v : LF.Momentum × ℝ => (v.1, (v.2, (0 : ℝ))) := by fun_prop
  refine ⟨((iW.mul_prod i1).const_mul CJ).mono' (mJ.comp g2).aestronglyMeasurable (hs1.mono fun v hv => ?_),
    ((iW.mul_prod i2).const_mul CR).mono' mR.aestronglyMeasurable (hs.mono fun v hv => ?_),
    ((iW.mul_prod i2).const_mul CH).mono' mH.aestronglyMeasurable (hs.mono fun v hv => ?_),
    ((iW.mul_prod i2).const_mul CU).mono' mU.aestronglyMeasurable (hs.mono fun v hv => ?_)⟩
  · rcases gDens_supp hG hX hq v.1 with h | h
    · exact hJ ε hε v.1 h v.2 hv
    · rw [zJ _ _ h, w0 _ h]; simp
  · rcases gDens_supp hG hX hq v.1 with h | h
    · exact hR ε hε v h hv.1 hv.2
    · rw [zR _ _ _ h, w0 _ h]; simp
  · rcases gDens_supp hG hX hq v.1 with h | h
    · exact hH ε hε v h hv.1 hv.2
    · rw [zH _ _ _ h, w0 _ h]; simp
  · rcases gDens_supp hG hX hq v.1 with h | h
    · exact hU ε hε v h hv.1 hv.2
    · rw [zU _ _ _ h, w0 _ h]; simp

/-- **[P5.G.v.61]** At a fixed target leg the four families are dominated holomorphic families. -/
theorem gDominated_fams_fixed (hG : GenDens G α M) {X q : ℝ} (hX : 0 < X) (hq : 0 < q) (A B : ℂ) (Pp Pm : ℝ) (m : LF.Momentum)
    (H : GSupp X q m.1 (‖m.2‖ ^ 2)) :
    (∃ b, DR.DominatedHolo (volume.restrict (Ioo (0 : ℝ) 1)) (fun ε y => famJ G A B Pp Pm X q ε m y) b (1 / 8)) ∧
    (∃ b, DR.DominatedHolo (volume.restrict vSq) (fun ε r => famR G A B Pp Pm X q ε m r.1 r.2) b (1 / 8)) ∧
    (∃ b, DR.DominatedHolo (volume.restrict vSq) (fun ε r => famH G A B Pp Pm X q ε m r.1 r.2) b (1 / 8)) ∧
    ∃ b, DR.DominatedHolo (volume.restrict vSq) (fun ε r => famU G A B Pp Pm X q ε m r.1 r.2) b (1 / 8) := by
  obtain ⟨CJ, -, hJ⟩ := gFamJ_bound G hX hq A B Pp Pm
  obtain ⟨CR, hR⟩ := gFamR_bound G hX hq A B Pp Pm
  obtain ⟨CH, hH⟩ := gFamH_bound G hX hq A B Pp Pm
  obtain ⟨CU, hU⟩ := gFamU_bound G hX hq A B Pp Pm
  have hb : ∀ {ε : ℂ}, ε ∈ Metric.ball (0 : ℂ) (1 / 8) → ‖ε‖ ≤ 1 / 8 := fun h => (mem_ball_zero_iff.1 h).le
  have hh : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by constructor <;> norm_num
  have i1 : IntegrableOn (virtOm (15 / 16)) (Ioo 0 1) := integrable_virtOm (by norm_num)
  have i2 : ∀ C : ℝ, Integrable (fun r : ℝ × ℝ => C * (gWt G X q m * (virtOm (15 / 16) r.1 * virtOm (15 / 16) r.2))) (volume.restrict vSq) := fun C => by
    have h : Integrable (fun r : ℝ × ℝ => virtOm (15 / 16) r.1 * virtOm (15 / 16) r.2) (volume.restrict vSq) := by
      unfold vSq
      rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
      exact Integrable.mul_prod i1 i1
    exact (h.const_mul (gWt G X q m)).const_mul C
  have hs : ∀ᵐ r ∂(volume.restrict vSq), r ∈ vSq := ae_restrict_mem measurableSet_vSq
  have hs1 : ∀ᵐ y ∂(volume.restrict (Ioo (0 : ℝ) 1)), y ∈ Ioo (0 : ℝ) 1 := ae_restrict_mem measurableSet_Ioo
  have hm := fun ε => gMeasurable_fams hG A B Pp Pm X q ε
  have g1 : Measurable fun r : ℝ × ℝ => (m, r) := measurable_prodMk_left
  refine ⟨⟨_, by norm_num, (i1.const_mul (gWt G X q m)).const_mul CJ, fun ε _ => ?_,
      hs1.mono fun y h => (gDifferentiable_fams hG hX hq A B Pp Pm m h hh).1.differentiableOn, hs1.mono fun y h ε hε => hJ ε (hb hε) m H y h⟩,
    ⟨_, by norm_num, i2 CR, fun ε _ => ((hm ε).2.1.comp g1).aestronglyMeasurable,
      hs.mono fun r h => (gDifferentiable_fams hG hX hq A B Pp Pm m h.1 h.2).2.1.differentiableOn,
      hs.mono fun r h ε hε => hR ε (hb hε) (m, r) H h.1 h.2⟩,
    ⟨_, by norm_num, i2 CH, fun ε _ => ((hm ε).2.2.1.comp g1).aestronglyMeasurable,
      hs.mono fun r h => (gDifferentiable_fams hG hX hq A B Pp Pm m h.1 h.2).2.2.1.differentiableOn,
      hs.mono fun r h ε hε => hH ε (hb hε) (m, r) H h.1 h.2⟩,
    ⟨_, by norm_num, i2 CU, fun ε _ => ((hm ε).2.2.2.comp g1).aestronglyMeasurable,
      hs.mono fun r h => (gDifferentiable_fams hG hX hq A B Pp Pm m h.1 h.2).2.2.2.differentiableOn,
      hs.mono fun r h ε hε => hU ε (hb hε) (m, r) H h.1 h.2⟩⟩
  have g2 : Measurable fun y : ℝ => (m, (y, (0 : ℝ))) := by fun_prop
  exact ((hm ε).1.comp g2).aestronglyMeasurable

section Leg

variable {A B : ℂ} {Pp Pm X q K h : ℝ} {ε : ℂ} {kT : EuclideanSpace ℝ (Fin 2)} {c : Fin 3 → Fin 3 → ℂ} {n : ℂ} {w : ℂ × ℂ}

/-- **[P5.G.v.62] The four families at `Re ε < 0` and fixed `(k⁺, k_T)`,** for both signs of `k⁻`. -/
theorem gFams_left (H : GSupp X q (X + K) (‖kT‖ ^ 2)) (hh : ‖kT‖ ^ 2 = 2 * K * h) (hV : VNum A B Pp Pm ε X q K h c n w)
    (h1 : ‖ε‖ < 1 / 8) (hre : ε.re < 0) (hR : IntegrableOn (fun r : ℝ × ℝ => famR G A B Pp Pm X q ε (X + K, kT) r.1 r.2) vSq) :
    Gamma (1 + ε) * (-(1 / ε) * (∫ y in Ioo (0 : ℝ) 1, famJ G A B Pp Pm X q ε (X + K, kT) y) +
        (∫ r in vSq, famR G A B Pp Pm X q ε (X + K, kT) r.1 r.2) + ∫ r in vSq, famH G A B Pp Pm X q ε (X + K, kT) r.1 r.2) +
      Gamma ε * ∫ r in vSq, famU G A B Pp Pm X q ε (X + K, kT) r.1 r.2 =
    vDens G X q (X + K, kT) * (Gamma (1 + ε) * vB ε / (2 * K * ((X : ℂ) + K) ^ 2 * ε) *
      vW c n w ε (vKap X q (X + K, kT)) (2 * X * q) (2 * K * h)) := by
  have hf := H.facts
  have hX := H.X0
  have hq := H.q0
  have hK : 0 < K := by have := H.K0; linarith
  obtain ⟨hp, -, -, -, -, -, ha, hκ, -, -⟩ := hf
  rw [add_sub_cancel_left, hh, show 2 * K * h / (2 * K) = h by field_simp] at ha hκ
  have h0 : ε ≠ 0 := fun h => by simp [h] at hre
  have h2 : ‖ε‖ < 1 / 2 := by linarith
  have hκ' : vKap X q (X + K, kT) = 2 * K * h - 2 * (X + K) * (h - q) := by
    unfold vKap; dsimp only
    rw [add_sub_cancel_left, hh, show 2 * K * h / (2 * K) = h by field_simp]
  obtain ⟨κ, hκe⟩ : ∃ κ, κ = vKap X q (X + K, kT) := ⟨_, rfl⟩
  have hκ0 : 0 < κ := by rw [hκe, hκ']; exact hκ
  obtain ⟨Q2, hQe⟩ : ∃ Q2, Q2 = 2 * X * q := ⟨_, rfl⟩
  have hQ : 0 < Q2 := by rw [hQe]; positivity
  have hp0 : X + K ≠ 0 := hp.ne'
  have c1 : (X : ℂ) + K ≠ 0 := by exact_mod_cast hp0
  have c2 : (K : ℂ) ≠ 0 := by exact_mod_cast hK.ne'
  have hgw : K / (X + K) + X / (X + K) = 1 := by field_simp; ring
  have hg : 0 < K / (X + K) := by positivity
  have hw : 0 < X / (X + K) := by positivity
  -- triple cut
  obtain ⟨F, hF⟩ : ∃ F : ℝ × ℝ → ℂ, F = fun x => virtNL A B Pp Pm X q ε (X + K) (X + K)⁻¹ h (2 * K * h) (((X + K) * x.1 + K * x.2) / K)
      (((x.1 + x.2) * (2 * K * h) : ℝ) : ℂ) * ((virtDelta κ Q2 x.1 x.2 : ℝ) : ℂ) ^ (-1 - ε) := ⟨_, rfl⟩
  have eF : ∀ r : ℝ × ℝ, ((1 - r.1 : ℝ) : ℂ) * F (r.1, (1 - r.1) * r.2) = (((X : ℂ) + K) ^ 2)⁻¹ * (((1 - r.1 : ℝ) : ℂ) *
      (vPoly c r.1 r.2 * ((virtDelta κ Q2 r.1 ((1 - r.1) * r.2) : ℝ) : ℂ) ^ (-1 - ε))) := fun r => by
    rw [hF]
    dsimp only
    rw [hV.triple _ r.1 r.2 (by field_simp)]
    ring
  obtain ⟨p1, p2⟩ := simplex_poly hκ0 hQ c h2 hre
  obtain ⟨s1, s2, s3⟩ := simplex_regions hg hw hgw (F := F) (by simp only [eF]; exact p1.const_mul _)
  simp only [eF] at s3
  rw [integral_const_mul, p2] at s3
  -- UV pole
  obtain ⟨F', hF'⟩ : ∃ F' : ℝ × ℝ → ℂ, F' = fun x => ((virtDelta κ Q2 x.1 x.2 : ℝ) : ℂ) ^ (-ε) := ⟨_, rfl⟩
  obtain ⟨u1, u2⟩ := simplex_uv hκ0 hQ h2 hre
  obtain ⟨v1, v2, v3⟩ := simplex_regions hg hw hgw (F := F') (by rw [hF']; exact u1)
  have u3 : ∫ r in vSq, ((1 - r.1 : ℝ) : ℂ) * F' (r.1, (1 - r.1) * r.2) =
      vB ε / 2 * (Q2 * vJ κ Q2 1 ε + κ * (vJ κ Q2 0 ε - vJ κ Q2 1 ε)) := by rw [hF']; exact u2
  rw [u3] at v3
  obtain ⟨w1, w2⟩ := tadpole_int hQ w h2 hre
  obtain ⟨D, hD⟩ : ∃ D, D = vDens G X q (X + K, kT) := ⟨_, rfl⟩
  have hBL : ∀ r ∈ vSq, 0 ≤ virtBL κ Q2 (K * r.1 * (X + K)⁻¹) r.1 r.2 ∧ 0 ≤ K * r.1 * (X + K)⁻¹ := fun r hr => by
    have a1 : K * r.1 * (X + K)⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one hp]; nlinarith [hr.1.1, hr.1.2]
    have a0 : 0 ≤ K * r.1 * (X + K)⁻¹ := by have := hr.1.1; positivity
    refine ⟨?_, a0⟩
    unfold virtBL
    have b1 : 0 ≤ 1 - r.2 * (K * r.1 * (X + K)⁻¹) - (1 - r.2) * r.1 := by
      nlinarith [mul_le_mul_of_nonneg_left a1 hr.2.1.le, mul_le_mul_of_nonneg_left hr.1.2.le (sub_nonneg.2 hr.2.2.le)]
    have b2 : 0 ≤ (1 - r.2) * r.1 * Q2 := mul_nonneg (mul_nonneg (sub_nonneg.2 hr.2.2.le) hr.1.1.le) hQ.le
    nlinarith [mul_nonneg b1 hκ0.le]
  have dL : ∀ r : ℝ × ℝ, virtDelta κ Q2 (K / (X + K) * r.1 * r.2) (r.1 * (1 - r.2)) =
      K * r.1 * (X + K)⁻¹ * r.2 * virtBL κ Q2 (K * r.1 * (X + K)⁻¹) r.1 r.2 := fun r => by
    unfold virtDelta virtBL; field_simp
  have dH : ∀ r : ℝ × ℝ, virtDelta κ Q2 (1 - r.1 * (1 - r.2) - X / (X + K) * r.1 * r.2) (r.1 * (1 - r.2)) =
      virtX1 (X * (X + K)⁻¹) r.1 r.2 * r.1 * virtBH κ Q2 (X * (X + K)⁻¹) r.2 := fun r => by
    unfold virtDelta virtX1 virtBH; field_simp; ring
  have eL : EqOn (fun r : ℝ × ℝ => famR G A B Pp Pm X q ε (X + K, kT) r.1 r.2 + famJ G A B Pp Pm X q ε (X + K, kT) r.1 * (r.2 : ℂ) ^ (-1 - ε))
      (fun r => D / (2 * K) * (((K / (X + K) * r.1 : ℝ) : ℂ) * F (K / (X + K) * r.1 * r.2, r.1 * (1 - r.2)))) vSq := fun r hr => by
    obtain ⟨b1, b2⟩ := hBL r hr
    beta_reduce
    rw [hF]
    unfold famR famJ
    dsimp only
    rw [add_sub_cancel_left, hh, show 2 * K * h / (2 * K) = h by field_simp, ← hκe, ← hQe, ← hD, dL, cpow_three b2 hr.2.1.le b1,
      show ((X + K) * (K / (X + K) * r.1 * r.2) + K * (r.1 * (1 - r.2))) / K = r.1 by field_simp; ring,
      show K / (X + K) * r.1 * r.2 + r.1 * (1 - r.2) = r.2 * (K * r.1 * (X + K)⁻¹) + (1 - r.2) * r.1 by field_simp]
    push_cast
    field_simp
    ring
  have eH : EqOn (fun r : ℝ × ℝ => famH G A B Pp Pm X q ε (X + K, kT) r.1 r.2)
      (fun r => D / (2 * K) * (((X / (X + K) * r.1 : ℝ) : ℂ) * F (1 - r.1 * (1 - r.2) - X / (X + K) * r.1 * r.2, r.1 * (1 - r.2)))) vSq :=
    fun r hr => by
    beta_reduce
    rw [hF]
    unfold famH
    dsimp only
    rw [add_sub_cancel_left, hh, show 2 * K * h / (2 * K) = h by field_simp, ← hκe, ← hQe, ← hD, dH,
      (virtNH_eq_NL A B ε Pp Pm hp0 (y := ((X + K) * (1 - r.1 * (1 - r.2) - X / (X + K) * r.1 * r.2) + K * (r.1 * (1 - r.2))) / K)
        (y' := r.1) (by field_simp; ring)).1,
      show 1 - r.1 * (1 - r.2) - X / (X + K) * r.1 * r.2 + r.1 * (1 - r.2) = r.2 * (1 - X * r.1 * (X + K)⁻¹) + (1 - r.2) * 1 by
        field_simp; ring]
    push_cast
    field_simp
  have eU : EqOn (fun r : ℝ × ℝ => famU G A B Pp Pm X q ε (X + K, kT) r.1 r.2)
      (fun r => D * (h / 2 * n / ((X : ℂ) + K) ^ 2) * (((K / (X + K) * r.1 : ℝ) : ℂ) * F' (K / (X + K) * r.1 * r.2, r.1 * (1 - r.2))) +
        D * (h / 2 * n / ((X : ℂ) + K) ^ 2) * (((X / (X + K) * r.1 : ℝ) : ℂ) * F' (1 - r.1 * (1 - r.2) - X / (X + K) * r.1 * r.2, r.1 * (1 - r.2))) -
        D * (1 / (4 * K * ((X : ℂ) + K) ^ 2)) * ((w.1 + w.2 * r.1) * ((r.1 * (1 - r.1) * Q2 : ℝ) : ℂ) ^ (-ε))) vSq := fun r hr => by
    beta_reduce
    rw [hF']
    unfold famU
    dsimp only
    rw [add_sub_cancel_left, hh, show 2 * K * h / (2 * K) = h by field_simp, ← hκe, ← hQe, ← hD, dH, dL,
      (virtNH_eq_NL A B ε Pp Pm hp0 (y := ((X + K) - X * r.1) / K) (y' := r.1) (by field_simp)).2, hV.uv, hV.uv, hV.tad,
      show r.2 * (K * r.1 * (X + K)⁻¹) * virtBL κ Q2 (K * r.1 * (X + K)⁻¹) r.1 r.2 =
        K * r.1 * (X + K)⁻¹ * r.2 * virtBL κ Q2 (K * r.1 * (X + K)⁻¹) r.1 r.2 by ring]
    have c3 : (X : ℂ) ≠ 0 := by exact_mod_cast hX.ne'
    push_cast
    field_simp
    ring
  -- the integrals
  have jL : IntegrableOn (fun r : ℝ × ℝ => famR G A B Pp Pm X q ε (X + K, kT) r.1 r.2 +
      famJ G A B Pp Pm X q ε (X + K, kT) r.1 * (r.2 : ℂ) ^ (-1 - ε)) vSq :=
    (integrableOn_congr_fun eL measurableSet_vSq).2 (s1.const_mul _)
  have jJ : IntegrableOn (fun r : ℝ × ℝ => famJ G A B Pp Pm X q ε (X + K, kT) r.1 * (r.2 : ℂ) ^ (-1 - ε)) vSq := by
    refine (jL.sub hR).congr (Filter.Eventually.of_forall fun r => ?_)
    simp only [Pi.sub_apply]; ring
  have kJ : ∫ r in vSq, famJ G A B Pp Pm X q ε (X + K, kT) r.1 * (r.2 : ℂ) ^ (-1 - ε) =
      -(1 / ε) * ∫ y in Ioo (0 : ℝ) 1, famJ G A B Pp Pm X q ε (X + K, kT) y := by
    unfold vSq
    rw [Measure.volume_eq_prod, setIntegral_prod_mul (fun y : ℝ => famJ G A B Pp Pm X q ε (X + K, kT) y) (fun τ : ℝ => (τ : ℂ) ^ (-1 - ε)),
      (integral_jet hre).2]
    ring
  have kL := (integral_add hR jJ).symm.trans ((setIntegral_congr_fun (μ := volume) measurableSet_vSq eL).trans (integral_const_mul _ _))
  have kH := (setIntegral_congr_fun (μ := volume) measurableSet_vSq eH).trans (integral_const_mul _ _)
  have kU := (setIntegral_congr_fun (μ := volume) measurableSet_vSq eU).trans ((integral_sub ((v1.const_mul _).add (v2.const_mul _)) (w1.const_mul _)).trans
    (congrArg₂ (· - ·) (integral_add (v1.const_mul _) (v2.const_mul _)) (integral_const_mul _ _)))
  rw [integral_const_mul, integral_const_mul, ← mul_add, v3, w2] at kU
  rw [kJ] at kL
  have hG : Gamma ε = Gamma (1 + ε) / ε := by rw [add_comm, Gamma_add_one _ h0]; field_simp
  have tot : -(1 / ε) * (∫ y in Ioo (0 : ℝ) 1, famJ G A B Pp Pm X q ε (X + K, kT) y) +
        (∫ r in vSq, famR G A B Pp Pm X q ε (X + K, kT) r.1 r.2) + ∫ r in vSq, famH G A B Pp Pm X q ε (X + K, kT) r.1 r.2 =
      D / (2 * K) * ((((X : ℂ) + K) ^ 2)⁻¹ * (vB ε * ∑ j : Fin 3, vCo c ε j * vJ κ Q2 j ε)) := by
    rw [← s3, kH]
    linear_combination kL
  rw [tot, kU, hG, ← hκe, ← hQe, ← hD]
  unfold vW vCo
  simp only [Fin.sum_univ_three]
  push_cast
  field_simp
  ring

end Leg

section Closed

variable {A B : ℂ} {Pp Pm X q : ℝ} {c : ℂ → ℝ → ℝ → Fin 3 → Fin 3 → ℂ} {n : ℂ → ℝ → ℂ} {w : ℂ → ℝ → ℝ → ℂ × ℂ}

/-- **[P5.G.v.63]** The four families at a fixed target leg for `0 < |ε| < 1/8`. -/
theorem gFams_all (hG : GenDens G α M) (hV : VMode A B Pp Pm X q c n w) {K : ℝ} {kT : EuclideanSpace ℝ (Fin 2)}
    (H : GSupp X q (X + K) (‖kT‖ ^ 2)) {ε : ℂ} (h0 : ε ≠ 0) (h1 : ‖ε‖ < 1 / 8) :
    Gamma (1 + ε) * (-(1 / ε) * (∫ y in Ioo (0 : ℝ) 1, famJ G A B Pp Pm X q ε (X + K, kT) y) +
        (∫ r in vSq, famR G A B Pp Pm X q ε (X + K, kT) r.1 r.2) + ∫ r in vSq, famH G A B Pp Pm X q ε (X + K, kT) r.1 r.2) +
      Gamma ε * ∫ r in vSq, famU G A B Pp Pm X q ε (X + K, kT) r.1 r.2 =
    vDens G X q (X + K, kT) * (Gamma (1 + ε) * vB ε * vE c n w X q ε K (‖kT‖ ^ 2 / (2 * K))) := by
  have hX := H.X0
  have hq := H.q0
  have hK : 0 < K := by have := H.K0; linarith
  obtain ⟨h, hhd⟩ : ∃ h, h = ‖kT‖ ^ 2 / (2 * K) := ⟨_, rfl⟩
  have hh : ‖kT‖ ^ 2 = 2 * K * h := by rw [hhd]; field_simp
  rw [← hhd]
  have hp : X + K ≠ 0 := by positivity
  have hp' : (X : ℂ) + K ≠ 0 := by exact_mod_cast hp
  have hK' : (K : ℂ) ≠ 0 := by exact_mod_cast hK.ne'
  obtain ⟨-, -, -, -, -, -, ha, hκ, -, -⟩ := H.facts
  rw [add_sub_cancel_left, ← hhd] at ha hκ
  rw [hh] at hκ
  have hκe : vKap X q (X + K, kT) = 2 * K * h - 2 * (X + K) * (h - q) := by
    unfold vKap; dsimp only
    rw [add_sub_cancel_left, ← hhd, hh]
  have hκ0 : 0 < 2 * K * h - 2 * (X + K) * (h - q) := hκ
  have hQ : 0 < 2 * X * q := by positivity
  obtain ⟨⟨bJ, dJ⟩, ⟨bR, dR⟩, ⟨bH, dH⟩, ⟨bU, dU⟩⟩ := gDominated_fams_fixed hG hX hq A B Pp Pm (X + K, kT) H
  obtain ⟨l, hl⟩ : ∃ l : ℂ → ℂ, l = fun ε => Gamma (1 + ε) * (-(∫ y in Ioo (0 : ℝ) 1, famJ G A B Pp Pm X q ε (X + K, kT) y) +
        ε * (∫ r in vSq, famR G A B Pp Pm X q ε (X + K, kT) r.1 r.2) + ε * ∫ r in vSq, famH G A B Pp Pm X q ε (X + K, kT) r.1 r.2) +
      Gamma (1 + ε) * ∫ r in vSq, famU G A B Pp Pm X q ε (X + K, kT) r.1 r.2 := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r : ℂ → ℂ, r = fun ε => vDens G X q (X + K, kT) * (Gamma (1 + ε) * vB ε / (2 * K * ((X : ℂ) + K) ^ 2) *
      vW (c ε K h) (n ε K) (w ε K h) ε (2 * K * h - 2 * (X + K) * (h - q)) (2 * X * q) (2 * K * h)) := ⟨_, rfl⟩
  have hgam : ∀ {ε : ℂ}, ε ≠ 0 → Gamma ε = Gamma (1 + ε) / ε := fun {ε} h0 => by rw [add_comm, Gamma_add_one _ h0]; field_simp
  have el : ∀ ε : ℂ, ε ≠ 0 → l ε = ε * (Gamma (1 + ε) * (-(1 / ε) * (∫ y in Ioo (0 : ℝ) 1, famJ G A B Pp Pm X q ε (X + K, kT) y) +
        (∫ r in vSq, famR G A B Pp Pm X q ε (X + K, kT) r.1 r.2) + ∫ r in vSq, famH G A B Pp Pm X q ε (X + K, kT) r.1 r.2) +
      Gamma ε * ∫ r in vSq, famU G A B Pp Pm X q ε (X + K, kT) r.1 r.2) := fun ε h0 => by
    rw [hl, hgam h0]; field_simp
  have er : ∀ ε : ℂ, ε ≠ 0 → r ε = ε * (vDens G X q (X + K, kT) * (Gamma (1 + ε) * vB ε * vE c n w X q ε K h)) := fun ε h0 => by
    rw [hr]; unfold vE; field_simp
  have dl : DifferentiableOn ℂ l (Metric.ball 0 (1 / 8)) := fun z hz => by
    have hz' := mem_ball_zero_iff.1 hz
    obtain ⟨-, g1⟩ := differentiableAt_vB hz'
    have a1 := dominated_differentiableAt dJ hz'
    have a2 := dominated_differentiableAt dR hz'
    have a3 := dominated_differentiableAt dH hz'
    have a4 := dominated_differentiableAt dU hz'
    rw [hl]
    exact ((g1.mul ((a1.neg.add (differentiableAt_id.mul a2)).add (differentiableAt_id.mul a3))).add (g1.mul a4)).differentiableWithinAt
  have dr : DifferentiableOn ℂ r (Metric.ball 0 (1 / 8)) := fun z hz => by
    have hz' := mem_ball_zero_iff.1 hz
    obtain ⟨g2, g1⟩ := differentiableAt_vB hz'
    have j := fun k => (differentiable_vJ hκ0 hQ k) z
    have c1 := fun i k => (hV.dc K h i k) z
    have c2 := (hV.dn K) z
    have c3 := ((hV.dw K h).1) z
    have c4 := ((hV.dw K h).2) z
    have pw : DifferentiableAt ℂ (fun ε : ℂ => (((2 * X * q : ℝ) : ℂ)) ^ (-ε)) z :=
      (differentiableAt_id.neg).const_cpow (.inl (ofReal_ne_zero.2 hQ.ne'))
    have hW : DifferentiableAt ℂ (fun ε => vW (c ε K h) (n ε K) (w ε K h) ε (2 * K * h - 2 * (X + K) * (h - q)) (2 * X * q) (2 * K * h)) z := by
      unfold vW
      simp only [Fin.sum_univ_three]
      have q1 : DifferentiableAt ℂ (fun ε : ℂ => -(1 - 2 * ε)) z := by fun_prop
      have t := fun k : Fin 3 => (((q1.fun_mul (c1 0 k)).fun_add (differentiableAt_id.fun_mul ((c1 1 k).fun_add ((c1 2 k).div_const 2)))).fun_mul (j k))
      exact ((((t 0).fun_add (t 1)).fun_add (t 2)).fun_add ((c2.const_mul _).fun_mul (((j 1).const_mul _).fun_add (((j 0).fun_sub (j 1)).const_mul _)))).fun_sub
        (((c3.fun_add (c4.div_const 2)).div_const 2).fun_mul pw)
    rw [hr]
    exact ((((g1.mul g2).div_const _).mul hW).const_mul _).differentiableWithinAt
  have key : EqOn l r (Metric.ball 0 (1 / 8)) := by
    refine (dl.analyticOnNhd Metric.isOpen_ball).eqOn_of_preconnected_of_eventuallyEq (dr.analyticOnNhd Metric.isOpen_ball)
      (convex_ball _ _).isPreconnected (z₀ := -(1 / 16)) (by rw [mem_ball_zero_iff]; norm_num) ?_
    have o1 : ∀ᶠ z : ℂ in 𝓝 (-(1 / 16)), ‖z‖ < 1 / 8 := (isOpen_lt continuous_norm continuous_const).mem_nhds (by
      change ‖(-(1 / 16) : ℂ)‖ < 1 / 8; norm_num)
    have o2 : ∀ᶠ z : ℂ in 𝓝 (-(1 / 16)), z.re < 0 := (isOpen_lt continuous_re continuous_const).mem_nhds (by
      change (-(1 / 16) : ℂ).re < 0; norm_num)
    filter_upwards [o1, o2] with z z1 z2
    have z0 : z ≠ 0 := fun h => by simp [h] at z2
    rw [el z z0, er z z0, gFams_left H hh (hV.num z K h hp) z1 z2 (dR.integrable (mem_ball_zero_iff.2 z1)), hκe]
    unfold vE
    field_simp
  have := key (mem_ball_zero_iff.2 h1)
  rw [el ε h0, er ε h0] at this
  exact mul_left_cancel₀ h0 this

/-- **[P5.G.v.64] The virtual cut as one integral over the target leg,** for `0 < |ε| < 1/8` and a general density. -/
theorem gVirtPol_closed (hG : GenDens G α M) (hX : 0 < X) (hq : 0 < q) (hV : VMode A B Pp Pm X q c n w) {ε : ℂ}
    (h0 : ε ≠ 0) (h1 : ‖ε‖ < 1 / 8) :
    Integrable (fun m : LF.Momentum => vDens G X q m * (Gamma (1 + ε) * vB ε * vE c n w X q ε (m.1 - X) (‖m.2‖ ^ 2 / (2 * (m.1 - X))))) ∧
    virtPol G A B Pp Pm X q ε =
      ∫ m : LF.Momentum, vDens G X q m * (Gamma (1 + ε) * vB ε * vE c n w X q ε (m.1 - X) (‖m.2‖ ^ 2 / (2 * (m.1 - X)))) := by
  obtain ⟨iJ, iR, iH, iU⟩ := gFams_integrable hG hX hq A B Pp Pm h1.le
  have hsq : (volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioo (0 : ℝ) 1)) = volume.restrict vSq := by
    unfold vSq; rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
  have e3 : virtMu3 = (volume : Measure LF.Momentum).prod (volume.restrict vSq) := by unfold virtMu3; rw [hsq]
  have pt : ∀ m : LF.Momentum, Gamma (1 + ε) * (-(1 / ε) * (∫ y in Ioo (0 : ℝ) 1, famJ G A B Pp Pm X q ε m y) +
        (∫ r in vSq, famR G A B Pp Pm X q ε m r.1 r.2) + ∫ r in vSq, famH G A B Pp Pm X q ε m r.1 r.2) +
      Gamma ε * ∫ r in vSq, famU G A B Pp Pm X q ε m r.1 r.2 =
      vDens G X q m * (Gamma (1 + ε) * vB ε * vE c n w X q ε (m.1 - X) (‖m.2‖ ^ 2 / (2 * (m.1 - X)))) := fun m => by
    rcases gDens_supp hG hX hq m with h | hd
    · obtain ⟨p, kT⟩ := m
      obtain ⟨K, hK⟩ : ∃ K, K = p - X := ⟨_, rfl⟩
      obtain rfl : p = X + K := by rw [hK]; ring
      have := gFams_all hG hV h h0 h1
      dsimp only
      rw [this, add_sub_cancel_left]
    · unfold famJ famR famH famU
      simp only [hd, zero_mul, integral_zero, mul_zero, add_zero]
  have jJ := iJ.integral_prod_left
  have jR := iR.integral_prod_left
  have jH := iH.integral_prod_left
  have jU := iU.integral_prod_left
  have tot := ((((jJ.const_mul (-(1 / ε))).add jR).add jH).const_mul (Gamma (1 + ε))).add (jU.const_mul (Gamma ε))
  refine ⟨tot.congr (Eventually.of_forall pt), ?_⟩
  rw [← integral_congr_ae (Eventually.of_forall pt)]
  unfold virtPol
  rw [e3, integral_prod _ iR, integral_prod _ iH, integral_prod _ iU, virtMu2, integral_prod _ iJ]
  exact (integral_four jJ jR jH jU).symm

end Closed

/-- **[P5.G.v.65]** The closed form [P5.G.v.d21] holds for every density with `GenDens`. -/
theorem virtClosed_of_genDens (hG : GenDens G α M) : VirtClosed G := fun A B Pp Pm X q c n w ε hX hq hV h0 h1 => by
  obtain ⟨g1, g2⟩ := gVirtPol_closed hG hX hq hV h0 (by linarith : ‖ε‖ < 1 / 8)
  have g3 : Gamma (1 + ε) * vB ε ≠ 0 := by
    have hr := abs_le.1 ((abs_re_le_norm ε).trans h1)
    refine mul_ne_zero (Gamma_ne_zero_of_re_pos (by simp; linarith)) ?_
    unfold vB
    exact div_ne_zero (pow_ne_zero 2 (Gamma_ne_zero_of_re_pos (by simp; linarith))) (Gamma_ne_zero_of_re_pos (by simp; linarith))
  have g4 : ∀ m : LF.Momentum, vDens G X q m * (Gamma (1 + ε) * vB ε * vE c n w X q ε (m.1 - X) (‖m.2‖ ^ 2 / (2 * (m.1 - X)))) =
      Gamma (1 + ε) * vB ε * (vDens G X q m * vE c n w X q ε (m.1 - X) (‖m.2‖ ^ 2 / (2 * (m.1 - X)))) := fun m => by ring
  simp only [g4] at g1 g2
  exact ⟨(integrable_const_mul_iff (IsUnit.mk0 _ g3) _).1 g1, by rw [g2, integral_const_mul]⟩

/-- **[P5.G.v.66] The vertex virtual cut minus its region terms falls like a power of `Q`,** for every density with `GenDens` and the
Hölder continuity in `k⁺` of H3. -/
theorem epsSmall_vtxDVG (hG : GenDens G α M) (hs : GenShift G β) (th : QCDTheory) (f : Fin th.nf) (e : ℝ) (i : StructFn) {x : ℝ}
    (hx : 0 < x) (hx1 : x < 1) : EpsSmall (vtxDVG th.nf f e i G x) :=
  epsSmall_vtxDVG_of_closed hG hs (virtClosed_of_genDens hG) th f e i hx hx1

/-- **[P5.G.v.67] The falloff for a target** with H3, `EdgeRegular` and `MinusExpandable`: every spin and colour component of a quark pair
amplitude, taken as the coefficient of the `γ⁻` numerator, in units `P⁺ = m = 1`. -/
theorem epsSmall_vtxDVG_target {nf : ℕ} (T : TargetSubgraph nf) (f : Fin nf) (a : Bool)
    (s : (j : Fin (TargetSubgraph.pairLegsOf f a).length) → ((TargetSubgraph.pairLegsOf f a).get j).1.spinIdx)
    (c : (j : Fin (TargetSubgraph.pairLegsOf f a).length) → ((TargetSubgraph.pairLegsOf f a).get j).1.colorIdx)
    (hT : T.CollinearScaling) (hE : T.EdgeRegular) (hM : T.MinusExpandable) (th : QCDTheory) (f' : Fin th.nf) (e : ℝ) (i : StructFn)
    {x : ℝ} (hx : 0 < x) (hx1 : x < 1) : EpsSmall (vtxDVG th.nf f' e i (pairDens T f a s c) x) := by
  obtain ⟨α, M, hG⟩ := genDens_of_target T f a s c hT hE hM
  obtain ⟨β, hs⟩ := genShift_of_target T f a s c hT
  exact epsSmall_vtxDVG hG hs th f' e i hx hx1

end DISFact.NonVac
