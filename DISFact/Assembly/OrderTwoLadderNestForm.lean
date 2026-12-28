import DISFact.Assembly.OrderTwoLadderNestZero

/-!
# [P4.h13.reg.c.s] The scaleless form with two propagators on the rung

The nested term `T_{T} T_{T,x,y} Γ` of the rung has the pre-integrand constant × density × `t/((Ŝ²)² + η²)` with
`Ŝ² = −t (l⁺ + X)/l⁺`, `t = l_T²`. The `l_T` integral is `∝ η^{−ε}`, so the value is `0` in the limit [GE.E30].
-/

namespace DISFact.RegionReal

open Complex Chain MeasureTheory Filter Topology Set _root_.DISFact.GE _root_.DISFact.PartonicEval _root_.DISFact.CtGraphs
  _root_.DISFact.OrderTwo _root_.DISFact.HardKernelReal

/-! ### The `l_T` integral and its bound -/

/-- **[P4.h13.reg.c.s.d1]** Numerator `t` over the propagators of `Ŝ² = −t (l⁺ + X)/l⁺` on both sides of the cut. -/
noncomputable def rungG (X η l t : ℝ) : ℂ :=
  (t : ℂ) * (Model.SM.feynmanDenom true ((-(t * (l + X) / l) : ℝ) : ℂ) η)⁻¹ *
    (Model.SM.feynmanDenom false ((-(t * (l + X) / l) : ℝ) : ℂ) η)⁻¹

/-- **[P4.h13.reg.c.s.d2]** The value of the `l_T` integral of [P4.h13.reg.c.s.d1]. -/
noncomputable def rungT (X : ℝ) (ε : ℂ) (η l : ℝ) : ℂ :=
  (Real.pi : ℂ) ^ (1 - ε) * Gamma ε * (1 / 2 * ((l / (l + X) : ℝ) : ℂ) ^ 2 *
    ((-(sgI true * ((η * (l / (l + X)) : ℝ) : ℂ))) ^ (-ε) + (-(sgI false * ((η * (l / (l + X)) : ℝ) : ℂ))) ^ (-ε)))

/-- **[P4.h13.reg.c.s.a] The `l_T` integral**: two tadpoles with mass squared `∓iη l⁺/(l⁺ + X)`. -/
theorem radialDimReg_rungG (c : ℂ) {X l η : ℝ} (hX : 0 < X) (hl : 0 < l) (hη : 0 < η) {ε : ℂ} (h0 : ε ≠ 0)
    (h1 : ‖ε‖ < 1) : radialDimReg.integral (FR.transverseDim ε) 2 (fun v ρ => c * rungG X η l (‖v‖ ^ 2 + ρ ^ 2)) =
      c * rungT X ε η l := by
  have hy : 0 < η * (l / (l + X)) := by positivity
  have hs := fun b => mem_slitPlane_iff.2 (Or.inr (etaShift_facts b hy).2)
  have h := radialDimReg_two_tadpoles_parallel (r := 2) one_le_two (hs false) (hs true) h0 h1
    (c * (1 / 2 * ((l / (l + X) : ℝ) : ℂ) ^ 2)) (c * (1 / 2 * ((l / (l + X) : ℝ) : ℂ) ^ 2))
  refine Eq.trans (congrArg _ (funext fun v => funext fun ρ => ?_)) (h.trans ?_)
  · set T : ℝ := ‖v‖ ^ 2 + ρ ^ 2 with hT
    have hlC : (l : ℂ) ≠ 0 := by exact_mod_cast hl.ne'
    have hlX : (l + X : ℂ) ≠ 0 := by exact_mod_cast (add_pos hl hX).ne'
    have nz : ∀ b, (T : ℂ) + -(sgI b * ((η * (l / (l + X)) : ℝ) : ℂ)) ≠ 0 := by
      intro b hz
      have := congrArg Complex.im hz
      rw [add_im, ofReal_im, zero_add, zero_im] at this
      exact (etaShift_facts b hy).2 this
    have e : ∀ b, Model.SM.feynmanDenom b ((-(T * (l + X) / l) : ℝ) : ℂ) η =
        -(((l + X) / l : ℝ) : ℂ) * ((T : ℂ) + -(sgI b * ((η * (l / (l + X)) : ℝ) : ℂ))) := by
      intro b
      rw [feynmanDenom_sgI]
      push_cast
      field_simp
      ring
    have n1 := nz true
    have n2 := nz false
    unfold rungG
    rw [e, e]
    have s2 : sgI false = -sgI true := by simp [sgI]
    rw [s2] at n2 ⊢
    generalize ((η * (l / (l + X)) : ℝ) : ℂ) = y at *
    generalize sgI true = i at *
    generalize hu : (T : ℂ) + -(i * y) = u at n1 ⊢
    generalize hw : (T : ℂ) + -(-i * y) = w at n2 ⊢
    have hTu : (T : ℂ) = (u + w) / 2 := by rw [← hu, ← hw]; ring
    rw [hTu]
    push_cast
    field_simp
    ring
  · unfold rungT; ring

/-- **[P4.h13.reg.c.s.b] The bound** `O(η^{−Re ε} (l⁺)^{−Re ε})` of [P4.h13.reg.c.s.d2]. -/
theorem norm_rungT_le {X l η : ℝ} (hX : 0 < X) (hl : 0 < l) (hη : 0 < η) {ε : ℂ} (h0 : ε.re < 0) :
    ‖rungT X ε η l‖ ≤ ‖(Real.pi : ℂ) ^ (1 - ε) * Gamma ε‖ * (Real.exp (Real.pi * |(-ε).im|) * X⁻¹ ^ (-ε.re)) *
      η ^ (-ε.re) * l ^ (-ε.re) := by
  have hs : 0 < -ε.re := by linarith
  have hlX : 0 < l + X := by positivity
  have hr : l / (l + X) ≤ l * X⁻¹ := by
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ hX (by linarith)) hl.le
  have hr1 : l / (l + X) ≤ 1 := (div_le_one hlX).2 (by linarith)
  have hr0 : 0 ≤ l / (l + X) := by positivity
  have n2 : ∀ b, ‖(-(sgI b * ((η * (l / (l + X)) : ℝ) : ℂ))) ^ (-ε)‖ ≤
      Real.exp (Real.pi * |(-ε).im|) * (η ^ (-ε.re) * (l ^ (-ε.re) * X⁻¹ ^ (-ε.re))) := by
    intro b
    have hsg : ‖sgI b‖ = 1 := by cases b <;> simp [sgI]
    refine (norm_cpow_le_exp _ _).trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
    rw [norm_neg, norm_mul, hsg, one_mul, norm_real, Real.norm_of_nonneg (by positivity), neg_re,
      ← Real.mul_rpow hl.le (by positivity), ← Real.mul_rpow hη.le (by positivity)]
    exact Real.rpow_le_rpow (by positivity) (mul_le_mul_of_nonneg_left hr hη.le) hs.le
  have n1 : ‖1 / 2 * ((l / (l + X) : ℝ) : ℂ) ^ 2‖ ≤ 1 / 2 := by
    rw [norm_mul, norm_pow, norm_real, Real.norm_of_nonneg hr0]
    have : (l / (l + X)) ^ 2 ≤ 1 := pow_le_one₀ hr0 hr1
    have h2 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    rw [h2]; linarith
  set E : ℝ := Real.exp (Real.pi * |(-ε).im|) * (η ^ (-ε.re) * (l ^ (-ε.re) * X⁻¹ ^ (-ε.re))) with hE
  have hE0 : 0 ≤ E := by positivity
  unfold rungT
  rw [norm_mul, norm_mul (_ * _) (_ + _)]
  calc _ ≤ ‖(Real.pi : ℂ) ^ (1 - ε) * Gamma ε‖ * (1 / 2 * (E + E)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul n1 ((norm_add_le _ _).trans (add_le_add (n2 true) (n2 false)))
          (norm_nonneg _) (by positivity)) (norm_nonneg _)
    _ = _ := by rw [hE]; ring

/-! ### The form of the nested term -/

variable {nf : ℕ} {Γ : CutGraph nf} {P x qm : ℝ}

/-- **[P4.h13.reg.c.s.d3] The scaleless form with two cut lines**, as [P4.h13.reg.c.v.d4] with the propagators
[P4.h13.reg.c.s.d1]. -/
structure RungForm (t : Term Γ) (k j : Fin Γ.g.loops) (hq hg : Fin Γ.g.nH) (a s : ℤ) (P x qm : ℝ)
    (C : ℂ → ℂ) (dens : LC → ℂ) : Prop where
  two : TwoCutNest t k j hq hg a (-s) s
  loops : Γ.g.loops = 2
  pdf : t.kin.pdf = none
  pct : t.pdfCt = none
  ons : onShellInsertion t = false
  shape : hardShape t.route = .one j (Pi.single j 1)
  q : t.factorTerm.kin.q = ⟨-(x * P), qm, 0⟩
  pre : ∀ (ℓ : LoopMomenta Γ) (ρ η : ℝ) (ε : ℂ), ε ≠ 0 → 0 < η → 0 < s * (ℓ j).1 →
    preIntegrandD t ⟨Pi.single j 1, twoCutMom k j a (-s) s (-(x * P)) ρ ℓ, -ρ ^ 2, true⟩ η (4 - 2 * ε) =
      C ε * dens ⟨s * (ℓ j).1 + x * P, a * (ℓ k).1, (a : ℝ) • (ℓ k).2⟩ *
        rungG (x * P) η (s * (ℓ j).1) (‖(ℓ j).2‖ ^ 2 + ρ ^ 2)

/-- **[P4.h13.reg.c.s.d4]** The `l⁺` integrand of the nested term after the `l_T` integral. -/
noncomputable def rungW (P x qm : ℝ) (C : ℂ → ℂ) (ε : ℂ) (η : ℝ) (D : ℝ → ℂ) (l : ℝ) : ℂ :=
  if 0 < l then loopNorm ε * ((Real.pi / l : ℝ) : ℂ) * ((Real.pi / qm : ℝ) : ℂ) * C ε * D ((l + x * P) / P) *
    rungT (x * P) ε η l else 0

namespace RungForm

variable {t : Term Γ} {k j : Fin Γ.g.loops} {hq hg : Fin Γ.g.nH} {a s : ℤ} {C : ℂ → ℂ} {dens : LC → ℂ}

/-- **[P4.h13.reg.c.s.c1]** The hard loop's value [GE.E29n] of the nested term. -/
theorem hardValueOne_eq (H : RungForm t k j hq hg a s P x qm C dens) (hP : 0 < P) (hx : 0 < x) (hqm : 0 < qm)
    (z : {i // i ≠ j} → LF.Momentum) {η : ℝ} (hη : 0 < η) {ε : ℂ} (hε : ε ≠ 0) (hε1 : ‖ε‖ < 1) :
    hardValueOne radialDimReg t j (Pi.single j 1) z η ε =
      ∫ l, rungW P x qm C ε η (fun ξ => dens ⟨ξ * P, ((a : ℝ) • z ⟨k, H.two.ne⟩).1, ((a : ℝ) • z ⟨k, H.two.ne⟩).2⟩) l := by
  have hwo : ∀ lp v, withHard j z lp v k = z ⟨k, H.two.ne⟩ := fun lp v => by simp [withHard, H.two.ne]
  have hwu : ∀ lp v, withHard j z lp v j = (lp, v) := fun lp v => by simp [withHard]
  have h1 : t.factorTerm.kin.q.minus = qm := congrArg LC.minus H.q
  have h2 : t.factorTerm.kin.q.plus = -(x * P) := congrArg LC.plus H.q
  have hL : 4 * Γ.g.loops = 8 := by rw [H.loops]
  rw [hardValueOne_of_not_hasLT _ _ _ _ _ _ _ (pinPlus_dis _ H.pdf _) H.two.hard H.two.not_hasLT]
  have habs : |((s : ℝ))⁻¹| = 1 := by rcases H.two.hs with e | e <;> rw [e] <;> norm_num
  set D : ℝ → ℂ := fun ξ => dens ⟨ξ * P, ((a : ℝ) • z ⟨k, H.two.ne⟩).1, ((a : ℝ) • z ⟨k, H.two.ne⟩).2⟩ with hD
  have hsub := Measure.integral_comp_mul_left (fun l : ℝ => rungW P x qm C ε η D l) (s : ℝ)
  rw [habs, one_smul] at hsub
  refine Eq.trans (integral_congr_ae (.of_forall fun lp => ?_)) hsub
  dsimp only
  simp only [H.two.termEvalDBlobAt_eq, h1, h2, hL, hwu]
  unfold rungW
  by_cases hl : 0 < s * lp
  · rw [ite_eq_left hl]
    refine Eq.trans (congrArg _ (funext fun v => funext fun ρ => ?_))
      (radialDimReg_rungG (loopNorm ε * ((Real.pi / (s * lp) : ℝ) : ℂ) * ((Real.pi / qm : ℝ) : ℂ) * C ε *
        D ((s * lp + x * P) / P)) (mul_pos hx hP) hl hη hε hε1)
    have hpre := H.pre (withHard j z lp v) ρ η ε hε hη (by rw [hwu]; exact hl)
    rw [hpre, hwo, hwu, hD]
    dsimp only
    rw [div_mul_cancel₀ _ hP.ne', LF.cutFactor, ite_eq_left hl, ite_eq_left hqm, abs_of_pos hqm, mul_one, loopNorm]
    rw [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  · rw [ite_eq_right hl]
    have e : LF.cutFactor (s * lp) = 0 := by unfold LF.cutFactor; exact ite_eq_right hl
    simp only [e, ofReal_zero, mul_zero, zero_mul]
    exact radialDimReg_zero _ _

/-- **[P4.h13.reg.c.s.c2] The limit `η → 0⁺` of the outer integral** is `0` for `Re ε < 0`. -/
theorem tendsto_integral_hardValueOne (H : RungForm t k j hq hg a s P x qm C dens) (hP : 0 < P) (hqm : 0 < qm)
    (hx : 0 < x) {ε : ℂ} (hε : ε.re < 0) (hε1 : ‖ε‖ < 1)
    (HD : RealDens (fun ξ p => dens ⟨ξ * P, p.1, p.2⟩) x) :
    Tendsto (fun η : ℝ => ∫ z, hardValueOne radialDimReg t j (Pi.single j 1) z η ε
        ∂pinMeasure (fun i : {i // i ≠ j} => pinPlus t i.1)) (𝓝[>] 0) (𝓝 0) := by
  have hε0 : ε ≠ 0 := fun e => by simp [e] at hε
  obtain ⟨g₀, hg₀, hgb₀⟩ := HD.dom
  set g : LF.Momentum → ℝ := fun p => |g₀ p| with hgdef
  have hg : Integrable g := hg₀.abs
  have hgb : ∀ ξ ∈ Ioc x 1, ∀ p : LF.Momentum, ‖dens ⟨ξ * P, p.1, p.2⟩‖ ≤ g p :=
    fun ξ hξ p => (hgb₀ ξ hξ p).trans (le_abs_self _)
  have hgn : ∀ p, 0 ≤ g p := fun p => abs_nonneg _
  set σ : ℝ := -ε.re with hσ
  have hσ0 : 0 < σ := by rw [hσ]; linarith
  have hX : 0 < x * P := mul_pos hx hP
  set B0 : ℝ := ‖(Real.pi : ℂ) ^ (1 - ε) * Gamma ε‖ * (Real.exp (Real.pi * |(-ε).im|) * (x * P)⁻¹ ^ σ) with hB0
  have hB00 : 0 ≤ B0 := by positivity
  set B : ℝ := ‖loopNorm ε‖ * Real.pi * (Real.pi / qm) * ‖C ε‖ * B0 with hB
  have hint : IntegrableOn (fun l : ℝ => l ^ (σ - 1)) (Ioo (0 : ℝ) P) :=
    (intervalIntegral.integrableOn_Ioo_rpow_iff hP).2 (by linarith)
  set J : ℝ := ∫ l in Ioo (0 : ℝ) P, l ^ (σ - 1) with hJ
  -- the bound at fixed target momentum
  have hin : ∀ η, 0 < η → ∀ p : LF.Momentum,
      ‖∫ l, rungW P x qm C ε η (fun ξ => dens ⟨ξ * P, p.1, p.2⟩) l‖ ≤ B * η ^ σ * J * g p := by
    intro η hη p
    have hi : Integrable (fun l => B * η ^ σ * g p * (Ioo (0 : ℝ) P).indicator (fun l => l ^ (σ - 1)) l) :=
      ((integrable_indicator_iff measurableSet_Ioo).2 hint).const_mul _
    refine (norm_integral_le_of_norm_le hi (.of_forall fun l => ?_)).trans_eq ?_
    · unfold rungW
      by_cases hl : 0 < l
      · rw [ite_eq_left hl]
        have hξx : x < (l + x * P) / P := by rw [lt_div_iff₀ hP]; linarith
        by_cases hξ : (l + x * P) / P ≤ 1
        · have hlP : l < P := by rw [div_le_one hP] at hξ; linarith
          have hd := hgb _ ⟨hξx, hξ⟩ p
          have hT := norm_rungT_le hX hl hη hε
          rw [indicator_of_mem (show l ∈ Ioo (0 : ℝ) P from ⟨hl, hlP⟩)]
          have hpow : l ^ σ = l ^ (σ - 1) * l := by
            rw [Real.rpow_sub_one hl.ne', div_mul_cancel₀ _ hl.ne']
          have n0 : ‖((Real.pi / l : ℝ) : ℂ)‖ = Real.pi / l := by
            rw [norm_real, Real.norm_of_nonneg (by positivity)]
          have n1 : ‖((Real.pi / qm : ℝ) : ℂ)‖ = Real.pi / qm := by
            rw [norm_real, Real.norm_of_nonneg (by positivity)]
          have hg0 : 0 ≤ g p := (norm_nonneg _).trans hd
          rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, n0, n1]
          refine (mul_le_mul (mul_le_mul_of_nonneg_left hd (by positivity)) hT (norm_nonneg _) (by positivity)).trans_eq ?_
          rw [← hσ, ← hB0, hpow, hB]
          field_simp
        · have hz : dens ⟨(l + x * P) / P * P, p.1, p.2⟩ = 0 := HD.zero _ (not_le.1 hξ) p
          have hg0 := hgn p
          dsimp only
          rw [hz, mul_zero, zero_mul, norm_zero]
          exact mul_nonneg (by positivity) (indicator_nonneg (fun l (hl : l ∈ Ioo (0 : ℝ) P) => Real.rpow_nonneg hl.1.le _) _)
      · rw [ite_eq_right hl, norm_zero, indicator_of_notMem (show l ∉ Ioo (0 : ℝ) P from fun h => hl h.1), mul_zero]
    · rw [integral_const_mul, integral_indicator measurableSet_Ioo, ← hJ]; ring
  have hlim : Tendsto (fun η : ℝ => B * η ^ σ * J * ∫ p, g p) (𝓝[>] 0) (𝓝 0) := by
    have h := ((Real.continuousAt_rpow_const (0 : ℝ) σ (Or.inr hσ0.le)).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))).const_mul B |>.mul_const J |>.mul_const (∫ p, g p)
    simpa [Real.zero_rpow hσ0.ne'] using h
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [self_mem_nhdsWithin] with η hη
  rw [integral_one_loop t H.pdf H.two.ne H.two.all _
    (fun p => ∫ l, rungW P x qm C ε η (fun ξ => dens ⟨ξ * P, ((a : ℝ) • p).1, ((a : ℝ) • p).2⟩) l)
    fun z => H.hardValueOne_eq hP hx hqm z hη hε0 hε1, ← integral_const_mul]
  refine (congrArg norm (integral_sign_smul H.two.ha fun p => ∫ l, rungW P x qm C ε η
    (fun ξ => dens ⟨ξ * P, p.1, p.2⟩) l)).trans_le ?_
  exact norm_integral_le_of_norm_le (hg.const_mul _) (.of_forall fun p => hin η hη p)

/-- **[P4.h13.reg.c.s.c] The bare value [GE.E30] of a term of the form [P4.h13.reg.c.s.d3] is `0`** near `ε = 0`. -/
theorem termEvalDBare_eq_zero (H : RungForm t k j hq hg a s P x qm C dens) (hP : 0 < P) (hqm : 0 < qm) (hx : 0 < x)
    (HD : RealDens (fun ξ p => dens ⟨ξ * P, p.1, p.2⟩) x) : termEvalDBare radialDimReg t =ᶠ[𝓝[≠] 0] fun _ => 0 := by
  have hl : DR.limCont (fun (η : ℝ) (ε : ℂ) => ∫ z, hardValueOne radialDimReg t j (Pi.single j 1) z η ε
      ∂pinMeasure (fun i : {i // i ≠ j} => pinPlus t i.1)) =ᶠ[𝓝[≠] 0] fun _ => 0 := by
    refine DR.limCont_eventuallyEq (MeromorphicAt.const _ _) ?_
    have hb : ∀ᶠ z in 𝓝[{z : ℂ | z.re < 0}] (0 : ℂ), z ∈ Metric.ball (0 : ℂ) 1 :=
      nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 one_pos)
    filter_upwards [hb, self_mem_nhdsWithin] with z hz hre
    exact H.tendsto_integral_hardValueOne hP hqm hx hre (mem_ball_zero_iff.1 hz) HD
  filter_upwards [hl] with ε hε
  unfold termEvalDBare
  rw [H.pct, H.ons, H.shape]
  simp only [Option.isSome_none, Bool.or_self, Bool.false_eq_true, ite_false]
  exact (congrArg _ hε).trans (mul_zero _)

end RungForm

end DISFact.RegionReal
