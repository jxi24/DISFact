import DISFact.Assembly.NonVacuityVertexBoundVirtFix
import DISFact.Assembly.NonVacuityVertexBoundRed

/-!
# [P5.V.1.X10] The virtual vertex cut in closed form on both sides of `Re ε = 0`

Both sides of [P5.V.1.X10.11] times `ε` are holomorphic for `|ε| < 1/8` at each fixed target leg.
-/

namespace DISFact.NonVac

open Complex Set MeasureTheory Filter Topology _root_.DISFact.GE _root_.DISFact.DR _root_.DISFact.RegionReal

set_option maxHeartbeats 3200000

variable {G : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → ℂ} {M L X q : ℝ}

/-- **[P5.V.1.X10.h18]** At a fixed target leg the four families are dominated holomorphic families. -/
theorem dominated_fams_fixed (hG : StruckDens G M L) (hL : 0 ≤ L) (hX : 0 < X) (hq : 0 < q) (A B : ℂ) (Pp Pm : ℝ) (m : LF.Momentum) :
    (∃ b, DR.DominatedHolo (volume.restrict (Ioo (0 : ℝ) 1)) (fun ε y => famJ G A B Pp Pm X q ε m y) b (1 / 8)) ∧
    (∃ b, DR.DominatedHolo (volume.restrict vSq) (fun ε r => famR G A B Pp Pm X q ε m r.1 r.2) b (1 / 8)) ∧
    (∃ b, DR.DominatedHolo (volume.restrict vSq) (fun ε r => famH G A B Pp Pm X q ε m r.1 r.2) b (1 / 8)) ∧
    ∃ b, DR.DominatedHolo (volume.restrict vSq) (fun ε r => famU G A B Pp Pm X q ε m r.1 r.2) b (1 / 8) := by
  obtain ⟨CJ, -, hJ⟩ := famJ_bound hG hL hX hq A B Pp Pm
  obtain ⟨CR, hR⟩ := famR_bound hG hL hX hq A B Pp Pm
  obtain ⟨CH, hH⟩ := famH_bound hG hL hX hq A B Pp Pm
  obtain ⟨CU, hU⟩ := famU_bound hG hL hX hq A B Pp Pm
  have hb : ∀ {ε : ℂ}, ε ∈ Metric.ball (0 : ℂ) (1 / 8) → ‖ε‖ ≤ 1 / 8 := fun h => (mem_ball_zero_iff.1 h).le
  have hh : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by constructor <;> norm_num
  have i1 : IntegrableOn (virtOm (15 / 16)) (Ioo 0 1) := integrable_virtOm (by norm_num)
  have i2 : ∀ C : ℝ, Integrable (fun r : ℝ × ℝ => C * virtWt X q (15 / 16) (m, r)) (volume.restrict vSq) := fun C => by
    have h : Integrable (fun r : ℝ × ℝ => virtOm (15 / 16) r.1 * virtOm (15 / 16) r.2) (volume.restrict vSq) := by
      unfold vSq
      rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
      exact Integrable.mul_prod i1 i1
    exact (h.const_mul (outDom X q (13 / 8) m)).const_mul C
  have hs : ∀ᵐ r ∂(volume.restrict vSq), r ∈ vSq := ae_restrict_mem measurableSet_vSq
  have hs1 : ∀ᵐ y ∂(volume.restrict (Ioo (0 : ℝ) 1)), y ∈ Ioo (0 : ℝ) 1 := ae_restrict_mem measurableSet_Ioo
  have hm := fun ε => measurable_fams hG A B Pp Pm X q ε
  have g1 : Measurable fun r : ℝ × ℝ => (m, r) := measurable_prodMk_left
  refine ⟨⟨_, by norm_num, (i1.const_mul (outDom X q (13 / 8) m)).const_mul CJ, fun ε _ => ?_,
      hs1.mono fun y h => (differentiable_fams hG hX hq A B Pp Pm m h hh).1.differentiableOn, hs1.mono fun y h ε hε => hJ ε (hb hε) m y h⟩,
    ⟨_, by norm_num, i2 CR, fun ε _ => ((hm ε).2.1.comp g1).aestronglyMeasurable,
      hs.mono fun r h => (differentiable_fams hG hX hq A B Pp Pm m h.1 h.2).2.1.differentiableOn,
      hs.mono fun r h ε hε => hR ε (hb hε) (m, r) h.1 h.2⟩,
    ⟨_, by norm_num, i2 CH, fun ε _ => ((hm ε).2.2.1.comp g1).aestronglyMeasurable,
      hs.mono fun r h => (differentiable_fams hG hX hq A B Pp Pm m h.1 h.2).2.2.1.differentiableOn,
      hs.mono fun r h ε hε => hH ε (hb hε) (m, r) h.1 h.2⟩,
    ⟨_, by norm_num, i2 CU, fun ε _ => ((hm ε).2.2.2.comp g1).aestronglyMeasurable,
      hs.mono fun r h => (differentiable_fams hG hX hq A B Pp Pm m h.1 h.2).2.2.2.differentiableOn,
      hs.mono fun r h ε hε => hU ε (hb hε) (m, r) h.1 h.2⟩⟩
  have g2 : Measurable fun y : ℝ => (m, (y, (0 : ℝ))) := by fun_prop
  exact ((hm ε).1.comp g2).aestronglyMeasurable

/-- **[P5.V.1.X10.h19]** The Gamma factors are holomorphic. -/
theorem differentiableAt_vB {ε : ℂ} (h : ‖ε‖ < 1 / 8) :
    DifferentiableAt ℂ vB ε ∧ DifferentiableAt ℂ (fun ε : ℂ => Gamma (1 + ε)) ε := by
  have hr := (abs_le.1 (abs_re_le_norm ε))
  have g : ∀ {s : ℂ}, 0 < s.re → DifferentiableAt ℂ Gamma s := fun {s} hs => differentiableAt_Gamma _ fun n h => by
    rw [h] at hs; simp at hs; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have g1 : DifferentiableAt ℂ (fun ε : ℂ => Gamma (1 - ε)) ε :=
    (g (by simp; linarith)).comp ε (f := fun ε : ℂ => 1 - ε) (by fun_prop)
  have g2 : DifferentiableAt ℂ (fun ε : ℂ => Gamma (2 - 2 * ε)) ε :=
    (g (by simp; linarith)).comp ε (f := fun ε : ℂ => 2 - 2 * ε) (by fun_prop)
  exact ⟨(g1.pow 2).div g2 (Gamma_ne_zero_of_re_pos (by simp; linarith)),
    (g (by simp; linarith)).comp ε (f := fun ε : ℂ => 1 + ε) (by fun_prop)⟩

/-- **[P5.V.1.X10.d16]** The closed form at the target leg `(k⁺, k_T)`, without `Γ(1+ε) B(1-ε, 1-ε)`; `K = k⁺ - X`, `h = k_T²/(2K)`. -/
noncomputable def vE (c : ℂ → ℝ → ℝ → Fin 3 → Fin 3 → ℂ) (n : ℂ → ℝ → ℂ) (w : ℂ → ℝ → ℝ → ℂ × ℂ) (X q : ℝ) (ε : ℂ) (K h : ℝ) : ℂ :=
  vW (c ε K h) (n ε K) (w ε K h) ε (2 * K * h - 2 * (X + K) * (h - q)) (2 * X * q) (2 * K * h) / (2 * K * ((X : ℂ) + K) ^ 2 * ε)

/-- **[P5.V.1.X10.d17] The coefficients of a photon mode** as functions of `ε`, `K⁺`, `K⁻`. -/
structure VMode (A B : ℂ) (Pp Pm X q : ℝ) (c : ℂ → ℝ → ℝ → Fin 3 → Fin 3 → ℂ) (n : ℂ → ℝ → ℂ) (w : ℂ → ℝ → ℝ → ℂ × ℂ) : Prop where
  num : ∀ ε K h, X + K ≠ 0 → VNum A B Pp Pm ε X q K h (c ε K h) (n ε K) (w ε K h)
  dc : ∀ K h i j, Differentiable ℂ fun ε => c ε K h i j
  dn : ∀ K, Differentiable ℂ fun ε => n ε K
  dw : ∀ K h, Differentiable ℂ (fun ε => (w ε K h).1) ∧ Differentiable ℂ fun ε => (w ε K h).2

variable {A B : ℂ} {Pp Pm : ℝ} {c : ℂ → ℝ → ℝ → Fin 3 → Fin 3 → ℂ} {n : ℂ → ℝ → ℂ} {w : ℂ → ℝ → ℝ → ℂ × ℂ}

/-- **[P5.V.1.X10.12] The four families at a fixed target leg for `0 < |ε| < 1/8`.** -/
theorem fams_all (hG : StruckDens G M L) (hL : 0 ≤ L) (hV : VMode A B Pp Pm X q c n w) {K : ℝ} {kT : EuclideanSpace ℝ (Fin 2)}
    (H : VirtSupp X q (X + K) (‖kT‖ ^ 2)) {ε : ℂ} (h0 : ε ≠ 0) (h1 : ‖ε‖ < 1 / 8) :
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
  have hκ0 : 0 < 2 * K * h - 2 * (X + K) * (h - q) := lt_of_lt_of_le (by positivity) hκ
  have hQ : 0 < 2 * X * q := by positivity
  obtain ⟨⟨bJ, dJ⟩, ⟨bR, dR⟩, ⟨bH, dH⟩, ⟨bU, dU⟩⟩ := dominated_fams_fixed hG hL hX hq A B Pp Pm (X + K, kT)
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
    rw [el z z0, er z z0, fams_left H hh (hV.num z K h hp) z1 z2 (dR.integrable (mem_ball_zero_iff.2 z1)), hκe]
    unfold vE
    field_simp
  have := key (mem_ball_zero_iff.2 h1)
  rw [el ε h0, er ε h0] at this
  exact mul_left_cancel₀ h0 this

/-- **[P5.V.1.X10.h20]** Linearity of the integral for the combination of the four families. -/
theorem integral_four {α : Type*} [MeasurableSpace α] {μ : Measure α} {j r h u : α → ℂ} (ij : Integrable j μ) (ir : Integrable r μ)
    (ih : Integrable h μ) (iu : Integrable u μ) {a b d : ℂ} :
    ∫ x, (a * (b * j x + r x + h x) + d * u x) ∂μ = a * (b * (∫ x, j x ∂μ) + (∫ x, r x ∂μ) + ∫ x, h x ∂μ) + d * ∫ x, u x ∂μ := by
  have i1 : Integrable (fun x => b * j x + r x) μ := (ij.const_mul b).add ir
  have i2 : Integrable (fun x => b * j x + r x + h x) μ := i1.add ih
  rw [integral_add (i2.const_mul a) (iu.const_mul d), integral_const_mul, integral_const_mul, integral_add i1 ih,
    integral_add (ij.const_mul b) ir, integral_const_mul]

/-- **[P5.V.1.X10.13] The virtual cut as one integral over the target leg,** for `0 < |ε| < 1/8`. -/
theorem virtPol_closed (hG : StruckDens G M L) (hL : 0 ≤ L) (hX : 0 < X) (hq : 0 < q) (hV : VMode A B Pp Pm X q c n w) {ε : ℂ}
    (h0 : ε ≠ 0) (h1 : ‖ε‖ < 1 / 8) :
    Integrable (fun m : LF.Momentum => vDens G X q m * (Gamma (1 + ε) * vB ε * vE c n w X q ε (m.1 - X) (‖m.2‖ ^ 2 / (2 * (m.1 - X))))) ∧
    virtPol G A B Pp Pm X q ε =
      ∫ m : LF.Momentum, vDens G X q m * (Gamma (1 + ε) * vB ε * vE c n w X q ε (m.1 - X) (‖m.2‖ ^ 2 / (2 * (m.1 - X)))) := by
  have hb : ε ∈ Metric.ball (0 : ℂ) (1 / 8) := mem_ball_zero_iff.2 h1
  obtain ⟨⟨bJ, dJ⟩, ⟨bR, dR⟩, ⟨bH, dH⟩, ⟨bU, dU⟩⟩ := dominated_fams hG hL hX hq A B Pp Pm
  have hsq : (volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioo (0 : ℝ) 1)) = volume.restrict vSq := by
    unfold vSq; rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
  have e3 : virtMu3 = (volume : Measure LF.Momentum).prod (volume.restrict vSq) := by unfold virtMu3; rw [hsq]
  have iJ := dJ.integrable hb
  have iR := dR.integrable hb
  have iH := dH.integrable hb
  have iU := dU.integrable hb
  rw [e3] at iR iH iU
  unfold virtMu2 at iJ
  have pt : ∀ m : LF.Momentum, Gamma (1 + ε) * (-(1 / ε) * (∫ y in Ioo (0 : ℝ) 1, famJ G A B Pp Pm X q ε m y) +
        (∫ r in vSq, famR G A B Pp Pm X q ε m r.1 r.2) + ∫ r in vSq, famH G A B Pp Pm X q ε m r.1 r.2) +
      Gamma ε * ∫ r in vSq, famU G A B Pp Pm X q ε m r.1 r.2 =
      vDens G X q m * (Gamma (1 + ε) * vB ε * vE c n w X q ε (m.1 - X) (‖m.2‖ ^ 2 / (2 * (m.1 - X)))) := fun m => by
    rcases vDens_supp hG hX hq m with ⟨h, -, -⟩ | ⟨hd, -⟩
    · obtain ⟨p, kT⟩ := m
      obtain ⟨K, hK⟩ : ∃ K, K = p - X := ⟨_, rfl⟩
      obtain rfl : p = X + K := by rw [hK]; ring
      have := fams_all hG hL hV h h0 h1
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

end DISFact.NonVac
