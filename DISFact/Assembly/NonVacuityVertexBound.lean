import DISFact.Assembly.NonVacuityVertexLimit
import Mathlib.Analysis.Complex.AbsMax

/-!
# [P5.V.1.X9] A bound at `ε = 0` from bounds at `ε ≠ 0`

A function that is holomorphic near `0` and small like `Q^{-p}` on every line `Re ε = -δ` is small like `Q^{-p/2}` at `ε = 0`, if
it grows at most like a fixed power of `Q` away from `0`. So no finite part of a pole has to be computed.
-/

namespace DISFact.NonVac

open Complex Filter Set Topology

/-- **[P5.V.1.X9.h1]** The exponent of the barrier on the two parts of the boundary of the half disc. -/
theorem barrier_re {b r : ℝ} (hb : 0 ≤ b) (w : ℂ) :
    ((2 * b * r : ℝ) * w - (b : ℂ) * w ^ 2).re = 2 * b * r * w.re - b * w.re ^ 2 + b * w.im ^ 2 ∧
      (0 ≤ w.re → ‖w‖ = r → b * r ^ 2 ≤ ((2 * b * r : ℝ) * w - (b : ℂ) * w ^ 2).re) := by
  have h1 : ((2 * b * r : ℝ) * w - (b : ℂ) * w ^ 2).re = 2 * b * r * w.re - b * w.re ^ 2 + b * w.im ^ 2 := by
    rw [sub_re, re_ofReal_mul, re_ofReal_mul, pow_two w, mul_re]; ring
  refine ⟨h1, fun h0 hr => ?_⟩
  have h2 : r ^ 2 = w.re ^ 2 + w.im ^ 2 := by rw [← hr, Complex.sq_norm, normSq_apply]; ring
  have h3 : w.re ≤ r := hr ▸ re_le_norm w
  rw [h1]
  nlinarith [mul_nonneg hb (mul_nonneg h0 (sub_nonneg.2 h3))]

/-- **[P5.V.1.X9.h2] Maximum principle on a half disc.** `g` is holomorphic on `|ε| < R`, at most `c q^{-p}` on `Re ε = -δ` and at
most `c q^M` on the arc `|ε + δ| = r`. Then `|g(0)| ≤ c q^{-p + 2 (M + p) δ / r}`. -/
theorem half_disc_bound {g : ℂ → ℂ} {R r δ q c M p : ℝ} (hg : DifferentiableOn ℂ g (Metric.ball 0 R)) (hδ : 0 < δ) (hδr : δ < r)
    (hR : r + δ < R) (hq : 1 ≤ q) (hM : 0 ≤ M + p) (hc : 0 ≤ c)
    (h1 : ∀ ε : ℂ, ε.re = -δ → ‖ε + δ‖ ≤ r → ‖g ε‖ ≤ c * q ^ (-p))
    (h2 : ∀ ε : ℂ, -δ ≤ ε.re → ‖ε + δ‖ = r → ‖g ε‖ ≤ c * q ^ M) :
    ‖g 0‖ ≤ c * q ^ (-p + 2 * (M + p) * δ / r) := by
  have hr : 0 < r := hδ.trans hδr
  have hq0 : 0 < q := one_pos.trans_le hq
  have hl : 0 ≤ Real.log q := Real.log_nonneg hq
  obtain ⟨b, hb⟩ : ∃ b, b = (M + p) / r ^ 2 := ⟨_, rfl⟩
  have hb0 : 0 ≤ b := by rw [hb]; positivity
  have hbr : b * r ^ 2 = M + p := by rw [hb]; field_simp
  let φ : ℂ → ℂ := fun ε => (2 * b * r : ℝ) * (ε + δ) - (b : ℂ) * (ε + δ) ^ 2
  let F : ℂ → ℂ := fun ε => g ε * exp (-((Real.log q : ℂ) * φ ε))
  have hF : ∀ ε, ‖F ε‖ = ‖g ε‖ * q ^ (-(φ ε).re) := fun ε => by
    simp only [F]
    rw [norm_mul, norm_exp, neg_re, re_ofReal_mul, Real.rpow_def_of_pos hq0, mul_neg]
  let U : Set ℂ := Metric.ball (-δ : ℂ) r ∩ {z : ℂ | -δ < z.re}
  have hopen : IsOpen U := Metric.isOpen_ball.inter (isOpen_lt continuous_const continuous_re)
  have hclos : closure U ⊆ Metric.closedBall (-δ : ℂ) r ∩ {z : ℂ | -δ ≤ z.re} :=
    closure_minimal (inter_subset_inter Metric.ball_subset_closedBall fun z hz => show -δ ≤ z.re from le_of_lt hz)
      (Metric.isClosed_closedBall.inter (isClosed_le continuous_const continuous_re))
  have hsub : closure U ⊆ Metric.ball 0 R := fun z hz => by
    have h := (hclos hz).1
    rw [mem_closedBall_iff_norm] at h
    rw [mem_ball_zero_iff]
    calc ‖z‖ = ‖(z - -δ) - δ‖ := by congr 1; ring
      _ ≤ ‖z - -δ‖ + ‖(δ : ℂ)‖ := norm_sub_le _ _
      _ < R := by rw [norm_real, Real.norm_of_nonneg hδ.le]; linarith
  have hd : DiffContOnCl ℂ F U := by
    refine DifferentiableOn.diffContOnCl fun z hz => ?_
    have hz' : DifferentiableAt ℂ g z := (hg z (hsub hz)).differentiableAt (Metric.isOpen_ball.mem_nhds (hsub hz))
    exact (hz'.mul (by simp only [φ]; fun_prop)).differentiableWithinAt
  have hbd : ∀ z ∈ frontier U, ‖F z‖ ≤ c * q ^ (-p) := by
    intro z hz
    have hzc := hclos (frontier_subset_closure hz)
    have hn : ‖z + δ‖ ≤ r := by have h := hzc.1; rwa [mem_closedBall_iff_norm, sub_neg_eq_add] at h
    have hre : (z + δ).re = z.re + δ := by simp
    have hre0 : 0 ≤ (z + δ).re := by rw [hre]; linarith [show -δ ≤ z.re from hzc.2]
    obtain ⟨b1, b2⟩ := barrier_re (r := r) hb0 (z + δ)
    rw [hF]
    by_cases ha : ‖z + δ‖ = r
    · have h3 := b2 hre0 ha
      calc _ ≤ c * q ^ M * q ^ (-(M + p)) := mul_le_mul (h2 z hzc.2 ha)
            (Real.rpow_le_rpow_of_exponent_le hq (neg_le_neg (hbr ▸ h3))) (Real.rpow_nonneg hq0.le _) (by positivity)
        _ = c * q ^ (-p) := by rw [mul_assoc, ← Real.rpow_add hq0]; congr 2; ring
    · have he : z.re = -δ := by
        by_contra hne
        refine hz.2 (hopen.interior_eq.symm ▸ ⟨?_, lt_of_le_of_ne hzc.2 (Ne.symm hne)⟩)
        rw [mem_ball_iff_norm, sub_neg_eq_add]
        exact lt_of_le_of_ne hn ha
      have h0 : 0 ≤ (φ z).re := by
        change 0 ≤ ((2 * b * r : ℝ) * (z + δ) - (b : ℂ) * (z + δ) ^ 2).re
        rw [b1, hre, he]
        have := mul_nonneg hb0 (sq_nonneg (z + δ).im)
        simpa using this
      calc _ ≤ c * q ^ (-p) * 1 := mul_le_mul (h1 z he hn)
            (Real.rpow_le_one_of_one_le_of_nonpos hq (neg_nonpos.2 h0)) (Real.rpow_nonneg hq0.le _) (by positivity)
        _ = _ := mul_one _
  have h0U : (0 : ℂ) ∈ closure U := subset_closure ⟨by
    rw [mem_ball_iff_norm, sub_neg_eq_add, zero_add, norm_real, Real.norm_of_nonneg hδ.le]; exact hδr, by simpa using hδ⟩
  have hbU : Bornology.IsBounded U := Metric.isBounded_ball.subset inter_subset_left
  have key := norm_le_of_forall_mem_frontier_norm_le hbU hd hbd h0U
  rw [hF] at key
  have hφ : (φ 0).re ≤ 2 * (M + p) * δ / r := by
    have h3 := (barrier_re (r := r) hb0 (0 + δ)).1
    change ((2 * b * r : ℝ) * (0 + δ : ℂ) - (b : ℂ) * (0 + δ) ^ 2).re ≤ _
    rw [h3, zero_add, ofReal_re, ofReal_im, ← hbr]
    have h4 : 2 * (b * r ^ 2) * δ / r = 2 * b * r * δ := by field_simp
    rw [h4]
    nlinarith [mul_nonneg hb0 (sq_nonneg δ)]
  calc ‖g 0‖ = ‖g 0‖ * q ^ (-(φ 0).re) * q ^ (φ 0).re := by rw [mul_assoc, ← Real.rpow_add hq0, neg_add_cancel, Real.rpow_zero, mul_one]
    _ ≤ c * q ^ (-p) * q ^ (2 * (M + p) * δ / r) := mul_le_mul key (Real.rpow_le_rpow_of_exponent_le hq hφ)
        (Real.rpow_nonneg hq0.le _) (by positivity)
    _ = _ := by rw [mul_assoc, ← Real.rpow_add hq0]

/-- **[P5.V.1.X9.11] A bound at `ε = 0` from bounds at `ε ≠ 0`.** The family `f Q` is holomorphic on `|ε| < R`. For `δ ≤ |ε| ≤ r` it is
at most `C_δ Q^M` with one `M`, and on `Re ε = -δ`, `|ε| ≤ r` at most `C_δ Q^{-p}` with one `p > 0`. Then `f Q 0 = O(Q^{-p/2})`. -/
theorem zero_bound_of_lines {f : ℝ → ℂ → ℂ} {R r M p : ℝ} (hr : 0 < r) (hrR : r < R) (hp : 0 < p)
    (hf : ∀ᶠ Q in atTop, DifferentiableOn ℂ (f Q) (Metric.ball 0 R))
    (hM : ∀ δ > 0, ∃ C : ℝ, ∀ᶠ Q in atTop, ∀ ε : ℂ, δ ≤ ‖ε‖ → ‖ε‖ ≤ r → ‖f Q ε‖ ≤ C * Q ^ M)
    (hl : ∀ δ > 0, ∃ C : ℝ, ∀ᶠ Q in atTop, ∀ ε : ℂ, ε.re = -δ → ‖ε‖ ≤ r → ‖f Q ε‖ ≤ C * Q ^ (-p)) :
    ∃ C : ℝ, ∀ᶠ Q in atTop, ‖f Q 0‖ ≤ C * Q ^ (-(p / 2)) := by
  obtain ⟨m, hm⟩ : ∃ m, m = max M 0 := ⟨_, rfl⟩
  have hm0 : 0 ≤ m := hm ▸ le_max_right _ _
  have hMm : M ≤ m := hm ▸ le_max_left _ _
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = min (r / 4) (p * r / (8 * (m + p))) := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by rw [hδ]; positivity
  have hδ1 : δ ≤ r / 4 := hδ ▸ min_le_left _ _
  have hδ2 : 2 * (m + p) * δ / (r / 2) ≤ p / 2 := by
    have h : δ ≤ p * r / (8 * (m + p)) := hδ ▸ min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  obtain ⟨C1, h1⟩ := hM δ hδ0
  obtain ⟨C2, h2⟩ := hl δ hδ0
  refine ⟨max (max C1 C2) 0, ?_⟩
  filter_upwards [hf, h1, h2, eventually_ge_atTop 1] with Q q0 q1 q2 q3
  have hQ0 : 0 < Q := one_pos.trans_le q3
  have hc : 0 ≤ max (max C1 C2) 0 := le_max_right _ _
  have hn : ∀ ε : ℂ, ‖ε + δ‖ ≤ r / 2 → ‖ε‖ ≤ r := fun ε h => by
    calc ‖ε‖ = ‖(ε + δ) - δ‖ := by congr 1; ring
      _ ≤ ‖ε + δ‖ + ‖(δ : ℂ)‖ := norm_sub_le _ _
      _ ≤ r := by rw [norm_real, Real.norm_of_nonneg hδ0.le]; linarith
  refine (half_disc_bound (r := r / 2) (δ := δ) (M := m) (p := p) q0 hδ0 (by linarith) (by linarith) q3 (by positivity) hc
    (fun ε he h => (q2 ε he (hn ε h)).trans ?_) (fun ε _ h => (q1 ε ?_ (hn ε h.le)).trans ?_)).trans ?_
  · exact mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_left _ _)) (Real.rpow_nonneg hQ0.le _)
  · have h3 : ‖ε + δ‖ ≤ ‖ε‖ + ‖(δ : ℂ)‖ := norm_add_le _ _
    rw [h, norm_real, Real.norm_of_nonneg hδ0.le] at h3
    linarith
  · exact mul_le_mul ((le_max_left _ _).trans (le_max_left _ _)) (Real.rpow_le_rpow_of_exponent_le q3 hMm) (Real.rpow_nonneg hQ0.le _) hc
  · exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le q3 (by linarith)) hc

end DISFact.NonVac
