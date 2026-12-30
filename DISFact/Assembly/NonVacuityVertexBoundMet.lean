import DISFact.Assembly.NonVacuityVertexBoundRot

/-!
# [P5.V.1.X9] The metric mode of the real vertex cut with one angle

With `K = K⁺`, `M = K⁻`, `s = K² = 2KM - k_T²`, the propagator `S² = -c₀ + ρ t` and the component `(k-l)⁻` are linear on the unit
sphere. After a rotation the integral over `(y, θ)` is an integral over `t = 1 - 2y`, where `S²` depends only on `s`, `k²`, `Q²`.
-/

namespace DISFact.NonVac

open Complex Filter Set Topology MeasureTheory

/-- **[P5.V.1.X9.d16]** The mean of `-S²` over the directions of the gluon. -/
def metC (x q K M : ℝ) : ℝ := 2 * x * q + K * q - x * M

/-- **[P5.V.1.X9.d17]** The amplitude of `S²` over the directions of the gluon. -/
noncomputable def metR (x q K M s : ℝ) : ℝ := Real.sqrt ((x * M - q * K) ^ 2 + 2 * x * q * s)

/-- **[P5.V.1.X9.d18]** The coefficient of `t` in `(k-l)⁻`. -/
noncomputable def metL (x q K M s : ℝ) : ℝ := (M * (x * M - q * K) + q * s) / (2 * metR x q K M s)

/-- **[P5.V.1.X9.d19]** The metric integrand after the rotation, at `t = 1 - 2y`. -/
noncomputable def metG (x q : ℝ) (A ε : ℂ) (K M s t : ℝ) : ℂ :=
  A * (1 - ε) * (ε * ((s / 2 * (M / 2 + metL x q K M s * t - q) + M * (metR x q K M s * t - metC x q K M + 2 * x * q) / 2 : ℝ) : ℂ) -
    (2 + ε) * (((s / 2 - K * q + x * M) * (M / 2 + metL x q K M s * t) : ℝ) : ℂ)) * ((metR x q K M s * t - metC x q K M : ℝ) : ℂ)⁻¹

/-- **[P5.V.1.X9.h13] Kinematics:** `c₀² - ρ² = -k² Q²`, with `k² = 2 k⁺ k⁻ - k_T²` and `Q² = 2xq`. -/
theorem vmet_kin {x q K M s : ℝ} (h0 : 0 ≤ (x * M - q * K) ^ 2 + 2 * x * q * s) :
    metC x q K M ^ 2 - metR x q K M s ^ 2 = (2 * K * q + 2 * x * q - 2 * x * M - s) * (2 * x * q) := by
  unfold metC metR
  rw [Real.sq_sqrt h0]
  ring

/-- **[P5.V.1.X9.h14]** `S²` is negative for every direction, if `k⁻ < 0`. -/
theorem vmet_neg {x q K M s t : ℝ} (hx : 0 < x) (hK : 0 < K) (hM : 0 < M) (hMq : M < q) (hs : 0 ≤ s) (hsM : s ≤ 2 * K * M)
    (ht : t ∈ Icc (-1 : ℝ) 1) : metR x q K M s < metC x q K M ∧ metR x q K M s * t - metC x q K M ≤ metR x q K M s - metC x q K M := by
  have hq : 0 < q := hM.trans hMq
  have h0 : 0 ≤ (x * M - q * K) ^ 2 + 2 * x * q * s := by positivity
  have hr : 0 ≤ metR x q K M s := Real.sqrt_nonneg _
  have hc : 0 < metC x q K M := by unfold metC; nlinarith [mul_pos hx (sub_pos.2 hMq), mul_pos hx hq, mul_pos hK hq]
  have hk := vmet_kin h0
  have hp : 0 < (2 * K * q + 2 * x * q - 2 * x * M - s) * (2 * x * q) := by
    refine mul_pos ?_ (by positivity)
    nlinarith [mul_pos hx (sub_pos.2 hMq), mul_pos hK (sub_pos.2 hMq)]
  refine ⟨lt_of_pow_lt_pow_left₀ 2 hc.le (by linarith), ?_⟩
  nlinarith [ht.2]

/-- **[P5.V.1.X9.25] The kinematic point in the rotated directions.** `c`, `s'` are the cosine and sine of the rotation, `a = 1 - 2y`,
`b = 2√(y(1-y)) cos θ`. -/
theorem vmet_point {x q : ℝ} {p : LF.Momentum} (hK : 0 < p.1 - x) {y σ : ℝ} (hσ : 0 ≤ σ) (θ : ℝ)
    (hR : 0 < metR x q (p.1 - x) (polU x q p σ + q) (2 * (p.1 - x) * σ)) :
    let K := p.1 - x
    let M := polU x q p σ + q
    let s := 2 * K * σ
    let c := (-(K * q) + x * (‖p.2‖ ^ 2 - s) / (2 * K)) / metR x q K M s
    let s' := x * ‖p.2‖ * Real.sqrt s / K / metR x q K M s
    let a := 1 - 2 * y
    let b := 2 * Real.sqrt (y * (1 - y)) * Real.cos θ
    c ^ 2 + s' ^ 2 = 1 ∧ realS x q (polPt x p y σ θ) = metR x q K M s * (c * a - s' * b) - metC x q K M ∧
      (polPt x p y σ θ).2.1 = M / 2 + metL x q K M s * (c * a - s' * b) +
        ((‖p.2‖ ^ 2 - s) * s' - 2 * ‖p.2‖ * Real.sqrt s * c) / (4 * K) * (s' * a + c * b) := by
  intro K M s c s' a b
  have hK' : 0 < K := hK
  have hs : 0 ≤ s := by positivity
  obtain ⟨w, hw⟩ : ∃ w, w = Real.sqrt s := ⟨_, rfl⟩
  have hw2 : w ^ 2 = s := by rw [hw, Real.sq_sqrt hs]
  obtain ⟨m, hm⟩ : ∃ m, m = ‖p.2‖ := ⟨_, rfl⟩
  have hM : 2 * K * M = s + m ^ 2 := by
    have : M = (s + m ^ 2) / (2 * K) := by rw [hm]; change polU x q p σ + q = _; unfold polU; rw [sub_add_cancel]
    rw [this]; field_simp
  obtain ⟨r, hr⟩ : ∃ r, r = metR x q K M s := ⟨_, rfl⟩
  have hr0 : 0 < r := by rw [hr]; exact hR
  have e1 : (x * M - q * K) ^ 2 + 2 * x * q * s = (-(K * q) + x * (m ^ 2 - s) / (2 * K)) ^ 2 + (x * m * w / K) ^ 2 := by
    have hMe : M = (s + m ^ 2) / (2 * K) := by field_simp; linarith
    rw [hMe, ← hw2]
    field_simp
    ring
  have hr2 : r ^ 2 = (-(K * q) + x * (m ^ 2 - s) / (2 * K)) ^ 2 + (x * m * w / K) ^ 2 := by
    rw [hr]; unfold metR; rw [Real.sq_sqrt (by rw [e1]; positivity), e1]
  have hc : c = (-(K * q) + x * (m ^ 2 - s) / (2 * K)) / r := by rw [hr, hm]
  have hs' : s' = x * m * w / K / r := by rw [hr, hm, hw]
  have h1 : c ^ 2 + s' ^ 2 = 1 := by
    rw [hc, hs', div_pow, div_pow, ← add_div, ← hr2, div_self (by positivity)]
  have hcm : (polPt x p y σ θ).2.1 = M / 2 + (a * (m ^ 2 - s) - 2 * m * w * b) / (4 * K) := by
    have h : (polPt x p y σ θ).2.1 = ((1 - y) * m ^ 2 - 2 * Real.sqrt (y * (1 - y)) * m * (w * Real.cos θ) + y * s) / (2 * K) := by
      rw [hm, hw]; rfl
    have hMe : M = (s + m ^ 2) / (2 * K) := by field_simp; linarith
    rw [h, hMe]
    simp only [a, b]
    field_simp
    ring
  have hrc : r * c = -(K * q) + x * (m ^ 2 - s) / (2 * K) := by rw [hc]; field_simp
  have hrs : r * s' = x * m * w / K := by rw [hs']; field_simp
  have hMe : M = (s + m ^ 2) / (2 * K) := by field_simp; linarith
  rw [← hm, ← hw]
  refine ⟨h1, ?_, ?_⟩
  · have h : realS x q (polPt x p y σ θ) = -2 * (x * (q - (polPt x p y σ θ).2.1) + (1 - y) * K * q) := rfl
    have h2 : metR x q K M s * (c * a - s' * b) = r * c * a - r * s' * b := by rw [← hr]; ring
    rw [h, h2, hrc, hrs, hcm]
    unfold metC
    simp only [a]
    field_simp
    ring
  · have hL : metL x q K M s = ((m ^ 2 - s) * c + 2 * m * w * s') / (4 * K) := by
      unfold metL
      rw [← hr, hc, hs', hMe, ← hw2]
      field_simp
      ring
    rw [hcm, hL]
    have h3 : (a * (m ^ 2 - s) - 2 * m * w * b) = (a * (m ^ 2 - s) - 2 * m * w * b) * (c ^ 2 + s' ^ 2) := by rw [h1, mul_one]
    rw [h3]
    field_simp
    ring

/-- **[P5.V.1.X9.26]** The metric numerators [P5.V.1.X7.d13] in terms of `S²` and `(k-l)⁻`. -/
theorem vmet_num {x q : ℝ} (Pp Pm : ℝ) (A ε : ℂ) (p : LF.Momentum) (y σ θ : ℝ) :
    let K := p.1 - x
    let M := polU x q p σ + q
    let s := 2 * K * σ
    let v := (polPt x p y σ θ).2.1
    realNum Pp Pm x q A 0 ε (polPt x p y σ θ) =
      A * (1 - ε) * (ε * ((s / 2 * (v - q) + M * (realS x q (polPt x p y σ θ) + 2 * x * q) / 2 : ℝ) : ℂ) -
        (2 + ε) * (((s / 2 - K * q + x * M) * v : ℝ) : ℂ)) := by
  intro K M s v
  have h4 : (polPt x p y σ θ).2.2.2.1 = M := by
    change (s + ‖p.2‖ ^ 2) / (2 * K) = polU x q p σ + q
    unfold polU; rw [sub_add_cancel]
  have h5 : (polPt x p y σ θ).2.2.2.2 = s := rfl
  have h3 : (polPt x p y σ θ).2.2.1 = K := rfl
  have hD : lkD x q (polPt x p y σ θ).1 (polPt x p y σ θ).2.1 = (realS x q (polPt x p y σ θ) + 2 * x * q) / 2 := by
    unfold realS lkS lkD; ring
  unfold realNum
  simp only [Fin.sum_univ_six, realCoef, realN, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [hD, h3, h4, h5]
  push_cast
  ring

/-- **[P5.V.1.X9.27] The metric mode of the real cut with one angle:** at fixed `k` and `K² > 0`, the integral over `(y, θ)`. -/
theorem vmet_angle {x q : ℝ} (Pp Pm : ℝ) (A : ℂ) {ε : ℂ} (hε : ε.re < 1 / 2) (hx : 0 < x) {p : LF.Momentum} (hK : 0 < p.1 - x) {σ : ℝ}
    (hσ : 0 < σ) (hu : polU x q p σ < 0) :
    ∫ y in Ioo (0 : ℝ) 1, ∫ θ in Ioo (0 : ℝ) Real.pi, ((4 * (y * (1 - y)) : ℝ) : ℂ) ^ (-ε) * ((Real.sin θ : ℝ) : ℂ) ^ (-2 * ε) *
        ((realS x q (polPt x p y σ θ) : ℂ)⁻¹ * realNum Pp Pm x q A 0 ε (polPt x p y σ θ)) =
      sinInt ε * ∫ y in Ioo (0 : ℝ) 1, ((4 * (y * (1 - y)) : ℝ) : ℂ) ^ (-ε) *
        metG x q A ε (p.1 - x) (polU x q p σ + q) (2 * (p.1 - x) * σ) (1 - 2 * y) := by
  obtain ⟨K, hKe⟩ : ∃ K, K = p.1 - x := ⟨_, rfl⟩
  obtain ⟨M, hMe⟩ : ∃ M, M = polU x q p σ + q := ⟨_, rfl⟩
  obtain ⟨s, hse⟩ : ∃ s, s = 2 * (p.1 - x) * σ := ⟨_, rfl⟩
  have hs : 0 < s := by rw [hse]; positivity
  have hK0 : 0 < K := hKe ▸ hK
  have hMs : M = (s + ‖p.2‖ ^ 2) / (2 * K) := by rw [hMe, hse, hKe]; unfold polU; rw [sub_add_cancel]
  have hM : 0 < M := by rw [hMs]; positivity
  have hMq : M < q := by rw [hMe]; linarith
  have hq : 0 < q := hM.trans hMq
  have hsM : s ≤ 2 * K * M := by rw [hMs]; field_simp; linarith [sq_nonneg ‖p.2‖]
  have hR : 0 < metR x q K M s := Real.sqrt_pos.2 (by positivity)
  have hR' := hR
  rw [hKe, hMe, hse] at hR'
  obtain ⟨c, hc⟩ : ∃ c, c = (-(K * q) + x * (‖p.2‖ ^ 2 - s) / (2 * K)) / metR x q K M s := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d, d = x * ‖p.2‖ * Real.sqrt s / K / metR x q K M s := ⟨_, rfl⟩
  obtain ⟨l, hl⟩ : ∃ l, l = ((‖p.2‖ ^ 2 - s) * d - 2 * ‖p.2‖ * Real.sqrt s * c) / (4 * K) := ⟨_, rfl⟩
  have key : ∀ y θ : ℝ, c ^ 2 + d ^ 2 = 1 ∧ realS x q (polPt x p y σ θ) =
      metR x q K M s * (c * (1 - 2 * y) - d * (2 * Real.sqrt (y * (1 - y)) * Real.cos θ)) - metC x q K M ∧
      (polPt x p y σ θ).2.1 = M / 2 + metL x q K M s * (c * (1 - 2 * y) - d * (2 * Real.sqrt (y * (1 - y)) * Real.cos θ)) +
        l * (d * (1 - 2 * y) + c * (2 * Real.sqrt (y * (1 - y)) * Real.cos θ)) := fun y θ => by
    have h := vmet_point hK (y := y) hσ.le θ hR'
    dsimp only at h
    rw [← hKe] at h
    rw [show 2 * K * σ = s by rw [hse, hKe], ← hMe, ← hc, ← hd, ← hl] at h
    exact h
  have hne : ∀ t ∈ Icc (-1 : ℝ) 1, metR x q K M s * t - metC x q K M ≠ 0 := fun t ht => by
    obtain ⟨n1, n2⟩ := vmet_neg hx hK0 hM hMq hs.le hsM ht
    exact (by linarith : metR x q K M s * t - metC x q K M < 0).ne
  let g₁ : ℝ → ℂ := fun t => A * (1 - ε) * ((ε * (s / 2 : ℝ) - (2 + ε) * (s / 2 - K * q + x * M : ℝ)) * (l : ℂ)) *
    ((metR x q K M s * t - metC x q K M : ℝ) : ℂ)⁻¹
  have hinv : ContinuousOn (fun t : ℝ => ((metR x q K M s * t - metC x q K M : ℝ) : ℂ)⁻¹) (Icc (-1) 1) :=
    ContinuousOn.inv₀ (by fun_prop) fun t ht => ofReal_ne_zero.2 (hne t ht)
  have c0 : ContinuousOn (metG x q A ε K M s) (Icc (-1) 1) := by
    unfold metG
    exact (by fun_prop : Continuous fun t : ℝ => A * (1 - ε) * (ε * ((s / 2 * (M / 2 + metL x q K M s * t - q) +
      M * (metR x q K M s * t - metC x q K M + 2 * x * q) / 2 : ℝ) : ℂ) - (2 + ε) * (((s / 2 - K * q + x * M) *
        (M / 2 + metL x q K M s * t) : ℝ) : ℂ))).continuousOn.mul hinv
  have c1 : ContinuousOn g₁ (Icc (-1) 1) := continuousOn_const.mul hinv
  obtain ⟨C0, hC0⟩ := isCompact_Icc.exists_bound_of_continuousOn c0
  obtain ⟨C1, hC1⟩ := isCompact_Icc.exists_bound_of_continuousOn c1
  have m0 : Measurable (metG x q A ε K M s) := by unfold metG; fun_prop
  have m1 : Measurable g₁ := by simp only [g₁]; fun_prop
  have h := integral_one_angle hε (key 0 0).1 m0 m1 (C := max C0 C1) (fun a ha => (hC0 a ha).trans (le_max_left _ _))
    fun a ha => (hC1 a ha).trans (le_max_right _ _)
  rw [← hKe, ← hMe, show 2 * K * σ = s by rw [hse, hKe], ← h]
  refine integral_congr_ae (Eventually.of_forall fun y => integral_congr_ae (Eventually.of_forall fun θ => ?_))
  beta_reduce
  congr 1
  have hn := vmet_num (x := x) (q := q) Pp Pm A ε p y σ θ
  dsimp only at hn
  rw [← hKe] at hn
  rw [show 2 * K * σ = s by rw [hse, hKe], ← hMe, (key y θ).2.1, (key y θ).2.2] at hn
  rw [hn, (key y θ).2.1]
  simp only [metG, g₁]
  push_cast
  ring

end DISFact.NonVac
