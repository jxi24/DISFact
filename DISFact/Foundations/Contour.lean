import Mathlib

/-!
# Chapter 1 — Foundations: the rectangle detour of the B15 (b′) contour deformation

Decision of the project lead, 2026-12-03 (`NOTES/blockers.md` B15, option (b′), REVISIT): near a
non-pinch ring zero the integrand of [G.35] is evaluated on a contour deformed in the internal
loop's transverse variable `u = |l_T − c|²`, on the side fixed by the Feynman `i0`. After the
`l⁻` residue a ring zero is a factor `1/(u − m − i0)` with `m > 0` (`NOTES/report-agent-G-O1.md`
§2). The pole `m + i0` lies above the real axis, so the contour is moved **below** it, along the
three lower sides of the rectangle `[a, b] × [−h, 0]` with `a < m < b`.

[LF.24] (the Cauchy lemma of the decision) shows that the real-contour integral at `i0 = η` tends,
as `η → 0⁺`, to the integral along the detour [LF.22]. The proof uses Mathlib's Cauchy theorem for
rectangles at each `η > 0` ([LF.23]; the pole `m + iη` lies outside the rectangle), then dominated
convergence on the three sides ([LF.22a]), whose denominators stay at distance at least `h`,
`b − m`, `m − a` from `0`.
-/

namespace DISFact

namespace LF

open Complex Filter Topology MeasureTheory Set intervalIntegral

/-- **[LF.22] Rectangle detour integral** of `F` from `a` to `b`, below the real axis: down from
`a` to `a − ih`, along `Im = −h` to `b − ih`, and up to `b`. -/
noncomputable def rectDetour (F : ℂ → ℂ) (a b h : ℝ) : ℂ :=
  (∫ x in a..b, F (x + (-h : ℝ) * I)) + I * (∫ y in (-h)..0, F (b + y * I)) -
    I * ∫ y in (-h)..0, F (a + y * I)

/-- **[LF.22a] Dominated convergence for a shifted denominator.** If `φ, ψ` are continuous on
`[α, β]` and `‖ψ(s) − iη‖ ≥ δ > 0` for all `η ≥ 0`, then
`∫_α^β φ/(ψ − iη) → ∫_α^β φ/ψ` as `η → 0⁺`. -/
theorem tendsto_intervalIntegral_div_sub {α β δ : ℝ} (hδ : 0 < δ) {φ ψ : ℝ → ℂ}
    (hφ : ContinuousOn φ (uIcc α β)) (hψ : ContinuousOn ψ (uIcc α β))
    (hlow : ∀ s ∈ uIcc α β, ∀ η : ℝ, 0 ≤ η → δ ≤ ‖ψ s - η * I‖) :
    Tendsto (fun η : ℝ => ∫ s in α..β, φ s / (ψ s - η * I)) (𝓝[>] 0)
      (𝓝 (∫ s in α..β, φ s / ψ s)) := by
  obtain ⟨C, hC⟩ := isCompact_uIcc.exists_bound_of_continuousOn hφ
  have hne : ∀ s ∈ uIcc α β, ∀ η : ℝ, 0 ≤ η → ψ s - η * I ≠ 0 := fun s hs η hη h => by
    have := hlow s hs η hη
    rw [h, norm_zero] at this
    linarith
  have hcont : ∀ η : ℝ, 0 ≤ η → ContinuousOn (fun s => φ s / (ψ s - η * I)) (uIcc α β) :=
    fun η hη => hφ.div (hψ.sub continuousOn_const) fun s hs => hne s hs η hη
  have hpos : ∀ᶠ η : ℝ in 𝓝[>] 0, 0 ≤ η :=
    eventually_nhdsWithin_of_forall fun η hη => le_of_lt hη
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => C / δ) ?_ ?_
    intervalIntegrable_const ?_
  · filter_upwards [hpos] with η hη
    exact ((hcont η hη).mono uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc
  · filter_upwards [hpos] with η hη
    refine ae_of_all _ fun s hs => ?_
    have hs' : s ∈ uIcc α β := uIoc_subset_uIcc hs
    rw [norm_div]
    have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC s hs')
    exact div_le_div₀ hC0 (hC s hs') hδ (hlow s hs' η hη)
  · refine ae_of_all _ fun s hs => ?_
    have hs' : s ∈ uIcc α β := uIoc_subset_uIcc hs
    have h0 : ψ s - ((0 : ℝ) : ℂ) * I ≠ 0 := hne s hs' 0 le_rfl
    have hden : Tendsto (fun η : ℝ => ψ s - η * I) (𝓝 0) (𝓝 (ψ s - ((0 : ℝ) : ℂ) * I)) :=
      ((continuous_const.sub (continuous_ofReal.mul continuous_const)).tendsto 0)
    have h1 : Tendsto (fun η : ℝ => φ s / (ψ s - η * I)) (𝓝 0)
        (𝓝 (φ s / (ψ s - ((0 : ℝ) : ℂ) * I))) :=
      (tendsto_const_nhds (x := φ s)).div hden h0
    have h2 : φ s / (ψ s - ((0 : ℝ) : ℂ) * I) = φ s / ψ s := by simp
    rw [h2] at h1
    exact h1.mono_left nhdsWithin_le_nhds

/-- **[LF.23] Cauchy's theorem for the detour at fixed `η > 0`.** If `g` is continuous on the
closed rectangle `[a, b] × [−h, 0]` and holomorphic inside, the pole `m + iη` of
`g(z)/(z − m − iη)` lies above the rectangle, so the real-axis integral equals the detour
integral [LF.22]. -/
theorem integral_eq_rectDetour {g : ℂ → ℂ} {a b h m η : ℝ} (hab : a ≤ b) (hh : 0 ≤ h)
    (hη : 0 < η) (hc : ContinuousOn g (uIcc a b ×ℂ uIcc (-h) 0))
    (hd : DifferentiableOn ℂ g (Ioo a b ×ℂ Ioo (-h) 0)) :
    ∫ x in a..b, g x / (x - m - η * I) = rectDetour (fun z => g z / (z - m - η * I)) a b h := by
  set F : ℂ → ℂ := fun z => g z / (z - m - η * I) with hF
  have him : ∀ z : ℂ, z.im ≤ 0 → z - m - η * I ≠ 0 := by
    intro z hz h0
    have := congrArg Complex.im h0
    simp at this
    linarith
  have hFc : ContinuousOn F (uIcc a b ×ℂ uIcc (-h) 0) :=
    hc.div ((continuousOn_id.sub continuousOn_const).sub continuousOn_const) fun z hz =>
      him z (by
        have := (mem_reProdIm.mp hz).2
        rw [uIcc_of_le (by linarith)] at this
        exact this.2)
  have hFd : DifferentiableOn ℂ F (Ioo a b ×ℂ Ioo (-h) 0) :=
    hd.div ((differentiableOn_id.sub_const _).sub_const _) fun z hz =>
      him z (mem_reProdIm.mp hz).2.2.le
  have key := Complex.integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn F
    ⟨a, -h⟩ ⟨b, 0⟩ hFc (by
      simpa [min_eq_left hab, max_eq_right hab, min_eq_left (neg_nonpos.mpr hh),
        max_eq_right (neg_nonpos.mpr hh)] using hFd)
  simp only [smul_eq_mul] at key
  have h0 : (∫ x in a..b, F (x + ((0 : ℝ) : ℂ) * I)) = ∫ x in a..b, g x / (x - m - η * I) := by
    simp [hF]
  rw [h0] at key
  unfold rectDetour
  linear_combination -key

/-- **[LF.24] Cauchy lemma of B15 (b′)** (decision of the project lead, 2026-12-03). Let
`a < m < b`, `h > 0`, and `g` continuous on `[a, b] × [−h, 0]` and holomorphic inside. Then the
real-contour integral with `i0 = η` tends, as `η → 0⁺`, to the integral along the detour below
the ring zero `u = m`:
`∫_a^b g(u)/(u − m − iη) du → ∫_detour g(z)/(z − m) dz`. -/
theorem tendsto_integral_rectDetour {g : ℂ → ℂ} {a b h m : ℝ} (ham : a < m) (hmb : m < b)
    (hh : 0 < h) (hc : ContinuousOn g (uIcc a b ×ℂ uIcc (-h) 0))
    (hd : DifferentiableOn ℂ g (Ioo a b ×ℂ Ioo (-h) 0)) :
    Tendsto (fun η : ℝ => ∫ x in a..b, g x / (x - m - η * I)) (𝓝[>] 0)
      (𝓝 (rectDetour (fun z => g z / (z - m)) a b h)) := by
  have hab : a ≤ b := by linarith
  have hmapB : MapsTo (fun x : ℝ => (x : ℂ) + ((-h : ℝ) : ℂ) * I) (uIcc a b)
      (uIcc a b ×ℂ uIcc (-h) 0) := fun x hx => by
    rw [mem_reProdIm]
    simp only [add_re, ofReal_re, mul_re, ofReal_im, I_re, I_im, mul_zero, mul_one, sub_zero,
      add_im, zero_add, add_zero]
    exact ⟨by simpa using hx, by simp⟩
  have hmapV : ∀ c ∈ uIcc a b, MapsTo (fun y : ℝ => (c : ℂ) + (y : ℂ) * I) (uIcc (-h) 0)
      (uIcc a b ×ℂ uIcc (-h) 0) := fun c hc y hy => by
    rw [mem_reProdIm]
    simp only [add_re, ofReal_re, mul_re, ofReal_im, I_re, I_im, mul_zero, mul_one, sub_zero,
      add_im, zero_add, add_zero]
    exact ⟨hc, by simpa using hy⟩
  have hcontAff1 : Continuous fun x : ℝ => (x : ℂ) + ((-h : ℝ) : ℂ) * I :=
    continuous_ofReal.add continuous_const
  have hcontAff2 : ∀ c : ℝ, Continuous fun y : ℝ => (c : ℂ) + (y : ℂ) * I := fun c =>
    continuous_const.add (continuous_ofReal.mul continuous_const)
  -- bottom side
  have hB := tendsto_intervalIntegral_div_sub (α := a) (β := b) (δ := h) hh
    (φ := fun x => g ((x : ℂ) + ((-h : ℝ) : ℂ) * I))
    (ψ := fun x => (x : ℂ) + ((-h : ℝ) : ℂ) * I - m)
    (hc.comp hcontAff1.continuousOn hmapB)
    ((hcontAff1.sub continuous_const).continuousOn) (fun x _ η hη => by
      refine le_trans ?_ (abs_im_le_norm _)
      simp only [sub_im, add_im, ofReal_im, mul_im, ofReal_re, I_re, I_im, mul_zero, mul_one,
        zero_add, sub_zero, add_zero]
      rw [abs_of_nonpos (by linarith)]
      linarith)
  -- vertical sides
  have hV : ∀ c ∈ uIcc a b, 0 < |c - m| →
      Tendsto (fun η : ℝ => ∫ y in (-h)..0, g ((c : ℂ) + (y : ℂ) * I) /
        ((c : ℂ) + (y : ℂ) * I - m - η * I)) (𝓝[>] 0)
        (𝓝 (∫ y in (-h)..0, g ((c : ℂ) + (y : ℂ) * I) / ((c : ℂ) + (y : ℂ) * I - m))) :=
    fun c hcmem hcpos => tendsto_intervalIntegral_div_sub (δ := |c - m|) hcpos
      (hc.comp (hcontAff2 c).continuousOn (hmapV c hcmem))
      (((hcontAff2 c).sub continuous_const).continuousOn) (fun y _ η _ => by
        refine le_trans ?_ (abs_re_le_norm _)
        simp)
  have hR := hV b right_mem_uIcc (abs_pos.mpr (by linarith))
  have hL := hV a left_mem_uIcc (abs_pos.mpr (by linarith))
  have hlim := (hB.add (hR.const_mul I)).sub (hL.const_mul I)
  refine Tendsto.congr' ?_ hlim
  filter_upwards [self_mem_nhdsWithin] with η hη
  rw [integral_eq_rectDetour hab hh.le hη hc hd]
  rfl

/-- **[LF.25] The detour as a function of a real variable.** For `u ∈ [a, b]` (split in thirds of
length `τ = (b − a)/3`) the point moves down from `a` to `a − ih`, across to `b − ih`, and up to
`b`, linearly in `u`; outside `[a, b]` it is `u` itself. -/
noncomputable def detourPoint (a b h u : ℝ) : ℂ :=
  if u ≤ a then u
  else if u ≤ a + (b - a) / 3 then
    (a : ℂ) + ((-(h / ((b - a) / 3))) * u + h * a / ((b - a) / 3) : ℝ) * I
  else if u ≤ a + 2 * ((b - a) / 3) then
    ((3 * u - 2 * a - 3 * ((b - a) / 3) : ℝ) : ℂ) + ((-h : ℝ) : ℂ) * I
  else if u ≤ b then
    (b : ℂ) + ((h / ((b - a) / 3)) * u - h * b / ((b - a) / 3) : ℝ) * I
  else u

/-- **[LF.25a] Jacobian** `dz/du` of the detour [LF.25] (piecewise constant; `1` outside `[a, b]`). -/
noncomputable def detourJac (a b h u : ℝ) : ℂ :=
  if u ≤ a then 1
  else if u ≤ a + (b - a) / 3 then ((-(h / ((b - a) / 3)) : ℝ) : ℂ) * I
  else if u ≤ a + 2 * ((b - a) / 3) then 3
  else if u ≤ b then ((h / ((b - a) / 3) : ℝ) : ℂ) * I
  else 1

/-- **[LF.25d] Points of the detour:** the closed rectangle `[a, b] × [−h, 0]` without the open top
edge, i.e. the points with `Im < 0` or `Re ∈ {a, b}`. The integrand `g(z)/(z − m)` is continuous
there when `a < m < b`. -/
def detourSet (a b h : ℝ) : Set ℂ :=
  (uIcc a b ×ℂ uIcc (-h) 0) ∩ {z | z.im < 0 ∨ z.re = a ∨ z.re = b}

/-- **[LF.25b] Affine substitution:** `∫_α^β F(cu + d) c du = ∫_{cα+d}^{cβ+d} F`. -/
theorem integral_comp_affine_mul (F : ℝ → ℂ) {c : ℝ} (hc : c ≠ 0) (d α β : ℝ) :
    ∫ u in α..β, F (c * u + d) * (c : ℂ) = ∫ y in (c * α + d)..(c * β + d), F y := by
  rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_comp_mul_add F hc d,
    Complex.real_smul, mul_comm, ← mul_assoc, ofReal_inv, mul_inv_cancel₀ (ofReal_ne_zero.mpr hc),
    one_mul]

/-- **[LF.25c] Real-variable form of the detour integral** (B15 (b′): the deformed integrand,
Jacobian included, is a function of the real variable `u`). For `a < b`, `h > 0` and `F`
continuous on the detour [LF.25d],
`∫_a^b F(z(u)) z′(u) du = rectDetour F a b h` with `z` [LF.25] and `z′` [LF.25a]. -/
theorem integral_detourPoint {F : ℂ → ℂ} {a b h : ℝ} (hab : a < b) (hh : 0 < h)
    (hF : ContinuousOn F (detourSet a b h)) :
    ∫ u in a..b, F (detourPoint a b h u) * detourJac a b h u = rectDetour F a b h := by
  set τ := (b - a) / 3 with hτ
  have hτpos : 0 < τ := by rw [hτ]; linarith
  have hbτ : b = a + 3 * τ := by rw [hτ]; ring
  have hm : ∀ y ∈ uIcc (-h) 0, ∀ c ∈ uIcc a b, (c : ℂ) + (y : ℂ) * I ∈ uIcc a b ×ℂ uIcc (-h) 0 :=
    fun y hy c hc => by
      rw [mem_reProdIm]
      constructor
      · simpa using hc
      · simpa using hy
  -- the three branches as functions of `u`
  set G1 : ℝ → ℂ := fun u => F ((a : ℂ) + ((-(h / τ)) * u + h * a / τ : ℝ) * I) *
    (((-(h / τ)) : ℝ) * I) with hG1
  set G2 : ℝ → ℂ := fun u => F (((3 * u - 2 * a - 3 * τ : ℝ) : ℂ) + ((-h : ℝ) : ℂ) * I) * 3
    with hG2
  set G3 : ℝ → ℂ := fun u => F ((b : ℂ) + ((h / τ) * u - h * b / τ : ℝ) * I) *
    (((h / τ) : ℝ) * I) with hG3
  set G : ℝ → ℂ := fun u => F (detourPoint a b h u) * detourJac a b h u with hG
  have e1 : EqOn G G1 (uIoc a (a + τ)) := fun u hu => by
    rw [uIoc_of_le (by linarith)] at hu
    simp only [hG, hG1, detourPoint, detourJac, ← hτ, not_le.mpr hu.1, hu.2, ↓reduceIte]
  have e2 : EqOn G G2 (uIoc (a + τ) (a + 2 * τ)) := fun u hu => by
    rw [uIoc_of_le (by linarith)] at hu
    have h1 : ¬ u ≤ a := by linarith [hu.1]
    simp only [hG, hG2, detourPoint, detourJac, ← hτ, h1, not_le.mpr hu.1, hu.2, ↓reduceIte]
  have e3 : EqOn G G3 (uIoc (a + 2 * τ) b) := fun u hu => by
    rw [uIoc_of_le (by linarith)] at hu
    have h1 : ¬ u ≤ a := by linarith [hu.1]
    have h2 : ¬ u ≤ a + τ := by linarith [hu.1]
    simp only [hG, hG3, detourPoint, detourJac, ← hτ, h1, h2, not_le.mpr hu.1, hu.2, ↓reduceIte]
  -- continuity of the branches
  have c1 : ContinuousOn G1 (uIcc a (a + τ)) := by
    refine ContinuousOn.mul ?_ continuousOn_const
    refine hF.comp (Continuous.continuousOn (by fun_prop)) fun u hu => ?_
    rw [uIcc_of_le (by linarith)] at hu
    refine ⟨hm _ ?_ a left_mem_uIcc, Or.inr (Or.inl (by simp))⟩
    rw [uIcc_of_le (by linarith)]
    have e : -(h / τ) * u + h * a / τ = -h * ((u - a) / τ) := by field_simp; ring
    rw [e]
    have h0 : 0 ≤ (u - a) / τ := div_nonneg (by linarith [hu.1]) hτpos.le
    have h1 : (u - a) / τ ≤ 1 := (div_le_one hτpos).mpr (by linarith [hu.2])
    constructor <;> nlinarith
  have c2 : ContinuousOn G2 (uIcc (a + τ) (a + 2 * τ)) := by
    refine ContinuousOn.mul ?_ continuousOn_const
    refine hF.comp (Continuous.continuousOn (by fun_prop)) fun u hu => ?_
    rw [uIcc_of_le (by linarith)] at hu
    refine ⟨hm _ left_mem_uIcc _ ?_, Or.inl (by simp; linarith)⟩
    rw [uIcc_of_le hab.le]
    constructor <;> linarith [hu.1, hu.2]
  have c3 : ContinuousOn G3 (uIcc (a + 2 * τ) b) := by
    refine ContinuousOn.mul ?_ continuousOn_const
    refine hF.comp (Continuous.continuousOn (by fun_prop)) fun u hu => ?_
    rw [uIcc_of_le (by linarith)] at hu
    refine ⟨hm _ ?_ b right_mem_uIcc, Or.inr (Or.inr (by simp))⟩
    rw [uIcc_of_le (by linarith)]
    have e : h / τ * u - h * b / τ = -h * ((b - u) / τ) := by field_simp; ring
    rw [e]
    have h0 : 0 ≤ (b - u) / τ := div_nonneg (by linarith [hu.2]) hτpos.le
    have h1 : (b - u) / τ ≤ 1 := (div_le_one hτpos).mpr (by linarith [hu.1])
    constructor <;> nlinarith
  have i1 : IntervalIntegrable G volume a (a + τ) :=
    (c1.intervalIntegrable).congr (fun u hu => (e1 hu).symm)
  have i2 : IntervalIntegrable G volume (a + τ) (a + 2 * τ) :=
    (c2.intervalIntegrable).congr (fun u hu => (e2 hu).symm)
  have i3 : IntervalIntegrable G volume (a + 2 * τ) b :=
    (c3.intervalIntegrable).congr (fun u hu => (e3 hu).symm)
  rw [← intervalIntegral.integral_add_adjacent_intervals (i1.trans i2) i3,
    ← intervalIntegral.integral_add_adjacent_intervals i1 i2,
    intervalIntegral.integral_congr_ae (ae_of_all _ fun u hu => e1 hu),
    intervalIntegral.integral_congr_ae (ae_of_all _ fun u hu => e2 hu),
    intervalIntegral.integral_congr_ae (ae_of_all _ fun u hu => e3 hu)]
  -- the three substitutions
  have hc1 : -(h / τ) ≠ 0 := neg_ne_zero.mpr (div_ne_zero hh.ne' hτpos.ne')
  have hc3 : h / τ ≠ 0 := div_ne_zero hh.ne' hτpos.ne'
  have s1 : ∫ u in a..(a + τ), G1 u = -I * ∫ y in (-h)..0, F (a + y * I) := by
    have := integral_comp_affine_mul (fun y : ℝ => F ((a : ℂ) + (y : ℂ) * I)) hc1 (h * a / τ)
      a (a + τ)
    have ea : -(h / τ) * a + h * a / τ = 0 := by ring
    have eb : -(h / τ) * (a + τ) + h * a / τ = -h := by field_simp; ring
    rw [ea, eb] at this
    rw [intervalIntegral.integral_symm 0 (-h), ← this, neg_mul_neg,
      ← intervalIntegral.integral_const_mul]
    simp only [hG1]
    congr 1
    ext u
    push_cast
    ring
  have s2 : ∫ u in (a + τ)..(a + 2 * τ), G2 u = ∫ x in a..b, F (x + ((-h : ℝ) : ℂ) * I) := by
    have := integral_comp_affine_mul (fun x : ℝ => F ((x : ℂ) + ((-h : ℝ) : ℂ) * I))
      (three_ne_zero) (-2 * a - 3 * τ) (a + τ) (a + 2 * τ)
    have ea : (3 : ℝ) * (a + τ) + (-2 * a - 3 * τ) = a := by ring
    have eb : (3 : ℝ) * (a + 2 * τ) + (-2 * a - 3 * τ) = b := by rw [hbτ]; ring
    rw [ea, eb] at this
    rw [← this]
    simp only [hG2]
    congr 1
    ext u
    push_cast
    ring_nf
  have s3 : ∫ u in (a + 2 * τ)..b, G3 u = I * ∫ y in (-h)..0, F (b + y * I) := by
    have := integral_comp_affine_mul (fun y : ℝ => F ((b : ℂ) + (y : ℂ) * I)) hc3 (-(h * b / τ))
      (a + 2 * τ) b
    have ea : h / τ * (a + 2 * τ) + -(h * b / τ) = -h := by rw [hbτ]; field_simp; ring
    have eb : h / τ * b + -(h * b / τ) = 0 := by ring
    rw [ea, eb] at this
    rw [← this]
    simp only [hG3]
    rw [← intervalIntegral.integral_const_mul]
    congr 1
    ext u
    push_cast
    ring_nf
  rw [s1, s2, s3, rectDetour]
  ring

/-- **[LF.26] B15 (b′) in real variables.** Under the hypotheses of [LF.24], the real-contour
integral at `i0 = η` tends, as `η → 0⁺`, to the integral over the real variable `u ∈ [a, b]` of
the deformed integrand `g(z(u))/(z(u) − m)` times the Jacobian `z′(u)` ([LF.25], [LF.25a]). This
is the form used by `disIntegrand` [G.35]: a function of real variables. -/
theorem tendsto_integral_detourPoint {g : ℂ → ℂ} {a b h m : ℝ} (ham : a < m) (hmb : m < b)
    (hh : 0 < h) (hc : ContinuousOn g (uIcc a b ×ℂ uIcc (-h) 0))
    (hd : DifferentiableOn ℂ g (Ioo a b ×ℂ Ioo (-h) 0)) :
    Tendsto (fun η : ℝ => ∫ x in a..b, g x / (x - m - η * I)) (𝓝[>] 0)
      (𝓝 (∫ u in a..b, g (detourPoint a b h u) / (detourPoint a b h u - m) *
        detourJac a b h u)) := by
  have hF : ContinuousOn (fun z => g z / (z - m)) (detourSet a b h) := by
    refine (hc.mono inter_subset_left).div (continuousOn_id.sub continuousOn_const) ?_
    rintro z ⟨-, hz⟩ h0
    have hzm : z = m := sub_eq_zero.mp h0
    rcases hz with hz | hz | hz
    · rw [hzm] at hz; simp at hz
    · rw [hzm] at hz; simp at hz; linarith
    · rw [hzm] at hz; simp at hz; linarith
  rw [integral_detourPoint (by linarith) hh hF]
  exact tendsto_integral_rectDetour ham hmb hh hc hd

end LF

end DISFact
