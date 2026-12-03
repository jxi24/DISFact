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

end LF

end DISFact
