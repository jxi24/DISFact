import DISFact.Assembly.UVCatEarsHolderDecay

/-!
# [R.15a.3.E.h2y18] One and two simple `k⁻` poles against a Hölder function (N1c-η, rungs e2, e3)

At `ξ = 1` the `l⁻` value of the N1 vertex loop, as a function of `w = k⁻`, is a quadratic
polynomial over one factor `w − a + iηc`, or over two such factors with `c, d > 0` and `a ≠ b`
(B103). For `S` with [R.15a.3.E.h2y17f] and `N > 3` this file gives the `η → 0⁺` limit (also with
`η`-dependent coefficients) and the Hölder dependence on the pole and on the coefficients.
-/

namespace DISFact.CauchyHolder

open Complex Filter Topology MeasureTheory

/-- **[R.15a.3.E.h2y18a] One-pole integral** `∫ S(w)/(w − a + iη) dw`. -/
noncomputable def polePart (S : ℝ → ℂ) (a η : ℝ) : ℂ := ∫ w : ℝ, ((w : ℂ) - a + η * I)⁻¹ * S w

/-- **[R.15a.3.E.h2y18b]** Translation to [R.15a.3.E.h2y15a]. -/
theorem polePart_eq (S : ℝ → ℂ) (a η : ℝ) : polePart S a η = cauchyInt (fun w => S (a + w)) η := by
  rw [polePart, cauchyInt, ← integral_add_left_eq_self _ a]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  simp only [ofReal_add, add_sub_cancel_left]

/-- **[R.15a.3.E.h2y18c]** The shifted kernel does not vanish for `η ≠ 0`. -/
theorem shift_ne_zero {η : ℝ} (hη : η ≠ 0) (a w : ℝ) : (w : ℂ) - a + η * I ≠ 0 := by
  have := kernel_ne_zero hη (w - a)
  rwa [ofReal_sub] at this

/-- **[R.15a.3.E.h2y18d]** Integrability of the one-pole integrand. -/
theorem integrable_pole {S : ℝ → ℂ} (hS : Integrable S) {η : ℝ} (hη : η ≠ 0) (a : ℝ) :
    Integrable fun w : ℝ => ((w : ℂ) - a + η * I)⁻¹ * S w := by
  have h := (integrable_kernel_mul (hS.comp_add_left a) hη).comp_sub_right a
  refine h.congr (Eventually.of_forall fun w => ?_)
  simp only [ofReal_sub, add_sub_cancel]

/-- **[R.15a.3.E.h2y18e] Moment functions** `w^i S(w)`, `i ≤ 2`, are Hölder with decay `N − 2`. -/
theorem HolderDecay.pow_mul {S : ℝ → ℂ} {K α N : ℝ} (h : HolderDecay S K α N) (hα : 0 < α)
    (hα1 : α ≤ 1) (i : Fin 3) :
    HolderDecay (fun w => (w : ℂ) ^ (i : ℕ) * S w) (4 * K) α (N - 2) := by
  have hK := h.nonneg
  have up : ∀ {T : ℝ → ℂ} {L : ℝ}, L ≤ 4 * K → HolderDecay T L α (N - 2) →
      HolderDecay T (4 * K) α (N - 2) := fun hL hT =>
    ⟨fun w => (hT.size w).trans (mul_le_mul_of_nonneg_right hL (wt_nonneg _ _)), fun w v hv =>
      (hT.hold w v hv).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hL
        (Real.rpow_nonneg (abs_nonneg _) _)) (add_nonneg (wt_nonneg _ _) (wt_nonneg _ _)))⟩
  have h1 := h.id_mul hα hα1
  have h2 := h1.id_mul hα hα1
  rw [show N - 1 - 1 = N - 2 by ring] at h2
  fin_cases i
  · simpa using up (by linarith) (h.mono (by linarith : N - 2 ≤ N))
  · simpa using up (by linarith) (h1.mono (by linarith : N - 2 ≤ N - 1))
  · refine up (by linarith) (?_ : HolderDecay _ (2 * (2 * K)) α (N - 2))
    convert h2 using 1
    funext w
    simp only
    ring

/-- **[R.15a.3.E.h2y18f] Quadratic numerator over one pole.** -/
noncomputable def quadPole (S : ℝ → ℂ) (c : Fin 3 → ℂ) (a η : ℝ) : ℂ :=
  ∫ w : ℝ, ((w : ℂ) - a + η * I)⁻¹ * ((∑ i, c i * (w : ℂ) ^ (i : ℕ)) * S w)

section

variable {S : ℝ → ℂ} {K α N : ℝ}

/-- **[R.15a.3.E.h2y18g]** Linear in the coefficients. -/
theorem quadPole_eq (h : HolderDecay S K α N) (hα : 0 < α) (hα1 : α ≤ 1) (hN : 3 < N)
    (c : Fin 3 → ℂ) (a : ℝ) {η : ℝ} (hη : η ≠ 0) :
    quadPole S c a η = ∑ i, c i * polePart (fun w => (w : ℂ) ^ (i : ℕ) * S w) a η := by
  have hi : ∀ i : Fin 3, Integrable fun w : ℝ =>
      c i * (((w : ℂ) - a + η * I)⁻¹ * ((w : ℂ) ^ (i : ℕ) * S w)) := fun i =>
    (integrable_pole ((h.pow_mul hα hα1 i).integrable hα (by linarith)) hη a).const_mul _
  simp only [polePart, ← integral_const_mul]
  rw [quadPole, ← integral_finsetSum _ fun i _ => hi i]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  simp only [Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- **[R.15a.3.E.h2y18h] Limit value** of the one-pole integral. -/
noncomputable def quadLim (S : ℝ → ℂ) (c : Fin 3 → ℂ) (a : ℝ) : ℂ :=
  ∑ i, c i * cauchyLim fun w => ((a + w : ℝ) : ℂ) ^ (i : ℕ) * S (a + w)

/-- **[R.15a.3.E.h2y18i] `η → 0⁺` with one pole:** the width is `ηk`, `k > 0`, and the coefficients
may depend on `η`. -/
theorem tendsto_quadPole (h : HolderDecay S K α N) (hα : 0 < α) (hα1 : α ≤ 1) (hN : 3 < N)
    {c : ℝ → Fin 3 → ℂ} {c₀ : Fin 3 → ℂ} (hc : ∀ i, Tendsto (fun η => c η i) (𝓝[>] 0) (𝓝 (c₀ i)))
    (a : ℝ) {k : ℝ} (hk : 0 < k) :
    Tendsto (fun η => quadPole S (c η) a (η * k)) (𝓝[>] 0) (𝓝 (quadLim S c₀ a)) := by
  have hpos : ∀ᶠ η : ℝ in 𝓝[>] 0, 0 < η := self_mem_nhdsWithin
  have hs : Tendsto (fun η : ℝ => η * k) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, hpos.mono fun η hη => mul_pos hη hk⟩
    have := (continuous_mul_const k).tendsto 0
    rw [zero_mul] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine Tendsto.congr' (hpos.mono fun η hη =>
    (quadPole_eq h hα hα1 hN (c η) a (mul_pos hη hk).ne').symm) ?_
  refine tendsto_finsetSum _ fun i _ => (hc i).mul ?_
  simp only [polePart_eq]
  exact ((h.pow_mul hα hα1 i).tendsto_cauchyInt hα (by linarith) a).comp hs

/-- **[R.15a.3.E.h2y18j] Constant** of the estimates h2y18k. -/
noncomputable def poleConst (α N : ℝ) : ℝ :=
  4 * ((2 * holderConst α + Real.pi + ∫ w, wt (N - 2) w) +
    (2 + 2 * ∫ w, wt (N - 2) w) * (2 * holderConst (α / 2) + Real.pi + 1))

/-- **[R.15a.3.E.h2y18k] Dependence on the pole and on the coefficients, uniform in `η > 0`:**
Lipschitz in the coefficients, Hölder of exponent `α/2` in the pole. -/
theorem norm_quadPole_sub_le (h : HolderDecay S K α N) (hα : 0 < α) (hα1 : α ≤ 1) (hN : 3 < N)
    (c c' : Fin 3 → ℂ) {a a' : ℝ} (haa : |a - a'| ≤ 1) {η : ℝ} (hη : 0 < η) :
    ‖quadPole S c a η - quadPole S c' a' η‖ ≤
      K * poleConst α N * ∑ i, (‖c i - c' i‖ + ‖c' i‖ * |a - a'| ^ (α / 2)) := by
  have hN' : 1 < N - 2 := by linarith
  have hI : 0 ≤ ∫ w, wt (N - 2) w := integral_nonneg (wt_nonneg _)
  have hh := holderConst_nonneg α
  have hh2 := holderConst_nonneg (α / 2)
  have hK := h.nonneg
  have hp := Real.pi_pos
  set A := 2 * holderConst α + Real.pi + ∫ w, wt (N - 2) w with hA
  set B := (2 + 2 * ∫ w, wt (N - 2) w) * (2 * holderConst (α / 2) + Real.pi + 1) with hB
  have hA0 : 0 ≤ A := by positivity
  have hB0 : 0 ≤ B := by positivity
  have hC : poleConst α N = 4 * (A + B) := rfl
  rw [quadPole_eq h hα hα1 hN c a hη.ne', quadPole_eq h hα hα1 hN c' a' hη.ne',
    ← Finset.sum_sub_distrib, Finset.mul_sum, hC]
  refine norm_sum_le_of_le _ fun i _ => ?_
  have hi := h.pow_mul hα hα1 i
  have b1 := hi.norm_cauchyInt_le hα hN' a hη
  have b2 := hi.norm_cauchyInt_sub_le hα hN' haa hη
  rw [← polePart_eq (fun w => (w : ℂ) ^ (i : ℕ) * S w)] at b1
  rw [← polePart_eq (fun w => (w : ℂ) ^ (i : ℕ) * S w),
    ← polePart_eq (fun w => (w : ℂ) ^ (i : ℕ) * S w)] at b2
  set X := polePart (fun w => (w : ℂ) ^ (i : ℕ) * S w) a η
  set Y := polePart (fun w => (w : ℂ) ^ (i : ℕ) * S w) a' η
  set D := |a - a'| ^ (α / 2)
  have hD : 0 ≤ D := Real.rpow_nonneg (abs_nonneg _) _
  have e : c i * X - c' i * Y = (c i - c' i) * X + c' i * (X - Y) := by ring
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul]
  have b1' : ‖X‖ ≤ K * (4 * (A + B)) := b1.trans (by nlinarith [mul_nonneg hK hB0])
  have b2' : ‖X - Y‖ ≤ K * (4 * (A + B)) * D := b2.trans
    (mul_le_mul_of_nonneg_right (by rw [mul_assoc, ← hB]; nlinarith [mul_nonneg hK hA0]) hD)
  calc _ ≤ ‖c i - c' i‖ * (K * (4 * (A + B))) + ‖c' i‖ * (K * (4 * (A + B)) * D) :=
        add_le_add (mul_le_mul_of_nonneg_left b1' (norm_nonneg _))
          (mul_le_mul_of_nonneg_left b2' (norm_nonneg _))
    _ = _ := by ring

/-- **[R.15a.3.E.h2y18l] Two poles** `a ≠ b` (partial fractions, `r = 0` in B103): the integral is
`(quadPole b − quadPole a)/(b − a + i(ζ − θ))`. -/
theorem integral_two_poles (h : HolderDecay S K α N) (hα : 0 < α) (hα1 : α ≤ 1) (hN : 3 < N)
    (c : Fin 3 → ℂ) {a b ζ θ : ℝ} (hab : a ≠ b) (hζ : ζ ≠ 0) (hθ : θ ≠ 0) :
    ∫ w : ℝ, ((w : ℂ) - a + ζ * I)⁻¹ * ((w : ℂ) - b + θ * I)⁻¹ *
        ((∑ i, c i * (w : ℂ) ^ (i : ℕ)) * S w) =
      ((b : ℂ) - a + (ζ - θ) * I)⁻¹ * (quadPole S c b θ - quadPole S c a ζ) := by
  have hne : (b : ℂ) - a + (ζ - θ) * I ≠ 0 := fun h0 => by
    have := congrArg Complex.re h0
    simp at this
    exact hab (by linarith)
  have hi : ∀ (x : ℝ) {ρ : ℝ}, ρ ≠ 0 → Integrable fun w : ℝ =>
      ((w : ℂ) - x + ρ * I)⁻¹ * ((∑ i, c i * (w : ℂ) ^ (i : ℕ)) * S w) := fun x ρ hρ => by
    have hs : Integrable fun w : ℝ => (∑ i, c i * (w : ℂ) ^ (i : ℕ)) * S w := by
      simp only [Finset.sum_mul, mul_assoc]
      exact integrable_finsetSum _ fun i _ =>
        ((h.pow_mul hα hα1 i).integrable hα (by linarith)).const_mul _
    exact integrable_pole hs hρ x
  rw [quadPole, quadPole, ← integral_sub (hi b hθ) (hi a hζ), ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  have h1 := shift_ne_zero hζ a w
  have h2 := shift_ne_zero hθ b w
  have key : ((w : ℂ) - a + ζ * I)⁻¹ * ((w : ℂ) - b + θ * I)⁻¹ = ((b : ℂ) - a + (ζ - θ) * I)⁻¹ *
      (((w : ℂ) - b + θ * I)⁻¹ - ((w : ℂ) - a + ζ * I)⁻¹) := by
    rw [inv_sub_inv h2 h1, show (w : ℂ) - a + ζ * I - ((w : ℂ) - b + θ * I) =
      (b : ℂ) - a + (ζ - θ) * I by ring, div_eq_mul_inv, ← mul_assoc, inv_mul_cancel₀ hne, one_mul,
      mul_inv, mul_comm]
  simp only [key]
  ring

/-- **[R.15a.3.E.h2y18m] `η → 0⁺` with two poles** on the same side, `a ≠ b`. -/
theorem tendsto_two_poles (h : HolderDecay S K α N) (hα : 0 < α) (hα1 : α ≤ 1) (hN : 3 < N)
    {c : ℝ → Fin 3 → ℂ} {c₀ : Fin 3 → ℂ} (hc : ∀ i, Tendsto (fun η => c η i) (𝓝[>] 0) (𝓝 (c₀ i)))
    {a b k l : ℝ} (hab : a ≠ b) (hk : 0 < k) (hl : 0 < l) :
    Tendsto (fun η : ℝ => ∫ w : ℝ, ((w : ℂ) - a + (η * k : ℝ) * I)⁻¹ *
        ((w : ℂ) - b + (η * l : ℝ) * I)⁻¹ * ((∑ i, c η i * (w : ℂ) ^ (i : ℕ)) * S w)) (𝓝[>] 0)
      (𝓝 (((b : ℂ) - a)⁻¹ * (quadLim S c₀ b - quadLim S c₀ a))) := by
  have hpos : ∀ᶠ η : ℝ in 𝓝[>] 0, 0 < η := self_mem_nhdsWithin
  refine Tendsto.congr' (hpos.mono fun η hη => (integral_two_poles h hα hα1 hN (c η) hab
    (mul_pos hη hk).ne' (mul_pos hη hl).ne').symm) ?_
  refine Tendsto.mul ?_ ((tendsto_quadPole h hα hα1 hN hc b hl).sub
    (tendsto_quadPole h hα hα1 hN hc a hk))
  have hcont : Continuous fun η : ℝ =>
      (b : ℂ) - a + (((η * k : ℝ) : ℂ) - ((η * l : ℝ) : ℂ)) * I := by fun_prop
  have h0 := hcont.tendsto 0
  simp only [zero_mul, ofReal_zero, sub_self, add_zero] at h0
  exact (h0.mono_left nhdsWithin_le_nhds).inv₀ (sub_ne_zero.2 (by exact_mod_cast hab.symm))

end

end DISFact.CauchyHolder
