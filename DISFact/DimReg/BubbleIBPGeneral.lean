import DISFact.DimReg.BubbleIBPCore

/-!
# Transverse dilation identity for general exponents [P0.M2.55]–[P0.M2.70]

Step (a) of the route for [P0.M2.45] (`NOTES/blockers/B97.md`) for arbitrary `a, b ∈ ℂ`:
* the radial continuation shifts the dimension by two under multiplication by `ρ²`, at every `s`
  ([P0.M2.55]–[P0.M2.61]);
* lifting identities `f(a,b) = (ρ² + ‖v+p‖²) f(a,b+1) = (ρ² + ‖v‖²) f(a+1,b)` at the transverse
  level, at every `s` ([P0.M2.62]–[P0.M2.65]);
* the transverse dilation identity propagates down from `(a, b+1)` and from `(a+1, b)` to `(a, b)`
  ([P0.M2.67], [P0.M2.68]); the base case `Re a, Re b > 0` is [P0.M2.54]; so it holds for all
  exponents ([P0.M2.69], [P0.M2.70]).
-/

namespace DISFact.DR

open Complex MeasureTheory Set Filter Topology

/-! ### Multiplication by `ρ²` shifts the dimension by two -/

/-- **[P0.M2.55]** Exponents of a power sum shifted by two. -/
def shiftTwoTerms (L : List (ℂ × ℂ)) : List (ℂ × ℂ) := L.map fun t => (t.1, t.2 + 2)

/-- **[P0.M2.55a]** `(ρ : ℂ)^(z + 2) = ρ^z ρ²` for `ρ > 0`. -/
theorem ofReal_cpow_add_two {r : ℝ} (hr : 0 < r) (z : ℂ) :
    (r : ℂ) ^ (z + 2) = (r : ℂ) ^ z * (r : ℂ) ^ 2 := by
  have hr0 : (r : ℂ) ≠ 0 := ofReal_ne_zero.mpr hr.ne'
  rw [cpow_add _ _ hr0, show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num, cpow_natCast]

/-- **[P0.M2.55b]** The shifted power sum is `ρ²` times the power sum, for `ρ > 0`. -/
theorem powerSum_shiftTwoTerms (L : List (ℂ × ℂ)) {r : ℝ} (hr : 0 < r) :
    powerSum (shiftTwoTerms L) r = (r : ℂ) ^ 2 * powerSum L r := by
  induction L with
  | nil => simp [powerSum, shiftTwoTerms]
  | cons t L ih =>
    simp only [shiftTwoTerms, powerSum, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih, ofReal_cpow_add_two hr]
    ring

/-- **[P0.M2.55c]** The closed-form integral of the shifted power sum at `s` is that of the
power sum at `s + 2`. -/
theorem powerSumIntegral_shiftTwoTerms (L : List (ℂ × ℂ)) (ρ₀ : ℝ) (s : ℂ) :
    powerSumIntegral (shiftTwoTerms L) ρ₀ s = powerSumIntegral L ρ₀ (s + 2) := by
  induction L with
  | nil => simp [powerSumIntegral, shiftTwoTerms]
  | cons t L ih =>
    simp only [shiftTwoTerms, powerSumIntegral, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih, show s + (t.2 + 2) = s + 2 + t.2 by ring]

/-- **[P0.M2.55d]** `ρ² = O(ρ^2)` (real power) along any filter eventually in `(0, ∞)`. -/
theorem sq_isBigO_rpow_two {l : Filter ℝ} (hl : ∀ᶠ r in l, 0 < r) :
    (fun r : ℝ => (r : ℂ) ^ 2) =O[l] fun r => r ^ (2 : ℝ) := by
  refine Asymptotics.IsBigO.of_bound 1 ?_
  filter_upwards [hl] with r hr
  rw [norm_pow, Complex.norm_real, Real.rpow_two, one_mul, norm_pow]

/-- **[P0.M2.56]** IR expansion of `ρ² g`. -/
noncomputable def IRExpansion.mulSq {g : ℝ → ℂ} (E : IRExpansion g) :
    IRExpansion (fun r => (r : ℂ) ^ 2 * g r) where
  terms := shiftTwoTerms E.terms
  order := E.order + 2
  bound := by
    refine ((sq_isBigO_rpow_two self_mem_nhdsWithin).mul E.bound).congr' ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
      rw [powerSum_shiftTwoTerms _ hr]; ring
    · filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
      rw [Real.rpow_add hr]; ring

/-- **[P0.M2.57]** UV expansion of `ρ² g` (order lowered by two). -/
noncomputable def UVExpansion.mulSq {g : ℝ → ℂ} (E : UVExpansion g) :
    UVExpansion (fun r => (r : ℂ) ^ 2 * g r) where
  terms := shiftTwoTerms E.terms
  order := E.order - 2
  bound := by
    refine ((sq_isBigO_rpow_two (eventually_gt_atTop 0)).mul E.bound).congr' ?_ ?_
    · filter_upwards [eventually_gt_atTop 0] with r hr
      rw [powerSum_shiftTwoTerms _ hr]; ring
    · filter_upwards [eventually_gt_atTop 0] with r hr
      rw [show -(E.order - 2) = 2 + -E.order by ring, Real.rpow_add hr]

/-- **[P0.M2.58]** Admissibility data of `ρ ↦ ρ² g(ρ)`. -/
noncomputable def RadialAdmissible.mulSq {g : ℝ → ℂ} (A : RadialAdmissible g) :
    RadialAdmissible (fun r => (r : ℂ) ^ 2 * g r) where
  cont := ((continuous_ofReal.pow 2).continuousOn).mul A.cont
  ir N := (A.ir N).mulSq
  ir_order N := by
    have := A.ir_order N
    simp only [IRExpansion.mulSq]; linarith
  uv N := (A.uv (N + 2)).mulSq
  uv_order N := by
    have := A.uv_order (N + 2)
    simp only [UVExpansion.mulSq]; push_cast at this; linarith

/-- **[P0.M2.58a]** Pointwise form of the remainder integrand of `ρ² g`, for `ρ > 0`. -/
theorem mulSq_integrand_eq (g : ℝ → ℂ) (L : List (ℂ × ℂ)) (s : ℂ) {r : ℝ} (hr : 0 < r) :
    (r : ℂ) ^ (s - 1) * ((r : ℂ) ^ 2 * g r - powerSum (shiftTwoTerms L) r) =
      (r : ℂ) ^ (s + 2 - 1) * (g r - powerSum L r) := by
  rw [powerSum_shiftTwoTerms L hr, show s + 2 - 1 = (s - 1) + 2 by ring,
    ofReal_cpow_add_two hr]
  ring

/-- **[P0.M2.59]** The continued IR piece of `ρ² g` at `s` is that of `g` at `s + 2`. -/
theorem irPart_mulSq {g : ℝ → ℂ} (E : IRExpansion g) {ρ₀ : ℝ} (h₀ : 0 < ρ₀) (s : ℂ) :
    irPart E.mulSq ρ₀ s = irPart E ρ₀ (s + 2) := by
  unfold irPart
  have hI : (∫ r in (0 : ℝ)..ρ₀, (r : ℂ) ^ (s - 1) *
      ((r : ℂ) ^ 2 * g r - powerSum (shiftTwoTerms E.terms) r)) =
      ∫ r in (0 : ℝ)..ρ₀, (r : ℂ) ^ (s + 2 - 1) * (g r - powerSum E.terms r) := by
    refine intervalIntegral.integral_congr_ae (ae_of_all _ fun r hr => ?_)
    rw [uIoc_of_le h₀.le] at hr
    exact mulSq_integrand_eq g E.terms s hr.1
  rw [show E.mulSq.terms = shiftTwoTerms E.terms from rfl, hI, powerSumIntegral_shiftTwoTerms]

/-- **[P0.M2.60]** The continued UV piece of `ρ² g` at `s` is that of `g` at `s + 2`. -/
theorem uvPart_mulSq {g : ℝ → ℂ} (E : UVExpansion g) {ρ₀ : ℝ} (h₀ : 0 < ρ₀) (s : ℂ) :
    uvPart E.mulSq ρ₀ s = uvPart E ρ₀ (s + 2) := by
  unfold uvPart
  have hI : (∫ r in Ioi ρ₀, (r : ℂ) ^ (s - 1) *
      ((r : ℂ) ^ 2 * g r - powerSum (shiftTwoTerms E.terms) r)) =
      ∫ r in Ioi ρ₀, (r : ℂ) ^ (s + 2 - 1) * (g r - powerSum E.terms r) :=
    setIntegral_congr_fun measurableSet_Ioi
      (fun r (hr : ρ₀ < r) => mulSq_integrand_eq g E.terms s (h₀.trans hr))
  rw [show E.mulSq.terms = shiftTwoTerms E.terms from rfl, hI, powerSumIntegral_shiftTwoTerms]

/-- **[P0.M2.60a]** The cutoff order dominates `|Re s| + 1`. -/
theorem abs_re_add_one_le_cutoffOrder (s : ℂ) : |s.re| + 1 ≤ (cutoffOrder s : ℝ) := by
  unfold cutoffOrder
  push_cast
  linarith [Nat.le_ceil |s.re|]

/-- **[P0.M2.61] `radialDRAny (ρ² g)(s) = radialDRAny g (s + 2)`**, at every `s`. -/
theorem radialDRAny_mulSq {g : ℝ → ℂ} (hg : Nonempty (RadialAdmissible g)) (s : ℂ) :
    radialDRAny (fun r => (r : ℂ) ^ 2 * g r) s = radialDRAny g (s + 2) := by
  obtain ⟨A⟩ := hg
  rw [radialDRAny_eq A.mulSq, radialDRAny_eq A]
  simp only [radialDR, RadialAdmissible.mulSq]
  rw [irPart_mulSq _ one_pos, uvPart_mulSq _ one_pos]
  have h1 := abs_re_add_one_le_cutoffOrder s
  have h2 := abs_re_add_one_le_cutoffOrder (s + 2)
  have h3 := neg_abs_le s.re
  have h4 := le_abs_self s.re
  have h5 := neg_abs_le (s + 2).re
  have h6 := le_abs_self (s + 2).re
  have hre : (s + 2).re = s.re + 2 := by simp
  congr 1
  · refine irPart_indep A.cont _ _ ?_ ?_ one_pos
    · have := A.ir_order (cutoffOrder s); linarith
    · have := A.ir_order (cutoffOrder (s + 2)); linarith
  · refine uvPart_indep A.cont _ _ ?_ ?_ one_pos
    · have := A.uv_order (cutoffOrder s + 2); push_cast at this; linarith
    · have := A.uv_order (cutoffOrder (s + 2)); linarith

/-! ### Lifting identities at the transverse level -/

/-- **[P0.M2.62]** `Ω_x = x/(2π) · Ω_{x+2}`, at every `x`. -/
theorem sphereArea_eq_mul_sphereArea_add_two (x : ℂ) :
    sphereArea x = x / (2 * (Real.pi : ℂ)) * sphereArea (x + 2) := by
  unfold sphereArea
  by_cases hG : Gamma (x / 2) = 0
  · have : Gamma ((x + 2) / 2) = 0 ∨ x = 0 := by
      by_cases hx : x = 0
      · exact Or.inr hx
      · left
        rw [show (x + 2) / 2 = x / 2 + 1 by ring, Complex.Gamma_add_one _ (by
          intro h; apply hx; linear_combination 2 * h), hG, mul_zero]
    rcases this with h | h
    · simp [hG, h]
    · simp [h]
  · have hx2 : x / 2 ≠ 0 := fun h => hG (by rw [h, Complex.Gamma_zero])
    have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
    rw [show (x + 2) / 2 = x / 2 + 1 by ring, Complex.Gamma_add_one _ hx2,
      cpow_add _ _ hpi, cpow_one]
    have hx : x ≠ 0 := fun h => hx2 (by rw [h, zero_div])
    field_simp

/-- **[P0.M2.63]** Pointwise lifting in the second exponent: for `ρ > 0`,
`f(a,b) = ‖v+p‖² f(a,b+1) + ρ² f(a,b+1)`. -/
theorem propagatorProduct_bubble_lift_right (a b : ℂ) (p v : EuclideanSpace ℝ (Fin 1)) {ρ : ℝ}
    (hρ : 0 < ρ) :
    propagatorProduct 1 [(0, 0, a), (p, 0, b)] v ρ =
      ((‖v + p‖ ^ 2 : ℝ) : ℂ) * propagatorProduct 1 [(0, 0, a), (p, 0, b + 1)] v ρ +
        (ρ : ℂ) ^ 2 * propagatorProduct 1 [(0, 0, a), (p, 0, b + 1)] v ρ := by
  simp only [propagatorProduct, propagatorIntegrand, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, mul_one, add_zero]
  simp only [show (0 : ℝ) ^ 2 = 0 by norm_num, add_zero]
  set B : ℝ := ‖v + p‖ ^ 2 + ρ ^ 2 with hBdef
  have hB0 : ((B : ℝ) : ℂ) ≠ 0 := by
    have : 0 < B := by positivity
    exact_mod_cast this.ne'
  have eB : ((B : ℝ) : ℂ) ^ (-b) = ((B : ℝ) : ℂ) ^ (-(b + 1)) * ((B : ℝ) : ℂ) := by
    conv_lhs => rw [show -b = -(b + 1) + 1 by ring]
    rw [cpow_add _ _ hB0, cpow_one]
  rw [eB]
  generalize ((B : ℝ) : ℂ) ^ (-(b + 1)) = Y
  simp only [hBdef]
  push_cast
  ring

/-- **[P0.M2.64]** Pointwise lifting in the first exponent: for `ρ > 0`,
`f(a,b) = ‖v‖² f(a+1,b) + ρ² f(a+1,b)`. -/
theorem propagatorProduct_bubble_lift_left (a b : ℂ) (p v : EuclideanSpace ℝ (Fin 1)) {ρ : ℝ}
    (hρ : 0 < ρ) :
    propagatorProduct 1 [(0, 0, a), (p, 0, b)] v ρ =
      ((‖v‖ ^ 2 : ℝ) : ℂ) * propagatorProduct 1 [(0, 0, a + 1), (p, 0, b)] v ρ +
        (ρ : ℂ) ^ 2 * propagatorProduct 1 [(0, 0, a + 1), (p, 0, b)] v ρ := by
  simp only [propagatorProduct, propagatorIntegrand, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, mul_one, add_zero]
  simp only [show (0 : ℝ) ^ 2 = 0 by norm_num, add_zero]
  set A : ℝ := ‖v‖ ^ 2 + ρ ^ 2 with hAdef
  have hA0 : ((A : ℝ) : ℂ) ≠ 0 := by
    have : 0 < A := by positivity
    exact_mod_cast this.ne'
  have eA : ((A : ℝ) : ℂ) ^ (-a) = ((A : ℝ) : ℂ) ^ (-(a + 1)) * ((A : ℝ) : ℂ) := by
    conv_lhs => rw [show -a = -(a + 1) + 1 by ring]
    rw [cpow_add _ _ hA0, cpow_one]
  rw [eA]
  generalize ((A : ℝ) : ℂ) ^ (-(a + 1)) = Y
  simp only [hAdef]
  push_cast
  ring

/-- **[P0.M2.65]** Transverse lifting from a pointwise lifting `f = m g + ρ² g`, at every `s`:
`T f(v) = (s−1)/(2π) · T_{s+2} g(v) + m · T g(v)` (`T = transverseDR · 1`). -/
theorem transverseDR_lift {f g : DRIntegrand 1} {v : EuclideanSpace ℝ (Fin 1)} {m : ℂ}
    (hg : Nonempty (RadialAdmissible (g v)))
    (hfg : ∀ ρ : ℝ, 0 < ρ → f v ρ = m * g v ρ + (ρ : ℂ) ^ 2 * g v ρ) (s : ℂ) :
    transverseDR s 1 f v =
      (s - 1) / (2 * (Real.pi : ℂ)) * transverseDR (s + 2) 1 g v + m * transverseDR s 1 g v := by
  have hg2 : Nonempty (RadialAdmissible (fun r => (r : ℂ) ^ 2 * g v r)) :=
    ⟨hg.some.mulSq⟩
  unfold transverseDR
  rw [radialDRAny_congr (g := fun ρ => m * g v ρ + (fun r : ℝ => (r : ℂ) ^ 2 * g v r) ρ)
      (fun ρ hρ => hfg ρ hρ),
    radialDRAny_add_smul hg hg2, radialDRAny_mulSq hg]
  push_cast
  rw [sphereArea_eq_mul_sphereArea_add_two (s - 1), show s - 1 + 2 = s + 2 - 1 by ring]
  ring

/-! ### The dilation identity along the line -/

/-- **[P0.M2.66]** The transverse continuation of the bubble along the parallel line,
`t ↦ transverseDR s 1 f(a,b) (t)`. -/
noncomputable def bubTF (a b : ℂ) (p : EuclideanSpace ℝ (Fin 1)) (s : ℂ) (t : ℝ) : ℂ :=
  transverseDR s 1 (propagatorProduct 1 [(0, 0, a), (p, 0, b)]) (bubCoord.symm t)

/-- **[P0.M2.66a]** Lifting in `b` along the line, at every `s` and `t`. -/
theorem bubF_lift_right (a b : ℂ) (p : EuclideanSpace ℝ (Fin 1)) (s : ℂ) (t : ℝ) :
    bubTF a b p s t = (s - 1) / (2 * (Real.pi : ℂ)) * bubTF a (b + 1) p (s + 2) t +
      ((t : ℂ) + (p 0 : ℂ)) ^ 2 * bubTF a (b + 1) p s t := by
  unfold bubTF
  rw [transverseDR_lift (nonempty_radialAdmissible_bubble a (b + 1) p _)
    (fun ρ hρ => propagatorProduct_bubble_lift_right a b p _ hρ) s, norm_sq_eq_zero_sq,
    PiLp.add_apply, bubCoord_symm_apply]
  push_cast
  ring

/-- **[P0.M2.66b]** Lifting in `a` along the line, at every `s` and `t`. -/
theorem bubF_lift_left (a b : ℂ) (p : EuclideanSpace ℝ (Fin 1)) (s : ℂ) (t : ℝ) :
    bubTF a b p s t = (s - 1) / (2 * (Real.pi : ℂ)) * bubTF (a + 1) b p (s + 2) t +
      (t : ℂ) ^ 2 * bubTF (a + 1) b p s t := by
  unfold bubTF
  rw [transverseDR_lift (nonempty_radialAdmissible_bubble (a + 1) b p _)
    (fun ρ hρ => propagatorProduct_bubble_lift_left a b p _ hρ) s, norm_sq_eq_zero_sq,
    bubCoord_symm_apply]
  push_cast
  ring

/-- **[P0.M2.66c]** The dilation identity for exponents `(a, b)`: off a discrete set of `s`, at
every `t₀ ∉ {0, −p}`, `d/dt [t F(t)] = (s − 2a − 2b) F(t₀) + 2b q (t₀ + q) F_{a,b+1}(t₀)`
(`F = bubTF a b p s`, `q = p 0`). -/
def BubDil (a b : ℂ) (p : EuclideanSpace ℝ (Fin 1)) : Prop :=
  ∀ᶠ s in codiscrete ℂ, ∀ t₀ : ℝ, t₀ ≠ 0 → t₀ + p 0 ≠ 0 →
    HasDerivAt (fun t : ℝ => (t : ℂ) * bubTF a b p s t)
      ((s - 2 * a - 2 * b) * bubTF a b p s t₀ +
        2 * b * ((p 0 : ℂ) * ((t₀ : ℂ) + p 0)) * bubTF a (b + 1) p s t₀) t₀

/-- **[P0.M2.66d]** `d/dt (t + q)² = 2 (t + q)` and `d/dt t² = 2t`, as complex functions. -/
theorem hasDerivAt_ofReal_add_sq (q : ℝ) (t₀ : ℝ) :
    HasDerivAt (fun t : ℝ => ((t : ℂ) + (q : ℂ)) ^ 2) (2 * ((t₀ : ℂ) + q)) t₀ := by
  have h : HasDerivAt (fun t : ℝ => (t : ℂ) + (q : ℂ)) 1 t₀ :=
    (hasDerivAt_id t₀).ofReal_comp.add_const _
  have h2 := h.mul h
  simp only [one_mul, mul_one] at h2
  convert h2 using 1
  · funext t; simp only [Pi.mul_apply]; ring
  · ring

/-- **[P0.M2.67] Base case:** for `Re a, Re b > 0` the dilation identity holds ([P0.M2.54],
[P0.M2.47]). -/
theorem bubDil_of_re_pos {a b : ℂ} (ha : 0 < a.re) (hb : 0 < b.re)
    (p : EuclideanSpace ℝ (Fin 1)) : BubDil a b p := by
  unfold BubDil
  filter_upwards [eventually_sub_not_mem_propagatorPoles 0 (a + b) 1,
    eventually_sub_not_mem_propagatorPoles 0 (a + (b + 1)) 1] with s hs hs' t₀ h0 h1
  rw [Nat.cast_one] at hs hs'
  refine (hasDerivAt_mul_transverse_bubble ha hb p hs hs' h0 h1).congr_deriv ?_
  set v := bubCoord.symm t₀ with hvdef
  have hv0 : v 0 = t₀ := bubCoord_symm_apply t₀
  have hv : v ≠ 0 := fun h => h0 (by rw [← hv0, h]; rfl)
  have hvp : v + p ≠ 0 := fun h => h1 (by
    have : (v + p) 0 = 0 := by rw [h]; rfl
    rwa [PiLp.add_apply, hv0] at this)
  have hn1 : ‖v‖ ^ 2 = t₀ ^ 2 := by rw [norm_sq_eq_zero_sq, hv0]
  have hn2 : ‖v + p‖ ^ 2 = (t₀ + p 0) ^ 2 := by rw [norm_sq_eq_zero_sq, PiLp.add_apply, hv0]
  have hn3 : ‖p‖ ^ 2 = (p 0) ^ 2 := by rw [norm_sq_eq_zero_sq]
  rw [transverseDR_bubbleDeriv_eq a b p v hv hvp s, hn1, hn2, hn3]
  simp only [bubTF, ← hvdef]
  push_cast
  ring

/-- **[P0.M2.68] Lifting step in `b`:** the dilation identity for `(a, b+1)` gives it for
`(a, b)`. -/
theorem bubDil_of_succ_right {a b : ℂ} {p : EuclideanSpace ℝ (Fin 1)} (hD : BubDil a (b + 1) p) :
    BubDil a b p := by
  unfold BubDil at *
  filter_upwards [hD, eventually_codiscrete_comp_sub (-2) hD] with s h1 h2 t₀ h0 hq
  rw [sub_neg_eq_add] at h2
  have e : (fun t : ℝ => (t : ℂ) * bubTF a b p s t) = fun t : ℝ =>
      (s - 1) / (2 * (Real.pi : ℂ)) * ((t : ℂ) * bubTF a (b + 1) p (s + 2) t) +
        ((t : ℂ) + (p 0 : ℂ)) ^ 2 * ((t : ℂ) * bubTF a (b + 1) p s t) := by
    funext t; rw [bubF_lift_right a b p s t]; ring
  rw [e]
  refine (((h2 t₀ h0 hq).const_mul _).add
    ((hasDerivAt_ofReal_add_sq (p 0) t₀).mul (h1 t₀ h0 hq))).congr_deriv ?_
  have L1 := bubF_lift_right a b p s t₀
  have L2 := bubF_lift_right a (b + 1) p s t₀
  linear_combination (-(s - 2 * a - 2 * b)) * L1 -
    (2 * (b + 1) * ((p 0 : ℂ) * ((t₀ : ℂ) + p 0))) * L2

/-- **[P0.M2.68a] Lifting step in `a`:** the dilation identity for `(a+1, b)` gives it for
`(a, b)`. -/
theorem bubDil_of_succ_left {a b : ℂ} {p : EuclideanSpace ℝ (Fin 1)} (hD : BubDil (a + 1) b p) :
    BubDil a b p := by
  unfold BubDil at *
  filter_upwards [hD, eventually_codiscrete_comp_sub (-2) hD] with s h1 h2 t₀ h0 hq
  rw [sub_neg_eq_add] at h2
  have e : (fun t : ℝ => (t : ℂ) * bubTF a b p s t) = fun t : ℝ =>
      (s - 1) / (2 * (Real.pi : ℂ)) * ((t : ℂ) * bubTF (a + 1) b p (s + 2) t) +
        ((t : ℂ) + ((0 : ℝ) : ℂ)) ^ 2 * ((t : ℂ) * bubTF (a + 1) b p s t) := by
    funext t; rw [bubF_lift_left a b p s t]; push_cast; ring
  rw [e]
  refine (((h2 t₀ h0 hq).const_mul _).add
    ((hasDerivAt_ofReal_add_sq 0 t₀).mul (h1 t₀ h0 hq))).congr_deriv ?_
  have L1 := bubF_lift_left a b p s t₀
  have L3 := bubF_lift_left a (b + 1) p s t₀
  push_cast
  linear_combination (-(s - 2 * a - 2 * b)) * L1 -
    (2 * b * ((p 0 : ℂ) * ((t₀ : ℂ) + p 0))) * L3

/-- **[P0.M2.69] The dilation identity for all exponents.** -/
theorem bubDil (a b : ℂ) (p : EuclideanSpace ℝ (Fin 1)) : BubDil a b p := by
  have hB : ∀ a' : ℂ, 0 < a'.re → ∀ n : ℕ, ∀ b' : ℂ, 0 < b'.re + n → BubDil a' b' p := by
    intro a' ha' n
    induction n with
    | zero => intro b' hb'; exact bubDil_of_re_pos ha' (by simpa using hb') p
    | succ n ih =>
      intro b' hb'
      exact bubDil_of_succ_right (ih (b' + 1) (by simp; push_cast at hb'; linarith))
  have hA : ∀ n : ℕ, ∀ a' : ℂ, 0 < a'.re + n → BubDil a' b p := by
    intro n
    induction n with
    | zero =>
      intro a' ha'
      obtain ⟨m, hm⟩ := exists_nat_gt (-b.re)
      exact hB a' (by simpa using ha') m b (by linarith)
    | succ n ih =>
      intro a' ha'
      exact bubDil_of_succ_left (ih (a' + 1) (by simp; push_cast at ha'; linarith))
  obtain ⟨n, hn⟩ := exists_nat_gt (-a.re)
  exact hA n a (by linarith)

/-- **[P0.M2.70] Transverse dilation identity for general exponents** (step (a) of
`NOTES/blockers/B97.md` for all `a, b`): off a discrete set of `s`, at every parallel point
`t₀ ∉ {0, −p}`, `d/dt [t F(t)] = (s − 2a − 2b) F(t₀) − G(t₀)` with `F = transverseDR s 1 f(a,b)`
and `G` the transverse continuation of [P0.M2.18]. -/
theorem hasDerivAt_mul_transverse_bubble_general (a b : ℂ) (p : EuclideanSpace ℝ (Fin 1)) :
    ∀ᶠ s in codiscrete ℂ, ∀ t₀ : ℝ, t₀ ≠ 0 → t₀ + p 0 ≠ 0 →
      HasDerivAt (fun t : ℝ => (t : ℂ) *
          transverseDR s 1 (propagatorProduct 1 [(0, 0, a), (p, 0, b)]) (bubCoord.symm t))
        ((s - 2 * a - 2 * b) *
            transverseDR s 1 (propagatorProduct 1 [(0, 0, a), (p, 0, b)]) (bubCoord.symm t₀) -
          transverseDR s 1 ((-b) • propagatorProduct 1 [(0, 0, a), (p, 0, b)] +
            (b • propagatorProduct 1 [(0, 0, a - 1), (p, 0, b + 1)] +
              (-b * ((‖p‖ ^ 2 : ℝ) : ℂ)) • propagatorProduct 1 [(0, 0, a), (p, 0, b + 1)]))
            (bubCoord.symm t₀)) t₀ := by
  filter_upwards [bubDil a b p] with s hs t₀ h0 h1
  refine (hs t₀ h0 h1).congr_deriv ?_
  set v := bubCoord.symm t₀ with hvdef
  have hv0 : v 0 = t₀ := bubCoord_symm_apply t₀
  have hv : v ≠ 0 := fun h => h0 (by rw [← hv0, h]; rfl)
  have hvp : v + p ≠ 0 := fun h => h1 (by
    have : (v + p) 0 = 0 := by rw [h]; rfl
    rwa [PiLp.add_apply, hv0] at this)
  have hn1 : ‖v‖ ^ 2 = t₀ ^ 2 := by rw [norm_sq_eq_zero_sq, hv0]
  have hn2 : ‖v + p‖ ^ 2 = (t₀ + p 0) ^ 2 := by rw [norm_sq_eq_zero_sq, PiLp.add_apply, hv0]
  have hn3 : ‖p‖ ^ 2 = (p 0) ^ 2 := by rw [norm_sq_eq_zero_sq]
  rw [transverseDR_bubbleDeriv_eq a b p v hv hvp s, hn1, hn2, hn3]
  simp only [bubTF, ← hvdef]
  push_cast
  ring

/-! ### UV decay of the transverse continuation for general exponents -/

/-- **[P0.M2.71]** UV estimate for exponents `(a, b)`: below some `σ`, off a discrete set of `s`,
`‖F(t)‖ ≤ C |t|^{Re s − 1 − 2 Re(a+b)}` for `|t|` large (`F = bubTF a b p s`). -/
def BubUVEst (a b : ℂ) (p : EuclideanSpace ℝ (Fin 1)) : Prop :=
  ∃ σ : ℝ, ∀ᶠ s in codiscrete ℂ, s.re < σ → ∃ C R : ℝ, ∀ t : ℝ, R ≤ |t| →
    ‖bubTF a b p s t‖ ≤ C * |t| ^ (s.re - 1 - 2 * (a + b).re)

/-- **[P0.M2.71a]** For `|t| ≥ 2|q| + 1`, `x ∈ (0,1)`: `(|t|/2)² ≤ x t² + (1 − x)(t + q)²`. -/
theorem bubQ_ge_of_uv {q t x : ℝ} (ht : 2 * |q| + 1 ≤ |t|) (hx : x ∈ Ioo (0 : ℝ) 1) :
    (|t| / 2) ^ 2 ≤ bubQ q x t := by
  have h1 : |t| ≤ |t + q| + |q| := by
    have := abs_add_le (t + q) (-q); rwa [add_neg_cancel_right, abs_neg] at this
  have hq := abs_nonneg q
  have h2 : (|t| / 2) ^ 2 ≤ (t + q) ^ 2 := by
    rw [← sq_abs (t + q)]; exact pow_le_pow_left₀ (by positivity) (by linarith) 2
  have h3 : (|t| / 2) ^ 2 ≤ t ^ 2 := by
    rw [← sq_abs t]; exact pow_le_pow_left₀ (by positivity) (by linarith) 2
  unfold bubQ
  nlinarith [mul_le_mul_of_nonneg_left h3 hx.1.le,
    mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ 1 - x by linarith [hx.2])]

/-- **[P0.M2.71b]** UV bound of the Feynman-parameter profile: for `Re a, Re b > 0`, `Re c ≤ 0`
and `|t| ≥ 2|q| + 1`, `‖g(c, t)‖ ≤ (∫ ‖w‖) (|t|/2)^{2 Re c}`. -/
theorem norm_bubG_le_of_uv {a b : ℂ} (ha : 0 < a.re) (hb : 0 < b.re) {q t : ℝ}
    (ht : 2 * |q| + 1 ≤ |t|) {c : ℂ} (hc : c.re ≤ 0) :
    ‖bubG a b q c t‖ ≤ (∫ x in Ioo (0 : ℝ) 1, ‖bubW a b x‖) * (|t| / 2) ^ (2 * c.re) := by
  have hpos : 0 < |t| / 2 := by linarith [abs_nonneg q]
  unfold bubG
  rw [← integral_mul_const]
  refine norm_integral_le_of_norm_le ((integrableOn_bubW ha hb).norm.mul_const _)
    (ae_restrict_of_forall_mem measurableSet_Ioo fun x hx => ?_)
  have hQ := bubQ_ge_of_uv ht hx
  have hQ0 : 0 < bubQ q x t := lt_of_lt_of_le (by positivity) hQ
  rw [norm_mul, norm_cpow_eq_rpow_re_of_pos hQ0]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  calc bubQ q x t ^ c.re ≤ ((|t| / 2) ^ 2) ^ c.re :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hQ hc
    _ = (|t| / 2) ^ (2 * c.re) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hpos.le]; norm_num

/-- **[P0.M2.72] UV base case:** `Re a, Re b > 0` ([P0.G3.h68] and [P0.M2.71b]). -/
theorem bubUVEst_of_re_pos {a b : ℂ} (ha : 0 < a.re) (hb : 0 < b.re)
    (p : EuclideanSpace ℝ (Fin 1)) : BubUVEst a b p := by
  refine ⟨1 + 2 * (a + b).re, ?_⟩
  filter_upwards [eventually_sub_not_mem_propagatorPoles 0 (a + b) 1] with s hs hσ
  rw [Nat.cast_one] at hs
  set e : ℝ := s.re - 1 - 2 * (a + b).re with he
  refine ⟨‖bubP a b s‖ * (∫ x in Ioo (0 : ℝ) 1, ‖bubW a b x‖) * (2 : ℝ) ^ (-e),
    2 * |p 0| + 1, fun t ht => ?_⟩
  have hq := abs_nonneg (p 0)
  have hpos : 0 < |t| := by linarith
  have h0 : t ≠ 0 := abs_pos.mp hpos
  have h1 : t + p 0 ≠ 0 := by
    intro h
    have : |t| = |p 0| := by rw [show t = -p 0 by linarith, abs_neg]
    linarith
  have hcre : ((s - 1) / 2 - a - b).re = e / 2 := by
    rw [he]; simp; ring
  have hc : ((s - 1) / 2 - a - b).re ≤ 0 := by
    rw [hcre, he]; simp only [add_re] at hσ ⊢; linarith
  have hB := norm_bubG_le_of_uv ha hb (q := p 0) ht hc
  rw [hcre, show 2 * (e / 2) = e by ring,
    Real.div_rpow hpos.le (by norm_num : (0 : ℝ) ≤ 2)] at hB
  unfold bubTF
  rw [bub_transverse ha hb p _ (by rw [bubCoord_symm_apply]; exact h0)
    (by rw [bubCoord_symm_apply]; exact h1) hs, bubCoord_symm_apply, norm_mul]
  calc ‖bubP a b s‖ * ‖bubG a b (p 0) ((s - 1) / 2 - a - b) t‖ ≤
      ‖bubP a b s‖ * ((∫ x in Ioo (0 : ℝ) 1, ‖bubW a b x‖) * (|t| ^ e / 2 ^ e)) :=
        mul_le_mul_of_nonneg_left hB (norm_nonneg _)
    _ = _ := by rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]; ring

/-- **[P0.M2.72a]** Generic UV lifting bound: if `F = k F₁ + m F₂` with `‖m(t)‖ ≤ 4t²` for large
`|t|`, `‖F₁‖ ≤ C₁ |t|^e` and `‖F₂‖ ≤ C₂ |t|^{e−2}`, then `‖F‖ ≤ (‖k‖ C₁ + 4 C₂) |t|^e`. -/
theorem uv_lift_bound {F F₁ F₂ m : ℝ → ℂ} {k : ℂ} {e C₁ C₂ R₁ R₂ M : ℝ}
    (hF : ∀ t, F t = k * F₁ t + m t * F₂ t) (hm : ∀ t, M ≤ |t| → ‖m t‖ ≤ 4 * t ^ 2)
    (h1 : ∀ t, R₁ ≤ |t| → ‖F₁ t‖ ≤ C₁ * |t| ^ e)
    (h2 : ∀ t, R₂ ≤ |t| → ‖F₂ t‖ ≤ C₂ * |t| ^ (e - 2)) :
    ∀ t, max (max R₁ R₂) (max M 1) ≤ |t| → ‖F t‖ ≤ (‖k‖ * C₁ + 4 * C₂) * |t| ^ e := by
  intro t ht
  have hR₁ : R₁ ≤ |t| := (le_max_left _ _).trans ((le_max_left _ _).trans ht)
  have hR₂ : R₂ ≤ |t| := (le_max_right _ _).trans ((le_max_left _ _).trans ht)
  have hM : M ≤ |t| := (le_max_left _ _).trans ((le_max_right _ _).trans ht)
  have hpos : 0 < |t| := lt_of_lt_of_le one_pos
    ((le_max_right _ _).trans ((le_max_right _ _).trans ht))
  have key : t ^ 2 * |t| ^ (e - 2) = |t| ^ e := by
    rw [← sq_abs t, ← Real.rpow_natCast, ← Real.rpow_add hpos]; norm_num
  rw [hF t]
  calc ‖k * F₁ t + m t * F₂ t‖ ≤ ‖k‖ * ‖F₁ t‖ + ‖m t‖ * ‖F₂ t‖ := by
        refine (norm_add_le _ _).trans ?_; rw [norm_mul, norm_mul]
    _ ≤ ‖k‖ * (C₁ * |t| ^ e) + (4 * t ^ 2) * (C₂ * |t| ^ (e - 2)) := by
        gcongr
        all_goals first
          | exact h1 t hR₁ | exact hm t hM | exact h2 t hR₂
          | exact (norm_nonneg _).trans (h2 t hR₂) | positivity
    _ = (‖k‖ * C₁ + 4 * C₂) * |t| ^ e := by
        rw [show (4 * t ^ 2) * (C₂ * |t| ^ (e - 2)) = 4 * C₂ * (t ^ 2 * |t| ^ (e - 2)) by ring,
          key]
        ring

/-- **[P0.M2.73] UV lifting step in `b`.** -/
theorem bubUVEst_of_succ_right {a b : ℂ} {p : EuclideanSpace ℝ (Fin 1)}
    (hD : BubUVEst a (b + 1) p) : BubUVEst a b p := by
  obtain ⟨σ, hσ⟩ := hD
  refine ⟨σ - 2, ?_⟩
  filter_upwards [hσ, eventually_codiscrete_comp_sub (-2) hσ] with s h1 h2 hs
  rw [sub_neg_eq_add] at h2
  obtain ⟨C₁, R₁, hC₁⟩ := h2 (by simp; linarith)
  obtain ⟨C₂, R₂, hC₂⟩ := h1 (by linarith)
  have e1 : (s + 2).re - 1 - 2 * (a + (b + 1)).re = s.re - 1 - 2 * (a + b).re := by simp; ring
  have e2 : s.re - 1 - 2 * (a + (b + 1)).re = s.re - 1 - 2 * (a + b).re - 2 := by simp; ring
  simp only [e1] at hC₁
  simp only [e2] at hC₂
  refine ⟨_, _, uv_lift_bound (F := bubTF a b p s) (m := fun t : ℝ => ((t : ℂ) + (p 0 : ℂ)) ^ 2)
    (M := |p 0|) (fun t => bubF_lift_right a b p s t) (fun t ht => ?_) hC₁ hC₂⟩
  have h := abs_add_le t (p 0)
  have hq := abs_nonneg (p 0)
  rw [norm_pow, ← ofReal_add, Complex.norm_real, Real.norm_eq_abs, ← sq_abs t]
  nlinarith [abs_nonneg (t + p 0)]

/-- **[P0.M2.73a] UV lifting step in `a`.** -/
theorem bubUVEst_of_succ_left {a b : ℂ} {p : EuclideanSpace ℝ (Fin 1)}
    (hD : BubUVEst (a + 1) b p) : BubUVEst a b p := by
  obtain ⟨σ, hσ⟩ := hD
  refine ⟨σ - 2, ?_⟩
  filter_upwards [hσ, eventually_codiscrete_comp_sub (-2) hσ] with s h1 h2 hs
  rw [sub_neg_eq_add] at h2
  obtain ⟨C₁, R₁, hC₁⟩ := h2 (by simp; linarith)
  obtain ⟨C₂, R₂, hC₂⟩ := h1 (by linarith)
  have e1 : (s + 2).re - 1 - 2 * (a + 1 + b).re = s.re - 1 - 2 * (a + b).re := by simp; ring
  have e2 : s.re - 1 - 2 * (a + 1 + b).re = s.re - 1 - 2 * (a + b).re - 2 := by simp; ring
  simp only [e1] at hC₁
  simp only [e2] at hC₂
  refine ⟨_, _, uv_lift_bound (F := bubTF a b p s) (m := fun t : ℝ => (t : ℂ) ^ 2)
    (M := 0) (fun t => bubF_lift_left a b p s t) (fun t _ => ?_) hC₁ hC₂⟩
  rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  nlinarith [sq_nonneg t]

/-- **[P0.M2.74] UV estimate for all exponents.** -/
theorem bubUVEst (a b : ℂ) (p : EuclideanSpace ℝ (Fin 1)) : BubUVEst a b p := by
  have hB : ∀ a' : ℂ, 0 < a'.re → ∀ n : ℕ, ∀ b' : ℂ, 0 < b'.re + n → BubUVEst a' b' p := by
    intro a' ha' n
    induction n with
    | zero => intro b' hb'; exact bubUVEst_of_re_pos ha' (by simpa using hb') p
    | succ n ih =>
      intro b' hb'
      exact bubUVEst_of_succ_right (ih (b' + 1) (by simp; push_cast at hb'; linarith))
  have hA : ∀ n : ℕ, ∀ a' : ℂ, 0 < a'.re + n → BubUVEst a' b p := by
    intro n
    induction n with
    | zero =>
      intro a' ha'
      obtain ⟨m, hm⟩ := exists_nat_gt (-b.re)
      exact hB a' (by simpa using ha') m b (by linarith)
    | succ n ih =>
      intro a' ha'
      exact bubUVEst_of_succ_left (ih (a' + 1) (by simp; push_cast at ha'; linarith))
  obtain ⟨n, hn⟩ := exists_nat_gt (-a.re)
  exact hA n a (by linarith)

/-- **[P0.M2.75] Dilation boundary terms vanish at infinity** (UV input of step (b) of
`NOTES/blockers/B97.md`, all exponents): on a left half-plane, off a discrete set of `s`,
`t F(t) → 0` as `t → ±∞`. -/
theorem tendsto_mul_bubTF_uv (a b : ℂ) (p : EuclideanSpace ℝ (Fin 1)) :
    ∃ σ : ℝ, ∀ᶠ s in codiscrete ℂ, s.re < σ →
      Tendsto (fun t : ℝ => (t : ℂ) * bubTF a b p s t) atTop (𝓝 0) ∧
        Tendsto (fun t : ℝ => (t : ℂ) * bubTF a b p s t) atBot (𝓝 0) := by
  obtain ⟨σ, hσ⟩ := bubUVEst a b p
  refine ⟨min σ (2 * (a + b).re), ?_⟩
  filter_upwards [hσ] with s hs hlt
  obtain ⟨C, R, hC⟩ := hs (lt_of_lt_of_le hlt (min_le_left _ _))
  set e : ℝ := s.re - 1 - 2 * (a + b).re with he
  have he1 : 0 < -(e + 1) := by
    have := lt_of_lt_of_le hlt (min_le_right _ _); rw [he]; linarith
  have hbd : ∀ t : ℝ, max R 1 ≤ |t| → ‖(t : ℂ) * bubTF a b p s t‖ ≤ C * |t| ^ (-(-(e + 1))) := by
    intro t ht
    have hpos : 0 < |t| := lt_of_lt_of_le one_pos ((le_max_right _ _).trans ht)
    rw [neg_neg, Real.rpow_add_one hpos.ne', norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc |t| * ‖bubTF a b p s t‖ ≤ |t| * (C * |t| ^ e) :=
          mul_le_mul_of_nonneg_left (hC t ((le_max_left _ _).trans ht)) hpos.le
      _ = C * (|t| ^ e * |t|) := by ring
  have hlim : Tendsto (fun x : ℝ => C * x ^ (-(-(e + 1)))) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop he1).const_mul C
  constructor
  · refine squeeze_zero_norm' ?_ (hlim.comp tendsto_abs_atTop_atTop)
    filter_upwards [tendsto_abs_atTop_atTop.eventually (eventually_ge_atTop (max R 1))]
      with t ht using hbd t ht
  · refine squeeze_zero_norm' ?_ (hlim.comp tendsto_abs_atBot_atTop)
    filter_upwards [tendsto_abs_atBot_atTop.eventually (eventually_ge_atTop (max R 1))]
      with t ht using hbd t ht

end DISFact.DR
