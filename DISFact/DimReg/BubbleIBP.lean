import DISFact.DimReg.SplitBubble
import DISFact.DimReg.BubbleDeriv
import DISFact.DimReg.SplitIsotropic
import DISFact.DimReg.WilsonScalingProof
import DISFact.DimReg.WilsonTranslationProof

/-!
# Chapter 2 — The massless bubble [P0.M2]: reduction to the strip by IBP recurrences

Route (2) of `NOTES/blockers/B97.md`. Write `I(a,b)(s)` for the regulated massless bubble and
`G(a,b)(s)` for its closed form. The two integration-by-parts identities
`(s − 2a − b) I(a,b) = b [I(a−1,b+1) − p² I(a,b+1)]` ([P0.M2.5], TODO) and their mirror
`(s − a − 2b) I(a,b) = a [I(a+1,b−1) − p² I(a+1,b)]` ([P0.M2.6], TODO) combine into the pure
raising recurrences
`(s − 2a − 2b)(s − a − b − 1) I(a,b) = −a p² (s − 2a − 2) I(a+1,b)` and its mirror in `b`
([P0.M2.8], [P0.M2.9]). The closed form satisfies the same recurrences ([P0.M2.7], Γ functional
equation; at `a = 0` both sides vanish since Mathlib has `Γ 0 = 0`), so the value on the strip
`Re a, Re b > 0` ([P0.G3]) propagates to all exponents ([P0.M2.12]).
-/

namespace DISFact.DR

open Complex Filter

/-- **[P0.M2.3]** The regulated massless bubble `I(a,b)(s) = ∫ dˢk (k²)^{−a} ((k+p)²)^{−b}`
(one parallel dimension). -/
noncomputable def bubbleI (a b : ℂ) (p : EuclideanSpace ℝ (Fin 1)) (s : ℂ) : ℂ :=
  radialDimReg.integral s 1 (propagatorProduct 1 [(0, 0, a), (p, 0, b)])

/-- **[P0.M2.4]** The closed form of the massless bubble, with `P = p²`. -/
noncomputable def bubbleG (a b P s : ℂ) : ℂ :=
  (Real.pi : ℂ) ^ (s / 2) * P ^ (s / 2 - a - b) *
    (Gamma (a + b - s / 2) * Gamma (s / 2 - a) * Gamma (s / 2 - b)) /
    (Gamma a * Gamma b * Gamma (s - a - b))

/-- **[P0.M2.23]** For `t > 0` and `X ≥ 0`, `(t² X)^c = t^{2c} X^c` (principal powers). -/
theorem ofReal_sq_mul_cpow {t : ℝ} (ht : 0 < t) {X : ℝ} (hX : 0 ≤ X) (c : ℂ) :
    ((t ^ 2 * X : ℝ) : ℂ) ^ c = (t : ℂ) ^ (2 * c) * (X : ℂ) ^ c := by
  rw [ofReal_mul, mul_cpow_ofReal_nonneg (by positivity) hX, ofReal_pow,
    cpow_mul _ (by simp [← ofReal_log ht.le]; positivity) (by simp [← ofReal_log ht.le]; positivity)]
  norm_cast

/-- **[P0.M2.24] Rescaling the bubble integrand:** rescaling the integrand at external momentum
`t p` by `t > 0` gives `t^{−2a−2b}` times the integrand at `p`. -/
theorem rescale_bubbleIntegrand (a b : ℂ) (p : EuclideanSpace ℝ (Fin 1)) {t : ℝ} (ht : 0 < t) :
    rescale (propagatorProduct 1 [(0, 0, a), (t • p, 0, b)]) t =
      ((t : ℂ) ^ (-2 * a - 2 * b)) • propagatorProduct 1 [(0, 0, a), (p, 0, b)] := by
  funext v ρ
  simp only [rescale, propagatorProduct, propagatorIntegrand, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, Pi.smul_apply, smul_eq_mul]
  have e1 : ‖t • v + 0‖ ^ 2 + (t * ρ) ^ 2 + (0 : ℝ) ^ 2 =
      t ^ 2 * (‖v + 0‖ ^ 2 + ρ ^ 2 + (0 : ℝ) ^ 2) := by
    rw [add_zero, add_zero, norm_smul, Real.norm_of_nonneg ht.le]; ring
  have e2 : ‖t • v + t • p‖ ^ 2 + (t * ρ) ^ 2 + (0 : ℝ) ^ 2 =
      t ^ 2 * (‖v + p‖ ^ 2 + ρ ^ 2 + (0 : ℝ) ^ 2) := by
    rw [← smul_add, norm_smul, Real.norm_of_nonneg ht.le]; ring
  rw [e1, e2, ofReal_sq_mul_cpow ht (by positivity), ofReal_sq_mul_cpow ht (by positivity),
    show -2 * a - 2 * b = 2 * -a + 2 * -b by ring, cpow_add _ _ (ofReal_ne_zero.mpr ht.ne')]
  ring

/-- **[P0.M2.15] Homogeneity of the bubble in the external momentum:** for `t > 0`,
`I(a,b)(t p) = t^{s − 2a − 2b} I(a,b)(p)` at every `s`. From the scaling axiom of [P0b] applied to
the good integrand `propagatorProduct 1 [(0,0,a),(p,0,b)]` ([P0.G4a]; `f(t k; t p) = t^{−2a−2b}
f(k; p)`), then from "off a discrete set" to every `s` since both sides are in meromorphic normal
form ([P0.S9b]). Route of `NOTES/blockers/B97.md` (scaling + `p`-derivative). -/
theorem bubbleI_smul (a b : ℂ) (p : EuclideanSpace ℝ (Fin 1)) {t : ℝ} (ht : 0 < t) (s : ℂ) :
    bubbleI a b (t • p) s = (t : ℂ) ^ (s - 2 * a - 2 * b) * bubbleI a b p s := by
  have hadm : ∀ q : EuclideanSpace ℝ (Fin 1),
      propagatorProduct 1 [(0, 0, a), (q, 0, b)] ∈ radialDimReg.admissible 1 :=
    fun q => radialDimReg_propagatorProduct_mem 1 _ (by simp)
  have ht0 : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht.ne'
  have hsc := radialDimReg_scaling 1 _ t ht (hadm (t • p))
  rw [rescale_bubbleIntegrand a b p ht] at hsc
  have hlin := (SplitGood.smul' (splitGood_of_mem_admissible (hadm p)) ((t : ℂ) ^ (-2 * a - 2 * b))).2
  have hG : MeromorphicNFOn
      ((fun s : ℂ => (t : ℂ) ^ (s - 2 * a - 2 * b)) * fun s => bubbleI a b p s) Set.univ := by
    refine (meromorphicNFOn_mul_iff_right_of_analyticOnNhd (fun z _ => ?_)
      (fun z _ => by simp [cpow_def_of_ne_zero ht0, exp_ne_zero])).mpr
      (meromorphicNFOn_splitDR 1 _)
    exact analyticAt_const.cpow (by fun_prop) (ofReal_mem_slitPlane.mpr ht)
  have heq := eq_of_meromorphicNFOn_of_codiscrete (F := fun s => bubbleI a b (t • p) s)
    (meromorphicNFOn_splitDR 1 _) hG
    (by
      filter_upwards [hsc, hlin] with z h1 h2
      have h3 : (t : ℂ) ^ (-z) * bubbleI a b (t • p) z =
          (t : ℂ) ^ (-2 * a - 2 * b) * bubbleI a b p z := h1.symm.trans h2
      simp only [Pi.mul_apply]
      rw [show z - 2 * a - 2 * b = z + (-2 * a - 2 * b) by ring, cpow_add _ _ ht0, mul_assoc,
        ← h3, ← mul_assoc, ← cpow_add _ _ ht0, add_neg_cancel, cpow_zero, one_mul])
  exact congrFun heq s

/-- **[P0.M2.16] Swap symmetry of the bubble:** off a discrete set of `s`,
`I(a,b)(p) = I(b,a)(−p)`. From the translation axiom of [P0b] (translate by `−p`: the integrand
becomes `((v − p)² + ρ²)^{−a} (v² + ρ²)^{−b}`, the product for `(b, a, −p)` in the other order). -/
theorem bubbleI_swap (a b : ℂ) (p : EuclideanSpace ℝ (Fin 1)) :
    ∀ᶠ s in codiscrete ℂ, bubbleI a b p s = bubbleI b a (-p) s := by
  have htr := radialDimReg_translation 1 _ (-p)
    (radialDimReg_propagatorProduct_mem 1 [(0, 0, a), (p, 0, b)] (by simp))
  have e : translate (propagatorProduct 1 [(0, 0, a), (p, 0, b)]) (-p) =
      propagatorProduct 1 [(0, 0, b), (-p, 0, a)] := by
    funext v ρ
    simp only [translate, propagatorProduct, propagatorIntegrand, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, neg_add_cancel_right, add_zero, mul_one]
    rw [mul_comm]
  rw [e] at htr
  filter_upwards [htr] with s hs
  exact hs.symm

/-- **[P0.M2.17] Derivative of the bubble along the external momentum:** off a discrete set
of `s`, `d/dt I(a,b)(t p)` at `t = 1` is `−b [I(a,b) − I(a−1,b+1) + p² I(a,b+1)]`, i.e. the
regulated integral of `∂_t f(k; t p) = −2b p·(k+p) ((k+p)²)^{−b−1} (k²)^{−a}` with
`2 p·(k+p) = (k+p)² − k² + p²`. Differentiation under the split continuation in a parameter
(`NOTES/blockers/B97.md`). Proved from the pointwise derivative [P0.M2.20], linearity [P0.M2.21]
and the TODO helper [P0.M2.22] (`DISFact/DimReg/BubbleDeriv.lean`). -/
theorem bubbleI_hasDerivAt_smul (a b : ℂ) (p : EuclideanSpace ℝ (Fin 1)) :
    ∀ᶠ s in codiscrete ℂ, HasDerivAt (fun t : ℝ => bubbleI a b (t • p) s)
      (-(b * (bubbleI a b p s - bubbleI (a - 1) (b + 1) p s +
        ((‖p‖ ^ 2 : ℝ) : ℂ) * bubbleI a (b + 1) p s))) 1 := by
  filter_upwards [splitDR_hasDerivAt_bubbleFam a b p, splitDR_bubbleDerivIntegrand a b p]
    with s hD he
  rw [he] at hD
  refine hD.congr_deriv ?_
  simp only [bubbleI]
  change _ = -(b * (splitDR 1 _ s - splitDR 1 _ s + _ * splitDR 1 _ s))
  ring

/-- **[P0.M2.5] (TODO) IBP identity `∂_k · k`:** off a discrete set of `s`,
`(s − 2a − b) I(a,b) = b [I(a−1,b+1) − p² I(a,b+1)]`. Needs the transverse IBP for `radialDRAny`
and the parallel IBP for the split pieces (`NOTES/blockers/B97.md`, route 2). Proved from the
homogeneity [P0.M2.15] and the `p`-derivative [P0.M2.17]: `d/dt I(t p)|₁ = (s − 2a − 2b) I`. -/
theorem bubbleI_ibp_left (a b : ℂ) (p : EuclideanSpace ℝ (Fin 1)) :
    ∀ᶠ s in codiscrete ℂ, (s - 2 * a - b) * bubbleI a b p s =
      b * (bubbleI (a - 1) (b + 1) p s - ((‖p‖ ^ 2 : ℝ) : ℂ) * bubbleI a (b + 1) p s) := by
  filter_upwards [bubbleI_hasDerivAt_smul a b p] with s hD
  set γ : ℂ := s - 2 * a - 2 * b
  have hpow : HasDerivAt (fun t : ℝ => (t : ℂ) ^ γ * bubbleI a b p s)
      (γ * bubbleI a b p s) 1 := by
    have h1 : HasDerivAt (fun z : ℂ => z ^ γ) (γ * (1 : ℂ) ^ (γ - 1) * 1) ((1 : ℝ) : ℂ) := by
      have := (hasDerivAt_id ((1 : ℝ) : ℂ)).cpow_const (c := γ) (by simp)
      simpa using this
    have h2 := (h1.comp_ofReal).mul_const (bubbleI a b p s)
    simpa using h2
  have heq : (fun t : ℝ => bubbleI a b (t • p) s) =ᶠ[nhds 1]
      fun t : ℝ => (t : ℂ) ^ γ * bubbleI a b p s := by
    filter_upwards [lt_mem_nhds (show (0 : ℝ) < 1 from one_pos)] with t ht
    exact bubbleI_smul a b p ht s
  have hu := hD.unique (hpow.congr_of_eventuallyEq heq)
  simp only [γ] at hu
  linear_combination -hu

/-- **[P0.M2.6] (TODO) IBP identity `∂_k · (k + p)`:** off a discrete set of `s`,
`(s − a − 2b) I(a,b) = a [I(a+1,b−1) − p² I(a+1,b)]`. Same ingredients as [P0.M2.5]. Proved from
[P0.M2.5] at `(b, a, −p)` and the swap symmetry [P0.M2.16]. -/
theorem bubbleI_ibp_right (a b : ℂ) (p : EuclideanSpace ℝ (Fin 1)) :
    ∀ᶠ s in codiscrete ℂ, (s - a - 2 * b) * bubbleI a b p s =
      a * (bubbleI (a + 1) (b - 1) p s - ((‖p‖ ^ 2 : ℝ) : ℂ) * bubbleI (a + 1) b p s) := by
  filter_upwards [bubbleI_ibp_left b a (-p), bubbleI_swap a b p, bubbleI_swap (a + 1) (b - 1) p,
    bubbleI_swap (a + 1) b p] with s h e1 e2 e3
  rw [norm_neg] at h
  rw [e1, e2, e3]
  linear_combination h

/-- **[P0.M2.7]** The closed form obeys the raising recurrence in `a`: off a discrete set of `s`,
`(s − 2a − 2b)(s − a − b − 1) G(a,b) = −a P (s − 2a − 2) G(a+1,b)`. -/
theorem bubbleG_rec_left (a b P : ℂ) (hP : P ≠ 0) :
    ∀ᶠ s in codiscrete ℂ, (s - 2 * a - 2 * b) * (s - a - b - 1) * bubbleG a b P s =
      -(a * P * (s - 2 * a - 2) * bubbleG (a + 1) b P s) := by
  by_cases ha : a = 0
  · subst ha
    exact Eventually.of_forall fun s => by simp [bubbleG, Gamma_zero]
  filter_upwards [eventually_ne_codiscrete (2 * (a + b)), eventually_ne_codiscrete (2 * a + 2),
    eventually_ne_codiscrete (a + b + 1)] with s h1 h2 h3
  have e1 : Gamma (a + 1 + b - s / 2) = (a + b - s / 2) * Gamma (a + b - s / 2) := by
    rw [show a + 1 + b - s / 2 = (a + b - s / 2) + 1 by ring]
    exact Gamma_add_one _ (fun h => h1 (by linear_combination -2 * h))
  have e2 : Gamma (s / 2 - a) = (s / 2 - (a + 1)) * Gamma (s / 2 - (a + 1)) := by
    rw [show s / 2 - a = (s / 2 - (a + 1)) + 1 by ring]
    exact Gamma_add_one _ (fun h => h2 (by linear_combination 2 * h))
  have e3 : Gamma (a + 1) = a * Gamma a := Gamma_add_one a ha
  have hc : s - (a + 1) - b ≠ 0 := fun h => h3 (by linear_combination h)
  have e4 : Gamma (s - a - b) = (s - (a + 1) - b) * Gamma (s - (a + 1) - b) := by
    rw [show s - a - b = (s - (a + 1) - b) + 1 by ring]
    exact Gamma_add_one _ hc
  have e5 : P ^ (s / 2 - a - b) = P ^ (s / 2 - (a + 1) - b) * P := by
    rw [show s / 2 - a - b = (s / 2 - (a + 1) - b) + 1 by ring, cpow_add _ _ hP, cpow_one]
  unfold bubbleG
  rw [e2, e4, e5, e1, e3]
  by_cases hD : Gamma a * Gamma b * Gamma (s - (a + 1) - b) = 0
  · have d1 : Gamma a * Gamma b * ((s - (a + 1) - b) * Gamma (s - (a + 1) - b)) = 0 := by
      rw [show Gamma a * Gamma b * ((s - (a + 1) - b) * Gamma (s - (a + 1) - b)) =
        (s - (a + 1) - b) * (Gamma a * Gamma b * Gamma (s - (a + 1) - b)) by ring, hD, mul_zero]
    have d2 : a * Gamma a * Gamma b * Gamma (s - (a + 1) - b) = 0 := by
      rw [mul_assoc, mul_assoc, ← mul_assoc (Gamma a), hD, mul_zero]
    rw [d1, d2, div_zero, div_zero]
    ring
  · have hA : Gamma a ≠ 0 := fun h => hD (by rw [h]; ring)
    have hB : Gamma b ≠ 0 := fun h => hD (by rw [h]; ring)
    have hW : Gamma (s - (a + 1) - b) ≠ 0 := fun h => hD (by rw [h]; ring)
    field_simp
    ring

/-- **[P0.M2.8]** The closed form is symmetric in the exponents. -/
theorem bubbleG_symm (a b P s : ℂ) : bubbleG a b P s = bubbleG b a P s := by
  unfold bubbleG
  rw [show s / 2 - b - a = s / 2 - a - b by ring, show b + a - s / 2 = a + b - s / 2 by ring,
    show s - b - a = s - a - b by ring]
  ring

/-- **[P0.M2.9]** The closed form obeys the raising recurrence in `b`: off a discrete set of `s`,
`(s − 2a − 2b)(s − a − b − 1) G(a,b) = −b P (s − 2b − 2) G(a,b+1)`. -/
theorem bubbleG_rec_right (a b P : ℂ) (hP : P ≠ 0) :
    ∀ᶠ s in codiscrete ℂ, (s - 2 * a - 2 * b) * (s - a - b - 1) * bubbleG a b P s =
      -(b * P * (s - 2 * b - 2) * bubbleG a (b + 1) P s) := by
  filter_upwards [bubbleG_rec_left b a P hP] with s h
  rw [bubbleG_symm a b, bubbleG_symm a (b + 1)]
  linear_combination h

/-- **[P0.M2.10]** The bubble obeys the raising recurrence in `a` (from [P0.M2.5], [P0.M2.6]):
off a discrete set of `s`, `(s − 2a − 2b)(s − a − b − 1) I(a,b) = −a p² (s − 2a − 2) I(a+1,b)`. -/
theorem bubbleI_rec_left (a b : ℂ) (p : EuclideanSpace ℝ (Fin 1)) :
    ∀ᶠ s in codiscrete ℂ, (s - 2 * a - 2 * b) * (s - a - b - 1) * bubbleI a b p s =
      -(a * ((‖p‖ ^ 2 : ℝ) : ℂ) * (s - 2 * a - 2) * bubbleI (a + 1) b p s) := by
  have h1 := bubbleI_ibp_left (a + 1) (b - 1) p
  simp only [add_sub_cancel_right, sub_add_cancel] at h1
  filter_upwards [bubbleI_ibp_right a b p, h1] with s h2 h1
  linear_combination (s - 2 * a - b - 1) * h2 + a * h1

/-- **[P0.M2.11]** The bubble obeys the raising recurrence in `b` (from [P0.M2.5], [P0.M2.6]):
off a discrete set of `s`, `(s − 2a − 2b)(s − a − b − 1) I(a,b) = −b p² (s − 2b − 2) I(a,b+1)`. -/
theorem bubbleI_rec_right (a b : ℂ) (p : EuclideanSpace ℝ (Fin 1)) :
    ∀ᶠ s in codiscrete ℂ, (s - 2 * a - 2 * b) * (s - a - b - 1) * bubbleI a b p s =
      -(b * ((‖p‖ ^ 2 : ℝ) : ℂ) * (s - 2 * b - 2) * bubbleI a (b + 1) p s) := by
  have h2 := bubbleI_ibp_right (a - 1) (b + 1) p
  simp only [add_sub_cancel_right, sub_add_cancel] at h2
  filter_upwards [bubbleI_ibp_left a b p, h2] with s h1 h2
  linear_combination (s - a - 2 * b - 1) * h1 + b * h2

/-- **[P0.M2.12]** Lowering step: if the recurrences hold for `I` and `G` and `I = G` at
`(a + 1, b)` (resp. `(a, b + 1)`), then `I = G` at `(a, b)`, off a discrete set of `s`. -/
theorem bubble_eq_of_rec {a b c P : ℂ} {Ia Ib Ga Gb : ℂ → ℂ}
    (hI : ∀ᶠ s in codiscrete ℂ, (s - 2 * a - 2 * b) * (s - a - b - 1) * Ia s =
      -(c * P * (s - 2 * a - 2) * Ib s))
    (hG : ∀ᶠ s in codiscrete ℂ, (s - 2 * a - 2 * b) * (s - a - b - 1) * Ga s =
      -(c * P * (s - 2 * a - 2) * Gb s))
    (hIG : ∀ᶠ s in codiscrete ℂ, Ib s = Gb s) :
    ∀ᶠ s in codiscrete ℂ, Ia s = Ga s := by
  filter_upwards [hI, hG, hIG, eventually_ne_codiscrete (2 * a + 2 * b),
    eventually_ne_codiscrete (a + b + 1)] with s hI hG hIG n1 n2
  have hc : (s - 2 * a - 2 * b) * (s - a - b - 1) ≠ 0 :=
    mul_ne_zero (fun h => n1 (by linear_combination h)) (fun h => n2 (by linear_combination h))
  exact mul_left_cancel₀ hc (by rw [hI, hG, hIG])

/-- **[P0.M2.13]** Same as [P0.M2.12] with the raised exponent's coefficient in the `b` slot:
used for the recurrence in `b`. -/
theorem bubble_eq_of_rec_right {a b P : ℂ} {Ia Ib Ga Gb : ℂ → ℂ}
    (hI : ∀ᶠ s in codiscrete ℂ, (s - 2 * a - 2 * b) * (s - a - b - 1) * Ia s =
      -(b * P * (s - 2 * b - 2) * Ib s))
    (hG : ∀ᶠ s in codiscrete ℂ, (s - 2 * a - 2 * b) * (s - a - b - 1) * Ga s =
      -(b * P * (s - 2 * b - 2) * Gb s))
    (hIG : ∀ᶠ s in codiscrete ℂ, Ib s = Gb s) :
    ∀ᶠ s in codiscrete ℂ, Ia s = Ga s := by
  filter_upwards [hI, hG, hIG, eventually_ne_codiscrete (2 * a + 2 * b),
    eventually_ne_codiscrete (a + b + 1)] with s hI hG hIG n1 n2
  have hc : (s - 2 * a - 2 * b) * (s - a - b - 1) ≠ 0 :=
    mul_ne_zero (fun h => n1 (by linear_combination h)) (fun h => n2 (by linear_combination h))
  exact mul_left_cancel₀ hc (by rw [hI, hG, hIG])

/-- **[P0.M2.14]** The massless bubble for all exponents, from the strip [P0.G3] and the
recurrences [P0.M2.7]–[P0.M2.11] (so modulo the TODO IBP identities [P0.M2.5], [P0.M2.6]). -/
theorem bubbleI_eq_bubbleG (a b : ℂ) (p : EuclideanSpace ℝ (Fin 1)) (hp : p ≠ 0) :
    ∀ᶠ s in codiscrete ℂ, bubbleI a b p s = bubbleG a b ((‖p‖ ^ 2 : ℝ) : ℂ) s := by
  set P : ℂ := ((‖p‖ ^ 2 : ℝ) : ℂ) with hPdef
  have hP : P ≠ 0 := by
    have : 0 < ‖p‖ ^ 2 := pow_pos (norm_pos_iff.mpr hp) 2
    rw [hPdef]
    exact_mod_cast this.ne'
  -- lowering in `a` by `n` steps, for any `b`
  have downA : ∀ (n : ℕ) (a b : ℂ),
      (∀ᶠ s in codiscrete ℂ, bubbleI (a + n) b p s = bubbleG (a + n) b P s) →
      ∀ᶠ s in codiscrete ℂ, bubbleI a b p s = bubbleG a b P s := by
    intro n
    induction n with
    | zero => intro a b h; simpa using h
    | succ n ih =>
      intro a b h
      refine ih a b (bubble_eq_of_rec (bubbleI_rec_left (a + n) b p)
        (bubbleG_rec_left (a + n) b P hP) ?_)
      simpa [add_assoc] using h
  have downB : ∀ (n : ℕ) (a b : ℂ),
      (∀ᶠ s in codiscrete ℂ, bubbleI a (b + n) p s = bubbleG a (b + n) P s) →
      ∀ᶠ s in codiscrete ℂ, bubbleI a b p s = bubbleG a b P s := by
    intro n
    induction n with
    | zero => intro a b h; simpa using h
    | succ n ih =>
      intro a b h
      refine ih a b (bubble_eq_of_rec_right (bubbleI_rec_right a (b + n) p)
        (bubbleG_rec_right a (b + n) P hP) ?_)
      simpa [add_assoc] using h
  have hm : 0 < (a + ((⌈-a.re⌉₊ + 1 : ℕ) : ℂ)).re := by
    have := Nat.le_ceil (-a.re)
    simp only [add_re, natCast_re]
    push_cast
    linarith
  have hn : 0 < (b + ((⌈-b.re⌉₊ + 1 : ℕ) : ℂ)).re := by
    have := Nat.le_ceil (-b.re)
    simp only [add_re, natCast_re]
    push_cast
    linarith
  exact downA (⌈-a.re⌉₊ + 1) a b (downB (⌈-b.re⌉₊ + 1) _ b
    (splitGood_masslessBubble_aux hm hn p hp).2)

end DISFact.DR
