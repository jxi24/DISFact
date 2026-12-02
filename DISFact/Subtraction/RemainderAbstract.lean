import DISFact.Subtraction.Identity

/-!
# Chapter 7 — Subtractions: the remainder bound (P3), abstractly

The mechanism of P3 for an arbitrary measure space `α`, integrands `α → ℂ`, a finite poset `ι` of
additive (in particular linear) approximators `T_R`, a collinear scale `λ*`, accuracy exponents
`a, b` and an envelope `E ≥ 0`, all depending on a parameter `Q` that tends to a filter `l`.
Nothing here depends on the graph or region chapters (in the style of `Subtraction.Identity`
for P2), so these results do not depend on the TODO-defs `disIntegrand`, `approx`,
`regionScale`, `cutMeasure`. `Subtraction.Remainder` derives `remainder_bound` from [P3.A].

Mechanism (Collins 2011 §10.7): the remainder is the collinear-subtracted integrand minus the
maximal-region terms ([P3.A.3]), so the collinear bound gives `|r| ≤ 2 C_c A E`; the hard bound
gives `|r| ≤ C_h B E`; together `|r| ≤ K σ min(A, B) E` ([P3.d]), integrated against the measure
with the power counting hypothesis ([P3.c]).
-/

namespace DISFact

open Filter Asymptotics MeasureTheory Finset

/-- **[P3.c] Integrating a signed pointwise bound:** if `‖f‖ ≤ K σ g` a.e. with `K ≥ 0`,
`|σ| ≤ 1` and `g` integrable, then `‖∫ f‖ ≤ K ‖∫ g‖`. (The sign `σ` is needed because nothing
fixes the sign of the H5 constants or of the accuracy weight.) -/
theorem norm_integral_le_of_signed_bound {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℂ} {g : α → ℝ} {K σ : ℝ} (hK : 0 ≤ K) (hσ : |σ| ≤ 1) (hg : Integrable g μ)
    (h : ∀ᵐ ℓ ∂μ, ‖f ℓ‖ ≤ K * (σ * g ℓ)) : ‖∫ ℓ, f ℓ ∂μ‖ ≤ K * ‖∫ ℓ, g ℓ ∂μ‖ := by
  calc ‖∫ ℓ, f ℓ ∂μ‖ ≤ ∫ ℓ, K * (σ * g ℓ) ∂μ :=
        norm_integral_le_of_norm_le ((hg.const_mul σ).const_mul K) h
    _ = K * (σ * ∫ ℓ, g ℓ ∂μ) := by rw [integral_const_mul, integral_const_mul]
    _ ≤ K * ‖∫ ℓ, g ℓ ∂μ‖ := by
        refine mul_le_mul_of_nonneg_left ?_ hK
        rw [Real.norm_eq_abs]
        calc σ * ∫ ℓ, g ℓ ∂μ ≤ |σ * ∫ ℓ, g ℓ ∂μ| := le_abs_self _
          _ = |σ| * |∫ ℓ, g ℓ ∂μ| := abs_mul _ _
          _ ≤ 1 * |∫ ℓ, g ℓ ∂μ| := mul_le_mul_of_nonneg_right hσ (abs_nonneg _)
          _ = _ := one_mul _

/-- **[P3.d] Pointwise combination** of the two H5 bounds: from `n ≤ 2 C_c A E` (collinear) and
`n ≤ C_h B E` (hard), with `E ≥ 0`, get `n ≤ K σ min(A, B) E` for constants `K ≥ 0`, `|σ| ≤ 1`
depending only on `C_c, C_h`. No sign of `A, B, C_c, C_h` is assumed. -/
theorem pointwise_two (Cc Ch : ℝ) : ∃ K σ : ℝ, 0 ≤ K ∧ |σ| ≤ 1 ∧
    ∀ nr A B E : ℝ, 0 ≤ nr → 0 ≤ E → nr ≤ 2 * (Cc * A * E) → nr ≤ Ch * B * E →
      nr ≤ K * (σ * (min A B * E)) := by
  by_cases hc : Cc ≤ 0
  · refine ⟨-2 * Cc, -1, by linarith, by norm_num, fun nr A B E _ hE h1 _ => ?_⟩
    have hm : min A B * E ≤ A * E := mul_le_mul_of_nonneg_right (min_le_left A B) hE
    nlinarith
  by_cases hh : Ch ≤ 0
  · refine ⟨-Ch, -1, by linarith, by norm_num, fun nr A B E _ hE _ h2 => ?_⟩
    have hm : min A B * E ≤ B * E := mul_le_mul_of_nonneg_right (min_le_right A B) hE
    nlinarith
  push Not at hc hh
  refine ⟨2 * Cc + Ch, 1, by linarith, by norm_num, fun nr A B E hn hE h1 h2 => ?_⟩
  have hu : 0 ≤ A * E := by nlinarith
  have hv : 0 ≤ B * E := by nlinarith
  rw [one_mul, min_mul_of_nonneg _ _ hE, mul_min_of_nonneg _ _ (by linarith)]
  exact le_min (by nlinarith) (by nlinarith)

namespace Subtraction

variable {ι M : Type*} [PartialOrder ι] [Fintype ι] [AddCommGroup M]

/-- **[P3.A.d1] Collinear-subtracted term** `Γ − ∑_{R not maximal} C_R Γ` (abstract form of
[RG.15a]). -/
noncomputable def collinearPart (T : ι → M →+ M) (Γ : M) : M :=
  open Classical in
  Γ - ∑ R ∈ univ.filter (fun R : ι => ¬ IsMax R), subtractionTerm T Γ R

/-- **[P3.A.d2] Maximal-region terms** `∑_{R maximal} C_R Γ` (abstract form of [RG.15b]). -/
noncomputable def maximalPart (T : ι → M →+ M) (Γ : M) : M :=
  open Classical in
  ∑ R ∈ univ.filter (fun R : ι => IsMax R), subtractionTerm T Γ R

/-- **[P3.A.3]** The remainder is the collinear-subtracted term minus the maximal-region terms
(abstract form of [RG.15c]). -/
theorem remainder_eq_collinearPart_sub_maximalPart (T : ι → M →+ M) (Γ : M) :
    remainder T Γ = collinearPart T Γ - maximalPart T Γ := by
  classical
  rw [remainder, collinearPart, maximalPart,
    ← Finset.sum_filter_add_sum_filter_not univ (fun R : ι => IsMax R)]
  abel

variable {α β : Type*} [MeasurableSpace α]

/-- **[P3.A.1] Abstract remainder bound, weight form.** Let `T_Q` be additive approximators on a
finite poset of regions, `Γ_Q` integrands, `E ≥ 0` an envelope and `A, B` accuracy weights, all
depending on `Q → l`. If `min(A, B) E` is eventually integrable with integral `O(g)` (H4), the
collinear-subtracted term and the maximal-region terms are `≤ C A E` a.e., and the remainder is
`≤ C B E` a.e. (H5), then `∫ (Γ_Q − ∑_R C_R Γ_Q) = O(g)`. -/
theorem remainder_isBigO_of_weights {l : Filter β} (μ : Measure α)
    (T : β → ι → (α → ℂ) →+ (α → ℂ)) (Γ : β → α → ℂ) (A B E : β → α → ℝ) (g : β → ℝ)
    (hE : ∀ Q ℓ, 0 ≤ E Q ℓ)
    (hint : ∀ᶠ Q in l, Integrable (fun ℓ => min (A Q ℓ) (B Q ℓ) * E Q ℓ) μ)
    (hO : (fun Q => ∫ ℓ, min (A Q ℓ) (B Q ℓ) * E Q ℓ ∂μ) =O[l] g)
    (hcol : ∃ C : ℝ, ∀ᶠ Q in l, ∀ᵐ ℓ ∂μ,
      ‖collinearPart (T Q) (Γ Q) ℓ‖ ≤ C * A Q ℓ * E Q ℓ ∧
      ‖maximalPart (T Q) (Γ Q) ℓ‖ ≤ C * A Q ℓ * E Q ℓ)
    (hhard : ∃ C : ℝ, ∀ᶠ Q in l, ∀ᵐ ℓ ∂μ, ‖remainder (T Q) (Γ Q) ℓ‖ ≤ C * B Q ℓ * E Q ℓ) :
    (fun Q => ∫ ℓ, remainder (T Q) (Γ Q) ℓ ∂μ) =O[l] g := by
  obtain ⟨Cc, hCc⟩ := hcol
  obtain ⟨Ch, hCh⟩ := hhard
  obtain ⟨K, σ, hK, hσ, hb⟩ := pointwise_two Cc Ch
  refine IsBigO.trans ?_ hO
  refine IsBigO.of_bound K ?_
  filter_upwards [hCc, hCh, hint] with Q hc hh hiQ
  refine norm_integral_le_of_signed_bound hK hσ hiQ ?_
  filter_upwards [hc, hh] with ℓ h1 h2
  refine hb _ _ _ _ (norm_nonneg _) (hE Q ℓ) ?_ h2
  rw [remainder_eq_collinearPart_sub_maximalPart, Pi.sub_apply]
  linarith [norm_sub_le (collinearPart (T Q) (Γ Q) ℓ) (maximalPart (T Q) (Γ Q) ℓ), h1.1, h1.2]

/-- **[P3.A] Abstract remainder bound** (P3 for an arbitrary measure, integrand, finite poset of
additive approximators, collinear scale `λ*`, exponents `a, b` and envelope `E ≥ 0`). If the
envelope weighted by `min((λ*/Q)^a, (m/λ*)^b)` is eventually integrable with integral `O(g)`
(abstract H4), the collinear-subtracted term and the maximal-region terms are
`≤ C (λ*/Q)^a E` a.e., and the remainder is `≤ C (m/λ*)^b E` a.e. (abstract H5), then the
integral of the remainder `Γ_Q − ∑_R C_R Γ_Q` is `O(g)`. -/
theorem remainder_isBigO_abstract {l : Filter ℝ} (μ : Measure α)
    (T : ℝ → ι → (α → ℂ) →+ (α → ℂ)) (Γ : ℝ → α → ℂ) (lam E : ℝ → α → ℝ) (m a b : ℝ)
    (g : ℝ → ℝ) (hE : ∀ Q ℓ, 0 ≤ E Q ℓ)
    (hint : ∀ᶠ Q in l,
      Integrable (fun ℓ => min ((lam Q ℓ / Q) ^ a) ((m / lam Q ℓ) ^ b) * E Q ℓ) μ)
    (hO : (fun Q => ∫ ℓ, min ((lam Q ℓ / Q) ^ a) ((m / lam Q ℓ) ^ b) * E Q ℓ ∂μ) =O[l] g)
    (hcol : ∃ C : ℝ, ∀ᶠ Q in l, ∀ᵐ ℓ ∂μ,
      ‖collinearPart (T Q) (Γ Q) ℓ‖ ≤ C * (lam Q ℓ / Q) ^ a * E Q ℓ ∧
      ‖maximalPart (T Q) (Γ Q) ℓ‖ ≤ C * (lam Q ℓ / Q) ^ a * E Q ℓ)
    (hhard : ∃ C : ℝ, ∀ᶠ Q in l, ∀ᵐ ℓ ∂μ,
      ‖remainder (T Q) (Γ Q) ℓ‖ ≤ C * (m / lam Q ℓ) ^ b * E Q ℓ) :
    (fun Q => ∫ ℓ, remainder (T Q) (Γ Q) ℓ ∂μ) =O[l] g :=
  remainder_isBigO_of_weights μ T Γ (fun Q ℓ => (lam Q ℓ / Q) ^ a) (fun Q ℓ => (m / lam Q ℓ) ^ b)
    E g hE hint hO hcol hhard

end Subtraction

end DISFact
