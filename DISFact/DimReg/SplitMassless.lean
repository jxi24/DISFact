import DISFact.DimReg.SplitMassive
import DISFact.DimReg.SplitBubble

/-!
# Chapter 2 — Massless propagator products: reductions (P0.G4 helpers)

Helpers for [P0.G4] / [P0.G4a] (`OpenTasks.lean`, issue #46). This file collects the structural
reductions, which do not need the infrared analysis at the massless singular points:

* goodness depends only on the values at `ρ > 0` ([P0.G4.h1]–[P0.G4.h3]);
* every transverse profile of a complex-mass product (masses in `complexMassDomain`, so `μᵢ = 0`
  is allowed) is radially admissible ([P0.G4.h4]–[P0.G4.h6]);
* translation and rescaling map complex-mass products to constant multiples of complex-mass
  products ([P0.G4.h7]–[P0.G4.h9]);
* a stable radius follows from continuations at one radius and meromorphic annulus pieces
  ([P0.G4.h10]).
-/

namespace DISFact.DR

open Complex MeasureTheory Set Filter Topology

variable {r : ℕ}

/-! ### Goodness depends only on `ρ > 0` -/

/-- **[P0.G4.h1]** The transverse continuation depends only on the values at `ρ > 0`. -/
theorem transverseDR_congr_pos {f g : DRIntegrand r}
    (h : ∀ v, EqOn (f v) (g v) (Ioi 0)) (s : ℂ) :
    transverseDR s r f = transverseDR s r g := by
  funext v
  rw [transverseDR, transverseDR, radialDRAny_congr (h v)]

/-- **[P0.G4.h2]** Stable radii depend only on the values at `ρ > 0`. -/
theorem stableRadius_congr_pos {f g : DRIntegrand r}
    (h : ∀ v, EqOn (f v) (g v) (Ioi 0)) {R₀ : ℝ} (hf : StableRadius r f R₀) :
    StableRadius r g R₀ := by
  have ht : ∀ s, transverseDR s r f = transverseDR s r g := transverseDR_congr_pos h
  have hp : ∀ A, pieceIntegral r f A = pieceIntegral r g A := fun A => by
    funext s; simp only [pieceIntegral, ht s]
  have hc : ∀ A H G, ContinuesPiece r f A H G ↔ ContinuesPiece r g A H G := fun A H G => by
    simp only [ContinuesPiece, ht, hp]
  have hIR : ∀ R G, IRContinues r f R G ↔ IRContinues r g R G := fun R G => by
    simp only [IRContinues, hc]
  have hUV : ∀ R G, UVContinues r f R G ↔ UVContinues r g R G := fun R G => by
    simp only [UVContinues, hc]
  have hir : ∀ R, irValue r f R = irValue r g R := fun R => by
    have : IRContinues r f R = IRContinues r g R := funext fun G => propext (hIR R G)
    unfold irValue; rw [this]
  have huv : ∀ R, uvValue r f R = uvValue r g R := fun R => by
    have : UVContinues r f R = UVContinues r g R := funext fun G => propext (hUV R G)
    unfold uvValue; rw [this]
  have hsv : ∀ R, splitValue r f R = splitValue r g R := fun R => by
    simp only [splitValue, hir, huv]
  refine ⟨hf.1, fun R hR => ?_⟩
  obtain ⟨⟨G₁, h₁⟩, ⟨G₂, h₂⟩, e⟩ := hf.2 R hR
  exact ⟨⟨G₁, (hIR R G₁).mp h₁⟩, ⟨G₂, (hUV R G₂).mp h₂⟩, by rw [← hsv, ← hsv, e]⟩

/-- **[P0.G4.h3]** Goodness depends only on the values at `ρ > 0`. -/
theorem SplitGood.congr_pos {f g : DRIntegrand r} (hf : SplitGood r f)
    (h : ∀ v, EqOn (f v) (g v) (Ioi 0)) : SplitGood r g := by
  obtain ⟨⟨R₀, hR⟩, ha⟩ := hf
  exact ⟨⟨R₀, stableRadius_congr_pos h hR⟩, fun v => by
    obtain ⟨A⟩ := ha v
    exact ⟨A.congr (h v)⟩⟩

/-! ### Radial admissibility of every transverse profile -/

/-- **[P0.G4.h4]** For `X ∈ complexMassDomain`, the profile `ρ ↦ (ρ² + X)^{−b}` is radially
admissible: a massive propagator if `X ≠ 0`, the scaleless power `ρ^{−2b}` if `X = 0`. -/
theorem nonempty_radialAdmissible_cmdFactor {X : ℂ} (hX : X ∈ complexMassDomain) (b : ℂ) :
    Nonempty (RadialAdmissible fun ρ : ℝ => ((ρ : ℂ) ^ 2 + X) ^ (-b)) := by
  by_cases h0 : X = 0
  · subst h0
    refine ⟨(scalelessAdmissible (-2 * b)).congr fun ρ (hρ : 0 < ρ) => ?_⟩
    simp only [add_zero]
    rw [show -2 * b = ((2 : ℝ) : ℂ) * (-b) by push_cast; ring, cpow_mul_ofReal_nonneg hρ.le]
    norm_num
  · have hs := mem_slitPlane_of_mem_lowerSlit (mem_lowerSlit_of_mem_complexMassDomain hX h0)
    exact ⟨(propagatorAdmissibleC 0 b hs).congr fun ρ _ => by simp [propagatorRadialC]⟩

/-- **[P0.G4.h5]** `complexMassDomain` is closed under adding a non-negative real. -/
theorem ofReal_add_mem_complexMassDomain {μ : ℂ} (hμ : μ ∈ complexMassDomain) {x : ℝ}
    (hx : 0 ≤ x) : (x : ℂ) + μ ∈ complexMassDomain := by
  rcases hμ with h | ⟨h1, h2⟩
  · left; simpa using h
  · right; constructor
    · simpa using h1
    · simp; linarith

/-- **[P0.G4.h6] Every transverse profile of a complex-mass product is radially admissible**
(masses in `complexMassDomain`, any powers). -/
theorem nonempty_radialAdmissible_propagatorProductC (l : List (EuclideanSpace ℝ (Fin r) × ℂ × ℂ))
    (hl : ∀ t ∈ l, t.2.1 ∈ complexMassDomain) (v : EuclideanSpace ℝ (Fin r)) :
    Nonempty (RadialAdmissible (propagatorProductC r l v)) := by
  induction l with
  | nil => exact ⟨(scalelessAdmissible 0).congr fun ρ _ => by simp [propagatorProductC]⟩
  | cons t l ih =>
    obtain ⟨A⟩ := ih fun t' ht' => hl t' (List.mem_cons_of_mem _ ht')
    obtain ⟨B⟩ := nonempty_radialAdmissible_cmdFactor
      (ofReal_add_mem_complexMassDomain (hl t List.mem_cons_self) (sq_nonneg ‖v + t.1‖)) t.2.2
    refine ⟨(B.mul A).congr fun ρ _ => ?_⟩
    change ((ρ : ℂ) ^ 2 + (((‖v + t.1‖ ^ 2 : ℝ) : ℂ) + t.2.1)) ^ (-t.2.2) *
        propagatorProductC r l v ρ = propagatorProductC r (t :: l) v ρ
    simp only [propagatorProductC, List.map_cons, List.prod_cons, propagatorIntegrandC]
    congr 2
    push_cast; ring

/-! ### Translation and rescaling -/

/-- **[P0.G4.h7]** Dividing by a positive real keeps `complexMassDomain`. -/
theorem div_ofReal_mem_complexMassDomain {z : ℂ} (hz : z ∈ complexMassDomain) {c : ℝ}
    (hc : 0 < c) : z / (c : ℂ) ∈ complexMassDomain := by
  rcases hz with h | ⟨h1, h2⟩
  · left; rw [div_ofReal_im]; exact div_neg_of_neg_of_pos h hc
  · right; rw [div_ofReal_im, div_ofReal_re, h1]; exact ⟨zero_div _, div_nonneg h2 hc.le⟩

/-- **[P0.G4.h8] Translation and rescaling of a complex-mass product** (masses in
`complexMassDomain`): for `c > 0`, `f(c(v + q), cρ)` is `∏ᵢ (c²)^{−bᵢ}` times the product with
momenta `q + pᵢ/c` and masses `μᵢ/c²`. -/
theorem translate_rescale_propagatorProductC_cmd (l : List (EuclideanSpace ℝ (Fin r) × ℂ × ℂ))
    (hl : ∀ t ∈ l, t.2.1 ∈ complexMassDomain) {c : ℝ} (hc : 0 < c)
    (q : EuclideanSpace ℝ (Fin r)) :
    translate (rescale (propagatorProductC r l) c) q =
      (l.map fun t => ((c ^ 2 : ℝ) : ℂ) ^ (-t.2.2)).prod •
        propagatorProductC r
          (l.map fun t => (q + c⁻¹ • t.1, t.2.1 / ((c ^ 2 : ℝ) : ℂ), t.2.2)) := by
  have hc2 : (0 : ℝ) < c ^ 2 := by positivity
  funext v ρ
  simp only [translate, rescale, propagatorProductC, Pi.smul_apply, smul_eq_mul, List.map_map]
  rw [← List.prod_map_mul]
  congr 1
  refine List.map_congr_left fun t ht => ?_
  simp only [Function.comp_def, propagatorIntegrandC]
  have hsm : c • (v + q) + t.1 = c • (v + (q + c⁻¹ • t.1)) := by
    rw [smul_add, smul_add, smul_add, smul_smul, mul_inv_cancel₀ hc.ne', one_smul, add_assoc]
  have hnorm : ‖c • (v + q) + t.1‖ ^ 2 + (c * ρ) ^ 2 =
      c ^ 2 * (‖v + (q + c⁻¹ • t.1)‖ ^ 2 + ρ ^ 2) := by
    rw [hsm, norm_smul, Real.norm_eq_abs, abs_of_pos hc]; ring
  rw [hnorm]
  have hsplit : ((c ^ 2 * (‖v + (q + c⁻¹ • t.1)‖ ^ 2 + ρ ^ 2) : ℝ) : ℂ) + t.2.1 =
      ((c ^ 2 : ℝ) : ℂ) *
        (((‖v + (q + c⁻¹ • t.1)‖ ^ 2 + ρ ^ 2 : ℝ) : ℂ) + t.2.1 / ((c ^ 2 : ℝ) : ℂ)) := by
    have : ((c ^ 2 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr hc2.ne'
    rw [ofReal_mul, mul_add, mul_div_cancel₀ _ this]
  rw [hsplit]
  by_cases h0 : t.2.1 = 0
  · rw [h0, zero_div, add_zero, mul_cpow_ofReal_nonneg hc2.le (by positivity)]
  · have hX : ((‖v + (q + c⁻¹ • t.1)‖ ^ 2 + ρ ^ 2 : ℝ) : ℂ) + t.2.1 / ((c ^ 2 : ℝ) : ℂ) ∈
        lowerSlit :=
      ofReal_add_mem_lowerSlit (div_ofReal_mem_lowerSlit
        (mem_lowerSlit_of_mem_complexMassDomain (hl t ht) h0) hc2) (by positivity)
    rw [mul_cpow_of_mem_lowerSlit (by rw [ofReal_re]; exact hc2.le) (by rw [ofReal_im])
      (ofReal_ne_zero.mpr hc2.ne') hX]

/-- **[P0.G4.h9] Reduction to untranslated, unrescaled products.** If every complex-mass product
with masses in `complexMassDomain` is good, so is every translated, rescaled one. -/
theorem splitGood_translate_rescale_of_cmd
    (H : ∀ l : List (EuclideanSpace ℝ (Fin r) × ℂ × ℂ), (∀ t ∈ l, t.2.1 ∈ complexMassDomain) →
      SplitGood r (propagatorProductC r l))
    (l : List (EuclideanSpace ℝ (Fin r) × ℂ × ℂ)) (hl : ∀ t ∈ l, t.2.1 ∈ complexMassDomain)
    {c : ℝ} (hc : 0 < c) (q : EuclideanSpace ℝ (Fin r)) :
    SplitGood r (translate (rescale (propagatorProductC r l) c) q) := by
  have hc2 : (0 : ℝ) < c ^ 2 := by positivity
  rw [translate_rescale_propagatorProductC_cmd l hl hc q]
  refine (goodSubmodule r).smul_mem _ (H _ ?_)
  simp only [List.mem_map]
  rintro _ ⟨t, ht, rfl⟩
  exact div_ofReal_mem_complexMassDomain (hl t ht) hc2

/-! ### A stable radius from one radius and the annuli -/

/-- **[P0.G4.h10] Stable radius from continuations at one radius.** If the IR and UV pieces have
continuations `G₁`, `G₂` at the radius `R₀ > 0`, and for every `R ≥ R₀` the annulus piece
`R₀ ≤ |v| < R` is, off a discrete set of `s`, a convergent integral equal to a meromorphic `H`,
then `R₀` is a stable radius and the regulated value is `G₁ + G₂` off a discrete set. -/
theorem stableRadius_of_annulus {f : DRIntegrand r} {R₀ : ℝ} (hR₀ : 0 < R₀) {G₁ G₂ : ℂ → ℂ}
    (h₁ : IRContinues r f R₀ G₁) (h₂ : UVContinues r f R₀ G₂)
    (hann : ∀ R, R₀ ≤ R → ∃ H : ℂ → ℂ, MeromorphicOn H univ ∧ ∀ᶠ s in codiscrete ℂ,
      IntegrableOn (transverseDR s r f) (Metric.ball 0 R \ Metric.ball 0 R₀) ∧
        H s = ∫ v in Metric.ball 0 R \ Metric.ball 0 R₀, transverseDR s r f v) :
    StableRadius r f R₀ ∧ splitDR r f =ᶠ[codiscrete ℂ] G₁ + G₂ := by
  refine splitDR_of_pieces hR₀ fun R hR => ?_
  obtain ⟨H, hH, hHe⟩ := hann R hR
  obtain ⟨σ₁, hG₁, e₁⟩ := h₁
  obtain ⟨σ₂, hG₂, e₂⟩ := h₂
  set D := Metric.ball (0 : EuclideanSpace ℝ (Fin r)) R \ Metric.ball 0 R₀
  have hsub : Metric.ball (0 : EuclideanSpace ℝ (Fin r)) R₀ ⊆ Metric.ball 0 R :=
    Metric.ball_subset_ball hR
  have hU1 : Metric.ball (0 : EuclideanSpace ℝ (Fin r)) R = Metric.ball 0 R₀ ∪ D :=
    (union_sdiff_cancel hsub).symm
  have hU2 : (Metric.ball (0 : EuclideanSpace ℝ (Fin r)) R₀)ᶜ = (Metric.ball 0 R)ᶜ ∪ D := by
    ext v; simp only [mem_compl_iff, mem_union, Set.mem_sdiff, D]; have := @hsub v; tauto
  have hD : MeasurableSet D := Metric.isOpen_ball.measurableSet.diff
    Metric.isOpen_ball.measurableSet
  have hdisj1 : Disjoint (Metric.ball (0 : EuclideanSpace ℝ (Fin r)) R₀) D := disjoint_sdiff_right
  have hdisj2 : Disjoint (Metric.ball (0 : EuclideanSpace ℝ (Fin r)) R)ᶜ D :=
    disjoint_compl_left.mono_right sdiff_subset
  have hHe' : ∀ H' : Set ℂ, ∀ᶠ s in codiscreteWithin H', IntegrableOn (transverseDR s r f) D ∧
      H s = ∫ v in D, transverseDR s r f v := fun H' =>
    hHe.filter_mono (codiscreteWithin_mono (subset_univ _))
  refine ⟨G₁ + H, G₂ - H, ⟨σ₁, hG₁.add hH, ?_⟩, ⟨σ₂, hG₂.sub hH, ?_⟩, ?_⟩
  · filter_upwards [e₁, hHe' _] with s ⟨i₁, v₁⟩ ⟨i₂, v₂⟩
    refine ⟨hU1 ▸ i₁.union i₂, ?_⟩
    rw [pieceIntegral, hU1, setIntegral_union hdisj1 hD i₁ i₂, Pi.add_apply, v₁, v₂, pieceIntegral]
  · filter_upwards [e₂, hHe' _] with s ⟨i₁, v₁⟩ ⟨i₂, v₂⟩
    have i₃ : IntegrableOn (transverseDR s r f) (Metric.ball 0 R)ᶜ :=
      i₁.mono_set (hU2 ▸ subset_union_left)
    refine ⟨i₃, ?_⟩
    rw [pieceIntegral, hU2, setIntegral_union hdisj2 hD i₃ i₂] at v₁
    rw [Pi.sub_apply, v₁, v₂, pieceIntegral]
    ring
  · exact Eventually.of_forall fun s => by simp

/-! ### Reduction to the massless hard loop with `Re bᵢ > 0` -/

/-- **[P0.G4.d1] The massless hard-loop statement** in `r` parallel dimensions: every hard-loop
integrand `∏ₗ ⟨eₗ, v⟩ · ρ^{2k} ∏ᵢ (ρ² + ‖v + pᵢ‖² + μᵢ)^{−bᵢ}` with masses in `complexMassDomain`
(massless lines allowed) and `Re bᵢ > 0` is good. -/
def MasslessHardLoopGood (r : ℕ) : Prop :=
  ∀ (n K k : ℕ) (p : Fin (n + 1) → EuclideanSpace ℝ (Fin r)) (μ : Fin (n + 1) → ℂ),
    (∀ i, μ i ∈ complexMassDomain) → ∀ (b : Fin (n + 1) → ℂ), (∀ i, 0 < (b i).re) →
      ∀ e : Fin K → EuclideanSpace ℝ (Fin r),
        SplitGood r (hardLoopIntegrand ((2 * k : ℕ) : ℂ) p μ b e)

/-- **[P0.G4.h11]** Adding a positive real to an element of `complexMassDomain` lands in
`lowerSlit`. -/
theorem ofReal_add_mem_lowerSlit_of_cmd {μ : ℂ} (hμ : μ ∈ complexMassDomain) {x : ℝ}
    (hx : 0 < x) : (x : ℂ) + μ ∈ lowerSlit := by
  rcases hμ with h | ⟨h1, h2⟩
  · left; simpa using h
  · right; constructor
    · simpa using h1
    · simp; linarith

/-- **[P0.G4.h12]** Given [P0.G4.d1], a polynomial numerator times
`∏ᵢ (ρ² + ‖v + pᵢ‖² + μᵢ)^{−bᵢ}` (masses in `complexMassDomain`, `Re bᵢ > 0`) is good. -/
theorem splitGood_polyNum_mul_cmd {n : ℕ} (hcore : MasslessHardLoopGood r)
    (p : Fin (n + 1) → EuclideanSpace ℝ (Fin r)) {μ : Fin (n + 1) → ℂ}
    (hμ : ∀ i, μ i ∈ complexMassDomain) {b : Fin (n + 1) → ℂ}
    (hb : ∀ i, 0 < (b i).re) {P : DRIntegrand r} (hP : P ∈ polyNum r) :
    SplitGood r (fun v ρ => P v ρ * ∏ i, ((ρ : ℂ) ^ 2 + massAt p μ v i) ^ (-b i)) := by
  set D : DRIntegrand r := fun v ρ => ∏ i, ((ρ : ℂ) ^ 2 + massAt p μ v i) ^ (-b i)
  have hle : polyNum r ≤ (goodSubmodule r).comap (LinearMap.mulRight ℂ D) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨K, e, k, rfl⟩
    change SplitGood r (_ * D)
    have h := hcore n K k p μ hμ b hb e
    convert h using 1
    funext v ρ
    simp only [Pi.mul_apply, D, hardLoopIntegrand, radialProductC, cpow_natCast]
    ring
  exact hle hP

/-- **[P0.G4.h13]** Given [P0.G4.d1], `∏ᵢ (ρ² + ‖v + pᵢ‖² + μᵢ)^{−bᵢ}` with masses in
`complexMassDomain` is good for all powers: `Bᵢ^{−bᵢ} = Bᵢ^{Nᵢ} Bᵢ^{−(bᵢ+Nᵢ)}` at `ρ > 0`. -/
theorem splitGood_cmdDen {n : ℕ} (hcore : MasslessHardLoopGood r)
    (p : Fin (n + 1) → EuclideanSpace ℝ (Fin r)) {μ : Fin (n + 1) → ℂ}
    (hμ : ∀ i, μ i ∈ complexMassDomain) (b : Fin (n + 1) → ℂ) :
    SplitGood r (fun v ρ => ∏ i, ((ρ : ℂ) ^ 2 + massAt p μ v i) ^ (-b i)) := by
  set N : Fin (n + 1) → ℕ := fun i => ⌈‖b i‖⌉₊ + 1
  set b' : Fin (n + 1) → ℂ := fun i => b i + N i
  have hb' : ∀ i, 0 < (b' i).re := by
    intro i
    have h1 : -‖b i‖ ≤ (b i).re := by
      have := abs_re_le_norm (b i); linarith [neg_abs_le (b i).re]
    have h2 : ‖b i‖ ≤ ⌈‖b i‖⌉₊ := Nat.le_ceil _
    simp only [b', N, add_re, natCast_re]
    push_cast
    linarith
  have h := splitGood_polyNum_mul_cmd hcore p hμ hb' (prod_pow_mem_polyNum (r := r) p μ N)
  refine h.congr_pos fun v ρ (hρ : 0 < ρ) => ?_
  simp only
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  have hne : (ρ : ℂ) ^ 2 + massAt p μ v i ≠ 0 := by
    refine ne_zero_of_mem_lowerSlit ?_
    have := ofReal_add_mem_lowerSlit_of_cmd (hμ i)
      (show 0 < ρ ^ 2 + ‖v + p i‖ ^ 2 by positivity)
    simp only [massAt]; push_cast at this ⊢
    rwa [add_assoc] at this
  simp only [massAt] at hne ⊢
  generalize (ρ : ℂ) ^ 2 + (((‖v + p i‖ ^ 2 : ℝ) : ℂ) + μ i) = X at hne ⊢
  rw [← cpow_natCast X (N i), ← cpow_add _ _ hne]
  congr 1
  simp only [b']
  ring

/-- **[P0.G4.h14]** Given [P0.G4.d1] for `r ≥ 1`, the product over any finite family with masses
in `complexMassDomain` is good, for all powers (empty family: the constant `1`; `r = 0`: radial
admissibility of the profile). -/
theorem splitGood_cmdDen_fin (hcore : 1 ≤ r → MasslessHardLoopGood r) {m : ℕ}
    (p : Fin m → EuclideanSpace ℝ (Fin r)) {μ : Fin m → ℂ} (hμ : ∀ i, μ i ∈ complexMassDomain)
    (b : Fin m → ℂ) :
    SplitGood r
      (fun v ρ => ∏ i, ((ρ : ℂ) ^ 2 + (((‖v + p i‖ ^ 2 : ℝ) : ℂ) + μ i)) ^ (-b i)) := by
  cases m with
  | zero => simpa using splitGood_const r 1
  | succ n =>
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · apply splitGood_zero_dim
      obtain ⟨A⟩ := nonempty_radialAdmissible_prod Finset.univ
        (fun i ρ => ((ρ : ℂ) ^ 2 + (((‖(0 : EuclideanSpace ℝ (Fin 0)) + p i‖ ^ 2 : ℝ) : ℂ) +
          μ i)) ^ (-b i))
        (fun i _ => nonempty_radialAdmissible_cmdFactor
          (ofReal_add_mem_complexMassDomain (hμ i) (sq_nonneg _)) (b i))
      exact ⟨A⟩
    · exact splitGood_cmdDen (hcore hr) p hμ b

/-- **[P0.G4.h15]** Given [P0.G4.d1] for `r ≥ 1`, every complex-mass product with masses in
`complexMassDomain` is good, for all powers. -/
theorem splitGood_propagatorProductC_of_core (hcore : 1 ≤ r → MasslessHardLoopGood r)
    (l : List (EuclideanSpace ℝ (Fin r) × ℂ × ℂ)) (hl : ∀ t ∈ l, t.2.1 ∈ complexMassDomain) :
    SplitGood r (propagatorProductC r l) := by
  have h := splitGood_cmdDen_fin hcore (fun i : Fin l.length => l[i.1].1)
    (μ := fun i => l[i.1].2.1) (fun i => hl _ (List.getElem_mem _)) (fun i => l[i.1].2.2)
  convert h using 1
  funext v ρ
  simp only [propagatorProductC]
  rw [← Fin.prod_univ_fun_getElem]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [propagatorIntegrandC]
  congr 1
  push_cast
  ring

/-- **[P0.G4.h16] P0.G4 from the massless hard loop.** Given [P0.G4.d1] for every `r ≥ 1`,
every translated, rescaled complex-mass product (masses in `complexMassDomain`, any powers) is
good. -/
theorem splitGood_translate_rescale_propagatorProductC_of_core
    (hcore : 1 ≤ r → MasslessHardLoopGood r)
    (l : List (EuclideanSpace ℝ (Fin r) × ℂ × ℂ)) (hl : ∀ t ∈ l, t.2.1 ∈ complexMassDomain)
    {c : ℝ} (hc : 0 < c) (q : EuclideanSpace ℝ (Fin r)) :
    SplitGood r (translate (rescale (propagatorProductC r l) c) q) :=
  splitGood_translate_rescale_of_cmd (splitGood_propagatorProductC_of_core hcore) l hl hc q

/-- **[P0.G4.h17] P0.G4a from the massless hard loop** (real masses `Mᵢ ≥ 0`, `μᵢ = Mᵢ²`). -/
theorem splitGood_translate_rescale_propagatorProduct_of_core
    (hcore : 1 ≤ r → MasslessHardLoopGood r)
    (l : List (EuclideanSpace ℝ (Fin r) × ℝ × ℂ)) {c : ℝ} (hc : 0 < c)
    (q : EuclideanSpace ℝ (Fin r)) :
    SplitGood r (translate (rescale (propagatorProduct r l) c) q) := by
  rw [← propagatorProductC_ofReal_sq]
  refine splitGood_translate_rescale_propagatorProductC_of_core hcore _ ?_ hc q
  simp only [List.mem_map]
  rintro _ ⟨t, -, rfl⟩
  exact ofReal_sq_mem_complexMassDomain _

end DISFact.DR
