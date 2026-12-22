import DISFact.DimReg.WilsonProof
import DISFact.DimReg.SplitPieces
import DISFact.DimReg.SplitGaussian
import DISFact.DimReg.SplitMassless

/-!
# Chapter 2 — Dimensional regularization: the translation axiom of P0b

Translating `f ↦ f(v + p, ρ)` moves the IR ball `|v| < R` to `|v − p| < R`. The span-closed
property `RegularOutside` ([P0b.t1]) records that every bounded measurable piece outside a fixed
ball has a meromorphic continuation from all of `ℂ`. With it the IR piece over `B(p, R)` is the
IR piece over `B(0, R + |p|)` minus the bounded piece in between, and the UV piece over the
complement of `B(p, R)` is the UV piece over the complement of `B(0, R + |p|)` plus that bounded
piece; the sum is the untranslated value ([P0b.t5]). The generators satisfy it: away from the
singular points every mass of a hard-loop integrand is in a rotated half-plane, where the
Feynman-parameter form of the piece is entire ([P0.G4.h79]); the Gaussian factorizes. [P0b.21] is
the `translation` field of [P0b] (route of B96, option (b)).
-/

namespace DISFact

open Complex MeasureTheory Set Filter Topology

namespace DR

variable {r : ℕ}

/-- **[P0b.t1] Regular outside `R₀`:** every bounded measurable set of points `|v| ≥ R₀` carries
a piece that is continued from all of `ℂ`. -/
def RegularOutside (r : ℕ) (f : DRIntegrand r) (R₀ : ℝ) : Prop :=
  ∀ E : Set (EuclideanSpace ℝ (Fin r)), MeasurableSet E → Bornology.IsBounded E →
    (∀ v ∈ E, R₀ ≤ ‖v‖) → ∃ G, ContinuesPiece r f E univ G

/-- **[P0b.t2]** The zero integrand continues every piece by `0`. -/
theorem continuesPiece_zero (A : Set (EuclideanSpace ℝ (Fin r))) (H : Set ℂ) :
    ContinuesPiece r 0 A H 0 := by
  refine ⟨fun z _ => MeromorphicAt.const 0 z, Eventually.of_forall fun s => ?_⟩
  have e : transverseDR s r 0 = fun _ => 0 := funext (transverseDR_zero_fun r s)
  simp [pieceIntegral, e]

/-- **[P0b.t2a]** Continuations of pieces depend only on the values at `ρ > 0`. -/
theorem ContinuesPiece.congr_pos {f g : DRIntegrand r} {A : Set (EuclideanSpace ℝ (Fin r))}
    {H : Set ℂ} {G : ℂ → ℂ} (hf : ContinuesPiece r f A H G)
    (h : ∀ v, EqOn (f v) (g v) (Ioi 0)) : ContinuesPiece r g A H G := by
  have e : ∀ s, transverseDR s r g = transverseDR s r f := fun s =>
    (transverseDR_congr_pos h s).symm
  refine ⟨hf.1, ?_⟩
  filter_upwards [hf.2] with s hs
  simpa only [pieceIntegral, e s] using hs

/-- **[P0b.t2b] Difference of pieces:** for `A ⊆ B`, a continuation of the piece over `B` minus one
over `B \ A` continues the piece over `A`. -/
theorem ContinuesPiece.sdiff {f : DRIntegrand r} {A B : Set (EuclideanSpace ℝ (Fin r))}
    {H : Set ℂ} {G G' : ℂ → ℂ} (hB : ContinuesPiece r f B H G)
    (hBA : ContinuesPiece r f (B \ A) H G') (hAB : A ⊆ B) (hA : MeasurableSet A) :
    ContinuesPiece r f A H (G - G') := by
  refine ⟨hB.1.sub hBA.1, ?_⟩
  filter_upwards [hB.2, hBA.2] with s hs₁ hs₂
  obtain ⟨i₁, v₁⟩ := hs₁
  obtain ⟨-, v₂⟩ := hs₂
  refine ⟨i₁.mono_set hAB, ?_⟩
  rw [Pi.sub_apply, v₁, v₂, pieceIntegral, pieceIntegral, pieceIntegral,
    setIntegral_sdiff hA i₁ hAB]
  ring

/-- **[P0b.t3] Pieces of a translated integrand:** a continuation of the piece of `f` over `A`
continues the piece of `translate f p` over `A − p`. -/
theorem ContinuesPiece.translate {f : DRIntegrand r} {A : Set (EuclideanSpace ℝ (Fin r))}
    {H : Set ℂ} {G : ℂ → ℂ} (h : ContinuesPiece r f A H G) (p : EuclideanSpace ℝ (Fin r)) :
    ContinuesPiece r (DR.translate f p) ((fun v => v + p) ⁻¹' A) H G := by
  have hmp : MeasurePreserving (fun v : EuclideanSpace ℝ (Fin r) => v + p) volume volume :=
    measurePreserving_add_right volume p
  have hemb : MeasurableEmbedding (fun v : EuclideanSpace ℝ (Fin r) => v + p) :=
    (MeasurableEquiv.addRight p).measurableEmbedding
  refine ⟨h.1, ?_⟩
  filter_upwards [h.2] with s hs
  obtain ⟨hi, hv⟩ := hs
  have ht : transverseDR s r (DR.translate f p) = transverseDR s r f ∘ fun v => v + p := rfl
  refine ⟨?_, ?_⟩
  · rw [ht]; exact (hmp.integrableOn_comp_preimage hemb).mpr hi
  · rw [hv, pieceIntegral, pieceIntegral, ht]
    exact (hmp.setIntegral_preimage_emb hemb _ A).symm

/-- **[P0b.t4]** Regularity outside a ball is closed under `f, g ↦ c f + g`. -/
theorem RegularOutside.add_smul {f g : DRIntegrand r} {R₁ R₂ : ℝ} (hf : RegularOutside r f R₁)
    (hg : RegularOutside r g R₂) (haf : ∀ v, Nonempty (RadialAdmissible (f v)))
    (hag : ∀ v, Nonempty (RadialAdmissible (g v))) (c : ℂ) :
    RegularOutside r (c • f + g) (max R₁ R₂) := fun E hE hb hout => by
  obtain ⟨G₁, h₁⟩ := hf E hE hb fun v hv => (le_max_left _ _).trans (hout v hv)
  obtain ⟨G₂, h₂⟩ := hg E hE hb fun v hv => (le_max_right _ _).trans (hout v hv)
  exact ⟨_, h₁.add_smul h₂ haf hag c⟩

/-- **[P0b.t4a] The submodule of integrands regular outside some ball** (with radially admissible
profiles). -/
def regOutSubmodule (r : ℕ) : Submodule ℂ (DRIntegrand r) where
  carrier := {f | (∀ v, Nonempty (RadialAdmissible (f v))) ∧ ∃ R₀, RegularOutside r f R₀}
  add_mem' {f g} hf hg := by
    obtain ⟨haf, R₁, h₁⟩ := hf
    obtain ⟨hag, R₂, h₂⟩ := hg
    have h := h₁.add_smul h₂ haf hag 1
    rw [one_smul] at h
    refine ⟨fun v => ?_, _, h⟩
    obtain ⟨A⟩ := haf v
    obtain ⟨B⟩ := hag v
    exact ⟨(A.addSmul B 1).congr fun ρ _ => by simp⟩
  zero_mem' := ⟨fun _ => nonempty_radialAdmissible_zero, 0, fun E _ _ _ =>
    ⟨0, continuesPiece_zero E univ⟩⟩
  smul_mem' c f hf := by
    obtain ⟨haf, R₁, h₁⟩ := hf
    have h := h₁.add_smul (g := 0) (R₂ := 0) (fun E _ _ _ => ⟨0, continuesPiece_zero E univ⟩)
      haf (fun _ => nonempty_radialAdmissible_zero) c
    rw [add_zero] at h
    refine ⟨fun v => ?_, _, h⟩
    obtain ⟨A⟩ := haf v
    obtain ⟨B⟩ := (nonempty_radialAdmissible_zero)
    exact ⟨(B.addSmul A c).congr fun ρ _ => by simp⟩

/-- **[P0b.t4b]** Membership in `regOutSubmodule` depends only on the values at `ρ > 0`. -/
theorem mem_regOut_congr_pos {f g : DRIntegrand r} (hf : f ∈ regOutSubmodule r)
    (h : ∀ v, EqOn (f v) (g v) (Ioi 0)) : g ∈ regOutSubmodule r := by
  obtain ⟨haf, R₀, hR⟩ := hf
  refine ⟨fun v => ?_, R₀, fun E hE hb hout => ?_⟩
  · obtain ⟨A⟩ := haf v
    exact ⟨A.congr (h v)⟩
  · obtain ⟨G, hG⟩ := hR E hE hb hout
    exact ⟨G, hG.congr_pos h⟩

/-! ### The abstract translation argument -/

/-- **[P0b.t5] Translation of the split continuation** for a good integrand regular outside a
ball. -/
theorem splitDR_translate_of_regularOutside {f : DRIntegrand r} (hf : SplitGood r f) {R₀ : ℝ}
    (hreg : RegularOutside r f R₀) (p : EuclideanSpace ℝ (Fin r)) :
    splitDR r (DR.translate f p) =ᶠ[codiscrete ℂ] splitDR r f := by
  obtain ⟨⟨R₁, hR₁⟩, -⟩ := hf
  have hR₁0 := hR₁.1
  have hpn := norm_nonneg p
  refine (splitDR_of_pieces (R₁ := max R₀ R₁ + ‖p‖ + 1)
    (by linarith [le_max_right R₀ R₁]) fun R hR => ?_).2
  have hR0 : R₀ + ‖p‖ ≤ R := by linarith [le_max_left R₀ R₁]
  have hR1 : R₁ ≤ R + ‖p‖ := by linarith [le_max_right R₀ R₁]
  obtain ⟨⟨G₁, σ₁, h₁⟩, ⟨G₂, σ₂, h₂⟩, e⟩ := hR₁.2 (R + ‖p‖) hR1
  set E : Set (EuclideanSpace ℝ (Fin r)) := Metric.ball 0 (R + ‖p‖) \ Metric.ball p R
  have hsub : Metric.ball p R ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin r)) (R + ‖p‖) := by
    intro v hv
    rw [Metric.mem_ball, dist_eq_norm] at hv ⊢
    have h2 : ‖v‖ ≤ ‖v - p‖ + ‖p‖ := by
      calc ‖v‖ = ‖(v - p) + p‖ := by rw [sub_add_cancel]
        _ ≤ ‖v - p‖ + ‖p‖ := norm_add_le _ _
    rw [sub_zero]; linarith
  obtain ⟨H, hH⟩ := hreg E (measurableSet_ball.diff measurableSet_ball)
    (Metric.isBounded_ball.subset sdiff_subset) fun v hv => by
      have hv2 : R ≤ ‖v - p‖ := by
        have := hv.2
        rwa [Metric.mem_ball, dist_eq_norm, not_lt] at this
      have := norm_sub_le v p
      linarith
  have hIR : ContinuesPiece r f (Metric.ball p R) (rightHalf σ₁) (G₁ - H) := by
    refine h₁.sdiff (hH.mono (subset_univ _)) hsub measurableSet_ball
  have hUV : ContinuesPiece r f (Metric.ball p R)ᶜ (leftHalf σ₂) (G₂ + H) := by
    have hu := h₂.union (hH.mono (subset_univ _))
      (disjoint_compl_left.mono_right sdiff_subset) (measurableSet_ball.diff measurableSet_ball)
    convert hu using 2
    ext v
    simp only [E, mem_compl_iff, mem_union, Set.mem_sdiff]
    by_cases h : v ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin r)) (R + ‖p‖)
    · simp [h]
    · simp only [h, not_false_eq_true, true_or, iff_true]
      exact fun h' => h (hsub h')
  have hpre : (fun v => v + p) ⁻¹' Metric.ball p R =
      Metric.ball (0 : EuclideanSpace ℝ (Fin r)) R := by
    ext v; simp [dist_eq_norm]
  have hIR' := hIR.translate p
  have hUV' := hUV.translate p
  rw [hpre] at hIR'
  rw [preimage_compl, hpre] at hUV'
  refine ⟨_, _, ⟨σ₁, hIR'⟩, ⟨σ₂, hUV'⟩, ?_⟩
  rw [splitDR_eq hR₁, ← e]
  filter_upwards [splitValue_eventuallyEq ⟨σ₁, h₁⟩ ⟨σ₂, h₂⟩] with s hs
  simp only [Pi.add_apply, Pi.sub_apply] at hs ⊢
  rw [hs]
  ring

/-! ### The generators -/

/-- **[P0b.t6] Hard loops are regular outside their singular points.** For masses in
`complexMassDomain` and `Re bᵢ > 0`, away from every `−pᵢ` each mass lies in a rotated
half-plane and the piece is entire in the Feynman-parameter form. -/
theorem regularOutside_hardLoop {n K : ℕ} (a : ℂ) (p : Fin (n + 1) → EuclideanSpace ℝ (Fin r))
    {μ : Fin (n + 1) → ℂ} (hμ : ∀ i, μ i ∈ complexMassDomain) {b : Fin (n + 1) → ℂ}
    (hb : ∀ i, 0 < (b i).re) (e : Fin K → EuclideanSpace ℝ (Fin r)) :
    RegularOutside r (hardLoopIntegrand a p μ b e) (∑ i, ‖p i‖ + 1) := by
  intro E hE hEb hout
  obtain ⟨ω, hωr, m', -, hωμ⟩ := exists_rotation_cmd' hμ
  obtain ⟨R, hR⟩ := hEb.subset_closedBall 0
  have hfar : ∀ v ∈ E, ∀ i, 1 ≤ ‖v + p i‖ := fun v hv i => by
    have h1 := hout v hv
    have h2 : ‖p i‖ ≤ ∑ j, ‖p j‖ :=
      Finset.single_le_sum (f := fun j => ‖p j‖) (fun j _ => norm_nonneg _) (Finset.mem_univ i)
    have h3 : ‖v‖ ≤ ‖v + p i‖ + ‖p i‖ := by
      calc ‖v‖ = ‖(v + p i) - p i‖ := by rw [add_sub_cancel_right]
        _ ≤ ‖v + p i‖ + ‖p i‖ := norm_sub_le _ _
    linarith
  have hlow : ∀ v ∈ E, ∀ i, 1 ≤ (ω * massAt p μ v i).re := fun v hv i => by
    rw [re_mul_massAt hωr]
    have h1 := hfar v hv i
    nlinarith [(hωμ i).1]
  have hslit : ∀ v ∈ E, ∀ i, massAt p μ v i ∈ lowerSlit := fun v hv i =>
    massAt_mem_lowerSlit_cmd p hμ fun _ h0 => by
      have := hfar v hv i
      rw [h0, norm_zero] at this
      linarith
  obtain ⟨hint, hdiff⟩ := hardLoop_benign hE hR p μ hωr one_pos hlow hslit (continuous_linProd e)
    a hb
  exact ⟨_, continuesPiece_hardLoop a p μ hb e (ae_restrict_of_forall_mem hE hslit)
    (fun s _ => (hdiff.analyticAt s).meromorphicAt) (Eventually.of_forall fun s => ⟨hint s, rfl⟩)⟩

/-- **[P0b.t6a]** Hard loops are in `regOutSubmodule`. -/
theorem mem_regOut_hardLoop {n K : ℕ} (a : ℂ) (p : Fin (n + 1) → EuclideanSpace ℝ (Fin r))
    {μ : Fin (n + 1) → ℂ} (hμ : ∀ i, μ i ∈ complexMassDomain) {b : Fin (n + 1) → ℂ}
    (hb : ∀ i, 0 < (b i).re) (e : Fin K → EuclideanSpace ℝ (Fin r)) :
    hardLoopIntegrand a p μ b e ∈ regOutSubmodule r :=
  ⟨nonempty_radialAdmissible_hardLoop_cmd a p hμ b e, _, regularOutside_hardLoop a p hμ hb e⟩

/-- **[P0b.t7]** A polynomial numerator times `∏ᵢ (ρ² + ‖v + pᵢ‖² + μᵢ)^{−bᵢ}` (masses in
`complexMassDomain`, `Re bᵢ > 0`) is in `regOutSubmodule`. -/
theorem mem_regOut_polyNum_mul {n : ℕ} (p : Fin (n + 1) → EuclideanSpace ℝ (Fin r))
    {μ : Fin (n + 1) → ℂ} (hμ : ∀ i, μ i ∈ complexMassDomain) {b : Fin (n + 1) → ℂ}
    (hb : ∀ i, 0 < (b i).re) {P : DRIntegrand r} (hP : P ∈ polyNum r) :
    (fun v (ρ : ℝ) => P v ρ * ∏ i, ((ρ : ℂ) ^ 2 + massAt p μ v i) ^ (-b i)) ∈
      regOutSubmodule r := by
  set D : DRIntegrand r := fun v ρ => ∏ i, ((ρ : ℂ) ^ 2 + massAt p μ v i) ^ (-b i)
  have hle : polyNum r ≤ (regOutSubmodule r).comap (LinearMap.mulRight ℂ D) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨K, e, k, rfl⟩
    refine Submodule.mem_comap.mpr ?_
    rw [LinearMap.mulRight_apply]
    have h := mem_regOut_hardLoop ((2 * k : ℕ) : ℂ) p hμ hb e
    convert h using 1
    funext v ρ
    simp only [Pi.mul_apply, D, hardLoopIntegrand, radialProductC, cpow_natCast]
    ring
  exact hle hP

/-- **[P0b.t8]** `∏ᵢ (ρ² + ‖v + pᵢ‖² + μᵢ)^{−bᵢ}` with masses in `complexMassDomain` is in
`regOutSubmodule` for all powers (as in [P0.G4.h13]). -/
theorem mem_regOut_cmdDen {n : ℕ} (p : Fin (n + 1) → EuclideanSpace ℝ (Fin r))
    {μ : Fin (n + 1) → ℂ} (hμ : ∀ i, μ i ∈ complexMassDomain) (b : Fin (n + 1) → ℂ) :
    (fun v (ρ : ℝ) => ∏ i, ((ρ : ℂ) ^ 2 + massAt p μ v i) ^ (-b i)) ∈ regOutSubmodule r := by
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
  have h := mem_regOut_polyNum_mul p hμ hb' (prod_pow_mem_polyNum (r := r) p μ N)
  refine mem_regOut_congr_pos h fun v ρ (hρ : 0 < ρ) => ?_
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

/-- **[P0b.t9]** Every complex-mass product with masses in `complexMassDomain` is in
`regOutSubmodule`, for all powers (the empty product via `b = 0`). -/
theorem mem_regOut_propagatorProductC (l : List (EuclideanSpace ℝ (Fin r) × ℂ × ℂ))
    (hl : ∀ t ∈ l, t.2.1 ∈ complexMassDomain) : propagatorProductC r l ∈ regOutSubmodule r := by
  have key : ∀ {m : ℕ} (p : Fin m → EuclideanSpace ℝ (Fin r)) {μ : Fin m → ℂ},
      (∀ i, μ i ∈ complexMassDomain) → ∀ (b : Fin m → ℂ),
      (fun v (ρ : ℝ) => ∏ i, ((ρ : ℂ) ^ 2 + (((‖v + p i‖ ^ 2 : ℝ) : ℂ) + μ i)) ^ (-b i)) ∈
        regOutSubmodule r := by
    intro m p μ hμ b
    cases m with
    | zero =>
      have h1 : (1 : ℂ) ∈ complexMassDomain := Or.inr ⟨by simp, by simp⟩
      have h := mem_regOut_cmdDen (n := 0) (fun _ => (0 : EuclideanSpace ℝ (Fin r)))
        (μ := fun _ => 1) (fun _ => h1) (fun _ => 0)
      exact mem_regOut_congr_pos h fun v ρ _ => by simp
    | succ n => exact mem_regOut_cmdDen p hμ b
  have h := key (fun i : Fin l.length => l[i.1].1)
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

/-- **[P0b.t10]** Translated, rescaled complex-mass products are in `regOutSubmodule`. -/
theorem mem_regOut_translate_rescale_propagatorProductC
    (l : List (EuclideanSpace ℝ (Fin r) × ℂ × ℂ)) (hl : ∀ t ∈ l, t.2.1 ∈ complexMassDomain)
    {c : ℝ} (hc : 0 < c) (q : EuclideanSpace ℝ (Fin r)) :
    translate (rescale (propagatorProductC r l) c) q ∈ regOutSubmodule r := by
  have hc2 : (0 : ℝ) < c ^ 2 := by positivity
  rw [translate_rescale_propagatorProductC_cmd l hl hc q]
  refine (regOutSubmodule r).smul_mem _ (mem_regOut_propagatorProductC _ ?_)
  simp only [List.mem_map]
  rintro _ ⟨t, ht, rfl⟩
  exact div_ofReal_mem_complexMassDomain (hl t ht) hc2

/-- **[P0b.t11]** Translated, rescaled real-mass products are in `regOutSubmodule`. -/
theorem mem_regOut_translate_rescale_propagatorProduct
    (l : List (EuclideanSpace ℝ (Fin r) × ℝ × ℂ)) {c : ℝ} (hc : 0 < c)
    (q : EuclideanSpace ℝ (Fin r)) :
    translate (rescale (propagatorProduct r l) c) q ∈ regOutSubmodule r := by
  rw [← propagatorProductC_ofReal_sq]
  refine mem_regOut_translate_rescale_propagatorProductC _ ?_ hc q
  simp only [List.mem_map]
  rintro _ ⟨t, -, rfl⟩
  exact ofReal_sq_mem_complexMassDomain _

/-- **[P0b.t12]** Translated, rescaled Gaussians are in `regOutSubmodule`: the transverse
continuation factorizes into a meromorphic function of `s` times an integrable function of `v`. -/
theorem mem_regOut_translate_rescale_gaussian {c : ℝ} (hc : 0 < c)
    (q : EuclideanSpace ℝ (Fin r)) :
    translate (rescale (gaussian r) c) q ∈ regOutSubmodule r := by
  set A : ℂ → ℂ := fun s => sphereArea (s - r) * radialDRAny (gaussRadial c) (s - r) with hAdef
  set K : EuclideanSpace ℝ (Fin r) → ℂ :=
    fun v => ((Real.exp (-(c ^ 2 * ‖v + q‖ ^ 2)) : ℝ) : ℂ) with hKdef
  have hsub : ∀ s : ℂ, AnalyticAt ℂ (fun s : ℂ => s - (r : ℂ)) s := fun s => by fun_prop
  have hA : MeromorphicOn A univ := fun s _ => by
    have h1 : AnalyticAt ℂ (sphereArea ∘ fun s : ℂ => s - (r : ℂ)) s :=
      AnalyticAt.comp (g := sphereArea) (f := fun s : ℂ => s - (r : ℂ))
        (analyticAt_sphereArea (s - r)) (hsub s)
    have h2 : MeromorphicAt (radialDRAny (gaussRadial c) ∘ fun s : ℂ => s - (r : ℂ)) s :=
      MeromorphicAt.comp_analyticAt (g := fun s : ℂ => s - (r : ℂ))
        (meromorphicOn_radialDRAny (gaussRadial c) (s - r) trivial) (hsub s)
    exact h1.meromorphicAt.mul h2
  have hKint : Integrable K := integrable_gaussParallel r hc q
  have ht : ∀ s, transverseDR s r (translate (rescale (gaussian r) c) q) = fun v => A s * K v :=
    fun s => funext fun v => transverseDR_gaussian r hc q s v
  refine ⟨(splitGood_gaussian_of_ball_full r hc q).1.2, 0, fun E _ _ _ => ?_⟩
  refine ⟨fun s => A s * ∫ v in E, K v, fun s _ => (hA s trivial).mul (MeromorphicAt.const _ s),
    Eventually.of_forall fun s => ?_⟩
  rw [pieceIntegral, ht s, integral_const_mul]
  exact ⟨hKint.integrableOn.const_mul _, rfl⟩

/-- **[P0b.t13] Every admissible integrand is regular outside some ball.** -/
theorem mem_regOut_of_mem_admissible {f : DRIntegrand r}
    (hf : f ∈ radialDimReg.admissible r) : f ∈ regOutSubmodule r := by
  refine (Submodule.span_le.mpr (fun g hg => ?_) :
    Submodule.span ℂ (wilsonGen r) ≤ regOutSubmodule r) hf
  obtain ⟨c, q, hc, h⟩ := hg
  rcases h with rfl | ⟨l, ⟨-, rfl⟩ | ⟨l', hl', rfl⟩⟩
  · exact mem_regOut_translate_rescale_gaussian hc q
  · exact mem_regOut_translate_rescale_propagatorProduct l hc q
  · exact mem_regOut_translate_rescale_propagatorProductC l' hl' hc q

/-- **[P0b.21] Translation axiom of `radialDimReg`** (the `translation` field of [P0b]). -/
theorem radialDimReg_translation (r : ℕ) (f : DRIntegrand r) (p : EuclideanSpace ℝ (Fin r))
    (hf : f ∈ radialDimReg.admissible r) :
    (fun s => radialDimReg.integral s r (translate f p)) =ᶠ[codiscrete ℂ]
      fun s => radialDimReg.integral s r f := by
  obtain ⟨-, R₀, hR⟩ := mem_regOut_of_mem_admissible hf
  exact splitDR_translate_of_regularOutside (splitGood_of_mem_admissible hf) hR p

end DR

end DISFact
