import DISFact.DimReg.WilsonAxioms

/-!
# Chapter 2 — Dimensional regularization: the split continuation (B3 repair, P0.S)

`radialDimReg` ([P0]) splits the parallel integral `∫ dʳv` at a radius `R`: the IR piece `|v| < R`
is continued from a right half-plane, the UV piece `|v| ≥ R` from a left half-plane, and the
value is their sum at a stable radius ([P0.d38]; `NOTES/design-dimreg.md` §4, approved
2026-12-02). This file proves the structural facts:

* [P0.S1]–[P0.S3]: uniqueness of meromorphic normal forms and of continuations from an open set;
* [P0.S5]–[P0.S9]: the continued pieces and the split value are well defined, and every stable
  radius gives the same value;
* [P0.S10]: at `r = 0` the value is the radial continuation (normal form);
* [P0.S11]–[P0.S14]: **linearity** on the integrands with a stable radius, for every `r`
  (the B3 defect: a scaleless summand no longer kills the value of a sum).
-/

namespace DISFact.DR

open Complex MeasureTheory Set Filter Topology

/-! ### Normal forms and the identity theorem -/

/-- **[P0.S1] Normal forms are determined off a discrete set.** Two functions in meromorphic
normal form on `ℂ` that agree off a discrete set are equal. -/
theorem eq_of_meromorphicNFOn_of_codiscrete {F G : ℂ → ℂ} (hF : MeromorphicNFOn F univ)
    (hG : MeromorphicNFOn G univ) (h : F =ᶠ[codiscrete ℂ] G) : F = G := by
  funext x
  exact (((hF (mem_univ x)).eventuallyEq_nhdsNE_iff_eventuallyEq_nhds (hG (mem_univ x))).mp
    (mem_codiscrete_iff_forall_mem_nhdsNE.mp h x)).eq_of_nhds

/-- **[P0.S2]** Meromorphic functions that agree off a discrete set have the same normal form. -/
theorem toMeromorphicNFOn_congr {F G : ℂ → ℂ} (hF : MeromorphicOn F univ)
    (hG : MeromorphicOn G univ) (h : F =ᶠ[codiscrete ℂ] G) :
    toMeromorphicNFOn F univ = toMeromorphicNFOn G univ :=
  eq_of_meromorphicNFOn_of_codiscrete (meromorphicNFOn_toMeromorphicNFOn _ _)
    (meromorphicNFOn_toMeromorphicNFOn _ _)
    ((toMeromorphicNFOn_eqOn_codiscrete hF).symm.trans
      (h.trans (toMeromorphicNFOn_eqOn_codiscrete hG)))

/-- **[P0.S3] Identity theorem from an open set.** Meromorphic functions on `ℂ` that agree off a
discrete subset of a nonempty open set agree off a discrete subset of `ℂ`. -/
theorem eventuallyEq_codiscrete_of_codiscreteWithin {G₁ G₂ : ℂ → ℂ}
    (h₁ : MeromorphicOn G₁ univ) (h₂ : MeromorphicOn G₂ univ) {U : Set ℂ} (hU : IsOpen U)
    (hne : U.Nonempty) (h : G₁ =ᶠ[codiscreteWithin U] G₂) : G₁ =ᶠ[codiscrete ℂ] G₂ := by
  obtain ⟨x₀, hx₀⟩ := hne
  have hh : MeromorphicOn (G₁ - G₂) univ := h₁.sub h₂
  have hloc : ∀ᶠ z in 𝓝[≠] x₀, G₁ z = G₂ z := by
    have h1 := mem_codiscreteWithin_iff_forall_mem_nhdsNE.mp h x₀ hx₀
    filter_upwards [h1, nhdsWithin_le_nhds (hU.mem_nhds hx₀)] with z hz hzU
    rcases hz with hz | hz
    · exact hz
    · exact absurd hzU hz
  have htop : meromorphicOrderAt (G₁ - G₂) x₀ = ⊤ := by
    rw [meromorphicOrderAt_eq_top_iff]
    filter_upwards [hloc] with z hz
    simp [hz]
  have hall : ∀ y, ∀ᶠ z in 𝓝[≠] y, G₁ z = G₂ z := fun y => by
    have := hh.meromorphicOrderAt_eq_top_of_isPreconnected isPreconnected_univ (mem_univ x₀)
      (mem_univ y) htop
    rw [meromorphicOrderAt_eq_top_iff] at this
    filter_upwards [this] with z hz
    simpa [sub_eq_zero] using hz
  exact mem_codiscrete_iff_forall_mem_nhdsNE.mpr hall

/-! ### Half-planes -/

/-- **[P0.S4a]** Right half-planes are open. -/
theorem isOpen_rightHalf (σ : ℝ) : IsOpen (rightHalf σ) :=
  isOpen_lt continuous_const Complex.continuous_re

/-- **[P0.S4b]** Left half-planes are open. -/
theorem isOpen_leftHalf (σ : ℝ) : IsOpen (leftHalf σ) :=
  isOpen_lt Complex.continuous_re continuous_const

/-- **[P0.S4c]** Right half-planes are nonempty. -/
theorem rightHalf_nonempty (σ : ℝ) : (rightHalf σ).Nonempty :=
  ⟨((σ + 1 : ℝ) : ℂ), by simp [rightHalf]⟩

/-- **[P0.S4d]** Left half-planes are nonempty. -/
theorem leftHalf_nonempty (σ : ℝ) : (leftHalf σ).Nonempty :=
  ⟨((σ - 1 : ℝ) : ℂ), by simp [leftHalf]⟩

/-- **[P0.S4e]** Right half-planes are nested. -/
theorem rightHalf_mono {σ σ' : ℝ} (h : σ ≤ σ') : rightHalf σ' ⊆ rightHalf σ :=
  fun _ hs => lt_of_le_of_lt h hs

/-- **[P0.S4f]** Left half-planes are nested. -/
theorem leftHalf_mono {σ σ' : ℝ} (h : σ' ≤ σ) : leftHalf σ' ⊆ leftHalf σ :=
  fun _ hs => lt_of_lt_of_le hs h

/-! ### Continued pieces -/

/-- **[P0.S5a]** A continuation from `H` is one from every subset of `H`. -/
theorem ContinuesPiece.mono {r : ℕ} {f : DRIntegrand r} {A : Set (EuclideanSpace ℝ (Fin r))}
    {H H' : Set ℂ} {G : ℂ → ℂ} (h : ContinuesPiece r f A H G) (hH : H' ⊆ H) :
    ContinuesPiece r f A H' G :=
  ⟨h.1, h.2.filter_mono (codiscreteWithin_mono hH)⟩

/-- **[P0.S5b] Uniqueness of the continuation of a piece.** Two continuations of the same piece
from open sets with a nonempty open common part agree off a discrete set. -/
theorem ContinuesPiece.unique {r : ℕ} {f : DRIntegrand r} {A : Set (EuclideanSpace ℝ (Fin r))}
    {H : Set ℂ} {G₁ G₂ : ℂ → ℂ} (h₁ : ContinuesPiece r f A H G₁)
    (h₂ : ContinuesPiece r f A H G₂) (hH : IsOpen H) (hne : H.Nonempty) :
    G₁ =ᶠ[codiscrete ℂ] G₂ := by
  refine eventuallyEq_codiscrete_of_codiscreteWithin h₁.1 h₂.1 hH hne ?_
  filter_upwards [h₁.2, h₂.2] with s hs₁ hs₂
  rw [hs₁.2, hs₂.2]

/-- **[P0.S5c]** Two IR continuations at the same radius agree off a discrete set. -/
theorem IRContinues.unique {r : ℕ} {f : DRIntegrand r} {R : ℝ} {G₁ G₂ : ℂ → ℂ}
    (h₁ : IRContinues r f R G₁) (h₂ : IRContinues r f R G₂) : G₁ =ᶠ[codiscrete ℂ] G₂ := by
  obtain ⟨σ₁, h₁⟩ := h₁
  obtain ⟨σ₂, h₂⟩ := h₂
  exact (h₁.mono (rightHalf_mono (le_max_left σ₁ σ₂))).unique
    (h₂.mono (rightHalf_mono (le_max_right σ₁ σ₂))) (isOpen_rightHalf _) (rightHalf_nonempty _)

/-- **[P0.S5d]** Two UV continuations at the same radius agree off a discrete set. -/
theorem UVContinues.unique {r : ℕ} {f : DRIntegrand r} {R : ℝ} {G₁ G₂ : ℂ → ℂ}
    (h₁ : UVContinues r f R G₁) (h₂ : UVContinues r f R G₂) : G₁ =ᶠ[codiscrete ℂ] G₂ := by
  obtain ⟨σ₁, h₁⟩ := h₁
  obtain ⟨σ₂, h₂⟩ := h₂
  exact (h₁.mono (leftHalf_mono (min_le_left σ₁ σ₂))).unique
    (h₂.mono (leftHalf_mono (min_le_right σ₁ σ₂))) (isOpen_leftHalf _) (leftHalf_nonempty _)

/-- **[P0.S6a]** The continued IR piece is any IR continuation, off a discrete set. -/
theorem irValue_eventuallyEq {r : ℕ} {f : DRIntegrand r} {R : ℝ} {G : ℂ → ℂ}
    (h : IRContinues r f R G) : irValue r f R =ᶠ[codiscrete ℂ] G := by
  have hex : ∃ G, IRContinues r f R G := ⟨G, h⟩
  unfold irValue
  rw [dite_eq_left hex]
  obtain ⟨σ, hc⟩ := hex.choose_spec
  exact (toMeromorphicNFOn_eqOn_codiscrete hc.1).symm.trans (hex.choose_spec.unique h)

/-- **[P0.S6b]** The continued UV piece is any UV continuation, off a discrete set. -/
theorem uvValue_eventuallyEq {r : ℕ} {f : DRIntegrand r} {R : ℝ} {G : ℂ → ℂ}
    (h : UVContinues r f R G) : uvValue r f R =ᶠ[codiscrete ℂ] G := by
  have hex : ∃ G, UVContinues r f R G := ⟨G, h⟩
  unfold uvValue
  rw [dite_eq_left hex]
  obtain ⟨σ, hc⟩ := hex.choose_spec
  exact (toMeromorphicNFOn_eqOn_codiscrete hc.1).symm.trans (hex.choose_spec.unique h)

/-- **[P0.S7a]** The split value is in meromorphic normal form. -/
theorem meromorphicNFOn_splitValue (r : ℕ) (f : DRIntegrand r) (R : ℝ) :
    MeromorphicNFOn (splitValue r f R) univ :=
  meromorphicNFOn_toMeromorphicNFOn _ _

/-- **[P0.S7b]** The continued IR piece is meromorphic. -/
theorem meromorphicOn_irValue (r : ℕ) (f : DRIntegrand r) (R : ℝ) :
    MeromorphicOn (irValue r f R) univ := by
  unfold irValue
  split_ifs
  · exact (meromorphicNFOn_toMeromorphicNFOn _ _).meromorphicOn
  · exact fun z _ => MeromorphicAt.const 0 z

/-- **[P0.S7c]** The continued UV piece is meromorphic. -/
theorem meromorphicOn_uvValue (r : ℕ) (f : DRIntegrand r) (R : ℝ) :
    MeromorphicOn (uvValue r f R) univ := by
  unfold uvValue
  split_ifs
  · exact (meromorphicNFOn_toMeromorphicNFOn _ _).meromorphicOn
  · exact fun z _ => MeromorphicAt.const 0 z

/-- **[P0.S7] The split value is the sum of the continued pieces**, off a discrete set. -/
theorem splitValue_eventuallyEq {r : ℕ} {f : DRIntegrand r} {R : ℝ} {G₁ G₂ : ℂ → ℂ}
    (h₁ : IRContinues r f R G₁) (h₂ : UVContinues r f R G₂) :
    splitValue r f R =ᶠ[codiscrete ℂ] G₁ + G₂ := by
  have hm : MeromorphicOn (irValue r f R + uvValue r f R) univ :=
    (meromorphicOn_irValue r f R).add (meromorphicOn_uvValue r f R)
  refine (toMeromorphicNFOn_eqOn_codiscrete hm).symm.trans ?_
  filter_upwards [irValue_eventuallyEq h₁, uvValue_eventuallyEq h₂] with s e₁ e₂
  simp [e₁, e₂]

/-! ### Stable radii -/

/-- **[P0.S8] Every stable radius gives the same value.** -/
theorem StableRadius.splitValue_eq {r : ℕ} {f : DRIntegrand r} {R₀ R₁ : ℝ}
    (h₀ : StableRadius r f R₀) (h₁ : StableRadius r f R₁) :
    splitValue r f R₀ = splitValue r f R₁ := by
  rw [← (h₀.2 (max R₀ R₁) (le_max_left _ _)).2.2, (h₁.2 (max R₀ R₁) (le_max_right _ _)).2.2]

/-- **[P0.S9a]** The regulated value is the split value at any stable radius. -/
theorem splitDR_eq {r : ℕ} {f : DRIntegrand r} {R₀ : ℝ} (h : StableRadius r f R₀) :
    splitDR r f = splitValue r f R₀ := by
  have hex : ∃ R₀, StableRadius r f R₀ := ⟨R₀, h⟩
  unfold splitDR
  rw [dite_eq_left hex]
  exact hex.choose_spec.splitValue_eq h

/-- **[P0.S9b]** The regulated value is in meromorphic normal form (every `r`, every `f`). -/
theorem meromorphicNFOn_splitDR (r : ℕ) (f : DRIntegrand r) :
    MeromorphicNFOn (splitDR r f) univ := by
  unfold splitDR
  split_ifs
  · exact meromorphicNFOn_splitValue _ _ _
  · exact fun z _ => (analyticAt_const (v := (0 : ℂ))).meromorphicNFAt

/-- **[P0.S9] Computing the regulated value from its pieces.** If for every `R ≥ R₁ > 0` the IR
and UV pieces have continuations whose sum is a fixed `K` off a discrete set, then `R₁` is a
stable radius and the regulated value is `K` off a discrete set. -/
theorem splitDR_of_pieces {r : ℕ} {f : DRIntegrand r} {R₁ : ℝ} (hR₁ : 0 < R₁) {K : ℂ → ℂ}
    (h : ∀ R, R₁ ≤ R → ∃ G₁ G₂, IRContinues r f R G₁ ∧ UVContinues r f R G₂ ∧
      G₁ + G₂ =ᶠ[codiscrete ℂ] K) :
    StableRadius r f R₁ ∧ splitDR r f =ᶠ[codiscrete ℂ] K := by
  have hval : ∀ R, R₁ ≤ R → splitValue r f R =ᶠ[codiscrete ℂ] K := fun R hR => by
    obtain ⟨G₁, G₂, h₁, h₂, hK⟩ := h R hR
    exact (splitValue_eventuallyEq h₁ h₂).trans hK
  have hst : StableRadius r f R₁ := by
    refine ⟨hR₁, fun R hR => ?_⟩
    obtain ⟨G₁, G₂, h₁, h₂, -⟩ := h R hR
    exact ⟨⟨G₁, h₁⟩, ⟨G₂, h₂⟩, eq_of_meromorphicNFOn_of_codiscrete
      (meromorphicNFOn_splitValue _ _ _) (meromorphicNFOn_splitValue _ _ _)
      ((hval R hR).trans (hval R₁ le_rfl).symm)⟩
  exact ⟨hst, (splitDR_eq hst).symm ▸ hval R₁ le_rfl⟩


/-! ### No parallel dimensions -/

/-- **[P0.M0a]** The total volume of `ℝ⁰` is `1`. -/
theorem volume_real_univ_fin_zero :
    (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin 0))).real Set.univ =
      1 := by
  rw [volume_euclideanSpace_eq_dirac]; simp

/-- **[P0.M0b]** `sphereArea` is entire (`2π^{s/2} · (1/Γ(s/2))`). -/
theorem analyticAt_sphereArea (s : ℂ) : AnalyticAt ℂ sphereArea s := by
  have e : sphereArea = fun s : ℂ => 2 * (Real.pi : ℂ) ^ (s / 2) * (Gamma (s / 2))⁻¹ := by
    funext s; simp [sphereArea, div_eq_mul_inv]
  rw [e]
  have h1 : AnalyticAt ℂ (fun s : ℂ => (Real.pi : ℂ) ^ (s / 2)) s :=
    analyticAt_const.cpow (by fun_prop) (ofReal_mem_slitPlane.mpr Real.pi_pos)
  have hd : Differentiable ℂ (fun s : ℂ => (Gamma (s / 2))⁻¹) :=
    differentiable_one_div_Gamma.comp (f := fun s : ℂ => s / 2) (by fun_prop)
  have h2 : AnalyticAt ℂ (fun s : ℂ => (Gamma (s / 2))⁻¹) s := hd.analyticAt s
  exact (analyticAt_const.mul h1).mul h2

/-- **[P0.S10a]** With no parallel dimensions the transverse continuation does not depend on `v`. -/
theorem transverseDR_zero (s : ℂ) (f : DRIntegrand 0) (v : EuclideanSpace ℝ (Fin 0)) :
    transverseDR s 0 f v = sphereArea s * radialDRAny (f 0) s := by
  rw [Subsingleton.elim v 0, transverseDR, Nat.cast_zero, sub_zero]

/-- **[P0.S10b]** The radial continuation is meromorphic in `s` (it is `0` without
admissibility data). -/
theorem meromorphicOn_radialDRAny (f : ℝ → ℂ) : MeromorphicOn (radialDRAny f) univ := by
  by_cases h : Nonempty (RadialAdmissible f)
  · have e : radialDRAny f = radialDR h.some 1 := funext (radialDRAny_eq h.some)
    rw [e]; exact meromorphicOn_radialDR _ one_pos
  · have e : radialDRAny f = fun _ => 0 := by
      funext s; unfold radialDRAny; rw [dite_eq_right h]
    rw [e]; exact fun z _ => MeromorphicAt.const 0 z

/-- **[P0.S10c]** `Ω_s · [radial continuation](s)` is meromorphic. -/
theorem meromorphicOn_sphereArea_mul_radialDRAny (f : ℝ → ℂ) :
    MeromorphicOn (fun s => sphereArea s * radialDRAny f s) univ := fun s _ =>
  (analyticAt_sphereArea s).meromorphicAt.mul (meromorphicOn_radialDRAny f s trivial)

/-- **[P0.S10d]** In `ℝ⁰` every ball of positive radius is the whole space. -/
theorem ball_fin_zero {R : ℝ} (hR : 0 < R) :
    Metric.ball (0 : EuclideanSpace ℝ (Fin 0)) R = univ := by
  ext v; simp [Subsingleton.elim v 0, hR]

/-- **[P0.S10e]** At `r = 0` every radius `R ≥ 1` is stable and the pieces sum to
`Ω_s · [radial continuation of f(0, ·)](s)`. -/
theorem splitDR_zero_pieces (f : DRIntegrand 0) :
    StableRadius 0 f 1 ∧
      splitDR 0 f =ᶠ[codiscrete ℂ] fun s => sphereArea s * radialDRAny (f 0) s := by
  set g : ℂ → ℂ := fun s => sphereArea s * radialDRAny (f 0) s
  have hg : MeromorphicOn g univ := meromorphicOn_sphereArea_mul_radialDRAny _
  have ht : ∀ s, transverseDR s 0 f = fun _ => g s := fun s => funext (transverseDR_zero s f)
  refine splitDR_of_pieces (f := f) (R₁ := 1) one_pos (K := g) fun R hR => ?_
  have hb := ball_fin_zero (lt_of_lt_of_le one_pos hR)
  refine ⟨g, 0, ⟨0, hg, Eventually.of_forall fun s => ⟨?_, ?_⟩⟩,
    ⟨0, fun z _ => MeromorphicAt.const 0 z, Eventually.of_forall fun s => ⟨?_, ?_⟩⟩, by simp⟩
  · rw [hb, ht s]; exact integrableOn_univ.mpr (integrable_const _)
  · rw [pieceIntegral, hb, ht s, Measure.restrict_univ, integral_const,
      volume_real_univ_fin_zero, one_smul]
  · rw [hb, compl_univ]; exact integrableOn_empty
  · simp [pieceIntegral, hb]

/-- **[P0.S10] No parallel dimensions.** At `r = 0` the parallel space is a point: the IR piece
is everything and the UV piece is empty, so the value is the normal form of
`Ω_s · [radial continuation of f(0, ·)](s)`. -/
theorem splitDR_zero (f : DRIntegrand 0) :
    splitDR 0 f = toMeromorphicNFOn (fun s => sphereArea s * radialDRAny (f 0) s) univ :=
  eq_of_meromorphicNFOn_of_codiscrete (meromorphicNFOn_splitDR 0 f)
    (meromorphicNFOn_toMeromorphicNFOn _ _) ((splitDR_zero_pieces f).2.trans
      (toMeromorphicNFOn_eqOn_codiscrete (meromorphicOn_sphereArea_mul_radialDRAny _)))

/-! ### Linearity -/

/-- **[P0.S11a] Linearity of the radial continuation**, at every `s`. -/
theorem radialDRAny_add_smul {f g : ℝ → ℂ} (hf : Nonempty (RadialAdmissible f))
    (hg : Nonempty (RadialAdmissible g)) (c s : ℂ) :
    radialDRAny (fun ρ => c * f ρ + g ρ) s = c * radialDRAny f s + radialDRAny g s := by
  obtain ⟨A⟩ := hf
  obtain ⟨B⟩ := hg
  have e : (fun ρ => c * f ρ + g ρ) = fun ρ => g ρ + c * f ρ := funext fun ρ => add_comm _ _
  rw [e, radialDRAny_eq (B.addSmul A c), radialDR_addSmul B A c one_pos, radialDRAny_eq A,
    radialDRAny_eq B]
  ring

/-- **[P0.S11b]** The zero profile is radially admissible. -/
theorem nonempty_radialAdmissible_zero : Nonempty (RadialAdmissible fun _ : ℝ => (0 : ℂ)) :=
  ⟨((scalelessAdmissible 0).addSmul (scalelessAdmissible 0) (-1)).congr fun ρ _ => by ring⟩

/-- **[P0.S11c]** The radial continuation of `0` is `0`. -/
theorem radialDRAny_zero (s : ℂ) : radialDRAny (fun _ => 0) s = 0 := by
  have h := radialDRAny_add_smul nonempty_radialAdmissible_zero nonempty_radialAdmissible_zero
    (-1) s
  simp only [mul_zero, add_zero] at h
  linear_combination h

/-- **[P0.S11d] Linearity of the transverse continuation.** -/
theorem transverseDR_add_smul {r : ℕ} {f g : DRIntegrand r} {v : EuclideanSpace ℝ (Fin r)}
    (hf : Nonempty (RadialAdmissible (f v))) (hg : Nonempty (RadialAdmissible (g v))) (c s : ℂ) :
    transverseDR s r (c • f + g) v = c * transverseDR s r f v + transverseDR s r g v := by
  have e : (c • f + g) v = fun ρ => c * f v ρ + g v ρ := rfl
  simp only [transverseDR, e, radialDRAny_add_smul hf hg]
  ring

/-- **[P0.S11e]** The transverse continuation of `0` is `0`. -/
theorem transverseDR_zero_fun (r : ℕ) (s : ℂ) (v : EuclideanSpace ℝ (Fin r)) :
    transverseDR s r 0 v = 0 := by
  have e : (0 : DRIntegrand r) v = fun _ => 0 := rfl
  rw [transverseDR, e, radialDRAny_zero, mul_zero]

/-- **[P0.S11f] Continuations of pieces are linear.** -/
theorem ContinuesPiece.add_smul {r : ℕ} {f g : DRIntegrand r}
    {A : Set (EuclideanSpace ℝ (Fin r))} {H : Set ℂ} {G₁ G₂ : ℂ → ℂ}
    (h₁ : ContinuesPiece r f A H G₁) (h₂ : ContinuesPiece r g A H G₂)
    (hf : ∀ v, Nonempty (RadialAdmissible (f v))) (hg : ∀ v, Nonempty (RadialAdmissible (g v)))
    (c : ℂ) : ContinuesPiece r (c • f + g) A H (fun s => c * G₁ s + G₂ s) := by
  refine ⟨fun z hz => ((MeromorphicAt.const c z).mul (h₁.1 z hz)).add (h₂.1 z hz), ?_⟩
  filter_upwards [h₁.2, h₂.2] with s hs₁ hs₂
  obtain ⟨i₁, e₁⟩ := hs₁
  obtain ⟨i₂, e₂⟩ := hs₂
  have ht : transverseDR s r (c • f + g) =
      fun v => c * transverseDR s r f v + transverseDR s r g v :=
    funext fun v => transverseDR_add_smul (hf v) (hg v) c s
  refine ⟨?_, ?_⟩
  · rw [ht]; exact (i₁.const_mul c).add i₂
  · rw [pieceIntegral, ht, integral_add (i₁.const_mul c) i₂, integral_const_mul, e₁, e₂]
    rfl

/-- **[P0.S11g]** IR continuations are linear. -/
theorem IRContinues.add_smul {r : ℕ} {f g : DRIntegrand r} {R : ℝ} {G₁ G₂ : ℂ → ℂ}
    (h₁ : IRContinues r f R G₁) (h₂ : IRContinues r g R G₂)
    (hf : ∀ v, Nonempty (RadialAdmissible (f v))) (hg : ∀ v, Nonempty (RadialAdmissible (g v)))
    (c : ℂ) : IRContinues r (c • f + g) R (fun s => c * G₁ s + G₂ s) := by
  obtain ⟨σ₁, h₁⟩ := h₁
  obtain ⟨σ₂, h₂⟩ := h₂
  exact ⟨max σ₁ σ₂, ((h₁.mono (rightHalf_mono (le_max_left σ₁ σ₂))).add_smul
    (h₂.mono (rightHalf_mono (le_max_right σ₁ σ₂))) hf hg c)⟩

/-- **[P0.S11h]** UV continuations are linear. -/
theorem UVContinues.add_smul {r : ℕ} {f g : DRIntegrand r} {R : ℝ} {G₁ G₂ : ℂ → ℂ}
    (h₁ : UVContinues r f R G₁) (h₂ : UVContinues r g R G₂)
    (hf : ∀ v, Nonempty (RadialAdmissible (f v))) (hg : ∀ v, Nonempty (RadialAdmissible (g v)))
    (c : ℂ) : UVContinues r (c • f + g) R (fun s => c * G₁ s + G₂ s) := by
  obtain ⟨σ₁, h₁⟩ := h₁
  obtain ⟨σ₂, h₂⟩ := h₂
  exact ⟨min σ₁ σ₂, ((h₁.mono (leftHalf_mono (min_le_left σ₁ σ₂))).add_smul
    (h₂.mono (leftHalf_mono (min_le_right σ₁ σ₂))) hf hg c)⟩

/-- **[P0.S12a] Good integrands:** a stable split radius exists and every transverse profile
`f(v, ·)` is radially admissible. On these the regulated value is linear ([P0.S12c]). -/
def SplitGood (r : ℕ) (f : DRIntegrand r) : Prop :=
  (∃ R₀, StableRadius r f R₀) ∧ ∀ v, Nonempty (RadialAdmissible (f v))

/-- **[P0.S12b]** `0` is good. -/
theorem splitGood_zero (r : ℕ) : SplitGood r 0 := by
  refine ⟨⟨1, (splitDR_of_pieces (f := 0) one_pos (K := 0) fun R _ => ?_).1⟩,
    fun _ => nonempty_radialAdmissible_zero⟩
  have hp : ∀ A s, IntegrableOn (transverseDR s r 0) A ∧ (0 : ℂ → ℂ) s = pieceIntegral r 0 A s :=
    fun A s => by
      have e : transverseDR s r 0 = fun _ => 0 := funext (transverseDR_zero_fun r s)
      simp [pieceIntegral, e]
  exact ⟨0, 0, ⟨0, fun z _ => MeromorphicAt.const 0 z, Eventually.of_forall (hp _)⟩,
    ⟨0, fun z _ => MeromorphicAt.const 0 z, Eventually.of_forall (hp _)⟩, by simp⟩

/-- **[P0.S12c] Linearity on good integrands** (B3 repair): `c f + g` is good and its value is
`c I(f) + I(g)` off a discrete set, for every number `r` of parallel dimensions. -/
theorem SplitGood.add_smul {r : ℕ} {f g : DRIntegrand r} (hf : SplitGood r f)
    (hg : SplitGood r g) (c : ℂ) :
    SplitGood r (c • f + g) ∧
      splitDR r (c • f + g) =ᶠ[codiscrete ℂ] fun s => c * splitDR r f s + splitDR r g s := by
  obtain ⟨⟨R_f, hRf⟩, af⟩ := hf
  obtain ⟨⟨R_g, hRg⟩, ag⟩ := hg
  have key := splitDR_of_pieces (f := c • f + g) (R₁ := max R_f R_g)
    (lt_of_lt_of_le hRf.1 (le_max_left _ _))
    (K := fun s => c * splitDR r f s + splitDR r g s) fun R hR => by
      obtain ⟨⟨G₁, h₁⟩, ⟨G₂, h₂⟩, e_f⟩ := hRf.2 R (le_trans (le_max_left _ _) hR)
      obtain ⟨⟨G₁', h₁'⟩, ⟨G₂', h₂'⟩, e_g⟩ := hRg.2 R (le_trans (le_max_right _ _) hR)
      refine ⟨_, _, h₁.add_smul h₁' af ag c, h₂.add_smul h₂' af ag c, ?_⟩
      rw [splitDR_eq hRf, splitDR_eq hRg, ← e_f, ← e_g]
      filter_upwards [splitValue_eventuallyEq h₁ h₂, splitValue_eventuallyEq h₁' h₂'] with s e₁ e₂
      simp only [Pi.add_apply] at e₁ e₂ ⊢
      rw [e₁, e₂]; ring
  refine ⟨⟨⟨_, key.1⟩, fun v => ?_⟩, key.2⟩
  obtain ⟨A⟩ := af v
  obtain ⟨B⟩ := ag v
  exact ⟨(B.addSmul A c).congr fun ρ _ => by
    change g v ρ + c * f v ρ = c * f v ρ + g v ρ
    ring⟩

/-- **[P0.S13] The good integrands form a submodule** of `DRIntegrand r`. -/
def goodSubmodule (r : ℕ) : Submodule ℂ (DRIntegrand r) where
  carrier := {f | SplitGood r f}
  add_mem' {f g} hf hg := by
    have h := (SplitGood.add_smul hf hg 1).1
    rwa [one_smul] at h
  zero_mem' := splitGood_zero r
  smul_mem' c f hf := by
    have h := (SplitGood.add_smul hf (splitGood_zero r) c).1
    rwa [add_zero] at h


/-- **[P0.S13a]** With no parallel dimensions, `f` is good as soon as its profile `f(0, ·)` is
radially admissible. -/
theorem splitGood_zero_dim {f : DRIntegrand 0} (hf : Nonempty (RadialAdmissible (f 0))) :
    SplitGood 0 f :=
  ⟨⟨1, (splitDR_zero_pieces f).1⟩, fun v => Subsingleton.elim v 0 ▸ hf⟩

/-- **[P0.S14] Linearity of `radialDimReg` (P0b `linear`) on good integrands**, for every `r`. -/
theorem radialDimReg_linear_of_good {r : ℕ} {f g : DRIntegrand r} (hf : SplitGood r f)
    (hg : SplitGood r g) (c : ℂ) :
    (fun s => radialDimReg.integral s r (c • f + g)) =ᶠ[codiscrete ℂ]
      fun s => c * radialDimReg.integral s r f + radialDimReg.integral s r g :=
  (SplitGood.add_smul hf hg c).2

/-- **[P0.S14a] Reduction of P0b `linear` to the generators.** If every generator of the
admissible class (translated, rescaled Gaussians and propagator products) is good, Wilson's
linearity axiom holds for `radialDimReg` in `r` parallel dimensions. -/
theorem radialDimReg_linear_of_generators {r : ℕ}
    (hgen : ∀ f, f ∈ {f : DRIntegrand r | ∃ (c : ℝ) (p : EuclideanSpace ℝ (Fin r)), 0 < c ∧
      (f = DR.translate (DR.rescale (DR.gaussian r) c) p ∨
       ∃ l : List (EuclideanSpace ℝ (Fin r) × ℝ × ℂ), (∀ t ∈ l, 0 ≤ t.2.1) ∧
         f = DR.translate (DR.rescale (DR.propagatorProduct r l) c) p ∨
       ∃ l : List (EuclideanSpace ℝ (Fin r) × ℂ × ℂ), (∀ t ∈ l, t.2.1 ∈ DR.complexMassDomain) ∧
         f = DR.translate (DR.rescale (DR.propagatorProductC r l) c) p)} → SplitGood r f)
    (f g : DRIntegrand r) (c : ℂ) (hf : f ∈ radialDimReg.admissible r)
    (hg : g ∈ radialDimReg.admissible r) :
    (fun s => radialDimReg.integral s r (c • f + g)) =ᶠ[codiscrete ℂ]
      fun s => c * radialDimReg.integral s r f + radialDimReg.integral s r g := by
  have hle : radialDimReg.admissible r ≤ goodSubmodule r := Submodule.span_le.mpr hgen
  exact radialDimReg_linear_of_good (hle hf) (hle hg) c

end DISFact.DR
