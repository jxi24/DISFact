import DISFact.DimReg.SplitBubbleLine

/-!
# Chapter 2 — The massless bubble at `r = 1`: assembly (P0.G3 helpers)

Helpers for [P0.G3] (`OpenTasks.lean`, issue #45). The parallel space `EuclideanSpace ℝ (Fin 1)`
is identified with `ℝ` by `v ↦ v 0`; at a parallel point the transverse continuation is
`P(s) · g((s − 1)/2 − a − b, v 0)` (`SplitBubbleLine.lean`), and the two pieces are assembled with
`splitDR_of_pieces`.
-/

namespace DISFact.DR

open Complex MeasureTheory Set Filter Topology

/-- **[P0.G3.d20] The coordinate** `EuclideanSpace ℝ (Fin 1) ≃ᵐ ℝ`, `v ↦ v 0`. -/
noncomputable def bubCoord : EuclideanSpace ℝ (Fin 1) ≃ᵐ ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans (MeasurableEquiv.funUnique (Fin 1) ℝ)

/-- **[P0.G3.h60]** `bubCoord v = v 0`. -/
theorem bubCoord_apply (v : EuclideanSpace ℝ (Fin 1)) : bubCoord v = v 0 := rfl

/-- **[P0.G3.h61]** `(bubCoord.symm t) 0 = t`. -/
theorem bubCoord_symm_apply (t : ℝ) : (bubCoord.symm t) 0 = t := by
  rw [← bubCoord_apply, MeasurableEquiv.apply_symm_apply]

/-- **[P0.G3.h62]** The coordinate preserves Lebesgue measure. -/
theorem measurePreserving_bubCoord : MeasurePreserving bubCoord :=
  (volume_preserving_funUnique (Fin 1) ℝ).comp (PiLp.volume_preserving_ofLp (Fin 1))

/-- **[P0.G3.h63]** `‖v‖ = |v 0|` on `EuclideanSpace ℝ (Fin 1)`. -/
theorem norm_eq_abs_zero (v : EuclideanSpace ℝ (Fin 1)) : ‖v‖ = |v 0| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]

/-- **[P0.G3.h64]** `‖v‖² = (v 0)²`. -/
theorem norm_sq_eq_zero_sq (v : EuclideanSpace ℝ (Fin 1)) : ‖v‖ ^ 2 = (v 0) ^ 2 := by
  rw [norm_eq_abs_zero, sq_abs]

/-- **[P0.G3.h65]** The ball is the preimage of an interval. -/
theorem ball_eq_preimage_bubCoord (R : ℝ) :
    Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) R = bubCoord ⁻¹' Ioo (-R) R := by
  ext v
  simp only [mem_ball_zero_iff, norm_eq_abs_zero, mem_preimage, bubCoord_apply, mem_Ioo, abs_lt]

/-- **[P0.G3.h66] Transfer to `ℝ`** of integrability and integrals over preimages. -/
theorem bub_transfer (T : EuclideanSpace ℝ (Fin 1) → ℂ) (B : Set ℝ) :
    (IntegrableOn T (bubCoord ⁻¹' B) ↔ IntegrableOn (fun t => T (bubCoord.symm t)) B) ∧
      ∫ v in bubCoord ⁻¹' B, T v = ∫ t in B, T (bubCoord.symm t) := by
  have h := measurePreserving_bubCoord
  constructor
  · have := h.integrableOn_comp_preimage bubCoord.measurableEmbedding
      (f := fun t => T (bubCoord.symm t)) (s := B)
    simpa [Function.comp_def] using this
  · have := h.setIntegral_preimage_emb bubCoord.measurableEmbedding
      (fun t => T (bubCoord.symm t)) B
    simpa using this

/-- **[P0.G3.d21] Prefactor** `P(s) = π^{(s−1)/2} Γ(a + b − (s − 1)/2)/(Γ(a) Γ(b))`. -/
noncomputable def bubP (a b s : ℂ) : ℂ :=
  (Real.pi : ℂ) ^ ((s - 1) / 2) * Gamma (a + b - (s - 1) / 2) / (Gamma a * Gamma b)

/-- **[P0.G3.h67]** Complex masses that are real casts give the real Feynman integral. -/
theorem feynMassIntegralC_ofReal {n : ℕ} (z : ℂ) (μ : Fin (n + 1) → ℝ) (b : Fin (n + 1) → ℂ) :
    feynMassIntegralC z (fun i => (μ i : ℂ)) b = feynMassIntegral z μ b := by
  unfold feynMassIntegralC feynMassIntegral feynMassC feynMass
  push_cast
  rfl

/-- **[P0.G3.h68] Transverse form (T3a).** At a parallel point `v` with `v 0 ≠ 0, −p 0`, the
transverse continuation of the massless bubble is `P(s) · g((s − 1)/2 − a − b, v 0)`. -/
theorem bub_transverse {a b : ℂ} (ha : 0 < a.re) (hb : 0 < b.re) (p v : EuclideanSpace ℝ (Fin 1))
    (h0 : v 0 ≠ 0) (h1 : v 0 + p 0 ≠ 0) {s : ℂ} (hs : s - 1 ∉ propagatorPoles 0 (a + b)) :
    transverseDR s 1 (propagatorProduct 1 [(0, 0, a), (p, 0, b)]) v =
      bubP a b s * bubG a b (p 0) ((s - 1) / 2 - a - b) (v 0) := by
  set μ : Fin 2 → ℝ := ![(v 0) ^ 2, (v 0 + p 0) ^ 2] with hμdef
  have hμ : ∀ i, 0 < μ i := by
    refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
    · rw [hμdef, Matrix.cons_val_zero]; positivity
    · rw [hμdef, Matrix.cons_val_one, Matrix.cons_val_zero]; positivity
  have hb' : ∀ i, 0 < ((![a, b] : Fin 2 → ℂ) i).re := by
    intro i; fin_cases i <;> simp [ha, hb]
  have hf : propagatorProduct 1 [(0, 0, a), (p, 0, b)] v =
      radialProductC 0 (fun i => (μ i : ℂ)) ![a, b] := by
    funext ρ
    simp only [propagatorProduct, propagatorIntegrand, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, radialProductC, μ, add_zero, mul_one,
      cpow_zero, one_mul, norm_sq_eq_zero_sq]
    simp
    congr 2 <;> ring
  have hsum : ∑ i, (![a, b] : Fin 2 → ℂ) i = a + b := by simp [Fin.sum_univ_two]
  have hlow : ∀ i, (fun i => (μ i : ℂ)) i ∈ lowerSlit := fun i =>
    Or.inr ⟨by simp, by simpa using hμ i⟩
  have key := sphereArea_mul_radialDRAny_radialProductC (n := 1) 0 hlow hb' (s := s - 1)
    (by rwa [hsum])
  rw [transverseDR, hf]
  push_cast
  rw [key, hsum, feynMassIntegralC_ofReal, feynMassIntegral_one _ hμ hb']
  have hs' := hs
  simp only [propagatorPoles, mem_ofPred_eq, not_or, add_zero] at hs'
  simp only [add_zero, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [Fin.prod_univ_two, mul_div_assoc ((Real.pi : ℂ) ^ ((s - 1) / 2)), div_self hs'.1,
    mul_one, bubP, bubG]
  rfl

/-- **[P0.G3.h69]** Admissibility of a massless factor `(μ + ρ² + 0²)^{−b}`, `μ ≥ 0`. -/
theorem nonempty_radialAdmissible_bubFactor {μ : ℝ} (hμ : 0 ≤ μ) (b : ℂ) :
    Nonempty (RadialAdmissible fun ρ : ℝ => ((μ + ρ ^ 2 + (0 : ℝ) ^ 2 : ℝ) : ℂ) ^ (-b)) := by
  rcases hμ.lt_or_eq with h | h
  · obtain ⟨A⟩ := nonempty_radialAdmissible_factor h b
    exact ⟨A.congr fun ρ _ => by simp only; ring_nf⟩
  · subst h
    refine ⟨(scalelessAdmissible (-2 * b)).congr fun r (hr : 0 < r) => ?_⟩
    simp only
    rw [show ((0 + r ^ 2 + (0 : ℝ) ^ 2 : ℝ) : ℂ) = (r : ℂ) ^ 2 by push_cast; ring,
      sq_cpow_ofReal hr.le]
    ring_nf

/-- **[P0.G3.h70]** The bubble integrand is radially admissible at every parallel point. -/
theorem nonempty_radialAdmissible_bubble (a b : ℂ) (p v : EuclideanSpace ℝ (Fin 1)) :
    Nonempty (RadialAdmissible (propagatorProduct 1 [(0, 0, a), (p, 0, b)] v)) := by
  obtain ⟨A⟩ := nonempty_radialAdmissible_bubFactor (sq_nonneg ‖v + 0‖) a
  obtain ⟨B⟩ := nonempty_radialAdmissible_bubFactor (sq_nonneg ‖v + p‖) b
  exact ⟨(A.mul B).congr fun ρ _ => by
    simp only [propagatorProduct, propagatorIntegrand, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one]⟩

/-- **[P0.G3.h71] Pieces on `ℝ`.** Off the poles, if `g(c(s), ·)` is integrable on `B`, the
transverse continuation is integrable on the preimage of `B` and its integral is
`P(s) ∫_B g(c(s), t) dt`. -/
theorem bub_piece {a b : ℂ} (ha : 0 < a.re) (hb : 0 < b.re) (p : EuclideanSpace ℝ (Fin 1))
    {s : ℂ} (hs : s - 1 ∉ propagatorPoles 0 (a + b)) (B : Set ℝ)
    (hB : IntegrableOn (bubG a b (p 0) ((s - 1) / 2 - a - b)) B) :
    IntegrableOn (transverseDR s 1 (propagatorProduct 1 [(0, 0, a), (p, 0, b)]))
        (bubCoord ⁻¹' B) ∧
      pieceIntegral 1 (propagatorProduct 1 [(0, 0, a), (p, 0, b)]) (bubCoord ⁻¹' B) s =
        bubP a b s * ∫ t in B, bubG a b (p 0) ((s - 1) / 2 - a - b) t := by
  set T := transverseDR s 1 (propagatorProduct 1 [(0, 0, a), (p, 0, b)])
  have hfin : volume ({0, -p 0} : Set ℝ) = 0 := (Set.toFinite _).measure_zero volume
  have hae : (fun t => T (bubCoord.symm t)) =ᵐ[volume.restrict B]
      fun t => bubP a b s * bubG a b (p 0) ((s - 1) / 2 - a - b) t := by
    refine ae_restrict_of_ae ?_
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hfin] with t ht
    simp only [mem_insert_iff, mem_singleton_iff, not_or] at ht
    have h0 : (bubCoord.symm t) 0 ≠ 0 := by rw [bubCoord_symm_apply]; exact ht.1
    have h1 : (bubCoord.symm t) 0 + p 0 ≠ 0 := by
      rw [bubCoord_symm_apply]; intro h; exact ht.2 (by linarith)
    simp only [T]
    rw [bub_transverse ha hb p _ h0 h1 hs, bubCoord_symm_apply]
  obtain ⟨hI, hV⟩ := bub_transfer T B
  refine ⟨hI.mpr ((integrable_congr hae).mpr (hB.const_mul _)), ?_⟩
  rw [pieceIntegral, hV, integral_congr_ae hae, integral_const_mul]

/-- **[P0.G3.h72] Closed form on the strip (T3d).** For `max(2 Re a, 2 Re b) < Re s < 2 Re(a+b)`
off the poles, `P(s) ∫_ℝ g(c(s), t) dt` is the massless bubble. -/
theorem bub_closed {a b : ℂ} (ha : 0 < a.re) (hb : 0 < b.re) {q : ℝ} (hq : q ≠ 0) {s : ℂ}
    (hs : s - 1 ∉ propagatorPoles 0 (a + b)) (h1 : s.re < 2 * (a.re + b.re))
    (h2 : 2 * a.re < s.re) (h3 : 2 * b.re < s.re) :
    bubP a b s * ∫ t, bubG a b q ((s - 1) / 2 - a - b) t =
      (Real.pi : ℂ) ^ (s / 2) * ((q ^ 2 : ℝ) : ℂ) ^ (s / 2 - a - b) *
        (Gamma (a + b - s / 2) * Gamma (s / 2 - a) * Gamma (s / 2 - b)) /
        (Gamma a * Gamma b * Gamma (s - a - b)) := by
  have hcre : ((s - 1) / 2 - a - b).re = (s.re - 1) / 2 - a.re - b.re := by
    simp [sub_re]
  have hs' := hs
  simp only [propagatorPoles, mem_ofPred_eq, not_or, add_zero] at hs'
  rw [(bub_full a b hq (by rw [hcre]; linarith) (by rw [hcre]; linarith)
    (by rw [hcre]; linarith)).2, bubP, bubK, Complex.Gamma_one_half_eq,
    show -((s - 1) / 2 - a - b) - 1 / 2 = a + b - s / 2 by ring,
    show -((s - 1) / 2 - a - b) = a + b - (s - 1) / 2 by ring,
    show (s - 1) / 2 - a - b + 1 / 2 = s / 2 - a - b by ring,
    show a + ((s - 1) / 2 - a - b) + 1 / 2 = s / 2 - b by ring,
    show b + ((s - 1) / 2 - a - b) + 1 / 2 = s / 2 - a by ring,
    show a + b + 2 * ((s - 1) / 2 - a - b) + 1 = s - a - b by ring]
  have hpi : (Real.pi : ℂ) ^ (s / 2) =
      (Real.pi : ℂ) ^ ((s - 1) / 2) * (Real.pi : ℂ) ^ (1 / 2 : ℂ) := by
    rw [← cpow_add _ _ (ofReal_ne_zero.mpr Real.pi_ne_zero)]; ring_nf
  have hX := hs'.2
  have hGa := Complex.Gamma_ne_zero_of_re_pos ha
  have hGb := Complex.Gamma_ne_zero_of_re_pos hb
  rw [hpi]
  generalize Gamma (a + b - (s - 1) / 2) = X at hX ⊢
  field_simp

/-- **[P0.G3.h73]** The prefactor `P` is meromorphic. -/
theorem meromorphicOn_bubP (a b : ℂ) : MeromorphicOn (bubP a b) univ := fun s _ => by
  have hpi : AnalyticAt ℂ (fun s : ℂ => (Real.pi : ℂ) ^ ((s - 1) / 2)) s :=
    analyticAt_const.cpow (by fun_prop) (ofReal_mem_slitPlane.mpr Real.pi_pos)
  have hG : MeromorphicAt (fun s : ℂ => Gamma (a + b - (s - 1) / 2)) s :=
    (Meromorphic.Gamma _).comp_analyticAt (by fun_prop)
  exact (hpi.meromorphicAt.mul hG).div (MeromorphicAt.const _ s)

/-- **[P0.G3.h74] Assembly (T3e).** The massless bubble at `r = 1` is split-good, with the closed
form of [P0.G3]. -/
theorem splitGood_masslessBubble_aux {a b : ℂ} (ha : 0 < a.re) (hb : 0 < b.re)
    (p : EuclideanSpace ℝ (Fin 1)) (hp : p ≠ 0) :
    SplitGood 1 (propagatorProduct 1 [(0, 0, a), (p, 0, b)]) ∧
      splitDR 1 (propagatorProduct 1 [(0, 0, a), (p, 0, b)]) =ᶠ[codiscrete ℂ] fun s =>
        (Real.pi : ℂ) ^ (s / 2) * ((‖p‖ ^ 2 : ℝ) : ℂ) ^ (s / 2 - a - b) *
          (Gamma (a + b - s / 2) * Gamma (s / 2 - a) * Gamma (s / 2 - b)) /
          (Gamma a * Gamma b * Gamma (s - a - b)) := by
  set q := p 0 with hqdef
  have hq : q ≠ 0 := by
    intro h; apply hp
    have : ‖p‖ = 0 := by rw [norm_eq_abs_zero, ← hqdef, h, abs_zero]
    exact norm_eq_zero.mp this
  have hnorm : ‖p‖ ^ 2 = q ^ 2 := norm_sq_eq_zero_sq p
  set f := propagatorProduct 1 [(0, 0, a), (p, 0, b)] with hf
  set K : ℂ → ℂ := fun s => (Real.pi : ℂ) ^ (s / 2) * ((‖p‖ ^ 2 : ℝ) : ℂ) ^ (s / 2 - a - b) *
    (Gamma (a + b - s / 2) * Gamma (s / 2 - a) * Gamma (s / 2 - b)) /
    (Gamma a * Gamma b * Gamma (s - a - b)) with hK
  set c : ℂ → ℂ := fun s => (s - 1) / 2 - a - b with hc
  have hcre : ∀ s, (c s).re = (s.re - 1) / 2 - a.re - b.re := fun s => by simp [c, sub_re]
  have hcan : ∀ s, AnalyticAt ℂ c s := fun s => by simp only [c]; fun_prop
  have hKm : MeromorphicOn K univ := fun s _ => by
    have hpq : 0 < ‖p‖ ^ 2 := by have := norm_pos_iff.mpr hp; positivity
    have h1 : AnalyticAt ℂ (fun s : ℂ => (Real.pi : ℂ) ^ (s / 2)) s :=
      analyticAt_const.cpow (by fun_prop) (ofReal_mem_slitPlane.mpr Real.pi_pos)
    have h2 : AnalyticAt ℂ (fun s : ℂ => ((‖p‖ ^ 2 : ℝ) : ℂ) ^ (s / 2 - a - b)) s :=
      analyticAt_const.cpow (by fun_prop) (ofReal_mem_slitPlane.mpr hpq)
    have g1 : MeromorphicAt (fun s : ℂ => Gamma (a + b - s / 2)) s :=
      (Meromorphic.Gamma _).comp_analyticAt (by fun_prop)
    have g2 : MeromorphicAt (fun s : ℂ => Gamma (s / 2 - a)) s :=
      (Meromorphic.Gamma _).comp_analyticAt (by fun_prop)
    have g3 : MeromorphicAt (fun s : ℂ => Gamma (s / 2 - b)) s :=
      (Meromorphic.Gamma _).comp_analyticAt (by fun_prop)
    have g4 : MeromorphicAt (fun s : ℂ => Gamma (s - a - b)) s :=
      (Meromorphic.Gamma _).comp_analyticAt (by fun_prop)
    exact ((h1.meromorphicAt.mul h2.meromorphicAt).mul ((g1.mul g2).mul g3)).div
      ((MeromorphicAt.const _ s).mul g4)
  have hpoles : ∀ᶠ s in codiscrete ℂ, s - 1 ∉ propagatorPoles 0 (a + b) := by
    simpa using eventually_sub_not_mem_propagatorPoles 0 (a + b) 1
  have hballE : ∀ R, Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) R = bubCoord ⁻¹' Ioo (-R) R :=
    ball_eq_preimage_bubCoord
  have hcomplE : ∀ R, (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) R)ᶜ =
      bubCoord ⁻¹' (Ioo (-R) R)ᶜ := fun R => by rw [hballE, preimage_compl]
  have hR₁ : (0 : ℝ) < 2 * |q| + 1 := by positivity
  have main : StableRadius 1 f (2 * |q| + 1) ∧ splitDR 1 f =ᶠ[codiscrete ℂ] K := by
    refine splitDR_of_pieces hR₁ fun R hR => ?_
    obtain ⟨Guv, hGuvm, hGuv⟩ := bub_uv_continuation ha hb (q := q) hR
    set G₂ : ℂ → ℂ := fun s => bubP a b s * Guv (c s) with hG₂
    have hG₂m : MeromorphicOn G₂ univ := fun s _ =>
      (meromorphicOn_bubP a b s trivial).mul
        ((hGuvm (c s) trivial).comp_analyticAt (g := c) (x := s) (hcan s))
    -- the UV piece on the strip/left half-plane
    have huv : ∀ s, s - 1 ∉ propagatorPoles 0 (a + b) → s.re < 2 * (a.re + b.re) →
        IntegrableOn (transverseDR s 1 f) (Metric.ball 0 R)ᶜ ∧
          G₂ s = pieceIntegral 1 f (Metric.ball 0 R)ᶜ s ∧
          G₂ s = bubP a b s * ∫ t in (Ioo (-R) R)ᶜ, bubG a b q (c s) t := by
      intro s hs hsre
      have hcs : (c s).re < -1 / 2 := by rw [hcre]; linarith
      obtain ⟨hI, hV⟩ := bub_uv_piece ha hb (q := q) hR hcs
      obtain ⟨hI', hV'⟩ := bub_piece ha hb p hs _ hI
      have e2 : G₂ s = bubP a b s * ∫ t in (Ioo (-R) R)ᶜ, bubG a b q (c s) t := by
        simp only [G₂]; rw [hGuv _ hcs, hV]
      refine ⟨hcomplE R ▸ hI', ?_, e2⟩
      rw [hcomplE R, hV', e2]
    -- the ball piece, holomorphic on the right half-plane
    set σ' := max (2 * a.re) (2 * b.re) with hσ'
    have hirb : ∀ s, σ' < s.re → 0 < a.re + (c s).re + 1 / 2 ∧ 0 < b.re + (c s).re + 1 / 2 :=
      fun s hs => by
        have h1 : 2 * a.re < s.re := lt_of_le_of_lt (le_max_left _ _) hs
        have h2 : 2 * b.re < s.re := lt_of_le_of_lt (le_max_right _ _) hs
        rw [hcre]; constructor <;> linarith
    set I' : ℂ → ℂ := fun s => bubP a b s * ∫ t in Ioo (-R) R, bubG a b q (c s) t with hI'
    have hI'm : MeromorphicOn I' (rightHalf σ') := by
      have hd : DifferentiableOn ℂ (fun s => ∫ t in Ioo (-R) R, bubG a b q (c s) t)
          (rightHalf σ') := fun s hs => by
        obtain ⟨h1, h2⟩ := hirb s hs
        exact ((bub_ir ha hb hq R h1 h2).2.comp s (hcan s).differentiableAt).differentiableWithinAt
      have ha' := hd.analyticOnNhd (isOpen_rightHalf σ')
      exact fun s hs => (meromorphicOn_bubP a b s trivial).mul (ha' s hs).meromorphicAt
    set G₁ : ℂ → ℂ := fun s => K s - G₂ s with hG₁
    have hG₁m : MeromorphicOn G₁ univ := hKm.sub hG₂m
    set H : Set ℂ := rightHalf σ' ∩ leftHalf (2 * (a.re + b.re)) with hH
    have hσlt : σ' < 2 * (a.re + b.re) := max_lt (by linarith) (by linarith)
    have hHo : IsOpen H := (isOpen_rightHalf _).inter (isOpen_leftHalf _)
    have hHne : H.Nonempty := ⟨((σ' + 2 * (a.re + b.re)) / 2 : ℝ), by
      simp only [H, rightHalf, leftHalf, mem_inter_iff, mem_ofPred_eq, ofReal_re]
      constructor <;> linarith⟩
    have hHmem : H ∈ codiscreteWithin H := by simp
    have hGI : ∀ᶠ s in codiscreteWithin H, G₁ s = I' s := by
      filter_upwards [hpoles.filter_mono (codiscreteWithin_mono (subset_univ _)), hHmem]
        with s hs hsH
      obtain ⟨hsσ, hsl⟩ := hsH
      simp only [rightHalf, leftHalf, mem_ofPred_eq] at hsσ hsl
      have h2 : 2 * a.re < s.re := lt_of_le_of_lt (le_max_left _ _) hsσ
      have h3 : 2 * b.re < s.re := lt_of_le_of_lt (le_max_right _ _) hsσ
      obtain ⟨hab1, hab2⟩ := hirb s hsσ
      have hcs : (c s).re < -1 / 2 := by rw [hcre]; linarith
      have hfull := bub_full a b hq hcs hab1 hab2
      have hsplit := integral_add_compl (measurableSet_Ioo (a := -R) (b := R)) hfull.1
      have hKs : K s = bubP a b s * ∫ t, bubG a b q (c s) t := by
        simp only [K, c]; rw [hnorm, bub_closed ha hb hq hs hsl h2 h3]
      simp only [G₁, I']
      rw [hKs, (huv s hs hsl).2.2, ← hsplit]
      ring
    have hloc := fun x (hx : x ∈ rightHalf σ') => eventuallyEq_nhdsNE_of_codiscreteWithin hG₁m
      hI'm (isPreconnected_rightHalf σ') hHo inter_subset_left hHne hGI hx
    have hGI' : ∀ᶠ s in codiscreteWithin (rightHalf σ'), G₁ s = I' s :=
      mem_codiscreteWithin_iff_forall_mem_nhdsNE.mpr fun x hx =>
        Filter.mem_of_superset (hloc x hx) fun s hs => Or.inl hs
    have hUmem : rightHalf σ' ∈ codiscreteWithin (rightHalf σ') := by simp
    have hLmem : leftHalf (2 * (a.re + b.re)) ∈ codiscreteWithin (leftHalf (2 * (a.re + b.re))) :=
      by simp
    refine ⟨G₁, G₂, ⟨σ', hG₁m, ?_⟩, ⟨2 * (a.re + b.re), hG₂m, ?_⟩,
      Eventually.of_forall fun s => by simp [G₁]⟩
    · filter_upwards [hGI', hpoles.filter_mono (codiscreteWithin_mono (subset_univ _)), hUmem]
        with s h1 hs hsσ
      obtain ⟨hab1, hab2⟩ := hirb s hsσ
      obtain ⟨hI, hV⟩ := bub_piece ha hb p hs _ (bub_ir ha hb hq R hab1 hab2).1
      refine ⟨hballE R ▸ hI, ?_⟩
      rw [h1, hballE R, hV]
    · filter_upwards [hpoles.filter_mono (codiscreteWithin_mono (subset_univ _)), hLmem]
        with s hs hsl
      exact ⟨(huv s hs hsl).1, (huv s hs hsl).2.1⟩
  exact ⟨⟨⟨_, main.1⟩, nonempty_radialAdmissible_bubble a b p⟩, main.2⟩

end DISFact.DR
