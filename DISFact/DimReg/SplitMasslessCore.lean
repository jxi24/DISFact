import DISFact.DimReg.SplitPieces

/-!
# Chapter 2 — The massless hard loop is good (P0.G4 core)

Assembly of `MasslessHardLoopGood r` ([P0.G4.d1]): the IR piece over a large ball is cut into
small balls around the (distinct) massless points, each continued by the IR family
([P0.G4.h73]) after translating the point to the origin, and a remainder where all masses stay in
a rotated half-plane (entire, [P0.G4.h79]); the UV piece is continued by the UV family
([P0.G4.h49]); annuli are entire. Lines that are massless at the same point are merged first
([P0.G4], issue #46).
-/

namespace DISFact.DR

open Complex MeasureTheory Set Filter Topology

variable {n r K : ℕ}

/-- **[P0.G4.h85]** Translating a ball integral to the origin. -/
theorem ball_translate (g : EuclideanSpace ℝ (Fin r) → ℂ) (c : EuclideanSpace ℝ (Fin r))
    (δ : ℝ) :
    (IntegrableOn (fun u => g (c + u)) (Metric.ball 0 δ) → IntegrableOn g (Metric.ball c δ)) ∧
      ∫ v in Metric.ball c δ, g v = ∫ u in Metric.ball 0 δ, g (c + u) := by
  have hmp := measurePreserving_add_left (volume : Measure (EuclideanSpace ℝ (Fin r))) c
  have hemb : MeasurableEmbedding fun u : EuclideanSpace ℝ (Fin r) => c + u :=
    (MeasurableEquiv.addLeft c).measurableEmbedding
  have hpre : (fun u => c + u) ⁻¹' Metric.ball c δ = Metric.ball 0 δ := by
    ext u; simp [dist_eq_norm]
  refine ⟨fun h => ?_, ?_⟩
  · rw [← hpre] at h
    exact (hmp.integrableOn_comp_preimage hemb).mp h
  · rw [← hpre, hmp.setIntegral_preimage_emb hemb]

/-- **[P0.G4.h86]** Masses at a translated point: `μᵢ(c + u)` with momenta `pᵢ + c`. -/
theorem massAt_translate (p : Fin (n + 1) → EuclideanSpace ℝ (Fin r)) (μ : Fin (n + 1) → ℂ)
    (c u : EuclideanSpace ℝ (Fin r)) :
    massAt p μ (c + u) = massAt (fun i => p i + c) μ u := by
  funext i
  simp only [massAt]
  rw [show c + u + p i = u + (p i + c) by abel]

/-- **[P0.G4.h87] Expanding the numerator at a translated point:**
`∏ₗ ⟨eₗ, c + u⟩ = Σ_S (∏_{l∈S} ⟨eₗ, c⟩) ∏_{l∉S} ⟨eₗ, u⟩`. -/
theorem linProd_add (e : Fin K → EuclideanSpace ℝ (Fin r)) (c u : EuclideanSpace ℝ (Fin r)) :
    linProd e (c + u) = ∑ S ∈ (Finset.univ : Finset (Fin K)).powerset,
      (∏ l ∈ S, ((inner ℝ (e l) c : ℝ) : ℂ)) * dirProd e (Finset.univ \ S) u := by
  simp only [linProd, dirProd, inner_add_right, ofReal_add]
  exact Finset.prod_add _ _ _

/-- **[P0.G4.h88] The IR piece around one massless point.** If line `0` is massless and on
`|v + p₀| ≤ 2δ` the other masses are in `lowerSlit` and in a rotated half-plane, then the ball
integral `∫_{|v + p₀| < δ} ∏⟨eₗ, v⟩ J_b(s − r + a; μ(v))` converges on a right half-plane and
agrees there with a function meromorphic on `ℂ`. -/
theorem ir_ball_piece (hr : 1 ≤ r) (a : ℕ) (p : Fin (n + 1) → EuclideanSpace ℝ (Fin r))
    {μ : Fin (n + 1) → ℂ} (hμ0 : μ 0 = 0) {δ : ℝ} (hδ : 0 < δ) {ω' : ℂ} (hω'r : ω'.re = 1)
    {m : ℝ} (hm : 0 < m)
    (hiso : ∀ v, ‖v + p 0‖ ≤ 2 * δ → ∀ j, j ≠ 0 →
      massAt p μ v j ∈ lowerSlit ∧ m ≤ (ω' * massAt p μ v j).re)
    {b : Fin (n + 1) → ℂ} (hb : ∀ i, 0 < (b i).re) (e : Fin K → EuclideanSpace ℝ (Fin r)) :
    ∃ σ : ℝ, ∃ G : ℂ → ℂ, MeromorphicOn G univ ∧ ∀ s : ℂ, σ < s.re →
      IntegrableOn (fun v => linProd e v * feynMassIntegralC (s - r + a) (massAt p μ v) b)
        (Metric.ball (-p 0) δ) ∧
      G s = ∫ v in Metric.ball (-p 0) δ,
        linProd e v * feynMassIntegralC (s - r + a) (massAt p μ v) b := by
  set c := -p 0
  set p' : Fin (n + 1) → EuclideanSpace ℝ (Fin r) := fun i => p i + c
  have hcu : ∀ u, ‖c + u + p 0‖ = ‖u‖ := fun u => by
    rw [show c + u + p 0 = u by simp only [c]; abel]
  have hS : IRSetting p' μ (2 * δ) ω' m := by
    refine ⟨by simp [p', c], hμ0, by positivity, hω'r, hm, fun u hu j hj => ?_,
      fun u hu j hj => ?_⟩
    · rw [← massAt_translate]
      exact (hiso (c + u) (by rw [hcu]; exact hu) j hj).1
    · rw [← massAt_translate]
      exact (hiso (c + u) (by rw [hcu]; exact hu) j hj).2
  have hS0 := hS.mono hδ (by linarith)
  choose G hG hGe using fun S : Finset (Fin K) => irFam_continues hr hS hδ (by linarith)
    (continuous_dirProd e (Finset.univ \ S)) (Finset.univ \ S).card a hb
  set C : Finset (Fin K) → ℂ := fun S => ∏ l ∈ S, ((inner ℝ (e l) c : ℝ) : ℂ)
  refine ⟨-irDeg 0 a b, fun s => ∑ S ∈ (Finset.univ : Finset (Fin K)).powerset, C S * G S s,
    fun s _ => MeromorphicAt.fun_sum fun S _ =>
      (MeromorphicAt.const (C S) s).mul (hG S s trivial), fun s hs => ?_⟩
  have hdeg : ∀ S : Finset (Fin K), -irDeg (Finset.univ \ S).card a b < s.re := fun S => by
    simp only [irDeg] at hs ⊢
    have : (0 : ℝ) ≤ ((Finset.univ \ S).card : ℝ) := Nat.cast_nonneg _
    push_cast at hs
    linarith
  have hint : ∀ S : Finset (Fin K), IntegrableOn (radTerm r p' μ (dirProd e (Finset.univ \ S))
      (Finset.univ \ S).card a b s) (Metric.ball 0 δ) := fun S =>
    (irFam_holo hr hS0 (continuous_dirProd _ _) _ a hb (hdeg S)).1
  have hae : (fun u => linProd e (c + u) * feynMassIntegralC (s - r + a) (massAt p μ (c + u)) b)
      =ᵐ[volume.restrict (Metric.ball 0 δ)] fun u => ∑ S ∈ (Finset.univ : Finset (Fin K)).powerset,
        C S * radTerm r p' μ (dirProd e (Finset.univ \ S)) (Finset.univ \ S).card a b s u := by
    filter_upwards [ae_restrict_of_ae (ae_ne_zero_euclidean hr)] with u hu
    rw [massAt_translate, linProd_add, Finset.sum_mul]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [radTerm, dirProd_eq_norm_pow e _ hu]
    ring
  have hsumint : IntegrableOn (fun u => ∑ S ∈ (Finset.univ : Finset (Fin K)).powerset,
      C S * radTerm r p' μ (dirProd e (Finset.univ \ S)) (Finset.univ \ S).card a b s u)
      (Metric.ball 0 δ) :=
    integrable_finsetSum _ fun S _ => (hint S).const_mul _
  obtain ⟨htr1, htr2⟩ := ball_translate
    (fun v => linProd e v * feynMassIntegralC (s - r + a) (massAt p μ v) b) c δ
  refine ⟨htr1 (hsumint.congr hae.symm), ?_⟩
  rw [htr2, integral_congr_ae hae, integral_finsetSum _ fun S _ => (hint S).const_mul _]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [integral_const_mul, hGe S s (hdeg S)]
  rfl

/-- **[P0.G4.h89]** A property holding on `U` holds off a discrete subset of `U`. -/
theorem eventually_codiscreteWithin_of_forall {U : Set ℂ} {P : ℂ → Prop} (h : ∀ s ∈ U, P s) :
    ∀ᶠ s in codiscreteWithin U, P s := by
  rw [Filter.Eventually, mem_codiscreteWithin]
  intro x _
  rw [show U \ {s | P s} = ∅ from
    Set.eq_empty_iff_forall_notMem.mpr fun s hs => hs.2 (h s hs.1)]
  simp

/-- **[P0.G4.h90]** Almost every point of `ℝʳ` (`r ≥ 1`) differs from a given point. -/
theorem ae_ne_point (hr : 1 ≤ r) (c : EuclideanSpace ℝ (Fin r)) :
    ∀ᵐ v ∂(volume : Measure (EuclideanSpace ℝ (Fin r))), v ≠ c := by
  have : Nontrivial (EuclideanSpace ℝ (Fin r)) := by
    apply Module.nontrivial_of_finrank_pos (R := ℝ)
    rw [finrank_euclideanSpace_fin]; omega
  rw [ae_iff]
  simp only [ne_eq, not_not, ofPred_eq_eq_singleton]
  exact measure_singleton c

/-- **[P0.G4.h91] The UV piece.** For `R ≥ 2(2‖pⱼ‖ + 1)` the integral
`∫_{|v| ≥ R} ∏⟨eₗ, v⟩ J_b(s − r + a; μ(v))` converges on a left half-plane and agrees there with
a function meromorphic on `ℂ`. -/
theorem uv_piece (hr : 1 ≤ r) (a : ℕ) (p : Fin (n + 1) → EuclideanSpace ℝ (Fin r))
    {μ : Fin (n + 1) → ℂ} (hμ : ∀ j, μ j ∈ complexMassDomain) {R : ℝ}
    (hR : ∀ j, 2 * ‖p j‖ + 1 ≤ R / 2) {b : Fin (n + 1) → ℂ} (hb : ∀ i, 0 < (b i).re)
    (e : Fin K → EuclideanSpace ℝ (Fin r)) :
    ∃ σ : ℝ, ∃ G : ℂ → ℂ, MeromorphicOn G univ ∧ ∀ s : ℂ, s.re < σ →
      IntegrableOn (fun v => linProd e v * feynMassIntegralC (s - r + a) (massAt p μ v) b)
        (Metric.ball 0 R)ᶜ ∧
      G s = ∫ v in (Metric.ball 0 R)ᶜ,
        linProd e v * feynMassIntegralC (s - r + a) (massAt p μ v) b := by
  have hR' : ∀ j, 2 * ‖p j‖ + 1 ≤ R := fun j => by
    have := hR j; linarith [norm_nonneg (p j)]
  obtain ⟨G, hG, hGe⟩ := uvFam_continues hr p hμ hR a (continuous_dirProd e Finset.univ) K hb
  refine ⟨uvDeg K a b, G, hG, fun s hs => ?_⟩
  have hae : (fun v => linProd e v * feynMassIntegralC (s - r + a) (massAt p μ v) b)
      =ᵐ[volume.restrict (Metric.ball 0 R)ᶜ] radTerm r p μ (dirProd e Finset.univ) K a b s := by
    filter_upwards [ae_restrict_of_ae (ae_ne_zero_euclidean hr)] with v hv
    rw [radTerm, linProd_eq_dirProd, dirProd_eq_norm_pow e _ hv, Finset.card_univ,
      Fintype.card_fin]
  have hint := (uvFam_holo hr p hμ hR' (continuous_dirProd e Finset.univ) K a hb hs).1
  refine ⟨hint.congr hae.symm, ?_⟩
  rw [hGe s hs, integral_congr_ae hae]
  rfl

/-- **[P0.G4.h92]** Permuting the lines does not change the hard-loop integrand. -/
theorem hardLoopIntegrand_perm (a : ℂ) (p : Fin (n + 1) → EuclideanSpace ℝ (Fin r))
    (μ b : Fin (n + 1) → ℂ) (e : Fin K → EuclideanSpace ℝ (Fin r)) (σ : Equiv.Perm (Fin (n + 1))) :
    hardLoopIntegrand a (p ∘ σ) (μ ∘ σ) (b ∘ σ) e = hardLoopIntegrand a p μ b e := by
  funext v ρ
  simp only [hardLoopIntegrand, radialProductC, massAt, Function.comp_apply]
  congr 2
  exact Equiv.prod_comp σ (fun i => ((ρ : ℂ) ^ 2 + (((‖v + p i‖ ^ 2 : ℝ) : ℂ) + μ i)) ^ (-b i))

/-- **[P0.G4.h93]** `x^{−b} x^{−b'} = x^{−(b+b')}` for all `x` when `b + b' ≠ 0`, `b ≠ 0`. -/
theorem cpow_neg_mul_cpow_neg {x b b' : ℂ} (hb : b ≠ 0) (hbb : b + b' ≠ 0) :
    x ^ (-b) * x ^ (-b') = x ^ (-(b + b')) := by
  by_cases hx : x = 0
  · subst hx
    rw [zero_cpow (neg_ne_zero.mpr hb), zero_mul, zero_cpow (neg_ne_zero.mpr hbb)]
  · rw [← cpow_add _ _ hx, neg_add]

/-- **[P0.G4.h94] Merging two lines with the same momentum and mass.** If lines `i ≠ j` have
`pᵢ = pⱼ` and `μᵢ = μⱼ`, the hard-loop integrand equals the one with line `j` removed and the
power of line `i` raised to `bᵢ + bⱼ`. -/
theorem hardLoopIntegrand_merge (a : ℂ) (p : Fin (n + 2) → EuclideanSpace ℝ (Fin r))
    (μ b : Fin (n + 2) → ℂ) (hb : ∀ l, 0 < (b l).re) (e : Fin K → EuclideanSpace ℝ (Fin r))
    {i : Fin (n + 1)} {j : Fin (n + 2)} (hp : p (j.succAbove i) = p j)
    (hμ : μ (j.succAbove i) = μ j) :
    hardLoopIntegrand a p μ b e = hardLoopIntegrand a (p ∘ j.succAbove) (μ ∘ j.succAbove)
      (fun l => if l = i then b (j.succAbove i) + b j else b (j.succAbove l)) e := by
  have hb0 : b (j.succAbove i) ≠ 0 := fun h => by
    have := hb (j.succAbove i); rw [h] at this; simp at this
  have hbb : b (j.succAbove i) + b j ≠ 0 := fun h => by
    have h1 := hb (j.succAbove i); have h2 := hb j
    have := congrArg re h; simp only [add_re, zero_re] at this; linarith
  funext v ρ
  let F : Fin (n + 2) → ℂ := fun l => ((ρ : ℂ) ^ 2 + (((‖v + p l‖ ^ 2 : ℝ) : ℂ) + μ l)) ^ (-b l)
  let F' : Fin (n + 1) → ℂ := fun l => ((ρ : ℂ) ^ 2 +
    (((‖v + p (j.succAbove l)‖ ^ 2 : ℝ) : ℂ) + μ (j.succAbove l))) ^
      (-(if l = i then b (j.succAbove i) + b j else b (j.succAbove l)))
  have hprod : ∏ l, F l = ∏ l, F' l := by
    rw [Fin.prod_univ_succAbove F j, ← Finset.mul_prod_erase _ (fun l => F (j.succAbove l))
      (Finset.mem_univ i), ← Finset.mul_prod_erase _ F' (Finset.mem_univ i), ← mul_assoc]
    have h1 : F j * F (j.succAbove i) = F' i := by
      have e1 : F' i = ((ρ : ℂ) ^ 2 + (((‖v + p (j.succAbove i)‖ ^ 2 : ℝ) : ℂ) +
          μ (j.succAbove i))) ^ (-(b (j.succAbove i) + b j)) := by simp [F']
      rw [e1]
      simp only [F]
      rw [← hp, ← hμ, mul_comm]
      exact cpow_neg_mul_cpow_neg hb0 hbb
    have h2 : ∏ l ∈ Finset.univ.erase i, F (j.succAbove l) =
        ∏ l ∈ Finset.univ.erase i, F' l := by
      refine Finset.prod_congr rfl fun l hl => ?_
      have hne := Finset.ne_of_mem_erase hl
      simp [F, F', hne]
    rw [h1, h2]
  change linProd e v * ((ρ : ℂ) ^ a * ∏ l, F l) = linProd e v * ((ρ : ℂ) ^ a * ∏ l, F' l)
  rw [hprod]

/-- **[P0.G4.h95] The IR piece around a massless line `i`** (any index), as a continuation of a
piece of the hard-loop integrand. -/
theorem ir_ball_continues (hr : 1 ≤ r) (a : ℕ) (p : Fin (n + 1) → EuclideanSpace ℝ (Fin r))
    {μ : Fin (n + 1) → ℂ} {i : Fin (n + 1)} (hi : μ i = 0) {δ : ℝ} (hδ : 0 < δ) {ω : ℂ}
    (hωr : ω.re = 1) {m : ℝ} (hm : 0 < m)
    (hiso : ∀ v, ‖v + p i‖ ≤ 2 * δ → ∀ j, j ≠ i →
      massAt p μ v j ∈ lowerSlit ∧ m ≤ (ω * massAt p μ v j).re)
    {b : Fin (n + 1) → ℂ} (hb : ∀ l, 0 < (b l).re) (e : Fin K → EuclideanSpace ℝ (Fin r)) :
    ∃ σ : ℝ, ∃ G : ℂ → ℂ, ContinuesPiece r (hardLoopIntegrand (a : ℂ) p μ b e)
      (Metric.ball (-p i) δ) (rightHalf σ) G := by
  set τ := Equiv.swap 0 i
  have hτ0 : τ 0 = i := Equiv.swap_apply_left 0 i
  have hτj : ∀ j, j ≠ 0 → τ j ≠ i := fun j hj h => hj (by
    rw [Equiv.swap_apply_eq_iff, Equiv.swap_apply_right] at h; exact h)
  have hb' : ∀ l, 0 < ((b ∘ τ) l).re := fun l => hb (τ l)
  obtain ⟨σ, G, hG, hGe⟩ := ir_ball_piece hr a (p ∘ τ) (μ := μ ∘ τ)
    (by simp only [Function.comp_apply, hτ0, hi]) hδ hωr hm
    (fun v hv j hj => hiso v (by simpa [hτ0] using hv) (τ j) (hτj j hj)) hb' e
  have hslit : ∀ᵐ v ∂(volume.restrict (Metric.ball (-(p ∘ τ) 0) δ)),
      ∀ l, massAt (p ∘ τ) (μ ∘ τ) v l ∈ lowerSlit := by
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet,
      ae_restrict_of_ae (ae_ne_point hr (-p i))] with v hv hvc l
    have hv' : ‖v + p i‖ ≤ 2 * δ := by
      simp only [Function.comp_apply, hτ0, Metric.mem_ball, dist_eq_norm, sub_neg_eq_add] at hv
      linarith
    by_cases hl : τ l = i
    · show massAt p μ v (τ l) ∈ lowerSlit
      rw [hl]
      simp only [massAt, hi, add_zero]
      refine Or.inr ⟨ofReal_im _, by
        rw [ofReal_re]
        exact pow_pos (norm_pos_iff.mpr fun h => hvc (eq_neg_of_add_eq_zero_left h)) 2⟩
    · exact (hiso v hv' (τ l) hl).1
  have h := continuesPiece_hardLoop (a : ℂ) (p ∘ τ) (μ ∘ τ) hb' e hslit hG
    (U := rightHalf σ) (eventually_codiscreteWithin_of_forall fun s hs => hGe s hs)
  rw [hardLoopIntegrand_perm] at h
  simp only [Function.comp_apply, hτ0] at h
  exact ⟨σ, _, h⟩

/-- **[P0.G4.h96] Additivity over finitely many disjoint pieces** continued from right
half-planes. -/
theorem continuesPiece_biUnion {f : DRIntegrand r} {ι : Type*} [DecidableEq ι] (Z : Finset ι)
    (B : ι → Set (EuclideanSpace ℝ (Fin r))) (hB : ∀ i, MeasurableSet (B i))
    (hpieces : ∀ i ∈ Z, ∃ σ : ℝ, ∃ G : ℂ → ℂ, ContinuesPiece r f (B i) (rightHalf σ) G)
    (hdisj : ∀ i ∈ Z, ∀ j ∈ Z, i ≠ j → Disjoint (B i) (B j)) :
    ∃ σ : ℝ, ∃ G : ℂ → ℂ, ContinuesPiece r f (⋃ i ∈ Z, B i) (rightHalf σ) G := by
  induction Z using Finset.induction_on with
  | empty =>
    refine ⟨0, 0, fun s _ => analyticAt_const.meromorphicAt, Eventually.of_forall fun s => ?_⟩
    simp [pieceIntegral]
  | insert i T hiT ih =>
    obtain ⟨σ₁, G₁, h₁⟩ := hpieces i (Finset.mem_insert_self i T)
    obtain ⟨σ₂, G₂, h₂⟩ := ih (fun j hj => hpieces j (Finset.mem_insert_of_mem hj))
      (fun j hj l hl => hdisj j (Finset.mem_insert_of_mem hj) l (Finset.mem_insert_of_mem hl))
    have hd : Disjoint (B i) (⋃ j ∈ T, B j) := Set.disjoint_iUnion₂_right.mpr fun j hj =>
      hdisj i (Finset.mem_insert_self i T) j (Finset.mem_insert_of_mem hj)
        (fun h => hiT (h ▸ hj))
    refine ⟨max σ₁ σ₂, G₁ + G₂, ?_⟩
    rw [Finset.set_biUnion_insert]
    exact (h₁.mono (rightHalf_mono (le_max_left _ _))).union
      (h₂.mono (rightHalf_mono (le_max_right _ _))) hd (Finset.measurableSet_biUnion T fun j _ => hB j)

/-- **[P0.G4.h97] Benign pieces:** a bounded measurable piece on which all masses are in
`lowerSlit` and in a rotated half-plane is continued (from any `U`) by an entire function times the
prefactor. -/
theorem benign_piece {A : Set (EuclideanSpace ℝ (Fin r))} (hA : MeasurableSet A) {R : ℝ}
    (hAR : A ⊆ Metric.closedBall 0 R) (a : ℂ) (p : Fin (n + 1) → EuclideanSpace ℝ (Fin r))
    (μ : Fin (n + 1) → ℂ) {ω : ℂ} (hωr : ω.re = 1) {m : ℝ} (hm : 0 < m)
    (hlow : ∀ v ∈ A, ∀ i, m ≤ (ω * massAt p μ v i).re)
    (hslit : ∀ v ∈ A, ∀ i, massAt p μ v i ∈ lowerSlit) {b : Fin (n + 1) → ℂ}
    (hb : ∀ i, 0 < (b i).re) (e : Fin K → EuclideanSpace ℝ (Fin r)) (U : Set ℂ) :
    ∃ G : ℂ → ℂ, ContinuesPiece r (hardLoopIntegrand a p μ b e) A U G := by
  obtain ⟨hint, hdiff⟩ := hardLoop_benign hA hAR p μ hωr hm hlow hslit (q := linProd e)
    (continuous_dirProd e Finset.univ) a hb
  exact ⟨_, continuesPiece_hardLoop a p μ hb e
    ((ae_restrict_mem hA).mono fun v hv => hslit v hv)
    (fun s _ => (hdiff.analyticAt s).meromorphicAt)
    (eventually_codiscreteWithin_of_forall fun s _ => ⟨hint s, rfl⟩)⟩

/-- **[P0.G4.h98]** Distinct massless points are uniformly separated. -/
theorem exists_sep (p : Fin (n + 1) → EuclideanSpace ℝ (Fin r)) (μ : Fin (n + 1) → ℂ)
    (hdist : ∀ i j, i ≠ j → μ i = 0 → μ j = 0 → p i ≠ p j) :
    ∃ D : ℝ, 0 < D ∧ ∀ i j, i ≠ j → μ i = 0 → μ j = 0 → D ≤ ‖p i - p j‖ := by
  classical
  set S := (Finset.univ ×ˢ Finset.univ).filter
    (fun x : Fin (n + 1) × Fin (n + 1) => x.1 ≠ x.2 ∧ μ x.1 = 0 ∧ μ x.2 = 0)
  have hmem : ∀ i j, i ≠ j → μ i = 0 → μ j = 0 → (i, j) ∈ S := fun i j h hi hj => by
    simp [S, h, hi, hj]
  rcases S.eq_empty_or_nonempty with h | h
  · refine ⟨1, one_pos, fun i j hij hi hj => ?_⟩
    have := hmem i j hij hi hj
    rw [h] at this
    simp at this
  · refine ⟨S.inf' h fun x => ‖p x.1 - p x.2‖, (Finset.lt_inf'_iff h).mpr fun x hx => ?_,
      fun i j hij hi hj => Finset.inf'_le _ (hmem i j hij hi hj)⟩
    simp only [S, Finset.mem_filter] at hx
    exact norm_pos_iff.mpr (sub_ne_zero.mpr (hdist _ _ hx.2.1 hx.2.2.1 hx.2.2.2))

/-- **[P0.G4.h99] The massless hard loop with distinct massless points is good.** -/
theorem splitGood_hardLoop_distinct (hr : 1 ≤ r) (k : ℕ)
    (p : Fin (n + 1) → EuclideanSpace ℝ (Fin r)) {μ : Fin (n + 1) → ℂ}
    (hμ : ∀ i, μ i ∈ complexMassDomain) {b : Fin (n + 1) → ℂ} (hb : ∀ i, 0 < (b i).re)
    (e : Fin K → EuclideanSpace ℝ (Fin r))
    (hdist : ∀ i j, i ≠ j → μ i = 0 → μ j = 0 → p i ≠ p j) :
    SplitGood r (hardLoopIntegrand ((2 * k : ℕ) : ℂ) p μ b e) := by
  classical
  set a : ℕ := 2 * k
  set f := hardLoopIntegrand (a : ℂ) p μ b e
  obtain ⟨ω, hωr, m, hm, hωμ⟩ := exists_rotation_cmd' hμ
  obtain ⟨D, hD, hDle⟩ := exists_sep p μ hdist
  set δ := min 1 (D / 4)
  have hδ : 0 < δ := lt_min one_pos (by positivity)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδD : 4 * δ ≤ D := by have := min_le_right 1 (D / 4); linarith
  set R₀ := 2 * ∑ j, (2 * ‖p j‖ + 1)
  have hRj : ∀ j, 2 * ‖p j‖ + 1 ≤ R₀ / 2 := fun j => by
    have := Finset.single_le_sum (f := fun j => 2 * ‖p j‖ + 1)
      (fun j _ => by positivity) (Finset.mem_univ j)
    simp only [R₀]; linarith
  have hR₀ : 0 < R₀ := by have := hRj 0; linarith [norm_nonneg (p 0)]
  -- one mass at a time
  have hgood : ∀ {d : ℝ}, 0 < d → ∀ v j, (μ j = 0 → d ≤ ‖v + p j‖) →
      massAt p μ v j ∈ lowerSlit ∧ min m (d ^ 2) ≤ (ω * massAt p μ v j).re := by
    intro d hd v j hv
    refine ⟨massAt_mem_lowerSlit_cmd p hμ fun h0 h => ?_, ?_⟩
    · have := hv h0; rw [h, norm_zero] at this; linarith
    · rw [re_mul_massAt hωr]
      by_cases h0 : μ j = 0
      · rw [h0, mul_zero, zero_re, add_zero]
        exact (min_le_right _ _).trans (pow_le_pow_left₀ hd.le (hv h0) 2)
      · have := (hωμ j).2 h0
        nlinarith [min_le_left m (d ^ 2), sq_nonneg ‖v + p j‖]
  -- the IR balls
  set Z := Finset.univ.filter fun i : Fin (n + 1) => μ i = 0
  have hpieces : ∀ i ∈ Z, ∃ σ : ℝ, ∃ G : ℂ → ℂ,
      ContinuesPiece r f (Metric.ball (-p i) δ) (rightHalf σ) G := by
    intro i hi
    have hi0 : μ i = 0 := (Finset.mem_filter.mp hi).2
    refine ir_ball_continues hr a p hi0 hδ hωr (lt_min hm (by positivity : 0 < (2 * δ) ^ 2))
      (fun v hv j hj => hgood (by positivity) v j fun hj0 => ?_) hb e
    have h1 := hDle j i hj hj0 hi0
    have h2 : ‖p j - p i‖ ≤ ‖v + p j‖ + ‖v + p i‖ := by
      rw [show p j - p i = (v + p j) - (v + p i) by abel]
      exact norm_sub_le _ _
    linarith
  have hdisj : ∀ i ∈ Z, ∀ j ∈ Z, i ≠ j →
      Disjoint (Metric.ball (-p i) δ) (Metric.ball (-p j) δ) := by
    intro i hi j hj hij
    refine Metric.ball_disjoint_ball ?_
    rw [dist_eq_norm, show -p i - -p j = -(p i - p j) by abel, norm_neg]
    have := hDle i j hij (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2
    linarith
  obtain ⟨σ₁, G₁, hIR₁⟩ := continuesPiece_biUnion Z (fun i => Metric.ball (-p i) δ)
    (fun i => Metric.isOpen_ball.measurableSet) hpieces hdisj
  -- the remainder of the IR ball
  set U := ⋃ i ∈ Z, Metric.ball (-p i) δ
  have hUmeas : MeasurableSet U :=
    Finset.measurableSet_biUnion Z fun i _ => Metric.isOpen_ball.measurableSet
  have hUsub : U ⊆ Metric.ball 0 R₀ := by
    intro v hv
    simp only [U, Set.mem_iUnion, Metric.mem_ball, dist_eq_norm, sub_neg_eq_add] at hv
    obtain ⟨i, -, hv⟩ := hv
    rw [Metric.mem_ball, dist_zero_right]
    have h1 : ‖v‖ ≤ ‖v + p i‖ + ‖p i‖ := by
      calc ‖v‖ = ‖(v + p i) - p i‖ := by rw [add_sub_cancel_right]
        _ ≤ _ := norm_sub_le _ _
    have := hRj i
    linarith [norm_nonneg (p i)]
  set Rest := Metric.ball (0 : EuclideanSpace ℝ (Fin r)) R₀ \ U
  have hRestmeas : MeasurableSet Rest := Metric.isOpen_ball.measurableSet.diff hUmeas
  have hRestfar : ∀ v ∈ Rest, ∀ j, μ j = 0 → δ ≤ ‖v + p j‖ := by
    intro v hv j hj
    have hnot : v ∉ Metric.ball (-p j) δ := fun h => hv.2 (Set.mem_biUnion
      (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩) h)
    rw [Metric.mem_ball, dist_eq_norm, sub_neg_eq_add, not_lt] at hnot
    exact hnot
  obtain ⟨G₂, hRest⟩ := benign_piece hRestmeas
    ((Set.sdiff_subset).trans Metric.ball_subset_closedBall) (a : ℂ) p μ hωr
    (lt_min hm (by positivity : 0 < δ ^ 2))
    (fun v hv j => (hgood hδ v j (hRestfar v hv j)).2)
    (fun v hv j => (hgood hδ v j (hRestfar v hv j)).1) hb e (rightHalf σ₁)
  have hIR : IRContinues r f R₀ (G₁ + G₂) := by
    refine ⟨σ₁, ?_⟩
    have h := hIR₁.union hRest disjoint_sdiff_right hRestmeas
    rwa [Set.union_sdiff_cancel hUsub] at h
  -- the UV piece
  obtain ⟨σ₃, G₃, hG₃, hG₃e⟩ := uv_piece hr a p hμ hRj hb e
  have hfar : ∀ v : EuclideanSpace ℝ (Fin r), R₀ ≤ ‖v‖ → ∀ j, 1 ≤ ‖v + p j‖ := by
    intro v hv j
    have h1 : ‖v‖ ≤ ‖v + p j‖ + ‖p j‖ := by
      calc ‖v‖ = ‖(v + p j) - p j‖ := by rw [add_sub_cancel_right]
        _ ≤ _ := norm_sub_le _ _
    have := hRj j
    linarith [norm_nonneg (p j)]
  have hUV : UVContinues r f R₀ (fun s => hardLoopPrefactor r a b s * G₃ s) := by
    refine ⟨σ₃, continuesPiece_hardLoop (a : ℂ) p μ hb e ?_ hG₃
      (eventually_codiscreteWithin_of_forall fun s hs => hG₃e s hs)⟩
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet.compl] with v hv j
    have hv' : R₀ ≤ ‖v‖ := by simpa using hv
    exact (hgood one_pos v j fun _ => hfar v hv' j).1
  -- the annuli
  have hann : ∀ R, R₀ ≤ R → ∃ H : ℂ → ℂ, MeromorphicOn H univ ∧ ∀ᶠ s in codiscrete ℂ,
      IntegrableOn (transverseDR s r f) (Metric.ball 0 R \ Metric.ball 0 R₀) ∧
        H s = ∫ v in Metric.ball 0 R \ Metric.ball 0 R₀, transverseDR s r f v := by
    intro R _
    have hfar' : ∀ v ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin r)) R \ Metric.ball 0 R₀, ∀ j,
        1 ≤ ‖v + p j‖ := fun v hv j => hfar v (by simpa using hv.2) j
    obtain ⟨H, hH⟩ := benign_piece
      (Metric.isOpen_ball.measurableSet.diff Metric.isOpen_ball.measurableSet)
      ((Set.sdiff_subset).trans Metric.ball_subset_closedBall) (a : ℂ) p μ hωr
      (lt_min hm one_pos)
      (fun v hv j => by simpa using (hgood one_pos v j fun _ => hfar' v hv j).2)
      (fun v hv j => (hgood one_pos v j fun _ => hfar' v hv j).1) hb e univ
    exact ⟨H, hH.1, hH.2⟩
  exact ⟨⟨R₀, (stableRadius_of_annulus hR₀ hIR hUV hann).1⟩,
    fun v => nonempty_radialAdmissible_hardLoop_cmd _ p hμ b e v⟩

/-- **[P0.G4.h100] The massless hard loop is good** ([P0.G4.d1], for `r ≥ 1`). Lines massless at
the same point are merged ([P0.G4.h94]) until the massless points are distinct
([P0.G4.h99]). -/
theorem masslessHardLoopGood_of_pos (hr : 1 ≤ r) : MasslessHardLoopGood r := by
  intro n
  induction n with
  | zero =>
    intro K k p μ hμ b hb e
    exact splitGood_hardLoop_distinct hr k p hμ hb e
      (fun i j hij => absurd (Subsingleton.elim (α := Fin 1) i j) hij)
  | succ n ih =>
    intro K k p μ hμ b hb e
    by_cases h : ∃ i j, i ≠ j ∧ μ i = 0 ∧ μ j = 0 ∧ p i = p j
    · obtain ⟨i, j, hij, hi, hj, hp⟩ := h
      obtain ⟨i', rfl⟩ := Fin.exists_succAbove_eq hij
      rw [hardLoopIntegrand_merge _ p μ b hb e hp (hi.trans hj.symm)]
      refine ih K k _ _ (fun l => hμ _) _ (fun l => ?_) e
      by_cases hl : l = i'
      · simp only [hl, ite_true, add_re]
        linarith [hb (j.succAbove i'), hb j]
      · simp only [hl, ite_false]
        exact hb _
    · push Not at h
      exact splitGood_hardLoop_distinct hr k p hμ hb e h

end DISFact.DR
