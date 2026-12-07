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

end DISFact.DR
