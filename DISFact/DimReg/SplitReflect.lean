import DISFact.DimReg.SplitDR

/-!
# [P4.h11.c1.n] The split continuation under a reflection

`radialDimReg.integral s r f` does not change under `v ↦ −v` of the parallel momentum, for every
integrand `f`: balls and the Lebesgue measure are symmetric.
-/

namespace DISFact.DR

open MeasureTheory Set

/-- **[P4.h11.c1.n1]** An integrand at the reflected parallel momentum. -/
def reflect {r : ℕ} (f : DRIntegrand r) : DRIntegrand r := fun v ρ => f (-v) ρ

/-- **[P4.h11.c1.n2]** Continuation of a piece over a symmetric set. -/
theorem continuesPiece_reflect {r : ℕ} (f : DRIntegrand r) {A : Set (EuclideanSpace ℝ (Fin r))}
    (hA : (fun v => -v) ⁻¹' A = A) (H : Set ℂ) (G : ℂ → ℂ) :
    ContinuesPiece r (reflect f) A H G ↔ ContinuesPiece r f A H G := by
  have hm : MeasurePreserving (fun v : EuclideanSpace ℝ (Fin r) => -v) volume volume :=
    Measure.measurePreserving_neg volume
  have he : MeasurableEmbedding (fun v : EuclideanSpace ℝ (Fin r) => -v) :=
    (MeasurableEquiv.neg _).measurableEmbedding
  have h1 : ∀ s, IntegrableOn (transverseDR s r (reflect f)) A ↔ IntegrableOn (transverseDR s r f) A := by
    intro s
    have h := hm.integrableOn_comp_preimage he (f := transverseDR s r f) (s := A)
    rw [hA] at h
    exact h
  have h2 : ∀ s, pieceIntegral r (reflect f) A s = pieceIntegral r f A s := by
    intro s
    have h := hm.setIntegral_preimage_emb he (transverseDR s r f) A
    rw [hA] at h
    exact h
  unfold ContinuesPiece
  simp only [h1, h2]

/-- **[P4.h11.c1.n3] The split continuation [P0.d38] is invariant under `v ↦ −v`.** -/
theorem splitDR_reflect {r : ℕ} (f : DRIntegrand r) : splitDR r (reflect f) = splitDR r f := by
  have hb : ∀ R : ℝ, (fun v : EuclideanSpace ℝ (Fin r) => -v) ⁻¹' Metric.ball 0 R =
      Metric.ball 0 R := fun R => by ext v; simp
  have hc : ∀ R : ℝ, (fun v : EuclideanSpace ℝ (Fin r) => -v) ⁻¹' (Metric.ball 0 R)ᶜ =
      (Metric.ball 0 R)ᶜ := fun R => by rw [Set.preimage_compl, hb]
  have e1 : IRContinues r (reflect f) = IRContinues r f := by
    funext R G
    exact propext (exists_congr fun σ => continuesPiece_reflect f (hb R) _ G)
  have e2 : UVContinues r (reflect f) = UVContinues r f := by
    funext R G
    exact propext (exists_congr fun σ => continuesPiece_reflect f (hc R) _ G)
  have e3 : splitValue r (reflect f) = splitValue r f := by
    funext R
    unfold splitValue irValue uvValue
    simp only [e1, e2]
  have e4 : StableRadius r (reflect f) = StableRadius r f := by
    funext R
    unfold StableRadius
    simp only [e1, e2, e3]
  unfold splitDR
  simp only [e3, e4]

end DISFact.DR
