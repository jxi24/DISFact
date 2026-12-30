import DISFact.Assembly.NonVacuityStruckBound

/-!
# [P5.V.1.S5] `FamilyBound` from one statement for each quark order

`OrderBound th f o` is the clause of `FamilyBound` [P5.V.1.Z5.d1] for the graphs with quark order `o`. The struck order is
proved (`orderBound_struck`). The ladder and the two vertex orders are hypotheses of `familyBound_of_orders`; they are not
proved here.
-/

namespace DISFact.NonVac

open Filter Topology

/-- **[P5.V.1.S5.d5] The clause of `FamilyBound` for one quark order:** the cut sum of each forward graph with order `o` has
a limit at every `Q > 0`, and the limit is power suppressed. A condition, not a theorem. -/
def OrderBound (th : QCDTheory) (f : Fin th.nf) (o : QuarkLineOrder) : Prop :=
  ∀ (i : StructFn) (x : Set.Ioo (0 : ℝ) 1) (μr : ℝ), 0 < μr → ∀ G ∈ forwardGraphs th.nf 2,
    ∀ T p q y z : Fin G.nV, HasQuarkOrder G f o T p q y z →
      ∃ L : ℝ → ℂ, (∃ p > (0 : ℝ), ∃ N : ℕ, L =O[atTop] powerScale (edgeQuarkTarget th.nf f).m p N) ∧
        ∀ Q, 0 < Q → Tendsto (fun ε => ∑ s ∈ cutsOf th.nf 2 G,
          remainderValueDExt radialDimReg th (nonVacuityScheme th).ct (edgeQuarkTarget th.nf f) ⟨G, s⟩ i x Q μr ε)
            (𝓝[≠] 0) (𝓝 (L Q))

/-- **[P5.V.1.S5.f1]** The struck order. -/
theorem orderBound_struck {th : QCDTheory} (hξ : th.gaugeParam = 1) (f : Fin th.nf) : OrderBound th f .struck :=
  fun i x μr hμ G _ _ _ _ _ _ H => struck_family_bound hξ f i x μr hμ G H

/-- **[P5.V.1.S5.f2] `FamilyBound` from the ladder and the two vertex orders.** -/
theorem familyBound_of_orders {th : QCDTheory} (hξ : th.gaugeParam = 1) (f : Fin th.nf)
    (hv₁ : OrderBound th f .vertexFirst) (hl : OrderBound th f .ladder) (hv₂ : OrderBound th f .vertexSecond) :
    NonVacuityZero.FamilyBound th f := by
  rintro i x μr hμ G hG ⟨o, T, p, q, y, z, ho, H⟩
  rcases ho with rfl | rfl | rfl | rfl
  · exact hv₁ i x μr hμ G hG T p q y z H
  · exact hl i x μr hμ G hG T p q y z H
  · exact orderBound_struck hξ f i x μr hμ G hG T p q y z H
  · exact hv₂ i x μr hμ G hG T p q y z H

end DISFact.NonVac
