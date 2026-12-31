import DISFact.Assembly.NonVacuityBorn
import DISFact.Assembly.NonVacuityDisFinite
import DISFact.Assembly.NonVacuityPdf
import DISFact.Assembly.NonVacuity

/-!
# Chapter 8: [P5.V.1] from the four graph families at order two

`NOTES/plan-nonvacuity.md`, task Z. All parts of [P5.V.1] for the witness, except the limit and the power bound of the cut
sums of the ladder, struck-line and vertex families at `k = 2`. These are the hypothesis `FamilyBound`; it is not proved here.
-/

namespace DISFact

open Filter Topology

namespace NonVacuityZero

variable {th : QCDTheory}

/-- **[P5.V.1.Z5.d1] What remains at order two:** for each forward graph of one of the four families, the cut sum of the
remainder has a limit `L Q` at every `Q > 0`, and `L` is power suppressed. A condition, not a theorem. -/
def FamilyBound (th : QCDTheory) (f : Fin th.nf) : Prop :=
  ∀ (i : StructFn) (x : Set.Ioo (0 : ℝ) 1) (μr : ℝ), 0 < μr → ∀ G ∈ forwardGraphs th.nf 2, Family G f →
    ∃ L : ℝ → ℂ, (∃ p > (0 : ℝ), ∃ N : ℕ, L =O[atTop] powerScale (edgeQuarkTarget th.nf f).m p N) ∧
      ∀ Q, 0 < Q → Tendsto (fun ε => ∑ s ∈ cutsOf th.nf 2 G,
        remainderValueDExt radialDimReg th (nonVacuityScheme th).ct (edgeQuarkTarget th.nf f) ⟨G, s⟩ i x Q μr ε)
          (𝓝[≠] 0) (𝓝 (L Q))

/-- **[P5.V.1.Z5.h1] H1 through `K = 1`** for the witness in Feynman gauge. The gauge enters only in `se_finite`. -/
theorem finiteFor_one (hg : th.gaugeParam = 1) (f : Fin th.nf) :
    (nonVacuityScheme th).FiniteFor (edgeQuarkTarget th.nf f) 1 where
  dis_finite _ hk i _ _ μr hx _ hQ _ := dis_finite_le_one _ f hk i hx hQ μr
  pdf_finite _ hk a μf μr ξ _ _ _ _ := pdf_finite_le_one _ (nonVacuityScheme_valid th) f hk a μf μr ξ
  se_finite := nonVacuityScheme_se_finite th hg

/-- **[P5.V.1.Z5.h2] H1 through `K = 2`** from the families. -/
theorem finiteFor_two_of_families (hg : th.gaugeParam = 1) (f : Fin th.nf) (h : FamilyBound th f) :
    (nonVacuityScheme th).FiniteFor (edgeQuarkTarget th.nf f) 2 where
  dis_finite k hk i x Q μr hx hx1 hQ hμ := by
    rcases Nat.lt_or_ge k 2 with h1 | h1
    · exact dis_finite_le_one _ f (by omega) i hx hQ μr
    obtain rfl : k = 2 := by omega
    refine dis_finite_two_of_graphRemainder hg _ (nonVacuityScheme_valid th)
      (fun g p2 μ hp hm => nonVacuityScheme_se_finite th hg g p2 μ hp hm) _ (edgeQuarkTarget_collinearScaling th.nf f) i
      ⟨x, hx, hx1⟩ hQ hμ (fun a => NonVacuityPdf.pdf_finite_two hg f a μr μr x hx hx1.le hμ hμ)
      (graphLimit_two_of_families _ f i x Q μr fun G hG hF => ?_)
    obtain ⟨L, -, hL⟩ := h i ⟨x, hx, hx1⟩ μr hμ G hG hF
    exact ⟨L Q, hL Q hQ⟩
  pdf_finite k hk a μf μr ξ hξ hξ1 hf hμ := by
    rcases Nat.lt_or_ge k 2 with h1 | h1
    · exact pdf_finite_le_one _ (nonVacuityScheme_valid th) f (by omega) a μf μr ξ
    obtain rfl : k = 2 := by omega
    exact NonVacuityPdf.pdf_finite_two hg f a μf μr ξ hξ hξ1 hf hμ
  se_finite := nonVacuityScheme_se_finite th hg

/-- **[P5.V.1.Z5.h3] `GraphRemainderSuppressed` [P5.S.d2]** from the families. -/
theorem graphRemainderSuppressed_of_families (f : Fin th.nf) (h : FamilyBound th f) :
    GraphRemainderSuppressed (nonVacuityScheme th) (edgeQuarkTarget th.nf f) 2 := by
  intro k hk i x μr hμ G hG
  rcases Nat.lt_or_ge k 2 with h1 | h1
  · exact graphClause_le_one _ f (by omega) i x μr G
  obtain rfl : k = 2 := by omega
  refine graphClause_two_of_families _ f (fun i x μr hμ G hG hF => ?_) i x μr hμ G hG
  obtain ⟨L, hO, hL⟩ := h i x μr hμ G hG hF
  exact ⟨L, hO, (eventually_gt_atTop 0).mono hL⟩

/-- **[P5.V.1.Z5] The statement [P5.V.1] from the four families at order two.** -/
theorem nonvacuous_of_families (h : ∀ th : QCDTheory, th.gaugeParam = 1 → ∀ f : Fin th.nf, th.charge f ≠ 0 → FamilyBound th f) :
    OneLoopGraphRemainderNonvacuous := fun th hg =>
  ⟨nonVacuityScheme th, nonVacuityScheme_valid th, fun f hf => ⟨edgeQuarkTarget th.nf f,
    edgeQuarkTarget_collinearScaling th.nf f, finiteFor_two_of_families hg f (h th hg f hf),
    graphRemainderSuppressed_of_families f (h th hg f hf), ⟨_, edgeQuarkTarget_density_ne th.nf f⟩,
    exists_F_zero_ne _ f hf⟩⟩

end NonVacuityZero

end DISFact
