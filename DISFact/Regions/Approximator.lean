import DISFact.Regions.Region
import DISFact.Graphs.FeynmanRules
import DISFact.Subtraction.Identity

/-!
# Chapter 5 — Regions: the approximator `T_R` and region neighborhoods

`T_R` is the collinear approximation for region `R`: it projects the momenta entering `H` from `A`
onto the plus direction (`k ↦ (k⁺, 0, 0_T)`, [F1.14]), projects the spinor structure with
`γ⁺γ⁻/4` (and its gluon analogue), and applies the Grammer–Yennie (K-gluon) replacement
`g^{μν} → k^μ n^ν/(k·n)`-type to the `A⁺` gluons.

**TODO-def.** `approx` and `regionNbhd` act on the integrands of [G.35] and need the same
convention decisions (frame, `γ⁺γ⁻/4` normalization, K-gluon form: `NOTES/questions.md` Q5, Q9,
Q13). The size of the neighborhoods is the parameter `κ` (Collins's power-counting scale).
-/

namespace DISFact

variable {nf : ℕ}

/-- **[RG.11] TODO-def. Approximator** `T_R` for region `R` of `Γ`, for target `T` at `(x, Q)`;
linear on integrands. -/
noncomputable def approx (T : TargetSubgraph nf) (Γ : CutGraph nf) (R : Region Γ) (x Q : ℝ) :
    Integrand Γ →ₗ[ℂ] Integrand Γ :=
  sorry

/-- **[RG.12] TODO-def. Neighborhood of the pinch surface of `R`** of size `κ`: loop momenta for
which every line of `A(R)` is target-collinear (`|k⁻| ≲ κ m²/P⁺`, `|k_T| ≲ κ m`) and every line of
`H(R)` is hard (all components `≳ Q/κ`). -/
noncomputable def regionNbhd (T : TargetSubgraph nf) (Γ : CutGraph nf) (R : Region Γ)
    (κ x Q : ℝ) : Set (LoopMomenta Γ) :=
  sorry

/-- **[RG.13] Subtraction terms of a DIS cut graph:** `C_R Γ = T_R(Γ − ∑_{R'<R} C_{R'} Γ)` applied
to the integrand of `Γ` ([P2.d1] specialized to the region poset of `Γ`). -/
noncomputable def regionTerm (th : QCDTheory) (ct : CounterTerms th.nf)
    (T : TargetSubgraph th.nf) (Γ : CutGraph th.nf) (i : StructFn) (x Q μr : ℝ) (R : Region Γ) :
    Integrand Γ :=
  Subtraction.subtractionTerm (fun R' => (approx T Γ R' x Q).toAddMonoidHom)
    (disIntegrand th ct T Γ i x Q μr) R

/-- **[RG.14]** What remains of `Γ` before `R` is subtracted: `Γ − ∑_{R'<R} C_{R'} Γ`. -/
noncomputable def regionBefore (th : QCDTheory) (ct : CounterTerms th.nf)
    (T : TargetSubgraph th.nf) (Γ : CutGraph th.nf) (i : StructFn) (x Q μr : ℝ) (R : Region Γ) :
    Integrand Γ :=
  Subtraction.beforeRegion (fun R' => (approx T Γ R' x Q).toAddMonoidHom)
    (disIntegrand th ct T Γ i x Q μr) R

/-- **[RG.15] Remainder of a DIS cut graph:** `Γ − ∑_R C_R Γ`. -/
noncomputable def regionRemainder (th : QCDTheory) (ct : CounterTerms th.nf)
    (T : TargetSubgraph th.nf) (Γ : CutGraph th.nf) (i : StructFn) (x Q μr : ℝ) :
    Integrand Γ :=
  Subtraction.remainder (fun R' => (approx T Γ R' x Q).toAddMonoidHom)
    (disIntegrand th ct T Γ i x Q μr)

end DISFact
