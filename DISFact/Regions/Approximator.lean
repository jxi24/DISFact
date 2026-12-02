import DISFact.Regions.Region
import DISFact.Graphs.FeynmanRules
import DISFact.Subtraction.Identity

/-!
# Chapter 5 — Regions: the approximator `T_R` and region neighborhoods

`T_R` is the collinear approximation for region `R`: it projects the momenta entering `H` from `A`
onto the plus direction (`k ↦ (k⁺, 0, 0_T)`, [F1.14]), projects the spinor structure with
`γ⁺γ⁻/4` (and its gluon analogue), and applies the Grammer–Yennie (K-gluon) replacement
`g^{μν} → k^μ n^ν/(k·n)`-type to the `A⁺` gluons.

**TODO-def.** `approx` and `regionScale` act on the integrands of [G.35] (conventions:
`NOTES/questions.md` Q5, Q9, Q13; one-loop answers provisional).
-/

namespace DISFact

variable {nf : ℕ}

/-- **[RG.11] TODO-def. Approximator** `T_R` for region `R` of `Γ`, for target `T` at `(x, Q)`;
linear on integrands. -/
noncomputable def approx (T : TargetSubgraph nf) (Γ : CutGraph nf) (R : Region Γ) (x Q : ℝ) :
    Integrand Γ →ₗ[ℂ] Integrand Γ :=
  sorry

/-- **[RG.12] TODO-def. Region scale** `λ(ℓ)` (one loop, `NOTES/questions.md` Q13 provisional):
`λ = √(|k⁻| P⁺ + k_T²)` of the collinear loop line of `Γ` (zero for graphs without a QCD loop
line, where it is the scale of the target legs). The collinear approximator is accurate for
`λ ≪ Q`, the hard approximator for `λ ≫ m`. Replaces the region neighborhoods `U_R(κ)` of the
earlier draft, which is exact for a total order of regions. -/
noncomputable def regionScale (T : TargetSubgraph nf) (Γ : CutGraph nf) : LoopMomenta Γ → ℝ :=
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
