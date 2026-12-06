import DISFact.Graphs.GraphValues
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

**Scales** (multi-scale H4/H5, decision Q-RG17/D4 option 1, 2026-12-02): each region `R` has its
own radial variable `λ_R` ([RG.12]); the collinear scale of the graph is
`λ* = min_{R not maximal} λ_R`, or `Q` if every region is maximal or there is none ([RG.12a]).
-/

namespace DISFact

variable {nf : ℕ}

/-- **[RG.11] TODO-def. Approximator** `T_R` for region `R` of `Γ`, for target `T` at `(x, Q)`;
linear on integrands.

**All-orders:** one-gluon K-gluon form and massless on-shell target partons, provisional at one loop
(Q13, #52). -/
noncomputable def approx (T : TargetSubgraph nf) (Γ : CutGraph nf) (R : Region Γ) (x Q : ℝ) :
    Integrand Γ →ₗ[ℂ] Integrand Γ :=
  sorry

/-- **[RG.12] TODO-def. Region scale** `λ_R(ℓ)`, one per region (decision Q-RG17/D4 option 1,
2026-12-02; `NOTES/design-qd.md` appendix): the maximum of `√(|k⁻| P⁺ + k_T²)` over the
propagators of `Γ` with an end in `A(R)`, target legs excluded (H3 controls them), and `0` if
there are no such propagators. Since `A(R) ⊇ A(R')` for `R ≤ R'`, `λ_R ≥ λ_{R'}`; a maximal
region whose `A` is only the target has `λ = 0` (Collins's all-hard region).

**All-orders:** one radial scale per region; nested and overlapping regions need several (Q13/Q14,
#52). -/
noncomputable def regionScale (T : TargetSubgraph nf) (Γ : CutGraph nf) (R : Region Γ) :
    LoopMomenta Γ → ℝ :=
  sorry

/-- **[RG.12a] Collinear scale** `λ*(ℓ)` of a graph (decision Q-RG17/D4 option 1, 2026-12-02):
the minimum of `λ_R(ℓ)` over the regions `R` that are not maximal, or `Q` if every region is
maximal or there is no region. -/
noncomputable def collinearScale (T : TargetSubgraph nf) (Γ : CutGraph nf) (Q : ℝ)
    (ℓ : LoopMomenta Γ) : ℝ :=
  open Classical in
  if h : (Finset.univ.filter fun R : Region Γ => ¬ IsMax R).Nonempty then
    (Finset.univ.filter fun R : Region Γ => ¬ IsMax R).inf' h fun R => regionScale T Γ R ℓ
  else Q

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

/-- **[RG.15a] Collinear-subtracted integrand** `Γ − ∑_{R not maximal} C_R Γ` (multi-scale H5,
decision Q-RG17/D4 option 1, 2026-12-02). -/
noncomputable def collinearSubtracted (th : QCDTheory) (ct : CounterTerms th.nf)
    (T : TargetSubgraph th.nf) (Γ : CutGraph th.nf) (i : StructFn) (x Q μr : ℝ) :
    Integrand Γ :=
  open Classical in
  disIntegrand th ct T Γ i x Q μr -
    ∑ R ∈ Finset.univ.filter (fun R : Region Γ => ¬ IsMax R), regionTerm th ct T Γ i x Q μr R

/-- **[RG.15b] Maximal-region terms** `∑_{R maximal} C_R Γ` (multi-scale H5, decision
Q-RG17/D4 option 1, 2026-12-02). -/
noncomputable def maximalTerms (th : QCDTheory) (ct : CounterTerms th.nf)
    (T : TargetSubgraph th.nf) (Γ : CutGraph th.nf) (i : StructFn) (x Q μr : ℝ) :
    Integrand Γ :=
  open Classical in
  ∑ R ∈ Finset.univ.filter (fun R : Region Γ => IsMax R), regionTerm th ct T Γ i x Q μr R

/-- **[RG.15c]** The remainder is the collinear-subtracted integrand minus the maximal-region
terms. -/
theorem regionRemainder_eq_sub (th : QCDTheory) (ct : CounterTerms th.nf)
    (T : TargetSubgraph th.nf) (Γ : CutGraph th.nf) (i : StructFn) (x Q μr : ℝ) :
    regionRemainder th ct T Γ i x Q μr =
      collinearSubtracted th ct T Γ i x Q μr - maximalTerms th ct T Γ i x Q μr := by
  classical
  rw [regionRemainder, Subtraction.remainder, collinearSubtracted, maximalTerms,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun R : Region Γ => IsMax R)]
  simp only [regionTerm]
  abel

end DISFact
