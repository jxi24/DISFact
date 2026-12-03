import DISFact.Foundations.LightCone

/-!
# Chapter 3 — Light-front variables of loop momenta and cut lines

Design: `NOTES/design-lightfront.md` §1–§2 (approved by the project lead, 2026-12-02), with the
cut-line amendment of 2026-12-03 (decision 3 on `NOTES/report-agent-G-O1.md` §7).

After the `k⁻` integral of each loop is done (by residues for a virtual loop, [G.35b]; by the cut
`δ⁺` for a loop through a cut line), a loop momentum is described by its light-front variables
`(k⁺, k_T) ∈ ℝ × ℝ²` ([LF.6]).

On a cut line whose `(k⁺, k_T)` are integration variables, `2π δ⁺(k²)` fixes
`k⁻ = k_T²/(2k⁺)` ([LF.7], [LF.8]). The factor left over after the `k⁻` integral,
`2π θ(k⁺)/(2k⁺)`, goes into the integrand ([LF.10]); this is why the cut measure is plain
Lebesgue measure ([G.31a]). The identity [LF.9], `k² = 2k⁺(k⁻ − k_T²/(2k⁺))`, shows that `k²` is
linear in `k⁻` with slope `2k⁺`, which is the Jacobian.

`δ⁺` is solved for whichever light-front component is not an integration variable. For the
struck quark `K = k + q` of the Born and virtual DIS graphs in phase C, no loop momentum flows
through `K`: then `K² = 2k⁺q⁻(1 − z)` ([LF.11]), and `2π δ⁺(K²)` is the distribution
`(2π/(2k⁺q⁻)) δ(1 − z)` of the partonic variable `z` ([LF.12]).
-/

namespace DISFact

namespace LF

/-- **[LF.6] Light-front variables of a momentum** `(k⁺, k_T) ∈ ℝ × ℝ²`, the coordinates left
after the `k⁻` integral (`NOTES/design-lightfront.md` §1). -/
abbrev Momentum : Type := ℝ × EuclideanSpace ℝ (Fin 2)

/-- **[LF.7] On-shell minus component** `k⁻ = k_T²/(2k⁺)` of a massless momentum with plus
component `k⁺ ≠ 0`, the value fixed by `δ⁺(k²)` on a cut line. -/
noncomputable def onShellMinus (kplus : ℝ) (kperp : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ‖kperp‖ ^ 2 / (2 * kplus)

/-- **[LF.8] On-shell momentum** of a cut line with light-front variables `(k⁺, k_T)`:
`(k⁺, k_T²/(2k⁺), k_T)`. -/
noncomputable def onShell (k : Momentum) : LC := ⟨k.1, onShellMinus k.1 k.2, k.2⟩

/-- **[LF.9]** For `k⁺ ≠ 0`, `k² = 2k⁺ (k⁻ − k_T²/(2k⁺))`: the argument of `δ⁺(k²)` is linear in
`k⁻` with slope `2k⁺`, so the `k⁻` integral of `2π δ⁺(k²)` leaves `2π θ(k⁺)/(2k⁺)` ([LF.10]). -/
theorem dot_self_eq (k : LC) (h : k.plus ≠ 0) :
    LC.dot k k = 2 * k.plus * (k.minus - onShellMinus k.plus k.perp) := by
  simp only [LC.dot, onShellMinus, real_inner_self_eq_norm_sq]
  field_simp
  ring

/-- **[LF.8a]** The on-shell momentum of a cut line is light-like. -/
theorem dot_onShell_self (k : Momentum) (h : k.1 ≠ 0) : LC.dot (onShell k) (onShell k) = 0 := by
  rw [dot_self_eq _ h]
  simp [onShell]

/-- **[LF.10] Cut-line factor** `2π θ(k⁺)/(2k⁺) = π θ(k⁺)/k⁺`: what `2π δ⁺(k²)` leaves in the
integrand after its `k⁻` integral ([LF.9]). It is `0` for `k⁺ ≤ 0` (positive energy). -/
noncomputable def cutFactor (kplus : ℝ) : ℝ := if 0 < kplus then Real.pi / kplus else 0

/-- **[LF.10a]** The cut-line factor is non-negative. -/
theorem cutFactor_nonneg (kplus : ℝ) : 0 ≤ cutFactor kplus := by
  unfold cutFactor
  split_ifs with h
  · exact div_nonneg Real.pi_pos.le h.le
  · exact le_rfl

/-- **[LF.11] Struck quark in phase C.** For a collinear on-shell target parton
`k = (k⁺, 0, 0_T)` and `q = (−z k⁺, q⁻, 0_T)`, `(k + q)² = 2k⁺q⁻(1 − z)`. No loop momentum flows
through `K = k + q` in the Born and virtual graphs, so `δ⁺(K²)` is solved for `z`
(`NOTES/design-lightfront.md` §2, amendment of 2026-12-03). -/
theorem struck_dot_self (kplus qminus z : ℝ) :
    LC.dot ⟨kplus - z * kplus, qminus, 0⟩ ⟨kplus - z * kplus, qminus, 0⟩ =
      2 * kplus * qminus * (1 - z) := by
  simp only [LC.dot, inner_zero_left]
  ring

/-- **[LF.12] Weight of the struck-quark cut in phase C:** `2π δ⁺(K²) = (2π/(2k⁺q⁻)) δ(1 − z)`
for `k⁺, q⁻ > 0` ([LF.11]), so a Born or virtual phase-C graph contributes this weight times the
`δ(1 − z)` term of its `CoeffFn` ([G.37]). -/
noncomputable def struckCutWeight (kplus qminus : ℝ) : ℝ := Real.pi / (kplus * qminus)

end LF

end DISFact
