import DISFact.Regions.Hypotheses
import DISFact.DimReg.SplitDR

/-!
# [P5.G] Targets with a regular quark-pair amplitude

Two conditions on the target, next to H3, for the theorem that derives H1 finiteness and the power suppression of the
one-loop remainder instead of assuming them (#387; approved by the project lead on 2026-12-30, `NOTES/questions/Q-GENERIC.md`).
H3 itself is unchanged. The conditions concern the forward amplitude with one quark or antiquark pair.

Nothing is derived from them in this file.
-/

namespace DISFact

/-- **[P5.G.d1]** One-sided power expansions of every order from the right at `u₀`. -/
def RightExpandable (g : ℝ → ℂ) (u₀ : ℝ) : Prop :=
  ∀ N : ℕ, ∃ E : DR.IRExpansion (fun h => g (u₀ + h)), (N : ℝ) ≤ E.order

namespace TargetSubgraph

variable {nf : ℕ} (T : TargetSubgraph nf)

/-- **[P5.G.d2]** The two legs of a quark pair (`a = true`) or an antiquark pair (`a = false`), left and right of the cut. -/
def pairLegsOf (f : Fin nf) (a : Bool) : List (FieldKind nf × Bool) :=
  [(if a then .quark f else .antiquark f, true), (if a then .antiquark f else .quark f, false)]

/-- **[P5.G.d3]** The forward pair amplitude as a function of `k⁻ = u`, at fixed `p = (k⁺, k_T)`. -/
noncomputable def pairSlice (f : Fin nf) (a : Bool) (p : LF.Momentum)
    (s : (j : Fin (pairLegsOf f a).length) → ((pairLegsOf f a).get j).1.spinIdx)
    (c : (j : Fin (pairLegsOf f a).length) → ((pairLegsOf f a).get j).1.colorIdx) (u : ℝ) : ℂ :=
  T.amp (pairLegsOf f a) (fun _ => ⟨p.1, u, p.2⟩) s c

/-- **[P5.G.d4] Expansion in `k⁻`.** At fixed `0 < k⁺ < P⁺` and `k_T` the pair amplitude has power expansions from the right at
every `k⁻`. Without them the radial continuation gives a real cut the value 0. No bound on the coefficients is asked for. -/
def MinusExpandable : Prop := ∀ f a s c (p : LF.Momentum), 0 < p.1 → p.1 < T.Pplus →
  ∀ u, RightExpandable (T.pairSlice f a p s c) u

/-- **[P5.G.d5] Regular edge.** The pair amplitude vanishes at `k⁺ = P⁺`, and its Hölder constant in `k⁻` grows at most like a
power of `1/(1 - ξ)` as `ξ = k⁺/P⁺ → 1`. The clause `holder` of H3 does not limit this growth, and without a limit H1 can fail
(`NOTES/generic-class-graphs.md`, section 5; paper argument). -/
structure EdgeRegular : Prop where
  /-- the amplitude is 0 at `k⁺ = P⁺` -/
  edge : ∀ f a s c (p : LF.Momentum), p.1 = T.Pplus → ∀ u, T.pairSlice f a p s c u = 0
  /-- Hölder continuity in `k⁻` with a constant of power growth at `ξ → 1` -/
  holder : ∃ α M : ℝ, 0 < α ∧ α ≤ 1 ∧ 0 ≤ M ∧ ∀ f a s c, ∀ δ : ℝ, 0 < δ → ∃ C : ℝ,
    ∀ (p : LF.Momentum) (u u' : ℝ), δ * T.Pplus ≤ p.1 → p.1 < T.Pplus →
      ‖T.pairSlice f a p s c u - T.pairSlice f a p s c u'‖ ≤
        C * (1 - p.1 / T.Pplus) ^ (-M) * (|u - u'| * T.Pplus / T.m ^ 2) ^ α

end TargetSubgraph

end DISFact
