import DISFact.Regions.Approximator
import DISFact.Graphs.SchemeConstants
import DISFact.DimReg.Continuation

/-!
# Pieces of B21 condition 2 ([R.15a])

`NOTES/blockers/B21.md`, "Condition 2 as a Lean statement": [R.15a] reduces to
(c2.0) dim-reg continuity, (c2.i)/(c2.ii) the compensator lemma [G.35s.5] at the real and at the
on-shell `k̂` kinematics, and (c2.iii) `T_H`-invariance of the on-shell hard map. This file holds
the parts that follow from the existing construction:
* (c2.iii) [RG.11.d13a]–[RG.11.d13e]: every term of `approxTerm A t` keeps `t`'s routing,
  kinematic data and UV subtractions and has `hardPlus = targetLoop t`; a second approximation
  (`T_H` after `C_c`) sets the same on-shell loop, so the on-shell hard map is unchanged by `T_H`;
* (c2.ii) [G.35s.5a]: [G.35s.5] for the compensator input [GE.E30a] of any term, in particular of
  the on-shell terms of `approxTerm`;
* (c2.0) [P0.6g]: the radial continuation of one integrand tends to its Lebesgue integral at a
  non-pole dimension where the integral converges.
-/

namespace DISFact

open Filter Topology Complex Set MeasureTheory

variable {nf : ℕ}

/-- **[RG.11.d13a]** The hard-cut coordinate [RG.11.d12] depends on the routing only. -/
theorem targetLoop_congr_route {Γ : CutGraph nf} {t t' : GE.Term Γ} (h : t'.route = t.route) :
    targetLoop t' = targetLoop t := by
  have hcoord : GE.coordLoop t' = GE.coordLoop t := by
    funext c
    simp only [GE.coordLoop, h]
  have hstep (taken : List (Fin Γ.g.loops)) : GE.solveStep t' taken = GE.solveStep t taken := by
    funext acc c
    simp only [GE.solveStep, hcoord, h]
  have hmat : GE.solveMat t' = GE.solveMat t := by
    funext l i i'
    simp only [GE.solveMat, h]
  have hgr : GE.solveLoopsGreedy t' = GE.solveLoopsGreedy t := by
    simp only [GE.solveLoopsGreedy, hcoord, hstep]
  have hcand : GE.solveCands t' = GE.solveCands t := by
    simp only [GE.solveCands, h]
  simp only [targetLoop, GE.solveLoops, hgr, hcand, hmat, GE.tgtLoop, h]

/-- **[RG.11.d13b]** The on-shell hard map [RG.11.d13] is idempotent. -/
@[simp] theorem onShellHard_onShellHard {Γ : CutGraph nf} (t : GE.Term Γ) :
    onShellHard (onShellHard t) = onShellHard t := rfl

/-- **[RG.11.d13c.h1]** Approximation sets the leading-power flag alongside the on-shell loop. -/
private theorem approxTerm_support_kinematics {Γ : CutGraph nf}
    (A : Finset (Fin Γ.g.nV)) (t : GE.Term Γ) :
    ∀ u ∈ (approxTerm A t).support, u.route = t.route ∧ u.hardPlus = targetLoop t ∧
      u.kin = t.kin ∧ u.uvSub = t.uvSub ∧ u.pdfCt = t.pdfCt ∧ u.leadingPower = true := by
  set P : Set (GE.Term Γ) := {u | u.route = t.route ∧ u.hardPlus = targetLoop t ∧
      u.kin = t.kin ∧ u.uvSub = t.uvSub ∧ u.pdfCt = t.pdfCt ∧ u.leadingPower = true} with hP
  have hmem : approxTerm A t ∈ Finsupp.supported ℂ ℂ P := by
    unfold approxTerm
    split
    · exact Finsupp.single_mem_supported ℂ _
        (by simp [hP, addPair, kGluonsExcept, momProj, onShellHard]; rfl)
    · split_ifs
      · exact Submodule.sum_mem _ fun _ _ => Submodule.sum_mem _ fun _ _ =>
          Finsupp.single_mem_supported ℂ _
            (by simp [hP, addPair, kGluonsExcept, momProj, onShellHard]; rfl)
      · exact Finsupp.single_mem_supported ℂ _
          (by simp [hP, kGluonsExcept, momProj, onShellHard]; rfl)
    · exact Finsupp.single_mem_supported ℂ _
        (by simp [hP, kGluonsExcept, momProj, onShellHard]; rfl)
  intro u hu
  exact (Finsupp.mem_supported ℂ _).mp hmem hu

/-- **[RG.11.d13c] Fields kept by the approximation** (B21 (c2.iii)): every term of
[RG.11.d8] `approxTerm A t` has `t`'s routing, kinematic data, UV subtractions and PDF-counterterm
data, and its on-shell hard loop is `t`'s target-leg loop [RG.11.d12]. -/
theorem approxTerm_support_fields {Γ : CutGraph nf} (A : Finset (Fin Γ.g.nV)) (t : GE.Term Γ) :
    ∀ u ∈ (approxTerm A t).support, u.route = t.route ∧ u.hardPlus = targetLoop t ∧
      u.kin = t.kin ∧ u.uvSub = t.uvSub ∧ u.pdfCt = t.pdfCt := by
  intro u hu
  obtain ⟨hr, hh, hk, hs, hc, -⟩ := approxTerm_support_kinematics A t u hu
  exact ⟨hr, hh, hk, hs, hc⟩

/-- **[R.15a.3.p3.h5m0] Approximated terms are at leading power:** every term of `approxTerm A t`
has `leadingPower = true` ([RG.11] after B68 (A)). -/
theorem approxTerm_support_leadingPower {Γ : CutGraph nf} (A : Finset (Fin Γ.g.nV))
    (t : GE.Term Γ) : ∀ u ∈ (approxTerm A t).support, u.leadingPower = true :=
  fun u hu => (approxTerm_support_kinematics A t u hu).2.2.2.2.2

/-- **[RG.11.d13d] `T_H` keeps the on-shell hard map** (B21 (c2.iii)): for a term `u` of
`approxTerm A t` (e.g. `C_c Γ`) and a term `u'` of `approxTerm A' u` (e.g. `T_H C_c Γ`), the
second approximation puts the same loop on shell, `u'.hardPlus = u.hardPlus`, with the same
routing and kinematic data. By [GE.E14m] the on-shell `k̂⁺`, the blob point
`(k̂⁺, k⁻_exact, k_T)` and the Jacobian are read from `hardPlus`, the routing and the kinematic
data only, so they are the same for `u'` and `u`. -/
theorem approxTerm_approxTerm_hardPlus {Γ : CutGraph nf} (A A' : Finset (Fin Γ.g.nV))
    (t : GE.Term Γ) {u : GE.Term Γ} (hu : u ∈ (approxTerm A t).support)
    {u' : GE.Term Γ} (hu' : u' ∈ (approxTerm A' u).support) :
    u'.hardPlus = u.hardPlus ∧ u'.route = u.route ∧ u'.kin = u.kin ∧ u'.uvSub = u.uvSub := by
  obtain ⟨hr, hh, hk, hs, -⟩ := approxTerm_support_fields A t u hu
  obtain ⟨hr', hh', hk', hs', -⟩ := approxTerm_support_fields A' u u' hu'
  refine ⟨?_, hr', hk', hs'⟩
  rw [hh', hh]
  exact targetLoop_congr_route hr

/-- **[RG.11.d13e]** The approximation of an on-shell term (`hardPlus` already set by a first
approximation) sets the on-shell loop to the one it already has: `onShellHard` acts as the
identity on the hard kinematics of the terms of `approxTerm A t`. -/
theorem onShellHard_of_mem_approxTerm {Γ : CutGraph nf} (A : Finset (Fin Γ.g.nV))
    (t : GE.Term Γ) {u : GE.Term Γ} (hu : u ∈ (approxTerm A t).support) :
    onShellHard u = u := by
  obtain ⟨hr, hh, -, -, -, hp⟩ := approxTerm_support_kinematics A t u hu
  have : targetLoop u = u.hardPlus := by
    rw [hh]; exact targetLoop_congr_route hr
  simp only [onShellHard, this, ← hp]

/-- **[G.35s.5a] The compensator lemma for one term** (B21 (c2.i), (c2.ii)): for the
angle-averaged input [GE.E30a] of the `uvSub` entry on loop `j` of a term `u` at the point `ℓ`,
with `ρ(ε) = A_ε` its `t⁻¹` coefficient [G.35s.d6], the compensated subtraction reproduces the
MS-bar counterterm entry, [G.35s.5], as soon as `ε ↦ A_ε` is differentiable at `0`. The lemma
does not look at the kinematics: it holds verbatim for the on-shell terms of `approxTerm`
(`hardPlus` set, `k̂⁺` from [GE.E14m], B24 (a) mapping (d)), where the kinematics enter only
through the differentiability hypothesis. Since 2026-12-23 (B105) the subtraction [G.35s.d8] has the
first-order coefficient `A₀ + ε C` instead of `A_ε`; this lemma, for the full `A_ε`, stays true and
shows that both have the same limit. For `K̂⁺ > 0` the hard map is smooth near `l_T = ∞`;
B21's zero mode (the failure of differentiability) arose only at `K̂⁺ = 0`, which mapping (d)
avoids. -/
theorem tendsto_uvBarInput_compensated {Γ : CutGraph nf} (u : GE.Term Γ) (j : Fin Γ.g.loops)
    (ℓ : Fin Γ.g.loops → LF.Momentum)
    (hρ : DifferentiableAt ℂ (fun ε => uvLogCoeff (GE.uvBarInput u j ℓ ε)) 0)
    {B : ℂ → ℂ} (hB : Tendsto B (𝓝[≠] 0) (𝓝 1)) :
    Tendsto (fun ε : ℂ => (4 * Real.pi : ℂ) ^ ε * Gamma ε * uvLogCoeff (GE.uvBarInput u j ℓ ε) -
        uvCompensator (GE.uvBarInput u j ℓ) * B ε -
        msbarFactor ε * uvLogCoeff (GE.uvBarInput u j ℓ 0) / ε) (𝓝[≠] 0) (𝓝 0) :=
  tendsto_compensated_sub_msbar hρ.hasDerivAt hB

/-- **[P0.6g] Dim-reg continuity for one integrand** (B21 (c2.0), fixed integrand): at a
dimension `s₀` off the poles where `r^{s₀−1} f` is integrable, the radial continuation [P0]
tends to the Lebesgue integral as `s → s₀` ([P0.6], [P0.3]). The family form needed by [R.15a]
(integrand depending on `ε` through `d`-dimensional numerators and `μ^{2ε}`) needs admissibility
data holomorphic in `ε` for the remainder integrands (`NOTES/blockers/B21.md`, (c2.0)). -/
theorem DR.tendsto_radialDR_radialIntegral {f : ℝ → ℂ} (A : DR.RadialAdmissible f) {ρ₀ : ℝ}
    (h₀ : 0 < ρ₀) {s₀ : ℂ} (hs : s₀ ∉ closure A.poles)
    (hint : IntegrableOn (fun r : ℝ => (r : ℂ) ^ (s₀ - 1) * f r) (Ioi 0)) :
    Tendsto (DR.radialDR A ρ₀) (𝓝 s₀) (𝓝 (DR.radialIntegral s₀ f)) := by
  rw [← DR.radialDR_eq_radialIntegral A h₀ hint]
  exact (DR.analyticAt_radialDR A h₀ hs).continuousAt.tendsto

end DISFact
