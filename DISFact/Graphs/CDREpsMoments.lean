import DISFact.Graphs.CDREps
import DISFact.DimReg.SplitIsotropic

/-!
# Chapter 3 — The moment inputs of N.E5 `same_scheme` from radial dim reg

[N.E5] `Chain.same_scheme` takes the isotropic moments `⟨v²⟩ = (2/(d − 2)) T` and
`⟨l_ε²⟩ = ((d − 4)/(d − 2)) T` as inputs. [P0.I5k] proves them for `radialDimReg` with the
hard-loop scheme `D.integral (2 − 2ε) 2` (Q-G9 (b), `s = d − 2`) and the tadpole denominator
`(‖v‖² + k_⊥² + μ)^{−b}`, `T` being the full transverse moment at `r = 0`. This file feeds them in.

Signs: `same_scheme` is written with Minkowski squares, `v² = −‖v‖²`, `l_ε² = −ρ²`,
`l_T² = −k²`. The identities are linear and homogeneous in `(⟨v²⟩, ⟨l_ε²⟩, T)`, so the
common sign flip does not matter; [N.E5c] uses the Minkowski signs.
-/

namespace DISFact

namespace Chain

open DiracModel4 Complex Filter

/-- **[N.E5a]** `same_scheme` with the moments as hypotheses: if `V = (2/(d − 2)) T` and
`E = ((d − 4)/(d − 2)) T`, the `r = 2` reduction with moments `V`, `E` equals the `r = 0` CDR. -/
theorem same_scheme_of_moments (d : ℂ) (hd2 : d ≠ 2) (hd4 : d ≠ 4) (V E T : ℂ)
    (hV : V = 2 / (d - 2) * T) (hE : E = (d - 4) / (d - 2) * T)
    (X : Matrix (Fin 4) (Fin 4) ℂ) :
    (V / 2) • (S4 X - DiracModel4.γ FourD.nP * X * DiracModel4.γ FourD.nM -
        DiracModel4.γ FourD.nM * X * DiracModel4.γ FourD.nP) +
      (E / (d - 4)) •
        (swLin (DiracModelD.rules d) X - DiracModel4.γ FourD.nP * X * DiracModel4.γ FourD.nM -
          DiracModel4.γ FourD.nM * X * DiracModel4.γ FourD.nP +
          DiracModel4.γ FourD.e1 * X * DiracModel4.γ FourD.e1 +
          DiracModel4.γ FourD.e2 * X * DiracModel4.γ FourD.e2) =
      (T / (d - 2)) • (swLin (DiracModelD.rules d) X -
        DiracModel4.γ FourD.nP * X * DiracModel4.γ FourD.nM -
        DiracModel4.γ FourD.nM * X * DiracModel4.γ FourD.nP) := by
  subst hV hE
  exact same_scheme d hd2 hd4 T X

/-- **[N.E5b]** The Minkowski moments of the tadpole denominator in the hard-loop scheme:
`⟨v²⟩ = −⟨‖v‖²⟩`, `⟨l_ε²⟩ = −⟨ρ²⟩` at `r = 2`, and `T = ⟨l_T²⟩ = −⟨k²⟩` at `r = 0`, all in
`s = d − 2` transverse dimensions. -/
noncomputable def hardMoments (μ b d : ℂ) : ℂ × ℂ × ℂ :=
  (-radialDimReg.integral (d - 2) 2 (DR.parallelMomentC 2 μ b),
    -radialDimReg.integral (d - 2) 2 (DR.transverseMomentC 2 μ b),
    -radialDimReg.integral (d - 2) 0 (DR.transverseMomentC 0 μ b))

/-- **[N.E5c] Same scheme, with the moments computed by `radialDimReg`.** For the tadpole
denominator `(‖v‖² + k_⊥² + μ)^{−b}` (`μ` in the slit plane), off a discrete set of `d`, the
`r = 2` reduction with the regulated Minkowski moments `⟨v²⟩`, `⟨l_ε²⟩` ([N.E5b]) equals the `r = 0`
CDR with `T = ⟨l_T²⟩`, for every Dirac matrix `X`. -/
theorem same_scheme_radialDimReg (b : ℂ) {μ : ℂ} (hμ : μ ∈ slitPlane) :
    ∀ᶠ d in codiscrete ℂ, ∀ X : Matrix (Fin 4) (Fin 4) ℂ,
      ((hardMoments μ b d).1 / 2) • (S4 X - DiracModel4.γ FourD.nP * X * DiracModel4.γ FourD.nM -
          DiracModel4.γ FourD.nM * X * DiracModel4.γ FourD.nP) +
        ((hardMoments μ b d).2.1 / (d - 4)) •
          (swLin (DiracModelD.rules d) X - DiracModel4.γ FourD.nP * X * DiracModel4.γ FourD.nM -
            DiracModel4.γ FourD.nM * X * DiracModel4.γ FourD.nP +
            DiracModel4.γ FourD.e1 * X * DiracModel4.γ FourD.e1 +
            DiracModel4.γ FourD.e2 * X * DiracModel4.γ FourD.e2) =
        ((hardMoments μ b d).2.2 / (d - 2)) • (swLin (DiracModelD.rules d) X -
          DiracModel4.γ FourD.nP * X * DiracModel4.γ FourD.nM -
          DiracModel4.γ FourD.nM * X * DiracModel4.γ FourD.nP) := by
  filter_upwards [DR.moment_identities_two b hμ, DR.eventually_ne_codiscrete 2,
    DR.eventually_ne_codiscrete 4] with d h hd2 hd4 X
  obtain ⟨h1, h2⟩ := h
  refine same_scheme_of_moments d hd2 hd4 _ _ _ ?_ ?_ X
  · simp only [hardMoments]; rw [h1]; ring
  · simp only [hardMoments]; rw [h2]; ring

end Chain

end DISFact
