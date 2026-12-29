# One-loop quark coefficients against the literature (#337)

**Result (2026-12-28): the coefficients of the code are the published MS-bar ones**, for `F₁` and `F₂`, with the
dependence on `μ_f`. Check: `python3 -I scripts/coefficient_literature.py` (SciPy, about one second).

Lean: `HardKernel.hardLimit` [P4.h14.e8], built from `nloQuarkF2` [P4.h14.c2] and `quarkLimit` [P4.h14.d15]. For quark
targets `isCoeffLimit_coeff_one` [P4.h14.g24] shows that `e_f² hardLimit` is the limit that defines `coeff ren 1`; the
antiquark versions are in `Assembly/CoeffKernelAnti.lean`. Convention: `F₁ = Σ C₁ ⊗ f`, `F₂ = x Σ C₂ ⊗ f` [G.3a],
expansion parameter `a_s = α_s/(4π) = (g_s/4π)²`.

| Part of `C₂/(C_F e_f²)` | Lean `nloQuarkF2` | Collins (9.54), divided by `z` | Vermaseren, Vogt, Moch (4.3) |
|---|---|---|---|
| `δ(1 − z)` | `−9 − 2π²/3` | `−(2π²/3 + 9)` | `−(9 + 4ζ₂)` |
| plus | `[(4 ln(1−z) − 3)/(1−z)]₊` | same | `4D₁ − 3D₀` |
| regular | `−2(1+z) ln(1−z) − 2(1+z²) ln z/(1−z) + 6 + 4z` | same | `−2(1+z)(ln(1−z) − ln z) − 4 ln z/(1−z) + 6 + 4z` |
| `ln(Q²/μ_f²)` | `[2(1+z²)/(1−z)]₊` | set to 0 | `P⁽⁰⁾_qq/C_F` from DGLAP, not printed in (4.3) |

- `quarkLimit` writes the sum as one plus distribution with `δ` coefficient `0`. This is the same distribution, because
  `∫₀¹ C₂ dz = 0` (Adler sum rule).
- `F₁`: `C₁ = ½ C₂ − 2 C_F z`. With `F_L = F₂ − 2x F₁` this gives `C_L = 4 C_F z`: Moch, Vermaseren (157).
- `C¹` at `N = 1`: `2 C₁` gives `−2 C_F a_s = −2α_s/(3π)`, the known correction of the unpolarized Bjorken sum rule.

What was computed: 48 convolutions with the literal formula of `conv` [R.8] (`F₁`, `F₂`, two test densities, four `x`, three
scales), relative difference at most about 1e−13; moments `N = 1, 2, 3, 6, 10` against Moch, Vermaseren (132) and (135).
Three controls (shifted `δ`, wrong sign of the scale logarithm, halved `C_L`) fail as they should.

Limits: the Lean formulas are copied by hand into the script. The gluon coefficient is not covered (#288). At one loop the
coefficient does not depend on `μ_r`.

Sources: J. Collins, *Foundations of Perturbative QCD*, (9.54), p. 305 (`docs/references/collins`); J.A.M. Vermaseren,
A. Vogt, S. Moch, hep-ph/0504242, (4.3), (4.5); S. Moch, J.A.M. Vermaseren, hep-ph/9912355, (132), (135), (157).
