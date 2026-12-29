# Do CT18, NNPDF and MMHT/MSHT satisfy what the one-loop DIS theorem needs?

**Update 2026-12-29:** H3 `decay` was changed after this check (#374, `NOTES/questions/Q-H3-LARGEX.md`): it now allows a stable proton with a tree PDF `(1−ξ)^b`, `b > 2` [P]. The text below describes the clause before the change.

Tags: **[L]** proved in Lean, **[P]** paper argument, **[N]** numerical (`scripts/pdf_sets_check.py`), **[Pub]** published formula.
Paths are under `DISFact/`. FR = `Graphs/FeynmanRules.lean`. All members of each set were used, at Q0, 2, 10 and 100 GeV.

## First: one hypothesis does not fit a realistic proton at large x (all sets)

`CollinearScaling.decay` (FR:340) asks for decay in the parton virtuality `k²` and in `k_T` faster than **every** power (`∀ N`).

- For a stable proton (spectator mass `M_X ≥ M`, the reason given for the clause `spacelike`, FR:366) kinematics gives
  `k² = ξM² − (ξM_X² + k_T²)/(1−ξ) ≤ −ξ²M²/(1−ξ)`. So `k² → −∞` as `ξ → 1`.
- With `decay` at power `N` on both legs this gives `f⁰(ξ) ≤ C (1−ξ)^(2N−1)`. With every `N`, `f⁰` falls faster than any power of `1−ξ`. [P]
- Fitted sets fall like a power: `(1−x)^b`, with b about 3 for u_v. Read the other way, b = 3 allows only `N ≤ 2`. [Pub, N]
- **This is not a contradiction in Lean.** The clause `spacelike` only says `k² ≤ 0`; the mass gap is not a hypothesis. `decay` alone allows any behaviour at `ξ → 1` that stays bounded.
- It does mean that `T` cannot be both a stable proton and the source of a tree PDF equal to a fitted set near `x = 1`.
  The notes assign power tails to explicit graphs outside `T` (FR, docstring of H3), but the theorem has these only through one loop.
- The present proofs use fixed powers from 2 to 6 and lemmas for general `N`. One fixed `N` that serves them (6) would give `(1−ξ)^11`, so it does not repair the large-x behaviour.
  A clause whose constant depends on the distance from `ξ = 1` is a candidate, untested: study in #366.

## How a fixed-order theorem is compared with fitted sets

- The theorem expands in the coupling. `f⁰` is the tree PDF and does not depend on `μ_f` (`pdf_tree_eq_collins`, `Assembly/AssemblyBorn.lean:88` [L]). A fitted set is evolved to all orders.
- The comparison that makes sense: take a fitted set at one scale as the function `f` in `conv(C, f)(x)`, and ask whether it has the properties the proof uses for `f⁰`.
- The lemmas on the coefficient use only: bounded on `[x,1]`, Hölder at `x`, continuous on `(x,1)`.
- Passing does not show that a target `T` satisfying all hypotheses exists. For H3 alone one can be written down [P]: `T = f(ξ) ρ(k⁻,k_T) γ⁻ δ_cc'` on each quark
  pair, `ρ` smooth, of compact support in `k⁻ < 0`. It needs `f` locally Hölder on (0,1), bounded at 1, and `|f| ≤ C ξ^(2η−2)`. H1, H4, H5 for it are open; joint satisfiability ([P5.V], `Main.lean`) is a `sorry`.

## Conditions

N = implied by the hypotheses, P = used in the proof. "MMHT/MSHT" = MMHT2014nlo68cl / MSHT20nlo_as118. Ranges cover all members.

| Condition | Lean | Status of the implication | CT18 (NLO, NNLO) | NNPDF4.0 NLO | MMHT / MSHT | Comment |
|---|---|---|---|---|---|---|
| N: `f⁰ = 0` outside `0 < ξ ≤ 1` | FR:318; `Assembly/HardKernelRegionRealValue.lean:112` | [L] | yes | yes | yes | true by definition of a grid |
| N, P: bounded on `[x,1]` | `Assembly/TreePdfHolder.lean:209`, `:295` | [L] from `decay` | yes, max on [.9,1]: 0.012 | 0.0019 | 0.0059 / 0.0075 | [N]. Excludes `(1−x)^(−0.5)`. Lean allows `f⁰(1) ≠ 0` |
| N: `f⁰(1) = 0` | `Renorm/Hypotheses.lean:319`, `pdf_finite` at `ξ = 1`, k = 2 | [P], script; `NOTES/blockers/B135.md` item 2 | 0 | 0 | 1e-19 / 5e-8 | [N], grid value of xf. No rate is implied |
| Rate at `ξ → 1` | none | not implied; with a mass gap: faster than any power [P] | u_v, Q0, x > .9: b = 3.1 (NLO) | 3.6, replicas .7 to 3.9 | 2.8 / 2.7 | [N]. See the first section |
| N: growth at `ξ → 0`: `f⁰ ≤ C ξ^(2η−3)` | FR:340, one `η` in (0,1] | [P]; Lean has bounds on `[δ,1]` only | λ ≤ 0.38 | λ ≤ 0.36 | λ ≤ 0.38 / 0.37 | [N], `f ~ x^(−1−λ)`, light quarks, x = 1e-5 to 1e-3. Needs λ < 2: passes |
| N, P: Hölder at interior `x`, continuous on `(x,1)` | FR:348; `Assembly/TreePdfHolder.lean:295` | [L] | α = 1, quotient ≤ 25 | α = 1, ≤ 62 | α = 1, ≤ 26 / 25 | [N]. Quotient does not grow as the step goes 1e-4 to 1e-7 |
| Same, jump or kink between knots | – | – | error ≤ 0.002 | ≤ 0.0007 | ≤ 0.017 / 0.002 | [N]. A knot predicted from its neighbours; a 10% jump gives 0.05 |
| P: one-loop `conv(hardLimit, f, x)` finite, F1 and F2 | `Renorm/MSbar.lean:159`; `Assembly/HardKernelF1.lean:114`, `:217`; `Assembly/HardKernelCoeffOne.lean:414` | [L] for `f⁰` | finite | finite | finite | [N], x = 1e-4 to 0.9. Absolute integral changes < 1e-4 when the cut `1−z` goes 1e-6 to 1e-9 |
| Positivity | none | not implied | yes, to 2e-6 in xf | light quarks down to −5e-4 in some replicas; g < 0 at small x, low Q | s̄ (MSHT also s) negative in places; g < 0 at small x, low Q | [N], not needed by the proof |
| Number sums 2, 1, 0 | none | not implied | to 3e-4 | to 0.007 | to 0.007 / 0.028 | [N], integral starts at the lowest knot |
| Momentum sum 1 | none | not implied | to 2e-4 | to 5e-5 | to 0.001 | [N], and the theorem's gluon is 0, see below |

**Knots and interpolation.** The script interpolates cubically in ln x and ln Q (the LHAPDF rule, own code). The interpolant has continuous slope, so α = 1 inside the grid is a property of
the interpolation. The evidence about the set itself is the knot test and the published form, which is smooth on (0,1). At `x = 1` the last interval of any grid is close to linear in `1−x`, so b is fitted on knots below 1.
Below the lowest knot (1e-9; MMHT/MSHT 1e-6) nothing was tested; the convolution at `x` uses `[x,1]` only.

**Exception: NNPDF3.1 NLO.** The set (`NNPDF31_nlo_as_0118`) passes boundedness (max 0.1), `f(1) = 0` and finite convolutions. Its knot values scatter:
in 98 of 101 members some light flavour misses the prediction by more than 5%, central member up to 0.3, worst 1.5 (ū, replica 73, x ≈ 0.38, xf ≈ 0.01). This looks like noise in the grid; its origin was not traced.
NNPDF4.0 does not have it. The noise is finite, so the interpolated set still satisfies the condition.

**Controls [N].** A 10% jump just above `x` fails: the Hölder quotient grows 1e4 times, the absolute integral more than doubles between the two cuts. `(1−x)^(−0.5)` fails the bound (1e5 near 1).
Its convolution at x = 0.3 is still finite, so the bound is sufficient for the convolution, not necessary. `exp(−1/(1−x))` shows what the first section predicts: local b rises from 3.7 to 9.1.
First moments of the convolution: 0 for F2 and −C_F for F1, reproduced to 3e-4.

## Published forms at the starting scale [Pub]

- **CT18** (arXiv:1912.10053, appendix "Non-perturbative parametrization forms"): `f = a₀ x^(a₁−1) (1−x)^(a₂) P(y)`, P a Bernstein sum, `y = √x` for valence and gluon. NNLO best fit, Q0 = 1.3 GeV:
  a₂ = 3.036 (u_v, d_v), 3.148 (g), 7.737 (ū, d̄), 10.31 (s); a₁ = 0.763 (valence), −0.022 (sea), 0.531 (g). `a₂(u_v) = a₂(d_v)` is imposed.
- **NNPDF4.0** (arXiv:2109.02653, section on the parametrisation): `xf_k = A_k x^(1−α_k) (1−x)^(β_k) NN_k(x)`, exponents varied in a range found iteratively; α < 2 (singlet, gluon), α < 1 (nonsinglet).
  The β ranges were not found in the text. The grids do not fix b near 1 for single replicas.
- **MMHT14** (arXiv:1412.3989, Section 2): `xf = A (1−x)^η x^δ (1 + Σ a_i T_i(1−2√x))`, Q0² = 1 GeV². NLO: η_u = 2.742, η_d = 2.154, η_S = 11.9, δ_S = −0.134.
  The gluon has a second term, `A_g' (1−x)^32.6 x^(−0.425)`, negative.
- **MSHT20** (arXiv:2012.04684): same form with six Chebyshev polynomials; `d̄/ū` is parametrised as a ratio. Best-fit values not extracted here.

## What the theorem leaves out although the sets contain it

- **Gluon.** The tree gluon PDF is 0 for every `T` (`Assembly/GluonTreePdf.lean:169` [L]), by scope of the evaluator (#288, B138). In the sets the gluon carries 35 to 42% of the momentum at Q0 and about 47% at 100 GeV.
  - One-loop gluon term, μ = Q: at most 12% of NLO F2 in size (x = 1e-4 to 0.9; largest at low Q). At 100 GeV at most 4%. [N]
  - That share depends on the scheme. The change with scale does not hide it: at 100 GeV, `P_qg ⊗ g` is 5 times the quark term `P_qq ⊗ q` at x = 1e-3, 3 times at 0.01, half at 0.1. [N]
  - So below x of about 0.1 the theorem does not describe the scale dependence of real F2.
- **Heavy flavours and masses.** Quarks are massless and `nf` is fixed (`Graphs/Graph.lean:20`). The sets switch flavours on at m_c and m_b.
  Momentum at 100 GeV: s+s̄ 5 to 6%, c+c̄ 4%, b+b̄ 2.4%. NNPDF4.0 has fitted charm (0.6% at 1.65 GeV). [N]
- **Orders.** Statement for `k ≤ 2` powers of `g`. At μ = Q the one-loop term is about half of Born at x = 0.9 and Q = 100 GeV, and about as large as Born (0.9 to 1.1) at x = 0.9 and Q = 2 GeV. [N] The theorem holds at fixed x as Q → ∞, not uniformly as x → 1.
- **Target masses, higher twist, x → 0 logarithms:** in the error term or not addressed. Charges are free real parameters; the script uses 2/3 and −1/3.

## H5 and the small component at `k⁻ = 0`

H5 `integrable` (`Regions/Hypotheses.lean:256`) is expected to fail if the `γ⁻` part of `T` is not 0 at `k⁻ = 0` (B103, B105). `NOTES/review-2026-12-28.md` A-1 says nothing in QCD makes it vanish.
With the mass gap above, `k⁻ ≤ −ξM²/(2(1−ξ)P⁺) < 0` for a two-leg cut amplitude at fixed ξ, so it does vanish there. [P] Not covered: `ξ → 0`, where the gap closes, and amplitudes with more legs
(cat's ears). `dis_factorization_oneLoop_of_graphRemainder` does not need `integrable`. Study in #366; the review note is corrected.

## Verdict

CT18, NNPDF4.0, MMHT14 and MSHT20 have every property that the proof uses or that the hypotheses imply for the tree quark PDF, at all four scales and for all members [N]; NNPDF3.1 NLO also passes, with noisy grid values.
This does not show that a proton amplitude satisfying H1, H3, H4 and H5 exists, and `decay` for every `N` conflicts with a stable proton whose PDF falls like `(1−x)³` [P].
The theorem covers the quark and antiquark channels with massless quarks at fixed order, so it does not describe the gluon-driven part of real structure functions.

## Open points

1. A decay clause that a proton with `f ~ (1−x)³` can satisfy (#366). This changes H3, so it is a decision for the project lead.
2. The gluon channel (#288, B138), and the joint satisfiability of the hypotheses ([P5.V]).
3. Does the mass-gap argument remove the B103 limitation for real targets?
4. Origin of the scatter in the NNPDF3.1 NLO grid.

Run: `python3 -I scripts/pdf_sets_check.py GRID_DIR ...` (NumPy; about 45 s for the six sets; grids, not in the repository, from `https://lhapdfsets.web.cern.ch/current/<SET>.tar.gz`).
