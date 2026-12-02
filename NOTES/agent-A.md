# Agent A — dimensional regularization (wave 1 report)

Branch: `agent-a-dimreg`. Files: `DISFact/DimReg/{Radial,Continuation,WilsonAxioms,MasterIntegrals}.lean`.
Statements of approved items are unchanged. Auxiliary lemmas carry sub-IDs (`P0.2a`, `P0.u5`, `P0.13g`, ...).

## Status per lemma

| ID | Lean name | File | Status | Notes |
|---|---|---|---|---|
| P0.1 | `integrableOn_propagator` | Radial | proved | |
| P0.2 | `radialIntegral_propagator` | Radial | proved | beta integral → `betaIntegral_eq_Gamma_mul_div` |
| P0a.1 | `sphereArea_natCast` | Radial | proved | |
| P0a.2 | `integral_fun_norm_eq` | Radial | proved | |
| P0a.3 | `integral_propagator_euclidean` | Radial | proved | |
| P0.3 | `radialDR_eq_radialIntegral` | Continuation | proved | integrable-version uniqueness of power sums (P0.u5–u7, P0.g8c, P0.g14b) |
| P0.4 | `radialDR_indep_split` | Continuation | proved | |
| P0.5 | `radialDR_indep_expansion` | Continuation | proved | pole hypotheses unused; `radialDR_indep_expansion'` (P0.5c) drops them |
| P0.6 | `analyticAt_radialDR` | Continuation | proved | via Mathlib `mellin_differentiableAt_of_isBigO_rpow` |
| P0.7 | `meromorphicOn_radialDR` | Continuation | proved | |
| P0.8–P0.12 | propagator expansions, bounds, counts | Continuation | proved | |
| P0.13 | `radialDR_propagator` | Continuation | proved | `Re b > 0`: identity theorem from the convergence strip; `Re b ≤ 0`: recursion `b → b+1` (P0.13h–k) |
| P0c, P0c.1–3 | scaleless | Continuation | proved | |
| P0c.4 | `DimReg.WilsonAxioms.scaleless` | WilsonAxioms | proved | from the axioms only |
| P0b | `radialDimReg_wilsonAxioms` | WilsonAxioms | **sorry: false for the current definition (B3)** | see below |
| P0a.4 | `radialDimReg_eq_lebesgue` | WilsonAxioms | sorry | needs polar coordinates in `m` dims + Fubini, and for spans the B3 linearity issue |
| P0.M1 | `tadpole` | MasterIntegrals | proved | via P0.13, P0.7, `merContinuation_eventuallyEq` (P0.d25) |
| P0.M2 | `masslessBubble` | MasterIntegrals | sorry | needs admissibility data for a product of two propagators and a Feynman-parameter evaluation of the `v`-integral; not attempted |
| P0.M3 | `masslessTadpole` | MasterIntegrals | proved | scaleless, `r = 0` |

New auxiliary definitions (no approved definition changed): `RadialAdmissible.congr` (P0.5d),
`RadialAdmissible.addSmul` (P0.5k), `propagatorPoles` (P0.13a), `coefOf`, `negExp`, `diffTerms`.
New generic lemmas in `WilsonAxioms`: `radialDRAny_eq` (P0.d24: `radialDRAny` equals `radialDR`
for *any* admissibility data, at every `s`), `merContinuation_eventuallyEq` (P0.d25),
`merContinuation_zero` (P0.d26).

Remarks for the lead:
* P0.5's hypotheses `s ∉ A.poles`, `s ∉ A'.poles` are not needed. The values at poles are junk,
  but they are the same junk for every choice of data. So `radialDRAny` needs no choice argument.
* P0.13 holds for every `b`, including `Re b ≤ 0`, where there is no convergence strip.

## B3 — redesign of `radialDimReg` (design note, NOT implemented)

### The defect (recap)
`radialDimReg.integral s r f` = meromorphic continuation, from the open set where the parallel
`v`-integral converges absolutely, of `∫ dʳv Ω(s−r)·[radial continuation in |k_⊥| of f(v,·)](s−r)`.
For `r ≥ 1` a scaleless summand (`(v²+k_⊥²)^{−b}`) gives, after the `k_⊥` continuation,
`F(v,s) ∝ |v|^{s−r−2b}`, which is integrable over `ℝ^r` for no `s`. Any sum containing it has an
empty convergence set, so the value is the junk `0`: linearity fails. More generally linearity
fails whenever the convergence strips of two summands are disjoint (e.g. a summand with an IR
divergence at a massless point `v = −p` and one with a UV divergence, strips
`Re s > 2 Re b₁` and `Re s < 2 Re b₂` with `b₂ < b₁`), so the problem is not only scaleless terms.

### Why the obvious fixes do not work
1. *Continue only on generators and extend linearly.* Defining `I` on generators (translated,
   rescaled Gaussians and propagator products) and extending by a chosen representation
   (`Finsupp.mem_span_iff_linearCombination`) makes linearity equivalent to well-definedness:
   `∑ cᵢ gᵢ = 0 ⇒ ∑ cᵢ I(gᵢ) = 0`. When the strips of the `gᵢ` are disjoint, this cannot be read
   off from linearity of the Lebesgue integral; it needs one of the constructions below anyway.
2. *Split the `v`-integral at `|v| = λ`* (IR piece from the right, UV piece from the left).
   The IR singular points of massless propagators sit at `v = −pᵢ/c − p` (non-zero in general).
   If one lies in `|v| > λ`, the UV piece converges nowhere. Choosing `λ = λ(f)` beyond all
   singular points needs an intrinsic notion of "singular point of `f`" plus a proof that the
   value does not depend on `λ`. That is possible but long.
3. *Continue in the full radius `R = √(v² + k_⊥²)`.* Polar coordinates in the full space give
   `I(f)(s) = Ω(s−r) ∫₀^∞ dR R^{s−1} ∫_{|u|<1} dʳu (1−u²)^{(s−r)/2−1} f(Ru, R√(1−u²))`.
   The `u`-integral still needs continuation at `|u| → 1` for `Re s ≤ r`. Massless singular points
   at `R = |p| ≠ 0` make the inner function singular at an *interior* radius. A split only at
   `R = λ` with expansions at `0` and `∞` then fails as in 2.

### Recommended design (two-variable cut-off with uniform half-planes)
Make every summand of every admissible `f` converge on a common *right* half-plane for the IR
piece and a common *left* half-plane for the UV piece. Then linearity of each piece is linearity
of the Lebesgue integral on a nonempty open set plus the identity theorem.

* Fix a smooth or sharp cut-off in the **full** radius: `χ(v,ρ) = 1_{v²+ρ² < 1}`.
* **IR piece** `I_<(f)(s) := ∫ dʳv ∫₀^∞ dρ Ω(s−r) ρ^{s−r−1} χ f`. For every generator this
  converges absolutely for `Re s > σ_IR(f)`: all IR singularities are integrable there, including
  `ρ → 0` (`Re(s−r) > 0`) and massless points, and the domain is bounded. A *finite sum* converges
  on the intersection of right half-planes, which is nonempty. Continue meromorphically from there.
* **UV piece** `I_>(f)(s)`: here the full-space integral cannot be used directly for
  `Re s ≪ 0`, because `ρ^{s−r−1}` fails to be integrable at `ρ → 0` (for `|v| > 1`) and
  massless points with `|p| > 1` lie in the region. Do the **radial continuation in ρ**
  (the existing `radialDR`, valid for all `s`) first, *on the region `v² + ρ² > 1`*, i.e. with
  lower limit `ρ_min(v) = √(1 − v²)₊`. Then continue the `v`-integral from a left half-plane.
  The massless points with `|p| > 1` are still a problem. To fix them, first **translate and
  rescale**: every generator is `translate (rescale g c) p`. Define the functional on
  generators by Wilson's translation and scaling rules (`I(T_p R_c g) := c^{−s} I(g)`) and use
  the cut-off construction only for the *untranslated, unscaled* products. Then all massless points
  are at `−pᵢ` with the `pᵢ` from the list, and one can choose the cut-off radius
  `λ > max |pᵢ|` per list. Linearity of the result again reduces to well-definedness on the span.

**Conclusion:** none of the designs I found gives linearity *by construction* together with a short
proof of translation invariance and scaling. The structural difficulty is the classical one.
Collins (1984) §4.1–4.3 and Wilson (1973) define dim reg on the span of Gaussians × polynomials
(where everything converges in a common region) and extend to propagators by Schwinger
parameters. That extension is an infinite superposition, which Wilson's axioms (finite
linearity only) do not control. I recommend that the project lead choose between:

* **(D1) Schwinger/Gaussian route:** admissible class = span of `translate(rescale(·))` of
  Gaussian-times-polynomial integrands **and** propagator products. Value on a propagator product
  := Mellin–Barnes/Schwinger closed form, i.e. the meromorphic continuation in `s` of the
  `α`-parameter integral `∏ 1/Γ(bᵢ) ∫ dα αᵢ^{bᵢ−1} π^{s/2} (∑α)^{−s/2} exp(−Q(α)/∑α)`. This
  integral converges on a common nonempty strip for *all* products after the standard sector
  decomposition, and it is linear in the integrand by construction once one proves that it agrees
  with the Lebesgue integral on the strip. Cost: sector decomposition / Feynman-parameter
  continuation in Lean, which is large.
* **(D2) generator-wise definition + well-definedness theorem:** keep `radialDimReg` per generator
  (each generator has a nonempty strip, or is scaleless with value 0). Extend linearly via a chosen
  representation, and prove well-definedness with an auxiliary analytic regulator
  `(v² + ρ² + 1)^{−λ}`: for `Re λ ≫ 0` all summands converge on a common strip. The cost is
  analytic continuation in two complex variables `(s, λ)`. Mathlib has no several-variable
  meromorphy, but one can continue in `λ` at fixed `s` and use the one-variable identity theorem.
* **(D3) restrict P0b to `r = 0`** (the transverse integrals in DIS have no external transverse
  momenta, since `P_T = q_T = 0`). Multi-loop graphs need `r ≥ 1` for inner loops, so this changes
  the approved `WilsonAxioms` structure (`∀ r`) → needs approval, and I do not recommend it.

I did not change the definition: the lemma `radialDimReg_wilsonAxioms` (P0b) is still false for
the current definition (B3), and every redesign above is a multi-week formalization. **Question for
the lead (Q-A1):** D1 or D2? My preference is D2. It reuses all of `Radial`/`Continuation`, and the
analytic input it needs (continuation in an auxiliary exponent) is the same kind of argument as P0.6/P0.7.
