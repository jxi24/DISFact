# Agent F — dim reg repair, Dirac contractions, Feynman parameters, master formulas

Branch: `agent-f-dimreg` (from `main`, then `git merge agent-a-dimreg`, then `git merge main`).
Spec: `NOTES/design-dimreg.md` (approved 2026-12-02).

## Summary

| Task | Result |
|---|---|
| 1. B3 fix (§2(c)) | **Stopped: the spec is wrong as written** (counterexample below). Definition unchanged. Scaleless example proved as a standalone lemma (P0.B3a). |
| 2. P0.5 (§3) | done |
| 3. Dirac (§2(d)) | done: four contraction fields, trace reversal, `d = 4` model extended, all re-proved |
| 4. Feynman parameters (§2(a)) | P0.F1 proved; P0.F2 not attempted |
| 5. Master formulas (§2(b)) | P0.M4, P0.M5, P0.M6, P0.M8 proved; P0.M7 not implementable as written; P0.M2 not attempted |

## Changed statements and definitions (old → new)

- `radialDR_indep_expansion` (P0.5): `{s} (hs : s ∉ A.poles) (hs' : s ∉ A'.poles)` → `{s}` with no
  hypotheses (§3). `radialDR_indep_expansion'` (P0.5c) now just applies it.
- `DiracTraceRules` (F1.D1): new fields `contract_sandwich_one`, `contract_sandwich_two`,
  `contract_sandwich_three` (the d-dimensional `γ^μ a̸ γ_μ`, `γ^μ a̸ b̸ γ_μ` and
  `γ^μ a̸ b̸ c̸ γ_μ` rules, written with `d`) and `tr_reverse` (A.28, for lists of any length).
  The existing `contract_gamma` is the `γ^μ γ_μ = d` rule. New helper def
  `DiracTraceRules.sandwich γ X : V →ₗ V →ₗ A`, `(x, y) ↦ x̸ X y̸`, so that `γ^μ X γ_μ` is
  `contract (sandwich γ X)`. No existing field changed.
- No other approved statement or definition changed. `radialDimReg`, `splitIntegral`,
  `splitConvergence` are **unchanged** (see B3 below).

## 1. B3: the spec'd split does not give Wilson's axioms

Spec §2(c): split the parallel (`v`) radial integral at a fixed `ρ₀`, continue the IR piece
`∫_{|v|<ρ₀}` from a right half-plane and the UV piece `∫_{|v|>ρ₀}` from a left half-plane, and add
them. The spec claims that every admissible integrand has an IR piece converging on a right
half-plane and a UV piece converging on a left half-plane. **That is false for translated massless
propagators whose singular point lies in the UV region.**

Counterexample (`r = 1`). Take `f = propagatorProduct 1 [(p, 0, b)]`, i.e. `((v+p)² + k_⊥²)^{−b}`,
with `|p| > ρ₀`. It is a generator of the admissible span. For `v ≠ −p` the radial continuation in
`|k_⊥|` (dimension `s − 1`, P0.13) gives
`F(v, s) = C(s) |v + p|^{s−1−2b}`, with `C(s) = π^{(s−1)/2} Γ(b − (s−1)/2)/Γ(b)`.
- UV piece `∫_{|v|>ρ₀} F(v, s) dv`. The point `v = −p` lies in this region. Integrability near `−p`
  needs `Re s > 2 Re b`, and integrability at `∞` needs `Re s < 2 Re b`. `C` vanishes only on a
  discrete set, so the convergence set has empty interior. The continuation is then the junk
  value `0`.
- IR piece `∫_{|v|<ρ₀} F(v, s) dv = C(s) ∫_{−ρ₀}^{ρ₀} |v + p|^{s−1−2b} dv`. This is entire times
  `C`, and nonzero for real `s` (positive integrand).

So the spec'd functional gives `I(translate f₀ p) = C(s) ∫_{−ρ₀}^{ρ₀} |v+p|^{s−1−2b} dv ≢ 0`.
Here `f₀` is the scaleless `(v² + k_⊥²)^{−b}`, which the same construction sends to `0` (P0.B3a
below). **Translation invariance fails.** Linearity also fails. Add a translated Gaussian `g`:
the UV set of `f + g` is still empty, so the UV part of `g`'s value is lost.
This is Agent A's objection "obvious fix 2" in `NOTES/agent-A.md`. Splitting in the full radius
`√(v² + k_⊥²)` fails the same way.

Per the rules I did not implement the redefinition. Implementing it would replace one definition
for which P0b is false with another for which P0b is false. **Decision needed from the lead.**
Possible amendments:
- (a) choose the split radius per integrand beyond all massless singular points, e.g.
  `ρ₀ → ∞` via `limUnder atTop`, with a proof that the sum is eventually independent of `ρ₀`;
- (b) Agent A's D2 (auxiliary analytic regulator).

Even with (a), P0b needs the existence of a meromorphic continuation of the IR piece for products
of massless propagators with distinct `pᵢ` at `r ≥ 1`. There `F(v, s)` has no closed form, and its
behaviour at `v = −pᵢ` needs uniform asymptotics. This is the large part of P0b.

What I did prove (no definition changed):
- **[P0.d25a]** `merContinuation_eventuallyEq_of_eqOn` (WilsonAxioms): if `G` is meromorphic and
  `G = g` on a nonempty open `U`, then `merContinuation g U = G` off a discrete set.
- **[P0.B3a]** `scaleless_split_cancel` (WilsonAxioms): the scaleless example of §2(c), exactly.
  `∫₀^{ρ₀} v^{s−1−2b}`, continued from `Re s > 2 Re b`, plus `∫_{ρ₀}^∞ v^{s−1−2b}`, continued from
  `Re s < 2 Re b`, equals `0` off a discrete set. The pieces are `±ρ₀^{s−2b}/(s−2b)`.

P0b `radialDimReg_wilsonAxioms` and P0a.4 `radialDimReg_eq_lebesgue` remain `sorry` (B3 open).

## 2. P0.5
`radialDR_indep_expansion` has no pole hypotheses now. Proof unchanged. All users compile
(`radialDRAny_eq` uses the primed form).

## 3. Dirac (`Foundations/Dirac.lean`)
- **Formulation.** `contract` is unchanged: a linear map on all bilinear maps `V → V → A`. The new
  rules are stated on the sandwich maps `(x, y) ↦ x̸ X y̸` with `X = a̸, a̸b̸, a̸b̸c̸`, with
  right-hand sides `(−(d−2)) • a̸`, `algebraMap (4 a·b) − (4−d) • a̸b̸`, and
  `(−2) • c̸b̸a̸ + (4−d) • a̸b̸c̸`. Remark: all four rules follow from the single completeness
  rule `γ^μ a̸ Y γ_μ = 2 Y a̸ − a̸ (γ^μ Y γ_μ)`. I proved that rule for the model and use it there.
  I did not add it as a field, because the spec lists the four rules.
- **Trace reversal (A.28).** Added as the field `tr_reverse : ∀ l, tr(∏ l̸) = tr(∏ (reverse l)̸)`.
  It is derivable from the other fields: for even length it follows by the anticommutation
  recursion, and for odd length both sides vanish. So the field adds no new content.
- **`d = 4` model.** `DiracModel4` gains `trace_prod_odd`, `sum_η_g_single` (completeness),
  `contract_sandwich`, `contract_sandwich_slash_mul` (the recursion), `slash_mul_self`,
  `contract_sandwich_one'`, `slash_swap`, `contract_sandwich_slash{,_two,_three}`, the
  charge-conjugation matrix `C` with `C_mul_neg_C`, `neg_C_mul_C`, `slash_transpose`
  (`v̸ᵀ = C v̸ C`) and `prod_transpose`. These give trace reversal via `tr P = tr Pᵀ`.
- `diracTraceRules_four_nonempty` is re-proved (standard axioms only). `tr_two`, `tr_four` and the
  Ward lemmas (`Ward/Eikonal.lean`, `Ward/WardIdentity.lean`) use only the old fields. They are
  unchanged and still compile.

## 4. Feynman parameters (`DimReg/FeynmanParam.lean`, new; imported in `DISFact.lean`)
- **[P0.F1] `feynman_two`** (A.40): for `Re A, Re B > 0`, `x ↦ 1/(xA + (1−x)B)²` is integrable on
  `[0,1]`, and `∫_{[0,1]} = 1/(AB)` (Lebesgue set integral over `Icc 0 1`). The proof is FTC with
  the antiderivative `x/(B (xA + (1−x)B))`. Auxiliaries P0.F1a–f.
- P0.F2 (A.39, `n` denominators): not attempted (time).

## 5. Master formulas (`DimReg/MasterIntegrals.lean`)
All with `r = 0`, `Δ > 0`, `n : ℂ`, as identities off a discrete set of `s` (`s = d` Euclidean).
- **[P0.M4a] `radialDimReg_zero`**: for every `f : DRIntegrand 0`, the value is
  `Ω_s · radialDRAny (f 0) s`.
- **[P0.M4b] `powerPropagator_zero`**: `∫ dˢk k^a (k²+M²)^{−n} = π^{s/2} Γ((s+a)/2)/Γ(s/2) ·
  Γ(n−(s+a)/2)/Γ(n) · M^{s+a−2n}`.
- [P0.M0d] `gamma_ne_zero_codiscrete_shift`; [P0.M4c] `radialDRAny_congr`;
  [P0.M4d] `radialDimReg_zero_congr`; [P0.M4e] `sqrt_cpow_two_mul`; [P0.M4f] `pow_propagator_eqOn`.
- **[P0.M4] `euclidean_scalar`**: `∫ (ℓ²+Δ)^{−n} = π^{s/2} Γ(n−s/2)/Γ(n) Δ^{s/2−n}`.
- **[P0.M5] `euclidean_l2`**: `∫ ℓ² (ℓ²+Δ)^{−n} = π^{s/2} (s/2) Γ(n−s/2−1)/Γ(n) Δ^{s/2−n+1}`.
- **[P0.M6] `euclidean_l4`**: `∫ (ℓ²)² (ℓ²+Δ)^{−n} = π^{s/2} s(s+2)/4 Γ(n−s/2−2)/Γ(n) Δ^{s/2−n+2}`.
- **[P0.M8] `DimReg.WilsonAxioms.shift_propagator`**: for any `D` with Wilson's axioms,
  `∫ ((v+p)² + k_⊥² + M²)^{−b} = ∫ (v² + k_⊥² + M²)^{−b}`.
- **Remark on "for any `D` satisfying the Wilson axioms" (§2(b)).** P0.M4–M6 are *not* consequences of the
  axioms as stated. They fix finite linear combinations, translations, scalings and the Gaussian
  normalization, but not the value on a massive propagator. That value needs a Schwinger-parameter
  exchange of limits, an infinite superposition. So M4–M6 are proved for the radial construction
  `radialDimReg` at `r = 0`, where B3 does not arise. M8 is proved for every `D`.
- **P0.M7 (symmetric integration), not implementable as written.** In `DRIntegrand r` the
  continued `(s−r)`-dimensional part enters only through `|k_⊥|`. So there are no components
  `v_i` "within the continued part" to state `v_i v_j → δ_ij v²/s` on. Odd numerators in the
  explicit `ℝ^r` part would need reflection invariance, which is neither a Wilson axiom nor
  available for `radialDimReg` at `r ≥ 1` while B3 is open. A precise statement is needed from the
  lead, e.g. "for `D = radialDimReg`, `r = 0`: the angular average identity at integer dimension"
  or a new rotation-invariance axiom.
- P0.M2 `masslessBubble`: not attempted. It is at `r = 1`, so it depends on B3.

## Per-lemma status (new or touched)

| ID | Lean name | File | Status |
|---|---|---|---|
| P0.5 | `radialDR_indep_expansion` | Continuation | proved (hypotheses dropped) |
| P0.5c | `radialDR_indep_expansion'` | Continuation | proved |
| P0.d25a | `merContinuation_eventuallyEq_of_eqOn` | WilsonAxioms | proved |
| P0.B3a | `scaleless_split_cancel` | WilsonAxioms | proved |
| P0b | `radialDimReg_wilsonAxioms` | WilsonAxioms | sorry (B3: spec counterexample) |
| P0a.4 | `radialDimReg_eq_lebesgue` | WilsonAxioms | sorry (unchanged) |
| F1.D1 | `DiracTraceRules` (+4 fields), `sandwich` | Dirac | stated |
| F1.D2–D4 | `slash_mul_self`, `tr_two`, `tr_four` | Dirac | proved (unchanged) |
| F1.D5 | `diracTraceRules_four_nonempty` | Dirac | proved |
| P1a/P1b | Ward lemmas | Ward/* | proved (unchanged, recompiled) |
| P0.F1 | `feynman_two` (+ F1a–f) | FeynmanParam | proved |
| P0.F2 | — | — | not started |
| P0.M4a,b | `radialDimReg_zero`, `powerPropagator_zero` | MasterIntegrals | proved |
| P0.M4 | `euclidean_scalar` | MasterIntegrals | proved |
| P0.M5 | `euclidean_l2` | MasterIntegrals | proved |
| P0.M6 | `euclidean_l4` | MasterIntegrals | proved |
| P0.M7 | — | — | not stated (spec unclear, above) |
| P0.M8 | `DimReg.WilsonAxioms.shift_propagator` | MasterIntegrals | proved |
| P0.M2 | `masslessBubble` | MasterIntegrals | sorry (unchanged; depends on B3) |
