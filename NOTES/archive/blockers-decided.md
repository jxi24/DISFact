# Archived blockers (settled entries, moved verbatim from NOTES/blockers.md)

## B2 — main theorem at μ ≤ 0 — RESOLVED (Q16: `0 < μr`, `0 < μf` added)

*Affects:* `dis_factorization` [P5].

The blueprint sketch quantifies over all `μ : ℝ`. For μ ≤ 0, `log μ` and `μ^{2ε}` are Lean junk values.
The ε → 0 limits in `F` and `pdf` (`limUnder`) need not exist, so both sides are arbitrary junk and the
statement is probably unprovable. A hypothesis `0 < μ` would fix this. It changes the approved shape,
so it needs approval → Q16.

## B7 — region posets at one loop are not chains — RESOLVED 2026-12-02

*Affects:* RG.17 (deleted), P3.

Agent D found that RG.17 `regions_oneLoop` ("a top region, and every other region minimal") is
false. Cat's ears has no region at all. With a 4-leg target carrying K-gluons on both sides of the
cut, the regions form a diamond. Agent C gave a counter-model showing the old single-scale H5 does
not imply P3 when there are two minimal regions. Resolved by the multi-scale H4/H5 approved by the
project lead (`NOTES/design-qd.md`, appendix). P3 `remainder_bound` is now proved from it (Agent E).

## B8 — `DiracTraceRules` too weak for d-dimensional numerator algebra — RESOLVED 2026-12-02

*Affects:* graph values (TODO-defs G.34–G.38).

`contract` is pinned only on two bilinear maps, so identities like `γ^μ a̸ γ_μ = −(d−2) a̸` cannot be
derived (Agent B). Decision: add the d-dimensional contraction identities and trace reversal as
fields, following Peskin & Schroeder App. A.3–A.4, with no γ⁵ (`NOTES/design-dimreg.md` §2(d)).
Done (Agent F, 2026-12-02): `contract_sandwich_one/two/three`, `tr_reverse`; `DiracModel4`
satisfies them.

## B9 — H2 `ct_msbar` / `Z_msbar` force every counterterm and every Z^{(j≥1)} to vanish (RESOLVED 2026-12-02)

*Found in review, 2026-12-02. Affects:* `MSbarScheme.Valid` (H2), hence every theorem taking `hren`.

`IsPurePole g` is `∀ ε, g ε = ∑ a_j ε^{−(j+1)}`, i.e. for **all** `ε`. The clauses apply it to
`ε ↦ ct k ε / msbarFactor ε ^ j`. But `msbarFactor ε = (4π)^ε / Γ(1 − ε)`, and Mathlib sets
`Complex.Gamma_zero : Gamma 0 = 0` and `Complex.Gamma_neg_nat_eq_zero : Gamma (−n) = 0` (checked in
Mathlib source at the pinned rev). So `msbarFactor n = 0` for every `n = 1, 2, 3, …`, and for
`j ≥ 1` the quotient is `ct / 0 = 0` there. The pure pole must then vanish at `ε = 1, 2, 3, …`:
`P(1/n) = 0` for the polynomial `P(t) = ∑ a_j t^{j+1}`, which has infinitely many roots, so all
`a_j = 0`. Hence `ct k ε = 0` for every `ε ∉ {1, 2, …}`, and likewise `Z^{(j)} = 0` for `j ≥ 1`.
`Valid` therefore says "no UV counterterms and no PDF renormalization". With faithful graph values,
`pdf_finite` then fails at `k = 2` for any target with a nonzero tree-level PDF (the one-loop
`−(1/ε) P_qq ⊗ f^{(0)}` pole is not cancelled), so `Valid` is unsatisfiable and the main theorems
would hold vacuously once the TODO-defs are filled.

*Proposed fix (needs project-lead approval, H2 statement):* multiplicative form, which is exactly
"`S_ε^j` times a pure pole" and is harmless at the zeros of `S_ε`:
`ct_msbar : ∀ k j, k.ctOrder = some j → ∃ c, IsPurePole c ∧ ∀ ε, ren.ct k ε = msbarFactor ε ^ j * c ε`
and the same for the three `Z_msbar` components. (Alternative: keep the quotient but require the
identity only `∀ᶠ ε in 𝓝[≠] 0`.) Add a non-vacuity lemma: `ct := fun ε => msbarFactor ε * ε⁻¹`
satisfies the order-1 clause (it fails under the current statement, which would have caught this).

*Resolution (project lead, 2026-12-02): local form.* New [R.1a] `IsPurePoleNear g :=
∃ c, IsPurePole c ∧ ∀ᶠ ε in 𝓝[≠] 0, g ε = c ε`; `ct_msbar` and the three `Z_msbar` clauses now use
`IsPurePoleNear` in place of `IsPurePole` (quotient by `S_ε ^ j` kept). This matches the textbook
procedure (Laurent-expand at `ε → 0`, keep the poles; Peskin App. A) and says nothing at the zeros
of `S_ε`. In Lean (`DISFact/Renorm/Laurent.lean`, `DISFact/Renorm/Vacuity.lean`, all axiom-clean):
[R.16] `S_ε = 0 ↔ ε ∈ {1, 2, …}`; [R.17] `S_ε ≠ 0` for `|ε| < 1`; [R.18] `Γ(ε) = ε⁻¹ + h(ε)` with `h`
analytic, `h(0) = −γ_E`; [H2.v3] the old global form forces order-≥1 numerators to vanish; [H2.v9]
the old form rejects `S_ε/ε`; [H2.v10] every `S_ε^j × pure pole` satisfies the new clauses;
[H2.v11] in particular `S_ε/ε` does. The earlier corollaries `Valid.ct_eq_zero`/`Valid.Z_eq_zero` and
the unadopted multiplicative form `IsMSbarPole` were removed. Pole-part uniqueness for the new
clauses is [R.4] applied to the two pure poles `c` (agreement near `0` of `c` with an analytic
difference).

## B10 — H3 decay is too weak: tree-level PDFs can diverge, making H2 unsatisfiable (RESOLVED 2026-12-02)

*Found in review, 2026-12-02. Affects:* `TargetSubgraph.CollinearScaling` (H3), `Valid.pdf_finite`,
`ApproximatorBounds.integrable` (both quantify over **all** H3 targets).

`decay` only asks for *some* `N > 0` in `|amp| ≤ C ∏ⱼ (1 + (|kⱼ⁻|P⁺ + kⱼ_T²)/m²)^{−N}`. For the
two-leg (handbag/PDF) amplitude both legs carry the same `k`, so the bound is `(…)^{−2N}`, and the
tree-level PDF `∫ dk⁻ d²k_T amp` (scaling `k⁻ ~ Λ²`, `k_T ~ Λ`: measure `Λ⁴`, integrand `Λ^{−4N}`)
converges only for `N > 1`. An amplitude saturating the bound with `N = 1` gives a `1/ε` pole in
`f^{(0)}` that `Z^{(0)} = δ` cannot cancel, so `pdf_finite` fails for that target, hence `Valid`
is false for every scheme (vacuous main theorem). For `N < 1` the dim-reg PDF is finite but the
4-d handbag grows like `Q^{2−2N}`: factorization is genuinely false for such targets.
Second gap: `support` bounds only the *sum* of left-leg plus momenta. For targets with ≥ 3 legs
the relative plus momenta are unconstrained (no decay in `k⁺` either), so loop integrals through
`T` may diverge; and nothing imposes momentum conservation (∑ left = ∑ right).

*Proposed fix (needs approval, H3 statement):* `1 < N` (or "the bound is integrable in every
independent leg momentum"), plus per-leg support `|kⱼ⁺| ≤ P⁺` (light-cone support of each parton
field; Jaffe 1983). `exists_collinearScaling_nontrivial` [H3.1] stays provable (a Gaussian bump).
Also consider moving the per-target finiteness clauses out of `Valid` (H2 should be a property of
the scheme, not quantify over targets): a single bad target currently falsifies H2 for everyone.

*Partial resolution (project lead, 2026-12-02):* H3 now has `leg_support` (`|kⱼ⁺| ≤ P⁺` for every
leg of a nonzero amplitude) and `conservation` (total momentum leaving `T` on the left of the cut
equals the total entering on the right, componentwise in `k⁺, k⁻, k_T`). Physical basis: momentum
conservation in the hadron's infinite-momentum frame, where spectators carry non-negative plus
momentum, so `k⁺ ≤ P⁺` for a parton and `−k⁺ ≤ P⁺` for an antiparton (Jaffe 1983 support `|x| ≤ 1`).
The left-total condition `0 < ∑_left k⁺ ≤ P⁺` is kept.

*Decay and finiteness (project lead, 2026-12-02):* H3 `decay` now requires falloff faster than any
power: for every `N` there is `C` with `|amp| ≤ C ∏ⱼ (1 + (|kⱼ⁻|P⁺ + kⱼ_T²)/m²)^{−N}`. Chosen so H3
carries over to pp (multi-leg blobs, power corrections to any order, q_T moments). Caveat for
Soper (Q11): perturbative power-law tails at large `k_T` must sit in the explicit graphs outside the
blob. `dis_finite`/`pdf_finite` moved out of `Valid` into the per-target hypothesis [H1.fin]
`MSbarScheme.FiniteFor T`, which the main theorems (and R.13, R.15, P4) now take next to H3.

*H4/H5 per target (project lead, 2026-12-02):* `LeadingRegions.InclusiveDIS ren T` and
`ApproximatorBounds ren T hLR` are now stated for one target (exponents `a, b` and the envelope may
depend on `T`) and bound in the main theorems after `T`, next to H3 and `FiniteFor`; `C` is still
chosen before `T`. P3 (`remainder_isBigO_of_graph`, `remainder_bound`) takes them per target and no
longer needs H3. No hypothesis now quantifies over all targets.

*Checked in Lean (2026-12-02):* [H3.1] `exists_collinearScaling_nontrivial` is proved with the witness
[H3.1.d1] `gaussTarget` (`P⁺ = m = 1`, amplitude `∏ⱼ exp(−(|kⱼ⁻|P⁺ + kⱼ_T²)/m²)` times the indicator of
the left-total support, per-leg support and momentum conservation), using [H3.1.a]
`e^{−u} ≤ e·⌈N⌉!·(1+u)^{−N}`. So the revised H3 is satisfiable. Axiom-clean.

## B14 — `DiracTraceRules` has a model only at `d = 4` — RESOLVED 2026-12-03

Graph values are evaluated at `d = 4 − 2ε`, but the only model is `DiracModel4`. As B8 adds
d-dimensional contraction fields, the structure could become inconsistent at non-integer `d`
without anyone noticing (vacuous `ε ≠ 0` graph values). Suggest a model for every `d ∈ ℂ`
(e.g. the standard construction with an infinite-dimensional `V` and a formal trace), or at least
a consistency check of the new fields against the trace rules.

*Resolution (Agent L, 2026-12-03):* `DISFact/Foundations/DiracModelD.lean`, IDs F1.M.*. For every
`d : ℂ`, `DiracModelD.rules d : DiracTraceRules d (Fin 4 → ℂ) (Matrix (Fin 4) (Fin 4) ℂ)` is an
explicit model (`diracTraceRules_nonempty`, `diracTraceRules_exists`). It keeps everything of
`DiracModel4` (metric, Dirac matrices, matrix trace) and changes only the contraction:
`contract_d B = ∑_μ η_μμ B(e_μ, e_μ) + (d − 4) γ₅ γ⁰ B(e₀, e₀) γ⁰ γ₅`. On a sandwich `x̸ X y̸` the
extra term is `(d − 4) γ₅ X γ₅ = (d − 4)(−1)ᵏ X` for `k` slashed vectors in `X`: the contribution
of `d − 4` extra directions whose Dirac matrices anticommute with the physical ones
('t Hooft–Veltman split). No choice of complement is needed. At `d = 4` it is `DiracModel4.contract`
(`contract_four`). So the fields of `DiracTraceRules` are consistent at every `d`, and
hypotheses `D : DiracTraceRules (4 − 2ε) V A` are not vacuous.

Remark: because `contract` is an abstract linear map, the dimension of `V` does not pin `d` (the
model above has `dim V = 4`; a hand check, not formalized, shows that even `dim V = 1` admits a
model for every `d`). Conversely, the model
also satisfies four-dimensional identities that are not consequences of the fields (e.g. those
involving `γ₅` or `ε^{μνρσ}`); results proved from the fields alone are unaffected.

## B26 — the main theorems were false for `i = F2`: missing factor `x` — DECIDED 2026-12-04: option (b), done

*Found by the partonic-values agent, 2026-12-04 (PR #12, filed there as "B25"). Affects:* [P5.1],
[P5.F], [P5], [P4], [P5.1a], the blueprint sketch.

The theorems compared `F ren T k i x` with `Σ_j Σ_a conv C f x`, where [R.8] `conv` is the plain
Mellin convolution `∫ dz/z C(z) f(x/z)`. With the Q9 projectors the `F2` slot is the physical
`F₂`, which is `x Σ e² (f_q + f_q̄)(x)` at tree level. `C` is chosen before the target and does not
depend on `x`, so no `C` produces `x f(x)` for every target: the statements were false for `F2`
whenever a target has a nonzero tree-level density (e.g. the P5.V witness). `F1` is unaffected.

Options: (a) let the `F2` slot compute `F₂/x` (projector weight, docstrings); (b) multiply the
factorized sum by `x` for `F2` in the theorems; (c) momentum density `ξ f(ξ)` for `F2`.

**Decision (project lead, 2026-12-04): option (b).** New [G.3a] `StructFn.weight` (`F1 ↦ 1`,
`F2 ↦ x`). P5.1, P5.F, P5, P4 and P5.1a now subtract `(i.weight x : ℂ) * Σ_j Σ_a conv …`, and the
blueprint sketch matches. `F2` stays the physical `F₂`; the theorem reads `F₂ = x Σ C₂ ⊗ f`.
H.B1 (#12) is stated accordingly.
