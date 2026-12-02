# Agent C — subtraction identity (P2) and remainder bound (P3)

Branch `agent-c-subtraction`.

## Status

`DISFact/Subtraction/Identity.lean` — no `sorry`; everything is general (any finite poset, any
additive maps `T_R`).

| ID | Lean name | status |
|----|-----------|--------|
| P2.1 | `subtractionTerm_eq` | proved |
| P2.2 | `remainder_eq_local` | proved |
| P2.3 | `chainsTo_finite` | proved |
| P2.4a (new) | `mem_chainsTo_iff` | proved |
| P2.4 | `subtractionTerm_eq_chainSum` | proved |
| P2.5 | `remainder_eq_prod_of_linear` | proved |
| P2.6 | `remainder_eq_zero_of_id` | proved |
| P2.7 (new) | `remainder_eq_of_isTop` | proved |
| P2.8 (new) | `beforeRegion_eq_of_isMin` | proved |
| P2.9 (new) | `beforeRegion_eq_of_two` | proved |

`DISFact/Subtraction/Remainder.lean`:

| ID | Lean name | status |
|----|-----------|--------|
| RG.17 | `regions_oneLoop` | sorry (Agent D's; not used, see below) |
| P3.2 | `disIntegrand_eq_sum_add_remainder` | proved |
| P3.a (new) | `powerScale_isBigO_of_lt` | proved |
| P3.b (new) | `sum_isBigO_powerScale` | proved |
| P3.c (new) | `norm_integral_le_of_signed_bound` | proved |
| P3.d (new) | `pointwise_two` | proved |
| P3.e (new) | `remainder_isBigO_of_graph` | proved (extra hypothesis `hreg`, see below) |
| P3.f (new) | `remainder_bound_of_regions` | proved (extra hypothesis `hreg`) |
| P3 | `remainder_bound` | **sorry**: does not follow from H4 + H5 + RG.17 as stated |

PROGRESS.md needs the new rows above (I did not edit it, per instructions).

**2026-12-02, lead:** H4/H5 are being redesigned (multi-scale H5, new cut measure). Work on P3
stopped. P3.e/P3.f use the current H4/H5 fields and will need rewriting or deletion when the
new hypotheses land. P2.*, P3.2 and the H4/H5-independent P3.a–P3.d stay valid.

## Reusable general-poset lemmas (for the new P3)

All in `DISFact/Subtraction/Identity.lean`, for any finite poset `ι` and additive `T : ι → M →+ M`:
* `subtractionTerm_eq` (P2.1): `C_R = T_R(before_R)` with `before_R = Γ − ∑_{R'<R} C_{R'}`.
* `remainder_eq_local` (P2.2): `r = (1 − T_R) before_R − ∑_{R' ≰ R} C_{R'}` for any `R`. This
  is the per-region local form. Near `R` the first term is the approximator error, and the
  others are terms from regions not below `R`.
* `remainder_eq_of_isTop` (P2.7): at a greatest region, `r = (1 − T_R) before_R`.
* `beforeRegion_eq_of_isMin` (P2.8): `before_R = Γ` at a minimal region.
* `beforeRegion_eq_of_two` (P2.9): for the poset `{c < R}`, `before_R = (1 − T_c)Γ`.
* `subtractionTerm_eq_chainSum` (P2.4): `C_R = ∑_{chains R₁<⋯<R_k=R} (−1)^{k+1} T_{R_k}⋯T_{R_1}Γ`.
  Summed over `R`, this gives the forest/chain expansion of the remainder for non-chain posets.
* `remainder_eq_prod_of_linear` (P2.5): on a chain `Fin n`, `r = (1 − T_{n−1})⋯(1 − T_0)Γ`.
* `remainder_eq_zero_of_id` (P2.6): sanity check.

In `Remainder.lean`, independent of H4/H5:
* `powerScale_isBigO_of_lt` (P3.a), `sum_isBigO_powerScale` (P3.b): handle uniform exponents
  over finitely many graphs (`p = min pᵢ / 2`, `k = 0`).
* `norm_integral_le_of_signed_bound` (P3.c): `‖f‖ ≤ K σ g` a.e., `|σ| ≤ 1`, `g` integrable
  ⇒ `‖∫f‖ ≤ K‖∫g‖`. Any measure, so it should carry over to the new cut measure.
* `pointwise_two` (P3.d): combines two one-sided bounds into a `min` bound without sign
  assumptions.

Lesson for the multi-scale H5: the bound must control `r` itself (or each term of a local form)
on each region of the poset. With several minimal regions, per-region bounds on `(1 − T_c)Γ` alone
do not suffice, as the counter-model below shows.

## Blocker: P3 needs more than RG.17 gives

The proofs of P3.e/P3.f assume, for each `Γ ∈ disGraphs nf n` (`n ≤ 1`),

    hreg : ∃ top, IsTop top ∧ ∀ R R', R ≠ top → R' ≠ top → R = R'

i.e. the region poset is `{R_H}` or `{c < R_H}`. RG.17 as stated only gives "a top, and every
other region is minimal", which allows several minimal regions `c₁, c₂ < R_H`. In that case
H4 + H5 do **not** imply the P3 bound. Counter-model (abstract: the hypotheses only constrain
`approx`, `regionScale`, `envelope` through the inequalities in H4/H5):

* regions `c₁, c₂ < H`; `T_{c₁} = T_{c₂} = P` a linear projection with `PΓ = Γ`; `T_H = 0`;
* `Γ` integrable and supported where `0 < λ ≤ Λ`, with `∫Γ ≠ 0`; `E = |Γ| (λ/m)^b`.
* H5 collinear: `(1 − T_{cᵢ})Γ = 0`, `T_H(…) = 0`: holds with any `C`.
* H5 hard: `before_H = Γ − PΓ − PΓ = −Γ`, `|(1 − T_H)(−Γ)| = |Γ| = (m/λ)^b E`: holds with `C = 1`.
* H4: `∫ min((λ/Q)^a, (m/λ)^b) E ≤ (Λ/Q)^a (Λ/m)^b ∫|Γ| = O(Q^{−a})`: power suppressed.
* Remainder `Γ − (Γ + Γ + 0) = −Γ`, so `∫ r = −∫Γ` is a nonzero constant: not `O((m/Q)^p log^k)`.

The obstruction is real, not a proof artefact: with two collinear regions, the H5 clauses bound
`(1 − T_{cᵢ})Γ` and `T_H(1 − T_{cᵢ})Γ` separately, but the remainder is
`(1 − T_H)((1 − T_{c₁})Γ − T_{c₂}Γ)`, and nothing bounds `(1 − T_H)T_{c₂}Γ` by `(λ/Q)^a E`.
(Physically, with disjoint collinear regions, the `λ` of one region is not the `λ` of the other;
the single-scale H4/H5 of Q13/Q14 is designed for a chain `c < H`.)

Options (project lead):
1. Strengthen RG.17 (Agent D) to "at most one region besides the top" (exactly `hreg`), if true
   for the one-loop DIS graphs; then P3 is
   `remainder_bound_of_regions … (fun Γ hΓ => regions_oneLoop' hn Γ hΓ)`, a one-liner.
2. If some one-loop graph really has two minimal regions, H5 needs a clause for that case
   (e.g. bound `|(1 − T_H)(Γ − ∑_{c} T_c Γ)|` by `C (λ/Q)^a E` directly, or bound
   `T_{c'}(1 − T_c)Γ`-type cross terms), i.e. a change to H5 → Q14.

Side remark on RG.17 itself (not checked, Agent D's area): for a real-emission cut graph whose
gluon goes from a vertex `v` left of the cut to `v'` right of it, the vertex sets
`{target, v}` and `{target, v'}` may both satisfy `IsRegion`, depending on how
`attachments A s` treats lines that cross the cut. These would be neither minimal nor top, so
RG.17 would be false as stated. Worth checking against the definition.

## Notes on the proof (for review)

* No sign assumptions are needed: `regionScale` (opaque) might be negative, making the rpow
  weights negative, and the H5 constants may have either sign. P3.d/P3.e handle this with a sign
  `σ = ±1` chosen from the signs of `C_c, C_h`: where `E ≠ 0` the H5 inequalities force
  `C_c A E ≥ 0` and `C_h B E ≥ 0`, which is what the integration step uses.
* The uniform exponent over the finitely many graphs is `p = min pᵢ / 2`, `k = 0` (P3.a/P3.b).
* `T.m_pos` (from `TargetSubgraph`) is used in P3.a.

## Open questions for the project lead

* Q-C1: Is "at most one region besides the hard one" true for every order-`≤ 1` DIS cut graph
  under the current `IsRegion`? If yes, can RG.17 be strengthened to that (statement change, needs
  approval)? If no, how should H5 treat graphs with two collinear regions (relates to Q14)?
