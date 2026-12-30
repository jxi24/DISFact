# What a proton adds to the quark-pair targets: list of graphs through `g_s²` (#387, test run (c))

Marks: [L] read in Lean, [P] paper argument, [N] numerical, [C] Collins with equation or page. No Lean file changed, nothing here is proved in Lean.
Scripts: `scripts/generic_class_list.py` (1 s; `-v` prints every graph), `scripts/generic_class_softquark.py` (35 s).

## Results
1. **Target legs cost no power of `g_s`** [L: `target` vertex has `gPower` 0]. Only QCD vertices, counterterms and Wilson-line vertices count. So through `g_s²` at most **four** target legs occur [N, enumeration]:
   quark pair, pair + one gluon, pair + two gluons, four quark legs, two gluons; for the gluon operator also three and four gluons and a ghost pair. No six quarks, no four quarks + gluon.
2. **Quark pair + gluons: leading power, and there are region terms for it.** The leading graphs are tree graphs with one or two K gluons on the struck quark. Expected remainder `Q^(−2 min(α, 1))` (one gluon), from `gluon_zero` [P].
3. **Four quark legs: H3 as it stands does not make them small** [P, N]. In the tree graph with an exchanged gluon, a soft quark leg with large `k⁻` gives `Q^(4−4η)`: no suppression for `η = 1`, growth for `1/2 < η < 1`.
   There is no region term for it. So "H3 + the two approved conditions ⟹ `GraphRemainderSuppressed`" probably **fails for targets with four-quark amplitudes** (power count and a model integral for one cut, no proof). A new condition on them is needed.
4. **Slavnov–Taylor identities of the target are not needed for DIS through `g_s²`** with quark legs [P]. They are needed for H1 of the **gluon** PDF at `g_s²` (B145), so for a proton with gluon pairs that have an `A⁺` component.
5. The quark-pair theorem is a statement about a model target. It is not yet a statement about a proton.

## 1. Order counting and completeness
- `disGraphs nf k`, `pdfGraphs nf a k`: total `g_s` power `k` of the explicit vertices [L]. An amplitude `T.amp` with a gluon leg counts as order 0, although in a proton it contains its own coupling. Collins counts K gluons the same way: no penalty in `Q` for
  any number of them [C, p. 146]. So "one loop" here means: tree with up to two K gluons, and one loop with **none**. One loop with `n` K gluons has `k = 2 + n`.
- Q-TLEG [G.20c] removes everything that joins two target legs into one line (gluon + quark → quark, `gg → g`, `q q̄ → g`); that is part of `T.amp`.
- **Completeness** [N]: `p4_k2_classify.py` runs through all vertex sets, sides, flavour patterns and pairings of half-edges allowed by [G.16], [G.20], [G.21]. As a check, Euler's relation `legs = k + 2c − 2L` is asserted for each DIS graph
  (`c` = connected parts without the target, 1 or 2; `L` = loops + counterterms). The predicates were transcribed by hand from Lean earlier; I did not compare them with Lean again.

## 2. DIS graphs
Classes up to relabelling, flavour names, mirror and charge conjugation; without graphs that are 0 by support or colour [P rules in the script]. "Region": has a region [RG.5].

| k | legs | number | what | region | expected power of the remainder |
|---|---|---:|---|---|---|
| 0 | 2q | 1 | handbag | yes | done (`2 min(α,1)`) |
| 0 | 4q | 2 (same / two flavours) | cat's ears, tree | no | `4η` [N, `generic-targets.md`] |
| 1 | 2q 1g | 1 | one K gluon on the struck line | yes | `2 min(α, 1)` [P] |
| 2 | 2q | 7 | struck line, vertex, ladder, counterterms | yes | quark-pair study |
| 2 | 2g | 2 | photon–gluon fusion, square and interference | yes | #288 |
| 2 | 2q 2g | 2 | two K gluons, same side / one on each side | yes | `2 min(α, 1, ρ−1)` [P, rough] |
| 2 | 2q 2g | 1 | interference: struck quark ↔ quark from `g → q q̄`, three cut quark lines | no | any power [P] |
| 2 | 2q 2g | 4 | photon vertex with a quark pair × quark loop with two gluons | no | see 3.2 |
| 2 | **4q** | **12** | two quark lines, one photon each, one gluon between them: 3 cuts × 2 flow directions × same / two flavours | no | **`4η − 4`, not suppressed** (3.3) |
| 2 | 4q | 4 + 2 | cat's ears with a vertex loop (virtual, real) + `ctCurrent` | no | `4η − 2` [N, `generic-targets.md`] |

- With one component and four quark legs, both photons on one line is impossible: the second line would be a correction on a target leg.
- 154 classes at `k = 2` before the reductions; 53 up to mirror and charge conjugation, 34 of them not 0 by the simple rules.

## 3. Power counting
### 3.1 Pair + gluons, tree graphs with regions [P]
- One K gluon: exact line `1/(l⁺ − δ + iη)` with `δ ~ P⁺m²/Q²`, region term `1/(l⁺ + iη)`. For an amplitude that is only Hölder at `l⁺ = 0` the difference is `δ^α`: `Q^(−2α)`. Clause: `gluon_zero` (2); convergence in `l⁻`: `gluon_zero` (1).
- The other gluon components are suppressed, the `A⁺` part is not [C (5.83), (5.84), p. 146]. One struck line gives the eikonal factor in each graph by itself; no Ward identity and no sum over graphs is needed at this order.
- Two K gluons: `l₁⁻`, `l₂⁻` can be large with opposite signs. Only the `ρ` factor of (1) limits this, hence `Q^(−2(ρ−1))`. The limit `η → 0` of the region side is proved for every H3 target [L, `twoGluonPoleRegular_of_collinearScaling`].
### 3.2 Pair + two gluons without a region [P]
- Total momentum on the left is `−q` (2 of the 4 loop graphs) or has `K⁻ ~ Q²` (interference graph): `gluon_zero` (1) has decay in `K²`, so any power. This uses its constant at fixed total fraction.
- The other two loop graphs: `Q^(−2(β+ρ−1))` as an upper bound for the size, from the `ρ` factor and the soft quark leg; not computed. For two gluon legs on one side also Furry pairing (`furry_n2_check.py`).
### 3.3 Four quark legs: the soft-quark region
Left: `a → photon → K → l + b`, right the mirror image with `c`, `d`; the gluon `l` is cut. Region: `a⁺, d⁺ ≈ x`; `b⁺, c⁺ ~ m²P⁺/Q²`, `b⁻, c⁻ ~ Q²/P⁺`. All virtualities are `O(m²)`: `b` and `c` move with the jet.
- Count [P]: two propagators with numerators `Q⁴`; `δ(l²)` and the `c` integral `Q⁻²` each; `T ~ (b⁺c⁺)^(η−1) = Q^(4−4η)`. Together `Q^(4−4η)`, Born is `Q⁰`.
- Every clause of H3 allows it: each `k_j²` and `k_jT` is small, so `decay` gives nothing; `K = a − b` has `K² ~ −Q²`, but decay in `K` exists only in `gluon_zero`, for leg lists with a gluon [L].
- Numbers [N] (`P⁺ = m = 1`, `x = 0.3`, `T` = product of leg functions with exponent `e` in place of `η`, both spinor pairs in the leading structure `γ⁻`):

| `e` | weight | Q = 8 | 16 | 32 | 64 | 128 | last power | predicted |
|---|---|---|---|---|---|---|---|---|
| 1 | H3 only | 247 | 289 | 301 | 300 | 308 | −0.04 | 0 |
| 0.75 | H3 only | 8.4e3 | 1.9e4 | 4.0e4 | 7.8e4 | 1.6e5 | −1.04 | −1 |
| 0.55 | H3 only | 1.7e5 | 6.7e5 | 2.4e6 | 8.3e6 | 2.9e7 | −1.83 | −1.8 |
| 1 | times `(1+\|K²\|+K_T²)⁻³` | 1.4(3) | 0.4(2) | 0.21(7) | 0.02(3) | 0.00(1) | falls; noise from Q = 64 | falls |

  Error 3–8 % (Monte Carlo, 2·10⁶ points). The uncut lines have a fixed width `w` instead of `i0`; `w = 0.25` gives other values but the same power (0.00).
- **Cut through the quark line** (legs `a, b, c` on one side) [P]: the same power, but here `K = d` is small, so decay in `K` does not help. A factor `(1 + Σ|k_j⁻|P⁺/m²)^(−ρ)` gives `4η − 4 + 2ρ > 0` for `η > 1/2`, `ρ > 1`.
- The three cuts contain `T` for different leg lists and momenta, which H3 does not relate. So a cancellation between them cannot be derived from H3.
- **Not in conflict with Collins** [C]: extra quark lines into the hard part cost a power (p. 146), and that holds for momenta collinear to the target. Here two target legs are collinear to the jet, which a real target amplitude has to suppress, or the sum
  over final states has to cancel. The second case (same side) is the struck jet scattering off the remnant at energy `~Q²`.

## 4. PDF graphs and H1
| operator | k | legs | number not 0 by support or colour | effect on `pdf_finite` |
|---|---|---|---:|---|
| quark | 1 / 2 | 2q 1g / 2q 2g | 2 / 3 | tree with Wilson line, no `1/ε` pole; limit `η → 0` from `gluon_zero` [P] |
| quark | 2 | 2g | 4 | `P_qg`; general `A⁺` harmless for this operator [P, `design-gluon-pdf.md`] |
| gluon | 1 / 2 | 3g / 4g | 2 / 3 | tree; 0 without `A⁺` |
| gluon | 2 | 2g, ghost pair | 17, 2 | **pole that no kernel absorbs** if the pair has `A⁺` [N in `design-gluon-pdf.md`; C (11.20)] |
| gluon | 2 | 2q | 2 | `P_gq`, quark-pair study |

- **Four quark legs never occur in a PDF graph through `g_s²`** [N], and never have a region. They can only spoil the DIS remainder, not H1 `pdf_finite`.
- DIS side [P]: the tree graphs have no loop, so no pole. The cat's-ears loops have only the UV pole, removed by `ctCurrent`; no final-state pole.
- PDF tree graphs at `ξ = 1`: `gluon_zero` says nothing at total fraction 1, so the value there needs an edge condition.
- The decided clause D1 (A) of B145 is not among the fields of `CollinearScaling` [L]. So H1 of the gluon PDF is at present a true restriction on `T`, not a consequence.

## 5. Do the two approved conditions have to be extended?
| amplitude | `MinusExpandable` | `EdgeRegular` | new |
|---|---|---|---|
| 2q + gluons | no: tree values are plain integrals [L, `termEvalDBare`]; in loop graphs without region a failed gate only drops a small term [P] | yes: 0 at **total** fraction 1; power growth of the constant of `gluon_zero` as `δ₀ → 0` for the graphs where the total fraction is integrated | – |
| 4q | no, same reasons | yes, in the total fraction (cut with three lines) | **W4: decay in `K` and in the minus momenta** |

**Proposed W4** (text to be decided): for leg lists with four quark-like legs, `∏|k_j⁺/P⁺|^(1−η) · |amp| ≤ C w_N(ks) · (1+(|K²|+K_T²)/m²)^(−N) · (1+Σ_j|k_j⁻|P⁺/m²)^(−ρ)`, `ρ > 1`. It is `gluon_zero` (1) carried over to quark legs.
Whether a proton satisfies the `ρ` factor is **open**: the amplitude for a quark scattering off the remnant need not fall with energy. The same question applies to the gluon legs, where the clause is already approved (B165). Collins's proof treats such
final-state effects by sums over cuts, which the per-target clauses of H3 cannot express [P].

## 6. Size of the work (agent runs; the quark-pair example took 19, the general quark-pair class is estimated at 16–25)
| step | content | runs | needs |
|---|---|---:|---|
| A | pair + one gluon, `k = 1`, with the PDF graphs | 3–4 | edge condition |
| B | pair + two gluons: two K gluons (4–6), five graphs without region (3–5) | 7–11 | A |
| C | four quarks: 2 tree, 12 exchange, 6 loop graphs | 8–14 | **W4** |
| D | gluon pair, DIS and gluon PDF | #288, not estimated here | D1 (A) in H3 for a model; identities for a proton |

A–C: 18–29 runs, on top of the quark-pair theorem. Weakly supported: there is no worked example for B and C.

## 7. What the quark-pair theorem says about a proton
- **It says:** for a target whose only nonzero amplitudes have one quark or antiquark pair, with H3 and the two conditions, H1 and the power suppression hold through `g_s²`.
- **It does not say** this for a proton in QCD: there the amplitudes with gluon legs are not 0, and they contribute at **leading** power (Wilson line, `P_qg`, `f_g`). Setting them to 0 is not gauge invariant. Four-quark amplitudes are not 0 either; they should be power corrections.
- Since `T.amp` enters linearly, the result carries over to the **quark-pair part of each sum of graphs** of any target that satisfies the conditions, if stated per leg list. That is the useful form: state the theorem per leg list, and add the other lists later.
- **Smallest path to "proton through `g_s²`":** A, B; decide W4, then C; #288 with a rule for `A⁺` gluon pairs.
- With D1 (A) the result is a model with K gluons on quark amplitudes but none in the gluon pair. The identities relate the two, so a true proton probably violates it. The honest version needs the target's Slavnov–Taylor identities for pairs (B145 (C)).
- Even then, "one loop" lacks K gluons on the one-loop hard part (`k ≥ 3`). Those need Ward identities for the hard part and, with colour, the BRST argument [C, 11.3, 11.9; p. 403: left-over leading-power terms in QCD] (Q18, B5).

## Decisions needed from the project lead
1. **Scope:** keep the first theorem to quark pairs, stated per leg list? (Recommended.)
2. **W4:** accept a condition of this kind for four-quark amplitudes, and as a separate condition like the other two or as a clause of H3? Without it exclude four-quark amplitudes from the class.
3. **Edge condition for amplitudes with gluon legs** (total fraction 1): needed for step A.
4. **`A⁺` in gluon pairs:** D1 (A) as decided (a model target), or start the paper work on (C). Needed only for the gluon channel.

## Not checked
- The value of the exchange graph with the true `i0`, with its other cuts, and in the Lean evaluator. The model `T` has a sharp cutoff at `K² = 0` and no antisymmetrization, so it is not literally an H3 target; both can be repaired [P].
- Whether the main theorems with H1, H5 exclude such targets: H5 is a separate assumption there and is not affected.
- Powers in 3.1 and 3.2 are paper estimates only. Section 3.1 is for Feynman gauge.
- Graphs called 0 by support or colour: paper rules, not Lean lemmas for all of them. `γ₅` structures; `x` near 0 or 1.
