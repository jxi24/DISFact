# Plan: soft and jet regions (issue #378)

Design study, 2026-12-29. No Lean file is changed and no Lean text here was compiled.
Labels: **[C]** Collins 2011 (equation, printed page); **[L]** read in Lean or in a NOTES entry; **[P]** paper argument made here;
**[N]** numerical, `scripts/soft_jet_regions_check.py` (own Dirac traces, does not run the Lean evaluator).

**Decided (project lead, 2026-12-29):** D1 (a) as a first step, D2 (a), D3 (a) provisional, D4 (b), D5 (a). The long-term goal is the full
result for semi-inclusive DIS and Drell-Yan, so the hybrid must later be extended to explicit regions (section 10).

## Summary
1. Recommended: design III. Add soft and jet regions as a second, proof-side region type. `Region`, `F`, `pdf`, H1–H5 and the main theorems stay.
2. Reason: at one loop the soft and jet terms, summed over the cuts at fixed loop variables, are exactly 0 [P][N]. So adding them does not change the
   sum of region terms or the remainder. They give bounds for each cut, which `{A, H}` alone cannot give.
3. The main tool is one finite lemma: the sum over cuts of ordered states is a divided difference of the target weight in `k⁺` [P][N].
4. Can become theorems at one loop: the soft and jet parts of H1 `dis_finite`, H4 and H5. Still assumed: target-collinear, hard, UV and tail bounds,
   and everything at higher order.

## 1. Physics

**Leading regions of a cut graph.** With the final state kept on shell there are final-state jets and a soft subgraph that connects any or all of
the collinear subgraphs [C 8.1.2, p. 245]. So a region is `(A, H, J₁…J_n, S)`. For the uncut amplitude only `A` and `H` remain at leading power
[C 5.3.3, Fig. 5.7(c), p. 96; 11.2.3, p. 403].

**Power counting** [C (5.75), p. 140; (5.77), (5.78), p. 141; 5.9.1, p. 146].
- No penalty: soft gluons attached to collinear subgraphs; extra scalar-polarized collinear gluons into `H`.
- Suppressed: any soft line into `H`; any soft-to-collinear line that is not a gluon; any other extra collinear line into `H`.
- Soft momenta scale as `λ_S = λ²/Q` [C 5.8.9, p. 144].
- Exception, uncut DIS: a soft subgraph can be leading if all collinear attachments to `H` are K gluons and exactly one soft gluon enters `H`
  [C p. 404]. This is a super-leading class; it does not occur with a quark line from the target.

**Why `S` and `J` disappear.** Four different statements:

| Statement | Level | Source |
|---|---|---|
| Momenta in `J`, `S` are trapped at low virtuality | per cut | [C 12.7, p. 447] |
| The cut sum is a difference of two uncut subgraphs, all energy poles on one side of the axis in each | per forward graph | [C (12.50)–(12.53), pp. 447–448] |
| The contour in that energy can then be deformed, if the weight is smooth: average over `x` | per forward graph, integrated | [C (11.2), (11.3), p. 400; 4.4, pp. 84–86] |
| Gluons attached to `J` or `H` become Wilson lines; super-leading terms cancel | sum over graphs (Ward identities) | [C 11.2.3, p. 403; 11.3, p. 404] |

- *Smoothness.* At moderate `x` the integral over parton momentum does the averaging, if the parton densities are smooth enough [C 11.2.1, p. 401].
  Our theorem is pointwise in `x` and pays with the Hölder clause of H3 [L, B19 (A)].
- *Soft factor.* With unrestricted `k_S` the Wilson lines cancel, `W W† = 1`, and the integrated soft factor is 1 [C (12.66), p. 457].
- *Jets with Wilson lines.* The cut-sum argument needs an extra step, because the cut Wilson line must carry zero momentum [C 12.8.7, p. 458].
- *Glauber.* For the vertex the poles in both subgraphs are final-state ones, so the contour leaves the Glauber region [C 5.5.10, pp. 123–125]; DIS and e⁺e⁻ are not
  trapped there, Drell-Yan is [C p. 157]. In Drell-Yan the cancellation needs the sum over cuts and an inclusive cross section [C 14.3.2–14.3.3, pp. 548–550].

**The cut sum as a divided difference [P].** Keep `(k⁻, k_T)` and the loop variables `(l⁻, l_T)` fixed. The struck system passes through states `1…n`.
The cut on state `b` fixes `k⁺ = E_b`, and the other states give denominators `E_b − E_a`. With target weight `φ(k⁺)`, numerator included,

    ∑_b φ(E_b) ∏_{a≠b} 1/(E_b − E_a) = φ[E₁,…,E_n]      (divided difference; this is (12.52) at the level of residues)

- Each term is singular when two states become degenerate (jet or soft). The sum is bounded if `φ` is smooth, and `≤ C |E₁ − E₂|^{α−1}` for `n = 2` and `φ` Hölder-`α`.
- If `φ` is constant, or polynomial of degree `< n − 1`, the sum is exactly 0. That is the soft or jet approximator, which freezes `φ`.
- [N, part 6] `n = 2, 3, 4`: difference below `1e-13`. Control, one weight times 1.1: `1e-2` to `1e+1`.

## 2. One-loop graphs, cut by cut

Coordinates `(k⁻, k_T, l⁻, l_T)`, as in [RG.12d] after B99 (A) [L]. Numbers are exponents `e` in value × measure `∼ λ^e`: 0 is leading (a logarithm), `> 0` suppressed.
Jet ray: `l_T − yK_T ∼ λ`, `y = l⁻/K⁻` fixed. Soft ray: `l⁻ ∼ l_T ∼ λ`. Results [N, parts 1, 2]; one ray per region and two values of `y`, not a full scan.

| Graph | Cuts | Jet region (gluon ∥ struck quark) | Soft gluon |
|---|---|---|---|
| Vertex, left; right is the complex conjugate [P] | V (struck quark), R (quark, gluon) | V 0, R 0, sum 2 | on-shell `k`: V 0, R 0, sum 1 |
| Struck-line self-energy | V (loop left or right), R | V 0, R 0, sum > 3 | V 2, R 2: not leading |
| Ladder (rung) | R only | 2: not leading | 2: not leading |
| Photon-gluon fusion, square / crossed | one cut each | 2.0 / 3.0: not leading | no gluon; soft quark 1 to 3 |
| Self-energy on a target leg | none | excluded from the graphs, inside `T.amp` ([G.20c], Q-TLEG) [L] | same |

- *Control.* R times 1.1: the cut sums of the vertex and the struck line go back to exponent 0. The cancellation needs the exact relative weight.
- *Target-collinear ray* (vertex, `l⁻ ∼ λ²`): V 0, R 0, sum 0. This region does not cancel. It is the `{T, a}` region and goes into the PDF.
- *Smoothness* (jet, `y = 0.2`): `φ` with a kink `|k⁺ − k⁺_V|^a` gives sum exponent `2a` (0.50, 1.00 for `a = 0.25, 0.5`). A step that tells the cuts apart gives 0: no cancellation.
- *Real target leg*, `k² < 0`: the soft region is cut off at `λ_S ∼ |k²|/Q`. At `Q² = 1e10` the density of V and R is flat (0.96 to 1.0) from `λ_S = 1e-3` to `1e3`,
  0.65 at `1e-5`, and the cut sum is `1.5e-5 λ_S`. So each cut has a leading soft logarithm, and the sum does not.
- Wide-angle jets with one cut line each have no pinch of their own at this order. They are part of `H`.
- Two photon orientations and antiquark lines follow by symmetry [P]; not run.

**Gluons from the target on the struck line.** The two attachments (left or right of the cut) come with different `T.amp` values, because a leg carries its side of the cut
(`legs : List (FieldKind nf × Bool)`) [L]. The exchange law relates only identical legs on the same side [L]. So the divided-difference argument does not apply to them.
They are target-collinear and become the Wilson line; the point `l⁺ = 0` is handled by the H3 clauses for gluon legs (B161, B165) [P]. No `S` or `J` label for them.

## 3. Approximators for the vertex graph (used in designs I and III)

Gluon `l` from vertex `a` (target side) to `b` (struck side), `K = k + q`. All are light-like. `φ` is taken at the point of the virtual cut for `T_S`, `T_J`.

| Region | Labels `a`, `b` | Approximator |
|---|---|---|
| `S` | `A`, `J` | `(K−l)² → K² − 2K⁻l⁺`, `(k−l)² → k² − 2k⁺l⁻`; Grammer-Yennie at both ends, as [C (5.55), p. 123] |
| `A` | `A`, `H` | today's K gluon, denominator `l⁺` |
| `J` | `H`, `J` | K gluon at `a`, denominator `l⁻`; struck side exact |
| `H` | `H`, `H` | today's `T_H` |

- Order: `S < A`, `S < J`, `A < H`, `J < H`; `A` and `J` overlap. Same hierarchy as for the Sudakov form factor [C 10.3.3, Fig. 10.4, p. 323].
- *Overlap of soft and collinear.* It is removed by the usual recursion (10.4): `C_S + C_A + C_J = T_A + T_J − T_S⁰`, with `T_S⁰ = T_J T_S` (`k²` dropped) [P].
- *Accuracy per cut* [N, part 5, `Q² = 1e8`, `l_T = 1`]: `|Γ − (C_S + C_A + C_J)|/|Γ|` is between `1.6e-9` and `1.4e-7` for V and R on the soft, jet and target-collinear rays and at both
  edges of the soft region. Control without the overlap term: 1.0 or more.
- *With `T_A` only*, as today: jet region 0.32 per cut, but `1.4e-8` for the cut sum. This is why H5 had to be stated per forward graph (B21 (A), B25).
- *Exact cancellation* [N, part 5]: `T_J` and `T_S` summed over V and R vanish to `2e-17` relative at 200 random points, for real `k` and for the `k̂` of `T_H`.
  Control `T_A`: no cancellation. Reason [P]: the numerators depend only on minus components, equal in V and R, and the denominators are opposite.
- *Rapidity divergences* [P]. Per cut, `T_S⁰ ∼ dl⁻/l⁻ · d²l_T/l_T²` diverges at both ends, and `T_S` at `l⁻ → ∞`. In the cut sum the integrand is 0, so nothing is left to regulate, if cuts are summed
  before integrating. Non-light-like lines [C (10.15)–(10.17), pp. 326–327] are needed only for integrals of single cuts. The divergence of the PDF's own Wilson line is separate and cancels
  after smoothing in `ξ` [C p. 407; (9.16), p. 292].
- *UV.* `T_S` and `T_J` per cut are not integrable at large `l_T` in 4-d [P]. Never state integrability of one of these terms for one cut.

## 4. Designs

### (I) Explicit regions in the main definitions
- *Change.* `Region Γ` becomes a labelling of the vertices; new approximators for `S`, `J`; `regionScale` and `λ*` see the new regions; H4 and H5 can be stated per cut near each region.
- *Statements touched.* [RG.5]–[RG.15], H4, H5, [P5.S.d2]; [P4] and all classifications of regions (every `∑ R : Region Γ`) [L].
- *Proved one-loop work.* Region sums must be redone or bridged by the theorem "`S` and `J` terms vanish in the cut sum", which is the content of (III).
- *Vertex by hand.* Works: section 3.
- *Risks.* Dim-reg values of single `S`, `J` terms have rapidity divergences that dim reg does not regulate for light-like lines [P]. [P4] works with values per cut graph, so it would need
  the cut sum inside the value. Two or more jets need merged-jet regions [C p. 440].
- *Carries over.* The labelling does (semi-inclusive DIS, Drell-Yan). The cancellation does not: Drell-Yan needs section 14.4, semi-inclusive DIS a sum over graphs [C 12.5.2, pp. 441–442].

### (II) Unitarity first, uncut amplitude
- *Change.* `F` becomes a discontinuity of `T^{μν}` [C (5.10), p. 96; (11.1), p. 399]. The target becomes an uncut amplitude with analyticity in `ν`, so `TargetSubgraph` and H3 change, and so do
  `cutsOf`, the evaluator and every graph value.
- *Statement.* Collins's argument gives a result averaged in `x` [C (11.2), p. 400]. For a pointwise result one still needs smoothness.
- *Vertex by hand.* Weaker version with the target kept as it is: `Σ_cuts` of the upper part is `Disc` in `K²`, no pinch. But `φ` is only Hölder, not analytic, so the contour cannot
  be moved; one falls back on the divided difference, which is the lemma of (III) [P].
- *Gain.* Closest to Collins; no `S`, `J` at any order. *Cost.* The proved one-loop work does not carry over without redoing the values. B19 (B), the same idea, is parked [L].
- *Carries over.* Not to semi-inclusive DIS, where the cut is anchored at the detected hadron [C pp. 441, 447]; not to Drell-Yan as it stands.

### (III) Proof-side regions (recommended)
- *Change.* None to existing definitions. New type `ExtRegion G` on the forward graph; new terms `C_S`, `C_J`; a bridge theorem: in the cut sum the extended remainder equals today's remainder.
- *Use.* Bounds near `S` and `J` are proved per cut for the extended remainder, or directly for the cut sum with the divided difference. Both feed H4/H5, or [P5.S.d2] through [P5.S.5].
- *Vertex by hand.* `Σ_cuts (Γ − T_A − T_J + T_S⁰) = Σ_cuts (Γ − T_A)`, since both extra sums are 0. With `T_H` applied the same holds, because the two sums also vanish at `k̂` [N].
- *Struck line.* No `A`–`J` gluon; only `J < H`. The divided difference has a repeated state (`E₁, E₁, E₂`), which needs one derivative of `φN` at `E₁`. For the double pole `N` vanishes at `E₁`
  as `M²`, so the derivative of `φ` comes with a factor `M²` [P]. How a Hölder `φ` is treated by [GE.14r] on this cut was not checked.
- *Risks.* See section 7.
- *Carries over.* Labelling, order and finite lemma do. For semi-inclusive DIS and Drell-Yan only jets that contain no detected particle cancel this way.

| | (I) | (II) | (III) |
|---|---|---|---|
| Approved definitions changed | `Region`, H4, H5 | `F`, target, H3 | none |
| One-loop theorem | bridge or redo | redo | kept |
| Regions visible in the main theorem | yes | no | no, in a companion theorem |
| Reuse beyond inclusive DIS | labelling | little | labelling, lemma |

## 5. What turns from assumption into theorem (design III, one loop)

| Hypothesis | Becomes a theorem | Stays assumed |
|---|---|---|
| H1 `dis_finite` | soft and jet poles cancel (the cut sum is integrable there) | UV finiteness with counterterms; `pdf_finite`, `se_finite` |
| H4 | an integrable envelope of the cut sum near `S` and `J` | envelope near `A`, in the UV, in the tails `k⁻ → ∞`, near `x → 1`; graphs without a region |
| H5 `integrable` | the part at final-state collinear and soft points | the rest, including the restriction found in B103 |
| H5 `collinear`, `hard` | the bounds in neighbourhoods of `S` and `J` | the same bounds near `A` and in `H` |
| H5 `dimReg` | the uniform bound near `S` and `J` (dominated convergence) [P] | outer bound elsewhere ([R.15c.3], [R.15c.4] open) |
| H3 | nothing; its Hölder clause is what is used | all |

A field of H4 or H5 is dropped only when all its parts are proved for all graphs with `gPower ≤ 2`. Soft and jet alone do not remove a hypothesis.
For `k ≥ 3` nothing changes (#47).

## 6. Staged Lean plan

Signatures are text, **not compiled**. New names only.

```lean
-- S1, DISFact/Foundations/CutSum.lean
theorem cutSum_eq_zero_of_degree_lt {n : ℕ} (E : Fin n → ℝ) (hE : Function.Injective E)
    (P : Polynomial ℝ) (hP : P.natDegree + 1 < n) :
    ∑ b, P.eval (E b) / ∏ a ∈ Finset.univ.erase b, (E b - E a) = 0      -- from Lagrange.coeff_eq_sum
theorem cutSum_two_holder {φ : ℝ → ℂ} {C α : ℝ} (h : ∀ s t, ‖φ s - φ t‖ ≤ C * |s - t| ^ α) {E₁ E₂ : ℝ}
    (hne : E₁ ≠ E₂) : ‖φ E₁ / (E₁ - E₂) + φ E₂ / (E₂ - E₁)‖ ≤ C * |E₁ - E₂| ^ (α - 1)

-- S2, DISFact/Regions/ExtRegion.lean
inductive Role | S | A | J | H        -- partial order S < A < H, S < J < H
def ExtLabel (G : FGraph nf) := Fin G.nV → Role                         -- pointwise order; one label for all cuts
def Region.toExt {Γ : CutGraph nf} (R : Region Γ) : ExtLabel Γ.g         -- A on R.A, H elsewhere
theorem Region.toExt_le_iff (R R' : Region Γ) : R.toExt ≤ R'.toExt ↔ R ≤ R'

-- S3, S4: closed forms of the vertex graph at fixed (k⁻, k_T, l⁻, l_T)
theorem vertex_jet_cutSum : TJ_V k l + TJ_R k l = 0
theorem vertex_soft_cutSum : TS_V k l + TS_R k l = 0
theorem vertex_cutSum_bound (hT : T.CollinearScaling) : ‖Γ_V + Γ_R‖ ≤ C * M² ^ (α - 1) * weight
```

A line between an `A` vertex and a `J` vertex is a soft line, so a soft gluon without vertices of its own needs no extra data [P]. On labels with `A` and `H` only, the pointwise
order is today's order `A(R') ⊆ A(R)` [P].

| Stage | Content | Depends on | Size (agent runs) |
|---|---|---|---|
| S1 | finite cut-sum lemmas, counterexample with a distinguishing weight (first criterion of #316) | – | 1–2 |
| S2 | `Role`, order, embedding of `Region`, the four labels of the vertex graph (part of #315) | – | 2–3 |
| S3 | scalar identities `T_J`, `T_S` for the vertex; Hölder bound of the cut sum in scalar form | S1 | 2–4 |
| S4 | link to `sumCuts` and the evaluator for the vertex; then the struck line ([GE.14r]) | S3 | 8–15 |
| S5 | integrability at jet and soft points; the bounds near `S`, `J` in the form of H5 | S4 | 6–12 |
| S6 | bridge: extended remainder = today's remainder in the cut sum; companion theorem that names the regions | S2, S4 | 4–8 |
| S7 | same for `ε ≠ 0`: soft and jet part of `dis_finite`, `dimReg` | S5 | 8–15 |
| S8 | remaining parts of H4/H5 at one loop (roadmap step 6), then drop the fields or prove [P5.S.d2] | S5, S7 | not estimated; the largest part |

Sizes are guesses from #271 (14 lemmas, 66–91 runs, so 5–6 per lemma that touches the evaluator); S1–S3 do not touch it.

**Status 2026-12-30:** S1 ([CS.1]–[CS.8]), S2 ([ER.1]–[ER.16], order provisional, D3) and S3 ([VSJ.1]–[VSJ.22]) are proved. No approved definition was touched. S3 is a scalar model at fixed loop
variables; it is not linked to the evaluator. That link is S4, not started.

## 7. Where the design may fail
1. The evaluator takes only upper residues ([LF.27a]) and `½` per side for the struck line. The script uses the same upper residues for the vertex and a K²-derivative for the struck line. Agreement of S4 with
   the Lean evaluator is open.
2. `T_J`, `T_S` need `φ` at the same `k⁺` in both cuts. In Lean each cut fixes its own `k̂⁺` (`onShellHard`). The new terms need a common point; the hard-map rules must not be reused blindly.
3. Two loops: a Hölder `φ` gives `φ[E₁,E₂,E₃]` with two powers of small differences. Whether H3's exponent is enough for nested jets is open.
4. More than one jet: parallel jets merge [C p. 440]. The order on `Role` has a single `J` and must become a partition of the jet vertices.
5. Super-leading K-gluon terms need the sum over graphs [C p. 403]. A bound per forward graph may then fail for gluon-initiated graphs at higher order [P].
6. Endpoints: at `y → 0` and `y → 1` the constants of the jet bound are not uniform. The integral over `y` was not checked here (B99's scan covers corners of today's remainder [L]).

## 8. Decisions for the project lead

| # | Question | Options | Recommendation |
|---|---|---|---|
| D1 | Where do the new regions live? | (a) proof side, design III; (b) in `Region`, design I; (c) uncut amplitude, design II | (a). (b) can follow later through S6; the companion theorem already shows the regions to a reader |
| D2 | Directions of the soft and jet Wilson lines | (a) light-like, cuts summed before integration; (b) slightly space-like as [C (10.15)] | (a). (b) only if values of single cuts are wanted, e.g. for semi-inclusive DIS |
| D3 | Region order | (a) pointwise order on roles, which extends Q12; (b) order by skeletons [C 10.1.3] | (a) for one jet; decide the jet partition before any two-loop work |
| D4 | Target of the bounds | (a) fields of H4/H5; (b) [P5.S.d2] through [P5.S.5] | (b) first: it needs no envelope and no absolute integrability. (a) when S8 is planned |
| D5 | Average in `x` for non-smooth targets and `x → 1` (B19 (B)) | (a) stay parked; (b) start now | (a) |

D1 is needed before S6. S1 and S3 do not depend on any of these; S2 depends on D3 only for its final form.

## 9. Not checked
- No run of the Lean evaluator; no Lean text compiled.
- The full remainder with `T_H` per cut; only the vanishing of the `T_J`, `T_S` sums at `k̂`.
- Integrals over `l⁻`, `l_T`; only pointwise exponents and ratios. Transverse dimension `2 − 2ε`.
- `ξ ≠ 1`, target-gluon attachments on the struck line, two loops.
- The equations of Collins ch. 14.4 and the induction of 10.7.5 were not read.

## 10. Extension to semi-inclusive DIS and Drell-Yan

Project lead, 2026-12-29: both are goals, so design III is a stage, not the end point. In those processes soft and jet regions do not
all cancel inside a proof: a jet that contains a detected hadron stays, as a fragmentation function, and Drell-Yan has a second
target-collinear subgraph. Then regions, approximators and subtractions must be part of the statement (design I).

**Requirements on S1–S3 now, so that they need not be redone:**
1. The role type has an *index type* of collinear directions, `coll : ι → Role`, not two fixed constructors `A`, `J`. DIS takes `ι` = {target, struck jet};
   semi-inclusive DIS adds the detected hadron's direction; Drell-Yan has two targets. Order: `S < coll i < H`, distinct `coll i` incomparable.
2. Being *anchored* (the subgraph contains a target or a detected hadron) is data of a direction, separate from the role. Cut-sum
   cancellation is stated only for directions that are not anchored [C 12.7, p. 447].
3. The finite cut-sum lemmas are stated for any finite list of states and any weight, with the condition on the weight (does not see which cut) as an
   explicit hypothesis, and with the counterexample. Nothing in them mentions DIS.
4. Approximators take the direction of the Wilson line as an argument, so that a non-light-like line can be put in (D2 (b)). Light-like is the DIS value.
5. No lemma uses that there is one target or one photon vertex on each side unless its name says DIS.

**What is new later, and not claimed to follow from this plan:**

| | Semi-inclusive DIS | Drell-Yan |
|---|---|---|
| Regions that stay | detected-hadron direction (fragmentation) | second target direction |
| Soft gluons | sum over graphs with Ward identities, no cut sum over the detected jet [C 12.5.2, pp. 441-442] | Glauber region is trapped; needs the cut sum over spectators and an inclusive cross section [C 14.3.2-14.3.3, pp. 548-550] |
| Integrals of single cuts | may need non-light-like lines | the same |
| Change of definitions | `Region`, the measured final state, `F` | the same, and two targets in `CutGraph` |

Order of work: design III at one loop; then the bridge S6, which lets design I be switched on without losing the one-loop theorem; then semi-inclusive DIS; then
Drell-Yan (roadmap #308). Each change of an approved definition needs its own decision.
