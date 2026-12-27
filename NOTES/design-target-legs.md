# Target legs: one-loop pole check and the "full blob" rule (study for B92, B93, B94)

**Summary**
1. `disSum` at k = 2 has the pole `+δ₂ᵗ × Born = −C_F g² S_ε/(16π² ε) × Born` as evaluated now. B94 item 2 is confirmed.
2. Giving each of the two cut-line `ctQuark` graphs `−½ δ₂ × Born` cancels it. Collins (9.52) has the same term, same sign and factor.
3. The pole is carried by the real cut of the struck-line self-energy: B93 and B94-2 see the same pole, but are two problems.
4. B94-2 repairs the dim-reg sum only; B93 (A) is needed as well for H5. B94-2 without B93 (A) makes [R.15a.3.p2] false (B95).
5. PDF: `Z¹ = −V` (`= Z₂Z_jj` of Collins) once target legs are finite; the coefficient limit needs the same `Z¹` once item 2 is fixed.
6. The full-blob rule is consistent with Collins if `T.amp` is his `B` (2PI, with full leg propagators), not the full correlator that the
   docstring of [G.29] writes down: that correlator also contains the rungs, which the graphs keep.
7. The rule needs two corrections of wording: X connected and joined to the target; the one leaving line may be cut.
8. k = 1: DIS graphs 28 → 8, region terms 8 → 4. k = 2: 778 → 154, region terms 178 → 90 (C⁰⊗f²: 108 → 24; nonzero C¹⊗f⁰: 28 → 28).
9. B92, B94-3, 5, 6, 8, Q-PDF-self disappear; B94-1 shrinks from 20 contents to 6; B94-2, 4, 7 and B93 are unchanged.
10. No graph of the one-loop coefficient is lost, and every kept tree-H DIS class still has its PDF partner.
11. Main cost: [R.15a.3] loses the pairs vertex/leg self-energy and `ctCurrent`/`ctQuark`; [R.15a.3.p2] must be restated.
12. Estimate: 5–9 agent runs for the change, 8–15 runs saved. Three statements/definitions change; H1–H5 texts do not.

Labels: **[S]** script; **[D]** read off the definitions or Lean statements; **[P]** paper argument, not in Lean; **[C]** Collins's book.
Units: `a = C_F g² S_ε/(16π²)`, D = 4 − 2ε, Feynman gauge, true field counterterm `δ₂ = −a/ε` (called `δ₂ᵗ` in B16).

## Part 1. Pole check (`scripts/b94_pole_check.py`; it does not test the project's evaluator)
### 1a. DIS, per graph, relative to the Born cut graph
| Graph | UV pole | IR/collinear pole | Sum |
|---|---|---|---|
| vertex, left + right | `−δ₂` each | virtual `+f/ε`, real `−f/ε`: cancel | `−2δ₂` |
| `ctCurrent`, left + right | `+δ₂` each | — | `+2δ₂` |
| self-energy on the target legs, left + right | `+δ₂` each | none (`k² < 0`) | `+2δ₂` |
| `ctQuark` on the target legs | `−δ₂` each | — | `−2δ₂` |
| struck line, two virtual cuts | `+δ₂` | `−δ₂` | 0 (scaleless) |
| struck line, real cut | none | `+δ₂` | `+δ₂` |
| `ctQuark` on the cut line, two graphs | should be `−½δ₂` each | — | now 0 |
| ladder (cut rung) | none (finite phase space) | none (`(k−g)² < 0`) | 0 |

- [P] Self-energy: `γ^α(p̸−l̸)γ_α = −(D−2)(p̸−l̸)`, so `Σ = σ p̸` with `σ = −a(1−ε)B₀(p²)`, pole `−a/ε = δ₂`. An insertion multiplies the line by `σ`.
- [P] Vertex: the `l̸γ^μl̸` part gives `(D−2)²/4 · Γ(ε)`, i.e. `+a/ε = −δ₂`.
- [P] Struck line: `(−s−i0)^{−ε}/s` has cut part `−(1/π) Im = a s^{−1−ε}` for `s = p² > 0`, against `δ(s)` for Born. As `s^{−1−ε} = −δ(s)/ε + [1/s]₊`, the pole is `−a/ε = +δ₂`. The rate `a/s` is positive; the pole is negative because the collinear integral needs ε < 0.
- [S] The real cut from the discontinuity of the Feynman-parameter bubble and, separately, from two-body phase space with the explicit Dirac trace agree to 6 digits, at two values of `s` and four of ε. `ε ∫ds real(s) F(s) → −F(0)`: −0.974, −0.991 at ε = −0.03, −0.01.
- [S] Vertex collinear pole, scalar triangle at `k² = −1.3, q² = −7`: residue `f = ln(Q²/K)/(Q²−K)`; virtual plus real stays at −0.94 as ε → 0. [P] The Dirac numerator is evaluated at the same collinear point in both cuts, so it does not affect the cancellation.

### 1b. Sum
| | Σ poles |
|---|---|
| (i) as evaluated now | `+δ₂ × Born` |
| (ii) with `−½δ₂ × Born` on each cut-line counterterm graph | **0** |

For general counterterms `c = ct(ctQuark)`, `c_γ = ct(ctCurrent)` the sum is `2(c_γ − c) + δ₂ − c`, as in B16. [C] (9.52): `(e + h.c.) = +(1/2ε)·g²C_F/(8π²) = −δ₂`
for the pair, so `−½δ₂` per graph.

**Relation to B93.** Both concern the same number, the real struck cut's `+δ₂`.
- B94-2: the integrated dim-reg sum. The virtual cuts are scaleless, so evaluating them as 0 is right, and only the counterterm is missing.
- B93: the 4-d integrand. A graph whose dim-reg value is 0 still has the integrand `−c/P²` that cancels the real cut's `+c/P²` pointwise. No counterterm graph can do that, since a counterterm has no loop integrand.
- So B93 (A) is needed **in addition** for H5 `integrable` and `dimReg`. It does not change `disSum`.

**Integrand and `uvSub` for B93 (A).** [P]
- `p̸(p̸−l̸)p̸ = p² l̸ + p̸[(p−l)² − l²]`. The bracket gives scaleless tadpoles. Dropping it leaves one power of `1/p²`, which becomes `δ(p²)`: the virtual integrand is `−2 l̸`-type over `l²(p−l)²` at `p² = 0`, regular in `p²`, equal and opposite to B93's real cut at `l = z p`. Half per side.
- At large `l_T` it falls only like `−2z/l_T²` (relative to Born, integrated over `z`: `−a ∫dl_T²/l_T²`). The `uvSub` is the existing form [G.35s.d9], `A/(l_T² + μ²) − πC b(l_T²)`, with `A(ε) ∝ (1−ε)` from the D-dimensional trace, hence `C = A'(0) ≠ 0`, times ½ per side.
- [GE.19a] `uvSubsOf` already lists this loop (kind `selfEnergy`: uncut quark and gluon line, not at the target). The subtraction is regular at `l_T = 0` and does not touch the point `l_T = z k_T`.
- Its dim-reg value is `+½δ₂` per side up to `O(ε)`, and cancels the `−½δ₂` of the cut-line `ctQuark` graph.

**Order of implementation (B95).** [D] [R.15a.3.p2] (proved) uses that the cut-line `ctQuark` value is 0. With `−½δ₂` each and no `uvSub` partner, the counterterm graphs
sum to `−δ₂ (Born − T₀Born)`, a pole times a power-suppressed difference. So B94-2 and B93 (A) belong in one change.

### 1c. PDF and coefficient
`V` = UV pole of ladder + Wilson-line graphs: `V = (a/ε){[4x/(1−x)]₊ + 2(1−x)}`, so `V + δ₂ = (2a/ε) P_qq/C_F`. [S] `∫₀¹` of it is 0.
In Collins's notation `Z_jj¹ = −(V + δ₂)` (what B94 calls `Z_true`) and `(Z₂Z_jj)¹ = −V`.

| | PDF finite needs | Coefficient finite needs |
|---|---|---|
| now | `Z¹ = −V − 2δ₂` | `Z¹ = −V + δ₂` (`F̂` pole `−V`) |
| B94-2 fixed only | `−V − 2δ₂` | `−V` (`F̂` pole `−(V + δ₂)`) |
| B94-2 and 3 fixed | `−V` | `−V` |
| full-blob rule and B94-2 | `−V` | `−V` |

- [P] `F̂` contains the residue `−δ₂` of the two external parton legs and so does `f̂ = Z¹ − δ₂` ([G.37.E22]). The `F̂` pole is the collinear pole `−(2a/ε)P_qq`; its first moment vanishes (current conservation) only with the cut-line term, a second check of its sign and size.
- This confirms the joint need for items 2 and 3 stated in B94, or for item 2 with the full-blob rule.

## Part 2. The full-blob rule
### 2a. Wording, against Collins
- [C] In (8.67) `W = A (1−K)⁻¹ B + D`; "K and B include the two full propagators on their upper side" (Fig. 8.12). All corrections on one target leg, including collinear insertions, therefore belong to `B`. Fig. 8.10 (self-energy on the vertical line) is "in the handbag category".
- [C] The rung is `K`, a separate factor. In §8.8 he notes that graph (a) "is also among those included in the basic handbag", because there the lower bubble is the complete amplitude.
- **Correction 1: which blob.** Q-G29 writes `Φ = ∫⟨P|ψ̄ψ|P⟩`, the complete amplitude `(1−K)⁻¹B`. With the rung graphs kept, that reading counts rungs twice. It also has a `1/k_T²` tail, while H3 `decay` asks for a fall-off faster than any power. So `T.amp = B`: full leg propagators, no rungs. This is a docstring correction of an approved definition.
- **Correction 2: tadpoles.** Require X connected and at least one line X–target. Otherwise quark, gluon and ghost tadpoles on the hard part are removed too (32 DIS graphs at k = 2; colour 0, harmless).
- **Correction 3: X and the cut.** X may contain cut lines, since `B` is summed over its final states. The one leaving line may be cut: then the vertex sits on one side and the field on the other, and the graph is still in the correlator. [S] With "uncut only", 8 DIS graphs at k = 1 and 228 at k = 2 survive (8 and 88 nonzero by support and colour), among them the `ggg` fusion graphs with a cut gluon.
- **Eikonal vertices** are not allowed in X (they belong to the operator); a run of them always has two eikonal lines leaving, so nothing changes.

Proposed text: *no non-empty connected set X of vertices other than target, photon, operator and `eikonalG` vertices has a line to the target and at most one line to a vertex outside X ∪ {target}.*

| Case | Lines leaving X upwards | Verdict | Collins |
|---|---|---|---|
| B90 insertion, `ctQuark` or self-energy on a target leg | 1 | excluded | `B` |
| target-only ladder on one leg; on both legs | 1; 1 for each X | excluded | `B` |
| two target gluons fusing; `q q̄` pair fusing into a gluon | 1 | excluded | `B` with a gluon leg |
| Q-PDF-self graphs | 0 | excluded | `B` |
| one insertion and one K gluon on the hard part | 1 | excluded | `B` with legs q, g; the K gluon graph with that leg is kept |
| rung (gluon cut, vertices on both sides) | 2 | kept | `K` |
| `T–q–x`, x sends a quark and a gluon up (vertex, interference) | 2 | kept | `A`, or `K` gluon |
| target gluon ending on the hard part or a Wilson line | no X | kept | K gluon |

**Check of the Lean clause [G.20c].** Excluded: [P4.h8.s1.z18] proves, for DIS and PDF graphs alike, that no `qqg` vertex `x` has its gluon and one quark
leg on the target; `X = {x}`, and the third leg is the only possible leaving line. Nothing is assumed about that leg, so this covers `x` joined to its
operator across the cut (one leaving line, cut) and `x` with all three legs on the target (no leaving line).

| Kept graph | Status |
|---|---|
| handbag, tree PDFs, `ctCurrent`, one-emission Wilson graph [P4.h8.d2] | proved: no vertex allowed in X |
| K gluon on the struck line [P4.h8.d1] | proved: `x` sends two quark lines to the currents |
| rung `realEmission` [G.44], left vertex `vertexCorrLeft` [GE.25] | proved in the `IsDIS` instances |
| interference: `T–x–c₁–y–c₂–T`, gluon `x–y` | [P], no Lean graph: `{y}` has no target line; `{x}` has 2 leaving lines, `{x, y}` has 3 |
| struck-line self-energy, cut-line `ctQuark` | [P], no Lean graph: target legs end at the currents, so no X has a target line |

- [P] Legs that come from one line splitting (`q → q g`, both going up) must be left out of `T.amp` with legs (q, g), because those graphs are kept. In general the kept graphs define `T.amp` order by order by inversion. The present rules do this as well, with `T.amp` stripped of its leg corrections; neither choice is forced by consistency.

### 2b. Counts [S] (`--full-blob`, `--full-blob-compare`)
| | k = 1 | k = 2 |
|---|---|---|
| DIS graphs | 28 → 8 | 778 → 154 |
| DIS with a region | 8 → 4 | 154 → 74 |
| region terms C⁰⊗f^k (nonzero by support, colour) | 8 → 4 (8 → 4) | 108 → 24 (70 → 24) |
| region terms C¹⊗f⁰ (nonzero) | — | 70 → 66 (28 → 28) |
| tree-H collinear contents | 8 → 4 | 88 → 18 |
| quark PDF graphs (in scope) | 26 → 6 (6 → 2) | 650 → 45 (23 → 15) |
| gluon PDF graphs | 32 → 8 | 779 → 77 |
| subsets failing only clause (c) of [RG.5] | 4 → 0 | 98 → 16 (all tadpoles, colour 0) |

- Every kept content has exactly one PDF graph. The 18 contents at k = 2: rung 2, one inner K gluon 8, two target K gluons 6, gluon pair to quark 2.
- 4 C¹⊗f⁰ terms go; they are 0 by support.

| Item | With the rule |
|---|---|
| B92 (`η`-limit) | gone at k ≤ 2: no `1/(k²+iη)` line joins the target legs to the operator without a loop over the rung momentum [P] |
| B94-1 | 20 → 6 contents; [GE.E32] needs only several `eikonalG` gluons, no chain gluons |
| B94-2, B93 | unchanged (struck line) |
| B94-3 | gone |
| B94-4 | unchanged: all 10 terms are kept |
| B94-5 | gone (all 8 terms) |
| B94-6, 8, Q-PDF-self | gone |
| B94-7 | unchanged (gluon channel) |
| B90 matching [P4.h8.s4] | not needed; [P4.h8.s1.z7], [P4.h8.s2.z4] become true (empty class) |

### 2c. Pole ledger under the rule
| | Poles | Result |
|---|---|---|
| DIS | vertices `−2δ₂`, `ctCurrent` `+2δ₂`, struck `+δ₂`, cut-line `ctQuark` `−δ₂` | 0, with B94-2 |
| PDF | `V + Z¹` | 0 for `Z¹ = −V` |
| Coefficient | `−(V + δ₂) − (Z¹ − δ₂)` | 0 for the same `Z¹` |

- `T.amp` contains renormalized legs, so it is finite. `Z¹` is `(Z₂Z_jj)¹`, the same as with B94 (A) on items 2 and 3.
- [W.1b] keeps its form with `κ = 2`, once B94-2 is done: the sum is `2(c_γ − δ₂) + (δ₂ − c)`, and `se_finite` pins `c` to `δ₂`.
- [P] The `ln μ_r` of the leg self-energies moves into `T`. Neither version makes `F` independent of `μ_r` at fixed `T`. A quick grep found no Lean statement claiming it does.

### 2d. Is anything lost?
- [S] No for the coefficient: rung, both vertices, interference, struck line, `ctCurrent` and cut-line `ctQuark` are all kept. The partonic sum already amputates external legs (Q-G1).
- H3: the text can stay. `decay` and `holder` are now assumptions on a blob with dressed legs; logarithms of `k²` from a self-energy are compatible with both if the blob is smooth across `k² = 0`. B92's extension of H3 is not needed at k ≤ 2.
- H4, H5: same text over fewer graphs, so weaker assumptions. H5 still needs B93 (A).
- The scope does narrow: explicit collinear insertions are no longer computed, they are assumed to be inside `T`. [P4] at k = 1 becomes the K-gluon (Wilson line) statement only.
- k ≥ 3 was not enumerated. The rule is local in X, so it applies there without a separate ladder rule.

### 2e. Cost
Definitions: a new predicate and one field in [G.20] `IsDIS` and in [G.21] `IsPDF`; the [G.29] docstring. The region clause B65 (c) can stay: on the kept graphs it only acts on
colour-zero tadpoles, and leaving it avoids touching [RG.T8], [RG.T10], [P4.d1.2]. Statement to change: [R.15a.3.p2].

| Lean material [D] | Effect |
|---|---|
| `IsDIS` / `IsPDF` instances (`CtGraphs`, `OrderOneClassify`, `GraphExprExamples`, `Regions/Examples`, `BornCheck`, relabelling) | about 15 proofs get one more field |
| `OrderOneTargetOnly.lean`, `OrderOneTargetOnlyScope.lean` (735 lines) | unused |
| [R.15a.3.p2*]: 592 INDEX rows, 135 naming `ctQuark`; `CtHandbag*`, `PartnerIdentity*` | the `ctQuark`-on-leg half is unused, the `ctCurrent` half stays |
| [R.15a.3.p2], [p2e] (proved) | p2 false as stated: only `ctCurrent` is left, `2δ₂ (Born − T₀Born)`; restate with the vertex |
| [R.15a.3.p3] (sorry) | V and S no longer cancel; each vertex `uvSub` cancels its `ctCurrent` ([G.35s.5a]). [R.15a.3] itself stays as stated |
| PR #167 `UVCancelVertexLeft*`, `VertexRight*` | kept (T₁V against T₀T₁V). Self-energy skeletons and `UVClassifySE` for the legs unused; the planned V + S step is replaced |
| [P5.V] witness | fewer graphs; the struck-line gap (B93) stays |

Runs (about 60 tool calls each; rough, from the plan in `design-p4-k2.md` §6):

| Change | Runs | | Saved | Runs |
|---|---|---|---|---|
| predicate, fields, instances, docstrings | 1–2 | | B92 (A): H3, witness, [P4.h8.s4] | 2–4 |
| repair k = 1, 2 classification users | 1–2 | | P4.h9–h12: 11–19 → 7–12 | 4–7 |
| [R.15a.3.p2]/[p3]: vertex `uvSub` against `ctCurrent` | 3–5 | | leg self-energy half of [R.15a.3.p3] | 2–4 |
| **Total** | **5–9** | | **Total** | **8–15** |

## 3. Restated [R.15a.3.p2] and [R.15a.3.p3] (B95 (A), Q-TLEG)

**Outdated on the finite part (2026-12-24):** the photon projector's `ε`-slope leaves a power-suppressed rest, so p2 and p3 now have a limit `L Q`, not `0`
(project lead, 2026-12-23 and 2026-12-24). See B100 case 3 and the last section of B95.

Names in `Assembly/Factorize.lean`; both are (TODO) at `gPower = 2`, proved at `gPower ≤ 1` ([R.15a.3.p2n]). [R.15a.3] is unchanged and follows from their sum.
The graphs are the `Keep` graphs, split by [R.15a.3.struck] `StruckClass`: *every target leg ends at a vertex `.current f`*.

| | Class at k = 2 | Old statement | New statement |
|---|---|---|---|
| [R.15a.3.p2] `tendsto_sum_vertexClass_remainderUVValueD` | complement: vertex, interference, rung, K-gluon, `ctCurrent` graphs | counterterm graphs alone sum to 0 near `ε = 0` | the sum tends to 0 |
| [R.15a.3.p3] `tendsto_sum_struckClass_remainderUVValueD` | struck-line self-energy (all cuts), cut-line `ctQuark` | graphs without counterterm vertex: the sum tends to 0 | the sum tends to 0 |

Both are limits, not identities near `ε = 0`: a `uvSub` equals its counterterm only up to `O(ε)`.

**Values** ([P]; units of §1, `B` = Born, `T₀` = approximator of the region `{target}`; per side, summed over labellings):

| Graph | UV value [R.15a.d1] |
|---|---|
| `ctCurrent` (whole graph, [R.15a.d1b]) | `+δ₁ (B − T₀B)` |
| virtual vertex, `uvSub` of `V − T₀V` | `−δ₂ (B − T₀B) + o(1)` |
| virtual vertex, `uvSub` of `−T₁V + T₀T₁V` | 0: same coefficient `A₀`, pointwise (B65 (n), PR #167) |
| interference, rung, K-gluon graphs, struck real cut | 0: no [GE.19a] entry |
| cut-line `ctQuark` | now 0 ([GE.E27b]); after B94 item 2: `−½ δ₂ (B − T₀B)` |
| virtual struck cut | now 0 ([GE.E27b]); after B93 (A): `+½ δ₂ (B − T₀B) + o(1)` |

**Check.**
- Signs and sizes: §1a (vertex `−δ₂`, `ctCurrent` `+δ₂` per side; struck line `+½δ₂` against `−½δ₂` per side). `δ₁ = δ₂` by `ct_ward`; `se_finite` fixes `δ₂ = −a/ε`.
- Finite part: [R.15a.3.h10] gives `(4π)^ε Γ(1+ε)/ε · (A_ε − ε A₀′)`. Against `S_ε/ε`, `Γ(1+ε)Γ(1−ε) = 1 + O(ε²)` and `A_ε − ε A₀′ = A₀ + O(ε²)`,
  so the difference from the MS-bar counterterm is `O(ε)`: the limit is 0 with no finite rest.
- Regions: `ctCurrent` has only `{target}`. The vertex graph also has `{target, qqg}`, whose two terms cancel inside the graph.
- The old p2 is false under the rule: it leaves `2δ₁ (B − T₀B)`. The old p3 is false too: it leaves `−2δ₂ (B − T₀B)`.
- [R.15a.3.p3] is true before and after the change of branch `claude-tleg-struck`, provided both evaluator changes come together (B95).
- `Keep` complement [R.15a.3.E]: the same vertex/`ctCurrent` cancellation with four target legs; statement unchanged.

**Proof plan.** p2: [R.15a.3.p2h], [p2i] and the regrouping [p2f.h29] (now four `ctCurrent` classes) for the counterterm side; B62 h4–h9 with the vertex
only for the `uvSub` side, where the Ward partner `S` is replaced by the explicit coefficient `∫dl⁺ A₀^V = +½B` against `δ₁`. p3: wait for the values of the other branch.

## Comparison (not decided here)
| | Keep the graphs | Full-blob rule |
|---|---|---|
| Definitions changed | H3 (B92 (A)), [GE.E32], [GE.E26e] | `IsDIS`, `IsPDF`, [G.29] docstring; [GE.E32] for eikonal gluons |
| Statements changed | [P4.h8] helpers (B90) | [R.15a.3.p2]; the meaning of `F` and `f` through the graph sets |
| Open items to do | B92, B94-1, 2, 3, 4, 5, B93; later 6, 7, 8, Q-PDF-self | B94-1 (part), 2, 4, B93; later 7 |
| Agreement with Collins | leg corrections explicit; `T` is `B` without dressed legs | `T = B` of (8.67) |
| Proved work | all kept | `ctQuark`-on-leg half of the partner identity and two k = 1 files unused |
| Double counting | none, if `T` is read as stripped of leg corrections (contradicts Q-G29's text) | none, if `T` has no rungs (Q-G29's text needs that correction) |
| Main risk | H3 becomes stronger; `f`'s `η`-limits for general targets | the restated [R.15a.3] needs the vertex coefficient against Born with exact normalization |
| Net runs | 0 | about −10 to +1 |
