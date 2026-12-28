# Design: the gluon PDF through order two, extendable to higher orders (2026-12-27)

Basis: B138 (B), B44 (a), Q7, `plan-gluon-channel.md`, `study-gluon-{code,physics,pointwise}.md`. No Lean change; nothing here is proved in Lean.
Marks: **[N]** computed by the scripts below, **[P]** paper, **[R]** compared by reading only, **[?]** open.
Scripts: `gluon_pdf_lib.py` (graph list, one evaluator for all graphs), `gluon_pdf_graphs.py` (section 2, 3 s), `gluon_pdf_check.py` (section 4, 45 s).

## 0. Result
1. The graph sum gives the textbook UV poles with absolute normalization: `P_gq` for quark and antiquark targets, `P_gg` for a gluon target, including `δ(1−z)` once the operator has bare gluon fields (`+δ₃`). [N]
2. **The contact endpoint of B44 (a) is not needed.** Collins's (7.52) moves it into the linear endpoint: replace the gluon's own `q⁺` by the measured `ξP⁺`. Both rules give the same sum
   (real cuts pointwise to 1e−15). The second needs no change of `IsPDF`, `gPower`, `pdfGraphs`, at any order. Decision E1 (B144).
3. **H1 `pdf_finite` for the gluon is false with the QCD `Z` if the target's gluon pair has an `A⁺` component.** The pole then contains `2C_A(1−z)/z · [k²M⁺⁺ − k⁺k_νM⁺^ν]/(k⁺)²`,
   which no `Z_gb ⊗ f_b` can absorb. This is the known mixing with gauge-variant operators, Collins (11.20). So clause D1 is needed for H1, not only for H5 (B145).

## 1. Operator and rules
Conventions of Q4/Q7: `D = ∂ − i g T^a A^a`, `n = (0,1,0_T)`, `n·v = v⁺`, future-pointing line. Collins has `D = ∂ + i g₀ t A`: his rules follow by `g → −g₀`.

    f_g(ξ) = Σ_j ∫ dw⁻/(2πξP⁺) e^{−iξP⁺w⁻} ⟨P| G_a^{+j}(w) W_ab G_b^{+j}(0) |P⟩,     G_a^{+j} = ∂⁺A_a^j − ∂^jA_a^+ + g f^{abc}A_b^+A_c^j

`q` = momentum **absorbed** by the vertex on its own side. Left of the cut; the right side is the complex conjugate of the mirror amplitude.

| Rule | Left | Collins | Agreement |
|---|---|---|---|
| overall factor, measure | `1/(ξP⁺) · δ(ℓ⁺ − ξP⁺)` for the cut Wilson line | (7.43), Fig. 7.11 | [R] |
| linear endpoint, contact basis | `−i(q⁺A^j − q^jA⁺)` | first two terms of `G^{+j}`, text before (7.52) | [R] |
| contact endpoint, contact basis | `g f^{abc}(A_b⁺A_c^j)`, both assignments of the two gluons | third term, `−g₀f` | [R], sign as B44 |
| **single endpoint** (replaces the two rows above) | `−i(ξP⁺ A^j − q^jA⁺)` | Fig. 7.12: `−i(k·n g^{μj} − q^j n^μ)`, `k` the total momentum | [R], equivalence [N] |
| Wilson vertex | `i g (T^c)_{ab} n^μ`, `(T^c)_{ab} = −i f^{cab}`, `a` on the side of the cut | Fig. 7.10, `(T_α)_{kj} = i f_{kαj}` | [R] |
| Wilson segment | `i/(−L⁺ + iη)`, `L⁺` = plus momentum absorbed from there to the cut | (7.49)–(7.51), momenta directed into the bubble | [R] |
| cut gluon, ghosts, `ggg`, `qqg` | Q4, `−g^{μν}` | Fig. 3.1 | [R] |

- **Why the contact disappears** [P]: next to an emission of colour `c`, `ig(T^c)_{ab} · i/(−L⁺) · (−i)(ξP⁺ − q⁺)A_b^j A_c⁺ = +g f^{abc}A_b⁺A_c^j`, since `ξP⁺ − q⁺ = L⁺`.
  With several emissions the segment next to the operator carries all of `L⁺`, so the same step holds at every order. It is exact for `η → 0`; at finite `η` it holds up to `iη/(L⁺ ∓ iη)`.
- **`ξP⁺` is a constant of the graph** (conservation along the Wilson line), so the single endpoint does not depend on the routing. In `gluonOperatorLinear zP kL⁺ kR⁺ …` [G.38.E1] it means `kL⁺ = kR⁺ = zP = ξP⁺`.
- **Sign in Q7:** the text says `p` is the momentum "absorbed" along the line, the code ([GE.E32d], B76) uses the gluon's **outgoing** plus component. The code is right: `p = −L⁺`. A clarification of the text, no change.
- **Adjoint line:** `evColor .eikonal` is fundamental. Do not change it: the path from the operator to the cut fixes the adjoint indices, so its colour is a product of `adjointGenerator`s summed inside (section 3).
- **Bare fields:** `G₀G₀ = Z₃ GG`, `g₀A₀` in the line is taken care of by the QCD counterterms. At order two this is `+δ₃ f⁰_g`, the open point of B120.

## 2. Graphs (from the script, classes up to relabelling and flavour names, Q-TLEG applied)

| Order | Target legs L/R | Contact basis | Single endpoint | Status |
|---|---|---|---|---|
| 0 | g/g | 1 | 1 | kept |
| 1 | g/–, –/g | 8 | 6 | 0: support |
| 1 | gg/g, g/gg | 4 | 2 | tree, no pole; one Wilson emission per graph (or a contact). 0 if the target has no `A⁺` |
| 2 | q/q̄ and q̄/q | 2 + 2 | 2 + 2 | one each kept: **`P_gq`**; the other 0 by support |
| 2 | g/g | 67 | 42 | table below |
| 2 | c/c̄, c̄/c | 2 + 2 | 2 + 2 | **ghost legs**, one each not 0 by support; needs a target rule (section 5) |
| 2 | both legs on one side | 32 | 24 | 0: support |
| 2 | four gluons (1/3, 2/2, 3/1) | 8 | 3 | tree, no pole; 0 if no `A⁺` |

Order 2, legs g/g:

| Status | Contact | Single | Which |
|---|---|---|---|
| kept, real | 5 | 3 | `ggg`–`ggg` ladder; `ggg` with a Wilson emission, two mirror graphs. In the contact basis also: `ggg` with a contact, two mirror graphs |
| kept, virtual | 4 | 2 | `ggg` with one gluon to the operator and one to the Wilson line, left and right. In the contact basis also: both gluons to the contact, `|Aut| = 2`, left and right |
| 0 if no `A⁺` | 6 | 3 | a target gluon on the Wilson line or on a contact |
| 0 by colour or `n² = 0` | 33 | 21 | tadpoles of quarks, ghosts, gluons (`tr t = 0`, `f^{acc} = 0`); gluon between two Wilson points; operator to its own Wilson line |
| 0 by support | 19 | 13 | the operator on the wrong side of a cut line |

(Kept in total: 5 with the single endpoint, 9 = 5 + 4 with contacts.)
- **Ghosts** at order two: only tadpoles (0) and the ghost-leg graphs. Physical ghost cuts would need two cut particles; the ghost loop of the gluon self-energy sits on a target leg (Q-TLEG) and enters through `δ₃` only.
- **The target-leg self-energies** that Q-TLEG removes belong to `T.amp`. Nothing is missing in the pole for it: the operator's own `Z₃` supplies the `n_f` part of `P_gg`.
- **`gggg`** occurs only with support 0 at order two.

## 3. Definitions
One rule for all graphs: value = labelling factor × eikonal lines × Σ over colours and target indices of (colour) × (target) × (Lorentz network). The quark evaluator already has this form, with a Dirac chain as the network.

| New, unused names first | Content |
|---|---|
| `gluonOpTerms` | the **operator pair as one line** between its two gluon half-edges, in the format of `gluonTermsD` [GE.E23a]: `Σ_j(KA^j − q^jA⁺)(KB^j − q'^jB⁺)/K`, `K = ξP⁺`, as `(−K, label, label), (K, n, n̄), (K, n̄, n), (1, q'_T, n), (1, n, q_T), (q_T·q'_T/K, n, n)`, `q_T` as 4-vector ends, `q_T·q'_T` Euclidean. [N], check e |
| `wilsonColor` | colour of the path operator → cut: product of `adjointGenerator`s along [G.21b], sum over inner indices. `δ_ab` without emissions |
| `lorentzNetD` | expand every `ggg` (and later `gggg`, ghost) vertex and every gluon line into terms with ends `label`/`lin`, follow the labels: a closed cycle gives `d`, an open path a scalar product in the split `HardSplit`. Open quark chains and closed traces enter as further factors |
| `gluonOpPre` | the general rule above for `t.kin.pdf = some (.gluon, ξ)`; **no** case list by order or topology. Out of scope only: graphs with vertices that `lorentzNetD` does not know |

| Existing | Change |
|---|---|
| [GE.E26a] `pdfPreIntegrandD` | branch `pdfChain t = none`: `gluonOpPre` for the gluon operator (`pdfFusPre` for the quark operator, as in the plan). The quark branch is untouched |
| [H2.d3a] `pdfFieldCt` | `.gluon => 0` becomes `ct (.ctGluon 1) ε` (approved definition, E3). [H2.d3] and [G.38.E8] follow without a change of text |
| [G.21] `IsPDF`, [G.12] `gPower`, `pdfGraphs`, H1 | **unchanged** with the single endpoint. With the contact basis: `IsGluonPDF`, `gluonPower`, `gluonPDFGraphs` replace them for `.gluon`, in `pdfBare`, `treePdfD`, `partonicPDFOrderTwo` |
| [GE.E32d], [GE.E31], `gluonTermsD` | unchanged |

**Order four** then needs no new definition of the operator: vertices `gggg` and ghost in `lorentzNetD` and in `colorFactorD` (now 0), and `pdfBare` with `Σ_j Z^{(j)}` (open in B120 for quarks as well).

**Theorems that become false** (`grep`, no user outside the file found): `pdfGraphValue_gluon_zero_eq_zero`, `MSbarScheme.pdfBare_zero_gluon` (`Assembly/GluonTreePdf.lean:154, 169`).
`partonicPDFValue`, gluon in gluon, `=> 0`: a placeholder; the value stays 0 (scaleless loops, and `−δ₃` of [G.37.E13] cancels `+δ₃`). [P]
There is no Lean witness of `FiniteFor`, so no proof of `P_gq`, `P_gg` is forced by the switch.

**Reuse of #226 and #283**

| Part | Single endpoint | Contact basis |
|---|---|---|
| `GluonPDFColor` (`adjointGenerator`, Casimir, `wilsonEmission`) | yes | yes |
| `gluonOperatorLinear`, `gluonDensity` | yes, with `kL⁺ = kR⁺ = ξP⁺` | yes |
| `GluonPDFOrder`, `VirtualRule`, `Vertices` (`ggg` rule independent of the slot order) | yes, for relabelling | yes |
| `GluonPDF` (`IsGluonPDF`, `gluonPower`, `gluonPDFGraphs`), `Evaluator`, `Endpoint`, `Example`, `Mixed` | no | yes, as definitions |
| `*Sum`, `Cubic*`, `Tadpole*`, `Real*`, `Virtual*` (scaleless zeros of contact graphs on a **partonic** target) | no | not for hadronic targets; they stay true |

## 4. Checks
Off-shell `k`, `k² = −1.42`, `k_T ≠ 0`; every graph of section 2 through one evaluator with its `1/|Aut|`; pole = coefficient of `1/q_T²`. Coefficients of `a_s = (g/4π)²`.

| # | Check | Result |
|---|---|---|
| a0 | contact basis = single endpoint, general `M` | [N] real cuts 1e−15 pointwise; virtual, sum of the points `y`, `1−y`: −805.70043216 both |
| a1 | quark and antiquark target, `z = .1, .35, .6, .9` | [N] `2C_F(1+(1−z)²)/z` to all 8 decimals printed |
| a2 | gluon target, `z < 1`, no `A⁺` | [N] `4C_A[z/(1−z) + (1−z)/z + z(1−z)]`, 1e−8 |
| a3 | `δ(1−z)` | [N] graphs: `2C_A` = 6.00000000. With `δ₃ = 5C_A/3 − 4n_fT_R/3` (Feynman gauge, **literature value**): 9 and 7.6667 for `n_f = 3, 5`, equal to `(11C_A − 4n_fT_R)/3` |
| a2e | general `M` | [N] three `z`, three random `M`: extra pole `C_A · 2(1−z)/z · Re[k²M⁺⁺ − k⁺k_νM⁺^ν]/(k⁺)²` to 5e−5; the `δ` part has none |
| b | relabelling | [N] order 2, ten random half-edge orders: 3e−16. Order 1, legs gg/g, amplitude with the exchange law: 0; without it the value depends on the labels (control) |
| c | momentum sum rule | [N] quark: 3.55555556 from the computed `P_gq` against −3.55555556 from the known `P_qq`. Gluon, `n_f = 5`: −11.0000 + 6 + 1.6667 + 3.3333 = −4e−7, with `δ₃` and `P_qg` taken as known |
| d | order 0, target "massive quark → gluon + quark" | [N] graph value against `|ψ|²` of the light-front wave functions, three points: 3e−15. This also fixes D4 (factor 1) |
| e | the six terms of `gluonOpTerms` against the product of two endpoints, random vectors | [N] 1e−14 |

**Hence** `Z¹_gq = −(S_ε/ε) 2C_F(1+(1−z)²)/z`, `Z¹_gg = −(S_ε/ε){4C_A[z/(1−z)_+ + (1−z)/z + z(1−z)] + δ(1−z)(11C_A − 4n_fT_R)/3}`: Collins (9.24), (9.25) with (8.33). [N for the poles, R for the reference]

**Not checked:** terms of order `ε` in the traces (the evaluator has four dimensions, so finite parts are open); `ξ_gauge ≠ 1`; `δ₃` itself; the exchange of `η → 0` with the `k` integral;
values of the four-gluon graphs; the ghost-leg graphs.

## 5. Decisions
**D1 again: is the clause still right?** Yes, and it is now needed twice.
- For the quark operator and DIS the rewriting `M → M̃` is exact (`study-gluon-physics.md` §2), so general targets would be a corollary. **For the gluon operator at order two it is not**: the pole for `M` and for `M̃` differ (a2e).
  Graph: `ggg`–`ggg` ladder and its partners with an `A⁺` target gluon. Here the study's sentence "factorization holds for arbitrary `M`" has to be restricted to order two of DIS with `f_g` at order 0.
- In a real target the extra term cancels only by the target's own Slavnov–Taylor identities, which relate amplitudes with different numbers of legs and ghosts. An arbitrary `T.amp` does not satisfy them.

| # | Decision | Options | Recommendation |
|---|---|---|---|
| **E1** (B144) | nonlinear endpoint; graphs: contact with `ggg`, contact with a Wilson emission | (A) single endpoint with `ξP⁺` in `pdfGraphs`; B44 (a) superseded, #226's contact files stay as an unused, true alternative. (B) keep B44 (a) | **(A)**: same operator, 77 classes instead of 115, no new predicates or power counting |
| **D1** (B145) | targets with gluon legs only; graphs: `ggg`–`ggg` ladder with `A⁺`, and c/c̄ ladder | (A) H3 clause: the amplitude vanishes for an `A⁺` component of any leg, **and if it has ghost legs**. (B) weaker clause for pairs: only `k²M⁺⁺ = k⁺k_νM⁺^ν`; enough for H1 at order two, not for H5. (C) Slavnov–Taylor identities as a hypothesis on `T.amp`, H5 for graph sums | **(A)** now. (C) is the right general statement later, a project of its own |
| **E3** | `pdfFieldCt .gluon`; graph: order-0 graph times `δ₃` | (A) `ct (.ctGluon 1)`. (B) keep 0; then `Z_gg` has the wrong `δ` term (`2C_A` instead of `11C_A/3 − 4n_fT_R/3`), no DGLAP | **(A)** |
| **D3** | `Z¹` in H2 | (A) all four entries `qq, qg, gq, gg`. (B) only `qg` with the planned `qq` | **(A)**; `δ₃` needs no clause of its own, H1 fixes its pole once `Z_gg` is fixed and `f⁰_g ≠ 0` |
| D2 | approximator | as in the plan | unchanged; not touched by this study |
| D4 | pair convention | as in the plan | adopt, confirmed by check d |
| D5 | `k² → 0` | as in the plan | unchanged; the ladder with `P_gq`, `P_gg` has the same `1/k²` behaviour [?] |

D1 (A) changes H3, E3 an approved definition, D3 H2: each needs the project lead. E1 supersedes a recorded decision.

## 6. Work packages (one run = about 60 tool calls; lines without a prototype, for E1 (A))

| ID | Content | Lines | Runs | Needs |
|---|---|---|---|---|
| N0 | script that evaluates the exact Lean definitions in `d` dimensions (`O(ε)` of the traces included), against `gluon_pdf_check.py` | script | 1 | E1 |
| N1 | `gluonOpTerms`, `wilsonColor`, `δ_ab` at order 0 | 250 | 1 | E1 |
| N2 | `lorentzNetD` with `ggg`; independence of the slot order | 600 | 2.5 | N0 |
| N3 | `gluonOpPre`, unused name; order 0 = g3 of the plan (replaces its `gluonOpPre`) | 250 | 1 | N1, N2 |
| N4 | relabelling invariance of N3 | 600 | 2 | N3 |
| N5 | order 0: `f⁰_g = ∫d⁴k/(2π)⁴ δ(k⁺−ξP⁺) k⁺ M^{jj}`, integrability (g9 of the plan without the `conv` form) | 300 | 1 | N3 |
| N6 | clauses D1, D3 and `pdfFieldCt` | 200 | 1 | D1, D3, E3 |
| N7 | switch, **in the same PR as g6 of the plan**; remove the two false theorems | 200 | 1 | N3–N6, quark [P4] at k = 2 |
| | **needed for the correct definition** | **2,400** | **10.5** | |
| N8 | optional: pole of the q/q̄ graph is `P_gq ⊗ f⁰_q` | 700 | 2.5 | N7 |
| N9 | optional: `P_gg`, real and virtual, plus distribution, `η → 0` | 1,800 | 6 | N7 |

- Option (B) of E1 adds about 800 lines and 3 runs: new predicates in every sum over `pdfGraphs`, contact values, order counting.
- g3 and g9 of the plan (400 + 400 lines) partly overlap with N3 and N5; do not count them twice.
- **Can start now** without touching the quark proofs: N0, N1, then N2, N3, N4, N5 in new files under unused names. N6 changes statements, N7 waits for the quark case.
- **Why N7 cannot come earlier:** with `f⁰_g ≠ 0` and the fusion graphs still 0 by scope, [P4] is false for gluon targets; with the order-two value but `f⁰_g = 0`, H1 is false for them.
- The order-two gluon PDF multiplies `C⁰_g = 0` in [P4] and [P5.1] at k = 2. So N8 and N9 check the definition; the one-loop theorem does not wait for them.

## 7. Lead decisions (2026-12-27)
**E1 (A), D1 (A), E3 (A), D3 (A)**, all as recommended. Slavnov–Taylor identities, D1 (C), are noted for later in B145.

**Order of the changes.** `Z_gq` and `Z_gg` of D3 enter H2 only **together with the switch N7**. Before it the bare gluon PDF at k = 2 is 0 in the evaluator; with the QCD `Z_gq` fixed in H2,
H1 `pdf_finite` would then be false for every target with `P_gq ⊗ Σ_q f⁰_q ≠ 0`, and the theorem would be empty for it. The quark block (#257) is independent and comes first; `Z_qg` is harmless as long as
`f⁰_g = 0`. E3 and the D1 clause also go with the switch, so that every version of `main` has one consistent set of definitions. N6 is therefore prepared earlier but merged with N7.
