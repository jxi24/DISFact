# P4 at k = 2: the hard kernel, end to end (P4.h13, P4.h14)

**Status:** B120 option (A) for both items is decided (2026-12-23) and implemented; "as defined" below means before that change. With the new definitions
the script reproduces the textbook for `F₁` and `F₂`, quark and gluon channel, at `μ_r = μ_f` and `μ_r ≠ μ_f`.

**Correction (2026-12-26):** "`Z¹` is not free" (section 1) is too strong, see B132. Plan: `plan-one-loop.md`.

**Summary**
1. `F₁`, quark channel: the region terms, the partonic side and the textbook NLO coefficient agree, finite parts included.
2. `F₂`: [P4] fails with the definitions as they are. The partonic value needs a factor `1/z` (B120 item 1). With it everything agrees.
3. `μ_r ≠ μ_f`: [P4] holds, but `pdf` and `coeff` differ from MS-bar by `C_F ln(μ_f²/μ_r²)` terms that compensate (B120 item 2).
4. No other mismatch: `S_ε`, `(4π)` powers, `d`-dimensional spin sums, the photon weight and all O(ε) × 1/ε terms are consistent.

Labels: **[S]** `scripts/p4_k2_end_to_end.py`, a hand transliteration of the definitions, traces exact in `d`; **[P]** paper argument; **[C]** Collins.
Scope: Feynman gauge, quark target legs, one flavour, `Q = 1`. The gluon channel: `coeff` only, against (9.43), (9.45) (script part 5; the region side is 0 by scope).
The antiquark was not run separately: its traces are the reversed quark traces [P].
Not tested by the script: graph enumeration, routing, labelling factors, the `η → 0` limits, [GE.14]/[GE.15] themselves.

## 1. The identity with the definitions
Units: coefficient of `a_s(μ_r) = (g_s/4π)²`, `D = 4 − 2ε`, `z = x/ξ`, `P = 2C_F[(1+z²)/(1−z)]₊`, `δ₂ = −C_F S_ε/ε`, `ρ = μ_f/μ_r`, `B = e_f²/2 (F₁), e_f² (F₂)`.
- Left: [P4.d1.2] removes `regionPdfCt` in the sum, so `Σ_Γ Σ_R regionTermValue = Σ_Γ Σ_R evalD(C_R Γ)`, without `μ_f`:
  `w(x) [ B pdfBare₂ + (K_ε ⊗ f⁰) ]`, `K_ε = V_ε δ + R_ε + (2δ₁ − δ₂) B δ`, nested terms `T_{T}T_A` scaleless, 0 [P].
  `V`: vertex and conjugate; `R`: rung, interference, struck real cut; `2δ₁`: `ctCurrent`; `−δ₂`: the two cut-line graphs, `−½` each.
- Right, [H2.d5] and [A.1e]: `w(x) [ B pdfBare₂ + ρ^{−2ε} B Z¹ ⊗ f⁰ + lim (F̂ − B f̂) ⊗ f⁰ ]`, with
  `F̂ = V_ε δ + R̂_ε + (2δ₁ − δ₂ − δ₂) B δ` (last `δ₂`: [G.37.E22]) and `f̂ = ρ^{−2ε} Z¹ − δ₂ δ` (loops scaleless, [G.38.E85], [G.38.E89]).
- So left = right at finite `ε` iff `R_ε = R̂_ε`; the `−δ₂` of `F̂` and `f̂` cancel, and `Z¹` drops out.
- `Z¹` is not free: `FiniteFor` (`pdf_finite`) with [H2] (`S_ε` times a pure pole) gives `Z¹ = −(P + C_F δ) S_ε/ε`.

## 2. The kernel at finite ε [S]
Prefactor `N = μ_r^{2ε} (2π)^{−(4−2ε)} (4π)²/(4π)`; `u = 1 − y`, `y` the gluon's plus fraction in the final state.
- Real: `R(z) = N · 2π² · ½Ω_{2−2ε} ((1−z)/z)^{−ε} ∫₀¹ du (u(1−u))^{−ε} T(z, u)`, `T` the trace with density `p̸/2`; `T` has at most `1/u` (the `1/u²` of the
  rung vanishes) and at most `1/(1−z)`. The `u` integral is a sum of Beta functions, and `R(z) = ((1−z)/z)^{−ε} r(z, ε)/(1−z)` with `r` a polynomial over `z`.
- Virtual: `l⁻` residue at `(p−l)² = 0`, `0 < X < 1`. The numerator has degree ≤ 1 in `l⁻` (checked), so the `l⁻` integral converges absolutely and there is no arc.
  In `t = l_T²`: scaleless parts `+ b(X)/(t + X(1−X)Q²)`, giving `Γ(ε) ∫dX b(X) (X(1−X)Q²)^{−ε}`.
- Region side: the same traces with the hadronic projector, `P̂ = p/ξ`. [S] exact for each graph: ratio to the partonic value `1` (`F₁`), `ξ` (`F₂`).
  The projection `(γ⁻/2) tr(γ⁺Φ/2)` gives `∫dξ/ξ f⁰(ξ) (ξp̸/2)`, the density of [G.37.E5] [P]. Hence `R_ε = R̂_ε` for `F₁` and `R_ε = R̂_ε/z` for `F₂`.
- The region evaluator integrates `k⁻` outside and `l⁺` by Lebesgue (B104). For `Re ε < 0` everything converges absolutely, and the change of variables to `(ξ, u)`
  gives the kernel above; `limCont` continues it to `ε = 0` [P].

## 3. Poles and finite part
- `V + R + (2δ₁ − 2δ₂)B`: double poles cancel, the pole is `−B P/ε` (`F₁`), `−B z P/ε` (`F₂` as defined), `−B P/ε` (`F₂` divided by `z`) [S].
- O(ε) × 1/ε: both sides use the same `d`-dimensional trace, `photonSplit` at `d` and `sphereArea(2−2ε)`, so these terms are the same on both sides.
  They matter for the comparison with the textbook, and agree there too.
- `S_ε` multiplies single poles only, so `(4π)^ε/Γ(1−ε)` and `(4πe^{−γ})^ε` give the same limit [P].

## 4. Textbook comparison [S], [C]
Collins (9.54) has `F̂₂ = e²{δ + a_s z C_F[…]}`, so `C₂ = F̂₂/z`; `F̂_L` from (9.47):

    C₂/(C_F e²) = 4[ln(1−z)/(1−z)]₊ − 3[1/(1−z)]₊ − 2(1+z)ln(1−z) − 2(1+z²)/(1−z) ln z + 6 + 4z − (9 + 2π²/3)δ(1−z)
    C_L/(C_F e²) = 4z,   C₁ = (C₂ − C_L)/2,   scale: + (P/C_F) ln(Q²/μ_f²)

`−(9 + 2π²/3)` in `α_s/4π` is `−(9/2 + π²/3)` in `α_s/2π`. Pairings with `f = y^0.7 (1−y)³` at `x = 0.3`, `ε → 0` extrapolated from `±1/50 … ±1/15`:

| | as defined | divided by `z` (B120-1 (A)) | textbook |
|---|---|---|---|
| `F₁`, `μ_r = μ_f = 1` | −0.394879922 | same | −0.394879922 |
| `F₂`, `μ_r = μ_f = 1` | no limit (pole) | −0.561480709 | −0.561480709 |
| `F₁`, `μ_r = 1.3, μ_f = 0.7` | −0.367984673 | same | −0.459395398 |
| `F₂`, `μ_r = 1.3, μ_f = 0.7` | no limit | −0.507690211 | −0.690511662 |

The last two rows differ from the textbook by exactly `B C_F ln(μ_r²/μ_f²) f(x)` (B120 item 2) and agree with it for the bare-field PDF operator.

## 5. Lean plan
| ID | Content | Status |
|---|---|---|
| P4.h14.a1, a2 | dominated `ε → 0` limit of `K_ε ⊗ f` for `f` Hölder at `x` | `Assembly/HardKernelLimit.lean` |
| P4.h14.c1 | [A.1f] witness from a dominated kernel | same file |
| P4.h14.c2–c4 | textbook coefficient as a `CoeffFn`, regular | same file |
| P4.h14.b | `f⁰` ([P4.h4] `collinsTreePdf`) bounded on `[x, 1]` and Hölder at `x` from H3 `decay`, `holder` | `Assembly/TreePdfHolder.lean` |
| P4.h14.d | `F₂` quark kernel: [G.37.R14], [G.37.V6], [H.P2]; `δ` part 0 at every `ε` ([G.37.R17]); limit, majorant, [A.1f], limit against `f⁰` | `Assembly/HardKernelQuark.lean` |
| P4.h14.e | the same for `F₁` (or `F_L`), and the gluon kernel for `coeff` | open |
| P4.h13.a–f | real emission, partonic side: chain, colour, traces of the four graphs in `d` dimensions | proved, `Graphs/PartonicQuarkChain.lean`, `Assembly/HardKernelReal.lean`, `…RealNum.lean` |
| P4.h13.r | one hard direction and no insertion, for every momentum routing of the four graphs | proved, `…RealRoute.lean` |
| P4.h13.v10, w8 | the four values of `disOneLoop` sum to `e_f²/(5! 12!) ×` `realC2` / `realC2Coeff` (`δ` part included) | proved, `…RealValue.lean`, `…RealPair.lean` |
| P4.h13.l–n, x | every labelling has the value of its representative; the two-cut graphs with an open chain are the `5! 12!` labellings of the four; hence [G.37.R14.check] | proved, `HardKernelRelabel.lean`, `…RelabelValue.lean`, `HardKernelTwoCut.lean`, `Graphs/PartonicAgreement.lean` |
| P4.h13.z | `ctCurrent` (one per side) and cut-line `ctQuark` on the partonic side | proved, `Assembly/HardKernelCt.lean` |
| P4.h13.u | virtual vertex left of the cut, `disOneLoop` on `vertexG` = `e_f² F_V/(5! 12!)` [G.37.V6], every routing | proved, `HardKernelVertex*.lean` |
| P4.h13.u22–u48 | conjugate vertex, every labelling of both vertex graphs; hence [G.37.V6.check] `vertex_agreement` | proved, `HardKernelVertexRight.lean`, `…VertexRelabel.lean`, `…VertexAgree.lean` |
| P4.h13.y3–y17 | one-cut graphs without counterterm: classification (two vertex classes, two struck-line self-energies of value 0), sum `2 e_f² F_V` | proved, `HardKernelOneCut.lean` |
| P4.h13.z11a–z19a | endpoint values of the `ctCurrent` and cut-line `ctQuark` graphs for every routing | proved, `HardKernelCt.lean` |
| P4.h13.y20–y36 | the same values for every labelling: numerator without gluons, residue rules included | proved, `HardKernelCtRelabel.lean` |
| P4.h13.y40–y57 | classification and sum of the counterterm graphs, residue [G.37.E22], order-two coefficient, `quarkKernel` | proved, `HardKernelDelta.lean`; result below |
| P4.h13 region | `evalD (T_{T}Γ)` = weight × kernel ⊗ `f⁰` | mostly proved, see `study-p4k2-kernel.md` sections 10–12 (#273, #274, #277, #280, #282) |

### Result of the δ sum [L]
- One-cut graphs: `δ = e_f² (2 F_V + 2 ct(ctCurrent) − ct(ctQuark))` ([P4.h13.y54]). The residue adds `−ct(ctQuark) e_f²` ([P4.h13.y53]).
- `pair_partonicDISOrderTwo` [P4.h13.y55]: coefficient [G.37.E35] = `e_f² (realC2Coeff + 2 F_V δ + 2 (ct(ctCurrent) − ct(ctQuark)) δ)`, for `Re ε < 0`.
- The last term is 0 near `ε = 0` by [H2.w]: the counterterms cancel on the DIS side alone. On the PDF side residue and field counterterm cancel separately (§1).
- `eventually_pair_quarkKernel` [P4.h13.y57]: minus `ρ^{−2ε} Z¹` [H.P2] this is `e_f² quarkKernel`. Test functions `φ`: continuous on `[0, 1]`, `(1 + z²)(φ(z) − φ(1))/(1 − z)`
  integrable (needed by `Z¹` alone). `Z¹` enters as the MS-bar value `expectedZ1qq`, not as `ren.Z 1`; the partonic PDF sum [G.38.E8] itself is not used.

### Plan for the δ sum (done)
0. Labellings of the counterterm graphs: numerator without gluons (residue rules `cut`, `prop` included), `struckCt`, external point; then
   [P4.h13.z11a]–[P4.h13.z19a] on the pulled-back routing, as `VertexData.disOneLoop_relabel` for the vertex.
1. Classes with a counterterm: `ctVertex_of_mem_disGraphs_two` gives the vertex; `mem_labellings_of_ctCurrent`, `mem_labellings_ctStruck` the
   labelling (`Keep` follows from the legs as in `mem_labellings_twoCut`); the legs `(q_f, left), (q̄_f, right)` exclude the `anti` graphs and
   other flavours. A gluonic counterterm has no open chain. Then the value is 0: extend [P4.h13.y12] to `ctQuark` (the residue term keeps `openChain`).
2. Sum over the four classes: `2 ct(ctCurrent f 1) e_f² − ct(ctQuark f 1) e_f²` (`nV! nH!` labellings each). With [P4.h13.y17]:
   `δ = e_f² (2 F_V + 2 ct(ctCurrent) − ct(ctQuark))`. Graphs with no or more than two cut lines have the value 0 by definition of [G.37.E33].
3. `partonicDISOrderTwo` adds the residue `−ct(ctQuark f 1) e_f²` [G.37.E22]. `FR.pair` of the sum needs integrability per graph: `isPoly_real`.
4. `quarkKernel` has no counterterm and no residue term: they cancel by [H2.w], see the result above.

### Real emission, graph by graph (coefficients of the photon weights `(a, b)` [GE.E23b], `y` = plus fraction of the quark)
| Graph (`outer m s` of [P4.h10.a.d6]) | `a` | `b` |
|---|---|---|
| `ladder` | `8(1−ε)²(1−z)/y` | `4(1−ε)(1−y)Q²/z` |
| `outer true false`, `outer false true`, each | `8(1−ε)(yz − z + ε(yz − y))/(y(z−1))` | 0 |
| `struck none` | `8(1−ε)² y/(1−z)` | 0 |

The sum of the `a` column is [G.37.R0] `8 N(1−y, z)/(y(1−z))` (`sum_metric`). No factor differs from the phase-C library.
