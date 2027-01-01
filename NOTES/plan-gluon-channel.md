# Plan: gluon channel at one loop (k = 2) — 2026-12-27

Combines `study-gluon-code.md` (definitions), `study-gluon-physics.md` (formulas, end-to-end numerics), `study-gluon-pointwise.md` (H5 bounds). Paper and numerics only; nothing is proved in Lean.
Marks: [N] numerics rerun or checked by the lead, [n] numerics by an agent only, [P] paper.

**Order-two gluon PDF (B138 (B)): `design-gluon-pdf.md`.** It extends D1 and D3 and replaces `gluonOpPre` of g3.

## Result
1. The gluon channel factorizes at one loop for the sum of the fusion graphs and an arbitrary target tensor `M^{μν}`; poles cancel for two targets, the rest falls about like `1/Q²`. [N]
2. With `M^{+ν} = 0` and the corrected approximator (D2), every H5 bound tested holds graph by graph and pointwise. [n]
3. As the code stands the channel is 0 by scope, and H5 then excludes targets with a nonzero fusion remainder. The present theorem covers the quark channel only.
4. The control test found a problem of the **quark** theorem: B137. The audit found another: B138.

## Issues that would have stopped the proofs
| # | Issue | Fix | Decision |
|---|---|---|---|
| 1 | quark ladder: nested term has the full target matrix; H5 excludes most targets | B137 (A) | D0a |
| 2 | H1 excludes the QCD `Z_gq` | B138 (A) | D0b |
| 3 | single fusion graphs grow like `Q²/m²` if `M^{+ν} ≠ 0`; two regions and a field-strength projection would be needed [N] | target clause `gluon_pair_plus` | D1 |
| 4 | gluon projection: wrong sign, averaged, not applied in the nested term [n, P] | D2 | D2 |
| 5 | `Z_qg` free in H2, so `coeff ren 1 i .gluon` may be a default 0 | clause `Z_one_qg` | D3 |
| 6 | convention of the gluon pair not written down | D4 | D4 |
| 7 | `hardCut` takes the collinear quark in 37 of 60 ladder labellings | quark lines at photon vertices first in [GE.7b7] | agent |
| 8 | `k² → 0` allowed by H3; logarithmic divergence unless `k·M·k → 0` | later; the present witness has `k² → 0`, so a gap clause needs a new witness | D5 |

Wrong region terms give no Lean error: H5 is a hypothesis and only becomes false. So each definition below is compared with the scripts before proofs start.

## Decisions
- **D0a**: B137 (A), decided 2026-12-27. **D0b**: B138, decided 2026-12-27: option (B), evaluate the order-two gluon PDF (the plan proposed (A)). D1 (A), D3 (A: all four entries, with the switch) and E1, E3 of `design-gluon-pdf.md` decided 2026-12-27, see its section 7. D2 approved 2026-12-28 ([derivation](proposal-gluon-projection.md)). D4 approved by the project lead on 2027-01-01. D5 remains unconfirmed.
- **D1. H3:** a target with gluon legs only has no `A⁺` component. General targets later as a corollary: `Σ_graphs H·M = Σ_graphs H·M̃` exactly (Ward identity of the quark loop, checked to 1.5e−14).
  The rejected option is H5 for the sum of the four graphs, with two more regions.
- **D2. Approximator** (changes Q-I5, nested rule per B137 (A)). For a gluon pair with common momentum k and K = k⁺ = ξP⁺ > 0 use `T_T[H_{μν}(k) M^{μν}(k)] = + Σ_{i,j∈{1,2}} H_{ij}(k̂) M̃^{ij}(K,k⁻,k_T)`, where `M̃^{ij} = M^{ij} − (k^i M^{+j} + k^j M^{i+})/K + k^i k^j M^{++}/K²`. Use the physical transverse momentum on the target side even when the hard momentum k̂ is collinear. The phase-space integral supplies the polarization average. Insert no additional `1/(d−2)`.
- **D3. H2:** `Z_1(q,g) = −(S_ε/ε)·2T_F(z² + (1−z)²)` for each quark and antiquark, together with the approved `Z_one` (#257).
- **D4. Pair convention:** `M^{μν}_{ab}(k) = ∫d⁴z e^{ik·z}⟨P|A^ν_b(0)A^μ_a(z)|P⟩`, full propagators, contravariant. The normalization factor is 1. The first Lorentz index belongs to the left slot and the second to the right slot.
- **D5. `k² → 0`:** leave H3; one sentence in the paper. Revisit with the witness.

## Definitions to write (exact formulas: code study sections 1–4, pointwise study section 4)
1. `fusionChain`: closed quark line through both photons, left operator, `A` attachments; used where all open chains are `none`. New branch in [GE.15], old branches unchanged.
2. `pairFactor` gluon clause and `approxTerm` gluon clause (D2).
3. `pdfFusPre` (quark operator, gluon pair) and `gluonOpPre` (gluon operator, order 0): `f⁰_g(ξ) = ∫d⁴k/(2π)⁴ δ(k⁺ − ξP⁺) k⁺ Σ_j M̃^{jj} (equal to k⁺ Σ_j M^{jj} under D1)`.
4. Clauses D1 in `CollinearScaling` (not in the base), D3 in `Valid`.

## Work packages
Lines are estimates without a prototype. The two studies counted different scopes (about 3,500 for the new mathematics, about 6,000 with repairs); use 6,000.

| ID | Content | Lines | Needs |
|---|---|---|---|
| g0 | script that evaluates the **exact definitions** of the list above, written from the Lean text, against `gluon_fusion_lib.py` and [G.37.G9] | script | D1–D4 |
| g1 | routing change, ten files | 100 | – |
| g2 | `fusionChain` and pre-integrand, unused names | 650 | g0 |
| g3 | `pdfFusPre`, `gluonOpPre`, unused names | 400 | g0 |
| g4 | relabelling invariance of the new branches (cyclic trace) | 700 | g2, g3 |
| g5 | hypotheses D1, D3; witnesses | 180 | D1, D3 |
| g6 | switch on; repair the 18 + 4 files that use "no chain ⇒ 0", the class sum, `pdfBare_zero_gluon` | 500 | g2–g5, quark [P4] at k = 2; **alone** |
| g7 | `{T}` = kernel ⊗ `f⁰_g`: traces, tensor average, Beta integrals, `Re ε < 0`, continuation (G2.k1–G2.h4) | 1500 | g2 |
| g8 | `{T,x,y}` = Born ⊗ quark PDF ladder; other PDF graphs 0; nested term 0 (G2.q1–q3) | 850 | g2, g3 |
| g9 | `f⁰_g` formula and integrability; `conv` form (G2.g1, G2.g2) | 400 | g3 |
| g10 | limit `ε → 0` with `Z_qg`, bound on `[x,1]`; gluon part of [P4] (G2.m1, G2.m2) | 650 | g5, g7–g9 |

**Parallel:** g1, g2, g3 together (g1 touches other files); then g4, g7, g8, g9. Critical path g0 → g2 → g4 → g6 → [P4].
**Before switching on:** finish the quark `k = 2` case. The class sum gains two terms at g6, and the quark terms keep their proofs.

## Prototype order inside the packages (cheapest falsification first)
1. g0. 2. G2.t1 (two traces) against the table in the physics study, section 4. 3. G2.g1 on a Gaussian pair (sign and factor of `f⁰_g`).
4. Sign of `{T}` against [G.37.G9]. 5. Termwise integrability of `{T}` for `Re ε < 0`. Only then the long proofs g4, g7, g8.

## Not checked
- H5 `dimReg` for gluon graphs; the `k` integral of the pointwise bounds (three fixed `k`, one `x`).
- That `disOneLoop … .gluon` equals the kernel of the physics study.
- `limCont` returns 0 if there is no continuation: g7 must prove that it exists (as for quarks).
- Order-two gluon PDF, `Z_gq`, `Z_gg`: outside the one-loop theorem (B138).
