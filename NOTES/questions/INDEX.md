# Questions: index

One file per question (`NOTES/questions/<ID>.md`, verbatim). Section headings and the section notes are in
`NOTES/questions/sections.md`. Each question names the Lean declarations it affects. Nothing marked "pending" is frozen.
New question: add `NOTES/questions/<ID>.md` and one line here. Settled-and-archived items: `NOTES/archive/questions-decided.md`.
Status: open (no decision; beyond one loop or provisional) | decided (no further work) | decided-work-open (decided,
implementation open) | revisit | parked.

ID | status | summary | file
Q0 | decided | real or complex dimension: complex d | NOTES/questions/Q0.md
Q1 | decided | metric (+,-,-,-), light-cone coordinates, target along +z | NOTES/questions/Q1.md
Q2 | decided | Dirac algebra in d dims | NOTES/questions/Q2.md
Q3 | decided | meaning of "order n" (amended by B20: g0 = mu^eps Z_g g) | NOTES/questions/Q3.md
Q4 | decided | Feynman-rule factors; FeynRules SM source | NOTES/questions/Q4.md
Q5 | decided | gauge: Feynman gauge first, then general xi | NOTES/questions/Q5.md
Q6 | decided | cut species: keep ghost/antighost cuts | NOTES/questions/Q6.md
Q7 | decided | Wilson-line rules | NOTES/questions/Q7.md
Q8 | decided | MS-bar factor: follow Collins | NOTES/questions/Q8.md
Q9 | decided | DIS frame and projectors | NOTES/questions/Q9.md
Q15 | decided | coefficient-function space c delta(1-z) + [g]_+ + h | NOTES/questions/Q15.md
Q16 | decided | main theorem shape (0 < mur, 0 < muf) | NOTES/questions/Q16.md
Q17 | decided | target amplitude indices | NOTES/questions/Q17.md
Q10 | open | level at which H4/H5 live (all orders); one loop settled | NOTES/questions/Q10.md
Q11 | open | H3 provisional for one loop (support + decay; no boost) | NOTES/questions/Q11.md
Q12 | open | region order provisional: R <= R' iff A(R') in A(R) | NOTES/questions/Q12.md
Q13 | open | approximators T_c provisional (one loop) | NOTES/questions/Q13.md
Q14 | open | H5 clauses provisional: pointwise accuracy bounds | NOTES/questions/Q14.md
Q18 | open | K gluons in QCD (B5), Collins 11.3.2, non-abelian remainder | NOTES/questions/Q18.md
Q-G3 | decided | k^- of target-leg loops with no delta+: Lebesgue integral in disIntegrand | NOTES/questions/Q-G3.md
Q-G4 | decided | T.amp includes its leg propagators | NOTES/questions/Q-G4.md
Q-G5 | decided | overall normalization of graph values | NOTES/questions/Q-G5.md
Q-G6 | decided | evalD d-dim numerators: CDR at the word level | NOTES/questions/Q-G6.md
Q-G7 | decided | crossed Lorentz contractions in evalD: un-crossed in word layer | NOTES/questions/Q-G7.md
Q-M1 | decided | EM-current renormalization (B16): F1 | NOTES/questions/Q-M1.md
Q-M2 | decided | integrand-level UV subtraction in G.35 (B12.2) | NOTES/questions/Q-M2.md
Q-M3 | decided | Dirac algebra of G.35 subtraction terms: d-dimensional | NOTES/questions/Q-M3.md
Q-B15 | revisit | non-pinch ring zeros, timelike target legs: contour deformation (b') | NOTES/questions/Q-B15.md
Q-N1 | decided | counterterm coefficients right of the cut | NOTES/questions/Q-N1.md
Q-N2 | decided | UFO source: MadGraph5_aMC@NLO v3.6.0 | NOTES/questions/Q-N2.md
Q-N3 | decided | ghost propagator i delta^{ab}/(p^2 + i0) | NOTES/questions/Q-N3.md
Q-B19 | revisit | real-target final-state singularity: option (A), H3 Holder clause; revisit (B) | NOTES/questions/Q-B19.md
Q-H3-decay | decided | H3 condition 4, the decay variable: option (b) | NOTES/questions/Q-H3-decay.md
Q-H3-colour | decided-work-open | H3: target is a colour singlet; implementation after SU(3) model layer | NOTES/questions/Q-H3-colour.md
Q-UFO | decided | UFO vertex orientation: all-outgoing, verified | NOTES/questions/Q-UFO.md
Q-G29 | decided | orientation and normalization of T.amp | NOTES/questions/Q-G29.md
Q-G8 | decided | antiquark PDF operator rule, antiquark-left orientation of T.amp | NOTES/questions/Q-G8.md
Q-G9 | decided | split of hard-loop transverse integral for k_T != 0 blob legs: r = 2 | NOTES/questions/Q-G9.md
Q-I1 | decided | representation approximators act on: S1 (GraphExpr) | NOTES/questions/Q-I1.md
Q-I2 | decided | d-dim integrand and dim-reg functional: G's evalD | NOTES/questions/Q-I2.md
Q-I3 | decided | momentum routing and k- residue in RG.12: G owns MomentumRouting | NOTES/questions/Q-I3.md
Q-I4 | decided | spinor projector of quark entering H: trace (Fierz) form | NOTES/questions/Q-I4.md
Q-I5 | decided-work-open | physically polarized gluon entering H: transverse | NOTES/questions/Q-I5.md
Q-I6 | decided | routing of q (amended 2026-12-04); done: [GE.7v] `routing_qAvoids` | NOTES/questions/Q-I6.md
Q-I7 | decided | k- in region scale: on-shell k- | NOTES/questions/Q-I7.md
Q-I8 | decided | several gluons entering H on a side with no quark | NOTES/questions/Q-I8.md
Q-H1-order | decided | order bound on H1 finiteness | NOTES/questions/Q-H1-order.md
Q-H3-witness | decided | witness target for joint non-vacuity [P5.V] | NOTES/questions/Q-H3-witness.md
Q-P5V-F0 | decided | nontrivial conclusion in [P5.V] accepted | NOTES/questions/Q-P5V-F0.md
Q-H1-just | decided | justification of H1 finiteness: keep as hypothesis | NOTES/questions/Q-H1-just.md
Q-H1 | decided | Feynman rules of counterterm vertices ctQuark, ctCurrent | NOTES/questions/Q-H1.md
Q-H2 | decided | gauge dependence of [G.34a] | NOTES/questions/Q-H2.md
Q-H3 | decided | sign/normalization of P0 in check Z1 = P0/eps (not the H3 entries) | NOTES/questions/Q-H3.md
Q-H2d5 | decided | convention for H2.d5 couplingPow: keep ρ^{−2ε}, S_ε as Q8, one-loop values now | NOTES/questions/Q-H2d5.md
Q-B60-4q | decided-work-open | d-dim photon contraction across two open quark chains: (b) 4-d photon index across chains (lead 2026-12-09) | NOTES/questions/Q-B60-4q.md
Q-B61-ends | decided-work-open | pair projection names the A ends: approxTerm [RG.11.d8] passes A ends (lead 2026-12-09) | NOTES/questions/Q-B61-ends.md
Q-B61-antiq | decided | antiquark-target pair projection: [GE.E10c] uses the fermion-flow orientation (lead 2026-12-11; implemented agent-antiq-flow, PR pending) | NOTES/questions/Q-B61-antiq.md
Q-A1 | decided | A.1 coeff: meaning of ε → 0 for CoeffFn (distributional by choice vs componentwise + CoeffFn.mconv), partonic sums n ≥ 2, scales | NOTES/questions/Q-A1.md
Q-H2d5-off | decided | H2.d5 Z − 1 coefficients, QQG at flavor zero for nf > 0, ghost vertex for nf = 0 | NOTES/questions/Q-H2d5-off.md
Q-FLOW | decided | order of Dirac/colour products along fermion lines: always follow the line backwards along the fermion direction (row = ψ̄ end); Wilson lines by colour flow; audit all evaluators (lead 2026-12-17) | NOTES/questions/Q-FLOW.md
Q-PDF-self | superseded by Q-TLEG | PDF graphs with a ggg/ghost vertex entirely on the target: keep scope-based 0; settle IsPDF exclusion before extending PDF chains [GE.E32] (B85) | NOTES/questions/Q-PDF-self.md
Q-TLEG | decided | corrections on one target leg are part of T.amp = Collins's B (full leg propagators, no rungs); excluded from IsDIS and IsPDF | NOTES/questions/Q-TLEG.md
Q-TIMELIKE | decided (A) | timelike target legs make the k = 2 ladder diverge like `1/η`; new H3 clause: total momentum leaving `T` on the left has square ≤ 0 (lead 2026-12-24; branch claude-h3-spacelike) | NOTES/questions/Q-TIMELIKE.md
Q-IDFERM | decided (a), implemented | identical target quark legs: [GE.E11] target factor gets (−1)^(crossings of the open quark chains in slot order); +1 for one chain (project lead 2026-12-25) | NOTES/questions/Q-IDFERM.md
Q-CUTSIGN | decided (a) | implemented in [GE.E12b] (project lead 2026-12-25): a quark line that crosses the cut and returns (open chain, or closed loop with ≥ 4 cut lines) misses a −1 per return in every evaluator | NOTES/questions/Q-CUTSIGN.md
Q-H3-LARGEX | decided | H3 `decay` at large x (split at a margin from `ξ = 1`) and at small `k⁺` (`η > 1/2`): text approved and implemented (#374; lead 2026-12-29) | NOTES/questions/Q-H3-LARGEX.md
Q-GENERIC | decided | theorem for a class of targets (#387): `MinusExpandable` and `EdgeRegular` as a separate assumption, H3 unchanged (lead 2026-12-30) | NOTES/questions/Q-GENERIC.md
