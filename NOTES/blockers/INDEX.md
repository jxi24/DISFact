# Blockers: index

Statements that look false, unprovable or vacuous as currently written, with the reason.
Each must be resolved (by the project lead, or by an approved redesign) before its proof is attempted.

One file per blocker (`NOTES/blockers/B<n>.md`, verbatim). Read the index, then only the file you need.
Statement that looks false, unprovable or vacuous: add a new `B<n>.md` (next free number), one line here.
Status: open | decided-work-open (lead decided, implementation open) | revisit | parked | resolved (done; archived stubs
point to `NOTES/archive/blockers-decided.md`).

ID | status | summary | file
B1 | decided-work-open | H5 `integrable` unsatisfiable at d = 4; one-loop milestone P5.1 chosen | NOTES/blockers/B1.md
B2 | resolved | main theorem at mu <= 0 (Q16: 0 < mur, 0 < muf added) | NOTES/blockers/B2.md
B3 | decided-work-open | `radialDimReg` not linear for r >= 1; good-class route (PR #28) | NOTES/blockers/B3.md
B4 | open | main theorem's meaning waits on the TODO-defs (list) | NOTES/blockers/B4.md
B5 | decided-work-open | graph-level Ward identity incomplete in QCD (Collins 11.3.2); not needed at one loop | NOTES/blockers/B5.md
B6 | open | all-order theorems P5.F / P5 unprovable: H4/H5 only for k <= 2 | NOTES/blockers/B6.md
B7 | resolved | region posets at one loop are not chains | NOTES/blockers/B7.md
B8 | resolved | `DiracTraceRules` too weak for d-dim numerator algebra | NOTES/blockers/B8.md
B9 | resolved | H2 forces all counterterms / Z^(j>=1) to vanish | NOTES/blockers/B9.md
B10 | resolved | H3 decay too weak, tree-level PDFs can diverge | NOTES/blockers/B10.md
B11 | decided-work-open | H1 does not determine graph values; option (a), no Wick rotation | NOTES/blockers/B11.md
B12 | decided-work-open | R.15 `F_eq_remainder_add_regionTerms` false as stated; restated; constants open | NOTES/blockers/B12.md
B13 | decided-work-open | junk value of `accuracyWeight` at lambda* = 0; nullness lemma, H5 unchanged | NOTES/blockers/B13.md
B14 | resolved | `DiracTraceRules` has a model only at d = 4 | NOTES/blockers/B14.md
B15 | revisit | O1: non-pinch zeros of light-front real-target integrand; contour deformation (b') | NOTES/blockers/B15.md
B16 | decided-work-open | no EM-current counterterm; F1 decided, Ward/finiteness remainder open | NOTES/blockers/B16.md
B17 | parked | i0 limit of E1 products with mixed-sign real parts; phase T | NOTES/blockers/B17.md
B18 | resolved | RG.11 approx cannot act on traced scalar integrands; S1 (GraphExpr) | NOTES/blockers/B18.md
B19 | revisit | real target: final-state singularities in target-leg integral; option (A), revisit (B) | NOTES/blockers/B19.md
B20 | decided-work-open | Q3/Q8 double-count S_eps; option (a), g0 = mu^eps Z_g g | NOTES/blockers/B20.md
B21 | decided-work-open | exact K+ = 0: transverse vertex asymptote misses a zero mode; option (b)/(A) | NOTES/blockers/B21.md
B22 | resolved | `pdfOp` fermion flow wrong on one side of the cut; option (a) done on #24 | NOTES/blockers/B22.md
B23 | resolved | K-gluon numerator sign wrong in evaluator; fix (+ sign) merged in #24 | NOTES/blockers/B23.md
B24 | decided-work-open | T_H hard kinematics: cut final quark off shell; option (a) | NOTES/blockers/B24.md
B25 | decided-work-open | H5 per sum of cuts needs one routing per forward graph; H4/H5 option (i) | NOTES/blockers/B25.md
B26 | resolved | main theorems false for i = F2 (missing x); option (b) done | NOTES/blockers/B26.md
B27 | decided-work-open | vertex agreement lemma vacuous on main; option (a): state it against the B24 on-shell hard part (#12) | NOTES/blockers/B27.md
B28 | resolved | P0.G4 / P0.G4a massless analytic core closed (issue #46) | NOTES/blockers/B28.md
B29 | decided-work-open | real interference cut has no collinear region (Q-D3); option (a), relax Q-D3 | NOTES/blockers/B29.md
B30 | decided-work-open | pdfCt branch of termEvalD (GE.15): hard-part-only value; option (a), Q1-Q3; f0_b = full order-0 PDF (#40) | NOTES/blockers/B30.md
B31 | decided-work-open | (a) cvec lowered (GE.E4); GE.E33w, GE.E33x proved (E33t transpose: lead 2026-12-07 option (a)); GE.E33aa proved; open: GE.E33ab, GE.E33ac (relabel invariance of the evaluator) | NOTES/blockers/B31.md
B32 | decided-work-open | P4.d1.2: (a), (d), (e), (g) decided; (g) = [RG.5] target has ≤1 quark-like leg per side, no ghost leg; enumeration: {T} top region with h1 whenever a region exists | NOTES/blockers/B32.md
B34 | decided (a) | GE.E33ab is false: swapping target half-edge labels reverses the independent arguments of `T.amp` | NOTES/blockers/B34.md
B35 | resolved | done (PR #84): [GE.7] PDF routing takes the cut Wilson line as a chord, oriented left; GE.E33ab still fails after B34 (a): vertex relabelling can make the cut Wilson line a tree edge and drop the plus constraint | NOTES/blockers/B35.md
B36 | superseded by B39 | `target_cut` removed (PR #84); B35's all-PDF routing requirement is impossible: a gluon PDF can have a cut eikonal bridge | NOTES/blockers/B36.md
B39 | resolved | done (PR #84): `IsPDF.wilson_reach` replaces `target_cut`; [GE.E33ab.v] bridge vanishing; A cut Wilson-line bridge survives the new `IsPDF.target_cut` requirement (B36), so B35 still fails | NOTES/blockers/B39.md
B33 | resolved | on-shell insertions: GE.14 termEval now amputates them like GE.15d (lead 2026-12-07, option (a)); R.15c.4 stays as stated | NOTES/blockers/B33.md
B38 | decided-work-open | R.15a.3 entrywise UV cancellation leaves a finite angular-normalization residual | NOTES/blockers/B38.md
B40 | decided-work-open | R.15a.3 virtual current UV subtraction has a nonintegrable l⁺ endpoint with the on-shell-only numerator | NOTES/blockers/B40.md
B37 | decided-work-open | (a2) residue sum, no arc term (lead 2026-12-14); (a) symmetric-cutoff l⁻ integral (lead 2026-12-14): arc term −πi·C is l_T-constant, not covariant (2026-12-14 check, options a1/a2/c); #85 refutes generic Hölder pairing for R.5a/R.8. P4 needs kernel estimates and coefficient matching | NOTES/blockers/B37.md. 2026-12-13: k = 2 vertex-correction l⁻ integral (GE.E29) not Lebesgue integrable (deg 2 vs n = 3), ∫ = 0: lead decision needed
B41 | decided-work-open | G.37/G.38 need massless external kinematics, pinned target legs and a distribution-valued evaluation | NOTES/blockers/B41.md
B42 | decided-work-open | Partonic values need a module dependency change and external-state numerator/cut paths beyond GE.15d | NOTES/blockers/B42.md
B44 | superseded by B144 (A) 2026-12-27 | G.38 gluon PDF graph signatures omit nonlinear field-strength endpoints in Q7 | NOTES/blockers/B44.md
B45 | decided-work-open | #97: eikonal walks can select label-dependent colour and propagator slots; same-side target leg order remains unresolved | NOTES/blockers/B45.md
B46 | decided-work-open | #97: PDF graphs can contain unrooted eikonal cycles; arbitrary H3 reweighting conflicts with target symmetry | NOTES/blockers/B46.md
B49 | decided-work-open | Antiquark Born sign from the shared open-chain cut numerator disagrees with the positive-energy ledger | NOTES/blockers/B49.md
B52 | open | Full-numerator quark real-emission and vertex checks still need graph-to-kernel proofs | NOTES/blockers/B52.md
B53 | decided-work-open | R.15a.3 pole cancellation: needs a closed form for counterterm-graph values and δ₁ = δ₂ per flavor (W.1 needs a single-flavor target); domination reduction proved (h11–h13) | NOTES/blockers/B53.md
B54 | decided-work-open | R.15a.3.p2 counterterm graphs cancel only after η → 0 under the integral; false for an irregular target amplitude (needs hT : T.CollinearScaling) | NOTES/blockers/B54.md
B55 | resolved | B41 item (1): the expansion with the full regular multiplier under the plus sign omits a finite endpoint delta | NOTES/blockers/B55.md
B58 | decided-work-open | (b) [GE.E24g] drops zero-coefficient words for every caller (lead 2026-12-09, reconfirmed 2026-12-14); zero-weight longitudinal words make the Dirac reducer discard the Feynman-gauge vertex triangle | NOTES/blockers/B58.md
B59 | resolved | B41 item (2): contracted-numerator radial scaling for the active one-loop PDF branches | NOTES/blockers/B59.md
B60 | decided-work-open | R.15c.1 false at k = 1 while [GE.15] gives target-gluon graphs d-value 0; decided (a): extend [GE.15]/[GE.E24] | NOTES/blockers/B60.md
B61 | decided-work-open | R.15c.1 / p2j: pair-projected region terms; decisions in B61.md, live progress in B61-p2j.md and B61-r15c1.md, history in NOTES/archive/B61-progress-2026-12.md | NOTES/blockers/B61.md

B62 | decided-work-open; **[R.15a.3.p2] proved at `k = 2` (2026-12-24)**, open: [R.15a.3.p3] at `k = 2` | (b) uvSub only on unapproximated term (lead 2026-12-14); R.15a.3.p3 work plan: k ≤ 1 proved (h1–h3); k = 2 vertex/self-energy pole cancellation needs uvBarInput closed forms; paper check: region-term UV poles do not pair (T₁V rapidity 1/l⁺, T₀S/T₁S at k̂²=0 give 1/η); Lebesgue l⁻ integral of degree n−1 numerators is 0 (all k = 2 terms); options (b)/(c) | NOTES/blockers/B62.md ; 2026-12-21: A6.5 d-dim check FAILS h0 at O(d−4) on vertexLeft (λ term of t₂ vs r = 0 t₁), Step (d) part 5, lead decision needed; 2026-12-21 Step 5: remainder is b − T_{0,3}b − T_{0}b + T_{0}T_{0,3}b (proved), existing h5k work uses T_{0,3}T_{0}b (not in remainder), lead decision needed; 2026-12-21 Step 5 (A) (lead): correct t₂ = T_{0}T_{0,3}b = T₁V with hardSub {0} on vertex 3, lines 3–1, 3–4, pairProj .quark 2 1 (h5zz63, h5zz64 proved); 4-d and d-dim checks PASS (no λ term); 2026-12-22 other vertex skeletons design: recommend (Q) parametrise by field flavour `vertexLeftQ a f` + one mirror copy for vertexRight and antiVertexRight (≈6–8 sessions vs 10–15 for 3 copies); 2026-12-22 KH rework: KH.0, KH.b, KH.c, KH.a(cutJac) proved, KH.d open
B63 | decided-work-open | (A) antiquark ct handbags c10–c13 (lead 2026-12-14); R.15a.3.p2h false as stated: antiquark-flow counterterm handbags (fields dual) are not excluded by hnot and have nonzero value; Lean check in NOTES/blockers/B63/ | NOTES/blockers/B63.md
B67 | **h2n, E.h2 and [R.15a.3.E] proved (2026-12-23, branch `agent-p3-k2-eh2`), with the root rule of B127 (A); last section** ; decided (B), Codex proposal approved; E.h2 option (A) draft restatement awaiting lead (2026-12-20) ; ξ≠1 LF value 0 (sqD has no iη, STOP, decision needed); h2k2 algebraic half proved (2026-12-20); r = 0 [GE.E30a] non-covariant at κ ≠ 0 (STOP, decision needed; independently confirmed 2026-12-21, no cancellation in V+S sums, recommend fix (1)) ; h2m Furry pairing numeric check passes, h2m1–h2m5, h2m10 proved; remaining h2m6–h2m9 = oddness of one labelling (2026-12-22); h2m8 (UV value odd under measure-preserving change) + radialDimReg odd proved, oddness also needs large-t limits of uvBarInput (limUnder junk), decision needed (2026-12-22); step 0: hypotheses do not give the limits, but N2 preIntegrandD = 0 (closed loop outside stage A, h2m13 proved), so N2 needs neither Furry nor limits (2026-12-22) ; h2n plan + family split proved, N2 = 0 given one post-#194 lemma `hbar` (h2n0–h2n8, 2026-12-22); E.h2 S3 STOP: 4-leg target order in GE.E11 label-dependent, hpre false (option A′ = extend B81 sort, decision needed, 2026-12-22) ; E.h2 S8 FG skeletons: F1 2/(d−2), projector split, l⁻ limits proved (h2w); η-limit hex0 carried as hypothesis; S9 FG not started (2026-12-22); ctQuark hex0 DCT step h2w19–h2w22 proved, open inputs: one-line η-scaling (flatMatD fsmul linearity) + integrability from H3 for a fixed μ (2026-12-22); η-scaling hscale proved for all four (h2w23–h2w37), hex0 left = measurability/null set of p² + integrability (2026-12-22) | R.15a.3.p2h: current-counterterm cat's ears has no cut rows and survives all eight handbag exclusions | NOTES/blockers/B67.md
B64 | open | N.U11 and N.E1 stop at four transverse slashes in the covariant-gauge vertex graph (off P5.1's path: Feynman gauge) | NOTES/blockers/B64.md
B65 | decided (n)+(c); (n)+(c) check PASS; P4.d1.2: lead decision (B) implemented, P4.d1.2 proved | B62 (b) makes RG.11.d13c and R.15c.1.h21 false as stated; consequential support-lemma and p3.h2 changes need approval; (a)+(c) check: fails (H5 via nested T₀T₁V l⁺ endpoint; (c) breaks RG.T8/T10, P4.d1.2 proof) | NOTES/blockers/B65.md
B66 | decided (A), implemented (codex-p2i) | R.15a.3.p2i first conjunct fails when a DIS relabelling reverses the target leg order; [G.29g] only exchanges identical same-side slots | NOTES/blockers/B66.md
B68 | decided (A) | P4 Born matching: the approximated handbag samples the target at x_N = 2x/(1+√(1+4x²m²/Q²)) ≠ x at finite Q (massive target, exact Q9 photon); decision (A) massless projectors in the hard part / (B) massive assembly + power bound | NOTES/blockers/B68.md
B69 | decided (A) | B68 (A): four projected current-handbag integrability helpers bound the exact Nachtmann fraction, allowing Bjorken x = 1 where H3 does not imply measurability | NOTES/blockers/B69.md
B70 | decided (A) | B68 (A) changes the projected current-counterterm hard trace; old projected pre-integrand statements keep the massive photon, cut slash and projector | NOTES/blockers/B70.md
B71 | decided (A) | The generic flat current-vertex bridge [R.15c.1.h164] uses the massive projector in momentum mode even for leading-power terms | NOTES/blockers/B71.md
R13 | work note | R.13 and R.14 PDF renormalization proofs and build checkpoint | NOTES/blockers/R13.md
B72 | decided (B) | B70 projected closed forms preserve exact target momenta for canonical routes, but arbitrary routes may carry the projected photon through the target | NOTES/blockers/B72.md
B73 | revisit (B77 C) | R.15c.1 per-term route: H3 allows nonintegrable zero-plus slices and an interior uncut-quark pole in the exact target-gluon term; both witnesses excluded by the newer H3 clauses (B77, 2026-12-25) | NOTES/blockers/B73.md
B74 | decided-work-open (A) | P4.h8: pdfChain discards all odd-degree targets at order one, and the projected DIS target gluon entry ignores its K mark | NOTES/blockers/B74.md
B75 | revisit (B77 C) | R.15c.1 summed route: the 4D target-side residue can vanish under hrem while the d-extended sum retains the pole; witness excluded by the H3 clause `spacelike` (B77, 2026-12-25) | NOTES/blockers/B75.md
B76 | decided (A), implemented | P4.h8: separated Wilson plus from the Fourier measurement and aligned the quark poles; labelled matching blocked by B80 | NOTES/blockers/B76.md
B77 | revisit (C) | R.15c.1: H3's interior Hölder bound allows the subtracted tree pole to diverge at the zero-plus boundary; re-examined 2026-12-25: only the quark zero-plus endpoint is left; R.15c.1 looks provable with a power-growth condition (2,450–4,000 lines); check R.15c.3–4 first | NOTES/blockers/B77.md
B78 | resolved (A) | Both [G.38.E63] premises and the scaleless proof use the actual Wilson plus component | NOTES/blockers/B78.md
B80 | decided-work-open (A) | P4.h8: Wilson colour ordering and single-cut coordinate changes implemented, full Ward sum open | NOTES/blockers/B80.md
B81 | decided-work-open (A) | P4.h8: shared side/species order implemented for the three-leg target, full Ward sum open | NOTES/blockers/B81.md
B82 | decided (A′), implemented | P4.h8: H3 allows one-sided support at zero gluon plus; the Wilson imaginary-regulator integral diverges logarithmically | NOTES/blockers/B82.md
B83 | decided (B), implemented (see B84) | H3.3: a bounded weight constant on every old interior margin can change the amplitude at zero gluon plus, violating B82 (A′) | NOTES/blockers/B83.md
B84 | decided (A), implemented | H3.3 (B83 B): product proof needs the amplitude decay bound on the gluon-endpoint domain; extra premise hA added | NOTES/blockers/B84.md
B91 | decided (a), lead | (was branch B85) R.15a.3.p3 h4 (ii): k = 2 Keep classification into 12 skeletons (8 V/S + cut-line SE left/right x quark/antiquark); cut-line SE graphs contribute 0 by [GE.E27b] (h6m-h6p proved) | NOTES/blockers/B91.md
B85 | decided-work-open (A) | GE.15/GE.E25: d-dim evaluator gives 0 to every ggg graph; non-tadpole k = 2 graphs exist for multi-gluon targets, R.15 vs 4-d remainder | NOTES/blockers/B85.md
B89 | decided (A) (project lead 2026-12-22), implemented | GE.E10b vs GE.E23a: 4-d covariant gauge term at ξ ≠ 1 had k^μ k^ν (B31 left-over) and no iη (B86); now k_μ k_ν/(k² ± iη), d = 4 bridge for every ξ | NOTES/blockers/B89.md
B87 | decided (option 1), implemented | [GE.E30a] r = 0 Fbar drops the κ·l_T cross term (B67); replaced by the d−2 angle average (split v ∈ ℝ² + l_ε, r = 2 pipeline) | NOTES/blockers/B87.md
B86 | decided (project lead 2026-12-21), implemented | GE.E23a: iη in the covariant gauge term of gluonTermsD (old 1/sqD gave a non-integrable real-axis pole at ξ ≠ 1) | NOTES/blockers/B86.md
B88 | decided (A′, project lead 2026-12-22), implemented | GE.E11: target-leg key sort extended from three legs to every target list with ≥ 3 legs (DIS and PDF) | NOTES/blockers/B88.md
B90 | superseded by Q-TLEG | P4.h8.s1.z7 / s2.z4: target-only insertions do not vanish (only region is {target, qqg}, B65 (c); no lightlike pair); s1/s2 need the matching class instead | NOTES/blockers/B90.md
B94 | decided-work-open (A) | P4 at k = 2 classification: PDF chain 0 for target gluons (P4 false as evaluated), cut-quark residue missing (`FiniteFor T 2` fails), `ctQuark` not in PDF chains, label-dependent hard cut (item 4: done on `lead/b94-item4-routing`), K mark ignored in GE.E26e | NOTES/blockers/B94.md
B95 | decided-work-open (A) | B94 item 2 (cut-line `−½δ₂`) without B93 (A) makes [R.15a.3.p2] and [R.15a.3] false: implement together; pole check in NOTES/design-target-legs.md. 2026-12-24 (last section): [R.15a.3.p3] looks false as stated at k = 2, ξ = 1 (poles cancel, finite rest `−½ ×` that of p2, `O(m²/Q²)`); restated with a power-suppressed `L Q` (project lead 2026-12-24), **proved** on `agent-p3-struck` | NOTES/blockers/B95.md
B93 | decided-work-open (A) | struck-line self-energy at k = 2: both virtual cuts amputated (proved), real cut's final-state 1/P² uncancelled: H5 integrable/dimReg look false for the witness; lead decision (A)/(B)/(C) | NOTES/blockers/B93.md
B92 | resolved by Q-TLEG | P4.h8.s4.h6 / P4.h8 / P4 at k = 1: the η → 0 limit of the target-only class need not exist under H3 (Hölder constant uncontrolled as the quark plus momentum → 0) | NOTES/blockers/B92.md
B99 | decided-work-open (A, 4-d side; evaluator switched, k = 2 witness open) | region term `T_{T}` of the struck line at k = 2: real cut `∼ 1/l_T⁴` at `l⁺ ∼ l_T²`, virtual cuts `0` there (`P̂⁺ = 0`); H5 integrable/dimReg false for the witness (script + Lean kernels); vertex orderings too, and their UV poles (study in §6, NOTES/design-region-variables.md: (A) passes, 4-d side only recommended); decision (A)/(B)/(C) | NOTES/blockers/B99.md
B100 | resolved for p2 (2026-12-24, branch `agent-p3-k2`): A-4d (#221) repaired case 1, p2 restated for cases 2 and 3 (project lead 2026-12-23), [R.15a.3.p2] proved; see B62, last sections | V9: `uvSub` pole of `T₀V` has the wrong sign (`p̂⁺ = 0`, any ξ), of `V` wrong at ξ ≠ 1, finite photon-projector rest (last section); V6 done up to `o(1)`. Earlier: R.15a.3.p2 V6 step (B) `hroute` on vertex skeletons: labellings shift the UV loop by the outer loop (gluon vs quark chord), so uvBarInput differs pointwise; needs UV-coefficient asymptotics + routing-change term transport; change-of-variables part proved ([v48]); lead chose option 1; (A): [v41] looks false for general graphs, use [v55]/[v57] | NOTES/blockers/B100.md
B96 | resolved (branch lead/p0b-wilson) | P0b: `scaling` / `translation` are not abstract for good f (transverse poles; annulus pieces); need span-closed regularity properties per generator | NOTES/blockers/B96.md
B98 | resolved 2026-12-25 | P0a.4 radialDimReg_eq_lebesgue: proved (one-sided limits at r+m, expansion at infinity) | NOTES/blockers/B98.md
B97 | open (missing infrastructure) | P0.M2 massless bubble for Re a ≤ 0 or Re b ≤ 0: no continuation of splitDR in the exponents / no value-level IBP; strip case proved ([P0.M2.1]); route 2: reduced to TODO IBP identities [P0.M2.5], [P0.M2.6] | NOTES/blockers/B97.md
B103 | decided (D: `ξ = 1` in E.h2n/E.h2/E, project lead 2026-12-23), N1c proof open (checked on paper + model test at `ξ = 1`, present and A-4d form; **N1e: decision needed, `∫dl⁻(A_ε − εC) ∼ ε² k_T²/(k⁻p⁻)` not integrable at `ε ≠ 0`, N1 values look like junk `0`, h2n looks false or vacuous; H5 `integrable` and `hard` fail for generic `T` at `k⁻ → 0` (N1 and p2 vertex), with or without `C`: recommend (A) + (E)**) | N1c-η (E.h2): with H3 only Hölder, the `η → 0⁺` limit of the N1 shell average can fail at `ξ ≠ 1`, and the `Cσ` bound of h2y10 fails for `α < 1/2` at any `ξ`; options A (swap limits), B (H3 `C^{1,α}`), C (`ξ = 1`, `σ^β`) | NOTES/blockers/B103.md
B102 | decided-work-open (E) | k = 2 dim-reg values: the per-term η → 0⁺ limit exists only for Re ε < 0 (PDF Wilson loop gluon, DIS T_{T,x}, massless-line cuts); real PDF graphs evaluate to 0 (routing/breakpoints); options (A)–(E), (E) recommended | NOTES/blockers/B102.md
B105 | resolved (branch lead/uvsub-first-order) | [G.35s.d8] `uvSubtraction`: asymptote coefficient `A_ε` → first-order part `A₀ + ε C` (project lead 2026-12-23; reason in B103, E.h2 branch); H5 unchanged, limitation at k = 2 | NOTES/blockers/B105.md
B104 | decided (A), work open | k = 2 DIS region terms with a real cut: `l_T` was integrated at fixed `ℓ_k⁺`, not fixed `k⁻` (outer integral diverges for Re ε ≤ 0), breakpoints at the wrong plus momentum; now `k⁻` outside, Lebesgue `l⁺`; k = 2 proofs open | NOTES/blockers/B104.md
B126 | implemented (B), PR #241 | k = 2 struck graph: region terms put cut lines on shell with the exact photon and evaluated them with the factor photon `q̂`; where `q` ran through the cut gluon the cuts did not cancel at `m ≠ 0`; now one `q̂` ([GE.E14u]) | NOTES/blockers/B126.md
B120 | decided (A), work open | P4 at k = 2: (1) partonic `F̂₂` used as coefficient without `1/z`, so the `F₂` pairing has a pole, `coeff` is 0 and P4 is false for `F₂` (rec. (A): divide the profile in `disOneLoop` by `i.weight z`); (2) for `μ_r ≠ μ_f` the PDF is not MS-bar at `μ_f` (field counterterm at `μ_r`) | NOTES/blockers/B120.md
B107 | implemented (A), PR #234 | k = 2, `T_{T}` with a target gluon on each side and three cut quark lines: 0 or not 0 depending on the labelling; `{T}` is not leading; new clause [RG.5b] in [RG.5] | NOTES/blockers/B107.md
B106 | implemented (A), PR #234 | k = 2: greedy solve loops [GE.E14g5] failed for some labellings, so the exact graph was 0 there; [GE.E14g] now falls back to the first invertible choice | NOTES/blockers/B106.md
B127 | implemented (A), branch `lead/routing-root-off-target` | the spanning-tree root [GE.7a'] could be a photon vertex with both lines at the target; the k = 2 cat's-ears vertex corrections then had no [GE.19a] entry on 19/60 of the labellings; root now prefers photon vertices with a line off the target | NOTES/blockers/B127.md
B129 | decided (B126 (B)), work open | [P4] at k = 2 is false at finite target mass for the struck-graph labellings with `q` through the gluon: the dim-reg evaluator has the same two photon momenta as B126; fixed by B126 (B) once the dim-reg cut conditions are changed too | NOTES/blockers/B129.md
B130 | resolved 2026-12-25 | [H.B1] `born_check` false at `ε = 1` (projector `1/(d−2)`): hypothesis `ε ≠ 1` added; plan | NOTES/blockers/B130.md
B131 | resolved 2026-12-25 | [GE.CZ1] false with external legs in the blob: hypothesis `Γ.g.WellFormed` added, proved | NOTES/blockers/B131.md
B132 | decided (A) 2026-12-26, implemented | H2 does not fix `Z⁽¹⁾`, so [P4] at k = 2 looks false for some valid schemes; (A) new clause in `Valid` | NOTES/blockers/B132.md
B133 | implemented (A), approved 2026-12-26 (branch `lead/kgluon-hard-momentum`) | K gluon inside the graph uses the exact momentum at its hard end; ladder terms `{T,x}`, `{T,y}` grow like `1/η`; (A) projected momentum as [GE.E24m] | NOTES/blockers/B133.md
B134 | decided (A) 2026-12-26, implemented | H3 does not control two target gluons at zero plus momentum together; (A) extend `holder_gluon` | NOTES/blockers/B134.md
B135 | open, not urgent | [P5.V]: zero charges, witness at `k⁺ = P⁺`; [R.15c.3] looks false for `P_qg = 0` | NOTES/blockers/B135.md
B136 | (A) implemented on `lead/b136-convergent-real-cuts`, exact text approved 2026-12-26 | real-emission region terms `T_{T}` at k = 2 were `0` for a density with a jump at `ξ = 1`; [GE.E29n] now uses `lebesgueDR` if the hard cut line contains `l_T`; repair `hardCut` before the gluon channel is switched on | NOTES/blockers/B136.md
B137 | (A) implemented on `claude-b137-addpair` (#287) | H5 excludes quark targets with a `γ_T` or `γ⁻` component: nested ladder term keeps the full target matrix (B65 (n)); (A) project the target pair too when disjoint | NOTES/blockers/B137.md
B138 | decided (B) 2026-12-27, not implemented | H1 `pdf_finite` for the gluon at k = 2 excludes the QCD value of `Z_gq`; (A) only `k = 0` for the gluon | NOTES/blockers/B138.md
B144 | decided (A) 2026-12-27, not implemented | the contact endpoint of B44 (a) can be replaced by a single endpoint with `ξP⁺` (Collins (7.52)): no new graph predicates; rec. (A) | NOTES/blockers/B144.md
B145 | decided (A) 2026-12-27, not implemented | H1 `pdf_finite` for the gluon at k = 2 fails with the QCD `Z` if the gluon pair has an `A⁺` component; rec. (A) H3 clause | NOTES/blockers/B145.md
B148 | decided (A) 2026-12-27, not implemented | the `ggg` and ghost rules right of the cut lack a factor −1 (derivative coupling, physical outgoing momenta); mirror graphs get the wrong sign, also in `gggLorentzD` (B85); rec. (A) fix `bosonRule` | NOTES/blockers/B148.md
B152 | decided 2026-12-27, not implemented | two loops: gluons on the Wilson line carry `g₀A₀`, so `pdfBare` needs a counterterm `δ_W` at `eikonalG` vertices from `g³` on; separate colour evaluator for `gggg` | NOTES/blockers/B152.md
<<<<<<< HEAD
<<<<<<< HEAD
||||||| merged common ancestors
<<<<<<<<< Temporary merge branch 1
B161 | Lead decision (2026-12-28): option (A), constants uniform in the leg margins, may depend on the margin of the total plus fraction; not implemented | H3 does not give the η → 0 limit of two target K gluons: on the pole line `l₂⁺ = 0` the quark leg reaches 0 and the bound of `holder_gluon` is free there; rec. (A) size bound without gluon growth + power bound on the Hölder constant | NOTES/blockers/B161.md
B162 | open, decision needed (with B161) | two gluons at small plus momentum: one minus component is not bounded by the leg virtualities, so the pole limit fails also with B161 (A); rec. (A) weight factor `(1 + \|k⁻\|P⁺/m²)^{−(1+β)}` for the gluon legs of the clause | NOTES/blockers/B162.md
||||||||| f747909
=========
=======
>>>>>>> origin/claude-h3-twopole
B165 | Lead decision (2026-12-28): option (A), modified; implemented in PR #306 | the clause of B161 (A) does not bound the minus integrals of two target gluons; `gluon_zero` (1) gets decay in the gluon `l⁻` (`ρ > 1`) and in the total momentum `K` (not `β > 1/2`) | NOTES/blockers/B165.md
||||||| 841574e
=======
B161 | Lead decision (2026-12-28): option (A), constants uniform in the leg margins, may depend on the margin of the total plus fraction; not implemented | H3 does not give the η → 0 limit of two target K gluons: on the pole line `l₂⁺ = 0` the quark leg reaches 0 and the bound of `holder_gluon` is free there; rec. (A) size bound without gluon growth + power bound on the Hölder constant | NOTES/blockers/B161.md
B162 | decided with B165, 2026-12-28, see #306 (H3 clause) | two gluons at small plus momentum: one minus component is not bounded by the leg virtualities, so the pole limit fails also with B161 (A); rec. (A) weight factor `(1 + \|k⁻\|P⁺/m²)^{−(1+β)}` for the gluon legs of the clause | NOTES/blockers/B162.md
>>>>>>> origin/claude-p4k2-wilson2
B170 | open, paper study (G01 of #307), off P5.1's path | coefficient recursion [A.1e] subtracts the lower-order coefficient at `ε = 0`; at `a_s²` this loses `O(ε)` × pole | NOTES/blockers/B170.md
<<<<<<< HEAD
||||||| merged common ancestors
>>>>>>>>> Temporary merge branch 2
=======
||||||| f747909
B161 | Lead decision (2026-12-28): option (A), constants uniform in the leg margins, may depend on the margin of the total plus fraction; not implemented | H3 does not give the η → 0 limit of two target K gluons: on the pole line `l₂⁺ = 0` the quark leg reaches 0 and the bound of `holder_gluon` is free there; rec. (A) size bound without gluon growth + power bound on the Hölder constant | NOTES/blockers/B161.md
B162 | open, decision needed (with B161) | two gluons at small plus momentum: one minus component is not bounded by the leg virtualities, so the pole limit fails also with B161 (A); rec. (A) weight factor `(1 + \|k⁻\|P⁺/m²)^{−(1+β)}` for the gluon legs of the clause | NOTES/blockers/B162.md
>>>>>>> origin/claude-h3-twopole
