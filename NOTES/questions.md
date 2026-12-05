# Open physics and convention questions

Each question names the Lean declarations it affects. Nothing marked "pending" is frozen.

## Conventions (project lead)

- **Q0 — Real or complex dimension. DECIDED (project lead, 2026-12-02): complex.** Keep `d : ℂ`
  and the limits `𝓝[≠] (0 : ℂ)` in `F`, `pdf`, `MSbarScheme.Valid`. Under H1 the regulated sums are
  meromorphic in ε, so the real and complex limits exist together and agree; real d is a special
  case.
- **Q1 — Metric and light-cone coordinates. DECIDED (project lead, 2026-12-02).** (+,−,−,−);
  `v^± = (v⁰ ± v³)/√2`, `p·q = p⁺q⁻ + p⁻q⁺ − p_T·q_T`; target along +z (P⁺ large, P_T = 0);
  PDF Wilson line along `n = (0, 1, 0_T)` so `n·k = k⁺`. The DIS frame (q⁺, q⁻) is left to Q9.
  (`Mink.dot`, `LC.ofMink`, `LC.dot`, `TargetSubgraph.P`, `wilsonDir`)
- **Q2 — Dirac algebra in d dims. DECIDED (project lead, 2026-12-02).** `{γ^μ,γ^ν} = 2g^{μν}`,
  `g^μ_μ = γ^μγ_μ = d`, `tr 1 = 4` for all d, cyclic trace, odd traces vanish, no γ₅ (unpolarized,
  photon exchange only). (`DiracTraceRules`)
- **Q3 — Meaning of "order n". DECIDED (project lead, 2026-12-02).** Order n is the coefficient of
  `a_s(μ_r)^n` with `a_s = α_s/(4π)`. Bare coupling `g₀ = μ^ε Z_g(a_s(μ), ε) g(μ)` (**amended 2026-12-03, B20 (a)**; was
  `g₀ = μ^ε S_ε^{−1/2} Z_g g`, which with the `S_ε^j` × pole counterterms of Q8 counted `S_ε` twice). Conversions: `docs/paper-notes/scheme-conversion.md`.
- **Q4 — Feynman-rule factors. DECIDED (project lead, 2026-12-02).** Source: the FeynRules SM
  model `~/.Wolfram/Applications/feynrules-new/Models/SM/SM.fr` (v1.4.7; identical to the copy in
  `feynrules-current`) and its UFO `SM_NLO/`, tree-level QCD + photon vertices only, all quark
  masses zero. Conventions: `D_μ = ∂_μ − i g_s T^a G^a_μ`, `g_s = 2√(π α_s)`; qq̄g `+i g_s γ^μ T^a`;
  qq̄γ `+i e Q_q γ^μ`; ggg `−g_s f^{abc}`·VVV2; gggg `i g_s²`·(f f metric); ghost `−g_s f^{abc}`·UUV1
  (`L_gh = −c̄ ∂^μ D_μ c`); quark propagator `i(p̸+m)/(p²−m²)`.
  * The UFO NLO counterterms (`CT_couplings.py`: R2, on-shell b/t masses) are NOT used; QCD
    counterterms come from H2 (MS-bar).
  * Wilson line sign matched to the Lagrangian: `W = P exp(+i g_s ∫ n·A^a T^a)`; eikonal rules
    derived from it (Q7) and checked against the one-gluon Ward identity.
  * Standard additions: `+i0` in every denominator; `∫ d^dk/(2π)^d` per loop; −1 per closed
    fermion loop; symmetry factors; cut lines `2π δ⁺(k²)` with `−g^{μν}` polarization sum;
    complex-conjugate rules right of the cut.
- **Q5 — Gauge. DECIDED (project lead, 2026-12-02): Feynman gauge first, then general ξ.**
  `QCDTheory.gaugeParam` stays a field. Milestone theorem `dis_factorization_feynmanGauge` [P5.F]
  = `dis_factorization` + `th.gaugeParam = 1`; the general theorem is the final target. Gluon
  propagator `−i[g^{μν} − (1−ξ)k^μk^ν/k²]/(k²+i0)` (FeynRules UFO `V2` at ξ = 1). Unitary gauge
  (ξ → ∞) is undefined for massless gluons; FeynRules' `FeynmanGauge = False` only affects W/Z.
  Light-cone gauge stays a separate blueprint question.
- **Q6 — Cut species. DECIDED (project lead, 2026-12-02): keep ghost/antighost cuts** with the
  `−g^{μν}` polarization sum, for DIS and PDF graphs (`CutGraph.cutSpeciesOK`). Follow-up after the
  first proof: a variant with the physical polarization sum (reference vector `n̄`) and no ghost
  cuts, plus a lemma that the two cut-graph totals agree.
- **Q7 — Wilson-line rules. DECIDED (project lead, 2026-12-02).** Derived from
  `D_μ = ∂_μ − i g_s T^a A^a_μ` (Q4): `W(y,x) = P exp(+i g_s ∫_x^y dz·A^a T^a)`.
  * Future-pointing lines (to +∞ along `n = (0,1,0_T)`).
  * Left of cut: eikonal vertex `+i g_s T^a n^μ`, propagator `i/(n·p + i0)` (p flows along the line
    toward ∞). Right of cut: vertex `−i g_s T^a n^μ`, propagator `−i/(n·p − i0)`.
  * `+i0` kept as the limit δ → 0⁺ of `n·p + iδ` (`eikonalDenom`).
  * Operator normalization (Collins): quark `∫ dw⁻/(2π) e^{−iξP⁺w⁻} ⟨P|ψ̄(w) (γ⁺/2) W ψ(0)|P⟩`;
    antiquark by charge conjugation; gluon `Σ_j ∫ dw⁻/(2π ξP⁺) e^{−iξP⁺w⁻} ⟨P|G^{+j}(w) W_adj
    G^{+j}(0)|P⟩` (j over the d−2 transverse directions). Tree level: `f^{(0)}_{a/b} = δ_ab δ(1−ξ)`.
  * Scheme: CDR MS-bar; partonic gluon targets are averaged over d−2 = 2(1−ε) polarizations
    (quarks over 2 spins); colors averaged over N_c / N_c²−1.
- **Q8 — MS-bar factor. DECIDED (project lead, 2026-12-02): follow Collins.**
  `S_ε = (4π)^ε/Γ(1−ε)`; an order-j counterterm (and `Z^{(j)}`) is `S_ε^j` × pure pole.
  The `(4π e^{−γ_E})^ε` convention gives identical renormalized results at ε = 0 to all orders
  (ratio is 1 + O(ε²), equivalent to an ε-dependent scale shift that vanishes at ε = 0); see
  `docs/paper-notes/scheme-conversion.md`. (`msbarFactor`, `MSbarScheme.Valid`)
- **Q9 — DIS frame and projectors. DECIDED (project lead, 2026-12-02).**
  * Exact kinematics, q_T = 0: `P = (P⁺, m²/2P⁺, 0_T)`, `q⁺ = −x_N P⁺`, `q⁻ = Q²/(2 x_N P⁺)`,
    `x_N = 2x/(1 + √(1 + 4x²m²/Q²))` (Nachtmann), so `q² = −Q²`, `P·q = Q²/2x` exactly.
  * Standard hadronic tensor (Collins): `W^{μν} = (1/4π) ∫ d⁴z e^{iq·z} ⟨P|j^μ(z) j^ν(0)|P⟩`
    (spin-averaged), `W^{μν} = (−g^{μν} + q^μq^ν/q²) F₁ + (P^μ − q^μ P·q/q²)(P^ν − q^ν P·q/q²) F₂/(P·q)`;
    LO `F₂ = x Σ e_q² (f_q + f_q̄)`, `F₁ = F₂/2x`.
  * d-dimensional projectors (inverse of the decomposition in d = 4 − 2ε, built from `−g_{μν}` and
    `P_μP_ν`).
  (`disGraphValue`, `approx`)
- **Q15 — Coefficient-function space. DECIDED (project lead, 2026-12-02).** `c δ(1−z) + [g]₊ + h`
  suffices at all known orders (δ, `[log^k(1−z)/(1−z)]₊`, regular functions incl. 1/z in h; no δ′).
  Added `CoeffFn.Regular` [R.5a] (g integrable on (0,1−δ], (1−z)g integrable on (0,1], h integrable
  on [δ,1]) and the conjunct `∀ j i a rr rf, (C j i a rr rf).Regular` in the conclusion of
  `dis_factorization` and `dis_factorization_feynmanGauge` (strengthening). Proof obligation:
  `coeff_regular` [A.3].
- **Q16 — Main theorem shape. DECIDED (project lead, 2026-12-02).**
  (i) Separate scales: `F ren T n i x Q μr` is the coefficient of `α_s(μ_r)^n`; the PDF
      `pdf ren T m a μf μr` is renormalized at the factorization scale `μ_f` and expanded in
      `α_s(μ_r)`, so the factorized sum is a Cauchy product in one coupling.
  (ii) Hypotheses `0 < μr` and `0 < μf` added (resolves B2).
  (iii) `th : QCDTheory` stays a parameter.
  (iv) `C j i a (μr/Q) (μf/Q)`, type `ℕ → StructFn → Parton → ℝ → ℝ → CoeffFn`.
  Option (A): H2 states `Z^{(j)}` as MS-bar pure poles in its own coupling `α_s(μ_f)`;
  `pdfRenEps` re-expands in `α_s(μ_r)` with the new TODO-def `couplingPow` (from `Z_g` in `ct`).
  Reference for that expansion: appendix of https://d.lib.msu.edu/etd/6889 (project lead's thesis).
- **Q17 — Target amplitude indices. DECIDED (project lead, 2026-12-02).** Index types depend on
  the leg's species (`FieldKind.spinIdx`, `FieldKind.colorIdx`): quark/antiquark `Fin 4` Dirac,
  `Fin 3` color; gluon `Fin 4` Lorentz, `Fin 8` color; ghost `Unit`, `Fin 8`; eikonal `Unit`, `Unit`.
  Gauge group SU(3) now, generalize to SU(N_c) later. Four-dimensional indices now; revisit with
  Q10/B1. (`TargetSubgraph.amp`)

## For D. Soper (statement freeze)

*Timing (project lead, 2026-12-04):* the list goes to D. Soper once P5.1 is proved. Every open
question here is beyond one loop; none blocks P5.1 or P5.V. Do not name him in any text until he
agrees (paper decision D13).

- **Q10 — At what level do H4/H5 live (all orders)?** One loop is settled (mixed formulation,
  milestone P5.1; B1). Collins (§10.1.4) puts the PDF renormalization inside the approximator, so
  region terms and the remainder are renormalized dim-reg objects, and power counting is done near
  ε = 0. How should region-local bounds (on neighborhoods `U_R`) be stated for renormalized dim-reg
  quantities beyond one loop: integrand-level UV subtraction (BPHZ-style forests, Collins §9.5
  generalized) or bounds at ε ≠ 0 uniform as ε → 0 (option (a))?
- **Q11 — H3. PROVISIONAL for one loop (project lead, 2026-12-02).** Keep support + decay; no boost
  covariance (decay variable `|k⁻|P⁺ + k_T²` is boost invariant, P⁺ fixed as Q → ∞); no
  k⁻-analyticity (no contour deformation at one loop). For Soper: needed at higher orders?
  **Update (project lead, 2026-12-02, B10):** H3 also requires momentum conservation across the
  cut and `|k⁺| ≤ P⁺` for every leg (`leg_support`, `conservation`), both from momentum conservation
  in the hadron's infinite-momentum frame. Decay is faster than any power (decision 2026-12-02, with
  pp in mind). For Soper: is that acceptable, given that perturbative power-law tails at large k_T
  are then assigned to the graphs outside the blob?
  **Refresh (2026-12-04), for the version sent to Soper.** H3 has since changed:
  - decay is in the leg virtuality and `k_T`, `(1 + (|k²| + k_T²)/m²)^{−N}` for every `N`, with an
    integrable growth `|k⁺/P⁺|^{η−1}` at small `k⁺` (Q-H3-decay, option (b));
  - a Hölder clause in the collinear distance, for the final-state singularity inside the
    target-leg integral (B19, option (A); Collins's locally averaged form (B) deferred);
  - colour-singlet: invariance under global SU(3) (Q-H3-colour);
  - target legs stay real and need no `k⁻`-analyticity, but **internal** loops are contour-deformed
    around non-pinch ring zeros at one loop when a target leg is timelike (B15, option (b′)). So
    "no contour deformation at one loop" above is out of date.
  Questions for Soper: are these the right conditions beyond one loop, and is the `k⁺ → 0` growth
  acceptable?
- **Q12 — Region order. PROVISIONAL (one loop): confirmed** `R ≤ R'` iff `A(R') ⊆ A(R)`;
  collinear < hard (Collins §10.1.3–4).
- **Q13 — Approximators. PROVISIONAL (one loop).** `T_c`: project momenta entering H onto k⁺,
  `γ⁺γ⁻/4` spinor projection, one-gluon K-gluon form `g^{μν} → k^μ n^ν/(k·n)`. `T_H`: massless,
  on-shell target partons. Neighborhoods `U_R(κ)` replaced by a single scale
  `λ = √(|k⁻|P⁺ + k_T²)` of the collinear loop line (`regionScale`). For Soper: multi-scale version.
  **Refresh (2026-12-04).** The single scale is superseded by the multi-scale form (Q-D4 / Q-RG17,
  B7): one scale `λ_R(ℓ)` per region ([RG.12] `regionScale`), and the collinear scale `λ*(ℓ)` is the
  minimum over the regions that are not maximal ([RG.12a] `collinearScale`). Region-term hard parts
  are UV-renormalized by the MS-bar counterterm in dim reg (B21 (b)), not by `T_H` of a 4-d
  subtraction. For Soper: nested chains and overlapping regions beyond one loop.
- **Q14 — H5 clauses. PROVISIONAL (one loop).** Replaced by pointwise accuracy bounds (a.e., large Q)
  relative to an envelope E: collinear `|(1−T_c)Γ|, |T_H(1−T_c)Γ| ≤ C(λ/Q)^a E`; hard
  `|(1−T_H)(Γ − C_cΓ)| ≤ C(m/λ)^b E`; H4 = `∫ min((λ/Q)^a,(m/λ)^b) E` power suppressed. The earlier
  neighborhood draft was false at one loop (log(Q/m) from `κm ≲ λ ≲ Q/κ`). For Soper: all-order
  form (nested chains, overlapping regions).
- **Q18 — K gluons in QCD (B5).** Collins §11.3.2: the graph-level Ward-identity extraction of K
  gluons leaves a non-zero leading-power remainder in the non-abelian case (Collins–Rogers 2008);
  his QCD proof uses BRST invariance of off-shell Green functions instead. For the all-order
  theorem, which route should be formalized: Collins's BRST argument (needs the operator
  classification for non-local operators), the Labastida–Sterman diagrammatic route (§11.9), or
  another?

## Decided 2026-12-02 (from the wave-1 agent reports) (archived: NOTES/archive/questions-decided.md)

## Decision on B11 (project lead, 2026-12-02) (archived: NOTES/archive/questions-decided.md)

## From Agent G, light-front O1/R1 report (2026-12-03, `NOTES/report-agent-G-O1.md`) (archived: NOTES/archive/questions-decided.md)

## Open from Agent M, B12 report (2026-12-03; `NOTES/report-agent-M-B12.md`)

- **Q-G3 — `k⁻` of target-leg loops with no `δ⁺`. DECIDED (project lead, 2026-12-03, relayed by
  the orchestrator): approved.** In graphs whose target blob has more than two legs, a target-leg
  loop can have no cut `δ⁺` left to fix its minus component, and `T.amp` is not analytic in `k⁻`
  (H3). Its `k⁻` integral is a Lebesgue integral inside `disIntegrand` [G.35]
  (`NOTES/design-graph-values.md` §2(c)). (`GE.termEval`, G.35)
- **Q-G4 — does `T.amp` include its leg propagators? DECIDED (project lead, 2026-12-03, relayed):
  yes.** `T.amp` is the full, unamputated blob; target-leg lines carry no extra `1/(k² + i0)`.
  Original question: The
  evaluator `GE.termEval` must decide whether a target-leg line (from the target blob to a hard
  vertex) carries a propagator `1/(k² + i0)`. Proposal: no. `T.amp` is the full, unamputated
  blob, so its legs' propagators are inside it, as H3's decay in the leg virtualities suggests. An
  amputated `T.amp` would put `1/(k² + i0)` on every leg line, which is singular at `k² = 0` inside
  the target-leg integration. (G.29 `TargetSubgraph.amp`, `GE.termEval`, `GE.termEvalD`)
- **Q-G5 — overall normalization of the graph values. DECIDED (project lead, 2026-12-03, relayed):
  approved.** Fixed against Agent H's Born check `F₂⁽⁰⁾ = x Σ e_q² f_q`, coordinated with H.
  Original question: The
  four-dimensional evaluation [GE.14] uses: `1/(4π)` from the hadronic tensor of Q9; `(2π)^{−4}`
  per loop, **including target-leg loops** (this assumes `T.amp` is normalized so that the target
  legs are integrated with `d⁴k/(2π)⁴`); `2π δ⁺` per cut line; `e` stripped (the charges `Q_f`
  kept); `g_s = 4π`, so the value is the coefficient of `(g_s/4π)^{gPower}`; and the d-dimensional
  `F_i` projectors of Q9 inverted at `d = 4`. Proposal: fix all of these against the Born check
  `F₂⁽⁰⁾ = x Σ e_q² f_q` (Agent H's per-topology checks). (GE.14, GE.15, G.34, G.35)
- **Q-G6 — how `evalD` [GE.15] realizes `d`-dimensional numerators. DECIDED (project lead,
  2026-12-03, PR #14): option (a), CDR at the word level.** Build N's `DiracWord` with symbolic
  `l_T`, reduce `l̸_T X l̸_T ↦ (l_T²/(d − 2))·sandwich_T(X)` before evaluating in
  `DiracModelD.rules d`; target-leg indices stay 4D; N owns the reduction lemma. Original question: `termEval` (`d = 4`) sums explicit `Fin 4` Dirac and Lorentz components. In
  `evalD` that is not enough for CDR, which Q-M3 needs and the textbook MS-bar coefficient
  functions assume:
  - loop-internal Lorentz contractions on one fermion line need N's `sandwich`
    (`DiracModelD.contract d`, `γ^μ X γ_μ` over `d` dimensions);
  - after the `l⁻` integral the transverse loop momentum appears as `l̸_T … l̸_T` inside the
    traces. Its angular average must be `l_T^i l_T^j → δ^{ij} l_T²/(d − 2)`, i.e. a transverse
    sandwich over `d − 2` dimensions (`γ_T^i X γ_{T,i} = γ^μ X γ_μ − γ⁺Xγ⁻ − γ⁻Xγ⁺`). An explicit
    2D average gives `/2` instead. The difference is `O(ε)` times poles: a finite scheme change.

  Options:
  - **(a) CDR at the word level (recommended).** Build each term's numerator as N's `DiracWord`
    with the transverse loop momentum symbolic, then reduce `l̸_T X l̸_T ↦ (l_T²/(d − 2))·sandwich_T(X)`
    by word rewriting before evaluating in `DiracModelD.rules d`. Target-leg indices stay 4D
    (Q17), and so do contractions between different chains: at one loop in DIS, only the target
    gluon of `γ*g → qq̄` contracts across lines, and it is 4D anyway. Cost: a symbolic layer
    (word rewriting plus a reduction lemma), on the order of N's chain file.
  - **(b) A four-dimensional-numerator scheme** (FDH/DRED-like): explicit 4D numerators, with
    only the radial measure continued. It is simple, but it is not MS-bar CDR. It needs explicit
    scheme-conversion terms, and it breaks the match with the textbook `C⁽¹⁾`.
  - **(c) Phase C only:** `evalD` delegates the one-loop topologies to H's closed forms (tests
    only per decision 1B, so this would reverse 1B for evalD).
  (GE.15, G.34, G.36, Q-M3)
- **Q-G7 — crossed Lorentz contractions in `evalD` [GE.15]. DECIDED (project lead, 2026-12-04,
  relayed): option (a).** Crossed pairs are un-crossed symbolically in the word layer with
  `{γ^μ, γ^ν} = 2g^{μν}`, then evaluated as nested `sandwich`es; Agent N owns the reduction.
  Original question:
  Word-level CDR (Q-G6 (a)) evaluates a `d`-dimensional contraction as N's `sandwich`
  `γ^μ X γ_μ` (`DiracModelD.contract d`), which is valid only for **nested** pairs: `contract d`
  does not commute with left multiplication. In the one-loop DIS cut graphs, the photon pair
  (contracted with the `F_i` projector across the cut) and the gluon pair sit on the same fermion
  line. In the real-emission interference graphs (ISR·FSR*) they are **crossed**:
  `γ^ν … γ^ρ … γ_ν … γ_ρ`. The same holds for the vertex-correction graph with the photon pair. Also,
  the tree graphs need the `d`-dimensional photon contraction, because at `k = 2` the counterterm
  graphs are pole × tree, so the tree's `O(ε)` part counts. So `termEvalD` cannot reuse the
  four-dimensional `termEval`, even for trees. Options:
  - **(a) Un-cross symbolically (recommended):** extend N's word layer with a reduction that
    moves one `γ` of a crossed pair across the other pair using `{γ^μ, γ^ν} = 2g^{μν}` until all
    pairs are nested, then evaluate with `sandwich`. It is a finite rewriting with a correctness
    lemma for every `DiracTraceRules d`; size about N's CDR file.
  - **(b) Photon indices in four dimensions:** contract the photon pair with the `F_i` projector
    in `d = 4` and keep only the loop gluon `d`-dimensional (HV-like for the external photon).
    Simpler, but a scheme change for `C⁽¹⁾`: the `O(ε)` projector terms times the collinear poles
    differ from the textbook CDR `C⁽¹⁾`. It would need a conversion lemma.
  - **(c) A model of `DiracTraceRules d` in which `contract` is a genuine trace contraction**
    (infinite-dimensional Clifford algebra), so contractions commute with multiplication and
    crossed pairs need no rewriting. This is the mathematically cleanest option, but a research
    project.
  (GE.15, G.34, G.36, Q-G6)
- **Q-M1 — renormalization of the EM current (B16). DECIDED (lead 2026-12-03): F1**, a
  `ctCurrent f j` vertex kind (preparing for massive quarks and off-shell legs). The
  one-loop Ward identity [W.1] follows once H1 includes the finiteness of the off-shell quark
  self-energy ([H1.fin] `se_finite`, decided 2026-12-03); the mass counterterm is deferred. In renormalized perturbation theory the
  current vertex carries `δ₁^{EM} = δ₂` (`j = Z₂ ψ̄γψ`, Ward `Z₁ = Z₂`). [G.6] has `ctQuark` but no
  current counterterm, so with MS-bar `ctQuark` the `k = 2` DIS sum keeps the pole `−2δ₂ H`.
  Options: (F1) new vertex kind `ctCurrent f j`, pinned to `δ₂` by `FiniteFor` and R.4, with a
  one-loop Ward lemma; (F2) a factor `Z₂` at each current vertex in G.34; (F3) bare fields
  throughout (changes H2). Recommendation: F1. (`VertexKind`, `IsDIS`, G.34, H2)
- **Q-M2 — integrand-level UV subtraction in G.35 (B12.2). DECIDED (lead 2026-12-03): option
  (iii)**, tuned subtractions; recorded in the G.35 docstring. The cut-line and H5-per-cuts parts
  (B12.5) are moved forward (lead 2026-12-03): next PR, right after the proofs of the scheme
  lemma, R.15 and W.1b, not deferred to phase T. Which subtraction does
  `disIntegrand` use? Recommendation (option (iii) of the report): fixed-`l⁺` transverse
  asymptote with an IR mass tuned per subgraph type so that its dim-reg value equals the MS-bar
  counterterm at one loop; instantaneous terms dropped (as Q-G2 for `disGraphValue`);
  counterterm graphs `↦ 0`; `regionTermValue` built from the same integrand. Also: the
  real-target cut-line self-energy convention (analogue of Q-G1) and whether H5 `integrable`
  is stated per graph or per sum of cuts (report §2.4, B12.5). (G.35, P4.d1, R.15, H5)
- **Q-M3 — Dirac algebra of the G.35 subtraction terms. DECIDED (lead 2026-12-03): `d`-dimensional,
  marked as a choice in the G.35 docstring.** The tuned IR mass `μ_γ` of option (iii)
  depends on whether the subtraction term's numerator uses `d`-dimensional or 4-dimensional Dirac
  algebra (an `ε · 1/ε` effect). Proposal: `d`-dimensional, as in [G.34] (B8), so that the
  subtraction term and the graph share one numerator and only the transverse integrand differs.
  (G.35)

- **Q-B15 — non-pinch ring zeros for targets with timelike legs (O1 option (ii)). DECIDED (lead
  2026-12-03): option (b′), contour deformation; REVISIT.** Option (b), finite `η` with H4/H5
  uniform in `η`, cannot hold: absolute integrals grow like `log(1/η)`. So `disIntegrand` [G.35]
  is defined on a contour deformed near the ring zeros, in the internal loop's transverse
  variable, on the side fixed by the Feynman `i0`. H3, H4, H5 and the main theorems are
  unchanged. Rationale and the revisit list: `NOTES/blockers.md` B15. (G.35, R.15)

- **Q-B19 — real target: final-state singularity inside the target-leg integral (B19). DECIDED
  (lead 2026-12-03): option (A), a Hölder-continuity clause in H3.** Supersedes the earlier
  "move to phase T". Collins §11.2.1: pointwise-in-`x` factorization holds only for smooth targets;
  the general statement is for locally averaged structure functions. The pointwise P5.1 already
  needs this implicitly, since `conv` [R.8] takes `∫ C.plus z (f(x/z)/z − f(x))`, which needs
  `f` Hölder at `x`. New field `CollinearScaling.holder` with [H3.d1] `decayWeight`,
  [H3.d2] `collinearDist` and [H3.d3] `InteriorConserving`. The witness `gaussTarget` satisfies it
  with `α = 1` ([H3.1.c1]–[H3.1.c7], proved), so H3.1 still holds. Numerical check: CT14nnlo,
  CT18NNLO, NNPDF3.0 (100 replicas) and NNPDF3.1 (central member only) on the raw LHAPDF grid knots,
  `0.05 ≤ x ≤ 0.85`, `Q ≈ 10` and `100` GeV. No jumps or kinks at grid resolution; a finite grid
  cannot decide Hölder continuity, but fitted PDFs are real-analytic on `0 < x < 1` by
  construction. REVISIT: option (B), Collins's locally averaged statement on the uncut amplitude,
  as a later corollary for non-smooth targets and `x → 1`. (H3, G.34, G.35, H5)

- **Q-H3-decay — condition 4 of H3, the decay variable. DECIDED (lead 2026-12-03): option (b);
  REVISIT.** The old bound `|amp| ≤ C ∏ⱼ (1 + (|kⱼ⁻| P⁺ + |kⱼ_T|²)/m²)^{−N}` forces every PDF of an
  H3 target to stay bounded as `ξ → 0` and suppresses on-shell wee partons
  (`k⁻ = k_T²/(2k⁺)` large). It is replaced by decay in the leg virtuality and `k_T`, with an
  integrable growth at small `k⁺`: one `η ∈ (0, 1]` per target, and for every `N` a `C` with
  `∏ⱼ |kⱼ⁺/P⁺|^{1−η} |amp| ≤ C ∏ⱼ (1 + (|kⱼ²| + |kⱼ_T|²)/m²)^{−N}`. The `|k⁺|^{1−η}` factor
  multiplies the left side, so nothing is forced at `k⁺ = 0`. Consequence for the Hölder clause
  (B19): its interior [H3.d3] now also keeps each leg at `|kⱼ⁺| ≥ δP⁺`, since the amplitude may
  be singular at `kⱼ⁺ = 0` (smoothness may fail at the boundaries: lead, 2026-12-03). `gaussTarget`
  satisfies the new form with `η = 1` ([H3.1.c8]–[H3.1.c10]). REVISIT: each leg's `k⁻` integral
  now gives a `1/|k⁺|`, so the multi-leg (K-gluon) analysis must control `k⁺ → 0`; this sits with
  the B15 REVISIT item on the eikonal pole at `k₂⁺ = 0`. Question for Soper (Q11). (H3, H4, H5)

- **Q-H3-colour — H3: the target is a colour singlet. DECIDED (lead 2026-12-03); implementation
  after PR #15 (SU(3) model layer).** `amp` is invariant under every global `U ∈ SU(3)` acting on all
  its colour indices at once, leg `j` in the representation fixed by its species: **3** (quark),
  **3̄** (antiquark), adjoint (gluon, ghost, antighost), trivial (eikonal). This is global colour
  invariance only. No Ward identities are imposed on `T`: gauge invariance of the results is kept
  as a **check**, not an input (lead). Convention: which of quark/antiquark carries **3** vs **3̄**
  is fixed by requiring every vertex of the model layer to be an invariant tensor
  (`q̄qg ∝ Tᵃ`, `ggg ∝ f^{abc}`), proved as a consistency lemma. Hard vertices use the
  **all-outgoing** convention (the UFO standard; lead 2026-12-03). The witness `gaussTarget` must
  then carry an invariant colour factor (`δ_{c₁c₂}` on the `q q̄` leg pair, zero on other leg
  lists), so that H3.1 stays proved. (H3, H3.1, G.29)


## Open from Agent I, approximators (2026-12-03; `NOTES/blockers.md` B18)

- **Q-I1 — representation the approximators act on. DECIDED (lead, 2026-12-03): S1** (`GraphExpr Γ`, owned by G; B18). [RG.11] `approx` is typed as a
  linear map on traced scalar integrands, which cannot express the collinear projection
  `k → (k⁺, 0, 0_T)` in `H` only, the `γ⁺γ⁻/4` projector or the K-gluon replacement (B18 §1).
  Options: (S1) structured integrands `GraphExpr Γ` with `eval`/`evalD` (recommended); (S2)
  chain-indexed approximated integrands; (S3) keep the type (not recommended).
  (`approx`, `regionTerm`, `regionBefore`, `regionRemainder`, `collinearSubtracted`,
  `maximalTerms`, `regionTermValue`, G.34, G.35)
- **Q-I2 — `d`-dimensional integrand and dim-reg functional on `LoopMomenta Γ`. DECIDED (lead, 2026-12-03).** P4.d1 needs a named `d`-dimensional integrand of `Γ` (`ε`-dependent numerators, Q-M3) and
  G's iterated dim-reg functional (`l⁻` residues/cut, `l_T` radial, `l⁺` E2 endpoints) as Lean
  definitions, shared with G.34 (B18 §2). Who defines them, and where? **DECIDED (lead, 2026-12-03): G (`evalD` on `GraphExpr Γ`).**
- **Q-I3 — momentum routing and the residue value of `k⁻` in [RG.12]. DECIDED (lead, 2026-12-03): G owns
  `MomentumRouting`.** `regionScale` needs line momenta as functions of `ℓ` (`MomentumRouting`,
  `NOTES/agent-D.md` §4.1) and G's choice of the `k⁻` residue value on virtual lines (B18 §3).
- **Q-I4 — spinor projector of the quark entering `H`. DECIDED (lead, 2026-12-03): the trace
  (Fierz) form**, Collins: `A → (γ⁻/2)·tr(γ⁺A/2)` (Q13's "`γ⁺γ⁻/4`"). It is a rank-1 operator on
  the *pair* of Dirac indices at the two quark attachments of `A` (left and right of the cut), so it
  needs a pair insertion in [GE.12] `Term` (Agent G asked to add it). The half-projector form
  `P·A·P'` was not chosen. (`approxTerm` [RG.11.d8], `addPair` [RG.11.d7])
- **Q-I5 — physically polarized gluon entering `H`. DECIDED (lead, 2026-12-03): the transverse
  projection `−g_T^{μν}` over `d − 2` dimensions**, consistent with the Q7 gluon operator and the
  `d − 2` polarization average, normalized so that the tree-level partonic PDF is `δ(1 − ξ)`.
  (`approxTerm` [RG.11.d8], `addPair` [RG.11.d7])
- **Q-I6 — routing of `q`. OPEN (G).** `approx` projects, in `H`, every loop variable occurring in
  an `A`–`H` line momentum ([RG.11.d3]). This projects every inflow exactly when the routing
  carries no `q` on `A`–`H` lines, i.e. `q` flows only through vertices outside every region's `A`.
  Asked G for a routing with this property, or a lemma. **Status (2026-12-04):** [RG.11.7]
  `vertexMom_momProj_attach` proves that the projection is exact under `QAvoids A` (G's [GE.6]
  predicate). G's canonical routing satisfies it for real emission ([GE.23], by `decide`); the
  general per-region statement (BFS for `q` outside `⋃A(R)`) is still G's.
  (`inflowLoops`, `regionScale`)
- **Q-I7 — `k⁻` in the region scale. DECIDED (lead, 2026-12-03): on-shell `k⁻` approved.** Originally a choice by Agent I (G left it to I). [RG.12]
  uses the on-shell value `k_T²/(2k⁺)` ([LF.7]) for every line of `A(R)`, cut or virtual, instead
  of a residue value (which depends on the term). It has the same collinear scaling. (`regionScale`)
- **Q-I8 — several gluons entering `H` on a side with no quark. DECIDED (lead, 2026-12-03): sum
  over the choices** of the physical gluon (Collins's K/G decomposition): the chosen gluon gets the
  transverse projection (Q-I5), the others the K-gluon replacement. Original question: The region
  condition allows a side of the cut with no quark attachment and several gluon attachments
  (e.g. a gluon target with an extra `A⁺` gluon). Then one gluon is physically polarized
  (transverse projection, Q-I5) and the others are K-gluons. Which one is physical: a sum over the
  choices, or a rule? (`approxTerm`, `kGluonsExcept`)

## From Agent N, model layer (2026-12-03, PR #15; all decided)

- **Q-N1 — Counterterm coefficients right of the cut. DECIDED (project lead, 2026-12-03): approved,
  `δ₁`, `δ₂` are not conjugated right of the cut.** Q4 says "complex-conjugate rules right
  of the cut". For the Q-H1 counterterm vertices (`ctQuark` `+iδ₂p̸`, `ctCurrent` `+ieQδ₁γ^μ`)
  the model layer conjugates the explicit `i` (and the real `e`, `Q`) but **not** `δ₂(ε)`,
  `δ₁(ε)`: conjugating a function of complex `ε` would make the value non-meromorphic, and for
  real `ε` the MS-bar coefficients are real, so the two agree there. Same for all other
  `ε`-dependent factors right of the cut. Confirm? (`Model.SM.ctQuark`, `Model.SM.ctCurrent`,
  [N.CT1], [N.CT2])
- **Q-N2 — UFO source. DECIDED (project lead, 2026-12-03): use MadGraph5_aMC@NLO v3.6.0
  `models/sm` (FeynRules 1.7.69, UFO 1.3), SHA-256 pinned in `scripts/ufo/mg5-3.6.0-sm.sha256`
  and in the header of `Model/SM.lean`.** The FeynRules model database (`feynrules.irmp.ucl.ac.be`) resets the
  connection from the cloud (no 403). `Model/SM.lean` is generated from MadGraph5_aMC@NLO v3.6.0
  `models/sm` (FeynRules 1.7.69, UFO `__version__ = 1.3`, `scripts/ufo/fetch_mg5_sm.sh`, SHA-256
  pinned), not from the lead's `SM_NLO` of SM v1.4.7. Its tree QCD+photon couplings and
  structures are those Q4 lists (`Model/SMChecks.lean` proves the Q4 forms); Q4's name `VVV2`
  for the three-gluon tensor is `VVV1` in this UFO (same tensor). Accept this source, or commit
  `SM_NLO/` so the generator can be rerun on it?
- **Q-N3 — Ghost propagator. DECIDED (project lead, 2026-12-03): approved, `i δ^{ab}/(p² + i0)`.** Q4 fixes `L_gh = −c̄ ∂^μ D_μ c` but no ghost propagator; the model
  layer uses the one it implies, `i δ^{ab}/(p² + i0)` ([N.P3]). Confirm.

- **Q-UFO — orientation of the UFO vertex rules. DECIDED (lead 2026-12-03): all-outgoing; VERIFIED
  (lead, 2026-12-03).** The model layer (Agent N, PR #15) reads the MadGraph 3.6.0 `models/sm` UFO.
  - **Particles are outgoing.** UFO paper (Degrande et al. 2012, arXiv:1108.2040), Table 4: "By
    convention, all particles are considered outgoing." UFO 2.0 (arXiv:2304.09883, the Vertex class) also says
    "The list of particles outgoing from the vertex".
  - **Spinor slots.** `FFV1 = Gamma(3,2,1) = (γ^{μ₃})_{s₂ s₁}`. The first spinor index contracts
    with `ψ̄`, so particle 2 (`q`) is the `ψ̄` end: the quark **leaves** the vertex there.
  - **Momenta are outgoing too.** UFO 2.0's Table 2 calls `P(μ, N)` the "incoming momentum". But
    MadGraph's own SM vertices are gauge invariant only with `P(μ, N)` flowing **out** of the vertex,
    given `q̄qg = +i G γ^μ Tᵃ` (`GC_11`) and `ggg = −G f(1,2,3) VVV1` (`GC_10`). This is checked by the
    tree-level Ward identity for `q q̄ → g g`, `scripts/oracle/ufo_ward_qqgg.py`:
    `k₁·M·ε₂ ≈ 3·10⁻¹⁷` for outgoing `P`, `0.11` for incoming `P`.
  - **The colour reading is tied to the momentum direction:** quarks in **3** with `Tᵃ` in
    fermion-line order (`ψ̄ Tᵃ ψ`) and outgoing momenta, or quarks in **3̄** (`Tᵀ`) with incoming
    momenta. The script checks both (`--transpose`). The colour-singlet rule (Q-H3-colour) uses
    the first: quark legs in **3**.
  - **Consequence for the code.** With G's half-edge convention (`field h` = species leaving
    `vtx h`, `vertexMom h` flowing out of `vtx h`):
    - slots match half-edges by **equal species**;
    - `p i = +vertexMom h`.

    The committed `Rules.lean` (agent-n-model, 0efa607) uses `p i = −vertexMom h`, which flips the
    sign of `ggg` and of the ghost vertex relative to `q̄qg`. One-loop DIS hides this: no graph has a
    single `ggg` or ghost vertex, and in the gluon self-energy the sign squares away. It would be
    visible beyond.
  - **Check required in PR #15:** a Ward-identity test of the generated rules (this script, or a
    Lean lemma), as well as the colour-invariance lemma. Colour invariance is checked vertex by
    vertex, so it cannot see this relative sign. (G.6, N.R*, GE.14)

- **Q-G29 — orientation and normalization of `T.amp`. DECIDED (lead 2026-12-03), as proposed by
  Agent H (Q-G5 Born check).**
  - `T.amp` is unamputated (Q-G4).
  - For legs `[(.quark f, true), (.antiquark f, false)]` the `(i c, j c')` entry is
    `Φ_{ic,jc'}(k) = ∫ d⁴z e^{ik·z} ⟨P|ψ̄_{jc'}(0) ψ_{ic}(z)|P⟩`, with row `i` the quark leaving `T`
    on the left.
  - Then `f_q(ξ) = ∫ d⁴k/(2π)⁴ δ(k⁺ − ξP⁺) Σ_c tr[(γ⁺/2) Φ_{·c,·c}]`, which is Collins (6.31).
  - Recorded in the G.29 docstring; type unchanged. (G.29, G.36, GE.14)


- **Q-G8 — antiquark PDF operator rule and the antiquark-left orientation of `T.amp`. DECIDED
  (project lead, 2026-12-04, PR #24): adopted, with the sign fixed by the tree-level check.**
  1. G.29 docstring (type unchanged): for legs `[(.antiquark f, true), (.quark f, false)]`,
     `T.amp_{ic,jc'}(k) = Φ̄_{ic,jc'}(k) = ∫ d⁴z e^{ik·z} ⟨P|ψ_{jc'}(0) ψ̄_{ic}(z)|P⟩`. After
     `w = −z` this is Collins (6.33). The two leg orders are independent data in `T.amp`.
  2. Operator rule: `s · (γ⁺/2)[hL, hR]` per operator pair (the transpose of the quark rule),
     colour `δ`, `k⁺ = ξP⁺` on the antiquark leg.
  3. `s` is fixed by `f⁽⁰⁾_{q̄/q̄} = δ(1 − ξ)`, not by hand; `s = −1` must not be hard-coded. The
     lead expects `s = +1`, since 1 already uses Collins's `ψψ̄` order:
     `Tr[(γ⁺/2) ψψ̄] = Σ_{ab} (γ⁺/2)_{ab} Φ̄_{ab}`. (The `−1` of `f_q(ξ) = −f_q̄(−ξ)` belongs to
     writing `f_q̄` through the quark correlator.) G's check: for an antiquark of momentum `p`,
     `Φ̄_{ab} ∝ v_b v̄_a`, and the spin sum `Σ v v̄ = p̸` gives `Σ_{ab} (γ⁺/2)_{ab} p̸_{ba} =
     tr(γ⁺p̸)/2 = 2p⁺ > 0`. This is the same sign as the quark, `tr[(γ⁺/2) u ū] = 2p⁺`, so
     `s = +1`. H.B1 confirms it on the DIS side.
  Owners: G (the G.29 docstring paragraph, the `opFactor` case); H (H.B1 with an antiquark target).
  *Done (graph-values agent, #24):* `antiquarkOpSign = 1` [GE.E13b] with the tree normalization
  proved, not asserted: [GE.E13c] `quark_tree_norm` (`Σ (γ⁺/2)_{ba} p̸_{ab} = 2p⁺`), [GE.E13d]
  `antiquark_tree_norm` (`s · Σ (γ⁺/2)_{ab} p̸_{ba} = 2p⁺`), [GE.E13e] `antiquarkOpSign_unique`
  (any `s` with that normalization at one `p⁺ ≠ 0` equals `+1`). The DIS chain handles the
  antiquark target orientation ([GE.E24] `openChain`, H's gap on #24).
  Original proposal: Needed by H's Born check H.B1 (`f_q + f_q̄`). In the
  evaluator, `opFactor` [GE.E13a] gives `0` for `pdfOp (.antiquark f)`.
  - Collins: the antiquark operator is the charge conjugate of the quark one (Q7). Equivalently, at
    the level of the quark-operator correlator, `f_q̄(ξ) = −f_q(−ξ)`: the antiquark carries `−k`.
  - Q-G29 fixes `T.amp` only on the leg order `[(.quark f, true), (.antiquark f, false)]`. A
    struck antiquark, in DIS and in the PDF graph alike, uses `[(.antiquark f, true),
    (.quark f, false)]`, whose Dirac orientation and normalization are not stated.
  - **Proposal (G):**
    1. Antiquark-left legs: `T.amp_{ic,jc'}(k) = Φ̄_{ic,jc'}(k) = ∫ d⁴z e^{ik·z}
       ⟨P|ψ_{jc'}(0) ψ̄_{ic}(z)|P⟩`. Here `ψ̄(z)` annihilates the antiquark that leaves `T` on the
       left with momentum `k`, row `i` is its Dirac index, and `ψ(0)` is the conjugate-side field.
       This mirrors Q-G29, whose `ψ(z)` annihilates the quark leaving on the left.
    2. Operator rule: `s · (γ⁺/2)[hL, hR]` once per operator pair, i.e. the transpose of the quark
       rule `(γ⁺/2)[hR, hL]` (fermion flow reversed), with colour `δ` and `k⁺ = ξP⁺` on the
       antiquark leg. The sign `s ∈ {±1}` comes from the Grassmann reordering in the charge
       conjugate: expected `s = −1`, matching `f_q̄(ξ) = −f_q(−ξ)`.
    3. Fix `s` and the precise form of 1 so that `f^{(0)}_{q̄/q̄} = δ(1 − ξ)` (Q7, tree level). H.B1
       then checks the DIS side against it with the same `T.amp`.
  - Lead decision needed only if G and H disagree, or if the convention in 1 is to go into the
    G.29 docstring (an approved definition). (GE.E13a, G.29, G.36, H.B1)

- **Q-G9 — split of the hard loop's transverse integral when the blob legs carry `k_T ≠ 0` [GE.15,
  G.34]. DECIDED (project lead, 2026-12-04, PR #24): option (b), `r = 2`, a split like
  't Hooft–Veltman's.**
  - The hard loop's transverse integral is `D.integral (2 − 2ε) 2`: the physical `l_T ∈ ℝ²` is the
    parallel variable `v`, and `ρ` is the magnitude in the `−2ε` extra dimensions.
  - **Sign settled (project lead, 2026-12-04, #24/#26):** the coefficient is `l_ε²/(d − 4) =
    −ρ²/(d − 4)` (metric `+,−,−,−`). The `ρ²` in the relayed text below was a slip. G's
    `HardSplit` feeds `l_reg² = −ρ²` (27c0306).
  - Agent N (#23): CDR over the extra dimensions only, `l̸_ε M l̸_ε ↦ (ρ²/(d − 4)) (γ^a M γ_a −
    n̸Mn̸̄ − n̸̄Mn̸ + ê̸₁Mê̸₁ + ê̸₂Mê̸₂)`, with odd powers vanishing. N adds the exactness lemma, and
    checks that at `k_T = 0` averaging the physical `l_T` as well gives back the `(d − 2)` CDR
    (same scheme as G.37/G.38, Q-G6 (a)).
  - G: show, by a lemma or a docstring argument, that the `ρ²` coefficient integrated with the
    `−2ε`-dimensional radial measure gives a factor `∝ ε`, so `1/(d − 4) = −1/(2ε)` leaves a
    finite product and the poles of the `r = 0` evaluation. Record the B3 audit (no summand of the
    hard loop is scaleless at fixed `l^±`) where the integration step calls
    `D.integral (2 − 2ε) 2`.
  Original question: GE.15 takes the hard loop's `l_T` by `D`, and N's CDR
  ([N.U11]) averages `l̸_T … l̸_T` over the full `d − 2 = 2 − 2ε` transverse space. That is the
  `r = 0` case of [H1.d2], and it is exact only if the hard loop's integrand depends on `l_T` through
  `l_T²` alone. That holds for partonic targets (`k_T = 0`, G.37/G.38). In G.34 the target legs are
  4-dimensional Lebesgue integrals with `k_T ≠ 0`: e.g. the vertex correction has lines `l` and
  `l + k`, so it depends on `l_T · k_T` and is not isotropic about any centre. Options:
  - **(a) `r = 1`** (blueprint "Split the space": `V` = span of the external transverse momenta). Write
    `l_T = v ê + l_⊥` with `ê = k_T/|k_T|` and `v ∈ ℝ`, take `D.integral (2 − 2ε) 1`, and do the CDR
    over `l_⊥` in `d − 3` dimensions:
    `l̸_⊥ M l̸_⊥ ↦ (l_⊥²/(d − 3)) (γ^a M γ_a − n̸ M n̸̄ − n̸̄ M n̸ + ê̸ M ê̸)`.
    This needs a variant of `cdrTerm` with one extra fixed transverse vector (Agent N). At one loop
    there is one blob loop, so `r ≤ 1`; for `k_T = 0` it is the `r = 0` case.
  - **(b) `r = 2`**: `v ∈ ℝ²` is the whole physical `l_T`, and `ρ` is the magnitude in the `−2ε`
    extra dimensions. The CDR then runs over the extra dimensions only (`l̸_ε … l̸_ε`, normalization
    `1/(d − 4)`). This is the 't Hooft–Veltman split of the transverse space. It is uniform in the
    blob, but the `1/(d − 4)` normalization needs care (the `ρ²` coefficient is integrated against a
    `Γ(−ε)`-type measure).
  - **(c)** Keep `r = 0` and evaluate G.34 only where the hard part sees `k_T = 0`, i.e. after the
    approximator. That changes what G.34 means, so it is not acceptable without a decision.
  - **G's recommendation: (a).** It is the minimal `r` for one blob loop, and it reduces to the
    existing pipeline at `k_T = 0`. The chain layer GE.E20– is written for any split: it takes the
    4-dimensional part of the hard loop's `l_T` as a vector and puts the regulated part in N's `lT`
    atom. (GE.15, G.34, [H1.d2], N.U11)

- **Q-I6 — routing of `q`. DECIDED (project lead, 2026-12-04, PR #24); AMENDED (project lead,
  2026-12-04, #24 and #11); owner: the graph-values agent.** *Amendment:* the canonical routing
  [GE.7c'] searches for `q`'s path only through lines that touch no vertex of any region's `A(R)`
  (old: through all lines). That gives one routing for all regions, so `Γ` and every `C_RΓ` share
  one set of loop variables. To prove: some photon–photon path avoids `⋃_R A(R)` for every graph
  in `disGraphs th.nf k`, `k ≤ 2`, then `QAvoids (A R)` for every region. If some one-loop graph has
  no such path, stop and report before falling back to the per-region routing [GE.7p'].
  *Original decision:* G proves the
  general routing lemma: `QAvoids (A R)` for every region `R` of every graph in
  `disGraphs th.nf k`, `k ≤ 2`, for G's canonical routing (by `decide` over the finite one-loop
  list, if practical). Due before Agent I attempts P4.d1.2. Until then, I uses [RG.11.7]
  `vertexMom_momProj_attach` under the `QAvoids` hypothesis. (The question itself is on #11,
  `agent-i-approx`.)
  - **Finding (G, 2026-12-04): as stated, the lemma is false for the current canonical routing.**
    [GE.25d] `canonicalRouting_vertexCorrLeft_not_qAvoids`, proved by `decide`: a labelling of the
    left vertex correction, in `disGraphs nf 2` ([GE.25b]) with region `{target}` ([GE.25c]),
    whose canonical routing puts `q` on a half-edge at the target.
    - The cause: the `q` path [GE.7c'] is a breadth-first search through *all* lines, and each
      sweep visits half-edges in index order. So whether `q` passes the target depends on the
      labelling, and `disGraphs` contains every labelling.
    - Proposed fix (G's own definition [GE.7c'], no approved statement changes): search for `q`'s
      path only through lines with no end at a vertex of any region's `A`. Then the lemma reduces
      to a combinatorial fact: **some photon–photon path avoids `⋃_R A(R)`**. Each `H(R)` is
      connected and contains both photon vertices, but the intersection over all regions need not
      be connected, so this is not automatic.
    - G is working on that fact. Until it is proved, Agent I keeps the `QAvoids` hypothesis
      ([RG.11.7]).
    - **Per-region alternative, proved (G, 2026-12-04).** [GE.7p'] `canonicalRoutingAvoiding Γ S`
      searches `q`'s path only through lines with no end in `S`. [GE.7s]
      `canonicalRoutingAvoiding_qAvoids` (all graphs, all `k`, no `sorry`): whenever it exists, it
      satisfies `QAvoids S`. `Term.route` is per term, so a region term for `R` can carry
      `canonicalRoutingAvoiding Γ (A R)`, and [RG.11.7] then applies with no hypothesis.
      - What remains is existence (`isSome`). It is the GE.7q argument with the `q` search
        restricted to `H(R)`, which is connected and contains both photon vertices ([RG.5]).
      - Example: [GE.25e] on the counterexample graph.
      - **Needs the lead's decision:** the decision text says "for G's canonical routing". The
        per-region routing changes which routing region terms use, though not any approved
        statement.
  - **Done (graph-values agent, 2026-12-05, branch `agent-g-qi6`).** [RG.D14]
    `IsDIS.photon_path_avoids`: for every DIS graph with `gPower ≤ 2` some photon–photon path
    avoids `⋃_R A(R)` (general combinatorial proof, no `decide`). [GE.7] `routing` now first tries
    `canonicalRoutingAvoiding Γ Γ.regionUnion` ([RG.D8], computable via the Bool region test
    [RG.D7]); else a routing whose `q` flows along that path ([GE.7t], from any routing). [GE.7v]
    `routing_qAvoids`: `QAvoids (A R)` for every region of every graph in `disGraphs nf k`,
    `k ≤ 2`, with no `sorry` and no existence hypothesis (if no routing exists the claim is
    vacuous).

## Joint non-vacuity (project lead, 2026-12-03)

- **Q-H1-order — order bound on H1 finiteness. DECIDED (lead 2026-12-03): bound by order.**
  `FiniteFor T K` asks for finite `ε → 0` limits of `disSum T k` and `pdfRenEps T k` only for
  `k ≤ K` (the self-energy clause is unchanged). [P5.1] assumes `FiniteFor T 2`. [P5.F] and [P5]
  assume `∀ K, FiniteFor T K`, which is the old hypothesis. The old form made the one-loop theorem
  assume finiteness at every order, i.e. all-order renormalizability, so its joint non-vacuity
  could not be shown here. (H1.fin, P5.1, P5.F, P5, R.13, P4, R.15, W.1, W.1b)
- **Q-H3-witness — witness target for the joint non-vacuity statement [P5.V]. DECIDED (lead
  2026-12-03): quark-only Gaussian.**
  - `gaussQuarkTarget nf f` is nonzero only on the leg pair `[(.quark f, true), (.antiquark f, false)]`.
  - There its amplitude is `(γ⁻)_{ij} δ_{cc'} exp(−(|k⁻| + |k_T|²))` on the H3 support (`P⁺ = m = 1`).
    This is the leading-twist Dirac structure and the colour singlet, so it will also satisfy the
    colour-singlet clause of H3 once that is added (Q-H3-colour).
  - Gluon-leg graphs vanish identically, so only the handbag and its one-loop corrections contribute.
  - Proved: H3 [H3.1.e]; tree-level quark density `Σ_c tr[(γ⁺/2) Φ] = 6` at `k = (½, 0, 0)` [H3.1.f].
  - The H2 witness is `MSbarScheme.oneLoop c P` (valid for every pole coefficient [H2.v14]). The
    QCD values of `c` and `P` follow from finiteness and uniqueness [R.4], not from H2.
  - Open: the finiteness, H4 and H5 clauses of [P5.V] need [G.34]–[G.36] and [A.1].
  - **Amended (project lead, 2026-12-04): spacelike witness for P5.V.** `gaussQuarkTarget` has
    timelike legs (`k⁻ > 0`), which would put B15 (ring zeros, contour deformation (b′)) and B17
    (mixed-sign `i0` limits) on the P5.V path. P5.V uses instead a variant supported on `k⁻ ≤ 0`
    (`k² ≤ 0` for `k⁺ > 0`): every one-loop external invariant is spacelike or lightlike and every
    mass is `≥ 0`. Same Dirac structure, colour singlet and nonzero density. It needs its own H3
    proof (support, decay, Hölder), since a momentum cutoff is outside [H3.2] `mulWeight`.
    `gaussQuarkTarget` stays the H3.1 witness; H3 and the statement of P5.V are unchanged.
- **Q-P5V-F0 — nontrivial conclusion in [P5.V]. DECIDED (lead 2026-12-03): accepted.** P5.V also
  asks for `F ren T 0 i x Q μr ≠ 0` at some admissible point, so the conclusion of P5.1 is not
  `0 − 0 = O(…)`.
- **Q-H1-just — justification of H1 finiteness. DECIDED (lead 2026-12-03).**
  - Keep finiteness as a hypothesis: all orders in P5.F and P5, `K = 2` in P5.1.
  - Cite as justification, in [H1.fin], [P5] and the blueprint:
    - UV: all-order renormalizability ('t Hooft 1971; 't Hooft–Veltman 1972; BRS 1976;
      Breitenlohner–Maison 1977);
    - IR poles of the DIS sum: KLN (Kinoshita 1962; Lee–Nauenberg 1964);
    - PDF operator renormalization: Collins–Soper 1982.
  - These results are not formalized and cannot discharge the hypothesis in Lean.
  - A hypothesis "renormalizable at all orders" would cover only off-shell Green functions. Bridging
    it to `FiniteFor` needs the KLN sum over cuts and the PDF operator results, and it must not
    quantify over every H3 target (B10).
  - For [P5.V], `FiniteFor T 2` is to be proved for the witness by direct one-loop calculation.

## From Agent H, partonic one-loop values (2026-12-03)

- **Q-H1 — Feynman rules of the counterterm vertices `ctQuark`, `ctCurrent`. DECIDED (project
  lead, 2026-12-03): approved as proposed; G.34 uses the same rules.** Renormalized perturbation
  theory with `ψ₀ = √Z₂ ψ`, `Z₂ = 1 + δ₂`, `δ₂ = Σ_j ct (ctQuark f j) a_s^j`
  (Collins; Peskin–Schroeder §10.3): `ctQuark f j` is the vertex of `δ₂ ψ̄ i∂̸ ψ`, Feynman rule
  `+i ct(ctQuark f j) p̸` (p along the fermion flow), so it adds `−ct · p̸` to `Σ` (with
  `−iΣ` = 1PI); `ctCurrent f j` is the vertex of `δ₁^γ e Q_f ψ̄ γ^μ ψ A_μ`, Feynman rule
  `+i e Q_f ct(ctCurrent f j) γ^μ` (same sign as the tree vertex, Q4). Neither carries a
  `μ^{2ε}/S_ε` factor (they renormalize fields, not the coupling). With these, MS-bar finiteness
  of [G.34a] gives `ct (ctQuark f 1) = −ξ C_F S_ε/ε` (Feynman gauge: `−C_F S_ε/ε`), the familiar
  `Z₂ = 1 − a_s C_F ξ/ε`, and the Ward identity gives `ct (ctCurrent f 1) = ct (ctQuark f 1)`.
  (`quarkSelfEnergy`, `disGraphValue`, `partonicDISValue`)
- **Q-H2 — gauge dependence of [G.34a]. DECIDED (project lead, 2026-12-03): approved.** The
  body evaluates the Feynman-gauge loop on the light front and multiplies it by `th.gaugeParam`.
  This uses the exact `d`-dimensional identity `Σ_loop(ξ) = ξ Σ_loop(ξ = 1)` for the massless
  one-loop self-energy (derivation in the [G.34a] docstring: the longitudinal gluon term reduces to
  `−(1 − ξ)` times the Feynman-gauge term via a scaleless tadpole and
  `∫ 1/(l⁴(p − l)²) = −(d − 3)/p² ∫ 1/(l²(p − l)²)`). A direct light-front evaluation of the
  longitudinal term (double `l⁻` pole) is not written.
- **Q-H3 (Agent H series Q-H1–Q-H3; unrelated to the H3 entries Q-H3-decay, -colour, -witness) — sign and normalization of `P⁽⁰⁾` in the check `Z⁽¹⁾ = P⁽⁰⁾/ε`. DECIDED (project lead,
  2026-12-03): `Z⁽¹⁾_qq = −P⁽⁰⁾_qq/ε` (× `S_ε`, Q8), `P⁽⁰⁾_qq = 2C_F[(1+z²)/(1−z)]₊`, `a_s = α_s/4π`,
  `d/d ln μ²` normalization, renormalized PDF = `Z ⊗ f_bare` (R.13).** With
  `f_ren = Z ⊗ f_bare` (`pdfRenEps`) and scaleless bare partonic PDFs, the oracle
  (`scripts/oracle/real_qg.py`) gives `Z⁽¹⁾_{qq} = −2C_F[(1+z²)/(1−z)]₊/ε` (times `S_ε` or not, B20).
  Here `2C_F[(1+z²)/(1−z)]₊` is the standard `a_s`-normalized kernel for `d f/d ln μ² = a_s P ⊗ f`.
  So the check reads `Z⁽¹⁾ = −P⁽⁰⁾/ε` in that normalization. Proposal: state the check with
  `P⁽⁰⁾_{qq} := 2C_F[(1+z²)/(1−z)]₊` and the minus sign; confirm Collins's sign convention.
