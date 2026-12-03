# Wave 3 plan: phase-C graph values, approximators, scheme constants (2026-12-03)

Written by the orchestrator session after PRs #5–#10 merged. It applies the decisions of
2026-12-03 and changes no statement. Earlier waves: `NOTES/design-dimreg-dis-class.md` §7 (J, K,
G O1), then J2, L, M and G checkpoint 2.

## Where things stand
- **Infrastructure on `main`:**
  - complex masses (E1): `ComplexMass`, `propagatorIntegrandC`, and the E1 products [P0.FP.E16–E20];
  - Feynman parameters and `r = 0` products [P0.FP];
  - sphere and `ε`-continued endpoints (E2) [K];
  - light-front loop variables, `cutMeasure = volume`, cut factors and the residue lemma
    [LF.6–LF.12, G.35b];
  - the Dirac model for every `d` [F1.M];
  - `ctCurrent` with the one-loop Ward identity [W.1] (W.1b TODO);
  - R.15 restated.
- **Decisions applied here:**
  - B12: fixed R.15, option (iii), Q-M3 (`d`-dimensional Dirac algebra in the subtractions).
  - B12.5: moved forward.
  - B15: contour deformation (b′), REVISIT.
  - B16: F1 and `se_finite`; mass counterterm deferred.
  - B17: phase T.
  - Q-G1: LSZ factor √R per leg; massless legs give −½δ₂^MS̄.
  - Q-G2: instantaneous terms = 0.
  - Cut-line rule: solve δ⁺ for the non-coordinate component.
  - Conventions Q0–Q17 are all decided.
- **Still TODO-def:**
  - graph values: G.34 `disGraphValue`, G.34a `quarkSelfEnergy`, G.35 `disIntegrand`,
    G.36 `pdfGraphValue`, G.37 `partonicDISValue`, G.38 `partonicPDFValue`;
  - regions: RG.11 `approx`, RG.12 `regionScale`, P4.d1 `regionTermValue`;
  - other: H2.d5 `couplingPow`, A.1 `coeff`.

## Decision during the wave
- **B18 (Agent I, PR #11), decided by the project lead on 2026-12-03: S1, owned by G.**
  - G adds:
    - `GraphExpr Γ`: factorized Feynman-rule terms, before contraction and before the `k⁻`
      integrals;
    - `eval : GraphExpr Γ →ₗ Integrand Γ` and `evalD : GraphExpr Γ →ₗ (ℂ → ℂ)`;
    - `MomentumRouting`.
  - G.35 is `eval disExpr` and G.34 is `evalD disExpr` plus the ct graphs.
  - I retypes RG.11 to `approx : GraphExpr Γ →ₗ GraphExpr Γ`.
  - The RG.13–15b bodies become `eval (… approx disExpr)`.
  - P4.d1 is `evalD(C_R)` minus the PDF-ct term.
  - H4, H5, RG.15c and P3 are unchanged.

## Phase C scope (unchanged)
- On-shell collinear massless target partons, `k = (ξP⁺, 0, 0_T)`, all transverse integrals at
  `r = 0`, Feynman gauge, massless quarks.
- Phase C has no non-pinch ring zeros (G's O1 outcome (i)), so the B15 deformation is the
  identity there. Its construction is only needed for targets with timelike legs.

## Agents

### G (continues): real-target integrand and graph values (G.35, G.34, G.36)
1. **G.35 `disIntegrand`.**
   - Light-front form: `k⁻` by residues (G.35b) or by the cut δ⁺ (LF.9–LF.12).
   - Target-leg momenta stay 4-dimensional and real.
   - Numerators use `d`-dimensional Dirac algebra (Q-M3).
   - Instantaneous terms are dropped (Q-G2); counterterm graphs map to 0.
   - Integrand-level UV subtractions are the tuned fixed-`l⁺` transverse asymptotes of option
     (iii), each with an IR mass per subgraph type.
   - **B15 (b′):** on a deformed contour near non-pinch ring zeros, in the internal loop's
     transverse variable, on the `i0` side. At one loop this is one variable `u = |l_T − c|²`
     with a rectangle detour; the Jacobian goes in the integrand, which stays a function of real
     `ℓ`.
   - If the deformation cannot be written without changing a statement, stop and write it up
     in B15.
2. **G.34 `disGraphValue` and G.36 `pdfGraphValue`.** The integration order is:
   - `l⁻` by residues or the cut δ;
   - `l_T` with `radialDimReg`;
   - `l⁺` with its endpoints continued in `ε` (E2).

   Q-G1 LSZ applies. Blob legs are 4D Lebesgue integrals.
3. **Cauchy lemma.** The deformed integral equals the `η → 0` limit of the real-contour one
   (rectangle Cauchy).

Output: a PR with these definitions. Prove the lemmas that follow from them, and add
`sorry` + TODO rows only where a proof is long.

### H (new): partonic one-loop values and the textbook check (G.37, G.38, G.34a)
1. **G.34a `quarkSelfEnergy`:** one loop, massless, off-shell `p² < 0`, with the `ctQuark`
   insertion. Evaluate it with J2's products and show `se_finite` holds for MS-bar `δ₂`.
2. **G.37 `partonicDISValue`:** quark target at `g_s⁰` and `g_s²`, i.e. Born, virtual vertex and
   real emission `γ*q → qg`. Gluon target: `γ*g → qq̄`. Use `CoeffFn` values (Q-D5), Q9
   projectors, and the LF.11/LF.12 struck-quark weight.
3. **G.38 `partonicPDFValue`:** one-loop partonic PDF graphs with the Q7 eikonal rules.
4. **Checks**, stated for `radialDimReg`:
   - `Z⁽¹⁾_{ab} = P⁽⁰⁾_{ab}/ε` (Collins normalization, Q3/Q8);
   - the MS-bar one-loop coefficient functions `C⁽¹⁾_{2,q}` and `C⁽¹⁾_{2,g}` match the textbook
     ones;
   - the one-loop counterterms are `S_ε` × pure pole.

Before writing G.37, agree the shared Feynman-rule helpers (propagators, vertices, numerator
traces) with G through their PRs. Whoever lands first owns them, and the other rebases.

### I (new): approximators and region terms (RG.11, RG.12, P4.d1)
1. **RG.11 `approx`:** the collinear projection on light-front variables
   (`design-lightfront.md` §5, Q13). The hard-part momentum becomes `(k⁺, 0, 0_T)` (G.41), with
   the spinor projector and the `−g` → `n` gluon replacement.
2. **RG.12 `regionScale`.**
3. **P4.d1 `regionTermValue`:** the dim-reg value of `C_R Γ` built from the same integrand as the
   remainder (option (iii)), with the MS-bar PDF renormalization at `μ_f` included.
4. **The subtraction identity at one loop:**
   `∑_R regionTermValue + DR[remainder] = DR[disIntegrand]` (the P4.d1 docstring claim).

Work against the G.35 signature; its body is G's. Rebase once G lands.

### M (continues): B12 next-PR plan, items (1) and (4)
1. **The closed-form constants `B_γ/A_γ`** (vertex, quark self-energy) of the tuned subtractions,
   in `d`-dimensional Dirac algebra.
2. **B12.5:**
   - the real-target cut-line convention for G.34/G.35 (self-energy and counterterm insertions
     on the cut quark line);
   - whether H5 `integrable` is stated per sum of cuts of each forward graph.

   This is a report with a recommendation; any statement change needs the lead.
3. **Items (2) and (3)** (the scheme lemma, and the R.15 and W.1b proofs) wait for G.34/G.35.
   Start them once G's PR lands.

## Later (not started in this wave)
- **Free agents** (J2, L) are available for:
  - H2.d5 `couplingPow`;
  - P0a.4 `radialDimReg_eq_lebesgue`;
  - P0b.
- **Phase T:** E2 at `r ≤ 2`, E3, R2, R3, B15 REVISIT, B17.
- **B3:** after the massless case works.

## Rules for every agent (as before)
- Start from current `origin/main`, on a branch named `agent-<x>-<topic>`.
- Never change H1–H5, `dis_factorization*`, or approved definitions without asking. Never use
  `axiom`, `admit`, `native_decide` or `implemented_by`.
- Use `scripts/lake-capped.sh build` (ICER is not reachable from cloud sessions).
- Push every passing commit. Open the PR early as a draft with a "Status and how to resume"
  section, and update it at each milestone and before any usage-limit stop.
- Start every GitHub reply with "Agent X:". Agents post through the lead's account.
- Don't merge. The lead merges.
