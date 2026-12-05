# Archived questions (settled entries, moved verbatim from NOTES/questions.md)

## Decided 2026-12-02 (from the wave-1 agent reports)

- **Q-D1 (cut lines):** integrate against an on-shell cut measure `cutMeasure Γ` (TODO-def) in H4,
  H5, R.15 and P3.
- **Q-D1b (double counting):** `target_side` in `IsDIS`/`IsPDF`.
- **Q-D2:** labelling factor `1/(nV!·nH!)` in graph values.
- **Q-D3:** `attach_not_cut`: no A–H line is a cut line.
- **Q-D4 / Q-RG17:** multi-scale H4/H5 (B7).
- **Q-D5:** partonic values are `CoeffFn`-valued.
- **Q-D6:** orders count powers of `g_s/(4π)`. The one-loop milestone is `k ≤ 2`.
- **Q-A1 (B3):** separate UV/IR continuation.
- **Numerator algebra:** Peskin App. A.3–A.4 (B8).
- **P0.5:** the unused pole hypotheses are dropped.

Recorded in `NOTES/design-qd.md` and `NOTES/design-dimreg.md`.

**Note (Agent B, R.4):** `IsPurePole.eq_of_sub_analyticAt` concludes equality everywhere only
because Lean sets `0^(negative) = 0`. If `IsPurePole` is ever restricted to a punctured
neighbourhood, R.4 must conclude equality on that neighbourhood.

**Decision (project lead, 2026-12-02, B9):** H2's pure-pole clauses are local, [R.1a]
`IsPurePoleNear` (agreement with a global `IsPurePole` on a punctured neighbourhood of 0).
`IsPurePole` itself and R.4 are unchanged.

## Decision on B11 (project lead, 2026-12-02)

- **Dim reg in the main theorem:** option (a). The main theorems use the construction
  `radialDimReg`, not an arbitrary `DimReg` obeying Wilson's axioms (the axioms do not determine
  graph values containing the target amplitude or Minkowski propagators). Supersedes
  `NOTES/design-dimreg.md` §4 "the main theorems stay general".
- **Wick rotation:** none. `k⁺, k⁻` stay real integrals with `+i0` propagators; only the transverse
  integral is continued (consistent with the blueprint's dim-reg step 5 and with the `k⁻`-first
  light-front form of `NOTES/design-lightfront.md`).

## From Agent G, light-front O1/R1 report (2026-12-03, `NOTES/report-agent-G-O1.md`)

- **Q-G1 — LSZ for on-shell external lines in phase C. DECIDED (lead 2026-12-03): the standard
  convention.** Each on-shell external or cut line gets a factor `√R`. External-leg self-energies
  are amputated (not included as insertions); counterterm insertions on external lines likewise.
  For massless quarks and gluons in dim reg the on-shell self-energy is scaleless (`δZ_OS = 0`), so
  each such leg contributes `½(δZ_OS − δ₂^{MS-bar}) = −½ δ₂^{MS-bar}`, a pole that is UV in form and
  IR in origin. Original question: Self-energy and counterterm
  insertions on an on-shell massless external partonic line, and on the cut line next to the cut,
  give a propagator `1/(p² + i0)` at `p² = 0` (on the cut line, times `δ⁺(p²)`). These are
  ill-defined pointwise. Which convention do G.37/G.38 use? Proposal (standard massless MS-bar):
  such graphs are amputated; the loop on the external line is replaced by the on-shell residue
  factor (scaleless, 0 in dim reg), and each external line keeps half of its field counterterm.
  (`partonicDISValue`, `partonicPDFValue`, `disGraphs`)
- **Q-G2 — one-loop instantaneous terms. DECIDED (lead 2026-12-03): adopted.** They are defined
  as 0 in `disGraphValue` (scaleless pointwise in `l⁺`; covariantly a massless tadpole). Their role
  in `disIntegrand` stays tied to B12; **resolved by B12 option (iii) (lead 2026-12-03): dropped in
  `disIntegrand` too** (G.35 docstring). Original question (report §4.3): The `γ⁺p²/(2p⁺)` pieces of the
  R1 split leave single-denominator terms whose `l⁻` integral still decays only like `1/l⁻`.
  Proposal: define them as 0 in `disGraphValue` (their covariant dim-reg value: zero-mode
  coefficient times the massless tadpole). Their treatment in the 4-dimensional `disIntegrand`
  depends on its integrand-level UV subtraction (B12). (`disGraphValue`, `disIntegrand`)
