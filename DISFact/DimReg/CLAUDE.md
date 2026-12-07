# DISFact/DimReg (blueprint chapter 2: dimensional regularization, P0)

Look things up in `DISFact/DimReg/INDEX.md` (890 declarations; `grep -n "name\|P0.G4" INDEX.md`).
Do not read the 40–90 KB files whole; use the line from INDEX.

## Central definitions
- `DimReg.WilsonAxioms` [H1], `radialDimReg` [P0] (`WilsonAxioms.lean`): the functional `D` and its axioms.
- `DR.radialDR` [P0] (`Continuation.lean`): continuation by splitting at `ρ₀`. `SplitDR.lean` (P0.S):
  the good-class continuation (B3 repair, "good class" route of PR #28).
- `radialDimReg_eq_lebesgue_of_good` [P0a.4g] (`SplitLebesgue.lean`), `hardLoop_eq_lebesgue` [P0a.4h].
- `DR.splitDR_hardLoop` [P0.H] (`SplitHardLoop.lean`): the general hard loop at `r ≥ 1`.
- `OpenTasks.lean`: the remaining statements of P0 (P0.G1, P0.G4, P0.G4a proved; P0b, P0a.4 TODO).
- `Endpoint*.lean`, `Sphere.lean`: `ε`-continued endpoint and sphere integrals for the G.37 library.

## Files (prefix → role)
- `Radial`, `RadialProduct`, `Sphere`, `Continuation`, `Endpoint*`: radial integrals and continuation.
- `Feynman*`, `ComplexMass`, `MasterIntegrals`: Feynman parametrization, complex masses (E1), master integrals.
- `Split*` (20 files): the good-class construction. `SplitMassless*`, `SplitPieces`, `SplitUV*`, `SplitIR*`,
  `SplitPolar`, `SplitRecurrence`, `SplitHardLoopJ`: the massless hard loop (P0.G4, closed, B28).
  `SplitGaussian`, `SplitMassive`, `SplitBubble*`: other generators.
- `UVSubtraction.lean`: option (iii′) subtractions (B12). `WilsonAxioms.lean`: H1 axioms.

## Conventions
- `d : ℂ`, `d = 4 − 2ε`; limits `𝓝[≠] (0:ℂ)`; real `d` is a special case (Q0). The functional is linear and
  meromorphic in `ε` on the good class only (B3): state results for the good class, not all integrands.
- Helper lemmas: ID `P0.<tag>` (e.g. `P0.G4.h74`); a new helper gets the next free tag in its file.
- Heavy files (`Continuation`, `SplitHardLoop`, `RadialProduct`): add new lemmas in a new file; a build of
  one of these is slow. Check `PROGRESS.md` for what is proved.

## NOTES that usually matter
Blockers B3 (long; read the decision paragraphs), B11, B12, B17; questions Q0, Q2, Q8, Q-M2, Q-M3.
Plan: `NOTES/plan-dimreg-open-tasks.md`; design: `NOTES/design-dimreg.md`, `NOTES/design-dimreg-dis-class.md`.
