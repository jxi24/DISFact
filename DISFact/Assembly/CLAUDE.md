# DISFact/Assembly, Renorm, Subtraction, Ward (chapters 4, 6, 7, 8) and Main

Look things up in the `INDEX.md` of each folder. `Assembly/INDEX.md` is about 1 MB (over 500 files): use only `grep -n` on it.

## Assembly (ch. 8)
- `Coefficient.lean` [A.1–A.3]: `coeff`, `coeff_regular`, `coeff_zero_gluon`.
- `FactorizeRemainder.lean`: `regionTermValue` [P4.d1], first part of [R.15a.3]. `Factorize.lean`: `F_eq_remainder_add_regionTerms` [R.15] (restated, B12),
  `tendsto_sum_regionTermValue` [P4], `oneLoop_bound_of_R15_P4_P3` [P5.1a].
  `MatchingSplit.lean` [P5.S.*]: the same argument split into matching and power counting.
  `GraphRemainder.lean` [P5.S.4–6, h1–h12]: [P5.1] from [P5.S.d2] in place of H4 and H5. `DISFact/Main.lean`: `dis_factorization`
  [P5], `dis_factorization_feynmanGauge` [P5.F], `dis_factorization_oneLoop` [P5.1] (the milestone).

## Renorm (ch. 4) — `DISFact/Renorm/`
- `MSbar.lean` R.1–R.10: `IsPurePole`, `msbarFactor` `S_ε`, pole parts, `CoeffFn`, `conv` (Mellin convolution).
- `Hypotheses.lean`: H2 `MSbarScheme.Valid`, H1 finiteness `MSbarScheme.FiniteFor` [H1.fin].
- `PDF.lean`: `pdf` [R.11], `F` [R.12]; `Laurent.lean`: R.16–R.18; `Vacuity.lean`: the pure-pole defect (B9).

## Subtraction (ch. 7) — `DISFact/Subtraction/`
- `Identity.lean` P2: `subtractionTerm`, `remainder`, chain expansion (abstract, over any poset of approximators).
- `Remainder.lean` P3: `remainder_bound`; `RemainderAbstract.lean`: abstract bounds.

## Ward (ch. 6) — `DISFact/Ward/`
- `Eikonal.lean` P1a, `WardIdentity.lean` P1b, `CurrentWard.lean` W.* (`Z₁^γ = Z₂` at one loop, EM current counterterm F1).
- Graph-level Ward identity (P1) is incomplete in QCD (B5). At `k = 1` [P4] proves its own Ward step
  (`Assembly/OrderOneWardMatch.lean`); `k = 2` needs one too.

## Conventions
- MS-bar: `S_ε = (4π)^ε/Γ(1−ε)`, counterterms `S_ε^j` × pure pole (Q8, amended by B20 (a): `g₀ = μ^ε Z_g g(μ)`).
- Main theorems carry `0 < μr`, `0 < μf` (Q16) and the factor `x` for `F2` (B26). Never weaken them.
- Open in this area: [P5.V.1], [R.15c.1], [R.15c.4] ([R.15c.3] is withdrawn, B135); check `PROGRESS.md`.

## NOTES that usually matter
Blockers B4, B5, B6, B9, B12, B16, B20, B26; questions Q3, Q8, Q15, Q16, Q-H1, Q-H3 (`NOTES/*/INDEX.md`).
