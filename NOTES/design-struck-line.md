# Struck (cut) quark line: self-energy and counterterm next to the cut (B93 (A), B94 item 2, B95 (A))

Decisions: project lead 2026-12-22. Labels: **[S]** `scripts/b93_struck_check.py`, `scripts/b94_pole_check.py` (they re-implement
the rules, they do not run the Lean evaluator); **[P]** paper; **[L]** Lean.

## 1. Rule
Let `p` be the on-shell momentum of the cut line along the fermion flow, `l` the gluon's, `s = p − l` the loop quark's.
Every on-shell line has a factor `√R` (Q-G1), so each insertion next to the cut counts **½**. The residue follows from [P][S]
- counterterm: `p̸ (i c p̸)(i p̸/p²) = −c p̸`, `c = ct(ctQuark f 1)`;
- self-energy: `p̸ s̸ p̸ / p² = l̸ + p̸ (s² − l²)/p²`; the bracket gives scaleless tadpoles and is dropped. What is left is regular at `p² = 0`.

Both are one rule on the quark lines ([GE.11g] `LineRes`), vertices and gluon line unchanged:
| Line | Numerator over denominator, old | New |
|---|---|---|
| cut line | `p̸` (positive energy) | `±1`: `+` if the flow crosses from left to right (B49 orientation) |
| uncut on-shell line | `i p̸/(p² + i0)` | `i` (conjugated right of the cut) |
| loop quark (self-energy only) | `i s̸/(s² + i0)` | `i l̸/(s² + i0)` |

## 2. Definitions, old → new
`onShellInsertion` [GE.E27b] is unchanged as a test. Only the value on `onShellInsertion` terms changes; it was `0` everywhere.
| Definition | New value on on-shell insertions |
|---|---|
| [GE.12] `Term` | new field `res : half-edge → Option LineRes`, default `none`; never set in an expression |
| [GE.E10a] `quarkLineMat`, [GE.E22] `quarkLineD` | read `t.res`; unchanged for `none` |
| [GE.E27q] `struckLines`, [GE.E27r] `struckCt`, [GE.E27s] `struckSE` (new) | find the insertion (`gPower = 2`), return the term with the rules of §1 |
| [GE.14] `termEval` | [GE.14r] `struckEval`: self-energy, `ξ = 1`: `½ (lim termEvalAt t' − Σ uvSub rays of t')`; otherwise `0` |
| [GE.15d] `termEvalDBare` | [GE.15r] `struckValueD`: cut-line `ctQuark`, `ξ = 1`: `½ ×` tree value of `t'`, i.e. `−½ c ×` Born; self-energy `0` (scaleless) |
| [R.15a.d1b] `termUVValueD` | [R.15a.d1r] `struckUVValueD`: self-energy, `ξ = 1`: `½ ×` the `uvSub` values of `t'`; otherwise `0` |
| [G.37.E33] `disOneLoop` | [G.37.E32r] `disCutCt`: cut-line `ctQuark`, `ξ = 1`: `½ ×` endpoint value of `t'`; otherwise `0` |

- (a) Counterterm graphs keep 4-d value `0`: [R.15a.d1b] puts their whole value on the UV side.
- Partonic side: `treeResidue` [G.37.E22] counts the two external legs only, so the cut line is not counted twice. The two cut-line graphs
  give `−½ c` each, `−c = +(1/2ε) g²C_F/(8π²)` for the pair, as in Collins (9.52). Partonic PDFs have no such graph at order two.
- (b) The `uvSub` entry is the existing one ([GE.19a], kind `selfEnergy`), with inputs [GE.E30], [GE.E30a] of `t'`.
- (c) Gluon and ghost cut lines: not needed at `k ≤ 2`, unchanged. A cut gluon or ghost off the target already costs `g²`, and an
  insertion on it another `g²`; a cut target–target line has its uncut part at the target, which [GE.E27b] excludes.
- Region terms: the same rule on the approximated term (substitutions, projections and `hardPlus` are kept), so `T_R` of the
  cut-line graph is `−½ c × T_R` Born.

## 3. Gauge parameter: Feynman gauge only for now
- For `ξ ≠ 1` all new values (4-d, `uvSub`, cut-line counterterm, partonic) keep the old value `0`.
- Self-energy: the gauge part reduces to `1/(l²)²` tadpoles, whose `l⁻` integral has support at `l⁺ = 0`; a pointwise integrand in
  `(l⁺, l_T)` cannot carry their UV pole, and `struckSE` with the covariant gluon numerator would be wrong.
- Counterterm: the algebra `p̸p̸p̸ = p² p̸` holds for every `ξ`, but without the `uvSub` partner it would leave a pole in [R.15a.3] (B95).
- The one-loop theorems [P5.F], [P5.1], [P5.V] assume `gaugeParam = 1`. At `ξ ≠ 1` the pole of `disSum` found in B94 item 2 is not repaired.

## 4. Checks [S]
- Algebra of §1: error 1e-15.
- Sum over cuts at `l_T = z p_T + δ e`, off-shell spectator depending on `k⁻`: real `+7.6e8`, virtual (½ + ½) `−7.6e8` at `δ = 1e-4`;
  the sum stays bounded (30, 32, 32 at `δ = 1e-1 … 1e-3`; round-off below), for quark and antiquark flow. Integrable.
- UV: the virtual integrand has `−a ∫ dl_T²/l_T²`, `−½ a` per side, i.e. `+½ δ₂` per side with `δ₂ = −a/ε`; the cut-line `ctQuark` is `−½ δ₂`.
- Finite part: the bare value is 0 and the compensator `C = ∂_ε A_ε` is computed from the same `d`-dimensional integrand (`A ∝ 1 − ε`),
  so the `uvSub` value is the pure pole up to `O(ε)` ([G.35s.5]). Dropping the tadpoles changes no dim-reg value. No convention is left open.
- Sum of all k = 2 poles: `+δ₂` before, `0` after (`b94_pole_check.py`, ledger (3)).

## 5. Consequences in Lean
See the last section for the status of each lemma.
- [R.15a.3.p2h] `evalD_disExpr_ct_of_not_mem_labellings`: false for the cut-line `ctQuark` graphs.
- [R.15a.3.p2f], [R.15a.3.p2e], [R.15a.3.p2]: false as stated (the sum is `−δ₂ (Born − T₀ Born)`). To be restated on the other branch:
  the cut-line graphs move to the [R.15a.3.p3] side, where the `+½ δ₂` per side cancels them.
- [R.15a.3.p3]: also changes meaning (it now contains the struck `uvSub` values) and must take the cut-line graphs in the same restatement.
  [R.15a.3] itself keeps its text.

## 6. Status in Lean
- **B99 (OPEN):** the checks of §4 hold for the exact graph; for its region term `T_{T}` the virtual integrand is `0` at `l⁺ ≠ 0` and the
  real cut is left alone.
- [R.15a.3.p2h] restated with `hcut` (no on-shell insertion) and proved, in the merge on `lead/collins-target-legs`.
- Proved: all other users of the value 0. Lemmas that need "the pre-integrand vanishes" now ask it for every choice of rules (`Term.withRes`).
- Checks (`Assembly/StruckLineCheck.lean`): `struckCt_ctCutLeft`, `chainMatTD_ctCutLeft` (chain with rules = `−1 ×` the bare chain).
- Not in Lean: boundedness of the real + virtual sum near `l_T = z p_T` (script only), hence H5 `integrable` for the struck graph.
- `UVCancel.lean`, `UVCancelNonCt.lean` (not edited here, B62 owner): `termEvalDBare_of_preIntegrandD_eq_zero` must ask `h0` for every `withRes`,
  and [R.15a.3.p3.h2] has `struckUVValueD D u ε` in place of `0` on on-shell insertions. Neither has users yet.
- [P4.h7], [P4.h8] helpers (not edited here either): `termEvalD_eq_zero_of_breakpoints` needs `t.kin.pdf.isSome`; `bornHandbag_pairHardMatD`,
  `bornHandbag_preIntegrandPPT`, `bornHandbag_preIntegrandPPT_density` need `t.res e = none`, `u.res e = none` (`rfl` at every caller).
