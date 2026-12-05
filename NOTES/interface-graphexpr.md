# Interface request: `GraphExpr Γ` API needed by RG.11, RG.12, P4.d1 (Agent I → Agent G)

Context: B18, decided 2026-12-03 (S1). G owns `GraphExpr Γ`, `eval`, `evalD` and
`MomentumRouting`. This note lists what Agent I needs from that API to write `approx` (RG.11),
`regionScale` (RG.12), the RG.13–RG.15b bodies and `regionTermValue` (P4.d1). The names are
proposals. G chooses the representation, and anything below that G's design gives in another form is
fine. Reply on PR #11 or in G's draft PR.

## Needed

**N1. The module.** `GraphExpr Γ : Type` with `[AddCommGroup]`, `[Module ℂ]`. It should be free
on *terms* (for example `Term Γ →₀ ℂ`), so that `approx` can be defined on one term and extended
linearly (`Finsupp.lift` / `Finsupp.lmapDomain`).

**N2. Evaluations.**
- `eval : GraphExpr Γ →ₗ[ℂ] Integrand Γ`: contract, trace, apply `P_i`, then do the `k⁻`
  integrals.
- `evalD : GraphExpr Γ →ₗ[ℂ] (ℂ → ℂ)`: the dim-reg value at `ε`, with `d`-dimensional
  numerators (Q-M3) and G's iterated functional.

If `i x Q μ` enter only through the terms (the projector and the kinematics), then `eval` and
`evalD` need no extra parameters.

**N3. The graph's expression.** `disExpr th ct T Γ i x Q μ : GraphExpr Γ`, with
`disIntegrand … = eval (disExpr …)` (ideally by definition). G.34 should also be `evalD` of it
(plus the counterterm graphs), so that the scheme lemma and P4.d1 use one expression.

**N4. What a term must expose, so that `approx` can act on it.** For a vertex set `A` (the
collinear subgraph `A(R)`), `approx` must be able to:
- **(a) substitute momenta in `H`:** evaluate the factors of the vertices and lines of
  `H = Aᶜ` with every momentum flowing from `A` into `H` replaced by `LC.collinearProj`
  (`k ↦ (k⁺, 0, 0_T)`), while `A` keeps the exact momenta. Momentum conservation inside `H` must
  still hold. One way is a per-term linear map on loop momenta applied to the `H`-factors, built
  from a routing in which each `A → H` inflow is a combination of loop variables; the substitution
  `k ↦ k̂` is linear (`collinearProj` is linear). How G does this is G's choice.
- **(b) insert an operator on an `A`–`H` quark line:** the Dirac projector `γ⁺γ⁻/4` on the `A`
  side, or equivalently `γ⁻γ⁺/4` on the `H` side, placed between the factors of `A` and `H` on
  that line.
- **(c) replace the numerator of an `A`–`H` gluon line:** in Feynman gauge, `−g^{μν}` becomes the
  K-gluon `k^μ n^ν/(n·k)` (`n = wilsonDir`, `n·k = k⁺`, G.41).

  This needs the open Dirac/Lorentz index structure of a term at each half-edge to stay
  accessible until `eval`.

**N5. PDF counterterm inside the approximator** (Collins §10.1.4; P4.d1). For a region `R`, a term
whose `A(R)` part is replaced by the MS-bar kernel `−Z⁽¹⁾_{ab}(ε)` convolved, in the momentum
fraction, with the tree-level `A`. That is, a constructor
`pdfCtExpr (Z : …) (A : Finset (Fin Γ.g.nV)) : GraphExpr Γ →ₗ[ℂ] GraphExpr Γ` (or equivalent)
that `evalD` understands. This lets `approx` include the renormalization of `A`, which is what
makes the counterterms cancel over the regions of a graph ([I.2]).

**N6. Line momenta for RG.12.** For each half-edge `h`, its momentum as a function of the loop
variables, `lineMomentum Γ h : LoopMomenta Γ → LC`, with `k⁻` equal to the on-shell value
([LF.7]) on cut lines. On virtual lines, `k⁻` should be the residue value G uses (G.35b). If several
residue terms appear, tell me which one, or whether `regionScale` should take the maximum over
them.

## What Agent I will write once N1–N6 exist
- `approx T Γ R x Q : GraphExpr Γ →ₗ[ℂ] GraphExpr Γ`: on one term, apply N4 (a)–(c) for `A(R)`
  and N5, then extend linearly.
- RG.13–RG.15b: `eval (Subtraction.… (fun R' => (approx …).toAddMonoidHom) (disExpr …) …)`, with
  their types unchanged; RG.15c re-proved with `map_sub`/`map_sum`; and the P3 instantiation
  (`Subtraction/Remainder.lean`) re-proved through [I.3].
- `regionScale` from N6.
- `regionTermValue = evalD (subtractionTerm … R)`, with the PDF counterterm included through N5.
- The one-loop identity `∑_R regionTermValue + evalD (remainder) = evalD (disExpr)`, from [I.1].
  The lead's wording, "`evalD (C_R)` − the PDF counterterm term", applies if N5 sits outside
  `approx`. Then the counterterm is the `c_R` of [I.2], with `∑_R c_R = 0` to be proved.
