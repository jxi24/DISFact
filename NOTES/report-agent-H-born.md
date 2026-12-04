# Agent H: Born normalization check for G's evaluator (Q-G5), 2026-12-03

Checked against PR #14 at e6d1fc7 (`DISFact/Graphs/GraphExpr.lean`, [GE.E7]–[GE.E15], [GE.14]).
Decisions used: Q-G4 (`T.amp` unamputated), Q7 (operator definition of the PDF), Q9 (hadronic
tensor and projectors).

## Target values

Write `Φ_{ij}(k) = ∫ d⁴z e^{ik·z} ⟨P|ψ̄_j(0) ψ_i(z)|P⟩` (colour summed), so that Q7 gives

  f_q(ξ) = ∫ d⁴k/(2π)⁴ δ(k⁺ − ξP⁺) tr[(γ⁺/2) Φ(k)]

(from `∫ dw⁻/(2π) e^{−iξP⁺w⁻}` acting on `e^{−ik⁺w⁻}`; dimensionless as it must be). The Born
(handbag) term of `W^{μν} = (1/4π) ∫ d⁴z e^{iq·z} ⟨P|j^μ(z) j^ν(0)|P⟩` is

  W^{μν} = (1/4π) e_q² ∫ d⁴k/(2π)⁴ tr[γ^μ (k̸ + q̸) γ^ν Φ(k)] 2π δ⁺((k + q)²).

At leading power, `(k + q)̸ → q⁻γ⁺` and `2π δ⁺((k + q)²) → 2π δ(k⁺ − xP⁺)/(2q⁻)`. This gives
`−g_{μν}W^{μν} = e_q² f_q(x)` and `P_μP_νW^{μν} = 0`. The Q9 projectors then give
`F₂ = x e_q² f_q(x)`, `F_L = 0`, i.e. the required `F₂⁽⁰⁾ = x Σ e_q² f_q`.

## G's evaluator, factor by factor (DIS Born graph)

| Factor in `termEval` | Value | Needed | OK? |
|---|---|---|---|
| `1/(4π)` in [GE.E13] | `1/(4π)` | hadronic tensor (Q9) | yes |
| `(2π)^{−4·loops}` in [GE.E15] (the one target loop) | `(2π)^{−4}` | `d⁴k/(2π)⁴` | yes, given the `Φ` normalization above for `T.amp` |
| cut Jacobian [GE.E14a], `π θ(p⁺)/p⁺` | `∫ dk⁻ 2π δ⁺((k + q)²)` | `2π δ⁺` per cut line | yes |
| current vertices [GE.E9], `e = 1` | `(+iQ_f γ_ρ)(−iQ_f γ_ρ')` | `e_q²` | yes |
| cut quark line [GE.E10] | `K̸` | `K̸ · 2πδ⁺` | yes |
| projector [GE.E7] | slots `basisSlot ρ` insert `γ_ρ` (lower index), weights use `−g^{ρρ'}` and contravariant `P^ρ` (`cvec`) | contraction with upper-index tensors | yes |
| labelling `1/(nV!·nH!)` | Born has trivial automorphisms | sum over labellings gives `1` | yes |
| target factor [GE.E11] | `T.amp` | `Φ_{ij}(k)` with row `i` = Dirac index of the quark that leaves `T` on the left | **to be stated**: the G.29/Q17 docstring does not fix the index orientation or the `∫ d⁴z e^{ik·z}` normalization of `T.amp` |

Conclusion: the DIS Born graph comes out as `F₂⁽⁰⁾ = x e_q² f_q(x)` at leading power, with `f_q`
defined as above in terms of `T.amp`. No factor is wrong in the DIS Born evaluation.

## Problems found (PDF side; the check cannot close in Lean yet)

1. **`preIntegrand` ([GE.E13]) applies `1/(4π)` and the photon weights to every term**, PDF terms
   included. PDF graphs have no photon vertices, so the result is `(1/4π) Σ_{ρρ'} w_i(ρ, ρ')` ×
   (the PDF integrand). That is wrong. The `1/(4π)` and the projector should apply to DIS terms
   (`kin.pdf = none`) only.
2. **`pdfOp` vertices and eikonal lines give `0` in `termEval`** (`slotKinds` has no rule;
   `lineFactor .eikonal = 0`). So the tree PDF graph evaluates to `0`, and `F₂⁽⁰⁾ = x Σ e_q² f_q`
   cannot be checked against G's `pdfExpr` yet. To reproduce `f_q(ξ)` above with the evaluator's
   `(2π)^{−4}` per loop:
   - the pair of operator vertices contributes `γ⁺/2` **once** (not once per side) and colour `δ`;
   - the **cut** eikonal line contributes `δ(k⁺ − ξP⁺)`, with no `2π` and no `1/(2k⁺)` Jacobian
     (it is the `∫ dw⁻/(2π)` of Q7, not a `2πδ⁺(p²)`);
   - an **uncut** eikonal line contributes `i/(n·p + i0)` left of the cut and `−i/(n·p − i0)` right
     of it, with vertices `±i g_s T^a n^μ` (Q7).
3. **`termEvalD` is still `sorry`**, so the check of [G.37]/[G.38] against `evalD` waits for it.

Once (1) and (2) are fixed, the Lean statement of the check is
`∑_{Γ ∈ disGraphs nf 0} termEval(disExpr Γ) → x Σ_q e_q² ∑_{Γ ∈ pdfGraphs nf q 0} termEval(pdfExpr Γ)`
at leading power. Until `T.amp`'s convention is stated, it is an identity between the two
integrands at `k⁺ = xP⁺`.

## Update 2026-12-04: status after G's 76aaee3, and the statement to add with GE.15

- **G's fixes (76aaee3, on #14):**
  - `1/(4π)` and the photon weights apply to DIS terms only;
  - the operator pair gives `(γ⁺/2)[hR, hL]` once;
  - eikonal vertices and lines follow Q7;
  - the cut eikonal `δ(k⁺ − ξP⁺)` is imposed in the integration stage.

  This matches the ledger above. The pointwise 4D `termEval` of a PDF term is `0` by design (the `δ` sits on an integration variable), so the check goes through `evalD` (GE.15).
- **Statement to add when GE.15 lands** (ID **H.B1**, file `DISFact/Graphs/BornCheck.lean`,
  `sorry` + TODO row until proved):

```lean
/-- **[H.B1] Born normalization check (Q-G5)**: at `g_s⁰` the DIS sum is, at leading power,
`F₂⁽⁰⁾ = x Σ_f e_f² (f_q + f_q̄)` with the bare tree-level PDFs of [H2.d3] (Q9 LO, Q-G29). -/
theorem born_check (ren : MSbarScheme th radialDimReg) (T : TargetSubgraph th.nf)
    (hT : T.CollinearScaling) {x μr : ℝ} (hx₀ : 0 < x) (hx₁ : x < 1) (hμr : 0 < μr) (ε : ℂ) :
    Tendsto (fun Q => ren.disSum T 0 .F2 x Q μr ε) atTop
      (𝓝 ((x : ℂ) * ∑ f, ((th.charge f : ℝ) : ℂ) ^ 2 *
        (ren.pdfBare T 0 (.quark f) μr ε x + ren.pdfBare T 0 (.antiquark f) μr ε x)))
```

  Notes:
  - `g_s⁰` graphs have no loop other than the target legs, so neither side depends on `ε`.
  - The limit `Q → ∞` is needed: `disGraphs nf 0` also contains blobs with more legs (both currents on different quark lines), which are power suppressed. The handbag is exact only at leading power (`x_N → x`, `K̸ → q⁻γ⁺`).
  - Requires the antiquark operator rule, which G still has marked as `0`.

## Update 2026-12-04 (b): antiquark target (Q-G8), and the statement in Lean

Partonic-values agent (takes over from Agent H on PR #12).

**Antiquark ledger** (Q-G8 decided by the project lead, 2026-12-04; from H's check on #24,
comment 7410211481). On antiquark-left legs `[(.antiquark f, true), (.quark f, false)]`:

| Factor | Value | Needed | OK? |
|---|---|---|---|
| target factor | `Φ̄_{ij}(k) = ∫ d⁴z e^{ik·z} ⟨P|ψ_j(0) ψ̄_i(z)|P⟩`, row `i` = Dirac index of the antiquark leaving `T` on the left | partonic `Φ̄_{ij} ∝ v_j v̄_i = (v v̄)_{ji}` | yes (G.29 docstring, cccd049 on #24) |
| DIS chain | `Σ_{ab} X_{ab} Φ̄_{ab}`, `X = γ^μ (k̸ + q̸) γ^ν`: row of `X` pairs with row of `Φ̄` (transpose of the quark contraction `Σ X_{ab} Φ_{ba}`) | `Σ v̄(k) X v(k)` | **missing**: `openChain` [GE.E24] starts only from a quark leg leaving `T` on the left, so `termEvalD` of the antiquark handbag is `0` |
| cut line | `K̸`, no extra sign (`Σ v v̄ = p̸` like `Σ u ū = p̸`; no closed fermion loop) | `K̸ · 2πδ⁺` | yes |
| operator rule | `s · (γ⁺/2)[hL, hR]`, `s = antiquarkOpSign = +1` [GE.E13a], [GE.E13b] | `f_q̄ = ∫ d⁴k/(2π)⁴ δ(k⁺ − ξP⁺) Σ_{ab} (γ⁺/2)_{ab} Φ̄_{ab}` | yes |

So at leading power `−g_{μν}W^{μν} = e_q² f_q̄(x)`, `P_μP_νW^{μν} = 0`, and `F₂ = x e_q² f_q̄(x)`
with `s = +1`: the DIS side agrees with the tree-level normalization `f⁽⁰⁾_{q̄/q̄} = δ(1 − ξ)`.

**Lean.** [H.B1] `BornCheck.born_check` is stated in `DISFact/Graphs/BornCheck.lean` (TODO,
`sorry`), in the form drafted above. To prove it, the evaluator needs, on #24:
1. PDF terms in `termEvalD` (the `pdfOp` pair and the cut eikonal `δ(k⁺ − ξP⁺)`), after B22 (a);
2. the antiquark-left DIS chain (row above);
3. the tree-PDF ↔ `f_q` lemma (B22 (a) check that `pdfGraphs nf (.quark f) 0` holds the tree graph).

**B25 (new, `NOTES/blockers.md`).** The Q9 statement "LO `F₂ = x Σ e_q² (f_q + f_q̄)`", which
[H.B1] checks, is incompatible with the main theorems' `F − Σ conv C (pdf)` for `i = F2`, since
`conv` has no factor `x`. Recommendation: the `F2` slot computes `F₂/x` (option (a)). [H.B1] is then
restated with `F₂/x`.
