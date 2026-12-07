<!-- section: From Agent N, model layer (2026-12-03, PR #15; all decided) -->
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
