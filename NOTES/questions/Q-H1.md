<!-- section: From Agent H, partonic one-loop values (2026-12-03) -->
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
