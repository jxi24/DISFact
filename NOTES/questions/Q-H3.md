<!-- section: From Agent H, partonic one-loop values (2026-12-03) -->
- **Q-H3 (Agent H series Q-H1–Q-H3; unrelated to the H3 entries Q-H3-decay, -colour, -witness) — sign and normalization of `P⁽⁰⁾` in the check `Z⁽¹⁾ = P⁽⁰⁾/ε`. DECIDED (project lead,
  2026-12-03): `Z⁽¹⁾_qq = −P⁽⁰⁾_qq/ε` (× `S_ε`, Q8), `P⁽⁰⁾_qq = 2C_F[(1+z²)/(1−z)]₊`, `a_s = α_s/4π`,
  `d/d ln μ²` normalization, renormalized PDF = `Z ⊗ f_bare` (R.13).** With
  `f_ren = Z ⊗ f_bare` (`pdfRenEps`) and scaleless bare partonic PDFs, the oracle
  (`scripts/oracle/real_qg.py`) gives `Z⁽¹⁾_{qq} = −2C_F[(1+z²)/(1−z)]₊/ε` (times `S_ε` or not, B20).
  Here `2C_F[(1+z²)/(1−z)]₊` is the standard `a_s`-normalized kernel for `d f/d ln μ² = a_s P ⊗ f`.
  So the check reads `Z⁽¹⁾ = −P⁽⁰⁾/ε` in that normalization. Proposal: state the check with
  `P⁽⁰⁾_{qq} := 2C_F[(1+z²)/(1−z)]₊` and the minus sign; confirm Collins's sign convention.
