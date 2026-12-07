<!-- section: From Agent N, model layer (2026-12-03, PR #15; all decided) -->
- **Q-UFO — orientation of the UFO vertex rules. DECIDED (lead 2026-12-03): all-outgoing; VERIFIED
  (lead, 2026-12-03).** The model layer (Agent N, PR #15) reads the MadGraph 3.6.0 `models/sm` UFO.
  - **Particles are outgoing.** UFO paper (Degrande et al. 2012, arXiv:1108.2040), Table 4: "By
    convention, all particles are considered outgoing." UFO 2.0 (arXiv:2304.09883, the Vertex class) also says
    "The list of particles outgoing from the vertex".
  - **Spinor slots.** `FFV1 = Gamma(3,2,1) = (γ^{μ₃})_{s₂ s₁}`. The first spinor index contracts
    with `ψ̄`, so particle 2 (`q`) is the `ψ̄` end: the quark **leaves** the vertex there.
  - **Momenta are outgoing too.** UFO 2.0's Table 2 calls `P(μ, N)` the "incoming momentum". But
    MadGraph's own SM vertices are gauge invariant only with `P(μ, N)` flowing **out** of the vertex,
    given `q̄qg = +i G γ^μ Tᵃ` (`GC_11`) and `ggg = −G f(1,2,3) VVV1` (`GC_10`). This is checked by the
    tree-level Ward identity for `q q̄ → g g`, `scripts/oracle/ufo_ward_qqgg.py`:
    `k₁·M·ε₂ ≈ 3·10⁻¹⁷` for outgoing `P`, `0.11` for incoming `P`.
  - **The colour reading is tied to the momentum direction:** quarks in **3** with `Tᵃ` in
    fermion-line order (`ψ̄ Tᵃ ψ`) and outgoing momenta, or quarks in **3̄** (`Tᵀ`) with incoming
    momenta. The script checks both (`--transpose`). The colour-singlet rule (Q-H3-colour) uses
    the first: quark legs in **3**.
  - **Consequence for the code.** With G's half-edge convention (`field h` = species leaving
    `vtx h`, `vertexMom h` flowing out of `vtx h`):
    - slots match half-edges by **equal species**;
    - `p i = +vertexMom h`.

    The committed `Rules.lean` (agent-n-model, 0efa607) uses `p i = −vertexMom h`, which flips the
    sign of `ggg` and of the ghost vertex relative to `q̄qg`. One-loop DIS hides this: no graph has a
    single `ggg` or ghost vertex, and in the gluon self-energy the sign squares away. It would be
    visible beyond.
  - **Check required in PR #15:** a Ward-identity test of the generated rules (this script, or a
    Lean lemma), as well as the colour-invariance lemma. Colour invariance is checked vertex by
    vertex, so it cannot see this relative sign. (G.6, N.R*, GE.14)
