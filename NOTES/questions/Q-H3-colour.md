<!-- section: From Agent N, model layer (2026-12-03, PR #15; all decided) -->
- **Q-H3-colour — H3: the target is a colour singlet. DECIDED (lead 2026-12-03); implementation
  after PR #15 (SU(3) model layer).** `amp` is invariant under every global `U ∈ SU(3)` acting on all
  its colour indices at once, leg `j` in the representation fixed by its species: **3** (quark),
  **3̄** (antiquark), adjoint (gluon, ghost, antighost), trivial (eikonal). This is global colour
  invariance only. No Ward identities are imposed on `T`: gauge invariance of the results is kept
  as a **check**, not an input (lead). Convention: which of quark/antiquark carries **3** vs **3̄**
  is fixed by requiring every vertex of the model layer to be an invariant tensor
  (`q̄qg ∝ Tᵃ`, `ggg ∝ f^{abc}`), proved as a consistency lemma. Hard vertices use the
  **all-outgoing** convention (the UFO standard; lead 2026-12-03). The witness `gaussTarget` must
  then carry an invariant colour factor (`δ_{c₁c₂}` on the `q q̄` leg pair, zero on other leg
  lists), so that H3.1 stays proved. (H3, H3.1, G.29)
