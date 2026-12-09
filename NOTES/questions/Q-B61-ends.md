- **Q-B61-ends — Which ends of the attachment lines does a quark pair projection name? DECIDED (a), work open (project lead, 2026-12-09).**
  Agent (agent-r15c1-proof), 2026-12-09, found while implementing B61 option (a).
  - [RG.11.d8] `approxTerm` builds `addPair (.quark (pair hl) (pair hr))` with `hl`, `hr` the
    quark attachments [RG.11.d9] (`vtx h ∈ A`, the `A` ends), so it stores the **`H` ends**; its
    docstring says "the quark pair projection on their `H` ends". [GE.11d] ("Dirac indices at
    `hL`, `hR`", `A ↦ (γ⁻/2) tr(γ⁺A/2)`) reads consistently with `H` ends.
  - [GE.E10c] `pairFactor (.quark hL hR)` says `hL`, `hR` are the **`A` ends** and puts
    `(γ⁻/2)` on `[pair hL, pair hR]` (meant: the hard ends) and `L_R (γ⁺/2) L_L` on `[hR, hL]`.
  - Together: for the handbag region term (`pairProj = [.quark 3 4]`, `H` ends at the currents)
    the 4-d [GE.14] contracts `γ⁻/2` with the target's Dirac indices (`T.amp`) and `γ⁺/2` with the
    hard part, the reverse of Collins's `tr(H γ⁻/2) · tr(γ⁺ Φ/2)` (in this code `p̸ = γ⁺p⁻ + γ⁻p⁺`,
    so the target's large component is `γ⁻`). The region term would then be power suppressed
    instead of the leading Born term.
  Options:
  - (a) `approxTerm` passes the `A` ends: `.quark hl hr` (and `.gluon gl gr` likewise), docstring
    of [RG.11.d8] "on their `A` ends"; [GE.E10c] unchanged. (Definition change of [RG.11.d8].)
  - (b) [GE.E10c] reads `hL`, `hR` as `H` ends: `(γ⁻/2)[hL, hR] · (L_R (γ⁺/2) L_L)` on the `A`
    ends, line matrices of the lines of `hL`, `hR`. (Definition change of [GE.E10c].)
  - (c) Keep both (the current values).
  Recommendation: (a) (one-line change; [GE.E10c] and its gluon branch already assume `A` ends).
  Effect on B61: the `d`-dimensional [GE.E24v] `pairSpinFactor` copies [GE.E10c] literally and
  [GE.E24u] `pairChain` accepts either end of each target line, so (a) needs no change to the new
  `d`-dim code; (b) needs the same change in [GE.E24v] (lemma [GE.15.pp1] ties the two).
  Affects: [RG.11.d8], [GE.E10c], [GE.E24v], [R.15c.1] (value of `∫ C_R Γ`).

  **Decision (project lead, 2026-12-09): option (a).** [RG.11.d8] `approxTerm` passes the `A` ends:
  `addPair (.quark hl hr)`, and likewise `addPair (.gluon gl gr)` for the gluon pair projection;
  its docstring says "on their `A` ends". [GE.E10c] `pairFactor` and the `d`-dim [GE.E24u]/[GE.E24v]
  stay as they are (they already read `A` ends). Approved definition change of [RG.11.d8]; check
  the users of `approxTerm` and of the `K`-gluon exclusion set `{pair gl, pair gr}`.

