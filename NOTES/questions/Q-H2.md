<!-- section: From Agent H, partonic one-loop values (2026-12-03) -->
- **Q-H2 — gauge dependence of [G.34a]. DECIDED (project lead, 2026-12-03): approved.** The
  body evaluates the Feynman-gauge loop on the light front and multiplies it by `th.gaugeParam`.
  This uses the exact `d`-dimensional identity `Σ_loop(ξ) = ξ Σ_loop(ξ = 1)` for the massless
  one-loop self-energy (derivation in the [G.34a] docstring: the longitudinal gluon term reduces to
  `−(1 − ξ)` times the Feynman-gauge term via a scaleless tadpole and
  `∫ 1/(l⁴(p − l)²) = −(d − 3)/p² ∫ 1/(l²(p − l)²)`). A direct light-front evaluation of the
  longitudinal term (double `l⁻` pole) is not written.
