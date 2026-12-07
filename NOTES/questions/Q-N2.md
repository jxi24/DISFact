<!-- section: From Agent N, model layer (2026-12-03, PR #15; all decided) -->
- **Q-N2 — UFO source. DECIDED (project lead, 2026-12-03): use MadGraph5_aMC@NLO v3.6.0
  `models/sm` (FeynRules 1.7.69, UFO 1.3), SHA-256 pinned in `scripts/ufo/mg5-3.6.0-sm.sha256`
  and in the header of `Model/SM.lean`.** The FeynRules model database (`feynrules.irmp.ucl.ac.be`) resets the
  connection from the cloud (no 403). `Model/SM.lean` is generated from MadGraph5_aMC@NLO v3.6.0
  `models/sm` (FeynRules 1.7.69, UFO `__version__ = 1.3`, `scripts/ufo/fetch_mg5_sm.sh`, SHA-256
  pinned), not from the lead's `SM_NLO` of SM v1.4.7. Its tree QCD+photon couplings and
  structures are those Q4 lists (`Model/SMChecks.lean` proves the Q4 forms); Q4's name `VVV2`
  for the three-gluon tensor is `VVV1` in this UFO (same tensor). Accept this source, or commit
  `SM_NLO/` so the generator can be rerun on it?
