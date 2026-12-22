- **Q-PDF-self — PDF graphs with a `ggg` or ghost vertex whose legs all attach to the target. DECIDED FOR NOW (project lead, 2026-12-22): option (A).**
  Such a graph is a target self-interaction, already part of the full blob `T.amp`; counting it separately would be
  double counting. DIS graphs exclude it through `photon_reach` (B32 (e)); `IsPDF` does not. It has no colour or
  scaleless reason to vanish: its value is `0` only because the PDF chain [GE.E32] does not cover it
  ([P4.h8.s2.z7], [P4.h8.s2.z8], PR #198).
  - (A) keep the scope-based value `0` for now; no definition changes. **Chosen.**
  - (B) exclude these graphs in `IsPDF`, as in DIS (changes an approved definition).
  This must be settled again BEFORE anyone extends the PDF chains [GE.E32] (open part of B85 (A)): an extension that
  covers these graphs would break s2.z7/s2.z8 and double count.
  Same class (B90 work, 2026-12-22): order-one PDF graphs whose `qqg` vertex has all three legs on the target
  ([P4.h8.s2.z46]) are also `0` only by the scope of [GE.E32] (five target legs, [P4.h8.s2.z49]); option (A) covers them too.
