- **Q-TLEG — corrections on a single target leg belong to `T.amp` (Collins's `B`). DECIDED (project lead, 2026-12-22).**
  Study: `NOTES/design-target-legs.md` (PR #209); Collins (8.67), Fig. 8.10, Fig. 8.12.
  - **Rule** (new clause of [G.20] `IsDIS` and [G.21] `IsPDF`): no non-empty connected set `X` of vertices other than target,
    photon (current or `ctCurrent`), operator and `eikonalG` vertices has a line to the target and at most one line to a vertex
    outside `X ∪ {target}`. `X` may contain cut lines, and the one leaving line may be cut.
  - **`T.amp` is Collins's `B`**: full propagators on its legs, no ladder rungs. The correlator written in Q-G29 / [G.29] also contains
    the rungs, which the graphs keep; its orientation and normalization conventions stay as decided there.
  - Kept: the ladder rung (two lines leave upwards), vertex and interference graphs, K gluons, the struck-line self-energy.
  - Removed: collinear insertions, self-energies and `ctQuark` on a target leg, target self-interactions.
  - Consequences: B90 (A) and B92 superseded (empty class); B94 items 3, 5, 6, 8 and Q-PDF-self settled; B94 item 1 shrinks to
    several `eikonalG` gluons. H1–H5 texts unchanged.
  - Implemented 2026-12-22 (branch `claude-tleg-rule`): [G.20c] `NoTargetLegCorrection`, field `no_target_leg` of `IsDIS` and `IsPDF`; the old clauses
    of `IsDIS` are its parent [G.20d] `IsDISBase`. [R.15a.3.p2]/[p3] restated: `NOTES/design-target-legs.md` §3.
