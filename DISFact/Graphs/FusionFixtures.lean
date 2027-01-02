import DISFact.Graphs.FusionWilsonSum

namespace DISFact.GE

/-- **[GE.E32f1]** Choose independently on each side whether the target
gluon meets the fermion or the Wilson line. The crossing fermion is 4–5
and the crossing Wilson line is 8–9 for every choice. -/
abbrev pdfPairGraph (l r : Bool) : CutGraph 1 where
  g :=
    { nV := 5
      nH := 12
      vtx := ![0, 0, 2, 1, if r then 4 else 3, if l then 1 else 2, 4, 3,
        if l then 2 else 1, if r then 3 else 4, 2, 3]
      kind := ![.target, .pdfOp (.quark 0), if l then .eikonalG else .qqg 0,
        if r then .eikonalG else .qqg 0, .pdfOp (.quark 0)]
      pair := ![10, 11, 3, 2, 5, 4, 7, 6, 9, 8, 0, 1]
      pair_invol := by decide
      field := ![.gluon, .gluon, if l then .eikonal else .quark 0,
        if l then .eikonal else .antiquark 0, .quark 0, .antiquark 0,
        if r then .eikonal else .quark 0, if r then .eikonal else .antiquark 0,
        .eikonal, .eikonal, .gluon, .gluon] }
  side := ![true, true, true, false, false]

end DISFact.GE
