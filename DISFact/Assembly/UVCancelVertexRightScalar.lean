import DISFact.Assembly.UVCancelVertexRightProduct
import DISFact.Assembly.UVCancelVertexLeftScalar

/-!
# [R.15a.3.p3] `T₁V`/`T₀T₁V` on `vertexRightQ a f`: per-assignment scalars (B62 stretch 16)

Mirror copy (route (R3)) of `UVCancelVertexLeftScalar.lean` (first part: the `labelsPaired` guard).
The model-generic lemmas there (`trace_gamma_six`, `lcTr4`, `lcTr6`, `trace_gamma_four_six`,
`GE.Term.base_uvSub_hyps`, `GE.disKin_pdf`) are reused. Scalar forms: `scripts/b62_vright_check.py` (B).
-/

namespace DISFact

open Chain

variable {nf : ℕ} {th : QCDTheory}

/-- **[R.15a.3.p3.h5zz100] The `labelsPaired` guard of [GE.E26e] for `T₁V` on `vertexRight`** (mirror
of [R.15a.3.p3.h5zz13]; chain `0, 5, 7, 10, 2`, cut `(0, 3)`). Here with any coefficient `x`
of `l̸_T` at the K-marked end (B133 (A)). -/
theorem vertexRight_labelsPaired_T1V_lin (f : Fin th.nf) (t : GE.Term (CtGraphs.vertexRightQ false f))
    (H : GE.HardSplit (CtGraphs.vertexRightQ false f)) (η : ℝ) (pm : GE.PhotonMode) (c : ℂ) (k : LC) (x : ℂ)
    (hins : ∀ h, t.ins h = 1) (hres : ∀ e, t.res e = none) (h7 : GE.ltCoeff t H.dir 7 = 0) (h5 : GE.ltCoeff t H.dir 5 = 0) :
    (GE.pairPieceLines t H η pm [0, 5, 7, 10, 2] [(0, 3)]
        [(4, (c, .lin [(1, [Chain.Atom.vec (GE.cvec wilsonDir)])],
          .lin (GE.fsmul (-1) [(1, [Chain.Atom.vec (GE.cvec k)]), (x, [Chain.Atom.lT])])))]).all GE.labelsPaired = true := by
  rw [show GE.pairPieceLines t H η pm [0, 5, 7, 10, 2] [(0, 3)] _ = _ from
    vertexRightQ_pairPieceLines false f t H η pm _]
  simp only [Bool.cond_false]
  cases pm <;>
  simp (config := {decide := true}) [GE.chainElemsD, GE.elemSlice, GE.quarkLineD,
      GE.vertexLineD, GE.ctVertexLineD, hins, hres, GE.matLine, GE.findField, List.finRange_succ,
      GE.momLine, GE.fmul, GE.fone, GE.fsmul, GE.Canon.isCut, GE.hList, List.find?,
      Model.SM.lineRule, Model.SM.qqg, Model.SM.V_74, Model.SM.GC_11, Chain.sideConj, h7, h5,
      GE.labelsPaired, GE.gPlusLine, FieldKind.dual, map_ofNat]

/-- **[R.15a.3.p3.h5zz100] The `labelsPaired` guard of [GE.E26e] for `T₁V` on `vertexRight`** (mirror
of [R.15a.3.p3.h5zz13]; chain `0, 5, 7, 10, 2`, cut `(0, 3)`). -/
theorem vertexRight_labelsPaired_T1V (f : Fin th.nf) (t : GE.Term (CtGraphs.vertexRightQ false f))
    (H : GE.HardSplit (CtGraphs.vertexRightQ false f)) (η : ℝ) (pm : GE.PhotonMode) (c : ℂ) (k : LC)
    (hins : ∀ h, t.ins h = 1) (hres : ∀ e, t.res e = none) (h7 : GE.ltCoeff t H.dir 7 = 0) (h5 : GE.ltCoeff t H.dir 5 = 0) :
    (GE.pairPieceLines t H η pm [0, 5, 7, 10, 2] [(0, 3)]
        [(4, (c, .lin [(1, [Chain.Atom.vec (GE.cvec wilsonDir)])],
          .lin (GE.fsmul (-1) (GE.momLine t H 4 k))))]).all GE.labelsPaired = true :=
  vertexRight_labelsPaired_T1V_lin f t H η pm c k (GE.ltCoeff t H.dir 4) hins hres h7 h5

/-- **[R.15a.3.p3.h5zz100]** [R.15a.3.p3.h5zz100] on the antiquark graph `vertexRightQ true f` (chain
`1, 3, 11, 8, 6`, cut `(1, 4)`). Here with any coefficient `x`
of `l̸_T` at the K-marked end (B133 (A)). -/
theorem antiVertexRight_labelsPaired_T1V_lin (f : Fin th.nf) (t : GE.Term (CtGraphs.vertexRightQ true f))
    (H : GE.HardSplit (CtGraphs.vertexRightQ true f)) (η : ℝ) (pm : GE.PhotonMode) (c : ℂ) (k : LC) (x : ℂ)
    (hins : ∀ h, t.ins h = 1) (hres : ∀ e, t.res e = none) (h11 : GE.ltCoeff t H.dir 11 = 0) (h5 : GE.ltCoeff t H.dir 5 = 0) :
    (GE.pairPieceLines t H η pm [1, 3, 11, 8, 6] [(1, 4)]
        [(4, (c, .lin [(1, [Chain.Atom.vec (GE.cvec wilsonDir)])],
          .lin (GE.fsmul (-1) [(1, [Chain.Atom.vec (GE.cvec k)]), (x, [Chain.Atom.lT])])))]).all GE.labelsPaired = true := by
  rw [show GE.pairPieceLines t H η pm [1, 3, 11, 8, 6] [(1, 4)] _ = _ from
    vertexRightQ_pairPieceLines true f t H η pm _]
  simp only [Bool.cond_true]
  cases pm <;>
  simp (config := {decide := true}) [GE.chainElemsD, GE.elemSlice, GE.quarkLineD,
      GE.vertexLineD, GE.ctVertexLineD, hins, hres, GE.matLine, GE.findField, List.finRange_succ,
      GE.momLine, GE.fmul, GE.fone, GE.fsmul, GE.Canon.isCut, GE.hList, List.find?,
      Model.SM.lineRule, Model.SM.qqg, Model.SM.V_74, Model.SM.GC_11, Chain.sideConj, h11, h5,
      GE.labelsPaired, GE.gPlusLine, FieldKind.dual, map_ofNat]

/-- **[R.15a.3.p3.h5zz100]** [R.15a.3.p3.h5zz100] on the antiquark graph `vertexRightQ true f` (chain
`1, 3, 11, 8, 6`, cut `(1, 4)`). -/
theorem antiVertexRight_labelsPaired_T1V (f : Fin th.nf) (t : GE.Term (CtGraphs.vertexRightQ true f))
    (H : GE.HardSplit (CtGraphs.vertexRightQ true f)) (η : ℝ) (pm : GE.PhotonMode) (c : ℂ) (k : LC)
    (hins : ∀ h, t.ins h = 1) (hres : ∀ e, t.res e = none) (h11 : GE.ltCoeff t H.dir 11 = 0) (h5 : GE.ltCoeff t H.dir 5 = 0) :
    (GE.pairPieceLines t H η pm [1, 3, 11, 8, 6] [(1, 4)]
        [(4, (c, .lin [(1, [Chain.Atom.vec (GE.cvec wilsonDir)])],
          .lin (GE.fsmul (-1) (GE.momLine t H 4 k))))]).all GE.labelsPaired = true :=
  antiVertexRight_labelsPaired_T1V_lin f t H η pm c k (GE.ltCoeff t H.dir 4) hins hres h11 h5

/-- **[R.15a.3.p3.h5zz100]** [R.15a.3.p3.h5zz100] over `vertexRightQ a f` (`cases a`). -/
theorem vertexRightQ_labelsPaired_T1V (a : Bool) (f : Fin th.nf) (t : GE.Term (CtGraphs.vertexRightQ a f))
    (H : GE.HardSplit (CtGraphs.vertexRightQ a f)) (η : ℝ) (pm : GE.PhotonMode) (c : ℂ) (k : LC)
    (hins : ∀ h, t.ins h = 1) (hres : ∀ e, t.res e = none) (h7 : GE.ltCoeff t H.dir (cond a 11 7) = 0) (h5 : GE.ltCoeff t H.dir 5 = 0) :
    (GE.pairPieceLines t H η pm (cond a [1, 3, 11, 8, 6] [0, 5, 7, 10, 2]) [cond a (1, 4) (0, 3)]
        [(4, (c, .lin [(1, [Chain.Atom.vec (GE.cvec wilsonDir)])],
          .lin (GE.fsmul (-1) (GE.momLine t H 4 k))))]).all GE.labelsPaired = true := by
  cases a
  · exact vertexRight_labelsPaired_T1V f t H η pm c k hins hres h7 h5
  · exact antiVertexRight_labelsPaired_T1V f t H η pm c k hins hres h7 h5

end DISFact
