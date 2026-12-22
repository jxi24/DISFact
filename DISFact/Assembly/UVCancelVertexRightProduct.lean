import DISFact.Assembly.UVCancelVertexRightLimit
import DISFact.Assembly.UVCancelVertexLeftProduct

/-!
# [R.15a.3.p3] `T₁V`/`T₀T₁V` on `vertexRightQ a f`: the per-choice products (B62 stretch 16)

Mirror copy (route (R3)) of `UVCancelVertexLeftProduct.lean`; the model-generic lemmas there
(`trace_gamma_four`, `trace_T1V_hard`, `DiracTraceRules.tr_six_expand`, `GE.Term.base_hyps`) are reused.
-/

namespace DISFact

open Chain

variable {nf : ℕ} {th : QCDTheory}

/-- **[R.15a.3.p3.h5zz98] The `T₁V` amplitude per gluon choice on `vertexRightQ a f`** (mirror of
[R.15a.3.p3.h5zz7]; [R.15a.3.p3.h5zz86], [R.15a.3.p3.h5zz90], [R.15a.3.p3.h5zz89]):
`tr(C X γ⁻/2) · (i/den(p)) (i g) (n·p) γ⁺` with `X = 2u̸v̸k̸ − 2k̸v̸u̸ + (2−d)v̸k̸u̸`, `(u, v) = (p₅, p₇)`,
`p = p₁₀` on `vertexRight` and `(u, v) = (p₁₁, p₅)`, `p = p₃` on the antiquark graph (the shape of
[R.15a.3.p3.h5zz7], so [R.15a.3.p3.h5zz8] applies); right-side denominators `feynmanDenom false`. -/
theorem vertexRightQ_amp_T1V (a : Bool) (f : Fin th.nf) (t : GE.Term (CtGraphs.vertexRightQ a f))
    (H : GE.HardSplit (CtGraphs.vertexRightQ a f)) (η : ℝ) (d c : ℂ) (k : LC) (hins : ∀ h, t.ins h = 1) (hres : ∀ e, t.res e = none)
    (h7 : GE.ltCoeff t H.dir (cond a 11 7) = 0) (h5 : GE.ltCoeff t H.dir 5 = 0) (a₀ b₀ : Fin 4) :
    GE.pairNestAmpD H d (GE.pairPieceLines t H η .metric (cond a [1, 3, 11, 8, 6] [0, 5, 7, 10, 2])
        [cond a (1, 4) (0, 3)]
        [(4, (c, .lin [(1, [Chain.Atom.vec (GE.cvec wilsonDir)])],
          .lin (GE.fsmul (-1) (GE.momLine t H 4 k))))]) a₀ b₀ =
      Matrix.trace (((Complex.I * (t.kin.charge f : ℂ) * (Complex.I * ((4 * Real.pi : ℝ) : ℂ) *
          (Complex.I / Model.SM.feynmanDenom false (GE.sqD t H (cond a 11 7)) η *
            (Complex.I * (t.kin.charge f : ℂ))))) •
        ((2 : ℂ) • (DiracModel4.γ (GE.cvec (t.propMom (cond a 11 5) H.loops)) *
            DiracModel4.γ (GE.cvec (t.propMom (cond a 5 7) H.loops)) * DiracModel4.γ (GE.cvec k)) -
          (2 : ℂ) • (DiracModel4.γ (GE.cvec k) * DiracModel4.γ (GE.cvec (t.propMom (cond a 5 7) H.loops)) *
            DiracModel4.γ (GE.cvec (t.propMom (cond a 11 5) H.loops))) +
          (2 - d) • (DiracModel4.γ (GE.cvec (t.propMom (cond a 5 7) H.loops)) * DiracModel4.γ (GE.cvec k) *
            DiracModel4.γ (GE.cvec (t.propMom (cond a 11 5) H.loops))))) *
          ((1 / 2 : ℂ) • GE.D4.γ (GE.cvec ⟨1, 0, 0⟩))) *
        ((Complex.I / Model.SM.feynmanDenom false (GE.sqD t H (cond a 3 10)) η *
          (Complex.I * ((4 * Real.pi : ℝ) : ℂ)) * (LC.dot wilsonDir (t.propMom (cond a 3 10) H.loops) : ℂ)) •
          DiracModel4.γ (GE.cvec ⟨0, 1, 0⟩)) a₀ b₀ := by
  rw [vertexRightQ_pairNestAmpD, vertexRightQ_hard_T1V a f t H η d c k hins hres h7 h5,
    vertexRightQ_outer a f t H η d .metric c _ hins hres]
  cases a <;> rfl

set_option maxHeartbeats 1600000 in
/-- **[R.15a.3.p3.h5zz99] The `T₀T₁V` hard matrix with the gluon coefficient on `vertexRight`** (mirror
of [R.15a.3.p3.h5zz10]): `c` times the flat matrix of `E[1..7]` (closed form [R.15a.3.p3.h5zz91]). -/
theorem vertexRight_pairHardMatD_T0T1V (f : Fin th.nf) (t : GE.Term (CtGraphs.vertexRightQ false f))
    (H : GE.HardSplit (CtGraphs.vertexRightQ false f)) (hx : H.extra = false) (η : ℝ) (d c : ℂ) (k : LC)
    (hins : ∀ h, t.ins h = 1) (hres : ∀ e, t.res e = none) (h7 : GE.ltCoeff t H.dir 7 = 0) (h5 : GE.ltCoeff t H.dir 5 = 0)
    (hg : GE.gluonTermsD t H η 4 = [(c, .lin [(1, [Chain.Atom.vec (GE.cvec wilsonDir)])],
          .lin (GE.fsmul (-1) (GE.momLine t H 4 k)))])
    (μT : Fin (CtGraphs.vertexRightQ false f).g.nH → Fin 4) :
    GE.pairHardMatD t H η d .metric [0, 5, 7, 10, 2] μT =
      c • GE.flatMatD H d ((GE.elemSlice (GE.chainElemsD t H η .metric [0, 5, 7, 10, 2]
        [(4, (c, .lin [(1, [Chain.Atom.vec (GE.cvec wilsonDir)])],
          .lin (GE.fsmul (-1) (GE.momLine t H 4 k))))]) 1 7).foldr GE.fmul GE.fone) := by
  rw [vertexRightQ_pairHardMatD false f t H η d .metric _ _ hg μT,
    show GE.pairHardLineD t H η .metric [0, 5, 7, 10, 2] _ = _ from
      vertexRightQ_pairHardLineD false f t H η .metric _,
    vertexRight_hard_T0T1V f t H hx η d c k hins hres h7 h5]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, Bool.cond_false]
  generalize hY : GE.fsmul c
      ((GE.elemSlice (GE.chainElemsD t H η .metric [0, 5, 7, 10, 2]
        [(4, (c, .lin [(1, [Chain.Atom.vec (GE.cvec wilsonDir)])],
          .lin (GE.fsmul (-1) (GE.momLine t H 4 k))))]) 1 7).foldr GE.fmul GE.fone) = Y
  simp (config := {decide := true}) [GE.chainElemsD, GE.elemSlice, GE.quarkLineD,
      GE.vertexLineD, GE.ctVertexLineD, hins, hres, GE.matLine, GE.findField, List.finRange_succ,
      GE.momLine, GE.fmul, GE.fone, GE.fsmul, GE.Canon.isCut, GE.hList, List.find?,
      Model.SM.lineRule, Model.SM.qqg, Model.SM.V_74, Model.SM.GC_11, Chain.sideConj, FieldKind.dual, map_ofNat, h7, h5,
      FieldKind.dual] at hY
  rw [← hY, GE.flatMatD_sixteen_zero_rev, GE.flatMatD_idx7_lT2_rev H hx]
  push_cast
  module

set_option maxHeartbeats 1600000 in
/-- **[R.15a.3.p3.h5zz99]** [R.15a.3.p3.h5zz99] on the antiquark graph `vertexRightQ true f`. -/
theorem antiVertexRight_pairHardMatD_T0T1V (f : Fin th.nf) (t : GE.Term (CtGraphs.vertexRightQ true f))
    (H : GE.HardSplit (CtGraphs.vertexRightQ true f)) (hx : H.extra = false) (η : ℝ) (d c : ℂ) (k : LC)
    (hins : ∀ h, t.ins h = 1) (hres : ∀ e, t.res e = none) (h11 : GE.ltCoeff t H.dir 11 = 0) (h5 : GE.ltCoeff t H.dir 5 = 0)
    (hg : GE.gluonTermsD t H η 4 = [(c, .lin [(1, [Chain.Atom.vec (GE.cvec wilsonDir)])],
          .lin (GE.fsmul (-1) (GE.momLine t H 4 k)))]) (μT : Fin (CtGraphs.vertexRightQ true f).g.nH → Fin 4) :
    GE.pairHardMatD t H η d .metric [1, 3, 11, 8, 6] μT =
      c • GE.flatMatD H d ((GE.elemSlice (GE.chainElemsD t H η .metric [1, 3, 11, 8, 6]
        [(4, (c, .lin [(1, [Chain.Atom.vec (GE.cvec wilsonDir)])],
          .lin (GE.fsmul (-1) (GE.momLine t H 4 k))))]) 1 7).foldr GE.fmul GE.fone) := by
  rw [vertexRightQ_pairHardMatD true f t H η d .metric _ _ hg μT,
    show GE.pairHardLineD t H η .metric [1, 3, 11, 8, 6] _ = _ from
      vertexRightQ_pairHardLineD true f t H η .metric _,
    antiVertexRight_hard_T0T1V f t H hx η d c k hins hres h11 h5]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, Bool.cond_true]
  generalize hY : GE.fsmul c
      ((GE.elemSlice (GE.chainElemsD t H η .metric [1, 3, 11, 8, 6]
        [(4, (c, .lin [(1, [Chain.Atom.vec (GE.cvec wilsonDir)])],
          .lin (GE.fsmul (-1) (GE.momLine t H 4 k))))]) 1 7).foldr GE.fmul GE.fone) = Y
  simp (config := {decide := true}) [GE.chainElemsD, GE.elemSlice, GE.quarkLineD,
      GE.vertexLineD, GE.ctVertexLineD, hins, hres, GE.matLine, GE.findField, List.finRange_succ,
      GE.momLine, GE.fmul, GE.fone, GE.fsmul, GE.Canon.isCut, GE.hList, List.find?,
      Model.SM.lineRule, Model.SM.qqg, Model.SM.V_74, Model.SM.GC_11, Chain.sideConj, FieldKind.dual, map_ofNat, h11, h5] at hY
  rw [← hY, GE.flatMatD_sixteen_zero, GE.flatMatD_idx7_lT2 H hx]
  push_cast
  module

/-- **[R.15a.3.p3.h5zz99]** [R.15a.3.p3.h5zz99] over `vertexRightQ a f` (`cases a`). -/
theorem vertexRightQ_pairHardMatD_T0T1V (a : Bool) (f : Fin th.nf) (t : GE.Term (CtGraphs.vertexRightQ a f))
    (H : GE.HardSplit (CtGraphs.vertexRightQ a f)) (hx : H.extra = false) (η : ℝ) (d c : ℂ) (k : LC)
    (hins : ∀ h, t.ins h = 1) (hres : ∀ e, t.res e = none) (h7 : GE.ltCoeff t H.dir (cond a 11 7) = 0) (h5 : GE.ltCoeff t H.dir 5 = 0)
    (hg : GE.gluonTermsD t H η 4 = [(c, .lin [(1, [Chain.Atom.vec (GE.cvec wilsonDir)])],
          .lin (GE.fsmul (-1) (GE.momLine t H 4 k)))])
    (μT : Fin (CtGraphs.vertexRightQ a f).g.nH → Fin 4) :
    GE.pairHardMatD t H η d .metric (cond a [1, 3, 11, 8, 6] [0, 5, 7, 10, 2]) μT =
      c • GE.flatMatD H d ((GE.elemSlice (GE.chainElemsD t H η .metric (cond a [1, 3, 11, 8, 6] [0, 5, 7, 10, 2])
        [(4, (c, .lin [(1, [Chain.Atom.vec (GE.cvec wilsonDir)])],
          .lin (GE.fsmul (-1) (GE.momLine t H 4 k))))]) 1 7).foldr GE.fmul GE.fone) := by
  cases a
  · exact vertexRight_pairHardMatD_T0T1V f t H hx η d c k hins hres h7 h5 hg μT
  · exact antiVertexRight_pairHardMatD_T0T1V f t H hx η d c k hins hres h7 h5 hg μT

end DISFact
