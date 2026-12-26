import DISFact.Assembly.UVCancelVertexRightFlat
import DISFact.Assembly.UVCancelVertexLeftHard

/-!
# [R.15a.3.p3] Hard matrices of `T₀T₁V`/`T₁V` on `vertexRightQ a f` (B62 stretch 16)

Mirror copy (route (R3)) of `UVCancelVertexLeftHard.lean`. The quark graph's `T₀T₁V` line is the
reversed (`_rev`) shape of the antiquark `vertexLeft` one (`6 → 10`, `8 → 7`, `7 → 5`); the antiquark
graph takes the forward helpers (`7 → 5`, `5 → 11`, `2 → 3`). Right-side lines: `feynmanDenom false`.
Numeric check of the scalar forms: `scripts/b62_vright_check.py` (PASS).
-/

namespace DISFact

open Filter MeasureTheory Set Topology DiracModel4 Chain

variable {nf : ℕ} {th : QCDTheory}

set_option maxHeartbeats 1600000 in
/-- **[R.15a.3.p3.h5zz91] The hard matrix of `T₀T₁V` on `vertexRight`** (mirror of [R.15a.3.p3.h5zt],
reversed shape of its antiquark form): `E[1..7] = V(3) L(10) V(2) L(7) V(4) L(5) V(1) = C n̸ p̸₁₀ γ^μ p̸₇ k̸
p̸₅ γ_μ` plus the `l̸_T` parts of `p̸₁₀` (`ltCoeff 10`) and `k̸` (`ltCoeff 4`), reduced by the mirrored
[R.15a.3.p3.h5zq]; right-side propagators `feynmanDenom false`. -/
theorem vertexRight_hard_T0T1V (f : Fin th.nf) (t : GE.Term (CtGraphs.vertexRightQ false f))
    (H : GE.HardSplit (CtGraphs.vertexRightQ false f)) (hx : H.extra = false) (η : ℝ) (d c : ℂ) (k : LC)
    (hins : ∀ h, t.ins h = 1) (hres : ∀ e, t.res e = none) (h7 : GE.ltCoeff t H.dir 7 = 0) (h5 : GE.ltCoeff t H.dir 5 = 0) :
    GE.flatMatD H d ((GE.elemSlice (GE.chainElemsD t H η .metric [0, 5, 7, 10, 2]
        [(4, (c, .lin [(1, [Chain.Atom.vec (GE.cvec wilsonDir)])],
          .lin (GE.fsmul (-1) (GE.momLine t H 4 k))))]) 1 7).foldr GE.fmul GE.fone) =
      (Complex.I * (t.kin.charge f : ℂ) * (Complex.I * ((4 * Real.pi : ℝ) : ℂ)) *
        (Complex.I / Model.SM.feynmanDenom false (GE.sqD t H 7) η) * (Complex.I * (t.kin.charge f : ℂ)) *
        (Complex.I / Model.SM.feynmanDenom false (GE.sqD t H 10) η) * (Complex.I * ((4 * Real.pi : ℝ) : ℂ))) • ((2 : ℂ) • (γ (GE.cvec wilsonDir) * γ (GE.cvec (t.propMom 10 H.loops)) * γ (GE.cvec (t.propMom 5 H.loops)) * γ (GE.cvec (t.propMom 7 H.loops)) * γ (GE.cvec k)) -
          (2 : ℂ) • (γ (GE.cvec wilsonDir) * γ (GE.cvec (t.propMom 10 H.loops)) * γ (GE.cvec k) * γ (GE.cvec (t.propMom 7 H.loops)) * γ (GE.cvec (t.propMom 5 H.loops))) +
          (2 - d) • (γ (GE.cvec wilsonDir) * γ (GE.cvec (t.propMom 10 H.loops)) * γ (GE.cvec (t.propMom 7 H.loops)) * γ (GE.cvec k) * γ (GE.cvec (t.propMom 5 H.loops)))) +
        (H.lsq : ℂ) • (((Complex.I * (t.kin.charge f : ℂ) * (Complex.I * ((4 * Real.pi : ℝ) : ℂ)) *
        (Complex.I / Model.SM.feynmanDenom false (GE.sqD t H 7) η) * (Complex.I * (t.kin.charge f : ℂ)) *
        (Complex.I / Model.SM.feynmanDenom false (GE.sqD t H 10) η) * (Complex.I * ((4 * Real.pi : ℝ) : ℂ))) * GE.ltCoeff t H.dir 4 * GE.ltCoeff t H.dir 10) / (d - 2)) •
          ((2 * (d - 2)) • (γ (GE.cvec wilsonDir) * γ (GE.cvec (t.propMom 5 H.loops)) * γ (GE.cvec (t.propMom 7 H.loops))) + ((d - 2) * (d - 4)) • (γ (GE.cvec wilsonDir) * γ (GE.cvec (t.propMom 7 H.loops)) * γ (GE.cvec (t.propMom 5 H.loops))) -
            (2 : ℂ) • (γ (GE.cvec wilsonDir) * γ FourD.nP * γ (GE.cvec (t.propMom 5 H.loops)) * γ (GE.cvec (t.propMom 7 H.loops)) * γ FourD.nM) +
            (2 : ℂ) • (γ (GE.cvec wilsonDir) * γ FourD.nP * γ FourD.nM * γ (GE.cvec (t.propMom 7 H.loops)) * γ (GE.cvec (t.propMom 5 H.loops))) +
            (d - 2) • (γ (GE.cvec wilsonDir) * γ FourD.nP * γ (GE.cvec (t.propMom 7 H.loops)) * γ FourD.nM * γ (GE.cvec (t.propMom 5 H.loops))) -
            (2 : ℂ) • (γ (GE.cvec wilsonDir) * γ FourD.nM * γ (GE.cvec (t.propMom 5 H.loops)) * γ (GE.cvec (t.propMom 7 H.loops)) * γ FourD.nP) +
            (2 : ℂ) • (γ (GE.cvec wilsonDir) * γ FourD.nM * γ FourD.nP * γ (GE.cvec (t.propMom 7 H.loops)) * γ (GE.cvec (t.propMom 5 H.loops))) +
            (d - 2) • (γ (GE.cvec wilsonDir) * γ FourD.nM * γ (GE.cvec (t.propMom 7 H.loops)) * γ FourD.nP * γ (GE.cvec (t.propMom 5 H.loops)))) := by
  generalize hY : (GE.elemSlice (GE.chainElemsD t H η .metric [0, 5, 7, 10, 2]
        [(4, (c, .lin [(1, [Chain.Atom.vec (GE.cvec wilsonDir)])],
          .lin (GE.fsmul (-1) (GE.momLine t H 4 k))))]) 1 7).foldr GE.fmul GE.fone = Y
  simp (config := {decide := true}) [GE.chainElemsD, GE.elemSlice, GE.quarkLineD,
      GE.vertexLineD, GE.ctVertexLineD, hins, hres, GE.matLine, GE.findField, List.finRange_succ,
      GE.momLine, GE.fmul, GE.fone, GE.fsmul, GE.Canon.isCut, GE.hList, List.find?,
      Model.SM.lineRule, Model.SM.qqg, Model.SM.V_74, Model.SM.GC_11, Chain.sideConj, FieldKind.dual, map_ofNat, h7, h5] at hY
  rw [← hY, GE.flatMatD_sixteen_zero_rev, GE.flatMatD_idx7_lT2_rev H hx]
  refine congrArg₂ (· + ·) (congrArg (fun z : ℂ => z • _) ?_)
    (congrArg (fun z : ℂ => (H.lsq : ℂ) • (z / (d - 2)) • _) ?_) <;>
  · push_cast
    ring

set_option maxHeartbeats 1600000 in
/-- **[R.15a.3.p3.h5zz91]** [R.15a.3.p3.h5zz91] on the antiquark graph `vertexRightQ true f`: the
forward hard line `E[1..7] = V(1) L(8) V(4) L(11) V(2) L(3) V(3) = C γ^μ p̸₅ k̸ p̸₁₁ γ_μ p̸₃ n̸` (cut line
read at half-edge `5`) plus the `l̸_T` parts of `k̸` and `p̸₃` (mirror of [R.15a.3.p3.h5zt]). -/
theorem antiVertexRight_hard_T0T1V (f : Fin th.nf) (t : GE.Term (CtGraphs.vertexRightQ true f))
    (H : GE.HardSplit (CtGraphs.vertexRightQ true f)) (hx : H.extra = false) (η : ℝ) (d c : ℂ) (k : LC)
    (hins : ∀ h, t.ins h = 1) (hres : ∀ e, t.res e = none) (h11 : GE.ltCoeff t H.dir 11 = 0) (h5 : GE.ltCoeff t H.dir 5 = 0) :
    GE.flatMatD H d ((GE.elemSlice (GE.chainElemsD t H η .metric [1, 3, 11, 8, 6]
        [(4, (c, .lin [(1, [Chain.Atom.vec (GE.cvec wilsonDir)])],
          .lin (GE.fsmul (-1) (GE.momLine t H 4 k))))]) 1 7).foldr GE.fmul GE.fone) =
      (Complex.I * (t.kin.charge f : ℂ) * (Complex.I * ((4 * Real.pi : ℝ) : ℂ)) *
        (Complex.I / Model.SM.feynmanDenom false (GE.sqD t H 11) η) * (Complex.I * (t.kin.charge f : ℂ)) *
        (Complex.I / Model.SM.feynmanDenom false (GE.sqD t H 3) η) * (Complex.I * ((4 * Real.pi : ℝ) : ℂ))) • ((2 : ℂ) • (γ (GE.cvec (t.propMom 11 H.loops)) * γ (GE.cvec (t.propMom 5 H.loops)) * γ (GE.cvec k) * γ (GE.cvec (t.propMom 3 H.loops)) * γ (GE.cvec wilsonDir)) -
          (2 : ℂ) • (γ (GE.cvec k) * γ (GE.cvec (t.propMom 5 H.loops)) * γ (GE.cvec (t.propMom 11 H.loops)) * γ (GE.cvec (t.propMom 3 H.loops)) * γ (GE.cvec wilsonDir)) +
          (2 - d) • (γ (GE.cvec (t.propMom 5 H.loops)) * γ (GE.cvec k) * γ (GE.cvec (t.propMom 11 H.loops)) * γ (GE.cvec (t.propMom 3 H.loops)) * γ (GE.cvec wilsonDir))) +
        (H.lsq : ℂ) • (((Complex.I * (t.kin.charge f : ℂ) * (Complex.I * ((4 * Real.pi : ℝ) : ℂ)) *
        (Complex.I / Model.SM.feynmanDenom false (GE.sqD t H 11) η) * (Complex.I * (t.kin.charge f : ℂ)) *
        (Complex.I / Model.SM.feynmanDenom false (GE.sqD t H 3) η) * (Complex.I * ((4 * Real.pi : ℝ) : ℂ))) * GE.ltCoeff t H.dir 4 * GE.ltCoeff t H.dir 3) / (d - 2)) •
          ((2 * (d - 2)) • (γ (GE.cvec (t.propMom 11 H.loops)) * γ (GE.cvec (t.propMom 5 H.loops)) * γ (GE.cvec wilsonDir)) + ((d - 2) * (d - 4)) • (γ (GE.cvec (t.propMom 5 H.loops)) * γ (GE.cvec (t.propMom 11 H.loops)) * γ (GE.cvec wilsonDir)) -
            (2 : ℂ) • (γ (GE.cvec (t.propMom 11 H.loops)) * γ (GE.cvec (t.propMom 5 H.loops)) * γ FourD.nP * γ FourD.nM * γ (GE.cvec wilsonDir)) +
            (2 : ℂ) • (γ FourD.nP * γ (GE.cvec (t.propMom 5 H.loops)) * γ (GE.cvec (t.propMom 11 H.loops)) * γ FourD.nM * γ (GE.cvec wilsonDir)) +
            (d - 2) • (γ (GE.cvec (t.propMom 5 H.loops)) * γ FourD.nP * γ (GE.cvec (t.propMom 11 H.loops)) * γ FourD.nM * γ (GE.cvec wilsonDir)) -
            (2 : ℂ) • (γ (GE.cvec (t.propMom 11 H.loops)) * γ (GE.cvec (t.propMom 5 H.loops)) * γ FourD.nM * γ FourD.nP * γ (GE.cvec wilsonDir)) +
            (2 : ℂ) • (γ FourD.nM * γ (GE.cvec (t.propMom 5 H.loops)) * γ (GE.cvec (t.propMom 11 H.loops)) * γ FourD.nP * γ (GE.cvec wilsonDir)) +
            (d - 2) • (γ (GE.cvec (t.propMom 5 H.loops)) * γ FourD.nM * γ (GE.cvec (t.propMom 11 H.loops)) * γ FourD.nP * γ (GE.cvec wilsonDir))) := by
  generalize hY : (GE.elemSlice (GE.chainElemsD t H η .metric [1, 3, 11, 8, 6]
        [(4, (c, .lin [(1, [Chain.Atom.vec (GE.cvec wilsonDir)])],
          .lin (GE.fsmul (-1) (GE.momLine t H 4 k))))]) 1 7).foldr GE.fmul GE.fone = Y
  simp (config := {decide := true}) [GE.chainElemsD, GE.elemSlice, GE.quarkLineD,
      GE.vertexLineD, GE.ctVertexLineD, hins, hres, GE.matLine, GE.findField, List.finRange_succ,
      GE.momLine, GE.fmul, GE.fone, GE.fsmul, GE.Canon.isCut, GE.hList, List.find?,
      Model.SM.lineRule, Model.SM.qqg, Model.SM.V_74, Model.SM.GC_11, Chain.sideConj, FieldKind.dual, map_ofNat, h11, h5] at hY
  rw [← hY, GE.flatMatD_sixteen_zero, GE.flatMatD_idx7_lT2 H hx]
  refine congrArg₂ (· + ·) (congrArg (fun z : ℂ => z • _) ?_)
    (congrArg (fun z : ℂ => (H.lsq : ℂ) • (z / (d - 2)) • _) ?_) <;>
  · push_cast
    ring

set_option maxHeartbeats 1600000 in
/-- **[R.15a.3.p3.h5zz92] The hard matrix of `T₀T₁V` on `vertexRight`, momenta photon mode**
(mirror of [R.15a.3.p3.h5zu], reversed shape), reduced by the mirrored [R.15a.3.p3.h5zr]. -/
theorem vertexRight_hard_T0T1V_momenta (f : Fin th.nf) (t : GE.Term (CtGraphs.vertexRightQ false f))
    (H : GE.HardSplit (CtGraphs.vertexRightQ false f)) (hx : H.extra = false) (η : ℝ) (d c : ℂ) (k : LC)
    (hins : ∀ h, t.ins h = 1) (hres : ∀ e, t.res e = none) (h7 : GE.ltCoeff t H.dir 7 = 0) (h5 : GE.ltCoeff t H.dir 5 = 0) :
    GE.flatMatD H d ((GE.elemSlice (GE.chainElemsD t H η .momenta [0, 5, 7, 10, 2]
        [(4, (c, .lin [(1, [Chain.Atom.vec (GE.cvec wilsonDir)])],
          .lin (GE.fsmul (-1) (GE.momLine t H 4 k))))]) 1 7).foldr GE.fmul GE.fone) =
      (Complex.I * (t.kin.charge f : ℂ) * (Complex.I * ((4 * Real.pi : ℝ) : ℂ)) *
        (Complex.I / Model.SM.feynmanDenom false (GE.sqD t H 7) η) * (Complex.I * (t.kin.charge f : ℂ)) *
        (Complex.I / Model.SM.feynmanDenom false (GE.sqD t H 10) η) * (Complex.I * ((4 * Real.pi : ℝ) : ℂ))) • (γ (GE.cvec wilsonDir) * γ (GE.cvec (t.propMom 10 H.loops)) * γ (GE.cvec t.kin.projectorP) * γ (GE.cvec (t.propMom 7 H.loops)) * γ (GE.cvec k) * γ (GE.cvec (t.propMom 5 H.loops)) * γ (GE.cvec t.kin.projectorP)) +
        (H.lsq : ℂ) • (((Complex.I * (t.kin.charge f : ℂ) * (Complex.I * ((4 * Real.pi : ℝ) : ℂ)) *
        (Complex.I / Model.SM.feynmanDenom false (GE.sqD t H 7) η) * (Complex.I * (t.kin.charge f : ℂ)) *
        (Complex.I / Model.SM.feynmanDenom false (GE.sqD t H 10) η) * (Complex.I * ((4 * Real.pi : ℝ) : ℂ))) * GE.ltCoeff t H.dir 4 * GE.ltCoeff t H.dir 10) / (d - 2)) •
          ((2 : ℂ) • (γ (GE.cvec wilsonDir) * γ (GE.cvec (t.propMom 7 H.loops)) * γ (GE.cvec t.kin.projectorP) * γ (GE.cvec (t.propMom 5 H.loops)) * γ (GE.cvec t.kin.projectorP)) + (d - 2) • (γ (GE.cvec wilsonDir) * γ (GE.cvec t.kin.projectorP) * γ (GE.cvec (t.propMom 7 H.loops)) * γ (GE.cvec (t.propMom 5 H.loops)) * γ (GE.cvec t.kin.projectorP)) -
            γ (GE.cvec wilsonDir) * γ FourD.nP * γ (GE.cvec t.kin.projectorP) * γ (GE.cvec (t.propMom 7 H.loops)) * γ FourD.nM * γ (GE.cvec (t.propMom 5 H.loops)) * γ (GE.cvec t.kin.projectorP) -
            γ (GE.cvec wilsonDir) * γ FourD.nM * γ (GE.cvec t.kin.projectorP) * γ (GE.cvec (t.propMom 7 H.loops)) * γ FourD.nP * γ (GE.cvec (t.propMom 5 H.loops)) * γ (GE.cvec t.kin.projectorP)) := by
  generalize hY : (GE.elemSlice (GE.chainElemsD t H η .momenta [0, 5, 7, 10, 2]
        [(4, (c, .lin [(1, [Chain.Atom.vec (GE.cvec wilsonDir)])],
          .lin (GE.fsmul (-1) (GE.momLine t H 4 k))))]) 1 7).foldr GE.fmul GE.fone = Y
  simp (config := {decide := true}) [GE.chainElemsD, GE.elemSlice, GE.quarkLineD,
      GE.vertexLineD, GE.ctVertexLineD, hins, hres, GE.matLine, GE.findField, List.finRange_succ,
      GE.momLine, GE.fmul, GE.fone, GE.fsmul, GE.Canon.isCut, GE.hList, List.find?,
      Model.SM.lineRule, Model.SM.qqg, Model.SM.V_74, Model.SM.GC_11, Chain.sideConj, FieldKind.dual, map_ofNat, h7, h5] at hY
  rw [← hY, GE.flatMatD_sixteen_zero_rev, GE.flatMatD_vec7_lT2_rev H hx]
  refine congrArg₂ (· + ·) (congrArg (fun z : ℂ => z • _) ?_)
    (congrArg (fun z : ℂ => (H.lsq : ℂ) • (z / (d - 2)) • _) ?_) <;>
  · push_cast
    ring

set_option maxHeartbeats 1600000 in
/-- **[R.15a.3.p3.h5zz92]** [R.15a.3.p3.h5zz92] on the antiquark graph `vertexRightQ true f`
(forward shape, mirror of [R.15a.3.p3.h5zu]). -/
theorem antiVertexRight_hard_T0T1V_momenta (f : Fin th.nf) (t : GE.Term (CtGraphs.vertexRightQ true f))
    (H : GE.HardSplit (CtGraphs.vertexRightQ true f)) (hx : H.extra = false) (η : ℝ) (d c : ℂ) (k : LC)
    (hins : ∀ h, t.ins h = 1) (hres : ∀ e, t.res e = none) (h11 : GE.ltCoeff t H.dir 11 = 0) (h5 : GE.ltCoeff t H.dir 5 = 0) :
    GE.flatMatD H d ((GE.elemSlice (GE.chainElemsD t H η .momenta [1, 3, 11, 8, 6]
        [(4, (c, .lin [(1, [Chain.Atom.vec (GE.cvec wilsonDir)])],
          .lin (GE.fsmul (-1) (GE.momLine t H 4 k))))]) 1 7).foldr GE.fmul GE.fone) =
      (Complex.I * (t.kin.charge f : ℂ) * (Complex.I * ((4 * Real.pi : ℝ) : ℂ)) *
        (Complex.I / Model.SM.feynmanDenom false (GE.sqD t H 11) η) * (Complex.I * (t.kin.charge f : ℂ)) *
        (Complex.I / Model.SM.feynmanDenom false (GE.sqD t H 3) η) * (Complex.I * ((4 * Real.pi : ℝ) : ℂ))) • (γ (GE.cvec t.kin.projectorP) * γ (GE.cvec (t.propMom 5 H.loops)) * γ (GE.cvec k) * γ (GE.cvec (t.propMom 11 H.loops)) * γ (GE.cvec t.kin.projectorP) * γ (GE.cvec (t.propMom 3 H.loops)) * γ (GE.cvec wilsonDir)) +
        (H.lsq : ℂ) • (((Complex.I * (t.kin.charge f : ℂ) * (Complex.I * ((4 * Real.pi : ℝ) : ℂ)) *
        (Complex.I / Model.SM.feynmanDenom false (GE.sqD t H 11) η) * (Complex.I * (t.kin.charge f : ℂ)) *
        (Complex.I / Model.SM.feynmanDenom false (GE.sqD t H 3) η) * (Complex.I * ((4 * Real.pi : ℝ) : ℂ))) * GE.ltCoeff t H.dir 4 * GE.ltCoeff t H.dir 3) / (d - 2)) •
          ((2 : ℂ) • (γ (GE.cvec t.kin.projectorP) * γ (GE.cvec (t.propMom 5 H.loops)) * γ (GE.cvec t.kin.projectorP) * γ (GE.cvec (t.propMom 11 H.loops)) * γ (GE.cvec wilsonDir)) + (d - 2) • (γ (GE.cvec t.kin.projectorP) * γ (GE.cvec (t.propMom 5 H.loops)) * γ (GE.cvec (t.propMom 11 H.loops)) * γ (GE.cvec t.kin.projectorP) * γ (GE.cvec wilsonDir)) -
            γ (GE.cvec t.kin.projectorP) * γ (GE.cvec (t.propMom 5 H.loops)) * γ FourD.nP * γ (GE.cvec (t.propMom 11 H.loops)) * γ (GE.cvec t.kin.projectorP) * γ FourD.nM * γ (GE.cvec wilsonDir) -
            γ (GE.cvec t.kin.projectorP) * γ (GE.cvec (t.propMom 5 H.loops)) * γ FourD.nM * γ (GE.cvec (t.propMom 11 H.loops)) * γ (GE.cvec t.kin.projectorP) * γ FourD.nP * γ (GE.cvec wilsonDir)) := by
  generalize hY : (GE.elemSlice (GE.chainElemsD t H η .momenta [1, 3, 11, 8, 6]
        [(4, (c, .lin [(1, [Chain.Atom.vec (GE.cvec wilsonDir)])],
          .lin (GE.fsmul (-1) (GE.momLine t H 4 k))))]) 1 7).foldr GE.fmul GE.fone = Y
  simp (config := {decide := true}) [GE.chainElemsD, GE.elemSlice, GE.quarkLineD,
      GE.vertexLineD, GE.ctVertexLineD, hins, hres, GE.matLine, GE.findField, List.finRange_succ,
      GE.momLine, GE.fmul, GE.fone, GE.fsmul, GE.Canon.isCut, GE.hList, List.find?,
      Model.SM.lineRule, Model.SM.qqg, Model.SM.V_74, Model.SM.GC_11, Chain.sideConj, FieldKind.dual, map_ofNat, h11, h5] at hY
  rw [← hY, GE.flatMatD_sixteen_zero, GE.flatMatD_vec7_lT2 H hx]
  refine congrArg₂ (· + ·) (congrArg (fun z : ℂ => z • _) ?_)
    (congrArg (fun z : ℂ => (H.lsq : ℂ) • (z / (d - 2)) • _) ?_) <;>
  · push_cast
    ring

set_option maxHeartbeats 1600000 in
/-- **[R.15a.3.p3.h5zz93] The hard matrix of `T₁V` on `vertexRight`, momenta photon mode** (mirror of
[R.15a.3.p3.h5zv]): `E[3..7] = C P̸ p̸₇ k̸ p̸₅ P̸`. Here with any coefficient `x`
of `l̸_T` at the K-marked end (B133 (A)). -/
theorem vertexRight_hard_T1V_momenta_lin (f : Fin th.nf) (t : GE.Term (CtGraphs.vertexRightQ false f))
    (H : GE.HardSplit (CtGraphs.vertexRightQ false f)) (η : ℝ) (d c : ℂ) (k : LC) (x : ℂ) (hins : ∀ h, t.ins h = 1) (hres : ∀ e, t.res e = none)
    (h7 : GE.ltCoeff t H.dir 7 = 0) (h5 : GE.ltCoeff t H.dir 5 = 0) :
    GE.flatMatD H d ((GE.elemSlice (GE.chainElemsD t H η .momenta [0, 5, 7, 10, 2]
        [(4, (c, .lin [(1, [Chain.Atom.vec (GE.cvec wilsonDir)])],
          .lin (GE.fsmul (-1) [(1, [Chain.Atom.vec (GE.cvec k)]), (x, [Chain.Atom.lT])])))]) 3 7).foldr GE.fmul GE.fone) =
      (Complex.I * (t.kin.charge f : ℂ) * (Complex.I * ((4 * Real.pi : ℝ) : ℂ) *
          (Complex.I / Model.SM.feynmanDenom false (GE.sqD t H 7) η *
            (Complex.I * (t.kin.charge f : ℂ))))) • (γ (GE.cvec t.kin.projectorP) * γ (GE.cvec (t.propMom 7 H.loops)) * γ (GE.cvec k) * γ (GE.cvec (t.propMom 5 H.loops)) * γ (GE.cvec t.kin.projectorP)) := by
  generalize hY : (GE.elemSlice (GE.chainElemsD t H η .momenta [0, 5, 7, 10, 2]
        [(4, (c, .lin [(1, [Chain.Atom.vec (GE.cvec wilsonDir)])],
          .lin (GE.fsmul (-1) [(1, [Chain.Atom.vec (GE.cvec k)]), (x, [Chain.Atom.lT])])))]) 3 7).foldr GE.fmul GE.fone = Y
  simp (config := {decide := true}) [GE.chainElemsD, GE.elemSlice, GE.quarkLineD,
      GE.vertexLineD, GE.ctVertexLineD, hins, hres, GE.matLine, GE.findField, List.finRange_succ,
      GE.momLine, GE.fmul, GE.fone, GE.fsmul, GE.Canon.isCut, GE.hList, List.find?,
      Model.SM.lineRule, Model.SM.qqg, Model.SM.V_74, Model.SM.GC_11, Chain.sideConj, FieldKind.dual, map_ofNat, h7, h5] at hY
  rw [← hY, GE.flatMatD_eight_zero, GE.flatMatD_vec5_lT1]
  refine congrArg (fun z : ℂ => z • _) ?_
  push_cast
  ring

/-- **[R.15a.3.p3.h5zz93] The hard matrix of `T₁V` on `vertexRight`, momenta photon mode** (mirror of
[R.15a.3.p3.h5zv]): `E[3..7] = C P̸ p̸₇ k̸ p̸₅ P̸`. -/
theorem vertexRight_hard_T1V_momenta (f : Fin th.nf) (t : GE.Term (CtGraphs.vertexRightQ false f))
    (H : GE.HardSplit (CtGraphs.vertexRightQ false f)) (η : ℝ) (d c : ℂ) (k : LC) (hins : ∀ h, t.ins h = 1) (hres : ∀ e, t.res e = none)
    (h7 : GE.ltCoeff t H.dir 7 = 0) (h5 : GE.ltCoeff t H.dir 5 = 0) :
    GE.flatMatD H d ((GE.elemSlice (GE.chainElemsD t H η .momenta [0, 5, 7, 10, 2]
        [(4, (c, .lin [(1, [Chain.Atom.vec (GE.cvec wilsonDir)])],
          .lin (GE.fsmul (-1) (GE.momLine t H 4 k))))]) 3 7).foldr GE.fmul GE.fone) =
      (Complex.I * (t.kin.charge f : ℂ) * (Complex.I * ((4 * Real.pi : ℝ) : ℂ) *
          (Complex.I / Model.SM.feynmanDenom false (GE.sqD t H 7) η *
            (Complex.I * (t.kin.charge f : ℂ))))) • (γ (GE.cvec t.kin.projectorP) * γ (GE.cvec (t.propMom 7 H.loops)) * γ (GE.cvec k) * γ (GE.cvec (t.propMom 5 H.loops)) * γ (GE.cvec t.kin.projectorP)) :=
  vertexRight_hard_T1V_momenta_lin f t H η d c k (GE.ltCoeff t H.dir 4) hins hres h7 h5

set_option maxHeartbeats 1600000 in
/-- **[R.15a.3.p3.h5zz93]** [R.15a.3.p3.h5zz93] on the antiquark graph: `E[1..5] = C P̸ p̸₅ k̸ p̸₁₁ P̸`. Here with any coefficient `x`
of `l̸_T` at the K-marked end (B133 (A)). -/
theorem antiVertexRight_hard_T1V_momenta_lin (f : Fin th.nf) (t : GE.Term (CtGraphs.vertexRightQ true f))
    (H : GE.HardSplit (CtGraphs.vertexRightQ true f)) (η : ℝ) (d c : ℂ) (k : LC) (x : ℂ) (hins : ∀ h, t.ins h = 1) (hres : ∀ e, t.res e = none)
    (h11 : GE.ltCoeff t H.dir 11 = 0) (h5 : GE.ltCoeff t H.dir 5 = 0) :
    GE.flatMatD H d ((GE.elemSlice (GE.chainElemsD t H η .momenta [1, 3, 11, 8, 6]
        [(4, (c, .lin [(1, [Chain.Atom.vec (GE.cvec wilsonDir)])],
          .lin (GE.fsmul (-1) [(1, [Chain.Atom.vec (GE.cvec k)]), (x, [Chain.Atom.lT])])))]) 1 5).foldr GE.fmul GE.fone) =
      (Complex.I * (t.kin.charge f : ℂ) * (Complex.I * ((4 * Real.pi : ℝ) : ℂ) *
          (Complex.I / Model.SM.feynmanDenom false (GE.sqD t H 11) η *
            (Complex.I * (t.kin.charge f : ℂ))))) • (γ (GE.cvec t.kin.projectorP) * γ (GE.cvec (t.propMom 5 H.loops)) * γ (GE.cvec k) * γ (GE.cvec (t.propMom 11 H.loops)) * γ (GE.cvec t.kin.projectorP)) := by
  generalize hY : (GE.elemSlice (GE.chainElemsD t H η .momenta [1, 3, 11, 8, 6]
        [(4, (c, .lin [(1, [Chain.Atom.vec (GE.cvec wilsonDir)])],
          .lin (GE.fsmul (-1) [(1, [Chain.Atom.vec (GE.cvec k)]), (x, [Chain.Atom.lT])])))]) 1 5).foldr GE.fmul GE.fone = Y
  simp (config := {decide := true}) [GE.chainElemsD, GE.elemSlice, GE.quarkLineD,
      GE.vertexLineD, GE.ctVertexLineD, hins, hres, GE.matLine, GE.findField, List.finRange_succ,
      GE.momLine, GE.fmul, GE.fone, GE.fsmul, GE.Canon.isCut, GE.hList, List.find?,
      Model.SM.lineRule, Model.SM.qqg, Model.SM.V_74, Model.SM.GC_11, Chain.sideConj, FieldKind.dual, map_ofNat, h11, h5] at hY
  rw [← hY, GE.flatMatD_eight_zero, GE.flatMatD_vec5_lT1]
  refine congrArg (fun z : ℂ => z • _) ?_
  push_cast
  ring

/-- **[R.15a.3.p3.h5zz93]** [R.15a.3.p3.h5zz93] on the antiquark graph: `E[1..5] = C P̸ p̸₅ k̸ p̸₁₁ P̸`. -/
theorem antiVertexRight_hard_T1V_momenta (f : Fin th.nf) (t : GE.Term (CtGraphs.vertexRightQ true f))
    (H : GE.HardSplit (CtGraphs.vertexRightQ true f)) (η : ℝ) (d c : ℂ) (k : LC) (hins : ∀ h, t.ins h = 1) (hres : ∀ e, t.res e = none)
    (h11 : GE.ltCoeff t H.dir 11 = 0) (h5 : GE.ltCoeff t H.dir 5 = 0) :
    GE.flatMatD H d ((GE.elemSlice (GE.chainElemsD t H η .momenta [1, 3, 11, 8, 6]
        [(4, (c, .lin [(1, [Chain.Atom.vec (GE.cvec wilsonDir)])],
          .lin (GE.fsmul (-1) (GE.momLine t H 4 k))))]) 1 5).foldr GE.fmul GE.fone) =
      (Complex.I * (t.kin.charge f : ℂ) * (Complex.I * ((4 * Real.pi : ℝ) : ℂ) *
          (Complex.I / Model.SM.feynmanDenom false (GE.sqD t H 11) η *
            (Complex.I * (t.kin.charge f : ℂ))))) • (γ (GE.cvec t.kin.projectorP) * γ (GE.cvec (t.propMom 5 H.loops)) * γ (GE.cvec k) * γ (GE.cvec (t.propMom 11 H.loops)) * γ (GE.cvec t.kin.projectorP)) :=
  antiVertexRight_hard_T1V_momenta_lin f t H η d c k (GE.ltCoeff t H.dir 4) hins hres h11 h5

/-- **[R.15a.3.p3.h5zz94]** Side-generic [R.15a.3.p3.h5zw3]: continuity at `η = 0` of
`c₁ (c₂ (i/den_left(p) c₄)) • A`, `p ≠ 0`. -/
theorem continuousAt_hard_shape1_side (left : Bool) (c₁ c₂ c₄ p5 : ℂ) (A : Matrix (Fin 4) (Fin 4) ℂ)
    (h5 : p5 ≠ 0) :
    ContinuousAt (fun η : ℝ =>
      (c₁ * (c₂ * (Complex.I / Model.SM.feynmanDenom left p5 η * c₄))) • A) 0 := by
  unfold Model.SM.feynmanDenom
  fun_prop (disch := simp [h5])

/-- **[R.15a.3.p3.h5zz94] The `η → 0` limit of the `T₁V` hard matrix on `vertexRightQ a f`** (mirror of
[R.15a.3.p3.h5zz]; both photon modes, [R.15a.3.p3.h5zz90], [R.15a.3.p3.h5zz93]): continuous at `η = 0`
off `den(propMom (cond a 11 7)) = 0`. -/
theorem vertexRightQ_hard_T1V_continuousAt (a : Bool) (f : Fin th.nf)
    (t : GE.Term (CtGraphs.vertexRightQ a f)) (H : GE.HardSplit (CtGraphs.vertexRightQ a f)) (d c : ℂ)
    (k : LC) (hins : ∀ h, t.ins h = 1) (hres : ∀ e, t.res e = none) (h7 : GE.ltCoeff t H.dir (cond a 11 7) = 0)
    (h5 : GE.ltCoeff t H.dir 5 = 0) (hd7 : GE.sqD t H (cond a 11 7) ≠ 0) (pm : GE.PhotonMode) :
    ContinuousAt (fun η : ℝ => GE.flatMatD H d ((GE.elemSlice (GE.chainElemsD t H η pm
        (cond a [1, 3, 11, 8, 6] [0, 5, 7, 10, 2])
        [(4, (c, .lin [(1, [Chain.Atom.vec (GE.cvec wilsonDir)])],
          .lin (GE.fsmul (-1) (GE.momLine t H 4 k))))]) (cond a 1 3) (cond a 5 7)).foldr GE.fmul GE.fone)) 0 := by
  cases a <;> cases pm
  · simp only [Bool.cond_false, vertexRight_hard_T1V f t H _ d c k hins hres h7 h5]
    exact continuousAt_hard_shape1_side false _ _ _ _ _ hd7
  · simp only [Bool.cond_false, vertexRight_hard_T1V_momenta f t H _ d c k hins hres h7 h5]
    exact continuousAt_hard_shape1_side false _ _ _ _ _ hd7
  · simp only [Bool.cond_true, antiVertexRight_hard_T1V f t H _ d c k hins hres h7 h5]
    exact continuousAt_hard_shape1_side false _ _ _ _ _ hd7
  · simp only [Bool.cond_true, antiVertexRight_hard_T1V_momenta f t H _ d c k hins hres h7 h5]
    exact continuousAt_hard_shape1_side false _ _ _ _ _ hd7

end DISFact
