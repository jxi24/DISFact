import DISFact.Assembly.UVCancelVertexRightFactors
import DISFact.Assembly.UVCancelVertexLeftFlat

/-!
# [R.15a.3.p3] `T₁V`/`T₀T₁V` on `vertexRightQ a f`: gluon choices and flat matrices (B62)

Mirror copy (route (R3), B62 "Stretch 14") of `UVCancelVertexLeftFlat.lean`. The slices of
`vertexRight` are those of the antiquark `vertexLeft` graph and vice versa ([R.15a.3.p3.h5zz83]):
the hard piece is again `V(2) L(·) V(4) L(·) V(1)` with the roles of propagator and cut line swapped
(`L(7)` propagator on the right, `L(5)` cut), and the right-side lines carry `feynmanDenom false`;
the `sideConj false` signs cancel in pairs.
-/

namespace DISFact

open Filter MeasureTheory Set Topology

variable {nf : ℕ} {th : QCDTheory}

/-- **[R.15a.3.p3.h5zz88] Gluon lines of `vertexRightQ a f`** (mirror of [R.15a.3.p3.h5za]): the
only gluon line is `3`–`4` with representative `4`; it has no end at the target. -/
theorem vertexRightQ_gluonReps (a : Bool) (f : Fin nf) :
    GE.innerGluonReps (Γ := CtGraphs.vertexRightQ a f) = [4] ∧
      GE.tgtGluonReps (Γ := CtGraphs.vertexRightQ a f) = [] := by
  cases a <;> constructor <;>
    simp (config := {decide := true}) [GE.innerGluonReps, GE.tgtGluonReps, GE.gluonReps,
      List.finRange_succ, FieldKind.dual]

/-- **[R.15a.3.p3.h5zz88] The choice list `chs`** on `vertexRightQ a f` (mirror of
[R.15a.3.p3.h5zb]): one choice `[(4, x)]` when the gluon line has a single term `x` at `4`. -/
theorem vertexRightQ_chs (a : Bool) (f : Fin nf) (t : GE.Term (CtGraphs.vertexRightQ a f))
    (H : GE.HardSplit (CtGraphs.vertexRightQ a f)) (η : ℝ) (x : ℂ × GE.GEnd × GE.GEnd)
    (hx : GE.gluonTermsD t H η 4 = [x]) (μT : Fin (CtGraphs.vertexRightQ a f).g.nH → Fin 4) :
    (((GE.innerGluonReps (Γ := CtGraphs.vertexRightQ a f)).map fun h =>
        (GE.gluonTermsD t H η h).map fun x => (h, x)).sections).map
          (fun ch => ch ++ (GE.tgtGluonReps (Γ := CtGraphs.vertexRightQ a f)).map (GE.tgtGluonEntry μT)) =
      [[(4, x)]] := by
  obtain ⟨h1, h2⟩ := vertexRightQ_gluonReps a f
  rw [h1, h2]
  simp [hx, List.sections]

/-- **[R.15a.3.p3.h5zz88] The hard matrix [GE.E24x] on `vertexRightQ a f`** (mirror of
[R.15a.3.p3.h5zc]): the flat matrix of the one hard line of the choice `[(4, x)]`. -/
theorem vertexRightQ_pairHardMatD (a : Bool) (f : Fin nf) (t : GE.Term (CtGraphs.vertexRightQ a f))
    (H : GE.HardSplit (CtGraphs.vertexRightQ a f)) (η : ℝ) (d : ℂ) (pm : GE.PhotonMode)
    (hs : List (Fin (CtGraphs.vertexRightQ a f).g.nH)) (x : ℂ × GE.GEnd × GE.GEnd)
    (hx : GE.gluonTermsD t H η 4 = [x]) (μT : Fin (CtGraphs.vertexRightQ a f).g.nH → Fin 4) :
    GE.pairHardMatD t H η d pm hs μT = GE.flatMatD H d (GE.pairHardLineD t H η pm hs [(4, x)]) := by
  obtain ⟨h1, h2⟩ := vertexRightQ_gluonReps a f
  unfold GE.pairHardMatD
  rw [h1, h2]
  simp [hx, List.sections]

/-- **[R.15a.3.p3.h5zz89] The outer piece of `T₁V` on `vertexRight`** (mirror of [R.15a.3.p3.h5zf];
the slices of [R.15a.3.p3.h5zz83]): `E[0..2] γ⁺ E[8..8] = L(2) V(3) L(10) γ⁺/2 L(0) =
(i/den(p₁₀)) (i g) (n·p₁₀) γ⁺` with the right-side denominator `feynmanDenom false` (the factors
`sideConj false` of `V(3)` and `L(10)` multiply to the left-side product). -/
theorem vertexRight_outer (f : Fin th.nf) (t : GE.Term (CtGraphs.vertexRightQ false f))
    (H : GE.HardSplit (CtGraphs.vertexRightQ false f)) (η : ℝ) (d : ℂ) (pm : GE.PhotonMode) (c : ℂ)
    (e₂ : GE.GEnd) (hins : ∀ h, t.ins h = 1) (hres : ∀ e, t.res e = none) :
    GE.flatMatD H d (GE.fmul ((GE.elemSlice (GE.chainElemsD t H η pm [0, 5, 7, 10, 2]
        [(4, (c, .lin [(1, [Chain.Atom.vec (GE.cvec wilsonDir)])], e₂))]) 0 2).foldr GE.fmul GE.fone)
      (GE.fmul GE.gPlusLine
        ((GE.elemSlice (GE.chainElemsD t H η pm [0, 5, 7, 10, 2]
          [(4, (c, .lin [(1, [Chain.Atom.vec (GE.cvec wilsonDir)])], e₂))]) 8 8).foldr
          GE.fmul GE.fone))) =
      (Complex.I / Model.SM.feynmanDenom false (GE.sqD t H 10) η *
          (Complex.I * ((4 * Real.pi : ℝ) : ℂ)) * (LC.dot wilsonDir (t.propMom 10 H.loops) : ℂ)) •
        DiracModel4.γ (GE.cvec ⟨0, 1, 0⟩) := by
  have hl : GE.fmul ((GE.elemSlice (GE.chainElemsD t H η pm [0, 5, 7, 10, 2]
        [(4, (c, .lin [(1, [Chain.Atom.vec (GE.cvec wilsonDir)])], e₂))]) 0 2).foldr GE.fmul GE.fone)
      (GE.fmul GE.gPlusLine
        ((GE.elemSlice (GE.chainElemsD t H η pm [0, 5, 7, 10, 2]
          [(4, (c, .lin [(1, [Chain.Atom.vec (GE.cvec wilsonDir)])], e₂))]) 8 8).foldr
          GE.fmul GE.fone)) =
      [(2⁻¹ * (Complex.I / Model.SM.feynmanDenom false (GE.sqD t H 10) η *
            (Complex.I * ((4 * Real.pi : ℝ) : ℂ))),
          [Chain.Atom.vec (GE.cvec wilsonDir), Chain.Atom.vec (GE.cvec (t.propMom 10 H.loops)),
            Chain.Atom.vec (GE.cvec ⟨0, 1, 0⟩)]),
        (2⁻¹ * (Complex.I / Model.SM.feynmanDenom false (GE.sqD t H 10) η * GE.ltCoeff t H.dir 10 *
            (Complex.I * ((4 * Real.pi : ℝ) : ℂ))),
          [Chain.Atom.vec (GE.cvec wilsonDir), Chain.Atom.lT, Chain.Atom.vec (GE.cvec ⟨0, 1, 0⟩)])] := by
    simp (config := {decide := true}) [GE.chainElemsD, GE.elemSlice, GE.quarkLineD, GE.vertexLineD,
      GE.ctVertexLineD, hins, hres, GE.matLine, GE.findField, List.finRange_succ,
      GE.momLine, GE.fmul, GE.fone, GE.fsmul, GE.Canon.isCut, GE.hList, List.find?,
      Model.SM.lineRule, Model.SM.qqg, Model.SM.V_74, Model.SM.GC_11, Chain.sideConj, GE.gPlusLine,
      FieldKind.dual, map_ofNat]
    constructor <;> ring
  have hw : wilsonDir = ⟨0, 1, 0⟩ := rfl
  rw [hl, GE.flatMatD_vec3_lT1, hw, gPlus_slash_gPlus, smul_smul]
  refine congrArg (fun z : ℂ => z • DiracModel4.γ (GE.cvec ⟨0, 1, 0⟩)) ?_
  ring

/-- **[R.15a.3.p3.h5zz89]** [R.15a.3.p3.h5zz89] on the antiquark graph `vertexRightQ true f`
(reversed chain `1, 3, 11, 8, 6`): `E[0..0] γ⁺ E[6..8] = L(6) γ⁺/2 L(3) V(3) L(1)`, `p₃ = propMom 3`. -/
theorem antiVertexRight_outer (f : Fin th.nf) (t : GE.Term (CtGraphs.vertexRightQ true f))
    (H : GE.HardSplit (CtGraphs.vertexRightQ true f)) (η : ℝ) (d : ℂ) (pm : GE.PhotonMode) (c : ℂ)
    (e₂ : GE.GEnd) (hins : ∀ h, t.ins h = 1) (hres : ∀ e, t.res e = none) :
    GE.flatMatD H d (GE.fmul ((GE.elemSlice (GE.chainElemsD t H η pm [1, 3, 11, 8, 6]
        [(4, (c, .lin [(1, [Chain.Atom.vec (GE.cvec wilsonDir)])], e₂))]) 0 0).foldr GE.fmul GE.fone)
      (GE.fmul GE.gPlusLine
        ((GE.elemSlice (GE.chainElemsD t H η pm [1, 3, 11, 8, 6]
          [(4, (c, .lin [(1, [Chain.Atom.vec (GE.cvec wilsonDir)])], e₂))]) 6 8).foldr
          GE.fmul GE.fone))) =
      (Complex.I / Model.SM.feynmanDenom false (GE.sqD t H 3) η *
          (Complex.I * ((4 * Real.pi : ℝ) : ℂ)) * (LC.dot wilsonDir (t.propMom 3 H.loops) : ℂ)) •
        DiracModel4.γ (GE.cvec ⟨0, 1, 0⟩) := by
  have hl : GE.fmul ((GE.elemSlice (GE.chainElemsD t H η pm [1, 3, 11, 8, 6]
        [(4, (c, .lin [(1, [Chain.Atom.vec (GE.cvec wilsonDir)])], e₂))]) 0 0).foldr GE.fmul GE.fone)
      (GE.fmul GE.gPlusLine
        ((GE.elemSlice (GE.chainElemsD t H η pm [1, 3, 11, 8, 6]
          [(4, (c, .lin [(1, [Chain.Atom.vec (GE.cvec wilsonDir)])], e₂))]) 6 8).foldr
          GE.fmul GE.fone)) =
      [(2⁻¹ * (Complex.I / Model.SM.feynmanDenom false (GE.sqD t H 3) η *
            (Complex.I * ((4 * Real.pi : ℝ) : ℂ))),
          [Chain.Atom.vec (GE.cvec ⟨0, 1, 0⟩), Chain.Atom.vec (GE.cvec (t.propMom 3 H.loops)),
            Chain.Atom.vec (GE.cvec wilsonDir)]),
        (2⁻¹ * (Complex.I / Model.SM.feynmanDenom false (GE.sqD t H 3) η * GE.ltCoeff t H.dir 3 *
            (Complex.I * ((4 * Real.pi : ℝ) : ℂ))),
          [Chain.Atom.vec (GE.cvec ⟨0, 1, 0⟩), Chain.Atom.lT, Chain.Atom.vec (GE.cvec wilsonDir)])] := by
    simp (config := {decide := true}) [GE.chainElemsD, GE.elemSlice, GE.quarkLineD, GE.vertexLineD,
      GE.ctVertexLineD, hins, hres, GE.matLine, GE.findField, List.finRange_succ,
      GE.momLine, GE.fmul, GE.fone, GE.fsmul, GE.Canon.isCut, GE.hList, List.find?,
      Model.SM.lineRule, Model.SM.qqg, Model.SM.V_74, Model.SM.GC_11, Chain.sideConj, GE.gPlusLine,
      FieldKind.dual, map_ofNat]
    constructor <;> ring
  have hw : wilsonDir = ⟨0, 1, 0⟩ := rfl
  rw [hl, GE.flatMatD_vec3_lT1, hw, gPlus_slash_gPlus, smul_smul]
  refine congrArg (fun z : ℂ => z • DiracModel4.γ (GE.cvec ⟨0, 1, 0⟩)) ?_
  ring

/-- **[R.15a.3.p3.h5zz89]** [R.15a.3.p3.h5zz89] over `vertexRightQ a f`: the outer piece is
`(i/den(p)) (i g) (n·p) γ⁺` with `den = feynmanDenom false`, `p = propMom 10` (antiquark graph `propMom 3`). -/
theorem vertexRightQ_outer (a : Bool) (f : Fin th.nf) (t : GE.Term (CtGraphs.vertexRightQ a f))
    (H : GE.HardSplit (CtGraphs.vertexRightQ a f)) (η : ℝ) (d : ℂ) (pm : GE.PhotonMode) (c : ℂ)
    (e₂ : GE.GEnd) (hins : ∀ h, t.ins h = 1) (hres : ∀ e, t.res e = none) :
    GE.flatMatD H d (GE.fmul ((GE.elemSlice (GE.chainElemsD t H η pm (cond a [1, 3, 11, 8, 6] [0, 5, 7, 10, 2])
        [(4, (c, .lin [(1, [Chain.Atom.vec (GE.cvec wilsonDir)])], e₂))]) 0 (cond a 0 2)).foldr GE.fmul GE.fone)
      (GE.fmul GE.gPlusLine
        ((GE.elemSlice (GE.chainElemsD t H η pm (cond a [1, 3, 11, 8, 6] [0, 5, 7, 10, 2])
          [(4, (c, .lin [(1, [Chain.Atom.vec (GE.cvec wilsonDir)])], e₂))]) (cond a 6 8) 8).foldr
          GE.fmul GE.fone))) =
      (Complex.I / Model.SM.feynmanDenom false (GE.sqD t H (cond a 3 10)) η *
          (Complex.I * ((4 * Real.pi : ℝ) : ℂ)) * (LC.dot wilsonDir (t.propMom (cond a 3 10) H.loops) : ℂ)) •
        DiracModel4.γ (GE.cvec ⟨0, 1, 0⟩) := by
  cases a
  · exact vertexRight_outer f t H η d pm c e₂ hins hres
  · exact antiVertexRight_outer f t H η d pm c e₂ hins hres

/-- **[R.15a.3.p3.h5zz89]** Mirror of [R.15a.3.p3.h5zi] over `vertexRightQ a f`: the target lines of
[R.15a.3.p3.h5zz86] (`L(2)`, `L(0)`; antiquark graph `L(6)`, `L(1)`) give `γ⁺/2`. -/
theorem vertexRightQ_outer_T0T1V (a : Bool) (f : Fin th.nf) (t : GE.Term (CtGraphs.vertexRightQ a f))
    (ℓ : GE.FullLoop (CtGraphs.vertexRightQ a f)) (η : ℝ) (hins : ∀ h, t.ins h = 1) (hres : ∀ e, t.res e = none) :
    GE.quarkLineMat t ℓ η (cond a 6 2) * ((1 / 2 : ℂ) • GE.D4.γ (GE.cvec ⟨0, 1, 0⟩)) *
        GE.quarkLineMat t ℓ η (cond a 1 0) = (1 / 2 : ℂ) • GE.D4.γ (GE.cvec ⟨0, 1, 0⟩) := by
  cases a <;> simp (config := {decide := true}) [GE.quarkLineMat, hins, hres]

/-- **[R.15a.3.p3.h5zz89]** Mirror of [R.15a.3.p3.h5zk] over `vertexRightQ a f`: no `l̸_T` on the hard
line `L(7)` (antiquark graph `L(11)`) and the cut line `1`–`4` read at its left half-edge `5`: every
loop flows into `{0, 3}` ([R.15a.3.p3.h4z10]). -/
theorem vertexRightQ_ltCoeff_hard (a : Bool) (f : Fin nf) {t u : GE.Term (CtGraphs.vertexRightQ a f)}
    (hu : u ∈ (approxTerm {0, 3} t).support) (dir : Fin (CtGraphs.vertexRightQ a f).g.loops → ℤ) :
    GE.ltCoeff u dir (cond a 11 7) = 0 ∧ GE.ltCoeff u dir 5 = 0 := by
  have hl := (approxTerm_support_subs _ t u hu).2
  have hI := CtGraphs.inflowLoops_vertexRightQ_targetVertex a f t.route
  cases a <;>
  constructor <;> refine GE.ltCoeff_eq_zero_of_perp _ _ _ fun j k => ?_ <;>
    simp (config := {decide := true}) [hl, momProj, GE.MomSub.comp, hardSub, hI,
      GE.CompScale.collinear, apply_ite GE.CompScale.perp]

/-- **[R.15a.3.p3.h5zz90] The hard piece of `T₁V` on `vertexRight`** (mirror of [R.15a.3.p3.h5zo]):
`E[3..7] = V(2) L(7) V(4) L(5) V(1)` (the element string of [R.15a.3.p3.h5zo]; here `L(7)` is the
right-side propagator `4`–`2`, `den = feynmanDenom false`, and `L(5)` the cut line `1`–`4`) is
`C (2 e̸a̸b̸ − 2 b̸a̸e̸ + (2 − d) a̸b̸e̸)` with `(a, b, e) = (p₇, k, p₅)`. Here with any coefficient `x`
of `l̸_T` at the K-marked end (B133 (A)). -/
theorem vertexRight_hard_T1V_lin (f : Fin th.nf) (t : GE.Term (CtGraphs.vertexRightQ false f))
    (H : GE.HardSplit (CtGraphs.vertexRightQ false f)) (η : ℝ) (d c : ℂ) (k : LC) (x : ℂ) (hins : ∀ h, t.ins h = 1) (hres : ∀ e, t.res e = none)
    (h7 : GE.ltCoeff t H.dir 7 = 0) (h5 : GE.ltCoeff t H.dir 5 = 0) :
    GE.flatMatD H d ((GE.elemSlice (GE.chainElemsD t H η .metric [0, 5, 7, 10, 2]
        [(4, (c, .lin [(1, [Chain.Atom.vec (GE.cvec wilsonDir)])],
          .lin (GE.fsmul (-1) [(1, [Chain.Atom.vec (GE.cvec k)]), (x, [Chain.Atom.lT])])))]) 3 7).foldr GE.fmul GE.fone) =
      (Complex.I * (t.kin.charge f : ℂ) * (Complex.I * ((4 * Real.pi : ℝ) : ℂ) *
          (Complex.I / Model.SM.feynmanDenom false (GE.sqD t H 7) η *
            (Complex.I * (t.kin.charge f : ℂ))))) •
        ((2 : ℂ) • (DiracModel4.γ (GE.cvec (t.propMom 5 H.loops)) *
            DiracModel4.γ (GE.cvec (t.propMom 7 H.loops)) * DiracModel4.γ (GE.cvec k)) -
          (2 : ℂ) • (DiracModel4.γ (GE.cvec k) * DiracModel4.γ (GE.cvec (t.propMom 7 H.loops)) *
            DiracModel4.γ (GE.cvec (t.propMom 5 H.loops))) +
          (2 - d) • (DiracModel4.γ (GE.cvec (t.propMom 7 H.loops)) * DiracModel4.γ (GE.cvec k) *
            DiracModel4.γ (GE.cvec (t.propMom 5 H.loops)))) := by
  generalize hY : ((GE.elemSlice (GE.chainElemsD t H η .metric [0, 5, 7, 10, 2]
        [(4, (c, .lin [(1, [Chain.Atom.vec (GE.cvec wilsonDir)])],
          .lin (GE.fsmul (-1) [(1, [Chain.Atom.vec (GE.cvec k)]), (x, [Chain.Atom.lT])])))]) 3 7).foldr GE.fmul GE.fone) = Y
  simp (config := {decide := true}) [GE.chainElemsD, GE.elemSlice, GE.quarkLineD, GE.vertexLineD,
      GE.ctVertexLineD, hins, hres, GE.matLine, GE.findField, List.finRange_succ,
      GE.momLine, GE.fmul, GE.fone, GE.fsmul, GE.Canon.isCut, GE.hList, List.find?,
      Model.SM.lineRule, Model.SM.qqg, Model.SM.V_74, Model.SM.GC_11, Chain.sideConj, 
      FieldKind.dual, map_ofNat, h7, h5] at hY
  rw [← hY, GE.flatMatD_eight_zero, GE.flatMatD_idx_vec3_lT]
  refine congrArg (fun z : ℂ => z • _) ?_
  push_cast
  ring

/-- **[R.15a.3.p3.h5zz90] The hard piece of `T₁V` on `vertexRight`** (mirror of [R.15a.3.p3.h5zo]):
`E[3..7] = V(2) L(7) V(4) L(5) V(1)` (the element string of [R.15a.3.p3.h5zo]; here `L(7)` is the
right-side propagator `4`–`2`, `den = feynmanDenom false`, and `L(5)` the cut line `1`–`4`) is
`C (2 e̸a̸b̸ − 2 b̸a̸e̸ + (2 − d) a̸b̸e̸)` with `(a, b, e) = (p₇, k, p₅)`. -/
theorem vertexRight_hard_T1V (f : Fin th.nf) (t : GE.Term (CtGraphs.vertexRightQ false f))
    (H : GE.HardSplit (CtGraphs.vertexRightQ false f)) (η : ℝ) (d c : ℂ) (k : LC) (hins : ∀ h, t.ins h = 1) (hres : ∀ e, t.res e = none)
    (h7 : GE.ltCoeff t H.dir 7 = 0) (h5 : GE.ltCoeff t H.dir 5 = 0) :
    GE.flatMatD H d ((GE.elemSlice (GE.chainElemsD t H η .metric [0, 5, 7, 10, 2]
        [(4, (c, .lin [(1, [Chain.Atom.vec (GE.cvec wilsonDir)])],
          .lin (GE.fsmul (-1) (GE.momLine t H 4 k))))]) 3 7).foldr GE.fmul GE.fone) =
      (Complex.I * (t.kin.charge f : ℂ) * (Complex.I * ((4 * Real.pi : ℝ) : ℂ) *
          (Complex.I / Model.SM.feynmanDenom false (GE.sqD t H 7) η *
            (Complex.I * (t.kin.charge f : ℂ))))) •
        ((2 : ℂ) • (DiracModel4.γ (GE.cvec (t.propMom 5 H.loops)) *
            DiracModel4.γ (GE.cvec (t.propMom 7 H.loops)) * DiracModel4.γ (GE.cvec k)) -
          (2 : ℂ) • (DiracModel4.γ (GE.cvec k) * DiracModel4.γ (GE.cvec (t.propMom 7 H.loops)) *
            DiracModel4.γ (GE.cvec (t.propMom 5 H.loops))) +
          (2 - d) • (DiracModel4.γ (GE.cvec (t.propMom 7 H.loops)) * DiracModel4.γ (GE.cvec k) *
            DiracModel4.γ (GE.cvec (t.propMom 5 H.loops)))) :=
  vertexRight_hard_T1V_lin f t H η d c k (GE.ltCoeff t H.dir 4) hins hres h7 h5

/-- **[R.15a.3.p3.h5zz90]** [R.15a.3.p3.h5zz90] on the antiquark graph: `E[1..5] = V(1) L(8) V(4)
L(11) V(2)` (cut line `L(8)` read at its left half-edge `5`, propagator `L(11)`), `(a, b, e) =
(p₅, k, p₁₁)`. Here with any coefficient `x`
of `l̸_T` at the K-marked end (B133 (A)). -/
theorem antiVertexRight_hard_T1V_lin (f : Fin th.nf) (t : GE.Term (CtGraphs.vertexRightQ true f))
    (H : GE.HardSplit (CtGraphs.vertexRightQ true f)) (η : ℝ) (d c : ℂ) (k : LC) (x : ℂ) (hins : ∀ h, t.ins h = 1) (hres : ∀ e, t.res e = none)
    (h11 : GE.ltCoeff t H.dir 11 = 0) (h5 : GE.ltCoeff t H.dir 5 = 0) :
    GE.flatMatD H d ((GE.elemSlice (GE.chainElemsD t H η .metric [1, 3, 11, 8, 6]
        [(4, (c, .lin [(1, [Chain.Atom.vec (GE.cvec wilsonDir)])],
          .lin (GE.fsmul (-1) [(1, [Chain.Atom.vec (GE.cvec k)]), (x, [Chain.Atom.lT])])))]) 1 5).foldr GE.fmul GE.fone) =
      (Complex.I * (t.kin.charge f : ℂ) * (Complex.I * ((4 * Real.pi : ℝ) : ℂ) *
          (Complex.I / Model.SM.feynmanDenom false (GE.sqD t H 11) η *
            (Complex.I * (t.kin.charge f : ℂ))))) •
        ((2 : ℂ) • (DiracModel4.γ (GE.cvec (t.propMom 11 H.loops)) *
            DiracModel4.γ (GE.cvec (t.propMom 5 H.loops)) * DiracModel4.γ (GE.cvec k)) -
          (2 : ℂ) • (DiracModel4.γ (GE.cvec k) * DiracModel4.γ (GE.cvec (t.propMom 5 H.loops)) *
            DiracModel4.γ (GE.cvec (t.propMom 11 H.loops))) +
          (2 - d) • (DiracModel4.γ (GE.cvec (t.propMom 5 H.loops)) * DiracModel4.γ (GE.cvec k) *
            DiracModel4.γ (GE.cvec (t.propMom 11 H.loops)))) := by
  generalize hY : ((GE.elemSlice (GE.chainElemsD t H η .metric [1, 3, 11, 8, 6]
        [(4, (c, .lin [(1, [Chain.Atom.vec (GE.cvec wilsonDir)])],
          .lin (GE.fsmul (-1) [(1, [Chain.Atom.vec (GE.cvec k)]), (x, [Chain.Atom.lT])])))]) 1 5).foldr GE.fmul GE.fone) = Y
  simp (config := {decide := true}) [GE.chainElemsD, GE.elemSlice, GE.quarkLineD, GE.vertexLineD,
      GE.ctVertexLineD, hins, hres, GE.matLine, GE.findField, List.finRange_succ,
      GE.momLine, GE.fmul, GE.fone, GE.fsmul, GE.Canon.isCut, GE.hList, List.find?,
      Model.SM.lineRule, Model.SM.qqg, Model.SM.V_74, Model.SM.GC_11, Chain.sideConj, 
      FieldKind.dual, map_ofNat, h11, h5] at hY
  rw [← hY, GE.flatMatD_eight_zero, GE.flatMatD_idx_vec3_lT]
  refine congrArg (fun z : ℂ => z • _) ?_
  push_cast
  ring

/-- **[R.15a.3.p3.h5zz90]** [R.15a.3.p3.h5zz90] on the antiquark graph: `E[1..5] = V(1) L(8) V(4)
L(11) V(2)` (cut line `L(8)` read at its left half-edge `5`, propagator `L(11)`), `(a, b, e) =
(p₅, k, p₁₁)`. -/
theorem antiVertexRight_hard_T1V (f : Fin th.nf) (t : GE.Term (CtGraphs.vertexRightQ true f))
    (H : GE.HardSplit (CtGraphs.vertexRightQ true f)) (η : ℝ) (d c : ℂ) (k : LC) (hins : ∀ h, t.ins h = 1) (hres : ∀ e, t.res e = none)
    (h11 : GE.ltCoeff t H.dir 11 = 0) (h5 : GE.ltCoeff t H.dir 5 = 0) :
    GE.flatMatD H d ((GE.elemSlice (GE.chainElemsD t H η .metric [1, 3, 11, 8, 6]
        [(4, (c, .lin [(1, [Chain.Atom.vec (GE.cvec wilsonDir)])],
          .lin (GE.fsmul (-1) (GE.momLine t H 4 k))))]) 1 5).foldr GE.fmul GE.fone) =
      (Complex.I * (t.kin.charge f : ℂ) * (Complex.I * ((4 * Real.pi : ℝ) : ℂ) *
          (Complex.I / Model.SM.feynmanDenom false (GE.sqD t H 11) η *
            (Complex.I * (t.kin.charge f : ℂ))))) •
        ((2 : ℂ) • (DiracModel4.γ (GE.cvec (t.propMom 11 H.loops)) *
            DiracModel4.γ (GE.cvec (t.propMom 5 H.loops)) * DiracModel4.γ (GE.cvec k)) -
          (2 : ℂ) • (DiracModel4.γ (GE.cvec k) * DiracModel4.γ (GE.cvec (t.propMom 5 H.loops)) *
            DiracModel4.γ (GE.cvec (t.propMom 11 H.loops))) +
          (2 - d) • (DiracModel4.γ (GE.cvec (t.propMom 5 H.loops)) * DiracModel4.γ (GE.cvec k) *
            DiracModel4.γ (GE.cvec (t.propMom 11 H.loops)))) :=
  antiVertexRight_hard_T1V_lin f t H η d c k (GE.ltCoeff t H.dir 4) hins hres h11 h5

/-- **[R.15a.3.p3.h5zz90]** [R.15a.3.p3.h5zz90] over `vertexRightQ a f` (`cases a`). -/
theorem vertexRightQ_hard_T1V (a : Bool) (f : Fin th.nf) (t : GE.Term (CtGraphs.vertexRightQ a f))
    (H : GE.HardSplit (CtGraphs.vertexRightQ a f)) (η : ℝ) (d c : ℂ) (k : LC) (hins : ∀ h, t.ins h = 1) (hres : ∀ e, t.res e = none)
    (h7 : GE.ltCoeff t H.dir (cond a 11 7) = 0) (h5 : GE.ltCoeff t H.dir 5 = 0) :
    GE.flatMatD H d ((GE.elemSlice (GE.chainElemsD t H η .metric (cond a [1, 3, 11, 8, 6] [0, 5, 7, 10, 2])
        [(4, (c, .lin [(1, [Chain.Atom.vec (GE.cvec wilsonDir)])],
          .lin (GE.fsmul (-1) (GE.momLine t H 4 k))))]) (cond a 1 3) (cond a 5 7)).foldr GE.fmul GE.fone) =
      (Complex.I * (t.kin.charge f : ℂ) * (Complex.I * ((4 * Real.pi : ℝ) : ℂ) *
          (Complex.I / Model.SM.feynmanDenom false (GE.sqD t H (cond a 11 7)) η *
            (Complex.I * (t.kin.charge f : ℂ))))) •
        cond a
          ((2 : ℂ) • (DiracModel4.γ (GE.cvec (t.propMom 11 H.loops)) *
            DiracModel4.γ (GE.cvec (t.propMom 5 H.loops)) * DiracModel4.γ (GE.cvec k)) -
          (2 : ℂ) • (DiracModel4.γ (GE.cvec k) * DiracModel4.γ (GE.cvec (t.propMom 5 H.loops)) *
            DiracModel4.γ (GE.cvec (t.propMom 11 H.loops))) +
          (2 - d) • (DiracModel4.γ (GE.cvec (t.propMom 5 H.loops)) * DiracModel4.γ (GE.cvec k) *
            DiracModel4.γ (GE.cvec (t.propMom 11 H.loops))))
          ((2 : ℂ) • (DiracModel4.γ (GE.cvec (t.propMom 5 H.loops)) *
            DiracModel4.γ (GE.cvec (t.propMom 7 H.loops)) * DiracModel4.γ (GE.cvec k)) -
          (2 : ℂ) • (DiracModel4.γ (GE.cvec k) * DiracModel4.γ (GE.cvec (t.propMom 7 H.loops)) *
            DiracModel4.γ (GE.cvec (t.propMom 5 H.loops))) +
          (2 - d) • (DiracModel4.γ (GE.cvec (t.propMom 7 H.loops)) * DiracModel4.γ (GE.cvec k) *
            DiracModel4.γ (GE.cvec (t.propMom 5 H.loops)))) := by
  cases a
  · exact vertexRight_hard_T1V f t H η d c k hins hres h7 h5
  · exact antiVertexRight_hard_T1V f t H η d c k hins hres h7 h5

end DISFact
