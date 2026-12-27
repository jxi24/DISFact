import DISFact.Assembly.PdfChainGluonPre

/-!
# [P4.h13.reg.c.z] `T_{T,x} Γ` of the interference cuts: the integrand is Born times the PDF integrand

The pre-integrand of the region term `T_{T,x} Γ` in terms of the factors of the PDF graph [P4.h13.reg.c.y18],
[P4.h13.reg.c.y19]. The hard denominator `2l⁺q⁻ ∓ iη` is `2q⁻` times the eikonal denominator at `η/(2q⁻)`, so the two sides
agree at each `η` up to this rescaling, not at equal `η`.
-/

namespace DISFact.RegionReal

open Complex Chain MeasureTheory _root_.DISFact.GE _root_.DISFact.PartonicEval _root_.DISFact.CtGraphs
  _root_.DISFact.OrderTwo _root_.DISFact.HardKernelReal

variable {nf : ℕ} {f : Fin nf} {p : Fin 12 → Fin 12} {hp : ∀ h, p (p h) = h} {sx sy : Bool}

/-- **[P4.h13.reg.c.z.d1]** The term `T_{T,x} Γ`, pair projection at `qa`, `qb`, UV entries free. -/
noncomputable abbrev realTx (K : Kin nf) (R : MomentumRouting (realG f p hp sx sy))
    (l : List (UVSub (realG f p hp sx sy))) (qa qb : Fin 12) : Term (realG f p hp sx sy) :=
  pairRegionTerm (.quark qa qb) {(0 : Fin 5), 3} { Term.base K R with uvSub := l }

/-- **[P4.h13.reg.c.z.d2]** The Born factor of `T_{T,x} Γ`: `(d − 2) A q⁻ e_f²/(2π)`, `A` the metric photon weight. -/
noncomputable def bornX (K : Kin nf) (f : Fin nf) (qm : ℝ) (d : ℂ) : ℂ :=
  (photonSplit d K.projectorP K.q K.Q K.i).1 * (d - 2) * (qm / (2 * Real.pi)) * (K.charge f : ℂ) ^ 2

/-- **[P4.h13.reg.c.z1]** `(π/q⁻)` times the Born factor is `weight(x) e_f² (1/2 | 1)`, as in [P4.h11.c]. -/
theorem bornX_eq (K : Kin nf) (f : Fin nf) {P x qm : ℝ} {d : ℂ} (hd : d ≠ 2) (hP0 : 0 < P) (hx : 0 < x) (hqm : 0 < qm)
    (hP : K.projectorP = ⟨P, 0, 0⟩) (hq : K.q = ⟨-(x * P), qm, 0⟩) (hQ : K.Q ^ 2 = 2 * (x * P) * qm) :
    ((Real.pi / qm : ℝ) : ℂ) * bornX K f qm d =
      (K.i.weight x : ℂ) * ((K.charge f : ℂ) ^ 2 * (if K.i = .F1 then 1 / 2 else 1)) := by
  have hd2 : d - 2 ≠ 0 := sub_ne_zero.2 hd
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hq0 : (qm : ℂ) ≠ 0 := by exact_mod_cast hqm.ne'
  have hP1 : (P : ℂ) ≠ 0 := by exact_mod_cast hP0.ne'
  have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  have hQ' : (K.Q : ℂ) ^ 2 = 2 * (x * P) * qm := by exact_mod_cast hQ
  have hPq : LC.dot (⟨P, 0, 0⟩ : LC) ⟨-(x * P), qm, 0⟩ = P * qm := by simp [LC.dot]
  have hPP : LC.dot (⟨P, 0, 0⟩ : LC) ⟨P, 0, 0⟩ = 0 := by simp [LC.dot]
  unfold bornX
  rw [hP, hq]
  cases K.i
  · simp only [photonSplit, StructFn.weight, ↓reduceIte]
    push_cast
    field_simp
  · simp only [photonSplit, StructFn.weight, hPq, hPP, hQ', reduceCtorEq, ↓reduceIte]
    push_cast
    field_simp
    ring

/-- **[P4.h13.reg.c.z2]** The eikonal propagator at the rescaled `η`. -/
theorem eikonalProp_scaled (b : Bool) (lp η : ℝ) {qm : ℝ} (hqm : qm ≠ 0) :
    Model.SM.eikonalProp b lp (η / (2 * qm)) =
      Chain.sideConj b I * (2 * qm) * (Model.SM.feynmanDenom b ((2 * lp * qm : ℝ) : ℂ) η)⁻¹ := by
  have hq : (qm : ℂ) ≠ 0 := by exact_mod_cast hqm
  have e : Model.SM.feynmanDenom b ((2 * lp * qm : ℝ) : ℂ) η =
      (2 * qm) * ((lp : ℂ) + (Chain.i0Sign b * (η / (2 * qm)) : ℝ) * I) := by
    unfold Model.SM.feynmanDenom
    push_cast
    field_simp
  unfold Model.SM.eikonalProp
  rw [e, mul_inv, div_eq_mul_inv]
  generalize ((lp : ℂ) + (Chain.i0Sign b * (η / (2 * qm)) : ℝ) * I)⁻¹ = z
  field_simp

set_option maxHeartbeats 3200000 in
/-- **[P4.h13.reg.c.z.l1] The pre-integrand of `T_{T,x} Γ` for `outerLeftG`** at given line momenta `K̂ = (l⁺, q⁻, 0)`,
`p̂' = (0, q⁻, 0)`: Born factor times the factors of the PDF graph, the eikonal one at `η/(2q⁻)`. -/
theorem preIntegrandD_xLeft {R : MomentumRouting (outerLeftG f)} (K : Kin nf) (hpdf : K.pdf = none)
    (l : List (UVSub (outerLeftG f))) {P qm lp : ℝ} (hP : (factorKin K).projectorP = ⟨P, 0, 0⟩) (hqm : qm ≠ 0) (hl : lp ≠ 0)
    (H : HardSplit (outerLeftG f)) (hx : H.extra = true) (η : ℝ) (d : ℂ)
    (mK : (realTx K R l 6 1).factorTerm.propMom (9 : Fin 12) H.loops = ⟨lp, qm, 0⟩)
    (tK : ltCoeff (realTx K R l 6 1).factorTerm H.dir (9 : Fin 12) = 0)
    (mQ : (realTx K R l 6 1).factorTerm.propMom (2 : Fin 12) H.loops = ⟨0, qm, 0⟩)
    (tQ : ltCoeff (realTx K R l 6 1).factorTerm H.dir (2 : Fin 12) = 0)
    (hv : ∀ L, ((realTx K R l 6 1).factorTerm.vertexMom (11 : Fin 12) L).perp = 0)
    (hW : (realTx K R l 6 1).factorTerm.vertexMom (11 : Fin 12) H.loops = ⟨-lp, 0, 0⟩) {m : LC}
    (m0 : (realTx K R l 6 1).vertexMom (0 : Fin 12) H.loops = m)
    (m1 : (realTx K R l 6 1).vertexMom (1 : Fin 12) H.loops = lcNeg m) :
    preIntegrandD (realTx K R l 6 1) H η d = bornX (factorKin K) f qm d *
      (1 / ((Nat.factorial 5 : ℂ) * (Nat.factorial 12 : ℂ)) * Model.SM.eikonalProp false lp (η / (2 * qm)) *
        (wilsonFac (realTx K R l 6 1).factorTerm H η (6 : Fin 12) * (4 / 3 * K.T.treeQuarkDensity f m))) := by
  set t := (realTx K R l 6 1).factorTerm with ht
  have hins : ∀ h, t.ins h = 1 := fun _ => rfl
  have hres : ∀ h, t.res h = none := fun _ => rfl
  have g8 : t.gnum (8 : Fin 12) = .feynman := by
    simp (config := {decide := true}) [ht, Term.factorTerm, addPair, kGluonsExcept, hardAttach, onShellHard,
      momProj, Term.base]
  have g11 : t.gnum (11 : Fin 12) = .kGluon := by
    simp (config := {decide := true}) [ht, Term.factorTerm, addPair, kGluonsExcept, hardAttach, onShellHard,
      momProj, Term.base]
  have hgt := gluonTermsD_nest (W := -lp) rfl rfl t H η g8 g11 hv hW
  have LK := line_prop t hins hres H η (ho := (9 : Fin 12)) rfl rfl
  have LQ := line_cut t hins hres H η (ho := (2 : Fin 12)) rfl rfl rfl
  have LS := line_prop t hins hres H η (ho := (6 : Fin 12)) rfl rfl
  have zK : sqD t H (9 : Fin 12) = ((2 * lp * qm : ℝ) : ℂ) := by
    unfold sqD
    rw [mK, tK]
    simp only [LC.dot, inner_zero_left]
    push_cast; ring
  have pK : propFac t H η (9 : Fin 12) = Chain.sideConj false I / Model.SM.feynmanDenom false ((2 * lp * qm : ℝ) : ℂ) η := by
    unfold propFac; rw [zK]; rfl
  rw [mK, tK, pK] at LK
  rw [mQ, tQ] at LQ
  set S : LC := t.propMom (6 : Fin 12) H.loops with hS
  have V1 := fun pm => vertex_current t H pm [((8 : Fin 12), (-(1 / ((-lp : ℝ) : ℂ)), .lin [(1, [.vec (cvec wilsonDir)])],
      .lin (fsmul (-1) [(1, [.vec (cvec ⟨- -lp, 0, 0⟩)]), (-0, [.lT])])))] (ho := (2 : Fin 12)) (f := f) rfl
  have V2 := fun pm => vertex_current t H pm [((8 : Fin 12), (-(1 / ((-lp : ℝ) : ℂ)), .lin [(1, [.vec (cvec wilsonDir)])],
      .lin (fsmul (-1) [(1, [.vec (cvec ⟨- -lp, 0, 0⟩)]), (-0, [.lT])])))] (ho := (4 : Fin 12)) (f := f) rfl
  have VY := fun pm => vertex_lin t H pm (ho := (9 : Fin 12)) (hg := (11 : Fin 12)) (r := (8 : Fin 12)) (f := f) (-(1 / ((-lp : ℝ) : ℂ)))
    (e1 := .lin [(1, [.vec (cvec wilsonDir)])]) (e2 := .lin (fsmul (-1) [(1, [.vec (cvec ⟨- -lp, 0, 0⟩)]), (-0, [.lT])])) rfl
    (by simp (config := {decide := true}) [findField, hList, List.finRange_succ]) rfl rfl
  have VX := fun pm => vertex_lin t H pm (ho := (6 : Fin 12)) (hg := (8 : Fin 12)) (r := (8 : Fin 12)) (f := f) (-(1 / ((-lp : ℝ) : ℂ)))
    (e1 := .lin [(1, [.vec (cvec wilsonDir)])]) (e2 := .lin (fsmul (-1) [(1, [.vec (cvec ⟨- -lp, 0, 0⟩)]), (-0, [.lT])])) rfl
    (by simp (config := {decide := true}) [findField, hList, List.finRange_succ]) rfl rfl
  have T0 := line_target t hins H η (ho := (0 : Fin 12)) rfl
  have T1 := line_target t hins H η (ho := (4 : Fin 12)) rfl
  have hP' : t.kin.projectorP = ⟨P, 0, 0⟩ := hP
  have hpre := preIntegrandD_nest (p := ![7, 4, 10, 6, 1, 9, 3, 0, 11, 5, 2, 8]) (sx := true) (sy := false) rfl rfl (realTx K R l 6 1)
    (q := .quark (6 : Fin 12) (1 : Fin 12)) rfl hpdf rfl H η d (hs := [(0 : Fin 12), 6, 2, 9, 4]) (cs := [(1, 4)]) (by
      simp (config := {decide := true}) [openChain, addPair, kGluonsExcept, onShellHard, momProj,
        Term.base, hList, walkQuark, nextQuark, findField, List.finRange_succ, List.find?, List.filter, hpdf]) (by
      simp (config := {decide := true}) [pairCuts, pairPos, pairFlow, pairPosAt, pairNested]) (by
      simp (config := {decide := true}) [pairOnTargets]) rfl rfl (by
      simp (config := {decide := true}) [innerGluonReps, gluonReps, List.finRange_succ]) (by
      simp (config := {decide := true}) [tgtGluonReps, gluonReps, List.finRange_succ]) (by
      refine closedFermionLoops_of_uncut (a := false) rfl ?_
      simp (config := {decide := true}) [uncutFermionLoops, walkQuark, nextQuark, findField, hList, List.finRange_succ])
    (colourSum_real (p := ![7, 4, 10, 6, 1, 9, 3, 0, 11, 5, 2, 8]) (sx := true) (sy := false) f _
      ![0, 2, 1, 1, 2, 2, 1, 0, 0, 2, 1, 0] 2 (by decide) (by decide) rfl rfl rfl rfl rfl (by decide)
      rfl rfl (by decide) (by
      intro c hc h23 h45 h h8 h11
      have e0 := hc 0 (by decide) (by decide)
      have e1 := hc 1 (by decide) (by decide)
      have e2 := hc 2 (by decide) (by decide)
      have e4 := hc 4 (by decide) (by decide)
      have e5 := hc 5 (by decide) (by decide)
      have e6 := hc 6 (by decide) (by decide)
      have e9 := hc 9 (by decide) (by decide)
      simp at e0 e1 e2 e4 e5 e6 e9
      fin_cases h <;> simp at h8 h11 ⊢ <;> grind)) hgt
    (hard := fun pm => hardFlat t pm (Chain.sideConj false (I * (t.kin.charge f : ℂ))) (Chain.sideConj false I / Model.SM.feynmanDenom false ((2 * lp * qm : ℝ) : ℂ) η)
      (Chain.sideConj false (I * (4 * Real.pi : ℝ))) 1 (Chain.sideConj true (I * (t.kin.charge f : ℂ))) (cvec ⟨lp, qm, 0⟩) (cvec ⟨- -lp, 0, 0⟩) (cvec ⟨0, qm, 0⟩))
    (rung := [(1 / 2 * (propFac t H η (6 : Fin 12) * Chain.sideConj true (I * (4 * Real.pi : ℝ))), [.vec (cvec ⟨0, 1, 0⟩), .vec (cvec S), .vec (cvec wilsonDir)]),
        (1 / 2 * (propFac t H η (6 : Fin 12) * ltCoeff t H.dir (6 : Fin 12) * Chain.sideConj true (I * (4 * Real.pi : ℝ))), [.vec (cvec ⟨0, 1, 0⟩), .lT, .vec (cvec wilsonDir)])])
    (fun pm => by
      refine (pairPieceLines_outer t H η pm (0 : Fin 12) 6 2 9 4 _).1.trans ?_
      dsimp only
      rw [LK, LQ, LS, T0, T1]
      have v1 := V1 pm
      have v2 := V2 pm
      have vy := VY pm
      have vx := VX pm
      refine congrArg₂ (fun x y => [x, y]) ?_ ?_
      · unfold hardFlat
        exact congrArg₂ fmul v2 (congrArg (fmul _) (congrArg₂ fmul vy (congrArg (fmul _) (congrArg₂ fmul v1 rfl))))
      · refine (congrArg (fun z => fmul (fmul [(1, [])] fone) (fmul gPlusLine (fmul _ (fmul z (fmul [(1, [])] fone))))) vx).trans ?_
        simp [fmul, fsmul, fone, gPlusLine])
    (fun pm => labelsPaired_hardFlat t pm _ _ _ _ _ _ _ _) (by simp [labelsPaired])
    (fun pm => flatMatD_hardFlat H hx t pm _ _ _ _ _ _ _ _) (flatMatD_rungFlat H hx _ _ _ S) m0 m1
  refine hpre.trans ?_
  have tr := fun pm => (trace_hardThree t hP' d lp qm (- -lp) pm).1
  have tr1 := tr .metric
  have tr2 := tr .momenta
  dsimp only at tr1 tr2
  simp only [smul_mul_assoc, Matrix.trace_smul, tr1, tr2, smul_eq_mul]
  have hkin : t.kin = factorKin K := rfl
  have hkT : (realTx K R l 6 1).kin.T = K.T := rfl
  rw [hkT, eikonalProp_scaled _ _ _ hqm]
  unfold bornX wilsonFac
  rw [← hS, hkin]
  have hw' : (lp : ℂ) * (lp : ℂ)⁻¹ = 1 := mul_inv_cancel₀ (by exact_mod_cast hl)
  simp only [Chain.sideConj, Complex.star_def, map_mul, conj_I, conj_ofReal, ↓reduceIte, Bool.false_eq_true]
  push_cast
  generalize Model.SM.feynmanDenom _ _ η = D2
  generalize propFac t H η _ = p6
  generalize (photonSplit d _ _ _ _).1 = a1
  generalize K.T.treeQuarkDensity f _ = dn
  linear_combination ((1 / ((Nat.factorial 5 : ℂ) * (Nat.factorial 12 : ℂ)) * (16 * ((Real.pi : ℂ) ^ 2 * (Real.pi : ℂ)⁻¹) * (qm : ℂ) ^ 2 * a1 * (d - 2) *
    ((factorKin K).charge f : ℂ) ^ 2 * (2 * S.plus) * p6 * (4 / 3) * dn * D2⁻¹))) * (I ^ 5 * hw' + (I ^ 3 - I) * I_sq)

set_option maxHeartbeats 3200000 in
/-- **[P4.h13.reg.c.z.r1] The pre-integrand of `T_{T,x} Γ` for `outerRightG`** at given line momenta `K̂ = (l⁺, q⁻, 0)`,
`p̂' = (0, q⁻, 0)`: Born factor times the factors of the PDF graph, the eikonal one at `η/(2q⁻)`. -/
theorem preIntegrandD_xRight {R : MomentumRouting (outerRightG f)} (K : Kin nf) (hpdf : K.pdf = none)
    (l : List (UVSub (outerRightG f))) {P qm lp : ℝ} (hP : (factorKin K).projectorP = ⟨P, 0, 0⟩) (hqm : qm ≠ 0) (hl : lp ≠ 0)
    (H : HardSplit (outerRightG f)) (hx : H.extra = true) (η : ℝ) (d : ℂ)
    (mK : (realTx K R l 0 7).factorTerm.propMom (2 : Fin 12) H.loops = ⟨lp, qm, 0⟩)
    (tK : ltCoeff (realTx K R l 0 7).factorTerm H.dir (2 : Fin 12) = 0)
    (mQ : (realTx K R l 0 7).factorTerm.propMom (9 : Fin 12) H.loops = ⟨0, qm, 0⟩)
    (tQ : ltCoeff (realTx K R l 0 7).factorTerm H.dir (9 : Fin 12) = 0)
    (hv : ∀ L, ((realTx K R l 0 7).factorTerm.vertexMom (11 : Fin 12) L).perp = 0)
    (hW : (realTx K R l 0 7).factorTerm.vertexMom (11 : Fin 12) H.loops = ⟨-lp, 0, 0⟩) {m : LC}
    (m0 : (realTx K R l 0 7).vertexMom (0 : Fin 12) H.loops = m)
    (m1 : (realTx K R l 0 7).vertexMom (1 : Fin 12) H.loops = lcNeg m) :
    preIntegrandD (realTx K R l 0 7) H η d = bornX (factorKin K) f qm d *
      (1 / ((Nat.factorial 5 : ℂ) * (Nat.factorial 12 : ℂ)) * Model.SM.eikonalProp true lp (η / (2 * qm)) *
        (wilsonFac (realTx K R l 0 7).factorTerm H η (4 : Fin 12) * (4 / 3 * K.T.treeQuarkDensity f m))) := by
  set t := (realTx K R l 0 7).factorTerm with ht
  have hins : ∀ h, t.ins h = 1 := fun _ => rfl
  have hres : ∀ h, t.res h = none := fun _ => rfl
  have g8 : t.gnum (8 : Fin 12) = .feynman := by
    simp (config := {decide := true}) [ht, Term.factorTerm, addPair, kGluonsExcept, hardAttach, onShellHard,
      momProj, Term.base]
  have g11 : t.gnum (11 : Fin 12) = .kGluon := by
    simp (config := {decide := true}) [ht, Term.factorTerm, addPair, kGluonsExcept, hardAttach, onShellHard,
      momProj, Term.base]
  have hgt := gluonTermsD_nest (W := -lp) rfl rfl t H η g8 g11 hv hW
  have LK := line_prop t hins hres H η (ho := (2 : Fin 12)) rfl rfl
  have LQ := line_cut t hins hres H η (ho := (9 : Fin 12)) rfl rfl rfl
  have LS := line_prop t hins hres H η (ho := (4 : Fin 12)) rfl rfl
  have zK : sqD t H (2 : Fin 12) = ((2 * lp * qm : ℝ) : ℂ) := by
    unfold sqD
    rw [mK, tK]
    simp only [LC.dot, inner_zero_left]
    push_cast; ring
  have pK : propFac t H η (2 : Fin 12) = Chain.sideConj true I / Model.SM.feynmanDenom true ((2 * lp * qm : ℝ) : ℂ) η := by
    unfold propFac; rw [zK]; rfl
  rw [mK, tK, pK] at LK
  rw [mQ, tQ] at LQ
  set S : LC := t.propMom (4 : Fin 12) H.loops with hS
  have V1 := fun pm => vertex_current t H pm [((8 : Fin 12), (-(1 / ((-lp : ℝ) : ℂ)), .lin [(1, [.vec (cvec wilsonDir)])],
      .lin (fsmul (-1) [(1, [.vec (cvec ⟨- -lp, 0, 0⟩)]), (-0, [.lT])])))] (ho := (2 : Fin 12)) (f := f) rfl
  have V2 := fun pm => vertex_current t H pm [((8 : Fin 12), (-(1 / ((-lp : ℝ) : ℂ)), .lin [(1, [.vec (cvec wilsonDir)])],
      .lin (fsmul (-1) [(1, [.vec (cvec ⟨- -lp, 0, 0⟩)]), (-0, [.lT])])))] (ho := (4 : Fin 12)) (f := f) rfl
  have VY := fun pm => vertex_lin t H pm (ho := (9 : Fin 12)) (hg := (11 : Fin 12)) (r := (8 : Fin 12)) (f := f) (-(1 / ((-lp : ℝ) : ℂ)))
    (e1 := .lin [(1, [.vec (cvec wilsonDir)])]) (e2 := .lin (fsmul (-1) [(1, [.vec (cvec ⟨- -lp, 0, 0⟩)]), (-0, [.lT])])) rfl
    (by simp (config := {decide := true}) [findField, hList, List.finRange_succ]) rfl rfl
  have VX := fun pm => vertex_lin t H pm (ho := (6 : Fin 12)) (hg := (8 : Fin 12)) (r := (8 : Fin 12)) (f := f) (-(1 / ((-lp : ℝ) : ℂ)))
    (e1 := .lin [(1, [.vec (cvec wilsonDir)])]) (e2 := .lin (fsmul (-1) [(1, [.vec (cvec ⟨- -lp, 0, 0⟩)]), (-0, [.lT])])) rfl
    (by simp (config := {decide := true}) [findField, hList, List.finRange_succ]) rfl rfl
  have T0 := line_target t hins H η (ho := (0 : Fin 12)) rfl
  have T1 := line_target t hins H η (ho := (6 : Fin 12)) rfl
  have hP' : t.kin.projectorP = ⟨P, 0, 0⟩ := hP
  have hpre := preIntegrandD_nest (p := ![3, 6, 10, 0, 7, 9, 1, 4, 11, 5, 2, 8]) (sx := false) (sy := true) rfl rfl (realTx K R l 0 7)
    (q := .quark (0 : Fin 12) (7 : Fin 12)) rfl hpdf rfl H η d (hs := [(0 : Fin 12), 2, 9, 4, 6]) (cs := [(0, 3)]) (by
      simp (config := {decide := true}) [openChain, addPair, kGluonsExcept, onShellHard, momProj,
        Term.base, hList, walkQuark, nextQuark, findField, List.finRange_succ, List.find?, List.filter, hpdf]) (by
      simp (config := {decide := true}) [pairCuts, pairPos, pairFlow, pairPosAt, pairNested]) (by
      simp (config := {decide := true}) [pairOnTargets]) rfl rfl (by
      simp (config := {decide := true}) [innerGluonReps, gluonReps, List.finRange_succ]) (by
      simp (config := {decide := true}) [tgtGluonReps, gluonReps, List.finRange_succ]) (by
      refine closedFermionLoops_of_uncut (a := false) rfl ?_
      simp (config := {decide := true}) [uncutFermionLoops, walkQuark, nextQuark, findField, hList, List.finRange_succ])
    (colourSum_real (p := ![3, 6, 10, 0, 7, 9, 1, 4, 11, 5, 2, 8]) (sx := false) (sy := true) f _
      ![0, 2, 0, 0, 1, 1, 2, 1, 0, 1, 0, 0] 4 (by decide) (by decide) rfl rfl rfl rfl rfl (by decide)
      rfl rfl (by decide) (by
      intro c hc h23 h45 h h8 h11
      have e0 := hc 0 (by decide) (by decide)
      have e1 := hc 1 (by decide) (by decide)
      have e2 := hc 2 (by decide) (by decide)
      have e4 := hc 4 (by decide) (by decide)
      have e5 := hc 5 (by decide) (by decide)
      have e6 := hc 6 (by decide) (by decide)
      have e9 := hc 9 (by decide) (by decide)
      simp at e0 e1 e2 e4 e5 e6 e9
      fin_cases h <;> simp at h8 h11 ⊢ <;> grind)) hgt
    (hard := fun pm => hardFlat t pm (Chain.sideConj false (I * (t.kin.charge f : ℂ))) 1
      (Chain.sideConj true (I * (4 * Real.pi : ℝ))) (Chain.sideConj true I / Model.SM.feynmanDenom true ((2 * lp * qm : ℝ) : ℂ) η) (Chain.sideConj true (I * (t.kin.charge f : ℂ))) (cvec ⟨0, qm, 0⟩) (cvec ⟨- -lp, 0, 0⟩) (cvec ⟨lp, qm, 0⟩))
    (rung := [(1 / 2 * (propFac t H η (4 : Fin 12) * Chain.sideConj false (I * (4 * Real.pi : ℝ))), [.vec (cvec ⟨0, 1, 0⟩), .vec (cvec S), .vec (cvec wilsonDir)]),
        (1 / 2 * (propFac t H η (4 : Fin 12) * ltCoeff t H.dir (4 : Fin 12) * Chain.sideConj false (I * (4 * Real.pi : ℝ))), [.vec (cvec ⟨0, 1, 0⟩), .lT, .vec (cvec wilsonDir)])])
    (fun pm => by
      refine (pairPieceLines_outer t H η pm (0 : Fin 12) 2 9 4 6 _).2.trans ?_
      dsimp only
      rw [LK, LQ, LS, T0, T1]
      have v1 := V1 pm
      have v2 := V2 pm
      have vy := VY pm
      have vx := VX pm
      refine congrArg₂ (fun x y => [x, y]) ?_ ?_
      · unfold hardFlat
        exact congrArg₂ fmul v2 (congrArg (fmul _) (congrArg₂ fmul vy (congrArg (fmul _) (congrArg₂ fmul v1 rfl))))
      · refine (congrArg (fun z => fmul (fmul [(1, [])] (fmul z (fmul _ fone))) (fmul gPlusLine (fmul [(1, [])] fone))) vx).trans ?_
        simp [fmul, fsmul, fone, gPlusLine]
        ring_nf
        trivial)
    (fun pm => labelsPaired_hardFlat t pm _ _ _ _ _ _ _ _) (by simp [labelsPaired])
    (fun pm => flatMatD_hardFlat H hx t pm _ _ _ _ _ _ _ _) (flatMatD_rungFlat H hx _ _ _ S) m0 m1
  refine hpre.trans ?_
  have tr := fun pm => (trace_hardThree t hP' d lp qm (- -lp) pm).2
  have tr1 := tr .metric
  have tr2 := tr .momenta
  dsimp only at tr1 tr2
  simp only [smul_mul_assoc, Matrix.trace_smul, tr1, tr2, smul_eq_mul]
  have hkin : t.kin = factorKin K := rfl
  have hkT : (realTx K R l 0 7).kin.T = K.T := rfl
  rw [hkT, eikonalProp_scaled _ _ _ hqm]
  unfold bornX wilsonFac
  rw [← hS, hkin]
  have hw' : (lp : ℂ) * (lp : ℂ)⁻¹ = 1 := mul_inv_cancel₀ (by exact_mod_cast hl)
  simp only [Chain.sideConj, Complex.star_def, map_mul, conj_I, conj_ofReal, ↓reduceIte, Bool.false_eq_true]
  push_cast
  generalize Model.SM.feynmanDenom _ _ η = D2
  generalize propFac t H η _ = p6
  generalize (photonSplit d _ _ _ _).1 = a1
  generalize K.T.treeQuarkDensity f _ = dn
  linear_combination (-(1 / ((Nat.factorial 5 : ℂ) * (Nat.factorial 12 : ℂ)) * (16 * ((Real.pi : ℂ) ^ 2 * (Real.pi : ℂ)⁻¹) * (qm : ℂ) ^ 2 * a1 * (d - 2) *
    ((factorKin K).charge f : ℂ) ^ 2 * (2 * S.plus) * p6 * (4 / 3) * dn * D2⁻¹))) * (I ^ 5 * hw' + (I ^ 3 - I) * I_sq)

/-- **[P4.h13.reg.c.z.l2] The integrand of `T_{T,x} Γ` is Born times the PDF integrand** for `outerLeftG` and its PDF graph
`wilsonLeftG`: at equal target leg `m`, gluon plus momentum `l⁺` and uncut quark line, `(π/q⁻)` times the region pre-integrand is
`weight(x) e_f² (1/2 | 1)` times the PDF pre-integrand, up to the two eikonal factors, at `η/(2q⁻)` in the region term and at `η` in
the PDF graph. -/
theorem preIntegrandD_xLeft_eq_pdf {R : MomentumRouting (outerLeftG f)} (K : Kin nf) (hpdf : K.pdf = none)
    (l : List (UVSub (outerLeftG f))) {P x qm lp : ℝ} (hP0 : 0 < P) (hx0 : 0 < x) (hqm : 0 < qm) (hl : lp ≠ 0)
    (hP : (factorKin K).projectorP = ⟨P, 0, 0⟩) (hq : (factorKin K).q = ⟨-(x * P), qm, 0⟩) (hQ : K.Q ^ 2 = 2 * (x * P) * qm)
    (H : HardSplit (outerLeftG f)) (hx : H.extra = true) (η : ℝ) {d : ℂ} (hd : d ≠ 2)
    (mK : (realTx K R l 6 1).factorTerm.propMom (9 : Fin 12) H.loops = ⟨lp, qm, 0⟩)
    (tK : ltCoeff (realTx K R l 6 1).factorTerm H.dir (9 : Fin 12) = 0)
    (mQ : (realTx K R l 6 1).factorTerm.propMom (2 : Fin 12) H.loops = ⟨0, qm, 0⟩)
    (tQ : ltCoeff (realTx K R l 6 1).factorTerm H.dir (2 : Fin 12) = 0)
    (hv : ∀ L, ((realTx K R l 6 1).factorTerm.vertexMom (11 : Fin 12) L).perp = 0)
    (hW : (realTx K R l 6 1).factorTerm.vertexMom (11 : Fin 12) H.loops = ⟨-lp, 0, 0⟩) {m : LC}
    (m0 : (realTx K R l 6 1).vertexMom (0 : Fin 12) H.loops = m) (m1 : (realTx K R l 6 1).vertexMom (1 : Fin 12) H.loops = lcNeg m)
    (u : Term (wilsonLeftG f)) {ξ : ℝ} (updf : u.kin.pdf = some (.quark f, ξ)) (upp : u.pairProj = [])
    (uins : ∀ h, u.ins h = 1) (ures : ∀ h, u.res h = none) (ug : ∀ h, u.gnum h = .feynman) (ub : u.blobMap = none)
    (H' : HardSplit (wilsonLeftG f)) (ux : H'.extra = true) (u0 : u.vertexMom (0 : Fin 12) H'.loops = m)
    (u1 : u.vertexMom (1 : Fin 12) H'.loops = lcNeg m) (uT : u.kin.T = K.T)
    (ul : (u.factorTerm.propMom (11 : Fin 12) H'.loops).plus = lp)
    (uS : (u.factorTerm.propMom (10 : Fin 12) H'.loops).plus = ((realTx K R l 6 1).factorTerm.propMom (6 : Fin 12) H.loops).plus)
    (uD : sqD u.factorTerm H' (10 : Fin 12) = sqD (realTx K R l 6 1).factorTerm H (6 : Fin 12)) :
    ((Real.pi / qm : ℝ) : ℂ) * preIntegrandD (realTx K R l 6 1) H η d * Model.SM.eikonalProp false lp η =
      (K.i.weight x : ℂ) * ((K.charge f : ℂ) ^ 2 * (if K.i = .F1 then 1 / 2 else 1)) *
        preIntegrandD u H' η d * Model.SM.eikonalProp false lp (η / (2 * qm)) := by
  have hB := bornX_eq (factorKin K) f hd hP0 hx0 hqm hP hq hQ
  have hF : wilsonFac u.factorTerm H' η (10 : Fin 12) = wilsonFac (realTx K R l 6 1).factorTerm H η (6 : Fin 12) := by
    unfold wilsonFac propFac
    rw [uS, uD]
    rfl
  rw [preIntegrandD_xLeft K hpdf l hP hqm.ne' hl H hx η d mK tK mQ tQ hv hW m0 m1,
    preIntegrandD_wilsonLeft u updf upp uins ures ug ub H' ux η d u0 u1, ul, uT, hF]
  change _ = (((factorKin K).i.weight x : ℂ) * (((factorKin K).charge f : ℂ) ^ 2 * (if (factorKin K).i = .F1 then 1 / 2 else 1))) * _ * _
  rw [← hB]
  ring

/-- **[P4.h13.reg.c.z.r2] The integrand of `T_{T,x} Γ` is Born times the PDF integrand** for `outerRightG` and its PDF graph
`wilsonRightG`: at equal target leg `m`, gluon plus momentum `l⁺` and uncut quark line, `(π/q⁻)` times the region pre-integrand is
`weight(x) e_f² (1/2 | 1)` times the PDF pre-integrand, up to the two eikonal factors, at `η/(2q⁻)` in the region term and at `η` in
the PDF graph. -/
theorem preIntegrandD_xRight_eq_pdf {R : MomentumRouting (outerRightG f)} (K : Kin nf) (hpdf : K.pdf = none)
    (l : List (UVSub (outerRightG f))) {P x qm lp : ℝ} (hP0 : 0 < P) (hx0 : 0 < x) (hqm : 0 < qm) (hl : lp ≠ 0)
    (hP : (factorKin K).projectorP = ⟨P, 0, 0⟩) (hq : (factorKin K).q = ⟨-(x * P), qm, 0⟩) (hQ : K.Q ^ 2 = 2 * (x * P) * qm)
    (H : HardSplit (outerRightG f)) (hx : H.extra = true) (η : ℝ) {d : ℂ} (hd : d ≠ 2)
    (mK : (realTx K R l 0 7).factorTerm.propMom (2 : Fin 12) H.loops = ⟨lp, qm, 0⟩)
    (tK : ltCoeff (realTx K R l 0 7).factorTerm H.dir (2 : Fin 12) = 0)
    (mQ : (realTx K R l 0 7).factorTerm.propMom (9 : Fin 12) H.loops = ⟨0, qm, 0⟩)
    (tQ : ltCoeff (realTx K R l 0 7).factorTerm H.dir (9 : Fin 12) = 0)
    (hv : ∀ L, ((realTx K R l 0 7).factorTerm.vertexMom (11 : Fin 12) L).perp = 0)
    (hW : (realTx K R l 0 7).factorTerm.vertexMom (11 : Fin 12) H.loops = ⟨-lp, 0, 0⟩) {m : LC}
    (m0 : (realTx K R l 0 7).vertexMom (0 : Fin 12) H.loops = m) (m1 : (realTx K R l 0 7).vertexMom (1 : Fin 12) H.loops = lcNeg m)
    (u : Term (wilsonRightG f)) {ξ : ℝ} (updf : u.kin.pdf = some (.quark f, ξ)) (upp : u.pairProj = [])
    (uins : ∀ h, u.ins h = 1) (ures : ∀ h, u.res h = none) (ug : ∀ h, u.gnum h = .feynman) (ub : u.blobMap = none)
    (H' : HardSplit (wilsonRightG f)) (ux : H'.extra = true) (u0 : u.vertexMom (0 : Fin 12) H'.loops = m)
    (u1 : u.vertexMom (1 : Fin 12) H'.loops = lcNeg m) (uT : u.kin.T = K.T)
    (ul : (u.factorTerm.propMom (8 : Fin 12) H'.loops).plus = lp)
    (uS : (u.factorTerm.propMom (4 : Fin 12) H'.loops).plus = ((realTx K R l 0 7).factorTerm.propMom (4 : Fin 12) H.loops).plus)
    (uD : sqD u.factorTerm H' (4 : Fin 12) = sqD (realTx K R l 0 7).factorTerm H (4 : Fin 12)) :
    ((Real.pi / qm : ℝ) : ℂ) * preIntegrandD (realTx K R l 0 7) H η d * Model.SM.eikonalProp true lp η =
      (K.i.weight x : ℂ) * ((K.charge f : ℂ) ^ 2 * (if K.i = .F1 then 1 / 2 else 1)) *
        preIntegrandD u H' η d * Model.SM.eikonalProp true lp (η / (2 * qm)) := by
  have hB := bornX_eq (factorKin K) f hd hP0 hx0 hqm hP hq hQ
  have hF : wilsonFac u.factorTerm H' η (4 : Fin 12) = wilsonFac (realTx K R l 0 7).factorTerm H η (4 : Fin 12) := by
    unfold wilsonFac propFac
    rw [uS, uD]
    rfl
  rw [preIntegrandD_xRight K hpdf l hP hqm.ne' hl H hx η d mK tK mQ tQ hv hW m0 m1,
    preIntegrandD_wilsonRight u updf upp uins ures ug ub H' ux η d u0 u1, ul, uT, hF]
  change _ = (((factorKin K).i.weight x : ℂ) * (((factorKin K).charge f : ℂ) ^ 2 * (if (factorKin K).i = .F1 then 1 / 2 else 1))) * _ * _
  rw [← hB]
  ring

end DISFact.RegionReal
