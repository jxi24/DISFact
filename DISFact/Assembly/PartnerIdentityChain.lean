import DISFact.Assembly.PartnerIdentityRouting
import DISFact.Graphs.BornCheck

/-!
# The fixed-`η` chain identity of the counterterm handbags ([R.15a.3.p2j], B61 step 2)

At regulated direction `0` (the tree terms of [GE.E29]) every `l̸_T` atom of the flat lines
[GE.E21b] has coefficient `0`; the pipeline [GE.E24g] drops these terms. The chain matrix [GE.E24l]
of the left `ctCurrent` handbag is `Q_f²` times the Born photon matrix of its cut momentum, and that
of the left `ctQuark` handbag is `−Q_f² k²/(k² + iη)` times the same matrix of its cut momentum
(`k̸ k̸ = k²`, [R.15a.3.p1]).
-/

namespace DISFact

variable {nf : ℕ}

namespace CtGraphs

open DISFact.GE

/-- **[R.15a.3.p2j.h18]** [GE.E24g] of the metric Born line `c γ^μ v̸ γ_μ` plus a zero `l̸_T`
term: `c (2 − d) v̸`. -/
theorem flatMatD_metric_lT {Γ : CutGraph nf} (H : HardSplit Γ) (j : ℕ) (d c : ℂ)
    (v : Fin 4 → ℂ) :
    flatMatD H d [(c, [.idx j, .vec v, .idx j]), (0, [.idx j, .lT, .idx j])] =
      (c * (2 - d)) • DiracModel4.γ v := by
  have he : Chain.elimN d 3 (c, [Chain.Atom.idx j, .vec v, .idx j]) =
      [(c * 2, [.vec v]), (c * -d, [.vec v])] := by
    simp [Chain.elimN, Chain.pickLabel, List.filterMap, Chain.innermost, Chain.Atom.label?,
      Chain.elimTerm, Chain.splitPair, Chain.splitAux, Chain.Atom.hasLabel, Chain.cpair,
      Chain.cpairRev]
  by_cases hc : c = 0 <;> cases hx : H.extra <;>
    simp [flatMatD, hc, hx, Chain.uncrossSplitEps, Chain.uncrossSplit, Chain.cdrTermEps,
      Chain.cdrTerm, Chain.toWord, Chain.wsum, Chain.Atom.vecOf, Chain.ltCount, Chain.labelFree,
      Chain.DiracWord.prod, Chain.rules_γ, Chain.Atom.isLT, Chain.LPoly.zeroW, he, ← sub_smul,
      mul_sub, ← sub_eq_add_neg, List.countP_cons]

/-- **[R.15a.3.p2j.h19]** [GE.E24g] of the momenta Born line `c P̸ v̸ P̸` plus a zero `l̸_T` term. -/
theorem flatMatD_momenta_lT {Γ : CutGraph nf} (H : HardSplit Γ) (d c : ℂ) (P v : Fin 4 → ℂ) :
    flatMatD H d [(c, [.vec P, .vec v, .vec P]), (0, [.vec P, .lT, .vec P])] =
      c • (DiracModel4.γ P * DiracModel4.γ v * DiracModel4.γ P) := by
  by_cases hc : c = 0 <;> cases hx : H.extra <;>
    simp [flatMatD, hc, hx, Chain.uncrossSplitEps, Chain.uncrossSplit, Chain.cdrTermEps,
      Chain.cdrTerm, Chain.toWord, Chain.wsum, Chain.Atom.vecOf, Chain.ltCount, Chain.labelFree,
      Chain.DiracWord.prod, Chain.rules_γ, Chain.Atom.isLT, Chain.LPoly.zeroW, List.countP_cons,
      Chain.splitLT2, Chain.freshLabel, Chain.elimN, Chain.pickLabel, List.filterMap,
      Chain.innermost, Chain.Atom.label?, Chain.elimTerm, Chain.splitPair, Chain.splitAux,
      Chain.Atom.hasLabel, Chain.cpair, Chain.cpairRev, Chain.splitLT, mul_assoc, List.findSome?_cons]

/-- **[R.15a.3.p2j.h20]** [GE.E24g] of the metric line `c γ^μ v̸ γ_μ w̸ w̸` plus the zero `l̸_T`
terms of the `ctQuark` handbag: `c (2 − d) v̸ w̸ w̸`. -/
theorem flatMatD_metric_ct_lT {Γ : CutGraph nf} (H : HardSplit Γ) (j : ℕ) (d c : ℂ)
    (v w : Fin 4 → ℂ) :
    flatMatD H d [(c, [.idx j, .vec v, .idx j, .vec w, .vec w]),
        (0, [.idx j, .vec v, .idx j, .vec w, .lT]), (0, [.idx j, .vec v, .idx j, .lT, .vec w]),
        (0, [.idx j, .vec v, .idx j, .lT, .lT]), (0, [.idx j, .lT, .idx j, .vec w, .vec w]),
        (0, [.idx j, .lT, .idx j, .vec w, .lT]), (0, [.idx j, .lT, .idx j, .lT, .vec w]),
        (0, [.idx j, .lT, .idx j, .lT, .lT])] =
      (c * (2 - d)) • (DiracModel4.γ v * DiracModel4.γ w * DiracModel4.γ w) := by
  by_cases hc : c = 0 <;> cases hx : H.extra <;>
    simp [flatMatD, hc, hx, Chain.uncrossSplitEps, Chain.uncrossSplit, Chain.cdrTermEps,
      Chain.cdrTerm, Chain.toWord, Chain.wsum, Chain.Atom.vecOf, Chain.ltCount, Chain.labelFree,
      Chain.DiracWord.prod, Chain.rules_γ, Chain.Atom.isLT, Chain.LPoly.zeroW, List.countP_cons,
      Chain.splitLT2, Chain.freshLabel, Chain.elimN, Chain.pickLabel, List.filterMap,
      Chain.innermost, Chain.Atom.label?, Chain.elimTerm, Chain.splitPair, Chain.splitAux,
      Chain.Atom.hasLabel, Chain.cpair, Chain.cpairRev, Chain.splitLT, mul_assoc, List.findSome?_cons]
  all_goals (rw [← neg_smul, ← add_smul]; congr 1; ring)

/-- **[R.15a.3.p2j.h21]** [GE.E24g] of the momenta line `c P̸ v̸ P̸ w̸ w̸` plus the zero `l̸_T`
terms of the `ctQuark` handbag. -/
theorem flatMatD_momenta_ct_lT {Γ : CutGraph nf} (H : HardSplit Γ) (d c : ℂ)
    (P v w : Fin 4 → ℂ) :
    flatMatD H d [(c, [.vec P, .vec v, .vec P, .vec w, .vec w]),
        (0, [.vec P, .vec v, .vec P, .vec w, .lT]), (0, [.vec P, .vec v, .vec P, .lT, .vec w]),
        (0, [.vec P, .vec v, .vec P, .lT, .lT]), (0, [.vec P, .lT, .vec P, .vec w, .vec w]),
        (0, [.vec P, .lT, .vec P, .vec w, .lT]), (0, [.vec P, .lT, .vec P, .lT, .vec w]),
        (0, [.vec P, .lT, .vec P, .lT, .lT])] =
      c • (DiracModel4.γ P * DiracModel4.γ v * DiracModel4.γ P * DiracModel4.γ w *
        DiracModel4.γ w) := by
  by_cases hc : c = 0 <;> cases hx : H.extra <;>
    simp [flatMatD, hc, hx, Chain.uncrossSplitEps, Chain.uncrossSplit, Chain.cdrTermEps,
      Chain.cdrTerm, Chain.toWord, Chain.wsum, Chain.Atom.vecOf, Chain.ltCount, Chain.labelFree,
      Chain.DiracWord.prod, Chain.rules_γ, Chain.Atom.isLT, Chain.LPoly.zeroW, List.countP_cons,
      Chain.splitLT2, Chain.freshLabel, Chain.elimN, Chain.pickLabel, List.filterMap,
      Chain.innermost, Chain.Atom.label?, Chain.elimTerm, Chain.splitPair, Chain.splitAux,
      Chain.Atom.hasLabel, Chain.cpair, Chain.cpairRev, Chain.splitLT, mul_assoc, List.findSome?_cons]

/-- **[R.15a.3.p2j.h22] Photon matrix of the Born chain** in a photon mode [GE.E24b]: `(2 − d) v̸`
(metric) or `P̸ v̸ P̸` (momenta), `v` the cut momentum. -/
noncomputable def photonChainMat (d : ℂ) (P v : Fin 4 → ℂ) : PhotonMode → Matrix (Fin 4) (Fin 4) ℂ
  | .metric => (2 - d) • DiracModel4.γ v
  | .momenta => DiracModel4.γ P * DiracModel4.γ v * DiracModel4.γ P

/-- **[R.15a.3.p2j.h23]** The open chain [GE.E24] of the left `ctCurrent` handbag. -/
theorem openChain_ctCurrentLeft (f : Fin nf) (k : Kin nf) (hk : k.pdf = none)
    (R : MomentumRouting (ctCurrentLeft f)) : openChain (Term.base k R) = some [0, 2, 4] := by
  simp (config := {decide := true}) [openChain, Term.base, hList, walkQuark, nextQuark,
    findField, List.finRange_succ, List.find?, List.filter, hk]

/-- **[R.15a.3.p2j.h24]** The open chain [GE.E24] of the left `ctQuark` handbag. -/
theorem openChain_ctQuarkLeft (f : Fin nf) (k : Kin nf) (hk : k.pdf = none)
    (R : MomentumRouting (ctQuarkLeft f)) : openChain (Term.base k R) = some [0, 6, 2, 4] := by
  simp (config := {decide := true}) [openChain, Term.base, hList, walkQuark, nextQuark,
    findField, List.finRange_succ, List.find?, List.filter, hk]

/-- **[R.15a.3.p2j.h25] Chain matrix of the left `ctCurrent` handbag** [GE.E24l] at regulated
direction `0`: `Q_f²` times the photon matrix of the cut momentum. -/
theorem chainMatTD_ctCurrentLeft (f : Fin nf) (k : Kin nf) (R : MomentumRouting (ctCurrentLeft f))
    (H : HardSplit (ctCurrentLeft f)) (hH : H.dir = 0) (η : ℝ) (d : ℂ) (pm : PhotonMode)
    (μT : Fin 6 → Fin 4) :
    chainMatTD (Term.base k R) H η d pm [0, 2, 4] μT =
      ((k.charge f : ℂ) ^ 2) •
        photonChainMat d (cvec k.T.P) (cvec ((Term.base k R).propMom 2 H.loops)) pm := by
  have hl : ∀ h, ltCoeff (Term.base k R) H.dir h = 0 := by
    intro h; simp [ltCoeff, hH]
  have hins : (Term.base k R).ins = fun _ => 1 := rfl
  have hkin : (Term.base k R).kin = k := rfl
  have hi : innerGluonReps (Γ := ctCurrentLeft f) = [] := by
    simp (config := {decide := true}) [innerGluonReps, gluonReps, List.finRange_succ]
  have ht : tgtGluonReps (Γ := ctCurrentLeft f) = [] := by
    simp (config := {decide := true}) [tgtGluonReps, gluonReps, List.finRange_succ]
  cases pm <;>
  simp (config := {decide := true}) [chainMatTD, hi, ht, chainLineD, chainElemsD, quarkLineD,
    vertexLineD, ctVertexLineD, hins, hkin, matLine, fone, fmul, fsmul, momLine, hl, Canon.isCut,
    findField, Model.SM.lineRule, hList, List.finRange_succ, Chain.sideConj] <;>
  first
  | rw [flatMatD_metric_lT, photonChainMat, smul_smul]
  | rw [flatMatD_momenta_lT, photonChainMat]
  all_goals
    congr 1
    first
    | linear_combination (-(2 - d) * (k.charge f : ℂ) ^ 2) * Complex.I_sq
    | linear_combination (-(k.charge f : ℂ) ^ 2) * Complex.I_sq

/-- **[R.15a.3.p2j.h26] Chain matrix of the left `ctQuark` handbag** [GE.E24l] at regulated
direction `0`: `−Q_f² k²/(k² + iη)` times the photon matrix of the cut momentum, `k` the momentum
of the line `ctQuark → photon` (the vertex `i k̸` [GE.E24i] next to the propagator `i k̸/(k² + iη)`,
[R.15a.3.p1]). -/
theorem chainMatTD_ctQuarkLeft (f : Fin nf) (k : Kin nf) (R : MomentumRouting (ctQuarkLeft f))
    (H : HardSplit (ctQuarkLeft f)) (hH : H.dir = 0) (η : ℝ) (d : ℂ) (pm : PhotonMode)
    (μT : Fin 8 → Fin 4) :
    chainMatTD (Term.base k R) H η d pm [0, 6, 2, 4] μT =
      (-((k.charge f : ℂ) ^ 2) *
          ((LC.dot ((Term.base k R).propMom 6 H.loops) ((Term.base k R).propMom 6 H.loops) : ℝ) /
            Model.SM.feynmanDenom true
              (LC.dot ((Term.base k R).propMom 6 H.loops) ((Term.base k R).propMom 6 H.loops) : ℝ)
              η)) •
        photonChainMat d (cvec k.T.P) (cvec ((Term.base k R).propMom 2 H.loops)) pm := by
  have hl : ∀ h, ltCoeff (Term.base k R) H.dir h = 0 := by
    intro h; simp [ltCoeff, hH]
  have hins : (Term.base k R).ins = fun _ => 1 := rfl
  have hkin : (Term.base k R).kin = k := rfl
  have hsq : sqD (Term.base k R) H 6 =
      (LC.dot ((Term.base k R).propMom 6 H.loops) ((Term.base k R).propMom 6 H.loops) : ℝ) := by
    simp [sqD, hl]
  have hi : innerGluonReps (Γ := ctQuarkLeft f) = [] := by
    simp (config := {decide := true}) [innerGluonReps, gluonReps, List.finRange_succ]
  have ht : tgtGluonReps (Γ := ctQuarkLeft f) = [] := by
    simp (config := {decide := true}) [tgtGluonReps, gluonReps, List.finRange_succ]
  cases pm <;>
  simp (config := {decide := true}) [chainMatTD, hi, ht, chainLineD, chainElemsD, quarkLineD,
    vertexLineD, ctVertexLineD, hins, hkin, matLine, fone, fmul, fsmul, momLine, hl, Canon.isCut,
    findField, Model.SM.lineRule, hList, List.finRange_succ, Chain.sideConj, hsq] <;>
  first
  | rw [flatMatD_metric_ct_lT, photonChainMat, smul_smul]
  | rw [flatMatD_momenta_ct_lT, photonChainMat]
  all_goals
    simp only [mul_assoc, DiracModel4.slash_mul_self, g_cvec, mul_smul_comm, mul_one, smul_smul,
      ← neg_smul]
  · refine congrArg (fun z : ℂ => z • DiracModel4.γ (cvec ((Term.base k R).propMom 2 H.loops))) ?_
    simp only [div_eq_mul_inv]
    linear_combination (-(Complex.I ^ 2 - 1) * ((k.charge f : ℂ) ^ 2 * (2 - d) *
      (LC.dot ((Term.base k R).propMom 6 H.loops) ((Term.base k R).propMom 6 H.loops) : ℝ) * (Model.SM.feynmanDenom true (LC.dot ((Term.base k R).propMom 6 H.loops) ((Term.base k R).propMom 6 H.loops) : ℝ) η)⁻¹)) * Complex.I_sq
  · refine congrArg (fun z : ℂ => z • (DiracModel4.γ (cvec k.T.P) *
      (DiracModel4.γ (cvec ((Term.base k R).propMom 2 H.loops)) * DiracModel4.γ (cvec k.T.P)))) ?_
    simp only [div_eq_mul_inv]
    linear_combination (-(Complex.I ^ 2 - 1) * ((k.charge f : ℂ) ^ 2 *
      (LC.dot ((Term.base k R).propMom 6 H.loops) ((Term.base k R).propMom 6 H.loops) : ℝ) * (Model.SM.feynmanDenom true (LC.dot ((Term.base k R).propMom 6 H.loops) ((Term.base k R).propMom 6 H.loops) : ℝ) η)⁻¹)) * Complex.I_sq

/-- **[R.15a.3.p2j.h27] The fixed-`η` chain identity, left side** (B61 step 2): at regulated
direction `0`, if the cut lines of the two left handbags carry the same momentum, the chain matrix
of the `ctQuark` handbag is `−k²/(k² + iη)` times that of its `ctCurrent` partner, `k` the momentum
of the line `ctQuark → photon`. -/
theorem chainMatTD_ctQuarkLeft_eq (f : Fin nf) (k : Kin nf) (R : MomentumRouting (ctQuarkLeft f))
    (R' : MomentumRouting (ctCurrentLeft f)) (H : HardSplit (ctQuarkLeft f))
    (H' : HardSplit (ctCurrentLeft f)) (hH : H.dir = 0) (hH' : H'.dir = 0)
    (hcut : (Term.base k R).propMom 2 H.loops = (Term.base k R').propMom 2 H'.loops)
    (η : ℝ) (d : ℂ) (pm : PhotonMode) (μT : Fin 8 → Fin 4) (μT' : Fin 6 → Fin 4) :
    chainMatTD (Term.base k R) H η d pm [0, 6, 2, 4] μT =
      (-((LC.dot ((Term.base k R).propMom 6 H.loops) ((Term.base k R).propMom 6 H.loops) : ℝ) /
            Model.SM.feynmanDenom true
              (LC.dot ((Term.base k R).propMom 6 H.loops) ((Term.base k R).propMom 6 H.loops) : ℝ)
              η) : ℂ) •
        chainMatTD (Term.base k R') H' η d pm [0, 2, 4] μT' := by
  rw [chainMatTD_ctQuarkLeft f k R H hH, chainMatTD_ctCurrentLeft f k R' H' hH', hcut, smul_smul]
  congr 1
  ring

/-- **[R.15a.3.p2j.h28]** The open chain [GE.E24] of the right `ctCurrent` handbag. -/
theorem openChain_ctCurrentRight (f : Fin nf) (k : Kin nf) (hk : k.pdf = none)
    (R : MomentumRouting (ctCurrentRight f)) : openChain (Term.base k R) = some [0, 2, 4] := by
  simp (config := {decide := true}) [openChain, Term.base, hList, walkQuark, nextQuark,
    findField, List.finRange_succ, List.find?, List.filter, hk]

/-- **[R.15a.3.p2j.h29]** The open chain [GE.E24] of the right `ctQuark` handbag. -/
theorem openChain_ctQuarkRight (f : Fin nf) (k : Kin nf) (hk : k.pdf = none)
    (R : MomentumRouting (ctQuarkRight f)) : openChain (Term.base k R) = some [0, 2, 4, 6] := by
  simp (config := {decide := true}) [openChain, Term.base, hList, walkQuark, nextQuark,
    findField, List.finRange_succ, List.find?, List.filter, hk]

/-- **[R.15a.3.p2j.h30]** Momentum conservation at the `ctQuark` vertex of the right handbag:
the line `photon → ctQuark` (half-edge `4`) and the target leg `6` carry the same momentum. -/
theorem propMom_ctQuarkRight_six (f : Fin nf) (k : Kin nf) (R : MomentumRouting (ctQuarkRight f))
    (ℓ : FullLoop (ctQuarkRight f)) :
    (Term.base k R).propMom 6 ℓ = (Term.base k R).propMom 4 ℓ := by
  have hl : R.loopCoeff 6 = R.loopCoeff 4 := by
    funext j
    have e3 := congrFun (R.cons_loop 3) j
    have p7 := congrFun (R.pair_loop 7) j
    simp [FGraph.halfEdgesAt, Finset.sum_filter, Fin.sum_univ_succ] at e3 p7
    omega
  have hq : R.qCoeff 6 = R.qCoeff 4 := by
    have e3 := R.cons_q 3
    have p7 := R.pair_q 7
    simp [FGraph.halfEdgesAt, Finset.sum_filter, Fin.sum_univ_succ, qSource] at e3 p7
    omega
  simp only [Term.propMom, Term.base, lineMomentum, hl, hq]

/-- **[R.15a.3.p2j.h31] Chain matrix of the right `ctCurrent` handbag** [GE.E24l] at regulated
direction `0`: `Q_f²` times the photon matrix of the cut momentum. -/
theorem chainMatTD_ctCurrentRight (f : Fin nf) (k : Kin nf) (R : MomentumRouting (ctCurrentRight f))
    (H : HardSplit (ctCurrentRight f)) (hH : H.dir = 0) (η : ℝ) (d : ℂ) (pm : PhotonMode)
    (μT : Fin 6 → Fin 4) :
    chainMatTD (Term.base k R) H η d pm [0, 2, 4] μT =
      ((k.charge f : ℂ) ^ 2) •
        photonChainMat d (cvec k.T.P) (cvec ((Term.base k R).propMom 2 H.loops)) pm := by
  have hl : ∀ h, ltCoeff (Term.base k R) H.dir h = 0 := by
    intro h; simp [ltCoeff, hH]
  have hins : (Term.base k R).ins = fun _ => 1 := rfl
  have hkin : (Term.base k R).kin = k := rfl
  have hi : innerGluonReps (Γ := ctCurrentRight f) = [] := by
    simp (config := {decide := true}) [innerGluonReps, gluonReps, List.finRange_succ]
  have ht : tgtGluonReps (Γ := ctCurrentRight f) = [] := by
    simp (config := {decide := true}) [tgtGluonReps, gluonReps, List.finRange_succ]
  cases pm <;>
  simp (config := {decide := true}) [chainMatTD, hi, ht, chainLineD, chainElemsD, quarkLineD,
    vertexLineD, ctVertexLineD, hins, hkin, matLine, fone, fmul, fsmul, momLine, hl, Canon.isCut,
    findField, Model.SM.lineRule, hList, List.finRange_succ, Chain.sideConj] <;>
  first
  | rw [flatMatD_metric_lT, photonChainMat, smul_smul]
  | rw [flatMatD_momenta_lT, photonChainMat]
  all_goals
    congr 1
    first
    | linear_combination (-(2 - d) * (k.charge f : ℂ) ^ 2) * Complex.I_sq
    | linear_combination (-(k.charge f : ℂ) ^ 2) * Complex.I_sq

/-- **[R.15a.3.p2j.h32]** [GE.E24g] of the metric line `c w̸ w̸ γ^μ v̸ γ_μ` plus the zero `l̸_T`
terms of the right `ctQuark` handbag: `c (2 − d) w̸ w̸ v̸`. -/
theorem flatMatD_metric_ctR_lT {Γ : CutGraph nf} (H : HardSplit Γ) (j : ℕ) (d c : ℂ)
    (v w : Fin 4 → ℂ) :
    flatMatD H d [(c, [.vec w, .vec w, .idx j, .vec v, .idx j]),
        (0, [.vec w, .vec w, .idx j, .lT, .idx j]), (0, [.vec w, .lT, .idx j, .vec v, .idx j]),
        (0, [.vec w, .lT, .idx j, .lT, .idx j]), (0, [.lT, .vec w, .idx j, .vec v, .idx j]),
        (0, [.lT, .vec w, .idx j, .lT, .idx j]), (0, [.lT, .lT, .idx j, .vec v, .idx j]),
        (0, [.lT, .lT, .idx j, .lT, .idx j])] =
      (c * (2 - d)) • (DiracModel4.γ w * DiracModel4.γ w * DiracModel4.γ v) := by
  by_cases hc : c = 0 <;> cases hx : H.extra <;>
    simp [flatMatD, hc, hx, Chain.uncrossSplitEps, Chain.uncrossSplit, Chain.cdrTermEps,
      Chain.cdrTerm, Chain.toWord, Chain.wsum, Chain.Atom.vecOf, Chain.ltCount, Chain.labelFree,
      Chain.DiracWord.prod, Chain.rules_γ, Chain.Atom.isLT, Chain.LPoly.zeroW, List.countP_cons,
      Chain.splitLT2, Chain.freshLabel, Chain.elimN, Chain.pickLabel, List.filterMap,
      Chain.innermost, Chain.Atom.label?, Chain.elimTerm, Chain.splitPair, Chain.splitAux,
      Chain.Atom.hasLabel, Chain.cpair, Chain.cpairRev, Chain.splitLT, mul_assoc, List.findSome?_cons]
  all_goals (rw [← neg_smul, ← add_smul]; congr 1; ring)

/-- **[R.15a.3.p2j.h33]** [GE.E24g] of the momenta line `c w̸ w̸ P̸ v̸ P̸` plus the zero `l̸_T`
terms of the right `ctQuark` handbag. -/
theorem flatMatD_momenta_ctR_lT {Γ : CutGraph nf} (H : HardSplit Γ) (d c : ℂ)
    (P v w : Fin 4 → ℂ) :
    flatMatD H d [(c, [.vec w, .vec w, .vec P, .vec v, .vec P]),
        (0, [.vec w, .vec w, .vec P, .lT, .vec P]), (0, [.vec w, .lT, .vec P, .vec v, .vec P]),
        (0, [.vec w, .lT, .vec P, .lT, .vec P]), (0, [.lT, .vec w, .vec P, .vec v, .vec P]),
        (0, [.lT, .vec w, .vec P, .lT, .vec P]), (0, [.lT, .lT, .vec P, .vec v, .vec P]),
        (0, [.lT, .lT, .vec P, .lT, .vec P])] =
      c • (DiracModel4.γ w * DiracModel4.γ w * DiracModel4.γ P * DiracModel4.γ v *
        DiracModel4.γ P) := by
  by_cases hc : c = 0 <;> cases hx : H.extra <;>
    simp [flatMatD, hc, hx, Chain.uncrossSplitEps, Chain.uncrossSplit, Chain.cdrTermEps,
      Chain.cdrTerm, Chain.toWord, Chain.wsum, Chain.Atom.vecOf, Chain.ltCount, Chain.labelFree,
      Chain.DiracWord.prod, Chain.rules_γ, Chain.Atom.isLT, Chain.LPoly.zeroW, List.countP_cons,
      Chain.splitLT2, Chain.freshLabel, Chain.elimN, Chain.pickLabel, List.filterMap,
      Chain.innermost, Chain.Atom.label?, Chain.elimTerm, Chain.splitPair, Chain.splitAux,
      Chain.Atom.hasLabel, Chain.cpair, Chain.cpairRev, Chain.splitLT, mul_assoc, List.findSome?_cons]

/-- **[R.15a.3.p2j.h34] Chain matrix of the right `ctQuark` handbag** [GE.E24l] at regulated
direction `0`: `−Q_f² k²/(k² − iη)` times the photon matrix of the cut momentum, `k` the momentum
of the line `photon → ctQuark` (half-edge `4`; equal to that of the target leg `6`, [h30]). The
vertex `−i k̸` and the propagator are complex conjugated (right of the cut). -/
theorem chainMatTD_ctQuarkRight (f : Fin nf) (k : Kin nf) (R : MomentumRouting (ctQuarkRight f))
    (H : HardSplit (ctQuarkRight f)) (hH : H.dir = 0) (η : ℝ) (d : ℂ) (pm : PhotonMode)
    (μT : Fin 8 → Fin 4) :
    chainMatTD (Term.base k R) H η d pm [0, 2, 4, 6] μT =
      (-((k.charge f : ℂ) ^ 2) *
          ((LC.dot ((Term.base k R).propMom 4 H.loops) ((Term.base k R).propMom 4 H.loops) : ℝ) /
            Model.SM.feynmanDenom false
              (LC.dot ((Term.base k R).propMom 4 H.loops) ((Term.base k R).propMom 4 H.loops) : ℝ)
              η)) •
        photonChainMat d (cvec k.T.P) (cvec ((Term.base k R).propMom 2 H.loops)) pm := by
  have hl : ∀ h, ltCoeff (Term.base k R) H.dir h = 0 := by
    intro h; simp [ltCoeff, hH]
  have hins : (Term.base k R).ins = fun _ => 1 := rfl
  have hkin : (Term.base k R).kin = k := rfl
  have h64 := propMom_ctQuarkRight_six f k R H.loops
  have hsq : sqD (Term.base k R) H 4 =
      (LC.dot ((Term.base k R).propMom 4 H.loops) ((Term.base k R).propMom 4 H.loops) : ℝ) := by
    simp [sqD, hl]
  have hi : innerGluonReps (Γ := ctQuarkRight f) = [] := by
    simp (config := {decide := true}) [innerGluonReps, gluonReps, List.finRange_succ]
  have ht : tgtGluonReps (Γ := ctQuarkRight f) = [] := by
    simp (config := {decide := true}) [tgtGluonReps, gluonReps, List.finRange_succ]
  cases pm <;>
  simp (config := {decide := true}) [chainMatTD, hi, ht, chainLineD, chainElemsD, quarkLineD,
    vertexLineD, ctVertexLineD, hins, hkin, matLine, fone, fmul, fsmul, momLine, hl, Canon.isCut,
    findField, Model.SM.lineRule, hList, List.finRange_succ, Chain.sideConj, h64, hsq] <;>
  first
  | rw [flatMatD_metric_ctR_lT, photonChainMat, smul_smul]
  | rw [flatMatD_momenta_ctR_lT, photonChainMat]
  all_goals
    rw [DiracModel4.slash_mul_self, g_cvec]
    simp only [smul_mul_assoc, one_mul, smul_smul, mul_assoc]
    rw [← neg_smul]
    generalize (LC.dot ((Term.base k R).propMom 4 H.loops)
      ((Term.base k R).propMom 4 H.loops) : ℝ) = x
    refine congrArg (fun z : ℂ => z • _) ?_
    simp only [div_eq_mul_inv]
  · linear_combination ((1 - Complex.I ^ 2) * (k.charge f : ℂ) ^ 2 * (2 - d) * (x : ℂ) *
      (Model.SM.feynmanDenom false x η)⁻¹) * Complex.I_sq
  · linear_combination ((1 - Complex.I ^ 2) * (k.charge f : ℂ) ^ 2 * (x : ℂ) *
      (Model.SM.feynmanDenom false x η)⁻¹) * Complex.I_sq

/-- **[R.15a.3.p2j.h35] The fixed-`η` chain identity, right side** (B61 step 2): at regulated
direction `0`, if the cut lines of the two right handbags carry the same momentum, the chain matrix
of the `ctQuark` handbag is `−k²/(k² − iη)` times that of its `ctCurrent` partner, `k` the momentum
of the line `photon → ctQuark`. -/
theorem chainMatTD_ctQuarkRight_eq (f : Fin nf) (k : Kin nf) (R : MomentumRouting (ctQuarkRight f))
    (R' : MomentumRouting (ctCurrentRight f)) (H : HardSplit (ctQuarkRight f))
    (H' : HardSplit (ctCurrentRight f)) (hH : H.dir = 0) (hH' : H'.dir = 0)
    (hcut : (Term.base k R).propMom 2 H.loops = (Term.base k R').propMom 2 H'.loops)
    (η : ℝ) (d : ℂ) (pm : PhotonMode) (μT : Fin 8 → Fin 4) (μT' : Fin 6 → Fin 4) :
    chainMatTD (Term.base k R) H η d pm [0, 2, 4, 6] μT =
      (-((LC.dot ((Term.base k R).propMom 4 H.loops) ((Term.base k R).propMom 4 H.loops) : ℝ) /
            Model.SM.feynmanDenom false
              (LC.dot ((Term.base k R).propMom 4 H.loops) ((Term.base k R).propMom 4 H.loops) : ℝ)
              η) : ℂ) •
        chainMatTD (Term.base k R') H' η d pm [0, 2, 4] μT' := by
  rw [chainMatTD_ctQuarkRight f k R H hH, chainMatTD_ctCurrentRight f k R' H' hH', hcut, smul_smul]
  congr 1
  ring

end CtGraphs

end DISFact
