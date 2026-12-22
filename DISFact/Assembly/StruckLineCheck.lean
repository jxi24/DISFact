import DISFact.Assembly.PartnerIdentityChain
import DISFact.Graphs.StruckLine

/-!
# First checks of the struck-line rules (B94-2, B93 (A); `NOTES/design-struck-line.md`)

The left cut-line `ctQuark` handbag is recognized by [GE.E27r], and its chain matrix with the residue
rules is `−1 ×` that of the bare cut line, for every `i0` and `d`. With the factor `½` of [GE.15r] and the
coefficient [GE.E14r] this is `−½ ct(ctQuark f 1) ×` Born.
-/

namespace DISFact

variable {nf : ℕ}

namespace CtGraphs

open DISFact.GE

/-- **[R.15a.3.c14] Handbag with the quark counterterm on the cut line, left of the cut**, for flavor
`f`: vertices `0` target, `1` current (left), `2` current (right), `3` `ctQuark f 1` (left). Lines:
target–`1`, `1`–`3` (half-edge `2`, uncut), `3`–`2` (half-edge `6`, cut), `2`–target. -/
abbrev ctCutLeft (f : Fin nf) : CutGraph nf where
  g :=
    { nV := 4
      nH := 8
      vtx := ![0, 0, 1, 1, 2, 2, 3, 3]
      kind := ![.target, .current f, .current f, .ctQuark f 1]
      pair := ![3, 4, 7, 0, 1, 6, 5, 2]
      pair_invol := by decide
      field := ![.quark f, .antiquark f, .quark f, .antiquark f, .quark f, .antiquark f,
        .quark f, .antiquark f] }
  side := ![true, true, false, true]

/-- **[R.15a.3.c14r]** The residue rules [GE.11g] of [R.15a.3.c14]. -/
def ctCutLeftRes (f : Fin nf) : Fin (ctCutLeft f).g.nH → Option (LineRes (ctCutLeft f)) :=
  fun h => if h = 6 then some .cut else if h = 2 then some .prop else none

/-- **[R.15a.3.c14.h1]** The cut line and the uncut line at the counterterm have the same routing
(conservation at vertex `3`). -/
theorem coeff_two_six_ctCutLeft (f : Fin nf) (R : MomentumRouting (ctCutLeft f)) :
    R.loopCoeff 2 = R.loopCoeff 6 ∧ R.qCoeff 2 = R.qCoeff 6 := by
  refine ⟨?_, ?_⟩
  · funext j
    have e3 := congrFun (R.cons_loop 3) j
    have p7 := congrFun (R.pair_loop 7) j
    simp [FGraph.halfEdgesAt, Finset.sum_filter, Fin.sum_univ_succ] at e3 p7
    omega
  · have e3 := R.cons_q 3
    have p7 := R.pair_q 7
    simp [FGraph.halfEdgesAt, Finset.sum_filter, Fin.sum_univ_succ, qSource] at e3 p7
    omega

/-- **[R.15a.3.c14.h2]** The residue term [GE.E27r] of every term of [R.15a.3.c14]. -/
theorem struckCt_ctCutLeft (f : Fin nf) (t : Term (ctCutLeft f)) :
    struckCt t = some (t.withRes (ctCutLeftRes f)) := by
  obtain ⟨hl, hq⟩ := coeff_two_six_ctCutLeft f t.route
  have hg : (ctCutLeft f).g.gPower = 2 := by
    simp [FGraph.gPower, Fin.sum_univ_succ, VertexKind.gPower]
  have hs : struckLines t = [(6, 2)] := by
    unfold struckLines
    rw [if_pos hg]
    change ([6] : List (Fin 8)).flatMap (fun c =>
      (([2, 6] : List (Fin 8)).filter fun u => !Canon.isCut (ctCutLeft f) u &&
        t.route.qCoeff u == t.route.qCoeff c &&
        (List.finRange (ctCutLeft f).g.loops).all fun j =>
          t.route.loopCoeff u j == t.route.loopCoeff c j).map fun u => (c, u)) = _
    have h2 : Canon.isCut (ctCutLeft f) 2 = false := rfl
    have h6 : Canon.isCut (ctCutLeft f) 6 = true := rfl
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.filter_cons,
      List.filter_nil, h2, h6, hl, hq, beq_self_eq_true, Bool.not_false, Bool.not_true,
      Bool.and_true, Bool.false_and, List.all_const, Bool.or_true, ite_true, Bool.false_eq_true,
      ite_false, List.map_cons, List.map_nil]
  unfold struckCt
  rw [hs]
  simp (config := {decide := true})
  rfl

/-- **[R.15a.3.c14.h3] First check of the sign** (B94-2): at regulated direction `0` the chain matrix
of the residue term is `−Q_f²` times the photon matrix of the cut momentum, for every `η` and `d`;
the bare cut line gives `+Q_f²` ([R.15a.3.p2j.h25]). -/
theorem chainMatTD_ctCutLeft (f : Fin nf) (k : Kin nf) (R : MomentumRouting (ctCutLeft f))
    (H : HardSplit (ctCutLeft f)) (hH : H.dir = 0) (η : ℝ) (d : ℂ) (pm : PhotonMode)
    (μT : Fin 8 → Fin 4) :
    chainMatTD ((Term.base k R).withRes (ctCutLeftRes f)) H η d pm [0, 2, 6, 4] μT =
      (-((k.charge f : ℂ) ^ 2)) •
        photonChainMat d (cvec k.projectorP) (cvec ((Term.base k R).propMom 6 H.loops)) pm := by
  generalize ht' : (Term.base k R).withRes (ctCutLeftRes f) = t
  have hl : ∀ h, ltCoeff t H.dir h = 0 := by
    intro h; simp [ltCoeff, hH]
  have hins : t.ins = fun _ => 1 := by rw [← ht']; rfl
  have hkin : t.kin = k := by rw [← ht']; rfl
  have hres : t.res = ctCutLeftRes f := by rw [← ht']; rfl
  have hvm : t.vertexMom 6 H.loops = (Term.base k R).propMom 6 H.loops := by rw [← ht']; rfl
  have hi : innerGluonReps (Γ := ctCutLeft f) = [] := by
    simp (config := {decide := true}) [innerGluonReps, gluonReps, List.finRange_succ]
  have ht : tgtGluonReps (Γ := ctCutLeft f) = [] := by
    simp (config := {decide := true}) [tgtGluonReps, gluonReps, List.finRange_succ]
  cases pm <;>
  simp (config := {decide := true}) [chainMatTD, hi, ht, chainLineD, chainElemsD, quarkLineD,
    vertexLineD, ctVertexLineD, hins, hkin, hres, ctCutLeftRes, matLine, fone, fmul, fsmul, momLine,
    hl, hvm, Canon.isCut, findField, Model.SM.lineRule, hList, List.finRange_succ,
    Chain.sideConj] <;>
  first
  | rw [flatMatD_metric_lT, photonChainMat]
  | rw [flatMatD_momenta_lT, photonChainMat]
  all_goals simp only [← neg_smul, smul_smul]
  · refine congrArg (fun z : ℂ => z • DiracModel4.γ (cvec ((Term.base k R).propMom 6 H.loops))) ?_
    linear_combination ((2 - d) * (k.charge f : ℂ) ^ 2 * (1 - Complex.I ^ 2)) * Complex.I_sq
  · refine congrArg (fun z : ℂ => z • (DiracModel4.γ (cvec k.projectorP) *
      DiracModel4.γ (cvec ((Term.base k R).propMom 6 H.loops)) *
        DiracModel4.γ (cvec k.projectorP))) ?_
    linear_combination ((k.charge f : ℂ) ^ 2 * (1 - Complex.I ^ 2)) * Complex.I_sq

end CtGraphs

end DISFact
