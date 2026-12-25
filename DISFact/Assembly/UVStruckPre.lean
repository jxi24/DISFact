import DISFact.Assembly.UVCancelVertexLeftFourVal
import DISFact.Assembly.UVStruckGraph
import DISFact.Assembly.UVStruckLoop
import DISFact.Graphs.PairFlowAnti

/-!
# [R.15a.3.p3.s11]–[R.15a.3.p3.s17], [R.15a.3.p3.s43] Pre-integrands of the residue terms on the struck line (B95)

The four virtual cuts `seG f left a` with the rules [GE.14r], `ξ = 1`: the pre-integrand of `t'` (no pair projection) and of the
term of `T_{0}` is the Born chain `struckBorn` of the gluon momentum times the scalar factor `struckDen`. The expansion is
done for any graph with one chain and one gluon line (`StruckChain`), only the chain itself is computed graph by graph.
-/

namespace DISFact

open CtGraphs GE

variable {nf : ℕ} {th : QCDTheory}

/-- **[R.15a.3.p3.s11]** [GE.E24g] of the nested line `γ^ρ γ^μ (k̸ + c l̸_T) γ_μ γ_ρ`: the term with `l̸_T` drops out. -/
theorem GE.flatMatD_nest_metric {Γ : CutGraph nf} (H : GE.HardSplit Γ) (hx : H.extra = true)
    (d c₀ c₁ : ℂ) (k : Fin 4 → ℂ) :
    GE.flatMatD H d [(c₀, [.idx 12, .idx 6, .vec k, .idx 6, .idx 12]),
        (c₁, [.idx 12, .idx 6, .lT, .idx 6, .idx 12])] = (c₀ * (2 - d) ^ 2) • DiracModel4.γ k := by
  by_cases h0 : c₀ = 0 <;> by_cases h1 : c₁ = 0 <;>
    simp [-Complex.coe_smul, GE.flatMatD, h0, h1, hx, Chain.uncrossSplitEps,
      Chain.cdrTermEps, Chain.toWord, Chain.wsum, Chain.Atom.vecOf, Chain.ltCount, Chain.labelFree,
      Chain.DiracWord.prod, Chain.rules_γ, Chain.Atom.isLT, Chain.LPoly.zeroW, List.countP_cons,
      Chain.elimN, Chain.pickLabel, List.filterMap, Chain.innermost, Chain.Atom.label?,
      Chain.elimTerm, Chain.splitPair, Chain.splitAux, Chain.Atom.hasLabel, Chain.cpair,
      Chain.cpairRev, Chain.splitLT2, Chain.splitLT, Chain.freshLabel, List.findSome?_cons,
      mul_assoc] <;>
    first
    | module
    | (rw [← sub_smul]; congr 1; ring)
    | (congr 1; ring)

/-- **[R.15a.3.p3.s11]** As above in the momenta photon mode: `P̸ γ^μ (k̸ + c l̸_T) γ_μ P̸`. -/
theorem GE.flatMatD_nest_momenta {Γ : CutGraph nf} (H : GE.HardSplit Γ) (hx : H.extra = true)
    (d c₀ c₁ : ℂ) (P k : Fin 4 → ℂ) :
    GE.flatMatD H d [(c₀, [.vec P, .idx 6, .vec k, .idx 6, .vec P]),
        (c₁, [.vec P, .idx 6, .lT, .idx 6, .vec P])] =
      (c₀ * (2 - d)) • (DiracModel4.γ P * DiracModel4.γ k * DiracModel4.γ P) := by
  by_cases h0 : c₀ = 0 <;> by_cases h1 : c₁ = 0 <;>
    simp [-Complex.coe_smul, GE.flatMatD, h0, h1, hx, Chain.uncrossSplitEps,
      Chain.cdrTermEps, Chain.toWord, Chain.wsum, Chain.Atom.vecOf, Chain.ltCount, Chain.labelFree,
      Chain.DiracWord.prod, Chain.rules_γ, Chain.Atom.isLT, Chain.LPoly.zeroW, List.countP_cons,
      Chain.elimN, Chain.pickLabel, List.filterMap, Chain.innermost, Chain.Atom.label?,
      Chain.elimTerm, Chain.splitPair, Chain.splitAux, Chain.Atom.hasLabel, Chain.cpair,
      Chain.cpairRev, Chain.splitLT2, Chain.splitLT, Chain.freshLabel, List.findSome?_cons,
      mul_assoc] <;>
    first
    | module
    | (rw [← sub_smul]; congr 1; ring)
    | (congr 1; ring)

/-- **[R.15a.3.p3.s14] The Born chain** at `d = 4` for the matrix `X = p̸` of the cut line: the photon split [GE.E23b] of
`γ^ρ X γ_ρ = −2 X` and `P̸ X P̸`, as a linear map. -/
noncomputable def struckBorn (ab : ℂ × ℂ) (P : Matrix (Fin 4) (Fin 4) ℂ) :
    Matrix (Fin 4) (Fin 4) ℂ →ₗ[ℂ] Matrix (Fin 4) (Fin 4) ℂ :=
  (2 * ab.1) • LinearMap.id + ab.2 • (LinearMap.mulRight ℂ P ∘ₗ LinearMap.mulLeft ℂ P)

/-- **[R.15a.3.p3.s14]** -/
theorem struckBorn_apply (ab : ℂ × ℂ) (P X : Matrix (Fin 4) (Fin 4) ℂ) :
    struckBorn ab P X = (2 * ab.1) • X + ab.2 • (P * X * P) := by
  simp [struckBorn]

/-- **[R.15a.3.p3.s43]** The coupling and propagator factor of the loop: gluon coefficient `s`, quark denominator `D`. -/
noncomputable def struckFac (left : Bool) (q s D : ℂ) : ℂ :=
  s * (Complex.I * q) * (-Complex.I * q) *
    ((Chain.sideConj left Complex.I * ((4 * Real.pi : ℝ) : ℂ)) ^ 2 * (Chain.sideConj left Complex.I / D) *
      Chain.sideConj left Complex.I)

/-- **[R.15a.3.p3.s43]** With the Feynman-gauge gluon line this is [R.15a.3.p3.s40]. -/
theorem struckFac_eq (left : Bool) (q : ℂ) {Γ : CutGraph th.nf} (t : GE.Term Γ) (H : GE.HardSplit Γ) (hl : H.lsq = 0)
    (η : ℝ) (g b : Fin Γ.g.nH) :
    -2 * struckFac left q (Chain.sideConj left (-Complex.I) / Model.SM.feynmanDenom left (GE.sqD t H g) η)
        (Model.SM.feynmanDenom left (GE.sqD t H b) η) =
      struckDen left (q ^ 2) (t.propMom g H.loops) (t.propMom b H.loops) η := by
  have hd : ∀ p : LC, (LC.dot p p : ℝ) = 2 * p.plus * p.minus - ‖p.perp‖ ^ 2 := fun p => by
    simp only [LC.dot, real_inner_self_eq_norm_sq]; ring
  have hD : ∀ h, Model.SM.feynmanDenom left (GE.sqD t H h) η =
      ((2 * (t.propMom h H.loops).plus * (t.propMom h H.loops).minus - ‖(t.propMom h H.loops).perp‖ ^ 2 : ℝ) : ℂ) +
        LF.sideSg left * (η * Complex.I) := fun h => by
    rw [← hd]
    cases left <;> simp [Model.SM.feynmanDenom, GE.sqD, hl, Chain.i0Sign, LF.sideSg]
  rw [struckFac, hD, hD, struckDen]
  generalize (((2 * (t.propMom g H.loops).plus * (t.propMom g H.loops).minus - ‖(t.propMom g H.loops).perp‖ ^ 2 : ℝ) : ℂ) +
    LF.sideSg left * (η * Complex.I)) = X
  generalize (((2 * (t.propMom b H.loops).plus * (t.propMom b H.loops).minus - ‖(t.propMom b H.loops).perp‖ ^ 2 : ℝ) : ℂ) +
    LF.sideSg left * (η * Complex.I)) = Y
  cases left
  · simp only [Chain.sideConj_right, LF.sideSg, Bool.false_eq_true, ite_false, Complex.star_def, map_neg, Complex.conj_I,
      neg_neg, div_eq_mul_inv, mul_inv]
    push_cast
    linear_combination (32 * Real.pi ^ 2 * q ^ 2 * X⁻¹ * Y⁻¹ * Complex.I *
      (Complex.I ^ 4 - Complex.I ^ 2 + 1)) * Complex.I_sq
  · simp only [Chain.sideConj_left, LF.sideSg, ite_true, div_eq_mul_inv, mul_inv]
    push_cast
    linear_combination (-32 * Real.pi ^ 2 * q ^ 2 * X⁻¹ * Y⁻¹ * Complex.I *
      (Complex.I ^ 4 - Complex.I ^ 2 + 1)) * Complex.I_sq

/-- **[R.15a.3.p3.s43]** The label and coupling prefactor of [GE.E26] on the four graphs. -/
noncomputable def struckPref : ℂ := 1 / ((Nat.factorial 5 : ℂ) * (Nat.factorial 12 : ℂ)) * (1 / (4 * Real.pi : ℂ))

/-- **[R.15a.3.p3.s43]** The two ends of a line with the same substitution: opposite slashed momenta and equal
denominators. -/
theorem slash_pair {Γ : CutGraph th.nf} (t : GE.Term Γ) (H : GE.HardSplit Γ) (hl : H.lsq = 0) {h h' : Fin Γ.g.nH}
    (hh : Γ.g.pair h = h') (hs : t.lsub h' = t.lsub h) :
    DiracModel4.γ (GE.cvec (t.propMom h' H.loops)) = -DiracModel4.γ (GE.cvec (t.propMom h H.loops)) ∧
      GE.sqD t H h' = GE.sqD t H h := by
  have e : t.propMom h' H.loops = GE.lcNeg (t.propMom h H.loops) := by
    rw [GE.Term.propMom, GE.Term.propMom, hs, ← hh, GE.lineMomentum_pair_neg]
  constructor
  · rw [e]
    generalize t.propMom h H.loops = p
    have h1 := slash_components (GE.lcNeg p)
    have h2 := slash_components p
    rw [h1, h2]
    simp only [GE.lcNeg, PiLp.neg_apply, Complex.ofReal_neg]
    module
  · simp only [GE.sqD, hl, e]
    simp [LC.dot, GE.lcNeg]

/-- **[R.15a.3.p3.s12]** The quark chain of the four graphs, along the fermion flow. -/
abbrev seChain (a : Bool) : List (Fin 12) := cond a [0, 2, 4, 7, 10] [1, 11, 8, 5, 3]

/-- **[R.15a.3.p3.s12]** The residue rules [GE.14r] of the four graphs. -/
abbrev seRules {nf : ℕ} (f : Fin nf) (left a : Bool) : Fin 12 → Option (LineRes (seG f left a)) :=
  struckRules (Γ := seG f left a) (cond left (cond a 7 11) (cond a 2 5) : Fin 12) (cond left (cond a 2 5) (cond a 7 11) : Fin 12)
    (cond a 4 8 : Fin 12) (cond a 6 9 : Fin 12)

set_option maxHeartbeats 1600000 in
/-- **[R.15a.3.p3.s13]** The chain with the metric gluon term, metric photon mode; the hard line `E[1..7]` is the full line. -/
theorem seG_chain_metric (f : Fin th.nf) (left a : Bool) (t : Term (seG f left a))
    (H : HardSplit (seG f left a)) (hx : H.extra = true) (η : ℝ) (d s : ℂ) (hins : ∀ h, t.ins h = 1)
    (hres : t.res = seRules f left a) :
    flatMatD H d (chainLineD t H η .metric (seChain a) [((6 : Fin 12), (s, .label, .label))]) =
        (cond a 1 (-1) * struckFac left (t.kin.charge f : ℂ) s
          (Model.SM.feynmanDenom left (sqD t H (cond a 4 8 : Fin 12)) η) * (2 - d) ^ 2) • DiracModel4.γ (cvec (t.propMom (cond a 6 9 : Fin 12) H.loops)) ∧
      pairHardLineD t H η .metric (seChain a) [((6 : Fin 12), (s, .label, .label))] =
        chainLineD t H η .metric (seChain a) [((6 : Fin 12), (s, .label, .label))] := by
  constructor
  · generalize hY : chainLineD t H η .metric (seChain a) [((6 : Fin 12), (s, .label, .label))] = Y
    cases left <;> cases a <;>
    · simp (config := {decide := true}) [chainLineD, chainElemsD, quarkLineD,
        vertexLineD, ctVertexLineD, hins, hres, seRules, seChain, struckRules, matLine, findField, List.finRange_succ,
        momLine, fmul, fone, fsmul, Canon.isCut, hList, List.find?, FieldKind.dual,
        Model.SM.lineRule, Model.SM.qqg, Model.SM.V_74, Model.SM.GC_11, Chain.sideConj, map_ofNat] at hY
      rw [← hY, flatMatD_nest_metric H hx]
      refine congrArg (· • _) ?_
      simp only [struckFac, Chain.sideConj_left, Chain.sideConj_right, Complex.star_def, Complex.conj_I, cond_true, cond_false]
      push_cast
      ring
  · cases left <;> cases a <;>
    simp (config := {decide := true}) [pairHardLineD, chainLineD, chainElemsD, quarkLineD,
      vertexLineD, ctVertexLineD, hins, hres, seRules, seChain, struckRules, matLine, findField, List.finRange_succ,
      momLine, fmul, fone, fsmul, Canon.isCut, hList, List.find?, FieldKind.dual,
      Model.SM.lineRule, Model.SM.qqg, Model.SM.V_74, Model.SM.GC_11, Chain.sideConj, map_ofNat]

set_option maxHeartbeats 1600000 in
/-- **[R.15a.3.p3.s13]** As above, momenta photon mode. -/
theorem seG_chain_momenta (f : Fin th.nf) (left a : Bool) (t : Term (seG f left a))
    (H : HardSplit (seG f left a)) (hx : H.extra = true) (η : ℝ) (d s : ℂ) (hins : ∀ h, t.ins h = 1)
    (hres : t.res = seRules f left a) :
    flatMatD H d (chainLineD t H η .momenta (seChain a) [((6 : Fin 12), (s, .label, .label))]) =
        (cond a 1 (-1) * struckFac left (t.kin.charge f : ℂ) s
          (Model.SM.feynmanDenom left (sqD t H (cond a 4 8 : Fin 12)) η) * (2 - d)) • (DiracModel4.γ (cvec t.kin.projectorP) *
          DiracModel4.γ (cvec (t.propMom (cond a 6 9 : Fin 12) H.loops)) * DiracModel4.γ (cvec t.kin.projectorP)) ∧
      pairHardLineD t H η .momenta (seChain a) [((6 : Fin 12), (s, .label, .label))] =
        chainLineD t H η .momenta (seChain a) [((6 : Fin 12), (s, .label, .label))] := by
  constructor
  · generalize hY : chainLineD t H η .momenta (seChain a) [((6 : Fin 12), (s, .label, .label))] = Y
    cases left <;> cases a <;>
    · simp (config := {decide := true}) [chainLineD, chainElemsD, quarkLineD,
        vertexLineD, ctVertexLineD, hins, hres, seRules, seChain, struckRules, matLine, findField, List.finRange_succ,
        momLine, fmul, fone, fsmul, Canon.isCut, hList, List.find?, FieldKind.dual,
        Model.SM.lineRule, Model.SM.qqg, Model.SM.V_74, Model.SM.GC_11, Chain.sideConj, map_ofNat] at hY
      rw [← hY, flatMatD_nest_momenta H hx]
      refine congrArg (· • _) ?_
      simp only [struckFac, Chain.sideConj_left, Chain.sideConj_right, Complex.star_def, Complex.conj_I, cond_true, cond_false]
      push_cast
      ring
  · cases left <;> cases a <;>
    simp (config := {decide := true}) [pairHardLineD, chainLineD, chainElemsD, quarkLineD,
      vertexLineD, ctVertexLineD, hins, hres, seRules, seChain, struckRules, matLine, findField, List.finRange_succ,
      momLine, fmul, fone, fsmul, Canon.isCut, hList, List.find?, FieldKind.dual,
      Model.SM.lineRule, Model.SM.qqg, Model.SM.V_74, Model.SM.GC_11, Chain.sideConj, map_ofNat]

/-- **[R.15a.3.p3.s15]** The coefficient of the gluon line in Feynman gauge. -/
noncomputable abbrev seGlue {f : Fin th.nf} {left a : Bool} (t : Term (seG f left a)) (H : HardSplit (seG f left a)) (η : ℝ) : ℂ :=
  Chain.sideConj left (-Complex.I) / Model.SM.feynmanDenom left (sqD t H (6 : Fin 12)) η

/-- **[R.15a.3.p3.s15]** The gluon `6`–`9` in Feynman gauge: one metric term and a gauge term with coefficient `0`. -/
theorem seG_gluonTermsD {f : Fin th.nf} {left a : Bool} (t : Term (seG f left a)) (H : HardSplit (seG f left a)) (η : ℝ)
    (hg : ∀ h, t.gnum h = .feynman) (hξ : t.kin.gaugeParam = 1) :
    ∃ e : GEnd, gluonTermsD t H η (6 : Fin 12) = [(seGlue t H η, .label, .label), (0, e, e)] := by
  have hc : Canon.isCut (seG f left a) (6 : Fin 12) = false := by cases left <;> rfl
  have hs : (seG f left a).side ((seG f left a).g.vtx (6 : Fin 12)) = left := rfl
  refine ⟨.lin (momLine t H (6 : Fin 12) (t.propMom (6 : Fin 12) H.loops)), ?_⟩
  simp only [gluonTermsD, hc, hg, hξ, hs, seGlue, Chain.sideConj]
  simp

/-- **[R.15a.3.p3.s15]** The scalar factor of the loop at the momenta along the quark line `7`. -/
noncomputable abbrev seDen {f : Fin th.nf} {left a : Bool} (t : Term (seG f left a)) (H : HardSplit (seG f left a)) (η : ℝ) : ℂ :=
  struckDen left ((t.kin.charge f : ℂ) ^ 2) (t.propMom (6 : Fin 12) H.loops) (t.propMom (4 : Fin 12) H.loops) η

/-- **[R.15a.3.p3.s15]** The chains with the Feynman gluon at `d = 4`, in the momenta of the lines `6` and `4`. -/
theorem seG_chain_four {f : Fin th.nf} {left a : Bool} (t : Term (seG f left a)) (H : HardSplit (seG f left a))
    (hx : H.extra = true) (hl : H.lsq = 0) (η : ℝ) (hins : ∀ h, t.ins h = 1) (hres : t.res = seRules f left a)
    (h8 : t.lsub (8 : Fin 12) = t.lsub (4 : Fin 12)) (h9 : t.lsub (9 : Fin 12) = t.lsub (6 : Fin 12)) :
    flatMatD H 4 (chainLineD t H η .metric (seChain a) [((6 : Fin 12), (seGlue t H η, .label, .label))]) =
        (-2 * seDen t H η) • DiracModel4.γ (cvec (t.propMom (6 : Fin 12) H.loops)) ∧
      flatMatD H 4 (chainLineD t H η .momenta (seChain a) [((6 : Fin 12), (seGlue t H η, .label, .label))]) =
        seDen t H η • (DiracModel4.γ (cvec t.kin.projectorP) * DiracModel4.γ (cvec (t.propMom (6 : Fin 12) H.loops)) *
          DiracModel4.γ (cvec t.kin.projectorP)) := by
  rw [(seG_chain_metric f left a t H hx η 4 _ hins hres).1, (seG_chain_momenta f left a t H hx η 4 _ hins hres).1, seDen,
    ← struckFac_eq left (t.kin.charge f : ℂ) t H hl η (6 : Fin 12) (4 : Fin 12)]
  obtain ⟨e9, -⟩ := slash_pair t H hl (h := (6 : Fin 12)) (h' := (9 : Fin 12)) rfl h9
  obtain ⟨-, e8⟩ := slash_pair t H hl (h := (4 : Fin 12)) (h' := (8 : Fin 12)) rfl h8
  cases a
  · simp only [cond_false, e9, e8, mul_neg, neg_mul]
    constructor <;> module
  · simp only [cond_true]
    constructor <;> module

/-- **[R.15a.3.p3.s16] What the expansion of the pre-integrand reads of a graph:** one chain `hs` from `k₀` to `z = pair k₁` with
the gluon line `ρ`, the target `T` with the legs `h0`, `h1`, and the prefactor of [GE.E26]. -/
structure StruckChain {nf : ℕ} (Γ : CutGraph nf) (T : Fin Γ.g.nV) (ρ h0 h1 k0 k1 z : Fin Γ.g.nH) (hs : List (Fin Γ.g.nH)) : Prop where
  line : OneGluonLine Γ ρ
  pref : 1 / ((Nat.factorial Γ.g.nV : ℂ) * (Nat.factorial Γ.g.nH : ℂ)) * (1 / (4 * Real.pi : ℂ)) *
    (-1 : ℂ) ^ closedFermionLoops (Γ := Γ) = struckPref
  chain : ∀ t : Term Γ, t.pairProj = [] → t.kin.pdf = none → openChain t = some hs
  tgt : (List.finRange Γ.g.nV).find? (fun v => Γ.g.kind v == .target) = some T
  head : hs.head? = some k0
  last : hs.getLast? = some z
  pz : Γ.g.pair z = k1
  onT : pairOnTargets hs [.quark h0 h1] = true
  flow : pairFlow (Γ := Γ) (.quark h0 h1) = .quark k0 k1
  ne : z ≠ Γ.g.pair k0 ∧ k1 ≠ z ∧ k1 ≠ Γ.g.pair k0 ∧ k0 ≠ z ∧ k0 ≠ Γ.g.pair k0

section
variable {Γ : CutGraph th.nf} {T : Fin Γ.g.nV} {ρ h0 h1 k0 k1 z : Fin Γ.g.nH} {hs : List (Fin Γ.g.nH)}

/-- **[R.15a.3.p3.s16]** The photon split of the two chains is the Born chain. -/
theorem struckBorn_split (ab : ℂ × ℂ) (D : ℂ) (P X : Matrix (Fin 4) (Fin 4) ℂ) :
    (-ab.1) • ((-2 * D) • X) + ab.2 • (D • (P * X * P)) = D • struckBorn ab P X := by
  rw [struckBorn_apply]
  module

/-- **[R.15a.3.p3.s16] The pre-integrand of `t'`** (no pair projection) at `d = 4`: the Born chain of the gluon momentum. -/
theorem StruckChain.pre_none (E : StruckChain Γ T ρ h0 h1 k0 k1 z hs) {t : Term Γ} (hp : t.pairProj = [])
    (hpdf : t.kin.pdf = none) {H : HardSplit Γ} {η : ℝ} {s D : ℂ} {e : GEnd} {X : Matrix (Fin 4) (Fin 4) ℂ}
    (hg : gluonTermsD t.factorTerm H η ρ = [(s, .label, .label), (0, e, e)])
    (c : flatMatD H 4 (chainLineD t.factorTerm H η .metric hs [(ρ, (s, .label, .label))]) = (-2 * D) • X ∧
      flatMatD H 4 (chainLineD t.factorTerm H η .momenta hs [(ρ, (s, .label, .label))]) =
        D • (DiracModel4.γ (cvec t.factorTerm.kin.projectorP) * X * DiracModel4.γ (cvec t.factorTerm.kin.projectorP))) :
    preIntegrandD t H η 4 = struckPref * ∑ σ ∈ Finset.univ.filter (fun σ : Assign Γ => tgtSpinOnly σ),
      colorFactorD t.factorTerm σ * targetFactor t σ H.loops T *
        (D • struckBorn (photonSplit 4 t.factorTerm.kin.projectorP t.factorTerm.kin.q t.factorTerm.kin.Q t.factorTerm.kin.i)
          (DiracModel4.γ (cvec t.factorTerm.kin.projectorP)) X)
          (spin4 (Γ.g.field k1) (σ k1).1) (spin4 (Γ.g.field k0) (σ k0).1) := by
  have hM : ∀ pm μT, chainMatTD t.factorTerm H η 4 pm hs μT =
      flatMatD H 4 (chainLineD t.factorTerm H η pm hs [(ρ, (s, .label, .label))]) := by
    intro pm μT
    unfold chainMatTD
    rw [E.line.inner, E.line.tgt]
    simp only [List.map_cons, List.map_nil, hg, List.sections, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [show ∀ x, chainLineD t.factorTerm H η pm hs [(ρ, ((0 : ℂ), x))] =
      fsmul 0 ((chainElemsD t.factorTerm H η pm hs [(ρ, ((0 : ℂ), x))]).foldr fmul fone) from
        fun x => by simp [chainLineD]]
    exact flatMatD_append_fsmul_zero H 4 _ _
  unfold preIntegrandD
  rw [E.chain t hp hpdf, E.tgt, ite_eq_right (by simp [hpdf]), ← E.pref]
  simp only [E.head, E.last, hM, c.1, c.2, struckBorn_split]
  rw [E.pz]

/-- **[R.15a.3.p3.s17] The pre-integrand of `T_{T} t'`** (projection on the target lines) at `d = 4`: the matrix of
[R.15a.3.p3.s16] in the trace with `γ⁻/2`, times `γ⁺/2` at the target. -/
theorem StruckChain.pre_target (E : StruckChain Γ T ρ h0 h1 k0 k1 z hs) {t : Term Γ} (hp : t.pairProj = [.quark h0 h1])
    (hpdf : t.kin.pdf = none) {H : HardSplit Γ} {η : ℝ} {s D : ℂ} {e : GEnd} {X : Matrix (Fin 4) (Fin 4) ℂ}
    (hg : gluonTermsD t.factorTerm H η ρ = [(s, .label, .label), (0, e, e)])
    (c : flatMatD H 4 (chainLineD t.factorTerm H η .metric hs [(ρ, (s, .label, .label))]) = (-2 * D) • X ∧
      flatMatD H 4 (chainLineD t.factorTerm H η .momenta hs [(ρ, (s, .label, .label))]) =
        D • (DiracModel4.γ (cvec t.factorTerm.kin.projectorP) * X * DiracModel4.γ (cvec t.factorTerm.kin.projectorP)))
    (c' : ∀ pm, pairHardLineD t.factorTerm H η pm hs [(ρ, (s, .label, .label))] =
      chainLineD t.factorTerm H η pm hs [(ρ, (s, .label, .label))])
    (hout : quarkLineMat t H.loops η z * ((1 / 2 : ℂ) • D4.γ (cvec ⟨0, 1, 0⟩)) * quarkLineMat t H.loops η k0 =
      (1 / 2 : ℂ) • D4.γ (cvec ⟨0, 1, 0⟩)) :
    preIntegrandD t H η 4 = struckPref * ∑ σ ∈ Finset.univ.filter (fun σ : Assign Γ => tgtSpinOnly σ),
      colorFactorD t.factorTerm σ * targetFactor t σ H.loops T *
        ((D * Matrix.trace (struckBorn (photonSplit 4 t.factorTerm.kin.projectorP t.factorTerm.kin.q t.factorTerm.kin.Q
            t.factorTerm.kin.i) (DiracModel4.γ (cvec t.factorTerm.kin.projectorP)) X *
              ((1 / 2 : ℂ) • D4.γ (cvec ⟨1, 0, 0⟩)))) • ((1 / 2 : ℂ) • D4.γ (cvec ⟨0, 1, 0⟩)))
          (spin4 (Γ.g.field k1) (σ k1).1) (spin4 (Γ.g.field k0) (σ k0).1) := by
  have hM : ∀ pm μT, pairHardMatD t.factorTerm H η 4 pm hs μT =
      flatMatD H 4 (chainLineD t.factorTerm H η pm hs [(ρ, (s, .label, .label))]) := by
    intro pm μT
    unfold pairHardMatD
    rw [E.line.inner, E.line.tgt]
    simp only [List.map_cons, List.map_nil, hg, List.sections, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [show ∀ x, pairHardLineD t.factorTerm H η pm hs [(ρ, ((0 : ℂ), x))] =
      fsmul 0 ((((chainElemsD t.factorTerm H η pm hs [(ρ, ((0 : ℂ), x))]).drop 1).dropLast).foldr fmul fone) from
        fun x => by simp [pairHardLineD], c']
    exact flatMatD_append_fsmul_zero H 4 _ _
  have hc : openChain { t with pairProj := [] } = some hs := E.chain _ rfl hpdf
  have hpc : pairChain t = some hs := by
    simp only [pairChain, hp, hc, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, E.onT, Bool.true_or]
  have p1 : Γ.g.pair k1 = z := by rw [← E.pz, Γ.g.pair_invol]
  obtain ⟨n1, n2, n3, n4, n5⟩ := E.ne
  have hS : ∀ (μT : Fin Γ.g.nH → Fin 4) (M : Matrix (Fin 4) (Fin 4) ℂ),
      ∑ u : Fin 4, ∑ v : Fin 4, M u v * pairSpinFactor t H.loops η
        (Function.update (Function.update μT z u) (Γ.g.pair k0) v) (.quark k0 k1) =
      Matrix.trace (M * ((1 / 2 : ℂ) • D4.γ (cvec ⟨1, 0, 0⟩))) *
        ((1 / 2 : ℂ) • D4.γ (cvec ⟨0, 1, 0⟩)) (μT k1) (μT k0) := fun μT M => by
    have h := sum_pairSpinFactor_update t H.loops η μT M k0 k1 (by rwa [p1]) (by rwa [p1]) n3 (by rwa [p1]) n5
    rw [p1, hout] at h
    exact h
  rw [preIntegrandD_eq_PPD t hpdf (by simp [hp]),
    preIntegrandPPD_of_pairOnTargets _ _ _ hpc E.tgt (hp ▸ E.onT) H η 4, ← E.pref]
  unfold preIntegrandPPT
  rw [hp]
  simp only [E.head, E.last, E.flow, hS, hM, c.1, c.2, struckBorn_split, Matrix.smul_mul D, Matrix.trace_smul D,
    Matrix.smul_apply (D * _), smul_eq_mul]

end

/-- **[R.15a.3.p3.s16]** The four graphs have this form. -/
theorem seG_struckChain {nf : ℕ} (f : Fin nf) (left a : Bool) :
    StruckChain (seG f left a) (0 : Fin 5) (6 : Fin 12) (0 : Fin 12) (1 : Fin 12) (cond a 0 1 : Fin 12) (cond a 1 0 : Fin 12)
      (cond a 10 3 : Fin 12) (seChain a) where
  line := (seG_chain f left a).line
  pref := by
    rw [closedFermionLoops_of_uncut (a := !a) (by cases left <;> cases a <;> rfl)
      (seG_struckGraph f left a).uncutFermionLoops_eq_zero, pow_zero, mul_one, struckPref]
  chain t hp hpdf := by
    cases a <;> simp (config := {decide := true}) [seChain, openChain, hList, walkQuark, nextQuark,
      findField, List.finRange_succ, List.find?, List.filter, hp, hpdf, FieldKind.dual]
  tgt := by simp (config := {decide := true}) [List.finRange_succ]
  head := by cases a <;> rfl
  last := by cases a <;> rfl
  pz := by cases a <;> rfl
  onT := by cases a <;> rfl
  flow := by cases a <;> rfl
  ne := by cases a <;> simp

end DISFact
