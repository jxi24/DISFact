import DISFact.Assembly.UVStruckForm

/-!
# [R.15a.3.p3.s54]–[R.15a.3.p3.s58] The loop input of the four virtual cuts of the struck line (B95)

`StruckInput` [R.15a.3.p3.s27] with `c = −16 π³ Q_f²` and `B`, `B₀` the integrands of the Born handbag and of its `T₀`
term [R.15a.3.p3.s52], for the loop on either side of the cut and both flows.
-/

namespace DISFact

open CtGraphs MeasureTheory Filter
open scoped Topology

variable {th : QCDTheory}

/-- **[R.15a.3.p3.s54]** The prefactor of [GE.E26] on `selfEnergyCutLeft`. -/
theorem struckLeftPref_eq (f : Fin th.nf) : struckLeftPref f = struckPref := by
  have h : GE.closedFermionLoops (Γ := selfEnergyCutLeft f) = 0 :=
    GE.closedFermionLoops_eq_zero_of_acyclic fun h => by
      fin_cases h <;> simp (config := {decide := true})
        [GE.walkQuark, GE.nextQuark, GE.findField, GE.hList, List.finRange_succ, List.filter]
  rw [struckLeftPref, h, pow_zero, mul_one, struckPref]

/-- **[R.15a.3.p3.s54]** The scalar factor of [R.15a.3.p3.s15] is [R.15a.3.p3.s40]. -/
theorem struckLeftFactor_eq (f : Fin th.nf) (t : GE.Term (selfEnergyCutLeft f)) (H : GE.HardSplit (selfEnergyCutLeft f))
    (hl : H.lsq = 0) (η : ℝ) :
    -2 * struckLeftFactor f t H η (-Complex.I / Model.SM.feynmanDenom true (GE.sqD t H 6) η) =
      struckDen true ((t.kin.charge f : ℂ) ^ 2) (t.propMom 6 H.loops) (t.propMom 4 H.loops) η := by
  rw [← struckFac_eq true (t.kin.charge f : ℂ) t H hl η 6 4, struckLeftFactor, struckFac]
  simp only [Chain.sideConj_left]

/-- **[R.15a.3.p3.s55]** Conservation on `selfEnergyCutLeft`, with the cut line `7` as reference. -/
theorem struckLeft_coeffs {nf : ℕ} (f : Fin nf) (R : GE.MomentumRouting (selfEnergyCutLeft f)) :
    ((∀ j, R.loopCoeff 7 j = R.loopCoeff 4 j + R.loopCoeff 6 j) ∧ R.qCoeff 7 = R.qCoeff 4 + R.qCoeff 6) ∧
    ((∀ j, R.loopCoeff 0 j = R.loopCoeff 7 j) ∧ (∀ j, R.loopCoeff 1 j = -R.loopCoeff 7 j) ∧
      R.qCoeff 0 = R.qCoeff 7 + -1 ∧ R.qCoeff 1 = -(R.qCoeff 7 + -1)) ∧
    (∀ j, R.loopCoeff 3 j = -R.loopCoeff 7 j) ∧ (∀ j, R.loopCoeff 10 j = R.loopCoeff 7 j) ∧
    (∀ j, R.loopCoeff 2 j = R.loopCoeff 7 j) ∧ (∀ j, R.loopCoeff 6 j = R.loopCoeff 6 j) := by
  have S := selfEnergyCutLeft_struckGraph f
  obtain ⟨h1, h2, h3, h4⟩ := S.coeffs R
  obtain ⟨l1, l2⟩ := S.leg_coeffs R
  have p0 : ∀ j, R.loopCoeff 3 j = -R.loopCoeff 0 j := fun j => congrFun (R.pair_loop 0) j
  have p1 : ∀ j, R.loopCoeff 10 j = -R.loopCoeff 1 j := fun j => congrFun (R.pair_loop 1) j
  have p2 : ∀ j, R.loopCoeff 5 j = -R.loopCoeff 2 j := fun j => congrFun (R.pair_loop 2) j
  have p4 : ∀ j, R.loopCoeff 8 j = -R.loopCoeff 4 j := fun j => congrFun (R.pair_loop 4) j
  have p6 : ∀ j, R.loopCoeff 9 j = -R.loopCoeff 6 j := fun j => congrFun (R.pair_loop 6) j
  have p7 : ∀ j, R.loopCoeff 11 j = -R.loopCoeff 7 j := fun j => congrFun (R.pair_loop 7) j
  have q0 : R.qCoeff 3 = -R.qCoeff 0 := R.pair_q 0
  have q1 : R.qCoeff 10 = -R.qCoeff 1 := R.pair_q 1
  have q2 : R.qCoeff 5 = -R.qCoeff 2 := R.pair_q 2
  have q4 : R.qCoeff 8 = -R.qCoeff 4 := R.pair_q 4
  have q6 : R.qCoeff 9 = -R.qCoeff 6 := R.pair_q 6
  have q7 : R.qCoeff 11 = -R.qCoeff 7 := R.pair_q 7
  have c1 := R.cons_q 1
  have c2 := R.cons_q 2
  simp [FGraph.halfEdgesAt, Finset.sum_filter, Fin.sum_univ_succ, GE.qSource] at c1 c2
  have l1' := fun j => congrFun l1 j
  have l2' := fun j => congrFun l2 j
  refine ⟨⟨fun j => ?_, by omega⟩, ⟨fun j => ?_, fun j => ?_, by omega, by omega⟩, fun j => ?_, fun j => ?_, fun j => ?_,
    fun j => ?_⟩ <;>
  · have := h1 j; have := h3 j; have := l1' j; have := l2' j; have := p0 j; have := p1 j; have := p2 j; have := p4 j
    have := p6 j; have := p7 j
    omega

/-- **[R.15a.3.p3.s55]** The lines and target legs of `selfEnergyCutLeft` in the form of [R.15a.3.p3.s39], [R.15a.3.p3.s53]. -/
theorem struckLeft_lines (f : Fin th.nf) (t : GE.Term (selfEnergyCutLeft f)) {o u : Fin (selfEnergyCutLeft f).g.loops}
    (B : GE.StruckBasis t.route (2 : Fin 12) (6 : Fin 12) u o) (hq : t.route.qCoeff (7 : Fin 12) = 1) :
    StruckLines t.route (7 : Fin 12) (4 : Fin 12) (6 : Fin 12) u o ∧
      StruckTgt t.route (7 : Fin 12) (0 : Fin 12) (1 : Fin 12) ∧ GE.OneCut t (7 : Fin 12) o u := by
  obtain ⟨⟨a1, a2⟩, ⟨b1, b2, b3, b4⟩, -, -, ha, hg⟩ := struckLeft_coeffs f t.route
  have gg := B.gg
  have gt := B.gt
  have ag := B.ag
  have at' := B.at'
  rw [hg] at gg gt
  rw [ha] at ag at'
  rw [hq] at b3 b4
  have cu : t.route.loopCoeff (7 : Fin 12) u = 0 := by omega
  have co : t.route.loopCoeff (7 : Fin 12) o = 1 ∨ t.route.loopCoeff (7 : Fin 12) o = -1 := by omega
  refine ⟨⟨B.two, B.ne, by omega, by omega, a1, a2⟩, ⟨b1, b2, hq, b3, b4⟩, ?_⟩
  exact
  { reps := (selfEnergyCutLeft_struckGraph f).cutReps_left rfl rfl rfl rfl
    ne := B.ne.symm
    all := fun j => (B.two j).symm
    co := co
    cu := cu
    eik := (selfEnergyCutLeft_struckGraph f).eikCoord t.route
    tgt := B.tgtLoop (selfEnergyCutLeft_struckGraph f) }

/-- **[R.15a.3.p3.s55]** The residue term [GE.14r] of any term on `selfEnergyCutLeft`. -/
theorem struckLeft_struckSE' (f : Fin th.nf) (t : GE.Term (selfEnergyCutLeft f)) {o u : Fin (selfEnergyCutLeft f).g.loops}
    (B : GE.StruckBasis t.route (2 : Fin 12) (6 : Fin 12) u o) :
    GE.struckSE t = some (t.withRes (GE.struckRules (7 : Fin 12) (2 : Fin 12) (4 : Fin 12) (6 : Fin 12))) := by
  have S := selfEnergyCutLeft_struckGraph f
  obtain ⟨h1, h2, h3, h4⟩ := S.coeffs t.route
  refine GE.struckSE_struck S t rfl (.inl ⟨rfl, rfl⟩) rfl rfl rfl h4.symm (funext fun j => (h3 j).symm) fun h => ?_
  have e1 := h1 u
  have e2 := h3 u
  have e3 := congrFun h u
  have e4 := B.ag
  rcases B.gg with e | e <;> omega

/-- **[R.15a.3.p3.s55]** The hard-part substitution of `T_{0}` on `selfEnergyCutLeft` is the target substitution [P5.V.d2]. -/
theorem struckLeft_hardSub' (f : Fin th.nf) {R : GE.MomentumRouting (selfEnergyCutLeft f)} {o u : Fin (selfEnergyCutLeft f).g.loops}
    (two : ∀ j, j = u ∨ j = o) (cu : R.loopCoeff (7 : Fin 12) u = 0)
    (co : R.loopCoeff (7 : Fin 12) o = 1 ∨ R.loopCoeff (7 : Fin 12) o = -1) :
    (hardSub R {(0 : Fin 5)}).comp (GE.MomSub.id _) = GE.tgtSub o := by
  obtain ⟨-, -, h3, h10, -, -⟩ := struckLeft_coeffs f R
  have hin : ∀ j, j ∈ inflowLoops R {(0 : Fin 5)} ↔ j = o := by
    intro j
    constructor
    · intro hj
      simp only [inflowLoops, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      obtain ⟨h, ha, hc⟩ := hj
      refine (two j).resolve_left fun hju => hc ?_
      have : h = 3 ∨ h = 10 := by
        revert ha
        simp only [hardAttach, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        fin_cases h <;> simp
      rcases this with rfl | rfl
      · rw [h3, hju, cu, neg_zero]
      · rw [h10, hju, cu]
    · rintro rfl
      simp only [inflowLoops, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨10, ?_, ?_⟩
      · simp only [hardAttach, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨by change (2 : Fin 5) ≠ 0; decide, rfl⟩
      · rw [h10]; rcases co with h | h <;> rw [h] <;> decide
  funext j k
  have hj := hin j
  simp only [GE.MomSub.comp, hardSub, GE.MomSub.id, GE.tgtSub, hj]
  by_cases h : j = k
  · subst h
    rw [Finset.sum_eq_single j (by intro m _ hm; simp [hm]) (by simp),
      Finset.sum_eq_single j (by intro m _ hm; simp [hm]) (by simp),
      Finset.sum_eq_single j (by intro m _ hm; simp [hm]) (by simp)]
    simp
  · simp only [h, ite_false]
    congr 1 <;> refine Finset.sum_eq_zero fun m _ => ?_ <;> by_cases h1 : j = m
    all_goals first
      | (subst h1; simp [h]; done)
      | (simp [h1]; done)

/-- **[R.15a.3.p3.s55]** The pre-integrand of the residue term on `selfEnergyCutLeft`, labels summed. -/
theorem struckLeft_pre_exact (f : Fin th.nf) (t : GE.Term (selfEnergyCutLeft f)) (hp : t.pairProj = []) (hpdf : t.kin.pdf = none)
    (hft : t.factorTerm = t) (hins : ∀ h, t.ins h = 1) (hres : t.res = GE.struckRules (7 : Fin 12) (2 : Fin 12) (4 : Fin 12) (6 : Fin 12))
    (hg : ∀ h, t.gnum h = .feynman) (hξ : t.kin.gaugeParam = 1) (hb : t.blobMap = none)
    (hl : ∀ h h' : Fin 12, t.lsub h = t.lsub h') (H : GE.HardSplit (selfEnergyCutLeft f)) (η : ℝ) (m : LC) (hx : H.extra = true)
    (hl0 : H.lsq = 0) (m0 : t.vertexMom 0 H.loops = m) (m1 : t.vertexMom 1 H.loops = GE.lcNeg m) :
    GE.preIntegrandD t H η 4 =
      struckDen true ((t.kin.charge f : ℂ) ^ 2) (t.propMom 6 H.loops) (t.propMom 4 H.loops) η *
        struckFun true t.kin f m (DiracModel4.γ (GE.cvec (t.propMom 6 H.loops))) := by
  have hξ' : t.factorTerm.kin.gaugeParam = 1 := hξ
  have hs := sQ_sum_amp f true t t.factorTerm hb H.loops m m0 m1
    (struckDen true ((t.kin.charge f : ℂ) ^ 2) (t.factorTerm.propMom 6 H.loops) (t.factorTerm.propMom 4 H.loops) η •
      struckBornK t.factorTerm.kin (DiracModel4.γ (GE.cvec (t.factorTerm.propMom 6 H.loops))))
  have key := ((struckLeft_preIntegrandD_none f t hp hpdf H hx η _ _ _ hins hres
    (struckLeft_gluonTermsD f t.factorTerm H η (hg 6) (hg 9) hξ').choose_spec).trans (by
      rw [struckLeftFactor_eq f t.factorTerm H hl0 η, struckLeftPref_eq f]; rfl)).trans (congrArg (struckPref * ·) hs)
  refine key.trans ?_
  have hk : t.factorTerm.kin = t.kin := congrArg GE.Term.kin hft
  have h6 : t.factorTerm.propMom 6 H.loops = t.propMom 6 H.loops := congrArg (fun z => GE.Term.propMom z 6 H.loops) hft
  have h4 : t.factorTerm.propMom 4 H.loops = t.propMom 4 H.loops := congrArg (fun z => GE.Term.propMom z 4 H.loops) hft
  rw [h6, h4, hk]
  refine (congrArg (fun z => struckPref * (FR.CF * z)) (ampFun_smul true t.kin f m _ _)).trans ?_
  rw [struckFun_apply]
  ring

/-- **[R.15a.3.p3.s55]** The same for the region term. -/
theorem struckLeft_pre_hard (f : Fin th.nf) (t : GE.Term (selfEnergyCutLeft f)) (hp : t.pairProj = [.quark 0 1]) (hpdf : t.kin.pdf = none)
    (hins : ∀ h, t.ins h = 1) (hres : t.res = GE.struckRules (7 : Fin 12) (2 : Fin 12) (4 : Fin 12) (6 : Fin 12)) (hg : ∀ h, t.gnum h = .feynman)
    (hξ : t.kin.gaugeParam = 1) (hb : t.blobMap = none) (h84 : t.lsub 8 = t.lsub 4) (h96 : t.lsub 9 = t.lsub 6)
    (H : GE.HardSplit (selfEnergyCutLeft f)) (η : ℝ) (m : LC) (hx : H.extra = true)
    (hl0 : H.lsq = 0) (m0 : t.vertexMom 0 H.loops = m) (m1 : t.vertexMom 1 H.loops = GE.lcNeg m) :
    GE.preIntegrandD t H η 4 =
      struckDen true ((t.kin.charge f : ℂ) ^ 2) (t.factorTerm.propMom 6 H.loops) (t.factorTerm.propMom 4 H.loops) η *
        struckFunHard true t.kin t.factorTerm.kin f m (DiracModel4.γ (GE.cvec (t.factorTerm.propMom 6 H.loops))) := by
  have hξ' : t.factorTerm.kin.gaugeParam = 1 := hξ
  have hs := sQ_sum_amp f true t t.factorTerm hb H.loops m m0 m1
    ((struckDen true ((t.kin.charge f : ℂ) ^ 2) (t.factorTerm.propMom 6 H.loops) (t.factorTerm.propMom 4 H.loops) η *
      Matrix.trace (struckBornK t.factorTerm.kin (DiracModel4.γ (GE.cvec (t.factorTerm.propMom 6 H.loops))) *
        ((1 / 2 : ℂ) • GE.D4.γ (GE.cvec ⟨1, 0, 0⟩)))) • ((1 / 2 : ℂ) • GE.D4.γ (GE.cvec ⟨0, 1, 0⟩)))
  have key := ((struckLeft_preIntegrandD_target f t hp hpdf H hx η _ _ _ hins hres
    (struckLeft_gluonTermsD f t.factorTerm H η (hg 6) (hg 9) hξ').choose_spec).trans (by
      rw [struckLeftFactor_eq f t.factorTerm H hl0 η, struckLeftPref_eq f]; rfl)).trans (congrArg (struckPref * ·) hs)
  refine key.trans ?_
  refine (congrArg (fun z => struckPref * (FR.CF * z)) (ampFun_smul true t.kin f m _ _)).trans ?_
  rw [struckFunHard_apply, projTr_eq_trace]
  ring

/-- **[R.15a.3.p3.s55] The input [R.15a.3.p3.s27] on `selfEnergyCutLeft` in Born form**, for the term [GE.19] and `T_{0}` of it:
`c = −16 π³ Q_f²`, for any routing with the gluon as chord and photon coefficient `1` on the cut line. -/
theorem struckLeft_input (hξ : th.gaugeParam = 1) (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf) (f : Fin th.nf)
    (i : StructFn) (x Q μr : ℝ) {R : GE.MomentumRouting (selfEnergyCutLeft f)} {o u : Fin (selfEnergyCutLeft f).g.loops}
    (B : GE.StruckBasis R (2 : Fin 12) (6 : Fin 12) u o) (hq : R.qCoeff (7 : Fin 12) = 1)
    (lu : List (GE.UVSub (selfEnergyCutLeft f))) {b : GE.Term (selfEnergyCutLeft f)}
    (hb : b = { GE.Term.base (GE.disKin th ct T i x Q μr) R with uvSub := lu }) :
    StruckInput b (GE.pairRegionTerm (Γ := selfEnergyCutLeft f) (.quark 0 1) {(0 : Fin 5)} b) u
      (-(16 * (Real.pi : ℂ) ^ 3 * ((GE.disKin th ct T i x Q μr).charge f : ℂ) ^ 2))
      (fun z => struckTree true (GE.disKin th ct T i x Q μr) f (R.loopCoeff (7 : Fin 12) o) (z ⟨o, B.ne.symm⟩))
      (fun z => struckTreeHard true T (factorKin (GE.disKin th ct T i x Q μr)) f (R.loopCoeff (7 : Fin 12) o)
        (z ⟨o, B.ne.symm⟩)) := by
  have hR : b.route = R := by rw [hb]; rfl
  have hk : b.kin = GE.disKin th ct T i x Q μr := by rw [hb]; rfl
  have hp : b.pairProj = [] := by rw [hb]; rfl
  have hins : ∀ h, b.ins h = 1 := by rw [hb]; exact fun _ => rfl
  have hg : ∀ h, b.gnum h = .feynman := by rw [hb]; exact fun _ => rfl
  have hv : ∀ v, b.vsub v = GE.MomSub.id _ := by rw [hb]; exact fun _ => rfl
  have hl : ∀ h, b.lsub h = GE.MomSub.id _ := by rw [hb]; exact fun _ => rfl
  have hh : b.hardPlus = none := by rw [hb]; rfl
  have hbm : b.blobMap = none := by rw [hb]; rfl
  have hft : b.factorTerm = b := by rw [hb]; rfl
  have hξ' : b.kin.gaugeParam = 1 := by rw [hk]; exact hξ
  have hpdf : b.kin.pdf = none := by rw [hk]; rfl
  have hT : b.kin.T = T := by rw [hk]; rfl
  have hL : (selfEnergyCutLeft f).g.loops = 2 := by simp [FGraph.loops]
  clear hb
  subst hR
  rw [← hk]
  have hne : o ≠ u := B.ne.symm
  set ρ := GE.struckRules (Γ := selfEnergyCutLeft f) (7 : Fin 12) (2 : Fin 12) (4 : Fin 12) (6 : Fin 12) with hρ
  set b₀ := GE.pairRegionTerm (Γ := selfEnergyCutLeft f) (.quark 0 1) {(0 : Fin 5)} b with hb₀
  obtain ⟨S, E, C⟩ := struckLeft_lines f b B hq
  have hs := struckLeft_hardSub' f B.two C.cu C.co
  have hL0 : ∀ h : Fin 12, (selfEnergyCutLeft f).g.vtx h ∉ ({(0 : Fin 5)} : Finset (Fin 5)) ∧
      (selfEnergyCutLeft f).g.vtx ((selfEnergyCutLeft f).g.pair h) ∉ ({(0 : Fin 5)} : Finset (Fin 5)) → b₀.lsub h = GE.tgtSub o := fun h hh => by
    change (if (selfEnergyCutLeft f).g.vtx h ∉ ({(0 : Fin 5)} : Finset (Fin 5)) ∧
      (selfEnergyCutLeft f).g.vtx ((selfEnergyCutLeft f).g.pair h) ∉ ({(0 : Fin 5)} : Finset (Fin 5)) then
      (hardSub b.route {(0 : Fin 5)}).comp (b.lsub h) else b.lsub h) = _
    rw [if_pos hh, hl, hs]
  have v0 : b₀.vsub 0 = GE.MomSub.id _ := by
    change (if (0 : Fin 5) ∈ ({(0 : Fin 5)} : Finset (Fin 5)) then b.vsub 0 else
      (hardSub b.route {(0 : Fin 5)}).comp (b.vsub 0)) = _
    rw [if_pos (Finset.mem_singleton_self _), hv]
  have hp₀ : b₀.pairProj = [.quark 0 1] := by
    change (if b.pairProj.isEmpty then [GE.PairProj.quark 0 1] else b.pairProj) = _
    rw [hp]; rfl
  have hg₀ : ∀ h, b₀.gnum h = .feynman := fun h => by
    simp only [hb₀, GE.pairRegionTerm, onShellHard, addPair, kGluonsExcept, momProj]
    split_ifs with hh
    · exfalso
      obtain ⟨h1, h2, -⟩ := hh
      revert h1 h2
      simp only [hardAttach, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      fin_cases h <;> simp [selfEnergyCutLeft, FieldKind.dual]
    · exact hg h
  have hlin := struckLeft_lines f (b₀.withRes ρ) B hq
  refine ⟨⟨_, struckLeft_struckSE' f b B, ae_of_all _ fun z => ?_⟩, ⟨_, struckLeft_struckSE' f b₀ B, ae_of_all _ fun z => ?_⟩⟩
  · refine (integral_congr_ae (ae_of_all _ fun l => congrArg (fun ℓ => uvLogCoeff (GE.uvBarInput _ u ℓ 0))
      (withHard_eq_update u z l 0))).trans ?_
    have h := struck_exact_form true true (t := b.withRes ρ) (f := f) S (struckLeft_lines f (b.withRes ρ) B hq).2.2 E hL
      (hv _) (hv _) hh (hl _) (hl _) (hl _)
      (struckLeft_pre_exact f (b.withRes ρ) hp hpdf (congrArg (fun y => GE.Term.withRes y ρ) hft) hins rfl hg hξ' hbm
        fun h h' => (hl h).trans (hl h').symm) (GE.withHard u z 0 0) 0
    rw [withHard_other hne] at h
    exact h
  · refine (integral_congr_ae (ae_of_all _ fun l => congrArg (fun ℓ => uvLogCoeff (GE.uvBarInput _ u ℓ 0))
      (withHard_eq_update u z l 0))).trans ?_
    have h := struck_target_form true true (t := b₀.withRes ρ) (f := f) hlin.1 hlin.2.2 hlin.2.1 hL v0 v0
      (C.region_hardPlus (.quark 0 1) {(0 : Fin 5)}) (hL0 7 (by simp)) (hL0 4 (by simp)) (hL0 6 (by simp))
      (K := factorKin b.kin) rfl
      (struckLeft_pre_hard f (b₀.withRes ρ) hp₀ hpdf hins rfl hg₀ hξ' hbm ((hL0 8 (by simp)).trans (hL0 4 (by simp)).symm)
        ((hL0 9 (by simp)).trans (hL0 6 (by simp)).symm)) (GE.withHard u z 0 0) 0
    rw [withHard_other hne, show (b₀.withRes ρ).kin.T = T from hT] at h
    exact h

/-- **[R.15a.3.p3.s56]** Conservation on `selfEnergyCutRight`, with the cut line `2` as reference. -/
theorem struckRight_coeffs {nf : ℕ} (f : Fin nf) (R : GE.MomentumRouting (selfEnergyCutRight f)) :
    ((∀ j, R.loopCoeff 2 j = R.loopCoeff 4 j + R.loopCoeff 6 j) ∧ R.qCoeff 2 = R.qCoeff 4 + R.qCoeff 6) ∧
    ((∀ j, R.loopCoeff 0 j = R.loopCoeff 2 j) ∧ (∀ j, R.loopCoeff 1 j = -R.loopCoeff 2 j) ∧
      R.qCoeff 0 = R.qCoeff 2 + -1 ∧ R.qCoeff 1 = -(R.qCoeff 2 + -1)) ∧
    (∀ j, R.loopCoeff 3 j = -R.loopCoeff 2 j) ∧ (∀ j, R.loopCoeff 10 j = R.loopCoeff 2 j) ∧
    (∀ j, R.loopCoeff 2 j = R.loopCoeff 2 j) ∧ (∀ j, R.loopCoeff 6 j = R.loopCoeff 6 j) := by
  have S := selfEnergyCutRight_struckGraph f
  obtain ⟨h1, h2, h3, h4⟩ := S.coeffs R
  obtain ⟨l1, l2⟩ := S.leg_coeffs R
  have p0 : ∀ j, R.loopCoeff 3 j = -R.loopCoeff 0 j := fun j => congrFun (R.pair_loop 0) j
  have p1 : ∀ j, R.loopCoeff 10 j = -R.loopCoeff 1 j := fun j => congrFun (R.pair_loop 1) j
  have p2 : ∀ j, R.loopCoeff 5 j = -R.loopCoeff 2 j := fun j => congrFun (R.pair_loop 2) j
  have p4 : ∀ j, R.loopCoeff 8 j = -R.loopCoeff 4 j := fun j => congrFun (R.pair_loop 4) j
  have p6 : ∀ j, R.loopCoeff 9 j = -R.loopCoeff 6 j := fun j => congrFun (R.pair_loop 6) j
  have p7 : ∀ j, R.loopCoeff 11 j = -R.loopCoeff 7 j := fun j => congrFun (R.pair_loop 7) j
  have q0 : R.qCoeff 3 = -R.qCoeff 0 := R.pair_q 0
  have q1 : R.qCoeff 10 = -R.qCoeff 1 := R.pair_q 1
  have q2 : R.qCoeff 5 = -R.qCoeff 2 := R.pair_q 2
  have q4 : R.qCoeff 8 = -R.qCoeff 4 := R.pair_q 4
  have q6 : R.qCoeff 9 = -R.qCoeff 6 := R.pair_q 6
  have q7 : R.qCoeff 11 = -R.qCoeff 7 := R.pair_q 7
  have c1 := R.cons_q 1
  have c2 := R.cons_q 2
  simp [FGraph.halfEdgesAt, Finset.sum_filter, Fin.sum_univ_succ, GE.qSource] at c1 c2
  have l1' := fun j => congrFun l1 j
  have l2' := fun j => congrFun l2 j
  refine ⟨⟨fun j => ?_, by omega⟩, ⟨fun j => ?_, fun j => ?_, by omega, by omega⟩, fun j => ?_, fun j => ?_, fun j => ?_,
    fun j => ?_⟩ <;>
  · have := h1 j; have := h3 j; have := l1' j; have := l2' j; have := p0 j; have := p1 j; have := p2 j; have := p4 j
    have := p6 j; have := p7 j
    omega

/-- **[R.15a.3.p3.s56]** The lines and target legs of `selfEnergyCutRight` in the form of [R.15a.3.p3.s39], [R.15a.3.p3.s53]. -/
theorem struckRight_lines (f : Fin th.nf) (t : GE.Term (selfEnergyCutRight f)) {o u : Fin (selfEnergyCutRight f).g.loops}
    (B : GE.StruckBasis t.route (2 : Fin 12) (6 : Fin 12) u o) (hq : t.route.qCoeff (2 : Fin 12) = 1) :
    StruckLines t.route (2 : Fin 12) (4 : Fin 12) (6 : Fin 12) u o ∧
      StruckTgt t.route (2 : Fin 12) (0 : Fin 12) (1 : Fin 12) ∧ GE.OneCut t (2 : Fin 12) o u := by
  obtain ⟨⟨a1, a2⟩, ⟨b1, b2, b3, b4⟩, -, -, ha, hg⟩ := struckRight_coeffs f t.route
  have gg := B.gg
  have gt := B.gt
  have ag := B.ag
  have at' := B.at'
  rw [hg] at gg gt
  rw [ha] at ag at'
  rw [hq] at b3 b4
  have cu : t.route.loopCoeff (2 : Fin 12) u = 0 := by omega
  have co : t.route.loopCoeff (2 : Fin 12) o = 1 ∨ t.route.loopCoeff (2 : Fin 12) o = -1 := by omega
  refine ⟨⟨B.two, B.ne, by omega, by omega, a1, a2⟩, ⟨b1, b2, hq, b3, b4⟩, ?_⟩
  exact
  { reps := (struckRight_shape f).2.2.2
    ne := B.ne.symm
    all := fun j => (B.two j).symm
    co := co
    cu := cu
    eik := (selfEnergyCutRight_struckGraph f).eikCoord t.route
    tgt := B.tgtLoop (selfEnergyCutRight_struckGraph f) }

/-- **[R.15a.3.p3.s56]** The residue term [GE.14r] of any term on `selfEnergyCutRight`. -/
theorem struckRight_struckSE' (f : Fin th.nf) (t : GE.Term (selfEnergyCutRight f)) {o u : Fin (selfEnergyCutRight f).g.loops}
    (B : GE.StruckBasis t.route (2 : Fin 12) (6 : Fin 12) u o) :
    GE.struckSE t = some (t.withRes (GE.struckRules (2 : Fin 12) (7 : Fin 12) (4 : Fin 12) (6 : Fin 12))) := by
  have S := selfEnergyCutRight_struckGraph f
  obtain ⟨h1, h2, h3, h4⟩ := S.coeffs t.route
  refine GE.struckSE_struck S t rfl (.inr ⟨rfl, rfl⟩) rfl rfl rfl h4.symm (funext fun j => (h3 j).symm) fun h => ?_
  have e1 := h1 u
  have e2 := h3 u
  have e3 := congrFun h u
  have e4 := B.ag
  rcases B.gg with e | e <;> omega

/-- **[R.15a.3.p3.s56]** The hard-part substitution of `T_{0}` on `selfEnergyCutRight` is the target substitution [P5.V.d2]. -/
theorem struckRight_hardSub' (f : Fin th.nf) {R : GE.MomentumRouting (selfEnergyCutRight f)} {o u : Fin (selfEnergyCutRight f).g.loops}
    (two : ∀ j, j = u ∨ j = o) (cu : R.loopCoeff (2 : Fin 12) u = 0)
    (co : R.loopCoeff (2 : Fin 12) o = 1 ∨ R.loopCoeff (2 : Fin 12) o = -1) :
    (hardSub R {(0 : Fin 5)}).comp (GE.MomSub.id _) = GE.tgtSub o := by
  obtain ⟨-, -, h3, h10, -, -⟩ := struckRight_coeffs f R
  have hin : ∀ j, j ∈ inflowLoops R {(0 : Fin 5)} ↔ j = o := by
    intro j
    constructor
    · intro hj
      simp only [inflowLoops, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      obtain ⟨h, ha, hc⟩ := hj
      refine (two j).resolve_left fun hju => hc ?_
      have : h = 3 ∨ h = 10 := by
        revert ha
        simp only [hardAttach, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        fin_cases h <;> simp
      rcases this with rfl | rfl
      · rw [h3, hju, cu, neg_zero]
      · rw [h10, hju, cu]
    · rintro rfl
      simp only [inflowLoops, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨10, ?_, ?_⟩
      · simp only [hardAttach, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨by change (2 : Fin 5) ≠ 0; decide, rfl⟩
      · rw [h10]; rcases co with h | h <;> rw [h] <;> decide
  funext j k
  have hj := hin j
  simp only [GE.MomSub.comp, hardSub, GE.MomSub.id, GE.tgtSub, hj]
  by_cases h : j = k
  · subst h
    rw [Finset.sum_eq_single j (by intro m _ hm; simp [hm]) (by simp),
      Finset.sum_eq_single j (by intro m _ hm; simp [hm]) (by simp),
      Finset.sum_eq_single j (by intro m _ hm; simp [hm]) (by simp)]
    simp
  · simp only [h, ite_false]
    congr 1 <;> refine Finset.sum_eq_zero fun m _ => ?_ <;> by_cases h1 : j = m
    all_goals first
      | (subst h1; simp [h]; done)
      | (simp [h1]; done)

/-- **[R.15a.3.p3.s56]** The pre-integrand of the residue term on `selfEnergyCutRight`, labels summed. -/
theorem struckRight_pre_exact (f : Fin th.nf) (t : GE.Term (selfEnergyCutRight f)) (hp : t.pairProj = []) (hpdf : t.kin.pdf = none)
    (hft : t.factorTerm = t) (hins : ∀ h, t.ins h = 1) (hres : t.res = GE.struckRules (2 : Fin 12) (7 : Fin 12) (4 : Fin 12) (6 : Fin 12))
    (hg : ∀ h, t.gnum h = .feynman) (hξ : t.kin.gaugeParam = 1) (hb : t.blobMap = none)
    (hl : ∀ h h' : Fin 12, t.lsub h = t.lsub h') (H : GE.HardSplit (selfEnergyCutRight f)) (η : ℝ) (m : LC) (hx : H.extra = true)
    (hl0 : H.lsq = 0) (m0 : t.vertexMom 0 H.loops = m) (m1 : t.vertexMom 1 H.loops = GE.lcNeg m) :
    GE.preIntegrandD t H η 4 =
      struckDen false ((t.kin.charge f : ℂ) ^ 2) (t.propMom 6 H.loops) (t.propMom 4 H.loops) η *
        struckFun true t.kin f m (DiracModel4.γ (GE.cvec (t.propMom 6 H.loops))) := by
  have hξ' : t.factorTerm.kin.gaugeParam = 1 := hξ
  have hs := sQ_sum_amp f false t t.factorTerm hb H.loops m m0 m1
    (struckDen false ((t.kin.charge f : ℂ) ^ 2) (t.factorTerm.propMom 6 H.loops) (t.factorTerm.propMom 4 H.loops) η •
      struckBornK t.factorTerm.kin (DiracModel4.γ (GE.cvec (t.factorTerm.propMom 6 H.loops))))
  have key := (struckRight_pre_none f t hp hpdf H hx hl0 η hins hres (hg 6) (hg 9) hξ').trans (congrArg (struckPref * ·) hs)
  refine key.trans ?_
  have hk : t.factorTerm.kin = t.kin := congrArg GE.Term.kin hft
  have h6 : t.factorTerm.propMom 6 H.loops = t.propMom 6 H.loops := congrArg (fun z => GE.Term.propMom z 6 H.loops) hft
  have h4 : t.factorTerm.propMom 4 H.loops = t.propMom 4 H.loops := congrArg (fun z => GE.Term.propMom z 4 H.loops) hft
  rw [h6, h4, hk]
  refine (congrArg (fun z => struckPref * (FR.CF * z)) (ampFun_smul true t.kin f m _ _)).trans ?_
  rw [struckFun_apply]
  ring

/-- **[R.15a.3.p3.s56]** The same for the region term. -/
theorem struckRight_pre_hard (f : Fin th.nf) (t : GE.Term (selfEnergyCutRight f)) (hp : t.pairProj = [.quark 0 1]) (hpdf : t.kin.pdf = none)
    (hins : ∀ h, t.ins h = 1) (hres : t.res = GE.struckRules (2 : Fin 12) (7 : Fin 12) (4 : Fin 12) (6 : Fin 12)) (hg : ∀ h, t.gnum h = .feynman)
    (hξ : t.kin.gaugeParam = 1) (hb : t.blobMap = none) (h84 : t.lsub 8 = t.lsub 4) (h96 : t.lsub 9 = t.lsub 6)
    (H : GE.HardSplit (selfEnergyCutRight f)) (η : ℝ) (m : LC) (hx : H.extra = true)
    (hl0 : H.lsq = 0) (m0 : t.vertexMom 0 H.loops = m) (m1 : t.vertexMom 1 H.loops = GE.lcNeg m) :
    GE.preIntegrandD t H η 4 =
      struckDen false ((t.kin.charge f : ℂ) ^ 2) (t.factorTerm.propMom 6 H.loops) (t.factorTerm.propMom 4 H.loops) η *
        struckFunHard true t.kin t.factorTerm.kin f m (DiracModel4.γ (GE.cvec (t.factorTerm.propMom 6 H.loops))) := by
  have hξ' : t.factorTerm.kin.gaugeParam = 1 := hξ
  have hs := sQ_sum_amp f false t t.factorTerm hb H.loops m m0 m1
    ((struckDen false ((t.kin.charge f : ℂ) ^ 2) (t.factorTerm.propMom 6 H.loops) (t.factorTerm.propMom 4 H.loops) η *
      Matrix.trace (struckBornK t.factorTerm.kin (DiracModel4.γ (GE.cvec (t.factorTerm.propMom 6 H.loops))) *
        ((1 / 2 : ℂ) • GE.D4.γ (GE.cvec ⟨1, 0, 0⟩)))) • ((1 / 2 : ℂ) • GE.D4.γ (GE.cvec ⟨0, 1, 0⟩)))
  have key := (struckRight_pre_target f t hp hpdf H hx hl0 η hins hres (hg 6) (hg 9) hξ').trans (congrArg (struckPref * ·) hs)
  refine key.trans ?_
  refine (congrArg (fun z => struckPref * (FR.CF * z)) (ampFun_smul true t.kin f m _ _)).trans ?_
  rw [struckFunHard_apply, projTr_eq_trace]
  ring

/-- **[R.15a.3.p3.s56] The input [R.15a.3.p3.s27] on `selfEnergyCutRight` in Born form**, for the term [GE.19] and `T_{0}` of it:
`c = −16 π³ Q_f²`, for any routing with the gluon as chord and photon coefficient `1` on the cut line. -/
theorem struckRight_input (hξ : th.gaugeParam = 1) (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf) (f : Fin th.nf)
    (i : StructFn) (x Q μr : ℝ) {R : GE.MomentumRouting (selfEnergyCutRight f)} {o u : Fin (selfEnergyCutRight f).g.loops}
    (B : GE.StruckBasis R (2 : Fin 12) (6 : Fin 12) u o) (hq : R.qCoeff (2 : Fin 12) = 1)
    (lu : List (GE.UVSub (selfEnergyCutRight f))) {b : GE.Term (selfEnergyCutRight f)}
    (hb : b = { GE.Term.base (GE.disKin th ct T i x Q μr) R with uvSub := lu }) :
    StruckInput b (GE.pairRegionTerm (Γ := selfEnergyCutRight f) (.quark 0 1) {(0 : Fin 5)} b) u
      (-(16 * (Real.pi : ℂ) ^ 3 * ((GE.disKin th ct T i x Q μr).charge f : ℂ) ^ 2))
      (fun z => struckTree true (GE.disKin th ct T i x Q μr) f (R.loopCoeff (2 : Fin 12) o) (z ⟨o, B.ne.symm⟩))
      (fun z => struckTreeHard true T (factorKin (GE.disKin th ct T i x Q μr)) f (R.loopCoeff (2 : Fin 12) o)
        (z ⟨o, B.ne.symm⟩)) := by
  have hR : b.route = R := by rw [hb]; rfl
  have hk : b.kin = GE.disKin th ct T i x Q μr := by rw [hb]; rfl
  have hp : b.pairProj = [] := by rw [hb]; rfl
  have hins : ∀ h, b.ins h = 1 := by rw [hb]; exact fun _ => rfl
  have hg : ∀ h, b.gnum h = .feynman := by rw [hb]; exact fun _ => rfl
  have hv : ∀ v, b.vsub v = GE.MomSub.id _ := by rw [hb]; exact fun _ => rfl
  have hl : ∀ h, b.lsub h = GE.MomSub.id _ := by rw [hb]; exact fun _ => rfl
  have hh : b.hardPlus = none := by rw [hb]; rfl
  have hbm : b.blobMap = none := by rw [hb]; rfl
  have hft : b.factorTerm = b := by rw [hb]; rfl
  have hξ' : b.kin.gaugeParam = 1 := by rw [hk]; exact hξ
  have hpdf : b.kin.pdf = none := by rw [hk]; rfl
  have hT : b.kin.T = T := by rw [hk]; rfl
  have hL : (selfEnergyCutRight f).g.loops = 2 := by simp [FGraph.loops]
  clear hb
  subst hR
  rw [← hk]
  have hne : o ≠ u := B.ne.symm
  set ρ := GE.struckRules (Γ := selfEnergyCutRight f) (2 : Fin 12) (7 : Fin 12) (4 : Fin 12) (6 : Fin 12) with hρ
  set b₀ := GE.pairRegionTerm (Γ := selfEnergyCutRight f) (.quark 0 1) {(0 : Fin 5)} b with hb₀
  obtain ⟨S, E, C⟩ := struckRight_lines f b B hq
  have hs := struckRight_hardSub' f B.two C.cu C.co
  have hL0 : ∀ h : Fin 12, (selfEnergyCutRight f).g.vtx h ∉ ({(0 : Fin 5)} : Finset (Fin 5)) ∧
      (selfEnergyCutRight f).g.vtx ((selfEnergyCutRight f).g.pair h) ∉ ({(0 : Fin 5)} : Finset (Fin 5)) → b₀.lsub h = GE.tgtSub o := fun h hh => by
    change (if (selfEnergyCutRight f).g.vtx h ∉ ({(0 : Fin 5)} : Finset (Fin 5)) ∧
      (selfEnergyCutRight f).g.vtx ((selfEnergyCutRight f).g.pair h) ∉ ({(0 : Fin 5)} : Finset (Fin 5)) then
      (hardSub b.route {(0 : Fin 5)}).comp (b.lsub h) else b.lsub h) = _
    rw [if_pos hh, hl, hs]
  have v0 : b₀.vsub 0 = GE.MomSub.id _ := by
    change (if (0 : Fin 5) ∈ ({(0 : Fin 5)} : Finset (Fin 5)) then b.vsub 0 else
      (hardSub b.route {(0 : Fin 5)}).comp (b.vsub 0)) = _
    rw [if_pos (Finset.mem_singleton_self _), hv]
  have hp₀ : b₀.pairProj = [.quark 0 1] := by
    change (if b.pairProj.isEmpty then [GE.PairProj.quark 0 1] else b.pairProj) = _
    rw [hp]; rfl
  have hg₀ : ∀ h, b₀.gnum h = .feynman := fun h => by
    simp only [hb₀, GE.pairRegionTerm, onShellHard, addPair, kGluonsExcept, momProj]
    split_ifs with hh
    · exfalso
      obtain ⟨h1, h2, -⟩ := hh
      revert h1 h2
      simp only [hardAttach, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      fin_cases h <;> simp [selfEnergyCutRight, FieldKind.dual]
    · exact hg h
  have hlin := struckRight_lines f (b₀.withRes ρ) B hq
  refine ⟨⟨_, struckRight_struckSE' f b B, ae_of_all _ fun z => ?_⟩, ⟨_, struckRight_struckSE' f b₀ B, ae_of_all _ fun z => ?_⟩⟩
  · refine (integral_congr_ae (ae_of_all _ fun l => congrArg (fun ℓ => uvLogCoeff (GE.uvBarInput _ u ℓ 0))
      (withHard_eq_update u z l 0))).trans ?_
    have h := struck_exact_form false true (t := b.withRes ρ) (f := f) S (struckRight_lines f (b.withRes ρ) B hq).2.2 E hL
      (hv _) (hv _) hh (hl _) (hl _) (hl _)
      (struckRight_pre_exact f (b.withRes ρ) hp hpdf (congrArg (fun y => GE.Term.withRes y ρ) hft) hins rfl hg hξ' hbm
        fun h h' => (hl h).trans (hl h').symm) (GE.withHard u z 0 0) 0
    rw [withHard_other hne] at h
    exact h
  · refine (integral_congr_ae (ae_of_all _ fun l => congrArg (fun ℓ => uvLogCoeff (GE.uvBarInput _ u ℓ 0))
      (withHard_eq_update u z l 0))).trans ?_
    have h := struck_target_form false true (t := b₀.withRes ρ) (f := f) hlin.1 hlin.2.2 hlin.2.1 hL v0 v0
      (C.region_hardPlus (.quark 0 1) {(0 : Fin 5)}) (hL0 2 (by simp)) (hL0 4 (by simp)) (hL0 6 (by simp))
      (K := factorKin b.kin) rfl
      (struckRight_pre_hard f (b₀.withRes ρ) hp₀ hpdf hins rfl hg₀ hξ' hbm ((hL0 8 (by simp)).trans (hL0 4 (by simp)).symm)
        ((hL0 9 (by simp)).trans (hL0 6 (by simp)).symm)) (GE.withHard u z 0 0) 0
    rw [withHard_other hne, show (b₀.withRes ρ).kin.T = T from hT] at h
    exact h

/-- **[R.15a.3.p3.s57]** Conservation on `antiSelfEnergyCutLeft`, with the cut line `7` as reference. -/
theorem struckAntiLeft_coeffs {nf : ℕ} (f : Fin nf) (R : GE.MomentumRouting (antiSelfEnergyCutLeft f)) :
    ((∀ j, R.loopCoeff 7 j = R.loopCoeff 4 j + R.loopCoeff 6 j) ∧ R.qCoeff 7 = R.qCoeff 4 + R.qCoeff 6) ∧
    ((∀ j, R.loopCoeff 0 j = R.loopCoeff 7 j) ∧ (∀ j, R.loopCoeff 1 j = -R.loopCoeff 7 j) ∧
      R.qCoeff 0 = R.qCoeff 7 + -1 ∧ R.qCoeff 1 = -(R.qCoeff 7 + -1)) ∧
    (∀ j, R.loopCoeff 3 j = -R.loopCoeff 7 j) ∧ (∀ j, R.loopCoeff 10 j = R.loopCoeff 7 j) ∧
    (∀ j, R.loopCoeff 11 j = -R.loopCoeff 7 j) ∧ (∀ j, R.loopCoeff 9 j = -R.loopCoeff 6 j) := by
  have S := antiSelfEnergyCutLeft_struckGraph f
  obtain ⟨h1, h2, h3, h4⟩ := S.coeffs R
  obtain ⟨l1, l2⟩ := S.leg_coeffs R
  have p0 : ∀ j, R.loopCoeff 3 j = -R.loopCoeff 0 j := fun j => congrFun (R.pair_loop 0) j
  have p1 : ∀ j, R.loopCoeff 10 j = -R.loopCoeff 1 j := fun j => congrFun (R.pair_loop 1) j
  have p2 : ∀ j, R.loopCoeff 5 j = -R.loopCoeff 2 j := fun j => congrFun (R.pair_loop 2) j
  have p4 : ∀ j, R.loopCoeff 8 j = -R.loopCoeff 4 j := fun j => congrFun (R.pair_loop 4) j
  have p6 : ∀ j, R.loopCoeff 9 j = -R.loopCoeff 6 j := fun j => congrFun (R.pair_loop 6) j
  have p7 : ∀ j, R.loopCoeff 11 j = -R.loopCoeff 7 j := fun j => congrFun (R.pair_loop 7) j
  have q0 : R.qCoeff 3 = -R.qCoeff 0 := R.pair_q 0
  have q1 : R.qCoeff 10 = -R.qCoeff 1 := R.pair_q 1
  have q2 : R.qCoeff 5 = -R.qCoeff 2 := R.pair_q 2
  have q4 : R.qCoeff 8 = -R.qCoeff 4 := R.pair_q 4
  have q6 : R.qCoeff 9 = -R.qCoeff 6 := R.pair_q 6
  have q7 : R.qCoeff 11 = -R.qCoeff 7 := R.pair_q 7
  have c1 := R.cons_q 1
  have c2 := R.cons_q 2
  simp [FGraph.halfEdgesAt, Finset.sum_filter, Fin.sum_univ_succ, GE.qSource] at c1 c2
  have l1' := fun j => congrFun l1 j
  have l2' := fun j => congrFun l2 j
  refine ⟨⟨fun j => ?_, by omega⟩, ⟨fun j => ?_, fun j => ?_, by omega, by omega⟩, fun j => ?_, fun j => ?_, fun j => ?_,
    fun j => ?_⟩ <;>
  · have := h1 j; have := h3 j; have := l1' j; have := l2' j; have := p0 j; have := p1 j; have := p2 j; have := p4 j
    have := p6 j; have := p7 j
    omega

/-- **[R.15a.3.p3.s57]** The lines and target legs of `antiSelfEnergyCutLeft` in the form of [R.15a.3.p3.s39], [R.15a.3.p3.s53]. -/
theorem struckAntiLeft_lines (f : Fin th.nf) (t : GE.Term (antiSelfEnergyCutLeft f)) {o u : Fin (antiSelfEnergyCutLeft f).g.loops}
    (B : GE.StruckBasis t.route (11 : Fin 12) (9 : Fin 12) u o) (hq : t.route.qCoeff (7 : Fin 12) = 1) :
    StruckLines t.route (7 : Fin 12) (4 : Fin 12) (6 : Fin 12) u o ∧
      StruckTgt t.route (7 : Fin 12) (0 : Fin 12) (1 : Fin 12) ∧ GE.OneCut t (7 : Fin 12) o u := by
  obtain ⟨⟨a1, a2⟩, ⟨b1, b2, b3, b4⟩, -, -, ha, hg⟩ := struckAntiLeft_coeffs f t.route
  have gg := B.gg
  have gt := B.gt
  have ag := B.ag
  have at' := B.at'
  rw [hg] at gg gt
  rw [ha] at ag at'
  rw [hq] at b3 b4
  have cu : t.route.loopCoeff (7 : Fin 12) u = 0 := by omega
  have co : t.route.loopCoeff (7 : Fin 12) o = 1 ∨ t.route.loopCoeff (7 : Fin 12) o = -1 := by omega
  refine ⟨⟨B.two, B.ne, by omega, by omega, a1, a2⟩, ⟨b1, b2, hq, b3, b4⟩, ?_⟩
  exact
  { reps := (struckAntiLeft_shape f).2.2.2
    ne := B.ne.symm
    all := fun j => (B.two j).symm
    co := co
    cu := cu
    eik := (antiSelfEnergyCutLeft_struckGraph f).eikCoord t.route
    tgt := B.tgtLoop (antiSelfEnergyCutLeft_struckGraph f) }

/-- **[R.15a.3.p3.s57]** The residue term [GE.14r] of any term on `antiSelfEnergyCutLeft`. -/
theorem struckAntiLeft_struckSE' (f : Fin th.nf) (t : GE.Term (antiSelfEnergyCutLeft f)) {o u : Fin (antiSelfEnergyCutLeft f).g.loops}
    (B : GE.StruckBasis t.route (11 : Fin 12) (9 : Fin 12) u o) :
    GE.struckSE t = some (t.withRes (GE.struckRules (11 : Fin 12) (5 : Fin 12) (8 : Fin 12) (9 : Fin 12))) := by
  have S := antiSelfEnergyCutLeft_struckGraph f
  obtain ⟨h1, h2, h3, h4⟩ := S.coeffs t.route
  refine GE.struckSE_struck S t rfl (.inr ⟨rfl, rfl⟩) rfl rfl rfl h4.symm (funext fun j => (h3 j).symm) fun h => ?_
  have e1 := h1 u
  have e2 := h3 u
  have e3 := congrFun h u
  have e4 := B.ag
  rcases B.gg with e | e <;> omega

/-- **[R.15a.3.p3.s57]** The hard-part substitution of `T_{0}` on `antiSelfEnergyCutLeft` is the target substitution [P5.V.d2]. -/
theorem struckAntiLeft_hardSub' (f : Fin th.nf) {R : GE.MomentumRouting (antiSelfEnergyCutLeft f)} {o u : Fin (antiSelfEnergyCutLeft f).g.loops}
    (two : ∀ j, j = u ∨ j = o) (cu : R.loopCoeff (7 : Fin 12) u = 0)
    (co : R.loopCoeff (7 : Fin 12) o = 1 ∨ R.loopCoeff (7 : Fin 12) o = -1) :
    (hardSub R {(0 : Fin 5)}).comp (GE.MomSub.id _) = GE.tgtSub o := by
  obtain ⟨-, -, h3, h10, -, -⟩ := struckAntiLeft_coeffs f R
  have hin : ∀ j, j ∈ inflowLoops R {(0 : Fin 5)} ↔ j = o := by
    intro j
    constructor
    · intro hj
      simp only [inflowLoops, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      obtain ⟨h, ha, hc⟩ := hj
      refine (two j).resolve_left fun hju => hc ?_
      have : h = 3 ∨ h = 10 := by
        revert ha
        simp only [hardAttach, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        fin_cases h <;> simp
      rcases this with rfl | rfl
      · rw [h3, hju, cu, neg_zero]
      · rw [h10, hju, cu]
    · rintro rfl
      simp only [inflowLoops, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨10, ?_, ?_⟩
      · simp only [hardAttach, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨by change (2 : Fin 5) ≠ 0; decide, rfl⟩
      · rw [h10]; rcases co with h | h <;> rw [h] <;> decide
  funext j k
  have hj := hin j
  simp only [GE.MomSub.comp, hardSub, GE.MomSub.id, GE.tgtSub, hj]
  by_cases h : j = k
  · subst h
    rw [Finset.sum_eq_single j (by intro m _ hm; simp [hm]) (by simp),
      Finset.sum_eq_single j (by intro m _ hm; simp [hm]) (by simp),
      Finset.sum_eq_single j (by intro m _ hm; simp [hm]) (by simp)]
    simp
  · simp only [h, ite_false]
    congr 1 <;> refine Finset.sum_eq_zero fun m _ => ?_ <;> by_cases h1 : j = m
    all_goals first
      | (subst h1; simp [h]; done)
      | (simp [h1]; done)

/-- **[R.15a.3.p3.s57]** The pre-integrand of the residue term on `antiSelfEnergyCutLeft`, labels summed. -/
theorem struckAntiLeft_pre_exact (f : Fin th.nf) (t : GE.Term (antiSelfEnergyCutLeft f)) (hp : t.pairProj = []) (hpdf : t.kin.pdf = none)
    (hft : t.factorTerm = t) (hins : ∀ h, t.ins h = 1) (hres : t.res = GE.struckRules (11 : Fin 12) (5 : Fin 12) (8 : Fin 12) (9 : Fin 12))
    (hg : ∀ h, t.gnum h = .feynman) (hξ : t.kin.gaugeParam = 1) (hb : t.blobMap = none)
    (hl : ∀ h h' : Fin 12, t.lsub h = t.lsub h') (H : GE.HardSplit (antiSelfEnergyCutLeft f)) (η : ℝ) (m : LC) (hx : H.extra = true)
    (hl0 : H.lsq = 0) (m0 : t.vertexMom 0 H.loops = m) (m1 : t.vertexMom 1 H.loops = GE.lcNeg m) :
    GE.preIntegrandD t H η 4 =
      struckDen true ((t.kin.charge f : ℂ) ^ 2) (t.propMom 6 H.loops) (t.propMom 4 H.loops) η *
        struckFun false t.kin f m (DiracModel4.γ (GE.cvec (t.propMom 6 H.loops))) := by
  have hξ' : t.factorTerm.kin.gaugeParam = 1 := hξ
  have hs := sA_sum_amp f true t t.factorTerm hb H.loops m m0 m1
    (struckDen true ((t.kin.charge f : ℂ) ^ 2) (t.factorTerm.propMom 6 H.loops) (t.factorTerm.propMom 4 H.loops) η •
      struckBornK t.factorTerm.kin (DiracModel4.γ (GE.cvec (t.factorTerm.propMom 6 H.loops))))
  have key := (struckAntiLeft_pre_none f t hp hpdf H hx hl0 η hins hres (hg 6) (hg 9) hξ' (hl 8 4) (hl 9 6)).trans (congrArg (struckPref * ·) hs)
  refine key.trans ?_
  have hk : t.factorTerm.kin = t.kin := congrArg GE.Term.kin hft
  have h6 : t.factorTerm.propMom 6 H.loops = t.propMom 6 H.loops := congrArg (fun z => GE.Term.propMom z 6 H.loops) hft
  have h4 : t.factorTerm.propMom 4 H.loops = t.propMom 4 H.loops := congrArg (fun z => GE.Term.propMom z 4 H.loops) hft
  rw [h6, h4, hk]
  refine (congrArg (fun z => struckPref * (FR.CF * z)) (ampFun_smul false t.kin f m _ _)).trans ?_
  rw [struckFun_apply]
  ring

/-- **[R.15a.3.p3.s57]** The same for the region term. -/
theorem struckAntiLeft_pre_hard (f : Fin th.nf) (t : GE.Term (antiSelfEnergyCutLeft f)) (hp : t.pairProj = [.quark 0 1]) (hpdf : t.kin.pdf = none)
    (hins : ∀ h, t.ins h = 1) (hres : t.res = GE.struckRules (11 : Fin 12) (5 : Fin 12) (8 : Fin 12) (9 : Fin 12)) (hg : ∀ h, t.gnum h = .feynman)
    (hξ : t.kin.gaugeParam = 1) (hb : t.blobMap = none) (h84 : t.lsub 8 = t.lsub 4) (h96 : t.lsub 9 = t.lsub 6)
    (H : GE.HardSplit (antiSelfEnergyCutLeft f)) (η : ℝ) (m : LC) (hx : H.extra = true)
    (hl0 : H.lsq = 0) (m0 : t.vertexMom 0 H.loops = m) (m1 : t.vertexMom 1 H.loops = GE.lcNeg m) :
    GE.preIntegrandD t H η 4 =
      struckDen true ((t.kin.charge f : ℂ) ^ 2) (t.factorTerm.propMom 6 H.loops) (t.factorTerm.propMom 4 H.loops) η *
        struckFunHard false t.kin t.factorTerm.kin f m (DiracModel4.γ (GE.cvec (t.factorTerm.propMom 6 H.loops))) := by
  have hξ' : t.factorTerm.kin.gaugeParam = 1 := hξ
  have hs := sA_sum_amp f true t t.factorTerm hb H.loops m m0 m1
    ((struckDen true ((t.kin.charge f : ℂ) ^ 2) (t.factorTerm.propMom 6 H.loops) (t.factorTerm.propMom 4 H.loops) η *
      Matrix.trace (struckBornK t.factorTerm.kin (DiracModel4.γ (GE.cvec (t.factorTerm.propMom 6 H.loops))) *
        ((1 / 2 : ℂ) • GE.D4.γ (GE.cvec ⟨1, 0, 0⟩)))) • ((1 / 2 : ℂ) • GE.D4.γ (GE.cvec ⟨0, 1, 0⟩)))
  have key := (struckAntiLeft_pre_target f t hp hpdf H hx hl0 η hins hres (hg 6) (hg 9) hξ' h84 h96).trans (congrArg (struckPref * ·) hs)
  refine key.trans ?_
  refine (congrArg (fun z => struckPref * (FR.CF * z)) (ampFun_smul false t.kin f m _ _)).trans ?_
  rw [struckFunHard_apply, projTr_eq_trace]
  ring

/-- **[R.15a.3.p3.s57] The input [R.15a.3.p3.s27] on `antiSelfEnergyCutLeft` in Born form**, for the term [GE.19] and `T_{0}` of it:
`c = −16 π³ Q_f²`, for any routing with the gluon as chord and photon coefficient `1` on the cut line. -/
theorem struckAntiLeft_input (hξ : th.gaugeParam = 1) (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf) (f : Fin th.nf)
    (i : StructFn) (x Q μr : ℝ) {R : GE.MomentumRouting (antiSelfEnergyCutLeft f)} {o u : Fin (antiSelfEnergyCutLeft f).g.loops}
    (B : GE.StruckBasis R (11 : Fin 12) (9 : Fin 12) u o) (hq : R.qCoeff (7 : Fin 12) = 1)
    (lu : List (GE.UVSub (antiSelfEnergyCutLeft f))) {b : GE.Term (antiSelfEnergyCutLeft f)}
    (hb : b = { GE.Term.base (GE.disKin th ct T i x Q μr) R with uvSub := lu }) :
    StruckInput b (GE.pairRegionTerm (Γ := antiSelfEnergyCutLeft f) (.quark 0 1) {(0 : Fin 5)} b) u
      (-(16 * (Real.pi : ℂ) ^ 3 * ((GE.disKin th ct T i x Q μr).charge f : ℂ) ^ 2))
      (fun z => struckTree false (GE.disKin th ct T i x Q μr) f (R.loopCoeff (7 : Fin 12) o) (z ⟨o, B.ne.symm⟩))
      (fun z => struckTreeHard false T (factorKin (GE.disKin th ct T i x Q μr)) f (R.loopCoeff (7 : Fin 12) o)
        (z ⟨o, B.ne.symm⟩)) := by
  have hR : b.route = R := by rw [hb]; rfl
  have hk : b.kin = GE.disKin th ct T i x Q μr := by rw [hb]; rfl
  have hp : b.pairProj = [] := by rw [hb]; rfl
  have hins : ∀ h, b.ins h = 1 := by rw [hb]; exact fun _ => rfl
  have hg : ∀ h, b.gnum h = .feynman := by rw [hb]; exact fun _ => rfl
  have hv : ∀ v, b.vsub v = GE.MomSub.id _ := by rw [hb]; exact fun _ => rfl
  have hl : ∀ h, b.lsub h = GE.MomSub.id _ := by rw [hb]; exact fun _ => rfl
  have hh : b.hardPlus = none := by rw [hb]; rfl
  have hbm : b.blobMap = none := by rw [hb]; rfl
  have hft : b.factorTerm = b := by rw [hb]; rfl
  have hξ' : b.kin.gaugeParam = 1 := by rw [hk]; exact hξ
  have hpdf : b.kin.pdf = none := by rw [hk]; rfl
  have hT : b.kin.T = T := by rw [hk]; rfl
  have hL : (antiSelfEnergyCutLeft f).g.loops = 2 := by simp [FGraph.loops]
  clear hb
  subst hR
  rw [← hk]
  have hne : o ≠ u := B.ne.symm
  set ρ := GE.struckRules (Γ := antiSelfEnergyCutLeft f) (11 : Fin 12) (5 : Fin 12) (8 : Fin 12) (9 : Fin 12) with hρ
  set b₀ := GE.pairRegionTerm (Γ := antiSelfEnergyCutLeft f) (.quark 0 1) {(0 : Fin 5)} b with hb₀
  obtain ⟨S, E, C⟩ := struckAntiLeft_lines f b B hq
  have hs := struckAntiLeft_hardSub' f B.two C.cu C.co
  have hL0 : ∀ h : Fin 12, (antiSelfEnergyCutLeft f).g.vtx h ∉ ({(0 : Fin 5)} : Finset (Fin 5)) ∧
      (antiSelfEnergyCutLeft f).g.vtx ((antiSelfEnergyCutLeft f).g.pair h) ∉ ({(0 : Fin 5)} : Finset (Fin 5)) → b₀.lsub h = GE.tgtSub o := fun h hh => by
    change (if (antiSelfEnergyCutLeft f).g.vtx h ∉ ({(0 : Fin 5)} : Finset (Fin 5)) ∧
      (antiSelfEnergyCutLeft f).g.vtx ((antiSelfEnergyCutLeft f).g.pair h) ∉ ({(0 : Fin 5)} : Finset (Fin 5)) then
      (hardSub b.route {(0 : Fin 5)}).comp (b.lsub h) else b.lsub h) = _
    rw [if_pos hh, hl, hs]
  have v0 : b₀.vsub 0 = GE.MomSub.id _ := by
    change (if (0 : Fin 5) ∈ ({(0 : Fin 5)} : Finset (Fin 5)) then b.vsub 0 else
      (hardSub b.route {(0 : Fin 5)}).comp (b.vsub 0)) = _
    rw [if_pos (Finset.mem_singleton_self _), hv]
  have hp₀ : b₀.pairProj = [.quark 0 1] := by
    change (if b.pairProj.isEmpty then [GE.PairProj.quark 0 1] else b.pairProj) = _
    rw [hp]; rfl
  have hg₀ : ∀ h, b₀.gnum h = .feynman := fun h => by
    simp only [hb₀, GE.pairRegionTerm, onShellHard, addPair, kGluonsExcept, momProj]
    split_ifs with hh
    · exfalso
      obtain ⟨h1, h2, -⟩ := hh
      revert h1 h2
      simp only [hardAttach, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      fin_cases h <;> simp [antiSelfEnergyCutLeft, FieldKind.dual]
    · exact hg h
  have hlin := struckAntiLeft_lines f (b₀.withRes ρ) B hq
  refine ⟨⟨_, struckAntiLeft_struckSE' f b B, ae_of_all _ fun z => ?_⟩, ⟨_, struckAntiLeft_struckSE' f b₀ B, ae_of_all _ fun z => ?_⟩⟩
  · refine (integral_congr_ae (ae_of_all _ fun l => congrArg (fun ℓ => uvLogCoeff (GE.uvBarInput _ u ℓ 0))
      (withHard_eq_update u z l 0))).trans ?_
    have h := struck_exact_form true false (t := b.withRes ρ) (f := f) S (struckAntiLeft_lines f (b.withRes ρ) B hq).2.2 E hL
      (hv _) (hv _) hh (hl _) (hl _) (hl _)
      (struckAntiLeft_pre_exact f (b.withRes ρ) hp hpdf (congrArg (fun y => GE.Term.withRes y ρ) hft) hins rfl hg hξ' hbm
        fun h h' => (hl h).trans (hl h').symm) (GE.withHard u z 0 0) 0
    rw [withHard_other hne] at h
    exact h
  · refine (integral_congr_ae (ae_of_all _ fun l => congrArg (fun ℓ => uvLogCoeff (GE.uvBarInput _ u ℓ 0))
      (withHard_eq_update u z l 0))).trans ?_
    have h := struck_target_form true false (t := b₀.withRes ρ) (f := f) hlin.1 hlin.2.2 hlin.2.1 hL v0 v0
      (C.region_hardPlus (.quark 0 1) {(0 : Fin 5)}) (hL0 7 (by simp)) (hL0 4 (by simp)) (hL0 6 (by simp))
      (K := factorKin b.kin) rfl
      (struckAntiLeft_pre_hard f (b₀.withRes ρ) hp₀ hpdf hins rfl hg₀ hξ' hbm ((hL0 8 (by simp)).trans (hL0 4 (by simp)).symm)
        ((hL0 9 (by simp)).trans (hL0 6 (by simp)).symm)) (GE.withHard u z 0 0) 0
    rw [withHard_other hne, show (b₀.withRes ρ).kin.T = T from hT] at h
    exact h

/-- **[R.15a.3.p3.s58]** Conservation on `antiSelfEnergyCutRight`, with the cut line `2` as reference. -/
theorem struckAntiRight_coeffs {nf : ℕ} (f : Fin nf) (R : GE.MomentumRouting (antiSelfEnergyCutRight f)) :
    ((∀ j, R.loopCoeff 2 j = R.loopCoeff 4 j + R.loopCoeff 6 j) ∧ R.qCoeff 2 = R.qCoeff 4 + R.qCoeff 6) ∧
    ((∀ j, R.loopCoeff 0 j = R.loopCoeff 2 j) ∧ (∀ j, R.loopCoeff 1 j = -R.loopCoeff 2 j) ∧
      R.qCoeff 0 = R.qCoeff 2 + -1 ∧ R.qCoeff 1 = -(R.qCoeff 2 + -1)) ∧
    (∀ j, R.loopCoeff 3 j = -R.loopCoeff 2 j) ∧ (∀ j, R.loopCoeff 10 j = R.loopCoeff 2 j) ∧
    (∀ j, R.loopCoeff 11 j = -R.loopCoeff 2 j) ∧ (∀ j, R.loopCoeff 9 j = -R.loopCoeff 6 j) := by
  have S := antiSelfEnergyCutRight_struckGraph f
  obtain ⟨h1, h2, h3, h4⟩ := S.coeffs R
  obtain ⟨l1, l2⟩ := S.leg_coeffs R
  have p0 : ∀ j, R.loopCoeff 3 j = -R.loopCoeff 0 j := fun j => congrFun (R.pair_loop 0) j
  have p1 : ∀ j, R.loopCoeff 10 j = -R.loopCoeff 1 j := fun j => congrFun (R.pair_loop 1) j
  have p2 : ∀ j, R.loopCoeff 5 j = -R.loopCoeff 2 j := fun j => congrFun (R.pair_loop 2) j
  have p4 : ∀ j, R.loopCoeff 8 j = -R.loopCoeff 4 j := fun j => congrFun (R.pair_loop 4) j
  have p6 : ∀ j, R.loopCoeff 9 j = -R.loopCoeff 6 j := fun j => congrFun (R.pair_loop 6) j
  have p7 : ∀ j, R.loopCoeff 11 j = -R.loopCoeff 7 j := fun j => congrFun (R.pair_loop 7) j
  have q0 : R.qCoeff 3 = -R.qCoeff 0 := R.pair_q 0
  have q1 : R.qCoeff 10 = -R.qCoeff 1 := R.pair_q 1
  have q2 : R.qCoeff 5 = -R.qCoeff 2 := R.pair_q 2
  have q4 : R.qCoeff 8 = -R.qCoeff 4 := R.pair_q 4
  have q6 : R.qCoeff 9 = -R.qCoeff 6 := R.pair_q 6
  have q7 : R.qCoeff 11 = -R.qCoeff 7 := R.pair_q 7
  have c1 := R.cons_q 1
  have c2 := R.cons_q 2
  simp [FGraph.halfEdgesAt, Finset.sum_filter, Fin.sum_univ_succ, GE.qSource] at c1 c2
  have l1' := fun j => congrFun l1 j
  have l2' := fun j => congrFun l2 j
  refine ⟨⟨fun j => ?_, by omega⟩, ⟨fun j => ?_, fun j => ?_, by omega, by omega⟩, fun j => ?_, fun j => ?_, fun j => ?_,
    fun j => ?_⟩ <;>
  · have := h1 j; have := h3 j; have := l1' j; have := l2' j; have := p0 j; have := p1 j; have := p2 j; have := p4 j
    have := p6 j; have := p7 j
    omega

/-- **[R.15a.3.p3.s58]** The lines and target legs of `antiSelfEnergyCutRight` in the form of [R.15a.3.p3.s39], [R.15a.3.p3.s53]. -/
theorem struckAntiRight_lines (f : Fin th.nf) (t : GE.Term (antiSelfEnergyCutRight f)) {o u : Fin (antiSelfEnergyCutRight f).g.loops}
    (B : GE.StruckBasis t.route (11 : Fin 12) (9 : Fin 12) u o) (hq : t.route.qCoeff (2 : Fin 12) = 1) :
    StruckLines t.route (2 : Fin 12) (4 : Fin 12) (6 : Fin 12) u o ∧
      StruckTgt t.route (2 : Fin 12) (0 : Fin 12) (1 : Fin 12) ∧ GE.OneCut t (2 : Fin 12) o u := by
  obtain ⟨⟨a1, a2⟩, ⟨b1, b2, b3, b4⟩, -, -, ha, hg⟩ := struckAntiRight_coeffs f t.route
  have gg := B.gg
  have gt := B.gt
  have ag := B.ag
  have at' := B.at'
  rw [hg] at gg gt
  rw [ha] at ag at'
  rw [hq] at b3 b4
  have cu : t.route.loopCoeff (2 : Fin 12) u = 0 := by omega
  have co : t.route.loopCoeff (2 : Fin 12) o = 1 ∨ t.route.loopCoeff (2 : Fin 12) o = -1 := by omega
  refine ⟨⟨B.two, B.ne, by omega, by omega, a1, a2⟩, ⟨b1, b2, hq, b3, b4⟩, ?_⟩
  exact
  { reps := (struckAntiRight_shape f).2.2.2
    ne := B.ne.symm
    all := fun j => (B.two j).symm
    co := co
    cu := cu
    eik := (antiSelfEnergyCutRight_struckGraph f).eikCoord t.route
    tgt := B.tgtLoop (antiSelfEnergyCutRight_struckGraph f) }

/-- **[R.15a.3.p3.s58]** The residue term [GE.14r] of any term on `antiSelfEnergyCutRight`. -/
theorem struckAntiRight_struckSE' (f : Fin th.nf) (t : GE.Term (antiSelfEnergyCutRight f)) {o u : Fin (antiSelfEnergyCutRight f).g.loops}
    (B : GE.StruckBasis t.route (11 : Fin 12) (9 : Fin 12) u o) :
    GE.struckSE t = some (t.withRes (GE.struckRules (5 : Fin 12) (11 : Fin 12) (8 : Fin 12) (9 : Fin 12))) := by
  have S := antiSelfEnergyCutRight_struckGraph f
  obtain ⟨h1, h2, h3, h4⟩ := S.coeffs t.route
  refine GE.struckSE_struck S t rfl (.inl ⟨rfl, rfl⟩) rfl rfl rfl h4.symm (funext fun j => (h3 j).symm) fun h => ?_
  have e1 := h1 u
  have e2 := h3 u
  have e3 := congrFun h u
  have e4 := B.ag
  rcases B.gg with e | e <;> omega

/-- **[R.15a.3.p3.s58]** The hard-part substitution of `T_{0}` on `antiSelfEnergyCutRight` is the target substitution [P5.V.d2]. -/
theorem struckAntiRight_hardSub' (f : Fin th.nf) {R : GE.MomentumRouting (antiSelfEnergyCutRight f)} {o u : Fin (antiSelfEnergyCutRight f).g.loops}
    (two : ∀ j, j = u ∨ j = o) (cu : R.loopCoeff (2 : Fin 12) u = 0)
    (co : R.loopCoeff (2 : Fin 12) o = 1 ∨ R.loopCoeff (2 : Fin 12) o = -1) :
    (hardSub R {(0 : Fin 5)}).comp (GE.MomSub.id _) = GE.tgtSub o := by
  obtain ⟨-, -, h3, h10, -, -⟩ := struckAntiRight_coeffs f R
  have hin : ∀ j, j ∈ inflowLoops R {(0 : Fin 5)} ↔ j = o := by
    intro j
    constructor
    · intro hj
      simp only [inflowLoops, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      obtain ⟨h, ha, hc⟩ := hj
      refine (two j).resolve_left fun hju => hc ?_
      have : h = 3 ∨ h = 10 := by
        revert ha
        simp only [hardAttach, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        fin_cases h <;> simp
      rcases this with rfl | rfl
      · rw [h3, hju, cu, neg_zero]
      · rw [h10, hju, cu]
    · rintro rfl
      simp only [inflowLoops, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨10, ?_, ?_⟩
      · simp only [hardAttach, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨by change (2 : Fin 5) ≠ 0; decide, rfl⟩
      · rw [h10]; rcases co with h | h <;> rw [h] <;> decide
  funext j k
  have hj := hin j
  simp only [GE.MomSub.comp, hardSub, GE.MomSub.id, GE.tgtSub, hj]
  by_cases h : j = k
  · subst h
    rw [Finset.sum_eq_single j (by intro m _ hm; simp [hm]) (by simp),
      Finset.sum_eq_single j (by intro m _ hm; simp [hm]) (by simp),
      Finset.sum_eq_single j (by intro m _ hm; simp [hm]) (by simp)]
    simp
  · simp only [h, ite_false]
    congr 1 <;> refine Finset.sum_eq_zero fun m _ => ?_ <;> by_cases h1 : j = m
    all_goals first
      | (subst h1; simp [h]; done)
      | (simp [h1]; done)

/-- **[R.15a.3.p3.s58]** The pre-integrand of the residue term on `antiSelfEnergyCutRight`, labels summed. -/
theorem struckAntiRight_pre_exact (f : Fin th.nf) (t : GE.Term (antiSelfEnergyCutRight f)) (hp : t.pairProj = []) (hpdf : t.kin.pdf = none)
    (hft : t.factorTerm = t) (hins : ∀ h, t.ins h = 1) (hres : t.res = GE.struckRules (5 : Fin 12) (11 : Fin 12) (8 : Fin 12) (9 : Fin 12))
    (hg : ∀ h, t.gnum h = .feynman) (hξ : t.kin.gaugeParam = 1) (hb : t.blobMap = none)
    (hl : ∀ h h' : Fin 12, t.lsub h = t.lsub h') (H : GE.HardSplit (antiSelfEnergyCutRight f)) (η : ℝ) (m : LC) (hx : H.extra = true)
    (hl0 : H.lsq = 0) (m0 : t.vertexMom 0 H.loops = m) (m1 : t.vertexMom 1 H.loops = GE.lcNeg m) :
    GE.preIntegrandD t H η 4 =
      struckDen false ((t.kin.charge f : ℂ) ^ 2) (t.propMom 6 H.loops) (t.propMom 4 H.loops) η *
        struckFun false t.kin f m (DiracModel4.γ (GE.cvec (t.propMom 6 H.loops))) := by
  have hξ' : t.factorTerm.kin.gaugeParam = 1 := hξ
  have hs := sA_sum_amp f false t t.factorTerm hb H.loops m m0 m1
    (struckDen false ((t.kin.charge f : ℂ) ^ 2) (t.factorTerm.propMom 6 H.loops) (t.factorTerm.propMom 4 H.loops) η •
      struckBornK t.factorTerm.kin (DiracModel4.γ (GE.cvec (t.factorTerm.propMom 6 H.loops))))
  have key := (struckAntiRight_pre_none f t hp hpdf H hx hl0 η hins hres (hg 6) (hg 9) hξ' (hl 8 4) (hl 9 6)).trans (congrArg (struckPref * ·) hs)
  refine key.trans ?_
  have hk : t.factorTerm.kin = t.kin := congrArg GE.Term.kin hft
  have h6 : t.factorTerm.propMom 6 H.loops = t.propMom 6 H.loops := congrArg (fun z => GE.Term.propMom z 6 H.loops) hft
  have h4 : t.factorTerm.propMom 4 H.loops = t.propMom 4 H.loops := congrArg (fun z => GE.Term.propMom z 4 H.loops) hft
  rw [h6, h4, hk]
  refine (congrArg (fun z => struckPref * (FR.CF * z)) (ampFun_smul false t.kin f m _ _)).trans ?_
  rw [struckFun_apply]
  ring

/-- **[R.15a.3.p3.s58]** The same for the region term. -/
theorem struckAntiRight_pre_hard (f : Fin th.nf) (t : GE.Term (antiSelfEnergyCutRight f)) (hp : t.pairProj = [.quark 0 1]) (hpdf : t.kin.pdf = none)
    (hins : ∀ h, t.ins h = 1) (hres : t.res = GE.struckRules (5 : Fin 12) (11 : Fin 12) (8 : Fin 12) (9 : Fin 12)) (hg : ∀ h, t.gnum h = .feynman)
    (hξ : t.kin.gaugeParam = 1) (hb : t.blobMap = none) (h84 : t.lsub 8 = t.lsub 4) (h96 : t.lsub 9 = t.lsub 6)
    (H : GE.HardSplit (antiSelfEnergyCutRight f)) (η : ℝ) (m : LC) (hx : H.extra = true)
    (hl0 : H.lsq = 0) (m0 : t.vertexMom 0 H.loops = m) (m1 : t.vertexMom 1 H.loops = GE.lcNeg m) :
    GE.preIntegrandD t H η 4 =
      struckDen false ((t.kin.charge f : ℂ) ^ 2) (t.factorTerm.propMom 6 H.loops) (t.factorTerm.propMom 4 H.loops) η *
        struckFunHard false t.kin t.factorTerm.kin f m (DiracModel4.γ (GE.cvec (t.factorTerm.propMom 6 H.loops))) := by
  have hξ' : t.factorTerm.kin.gaugeParam = 1 := hξ
  have hs := sA_sum_amp f false t t.factorTerm hb H.loops m m0 m1
    ((struckDen false ((t.kin.charge f : ℂ) ^ 2) (t.factorTerm.propMom 6 H.loops) (t.factorTerm.propMom 4 H.loops) η *
      Matrix.trace (struckBornK t.factorTerm.kin (DiracModel4.γ (GE.cvec (t.factorTerm.propMom 6 H.loops))) *
        ((1 / 2 : ℂ) • GE.D4.γ (GE.cvec ⟨1, 0, 0⟩)))) • ((1 / 2 : ℂ) • GE.D4.γ (GE.cvec ⟨0, 1, 0⟩)))
  have key := (struckAntiRight_pre_target f t hp hpdf H hx hl0 η hins hres (hg 6) (hg 9) hξ' h84 h96).trans (congrArg (struckPref * ·) hs)
  refine key.trans ?_
  refine (congrArg (fun z => struckPref * (FR.CF * z)) (ampFun_smul false t.kin f m _ _)).trans ?_
  rw [struckFunHard_apply, projTr_eq_trace]
  ring

/-- **[R.15a.3.p3.s58] The input [R.15a.3.p3.s27] on `antiSelfEnergyCutRight` in Born form**, for the term [GE.19] and `T_{0}` of it:
`c = −16 π³ Q_f²`, for any routing with the gluon as chord and photon coefficient `1` on the cut line. -/
theorem struckAntiRight_input (hξ : th.gaugeParam = 1) (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf) (f : Fin th.nf)
    (i : StructFn) (x Q μr : ℝ) {R : GE.MomentumRouting (antiSelfEnergyCutRight f)} {o u : Fin (antiSelfEnergyCutRight f).g.loops}
    (B : GE.StruckBasis R (11 : Fin 12) (9 : Fin 12) u o) (hq : R.qCoeff (2 : Fin 12) = 1)
    (lu : List (GE.UVSub (antiSelfEnergyCutRight f))) {b : GE.Term (antiSelfEnergyCutRight f)}
    (hb : b = { GE.Term.base (GE.disKin th ct T i x Q μr) R with uvSub := lu }) :
    StruckInput b (GE.pairRegionTerm (Γ := antiSelfEnergyCutRight f) (.quark 0 1) {(0 : Fin 5)} b) u
      (-(16 * (Real.pi : ℂ) ^ 3 * ((GE.disKin th ct T i x Q μr).charge f : ℂ) ^ 2))
      (fun z => struckTree false (GE.disKin th ct T i x Q μr) f (R.loopCoeff (2 : Fin 12) o) (z ⟨o, B.ne.symm⟩))
      (fun z => struckTreeHard false T (factorKin (GE.disKin th ct T i x Q μr)) f (R.loopCoeff (2 : Fin 12) o)
        (z ⟨o, B.ne.symm⟩)) := by
  have hR : b.route = R := by rw [hb]; rfl
  have hk : b.kin = GE.disKin th ct T i x Q μr := by rw [hb]; rfl
  have hp : b.pairProj = [] := by rw [hb]; rfl
  have hins : ∀ h, b.ins h = 1 := by rw [hb]; exact fun _ => rfl
  have hg : ∀ h, b.gnum h = .feynman := by rw [hb]; exact fun _ => rfl
  have hv : ∀ v, b.vsub v = GE.MomSub.id _ := by rw [hb]; exact fun _ => rfl
  have hl : ∀ h, b.lsub h = GE.MomSub.id _ := by rw [hb]; exact fun _ => rfl
  have hh : b.hardPlus = none := by rw [hb]; rfl
  have hbm : b.blobMap = none := by rw [hb]; rfl
  have hft : b.factorTerm = b := by rw [hb]; rfl
  have hξ' : b.kin.gaugeParam = 1 := by rw [hk]; exact hξ
  have hpdf : b.kin.pdf = none := by rw [hk]; rfl
  have hT : b.kin.T = T := by rw [hk]; rfl
  have hL : (antiSelfEnergyCutRight f).g.loops = 2 := by simp [FGraph.loops]
  clear hb
  subst hR
  rw [← hk]
  have hne : o ≠ u := B.ne.symm
  set ρ := GE.struckRules (Γ := antiSelfEnergyCutRight f) (5 : Fin 12) (11 : Fin 12) (8 : Fin 12) (9 : Fin 12) with hρ
  set b₀ := GE.pairRegionTerm (Γ := antiSelfEnergyCutRight f) (.quark 0 1) {(0 : Fin 5)} b with hb₀
  obtain ⟨S, E, C⟩ := struckAntiRight_lines f b B hq
  have hs := struckAntiRight_hardSub' f B.two C.cu C.co
  have hL0 : ∀ h : Fin 12, (antiSelfEnergyCutRight f).g.vtx h ∉ ({(0 : Fin 5)} : Finset (Fin 5)) ∧
      (antiSelfEnergyCutRight f).g.vtx ((antiSelfEnergyCutRight f).g.pair h) ∉ ({(0 : Fin 5)} : Finset (Fin 5)) → b₀.lsub h = GE.tgtSub o := fun h hh => by
    change (if (antiSelfEnergyCutRight f).g.vtx h ∉ ({(0 : Fin 5)} : Finset (Fin 5)) ∧
      (antiSelfEnergyCutRight f).g.vtx ((antiSelfEnergyCutRight f).g.pair h) ∉ ({(0 : Fin 5)} : Finset (Fin 5)) then
      (hardSub b.route {(0 : Fin 5)}).comp (b.lsub h) else b.lsub h) = _
    rw [if_pos hh, hl, hs]
  have v0 : b₀.vsub 0 = GE.MomSub.id _ := by
    change (if (0 : Fin 5) ∈ ({(0 : Fin 5)} : Finset (Fin 5)) then b.vsub 0 else
      (hardSub b.route {(0 : Fin 5)}).comp (b.vsub 0)) = _
    rw [if_pos (Finset.mem_singleton_self _), hv]
  have hp₀ : b₀.pairProj = [.quark 0 1] := by
    change (if b.pairProj.isEmpty then [GE.PairProj.quark 0 1] else b.pairProj) = _
    rw [hp]; rfl
  have hg₀ : ∀ h, b₀.gnum h = .feynman := fun h => by
    simp only [hb₀, GE.pairRegionTerm, onShellHard, addPair, kGluonsExcept, momProj]
    split_ifs with hh
    · exfalso
      obtain ⟨h1, h2, -⟩ := hh
      revert h1 h2
      simp only [hardAttach, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      fin_cases h <;> simp [antiSelfEnergyCutRight, FieldKind.dual]
    · exact hg h
  have hlin := struckAntiRight_lines f (b₀.withRes ρ) B hq
  refine ⟨⟨_, struckAntiRight_struckSE' f b B, ae_of_all _ fun z => ?_⟩, ⟨_, struckAntiRight_struckSE' f b₀ B, ae_of_all _ fun z => ?_⟩⟩
  · refine (integral_congr_ae (ae_of_all _ fun l => congrArg (fun ℓ => uvLogCoeff (GE.uvBarInput _ u ℓ 0))
      (withHard_eq_update u z l 0))).trans ?_
    have h := struck_exact_form false false (t := b.withRes ρ) (f := f) S (struckAntiRight_lines f (b.withRes ρ) B hq).2.2 E hL
      (hv _) (hv _) hh (hl _) (hl _) (hl _)
      (struckAntiRight_pre_exact f (b.withRes ρ) hp hpdf (congrArg (fun y => GE.Term.withRes y ρ) hft) hins rfl hg hξ' hbm
        fun h h' => (hl h).trans (hl h').symm) (GE.withHard u z 0 0) 0
    rw [withHard_other hne] at h
    exact h
  · refine (integral_congr_ae (ae_of_all _ fun l => congrArg (fun ℓ => uvLogCoeff (GE.uvBarInput _ u ℓ 0))
      (withHard_eq_update u z l 0))).trans ?_
    have h := struck_target_form false false (t := b₀.withRes ρ) (f := f) hlin.1 hlin.2.2 hlin.2.1 hL v0 v0
      (C.region_hardPlus (.quark 0 1) {(0 : Fin 5)}) (hL0 2 (by simp)) (hL0 4 (by simp)) (hL0 6 (by simp))
      (K := factorKin b.kin) rfl
      (struckAntiRight_pre_hard f (b₀.withRes ρ) hp₀ hpdf hins rfl hg₀ hξ' hbm ((hL0 8 (by simp)).trans (hL0 4 (by simp)).symm)
        ((hL0 9 (by simp)).trans (hL0 6 (by simp)).symm)) (GE.withHard u z 0 0) 0
    rw [withHard_other hne, show (b₀.withRes ρ).kin.T = T from hT] at h
    exact h

end DISFact
