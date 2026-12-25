import DISFact.Assembly.UVVertexTreeForm
import DISFact.Assembly.UVVertexTreeColor

/-!
# [R.15a.3.p2.v198], [R.15a.3.p2.v199] The tree value on `vertexLeft` (B62 V11, step 4)

`c (∫B − ∫T₀B) = π⁻¹ C_F 3!6!/(5!12!) · (Born − T₀ Born)` [R.15a.3.p2.v186]. `B` and `T₀B` at an outer
point have the closed form of [R.15a.3.p2.v197]; the label sum is [R.15a.3.p2.v195].
-/

namespace DISFact.CtGraphs

open DISFact.GE MeasureTheory

variable {th : QCDTheory}

/-- **[R.15a.3.p2.v198a]** `c = 16 π³ e²`. -/
theorem vertexLeftC_eq (f : Fin th.nf) (b : Term (vertexLeft f)) :
    vertexLeftC f b = 16 * (Real.pi : ℂ) ^ 3 * (b.factorTerm.kin.charge f : ℂ) ^ 2 := by
  have hI4 : Complex.I ^ 4 = 1 := Complex.I_pow_four
  have h8 : Complex.I ^ 8 = 1 := by rw [show 8 = 4 * 2 by norm_num, pow_mul, hI4, one_pow]
  unfold vertexLeftC vertexLeftKappa
  push_cast
  ring_nf
  simp only [h8]
  ring

/-- **[R.15a.3.p2.v198b]** `vertexLeft` has no closed fermion loop. -/
theorem vertexLeftPref_eq (f : Fin th.nf) : vertexLeftPref f =
    1 / ((Nat.factorial 5 * Nat.factorial 12 : ℕ) : ℂ) * (1 / (4 * Real.pi : ℂ)) := by
  have h : closedFermionLoops (Γ := vertexLeft f) = 0 :=
    closedFermionLoops_eq_zero_of_oneWay (a := false) (fun h => by
      fin_cases h <;> simp (config := {decide := true})
        [walkQuark, nextQuark, findField, hList, List.finRange_succ, List.filter]) rfl
  rw [vertexLeftPref, h, pow_zero, mul_one, Nat.cast_mul]

/-- **[R.15a.3.p2.v198c]** The target legs `0`, `1` of `vertexLeft` carry `p₇ − q` and its negative. -/
theorem vertexLeft_target_coeffs {nf : ℕ} (f : Fin nf) (R : MomentumRouting (vertexLeft f)) :
    (∀ j, R.loopCoeff 0 j = R.loopCoeff 7 j) ∧ (∀ j, R.loopCoeff 1 j = -R.loopCoeff 7 j) ∧
      R.qCoeff 0 = R.qCoeff 7 + -1 ∧ R.qCoeff 1 = -(R.qCoeff 7 + -1) := by
  have hF := fun x j => (vertexLeftQFrame false f).eq _ (R.conserved j) x
  have h0 := R.cons_q 0
  have h2 := R.cons_q 2
  have p1 := R.pair_q 1
  have p7 := R.pair_q 7
  simp [FGraph.halfEdgesAt, Finset.sum_filter, Fin.sum_univ_succ, qSource] at h0 h2 p1 p7
  refine ⟨fun j => ?_, fun j => ?_, by omega, by omega⟩
  · have h : R.loopCoeff 0 j = 1 * R.loopCoeff 7 j + 0 * R.loopCoeff 2 j := hF 0 j
    rw [h]; ring
  · have h : R.loopCoeff 1 j = -1 * R.loopCoeff 7 j + 0 * R.loopCoeff 2 j := hF 1 j
    rw [h]; ring

/-- **[R.15a.3.p2.v198d]** The target-leg momenta at the frame point `ℓ_o⁺ = P`. -/
theorem vertexLeft_target_moms (f : Fin th.nf) (t : Term (vertexLeft f)) (hv : t.vsub 0 = MomSub.id _)
    {o u : Fin (vertexLeft f).g.loops} (hC : Centre (vertexLeftQFrame false f) t.route 1 o u)
    (hq : t.route.qCoeff 7 = 1) (ℓ : LoopMomenta (vertexLeft f)) (P : ℝ) {s : ℝ}
    (hs : (t.route.loopCoeff 7 o : ℝ) = s) :
    t.vertexMom 0 (frameLoops o u ℓ 0 P 0) = ⟨s * P, s * (ℓ o).1, s • (ℓ o).2⟩ ∧
      t.vertexMom 1 (frameLoops o u ℓ 0 P 0) = lcNeg ⟨s * P, s * (ℓ o).1, s • (ℓ o).2⟩ := by
  obtain ⟨a0, a1, q0, q1⟩ := vertexLeft_target_coeffs f t.route
  have hcu : t.route.loopCoeff 7 u = 0 := hC.cu
  have Lo : frameLoops o u ℓ 0 P 0 o = ⟨P, (ℓ o).1, (ℓ o).2⟩ := by simp [frameLoops]
  have e0 : (vertexLeft f).g.vtx 0 = 0 := rfl
  have e1 : (vertexLeft f).g.vtx 1 = 0 := rfl
  constructor
  · rw [Term.vertexMom, e0, hv, MomSub.id_apply, lineMomentum_two _ _ _ hC.ne hC.all, a0, a0, q0, hq, hcu, Lo, hs]
    simp
  · rw [Term.vertexMom, e1, hv, MomSub.id_apply, lineMomentum_two _ _ _ hC.ne hC.all, a1, a1, q1, hq, hcu, Lo]
    simp [lcNeg, hs]

/-- **[R.15a.3.p2.v198e]** `B` at an outer point: the handbag integrand at the on-shell cut momentum. -/
theorem vertexLeftTree_eq (f : Fin th.nf) (b : Term (vertexLeft f)) (hb : b.blobMap = none)
    (hl : b.lsub 7 = MomSub.id _) (hv : b.vsub 0 = MomSub.id _) (hk : b.factorTerm.kin = b.kin)
    {o u : Fin (vertexLeft f).g.loops} (hC : Centre (vertexLeftQFrame false f) b.route 1 o u)
    (hq : b.route.qCoeff 7 = 1) (ℓ : LoopMomenta (vertexLeft f)) {s : ℝ} (hs : (b.route.loopCoeff 7 o : ℝ) = s) :
    vertexLeftTree f b o u ℓ = vtxTreePref * ((LF.cutFactor (s * (ℓ o).1 + b.kin.q.minus) : ℂ) *
      bornAmpSum true b.kin f ⟨LF.onShellMinus (s * (ℓ o).1 + b.kin.q.minus) (s • (ℓ o).2), s * (ℓ o).1 + b.kin.q.minus, s • (ℓ o).2⟩) := by
  have hss : s * s = 1 := by
    have : b.route.loopCoeff 7 o = 1 ∨ b.route.loopCoeff 7 o = -1 := hC.co
    rcases this with h | h <;> rw [← hs, h] <;> norm_num
  have hcu : b.route.loopCoeff 7 u = 0 := hC.cu
  have hP : exactPlus b 7 o ℓ = s * (LF.onShellMinus (s * (ℓ o).1 + b.kin.q.minus) (s • (ℓ o).2) - b.kin.q.plus) := by
    simp only [exactPlus, hs, hq, Int.cast_one, one_mul]
  have hF : exactFactor b 7 o ℓ = ((2 * Real.pi : ℂ) ^ 8)⁻¹ * (LF.cutFactor (s * (ℓ o).1 + b.kin.q.minus) : ℂ) := by
    have hL : (vertexLeft f).g.loops = 2 := by simp [FGraph.loops]
    simp only [exactFactor, hs, hq, Int.cast_one, one_mul, hL]
  obtain ⟨m0, m1⟩ := vertexLeft_target_moms f b hv hC hq ℓ (exactPlus b 7 o ℓ) hs
  rw [vertexLeftTree, hF, vertexLeftEntry, entryFun_apply]
  rw [vL_sum_amp f b b.factorTerm hb _ _ m0 m1]
  have Lo : frameLoops o u ℓ 0 (exactPlus b 7 o ℓ) 0 o = ⟨exactPlus b 7 o ℓ, (ℓ o).1, (ℓ o).2⟩ := by simp [frameLoops]
  generalize LF.onShellMinus (s * (ℓ o).1 + b.kin.q.minus) (s • (ℓ o).2) = w at hP ⊢
  have hp : b.factorTerm.propMom 7 (frameLoops o u ℓ 0 (exactPlus b 7 o ℓ) 0) =
      ⟨w, s * (ℓ o).1 + b.kin.q.minus, s • (ℓ o).2⟩ := by
    have hl' : b.factorTerm.lsub 7 = MomSub.id _ := hl
    have hr' : b.factorTerm.route = b.route := rfl
    rw [Term.propMom, hl', MomSub.id_apply, hk, hr', lineMomentum_two _ _ _ hC.ne hC.all, hq, hcu, Lo, hs, hP]
    have : s * (s * (w - b.kin.q.plus)) + b.kin.q.plus = w := by linear_combination (w - b.kin.q.plus) * hss
    simp [this, Kin.q_perp]
  have hm : (⟨s * exactPlus b 7 o ℓ, s * (ℓ o).1, s • (ℓ o).2⟩ : LC) =
      lcAdd ⟨w, s * (ℓ o).1 + b.kin.q.minus, s • (ℓ o).2⟩ (lcZsmul (-1) b.kin.q) := by
    have : s * (s * (w - b.kin.q.plus)) = w + -b.kin.q.plus := by linear_combination (w - b.kin.q.plus) * hss
    rw [hP, this]
    simp [lcAdd, lcZsmul, Kin.q_perp]
  rw [vertexLeftTreeMat_eq f b o u ℓ _ hp.symm, hk, crossBorn_eq_handbagMat, hm]
  simp only [bornAmpSum, vtxTreePref, vertexLeftPref_eq]
  ring

/-- **[R.15a.3.p2.v198f]** `T_{0} B` at an outer point: hard trace times the tree density at the target leg. -/
theorem vertexLeftTreeHard_density (f : Fin th.nf) (t : Term (vertexLeft f)) (hb : t.blobMap = none)
    (hv : t.vsub 0 = MomSub.id _) {o u : Fin (vertexLeft f).g.loops}
    (hC : Centre (vertexLeftQFrame false f) t.route 1 o u) (hq : t.route.qCoeff 7 = 1)
    (hl7 : ∀ L, (t.factorTerm.lsub 7).apply L o = ⟨(L o).plus, 0 * (L o).minus, (0 : ℝ) • (L o).perp⟩)
    (ℓ : LoopMomenta (vertexLeft f)) {s : ℝ} (hs : (t.route.loopCoeff 7 o : ℝ) = s) {K : Kin th.nf}
    (hK : t.factorTerm.kin = K) :
    vertexLeftTreeHard f t o u ℓ = vtxTreePref * ((LF.cutFactor K.q.minus : ℂ) * projTr (handbagMat K 4 ⟨0, K.q.minus, 0⟩) *
        flowDensity true t.kin.T f ⟨-K.q.plus, s * (ℓ o).1, s • (ℓ o).2⟩) := by
  have hss : s * s = 1 := by
    have : t.route.loopCoeff 7 o = 1 ∨ t.route.loopCoeff 7 o = -1 := hC.co
    rcases this with h | h <;> rw [← hs, h] <;> norm_num
  have hL : (vertexLeft f).g.loops = 2 := by simp [FGraph.loops]
  have hm := vertexLeft_hard_cut_mom f t.factorTerm hC hl7 ℓ
  rw [show t.factorTerm.route = t.route from rfl, hq, hs, hK, Int.cast_one, one_mul, one_mul] at hm
  obtain ⟨m0, m1⟩ := vertexLeft_target_moms f t hv hC hq ℓ (-(s * K.q.plus)) hs
  have hz : s * -(s * K.q.plus) = -K.q.plus := by linear_combination (-K.q.plus) * hss
  rw [hz] at m0 m1
  have hS := vL_sum_amp f t t.factorTerm hb _ _ m0 m1 ((1 / 2 : ℂ) • D4.γ (cvec ⟨0, 1, 0⟩))
  rw [(sum_handbagAmp_gammaPlus _ _ _).1] at hS
  unfold vertexLeftTreeHard
  dsimp only
  rw [hK, hs, hq, Int.cast_one, one_mul, vertexLeftTreeMat_eq f t o u ℓ _ hm.symm, hK, crossBorn_eq_handbagMat,
    vertexLeftHardFactor, hK, hq, hL, Int.cast_one, one_mul, projTr_eq_trace]
  have hS' : tgtSum (Finset.univ.filter fun σ : Assign (vertexLeft f) => tgtSpinOnly σ)
      (fun σ => colorFactorD t.factorTerm σ * targetFactor t σ (frameLoops o u ℓ 0 (-(s * K.q.plus)) 0) 0)
      (fun σ => spin4 ((vertexLeft f).g.field 1) (σ 1).1) (fun σ => spin4 ((vertexLeft f).g.field 0) (σ 0).1) =
        FR.CF * flowDensity true t.kin.T f ⟨-K.q.plus, s * (ℓ o).1, s • (ℓ o).2⟩ := hS
  rw [vertexLeftTrace, traceFun_eq_tgtSum, hS', vtxTreePref, vertexLeftPref_eq]
  ring

/-- **[R.15a.3.p2.v199a]** The outer loops of `vertexLeft` without `u`. -/
theorem withHard_other {nf : ℕ} {Γ : CutGraph nf} {o u : Fin Γ.g.loops} (hne : o ≠ u)
    (z : {k // k ≠ u} → LF.Momentum) : withHard u z 0 0 o = z ⟨o, hne⟩ := by
  simp [withHard, hne]

/-- **[R.15a.3.p2.v199b]** The structural facts of `T_{0} b` for the bare term `b`. -/
theorem vertexLeftT0_facts (f : Fin th.nf) (k : Kin th.nf) (R : MomentumRouting (vertexLeft f))
    (l : List (UVSub (vertexLeft f))) :
    let t := vertexLeftT0 f { Term.base k R with uvSub := l }
    t.route = R ∧ t.kin = k ∧ t.factorTerm.kin = factorKin k ∧ t.blobMap = none ∧ t.vsub 0 = MomSub.id _ :=
  ⟨rfl, rfl, rfl, rfl, (vertexLeft_region_marks f (.quark 0 1) { Term.base k R with uvSub := l }).2.2.2.1⟩

/-- **[R.15a.3.p2.v199] The tree value on `vertexLeft`:** [R.15a.3.p2.v186] holds, for every structure function and all
kinematics. -/
theorem vertexLeftTreeValue (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf) (i : StructFn) (x Q μr : ℝ)
    (f : Fin th.nf) : VertexLeftTreeValue ct T i x Q μr f := by
  intro R o u hC hq b
  obtain ⟨r1, r2, r3, r4, r5⟩ := vertexLeftT0_facts f (disKin th ct T i x Q μr) R (uvSubsOf R)
  have hl7 : ∀ L, ((vertexLeftT0 f b).factorTerm.lsub 7).apply L o =
      ⟨(L o).plus, 0 * (L o).minus, (0 : ℝ) • (L o).perp⟩ := fun L =>
    (vertexLeft_target_lsub f b (fun _ => rfl) hC 7 (by simp) L).1
  have hs : (R.loopCoeff 7 o : ℝ) = 1 ∨ (R.loopCoeff 7 o : ℝ) = -1 := by
    have : R.loopCoeff 7 o = 1 ∨ R.loopCoeff 7 o = -1 := hC.co
    rcases this with h | h <;> simp [h]
  refine treeValue_of_forms ct T true f i x Q μr rfl (⟨o, hC.ne⟩ : {k // k ≠ u})
    (fun i => Subtype.ext ((hC.all i.1).resolve_right i.2)) hs (vertexLeftC_eq f b) (fun z => ?_) fun z => ?_
  · have h := vertexLeftTree_eq f b rfl rfl rfl rfl hC hq.2.2.2 (withHard u z 0 0) rfl
    rw [withHard_other hC.ne] at h
    exact h
  · have h := vertexLeftTreeHard_density f (vertexLeftT0 f b) r4 r5 (r1.symm ▸ hC) (r1.symm ▸ hq.2.2.2) hl7
      (withHard u z 0 0) rfl r3
    rw [withHard_other hC.ne, r2] at h
    exact h

/-- **[R.15a.3.p2.v199c] The input on `vertexLeft`** [R.15a.3.p2.v185], without a tree value hypothesis. -/
theorem vertexInput_vertexLeft' (hξ : th.gaugeParam = 1) (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf)
    (f : Fin th.nf) (i : StructFn) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) {Q : ℝ} (hQ : Q ≠ 0) (μr : ℝ) :
    VertexInput ct T i x Q μr f 0 :=
  vertexInput_vertexLeft hξ ct T f i hx0 hx1 hQ μr (vertexLeftTreeValue ct T i x Q μr f)

end DISFact.CtGraphs
