import DISFact.Assembly.UVVertexTreeInt
import DISFact.Assembly.UVVertexTreeColor
import DISFact.Assembly.UVVertexSideSum

/-!
# [R.15a.3.p2.v196]–[R.15a.3.p2.v199] The tree value on `vertexLeft` (B62 V11, step 4)

`c (∫B − ∫T₀B) = π⁻¹ C_F 3!6!/(5!12!) · (Born − T₀ Born)` [R.15a.3.p2.v186]. `B` and `T₀B` separately: the label sum is
[R.15a.3.p2.v195], the outer integrals are [R.15a.3.p2.v190], [R.15a.3.p2.v191], the Born values [R.15a.3.p2.v124e].
-/

namespace DISFact.CtGraphs

open DISFact.GE MeasureTheory

variable {th : QCDTheory}

/-! ### Graph independent parts -/

/-- **[R.15a.3.p2.v196a]** The tree matrix at `d = 4` is the Born matrix of the handbag. -/
theorem crossBorn_eq_handbagMat {nf : ℕ} (k : Kin nf) (v : LC) :
    crossBorn (photonSplit 4 k.projectorP k.q k.Q k.i) (DiracModel4.γ (cvec k.projectorP)) (DiracModel4.γ (cvec v)) =
      handbagMat k 4 v := by
  simp only [crossBorn, handbagMat, photonChainMat, smul_smul]
  congr 2
  ring

/-- **[R.15a.3.p2.v196b]** The cut factor in the form of [R.15a.3.p2.v122b]. -/
theorem cutFactor_eq_ite (y : ℝ) : LF.cutFactor y = Real.pi * (if 0 < y then 1 else 0) / |y| := by
  unfold LF.cutFactor
  split_ifs with h
  · rw [abs_of_pos h, mul_one]
  · simp

/-- **[R.15a.3.p2.v196c]** The handbag sum with `γ⁺/2` is the tree density. -/
theorem sum_handbagAmp_gammaPlus {nf : ℕ} (k : Kin nf) (f : Fin nf) (m : LC) :
    ∑ x : Fin 3 × Fin 4 × Fin 4, handbagAmp k f m m x * ((1 / 2 : ℂ) • D4.γ (cvec ⟨0, 1, 0⟩)) x.2.2 x.2.1 =
      k.T.treeQuarkDensity f m := by
  rw [show D4.γ (cvec ⟨0, 1, 0⟩) = gammaPlus from gamma_cvec_n_eq_gammaPlus, TargetSubgraph.treeQuarkDensity,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _

/-- **[R.15a.3.p2.v196d]** The constants of `B`: `16π³ (2π)⁻⁸ = π⁻¹ (2π)⁻⁴`. -/
theorem tree_const_exact (M N e C X : ℂ) (hM : M ≠ 0) :
    16 * (Real.pi : ℂ) ^ 3 * e ^ 2 * (((2 * Real.pi : ℂ) ^ 8)⁻¹ * (1 / N * (1 / (4 * Real.pi : ℂ)) * C) * X) =
      (Real.pi : ℂ)⁻¹ * (C * M / N) * (((2 * Real.pi : ℂ) ^ 4)⁻¹ * (1 / M * (1 / (4 * Real.pi : ℂ))) * (e ^ 2 * X)) := by
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  by_cases hN : N = 0
  · simp [hN]
  field_simp
  ring

/-- **[R.15a.3.p2.v196e]** The projected functional [R.15a.3.p2.v98b2] is a product. -/
theorem traceFun_eq_tgtSum {ι : Type*} (c : ℂ) (S : Finset ι) (w : ι → ℂ) (i j : ι → Fin 4)
    (M : Matrix (Fin 4) (Fin 4) ℂ) : traceFun c S w i j M =
      c * tgtSum S w i j * Matrix.trace (M * ((1 / 2 : ℂ) • D4.γ (cvec ⟨1, 0, 0⟩))) := by
  simp only [traceFun, LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.mulRight_apply,
    Matrix.traceLinearMap_apply, smul_eq_mul]

/-! ### `vertexLeft` -/

/-- **[R.15a.3.p2.v197a]** `c = 16 π³ e²`. -/
theorem vertexLeftC_eq (f : Fin th.nf) (b : Term (vertexLeft f)) :
    vertexLeftC f b = 16 * (Real.pi : ℂ) ^ 3 * (b.factorTerm.kin.charge f : ℂ) ^ 2 := by
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have hI4 : Complex.I ^ 4 = 1 := Complex.I_pow_four
  have h8 : Complex.I ^ 8 = 1 := by rw [show 8 = 4 * 2 by norm_num, pow_mul, hI4, one_pow]
  unfold vertexLeftC vertexLeftKappa
  push_cast
  ring_nf
  simp only [h8, hI4, hI2]
  try ring

/-- **[R.15a.3.p2.v197b]** `vertexLeft` has no closed fermion loop. -/
theorem vertexLeftPref_eq (f : Fin th.nf) : vertexLeftPref f =
    1 / ((Nat.factorial 5 * Nat.factorial 12 : ℕ) : ℂ) * (1 / (4 * Real.pi : ℂ)) := by
  have h : closedFermionLoops (Γ := vertexLeft f) = 0 :=
    closedFermionLoops_eq_zero_of_acyclic fun h => by
      fin_cases h <;> simp (config := {decide := true})
        [walkQuark, nextQuark, findField, hList, List.finRange_succ, List.filter, FieldKind.dual]
  rw [vertexLeftPref, h, pow_zero, mul_one, Nat.cast_mul]

/-- **[R.15a.3.p2.v197c]** The target legs `0`, `1` of `vertexLeft` carry `p₇ − q` and its negative. -/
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

/-- **[R.15a.3.p2.v197d]** The target-leg momenta at the frame point `ℓ_o⁺ = P`. -/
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

/-- **[R.15a.3.p2.v198a]** `B` at an outer point: the handbag integrand at the on-shell cut momentum. -/
theorem vertexLeftTree_eq (f : Fin th.nf) (b : Term (vertexLeft f)) (hb : b.blobMap = none)
    (hl : b.lsub 7 = MomSub.id _) (hv : b.vsub 0 = MomSub.id _) (hk : b.factorTerm.kin = b.kin)
    {o u : Fin (vertexLeft f).g.loops} (hC : Centre (vertexLeftQFrame false f) b.route 1 o u)
    (hq : b.route.qCoeff 7 = 1) (ℓ : LoopMomenta (vertexLeft f)) {s : ℝ} (hs : (b.route.loopCoeff 7 o : ℝ) = s) :
    let Φ : LC → ℂ := fun p => ∑ x : Fin 3 × Fin 4 × Fin 4,
      handbagAmp b.kin f (lcAdd p (lcZsmul (-1) b.kin.q)) (lcAdd p (lcZsmul (-1) b.kin.q)) x *
        handbagMat b.kin 4 p x.2.2 x.2.1
    vertexLeftTree f b o u ℓ = ((2 * Real.pi : ℂ) ^ 8)⁻¹ * (vertexLeftPref f * FR.CF) *
      ((LF.cutFactor (s * (ℓ o).1 + b.kin.q.minus) : ℂ) *
        Φ ⟨LF.onShellMinus (s * (ℓ o).1 + b.kin.q.minus) (s • (ℓ o).2), s * (ℓ o).1 + b.kin.q.minus, s • (ℓ o).2⟩) := by
  intro Φ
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
  simp only [Φ]
  ring

/-- **[R.15a.3.p2.v198b]** `T_{0} B` at an outer point: hard trace times the tree density at the target leg. -/
theorem vertexLeftTreeHard_density (f : Fin th.nf) (t : Term (vertexLeft f)) (hb : t.blobMap = none)
    (hv : t.vsub 0 = MomSub.id _) {o u : Fin (vertexLeft f).g.loops}
    (hC : Centre (vertexLeftQFrame false f) t.route 1 o u) (hq : t.route.qCoeff 7 = 1)
    (hl7 : ∀ L, (t.factorTerm.lsub 7).apply L o = ⟨(L o).plus, 0 * (L o).minus, (0 : ℝ) • (L o).perp⟩)
    (ℓ : LoopMomenta (vertexLeft f)) {s : ℝ} (hs : (t.route.loopCoeff 7 o : ℝ) = s) {K : Kin th.nf}
    (hK : t.factorTerm.kin = K) :
    vertexLeftTreeHard f t o u ℓ = ((2 * Real.pi : ℂ) ^ 8)⁻¹ * (vertexLeftPref f * FR.CF) *
      ((LF.cutFactor K.q.minus : ℂ) * projTr (handbagMat K 4 ⟨0, K.q.minus, 0⟩) *
        t.kin.T.treeQuarkDensity f ⟨-K.q.plus, s * (ℓ o).1, s • (ℓ o).2⟩) := by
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
  rw [sum_handbagAmp_gammaPlus] at hS
  unfold vertexLeftTreeHard
  dsimp only
  rw [hK, hs, hq, Int.cast_one, one_mul, vertexLeftTreeMat_eq f t o u ℓ _ hm.symm, hK, crossBorn_eq_handbagMat,
    vertexLeftHardFactor, hK, hq, hL, Int.cast_one, one_mul, projTr_eq_trace]
  have hS' : tgtSum (Finset.univ.filter fun σ : Assign (vertexLeft f) => tgtSpinOnly σ)
      (fun σ => colorFactorD t.factorTerm σ * targetFactor t σ (frameLoops o u ℓ 0 (-(s * K.q.plus)) 0) 0)
      (fun σ => spin4 ((vertexLeft f).g.field 1) (σ 1).1) (fun σ => spin4 ((vertexLeft f).g.field 0) (σ 0).1) =
        FR.CF * t.kin.T.treeQuarkDensity f ⟨-K.q.plus, s * (ℓ o).1, s • (ℓ o).2⟩ := hS
  rw [vertexLeftTrace, traceFun_eq_tgtSum, hS']
  ring

/-- **[R.15a.3.p2.v199a]** The outer loops of `vertexLeft` without `u`. -/
theorem withHard_other {nf : ℕ} {Γ : CutGraph nf} {o u : Fin Γ.g.loops} (hne : o ≠ u)
    (z : {k // k ≠ u} → LF.Momentum) : withHard u z 0 0 o = z ⟨o, hne⟩ := by
  simp [withHard, hne]

/-- **[R.15a.3.p2.v199b]** `c ∫B` is `π⁻¹ C_F 3!6!/(5!12!)` times the Born value. -/
theorem vertexLeft_integral_tree (f : Fin th.nf) (b : Term (vertexLeft f)) (hb : b.blobMap = none)
    (hl : b.lsub 7 = MomSub.id _) (hv : b.vsub 0 = MomSub.id _) (hk : b.factorTerm.kin = b.kin)
    {o u : Fin (vertexLeft f).g.loops} (hC : Centre (vertexLeftQFrame false f) b.route 1 o u)
    (hq : b.route.qCoeff 7 = 1) :
    vertexLeftC f b * ∫ z : {k // k ≠ u} → LF.Momentum, vertexLeftTree f b o u (withHard u z 0 0) =
      (Real.pi : ℂ)⁻¹ * (FR.CF * ((Nat.factorial 3 * Nat.factorial 6 : ℕ) : ℂ) /
        ((Nat.factorial 5 * Nat.factorial 12 : ℕ) : ℂ)) * (handbagConst * ∫ p, ctCurrentVal b.kin f 4 p) := by
  have hs : (b.route.loopCoeff 7 o : ℝ) = 1 ∨ (b.route.loopCoeff 7 o : ℝ) = -1 := by
    have : b.route.loopCoeff 7 o = 1 ∨ b.route.loopCoeff 7 o = -1 := hC.co
    rcases this with h | h <;> simp [h]
  have hi : ∀ i : {k // k ≠ u}, i = ⟨o, hC.ne⟩ := fun i => Subtype.ext ((hC.all i.1).resolve_right i.2)
  have e := fun z : {k // k ≠ u} → LF.Momentum => vertexLeftTree_eq f b hb hl hv hk hC hq (withHard u z 0 0) rfl
  simp only [withHard_other hC.ne] at e
  simp only [e]
  rw [integral_const_mul, integral_exact_cut (⟨o, hC.ne⟩ : {k // k ≠ u}) hi hs b.kin.q.minus
    (fun p => ∑ x : Fin 3 × Fin 4 × Fin 4,
      handbagAmp b.kin f (lcAdd p (lcZsmul (-1) b.kin.q)) (lcAdd p (lcZsmul (-1) b.kin.q)) x *
        handbagMat b.kin 4 p x.2.2 x.2.1)]
  have hI : ∫ p, ctCurrentVal b.kin f 4 p = (b.kin.charge f : ℂ) ^ 2 * ∫ p : LF.Momentum, (LF.cutFactor p.1 : ℂ) *
      ∑ x : Fin 3 × Fin 4 × Fin 4, handbagAmp b.kin f (lcAdd (LF.onShell p) (lcZsmul (-1) b.kin.q))
        (lcAdd (LF.onShell p) (lcZsmul (-1) b.kin.q)) x * handbagMat b.kin 4 (LF.onShell p) x.2.2 x.2.1 := by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    simp only [ctCurrentVal, legMom, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by ring
  rw [hI, vertexLeftC_eq, hk, vertexLeftPref_eq, handbagConst, ← Nat.cast_mul]
  exact tree_const_exact _ _ _ _ _ (Nat.cast_ne_zero.2 (Nat.mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _)))

/-- **[R.15a.3.p2.v199c]** `c ∫T₀B` is `π⁻¹ C_F 3!6!/(5!12!)` times the projected Born value. -/
theorem vertexLeft_integral_treeHard (f : Fin th.nf) (b t : Term (vertexLeft f)) (k : Kin th.nf)
    (hbk : b.factorTerm.kin.charge = k.charge) (htk : t.kin.T = k.T) (hK : t.factorTerm.kin = factorKin k)
    (hb : t.blobMap = none) (hv : t.vsub 0 = MomSub.id _)
    {o u : Fin (vertexLeft f).g.loops} (hC : Centre (vertexLeftQFrame false f) t.route 1 o u)
    (hq : t.route.qCoeff 7 = 1)
    (hl7 : ∀ L, (t.factorTerm.lsub 7).apply L o = ⟨(L o).plus, 0 * (L o).minus, (0 : ℝ) • (L o).perp⟩) :
    vertexLeftC f b * ∫ z : {k // k ≠ u} → LF.Momentum, vertexLeftTreeHard f t o u (withHard u z 0 0) =
      (Real.pi : ℂ)⁻¹ * (FR.CF * ((Nat.factorial 3 * Nat.factorial 6 : ℕ) : ℂ) /
        ((Nat.factorial 5 * Nat.factorial 12 : ℕ) : ℂ)) *
          (((2 * Real.pi : ℂ) ^ 4)⁻¹ * ∫ p, bornTargetVal k f (k.T.treeQuarkDensity f) 4 p) := by
  have hs : (t.route.loopCoeff 7 o : ℝ) = 1 ∨ (t.route.loopCoeff 7 o : ℝ) = -1 := by
    have : t.route.loopCoeff 7 o = 1 ∨ t.route.loopCoeff 7 o = -1 := hC.co
    rcases this with h | h <;> simp [h]
  have hi : ∀ i : {k // k ≠ u}, i = ⟨o, hC.ne⟩ := fun i => Subtype.ext ((hC.all i.1).resolve_right i.2)
  have e := fun z : {k // k ≠ u} → LF.Momentum =>
    vertexLeftTreeHard_density f t hb hv hC hq hl7 (withHard u z 0 0) rfl hK
  simp only [withHard_other hC.ne, htk] at e
  simp only [e]
  rw [integral_const_mul, integral_const_mul,
    integral_target_cut (⟨o, hC.ne⟩ : {k // k ≠ u}) hi hs k.q.minus
      (fun m v => k.T.treeQuarkDensity f ⟨-(factorKin k).q.plus, m, v⟩)]
  have hI : ∫ p, bornTargetVal k f (k.T.treeQuarkDensity f) 4 p =
      1 / ((Nat.factorial 3 * Nat.factorial 6 : ℕ) : ℂ) * (1 / (4 * Real.pi : ℂ)) * ((k.charge f : ℂ) ^ 2 *
        ((LF.cutFactor (factorKin k).q.minus : ℂ) *
          projTr (handbagMat (factorKin k) 4 ⟨0, (factorKin k).q.minus, 0⟩) *
        ∫ p : LF.Momentum, ((|‖p.2‖ ^ 2 / 2 * (-(p.1 ^ 2)⁻¹)| : ℝ) : ℂ) *
          k.T.treeQuarkDensity f ⟨-(factorKin k).q.plus, ‖p.2‖ ^ 2 / 2 * p.1⁻¹ + -k.q.minus, p.2⟩)) := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    have hp : projTr (((k.charge f : ℂ) ^ 2) • handbagMat (factorKin k) 4 ⟨0, (factorKin k).q.minus, 0⟩) =
        (k.charge f : ℂ) ^ 2 * projTr (handbagMat (factorKin k) 4 ⟨0, (factorKin k).q.minus, 0⟩) := by
      have := projTr_add_smul ((k.charge f : ℂ) ^ 2) 0 (handbagMat (factorKin k) 4 ⟨0, (factorKin k).q.minus, 0⟩) 0
      simpa using this
    simp only [bornTargetVal, hp, cutFactor_eq_ite, Complex.ofReal_mul, Nat.cast_mul]
    ring
  rw [hI, vertexLeftC_eq, hbk, vertexLeftPref_eq]
  have := tree_const_exact ((Nat.factorial 3 * Nat.factorial 6 : ℕ) : ℂ) ((Nat.factorial 5 * Nat.factorial 12 : ℕ) : ℂ)
    (k.charge f : ℂ) FR.CF ((LF.cutFactor (factorKin k).q.minus : ℂ) *
          projTr (handbagMat (factorKin k) 4 ⟨0, (factorKin k).q.minus, 0⟩) *
        ∫ p : LF.Momentum, ((|‖p.2‖ ^ 2 / 2 * (-(p.1 ^ 2)⁻¹)| : ℝ) : ℂ) *
          k.T.treeQuarkDensity f ⟨-(factorKin k).q.plus, ‖p.2‖ ^ 2 / 2 * p.1⁻¹ + -k.q.minus, p.2⟩)
    (Nat.cast_ne_zero.2 (Nat.mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _)))
  refine this.trans ?_
  ring

/-- **[R.15a.3.p2.v199d]** The structural facts of `T_{0} b` for the bare term `b`. -/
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
  have hB := vertexLeft_integral_tree f b rfl rfl rfl rfl hC hq.2.2.2
  have hT := vertexLeft_integral_treeHard f b (vertexLeftT0 f b) (disKin th ct T i x Q μr) rfl
    (congrArg Kin.T r2) r3 r4 r5 (r1.symm ▸ hC) (r1.symm ▸ hq.2.2.2) hl7
  obtain ⟨E, ET⟩ := evalD_handbag_eq radialDimReg ct T f i x Q μr 0
  rw [mul_zero, sub_zero] at E ET
  rw [mul_sub, hB, hT, vtxResidue, bornSub1, E, ET, mul_sub]
  rfl

/-- **[R.15a.3.p2.v199e] The input on `vertexLeft`** [R.15a.3.p2.v185], without a tree value hypothesis. -/
theorem vertexInput_vertexLeft' (hξ : th.gaugeParam = 1) (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf)
    (f : Fin th.nf) (i : StructFn) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) {Q : ℝ} (hQ : Q ≠ 0) (μr : ℝ) :
    VertexInput ct T i x Q μr f 0 :=
  vertexInput_vertexLeft hξ ct T f i hx0 hx1 hQ μr (vertexLeftTreeValue ct T i x Q μr f)

end DISFact.CtGraphs
