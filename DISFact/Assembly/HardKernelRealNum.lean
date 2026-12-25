import DISFact.Assembly.HardKernelReal

/-!
# The numerators of the four real-emission graphs of a quark target (P4.h13)

[G.37.E28] on the two-particle phase space `K = p + q = k + l`, `r = p − l`, `y` the plus fraction of the quark `k`,
in `d = 4 − 2ε`, for any photon weights `(a, b)` of [GE.E23b]:

| graph | coefficient of `a` | coefficient of `b` |
|---|---|---|
| rung | `8 (1−ε)² (1−z)/y` | `4 (1−ε)(1−y) Q²/z` |
| interference (each) | `8 (1−ε)(yz − z + ε(yz − y))/(y (z−1))` | `0` |
| struck line | `8 (1−ε)² y/(1−z)` | `0` |

The sum of the first column is [G.37.R0] at `1 − y`, `8 N(1−y, z)/(y (1−z))` (`sum_metric`).
-/

namespace DISFact.HardKernelReal

open Complex _root_.DISFact.GE _root_.DISFact.PartonicEval _root_.DISFact.CtGraphs _root_.DISFact.OrderTwo

variable {nf : ℕ}

/-- **[P4.h13.f1]** Invariants of the two-particle phase space: external `p = (1, 0, 0)`, cut quark `k`,
`r = p − l`, `K = p + q`. -/
structure RealKin (z y Q : ℝ) (r k K : LC) : Prop where
  kk : LC.dot k k = 0
  pk : LC.dot (momentum 1) k = Q ^ 2 * (1 - y) / (2 * z)
  pr : LC.dot (momentum 1) r = -(y * Q ^ 2 / (2 * z))
  pK : LC.dot (momentum 1) K = Q ^ 2 / (2 * z)
  rr : LC.dot r r = -(y * Q ^ 2 / z)
  rk : LC.dot r k = Q ^ 2 * (z - y) / (2 * z)
  rK : LC.dot r K = Q ^ 2 / 2
  KK : LC.dot K K = Q ^ 2 * (1 - z) / z
  kK : LC.dot k K = Q ^ 2 * (1 - z) / (2 * z)

/-- **[P4.h13.f1]** -/
theorem dot_symm (a b : LC) : LC.dot a b = LC.dot b a := by
  simp only [LC.dot, real_inner_comm]; ring

/-- **[P4.h13.f2]** Common factor of the numerators: labelling, `1/(4π)`, colour `C_F/2`, couplings. -/
noncomputable def realPre (e : ℝ) : ℂ :=
  1 / ((Nat.factorial 5 : ℂ) * (Nat.factorial 12 : ℂ)) * (2 / 3 * (4 * Real.pi) * (e : ℂ) ^ 2)

/-- **[P4.h13.f2]** The propagator denominators at `η = 0`. -/
theorem feynmanDenom_zero (s : Bool) (x : ℂ) : Model.SM.feynmanDenom s x 0 = x := by
  simp [Model.SM.feynmanDenom]

/-- **[P4.h13.f2]** `tr(p̸ p̸ X) = 0`. -/
theorem trace_left_zero (X : Matrix (Fin 4) (Fin 4) ℂ) :
    (DiracModel4.γ (cvec (momentum 1)) * (DiracModel4.γ (cvec (momentum 1)) * X)).trace = 0 := by
  have hp : DiracModel4.g (cvec (momentum 1)) (cvec (momentum 1)) = 0 := by
    rw [g_cvec, momentum_sq]; simp
  rw [← mul_assoc, slash_sq_zero hp, zero_mul, Matrix.trace_zero]

/-- **[P4.h13.f2]** `tr(p̸ X p̸) = 0`. -/
theorem trace_right_zero (X : Matrix (Fin 4) (Fin 4) ℂ) :
    (DiracModel4.γ (cvec (momentum 1)) * (X * DiracModel4.γ (cvec (momentum 1)))).trace = 0 := by
  rw [← mul_assoc, Matrix.trace_mul_comm]
  exact trace_left_zero X

set_option maxHeartbeats 3200000 in
/-- **[P4.h13.f3] The rung.** -/
theorem numerator_ladder (f : Fin nf) (kin : Kin nf) (hpdf : kin.pdf = none)
    (R : MomentumRouting (ladderG f)) (H : HardSplit (ladderG f)) (hH : H.dir = 0) {z y Q : ℝ} (ε : ℂ)
    (hz0 : 0 < z) (hz1 : z < 1) (hy : 0 < y) (hQ : 0 < Q) {r k K : LC} (hk : RealKin z y Q r k K)
    (m6 : (Term.base kin R).propMom (6 : Fin 12) H.loops = r) (m2 : (Term.base kin R).propMom (2 : Fin 12) H.loops = k) (m4 : (Term.base kin R).propMom (4 : Fin 12) H.loops = r) :
    quarkDISNumerator (Term.base kin R) H 0 (4 - 2 * ε) = realPre (kin.charge f) *
      ((photonSplit (4 - 2 * ε) (momentum 1) kin.q kin.Q kin.i).1 * (8 * (ε - 1) ^ 2 * (1 - z) / y) +
        (photonSplit (4 - 2 * ε) (momentum 1) kin.q kin.Q kin.i).2 * (4 * (1 - ε) * (1 - y) * Q ^ 2 / z)) := by
  set t := Term.base kin R with ht
  have hkin : t.kin = kin := rfl
  have hins : ∀ h, t.ins h = 1 := fun _ => rfl
  have hres : ∀ h, t.res h = none := fun _ => rfl
  have hoc : openChain t = some [(0 : Fin 12), (6 : Fin 12), (2 : Fin 12), (4 : Fin 12), (9 : Fin 12)] := by
    simp (config := {decide := true}) [ht, openChain, Term.base, hList, walkQuark, nextQuark,
      findField, List.finRange_succ, List.find?, List.filter, hpdf]
  have hgr : gluonReps (Γ := ladderG f) = [(8 : Fin 12)] := by
    simp (config := {decide := true}) [gluonReps, List.finRange_succ]
  have hcl : closedFermionLoops (Γ := ladderG f) = 0 := by
    refine closedFermionLoops_of_uncut (a := false) rfl ?_
    simp (config := {decide := true}) [uncutFermionLoops, walkQuark, nextQuark, findField, hList,
      List.finRange_succ]
  have hgt := gluonTermsD_cut t H 0 (h := (8 : Fin 12)) rfl fun _ => rfl
  have hL := lead_chain5 t H 0 (8 : Fin 12) (-1)
    (lead_target t hins H 0 (ho := (0 : Fin 12)) rfl)
    (lead_prop t hins hres hH 0 (ho := (6 : Fin 12)) rfl rfl)
    (lead_cut t hins hres hH 0 (ho := (2 : Fin 12)) rfl rfl rfl)
    (lead_prop t hins hres hH 0 (ho := (4 : Fin 12)) rfl rfl)
    (lead_target t hins H 0 (ho := (9 : Fin 12)) rfl)
    (lead_qqg t H (ho := (6 : Fin 12)) (hg := (8 : Fin 12)) (r := (8 : Fin 12)) (f := f) (-1) rfl
        (by simp (config := {decide := true}) [findField, hList, List.finRange_succ]) rfl (by simp))
    (lead_current t H _ (ho := (2 : Fin 12)) (f := f) rfl)
    (lead_current t H _ (ho := (4 : Fin 12)) (f := f) rfl)
    (lead_qqg t H (ho := (9 : Fin 12)) (hg := (11 : Fin 12)) (r := (8 : Fin 12)) (f := f) (-1) rfl
        (by simp (config := {decide := true}) [findField, hList, List.finRange_succ]) rfl (by simp))
  rw [m6, m2, m4] at hL
  obtain ⟨C, hC⟩ : ∃ C : ℂ, C = -((4 * Real.pi) ^ 2 * (kin.charge f : ℂ) ^ 2) / ((LC.dot r r : ℝ) * (LC.dot r r : ℝ)) := ⟨_, rfl⟩
  replace hL : Lead (chainLineD t H 0 .metric [(0 : Fin 12), (6 : Fin 12), (2 : Fin 12), (4 : Fin 12), (9 : Fin 12)]
      [((8 : Fin 12), (-1, .label, .label))]) C [.idx 8, .vec (cvec r), .idx 12, .vec (cvec k), .idx 12, .vec (cvec r), .idx 8] := by
    convert hL using 1
    swap
    · rfl
    rw [hC, hkin]
    simp only [feynmanDenom_zero]
    simp [Chain.sideConj]
    ring_nf
    simp only [I_sq, show (I : ℂ) ^ 3 = -I by rw [pow_succ, I_sq]; ring, show (I : ℂ) ^ 4 = 1 from I_pow_four,
      show (I : ℂ) ^ 6 = -1 by rw [show 6 = 4 + 2 from rfl, pow_add, I_pow_four, I_sq]; ring]
    try ring
  rw [quarkDISNumerator_eq t H 0 _ hoc hgr hgt hL, hcl, pow_zero, mul_one]
  have hw : ([.idx 8, .vec (cvec r), .idx 12, .vec (cvec k), .idx 12, .vec (cvec r), .idx 8] : List (Chain.Atom (Fin 4 → ℂ))).map (photonSub 12) = [.idx 8, .vec (cvec r), .vec (cvec (momentum 1)), .vec (cvec k), .vec (cvec (momentum 1)), .vec (cvec r), .idx 8] := rfl
  change _ * quarkContraction t (0 : Fin 12) (1 : Fin 12) (_ + _ • flatMatD H _ [(C,
    ([.idx 8, .vec (cvec r), .idx 12, .vec (cvec k), .idx 12, .vec (cvec r), .idx 8] : List (Chain.Atom (Fin 4 → ℂ))).map (photonSub 12))]) = _
  rw [hw, quarkContraction_real f t ![0, 2, 1, 1, 1, 1, 1, 0, 0, 2, 1, 0] 2 (by decide) (by decide) rfl rfl rfl rfl rfl (by decide)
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
      fin_cases h <;> simp at h8 h11 ⊢ <;> grind)]
  have hp : DiracModel4.g (cvec (momentum 1)) (cvec (momentum 1)) = 0 := by
    rw [g_cvec, momentum_sq]; simp
  have hzC : (z : ℂ) ≠ 0 := by exact_mod_cast hz0.ne'
  have hyC : (y : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
  have hQC : (Q : ℂ) ≠ 0 := by exact_mod_cast hQ.ne'
  have hz1C : (1 - z : ℂ) ≠ 0 := by
    rw [show (1 - z : ℂ) = ((1 - z : ℝ) : ℂ) by push_cast; rfl]
    exact_mod_cast (sub_pos.2 hz1).ne'
  have hz1C' : (z - 1 : ℂ) ≠ 0 := by
    rw [← neg_sub]; exact neg_ne_zero.2 hz1C
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hY : (DiracModel4.γ (cvec (momentum 1)) * flatMatD H (4 - 2 * ε) [(C, [.idx 8, .vec (cvec r),
      .vec (cvec (momentum 1)), .vec (cvec k), .vec (cvec (momentum 1)), .vec (cvec r),
      .idx 8])]).trace = C * ((2 - (4 - 2 * ε)) * (16 * (-(y * Q ^ 2 / (2 * z)) : ℝ) ^ 2 *
        (Q ^ 2 * (1 - y) / (2 * z) : ℝ))) := by
    rw [trace_rung hp, g_cvec, g_cvec, hk.pr, hk.pk]
  rw [mul_add, Matrix.trace_add, mul_smul_comm, mul_smul_comm, Matrix.trace_smul, Matrix.trace_smul,
    hY, flatMatD_nested H _ _ _ _ _ (by decide)]
  simp only [mul_smul_comm, mul_add, mul_sub, Matrix.trace_smul, Matrix.trace_add, Matrix.trace_sub,
    smul_eq_mul, trace4, g_cvec, momentum_sq, dot_symm k r, dot_symm K r, dot_symm K k,
    dot_symm r (momentum 1), dot_symm k (momentum 1), dot_symm K (momentum 1), hk.kk, hk.pk, hk.pr,
    hk.pK, hk.rr, hk.rk, hk.rK, hk.KK, hk.kK]
  rw [hC, hkin]
  simp only [realPre, hk.rr, hk.KK]
  push_cast
  field_simp
  ring

set_option maxHeartbeats 3200000 in
/-- **[P4.h13.f4] The interference, gluon from the target leg on the left.** -/
theorem numerator_outerLeft (f : Fin nf) (kin : Kin nf) (hpdf : kin.pdf = none)
    (R : MomentumRouting (outerLeftG f)) (H : HardSplit (outerLeftG f)) (hH : H.dir = 0) {z y Q : ℝ} (ε : ℂ)
    (hz0 : 0 < z) (hz1 : z < 1) (hy : 0 < y) (hQ : 0 < Q) {r k K : LC} (hk : RealKin z y Q r k K)
    (m6 : (Term.base kin R).propMom (6 : Fin 12) H.loops = r) (m2 : (Term.base kin R).propMom (2 : Fin 12) H.loops = k) (m9 : (Term.base kin R).propMom (9 : Fin 12) H.loops = K) :
    quarkDISNumerator (Term.base kin R) H 0 (4 - 2 * ε) = realPre (kin.charge f) *
      ((photonSplit (4 - 2 * ε) (momentum 1) kin.q kin.Q kin.i).1 * (-8 * (ε - 1) * (ε * y * z - ε * y + y * z - z) / (y * (z - 1))) +
        (photonSplit (4 - 2 * ε) (momentum 1) kin.q kin.Q kin.i).2 * (0)) := by
  set t := Term.base kin R with ht
  have hkin : t.kin = kin := rfl
  have hins : ∀ h, t.ins h = 1 := fun _ => rfl
  have hres : ∀ h, t.res h = none := fun _ => rfl
  have hoc : openChain t = some [(0 : Fin 12), (6 : Fin 12), (2 : Fin 12), (9 : Fin 12), (4 : Fin 12)] := by
    simp (config := {decide := true}) [ht, openChain, Term.base, hList, walkQuark, nextQuark,
      findField, List.finRange_succ, List.find?, List.filter, hpdf]
  have hgr : gluonReps (Γ := outerLeftG f) = [(8 : Fin 12)] := by
    simp (config := {decide := true}) [gluonReps, List.finRange_succ]
  have hcl : closedFermionLoops (Γ := outerLeftG f) = 0 := by
    refine closedFermionLoops_of_uncut (a := false) rfl ?_
    simp (config := {decide := true}) [uncutFermionLoops, walkQuark, nextQuark, findField, hList,
      List.finRange_succ]
  have hgt := gluonTermsD_cut t H 0 (h := (8 : Fin 12)) rfl fun _ => rfl
  have hL := lead_chain5 t H 0 (8 : Fin 12) (-1)
    (lead_target t hins H 0 (ho := (0 : Fin 12)) rfl)
    (lead_prop t hins hres hH 0 (ho := (6 : Fin 12)) rfl rfl)
    (lead_cut t hins hres hH 0 (ho := (2 : Fin 12)) rfl rfl rfl)
    (lead_prop t hins hres hH 0 (ho := (9 : Fin 12)) rfl rfl)
    (lead_target t hins H 0 (ho := (4 : Fin 12)) rfl)
    (lead_qqg t H (ho := (6 : Fin 12)) (hg := (8 : Fin 12)) (r := (8 : Fin 12)) (f := f) (-1) rfl
        (by simp (config := {decide := true}) [findField, hList, List.finRange_succ]) rfl (by simp))
    (lead_current t H _ (ho := (2 : Fin 12)) (f := f) rfl)
    (lead_qqg t H (ho := (9 : Fin 12)) (hg := (11 : Fin 12)) (r := (8 : Fin 12)) (f := f) (-1) rfl
        (by simp (config := {decide := true}) [findField, hList, List.finRange_succ]) rfl (by simp))
    (lead_current t H _ (ho := (4 : Fin 12)) (f := f) rfl)
  rw [m6, m2, m9] at hL
  obtain ⟨C, hC⟩ : ∃ C : ℂ, C = -((4 * Real.pi) ^ 2 * (kin.charge f : ℂ) ^ 2) / ((LC.dot r r : ℝ) * (LC.dot K K : ℝ)) := ⟨_, rfl⟩
  replace hL : Lead (chainLineD t H 0 .metric [(0 : Fin 12), (6 : Fin 12), (2 : Fin 12), (9 : Fin 12), (4 : Fin 12)]
      [((8 : Fin 12), (-1, .label, .label))]) C [.idx 12, .vec (cvec K), .idx 8, .vec (cvec k), .idx 12, .vec (cvec r), .idx 8] := by
    convert hL using 1
    swap
    · rfl
    rw [hC, hkin]
    simp only [feynmanDenom_zero]
    simp [Chain.sideConj]
    ring_nf
    simp only [I_sq, show (I : ℂ) ^ 3 = -I by rw [pow_succ, I_sq]; ring, show (I : ℂ) ^ 4 = 1 from I_pow_four,
      show (I : ℂ) ^ 6 = -1 by rw [show 6 = 4 + 2 from rfl, pow_add, I_pow_four, I_sq]; ring]
    try ring
  rw [quarkDISNumerator_eq t H 0 _ hoc hgr hgt hL, hcl, pow_zero, mul_one]
  have hw : ([.idx 12, .vec (cvec K), .idx 8, .vec (cvec k), .idx 12, .vec (cvec r), .idx 8] : List (Chain.Atom (Fin 4 → ℂ))).map (photonSub 12) = [.vec (cvec (momentum 1)), .vec (cvec K), .idx 8, .vec (cvec k), .vec (cvec (momentum 1)), .vec (cvec r), .idx 8] := rfl
  change _ * quarkContraction t (0 : Fin 12) (1 : Fin 12) (_ + _ • flatMatD H _ [(C,
    ([.idx 12, .vec (cvec K), .idx 8, .vec (cvec k), .idx 12, .vec (cvec r), .idx 8] : List (Chain.Atom (Fin 4 → ℂ))).map (photonSub 12))]) = _
  rw [hw, quarkContraction_real f t ![0, 2, 1, 1, 2, 2, 1, 0, 0, 2, 1, 0] 2 (by decide) (by decide) rfl rfl rfl rfl rfl (by decide)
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
      fin_cases h <;> simp at h8 h11 ⊢ <;> grind)]
  have hp : DiracModel4.g (cvec (momentum 1)) (cvec (momentum 1)) = 0 := by
    rw [g_cvec, momentum_sq]; simp
  have hzC : (z : ℂ) ≠ 0 := by exact_mod_cast hz0.ne'
  have hyC : (y : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
  have hQC : (Q : ℂ) ≠ 0 := by exact_mod_cast hQ.ne'
  have hz1C : (1 - z : ℂ) ≠ 0 := by
    rw [show (1 - z : ℂ) = ((1 - z : ℝ) : ℂ) by push_cast; rfl]
    exact_mod_cast (sub_pos.2 hz1).ne'
  have hz1C' : (z - 1 : ℂ) ≠ 0 := by
    rw [← neg_sub]; exact neg_ne_zero.2 hz1C
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hY : (DiracModel4.γ (cvec (momentum 1)) * flatMatD H (4 - 2 * ε) [(C, [.vec (cvec (momentum 1)), .vec (cvec K), .idx 8, .vec (cvec k), .vec (cvec (momentum 1)), .vec (cvec r), .idx 8])]).trace = 0 := by
    obtain ⟨X, hX⟩ := flatMatD_left H (4 - 2 * ε) C (cvec (momentum 1)) (cvec K) (cvec k) (cvec (momentum 1)) (cvec r) 8
    rw [hX, trace_left_zero]
  rw [mul_add, Matrix.trace_add, mul_smul_comm, mul_smul_comm, Matrix.trace_smul, Matrix.trace_smul,
    hY, flatMatD_crossed H _ _ _ _ _ (by decide)]
  simp only [mul_smul_comm, mul_add, mul_sub, Matrix.trace_smul, Matrix.trace_add, Matrix.trace_sub,
    smul_eq_mul, trace4, g_cvec, momentum_sq, dot_symm k r, dot_symm K r, dot_symm K k,
    dot_symm r (momentum 1), dot_symm k (momentum 1), dot_symm K (momentum 1), hk.kk, hk.pk, hk.pr,
    hk.pK, hk.rr, hk.rk, hk.rK, hk.KK, hk.kK]
  rw [hC, hkin]
  simp only [realPre, hk.rr, hk.KK]
  push_cast
  field_simp
  ring

set_option maxHeartbeats 3200000 in
/-- **[P4.h13.f5] The interference, gluon from the target leg on the right.** -/
theorem numerator_outerRight (f : Fin nf) (kin : Kin nf) (hpdf : kin.pdf = none)
    (R : MomentumRouting (outerRightG f)) (H : HardSplit (outerRightG f)) (hH : H.dir = 0) {z y Q : ℝ} (ε : ℂ)
    (hz0 : 0 < z) (hz1 : z < 1) (hy : 0 < y) (hQ : 0 < Q) {r k K : LC} (hk : RealKin z y Q r k K)
    (m2 : (Term.base kin R).propMom (2 : Fin 12) H.loops = K) (m9 : (Term.base kin R).propMom (9 : Fin 12) H.loops = k) (m4 : (Term.base kin R).propMom (4 : Fin 12) H.loops = r) :
    quarkDISNumerator (Term.base kin R) H 0 (4 - 2 * ε) = realPre (kin.charge f) *
      ((photonSplit (4 - 2 * ε) (momentum 1) kin.q kin.Q kin.i).1 * (-8 * (ε - 1) * (ε * y * z - ε * y + y * z - z) / (y * (z - 1))) +
        (photonSplit (4 - 2 * ε) (momentum 1) kin.q kin.Q kin.i).2 * (0)) := by
  set t := Term.base kin R with ht
  have hkin : t.kin = kin := rfl
  have hins : ∀ h, t.ins h = 1 := fun _ => rfl
  have hres : ∀ h, t.res h = none := fun _ => rfl
  have hoc : openChain t = some [(0 : Fin 12), (2 : Fin 12), (9 : Fin 12), (4 : Fin 12), (6 : Fin 12)] := by
    simp (config := {decide := true}) [ht, openChain, Term.base, hList, walkQuark, nextQuark,
      findField, List.finRange_succ, List.find?, List.filter, hpdf]
  have hgr : gluonReps (Γ := outerRightG f) = [(8 : Fin 12)] := by
    simp (config := {decide := true}) [gluonReps, List.finRange_succ]
  have hcl : closedFermionLoops (Γ := outerRightG f) = 0 := by
    refine closedFermionLoops_of_uncut (a := false) rfl ?_
    simp (config := {decide := true}) [uncutFermionLoops, walkQuark, nextQuark, findField, hList,
      List.finRange_succ]
  have hgt := gluonTermsD_cut t H 0 (h := (8 : Fin 12)) rfl fun _ => rfl
  have hL := lead_chain5 t H 0 (8 : Fin 12) (-1)
    (lead_target t hins H 0 (ho := (0 : Fin 12)) rfl)
    (lead_prop t hins hres hH 0 (ho := (2 : Fin 12)) rfl rfl)
    (lead_cut t hins hres hH 0 (ho := (9 : Fin 12)) rfl rfl rfl)
    (lead_prop t hins hres hH 0 (ho := (4 : Fin 12)) rfl rfl)
    (lead_target t hins H 0 (ho := (6 : Fin 12)) rfl)
    (lead_current t H _ (ho := (2 : Fin 12)) (f := f) rfl)
    (lead_qqg t H (ho := (9 : Fin 12)) (hg := (11 : Fin 12)) (r := (8 : Fin 12)) (f := f) (-1) rfl
        (by simp (config := {decide := true}) [findField, hList, List.finRange_succ]) rfl (by simp))
    (lead_current t H _ (ho := (4 : Fin 12)) (f := f) rfl)
    (lead_qqg t H (ho := (6 : Fin 12)) (hg := (8 : Fin 12)) (r := (8 : Fin 12)) (f := f) (-1) rfl
        (by simp (config := {decide := true}) [findField, hList, List.finRange_succ]) rfl (by simp))
  rw [m2, m9, m4] at hL
  obtain ⟨C, hC⟩ : ∃ C : ℂ, C = -((4 * Real.pi) ^ 2 * (kin.charge f : ℂ) ^ 2) / ((LC.dot r r : ℝ) * (LC.dot K K : ℝ)) := ⟨_, rfl⟩
  replace hL : Lead (chainLineD t H 0 .metric [(0 : Fin 12), (2 : Fin 12), (9 : Fin 12), (4 : Fin 12), (6 : Fin 12)]
      [((8 : Fin 12), (-1, .label, .label))]) C [.idx 8, .vec (cvec r), .idx 12, .vec (cvec k), .idx 8, .vec (cvec K), .idx 12] := by
    convert hL using 1
    swap
    · rfl
    rw [hC, hkin]
    simp only [feynmanDenom_zero]
    simp [Chain.sideConj]
    ring_nf
    simp only [I_sq, show (I : ℂ) ^ 3 = -I by rw [pow_succ, I_sq]; ring, show (I : ℂ) ^ 4 = 1 from I_pow_four,
      show (I : ℂ) ^ 6 = -1 by rw [show 6 = 4 + 2 from rfl, pow_add, I_pow_four, I_sq]; ring]
    try ring
  rw [quarkDISNumerator_eq t H 0 _ hoc hgr hgt hL, hcl, pow_zero, mul_one]
  have hw : ([.idx 8, .vec (cvec r), .idx 12, .vec (cvec k), .idx 8, .vec (cvec K), .idx 12] : List (Chain.Atom (Fin 4 → ℂ))).map (photonSub 12) = [.idx 8, .vec (cvec r), .vec (cvec (momentum 1)), .vec (cvec k), .idx 8, .vec (cvec K), .vec (cvec (momentum 1))] := rfl
  change _ * quarkContraction t (0 : Fin 12) (1 : Fin 12) (_ + _ • flatMatD H _ [(C,
    ([.idx 8, .vec (cvec r), .idx 12, .vec (cvec k), .idx 8, .vec (cvec K), .idx 12] : List (Chain.Atom (Fin 4 → ℂ))).map (photonSub 12))]) = _
  rw [hw, quarkContraction_real f t ![0, 2, 0, 0, 1, 1, 2, 1, 0, 1, 0, 0] 4 (by decide) (by decide) rfl rfl rfl rfl rfl (by decide)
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
      fin_cases h <;> simp at h8 h11 ⊢ <;> grind)]
  have hp : DiracModel4.g (cvec (momentum 1)) (cvec (momentum 1)) = 0 := by
    rw [g_cvec, momentum_sq]; simp
  have hzC : (z : ℂ) ≠ 0 := by exact_mod_cast hz0.ne'
  have hyC : (y : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
  have hQC : (Q : ℂ) ≠ 0 := by exact_mod_cast hQ.ne'
  have hz1C : (1 - z : ℂ) ≠ 0 := by
    rw [show (1 - z : ℂ) = ((1 - z : ℝ) : ℂ) by push_cast; rfl]
    exact_mod_cast (sub_pos.2 hz1).ne'
  have hz1C' : (z - 1 : ℂ) ≠ 0 := by
    rw [← neg_sub]; exact neg_ne_zero.2 hz1C
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hY : (DiracModel4.γ (cvec (momentum 1)) * flatMatD H (4 - 2 * ε) [(C, [.idx 8, .vec (cvec r), .vec (cvec (momentum 1)), .vec (cvec k), .idx 8, .vec (cvec K), .vec (cvec (momentum 1))])]).trace = 0 := by
    obtain ⟨X, hX⟩ := flatMatD_right H (4 - 2 * ε) C (cvec (momentum 1)) (cvec K) (cvec k) (cvec (momentum 1)) (cvec r) 8
    rw [hX, trace_right_zero]
  rw [mul_add, Matrix.trace_add, mul_smul_comm, mul_smul_comm, Matrix.trace_smul, Matrix.trace_smul,
    hY, flatMatD_crossed H _ _ _ _ _ (by decide)]
  simp only [mul_smul_comm, mul_add, mul_sub, Matrix.trace_smul, Matrix.trace_add, Matrix.trace_sub,
    smul_eq_mul, trace4, g_cvec, momentum_sq, dot_symm k r, dot_symm K r, dot_symm K k,
    dot_symm r (momentum 1), dot_symm k (momentum 1), dot_symm K (momentum 1), hk.kk, hk.pk, hk.pr,
    hk.pK, hk.rr, hk.rk, hk.rK, hk.KK, hk.kK]
  rw [hC, hkin]
  simp only [realPre, hk.rr, hk.KK]
  push_cast
  field_simp
  ring

set_option maxHeartbeats 3200000 in
/-- **[P4.h13.f6] The struck line.** -/
theorem numerator_struck (f : Fin nf) (kin : Kin nf) (hpdf : kin.pdf = none)
    (R : MomentumRouting (struckG f)) (H : HardSplit (struckG f)) (hH : H.dir = 0) {z y Q : ℝ} (ε : ℂ)
    (hz0 : 0 < z) (hz1 : z < 1) (hy : 0 < y) (hQ : 0 < Q) {r k K : LC} (hk : RealKin z y Q r k K)
    (m2 : (Term.base kin R).propMom (2 : Fin 12) H.loops = K) (m6 : (Term.base kin R).propMom (6 : Fin 12) H.loops = k) (m9 : (Term.base kin R).propMom (9 : Fin 12) H.loops = K) :
    quarkDISNumerator (Term.base kin R) H 0 (4 - 2 * ε) = realPre (kin.charge f) *
      ((photonSplit (4 - 2 * ε) (momentum 1) kin.q kin.Q kin.i).1 * (-8 * y * (ε - 1) ^ 2 / (z - 1)) +
        (photonSplit (4 - 2 * ε) (momentum 1) kin.q kin.Q kin.i).2 * (0)) := by
  set t := Term.base kin R with ht
  have hkin : t.kin = kin := rfl
  have hins : ∀ h, t.ins h = 1 := fun _ => rfl
  have hres : ∀ h, t.res h = none := fun _ => rfl
  have hoc : openChain t = some [(0 : Fin 12), (2 : Fin 12), (6 : Fin 12), (9 : Fin 12), (4 : Fin 12)] := by
    simp (config := {decide := true}) [ht, openChain, Term.base, hList, walkQuark, nextQuark,
      findField, List.finRange_succ, List.find?, List.filter, hpdf]
  have hgr : gluonReps (Γ := struckG f) = [(8 : Fin 12)] := by
    simp (config := {decide := true}) [gluonReps, List.finRange_succ]
  have hcl : closedFermionLoops (Γ := struckG f) = 0 := by
    refine closedFermionLoops_of_uncut (a := false) rfl ?_
    simp (config := {decide := true}) [uncutFermionLoops, walkQuark, nextQuark, findField, hList,
      List.finRange_succ]
  have hgt := gluonTermsD_cut t H 0 (h := (8 : Fin 12)) rfl fun _ => rfl
  have hL := lead_chain5 t H 0 (8 : Fin 12) (-1)
    (lead_target t hins H 0 (ho := (0 : Fin 12)) rfl)
    (lead_prop t hins hres hH 0 (ho := (2 : Fin 12)) rfl rfl)
    (lead_cut t hins hres hH 0 (ho := (6 : Fin 12)) rfl rfl rfl)
    (lead_prop t hins hres hH 0 (ho := (9 : Fin 12)) rfl rfl)
    (lead_target t hins H 0 (ho := (4 : Fin 12)) rfl)
    (lead_current t H _ (ho := (2 : Fin 12)) (f := f) rfl)
    (lead_qqg t H (ho := (6 : Fin 12)) (hg := (8 : Fin 12)) (r := (8 : Fin 12)) (f := f) (-1) rfl
        (by simp (config := {decide := true}) [findField, hList, List.finRange_succ]) rfl (by simp))
    (lead_qqg t H (ho := (9 : Fin 12)) (hg := (11 : Fin 12)) (r := (8 : Fin 12)) (f := f) (-1) rfl
        (by simp (config := {decide := true}) [findField, hList, List.finRange_succ]) rfl (by simp))
    (lead_current t H _ (ho := (4 : Fin 12)) (f := f) rfl)
  rw [m2, m6, m9] at hL
  obtain ⟨C, hC⟩ : ∃ C : ℂ, C = -((4 * Real.pi) ^ 2 * (kin.charge f : ℂ) ^ 2) / ((LC.dot K K : ℝ) * (LC.dot K K : ℝ)) := ⟨_, rfl⟩
  replace hL : Lead (chainLineD t H 0 .metric [(0 : Fin 12), (2 : Fin 12), (6 : Fin 12), (9 : Fin 12), (4 : Fin 12)]
      [((8 : Fin 12), (-1, .label, .label))]) C [.idx 12, .vec (cvec K), .idx 8, .vec (cvec k), .idx 8, .vec (cvec K), .idx 12] := by
    convert hL using 1
    swap
    · rfl
    rw [hC, hkin]
    simp only [feynmanDenom_zero]
    simp [Chain.sideConj]
    ring_nf
    simp only [I_sq, show (I : ℂ) ^ 3 = -I by rw [pow_succ, I_sq]; ring, show (I : ℂ) ^ 4 = 1 from I_pow_four,
      show (I : ℂ) ^ 6 = -1 by rw [show 6 = 4 + 2 from rfl, pow_add, I_pow_four, I_sq]; ring]
    try ring
  rw [quarkDISNumerator_eq t H 0 _ hoc hgr hgt hL, hcl, pow_zero, mul_one]
  have hw : ([.idx 12, .vec (cvec K), .idx 8, .vec (cvec k), .idx 8, .vec (cvec K), .idx 12] : List (Chain.Atom (Fin 4 → ℂ))).map (photonSub 12) = [.vec (cvec (momentum 1)), .vec (cvec K), .idx 8, .vec (cvec k), .idx 8, .vec (cvec K), .vec (cvec (momentum 1))] := rfl
  change _ * quarkContraction t (0 : Fin 12) (1 : Fin 12) (_ + _ • flatMatD H _ [(C,
    ([.idx 12, .vec (cvec K), .idx 8, .vec (cvec k), .idx 8, .vec (cvec K), .idx 12] : List (Chain.Atom (Fin 4 → ℂ))).map (photonSub 12))]) = _
  rw [hw, quarkContraction_real f t ![0, 2, 0, 0, 2, 2, 1, 0, 0, 2, 1, 0] 6 (by decide) (by decide) rfl rfl rfl rfl rfl (by decide)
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
      fin_cases h <;> simp at h8 h11 ⊢ <;> grind)]
  have hp : DiracModel4.g (cvec (momentum 1)) (cvec (momentum 1)) = 0 := by
    rw [g_cvec, momentum_sq]; simp
  have hzC : (z : ℂ) ≠ 0 := by exact_mod_cast hz0.ne'
  have hyC : (y : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
  have hQC : (Q : ℂ) ≠ 0 := by exact_mod_cast hQ.ne'
  have hz1C : (1 - z : ℂ) ≠ 0 := by
    rw [show (1 - z : ℂ) = ((1 - z : ℝ) : ℂ) by push_cast; rfl]
    exact_mod_cast (sub_pos.2 hz1).ne'
  have hz1C' : (z - 1 : ℂ) ≠ 0 := by
    rw [← neg_sub]; exact neg_ne_zero.2 hz1C
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hY : (DiracModel4.γ (cvec (momentum 1)) * flatMatD H (4 - 2 * ε) [(C, [.vec (cvec (momentum 1)), .vec (cvec K), .idx 8, .vec (cvec k), .idx 8, .vec (cvec K), .vec (cvec (momentum 1))])]).trace = 0 := by
    obtain ⟨X, hX⟩ := flatMatD_struck H (4 - 2 * ε) C (cvec (momentum 1)) (cvec K) (cvec k) (cvec K) 8
    rw [hX, trace_left_zero]
  rw [mul_add, Matrix.trace_add, mul_smul_comm, mul_smul_comm, Matrix.trace_smul, Matrix.trace_smul,
    hY, flatMatD_nested H _ _ _ _ _ (by decide)]
  simp only [mul_smul_comm, mul_add, mul_sub, Matrix.trace_smul, Matrix.trace_add, Matrix.trace_sub,
    smul_eq_mul, trace4, g_cvec, momentum_sq, dot_symm k r, dot_symm K r, dot_symm K k,
    dot_symm r (momentum 1), dot_symm k (momentum 1), dot_symm K (momentum 1), hk.kk, hk.pk, hk.pr,
    hk.pK, hk.rr, hk.rk, hk.rK, hk.KK, hk.kK]
  rw [hC, hkin]
  simp only [realPre, hk.rr, hk.KK]
  push_cast
  field_simp
  ring

/-- **[P4.h13.f7]** The metric parts sum to [G.37.R1] at `1 − y` ([G.37.R0]; `y` is the quark's fraction here). -/
theorem sum_metric {z y : ℝ} (hz1 : z < 1) (hy : 0 < y) (ε : ℂ) :
    (8 * (ε - 1) ^ 2 * (1 - z) / y +
      2 * (-8 * (ε - 1) * (ε * y * z - ε * y + y * z - z) / (y * (z - 1))) +
      -8 * y * (ε - 1) ^ 2 / (z - 1) : ℂ) =
      8 * PartonicR.realNum ε z (1 - y) / (y * (1 - z)) := by
  have hyC : (y : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
  have hz1C : (1 - z : ℂ) ≠ 0 := by
    rw [show (1 - z : ℂ) = ((1 - z : ℝ) : ℂ) by push_cast; rfl]
    exact_mod_cast (sub_pos.2 hz1).ne'
  have hz1C' : (z - 1 : ℂ) ≠ 0 := by
    rw [← neg_sub]; exact neg_ne_zero.2 hz1C
  rw [PartonicR.realNum]
  field_simp
  ring

end DISFact.HardKernelReal
