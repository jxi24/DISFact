import DISFact.Assembly.PartnerIdentityAntiProjectedHi

/-!
# B70 drafts

The four B69 integrability proofs are preserved here with their final congruences.
They depend on the projected counterterm matrix formulas discussed in B70.
-/

namespace DISFact.CtGraphs

open DISFact.GE MeasureTheory Filter Topology
open scoped BigOperators

variable {nf : ℕ}

/-- **[R.15a.3.p2j.h252] Integrability of `T_{0}Γ` of the right `ctCurrent` handbag** at `η = 0`
from [H3] (`q_T = 0`, `0 < −q⁺ < P⁺`): by [R.15a.3.p2j.h198], [R.15a.3.p2j.h193],
[R.15a.3.p2j.h250], [R.15a.3.p2j.h251] the value is `F(lfMom R q 2 ℓ)`, `F` integrable by
[R.15a.3.p2j.h247]–[R.15a.3.p2j.h249], and `lfMom` is affine ([R.15a.3.p2j.h121]). -/
theorem integrable_termEvalDAt_target_ctCurrentRight (f : Fin nf) (k : Kin nf)
    (hk : k.pdf = none) (hT : k.T.CollinearScaling) (R : MomentumRouting (ctCurrentRight f))
    (hR : routing (ctCurrentRight f) = some R) (hq : k.q.perp = 0)
    (hA : 0 < -(factorKin k).q.plus)
    (hAP : -(factorKin k).q.plus < k.T.Pplus) (ε : ℂ) :
    Integrable (fun ℓ => termEvalDAt (addPair (.quark 0 1) (kGluonsExcept {0} ∅
        (onShellHard (momProj {0} (Term.base k R))))) false 0 0 ℓ 0 ε) := by
  have hj := loop_eq_of_loops_one (Γ := ctCurrentRight f) (by simp [FGraph.loops])
  set j0 : Fin (ctCurrentRight f).g.loops := ⟨0, by simp [FGraph.loops]⟩
  obtain ⟨-, -, C3, -⟩ := coeff_ctCurrentRight f R
  have ha : R.loopCoeff 2 j0 = 1 ∨ R.loopCoeff 2 j0 = -1 := by
    have := loopCoeff_eq_pm_one R j0 0 (loopCoeff_pm_ctCurrentRight f R j0)
    rwa [C3] at this
  have hs : (R.loopCoeff 2 j0 : ℝ) ≠ 0 := by rcases ha with h | h <;> simp [h]
  let qHard := (factorKin k).q
  let P := (factorKin k).projectorP
  let v := lineMomentum R qHard 2 (fun j => ⟨-qHard.plus * R.loopCoeff 2 j, 0, 0⟩)
  let d := 4 - 2 * ε
  let ab := photonSplit d P qHard k.Q k.i
  let M := (-ab.1) • photonChainMat d (cvec P) (cvec v) .metric +
    ab.2 • photonChainMat d (cvec P) (cvec v) .momenta
  set c : Fin 3 × Fin 4 × Fin 4 → ℂ := fun x => (projTr (((k.charge f : ℂ) ^ 2) • M)
      • ((2⁻¹ : ℂ) • D4.γ (cvec ⟨0, 1, 0⟩))) x.2.2 x.2.1 with hc
  set G : ℝ → EuclideanSpace ℝ (Fin 2) → ℂ := fun m v =>
    ∑ x, handbagAmp k f ⟨-(factorKin k).q.plus, m, v⟩ ⟨-(factorKin k).q.plus, m, v⟩ x * c x with hG
  set K : ℂ := ((2 * Real.pi : ℂ) ^ (4 * (ctCurrentRight f).g.loops))⁻¹ *
    ((Real.pi * (if 0 < qHard.minus then 1 else 0) / |qHard.minus| : ℝ) : ℂ) *
      (1 / ((Nat.factorial 3 : ℂ) * (Nat.factorial 6 : ℂ)) * (1 / (4 * Real.pi : ℂ))) with hK
  have hGm : Measurable (Function.uncurry G) := by
    have : Continuous (Function.uncurry G) :=
      continuous_finsetSum _ fun x _ =>
        (continuous_handbagAmp_proj k hT f hA hAP x).mul continuous_const
    exact this.measurable
  choose C hC0 hCb using fun x => exists_handbagAmp_proj_bound k hT f hA x
  have hGb : ∀ m v, ‖G m v‖ ≤ (∑ x, C x * ‖c x‖) *
      ((1 + (|2 * -(factorKin k).q.plus * m - ‖v‖ ^ 2| + ‖v‖ ^ 2) / k.T.m ^ 2) ^ (-(2 : ℝ))) ^ 2 := by
    intro m v
    calc ‖G m v‖ ≤ ∑ x, ‖handbagAmp k f ⟨-(factorKin k).q.plus, m, v⟩ ⟨-(factorKin k).q.plus, m, v⟩ x * c x‖ :=
          norm_sum_le _ _
      _ ≤ ∑ x, C x * ((1 + (|2 * -(factorKin k).q.plus * m - ‖v‖ ^ 2| + ‖v‖ ^ 2) / k.T.m ^ 2) ^
            (-(2 : ℝ))) ^ 2 * ‖c x‖ :=
          Finset.sum_le_sum fun x _ => by
            rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hCb x m v) (norm_nonneg _)
      _ = _ := by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun x _ => by ring
  have hF := (integrable_slope_slice_of_decay hGm hA k.T.m_pos.ne'
    (Finset.sum_nonneg fun x _ => mul_nonneg (hC0 x) (norm_nonneg _)) hGb (-k.q.minus)).const_mul K
  refine (integrable_comp_affine_loop j0 (hj · j0) _ hF hs
    ((R.qCoeff 2 : ℝ) • (k.q.plus, k.q.perp))).congr (Eventually.of_forall fun ℓ => ?_)
  simp only
  rw [← lfMom_eq R k.q 2 j0 (hj · j0) ℓ]
  obtain ⟨-, hv0, hv1⟩ := hardMap_target_ctCurrentRight f k R hR hq ℓ j0
  rw [termEvalDAt_target_ctCurrentRight, preIntegrandD_ctCurrentRight_target f k hk R _ rfl]
  dsimp only
  rw [hv0, hv1, propMom_two_target_ctCurrentRight, hardMap_snd_target_ctCurrentRight f k R hR]
  simp only [fun j => (hardMap_target_ctCurrentRight f k R hR hq ℓ j).1]
  have hmn : (legMom k.q (lfMom R k.q 2 ℓ)).minus =
      ‖(lfMom R k.q 2 ℓ).2‖ ^ 2 / 2 * (lfMom R k.q 2 ℓ).1⁻¹ + -k.q.minus := by
    simp [legMom, lcAdd, lcZsmul, LF.onShell, LF.onShellMinus]; ring
  have hpp : (legMom k.q (lfMom R k.q 2 ℓ)).perp = (lfMom R k.q 2 ℓ).2 := by
    simp [legMom, lcAdd, lcZsmul, LF.onShell, hq]
  rw [hmn, hpp, hK, hG, hc, Complex.ofReal_mul]
  ring

/-- **[R.15a.3.p2j.h255] Integrability of `T_{0}Γ` of the left `ctCurrent` handbag** at `η = 0`
from [H3] (`q_T = 0`, `0 < −q⁺ < P⁺`): by [R.15a.3.p2j.h201], [R.15a.3.p2j.h177],
[R.15a.3.p2j.h253], [R.15a.3.p2j.h254] the value is `F(lfMom R q 2 ℓ)`, `F` integrable by
[R.15a.3.p2j.h247]–[R.15a.3.p2j.h249], and `lfMom` is affine ([R.15a.3.p2j.h121]). -/
theorem integrable_termEvalDAt_target_ctCurrentLeft (f : Fin nf) (k : Kin nf)
    (hk : k.pdf = none) (hT : k.T.CollinearScaling) (R : MomentumRouting (ctCurrentLeft f))
    (hR : routing (ctCurrentLeft f) = some R) (hq : k.q.perp = 0)
    (hA : 0 < -(factorKin k).q.plus)
    (hAP : -(factorKin k).q.plus < k.T.Pplus) (ε : ℂ) :
    Integrable (fun ℓ => termEvalDAt (addPair (.quark 0 1) (kGluonsExcept {0} ∅
        (onShellHard (momProj {0} (Term.base k R))))) false 0 0 ℓ 0 ε) := by
  have hj := loop_eq_of_loops_one (Γ := ctCurrentLeft f) (by simp [FGraph.loops])
  set j0 : Fin (ctCurrentLeft f).g.loops := ⟨0, by simp [FGraph.loops]⟩
  obtain ⟨-, -, C3, -⟩ := coeff_ctCurrentLeft f R
  have ha : R.loopCoeff 2 j0 = 1 ∨ R.loopCoeff 2 j0 = -1 := by
    have := loopCoeff_eq_pm_one R j0 0 (loopCoeff_pm_ctCurrentLeft f R j0)
    rwa [C3] at this
  have hs : (R.loopCoeff 2 j0 : ℝ) ≠ 0 := by rcases ha with h | h <;> simp [h]
  let qHard := (factorKin k).q
  let P := (factorKin k).projectorP
  let v := lineMomentum R qHard 2 (fun j => ⟨-qHard.plus * R.loopCoeff 2 j, 0, 0⟩)
  let d := 4 - 2 * ε
  let ab := photonSplit d P qHard k.Q k.i
  let M := (-ab.1) • photonChainMat d (cvec P) (cvec v) .metric +
    ab.2 • photonChainMat d (cvec P) (cvec v) .momenta
  set c : Fin 3 × Fin 4 × Fin 4 → ℂ := fun x => (projTr (((k.charge f : ℂ) ^ 2) • M)
      • ((2⁻¹ : ℂ) • D4.γ (cvec ⟨0, 1, 0⟩))) x.2.2 x.2.1 with hc
  set G : ℝ → EuclideanSpace ℝ (Fin 2) → ℂ := fun m v =>
    ∑ x, handbagAmp k f ⟨-(factorKin k).q.plus, m, v⟩ ⟨-(factorKin k).q.plus, m, v⟩ x * c x with hG
  set K : ℂ := ((2 * Real.pi : ℂ) ^ (4 * (ctCurrentLeft f).g.loops))⁻¹ *
    ((Real.pi * (if 0 < qHard.minus then 1 else 0) / |qHard.minus| : ℝ) : ℂ) *
      (1 / ((Nat.factorial 3 : ℂ) * (Nat.factorial 6 : ℂ)) * (1 / (4 * Real.pi : ℂ))) with hK
  have hGm : Measurable (Function.uncurry G) := by
    have : Continuous (Function.uncurry G) :=
      continuous_finsetSum _ fun x _ =>
        (continuous_handbagAmp_proj k hT f hA hAP x).mul continuous_const
    exact this.measurable
  choose C hC0 hCb using fun x => exists_handbagAmp_proj_bound k hT f hA x
  have hGb : ∀ m v, ‖G m v‖ ≤ (∑ x, C x * ‖c x‖) *
      ((1 + (|2 * -(factorKin k).q.plus * m - ‖v‖ ^ 2| + ‖v‖ ^ 2) / k.T.m ^ 2) ^ (-(2 : ℝ))) ^ 2 := by
    intro m v
    calc ‖G m v‖ ≤ ∑ x, ‖handbagAmp k f ⟨-(factorKin k).q.plus, m, v⟩ ⟨-(factorKin k).q.plus, m, v⟩ x * c x‖ :=
          norm_sum_le _ _
      _ ≤ ∑ x, C x * ((1 + (|2 * -(factorKin k).q.plus * m - ‖v‖ ^ 2| + ‖v‖ ^ 2) / k.T.m ^ 2) ^
            (-(2 : ℝ))) ^ 2 * ‖c x‖ :=
          Finset.sum_le_sum fun x _ => by
            rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hCb x m v) (norm_nonneg _)
      _ = _ := by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun x _ => by ring
  have hF := (integrable_slope_slice_of_decay hGm hA k.T.m_pos.ne'
    (Finset.sum_nonneg fun x _ => mul_nonneg (hC0 x) (norm_nonneg _)) hGb (-k.q.minus)).const_mul K
  refine (integrable_comp_affine_loop j0 (hj · j0) _ hF hs
    ((R.qCoeff 2 : ℝ) • (k.q.plus, k.q.perp))).congr (Eventually.of_forall fun ℓ => ?_)
  simp only
  rw [← lfMom_eq R k.q 2 j0 (hj · j0) ℓ]
  obtain ⟨-, hv0, hv1⟩ := hardMap_target_ctCurrentLeft f k R hR hq ℓ j0
  rw [termEvalDAt_target_ctCurrentLeft, preIntegrandD_ctCurrentLeft_target f k hk R _ rfl]
  dsimp only
  rw [hv0, hv1, propMom_two_target_ctCurrentLeft, hardMap_snd_target_ctCurrentLeft f k R hR]
  simp only [fun j => (hardMap_target_ctCurrentLeft f k R hR hq ℓ j).1]
  have hmn : (legMom k.q (lfMom R k.q 2 ℓ)).minus =
      ‖(lfMom R k.q 2 ℓ).2‖ ^ 2 / 2 * (lfMom R k.q 2 ℓ).1⁻¹ + -k.q.minus := by
    simp [legMom, lcAdd, lcZsmul, LF.onShell, LF.onShellMinus]; ring
  have hpp : (legMom k.q (lfMom R k.q 2 ℓ)).perp = (lfMom R k.q 2 ℓ).2 := by
    simp [legMom, lcAdd, lcZsmul, LF.onShell, hq]
  rw [hmn, hpp, hK, hG, hc, Complex.ofReal_mul]
  ring

/-- **[R.15a.3.p2m.h140]** H3 integrability for the projected antiquark current counterterm. -/
theorem integrable_termEvalDAt_target_antiCtCurrentLeft (f : Fin nf) (k : Kin nf)
    (hk : k.pdf = none) (hT : k.T.CollinearScaling) (R : MomentumRouting (antiCtCurrentLeft f))
    (hR : routing (antiCtCurrentLeft f) = some R) (hq : k.q.perp = 0)
    (hA : 0 < -(factorKin k).q.plus)
    (hAP : -(factorKin k).q.plus < k.T.Pplus) (ε : ℂ) :
    Integrable (fun ℓ => termEvalDAt (addPair (.quark 0 1) (kGluonsExcept {0} ∅
        (onShellHard (momProj {0} (Term.base k R))))) false 0 0 ℓ 0 ε) := by
  have hj := loop_eq_of_loops_one (Γ := antiCtCurrentLeft f) (by simp [FGraph.loops])
  set j0 : Fin (antiCtCurrentLeft f).g.loops := ⟨0, by simp [FGraph.loops]⟩
  obtain ⟨-, -, C3, -⟩ := coeff_antiCtCurrentLeft f R
  have ha : R.loopCoeff 2 j0 = 1 ∨ R.loopCoeff 2 j0 = -1 := by
    have := loopCoeff_eq_pm_one R j0 0 (loopCoeff_pm_antiCtCurrentLeft f R j0)
    rwa [C3] at this
  have hs : (R.loopCoeff 2 j0 : ℝ) ≠ 0 := by rcases ha with h | h <;> simp [h]
  let qHard := (factorKin k).q
  let P := (factorKin k).projectorP
  let v := lineMomentum R qHard 2 (fun j => ⟨-qHard.plus * R.loopCoeff 2 j, 0, 0⟩)
  let d := 4 - 2 * ε
  let ab := photonSplit d P qHard k.Q k.i
  let M := (-ab.1) • photonChainMat d (cvec P) (cvec v) .metric +
    ab.2 • photonChainMat d (cvec P) (cvec v) .momenta
  set c : Fin 3 × Fin 4 × Fin 4 → ℂ := fun x => (projTr (((k.charge f : ℂ) ^ 2) • M)
      • ((2⁻¹ : ℂ) • D4.γ (cvec ⟨0, 1, 0⟩))) x.2.1 x.2.2 with hc
  set G : ℝ → EuclideanSpace ℝ (Fin 2) → ℂ := fun m v =>
    ∑ x, antiHandbagAmp k f ⟨-(factorKin k).q.plus, m, v⟩ ⟨-(factorKin k).q.plus, m, v⟩ x * c x with hG
  set K : ℂ := ((2 * Real.pi : ℂ) ^ (4 * (antiCtCurrentLeft f).g.loops))⁻¹ *
    ((Real.pi * (if 0 < qHard.minus then 1 else 0) / |qHard.minus| : ℝ) : ℂ) *
      (1 / ((Nat.factorial 3 : ℂ) * (Nat.factorial 6 : ℂ)) * (1 / (4 * Real.pi : ℂ))) with hK
  have hGm : Measurable (Function.uncurry G) := by
    have : Continuous (Function.uncurry G) :=
      continuous_finsetSum _ fun x _ =>
        (continuous_antiHandbagAmp_proj k hT f hA hAP x).mul continuous_const
    exact this.measurable
  choose C hC0 hCb using fun x => exists_antiHandbagAmp_proj_bound k hT f hA x
  have hGb : ∀ m v, ‖G m v‖ ≤ (∑ x, C x * ‖c x‖) *
      ((1 + (|2 * -(factorKin k).q.plus * m - ‖v‖ ^ 2| + ‖v‖ ^ 2) / k.T.m ^ 2) ^ (-(2 : ℝ))) ^ 2 := by
    intro m v
    calc ‖G m v‖ ≤ ∑ x, ‖antiHandbagAmp k f ⟨-(factorKin k).q.plus, m, v⟩ ⟨-(factorKin k).q.plus, m, v⟩ x * c x‖ :=
          norm_sum_le _ _
      _ ≤ ∑ x, C x * ((1 + (|2 * -(factorKin k).q.plus * m - ‖v‖ ^ 2| + ‖v‖ ^ 2) / k.T.m ^ 2) ^
            (-(2 : ℝ))) ^ 2 * ‖c x‖ :=
          Finset.sum_le_sum fun x _ => by
            rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hCb x m v) (norm_nonneg _)
      _ = _ := by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun x _ => by ring
  have hF := (integrable_slope_slice_of_decay hGm hA k.T.m_pos.ne'
    (Finset.sum_nonneg fun x _ => mul_nonneg (hC0 x) (norm_nonneg _)) hGb (-k.q.minus)).const_mul K
  refine (integrable_comp_affine_loop j0 (hj · j0) _ hF hs
    ((R.qCoeff 2 : ℝ) • (k.q.plus, k.q.perp))).congr (Eventually.of_forall fun ℓ => ?_)
  simp only
  rw [← lfMom_eq R k.q 2 j0 (hj · j0) ℓ]
  obtain ⟨-, hv0, hv1⟩ := hardMap_target_antiCtCurrentLeft f k R hR hq ℓ j0
  rw [termEvalDAt_target_antiCtCurrentLeft, preIntegrandD_antiCtCurrentLeft_target f k hk R _ rfl]
  dsimp only
  rw [hv0, hv1, propMom_two_target_antiCtCurrentLeft, hardMap_snd_target_antiCtCurrentLeft f k R hR]
  simp only [fun j => (hardMap_target_antiCtCurrentLeft f k R hR hq ℓ j).1]
  have hmn : (legMom k.q (lfMom R k.q 2 ℓ)).minus =
      ‖(lfMom R k.q 2 ℓ).2‖ ^ 2 / 2 * (lfMom R k.q 2 ℓ).1⁻¹ + -k.q.minus := by
    simp [legMom, lcAdd, lcZsmul, LF.onShell, LF.onShellMinus]; ring
  have hpp : (legMom k.q (lfMom R k.q 2 ℓ)).perp = (lfMom R k.q 2 ℓ).2 := by
    simp [legMom, lcAdd, lcZsmul, LF.onShell, hq]
  rw [hmn, hpp, hK, hG, hc, Complex.ofReal_mul]
  ring

/-- **[R.15a.3.p2m.h143]** H3 integrability for the projected antiquark current counterterm. -/
theorem integrable_termEvalDAt_target_antiCtCurrentRight (f : Fin nf) (k : Kin nf)
    (hk : k.pdf = none) (hT : k.T.CollinearScaling) (R : MomentumRouting (antiCtCurrentRight f))
    (hR : routing (antiCtCurrentRight f) = some R) (hq : k.q.perp = 0)
    (hA : 0 < -(factorKin k).q.plus)
    (hAP : -(factorKin k).q.plus < k.T.Pplus) (ε : ℂ) :
    Integrable (fun ℓ => termEvalDAt (addPair (.quark 0 1) (kGluonsExcept {0} ∅
        (onShellHard (momProj {0} (Term.base k R))))) false 0 0 ℓ 0 ε) := by
  have hj := loop_eq_of_loops_one (Γ := antiCtCurrentRight f) (by simp [FGraph.loops])
  set j0 : Fin (antiCtCurrentRight f).g.loops := ⟨0, by simp [FGraph.loops]⟩
  obtain ⟨-, -, C3, -⟩ := coeff_antiCtCurrentRight f R
  have ha : R.loopCoeff 2 j0 = 1 ∨ R.loopCoeff 2 j0 = -1 := by
    have := loopCoeff_eq_pm_one R j0 0 (loopCoeff_pm_antiCtCurrentRight f R j0)
    rwa [C3] at this
  have hs : (R.loopCoeff 2 j0 : ℝ) ≠ 0 := by rcases ha with h | h <;> simp [h]
  let qHard := (factorKin k).q
  let P := (factorKin k).projectorP
  let v := lineMomentum R qHard 2 (fun j => ⟨-qHard.plus * R.loopCoeff 2 j, 0, 0⟩)
  let d := 4 - 2 * ε
  let ab := photonSplit d P qHard k.Q k.i
  let M := (-ab.1) • photonChainMat d (cvec P) (cvec v) .metric +
    ab.2 • photonChainMat d (cvec P) (cvec v) .momenta
  set c : Fin 3 × Fin 4 × Fin 4 → ℂ := fun x => (projTr (((k.charge f : ℂ) ^ 2) • M)
      • ((2⁻¹ : ℂ) • D4.γ (cvec ⟨0, 1, 0⟩))) x.2.1 x.2.2 with hc
  set G : ℝ → EuclideanSpace ℝ (Fin 2) → ℂ := fun m v =>
    ∑ x, antiHandbagAmp k f ⟨-(factorKin k).q.plus, m, v⟩ ⟨-(factorKin k).q.plus, m, v⟩ x * c x with hG
  set K : ℂ := ((2 * Real.pi : ℂ) ^ (4 * (antiCtCurrentRight f).g.loops))⁻¹ *
    ((Real.pi * (if 0 < qHard.minus then 1 else 0) / |qHard.minus| : ℝ) : ℂ) *
      (1 / ((Nat.factorial 3 : ℂ) * (Nat.factorial 6 : ℂ)) * (1 / (4 * Real.pi : ℂ))) with hK
  have hGm : Measurable (Function.uncurry G) := by
    have : Continuous (Function.uncurry G) :=
      continuous_finsetSum _ fun x _ =>
        (continuous_antiHandbagAmp_proj k hT f hA hAP x).mul continuous_const
    exact this.measurable
  choose C hC0 hCb using fun x => exists_antiHandbagAmp_proj_bound k hT f hA x
  have hGb : ∀ m v, ‖G m v‖ ≤ (∑ x, C x * ‖c x‖) *
      ((1 + (|2 * -(factorKin k).q.plus * m - ‖v‖ ^ 2| + ‖v‖ ^ 2) / k.T.m ^ 2) ^ (-(2 : ℝ))) ^ 2 := by
    intro m v
    calc ‖G m v‖ ≤ ∑ x, ‖antiHandbagAmp k f ⟨-(factorKin k).q.plus, m, v⟩ ⟨-(factorKin k).q.plus, m, v⟩ x * c x‖ :=
          norm_sum_le _ _
      _ ≤ ∑ x, C x * ((1 + (|2 * -(factorKin k).q.plus * m - ‖v‖ ^ 2| + ‖v‖ ^ 2) / k.T.m ^ 2) ^
            (-(2 : ℝ))) ^ 2 * ‖c x‖ :=
          Finset.sum_le_sum fun x _ => by
            rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hCb x m v) (norm_nonneg _)
      _ = _ := by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun x _ => by ring
  have hF := (integrable_slope_slice_of_decay hGm hA k.T.m_pos.ne'
    (Finset.sum_nonneg fun x _ => mul_nonneg (hC0 x) (norm_nonneg _)) hGb (-k.q.minus)).const_mul K
  refine (integrable_comp_affine_loop j0 (hj · j0) _ hF hs
    ((R.qCoeff 2 : ℝ) • (k.q.plus, k.q.perp))).congr (Eventually.of_forall fun ℓ => ?_)
  simp only
  rw [← lfMom_eq R k.q 2 j0 (hj · j0) ℓ]
  obtain ⟨-, hv0, hv1⟩ := hardMap_target_antiCtCurrentRight f k R hR hq ℓ j0
  rw [termEvalDAt_target_antiCtCurrentRight, preIntegrandD_antiCtCurrentRight_target f k hk R _ rfl]
  dsimp only
  rw [hv0, hv1, propMom_two_target_antiCtCurrentRight, hardMap_snd_target_antiCtCurrentRight f k R hR]
  simp only [fun j => (hardMap_target_antiCtCurrentRight f k R hR hq ℓ j).1]
  have hmn : (legMom k.q (lfMom R k.q 2 ℓ)).minus =
      ‖(lfMom R k.q 2 ℓ).2‖ ^ 2 / 2 * (lfMom R k.q 2 ℓ).1⁻¹ + -k.q.minus := by
    simp [legMom, lcAdd, lcZsmul, LF.onShell, LF.onShellMinus]; ring
  have hpp : (legMom k.q (lfMom R k.q 2 ℓ)).perp = (lfMom R k.q 2 ℓ).2 := by
    simp [legMom, lcAdd, lcZsmul, LF.onShell, hq]
  rw [hmn, hpp, hK, hG, hc, Complex.ofReal_mul]
  ring

end DISFact.CtGraphs
