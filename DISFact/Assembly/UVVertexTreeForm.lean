import DISFact.Assembly.UVVertexTreeInt
import DISFact.Assembly.UVVertexSideSum

/-!
# [R.15a.3.p2.v196], [R.15a.3.p2.v197] The tree value of a vertex graph from the closed form of its integrands (B62 V11)

For both flows (`a = true`: quark) and both sides: if at every outer point `B` and `T₀B` are the integrands of the
Born handbag at the cut momentum, then `c (∫B − ∫T₀B)` is the residue [R.15a.3.p2.v184]. No graph enters here.
-/

namespace DISFact.CtGraphs

open DISFact.GE MeasureTheory

variable {th : QCDTheory}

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

/-- **[R.15a.3.p2.v196c]** The handbag sum of the flow `a` at the cut momentum `p`, without the charge. -/
noncomputable def bornAmpSum {nf : ℕ} (a : Bool) (k : Kin nf) (f : Fin nf) (p : LC) : ℂ :=
  let m := lcAdd p (lcZsmul (-1) k.q)
  match a with
  | true => ∑ x : Fin 3 × Fin 4 × Fin 4, handbagAmp k f m m x * handbagMat k 4 p x.2.2 x.2.1
  | false => ∑ x : Fin 3 × Fin 4 × Fin 4, antiHandbagAmp k f m m x * handbagMat k 4 p x.2.1 x.2.2

/-- **[R.15a.3.p2.v196c]** The tree density of the flow `a`. -/
noncomputable def flowDensity {nf : ℕ} (a : Bool) (T : TargetSubgraph nf) (f : Fin nf) : LC → ℂ :=
  match a with
  | true => T.treeQuarkDensity f
  | false => T.treeAntiquarkDensity f

/-- **[R.15a.3.p2.v196d]** The handbag sum with `γ⁺/2` is the tree density, both flows. -/
theorem sum_handbagAmp_gammaPlus {nf : ℕ} (k : Kin nf) (f : Fin nf) (m : LC) :
    ∑ x : Fin 3 × Fin 4 × Fin 4, handbagAmp k f m m x * ((1 / 2 : ℂ) • D4.γ (cvec ⟨0, 1, 0⟩)) x.2.2 x.2.1 =
        flowDensity true k.T f m ∧
      ∑ x : Fin 3 × Fin 4 × Fin 4, antiHandbagAmp k f m m x * ((1 / 2 : ℂ) • D4.γ (cvec ⟨0, 1, 0⟩)) x.2.1 x.2.2 =
        flowDensity false k.T f m := by
  rw [show D4.γ (cvec ⟨0, 1, 0⟩) = gammaPlus from gamma_cvec_n_eq_gammaPlus]
  constructor
  · rw [flowDensity, TargetSubgraph.treeQuarkDensity, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _
  · rw [flowDensity, TargetSubgraph.treeAntiquarkDensity, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _

/-- **[R.15a.3.p2.v196e]** The projected functional [R.15a.3.p2.v98b2] is a product. -/
theorem traceFun_eq_tgtSum {ι : Type*} (c : ℂ) (S : Finset ι) (w : ι → ℂ) (i j : ι → Fin 4)
    (M : Matrix (Fin 4) (Fin 4) ℂ) : traceFun c S w i j M =
      c * tgtSum S w i j * Matrix.trace (M * ((1 / 2 : ℂ) • D4.γ (cvec ⟨1, 0, 0⟩))) := by
  simp only [traceFun, LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.mulRight_apply,
    Matrix.traceLinearMap_apply, smul_eq_mul]

/-- **[R.15a.3.p2.v196f]** The constants: `16π³ (2π)⁻⁸ = π⁻¹ (2π)⁻⁴`. -/
theorem tree_const (M N e C X : ℂ) (hM : M ≠ 0) :
    16 * (Real.pi : ℂ) ^ 3 * e ^ 2 * (((2 * Real.pi : ℂ) ^ 8)⁻¹ * (1 / N * (1 / (4 * Real.pi : ℂ)) * C) * X) =
      (Real.pi : ℂ)⁻¹ * (C * M / N) * (((2 * Real.pi : ℂ) ^ 4)⁻¹ * (1 / M * (1 / (4 * Real.pi : ℂ))) * (e ^ 2 * X)) := by
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  by_cases hN : N = 0
  · simp [hN]
  field_simp
  ring

/-- **[R.15a.3.p2.v196g]** The prefactor of a two-loop vertex graph: `(2π)⁻⁸ C_F/(5! 12! 4π)`. -/
noncomputable def vtxTreePref : ℂ :=
  ((2 * Real.pi : ℂ) ^ 8)⁻¹ * (1 / ((Nat.factorial 5 * Nat.factorial 12 : ℕ) : ℂ) * (1 / (4 * Real.pi : ℂ)) * FR.CF)

/-- **[R.15a.3.p2.v196h]** The Born value and its `T₀` value at `ε = 0` in terms of [R.15a.3.p2.v196c]. -/
theorem bornSub1_eq_forms (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf) (a : Bool) (f : Fin th.nf)
    (i : StructFn) (x Q μr : ℝ) {k : Kin th.nf} (hk : k = disKin th ct T i x Q μr) :
    bornSub1 ct T a f i x Q μr 0 =
      ((2 * Real.pi : ℂ) ^ 4)⁻¹ * (1 / ((Nat.factorial 3 * Nat.factorial 6 : ℕ) : ℂ) * (1 / (4 * Real.pi : ℂ))) *
        ((k.charge f : ℂ) ^ 2 * ∫ p : LF.Momentum, (LF.cutFactor p.1 : ℂ) * bornAmpSum a k f (LF.onShell p)) -
      ((2 * Real.pi : ℂ) ^ 4)⁻¹ * (1 / ((Nat.factorial 3 * Nat.factorial 6 : ℕ) : ℂ) * (1 / (4 * Real.pi : ℂ))) *
        ((k.charge f : ℂ) ^ 2 * ((LF.cutFactor (factorKin k).q.minus : ℂ) *
          projTr (handbagMat (factorKin k) 4 ⟨0, (factorKin k).q.minus, 0⟩) *
            ∫ p : LF.Momentum, ((|‖p.2‖ ^ 2 / 2 * (-(p.1 ^ 2)⁻¹)| : ℝ) : ℂ) *
              flowDensity a T f ⟨-(factorKin k).q.plus, ‖p.2‖ ^ 2 / 2 * p.1⁻¹ + -k.q.minus, p.2⟩)) := by
  have hp : projTr (((k.charge f : ℂ) ^ 2) • handbagMat (factorKin k) 4 ⟨0, (factorKin k).q.minus, 0⟩) =
      (k.charge f : ℂ) ^ 2 * projTr (handbagMat (factorKin k) 4 ⟨0, (factorKin k).q.minus, 0⟩) := by
    have := projTr_add_smul ((k.charge f : ℂ) ^ 2) 0 (handbagMat (factorKin k) 4 ⟨0, (factorKin k).q.minus, 0⟩) 0
    simpa using this
  have hT : ∀ dens : LC → ℂ, ∫ p, bornTargetVal k f dens 4 p =
      1 / ((Nat.factorial 3 * Nat.factorial 6 : ℕ) : ℂ) * (1 / (4 * Real.pi : ℂ)) * ((k.charge f : ℂ) ^ 2 *
        ((LF.cutFactor (factorKin k).q.minus : ℂ) *
          projTr (handbagMat (factorKin k) 4 ⟨0, (factorKin k).q.minus, 0⟩) *
        ∫ p : LF.Momentum, ((|‖p.2‖ ^ 2 / 2 * (-(p.1 ^ 2)⁻¹)| : ℝ) : ℂ) *
          dens ⟨-(factorKin k).q.plus, ‖p.2‖ ^ 2 / 2 * p.1⁻¹ + -k.q.minus, p.2⟩)) := fun dens => by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    simp only [bornTargetVal, hp, cutFactor_eq_ite, Complex.ofReal_mul, Nat.cast_mul]
    ring
  cases a
  · have hI : ∫ p, antiCtCurrentVal k f 4 p = (k.charge f : ℂ) ^ 2 *
        ∫ p : LF.Momentum, (LF.cutFactor p.1 : ℂ) * bornAmpSum false k f (LF.onShell p) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun p => ?_)
      simp only [antiCtCurrentVal, bornAmpSum, legMom, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => by ring
    obtain ⟨E, ET⟩ := evalD_antiHandbagB_eq radialDimReg ct T f i x Q μr 0
    rw [mul_zero, sub_zero, ← hk] at E ET
    rw [bornSub1, E, ET, hI, hT, handbagConst, Nat.cast_mul]
    simp only [flowDensity]
    ring
  · have hI : ∫ p, ctCurrentVal k f 4 p = (k.charge f : ℂ) ^ 2 *
        ∫ p : LF.Momentum, (LF.cutFactor p.1 : ℂ) * bornAmpSum true k f (LF.onShell p) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun p => ?_)
      simp only [ctCurrentVal, bornAmpSum, legMom, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => by ring
    obtain ⟨E, ET⟩ := evalD_handbag_eq radialDimReg ct T f i x Q μr 0
    rw [mul_zero, sub_zero, ← hk] at E ET
    rw [bornSub1, E, ET, hI, hT, handbagConst, Nat.cast_mul]
    simp only [flowDensity]
    ring

/-- **[R.15a.3.p2.v197] The tree value from the closed forms**, for a flow `a` and a one-point family `ι` of outer
loops: `p⁻ = s ℓ⁻ + q⁻` on shell for `B`, `k = s ℓ` at `k⁺ = −q̂⁺` for `T₀B`. -/
theorem treeValue_of_forms (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf) (a : Bool) (f : Fin th.nf)
    (i : StructFn) (x Q μr : ℝ) {k : Kin th.nf} (hk : k = disKin th ct T i x Q μr) {ι : Type*} [Fintype ι] (i0 : ι)
    (hi : ∀ i, i = i0) {s : ℝ} (hs : s = 1 ∨ s = -1) {c : ℂ}
    (hc : c = 16 * (Real.pi : ℂ) ^ 3 * (k.charge f : ℂ) ^ 2) {B B₀ : (ι → LF.Momentum) → ℂ}
    (hB : ∀ z, B z = vtxTreePref * ((LF.cutFactor (s * (z i0).1 + k.q.minus) : ℂ) *
      bornAmpSum a k f ⟨LF.onShellMinus (s * (z i0).1 + k.q.minus) (s • (z i0).2),
        s * (z i0).1 + k.q.minus, s • (z i0).2⟩))
    (hB₀ : ∀ z, B₀ z = vtxTreePref * ((LF.cutFactor (factorKin k).q.minus : ℂ) *
      projTr (handbagMat (factorKin k) 4 ⟨0, (factorKin k).q.minus, 0⟩) *
        flowDensity a T f ⟨-(factorKin k).q.plus, s * (z i0).1, s • (z i0).2⟩)) :
    c * ((∫ z, B z) - ∫ z, B₀ z) = vtxResidue ct T a f i x Q μr := by
  have h36 : ((Nat.factorial 3 * Nat.factorial 6 : ℕ) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.2 (Nat.mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _))
  simp only [hB, hB₀]
  rw [integral_const_mul, integral_const_mul, integral_const_mul,
    integral_exact_cut i0 hi hs k.q.minus (bornAmpSum a k f),
    integral_target_cut i0 hi hs k.q.minus (fun m v => flowDensity a T f ⟨-(factorKin k).q.plus, m, v⟩),
    vtxResidue, bornSub1_eq_forms ct T a f i x Q μr hk, hc, mul_sub, mul_sub, vtxTreePref]
  exact congrArg₂ (· - ·) (tree_const _ _ _ _ _ h36) (tree_const _ _ _ _ _ h36)

end DISFact.CtGraphs
