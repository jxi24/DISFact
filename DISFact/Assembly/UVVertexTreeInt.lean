import DISFact.Assembly.BornVariables
import DISFact.Assembly.PartnerIdentityMomenta

/-!
# [R.15a.3.p2.v190] The change `k⁻ ↦ p⁺` for the tree values of the vertex graphs (B62 V11)

The tree values `B`, `T_{0} B` [R.15a.3.p2.v109f] are in the variables `(ℓ⁻, ℓ_T)` of the outer loop, the Born values
[R.15a.3.p2.v124e] in the light-front part `(p⁺, p_T)` of the cut momentum. No graph enters here.
-/

namespace DISFact.CtGraphs

open DISFact.GE MeasureTheory

/-- **[R.15a.3.p2.v190a]** An integral over a one-point family of loops, after a sign and a shift. -/
theorem integral_unique_affine {ι : Type*} [Fintype ι] (i0 : ι) (hi : ∀ i, i = i0) {s : ℝ} (hs : s = 1 ∨ s = -1)
    (w : LF.Momentum) (F : LF.Momentum → ℂ) : ∫ z : ι → LF.Momentum, F (s • z i0 + w) = ∫ p, F p := by
  rw [integral_comp_affine_loop (ι' := Unit) i0 hi () (fun _ => rfl) (fun ℓ' => F (ℓ' ())) s hs w]
  exact (volume_preserving_funUnique Unit LF.Momentum).integral_comp' F

/-- **[R.15a.3.p2.v190b]** The cut factor is invariant: `dp⁻/p⁻ = dp⁺/p⁺` on the mass shell. -/
theorem integral_cutFactor_flip (Φ : LC → ℂ) :
    ∫ w : LF.Momentum, (LF.cutFactor w.1 : ℂ) * Φ ⟨LF.onShellMinus w.1 w.2, w.1, w.2⟩ =
      ∫ p : LF.Momentum, (LF.cutFactor p.1 : ℂ) * Φ (LF.onShell p) := by
  rw [← (integrable_flip_iff _).2]
  have hv : ∀ᵐ z : LF.Momentum, z.2 ≠ 0 := by
    have h : ∀ᵐ v : EuclideanSpace ℝ (Fin 2), v ≠ 0 := compl_mem_ae_iff.mpr (measure_singleton 0)
    exact Measure.quasiMeasurePreserving_snd.ae h
  refine integral_congr_ae (hv.mono fun z hz => ?_)
  obtain ⟨y, v⟩ := z
  have hC : 0 < ‖v‖ ^ 2 / 2 := by have := norm_pos_iff.mpr hz; positivity
  have hf : flipFun (y, v) = (‖v‖ ^ 2 / 2 / y, v) := by
    have : v ≠ 0 := hz
    simp [flipFun, this]
  simp only [hf, flipJac, LF.onShell, LF.onShellMinus, LF.cutFactor]
  by_cases hy : 0 < y
  · have h1 : ‖v‖ ^ 2 / (2 * (‖v‖ ^ 2 / 2 / y)) = y := by field_simp
    have h2 : ‖v‖ ^ 2 / 2 / y = ‖v‖ ^ 2 / (2 * y) := by rw [div_div]
    rw [h1, if_pos (div_pos hC hy), if_pos hy, h2, ← mul_assoc, ← Complex.ofReal_mul]
    congr 2
    field_simp
  · have h3 : ¬ 0 < ‖v‖ ^ 2 / 2 / y := not_lt.2 (div_nonpos_of_nonneg_of_nonpos hC.le (not_lt.1 hy))
    rw [if_neg h3, if_neg hy]
    simp

/-- **[R.15a.3.p2.v190c]** The Jacobian of `m = p_T²/(2p⁺) − c`. -/
theorem integral_jac_flip (D : ℝ → EuclideanSpace ℝ (Fin 2) → ℂ) (c : ℝ) :
    ∫ p : LF.Momentum, ((|‖p.2‖ ^ 2 / 2 * (-(p.1 ^ 2)⁻¹)| : ℝ) : ℂ) * D (‖p.2‖ ^ 2 / 2 * p.1⁻¹ + -c) p.2 =
      ∫ w : LF.Momentum, D w.1 w.2 := by
  have h1 : ∫ w : LF.Momentum, D (w.1 + -c) w.2 = ∫ w : LF.Momentum, D w.1 w.2 := by
    have a1 := integral_unique_affine () (fun _ => rfl) (Or.inl rfl) ((-c, 0) : LF.Momentum) (fun w => D w.1 w.2)
    have a2 := integral_unique_affine () (fun _ => rfl) (Or.inl rfl) (0 : LF.Momentum) (fun w => D (w.1 + -c) w.2)
    rw [← a1, ← a2]
    simp
  refine Eq.trans ?_ ((integrable_flip_iff fun w : LF.Momentum => D (w.1 + -c) w.2).2.trans h1)
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  obtain ⟨y, v⟩ := z
  have hj : |‖v‖ ^ 2 / 2 * (-(y ^ 2)⁻¹)| = ‖v‖ ^ 2 / 2 / y ^ 2 := by
    rw [mul_neg, abs_neg, abs_of_nonneg (by positivity), ← div_eq_mul_inv]
  simp only [flipJac, hj]
  by_cases hz : v = 0
  · simp [hz]
  · simp only [flipFun, hz, ite_false, div_eq_mul_inv]

/-- **[R.15a.3.p2.v190] The exact cut line:** the outer loop integral at `p⁻ = s ℓ⁻ + q⁻`, `p` on shell, is the
integral over the light-front part of `p`. -/
theorem integral_exact_cut {ι : Type*} [Fintype ι] (i0 : ι) (hi : ∀ i, i = i0) {s : ℝ} (hs : s = 1 ∨ s = -1)
    (q : ℝ) (Φ : LC → ℂ) :
    ∫ z : ι → LF.Momentum, (LF.cutFactor (s * (z i0).1 + q) : ℂ) *
        Φ ⟨LF.onShellMinus (s * (z i0).1 + q) (s • (z i0).2), s * (z i0).1 + q, s • (z i0).2⟩ =
      ∫ p : LF.Momentum, (LF.cutFactor p.1 : ℂ) * Φ (LF.onShell p) := by
  rw [← integral_cutFactor_flip, ← integral_unique_affine i0 hi hs ((q, 0) : LF.Momentum)]
  simp

/-- **[R.15a.3.p2.v191] The hard cut line of `T_{0}`:** the outer loop integral at `k = s ℓ`. -/
theorem integral_target_cut {ι : Type*} [Fintype ι] (i0 : ι) (hi : ∀ i, i = i0) {s : ℝ} (hs : s = 1 ∨ s = -1)
    (c : ℝ) (D : ℝ → EuclideanSpace ℝ (Fin 2) → ℂ) :
    ∫ z : ι → LF.Momentum, D (s * (z i0).1) (s • (z i0).2) =
      ∫ p : LF.Momentum, ((|‖p.2‖ ^ 2 / 2 * (-(p.1 ^ 2)⁻¹)| : ℝ) : ℂ) * D (‖p.2‖ ^ 2 / 2 * p.1⁻¹ + -c) p.2 := by
  rw [integral_jac_flip, ← integral_unique_affine i0 hi hs (0 : LF.Momentum)]
  simp

end DISFact.CtGraphs
