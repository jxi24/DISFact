import DISFact.Assembly.HardKernelRegionRealLimit
import DISFact.Regions.SpacelikeWitness

/-!
# [P4.h13.reg.b, B136] The real-emission region term is `0` for the spacelike witness

The [H3] witness `spacelikeQuarkTarget` has a density that does not depend on `ξ` on `(0, 1]` and is `0` beyond, so it
jumps at `ξ = 1`. The evaluator's split continuation at fixed `(k⁻, k_T)` is then `0` at every `l⁺`, although the
tree density is not `0`. So the region term is not the kernel on `f⁰` for every target with [H3].
-/

namespace DISFact.RegionReal

open Complex Filter Set Topology MeasureTheory _root_.DISFact.GE

variable {nf : ℕ}

/-- **[P4.h13.reg.b.n3]** On `0 < k⁺ ≤ 1` the density of the witness does not depend on `k⁺`. -/
theorem spacelike_density_plus (f : Fin nf) {A : ℝ} (h0 : 0 < A) (h1 : A ≤ 1) (m : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    (spacelikeQuarkTarget nf f).treeQuarkDensity f ⟨A, m, v⟩ =
      (spacelikeQuarkTarget nf f).treeQuarkDensity f ⟨1, m, v⟩ := by
  unfold TargetSubgraph.treeQuarkDensity
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  refine congrArg _ ?_
  have hA : |A| ≤ 1 := by rwa [abs_of_pos h0]
  simp only [spacelikeQuarkTarget, TargetSubgraph.mulMomWeight, spacelikeWeight, gaussQuarkTarget,
    TargetSubgraph.mulWeight, gaussTarget]
  split_ifs with c1 c2 c2
  · simp [Fin.prod_univ_two]
  · exact absurd ⟨c1.1, by simp [Finset.sum_filter, Fin.sum_univ_two, Fin.forall_fin_two]⟩ c2
  · exact absurd ⟨c2.1, by simp [Finset.sum_filter, Fin.sum_univ_two, Fin.forall_fin_two, h0, h1, hA]⟩ c1
  · simp

/-- **[P4.h13.reg.b.n4]** The density of the witness is `0` for `k⁺ > 1`. -/
theorem spacelike_density_zero (f : Fin nf) {A : ℝ} (h1 : 1 < A) (m : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    (spacelikeQuarkTarget nf f).treeQuarkDensity f ⟨A, m, v⟩ = 0 := by
  unfold TargetSubgraph.treeQuarkDensity
  refine Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
  have hA : ¬ A ≤ 1 := not_le.2 h1
  simp only [spacelikeQuarkTarget, TargetSubgraph.mulMomWeight, spacelikeWeight, gaussQuarkTarget,
    TargetSubgraph.mulWeight, gaussTarget]
  simp [Finset.sum_filter, Fin.sum_univ_two, Fin.forall_fin_two, Fin.prod_univ_two, hA]

/-- **[P4.h13.reg.b.n5]** A density that is constant on `(0, 1]` and `0` beyond gives the region term `0`. -/
theorem region_eq_zero_of_const {h : ℝ → ℝ → ℂ} {D : ℝ → ℂ} {P x qm : ℝ} (hP : 0 < P) (hq : 0 < qm) (hx0 : 0 < x)
    (hx : x < 1) (hD0 : ∀ ξ, 1 < ξ → D ξ = 0) (hDc : ∀ ξ, 0 < ξ → ξ ≤ 1 → D ξ = D 1)
    (hh : ∀ᵐ lp : ℝ, 0 < lp → lp < (1 - x) * P → h lp (2 * lp * qm * (1 - lp / ((1 - x) * P))) ≠ 0) (ε : ℂ) :
    regionInner h D P x qm ε = 0 := by
  by_cases h1 : D 1 = 0
  · unfold regionInner
    refine integral_eq_zero_of_ae (Eventually.of_forall fun lp => ?_)
    have hF : ∀ t, 0 < t → regionF h D P x qm lp t = 0 := by
      intro t ht
      rcases le_or_gt lp 0 with hl | hl
      · rw [regionF_of_nonpos hl]
      by_cases h2 : 2 * lp * qm ≤ t
      · exact regionF_eq_zero hl h2
      have hb : 0 < 2 * lp * qm := by positivity
      have hu1 : t / (2 * lp * qm) < 1 := (div_lt_one hb).2 (not_le.1 h2)
      have e : 2 * lp * qm * (t / (2 * lp * qm)) = t := by field_simp
      obtain ⟨-, e2⟩ := frac_of_lp (x := x) hP hq hl hu1
      rw [e] at e2
      have h3 : 0 < x + lp / ((1 - t / (2 * lp * qm)) * P) := by
        have : 0 < 1 - t / (2 * lp * qm) := by linarith
        positivity
      have h4 : D (x + lp / ((1 - t / (2 * lp * qm)) * P)) = 0 := by
        rcases le_or_gt (x + lp / ((1 - t / (2 * lp * qm)) * P)) 1 with h5 | h5
        · rw [hDc _ h3 h5, h1]
        · exact hD0 _ h5
      unfold regionF
      rw [e2, h4]; simp
    exact DR.splitDR_iso_of_jump (t₀ := 0) (fun t ht _ => hF t ht) (fun h => absurd h (lt_irrefl _)) _
  · exact region_eq_zero_of_jump hP hq hx hD0 h1 hh ε

/-- **[P4.h13.reg.b.n6] The region term is `0` for the witness**, at every target momentum and every `ε`, for a hard
factor that is not `0` at the edge `k̂⁺ = P⁺`. -/
theorem region_spacelike_eq_zero (f : Fin nf) {h : ℝ → ℝ → ℂ} {x qm : ℝ} (hq : 0 < qm) (hx0 : 0 < x) (hx : x < 1)
    (hh : ∀ᵐ lp : ℝ, 0 < lp → lp < (1 - x) * 1 → h lp (2 * lp * qm * (1 - lp / ((1 - x) * 1))) ≠ 0) (ε : ℂ)
    (p : LF.Momentum) :
    regionInner h (fun ξ => (spacelikeQuarkTarget nf f).treeQuarkDensity f ⟨ξ * 1, p.1, p.2⟩) 1 x qm ε = 0 := by
  have h0 : ∀ ξ : ℝ, 1 < ξ → (spacelikeQuarkTarget nf f).treeQuarkDensity f ⟨ξ * 1, p.1, p.2⟩ = 0 := fun ξ hξ => by
    rw [mul_one]; exact spacelike_density_zero f hξ _ _
  have h1 : ∀ ξ : ℝ, 0 < ξ → ξ ≤ 1 → (spacelikeQuarkTarget nf f).treeQuarkDensity f ⟨ξ * 1, p.1, p.2⟩ =
      (spacelikeQuarkTarget nf f).treeQuarkDensity f ⟨1 * 1, p.1, p.2⟩ := fun ξ h2 h3 => by
    rw [mul_one, mul_one]; exact spacelike_density_plus f h2 h3 _ _
  generalize (spacelikeQuarkTarget nf f).treeQuarkDensity f = ρ at h0 h1 ⊢
  exact region_eq_zero_of_const one_pos hq hx0 hx h0 h1 hh ε

end DISFact.RegionReal
