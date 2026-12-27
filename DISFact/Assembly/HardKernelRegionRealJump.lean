import DISFact.Assembly.HardKernelRegionRealLimit
import DISFact.Regions.SpacelikeWitness

/-!
# [P4.h13.reg.b, B136] The real-emission region term was `0` for the spacelike witness

The [H3] witness `spacelikeQuarkTarget` has a density that does not depend on `ξ` on `(0, 1]` and is `0` beyond, so it
jumps at `ξ = 1`. The split continuation at fixed `(k⁻, k_T)`, which [GE.E29n] used before B136 (A), is then `0` at
every `l⁺`, although the tree density is not `0`. This is the reason for the change; the lemmas below are about the
former functional `regionInnerSplit` and no longer describe the evaluator.
-/

namespace DISFact.RegionReal

open Complex Filter Set Topology MeasureTheory _root_.DISFact.GE

variable {nf : ℕ}

/-- **[P4.h13.reg.b.d9]** The region term at fixed target momentum with the split continuation [P0.d38] in `l_T`: the
form of [GE.E29n] before B136 (A). -/
noncomputable def regionInnerSplit (h : ℝ → ℝ → ℂ) (D : ℝ → ℂ) (P x qm : ℝ) (ε : ℂ) : ℂ :=
  ∫ lp : ℝ, radialDimReg.integral (FR.transverseDim ε) 2 fun v ρ => regionF h D P x qm lp (‖v‖ ^ 2 + ρ ^ 2)

/-- **[P4.h13.reg.b.n] The region term is `0` for a density that jumps at `ξ = 1`.** If `D` vanishes for `ξ > 1`,
`D 1 ≠ 0`, and the hard factor is not `0` at the edge `k̂⁺ = P⁺` for almost all `l⁺`, then the regulated
`l_T` integral is `0` at almost every `l⁺`, for every `ε`. -/
theorem region_eq_zero_of_jump {h : ℝ → ℝ → ℂ} {D : ℝ → ℂ} {P x qm : ℝ} (hP : 0 < P) (hq : 0 < qm)
    (hx : x < 1) (hD0 : ∀ ξ, 1 < ξ → D ξ = 0) (hD1 : D 1 ≠ 0)
    (hh : ∀ᵐ lp : ℝ, 0 < lp → lp < (1 - x) * P → h lp (2 * lp * qm * (1 - lp / ((1 - x) * P))) ≠ 0) (ε : ℂ) :
    regionInnerSplit h D P x qm ε = 0 := by
  unfold regionInnerSplit
  refine integral_eq_zero_of_ae ?_
  filter_upwards [hh] with lp hlp
  rcases le_or_gt lp 0 with hl | hl
  · rw [regionF_of_nonpos hl]
    exact DR.splitDR_iso_of_jump (F := fun _ => 0) (t₀ := 0) (fun _ _ _ => rfl) (fun h => absurd h (lt_irrefl _)) _
  set t₀ : ℝ := 2 * lp * qm * (1 - lp / ((1 - x) * P)) with ht₀
  have hbeyond : ∀ t, 0 < t → t₀ < t → regionF h D P x qm lp t = 0 := by
    intro t ht htt
    by_cases h2 : 2 * lp * qm ≤ t
    · exact regionF_eq_zero hl h2
    have hb : 0 < 2 * lp * qm := by positivity
    have hu1 : t / (2 * lp * qm) < 1 := (div_lt_one hb).2 (not_le.1 h2)
    have hu0 : 0 < t / (2 * lp * qm) := by positivity
    have e : 2 * lp * qm * (t / (2 * lp * qm)) = t := by field_simp
    obtain ⟨-, e2⟩ := frac_of_lp (x := x) hP hq hl hu1
    rw [e] at e2
    have h3 : 1 - lp / ((1 - x) * P) < t / (2 * lp * qm) := by
      rw [lt_div_iff₀ hb, mul_comm]; exact htt
    set u := t / (2 * lp * qm)
    have h1 : 0 < 1 - u := by linarith
    have hξ : 1 < x + lp / ((1 - u) * P) := by
      rw [← sub_lt_iff_lt_add', lt_div_iff₀ (by positivity)]
      have hx' : 0 < (1 - x) * P := mul_pos (by linarith) hP
      have h4 : (1 - u) * ((1 - x) * P) < lp := by
        rw [← lt_div_iff₀ hx']; linarith
      linarith
    unfold regionF
    rw [e2, hD0 _ hξ]; simp
  refine DR.splitDR_iso_of_jump (t₀ := t₀) hbeyond (fun hpos hcont => ?_) _
  have hb : 0 < 2 * lp * qm := by positivity
  have hx' : 0 < 1 - x := by linarith
  have h5 : 0 < 1 - lp / ((1 - x) * P) := by
    by_contra hc
    exact absurd hpos (not_lt.2 (mul_nonpos_of_nonneg_of_nonpos hb.le (not_lt.1 hc)))
  have h6 : 0 < lp / ((1 - x) * P) := by positivity
  have hF0 : regionF h D P x qm lp t₀ = 0 := by
    refine tendsto_nhds_unique (hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi t₀))) ?_
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (hbeyond t (hpos.trans ht) ht).symm
  obtain ⟨e1, e2⟩ := frac_of_lp (x := x) hP hq hl (by linarith : 1 - lp / ((1 - x) * P) < 1)
  have e3 : x + lp / ((1 - (1 - lp / ((1 - x) * P))) * P) = 1 := by
    have : lp / (lp / ((1 - x) * P) * P) = 1 - x := by field_simp
    rw [sub_sub_cancel, this]; ring
  rw [e3] at e2
  rw [← ht₀] at e1 e2
  unfold regionF at hF0
  rw [e2, e1, sub_sub_cancel] at hF0
  have hlt : lp < (1 - x) * P := by rwa [sub_pos, div_lt_one (by positivity)] at h5
  have hc1 : (LF.cutFactor lp : ℂ) ≠ 0 := by
    rw [LF.cutFactor, ite_eq_left hl]; exact_mod_cast (div_pos Real.pi_pos hl).ne'
  have hc2 : (LF.cutFactor (qm * (lp / ((1 - x) * P))) : ℂ) ≠ 0 := by
    rw [LF.cutFactor, ite_eq_left (mul_pos hq h6)]; exact_mod_cast (div_pos Real.pi_pos (mul_pos hq h6)).ne'
  exact mul_ne_zero hc1 (mul_ne_zero hc2 (mul_ne_zero (hlp hl hlt) hD1)) hF0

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
    regionInnerSplit h D P x qm ε = 0 := by
  by_cases h1 : D 1 = 0
  · unfold regionInnerSplit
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
    regionInnerSplit h (fun ξ => (spacelikeQuarkTarget nf f).treeQuarkDensity f ⟨ξ * 1, p.1, p.2⟩) 1 x qm ε = 0 := by
  have h0 : ∀ ξ : ℝ, 1 < ξ → (spacelikeQuarkTarget nf f).treeQuarkDensity f ⟨ξ * 1, p.1, p.2⟩ = 0 := fun ξ hξ => by
    rw [mul_one]; exact spacelike_density_zero f hξ _ _
  have h1 : ∀ ξ : ℝ, 0 < ξ → ξ ≤ 1 → (spacelikeQuarkTarget nf f).treeQuarkDensity f ⟨ξ * 1, p.1, p.2⟩ =
      (spacelikeQuarkTarget nf f).treeQuarkDensity f ⟨1 * 1, p.1, p.2⟩ := fun ξ h2 h3 => by
    rw [mul_one, mul_one]; exact spacelike_density_plus f h2 h3 _ _
  generalize (spacelikeQuarkTarget nf f).treeQuarkDensity f = ρ at h0 h1 ⊢
  exact region_eq_zero_of_const one_pos hq hx0 hx h0 h1 hh ε

end DISFact.RegionReal
