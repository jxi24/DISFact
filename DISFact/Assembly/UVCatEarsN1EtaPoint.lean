import DISFact.Assembly.UVCatEarsN1Eta
import DISFact.Assembly.UVCatEarsN1TargetMeas

/-!
# [R.15a.3.E.h2y20] The `η → 0⁺` limit of [GE.E30b] and [GE.E30c] on a base term without cut loops

[R.15a.3.E.h2y19] brought to the evaluator, for any graph, routing and sign of `q`: a base term whose
loops are the vertex loop `u` (damped) and target-leg loops. The graph input is the *loop form* `hform`:
the pre-integrand along the free plus components is a finite sum of (function of the target-leg
components `a`) × (three-line loop integrand in `m_u`).

* [h2y20a] the value [LF.27a] of a blob times a loop;
* [h2y20b] the value of [GE.E30b] `uvBarPoint` at `η > 0`;
* [h2y20c] the angle average of the loop values as `η → 0⁺`;
* [h2y20d] the limit of the shell average [GE.E30c] `uvBarShell`;
* [h2y20e] [GE.E30a] at `ε = 0` is the `σ = 0` shell average alone. Since 2026-12-23 ([G.35s.d8], B105) the
  dim-reg value uses only this one ([R.15a.3.h10], [R.15a.3.E.h2k3]): no `σ → 0` bound is needed.
-/

namespace DISFact

open Complex Finset Filter Topology MeasureTheory

namespace LF

section Split

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **[R.15a.3.E.h2y20a]** `volume_preserving_funUnique` for any `Fintype` instance. -/
theorem measurePreserving_funUnique' (Y : Type*) [Fintype Y] [Unique Y] :
    MeasurePreserving (MeasurableEquiv.funUnique Y ℝ) volume volume := by
  obtain rfl : ‹Fintype Y› = Unique.fintype := Subsingleton.elim _ _
  exact volume_preserving_funUnique Y ℝ

/-- **[R.15a.3.E.h2y20a]** The index set of the split-off coordinate. -/
abbrev splitUnique (u : ι) : Unique {j // ¬ j ≠ u} :=
  ⟨⟨⟨u, not_not.2 rfl⟩⟩, fun j => Subtype.ext (not_not.1 j.2)⟩

/-- **[R.15a.3.E.h2y20a]** Splitting off the coordinate `u`, as a measurable equivalence. -/
noncomputable def splitEquiv (u : ι) : (ι → ℝ) ≃ᵐ ({j // j ≠ u} → ℝ) × ℝ :=
  let _ := splitUnique u
  (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => ℝ) (fun j => j ≠ u)).trans
    ((MeasurableEquiv.refl _).prodCongr (MeasurableEquiv.funUnique {j // ¬ j ≠ u} ℝ))

/-- **[R.15a.3.E.h2y20a]** -/
theorem splitEquiv_apply (u : ι) (m : ι → ℝ) :
    splitEquiv u m = (fun j : {j // j ≠ u} => m j, m u) := rfl

/-- **[R.15a.3.E.h2y20a]** -/
theorem measurePreserving_splitEquiv (u : ι) :
    MeasurePreserving (splitEquiv u) volume (volume.prod volume) := by
  let _ := splitUnique u
  have h1 := volume_preserving_piEquivPiSubtypeProd (fun _ : ι => ℝ) (fun j => j ≠ u)
  have h2 := (MeasurePreserving.id (volume : Measure ({j // j ≠ u} → ℝ))).prod
    (measurePreserving_funUnique' {j // ¬ j ≠ u})
  exact h2.comp h1

/-- **[R.15a.3.E.h2y20a]** Splitting off the coordinate `u`. -/
theorem integral_pi_split (u : ι) (g : ({j // j ≠ u} → ℝ) × ℝ → ℂ) :
    ∫ m : ι → ℝ, g (fun j => m j, m u) = ∫ p, g p ∂(volume.prod volume) := by
  rw [← (measurePreserving_splitEquiv u).integral_comp' g]
  simp only [splitEquiv_apply]

/-- **[R.15a.3.E.h2y20a]** Only the coordinate `u` is damped. -/
theorem lfDamp_single {S : ι → Bool} {u : ι} (hS : ∀ j, S j = decide (j = u)) (δ : ℝ) (m : ι → ℝ) :
    lfDamp S δ m = (1 - ((δ * m u : ℝ) : ℂ) * I)⁻¹ := by
  simp [lfDamp, hS]

/-- **[R.15a.3.E.h2y20a] The value [LF.27a] of a blob times a loop** at `η > 0`: a finite sum of blob
functions of the undamped components times three-line (or `n`-line) loop integrands in the damped
component `u` gives `Σ ∫ w · loopValue`. -/
theorem minusValue_blob_loop {n : ℕ} (hn : 0 < n) {S : ι → Bool} {u : ι}
    (hS : ∀ j, S j = decide (j = u)) {x : Fin n → ℝ} (hx : ∀ j, x j ≠ 0)
    (hinj : Function.Injective x) {β : Type*} (s : Finset β)
    {w : β → ({j // j ≠ u} → ℝ) → ℂ} {r E : ({j // j ≠ u} → ℝ) → Fin n → ℝ}
    {c : β → ({j // j ≠ u} → ℝ) → Fin n → ℂ} {R η : ℝ} (hη : 0 < η) (F : (ι → ℝ) → ℂ)
    (hF : ∀ m, F m = ∑ i ∈ s, w i (fun j => m j) *
      loopFun x (r fun j => m j) (E fun j => m j) (c i fun j => m j) η (m u))
    (hw : ∀ i ∈ s, Integrable (w i)) (hr : ∀ j, Measurable fun a => r a j)
    (hE : ∀ j, Measurable fun a => E a j) (hc : ∀ i ∈ s, ∀ j, Measurable fun a => c i a j)
    (hR : 0 ≤ R)
    (hb : ∀ i ∈ s, ∀ a, w i a ≠ 0 → ∀ j, |r a j| ≤ R ∧ |E a j| ≤ R ∧ ‖c i a j‖ ≤ R) :
    minusValue S F = ∑ i ∈ s, ∫ a, w i a * loopValue x (r a) (E a) (c i a) η := by
  unfold minusValue
  refine Tendsto.limUnder_eq ((tendsto_finsetSum s fun i hi =>
    tendsto_integral_damp_loopFun hn hx hinj (hw i hi) hr hE (hc i hi) hR (hb i hi) hη).congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  rw [← integral_finsetSum s fun i hi =>
    integrable_damp_loopFun hn hx (hw i hi) hr hE (hc i hi) hR (hb i hi) hη hδ, ← integral_pi_split]
  refine integral_congr_ae (ae_of_all _ fun m => ?_)
  simp only [lfDamp_single hS, hF, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

end Split

/-- **[R.15a.3.E.h2y20c]** For `0 < η ≤ 1` the loop value under the blob is interval integrable in the
angle. -/
theorem intervalIntegrable_loopValue {X : Type*} [MeasurableSpace X] {ν : Measure X} [SFinite ν]
    {x : Fin 3 → ℝ} (hx : ∀ j, x j ≠ 0) (hinj : Function.Injective x) {w : X → ℂ}
    (hw : Integrable w ν) {r E : ℝ → X → Fin 3 → ℝ} {c : ℝ → X → Fin 3 → ℂ} {R κ : ℝ}
    (hr : ∀ j, Measurable fun p : ℝ × X => r p.1 p.2 j)
    (hE : ∀ j, Measurable fun p : ℝ × X => E p.1 p.2 j)
    (hc : ∀ j, Measurable fun p : ℝ × X => c p.1 p.2 j) (hR : 0 ≤ R) (hκ : 0 < κ)
    (hb : ∀ φ a, w a ≠ 0 → ∀ j, |r φ a j| ≤ R ∧ |E φ a j| ≤ R ∧ ‖c φ a j‖ ≤ R)
    (hgap : ∀ φ a, w a ≠ 0 → ∀ j k, x j < 0 → 0 < x k → κ ≤ |poleGap x (r φ a) (E φ a) j k|)
    {η : ℝ} (h0 : 0 < η) (h1 : η ≤ 1) (α β : ℝ) :
    IntervalIntegrable (fun φ => ∫ a, w a * loopValue x (r φ a) (E φ a) (c φ a) η ∂ν) volume α β := by
  obtain ⟨B, hB, hBb⟩ := exists_norm_loneValue_le hx hR hκ
  simp only [loopValue_eq_loneValue (by norm_num : 0 < 3) hx hinj _ _ _ h0]
  have hm : AEStronglyMeasurable (fun p : ℝ × X =>
      w p.2 * loneValue x (r p.1 p.2) (E p.1 p.2) (c p.1 p.2) η)
      ((volume.restrict (Set.uIoc α β)).prod ν) :=
    hw.1.comp_snd.mul (measurable_loneValue hr hE hc η).aestronglyMeasurable
  rw [intervalIntegrable_iff]
  refine Integrable.mono' (g := fun _ => ∫ a, ‖w a‖ * B ∂ν)
    (intervalIntegrable_iff.1 intervalIntegrable_const) hm.integral_prod_right'
    (ae_of_all _ fun φ => ?_)
  refine norm_integral_le_of_norm_le (hw.norm.mul_const _) (ae_of_all _ fun a => ?_)
  by_cases h : w a = 0
  · simp [h]
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hBb _ _ _ (hb φ a h) (hgap φ a h) η h0.le h1) (norm_nonneg _)

/-- **[R.15a.3.E.h2y20c] Angle average of the loop values as `η → 0⁺`:** the transverse energies and the
numerators may depend on the angle `φ`; bounds and gap are uniform in `φ`, the blob does not depend on
`φ`. -/
theorem tendsto_intervalIntegral_loopValue {X : Type*} [MeasurableSpace X] {ν : Measure X} [SFinite ν]
    {x : Fin 3 → ℝ} (hx : ∀ j, x j ≠ 0) (hinj : Function.Injective x) {w : X → ℂ}
    (hw : Integrable w ν) {r E : ℝ → X → Fin 3 → ℝ} {c : ℝ → X → Fin 3 → ℂ} {R κ : ℝ}
    (hr : ∀ j, Measurable fun p : ℝ × X => r p.1 p.2 j)
    (hE : ∀ j, Measurable fun p : ℝ × X => E p.1 p.2 j)
    (hc : ∀ j, Measurable fun p : ℝ × X => c p.1 p.2 j) (hR : 0 ≤ R) (hκ : 0 < κ)
    (hb : ∀ φ a, w a ≠ 0 → ∀ j, |r φ a j| ≤ R ∧ |E φ a j| ≤ R ∧ ‖c φ a j‖ ≤ R)
    (hgap : ∀ φ a, w a ≠ 0 → ∀ j k, x j < 0 → 0 < x k → κ ≤ |poleGap x (r φ a) (E φ a) j k|)
    (α β : ℝ) :
    Tendsto (fun η => ∫ φ in α..β, ∫ a, w a * loopValue x (r φ a) (E φ a) (c φ a) η ∂ν) (𝓝[>] 0)
      (𝓝 (∫ φ in α..β, ∫ a, w a * loneValue x (r φ a) (E φ a) (c φ a) 0 ∂ν)) := by
  obtain ⟨B, hB, hBb⟩ := exists_norm_loneValue_le hx hR hκ
  have hpos : ∀ᶠ η in 𝓝[>] (0 : ℝ), 0 < η := self_mem_nhdsWithin
  have hle : ∀ᶠ η in 𝓝[>] (0 : ℝ), η ≤ 1 :=
    (eventually_le_nhds one_pos).filter_mono nhdsWithin_le_nhds
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun _ => ∫ a, ‖w a‖ * B ∂ν) ?_ ?_ intervalIntegrable_const (ae_of_all _ fun φ _ => ?_)
  · filter_upwards [hpos] with η hη
    simp only [loopValue_eq_loneValue (by norm_num : 0 < 3) hx hinj _ _ _ hη]
    have hm : AEStronglyMeasurable (fun p : ℝ × X =>
        w p.2 * loneValue x (r p.1 p.2) (E p.1 p.2) (c p.1 p.2) η)
        ((volume.restrict (Set.uIoc α β)).prod ν) :=
      hw.1.comp_snd.mul (measurable_loneValue hr hE hc η).aestronglyMeasurable
    exact hm.integral_prod_right'
  · filter_upwards [hpos, hle] with η h0 h1
    refine ae_of_all _ fun φ _ => ?_
    simp only [loopValue_eq_loneValue (by norm_num : 0 < 3) hx hinj _ _ _ h0]
    refine norm_integral_le_of_norm_le (hw.norm.mul_const _) (ae_of_all _ fun a => ?_)
    by_cases h : w a = 0
    · simp [h]
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hBb _ _ _ (hb φ a h) (hgap φ a h) η h0.le h1) (norm_nonneg _)
  · exact tendsto_integral_loopValue hx hinj hw (fun j => (hr j).comp measurable_prodMk_left)
      (fun j => (hE j).comp measurable_prodMk_left) (fun j => (hc j).comp measurable_prodMk_left)
      hR hκ (hb φ) (hgap φ)

end LF

namespace GE

variable {nf : ℕ} {Γ : CutGraph nf}

/-- **[R.15a.3.E.h2y20b]** The full loop momenta of a base term without cut loops, at the light-front
point `ℓ` with loop `u`'s transverse momentum `v` and free plus components `m`. -/
def plusLoops (ℓ : LoopMomenta Γ) (u : Fin Γ.g.loops) (v : EuclideanSpace ℝ (Fin 2))
    (m : Fin Γ.g.loops → ℝ) : FullLoop Γ :=
  fun j => ⟨m j, (Function.update ℓ u ((ℓ u).1, v) j).1, (Function.update ℓ u ((ℓ u).1, v) j).2⟩

/-- **[R.15a.3.E.h2y20b] [GE.E30b] at `η > 0` from the loop form:** on a base term without cut loops
whose only virtual loop is `u`, `uvBarPoint` is the constant prefactor times `Σ ∫ w · loopValue`. -/
theorem uvBarPoint_eq_of_loopForm (k : Kin nf) (R : MomentumRouting Γ)
    (hc : ∀ j, cutLoop (Term.base k R) j = false) (u : Fin Γ.g.loops)
    (hv : ∀ j, virtFree (Term.base k R) j = decide (j.1 = u)) (ℓ : LoopMomenta Γ) (ε : ℂ) (lsq : ℝ)
    (v : EuclideanSpace ℝ (Fin 2)) {η : ℝ} (hη : 0 < η) {n : ℕ} (hn : 0 < n) {x : Fin n → ℝ}
    (hx : ∀ j, x j ≠ 0) (hinj : Function.Injective x) {β : Type*} (s : Finset β)
    {w : β → ({j : FreeLoop (Term.base k R) // j ≠ ⟨u, hc u⟩} → ℝ) → ℂ}
    {r E : ({j : FreeLoop (Term.base k R) // j ≠ ⟨u, hc u⟩} → ℝ) → Fin n → ℝ}
    {c : β → ({j : FreeLoop (Term.base k R) // j ≠ ⟨u, hc u⟩} → ℝ) → Fin n → ℂ} {K : ℝ}
    (hform : ∀ m : FreeLoop (Term.base k R) → ℝ,
      preIntegrandD (Term.base k R) ⟨Pi.single u 1, plusLoops ℓ u v fun j => m ⟨j, hc j⟩, lsq, true⟩ η
          (4 - 2 * ε) =
        ∑ i ∈ s, w i (fun j => m j) * LF.loopFun x (r fun j => m j) (E fun j => m j)
          (c i fun j => m j) η (m ⟨u, hc u⟩))
    (hw : ∀ i ∈ s, Integrable (w i)) (hr : ∀ j, Measurable fun a => r a j)
    (hE : ∀ j, Measurable fun a => E a j) (hcm : ∀ i ∈ s, ∀ j, Measurable fun a => c i a j)
    (hK : 0 ≤ K)
    (hb : ∀ i ∈ s, ∀ a, w i a ≠ 0 → ∀ j, |r a j| ≤ K ∧ |E a j| ≤ K ∧ ‖c i a j‖ ≤ K) :
    uvBarPoint (Term.base k R) u ℓ ε lsq v η =
      ((2 * Real.pi : ℂ) ^ (4 * Γ.g.loops))⁻¹ *
        (cutJacMinus (Term.base k R) (Function.update ℓ u ((ℓ u).1, v)) : ℂ) *
        ∑ i ∈ s, ∫ a, w i a * LF.loopValue x (r a) (E a) (c i a) η := by
  rw [uvBarPoint]
  congr 1
  refine LF.minusValue_blob_loop hn (u := (⟨u, hc u⟩ : FreeLoop (Term.base k R)))
    (fun j => ?_) hx hinj s hη _ (fun m => ?_) hw hr hE hcm hK hb
  · rw [hv j]
    exact decide_eq_decide.2 (by rw [Subtype.ext_iff])
  · rw [CtGraphs.hardMapMinus_base_of_noCut k R _ _ hc, ofReal_one, one_mul]
    exact hform m

/-- **[R.15a.3.E.h2y20d] N1c-η for the shell average [GE.E30c]**, for any graph, routing and sign of
`q`: on a base term without cut loops, with constant cut Jacobian `J`, whose only virtual loop is `u` and
whose pre-integrand has the loop form with three lines, if on the support of the blob the data are bounded
and the poles of opposite-sign lines are separated, uniformly in the angle, then `G_η(σ)` has the limit
`(2π)⁻¹ ∫dφ (prefactor) Σ ∫ w · loneValue_0` as `η → 0⁺`. -/
theorem tendsto_uvBarShell_of_loopForm (k : Kin nf) (R : MomentumRouting Γ)
    (hc : ∀ j, cutLoop (Term.base k R) j = false) (u : Fin Γ.g.loops)
    (hv : ∀ j, virtFree (Term.base k R) j = decide (j.1 = u)) (J : ℝ)
    (hJ : ∀ ℓ, cutJacMinus (Term.base k R) ℓ = J) (ℓ : LoopMomenta Γ) (ε : ℂ) (tt σ : ℝ)
    {x : Fin 3 → ℝ} (hx : ∀ j, x j ≠ 0) (hinj : Function.Injective x) {β : Type*} (s : Finset β)
    {w : β → ({j : FreeLoop (Term.base k R) // j ≠ ⟨u, hc u⟩} → ℝ) → ℂ}
    {r E : ℝ → ({j : FreeLoop (Term.base k R) // j ≠ ⟨u, hc u⟩} → ℝ) → Fin 3 → ℝ}
    {c : β → ℝ → ({j : FreeLoop (Term.base k R) // j ≠ ⟨u, hc u⟩} → ℝ) → Fin 3 → ℂ} {K κ : ℝ}
    (hform : ∀ (φ η : ℝ) (m : FreeLoop (Term.base k R) → ℝ), 0 < η →
      preIntegrandD (Term.base k R) ⟨Pi.single u 1,
          plusLoops ℓ u (Real.sqrt (tt * (1 - σ)) • !₂[Real.cos φ, Real.sin φ]) fun j => m ⟨j, hc j⟩,
          -(tt * σ), true⟩ η (4 - 2 * ε) =
        ∑ i ∈ s, w i (fun j => m j) * LF.loopFun x (r φ fun j => m j) (E φ fun j => m j)
          (c i φ fun j => m j) η (m ⟨u, hc u⟩))
    (hw : ∀ i ∈ s, Integrable (w i))
    (hr : ∀ j, Measurable fun p : ℝ × ({j : FreeLoop (Term.base k R) // j ≠ ⟨u, hc u⟩} → ℝ) => r p.1 p.2 j)
    (hE : ∀ j, Measurable fun p : ℝ × ({j : FreeLoop (Term.base k R) // j ≠ ⟨u, hc u⟩} → ℝ) => E p.1 p.2 j)
    (hcm : ∀ i ∈ s, ∀ j,
      Measurable fun p : ℝ × ({j : FreeLoop (Term.base k R) // j ≠ ⟨u, hc u⟩} → ℝ) => c i p.1 p.2 j)
    (hK : 0 ≤ K) (hκ : 0 < κ)
    (hb : ∀ i ∈ s, ∀ φ a, w i a ≠ 0 → ∀ j, |r φ a j| ≤ K ∧ |E φ a j| ≤ K ∧ ‖c i φ a j‖ ≤ K)
    (hgap : ∀ i ∈ s, ∀ φ a, w i a ≠ 0 → ∀ j k, x j < 0 → 0 < x k →
      κ ≤ |LF.poleGap x (r φ a) (E φ a) j k|) :
    Tendsto (fun η => uvBarShell (Term.base k R) u ℓ ε tt η σ) (𝓝[>] 0)
      (𝓝 ((2 * Real.pi : ℂ)⁻¹ * (((2 * Real.pi : ℂ) ^ (4 * Γ.g.loops))⁻¹ * (J : ℂ) *
        ∑ i ∈ s, ∫ φ in (0 : ℝ)..(2 * Real.pi),
          ∫ a, w i a * LF.loneValue x (r φ a) (E φ a) (c i φ a) 0))) := by
  have hlim := ((tendsto_finsetSum s fun i hi => LF.tendsto_intervalIntegral_loopValue hx hinj
    (hw i hi) hr hE (hcm i hi) hK hκ (hb i hi) (hgap i hi) 0 (2 * Real.pi)).const_mul
      (((2 * Real.pi : ℂ) ^ (4 * Γ.g.loops))⁻¹ * (J : ℂ))).const_mul (2 * Real.pi : ℂ)⁻¹
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin, (eventually_le_nhds (zero_lt_one (α := ℝ))).filter_mono
    nhdsWithin_le_nhds] with η (hη : 0 < η) hη1
  have hpt : ∀ φ : ℝ, uvBarPoint (Term.base k R) u ℓ ε (-(tt * σ))
      (Real.sqrt (tt * (1 - σ)) • !₂[Real.cos φ, Real.sin φ]) η =
      ((2 * Real.pi : ℂ) ^ (4 * Γ.g.loops))⁻¹ * (J : ℂ) *
        ∑ i ∈ s, ∫ a, w i a * LF.loopValue x (r φ a) (E φ a) (c i φ a) η := fun φ => by
    rw [uvBarPoint_eq_of_loopForm k R hc u hv ℓ ε _ _ hη (by norm_num) hx hinj s
      (fun m => hform φ η m hη) hw (fun j => (hr j).comp measurable_prodMk_left)
      (fun j => (hE j).comp measurable_prodMk_left)
      (fun i hi j => (hcm i hi j).comp measurable_prodMk_left) hK (fun i hi => hb i hi φ), hJ]
  rw [uvBarShell]
  simp only [hpt]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum]
  exact fun i hi => LF.intervalIntegrable_loopValue hx hinj (hw i hi) hr hE (hcm i hi) hK hκ
    (hb i hi) (hgap i hi) hη hη1 0 (2 * Real.pi)

/-- **[R.15a.3.E.h2y20e] [GE.E30a] at `ε = 0`** is the `η → 0⁺` limit of the shell average at `σ = 0`; the
`σ`-integral has the factor `ε = 0`. -/
theorem uvBarInput_zero (t : Term Γ) (u : Fin Γ.g.loops) (ℓ : LoopMomenta Γ) (tt : ℝ) :
    uvBarInput t u ℓ 0 tt = limUnder (𝓝[>] (0 : ℝ)) fun η => uvBarShell t u ℓ 0 tt η 0 := by
  simp only [uvBarInput, zero_mul, sub_zero]

/-- **[R.15a.3.E.h2y20e] The coefficient `A₀` from an expansion of the shell limits:** if, for large
`tt`, the `σ = 0` shell average at `ε = 0` tends to `G tt` as `η → 0⁺` ([R.15a.3.E.h2y20d]), and
`G tt → G₀`, `tt (G tt − G₀) → A`, then `uvLogCoeff` of [GE.E30a] at `ε = 0` is `A`. -/
theorem uvLogCoeff_uvBarInput_zero (t : Term Γ) (u : Fin Γ.g.loops) (ℓ : LoopMomenta Γ) {G : ℝ → ℂ}
    {G₀ A : ℂ}
    (hη : ∀ᶠ tt in atTop, Tendsto (fun η => uvBarShell t u ℓ 0 tt η 0) (𝓝[>] 0) (𝓝 (G tt)))
    (h0 : Tendsto G atTop (𝓝 G₀))
    (h1 : Tendsto (fun tt : ℝ => (tt : ℂ) * (G tt - G₀)) atTop (𝓝 A)) :
    uvLogCoeff (uvBarInput t u ℓ 0) = A := by
  have he : ∀ᶠ tt in atTop, uvBarInput t u ℓ 0 tt = G tt := by
    filter_upwards [hη] with tt h
    rw [uvBarInput_zero, h.limUnder_eq]
  have hl : uvLead (uvBarInput t u ℓ 0) = G₀ :=
    (h0.congr' (he.mono fun _ h => h.symm)).limUnder_eq
  rw [uvLogCoeff, hl]
  exact (h1.congr' (he.mono fun _ h => by rw [h])).limUnder_eq

end GE

end DISFact
