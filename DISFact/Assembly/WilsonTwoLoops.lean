import DISFact.Assembly.WilsonTwoSlice
import DISFact.Assembly.OrderOneWardCut
import DISFact.Assembly.UVCatEarsRelabel

/-!
# [P4.h12.b] The three-loop integrals of the graphs with two target K gluons

Change of variables from the loop momenta of any routing to the total momentum `K` and the gluon momenta `g₁`, `g₂`: the rows of
the three lines form a unimodular matrix. DIS side: one minus component is solved by the cut line, and the cut weight turns `κ⁺`
into `K⁻`. PDF side: `K⁺` is pinned and all minus components are free. Models: [P4.h8.w.h24], [P4.h8.w.h25].
-/

namespace DISFact

namespace OrderTwo

open _root_.DISFact.GE OrderOne MeasureTheory Filter Topology

/-- **[P4.h12.b.q1]** The two poles times a regular amplitude are integrable at each `η > 0`. -/
theorem integrable_twoPole {Y : Type*} [MeasurableSpace Y] {μ : Measure Y} [SFinite μ] {a : ℝ} (ha : 0 < a) {F : Y → ℝ → ℝ → ℂ}
    (hF : TwoPoleRegular a μ F) (σ τ : Bool) {η : ℝ} (hη : 0 < η) :
    Integrable (fun q : Y × ℝ × ℝ => wardKernel σ η q.2.1 * wardKernel τ η q.2.2 * F q.1 q.2.1 q.2.2)
      (μ.prod (volume.prod volume)) := by
  have hne : ∀ᵐ s : ℝ, s ≠ 0 := compl_mem_ae_iff.mpr (measure_singleton (μ := (volume : Measure ℝ)) 0)
  have n1 : ∀ᵐ q ∂(μ.prod (volume : Measure ℝ)), q.2 ≠ 0 := Measure.quasiMeasurePreserving_snd.ae hne
  have n2 : ∀ᵐ q ∂(μ.prod ((volume : Measure ℝ).prod (volume : Measure ℝ))), q.2.1 ≠ 0 :=
    Measure.quasiMeasurePreserving_snd.ae (Measure.quasiMeasurePreserving_fst.ae hne)
  have n3 : ∀ᵐ q ∂(μ.prod ((volume : Measure ℝ).prod (volume : Measure ℝ))), q.2.2 ≠ 0 :=
    Measure.quasiMeasurePreserving_snd.ae (Measure.quasiMeasurePreserving_snd.ae hne)
  obtain ⟨i0, -⟩ := tendsto_planePole (g := fun q : Y × ℝ × ℝ => twoPoleRem a F q.1 q.2.1 q.2.2)
    (s := fun q => q.2.1) (t := fun q => q.2.2) (by fun_prop) (by fun_prop) n2 n3 hF.plane σ τ
  obtain ⟨i1, -⟩ := tendsto_linePole (g := fun q : Y × ℝ => F q.1 q.2 0 - F q.1 0 0 * (wilsonCutoff a q.2 : ℂ))
    (s := fun q => q.2) (by fun_prop) n1 hF.line₁ σ
  obtain ⟨i2, -⟩ := tendsto_linePole (g := fun q : Y × ℝ => F q.1 0 q.2 - F q.1 0 0 * (wilsonCutoff a q.2 : ℂ))
    (s := fun q => q.2) (by fun_prop) n1 hF.line₂ τ
  have k1 := integrable_wardKernel_cutoff σ ha hη
  have k2 := integrable_wardKernel_cutoff τ ha hη
  have pa := (measurePreserving_prodAssoc μ (volume : Measure ℝ) (volume : Measure ℝ)).symm
  have ps := measurePreserving_poleSwap μ
  have Q1 : Integrable (fun q : Y × ℝ × ℝ => wardKernel σ η q.2.1 * (F q.1 q.2.1 0 - F q.1 0 0 * (wilsonCutoff a q.2.1 : ℂ)) *
      (wardKernel τ η q.2.2 * (wilsonCutoff a q.2.2 : ℂ))) (μ.prod (volume.prod volume)) :=
    pa.integrable_comp_of_integrable ((i1 η).mul_prod k2)
  have Q2 : Integrable (fun q : Y × ℝ × ℝ => wardKernel τ η q.2.2 * (F q.1 0 q.2.2 - F q.1 0 0 * (wilsonCutoff a q.2.2 : ℂ)) *
      (wardKernel σ η q.2.1 * (wilsonCutoff a q.2.1 : ℂ))) (μ.prod (volume.prod volume)) :=
    ps.integrable_comp_of_integrable ((i2 η).mul_prod k1)
  refine ((((i0 η).add Q1).add Q2).add (hF.corner.mul_prod (k1.mul_prod k2))).congr (ae_of_all _ fun q => ?_)
  simp only [twoPoleRem, Pi.add_apply]
  ring

/-! ### Unimodular changes of the two gluon loops -/

/-- **[P4.h12.b.q2]** Elimination of one variable from a unimodular `3 × 3` matrix leaves a unimodular `2 × 2` matrix. -/
theorem abs_det_elim (r : Matrix (Fin 3) (Fin 3) ℝ) (hr : |r.det| = 1) (j : Fin 3) (hj : r 0 j = 1 ∨ r 0 j = -1) :
    |(Matrix.of fun i k : Fin 2 => r i.succ (j.succAbove k) - r i.succ j * r 0 j * r 0 (j.succAbove k)).det| = 1 := by
  have hs : r 0 j * r 0 j = 1 := by rcases hj with h | h <;> rw [h] <;> norm_num
  have ha : |r 0 j| = 1 := by rcases hj with h | h <;> rw [h] <;> norm_num
  have key : (Matrix.of fun i k : Fin 2 => r i.succ (j.succAbove k) - r i.succ j * r 0 j * r 0 (j.succAbove k)).det =
        r 0 j * r.det ∨
      (Matrix.of fun i k : Fin 2 => r i.succ (j.succAbove k) - r i.succ j * r 0 j * r 0 (j.succAbove k)).det =
        -(r 0 j * r.det) := by
    have s0 : (0 : Fin 2).succ = (1 : Fin 3) := rfl
    have s1 : (1 : Fin 2).succ = (2 : Fin 3) := rfl
    rw [Matrix.det_fin_two, Matrix.det_fin_three]
    simp only [Matrix.of_apply, s0, s1]
    match j, hs with
    | 0, hs =>
      have a0 : (0 : Fin 3).succAbove 0 = 1 := rfl
      have a1 : (0 : Fin 3).succAbove 1 = 2 := rfl
      rw [a0, a1]
      left; linear_combination (-(r 1 1 * r 2 2 - r 1 2 * r 2 1)) * hs
    | 1, hs =>
      have a0 : (1 : Fin 3).succAbove 0 = 0 := rfl
      have a1 : (1 : Fin 3).succAbove 1 = 2 := rfl
      rw [a0, a1]
      right; linear_combination (-(r 1 0 * r 2 2 - r 1 2 * r 2 0)) * hs
    | 2, hs =>
      have a0 : (2 : Fin 3).succAbove 0 = 0 := rfl
      have a1 : (2 : Fin 3).succAbove 1 = 1 := rfl
      rw [a0, a1]
      left; linear_combination (-(r 1 0 * r 2 1 - r 1 1 * r 2 0)) * hs
  rcases key with h | h <;> rw [h] <;> simp [abs_mul, ha, hr]

/-- **[P4.h12.b.q3]** An affine unimodular change of the second factor, with a shift that depends on the first. -/
theorem integral_skew_matMap {X M : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M] [MeasureSpace M] [BorelSpace M]
    [(volume : Measure M).IsAddHaarMeasure] (μ : Measure X) [SFinite μ] (A : Matrix (Fin 2) (Fin 2) ℝ) (hA : |A.det| = 1)
    (w : X → Fin 2 → M) (hw : Measurable w) (F : X × (Fin 2 → M) → ℂ) :
    ∫ p, F (p.1, matMap A p.2 + w p.1) ∂(μ.prod volume) = ∫ p, F p ∂(μ.prod volume) := by
  haveI : ProperSpace M := FiniteDimensional.proper_real M
  haveI : SecondCountableTopology M := inferInstance
  have hu : IsUnit A.det := isUnit_iff_ne_zero.2 fun h => by simp [h] at hA
  have hBA : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A hu
  have hAB : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hu
  have cA : Continuous (matMap (M := M) A) := LinearMap.continuous_of_finiteDimensional _
  have cB : Continuous (matMap (M := M) A⁻¹) := LinearMap.continuous_of_finiteDimensional _
  let e : X × (Fin 2 → M) ≃ᵐ X × (Fin 2 → M) :=
    { toFun := fun p => (p.1, matMap A p.2 + w p.1)
      invFun := fun p => (p.1, matMap A⁻¹ (p.2 - w p.1))
      left_inv := fun p => by simp [matMap_mul, hBA, matMap_one]
      right_inv := fun p => by simp [matMap_mul, hAB, matMap_one]
      measurable_toFun := measurable_fst.prodMk ((cA.measurable.comp measurable_snd).add (hw.comp measurable_fst))
      measurable_invFun := measurable_fst.prodMk (cB.measurable.comp (measurable_snd.sub (hw.comp measurable_fst))) }
  have h : MeasurePreserving e (μ.prod volume) (μ.prod volume) :=
    (MeasurePreserving.id μ).skew_product (g := fun a z => matMap A z + w a)
      ((cA.measurable.comp measurable_snd).add (hw.comp measurable_fst))
      (ae_of_all _ fun a => (measurePreserving_matMap_add A hA (w a)).map_eq)
  exact h.integral_comp' F

/-- **[P4.h12.b.q4]** The measure on light-front momenta is a Haar measure. -/
theorem momentum_haar : (volume : Measure LF.Momentum).IsAddHaarMeasure :=
  (inferInstance : ((volume : Measure ℝ).prod (volume : Measure (EuclideanSpace ℝ (Fin 2)))).IsAddHaarMeasure)

/-- **[P4.h12.b.q5]** Row `i` applied to all loops, split at the loop `j`. -/
theorem row_split {M : Type*} [AddCommGroup M] [Module ℝ M] (r : Fin 3 → ℝ) (j : Fin 3) (X : Fin 3 → M) :
    ∑ x, r x • X x = r j • X j + ∑ k : Fin 2, r (j.succAbove k) • X (j.succAbove k) :=
  Fin.sum_univ_succAbove _ j

/-- **[P4.h12.b.q6]** The rows `1`, `2` after elimination of loop `j` with row `0`. -/
theorem row_elim {M : Type*} [NormedAddCommGroup M] [NormedSpace ℝ M] (r : Matrix (Fin 3) (Fin 3) ℝ) (j : Fin 3)
    (hs : r 0 j * r 0 j = 1) (X : Fin 3 → M) (i : Fin 2) :
    ∑ x, r i.succ x • X x =
      matMap (Matrix.of fun i k : Fin 2 => r i.succ (j.succAbove k) - r i.succ j * r 0 j * r 0 (j.succAbove k))
        (fun k => X (j.succAbove k)) i + (r i.succ j * r 0 j) • ∑ x, r 0 x • X x := by
  rw [row_split (r i.succ) j X, row_split (r 0) j X, matMap_apply]
  simp only [Matrix.of_apply, Fin.sum_univ_two]
  have h : (r i.succ j * r 0 j) • r 0 j • X j = r i.succ j • X j := by rw [smul_smul, mul_assoc, hs, mul_one]
  rw [smul_add, h]
  module

/-- **[P4.h12.b.q6a]** A choice of the loop `j` that gives row `0` a prescribed value. -/
theorem exists_row_value {M : Type*} [AddCommGroup M] [Module ℝ M] (r : Fin 3 → ℝ) (j : Fin 3) (hs : r j * r j = 1)
    (y : Fin 2 → M) (B : M) : ∃ X : Fin 3 → M, (∀ k, X (j.succAbove k) = y k) ∧ ∑ x, r x • X x = B := by
  refine ⟨j.insertNth (α := fun _ => M) (r j • (B - ∑ k : Fin 2, r (j.succAbove k) • y k)) y,
    fun k => Fin.insertNth_apply_succAbove (α := fun _ => M) _ _ _ _, ?_⟩
  rw [row_split, Fin.insertNth_apply_same]
  simp only [Fin.insertNth_apply_succAbove, smul_smul, hs, one_smul, sub_add_cancel]

/-- **[P4.h12.b.q7] Loop integral with one cut line, three loops:** `r` are the rows of the cut line and of the two gluon lines, `j` is
the solve loop. At light-front momentum `κ` of the cut line the pre-integrand has the hard momentum `S κ` and the minus component `B κ`
there. -/
theorem integral_three_cut {N : ℕ} (hN : N = 3) (r : Fin 3 → Fin N → ℝ)
    (hr : ∀ h : N = 3, |(Matrix.of fun i k : Fin 3 => r i (Fin.cast h.symm k)).det| = 1) (j : Fin N)
    (hj : r 0 j = 1 ∨ r 0 j = -1) (B : LF.Momentum → ℝ) (S : LF.Momentum → LF.Momentum) (hS : Measurable S)
    (P : (Fin N → LF.Momentum) → ({x : Fin N // x ≠ j} → ℝ) → ℂ) (F : LF.Momentum × (Fin 2 → LF.Momentum) → (Fin 2 → ℝ) → ℂ)
    (hP : ∀ ℓ m (ℓ' : Fin N → LF.Momentum) (M : Fin N → ℝ), (∀ x, x ≠ j → ℓ' x = ℓ x) →
      ∑ x, r 0 x • ℓ' x = S (∑ x, r 0 x • ℓ x) →
      (∀ x : {x : Fin N // x ≠ j}, M x.1 = m x) → ∑ x, r 0 x • M x = B (∑ x, r 0 x • ℓ x) →
      P ℓ m = F (∑ x, r 0 x • ℓ x, fun i => ∑ x, r i.succ x • ℓ' x) fun i => ∑ x, r i.succ x • M x) :
    ∫ ℓ, ∫ m, P ℓ m = ∫ p, ∫ y, F p y := by
  subst hN
  have hr1 : |(Matrix.of r).det| = 1 := hr rfl
  have hs : r 0 j * r 0 j = 1 := by rcases hj with h | h <;> rw [h] <;> norm_num
  set A : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i k => r i.succ (j.succAbove k) - r i.succ j * r 0 j * r 0 (j.succAbove k) with hAd
  have hA : |A.det| = 1 := abs_det_elim (Matrix.of r) hr1 j hj
  haveI := momentum_haar
  let sh : LF.Momentum → Fin 2 → LF.Momentum := fun u i => (r i.succ j * r 0 j) • S u
  -- the free minus components
  have inner : ∀ ℓ, ∫ m, P ℓ m = ∫ y, F (∑ x, r 0 x • ℓ x, matMap A (fun k => ℓ (j.succAbove k)) + sh (∑ x, r 0 x • ℓ x)) y := by
    intro ℓ
    have h1 := (volume_measurePreserving_piCongrLeft (fun _ : {x : Fin 3 // x ≠ j} => ℝ) (finSuccAboveEquiv j)).integral_comp' (P ℓ)
    rw [← h1]
    let w : Fin 2 → ℝ := fun i => r i.succ j * r 0 j * B (∑ x, r 0 x • ℓ x)
    have hu : IsUnit A.det := isUnit_iff_ne_zero.2 fun h => by simp [h] at hA
    have h2 : MeasurePreserving (matMapAddEquiv (M := ℝ) A A⁻¹ (Matrix.nonsing_inv_mul A hu) (Matrix.mul_nonsing_inv A hu) w)
        volume volume := measurePreserving_matMap_add A hA w
    rw [← h2.integral_comp' (F (∑ x, r 0 x • ℓ x, matMap A (fun k => ℓ (j.succAbove k)) + sh (∑ x, r 0 x • ℓ x)))]
    obtain ⟨ℓ', l1, l2⟩ := exists_row_value (r 0) j hs (fun k => ℓ (j.succAbove k)) (S (∑ x, r 0 x • ℓ x))
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    obtain ⟨M, M2, hB⟩ := exists_row_value (r 0) j hs y (B (∑ x, r 0 x • ℓ x))
    refine (hP ℓ _ ℓ' M (fun x hx => ?_) l2 (fun x => ?_) hB).trans
      (congrArg₂ F (Prod.ext rfl (funext fun i => ?_)) (funext fun i => ?_))
    · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hx
      exact l1 k
    · obtain ⟨k, rfl⟩ := (finSuccAboveEquiv j).surjective x
      exact (M2 k).trans (Equiv.piCongrLeft_apply_apply (fun _ : {x : Fin 3 // x ≠ j} => ℝ) (finSuccAboveEquiv j) y k).symm
    · refine (row_elim (Matrix.of r) j hs ℓ' i).trans ?_
      change matMap A (fun k => ℓ' (j.succAbove k)) i + (r i.succ j * r 0 j) • ∑ x, r 0 x • ℓ' x = _
      rw [l2, show (fun k => ℓ' (j.succAbove k)) = fun k => ℓ (j.succAbove k) from funext l1]
      rfl
    · refine (row_elim (Matrix.of r) j hs M i).trans ?_
      change matMap A (fun k => M (j.succAbove k)) i + (r i.succ j * r 0 j) • ∑ x, r 0 x • M x = (matMap A y + w) i
      rw [hB, show (fun k => M (j.succAbove k)) = y from funext M2]
      rfl
  simp only [inner]
  -- the light-front components
  let G : LF.Momentum × (Fin 2 → LF.Momentum) → ℂ := fun p => ∫ y, F p y
  have o1 := (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => LF.Momentum) j).integral_comp'
    (fun p : LF.Momentum × (Fin 2 → LF.Momentum) =>
      G (r 0 j • p.1 + ∑ k, r 0 (j.succAbove k) • p.2 k,
        matMap A p.2 + sh (r 0 j • p.1 + ∑ k, r 0 (j.succAbove k) • p.2 k)))
  refine Eq.trans (integral_congr_ae (ae_of_all _ fun ℓ => ?_)) (o1.trans ?_)
  · change G (∑ x, r 0 x • ℓ x, matMap A (fun k => ℓ (j.succAbove k)) + sh (∑ x, r 0 x • ℓ x)) = _
    rw [row_split (r 0) j ℓ]
    rfl
  -- first the cut line at fixed gluon loops, then the gluon loops at fixed cut line
  haveI i1 := momentum_volume_invariant.1
  haveI i2 := momentum_volume_invariant.2
  let H : LF.Momentum × (Fin 2 → LF.Momentum) → ℂ := fun p => G (p.1, matMap A p.2 + sh p.1)
  have o2 : ∫ p : LF.Momentum × (Fin 2 → LF.Momentum), H (r 0 j • p.1 + ∑ k, r 0 (j.succAbove k) • p.2 k, p.2) = ∫ p, H p := by
    let e : LF.Momentum × (Fin 2 → LF.Momentum) ≃ᵐ LF.Momentum × (Fin 2 → LF.Momentum) :=
      { toFun := fun p => (r 0 j • p.1 + ∑ k, r 0 (j.succAbove k) • p.2 k, p.2)
        invFun := fun p => (r 0 j • (p.1 - ∑ k, r 0 (j.succAbove k) • p.2 k), p.2)
        left_inv := fun p => by simp [smul_smul, hs]
        right_inv := fun p => by simp [smul_smul, hs]
        measurable_toFun := by simp only [Equiv.coe_fn_mk]; fun_prop
        measurable_invFun := by simp only [Equiv.coe_fn_symm_mk]; fun_prop }
    have he : MeasurePreserving e volume volume := by
      have hsw : MeasurePreserving (Prod.swap : LF.Momentum × (Fin 2 → LF.Momentum) → _) volume volume :=
        Measure.measurePreserving_swap
      have hsw' : MeasurePreserving (Prod.swap : (Fin 2 → LF.Momentum) × LF.Momentum → _) volume volume :=
        Measure.measurePreserving_swap
      have hsk : MeasurePreserving (fun p : (Fin 2 → LF.Momentum) × LF.Momentum =>
          (p.1, r 0 j • p.2 + ∑ k, r 0 (j.succAbove k) • p.1 k)) volume volume :=
        (MeasurePreserving.id (volume : Measure (Fin 2 → LF.Momentum))).skew_product
          (g := fun a z => r 0 j • z + ∑ k, r 0 (j.succAbove k) • a k) (by fun_prop)
          (ae_of_all _ fun a => (measurePreserving_sign_shift volume (r 0 j) hj _).map_eq)
      exact hsw'.comp (hsk.comp hsw)
    exact he.integral_comp' H
  refine o2.trans ?_
  exact integral_skew_matMap (volume : Measure LF.Momentum) A hA sh
    (measurable_pi_iff.2 fun i => hS.const_smul (r i.succ j * r 0 j)) G

/-- **[P4.h12.b.q8] Loop integral with a pinned loop, three loops:** the row of the pinned line is the loop `j`. -/
theorem integral_three_pinned {N : ℕ} (hN : N = 3) (r : Fin 3 → Fin N → ℝ)
    (hr : ∀ h : N = 3, |(Matrix.of fun i k : Fin 3 => r i (Fin.cast h.symm k)).det| = 1) (j : Fin N)
    (hj : ∀ x, r 0 x = if x = j then 1 else 0) (μ : Fin N → Measure LF.Momentum) [∀ i, SigmaFinite (μ i)] (ν : Measure LF.Momentum)
    [SFinite ν] (h0 : μ j = ν) (h1 : ∀ x, x ≠ j → μ x = volume)
    (P : (Fin N → LF.Momentum) → (Fin N → ℝ) → ℂ) (F : LF.Momentum × (Fin 2 → LF.Momentum) → (Fin 3 → ℝ) → ℂ)
    (hP : ∀ ℓ m, P ℓ m = F (∑ x, r 0 x • ℓ x, fun i => ∑ x, r i.succ x • ℓ x) fun i => ∑ x, r i x • m x) :
    ∫ ℓ, (∫ m, P ℓ m) ∂Measure.pi μ = ∫ p, (∫ y, F p y) ∂(ν.prod volume) := by
  subst hN
  have hr1 : |(Matrix.of r).det| = 1 := hr rfl
  have hjj : r 0 j = 1 := by rw [hj]; simp
  have hs : r 0 j * r 0 j = 1 := by rw [hjj]; norm_num
  set A : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i k => r i.succ (j.succAbove k) - r i.succ j * r 0 j * r 0 (j.succAbove k) with hAd
  have hA : |A.det| = 1 := abs_det_elim (Matrix.of r) hr1 j (Or.inl hjj)
  haveI := momentum_haar
  have inner : ∀ ℓ, ∫ m, P ℓ m = ∫ y, F (∑ x, r 0 x • ℓ x, fun i => ∑ x, r i.succ x • ℓ x) y := by
    intro ℓ
    have hu : IsUnit (Matrix.of r).det := isUnit_iff_ne_zero.2 fun h => by rw [h] at hr1; simp at hr1
    have h2 : MeasurePreserving (matMapAddEquiv (M := ℝ) (Matrix.of r) (Matrix.of r)⁻¹ (Matrix.nonsing_inv_mul _ hu)
        (Matrix.mul_nonsing_inv _ hu) 0) volume volume := measurePreserving_matMap_add (Matrix.of r) hr1 0
    rw [← h2.integral_comp' (F (∑ x, r 0 x • ℓ x, fun i => ∑ x, r i.succ x • ℓ x))]
    refine integral_congr_ae (ae_of_all _ fun m => (hP ℓ m).trans (congrArg _ (funext fun i => ?_)))
    change _ = (matMap (Matrix.of r) m + 0) i
    rw [add_zero, matMap_apply]
    rfl
  simp only [inner]
  let G : LF.Momentum × (Fin 2 → LF.Momentum) → ℂ := fun p => ∫ y, F p y
  have hm : (fun k : Fin 2 => μ (j.succAbove k)) = fun _ => volume := funext fun k => h1 _ (Fin.succAbove_ne j k)
  have o0 := measurePreserving_piFinSuccAbove μ j
  rw [h0, hm] at o0
  have o1 := o0.integral_comp' (fun p : LF.Momentum × (Fin 2 → LF.Momentum) =>
      G (p.1, matMap A p.2 + fun i => (r i.succ j * r 0 j) • p.1))
  have hrow : ∀ ℓ : Fin 3 → LF.Momentum, ∑ x, r 0 x • ℓ x = ℓ j := fun ℓ => by simp [hj]
  refine Eq.trans (integral_congr_ae (ae_of_all _ fun ℓ => ?_)) (o1.trans ?_)
  · refine congrArg G (Prod.ext (hrow ℓ) (funext fun i => ?_))
    refine (row_elim (Matrix.of r) j hs ℓ i).trans ?_
    change _ + (r i.succ j * r 0 j) • ∑ x, r 0 x • ℓ x = _
    rw [hrow]
    rfl
  · exact integral_skew_matMap ν A hA (fun u i => (r i.succ j * r 0 j) • u) (by fun_prop) G

/-! ### Slice variables -/

/-- **[P4.h12.b.q9]** Plus and minus components of the two gluons exchanged for the slice variables. -/
theorem measurePreserving_twoVar {X : Type*} [MeasureSpace X] [SFinite (volume : Measure X)] :
    MeasurePreserving (fun q : (X × (Fin 2 → LF.Momentum)) × (Fin 2 → ℝ) =>
      (((q.1.1, ((q.2 0, (q.1.2 0).2), (q.2 1, (q.1.2 1).2))), ((q.1.2 0).1, (q.1.2 1).1)) :
        (X × (ℝ × EuclideanSpace ℝ (Fin 2)) × (ℝ × EuclideanSpace ℝ (Fin 2))) × ℝ × ℝ)) volume volume := by
  let E := EuclideanSpace ℝ (Fin 2)
  have b1 : MeasurePreserving (fun q : (X × (Fin 2 → LF.Momentum)) × (Fin 2 → ℝ) =>
      (((q.1.1, (q.1.2 0, q.1.2 1)), (q.2 0, q.2 1)) : (X × (LF.Momentum × LF.Momentum)) × (ℝ × ℝ))) volume volume :=
    ((MeasurePreserving.id (volume : Measure X)).prod (volume_preserving_finTwoArrow LF.Momentum)).prod
      (volume_preserving_finTwoArrow ℝ)
  have b2 : MeasurePreserving (fun q : (X × (LF.Momentum × LF.Momentum)) × (ℝ × ℝ) => (q.1.1, (q.1.2, q.2))) volume volume :=
    measurePreserving_prodAssoc (volume : Measure X) (volume : Measure (LF.Momentum × LF.Momentum)) (volume : Measure (ℝ × ℝ))
  have b3 : MeasurePreserving (fun q : (LF.Momentum × LF.Momentum) × (ℝ × ℝ) => ((q.1.1, q.2.1), (q.1.2, q.2.2))) volume volume :=
    measurePreserving_prodComm4
  have b4 : MeasurePreserving (fun q : LF.Momentum × ℝ => (((q.2, q.1.2), q.1.1) : (ℝ × E) × ℝ)) volume volume := by
    have c1 : MeasurePreserving (fun q : (ℝ × E) × ℝ => (q.1.1, (q.1.2, q.2))) volume volume :=
      measurePreserving_prodAssoc (volume : Measure ℝ) (volume : Measure E) (volume : Measure ℝ)
    have c2 : MeasurePreserving (fun q : ℝ × (E × ℝ) => (q.2, q.1)) volume volume :=
      Measure.measurePreserving_swap (μ := (volume : Measure ℝ)) (ν := (volume : Measure (E × ℝ)))
    have c3 : MeasurePreserving (fun q : (E × ℝ) × ℝ => ((q.1.2, q.1.1), q.2)) volume volume :=
      (Measure.measurePreserving_swap (μ := (volume : Measure E)) (ν := (volume : Measure ℝ))).prod
        (MeasurePreserving.id (volume : Measure ℝ))
    exact c3.comp (c2.comp c1)
  have b5 : MeasurePreserving (fun q : (LF.Momentum × ℝ) × (LF.Momentum × ℝ) =>
      ((((q.1.2, q.1.1.2), q.1.1.1), ((q.2.2, q.2.1.2), q.2.1.1)) : ((ℝ × E) × ℝ) × ((ℝ × E) × ℝ))) volume volume := b4.prod b4
  have b6 : MeasurePreserving (fun q : ((ℝ × E) × ℝ) × ((ℝ × E) × ℝ) => ((q.1.1, q.2.1), (q.1.2, q.2.2))) volume volume :=
    measurePreserving_prodComm4
  have b7 : MeasurePreserving (fun q : X × (((ℝ × E) × (ℝ × E)) × (ℝ × ℝ)) => ((q.1, q.2.1), q.2.2)) volume volume :=
    (measurePreserving_prodAssoc (volume : Measure X) (volume : Measure ((ℝ × E) × (ℝ × E))) (volume : Measure (ℝ × ℝ))).symm
  exact b7.comp (((MeasurePreserving.id (volume : Measure X)).prod (b6.comp (b5.comp b3))).comp (b2.comp b1))

/-- **[P4.h12.b.q10] DIS side:** the cut weight turns the cut-line momentum, at a shift `v` by the photon momentum, into `K⁻`, `K_T`. -/
theorem integral_twoCut_slice (c : ℝ) (v : LF.Momentum) {H : TwoVar × ℝ × ℝ → ℂ} (hH : Integrable H) :
    ∫ p : LF.Momentum × (Fin 2 → LF.Momentum), ∫ y : Fin 2 → ℝ, (cutSlopeAbs (p.1 + v) : ℂ) *
        H ((cutMinusMap c (p.1 + v), ((y 0, (p.2 0).2), (y 1, (p.2 1).2))), ((p.2 0).1, (p.2 1).1)) = ∫ q, H q := by
  have hr := measurePreserving_twoVar (X := LF.Momentum)
  let Hr : (LF.Momentum × (Fin 2 → LF.Momentum)) × (Fin 2 → ℝ) → ℂ := fun q =>
    H ((q.1.1, ((q.2 0, (q.1.2 0).2), (q.2 1, (q.1.2 1).2))), ((q.1.2 0).1, (q.1.2 1).1))
  have hHr : Integrable Hr := hr.integrable_comp_of_integrable hH
  let J : LF.Momentum × (Fin 2 → LF.Momentum) → ℂ := fun p => ∫ y, Hr (p, y)
  have hJ : AEStronglyMeasurable J volume := hHr.1.integral_prod_right'
  have hs : Measurable fun κ => ENNReal.ofReal (cutSlopeAbs κ) := by unfold cutSlopeAbs; fun_prop
  have hmp := (measurePreserving_cutMinusMap c).prod (MeasurePreserving.id (volume : Measure (Fin 2 → LF.Momentum)))
  have h1 : ∫ p, J p = ∫ p : LF.Momentum × (Fin 2 → LF.Momentum), (cutSlopeAbs p.1 : ℂ) * J (cutMinusMap c p.1, p.2) := by
    have e1 := integral_map (μ := (((volume : Measure LF.Momentum).withDensity fun κ => ENNReal.ofReal (cutSlopeAbs κ)).prod
        (volume : Measure (Fin 2 → LF.Momentum)))) hmp.measurable.aemeasurable (f := J) (by rw [hmp.map_eq]; exact hJ)
    rw [hmp.map_eq] at e1
    refine e1.trans ?_
    rw [prod_withDensity_left hs]
    refine (integral_withDensity_eq_integral_toReal_smul (f := fun z : LF.Momentum × (Fin 2 → LF.Momentum) =>
      ENNReal.ofReal (cutSlopeAbs z.1)) (hs.comp measurable_fst) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top) _).trans ?_
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    simp only [Complex.real_smul, ENNReal.toReal_ofReal (abs_nonneg _), cutSlopeAbs]
    rfl
  haveI := momentum_volume_invariant.1
  let e : LF.Momentum × (Fin 2 → LF.Momentum) ≃ᵐ LF.Momentum × (Fin 2 → LF.Momentum) :=
    (MeasurableEquiv.addRight v).prodCongr (MeasurableEquiv.refl _)
  have he : MeasurePreserving e volume volume :=
    (measurePreserving_add_right (volume : Measure LF.Momentum) v).prod (MeasurePreserving.id _)
  calc _ = ∫ p : LF.Momentum × (Fin 2 → LF.Momentum), (cutSlopeAbs (p.1 + v) : ℂ) * J (cutMinusMap c (p.1 + v), p.2) :=
        integral_congr_ae (ae_of_all _ fun p => integral_const_mul _ _)
    _ = ∫ p : LF.Momentum × (Fin 2 → LF.Momentum), (cutSlopeAbs p.1 : ℂ) * J (cutMinusMap c p.1, p.2) :=
        he.integral_comp' fun p : LF.Momentum × (Fin 2 → LF.Momentum) => (cutSlopeAbs p.1 : ℂ) * J (cutMinusMap c p.1, p.2)
    _ = ∫ p, J p := h1.symm
    _ = ∫ q, Hr q := (integral_prod _ hHr).symm
    _ = ∫ q, H q := by
        have := integral_map (μ := (volume : Measure ((LF.Momentum × (Fin 2 → LF.Momentum)) × (Fin 2 → ℝ))))
          hr.measurable.aemeasurable (f := H) (by rw [hr.map_eq]; exact hH.1)
        rw [hr.map_eq] at this
        exact this.symm

/-- **[P4.h12.b.q11] PDF side:** pinned plus component of `K`, three free minus components. -/
theorem integral_twoPinned_slice (A : ℝ) (H : ℝ → TwoVar × ℝ × ℝ → ℂ) (hH : Integrable (H A)) :
    ∫ p : LF.Momentum × (Fin 2 → LF.Momentum), (∫ y : Fin 3 → ℝ,
        H p.1.1 (((y 0, p.1.2), ((y 1, (p.2 0).2), (y 2, (p.2 1).2))), ((p.2 0).1, (p.2 1).1)))
      ∂(((Measure.dirac A).prod (volume : Measure (EuclideanSpace ℝ (Fin 2)))).prod volume) = ∫ q, H A q := by
  let E := EuclideanSpace ℝ (Fin 2)
  haveI s1 : SFinite (volume : Measure (Fin 2 → LF.Momentum)) :=
    (inferInstance : SFinite (Measure.pi fun _ : Fin 2 => (volume : Measure LF.Momentum)))
  haveI s2 : SFinite (volume : Measure (Fin 2 → ℝ)) := (inferInstance : SFinite (Measure.pi fun _ : Fin 2 => (volume : Measure ℝ)))
  haveI s3 : SFinite (volume : Measure (Fin 3 → ℝ)) := (inferInstance : SFinite (Measure.pi fun _ : Fin 3 => (volume : Measure ℝ)))
  haveI s4 : SFinite (volume : Measure (E × (Fin 2 → LF.Momentum))) :=
    (inferInstance : SFinite ((volume : Measure E).prod (volume : Measure (Fin 2 → LF.Momentum))))
  have hd : ((Measure.dirac A).prod (volume : Measure E)).prod (volume : Measure (Fin 2 → LF.Momentum)) =
      Measure.map (fun q : E × (Fin 2 → LF.Momentum) => (((A, q.1), q.2) : LF.Momentum × (Fin 2 → LF.Momentum))) volume := by
    have h := Measure.map_prod_map (volume : Measure E) (volume : Measure (Fin 2 → LF.Momentum))
      (measurable_prodMk_left (x := A)) measurable_id
    rw [Measure.map_id] at h
    rw [Measure.dirac_prod]
    exact h
  have r0 : MeasurePreserving (fun q : (E × (Fin 2 → LF.Momentum)) × (Fin 3 → ℝ) =>
      ((((q.2 0, q.1.1), q.1.2), fun k : Fin 2 => q.2 k.succ) : ((ℝ × E) × (Fin 2 → LF.Momentum)) × (Fin 2 → ℝ))) volume volume := by
    have b1 : MeasurePreserving (fun q : (E × (Fin 2 → LF.Momentum)) × (Fin 3 → ℝ) =>
        ((q.1, (q.2 0, fun k : Fin 2 => q.2 k.succ)) : (E × (Fin 2 → LF.Momentum)) × (ℝ × (Fin 2 → ℝ)))) volume volume :=
      (MeasurePreserving.id (volume : Measure (E × (Fin 2 → LF.Momentum)))).prod
        (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0)
    have b2 : MeasurePreserving (fun q : (E × (Fin 2 → LF.Momentum)) × (ℝ × (Fin 2 → ℝ)) =>
        ((q.1.1, q.2.1), (q.1.2, q.2.2))) volume volume := measurePreserving_prodComm4
    have b3 : MeasurePreserving (fun q : (E × ℝ) × ((Fin 2 → LF.Momentum) × (Fin 2 → ℝ)) => ((q.1.2, q.1.1), q.2)) volume volume :=
      (Measure.measurePreserving_swap (μ := (volume : Measure E)) (ν := (volume : Measure ℝ))).prod
        (MeasurePreserving.id (volume : Measure ((Fin 2 → LF.Momentum) × (Fin 2 → ℝ))))
    have b4 : MeasurePreserving (fun q : (ℝ × E) × ((Fin 2 → LF.Momentum) × (Fin 2 → ℝ)) => ((q.1, q.2.1), q.2.2)) volume volume :=
      (measurePreserving_prodAssoc (volume : Measure (ℝ × E)) (volume : Measure (Fin 2 → LF.Momentum))
        (volume : Measure (Fin 2 → ℝ))).symm
    exact b4.comp (b3.comp (b2.comp b1))
  have r1 : MeasurePreserving (fun q : (E × (Fin 2 → LF.Momentum)) × (Fin 3 → ℝ) =>
      ((((q.2 0, q.1.1), ((q.2 1, (q.1.2 0).2), (q.2 2, (q.1.2 1).2))), ((q.1.2 0).1, (q.1.2 1).1)) : TwoVar × ℝ × ℝ))
      volume volume := (measurePreserving_twoVar (X := ℝ × E)).comp r0
  have hHr := r1.integrable_comp_of_integrable hH
  have hemb : MeasurableEmbedding
      (fun q : E × (Fin 2 → LF.Momentum) => (((A, q.1), q.2) : LF.Momentum × (Fin 2 → LF.Momentum))) :=
    (measurableEmbedding_prodMk_left A : MeasurableEmbedding fun v : E => (A, v)).prodMap MeasurableEmbedding.id
  rw [hd, hemb.integral_map]
  refine (integral_prod _ hHr).symm.trans ?_
  have := integral_map (μ := (volume : Measure ((E × (Fin 2 → LF.Momentum)) × (Fin 3 → ℝ)))) r1.measurable.aemeasurable
    (f := H A) (by rw [r1.map_eq]; exact hH.1)
  rw [r1.map_eq] at this
  exact this.symm

/-- **[P4.h12.b.q12]** Pole variables of the plus momenta of the gluons, the inverse of [P4.h12.b.d12]. -/
def poleVars : Option Bool → ℝ × ℝ → ℝ × ℝ
  | some true, z => (z.1 + z.2, z.2)
  | some false, z => (z.1 + z.2, z.1)
  | none, z => z

/-- **[P4.h12.b.q13]** [P4.h12.b.d12] undoes [P4.h12.b.q12]. -/
theorem polePlus_poleVars (c : Option Bool) (z : ℝ × ℝ) : polePlus c (poleVars c z).1 (poleVars c z).2 = z := by
  rcases c with _ | _ | _ <;> simp [polePlus, poleVars]

/-- **[P4.h12.b.q14]** The change to the pole variables preserves the measure. -/
theorem measurePreserving_poleVars (c : Option Bool) :
    MeasurePreserving (fun q : TwoVar × ℝ × ℝ => (q.1, poleVars c q.2)) volume volume := by
  have h := measurePreserving_poleShear (volume : Measure TwoVar)
  rcases c with _ | _ | _
  · exact MeasurePreserving.id _
  · have hs : MeasurePreserving (fun q : TwoVar × ℝ × ℝ => (q.1, (q.2.2, q.2.1))) volume volume :=
      (MeasurePreserving.id (volume : Measure TwoVar)).prod
        (Measure.measurePreserving_swap (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ)))
    have h2 := h.comp hs
    refine (show (fun q : TwoVar × ℝ × ℝ => (q.1, poleVars (some false) q.2)) = _ from funext fun q => ?_) ▸ h2
    simp [poleVars, add_comm]
  · exact h

end OrderTwo

end DISFact
