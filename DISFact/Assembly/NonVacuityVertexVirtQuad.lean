import DISFact.Assembly.NonVacuityVertexVirtPoly

/-!
# [P5.V.1.X6] The transverse integral of the exact virtual vertex cut in closed form

Numerators are polynomials of degree 2 in `⟨k_T, v⟩` over two denominators, of degree 1 over one denominator, and constants.
-/

namespace DISFact.NonVac

open Complex Filter Set Topology MeasureTheory _root_.DISFact.GE _root_.DISFact.DR

/-- **[P5.V.1.X6.d1]** The regulated integral of `f` at `ε` is `x`, and `f` is good and analytic there. -/
def HasDR (ε : ℂ) (f : DRIntegrand 2) (x : ℂ) : Prop :=
  SplitGood 2 f ∧ AnalyticAt ℂ (fun s => radialDimReg.integral s 2 f) (FR.transverseDim ε) ∧
    radialDimReg.integral (FR.transverseDim ε) 2 f = x

/-- **[P5.V.1.X6.h1]** Linear combinations. -/
theorem HasDR.lin {ε x y : ℂ} {f g : DRIntegrand 2} (hf : HasDR ε f x) (hg : HasDR ε g y) (a b : ℂ) :
    HasDR ε (fun v ρ => a * f v ρ + b * g v ρ) (a * x + b * y) := by
  have h1 : ∀ i ∈ (Finset.univ : Finset (Fin 2)), SplitGood 2 ((![f, g] : Fin 2 → DRIntegrand 2) i) := by
    intro i _; fin_cases i
    · exact hf.1
    · exact hg.1
  have h2 : ∀ i ∈ (Finset.univ : Finset (Fin 2)),
      AnalyticAt ℂ (fun s => radialDimReg.integral s 2 ((![f, g] : Fin 2 → DRIntegrand 2) i)) (FR.transverseDim ε) := by
    intro i _; fin_cases i
    · exact hf.2.1
    · exact hg.2.1
  have e : (fun v ρ => a * f v ρ + b * g v ρ) = ∑ i, (![a, b] : Fin 2 → ℂ) i • (![f, g] : Fin 2 → DRIntegrand 2) i := by
    funext v ρ
    simp [Fin.sum_univ_two]
  have hs := splitGood_finsetSum Finset.univ (![a, b] : Fin 2 → ℂ) (![f, g] : Fin 2 → DRIntegrand 2) h1
  have an : AnalyticAt ℂ (fun s => ∑ i, (![a, b] : Fin 2 → ℂ) i * radialDimReg.integral s 2 ((![f, g] : Fin 2 → DRIntegrand 2) i))
      (FR.transverseDim ε) := Finset.analyticAt_fun_sum _ fun i hi => analyticAt_const.mul (h2 i hi)
  rw [e]
  refine ⟨hs.1, ?_, ?_⟩
  · have hev := ((meromorphicNFOn_radialDimReg 2 (∑ i, (![a, b] : Fin 2 → ℂ) i • (![f, g] : Fin 2 → DRIntegrand 2) i)
      (mem_univ (FR.transverseDim ε))).eventuallyEq_nhdsNE_iff_eventuallyEq_nhds an.meromorphicNFAt).mp
        (mem_codiscrete_iff_forall_mem_nhdsNE.mp hs.2 (FR.transverseDim ε))
    exact an.congr hev.symm
  · rw [radialDimReg_sum_at _ _ _ _ h1 h2, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hf.2.2, hg.2.2]

/-- **[P5.V.1.X6.h2]** A constant has regulated integral `0`. -/
theorem hasDR_const (ε c : ℂ) : HasDR ε (fun _ _ => c) 0 := by
  have hev := ((meromorphicNFOn_radialDimReg 2 (fun _ _ => c)
      (mem_univ (FR.transverseDim ε))).eventuallyEq_nhdsNE_iff_eventuallyEq_nhds
        (analyticAt_const (v := (0 : ℂ))).meromorphicNFAt).mp
        (mem_codiscrete_iff_forall_mem_nhdsNE.mp (splitDR_const 2 c).2 (FR.transverseDim ε))
  exact ⟨splitGood_const 2 c, analyticAt_const.congr hev.symm, hev.eq_of_nhds⟩

/-- **[P5.V.1.X6.h3]** The simplex integral for one denominator. -/
theorem hardLoopJ_one {K : ℕ} (e : Fin K → EuclideanSpace ℝ (Fin 2)) (P : EuclideanSpace ℝ (Fin 2)) (μ : ℂ)
    (S : Finset (Fin K)) (a s : ℂ) :
    hardLoopJ (n := 0) a (fun _ => -P) (fun _ => μ) (fun _ => 1) e S s =
      (∏ l ∈ Finset.univ \ S, ((inner ℝ (e l) P : ℝ) : ℂ)) *
        μ ^ (((2 + S.card : ℕ) : ℂ) / 2 - hardLoopC 2 a (fun _ : Fin (0 + 1) => 1) s) := by
  have hM : feynM (fun _ : Fin (0 + 1) => -P) (fun _ => μ) (fun _ => 1) = μ := by
    unfold feynM feynMassC feynP
    simp
  unfold hardLoopJ
  simp only [simplexMeasure]
  rw [integral_dirac, hM]
  simp [feynWeight, feynCoef, feynP]

/-- **[P5.V.1.X6.1a] The regulated tadpole with a product of linear forms** at finite `η`, centre `P`, mass `Δ`. -/
theorem hasDR_tad {K : ℕ} (e : Fin K → EuclideanSpace ℝ (Fin 2)) (P : EuclideanSpace ℝ (Fin 2)) (Δ : ℝ) {η : ℝ} (hη : 0 < η)
    {ε : ℂ} (h0 : ε ≠ 0) (h1 : ‖ε‖ < 1 / 2) :
    HasDR ε (fun v ρ => linProd e v / virtDn P v ρ Δ η) ((Real.pi : ℂ) ^ (-ε) *
      ∑ S ∈ (Finset.univ : Finset (Fin K)).powerset, sphereMoment e S * (Gamma (1 + S.card / 2) / 2) *
        Gamma (ε - S.card / 2) * ((∏ l ∈ Finset.univ \ S, ((inner ℝ (e l) P : ℝ) : ℂ)) *
          ((Δ : ℂ) - η * I) ^ (S.card / 2 - ε))) := by
  have hb : ∀ i : Fin (0 + 1), 0 < ((fun _ => 1 : Fin (0 + 1) → ℂ) i).re := fun _ => by simp
  have hμ : ∀ i : Fin (0 + 1), (fun _ => (Δ : ℂ) - η * I : Fin (0 + 1) → ℂ) i ∈ lowerSlit := fun _ => Or.inl (by simp [hη])
  have hf : (fun (v : EuclideanSpace ℝ (Fin 2)) (ρ : ℝ) => linProd e v / virtDn P v ρ Δ η) =
        hardLoopIntegrand (n := 0) 0 (fun _ => -P) (fun _ => (Δ : ℂ) - η * I) (fun _ => 1) e := by
    funext v ρ
    have d1 : (ρ : ℂ) ^ 2 + massAt (n := 0) (fun _ => -P) (fun _ => (Δ : ℂ) - η * I) v 0 = virtDn P v ρ Δ η := by
      change (ρ : ℂ) ^ 2 + (((‖v + -P‖ ^ 2 : ℝ) : ℂ) + ((Δ : ℂ) - η * I)) = _
      rw [← sub_eq_add_neg v, virtDn]; push_cast; ring
    rw [show hardLoopIntegrand (n := 0) 0 (fun _ => -P) (fun _ => (Δ : ℂ) - η * I) (fun _ => 1) e v ρ =
      linProd e v * ((ρ : ℂ) ^ (0 : ℂ) *
        ∏ i : Fin (0 + 1), ((ρ : ℂ) ^ 2 + massAt (n := 0) (fun _ => -P) (fun _ => (Δ : ℂ) - η * I) v i) ^ (-1 : ℂ)) from rfl]
    simp only [cpow_zero, one_mul, cpow_neg_one]
    rw [div_eq_mul_inv, ← d1]
    exact congrArg _ (Fin.prod_univ_one (fun i : Fin 1 => ((ρ : ℂ) ^ 2 +
      massAt (n := 0) (fun _ => -P) (fun _ => (Δ : ℂ) - η * I) v i)⁻¹)).symm
  let G : ℂ → ℂ := fun s => (Real.pi : ℂ) ^ ((s - 2) / 2) *
    ∑ S ∈ (Finset.univ : Finset (Fin K)).powerset, sphereMoment e S * (Gamma (1 + S.card / 2) / 2) *
      Gamma (1 - s / 2 - S.card / 2) * hardLoopJ (n := 0) 0 (fun _ => -P) (fun _ => (Δ : ℂ) - η * I) (fun _ => 1) e S s
  have hs : (1 : ℂ) - FR.transverseDim ε / 2 = ε := by simp [FR.transverseDim]; ring
  have hs2 : (FR.transverseDim ε - 2) / 2 = -ε := by simp [FR.transverseDim]; ring
  have hw : ∀ S : Finset (Fin K), ((2 + S.card : ℕ) : ℂ) / 2 - hardLoopC 2 0 (fun _ : Fin (0 + 1) => 1)
      (FR.transverseDim ε) = S.card / 2 - ε := fun S => by
    rw [hardLoopC, FR.transverseDim, show ∑ _i : Fin (0 + 1), (1 : ℂ) = 1 by simp]
    push_cast
    ring
  have an : AnalyticAt ℂ G (FR.transverseDim ε) := by
    refine (analyticAt_const.cpow (by fun_prop) (ofReal_mem_slitPlane.2 Real.pi_pos)).mul
      (Finset.analyticAt_fun_sum _ fun S _ => (analyticAt_const.mul ?_).mul
        ((differentiable_hardLoopJ _ _ hμ hb e S).analyticAt _))
    refine analyticAt_Gamma_comp (g := fun s : ℂ => 1 - s / 2 - S.card / 2) (by fun_prop) ?_
    refine Gamma_ne_zero fun n => ?_
    rw [hs]
    have h := gamma_arg_ne h0 h1 1 S.card n
    intro h'
    exact h (by rw [← h']; push_cast; ring)
  rw [hf]
  suffices hco : (fun s => radialDimReg.integral s 2
      (hardLoopIntegrand (n := 0) 0 (fun _ => -P) (fun _ => (Δ : ℂ) - η * I) (fun _ => 1) e)) =ᶠ[codiscrete ℂ] G by
    have hev := ((meromorphicNFOn_radialDimReg 2 (hardLoopIntegrand (n := 0) 0 (fun _ => -P) (fun _ => (Δ : ℂ) - η * I)
      (fun _ => 1) e) (mem_univ (FR.transverseDim ε))).eventuallyEq_nhdsNE_iff_eventuallyEq_nhds an.meromorphicNFAt).mp
        (mem_codiscrete_iff_forall_mem_nhdsNE.mp hco (FR.transverseDim ε))
    refine ⟨splitGood_hardLoop (by norm_num) _ _ hμ hb e, an.congr hev.symm, hev.eq_of_nhds.trans ?_⟩
    change (Real.pi : ℂ) ^ ((FR.transverseDim ε - 2) / 2) * _ = _
    rw [hs2]
    refine congrArg _ (Finset.sum_congr rfl fun S _ => ?_)
    rw [hs, hardLoopJ_one, hw S]
  have hB : (∑ _i : Fin (0 + 1), (1 : ℂ)) = 1 := by simp
  filter_upwards [(splitDR_hardLoop (r := 2) (n := 0) (by norm_num) 0 (fun _ => -P) hμ hb e).2,
    eventually_sub_not_mem_propagatorPoles 0 1 2] with s hv p1
  have q1 : Gamma ((s - 2) / 2) ≠ 0 := Gamma_ne_zero fun n h => p1 (Or.inl (by
    rw [Gamma_eq_zero_iff]; exact ⟨n, by push_cast; linear_combination h⟩))
  have q2 : Gamma (1 - (s - 2) / 2) ≠ 0 := Gamma_ne_zero fun n h => p1 (Or.inr (by
    rw [Gamma_eq_zero_iff]; exact ⟨n, by push_cast; linear_combination h⟩))
  have hv' : radialDimReg.integral s 2 (hardLoopIntegrand (n := 0) 0 (fun _ => -P) (fun _ => (Δ : ℂ) - η * I) (fun _ => 1) e) =
      _ := hv
  rw [hv']
  simp only [G, hardLoopPrefactor, hardLoopFull, hardLoopC, hB, Gamma_one, Finset.prod_const_one, div_one]
  push_cast
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [show (2 + (S.card : ℂ)) / 2 = 1 + S.card / 2 by ring]
  simp only [add_zero]
  rw [show (1 : ℂ) - (s - 2) / 2 - (1 + S.card / 2) = 1 - s / 2 - S.card / 2 by ring]
  generalize Gamma (1 - (s - 2) / 2) = g at q2 ⊢
  generalize Gamma ((s - 2) / 2) = g' at q1 ⊢
  field_simp

/-! ### Moments of the circle -/

/-- **[P5.V.1.X6.h4]** The sphere moment of all forms from an integral over the plane. -/
theorem sphereMoment_eq_plane {K : ℕ} (e : Fin K → EuclideanSpace ℝ (Fin 2)) :
    ∫ v, linProd e v * (((‖v‖ ^ 2 : ℝ) : ℂ) + 1) ^ (-((K + 2 : ℕ) : ℂ)) =
      sphereMoment e Finset.univ * propagatorClosedFormC ((2 + K : ℕ) : ℂ) ((K + 2 : ℕ) : ℂ) 1 := by
  have h := (integral_linProd_translated (r := 2) (by norm_num) e 0 (M := 1) (by simp) (c := ((K + 2 : ℕ) : ℂ))
    (by rw [natCast_re]; push_cast; linarith [(Nat.cast_nonneg K : (0 : ℝ) ≤ K)])).2
  simp only [add_zero, inner_zero_right] at h
  rw [h, Finset.sum_eq_single Finset.univ]
  · simp
  · intro S _ hS
    have : ∃ l, l ∈ Finset.univ \ S := by
      by_contra hn
      push Not at hn
      exact hS (Finset.eq_univ_iff_forall.2 fun l => by
        by_contra hl
        exact hn l (Finset.mem_sdiff.2 ⟨Finset.mem_univ l, hl⟩))
    obtain ⟨l, hl⟩ := this
    rw [Finset.prod_eq_zero hl (by simp), zero_mul, zero_mul]
  · intro h'; exact absurd (Finset.mem_powerset_self _) h'

/-- **[P5.V.1.X6.h5]** The sphere moments are invariant under isometries. -/
theorem sphereMoment_isometry {K : ℕ} (φ : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2))
    (e : Fin K → EuclideanSpace ℝ (Fin 2)) : sphereMoment (fun l => φ (e l)) Finset.univ = sphereMoment e Finset.univ := by
  have h1 := sphereMoment_eq_plane e
  have h2 := sphereMoment_eq_plane fun l => φ (e l)
  have h3 := φ.measurePreserving.integral_comp φ.toHomeomorph.measurableEmbedding
    (fun v => linProd (fun l => φ (e l)) v * (((‖v‖ ^ 2 : ℝ) : ℂ) + 1) ^ (-((K + 2 : ℕ) : ℂ)))
  have hc : propagatorClosedFormC ((2 + K : ℕ) : ℂ) ((K + 2 : ℕ) : ℂ) 1 ≠ 0 := by
    unfold propagatorClosedFormC
    have g1 : Gamma (((2 + K : ℕ) : ℂ) / 2) ≠ 0 := Gamma_ne_zero_of_re_pos (by
      rw [show ((2 + K : ℕ) : ℂ) / 2 = (((2 + K : ℕ) / 2 : ℝ) : ℂ) by push_cast; ring, ofReal_re]; positivity)
    have g2 : Gamma (((K + 2 : ℕ) : ℂ) - ((2 + K : ℕ) : ℂ) / 2) ≠ 0 := by
      rw [show ((K + 2 : ℕ) : ℂ) - ((2 + K : ℕ) : ℂ) / 2 = ((2 + K : ℕ) : ℂ) / 2 by push_cast; ring]; exact g1
    have g3 : Gamma ((K + 2 : ℕ) : ℂ) ≠ 0 := Gamma_ne_zero_of_re_pos (by rw [natCast_re]; positivity)
    rw [one_cpow, one_mul]
    exact div_ne_zero (mul_ne_zero g1 g2) (mul_ne_zero two_ne_zero g3)
  refine mul_right_cancel₀ hc (h2.symm.trans (h3.symm.trans (Eq.trans ?_ h1)))
  congr 1
  funext v
  simp only [linProd, LinearIsometryEquiv.inner_map_map, LinearIsometryEquiv.norm_map]

/-- **[P5.V.1.X6.h6]** The first moment is `0`, the area is `2π`. -/
theorem sphereMoment_zero_one (k : EuclideanSpace ℝ (Fin 2)) :
    sphereMoment (fun _ : Fin 1 => k) Finset.univ = 0 ∧
      ∀ {K : ℕ} (e : Fin K → EuclideanSpace ℝ (Fin 2)), sphereMoment e ∅ = 2 * Real.pi := by
  constructor
  · have h := sphereMoment_isometry (K := 1) (LinearIsometryEquiv.neg ℝ) fun _ => k
    have h2 : sphereMoment (fun _ : Fin 1 => (LinearIsometryEquiv.neg ℝ) k) Finset.univ =
        -sphereMoment (fun _ : Fin 1 => k) Finset.univ := by
      simp [sphereMoment, integral_neg]
    rw [h2] at h
    exact self_eq_neg.1 h.symm
  · intro K e
    have hv : (volume : Measure (EuclideanSpace ℝ (Fin 2))).real (Metric.ball 0 1) = Real.pi := by
      rw [measureReal_def, EuclideanSpace.volume_ball_fin_two]
      simp [Real.pi_pos.le]
    unfold sphereMoment
    simp only [Finset.prod_empty, integral_const, Measure.toSphere_real_apply_univ, hv, finrank_euclideanSpace_fin]
    simp

/-- **[P5.V.1.X6.h7] The second moment:** `∫ ⟨k, ω⟩² = π |k|²`. -/
theorem sphereMoment_two (k : EuclideanSpace ℝ (Fin 2)) :
    sphereMoment (fun _ : Fin 2 => k) Finset.univ = Real.pi * (‖k‖ ^ 2 : ℝ) := by
  set u : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun i => EuclideanSpace.single i (1 : ℝ) with hu
  have hn : ∀ i, ‖u i‖ = 1 := fun i => by simp [hu]
  have key : ∀ i, sphereMoment (fun _ : Fin 2 => k) Finset.univ = (‖k‖ ^ 2 : ℝ) * sphereMoment (fun _ : Fin 2 => u i) Finset.univ := by
    intro i
    have he : ‖k‖ = ‖‖k‖ • u i‖ := by rw [norm_smul, hn, norm_norm, mul_one]
    have hr := Submodule.reflection_sub he
    have h := sphereMoment_isometry (K := 2) (Submodule.reflection (ℝ ∙ (k - ‖k‖ • u i))ᗮ) fun _ => k
    simp only [hr] at h
    rw [← h]
    unfold sphereMoment
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun ω => ?_)
    simp only [Fin.prod_univ_two, real_inner_smul_left]
    push_cast; ring
  have hs : sphereMoment (fun _ : Fin 2 => u 0) Finset.univ + sphereMoment (fun _ : Fin 2 => u 1) Finset.univ = 2 * Real.pi := by
    rw [← (sphereMoment_zero_one k).2 (fun _ : Fin 2 => u 0)]
    unfold sphereMoment
    have hi : ∀ i, Integrable (fun ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 => ∏ _l : Fin 2,
        ((inner ℝ (u i) (ω : EuclideanSpace ℝ (Fin 2)) : ℝ) : ℂ)) (volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere := fun i =>
      Continuous.integrable_of_hasCompactSupport (by fun_prop) (HasCompactSupport.of_compactSpace _)
    rw [← integral_add (hi 0) (hi 1)]
    refine integral_congr_ae (.of_forall fun ω => ?_)
    have h1 : ‖(ω : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 1 := by simp
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at h1
    simp only [Fin.prod_univ_two, Finset.prod_empty, hu, EuclideanSpace.inner_single_left, map_one, one_mul]
    simp only [Real.norm_eq_abs, sq_abs] at h1
    rw [← ofReal_mul, ← ofReal_mul, ← ofReal_add]
    exact_mod_cast (by linarith [h1] : (ω : EuclideanSpace ℝ (Fin 2)) 0 * (ω : EuclideanSpace ℝ (Fin 2)) 0 +
      (ω : EuclideanSpace ℝ (Fin 2)) 1 * (ω : EuclideanSpace ℝ (Fin 2)) 1 = 1)
  have h0 := key 0
  have h1 := key 1
  linear_combination (1 / 2 : ℂ) * h0 + (1 / 2 : ℂ) * h1 + ((‖k‖ ^ 2 : ℝ) : ℂ) / 2 * hs

/-! ### The closed form -/

/-- **[P5.V.1.X6.d2]** The `τ` integral over a function of the joined centre. -/
noncomputable def virtTau (g : ℝ → ℂ) (c₁ c₂ Δ₁ Δ₂ T η : ℝ) (w : ℂ) : ℂ :=
  ∫ τ in Ioo (0 : ℝ) 1, g ((τ * c₁ + (1 - τ) * c₂) * T) *
    (((τ * Δ₁ + (1 - τ) * Δ₂ + τ * (1 - τ) * (c₁ - c₂) ^ 2 * T : ℝ) : ℂ) - η * I) ^ w

/-- **[P5.V.1.X6.h8]** The `τ` integrand is integrable at finite `η`. -/
theorem integrable_virtTau {g : ℝ → ℂ} (hg : Continuous g) (c₁ c₂ Δ₁ Δ₂ T : ℝ) {η : ℝ} (hη : 0 < η) (w : ℂ) :
    IntegrableOn (fun τ : ℝ => g ((τ * c₁ + (1 - τ) * c₂) * T) *
      (((τ * Δ₁ + (1 - τ) * Δ₂ + τ * (1 - τ) * (c₁ - c₂) ^ 2 * T : ℝ) : ℂ) - η * I) ^ w) (Ioo 0 1) := by
  have hc : ContinuousOn (fun τ : ℝ => g ((τ * c₁ + (1 - τ) * c₂) * T) *
      (((τ * Δ₁ + (1 - τ) * Δ₂ + τ * (1 - τ) * (c₁ - c₂) ^ 2 * T : ℝ) : ℂ) - η * I) ^ w) (Icc 0 1) := by
    refine (hg.comp (by fun_prop)).continuousOn.mul (ContinuousOn.cpow_const (by fun_prop) fun τ _ => Or.inr ?_)
    rw [sub_im, ofReal_im]
    simp [hη.ne']
  exact (hc.integrableOn_Icc).mono_set Ioo_subset_Icc_self

/-- **[P5.V.1.X6.1] The transverse integral in closed form.** Numerator `q₀ + q₁ t + q₂ t²`, `t = ⟨k_T, v⟩`, over both
denominators, `w₀ + w₁ t` over the second one, and a constant (which drops). -/
theorem hasDR_quad (q₀ q₁ q₂ w₀ w₁ c : ℂ) (c₁ c₂ Δ₁ Δ₂ : ℝ) {η : ℝ} (hη : 0 < η) (kT : EuclideanSpace ℝ (Fin 2))
    {ε : ℂ} (h0 : ε ≠ 0) (h1 : ‖ε‖ < 1 / 2) :
    HasDR ε (fun v ρ => (q₀ + q₁ * (inner ℝ kT v : ℝ) + q₂ * (inner ℝ kT v : ℝ) ^ 2) /
        (virtDn (c₁ • kT) v ρ Δ₁ η * virtDn (c₂ • kT) v ρ Δ₂ η) +
        (w₀ + w₁ * (inner ℝ kT v : ℝ)) / virtDn (c₂ • kT) v ρ Δ₂ η + c)
      ((Real.pi : ℂ) ^ (-ε) * Real.pi * (Gamma (1 + ε) *
          virtTau (fun t => q₀ + q₁ * t + q₂ * t ^ 2) c₁ c₂ Δ₁ Δ₂ (‖kT‖ ^ 2) η (-1 - ε) +
        Gamma ε * ((‖kT‖ ^ 2 : ℝ) / 2 * q₂ * virtTau (fun _ => 1) c₁ c₂ Δ₁ Δ₂ (‖kT‖ ^ 2) η (-ε) +
          (w₀ + w₁ * (c₂ * ‖kT‖ ^ 2 : ℝ)) * ((Δ₂ : ℂ) - η * I) ^ (-ε)))) := by
  have V : ∀ K : ℕ, HasDR ε (fun v ρ => linProd (fun _ : Fin K => kT) v * (ρ : ℂ) ^ (2 * 0) /
        (virtDn (c₁ • kT) v ρ Δ₁ η * virtDn (c₂ • kT) v ρ Δ₂ η)) (virtPerp 0 (fun _ : Fin K => kT) c₁ c₂ Δ₁ Δ₂ η kT ε) := fun K =>
    have h := radialDimReg_virt 0 (fun _ : Fin K => kT) c₁ c₂ Δ₁ Δ₂ hη kT h0 h1
    ⟨h.2.2, h.2.1, h.1⟩
  have W := fun K : ℕ => hasDR_tad (fun _ : Fin K => kT) (c₂ • kT) Δ₂ hη h0 h1
  have E1 := ((V 0).lin (V 1) q₀ q₁).lin (V 2) 1 q₂
  have E2 := (W 0).lin (W 1) w₀ w₁
  have E := (E1.lin E2 1 1).lin (hasDR_const ε c) 1 1
  have p0 : (Finset.univ : Finset (Fin 0)).powerset = {∅} := by decide
  have p1 : (Finset.univ : Finset (Fin 1)).powerset = {∅, Finset.univ} := by decide
  have p2 : (Finset.univ : Finset (Fin 2)).powerset = {∅, {0}, {1}, Finset.univ} := by decide
  have m0 := fun (K : ℕ) => (sphereMoment_zero_one kT).2 (fun _ : Fin K => kT)
  have m1 := (sphereMoment_zero_one kT).1
  have ms : ∀ i : Fin 2, sphereMoment (fun _ : Fin 2 => kT) {i} = 0 := fun i => by
    rw [← m1]; simp [sphereMoment]
  have m2 := sphereMoment_two kT
  have hT : ∀ c : ℝ, inner ℝ kT (c • kT) = c * ‖kT‖ ^ 2 := fun c => by rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
  have I0 := fun g (hg : Continuous g) w => integrable_virtTau hg c₁ c₂ Δ₁ Δ₂ (‖kT‖ ^ 2) hη w
  have J : ∀ (K : ℕ) (w : ℂ), virtJ (fun _ : Fin K => kT) c₁ c₂ Δ₁ Δ₂ η kT ∅ w =
      virtTau (fun t => (t : ℂ) ^ K) c₁ c₂ Δ₁ Δ₂ (‖kT‖ ^ 2) η w := fun K w => by
    unfold virtJ virtTau
    simp [real_inner_self_eq_norm_sq]
  have J2 : ∀ (K : ℕ) (w : ℂ), virtJ (fun _ : Fin K => kT) c₁ c₂ Δ₁ Δ₂ η kT Finset.univ w =
      virtTau (fun _ => 1) c₁ c₂ Δ₁ Δ₂ (‖kT‖ ^ 2) η w := fun K w => by
    unfold virtJ virtTau
    simp
  have hQ : virtTau (fun t => q₀ + q₁ * t + q₂ * t ^ 2) c₁ c₂ Δ₁ Δ₂ (‖kT‖ ^ 2) η (-1 - ε) =
      q₀ * virtTau (fun t => (t : ℂ) ^ 0) c₁ c₂ Δ₁ Δ₂ (‖kT‖ ^ 2) η (-1 - ε) +
      q₁ * virtTau (fun t => (t : ℂ) ^ 1) c₁ c₂ Δ₁ Δ₂ (‖kT‖ ^ 2) η (-1 - ε) +
      q₂ * virtTau (fun t => (t : ℂ) ^ 2) c₁ c₂ Δ₁ Δ₂ (‖kT‖ ^ 2) η (-1 - ε) := by
    have i0 := (I0 (fun t => (t : ℂ) ^ 0) (by fun_prop) (-1 - ε)).const_mul q₀
    have i1 := (I0 (fun t => (t : ℂ) ^ 1) (by fun_prop) (-1 - ε)).const_mul q₁
    have i2 := (I0 (fun t => (t : ℂ) ^ 2) (by fun_prop) (-1 - ε)).const_mul q₂
    unfold virtTau
    have e := integral_add (i0.add i1) i2
    have e' := integral_add i0 i1
    simp only [Pi.add_apply] at e e'
    rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul, ← e', ← e]
    refine integral_congr_ae (.of_forall fun τ => ?_)
    dsimp only
    ring
  convert E using 1
  · funext v ρ
    simp [linProd]
    ring
  · unfold virtPerp
    rw [p0, p1, p2, Finset.sum_singleton, Finset.sum_singleton, Finset.sum_pair (by decide), Finset.sum_pair (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
    simp only [m0, m1, ms, m2, J, J2, hQ, hT, risePoly, Finset.range_zero, Finset.prod_empty, Finset.card_empty, Finset.card_univ,
      Fintype.card_fin, Finset.sdiff_empty, Finset.sdiff_self, Finset.prod_const, zero_mul, zero_add, mul_zero, add_zero]
    have g1 : Gamma (1 : ℂ) = 1 := Gamma_one
    have g2 : Gamma (2 : ℂ) = 1 := by simp
    have e1 : (0 : ℂ) / 2 + 0 - 1 - ε = -1 - ε := by ring
    have e2 : (2 : ℂ) / 2 + 0 - 1 - ε = -ε := by ring
    have e3 : (1 : ℂ) + ε - 0 - 2 / 2 = ε := by ring
    have e4 : (1 : ℂ) + ε - 0 - 0 / 2 = 1 + ε := by ring
    have e5 : (1 : ℂ) + 0 / 2 = 1 := by norm_num
    have e6 : (1 : ℂ) + 2 / 2 = 2 := by norm_num
    have e7 : ε - (0 : ℂ) / 2 = ε := by ring
    have e8 : (0 : ℂ) / 2 - ε = -ε := by ring
    push_cast
    simp only [e1, e2, e3, e4, e5, e6, e7, e8, g1, g2, pow_zero, pow_one]
    ring

end DISFact.NonVac
