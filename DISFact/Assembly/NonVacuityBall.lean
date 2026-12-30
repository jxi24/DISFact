import DISFact.Assembly.NonVacuityStruckRadial

/-!
# [P5.V.1.Ball] Transverse integral of a two-particle cut with one uncut propagator

At fixed target leg and fixed `l⁺` the integrand of an exact real cut depends on `T = |v - a|² + ρ²` and on one component
`w = (v - a)·p`. The uncut propagator is affine in `T` and `w`. The component of `v - a` orthogonal to `p` and the radius `ρ`
combine to one radius `r` in dimension `s - 1`. The profile in `r` does not depend on `s`, so the radial continuation gives
the split continuation, and the weight `r^{s-2}` is integrable down to `Re s > 1`: at `s = 2 - 2ε` the formula is regular at `ε = 0`.
Used for the ladder and for the real cut of the vertex graph.
-/

namespace DISFact.DR

open Complex Filter Set Topology MeasureTheory Asymptotics

/-! ### Two radii -/

/-- **[P5.V.1.Ball1.a]** Polar coordinates in a half plane, any function of the radius. -/
theorem exists_polar_half {c : ℂ} : ∃ S : ℂ, ∀ g : ℝ → ℂ,
    ∫ q in (univ : Set ℝ) ×ˢ Ioi (0 : ℝ), (q.2 : ℂ) ^ (c - 1) * g (q.1 ^ 2 + q.2 ^ 2) =
      S * ∫ r in Ioi (0 : ℝ), (r : ℂ) ^ c * g (r ^ 2) := by
  classical
  refine ⟨∫ θ in Ioo (-Real.pi) Real.pi, if 0 < Real.sin θ then (Real.sin θ : ℂ) ^ (c - 1) else 0, fun g => ?_⟩
  rw [← integral_indicator (MeasurableSet.univ.prod measurableSet_Ioi), ← integral_comp_polarCoord_symm, polarCoord_target,
    mul_comm, Measure.volume_eq_prod, ← setIntegral_prod_mul]
  refine setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) fun p hp => ?_
  have hr : 0 < p.1 := hp.1
  have hrc : (p.1 : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have e : (p.1 * Real.cos p.2) ^ 2 + (p.1 * Real.sin p.2) ^ 2 = p.1 ^ 2 := by
    linear_combination p.1 ^ 2 * Real.sin_sq_add_cos_sq p.2
  simp only [polarCoord_symm_apply]
  by_cases h : 0 < Real.sin p.2
  · rw [indicator_of_mem (show (p.1 * Real.cos p.2, p.1 * Real.sin p.2) ∈ univ ×ˢ Ioi (0 : ℝ) from
      ⟨mem_univ _, mul_pos hr h⟩), ite_eq_left h]
    dsimp only
    rw [e, ofReal_mul, mul_cpow_ofReal_nonneg hr.le h.le, real_smul]
    have h1 : (p.1 : ℂ) ^ c = p.1 * (p.1 : ℂ) ^ (c - 1) := by
      rw [cpow_sub _ _ hrc, cpow_one]; field_simp
    rw [h1]; ring
  · rw [indicator_of_notMem (fun h' : (p.1 * Real.cos p.2, p.1 * Real.sin p.2) ∈ univ ×ˢ Ioi (0 : ℝ) =>
      h ((mul_pos_iff_of_pos_left hr).1 h'.2)), ite_eq_right h]
    simp

/-- **[P5.V.1.Ball1.b]** The Gaussian radial integral. -/
theorem integral_cpow_gauss {σ : ℂ} (hσ : 0 < σ.re) :
    ∫ r in Ioi (0 : ℝ), (r : ℂ) ^ (2 * σ - 1) * ((Real.exp (-(r ^ 2)) : ℝ) : ℂ) = Gamma σ / 2 := by
  have h := integral_sq_subst (fun t => ((Real.exp (-t) : ℝ) : ℂ)) σ
  rw [Gamma_eq_integral hσ, GammaIntegral]
  have e : ∫ c in Ioi (0 : ℝ), (c : ℂ) ^ (σ - 1) * ((Real.exp (-c) : ℝ) : ℂ) =
      ∫ x in Ioi (0 : ℝ), ((Real.exp (-x) : ℝ) : ℂ) * (x : ℂ) ^ (σ - 1) := by
    simp only [mul_comm]
  rw [← e, ← h]; ring

/-- **[P5.V.1.Ball1] One flat direction and `s - 2` radial ones are `s - 1` radial ones.** -/
theorem polar_half {z : ℂ} (hz : 2 < z.re) (g : ℝ → ℂ) :
    sphereArea (z - 2) * ∫ q in (univ : Set ℝ) ×ˢ Ioi (0 : ℝ), (q.2 : ℂ) ^ (z - 2 - 1) * g (q.1 ^ 2 + q.2 ^ 2) =
      sphereArea (z - 1) * ∫ r in Ioi (0 : ℝ), (r : ℂ) ^ (z - 1 - 1) * g (r ^ 2) := by
  obtain ⟨S, hS⟩ := exists_polar_half (c := z - 2)
  obtain ⟨σ, hσ⟩ : ∃ σ : ℂ, σ = z / 2 - 1 := ⟨_, rfl⟩
  have hre : 0 < σ.re := by
    rw [hσ, sub_re, one_re, show z / 2 = ((1 / 2 : ℝ) : ℂ) * z by push_cast; ring, re_ofReal_mul]; linarith
  have hre' : 0 < (σ + 1 / 2).re := by
    rw [add_re, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring, ofReal_re]; linarith
  have hG := hS fun t => ((Real.exp (-t) : ℝ) : ℂ)
  have e1 : ∫ q in (univ : Set ℝ) ×ˢ Ioi (0 : ℝ), (q.2 : ℂ) ^ (z - 2 - 1) * ((Real.exp (-(q.1 ^ 2 + q.2 ^ 2)) : ℝ) : ℂ) =
      (Real.sqrt Real.pi : ℂ) * (Gamma σ / 2) := by
    rw [← integral_cpow_gauss hre, show 2 * σ - 1 = z - 2 - 1 by rw [hσ]; ring]
    have h1 : ∫ w in (univ : Set ℝ), ((Real.exp (-(w ^ 2)) : ℝ) : ℂ) = (Real.sqrt Real.pi : ℂ) := by
      have := integral_gaussian 1
      simp only [neg_mul, one_mul, div_one] at this
      rw [setIntegral_univ, ← this]
      exact integral_ofReal
    rw [← h1, Measure.volume_eq_prod, ← setIntegral_prod_mul]
    refine integral_congr_ae (Eventually.of_forall fun q => ?_)
    dsimp only
    rw [neg_add, Real.exp_add]; push_cast; ring
  have e2 : ∫ r in Ioi (0 : ℝ), (r : ℂ) ^ (z - 2) * ((Real.exp (-(r ^ 2)) : ℝ) : ℂ) = Gamma (σ + 1 / 2) / 2 := by
    rw [← integral_cpow_gauss hre', show 2 * (σ + 1 / 2) - 1 = z - 2 by rw [hσ]; ring]
  rw [e1, e2] at hG
  have g1 : Gamma σ ≠ 0 := Gamma_ne_zero_of_re_pos hre
  have g2 : Gamma (σ + 1 / 2) ≠ 0 := Gamma_ne_zero_of_re_pos hre'
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hs : (Real.pi : ℂ) ^ (σ + 1 / 2) = (Real.pi : ℂ) ^ σ * (Real.sqrt Real.pi : ℂ) := by
    rw [cpow_add _ _ hpi, Real.sqrt_eq_rpow, ofReal_cpow Real.pi_pos.le]; push_cast; rfl
  rw [hS g, show z - 1 - 1 = z - 2 by ring]
  unfold sphereArea
  rw [show (z - 2) / 2 = σ by rw [hσ]; ring, show (z - 1) / 2 = σ + 1 / 2 by rw [hσ]; ring, hs]
  have hS' : S = (Real.sqrt Real.pi : ℂ) * Gamma σ / Gamma (σ + 1 / 2) := by
    rw [eq_div_iff g2]; linear_combination -2 * hG
  rw [hS']
  field_simp

/-! ### Integrability -/

/-- **[P5.V.1.Ball2.a]** `r^{σ-1}` times a bounded function with support in a box. -/
theorem integrable_box {α : Type*} [MeasurableSpace α] {μ : Measure α} [SFinite μ] {G : α × ℝ → ℂ} (hG : Measurable G)
    {S : Set α} (hS : MeasurableSet S) (hμ : μ S ≠ ⊤) {R M : ℝ} (hR : 0 < R) (hM : ∀ a r, 0 < r → ‖G (a, r)‖ ≤ M)
    (h0 : ∀ a r, 0 < r → (a ∉ S ∨ R ≤ r) → G (a, r) = 0) {σ : ℂ} (hσ : 0 < σ.re) :
    Integrable (fun q : α × ℝ => (q.2 : ℂ) ^ (σ - 1) * G q) (μ.prod (volume.restrict (Ioi 0))) := by
  have h1 : Integrable (S.indicator fun _ => M) μ := (integrable_indicator_iff hS).2 (integrableOn_const hμ)
  have h2 : Integrable ((Ioo (0 : ℝ) R).indicator fun c => c ^ (σ.re - 1)) (volume.restrict (Ioi 0)) :=
    ((integrable_indicator_iff measurableSet_Ioo).2
      ((intervalIntegral.integrableOn_Ioo_rpow_iff hR).2 (by linarith))).integrableOn
  refine (h1.mul_prod h2).mono' (((measurable_ofReal.comp measurable_snd).pow_const _).mul hG).aestronglyMeasurable ?_
  have hae : ∀ᵐ q : α × ℝ ∂(μ.prod (volume.restrict (Ioi 0))), 0 < q.2 :=
    Measure.quasiMeasurePreserving_snd.ae (p := fun K : ℝ => 0 < K) (ae_restrict_mem measurableSet_Ioi)
  filter_upwards [hae] with q hq
  by_cases h : q.1 ∉ S ∨ R ≤ q.2
  · rw [h0 q.1 q.2 hq h, mul_zero, norm_zero]
    rcases h with h | h
    · rw [indicator_of_notMem h, zero_mul]
    · rw [indicator_of_notMem (fun h' : q.2 ∈ Ioo 0 R => absurd h'.2 (not_lt.2 h)), mul_zero]
  · push Not at h
    rw [indicator_of_mem h.1, indicator_of_mem (show q.2 ∈ Ioo 0 R from ⟨hq, h.2⟩), norm_mul,
      norm_cpow_eq_rpow_re_of_pos hq, sub_re, one_re, mul_comm]
    exact mul_le_mul_of_nonneg_right (hM q.1 q.2 hq) (Real.rpow_nonneg hq.le _)

/-- **[P5.V.1.Ball2.b]** The same on the half line. -/
theorem integrableOn_box {G : ℝ → ℂ} (hG : Measurable G) {R M : ℝ} (hR : 0 < R) (hM : ∀ r, 0 < r → ‖G r‖ ≤ M)
    (h0 : ∀ r, R ≤ r → G r = 0) {σ : ℂ} (hσ : 0 < σ.re) :
    IntegrableOn (fun r : ℝ => (r : ℂ) ^ (σ - 1) * G r) (Ioi 0) := by
  have h := integrable_box (μ := Measure.dirac ()) (G := fun q : Unit × ℝ => G q.2) (hG.comp measurable_snd)
    (S := univ) MeasurableSet.univ (by simp) hR (fun _ r hr => hM r hr) (fun _ r _ h => h0 r (by simpa using h)) hσ
  rw [Measure.dirac_prod] at h
  exact (integrable_map_measure h.aestronglyMeasurable (by fun_prop)).1 h

/-- **[P5.V.1.Ball2.c]** Coordinates of the plane along `p`. -/
theorem exists_plane_coord (p : EuclideanSpace ℝ (Fin 2)) : ∃ φ : ℝ × ℝ → EuclideanSpace ℝ (Fin 2),
    MeasurePreserving φ ∧ MeasurableEmbedding φ ∧ ∀ w, inner ℝ (φ w) p = ‖p‖ * w.1 ∧ ‖φ w‖ ^ 2 = w.1 ^ 2 + w.2 ^ 2 := by
  obtain ⟨b, hb⟩ : ∃ b : OrthonormalBasis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)), p = ‖p‖ • b 0 := by
    by_cases hp : p = 0
    · exact ⟨EuclideanSpace.basisFun _ _, by simp [hp]⟩
    · have hv : Orthonormal ℝ (({0} : Set (Fin 2)).domRestrict fun _ : Fin 2 => ‖p‖⁻¹ • p) := by
        refine ⟨fun i => ?_, fun i j hij => absurd (Subsingleton.elim i j) hij⟩
        simp only [domRestrict_apply]
        rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hp)]
      obtain ⟨b, hb⟩ := hv.exists_orthonormalBasis_extension_of_card_eq (by simp)
      refine ⟨b, ?_⟩
      rw [hb 0 rfl, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hp), one_smul]
  let e : ℝ × ℝ ≃ᵐ EuclideanSpace ℝ (Fin 2) := (MeasurableEquiv.finTwoArrow.symm.trans
    (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))).trans b.repr.symm.toHomeomorph.toMeasurableEquiv
  have he : ∀ w, e w = w.1 • b 0 + w.2 • b 1 := fun w => by
    change b.repr.symm (WithLp.toLp 2 ![w.1, w.2]) = _
    rw [← b.sum_repr_symm]; simp [Fin.sum_univ_two]
  have h1 : MeasurePreserving e := by
    refine MeasurePreserving.trans (MeasurePreserving.trans ?_ (PiLp.volume_preserving_toLp (Fin 2)))
      b.repr.symm.measurePreserving
    exact (volume_preserving_finTwoArrow ℝ).symm
  have b0 : ‖b 0‖ = 1 := b.orthonormal.1 0
  have b1 : ‖b 1‖ = 1 := b.orthonormal.1 1
  have b01 : inner ℝ (b 0) (b 1) = 0 := b.orthonormal.2 (by decide)
  have b10 : inner ℝ (b 1) (b 0) = 0 := b.orthonormal.2 (by decide)
  refine ⟨e, h1, e.measurableEmbedding, fun w => ⟨?_, ?_⟩⟩
  · rw [he]
    conv_lhs => rw [hb]
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, b0, b10]
    ring
  · rw [he, norm_add_sq_real, real_inner_smul_left, real_inner_smul_right, b01, norm_smul, norm_smul, b0, b1]
    simp

/-! ### The transverse integral -/

/-- **[P5.V.1.Ball.d1]** An integrand that depends on `T = |v - a|² + ρ²` and on `(v - a)·p`. -/
noncomputable def planeInt (a p : EuclideanSpace ℝ (Fin 2)) (H : ℝ → ℝ → ℂ) : DRIntegrand 2 := fun v ρ =>
  H (‖v - a‖ ^ 2 + ρ ^ 2) (inner ℝ (v - a) p)

/-- **[P5.V.1.Ball.d2]** The radial profile after the integral over the component along `p`, `m = |p|`. -/
noncomputable def halfPhi (H : ℝ → ℝ → ℂ) (m r : ℝ) : ℂ := ∫ w : ℝ, H (w ^ 2 + r ^ 2) (m * w)

/-- **[P5.V.1.Ball.d3]** Conditions on the profile: measurable, bounded on the physical region, bounded support in `T`. -/
structure BallReg (H : ℝ → ℝ → ℂ) (m B M : ℝ) : Prop where
  meas : Measurable fun q : ℝ × ℝ => H q.1 q.2
  zero : ∀ T w, B ≤ T → H T w = 0
  bdd : ∀ T w, 0 ≤ T → w ^ 2 ≤ m ^ 2 * T → ‖H T w‖ ≤ M

variable {H : ℝ → ℝ → ℂ} {m B M : ℝ}

/-- **[P5.V.1.Ball2.d]** Large arguments are outside the support. -/
theorem le_sq_of_abs {B w : ℝ} (h : |B| + 1 ≤ |w|) : B ≤ w ^ 2 := by
  rw [← sq_abs]; nlinarith [le_abs_self B, abs_nonneg B]

/-- **[P5.V.1.Ball2.e]** The integrand along `p` and `r`: `r^{σ-1} H(w² + r², m w)` is integrable for `Re σ > 0`. -/
theorem BallReg.integrable (h : BallReg H m B M) {σ : ℂ} (hσ : 0 < σ.re) :
    Integrable (fun q : ℝ × ℝ => (q.2 : ℂ) ^ (σ - 1) * H (q.1 ^ 2 + q.2 ^ 2) (m * q.1))
      ((volume : Measure ℝ).prod (volume.restrict (Ioi 0))) := by
  refine integrable_box (G := fun q : ℝ × ℝ => H (q.1 ^ 2 + q.2 ^ 2) (m * q.1)) (S := Icc (-(|B| + 1)) (|B| + 1))
    (R := |B| + 1) (M := M) (h.meas.comp (f := fun q : ℝ × ℝ => (q.1 ^ 2 + q.2 ^ 2, m * q.1)) (by fun_prop)) measurableSet_Icc
    (by simp) (by positivity) ?_ ?_ hσ
  · intro a r _
    exact h.bdd _ _ (by positivity) (by nlinarith [sq_nonneg (m * r)])
  · intro a r hr h1
    refine h.zero _ _ ?_
    rcases h1 with h1 | h1
    · have : |B| + 1 ≤ |a| := by
        by_contra h2
        exact h1 (abs_le.1 (not_le.1 h2).le)
      nlinarith [le_sq_of_abs this, sq_nonneg r]
    · nlinarith [le_sq_of_abs (h1.trans (le_abs_self r)), sq_nonneg a]

/-- **[P5.V.1.Ball2] The transverse integral at `Re z > 2`:** `Ω_{z-1} ∫₀^∞ dr r^{z-2} Φ(r)`, [P5.V.1.Ball.d2]. -/
theorem planeInt_integral {a p : EuclideanSpace ℝ (Fin 2)} (h : BallReg H ‖p‖ B M)
    (hadm : ∀ v, Nonempty (RadialAdmissible (planeInt a p H v))) {z : ℂ} (hz : 2 < z.re) :
    Integrable (transverseDR z 2 (planeInt a p H)) ∧ ∫ v, transverseDR z 2 (planeInt a p H) v =
      sphereArea (z - 1) * ∫ r in Ioi (0 : ℝ), (r : ℂ) ^ (z - 1 - 1) * halfPhi H ‖p‖ r := by
  have hz2 : 0 < (z - 2).re := by simp; linarith
  have hz1 : 0 < (z - 1).re := by simp; linarith
  have hR : 0 < |B| + 1 := by positivity
  set F : EuclideanSpace ℝ (Fin 2) × ℝ → ℂ := fun q =>
    (q.2 : ℂ) ^ (z - 2 - 1) * H (‖q.1‖ ^ 2 + q.2 ^ 2) (inner ℝ q.1 p) with hF
  have hcs : ∀ w : EuclideanSpace ℝ (Fin 2), ∀ r : ℝ, (inner ℝ w p) ^ 2 ≤ ‖p‖ ^ 2 * (‖w‖ ^ 2 + r ^ 2) := fun w r => by
    have h1 := abs_real_inner_le_norm w p
    have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
    rw [sq_abs] at h2
    nlinarith [sq_nonneg (‖p‖ * r)]
  have hFi : Integrable F (volume.prod (volume.restrict (Ioi 0))) := by
    refine integrable_box (G := fun q : EuclideanSpace ℝ (Fin 2) × ℝ => H (‖q.1‖ ^ 2 + q.2 ^ 2) (inner ℝ q.1 p))
      (S := Metric.closedBall 0 (|B| + 1)) (R := |B| + 1) (M := M)
      (h.meas.comp (f := fun q : EuclideanSpace ℝ (Fin 2) × ℝ => (‖q.1‖ ^ 2 + q.2 ^ 2, inner ℝ q.1 p)) (by fun_prop))
      measurableSet_closedBall measure_closedBall_lt_top.ne hR ?_ ?_ hz2
    · exact fun w r _ => h.bdd _ _ (by positivity) (hcs w r)
    · intro w r hr h1
      refine h.zero _ _ ?_
      rcases h1 with h1 | h1
      · have : |B| + 1 ≤ |‖w‖| := by
          rw [abs_norm]
          rw [mem_closedBall_zero_iff, not_le] at h1
          exact h1.le
        nlinarith [le_sq_of_abs this, sq_nonneg r]
      · nlinarith [le_sq_of_abs (h1.trans (le_abs_self r)), sq_nonneg ‖w‖]
  have hT : transverseDR z 2 (planeInt a p H) = fun v => sphereArea (z - 2) * ∫ r in Ioi (0 : ℝ), F (v - a, r) := by
    funext v
    obtain ⟨A⟩ := hadm v
    have hI : IntegrableOn (fun r : ℝ => (r : ℂ) ^ (z - 2 - 1) * planeInt a p H v r) (Ioi 0) := by
      refine integrableOn_box (G := planeInt a p H v) (M := M) ?_ hR (fun r _ => h.bdd _ _ (by positivity) (hcs _ r))
        (fun r hr => h.zero _ _ ?_) hz2
      · exact h.meas.comp (f := fun r : ℝ => (‖v - a‖ ^ 2 + r ^ 2, inner ℝ (v - a) p)) (by fun_prop)
      · nlinarith [le_sq_of_abs (hr.trans (le_abs_self r)), sq_nonneg ‖v - a‖]
    unfold transverseDR
    push_cast
    rw [radialDRAny_eq A, radialDR_eq_radialIntegral A one_pos hI]
    rfl
  obtain ⟨φ, f1, f2, f3⟩ := exists_plane_coord p
  rw [hT]
  refine ⟨(hFi.integral_prod_left.comp_sub_right a).const_mul _, ?_⟩
  rw [integral_const_mul, integral_sub_right_eq_self (fun v => ∫ r in Ioi (0 : ℝ), F (v, r)) a, ← f1.integral_comp f2]
  -- the integrand in the coordinates of the plane
  have hKi : Integrable (fun q : (ℝ × ℝ) × ℝ => F (φ q.1, q.2)) (volume.prod (volume.restrict (Ioi 0))) :=
    (f1.prod (MeasurePreserving.id _)).integrable_comp_of_integrable hFi
  have hK : ∀ w r, F (φ w, r) = (r : ℂ) ^ (z - 2 - 1) * H (w.1 ^ 2 + w.2 ^ 2 + r ^ 2) (‖p‖ * w.1) := fun w r => by
    simp only [hF, (f3 w).1, (f3 w).2]
  have hK1 : Integrable (fun w : ℝ × ℝ => ∫ r in Ioi (0 : ℝ), F (φ w, r)) (volume.prod volume) := hKi.integral_prod_left
  rw [Measure.volume_eq_prod, integral_prod _ hK1, ← integral_const_mul]
  have hin : ∀ w : ℝ, sphereArea (z - 2) * ∫ u : ℝ, ∫ r in Ioi (0 : ℝ), F (φ (w, u), r) =
      sphereArea (z - 1) * ∫ r in Ioi (0 : ℝ), (r : ℂ) ^ (z - 1 - 1) * H (w ^ 2 + r ^ 2) (‖p‖ * w) := by
    intro w
    rw [← polar_half hz fun t => H (w ^ 2 + t) (‖p‖ * w)]
    congr 1
    have hbox : Integrable (fun q : ℝ × ℝ => (q.2 : ℂ) ^ (z - 2 - 1) * H (w ^ 2 + (q.1 ^ 2 + q.2 ^ 2)) (‖p‖ * w))
        ((volume : Measure ℝ).prod (volume.restrict (Ioi 0))) := by
      refine integrable_box (G := fun q : ℝ × ℝ => H (w ^ 2 + (q.1 ^ 2 + q.2 ^ 2)) (‖p‖ * w))
        (S := Icc (-(|B| + 1)) (|B| + 1)) (R := |B| + 1) (M := M)
        (h.meas.comp (f := fun q : ℝ × ℝ => (w ^ 2 + (q.1 ^ 2 + q.2 ^ 2), ‖p‖ * w)) (by fun_prop)) measurableSet_Icc
        (by simp) hR ?_ ?_ hz2
      · intro b r _
        exact h.bdd _ _ (by positivity) (by nlinarith [sq_nonneg (‖p‖ * r), sq_nonneg (‖p‖ * b)])
      · intro b r hr h1
        refine h.zero _ _ ?_
        rcases h1 with h1 | h1
        · have : |B| + 1 ≤ |b| := by
            by_contra h2
            exact h1 (abs_le.1 (not_le.1 h2).le)
          nlinarith [le_sq_of_abs this, sq_nonneg r, sq_nonneg w]
        · nlinarith [le_sq_of_abs (h1.trans (le_abs_self r)), sq_nonneg b, sq_nonneg w]
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ, integral_prod _ hbox]
    simp only [hK, add_assoc]
  simp only [hin]
  rw [integral_const_mul]
  congr 1
  rw [integral_integral_swap (h.integrable hz1)]
  refine integral_congr_ae (Eventually.of_forall fun r => ?_)
  simp only [halfPhi, integral_const_mul]

/-- **[P5.V.1.Ball2.f]** The profile [P5.V.1.Ball.d2] vanishes for large `r`, is bounded and measurable. -/
theorem halfPhi_props (h : BallReg H m B M) : (∀ r, |B| + 1 ≤ |r| → halfPhi H m r = 0) ∧
    (∀ r, ‖halfPhi H m r‖ ≤ M * (2 * (|B| + 1))) ∧ Measurable (halfPhi H m) := by
  have hR : 0 < |B| + 1 := by positivity
  refine ⟨fun r hr => ?_, fun r => ?_, ?_⟩
  · unfold halfPhi
    refine integral_eq_zero_of_ae (Eventually.of_forall fun w => h.zero _ _ ?_)
    nlinarith [le_sq_of_abs hr, sq_nonneg w]
  · unfold halfPhi
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Icc (-(|B| + 1)) (|B| + 1))]
    · refine (norm_setIntegral_le_of_norm_le_const (C := M) (by simp) fun w _ =>
        h.bdd _ _ (by positivity) (by nlinarith [sq_nonneg (m * r)])).trans_eq ?_
      rw [Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]; ring
    · intro w hw
      refine h.zero _ _ ?_
      have : |B| + 1 ≤ |w| := by
        by_contra h2
        exact hw (abs_le.1 (not_le.1 h2).le)
      nlinarith [le_sq_of_abs this, sq_nonneg r]
  · unfold halfPhi
    have hm : StronglyMeasurable (Function.uncurry fun r w : ℝ => H (w ^ 2 + r ^ 2) (m * w)) :=
      (h.meas.comp (f := fun q : ℝ × ℝ => (q.2 ^ 2 + q.1 ^ 2, m * q.2)) (by fun_prop)).stronglyMeasurable
    exact hm.integral_prod_right.measurable

/-- **[P5.V.1.Ball3.a]** The value at `Re z > 2` as the radial continuation of the profile. -/
theorem halfPhi_value (h : BallReg H m B M) (A : RadialAdmissible (halfPhi H m)) {z : ℂ} (hz : 2 < z.re) :
    sphereArea (z - 1) * radialDRAny (halfPhi H m) (z - 1) =
      sphereArea (z - 1) * ∫ r in Ioi (0 : ℝ), (r : ℂ) ^ (z - 1 - 1) * halfPhi H m r := by
  obtain ⟨p1, p2, p3⟩ := halfPhi_props h
  have hI := integrableOn_box p3 (by positivity : 0 < |B| + 1) (fun r _ => p2 r)
    (fun r hr => p1 r (hr.trans (le_abs_self r))) (σ := z - 1) (by simp; linarith)
  rw [radialDRAny_eq A, radialDR_eq_radialIntegral A one_pos hI]
  rfl

/-- **[P5.V.1.Ball3.b]** The value is holomorphic for `Re z > 2`. -/
theorem halfPhi_analytic (h : BallReg H m B M) {z : ℂ} (hz : 2 < z.re) :
    AnalyticAt ℂ (fun z => sphereArea (z - 1) * ∫ r in Ioi (0 : ℝ), (r : ℂ) ^ (z - 1 - 1) * halfPhi H m r) z := by
  obtain ⟨p1, p2, p3⟩ := halfPhi_props h
  have hiso : ∀ z : ℂ, isoValue (fun t => halfPhi H m (Real.sqrt t)) (z - 1) =
      sphereArea (z - 1) * ∫ r in Ioi (0 : ℝ), (r : ℂ) ^ (z - 1 - 1) * halfPhi H m r := by
    intro z
    have hq := integral_sq_subst (fun t => halfPhi H m (Real.sqrt t)) ((z - 1) / 2)
    have e : ∫ ρ in Ioi (0 : ℝ), (ρ : ℂ) ^ (2 * ((z - 1) / 2) - 1) * halfPhi H m (Real.sqrt (ρ ^ 2)) =
        ∫ r in Ioi (0 : ℝ), (r : ℂ) ^ (z - 1 - 1) * halfPhi H m r := by
      refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
      rw [Real.sqrt_sq (le_of_lt hr), show 2 * ((z - 1) / 2) - 1 = z - 1 - 1 by ring]
    rw [isoValue, ← hq, e, sphereArea]; ring
  have h1 : AnalyticAt ℂ (isoValue fun t => halfPhi H m (Real.sqrt t)) (z - 1) := by
    refine analyticAt_isoValue (B := (|B| + 1) ^ 2) (M := M * (2 * (|B| + 1))) (fun t ht => p1 _ ?_) (fun t _ => p2 _)
      (p3.comp Real.continuous_sqrt.measurable) (by simp; linarith)
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.le_sqrt_of_sq_le ht
  have hsub : AnalyticAt ℂ (fun z : ℂ => z - 1) z := analyticAt_id.sub analyticAt_const
  exact (AnalyticAt.comp_of_eq h1 hsub rfl).congr (Eventually.of_forall hiso)

/-- **[P5.V.1.Ball3] The split continuation at `Re s > 2`** is `Ω_{s-1} ∫₀^∞ dr r^{s-2} Φ(r)`, if the slices and the profile
`Φ` have radial continuations. -/
theorem splitDR_planeInt {a p : EuclideanSpace ℝ (Fin 2)} (h : BallReg H ‖p‖ B M)
    (hadm : ∀ v, Nonempty (RadialAdmissible (planeInt a p H v))) (hΦ : Nonempty (RadialAdmissible (halfPhi H ‖p‖)))
    {s : ℂ} (hs : 2 < s.re) : splitDR 2 (planeInt a p H) s =
      sphereArea (s - 1) * ∫ r in Ioi (0 : ℝ), (r : ℂ) ^ (s - 1 - 1) * halfPhi H ‖p‖ r := by
  obtain ⟨A⟩ := hΦ
  have hsub : ∀ z : ℂ, AnalyticAt ℂ (fun z : ℂ => z - 1) z := fun z => analyticAt_id.sub analyticAt_const
  obtain ⟨G, hG⟩ : ∃ G : ℂ → ℂ, G = fun z => sphereArea (z - 1) * radialDRAny (halfPhi H ‖p‖) (z - 1) := ⟨_, rfl⟩
  have hv : ∀ z : ℂ, 2 < z.re → G z =
      sphereArea (z - 1) * ∫ r in Ioi (0 : ℝ), (r : ℂ) ^ (z - 1 - 1) * halfPhi H ‖p‖ r := fun z hz => by
    rw [hG]; exact halfPhi_value h A hz
  have hGa : ∀ z : ℂ, 2 < z.re → AnalyticAt ℂ G z := fun z hz => by
    refine (halfPhi_analytic h hz).congr ?_
    filter_upwards [(isOpen_rightHalf 2).mem_nhds hz] with w hw
    exact (hv w hw).symm
  have hGm : MeromorphicOn G univ := fun z _ => by
    rw [hG]
    exact MeromorphicAt.comp_analyticAt (f := fun s => sphereArea s * radialDRAny (halfPhi H ‖p‖) s)
      (meromorphicOn_sphereArea_mul_radialDRAny (halfPhi H ‖p‖) (z - 1) trivial) (hsub z)
  have h0 : ∀ v : EuclideanSpace ℝ (Fin 2), ‖a‖ + |B| + 1 ≤ ‖v‖ → ∀ ρ, 0 < ρ → planeInt a p H v ρ = 0 := by
    intro v hv ρ _
    have h3 : |B| + 1 ≤ |‖v - a‖| := by rw [abs_norm]; linarith [norm_sub_norm_le v a]
    exact h.zero _ _ (by nlinarith [le_sq_of_abs h3, sq_nonneg ρ])
  have hI : ∀ z : ℂ, 2 < z.re → Integrable (transverseDR z 2 (planeInt a p H)) ∧
      ∫ v, transverseDR z 2 (planeInt a p H) v = G z := fun z hz =>
    ⟨(planeInt_integral h hadm hz).1, (planeInt_integral h hadm hz).2.trans (hv z hz).symm⟩
  exact (splitDR_of_full (by positivity) h0 hGm hGa hI hs).trans (hv s hs)

end DISFact.DR
