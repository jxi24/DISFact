import DISFact.Assembly.HardKernelRegionRealVars
import DISFact.Assembly.HardKernelRealValue
import DISFact.Assembly.TreePdfHolder

/-!
# [P4.h13.reg.b, steps 2-7] The region term of a real-emission graph as a kernel on the tree PDF

`h η l⁺ l_T²` is the hard trace over its two denominators with `i0 = η`, `D ξ (k⁻, k_T)` the target density at
`k̂⁺ = ξP⁺`. For `Re ε < 0` the region term tends, for `η → 0⁺`, to
`π^{1−ε}/Γ(1−ε) · 2π² P⁺ ∫_x^1 dξ (∫_0^1 du (ŝ u(1−u))^{−ε} h₀(ξ, u)) ∫ dk⁻ d²k_T D ξ`.

The `l_T` integral at fixed `(k⁻, k_T)` is the convergent one [P0.d43], as in [GE.E29n] (B136 (A)). The former split
continuation is `0` when the density jumps at `ξ = 1` (`HardKernelRegionRealJump.lean`).
-/

namespace DISFact.RegionReal

open Complex Filter Set Topology MeasureTheory _root_.DISFact.GE

/-- **[P4.h13.reg.b.d7]** Conditions on the hard factor: measurable; uniformly in `η` at most `M/((ξ − x) u)`;
bounded at fixed `η > 0` and `l⁺`; with a pointwise limit `h₀`. The four real graphs have, at `η = 0`,
`h₀ = c₀(z)/u + c₁(z) + c₂(z) u` with `cᵢ = O(1/(1 − z))` (`HardKernelRealNum.lean`). -/
structure RealHard (h : ℝ → ℝ → ℝ → ℂ) (h0 : ℝ → ℝ → ℂ) (P x qm : ℝ) : Prop where
  meas : ∀ η, Measurable (Function.uncurry (h η))
  bound : ∃ M : ℝ, ∀ η, 0 < η → ∀ ξ ∈ Ioo x 1, ∀ u ∈ Ioo (0 : ℝ) 1,
    ‖h η (lpOf P x ξ u) (ttOf P x qm ξ u)‖ ≤ M / ((ξ - x) * u)
  fixed : ∀ η, 0 < η → ∀ lp, 0 < lp → ∃ M : ℝ, ∀ t, 0 < t → t < 2 * lp * qm →
    realPlus (-(x * P)) qm lp t ≤ P → ‖h η lp t‖ ≤ M
  lim : ∀ ξ ∈ Ioo x 1, ∀ u ∈ Ioo (0 : ℝ) 1,
    Tendsto (fun η => h η (lpOf P x ξ u) (ttOf P x qm ξ u)) (𝓝[>] 0) (𝓝 (h0 ξ u))

/-- **[P4.h13.reg.b.d8]** Conditions on the target density as a function of `(ξ, (k⁻, k_T))`: support `ξ ≤ 1` and an
integrable majorant in `(k⁻, k_T)`, uniform in `ξ`. -/
structure RealDens (D : ℝ → LF.Momentum → ℂ) (x : ℝ) : Prop where
  meas : ∀ p, Measurable fun ξ => D ξ p
  joint : AEStronglyMeasurable (Function.uncurry D) ((volume.restrict (Ioo x 1)).prod volume)
  zero : ∀ ξ, 1 < ξ → ∀ p, D ξ p = 0
  dom : ∃ g : LF.Momentum → ℝ, Integrable g ∧ ∀ ξ ∈ Ioc x 1, ∀ p, ‖D ξ p‖ ≤ g p

/-- **[P4.h13.reg.b.d10]** The region term at fixed target momentum: Lebesgue `l⁺`, convergent `l_T` [P0.d43]. -/
noncomputable def regionInner (h : ℝ → ℝ → ℂ) (D : ℝ → ℂ) (P x qm : ℝ) (ε : ℂ) : ℂ :=
  ∫ lp : ℝ, DR.lebesgueDR (FR.transverseDim ε) 2 fun v ρ => regionF h D P x qm lp (‖v‖ ^ 2 + ρ ^ 2)

/-- **[P4.h13.reg.b.d11]** The constant `π^{1−ε}/Γ(1−ε) · 2π² P⁺`. -/
noncomputable def regionConst (P : ℝ) (ε : ℂ) : ℂ :=
  (Real.pi : ℂ) ^ (1 - ε) / Gamma (1 - ε) * (2 * Real.pi ^ 2 * P)

/-- **[P4.h13.reg.b.d12]** The `u` integral of the hard factor. -/
noncomputable def uInt (ε : ℂ) (h : ℝ → ℝ → ℂ) (P x qm ξ : ℝ) : ℂ :=
  ∫ u in Ioo (0 : ℝ) 1, hardAt ε h P x qm ξ u

section

variable {h : ℝ → ℝ → ℝ → ℂ} {h0 : ℝ → ℝ → ℂ} {D : ℝ → LF.Momentum → ℂ} {P x qm : ℝ}

/-- **[P4.h13.reg.b.e1]** No gluon with `l⁺ ≤ 0`. -/
theorem regionF_of_nonpos {h : ℝ → ℝ → ℂ} {D : ℝ → ℂ} {lp : ℝ} (hl : lp ≤ 0) : regionF h D P x qm lp = fun _ => 0 := by
  funext t
  unfold regionF LF.cutFactor
  rw [ite_eq_right (not_lt.2 hl)]; simp

/-- **[P4.h13.reg.b.e2]** The regulated `l_T` integral at fixed `l⁺` is convergent for `Re ε < 0`. -/
theorem regulated_eq (hP : 0 < P) (hq : 0 < qm) (hx : x < 1) {ε : ℂ} (hε : ε.re < 0)
    (H : RealHard h h0 P x qm) (HD : RealDens D x) {η : ℝ} (hη : 0 < η)
    (p : LF.Momentum) (lp : ℝ) :
    DR.lebesgueDR (FR.transverseDim ε) 2
        (fun v ρ => regionF (h η) (fun ξ => D ξ p) P x qm lp (‖v‖ ^ 2 + ρ ^ 2)) =
      (Real.pi : ℂ) ^ (1 - ε) / Gamma (1 - ε) *
        ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (-ε) * regionF (h η) (fun ξ => D ξ p) P x qm lp t := by
  have hs : 2 < (FR.transverseDim ε).re := by
    unfold FR.transverseDim; simp; linarith
  have e1 : FR.transverseDim ε / 2 = 1 - ε := by unfold FR.transverseDim; ring
  have key : ∀ (F : ℝ → ℂ) (B M : ℝ), (∀ t, B ≤ t → F t = 0) → (∀ t, 0 < t → ‖F t‖ ≤ M) → Measurable F →
      DR.lebesgueDR (FR.transverseDim ε) 2 (fun v ρ => F (‖v‖ ^ 2 + ρ ^ 2)) =
        (Real.pi : ℂ) ^ (1 - ε) / Gamma (1 - ε) * ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (-ε) * F t := by
    intro F B M h1 h2 h3
    refine (DR.lebesgueDR_iso h1 h2 h3 hs).trans ?_
    unfold DR.isoValue
    rw [e1, show (1 : ℂ) - ε - 1 = -ε by ring]
  rcases le_or_gt lp 0 with hl | hl
  · rw [regionF_of_nonpos hl]
    exact key (fun _ => 0) 0 0 (fun _ _ => rfl) (fun _ _ => by simp) measurable_const
  · obtain ⟨M, hM⟩ := H.fixed η hη lp hl
    obtain ⟨g, -, hg⟩ := HD.dom
    have hz : ∀ t, 2 * lp * qm ≤ t → regionF (h η) (fun ξ => D ξ p) P x qm lp t = 0 :=
      fun t ht => regionF_eq_zero hl ht
    have hb := fun (t : ℝ) (ht : 0 < t) => norm_regionF_le (h := h η) (D := fun ξ => D ξ p) (Mh := max M 0)
      (Md := g p) hP hq hx (fun ξ hξ => HD.zero ξ hξ p) hl
      (le_max_right _ _) ((norm_nonneg _).trans (hg 1 ⟨hx, le_rfl⟩ p))
      (fun t h1 h2 h3 => (hM t h1 h2 h3).trans (le_max_left _ _)) (fun ξ hξ => hg ξ hξ p) ht
    have hm : Measurable (regionF (h η) (fun ξ => D ξ p) P x qm lp) := by
      have m0 := measurable_regionF (P := P) (x := x) (qm := qm) (H.meas η) (HD.meas p)
      generalize regionF (h η) (fun ξ => D ξ p) P x qm = F at m0 ⊢
      exact m0.comp (measurable_const.prodMk measurable_id)
    generalize regionF (h η) (fun ξ => D ξ p) P x qm lp = F at hz hb hm ⊢
    exact key F _ _ hz hb hm

/-- **[P4.h13.reg.b.e3]** The region term at fixed target momentum in the variables `(ξ, u)`. -/
theorem regionInner_eq (hP : 0 < P) (hq : 0 < qm) (hx : x < 1) {ε : ℂ} (hε : ε.re < 0)
    (H : RealHard h h0 P x qm) (HD : RealDens D x) {η : ℝ} (hη : 0 < η)
    (p : LF.Momentum) :
    regionInner (h η) (fun ξ => D ξ p) P x qm ε =
      regionConst P ε * ∫ ξ in Ioo x 1, uInt ε (h η) P x qm ξ * D ξ p := by
  obtain ⟨M, hM⟩ := H.bound
  obtain ⟨g, -, hg⟩ := HD.dom
  unfold regionInner
  simp only [regulated_eq hP hq hx hε H HD hη p]
  rw [integral_const_mul, ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioi (0 : ℝ)),
    integral_region hP hq hx hε (H.meas η) (HD.meas p) (fun ξ hξ => HD.zero ξ hξ p) (fun ξ hξ => hg ξ hξ p)
      (hM η hη), regionConst]
  · simp only [uInt, integral_mul_const]
    ring
  · intro lp hl
    rw [regionF_of_nonpos (not_lt.1 hl)]; simp

/-- **[P4.h13.reg.b.e4]** The majorant of the `u` integral. -/
noncomputable def uMaj (ε : ℂ) (P x qm M ξ : ℝ) : ℝ := ∫ u in Ioo (0 : ℝ) 1, hardMaj ε P x qm M (ξ, u)

/-- **[P4.h13.reg.b.e5]** The majorant of the `u` integral is integrable. -/
theorem integrable_uMaj (hx : x < 1) {ε : ℂ} (hε : ε.re < 0) (M : ℝ) :
    IntegrableOn (uMaj ε P x qm M) (Ioo x 1) := (integrable_hardMaj hx hε P qm M).integral_prod_left

/-- **[P4.h13.reg.b.e6]** The `u` integral is below its majorant. -/
theorem norm_uInt_le (hP : 0 < P) (hq : 0 < qm) {ε : ℂ} (hε : ε.re < 0) {f : ℝ → ℝ → ℂ} {M ξ : ℝ}
    (hb : ∀ u ∈ Ioo (0 : ℝ) 1, ‖f (lpOf P x ξ u) (ttOf P x qm ξ u)‖ ≤ M / ((ξ - x) * u)) (hξ : ξ ∈ Ioo x 1) :
    IntegrableOn (fun u => hardMaj ε P x qm M (ξ, u)) (Ioo 0 1) ∧ ‖uInt ε f P x qm ξ‖ ≤ uMaj ε P x qm M ξ := by
  have h1 : IntegrableOn (fun u => hardMaj ε P x qm M (ξ, u)) (Ioo 0 1) :=
    (((intervalIntegral.integrableOn_Ioo_rpow_iff one_pos).2 (by linarith : -1 < -ε.re - 1)).const_mul
      ((ξ - x) ^ (-ε.re - 1))).const_mul _
  refine ⟨h1, norm_integral_le_of_norm_le h1 ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
  exact norm_hardAt_le hP hq hε (hb u hu) hξ.1 hu.1 hu.2

/-- **[P4.h13.reg.b.e7]** Measurability of the `u` integral. -/
theorem stronglyMeasurable_uInt {f : ℝ → ℝ → ℂ} (hf : Measurable (Function.uncurry f)) (ε : ℂ) :
    StronglyMeasurable (uInt ε f P x qm) :=
  (measurable_hardAt hf ε).stronglyMeasurable.integral_prod_right'

/-- **[P4.h13.reg.b.e] Fubini with the target momentum**, at `i0 = η`. -/
theorem integral_regionInner (hP : 0 < P) (hq : 0 < qm) (hx : x < 1) {ε : ℂ} (hε : ε.re < 0)
    (H : RealHard h h0 P x qm) (HD : RealDens D x) {η : ℝ} (hη : 0 < η) :
    ∫ p, regionInner (h η) (fun ξ => D ξ p) P x qm ε =
      regionConst P ε * ∫ ξ in Ioo x 1, uInt ε (h η) P x qm ξ * ∫ p, D ξ p := by
  obtain ⟨M, hM⟩ := H.bound
  obtain ⟨g, hgi, hg⟩ := HD.dom
  simp only [regionInner_eq hP hq hx hε H HD hη]
  rw [integral_const_mul]
  congr 1
  have hI : Integrable (Function.uncurry fun ξ p => uInt ε (h η) P x qm ξ * D ξ p)
      ((volume.restrict (Ioo x 1)).prod volume) := by
    refine ((integrable_uMaj (P := P) (qm := qm) hx hε M).mul_prod hgi).mono' ?_ ?_
    · exact ((stronglyMeasurable_uInt (H.meas η) ε).comp_measurable measurable_fst).aestronglyMeasurable.mul HD.joint
    · have hm : ∀ᵐ q : ℝ × LF.Momentum ∂(volume.restrict (Ioo x 1)).prod volume, q.1 ∈ Ioo x 1 :=
        Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)
      filter_upwards [hm] with q hq1
      have h1 := (norm_uInt_le hP hq hε (hM η hη q.1 hq1) hq1).2
      dsimp only [Function.uncurry]
      rw [norm_mul]
      exact mul_le_mul h1 (hg q.1 ⟨hq1.1, hq1.2.le⟩ q.2) (norm_nonneg _) ((norm_nonneg _).trans h1)
  rw [← integral_integral_swap hI]
  simp only [integral_const_mul]

/-- **[P4.h13.reg.b.f] The limit `η → 0⁺` of the region term**, `Re ε < 0`. -/
theorem tendsto_integral_regionInner (hP : 0 < P) (hq : 0 < qm) (hx : x < 1) {ε : ℂ} (hε : ε.re < 0)
    (H : RealHard h h0 P x qm) (HD : RealDens D x) :
    Tendsto (fun η => ∫ p, regionInner (h η) (fun ξ => D ξ p) P x qm ε) (𝓝[>] 0)
      (𝓝 (regionConst P ε * ∫ ξ in Ioo x 1,
        (∫ u in Ioo (0 : ℝ) 1, ((ttOf P x qm ξ u : ℝ) : ℂ) ^ (-ε) * h0 ξ u) * ∫ p, D ξ p)) := by
  obtain ⟨M, hM⟩ := H.bound
  obtain ⟨g, hgi, hg⟩ := HD.dom
  have hev : ∀ᶠ η in 𝓝[>] (0 : ℝ), 0 < η := self_mem_nhdsWithin
  have hT : Tendsto (fun η => regionConst P ε * ∫ ξ in Ioo x 1, uInt ε (h η) P x qm ξ * ∫ p, D ξ p) (𝓝[>] 0)
      (𝓝 (regionConst P ε * ∫ ξ in Ioo x 1,
        (∫ u in Ioo (0 : ℝ) 1, ((ttOf P x qm ξ u : ℝ) : ℂ) ^ (-ε) * h0 ξ u) * ∫ p, D ξ p)) := by
    refine Tendsto.const_mul _ ?_
    refine tendsto_integral_filter_of_dominated_convergence (fun ξ => uMaj ε P x qm M ξ * ∫ p, g p) ?_ ?_
      ((integrable_uMaj hx hε M).mul_const _) ?_
    · exact Eventually.of_forall fun η =>
        (stronglyMeasurable_uInt (H.meas η) ε).aestronglyMeasurable.mul HD.joint.integral_prod_right'
    · filter_upwards [hev] with η hη
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with ξ hξ
      have h1 := (norm_uInt_le hP hq hε (hM η hη ξ hξ) hξ).2
      rw [norm_mul]
      exact mul_le_mul h1 (norm_integral_le_of_norm_le hgi (Eventually.of_forall (hg ξ ⟨hξ.1, hξ.2.le⟩)))
        (norm_nonneg _) ((norm_nonneg _).trans h1)
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with ξ hξ
      refine Tendsto.mul_const _ ?_
      refine tendsto_integral_filter_of_dominated_convergence (fun u => hardMaj ε P x qm M (ξ, u)) ?_ ?_
        (norm_uInt_le hP hq hε (hM 1 one_pos ξ hξ) hξ).1 ?_
      · exact Eventually.of_forall fun η =>
          ((measurable_hardAt (H.meas η) ε).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      · filter_upwards [hev] with η hη
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
        exact norm_hardAt_le hP hq hε (hM η hη ξ hξ u hu) hξ.1 hu.1 hu.2
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
        exact (H.lim ξ hξ u hu).const_mul _
  refine hT.congr' ?_
  filter_upwards [hev] with η hη
  exact (integral_regionInner hP hq hx hε H HD hη).symm

end

/-! ### The kernel in `z = x/ξ` -/

/-- **[P4.h13.reg.b.g1]** `∫_x^1 dξ f(ξ) = ∫_x^1 dz (x/z²) f(x/z)`. -/
theorem integral_ratio {x : ℝ} (hx : 0 < x) (f : ℝ → ℂ) :
    ∫ ξ in Ioo x 1, f ξ = ∫ z in Ioo x 1, ((x / z ^ 2 : ℝ) : ℂ) * f (x / z) := by
  have him : (fun z : ℝ => x / z) '' Ioo x 1 = Ioo x 1 := by
    ext ξ
    constructor
    · rintro ⟨z, ⟨h1, h2⟩, rfl⟩
      have hz : 0 < z := hx.trans h1
      exact ⟨by rw [lt_div_iff₀ hz]; nlinarith, by rwa [div_lt_one hz]⟩
    · rintro ⟨h1, h2⟩
      have hz : 0 < ξ := hx.trans h1
      exact ⟨x / ξ, ⟨by rw [lt_div_iff₀ hz]; nlinarith, by rwa [div_lt_one hz]⟩, by
        dsimp only; field_simp⟩
  have hinj : InjOn (fun z : ℝ => x / z) (Ioo x 1) := fun a ha b hb hab => by
    have h1 : a ≠ 0 := (hx.trans ha.1).ne'
    have h2 : b ≠ 0 := (hx.trans hb.1).ne'
    dsimp only at hab
    field_simp at hab
    exact hab.symm
  have hd : ∀ z ∈ Ioo x 1, HasDerivWithinAt (fun z : ℝ => x / z) (-(x / z ^ 2)) (Ioo x 1) z := fun z hz => by
    have h1 : z ≠ 0 := (hx.trans hz.1).ne'
    have := ((hasDerivAt_inv h1).const_mul x).hasDerivWithinAt (s := Ioo x 1)
    refine (this.congr_deriv ?_).congr (fun y _ => div_eq_mul_inv x y) (div_eq_mul_inv x z)
    field_simp
  have := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hd hinj f
  rw [him] at this
  rw [this]
  refine setIntegral_congr_fun measurableSet_Ioo fun z hz => ?_
  rw [abs_neg, abs_of_nonneg (by positivity), real_smul]

/-- **[P4.h13.reg.b.g2]** The `u` integral of `c₀/u + c₁ + c₂ u` is that of the partonic side, [P4.h13.y1]. -/
theorem uIntegral_eq_yInt {P x qm z : ℝ} (hP : 0 < P) (hq : 0 < qm) (hx : 0 < x) (hz0 : 0 < z) (hz1 : z < 1)
    {ε : ℂ} (hε : ε.re < 0) (c0 c1 c2 : ℂ) :
    (Real.pi : ℂ) ^ (1 - ε) / Gamma (1 - ε) *
        ∫ u in Ioo (0 : ℝ) 1, ((ttOf P x qm (x / z) u : ℝ) : ℂ) ^ (-ε) * (c0 / u + c1 + c2 * u) =
      HardKernelReal.yInt (2 * qm * (x * P)) z ε c0 c1 c2 := by
  have hs : (0 : ℝ) < PartonicR.shat (2 * qm * (x * P)) z := div_pos (by
    have : 0 < 1 - z := by linarith
    positivity) hz0
  have b : ∀ a : ℂ, 0 < a.re → IntegrableOn (fun u : ℝ => (u : ℂ) ^ (a - 1) * (1 - (u : ℂ)) ^ (1 - ε - 1)) (Ioo 0 1) ∧
      ∫ u in Ioo (0 : ℝ) 1, (u : ℂ) ^ (a - 1) * (1 - (u : ℂ)) ^ (1 - ε - 1) =
        Gamma a * Gamma (1 - ε) / Gamma (a + (1 - ε)) := fun a ha => by
    have h1 : 0 < (1 - ε).re := by simp; linarith
    refine ⟨((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).1 (betaIntegral_convergent ha h1)), ?_⟩
    rw [Gamma_mul_Gamma_eq_betaIntegral ha h1, mul_div_cancel_left₀ _ (Gamma_ne_zero_of_re_pos (by
      rw [add_re]; linarith)), betaIntegral, intervalIntegral.integral_of_le zero_le_one,
      integral_Ioc_eq_integral_Ioo]
  obtain ⟨i0, e0⟩ := b (-ε) (by simpa using hε)
  obtain ⟨i1, e1⟩ := b (1 - ε) (by simp; linarith)
  obtain ⟨i2, e2⟩ := b (2 - ε) (by simp; linarith)
  have hpt : ∀ u ∈ Ioo (0 : ℝ) 1, ((ttOf P x qm (x / z) u : ℝ) : ℂ) ^ (-ε) * (c0 / u + c1 + c2 * u) =
      ((PartonicR.shat (2 * qm * (x * P)) z : ℝ) : ℂ) ^ (-ε) *
        (c0 * ((u : ℂ) ^ (-ε - 1) * (1 - (u : ℂ)) ^ (1 - ε - 1)) +
          c1 * ((u : ℂ) ^ (1 - ε - 1) * (1 - (u : ℂ)) ^ (1 - ε - 1)) +
          c2 * ((u : ℂ) ^ (2 - ε - 1) * (1 - (u : ℂ)) ^ (1 - ε - 1))) := by
    intro u hu
    have h1u : 0 < 1 - u := by linarith [hu.2]
    have hu0 : (u : ℂ) ≠ 0 := by exact_mod_cast hu.1.ne'
    have et : ttOf P x qm (x / z) u = PartonicR.shat (2 * qm * (x * P)) z * (u * (1 - u)) := by
      unfold ttOf PartonicR.shat; field_simp
    rw [et, ofReal_mul (PartonicR.shat _ z), mul_cpow_ofReal_nonneg hs.le (mul_pos hu.1 h1u).le, ofReal_mul,
      mul_cpow_ofReal_nonneg hu.1.le h1u.le, show ((1 - u : ℝ) : ℂ) = 1 - (u : ℂ) by push_cast; ring,
      show (1 : ℂ) - ε - 1 = -ε by ring, show (2 : ℂ) - ε - 1 = -ε + 1 by ring, cpow_sub _ _ hu0,
      cpow_add _ _ hu0, cpow_one]
    field_simp
  have s1 := integral_add (i0.const_mul c0) (i1.const_mul c1)
  have s2 := integral_add (f := fun u : ℝ => c0 * ((u : ℂ) ^ (-ε - 1) * (1 - (u : ℂ)) ^ (1 - ε - 1)) +
    c1 * ((u : ℂ) ^ (1 - ε - 1) * (1 - (u : ℂ)) ^ (1 - ε - 1)))
    ((i0.const_mul c0).add (i1.const_mul c1)) (i2.const_mul c2)
  rw [setIntegral_congr_fun measurableSet_Ioo hpt, integral_const_mul, s2, s1, integral_const_mul, integral_const_mul,
    integral_const_mul, e0, e1, e2, HardKernelReal.yInt, show -ε + (1 - ε) = 1 - 2 * ε by ring,
    show 1 - ε + (1 - ε) = 2 - 2 * ε by ring, show 2 - ε + (1 - ε) = 3 - 2 * ε by ring]
  ring

/-- **[P4.h13.reg.b.g] The limit value as a kernel in `z`**: `2π² P⁺ ∫_x^1 dz (x/z²) yInt(z) Φ(x/z)` with `yInt` the
profile of the partonic side. -/
theorem region_limit_eq_kernel {P x qm : ℝ} (hP : 0 < P) (hq : 0 < qm) (hx : 0 < x) {ε : ℂ} (hε : ε.re < 0)
    {h0 : ℝ → ℝ → ℂ} {c0 c1 c2 : ℝ → ℂ} (hc : ∀ z ∈ Ioo x 1, ∀ u ∈ Ioo (0 : ℝ) 1,
      h0 (x / z) u = c0 z / u + c1 z + c2 z * u) (Φ : ℝ → ℂ) :
    regionConst P ε * ∫ ξ in Ioo x 1, (∫ u in Ioo (0 : ℝ) 1, ((ttOf P x qm ξ u : ℝ) : ℂ) ^ (-ε) * h0 ξ u) * Φ ξ =
      2 * Real.pi ^ 2 * P * ∫ z in Ioo x 1, ((x / z ^ 2 : ℝ) : ℂ) *
        (HardKernelReal.yInt (2 * qm * (x * P)) z ε (c0 z) (c1 z) (c2 z) * Φ (x / z)) := by
  rw [integral_ratio hx, regionConst, mul_comm (_ / _ : ℂ), mul_assoc, ← integral_const_mul]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioo fun z hz => ?_
  have hu : ∫ u in Ioo (0 : ℝ) 1, ((ttOf P x qm (x / z) u : ℝ) : ℂ) ^ (-ε) * h0 (x / z) u =
      ∫ u in Ioo (0 : ℝ) 1, ((ttOf P x qm (x / z) u : ℝ) : ℂ) ^ (-ε) * (c0 z / u + c1 z + c2 z * u) :=
    setIntegral_congr_fun measurableSet_Ioo fun u hu => congrArg _ (hc z hz u hu)
  rw [hu, ← uIntegral_eq_yInt hP hq hx (hx.trans hz.1) hz.2 hε]
  ring

end DISFact.RegionReal
