import DISFact.Assembly.NonVacuityStruckMellin
import DISFact.Assembly.HardKernelRegionRealTerms

/-!
# [P5.V.1.S2] The region term `T_{T}` of the real cut of the struck line for the witness, near `ε = 0`

`struck_region_value`: the convolution [P4.h13.reg.c.struck.all] in the variable `K = Q² (1 - z)/z`, the virtuality of the
massless final state. The value is `μ^{2ε}` times the constant of the exact cut times a Mellin integral over `K`.
-/

namespace DISFact.NonVac

open Complex Filter Set Topology MeasureTheory _root_.DISFact.GE _root_.DISFact.CtGraphs _root_.DISFact.RegionReal
  _root_.DISFact.HardKernelReal _root_.DISFact.OrderTwo _root_.DISFact.RegionLim _root_.DISFact.PartonicEval

/-- **[P5.V.1.S2.d1]** The virtuality density of the region term: the density integrated over `(k⁻, k_T)` at
`k⁺ = x (1 + K/Q²)`. -/
noncomputable def regPsi (nf : ℕ) (f : Fin nf) (x Q K : ℝ) : ℂ :=
  ∫ v : EuclideanSpace ℝ (Fin 2), ∫ u : ℝ, edgeDens nf f (x + x * K / Q ^ 2) u v

/-- **[P5.V.1.S2.d2]** The photon coefficient of the region term: `1/2` for `F₁`, `x` for `F₂`. -/
noncomputable def regCoef (i : StructFn) (x : ℝ) : ℂ :=
  match i with
  | .F1 => 1 / 2
  | .F2 => x

/-- **[P5.V.1.S2.h1]** The region density vanishes for `K ≥ Q² (1 - x)/x`. -/
theorem regPsi_zero (nf : ℕ) (f : Fin nf) {x Q K : ℝ} (hx : 0 < x) (hQ : 0 < Q) (hK : Q ^ 2 * (1 - x) / x ≤ K) :
    regPsi nf f x Q K = 0 := by
  have h : 1 ≤ x + x * K / Q ^ 2 := by
    have hQ2 : 0 < Q ^ 2 := by positivity
    rw [div_le_iff₀ hx] at hK
    have : 1 - x ≤ x * K / Q ^ 2 := by rw [le_div_iff₀ hQ2]; linarith
    linarith
  unfold regPsi
  simp only [(struckDens_edge nf f).edge _ _ _ h, integral_zero]

/-- **[P5.V.1.S2.h2] The variable `K = Q² (1 - z)/z`.** -/
theorem integral_shat {x Q : ℝ} (hx : 0 < x) (hx1 : x < 1) (hQ : 0 < Q) (g : ℝ → ℂ)
    (hg : ∀ K, Q ^ 2 * (1 - x) / x ≤ K → g K = 0) :
    ∫ z in x..1, ((z * (1 - z) : ℝ) : ℂ)⁻¹ * g (Q ^ 2 * (1 - z) / z) = ∫ K in Ioi (0 : ℝ), ((K : ℝ) : ℂ)⁻¹ * g K := by
  have hQ2 : 0 < Q ^ 2 := by positivity
  set B := Q ^ 2 * (1 - x) / x with hB
  have hBx : B * x = Q ^ 2 * (1 - x) := by rw [hB]; field_simp
  have him : (fun K : ℝ => Q ^ 2 / (Q ^ 2 + K)) '' Ioo 0 B = Ioo x 1 := by
    ext z
    constructor
    · rintro ⟨K, hK, rfl⟩
      have h0 : 0 < Q ^ 2 + K := by linarith [hK.1]
      refine ⟨?_, ?_⟩
      · rw [lt_div_iff₀ h0]
        have := mul_lt_mul_of_pos_right hK.2 hx
        nlinarith
      · change Q ^ 2 / (Q ^ 2 + K) < 1
        rw [div_lt_one h0]; linarith [hK.1]
    · intro hz
      have hz0 := hx.trans hz.1
      refine ⟨Q ^ 2 * (1 - z) / z, ⟨div_pos (mul_pos hQ2 (sub_pos.2 hz.2)) hz0, ?_⟩, ?_⟩
      · rw [hB, div_lt_div_iff₀ hz0 hx]
        have := mul_lt_mul_of_pos_left hz.1 hQ2
        nlinarith
      · change Q ^ 2 / (Q ^ 2 + Q ^ 2 * (1 - z) / z) = z
        field_simp
        ring
  have hd : ∀ K ∈ Ioo 0 B, HasDerivWithinAt (fun K : ℝ => Q ^ 2 / (Q ^ 2 + K)) (-(Q ^ 2) / (Q ^ 2 + K) ^ 2) (Ioo 0 B) K := by
    intro K hK
    have h0 : Q ^ 2 + K ≠ 0 := by linarith [hK.1]
    have := ((hasDerivAt_const K (Q ^ 2)).div ((hasDerivAt_id K).const_add (Q ^ 2)) h0).hasDerivWithinAt (s := Ioo 0 B)
    refine this.congr_deriv ?_
    simp
  have hinj : InjOn (fun K : ℝ => Q ^ 2 / (Q ^ 2 + K)) (Ioo 0 B) := by
    intro a ha b hb hab
    have h1 : Q ^ 2 + a ≠ 0 := by linarith [ha.1]
    have h2 : Q ^ 2 + b ≠ 0 := by linarith [hb.1]
    have hab' : Q ^ 2 / (Q ^ 2 + a) = Q ^ 2 / (Q ^ 2 + b) := hab
    rw [div_eq_div_iff h1 h2] at hab'
    have := mul_left_cancel₀ hQ2.ne' hab'
    linarith
  rw [intervalIntegral.integral_of_le hx1.le, integral_Ioc_eq_integral_Ioo, ← him,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hd hinj]
  have hsplit : ∫ K in Ioi (0 : ℝ), ((K : ℝ) : ℂ)⁻¹ * g K = ∫ K in Ioo 0 B, ((K : ℝ) : ℂ)⁻¹ * g K := by
    refine (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Ioo_subset_Ioi_self fun K hK => ?_)
    rw [hg K (not_lt.1 fun h => hK.2 ⟨hK.1, h⟩), mul_zero]
  rw [hsplit]
  refine setIntegral_congr_fun measurableSet_Ioo fun K hK => ?_
  have hK0 : 0 < K := hK.1
  have h0 : 0 < Q ^ 2 + K := by linarith
  have e1 : Q ^ 2 * (1 - Q ^ 2 / (Q ^ 2 + K)) / (Q ^ 2 / (Q ^ 2 + K)) = K := by field_simp; ring
  have e2 : |-(Q ^ 2) / (Q ^ 2 + K) ^ 2| = Q ^ 2 / (Q ^ 2 + K) ^ 2 := by
    rw [neg_div, abs_neg, abs_of_pos (by positivity)]
  have e3 : Q ^ 2 / (Q ^ 2 + K) ^ 2 * (Q ^ 2 / (Q ^ 2 + K) * (1 - Q ^ 2 / (Q ^ 2 + K)))⁻¹ = K⁻¹ := by
    have : 1 - Q ^ 2 / (Q ^ 2 + K) = K / (Q ^ 2 + K) := by field_simp; ring
    rw [this]; field_simp
  rw [e1, e2, real_smul, ← mul_assoc, ← ofReal_inv, ← ofReal_mul, e3, ofReal_inv]

set_option maxHeartbeats 1600000 in
/-- **[P5.V.1.S2] The region term of the real cut of the struck line for the witness at `ε ≠ 0`**, on every labelling. -/
theorem struck_region_value (th : QCDTheory) (ren : MSbarScheme th radialDimReg) (f : Fin th.nf) (i : StructFn) {x Q μ : ℝ}
    (hx : 0 < x) (hx1 : x < 1) (hQ : 0 < Q) (hμ : 0 < μ) :
    ∃ J : ℂ → ℂ, MeromorphicAt J 0 ∧
      (∀ᶠ ε in 𝓝[{z : ℂ | z.re < 0}] (0 : ℂ), J ε =
        struckN (struckC (th.charge f)) ε * (regCoef i x * mellin (regPsi th.nf f x Q) (-ε))) ∧
      ∀ (σV : Equiv.Perm (Fin (struckG f).g.nV)) (σH : Equiv.Perm (Fin (struckG f).g.nH)),
        targetTermD ren.ct (edgeQuarkTarget th.nf f) i x Q μ ((struckG f).relabel σV σH) =ᶠ[𝓝[≠] 0]
          fun ε => FR.couplingFactor μ ε 2 * J ε := by
  set T := edgeQuarkTarget th.nf f with hTd
  have hT : T.CollinearScaling := edgeQuarkTarget_collinearScaling th.nf f
  obtain ⟨α, hα, hα1, Hf⟩ := exists_treePdf_holderAt' T hT
  obtain ⟨⟨F0, L0, hH⟩, -⟩ := Hf f x ⟨hx, hx1⟩
  set f0 := collinsTreePdf T (T.treeQuarkDensity f) with hf0
  have hfam := (polyFamily_real_all i th ren.ct f hQ hμ).2.2.2
  set Ker : ℂ → CoeffFn := fun ε => disOneLoop th radialDimReg ren.ct (.quark f) (struckG f) i Q μ ε with hKer
  have hfam' : PolyFamily Ker α := ⟨fun ε h0 h1 => hfam.poly ε h0 (h1.trans_le hα1),
    fun ε h0 h1 => hfam.delta ε h0 (h1.trans_le hα1), fun ε h0 h1 => hfam.reg ε h0 (h1.trans_le hα1),
    fun z hz ε h0 h1 => hfam.holo z hz ε h0 (h1.trans_le hα1), hfam.mero⟩
  obtain ⟨hmer, -⟩ := hH.conv_analytic hfam' hα le_rfl
  have hμC : (μ : ℂ) ≠ 0 := by exact_mod_cast hμ.ne'
  have hcoup : ∀ ε : ℂ, FR.couplingFactor μ ε 2 ≠ 0 := fun ε => by
    unfold FR.couplingFactor; rw [Complex.cpow_def_of_ne_zero hμC]; exact Complex.exp_ne_zero _
  have hcm : MeromorphicAt (fun ε : ℂ => (FR.couplingFactor μ ε 2)⁻¹) 0 := by
    unfold FR.couplingFactor
    have : Differentiable ℂ fun ε : ℂ => (μ : ℂ) ^ (((2 : ℕ) : ℂ) * ε) := fun ε =>
      ((differentiableAt_id.const_mul _).const_cpow (.inl hμC))
    exact (this.analyticAt 0).meromorphicAt.inv
  refine ⟨fun ε => (FR.couplingFactor μ ε 2)⁻¹ * (i.weight x * conv (Ker ε) f0 x),
    hcm.fun_mul ((MeromorphicAt.const _ 0).fun_mul hmer), ?_, fun σV σH => ?_⟩
  swap
  · filter_upwards [evalD_struck_relabel_all i ren ren.ct T hT hx hx1 hQ hμ μ f σV σH] with ε hε
    have hpdf0 : ren.pdfBare T 0 (.quark f) μ ε = f0 := funext fun ξ => (pdfBare_zero_eq_collins ren T f μ ξ ε).1
    rw [hε, hpdf0]
    exact (mul_inv_cancel_left₀ (hcoup ε) _).symm
  filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) hα), self_mem_nhdsWithin] with ε h1 h2
  have h2' : ε.re < 0 := h2
  have hεα : ‖ε‖ < α := mem_ball_zero_iff.1 h1
  have hε0 : ε ≠ 0 := by rintro rfl; simp at h2'
  have hε1 : ‖ε‖ < 1 := hεα.trans_le hα1
  have hne : (1 - ε : ℂ) ≠ 0 := one_sub_ne_zero_of_norm hε1
  rw [(hH.conv_eq_integral hεα h2' (hfam'.poly ε hε0 hεα) (hfam'.delta ε hε0 hεα) (hfam'.reg ε hε0 hεα)).2]
  -- the integrand in terms of `K`
  set c : ℂ := realNorm (th.charge f) μ ε * ((Real.pi : ℂ) ^ (1 - ε) / Gamma (1 - ε)) * betaIntegral (2 - ε) (1 - ε) *
    (8 * (1 - ε) ^ 2 * (photonA i 1 ε)) * ((2 * Real.pi : ℂ) ^ 4)⁻¹ with hc
  have hbeta : betaIntegral (2 - ε) (1 - ε) = Gamma (2 - ε) * Gamma (1 - ε) / Gamma (3 - 2 * ε) := by
    have a1 : 0 < (2 - ε).re := by simp; linarith
    have a2 : 0 < (1 - ε).re := by simp; linarith
    rw [Gamma_mul_Gamma_eq_betaIntegral a1 a2, show (2 - ε + (1 - ε) : ℂ) = 3 - 2 * ε by ring, mul_div_cancel_left₀]
    refine Gamma_ne_zero_of_re_pos ?_
    simp; linarith
  have hint : ∀ z ∈ Ioo x 1, (Ker ε).plus z * (f0 (x / z) / z) =
      c * (((z * (1 - z) : ℝ) : ℂ)⁻¹ * (((Q ^ 2 * (1 - z) / z : ℝ) : ℂ) ^ (-ε) * regPsi th.nf f x Q (Q ^ 2 * (1 - z) / z))) := by
    intro z hz
    have hz0 := hx.trans hz.1
    have hzC : (z : ℂ) ≠ 0 := by exact_mod_cast hz0.ne'
    have hz1 : (1 - z : ℂ) ≠ 0 := by
      rw [show (1 - z : ℂ) = ((1 - z : ℝ) : ℂ) by push_cast; rfl]; exact_mod_cast (sub_pos.2 hz.2).ne'
    have hf : f0 (x / z) = ((2 * Real.pi : ℂ) ^ 4)⁻¹ * regPsi th.nf f x Q (Q ^ 2 * (1 - z) / z) := by
      have e : x / z * T.Pplus = x + x * (Q ^ 2 * (1 - z) / z) / Q ^ 2 := by
        rw [show T.Pplus = 1 from rfl]; field_simp; ring
      rw [hf0]
      unfold collinsTreePdf regPsi edgeDens
      rw [e]
    have hph : photonA i z ε / (i.weight z : ℂ) = photonA i 1 ε := by
      cases i <;> simp only [photonA, StructFn.weight, ofReal_one, div_one, mul_one]
      field_simp
    have hs : PartonicR.shat (Q ^ 2) z = Q ^ 2 * (1 - z) / z := rfl
    rw [disOneLoop_struck_all th ren.ct f hQ hz0 hz.2 hε0 hε1 i, hf, yInt, hs, hc, hbeta, ← hph]
    rw [show (z - 1 : ℂ) = -(1 - z) by ring]
    have hwC := weight_ne_zero i hz0
    push_cast
    field_simp
    ring
  rw [intervalIntegral.integral_of_le hx1.le, integral_Ioc_eq_integral_Ioo, setIntegral_congr_fun measurableSet_Ioo hint,
    integral_const_mul, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hx1.le,
    integral_shat hx hx1 hQ (fun K => ((K : ℝ) : ℂ) ^ (-ε) * regPsi th.nf f x Q K)
      fun K hK => by rw [regPsi_zero th.nf f hx hQ hK, mul_zero]]
  have hm : ∫ K in Ioi (0 : ℝ), ((K : ℝ) : ℂ)⁻¹ * (((K : ℝ) : ℂ) ^ (-ε) * regPsi th.nf f x Q K) =
      mellin (regPsi th.nf f x Q) (-ε) := by
    unfold mellin
    refine setIntegral_congr_fun measurableSet_Ioi fun K hK => ?_
    have hK0 : ((K : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hK)
    simp only [smul_eq_mul]
    rw [cpow_sub _ _ hK0, cpow_one]
    field_simp
  rw [hm, hc]
  have h2p : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast (by positivity : 2 * Real.pi ≠ 0)
  have hpow : hardMeasure ε = loopNorm ε * (2 * Real.pi : ℂ) ^ 4 := by
    unfold loopNorm hardMeasure
    rw [Complex.cpow_sub _ _ h2p, show (4 : ℂ) = ((4 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast]
    have h3 : (2 * Real.pi : ℂ) ^ (2 * ε) ≠ 0 := by
      rw [Complex.cpow_def_of_ne_zero h2p]; exact Complex.exp_ne_zero _
    field_simp
  have hwp : (i.weight x : ℂ) * photonA i 1 ε * (1 - ε) = regCoef i x := by
    cases i <;> simp only [photonA, StructFn.weight, regCoef, ofReal_one] <;>
      rw [show (2 - 2 * ε : ℂ) = 2 * (1 - ε) by ring] <;> field_simp
  unfold struckN struckC realNorm realPre
  rw [hpow, ← hwp]
  have hcε := hcoup ε
  have hF5 : ((Nat.factorial 5 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have hF12 : ((Nat.factorial 12 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  generalize Gamma (1 - ε) = G1
  generalize betaIntegral (2 - ε) (1 - ε) = G2
  generalize ((Real.pi : ℂ) ^ (1 - ε)) = G3
  generalize mellin (regPsi th.nf f x Q) (-ε) = M
  generalize photonA i 1 ε = p1
  generalize loopNorm ε = l0
  generalize ((Nat.factorial 5 : ℕ) : ℂ) = n5 at *
  generalize ((Nat.factorial 12 : ℕ) : ℂ) = n12 at *
  by_cases hG1 : G1 = 0
  · simp [hG1]
  field_simp
  ring

end DISFact.NonVac
