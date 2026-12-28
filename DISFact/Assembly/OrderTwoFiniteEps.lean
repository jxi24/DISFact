import DISFact.Assembly.HardKernelCoeffOne
import DISFact.Assembly.HardKernelRegionLimReal
import DISFact.Assembly.GluonTreePdf

/-!
# [P4.h15] The finite-`ε` identity at order two: kernels on the tree PDF, and the PDF counterterm

* `conv_lin_of_conv`: `conv` is linear in the coefficient function under the three integrability conditions `ConvInt`;
* `sum_conv_real_add_vertex`: on a Hölder density, the four real kernels plus the two vertices are the Born-weighted
  `ρ^{−2ε} Z¹_qq` plus `e_f²` times `hardKernel`. As [P4.h14.g22], which is for smooth densities;
* `eventually_pdfRenEps_two_fermion`: `pdfRenEps T 2` is the bare PDF plus `ρ^{−2ε} Z¹_qq` on the tree PDF.

Ledger of the whole identity: `NOTES/prep-270-h15.md`.
-/

namespace DISFact.FiniteEps

open Filter Topology MeasureTheory Set Complex _root_.DISFact.HardKernelReal _root_.DISFact.RegionLim
  _root_.DISFact.PartonicEval _root_.DISFact.CtGraphs

/-! ### Linearity of the convolution -/

/-- **[P4.h15.a.d1]** The three integrals of `conv C f x` converge. -/
def ConvInt (C : CoeffFn) (f : ℝ → ℂ) (x : ℝ) : Prop :=
  IntervalIntegrable (fun z => C.plus z * (f (x / z) / z - f x)) volume x 1 ∧
    IntervalIntegrable C.plus volume 0 x ∧
    IntervalIntegrable (fun z => C.reg z * f (x / z) / z) volume x 1

/-- **[P4.h15.a.h1]** `conv` is linear in the coefficient function. As [P4.h14.g5], for any density with `ConvInt`. -/
theorem conv_lin_of_conv {A B : CoeffFn} {f : ℝ → ℂ} {x : ℝ} (hA : ConvInt A f x) (hB : ConvInt B f x) (a b : ℂ) :
    conv ⟨a * A.delta + b * B.delta, fun z => a * A.plus z + b * B.plus z, fun z => a * A.reg z + b * B.reg z⟩ f x =
      a * conv A f x + b * conv B f x := by
  obtain ⟨a1, a2, a3⟩ := hA
  obtain ⟨b1, b2, b3⟩ := hB
  have e1 : (∫ z in x..1, (a * A.plus z + b * B.plus z) * (f (x / z) / z - f x)) =
      a * (∫ z in x..1, A.plus z * (f (x / z) / z - f x)) + b * ∫ z in x..1, B.plus z * (f (x / z) / z - f x) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add (a1.const_mul a) (b1.const_mul b)]
    exact intervalIntegral.integral_congr fun z _ => by ring
  have e2 : (∫ z in (0 : ℝ)..x, (a * A.plus z + b * B.plus z)) =
      a * (∫ z in (0 : ℝ)..x, A.plus z) + b * ∫ z in (0 : ℝ)..x, B.plus z := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add (a2.const_mul a) (b2.const_mul b)]
  have e3 : (∫ z in x..1, (a * A.reg z + b * B.reg z) * f (x / z) / z) =
      a * (∫ z in x..1, A.reg z * f (x / z) / z) + b * ∫ z in x..1, B.reg z * f (x / z) / z := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add (a3.const_mul a) (b3.const_mul b)]
    exact intervalIntegral.integral_congr fun z _ => by ring
  unfold conv
  dsimp only
  rw [e1, e2, e3]
  ring

/-- **[P4.h15.a.h2]** The sum of two coefficient functions keeps `ConvInt`. -/
theorem ConvInt.add {A B : CoeffFn} {f : ℝ → ℂ} {x : ℝ} (hA : ConvInt A f x) (hB : ConvInt B f x) :
    ConvInt ⟨A.delta + B.delta, fun z => A.plus z + B.plus z, fun z => A.reg z + B.reg z⟩ f x := by
  refine ⟨(hA.1.add hB.1).congr_uIoo fun z _ => ?_, hA.2.1.add hB.2.1, (hA.2.2.add hB.2.2).congr_uIoo fun z _ => ?_⟩
  · dsimp only; ring
  · dsimp only; ring

/-- **[P4.h15.a.h3]** `conv` of a sum. -/
theorem conv_add_of_conv {A B : CoeffFn} {f : ℝ → ℂ} {x : ℝ} (hA : ConvInt A f x) (hB : ConvInt B f x) :
    conv ⟨A.delta + B.delta, fun z => A.plus z + B.plus z, fun z => A.reg z + B.reg z⟩ f x = conv A f x + conv B f x := by
  have h := conv_lin_of_conv hA hB 1 1
  simpa only [one_mul] using h

section Holder

variable {f : ℝ → ℂ} {x α F L : ℝ} (H : HolderAt f x α F L)

include H

/-- **[P4.h15.a.h4]** The subtracted plus part of a kernel of polynomial type is integrable against a Hölder density. -/
theorem plus_integrable {ε : ℂ} (hε : ‖ε‖ < α) {g : ℝ → ℂ} (hg : IsPoly ε g) :
    IntervalIntegrable (fun z : ℝ => g z * (f (x / z) / z - f x)) volume x 1 := by
  obtain ⟨k0, k1, k2, hk⟩ := hg
  refine (((H.intervalIntegrable (p := 1) (by simp) hε).const_mul k0).add
    (((H.intervalIntegrable (p := 2) (by norm_num) hε).const_mul k1).add
      ((H.intervalIntegrable (p := 3) (by norm_num) hε).const_mul k2))).congr_uIoo fun z hz => ?_
  rw [uIoo_of_le H.mem.2.le] at hz
  dsimp only
  rw [hk z ⟨H.mem.1.trans hz.1, hz.2⟩]
  ring

/-- **[P4.h15.a.h5]** A kernel of polynomial type is integrable away from `z = 1`. -/
theorem plus_low {ε : ℂ} (hε : ‖ε‖ < 1) {g : ℝ → ℂ} (hg : IsPoly ε g) : IntervalIntegrable g volume 0 x := by
  obtain ⟨k0, k1, k2, hk⟩ := hg
  have hi : ∀ p : ℂ, 1 ≤ p.re → IntervalIntegrable (prof p ε) volume 0 x := fun p hp =>
    DR.betaGen_intervalIntegrable_left (by
      have h2 := abs_lt.1 ((abs_re_le_norm ε).trans_lt hε)
      simp [DR.affExp]; linarith [h2.1]) H.mem.1.le H.mem.2
  refine (((hi 1 (by simp)).const_mul k0).add
    (((hi 2 (by norm_num)).const_mul k1).add ((hi 3 (by norm_num)).const_mul k2))).congr_uIoo fun z hz => ?_
  rw [uIoo_of_le H.mem.1.le] at hz
  exact (hk z ⟨hz.1, hz.2.trans H.mem.2⟩).symm

/-- **[P4.h15.a.h6]** `ConvInt` for a kernel of polynomial type with a regular part that is integrable on `(0, 1)`. -/
theorem convInt_of_poly {ε : ℂ} (hε : ‖ε‖ < α) {C : CoeffFn} (hp : IsPoly ε C.plus)
    (hr : IntervalIntegrable C.reg volume 0 1) : ConvInt C f x := by
  refine ⟨plus_integrable H hε hp, plus_low H (hε.trans_le H.le_one) hp, ?_⟩
  have hR : (⟨0, 0, C.reg⟩ : CoeffFn).Regular := by
    refine ⟨fun _ _ => integrableOn_zero, by simp, fun δ hδ => ?_⟩
    rw [integrableOn_Icc_iff_integrableOn_Ioc]
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1 hr).mono_set (Ioc_subset_Ioc_left hδ.1.le)
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le H.mem.2.le).2 (hR.integrableOn_reg_mul H.mem H.cont H.bdd)

end Holder

/-- **[P4.h15.a.h7]** `Z¹_qq` [H.P2] has polynomial type at `ε = 0`. -/
theorem isPoly_expectedZ1qq (ε : ℂ) : IsPoly 0 (FR.expectedZ1qq ε).plus := by
  refine ⟨-msbarFactor ε / ε * (2 * FR.CF), 0, -msbarFactor ε / ε * (2 * FR.CF), fun z hz => ?_⟩
  have h := poly_eq hz 0 (-msbarFactor ε / ε * (2 * FR.CF)) 0 (-msbarFactor ε / ε * (2 * FR.CF))
  rw [h]
  simp only [FR.expectedZ1qq, FR.P0qq, neg_zero, cpow_zero, div_one, one_mul, zero_mul, add_zero]
  ring

/-! ### The kernels -/

section Kernel

variable (i : StructFn) (th : QCDTheory) (ct : CounterTerms th.nf) (g : Fin th.nf) {Q μ : ℝ} (hQ : 0 < Q) (hμ : 0 < μ)
  {ε : ℂ} (h0 : ε ≠ 0) {f : ℝ → ℂ} {x α F L : ℝ} (H : HolderAt f x α F L) (hε : ‖ε‖ < α)

include hQ hμ h0 H hε

/-- **[P4.h15.a1] The four real kernels on a Hölder density:** `5! 12!` times the sum of the convolutions is `e_f²` times one
convolution, with the plus part of [P4.h14.g18]. -/
theorem sum_conv_real (μf : ℝ) :
    ((Nat.factorial 5 : ℂ) * (Nat.factorial 12 : ℂ)) *
      (conv (disOneLoop th radialDimReg ct (.quark g) (ladderG g) i Q μ ε) f x +
        conv (disOneLoop th radialDimReg ct (.quark g) (outerLeftG g) i Q μ ε) f x +
        conv (disOneLoop th radialDimReg ct (.quark g) (outerRightG g) i Q μ ε) f x +
        conv (disOneLoop th radialDimReg ct (.quark g) (struckG g) i Q μ ε) f x) =
    (th.charge g : ℂ) ^ 2 * conv ⟨bornFactor i * PartonicR.realC2Delta μ (Q ^ 2) ε +
        ∫ z in (0 : ℝ)..1, (HardKernel.hardKernel i μ μf (Q ^ 2) ε).reg z,
      fun z => bornFactor i * PartonicR.realC2 μ (Q ^ 2) ε z + (HardKernel.hardKernel i μ μf (Q ^ 2) ε).reg z, 0⟩ f x := by
  have h1 : ‖ε‖ < 1 := hε.trans_le H.le_one
  obtain ⟨r1, r2, r3, r4⟩ := parts_real_all i th ct g (μ := μ) hQ h0 h1
  dsimp only at r1 r2 r3 r4
  obtain ⟨P1, P2, P3, P4⟩ := isPoly_real_all th ct g μ hQ h0 h1 i
  have hs := fun z hz => sum_plus_real i th ct g hQ hμ h0 h1 μf (z := z) hz
  have hF : ((Nat.factorial 5 : ℂ) * (Nat.factorial 12 : ℂ)) ≠ 0 :=
    mul_ne_zero (by exact_mod_cast Nat.factorial_ne_zero 5) (by exact_mod_cast Nat.factorial_ne_zero 12)
  generalize disOneLoop th radialDimReg ct (.quark g) (ladderG g) i Q μ ε = C1 at *
  generalize disOneLoop th radialDimReg ct (.quark g) (outerLeftG g) i Q μ ε = C2 at *
  generalize disOneLoop th radialDimReg ct (.quark g) (outerRightG g) i Q μ ε = C3 at *
  generalize disOneLoop th radialDimReg ct (.quark g) (struckG g) i Q μ ε = C4 at *
  have hz : ∀ {C : CoeffFn}, C.reg = 0 → IntervalIntegrable C.reg volume 0 1 := fun h => by
    rw [h]; exact intervalIntegrable_const (c := (0 : ℂ))
  have c1 := convInt_of_poly H hε P1 (hz r1.2)
  have c2 := convInt_of_poly H hε P2 (hz r2.2)
  have c3 := convInt_of_poly H hε P3 (hz r3.2)
  have c4 := convInt_of_poly H hε P4 (hz r4.2)
  obtain ⟨D1⟩ := P1.data h1
  obtain ⟨D2⟩ := P2.data h1
  obtain ⟨D3⟩ := P3.data h1
  obtain ⟨D4⟩ := P4.data h1
  obtain ⟨⟨DL⟩, iL⟩ := hardKernel_reg_data i (μf := μf) hμ (pow_pos hQ 2) h1
  have DR0 : DR.EndpointData (PartonicR.realC2 μ (Q ^ 2) ε) 1 := PartonicR.realC2Data (pow_pos hQ 2) h0 h1
  rw [← conv_add_of_conv c1 c2, ← conv_add_of_conv (c1.add c2) c3, ← conv_add_of_conv ((c1.add c2).add c3) c4,
    ← conv_smul_coeff, ← conv_smul_coeff]
  refine conv_congr_Ioo H.mem ?_ (fun z hz' => ?_) fun z _ => ?_
  · dsimp only
    rw [r1.1, r2.1, r3.1, r4.1, ← DR.endpointRegAny_add D1 D2, ← DR.endpointRegAny_add (D1.add D2) D3,
      ← DR.endpointRegAny_add ((D1.add D2).add D3) D4, DR.endpointRegAny_congr hs,
      DR.endpointRegAny_smul ((DR0.smul (bornFactor i)).add DL), DR.endpointRegAny_add (DR0.smul (bornFactor i)) DL,
      DR.endpointRegAny_smul DR0, DR.endpointRegAny_eq DL,
      DR.endpointReg_eq_integral DL ⟨by norm_num, by norm_num⟩ iL, ← mul_assoc, ← mul_assoc, mul_one_div_cancel hF, one_mul]
    rfl
  · dsimp only
    rw [hs z hz', ← mul_assoc, ← mul_assoc, mul_one_div_cancel hF, one_mul]
  · dsimp only
    rw [r1.2, r2.2, r3.2, r4.2]
    simp

/-- **[P4.h15.a] The order-two kernels on a Hölder density:** the four real kernels summed over the `5! 12!` labellings, plus both
vertices, are the Born-weighted `ρ^{−2ε} Z¹_qq` plus `e_f²` times the hard kernel [P4.h14.e7]. As [P4.h14.g22], without
the counterterms, and for `‖ε‖ < α`. -/
theorem sum_conv_real_add_vertex (μf : ℝ) :
    ((Nat.factorial 5 : ℂ) * (Nat.factorial 12 : ℂ)) *
      (conv (disOneLoop th radialDimReg ct (.quark g) (ladderG g) i Q μ ε) f x +
        conv (disOneLoop th radialDimReg ct (.quark g) (outerLeftG g) i Q μ ε) f x +
        conv (disOneLoop th radialDimReg ct (.quark g) (outerRightG g) i Q μ ε) f x +
        conv (disOneLoop th radialDimReg ct (.quark g) (struckG g) i Q μ ε) f x) +
      (th.charge g : ℂ) ^ 2 * bornFactor i * (2 * PartonicV.vertexFormFactor radialDimReg μ (Q ^ 2) ε) * f x =
    (th.charge g : ℂ) ^ 2 * bornFactor i * (((μf / μ : ℝ) : ℂ) ^ (-2 * ε) * conv (FR.expectedZ1qq ε) f x) +
      (th.charge g : ℂ) ^ 2 * conv (HardKernel.hardKernel i μ μf (Q ^ 2) ε) f x := by
  have h1 : ‖ε‖ < 1 := hε.trans_le H.le_one
  have hx := H.mem
  rw [sum_conv_real i th ct g hQ hμ h0 H hε μf]
  obtain ⟨-, iL⟩ := hardKernel_reg_data i (μf := μf) hμ (pow_pos hQ 2) h1
  set r : ℝ → ℂ := (HardKernel.hardKernel i μ μf (Q ^ 2) ε).reg with hr
  set d : ℂ := bornFactor i * (PartonicR.realC2Delta μ (Q ^ 2) ε +
    2 * PartonicV.vertexFormFactor radialDimReg μ (Q ^ 2) ε) with hd
  let A : CoeffFn := ⟨bornFactor i * PartonicR.realC2Delta μ (Q ^ 2) ε + ∫ z in (0 : ℝ)..1, r z,
    fun z => bornFactor i * PartonicR.realC2 μ (Q ^ 2) ε z + r z, 0⟩
  let B : CoeffFn := ⟨d, fun z => bornFactor i * PartonicR.realC2 μ (Q ^ 2) ε z, r⟩
  have hPB : IsPoly ε B.plus := by
    obtain ⟨k0, k1, k2, hk⟩ := (polyFamily_realC2Coeff hμ (pow_pos hQ 2)).poly ε h0 h1
    refine ⟨bornFactor i * k0, bornFactor i * k1, bornFactor i * k2, fun z hz => ?_⟩
    change bornFactor i * PartonicR.realC2 μ (Q ^ 2) ε z = _
    rw [show PartonicR.realC2 μ (Q ^ 2) ε z = _ from hk z hz]
    ring
  have cB : ConvInt B f x := convInt_of_poly H hε hPB iL
  have cZ : ConvInt (FR.expectedZ1qq ε) f x := by
    refine convInt_of_poly H (ε := 0) (by simpa using H.pos) (isPoly_expectedZ1qq ε) ?_
    have h : (FR.expectedZ1qq ε).reg = fun _ => 0 := by
      funext z; simp [FR.expectedZ1qq, FR.P0qq]
    rw [h]; exact intervalIntegrable_const
  have i0 : IntervalIntegrable r volume 0 x := iL.mono_set (by
    rw [uIcc_of_le hx.1.le, uIcc_of_le zero_le_one]; exact Icc_subset_Icc_right hx.2.le)
  have i1 : IntervalIntegrable r volume x 1 := iL.mono_set (by
    rw [uIcc_of_le hx.2.le, uIcc_of_le zero_le_one]; exact Icc_subset_Icc_left hx.1.le)
  have hAB : conv A f x + bornFactor i * (2 * PartonicV.vertexFormFactor radialDimReg μ (Q ^ 2) ε) * f x = conv B f x := by
    have h := conv_sub_conv_eq (C := A) (C' := B) (f := f) hx (Eventually.of_forall fun z _ => add_zero _) cB.1
      (intervalIntegrable_const (c := (0 : ℂ))) i1
      ((intervalIntegrable_const (c := (0 : ℂ))).congr_uIoo fun z _ => by simp [A]) cB.2.2
    have e1 : (∫ z in (0 : ℝ)..x, A.plus z) = (∫ z in (0 : ℝ)..x, B.plus z) + ∫ z in (0 : ℝ)..x, r z :=
      intervalIntegral.integral_add cB.2.1 i0
    have e2 : (∫ z in x..1, A.reg z) = 0 := by simp [A]
    have e3 : (∫ z in (0 : ℝ)..x, r z) + (∫ z in x..1, r z) = ∫ z in (0 : ℝ)..1, r z :=
      intervalIntegral.integral_add_adjacent_intervals i0 i1
    have e4 : A.delta - B.delta = (∫ z in (0 : ℝ)..1, r z) -
        bornFactor i * (2 * PartonicV.vertexFormFactor radialDimReg μ (Q ^ 2) ε) := by
      change (bornFactor i * PartonicR.realC2Delta μ (Q ^ 2) ε + ∫ z in (0 : ℝ)..1, r z) - d = _
      rw [hd]; ring
    have e5 : (∫ z in x..1, B.reg z) = ∫ z in x..1, r z := rfl
    rw [e1, e2, e4, e5, ← e3] at h
    linear_combination h
  have hK : conv (HardKernel.hardKernel i μ μf (Q ^ 2) ε) f x = 1 * conv B f x +
      (-(bornFactor i * ((μf / μ : ℝ) : ℂ) ^ (-2 * ε))) * conv (FR.expectedZ1qq ε) f x := by
    rw [← conv_lin_of_conv cB cZ]
    have hz : ∀ z, (FR.expectedZ1qq ε).reg z = 0 := fun z => by simp [FR.expectedZ1qq, FR.P0qq]
    refine conv_congr_Ioo hx ?_ (fun z _ => ?_) fun z _ => ?_
    · change _ = 1 * d + _
      rw [hd]
      cases i <;> simp only [HardKernel.hardKernel, HardKernel.quarkKernel, bornFactor, ite_true, reduceCtorEq, ite_false]
        <;> ring
    · change _ = 1 * (bornFactor i * PartonicR.realC2 μ (Q ^ 2) ε z) + _
      cases i <;> simp only [HardKernel.hardKernel, HardKernel.quarkKernel, bornFactor, ite_true, reduceCtorEq, ite_false]
        <;> ring
    · change r z = 1 * r z + _
      rw [hz]; ring
  change (th.charge g : ℂ) ^ 2 * conv A f x + _ = _
  rw [hK, ← hAB]
  ring

end Kernel

/-! ### The tree PDF and the PDF counterterm -/

section Pdf

variable {th : QCDTheory}

/-- **[P4.h15.z.h1]** The bare tree PDFs of all flavours and both flows are Hölder at every `x ∈ (0, 1)`, with one exponent, for every
`ε`: [P4.h13.reg.d13] for `pdfBare`. -/
theorem exists_pdfBare_holderAt {D : DimReg} (ren : MSbarScheme th D) (T : TargetSubgraph th.nf) (hT : T.CollinearScaling) :
    ∃ α : ℝ, 0 < α ∧ ∀ (anti : Bool) (f : Fin th.nf) (μr : ℝ) (ε : ℂ) (x : ℝ), x ∈ Ioo (0 : ℝ) 1 →
      ∃ F L : ℝ, HolderAt (ren.pdfBare T 0 (HardKernel.fermion anti f) μr ε) x α F L := by
  obtain ⟨α, hα, -, h⟩ := exists_treePdf_holderAt' T hT
  refine ⟨α, hα, fun anti f μr ε x hx => ?_⟩
  cases anti
  · rw [show ren.pdfBare T 0 (HardKernel.fermion false f) μr ε = collinsTreePdf T (T.treeQuarkDensity f) from
      funext fun ξ => (pdfBare_zero_eq_collins ren T f μr ξ ε).1]
    exact (h f x hx).1
  · rw [show ren.pdfBare T 0 (HardKernel.fermion true f) μr ε = collinsTreePdf T (T.treeAntiquarkDensity f) from
      funext fun ξ => (pdfBare_zero_eq_collins ren T f μr ξ ε).2]
    exact (h f x hx).2

/-- **[P4.h15.z] The order-two regulated PDF of a quark or antiquark:** near `ε = 0` it is the bare PDF plus `ρ^{−2ε} Z¹_qq` [H.P2] on
the bare tree PDF of the same parton, for all flavours, both flows, all targets and all `x` with one neighbourhood. -/
theorem eventually_pdfRenEps_two_fermion {D : DimReg} (ren : MSbarScheme th D) (hren : ren.Valid) :
    ∀ᶠ ε in 𝓝[≠] (0 : ℂ), ∀ (T : TargetSubgraph th.nf) (anti : Bool) (f : Fin th.nf) (μf μr x : ℝ),
      ren.pdfRenEps T 2 (HardKernel.fermion anti f) μf μr ε x = ren.pdfBare T 2 (HardKernel.fermion anti f) μr ε x +
        ((μf / μr : ℝ) : ℂ) ^ (-2 * ε) * conv (FR.expectedZ1qq ε) (ren.pdfBare T 0 (HardKernel.fermion anti f) μr ε) x := by
  have hZ : ∀ᶠ ε in 𝓝[≠] (0 : ℂ), ∀ a b : Parton th.nf, a ≠ .gluon → b ≠ .gluon →
      ren.Z 1 a b ε = if a = b then FR.expectedZ1qq ε else 0 :=
    Filter.eventually_all.2 fun a => Filter.eventually_all.2 fun b => by
      by_cases ha : a = .gluon
      · exact Eventually.of_forall fun ε h => absurd ha h
      by_cases hb : b = .gluon
      · exact Eventually.of_forall fun ε _ h => absurd hb h
      exact (hren.Z_one a b ha hb).mono fun ε h _ _ => h
  filter_upwards [hZ] with ε hε T anti f μf μr x
  have hag : HardKernel.fermion anti f ≠ .gluon := by cases anti <;> simp [HardKernel.fermion]
  rw [pdfRenEps_two_eq_bare_add_ct ren hren]
  refine congrArg _ ((Finset.sum_eq_single (HardKernel.fermion anti f) (fun b _ hb => ?_)
    fun h => absurd (Finset.mem_univ _) h).trans ?_)
  · by_cases hg : b = .gluon
    · rw [hg, show ren.pdfBare T 0 .gluon μr ε = fun _ => 0 from funext fun ξ => ren.pdfBare_zero_gluon T μr ε ξ]
      simp [conv]
    · rw [hε _ b hag hg, ite_eq_right (Ne.symm hb), conv_zero, mul_zero]
  · rw [hε _ _ hag hag, ite_eq_left rfl]

/-- **[P4.h15.b] Born-weighted sums over partons** are sums over flavours and flows: the gluon has no Born graph. -/
theorem sum_disTree_mul (i : StructFn) (G : Parton th.nf → ℂ) :
    ∑ a, (∑ Γ ∈ disGraphs th.nf 0, (PartonicEval.disTree th a Γ i).delta) * G a =
      ∑ p : Fin th.nf × Bool, (th.charge p.1 : ℂ) ^ 2 * bornFactor i * G (HardKernel.fermion p.2 p.1) := by
  symm
  refine Fintype.sum_of_injective (fun p : Fin th.nf × Bool => HardKernel.fermion p.2 p.1) ?_ _ _ (fun a ha => ?_) fun p => ?_
  · rintro ⟨f, a⟩ ⟨f', a'⟩ h
    cases a <;> cases a' <;> simp_all [HardKernel.fermion]
  · have hg : a = .gluon := by
      cases a with
      | gluon => rfl
      | quark f => exact absurd ⟨(f, false), rfl⟩ ha
      | antiquark f => exact absurd ⟨(f, true), rfl⟩ ha
    have h0 : (∑ Γ ∈ disGraphs th.nf 0, (PartonicEval.disTree th a Γ i).delta) = 0 := by
      rw [sum_disTree_eq_sum_bornLabellings, hg]
      exact Finset.sum_empty
    rw [h0, zero_mul]
  · rw [HardKernel.sum_disTree_fermion]

end Pdf

end DISFact.FiniteEps
