import DISFact.Assembly.GenericVertexVirtBound
import DISFact.Assembly.NonVacuityVertexBoundVirtEnd

/-!
# [P5.G.v] The vertex virtual cut minus its region terms for a general density: integrals, definition, `EpsSmall`

`vtxDVG` is [P5.V.1.X9.d12] with a general density `G`: the exact cut is `virtPol G`, the region terms are built from
`f⁰(x) = ∫ dk⁻ d²k_T G(x, k⁻, k_T)` and `∫ dk⁻ d²k_T G(x, k⁻, k_T) (k_T² - 2 x k⁻)^{-ε}`. For the example density it is `vtxDV`.
-/

namespace DISFact.NonVac

open Complex Set MeasureTheory Filter Topology _root_.DISFact.GE _root_.DISFact.CtGraphs _root_.DISFact.RegionReal
  _root_.DISFact.HardKernelReal _root_.DISFact.PartonicEval _root_.DISFact.OrderTwo NonVacuityPdf _root_.DISFact.CatEarsResidue

set_option maxHeartbeats 3200000

variable {G : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → ℂ} {α M β : ℝ}

/-! ### Integrals over the target leg -/

/-- **[P5.G.v.28]** The kernel is measurable in `(K⁺, K⁻)`. -/
theorem measurable_vP {c : ℝ → ℝ → Fin 3 → Fin 3 → ℂ} {n : ℝ → ℂ} {w : ℝ → ℝ → ℂ × ℂ} (X q : ℝ) (ε : ℂ)
    (hc : ∀ i j, Continuous fun v : ℝ × ℝ => c v.1 v.2 i j) (hn : Continuous n)
    (hw : Continuous fun v : ℝ × ℝ => w v.1 v.2) : Measurable fun v : ℝ × ℝ => vP (c v.1 v.2) (n v.1) (w v.1 v.2) X q ε v.1 v.2 := by
  have h := measurable_vE (c := fun _ => c) (n := fun _ => n) (w := fun _ => w) X q ε hc hn hw
  have j := fun k => (measurable_vJ (2 * X * q) k ε).comp
    (by fun_prop : Measurable fun v : ℝ × ℝ => 2 * v.1 * v.2 - 2 * (X + v.1) * (v.2 - q))
  have c1 := fun i k => (hc i k).measurable
  have c2 : Measurable fun v : ℝ × ℝ => n v.1 := (hn.comp continuous_fst).measurable
  have c3 : Measurable fun v : ℝ × ℝ => (w v.1 v.2).1 := (continuous_fst.comp hw).measurable
  have c4 : Measurable fun v : ℝ × ℝ => (w v.1 v.2).2 := (continuous_snd.comp hw).measurable
  have T : Measurable fun v : ℝ × ℝ => ((2 * v.1 * v.2 : ℝ) : ℂ) := by fun_prop
  have k : Measurable fun v : ℝ × ℝ => ((2 * v.1 * v.2 - 2 * (X + v.1) * (v.2 - q) : ℝ) : ℂ) := by fun_prop
  have d : Measurable fun v : ℝ × ℝ => (2 * (v.2 : ℂ) * ((X : ℂ) + v.1) ^ 2 * ε) := by fun_prop
  unfold vP vW
  simp only [Fin.sum_univ_three]
  have t := fun i : Fin 3 => (((c1 0 i).const_mul (-(1 - 2 * ε))).add (((c1 1 i).add ((c1 2 i).div_const 2)).const_mul ε)).mul (j i)
  exact ((((((t 0).add (t 1)).add (t 2)).add (((T.div_const 4).mul c2).mul (((j 1).const_mul _).add (k.mul ((j 0).sub (j 1)))))).sub
    (((c3.add (c4.div_const 2)).div_const 2).mul_const _))).div d

/-- **[P5.G.v.29]** The exact integrand and the region integrand are measurable. -/
theorem measurable_gE (hG : GenDens G α M) {c : ℝ → ℝ → Fin 3 → Fin 3 → ℂ} {n : ℝ → ℂ} {w : ℝ → ℝ → ℂ × ℂ} (x X q : ℝ) (ε : ℂ)
    (hc : ∀ i j, Continuous fun v : ℝ × ℝ => c v.1 v.2 i j) (hn : Continuous n)
    (hw : Continuous fun v : ℝ × ℝ => w v.1 v.2) : Measurable (gE G c n w X q ε) ∧ Measurable (gR G x X q ε) := by
  have a1 : Measurable fun z : LF.Momentum => ‖z.2‖ ^ 2 / (2 * (z.1 + q)) := by fun_prop
  have a3 : Measurable fun z : LF.Momentum => z.1 + q := by fun_prop
  constructor
  · have m1 : Measurable fun z : LF.Momentum => G (X + ‖z.2‖ ^ 2 / (2 * (z.1 + q))) z.1 z.2 :=
      hG.meas.comp (g := fun p : ℝ × ℝ × EuclideanSpace ℝ (Fin 2) => G p.1 p.2.1 p.2.2)
        (f := fun z : LF.Momentum => (X + ‖z.2‖ ^ 2 / (2 * (z.1 + q)), z.1, z.2)) ((a1.const_add X).prodMk (measurable_fst.prodMk measurable_snd))
    have m2 : Measurable fun z : LF.Momentum => vP (c (‖z.2‖ ^ 2 / (2 * (z.1 + q))) (z.1 + q)) (n (‖z.2‖ ^ 2 / (2 * (z.1 + q))))
        (w (‖z.2‖ ^ 2 / (2 * (z.1 + q))) (z.1 + q)) X q ε (‖z.2‖ ^ 2 / (2 * (z.1 + q))) (z.1 + q) :=
      (measurable_vP X q ε hc hn hw).comp (g := fun v : ℝ × ℝ => vP (c v.1 v.2) (n v.1) (w v.1 v.2) X q ε v.1 v.2)
        (f := fun z : LF.Momentum => (‖z.2‖ ^ 2 / (2 * (z.1 + q)), z.1 + q)) (a1.prodMk a3)
    have m3 : MeasurableSet {z : LF.Momentum | 0 < z.1 + q} := measurableSet_lt measurable_const a3
    exact Measurable.ite m3 (m1.mul m2) measurable_const
  · have m1 : Measurable fun z : LF.Momentum => G x z.1 z.2 :=
      hG.meas.comp (g := fun p : ℝ × ℝ × EuclideanSpace ℝ (Fin 2) => G p.1 p.2.1 p.2.2)
        (f := fun z : LF.Momentum => (x, z.1, z.2)) (measurable_const.prodMk (measurable_fst.prodMk measurable_snd))
    have m2 : Measurable fun z : LF.Momentum => gM X q ε (‖z.2‖ ^ 2 - 2 * x * z.1) := by
      have : Measurable fun z : LF.Momentum => ((‖z.2‖ ^ 2 - 2 * x * z.1 : ℝ) : ℂ) := by fun_prop
      unfold gM
      exact ((this.pow_const (-ε)).const_mul _).sub_const _
    exact m1.mul m2

/-- **[P5.G.v.30] The falloff in `Q` of the virtual cut for a general density.** The exact cut (metric mode) minus its two regions is
`O((q⁻)^{-β/4})` for `δ ≤ |ε| ≤ β/16`, with `β` the Hölder exponent of H3. Used of the density: decay of H3 up to `k⁺ = P⁺`, `k² ≤ 0`,
`holder` of H3 inside the support. -/
theorem cut_sub_regions (hG : GenDens G α M) (hs : GenShift G β) {d δ x : ℝ} (hd : 0 < d) (hdx : 2 * d ≤ x) (hdx1 : x ≤ 1 - 2 * d) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (X q : ℝ) (ε : ℂ), d ≤ X → X ≤ x → |X - x| ≤ 1 / (d * q) → 1 ≤ q → δ ≤ ‖ε‖ → ‖ε‖ ≤ β / 16 →
      Integrable (gE G (fun K h => vcA ε X q K h) (fun _ => vnA ε X) (fun K h => vwA ε X q K h) X q ε) ∧ Integrable (gR G x X q ε) ∧
      ‖(∫ z, gE G (fun K h => vcA ε X q K h) (fun _ => vnA ε X) (fun K h => vwA ε X q K h) X q ε z) - ∫ z, gR G x X q ε z‖ ≤
        C * q ^ (-(β / 4)) ∧ ‖∫ z, gR G x X q ε z‖ ≤ C * q ^ (β / 16) := by
  have b0 := hs.1
  have b1 := hs.2.1
  obtain ⟨E, E0, hE⟩ := gB_integral hd
  obtain ⟨C1, p1, h1⟩ := point_bound hG hs hd hdx hdx1 hδ
  obtain ⟨C3, p3, h3⟩ := gR_crude hG hs (x := x) hd (by linarith) (by linarith) hδ
  refine ⟨E * (2 * C1) + E * C3, by positivity, fun X q ε a1 a2 a3 a4 a5 a6 => ?_⟩
  have hq : 0 < q := by linarith
  obtain ⟨ccA, cwA, -, -, -⟩ := vcoef_cont 0 0 X q ε
  obtain ⟨mE, mR⟩ := measurable_gE hG x X q ε ccA (continuous_const (y := vnA ε X)) cwA
  have Y0 : 0 ≤ q ^ (-(β / 4)) := by positivity
  have R0 : 0 ≤ q ^ (β / 16) := by positivity
  obtain ⟨iD, jD⟩ := hE x X q (C1 * q ^ (-(β / 4))) (C1 * q ^ (-(β / 4) - 2)) (fun z => gE G (fun K h => vcA ε X q K h) (fun _ => vnA ε X)
    (fun K h => vwA ε X q K h) X q ε z - gR G x X q ε z) (by linarith) a1 hq (by positivity) (by positivity) (mE.sub mR)
    (h1 X q ε a1 a2 a3 a4 a5 a6)
  obtain ⟨iR, jR⟩ := hE x X q (C3 * q ^ (β / 16)) 0 (gR G x X q ε) (by linarith) a1 hq (by positivity) le_rfl mR (fun z => by
    refine (h3 X q (β / 16) ε a1 (by linarith) a4 a5 a6 (by linarith) z).trans ?_
    rw [zero_mul, add_zero]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have nW := gWeights_nonneg.2.2.1 z
    have hU := (gWeights_nonneg.1 (gKz X q z)).1
    have hU' := (gWeights_nonneg.1 (‖z.2‖ ^ 2 - 2 * x * z.1)).1
    have t : 0 ≤ gW z * gU (‖z.2‖ ^ 2 - 2 * x * z.1) := mul_nonneg nW (by linarith)
    have t' : 0 ≤ if 0 < z.1 + q then gW z * gU (gKz X q z) else 0 := by
      split_ifs
      · exact mul_nonneg nW (by linarith)
      · exact le_rfl
    have := mul_le_mul_of_nonneg_right (gS_pows z).2.2.1 t
    unfold gB; linarith)
  have iE : Integrable (gE G (fun K h => vcA ε X q K h) (fun _ => vnA ε X) (fun K h => vwA ε X q K h) X q ε) :=
    (iD.add iR).congr (Eventually.of_forall fun z => sub_add_cancel _ _)
  refine ⟨iE, iR, ?_, ?_⟩
  · rw [← integral_sub iE iR]
    refine jD.trans ?_
    have : q ^ (-(β / 4) - 2) * q ^ 2 = q ^ (-(β / 4)) := by
      rw [← Real.rpow_natCast q 2, ← Real.rpow_add hq]; norm_num
    calc _ = E * (C1 * q ^ (-(β / 4)) + C1 * (q ^ (-(β / 4) - 2) * q ^ 2)) := by ring
      _ = E * (2 * C1) * q ^ (-(β / 4)) := by rw [this]; ring
      _ ≤ _ := by gcongr; linarith [show 0 ≤ E * C3 by positivity]
  · refine jR.trans ?_
    calc _ = E * C3 * q ^ (β / 16) := by ring
      _ ≤ _ := by gcongr; linarith [show 0 ≤ E * (2 * C1) by positivity]

/-- **[P5.G.v.31] The crude bound of one photon mode,** integrated: at most the small power `(q⁻)^{1/16}`. -/
theorem cut_crude (hG : GenDens G α M) (hs : GenShift G β) {d δ C0 : ℝ} (hd : 0 < d) (hd1 : d ≤ 1) (hδ : 0 < δ) (hC : 0 ≤ C0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (X q : ℝ) (ε : ℂ) (c : ℝ → ℝ → Fin 3 → Fin 3 → ℂ) (n : ℝ → ℂ) (w : ℝ → ℝ → ℂ × ℂ), d ≤ X → 1 ≤ q → δ ≤ ‖ε‖ →
      ‖ε‖ ≤ 1 / 16 → (∀ K h, 0 ≤ K → K ≤ 1 → 0 ≤ h → h ≤ 1 / d * q → VBd C0 q (c K h) (n K) (w K h)) →
      (∀ i j, Continuous fun v : ℝ × ℝ => c v.1 v.2 i j) → Continuous n → (Continuous fun v : ℝ × ℝ => w v.1 v.2) →
        Integrable (gE G c n w X q ε) ∧ ‖∫ z, gE G c n w X q ε z‖ ≤ C * q ^ (1 / 16 : ℝ) := by
  obtain ⟨E, E0, hE⟩ := gB_integral hd
  obtain ⟨C1, p1, h1⟩ := gE_crude hG hs hd hd1 hδ hC
  refine ⟨E * (2 * C1), by positivity, fun X q ε c n w a1 a2 a3 a4 hB hc hn hw => ?_⟩
  have hq : 0 < q := by linarith
  have mE := (measurable_gE hG X X q ε hc hn hw).1
  obtain ⟨iE, jE⟩ := hE X X q (C1 * q ^ (1 / 16 : ℝ)) (C1 * q ^ (1 / 16 : ℝ) * q ^ (-3 : ℝ)) (gE G c n w X q ε) a1 a1 hq (by positivity)
    (by positivity) mE (fun z => by
    refine (h1 X q ε c n w a1 a2 a3 a4 hB z).trans ?_
    rw [mul_add, ← mul_assoc _ (q ^ (-3 : ℝ))]
    refine add_le_add (mul_le_mul_of_nonneg_left ?_ (by positivity)) le_rfl
    have nW := gWeights_nonneg.2.2.1 z
    have hU := (gWeights_nonneg.1 (gKz X q z)).1
    have hU' := (gWeights_nonneg.1 (‖z.2‖ ^ 2 - 2 * X * z.1)).1
    have t : 0 ≤ gW z * gU (‖z.2‖ ^ 2 - 2 * X * z.1) := mul_nonneg nW (by linarith)
    have t' : 0 ≤ if 0 < z.1 + q then gW z * gU (gKz X q z) else 0 := by
      split_ifs
      · exact mul_nonneg nW (by linarith)
      · exact le_rfl
    have := mul_le_mul_of_nonneg_right (gS_pows z).2.2.1 t'
    unfold gB; linarith)
  refine ⟨iE, jE.trans ?_⟩
  have : q ^ (-3 : ℝ) * q ^ 2 ≤ 1 := by
    rw [← Real.rpow_natCast q 2, ← Real.rpow_add hq]
    exact Real.rpow_le_one_of_one_le_of_nonpos a2 (by norm_num)
  calc _ = E * (C1 * q ^ (1 / 16 : ℝ)) * (1 + q ^ (-3 : ℝ) * q ^ 2) := by ring
    _ ≤ E * (C1 * q ^ (1 / 16 : ℝ)) * (1 + 1) := by gcongr
    _ = _ := by ring

/-- **[P5.G.v.32] The target integral in the variables `(k⁻, k_T)`** for a general density. -/
theorem target_rep_gen (G : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → ℂ) {c : ℂ → ℝ → ℝ → Fin 3 → Fin 3 → ℂ} {n : ℂ → ℝ → ℂ}
    {w : ℂ → ℝ → ℝ → ℂ × ℂ} (X q : ℝ) (ε : ℂ)
    (im : Integrable fun m : LF.Momentum => vDens G X q m * vE c n w X q ε (m.1 - X) (‖m.2‖ ^ 2 / (2 * (m.1 - X))))
    (iz : Integrable (gE G (c ε) (n ε) (w ε) X q ε)) :
    ∫ m : LF.Momentum, vDens G X q m * vE c n w X q ε (m.1 - X) (‖m.2‖ ^ 2 / (2 * (m.1 - X))) = ∫ z, gE G (c ε) (n ε) (w ε) X q ε z := by
  rw [Measure.volume_eq_prod] at im iz ⊢
  rw [integral_prod_symm _ im, integral_prod_symm _ iz]
  have h0 : ∀ᵐ v : EuclideanSpace ℝ (Fin 2), v ≠ 0 := compl_mem_ae_iff.2 (measure_singleton 0)
  refine integral_congr_ae (h0.mono fun v hv => ?_)
  obtain ⟨s, hs⟩ : ∃ s, s = ‖v‖ ^ 2 / 2 := ⟨_, rfl⟩
  have hs0 : 0 < s := by have := norm_pos_iff.2 hv; rw [hs]; positivity
  have hT : ‖v‖ ^ 2 = 2 * s := by rw [hs]; ring
  obtain ⟨F, hF⟩ : ∃ F : ℝ → ℂ, F = fun K => G (X + K) (s / K - q) v * vE c n w X q ε K (s / K) := ⟨_, rfl⟩
  have e1 : ∫ p : ℝ, vDens G X q (p, v) * vE c n w X q ε (p - X) (‖v‖ ^ 2 / (2 * (p - X))) = ∫ K in Ioi (0 : ℝ), F K := by
    rw [← integral_indicator measurableSet_Ioi]
    refine Eq.trans ?_ (integral_sub_right_eq_self (μ := volume) _ X)
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    unfold vDens
    dsimp only
    by_cases hK : 0 < p - X
    · rw [ite_eq_left hK, indicator_of_mem (mem_Ioi.2 hK), hF, hT, mul_div_mul_left _ _ two_ne_zero]
      dsimp only
      rw [add_sub_cancel]
    · rw [ite_eq_right hK, indicator_of_notMem (by simpa using hK), zero_mul]
  have e2 : ∫ u : ℝ, gE G (c ε) (n ε) (w ε) X q ε (u, v) = ∫ h in Ioi (0 : ℝ), ((s / h ^ 2 : ℝ) : ℂ) * F (s / h) := by
    rw [← integral_indicator measurableSet_Ioi]
    refine Eq.trans ?_ (integral_add_right_eq_self (μ := volume) _ q)
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    unfold gE
    dsimp only
    by_cases hK : 0 < u + q
    · have e3 : s / (s / (u + q)) = u + q := by field_simp
      rw [ite_eq_left hK, indicator_of_mem (mem_Ioi.2 hK), hF]
      dsimp only
      rw [e3, add_sub_cancel_right, hT, mul_div_mul_left _ _ two_ne_zero]
      unfold vP vE
      have c1 : (s : ℂ) ≠ 0 := by exact_mod_cast hs0.ne'
      have c2 : ((u + q : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hK.ne'
      have e4 : ∀ (g W Y : ℂ), g * (W / (2 * ((u + q : ℝ) : ℂ) * Y ^ 2 * ε)) =
          ((s / (u + q) ^ 2 : ℝ) : ℂ) * (g * (W / (2 * ((s / (u + q) : ℝ) : ℂ) * Y ^ 2 * ε))) := fun g W Y => by
        rw [ofReal_div s ((u + q) ^ 2), ofReal_div s (u + q), ofReal_pow]
        by_cases hY : Y = 0
        · rw [hY]; simp
        by_cases hε : ε = 0
        · rw [hε]; simp
        field_simp
      exact e4 _ _ _
    · rw [ite_eq_right hK, indicator_of_notMem (by simpa using hK)]
  dsimp only
  rw [e1, e2, integral_inv_subst hs0]

/-! ### The definition -/

/-- **[P5.G.v.d15]** The tree density `f⁰(x)`: the integral of the density over `k⁻` and `k_T` at `k⁺ = x`. -/
noncomputable def gF0 (G : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → ℂ) (x : ℝ) : ℂ := ∫ z : LF.Momentum, G x z.1 z.2

/-- **[P5.G.v.d16]** The same integral with the power `(-k²)^{-ε}` of the target leg. -/
noncomputable def gFI (G : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → ℂ) (x : ℝ) (ε : ℂ) : ℂ :=
  ∫ z : LF.Momentum, G x z.1 z.2 * ((‖z.2‖ ^ 2 - 2 * x * z.1 : ℝ) : ℂ) ^ (-ε)

/-- **[P5.G.v.d17]** The region term `T_T` of the virtual cut [P5.V.1.X3.d5] with `f⁰(x)` in place of `(1-x)² wF`. -/
noncomputable def vtxVG (e : ℝ) (i : StructFn) (G : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → ℂ) (x Q : ℝ) (ε : ℂ) : ℂ :=
  ladN e ε * (regCoef i x * (-(1 / 2) * (gF0 G x * ((Q ^ 2 : ℝ) : ℂ) ^ (-ε) *
    (Gamma (1 - ε) ^ 2 * Gamma (1 + ε) / Gamma (1 - 2 * ε)) * ((2 - ε + 2 * ε ^ 2) / (ε ^ 2 * (1 - 2 * ε))))))

/-- **[P5.G.v.d18]** The region term `T_{T,x}` of the virtual cut [P5.V.1.X3.d7] with [P5.G.v.d16] in place of `(1-x)² wI`. -/
noncomputable def vtxUVG (e : ℝ) (i : StructFn) (G : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → ℂ) (x : ℝ) (ε : ℂ) : ℂ :=
  ladN e ε * (regCoef i x * -(Gamma ε * (wB ε / (-ε) * gFI G x ε)))

/-- **[P5.G.v.d19]** [P5.V.1.X4.d] with a general density: the two photon modes with their weights. -/
noncomputable def vtxLinG (nf : ℕ) (f : Fin nf) (i : StructFn) (G : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → ℂ) (x Q : ℝ)
    (F : (ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → ℂ) → ℂ → ℂ → ℝ → ℝ → ℝ → ℝ → ℂ → ℂ) (ε : ℂ) : ℂ :=
  let T := edgeQuarkTarget nf f
  let q := photonMom T.Pplus T.m x Q
  (vtxW nf f i x Q ε).1 * F G 1 0 T.P.plus T.P.minus (-q.plus) q.minus ε +
    (vtxW nf f i x Q ε).2 * F G 0 1 T.P.plus T.P.minus (-q.plus) q.minus ε

/-- **[P5.G.v.d20] Virtual cut of the vertex graph for a general density `G`:** exact value minus the region terms, without the
coupling. The same formula as `vtxDV` [P5.V.1.X9.d12]. The target enters the kinematics only through `P⁺ = m = 1`. -/
noncomputable def vtxDVG (nf : ℕ) (f : Fin nf) (e : ℝ) (i : StructFn) (G : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → ℂ) (x Q : ℝ) (ε : ℂ) : ℂ :=
  virtNrm (virtC e) ε * vtxLinG nf f i G x Q virtPol ε - (vtxVG e i G x Q ε + vtxUVG e i G x ε)

/-- **[P5.G.v.33] For the density of the example the definition is the old one.** -/
theorem vtxDVG_edge (nf : ℕ) (f : Fin nf) (e : ℝ) (i : StructFn) {x : ℝ} (hx : 0 < x) (hx1 : x < 1) (Q : ℝ) (ε : ℂ) :
    vtxDVG nf f e i (edgeDens nf f) x Q ε = vtxDV nf f e i x Q ε := by
  have eg : gk x = 6 * (1 - x) ^ 2 := by unfold gk; rw [ite_eq_left ⟨hx, hx1.le⟩]
  have eW : ∀ z : LF.Momentum, wG z = 6 * bW z := fun z => by
    unfold NonVacuityPdf.wG bW edgeProf
    rw [show -2 * (|z.1| + ‖z.2‖ ^ 2) = -2 * ‖z.2‖ ^ 2 + -2 * |z.1| by ring, Real.exp_add]; ring
  have eD : ∀ z : LF.Momentum, edgeDens nf f x z.1 z.2 = ((1 - x) ^ 2 : ℝ) * (wG z : ℂ) := fun z => by
    rw [edgeDens_weight, eg, eW, ← ofReal_mul]; congr 1; ring
  have e0 : gF0 (edgeDens nf f) x = ((1 - x) ^ 2 : ℝ) * wF := by
    unfold gF0 wF; simp only [eD]; rw [integral_const_mul]
  have e1 : gFI (edgeDens nf f) x ε = ((1 - x) ^ 2 : ℝ) * wI x ε := by
    unfold gFI wI
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    dsimp only
    rw [eD]; unfold wP wV; rw [one_mul, mul_assoc]
  have e2 : vtxLinG nf f i (edgeDens nf f) x Q virtPol ε = vtxLin nf f i x Q virtPol ε := rfl
  unfold vtxDVG vtxDV vtxVG vtxUVG vtxV vtxUV
  rw [e0, e1, e2]
  ring

/-- **[P5.G.v.34]** The region terms with the common factor of the exact cut. -/
theorem region_terms_gen (e : ℝ) (i : StructFn) {x : ℝ} {Q X q : ℝ} (hQ : Q ^ 2 = 2 * X * q) {ε : ℂ} (h0 : ε ≠ 0)
    (h1 : ‖ε‖ ≤ 1 / 16) (i0 : Integrable fun z : LF.Momentum => G x z.1 z.2) (iR : Integrable (gR G x X q ε)) :
    vtxVG e i G x Q ε + vtxUVG e i G x ε = virtEndPre e ε * (regCoef i x / (1 - ε) * ∫ z, gR G x X q ε z) := by
  have hr := abs_le.1 ((abs_re_le_norm ε).trans h1)
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  have n1 : (1 : ℂ) - ε ≠ 0 := fun h => by have := congrArg re h; simp at this; linarith
  have n2 : (1 : ℂ) - 2 * ε ≠ 0 := fun h => by have := congrArg re h; simp at this; linarith
  have g2 : Gamma (1 - 2 * ε) ≠ 0 := Gamma_ne_zero_of_re_pos (by simp; linarith)
  have e1 : Gamma (2 - ε) = (1 - ε) * Gamma (1 - ε) := by
    rw [show (2 : ℂ) - ε = (1 - ε) + 1 by ring, Gamma_add_one _ n1]
  have e2 : Gamma (2 - 2 * ε) = (1 - 2 * ε) * Gamma (1 - 2 * ε) := by
    rw [show (2 : ℂ) - 2 * ε = (1 - 2 * ε) + 1 by ring, Gamma_add_one _ n2]
  have e3 : Gamma (1 + ε) = ε * Gamma ε := by rw [add_comm, Gamma_add_one _ h0]
  have eN : virtNrm (virtC e) ε = 2 * ladN e ε := by
    unfold virtNrm virtC ladN wN wL
    rw [sub_eq_add_neg, cpow_add _ _ hπ, cpow_one]
    have f1 : (Nat.factorial 5 : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero 5
    have f2 : (Nat.factorial 12 : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero 12
    generalize (Nat.factorial 5 : ℂ) = a at *
    generalize (Nat.factorial 12 : ℂ) = b at *
    generalize loopNorm ε = l
    generalize (Real.pi : ℂ) ^ (-ε) = p
    field_simp
    ring
  have eI : ∫ z, gR G x X q ε z = (1 - ε) ^ 2 / (2 * ε ^ 2) * gFI G x ε -
      (1 - ε) * (2 - ε + 2 * ε ^ 2) / (4 * ε ^ 2) * ((2 * X * q : ℝ) : ℂ) ^ (-ε) * gF0 G x := by
    have ea : (fun z : LF.Momentum => (1 - ε) ^ 2 / (2 * ε ^ 2) * (G x z.1 z.2 * ((‖z.2‖ ^ 2 - 2 * x * z.1 : ℝ) : ℂ) ^ (-ε))) =
        fun z => gR G x X q ε z + (1 - ε) * (2 - ε + 2 * ε ^ 2) / (4 * ε ^ 2) * ((2 * X * q : ℝ) : ℂ) ^ (-ε) * G x z.1 z.2 := by
      funext z; unfold gR gM; ring
    unfold gFI gF0
    rw [← integral_const_mul, ea, integral_add iR (i0.const_mul _), integral_const_mul]
    ring
  rw [eI]
  unfold virtEndPre vtxVG vtxUVG vB wB
  rw [eN, e1, e2, e3, hQ]
  generalize Gamma (1 - 2 * ε) = G2 at *
  generalize Gamma (1 - ε) = G1 at *
  generalize Gamma ε = G0 at *
  field_simp
  ring

/-- **[P5.G.v.35]** The density at fixed `k⁺ = x` is integrable, so `f⁰(x)` is defined. -/
theorem integrable_dens (hG : GenDens G α M) (hs : GenShift G β) {x : ℝ} (hx : 0 < x) : Integrable fun z : LF.Momentum => G x z.1 z.2 := by
  obtain ⟨E, -, hE⟩ := gB_integral hx
  obtain ⟨C, p, h, -, -⟩ := dens_S hG hs hx
  refine (hE x x 1 C 0 _ le_rfl le_rfl one_pos p le_rfl
    (hG.meas.comp (measurable_const.prodMk (measurable_fst.prodMk measurable_snd))) fun z => ?_).1
  refine (h x z.1 z.2 le_rfl).trans ?_
  rw [zero_mul, add_zero]
  refine mul_le_mul_of_nonneg_left ?_ p
  obtain ⟨-, s3, s1, -, -⟩ := gS_pows z
  have nW := gWeights_nonneg.2.2.1 z
  have hU := (gWeights_nonneg.1 (gKz x 1 z)).1
  have hU' := (gWeights_nonneg.1 (‖z.2‖ ^ 2 - 2 * x * z.1)).1
  have t : gW z * 1 ≤ gW z * gU (‖z.2‖ ^ 2 - 2 * x * z.1) := by gcongr
  have t' : 0 ≤ if 0 < z.1 + 1 then gW z * gU (gKz x 1 z) else 0 := by
    split_ifs
    · exact mul_nonneg nW (by linarith)
    · exact le_rfl
  rw [s3]
  have := mul_le_mul_of_nonneg_right s1 nW
  unfold gB; linarith

/-! ### `EpsSmall` -/

/-- **[P5.G.v.d21] The closed form of the exact cut** as an integral over the target leg, for both photon modes and `0 < |ε| ≤ 1/16`.
For densities with `StruckDens` this is `virtPol_closed` [P5.V.1.X10.13]. -/
def VirtClosed (G : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → ℂ) : Prop :=
  ∀ (A B : ℂ) (Pp Pm X q : ℝ) (c : ℂ → ℝ → ℝ → Fin 3 → Fin 3 → ℂ) (n : ℂ → ℝ → ℂ) (w : ℂ → ℝ → ℝ → ℂ × ℂ) (ε : ℂ), 0 < X → 0 < q →
    VMode A B Pp Pm X q c n w → ε ≠ 0 → ‖ε‖ ≤ 1 / 16 →
    Integrable (fun m : LF.Momentum => vDens G X q m * vE c n w X q ε (m.1 - X) (‖m.2‖ ^ 2 / (2 * (m.1 - X)))) ∧
    virtPol G A B Pp Pm X q ε = Gamma (1 + ε) * vB ε *
      ∫ m : LF.Momentum, vDens G X q m * vE c n w X q ε (m.1 - X) (‖m.2‖ ^ 2 / (2 * (m.1 - X)))

/-- **[P5.G.v.36] The exact virtual vertex cut minus its region terms is `O(Q^{-β/2})`,** uniformly for `δ ≤ |ε| ≤ β/16`, for a general
density whose exact cut has the closed form [P5.G.v.d21]. -/
theorem vtxDVG_bound (hG : GenDens G α M) (hs : GenShift G β) (hcl : VirtClosed G) (th : QCDTheory) (f : Fin th.nf) (e : ℝ) (i : StructFn)
    {x : ℝ} (hx : 0 < x) (hx1 : x < 1) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, ∀ Q, 2 ≤ Q → ∀ ε : ℂ, δ ≤ ‖ε‖ → ‖ε‖ ≤ β / 16 → ‖vtxDVG th.nf f e i G x Q ε‖ ≤ C * Q ^ (-(β / 2)) := by
  have b0 := hs.1
  have b1 := hs.2.1
  obtain ⟨d, hdd⟩ : ∃ d, d = min (x / 2) ((1 - x) / 2) := ⟨_, rfl⟩
  have hd : 0 < d := by rw [hdd]; exact lt_min (by linarith) (by linarith)
  have hdx : d ≤ x / 2 := by rw [hdd]; exact min_le_left _ _
  have hdx1 : d ≤ (1 - x) / 2 := by rw [hdd]; exact min_le_right _ _
  have hd1 : d ≤ 1 := by linarith
  obtain ⟨Pp, hPp⟩ : ∃ P, P = (edgeQuarkTarget th.nf f).P.plus := ⟨_, rfl⟩
  obtain ⟨Pm, hPm⟩ : ∃ P, P = (edgeQuarkTarget th.nf f).P.minus := ⟨_, rfl⟩
  have hPm' : (Pm : ℂ) ≠ 0 := by
    have : Pm = 1 / 2 := by
      rw [hPm]; change (1 : ℝ) ^ 2 / (2 * 1) = 1 / 2; norm_num
    rw [this]; norm_num
  obtain ⟨CB, pB, hB⟩ := vB_crude_gen (L := 1 / d) (by positivity) Pp Pm
  obtain ⟨C1, p1, h1⟩ := cut_sub_regions hG hs hd (by linarith) (by linarith) hδ (x := x)
  obtain ⟨C2, p2, h2⟩ := cut_crude hG hs hd hd1 hδ pB
  obtain ⟨c, pc, hc⟩ := virtEnd_cB_small i hx hx1
  obtain ⟨N, hN⟩ := (isCompact_closedBall (0 : ℂ) (1 / 16)).exists_bound_of_continuousOn (virtEndPre_cont e)
  have N0 : 0 ≤ N := (norm_nonneg _).trans (hN 0 (by simp))
  have m0 : 0 < ‖(Pm : ℂ) ^ 2‖ := norm_pos_iff.2 (pow_ne_zero 2 hPm')
  refine ⟨N * (2 * (C1 * 2) + c / ‖(Pm : ℂ) ^ 2‖ * (C2 * (2 / x)) + 4 * 2 * (C1 * (2 / x))), fun Q hQ ε e1 e2' => ?_⟩
  have e2 : ‖ε‖ ≤ 1 / 16 := by linarith
  have hQ0 : 0 < Q := by linarith
  have hε : ε ≠ 0 := norm_pos_iff.1 (hδ.trans_le e1)
  have hε1 : ε ≠ 1 := fun h => by rw [h, norm_one] at e2; norm_num at e2
  have n1 : 15 / 16 ≤ ‖1 - ε‖ := by
    have := norm_sub_norm_le (1 : ℂ) ε
    rw [norm_one] at this; linarith
  have n0 : (1 : ℂ) - ε ≠ 0 := norm_pos_iff.1 (by linarith)
  obtain ⟨k1, k2, k3, k4, k5, -, k7⟩ := kin_large hx hx1 hQ
  have w1 : (vtxW th.nf f i x Q ε).1 = cA i x Q / (1 - ε) := by
    rw [eq_div_iff n0, ← (coef_edge (nonVacuityScheme th).ct f i x Q 1 hε1).1]; rfl
  have w2 : (vtxW th.nf f i x Q ε).2 = cB i x Q ε / (Pm : ℂ) ^ 2 := by
    rw [eq_div_iff (pow_ne_zero 2 hPm'), ← (coef_edge (nonVacuityScheme th).ct f i x Q 1 hε1).2, hPm]; rfl
  have q1 : -(photonMom (edgeQuarkTarget th.nf f).Pplus (edgeQuarkTarget th.nf f).m x Q).plus = nx x Q := by
    change - -(nx x Q * 1) = _
    rw [neg_neg, mul_one]
  have q2 : (photonMom (edgeQuarkTarget th.nf f).Pplus (edgeQuarkTarget th.nf f).m x Q).minus = nq x Q := by
    change Q ^ 2 / (2 * nx x Q * 1) = _
    rw [mul_one]; rfl
  obtain ⟨X, hX⟩ : ∃ X, X = nx x Q := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = nq x Q := ⟨_, rfl⟩
  rw [← hX] at k1 k2 k4 k5 q1
  rw [← hq] at k3 k4 k7 q2
  have X0 : 0 < X := by linarith
  have q0 : 0 < q := by linarith
  have X1 : X ≤ 1 := by linarith
  have dX : d ≤ X := by linarith
  have aX : |X - x| ≤ 1 / (d * q) := by
    rw [abs_sub_comm, abs_of_nonneg (by linarith)]
    refine k5.trans (one_div_le_one_div_of_le (by positivity) ?_)
    rw [k4]; nlinarith
  -- powers of `q⁻`
  obtain ⟨Y, hY⟩ : ∃ Y, Y = Q ^ (-(β / 2)) := ⟨_, rfl⟩
  have Y0 : 0 < Y := by rw [hY]; positivity
  have Yq : q ^ (-(β / 4)) ≤ 2 * Y := by
    have h3 : Q ^ 2 / 2 ≤ q := by rw [k4]; nlinarith
    calc _ ≤ (Q ^ 2 / 2) ^ (-(β / 4)) := Real.rpow_le_rpow_of_nonpos (by positivity) h3 (by linarith)
      _ = Y * (2 ^ (-(β / 4)))⁻¹ := by
          rw [Real.div_rpow (by positivity) zero_le_two, ← Real.rpow_natCast, ← Real.rpow_mul hQ0.le, hY, div_eq_mul_inv]
          congr 2; push_cast; ring
      _ ≤ Y * 2 := by
          gcongr
          rw [← Real.rpow_neg zero_le_two, neg_neg]
          calc (2 : ℝ) ^ (β / 4) ≤ 2 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
            _ = 2 := Real.rpow_one _
      _ = _ := mul_comm _ _
  have Zs : ∀ a : ℝ, a ≤ 1 / 2 → q ^ a ≤ 2 / x * Q := fun a ha => by
    refine le_trans ?_ k7
    rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow_of_exponent_le k3 ha
  have Q1 : Q⁻¹ ≤ Y := by
    rw [hY, ← Real.rpow_neg_one]; exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  -- the two modes
  obtain ⟨ccA, cwA, ccB, cwB, cnB⟩ := vcoef_cont Pp Pm X q ε
  obtain ⟨iA, iR, jD, jR⟩ := h1 X q ε dX k2 aX k3 e1 e2'
  obtain ⟨iB, jB⟩ := h2 X q ε (fun K h => vcB Pp Pm ε X q K h) (fun K => vnB Pp Pm ε X K) (fun K h => vwB Pp Pm ε X q K h) dX k3 e1 e2
    (fun K h a1 a2 a3 a4 => hB ε X q K h (by linarith) ⟨X0.le, X1⟩ ⟨a1, a2⟩ k3 a3 a4) ccB cnB cwB
  obtain ⟨gA, vA⟩ := hcl 1 0 Pp Pm X q _ _ _ ε X0 q0 (vMode_metric Pp Pm X q) hε e2
  obtain ⟨gB', vB'⟩ := hcl 0 1 Pp Pm X q _ _ _ ε X0 q0 (vMode_momenta Pp Pm X q) hε e2
  rw [target_rep_gen G X q ε gA iA] at vA
  rw [target_rep_gen G X q ε gB' iB] at vB'
  obtain ⟨IA, hIA⟩ : ∃ I, I = ∫ z, gE G (fun K h => vcA ε X q K h) (fun _ => vnA ε X) (fun K h => vwA ε X q K h) X q ε z := ⟨_, rfl⟩
  obtain ⟨IB, hIB⟩ : ∃ I, I = ∫ z, gE G (fun K h => vcB Pp Pm ε X q K h) (fun K => vnB Pp Pm ε X K) (fun K h => vwB Pp Pm ε X q K h) X q ε z :=
    ⟨_, rfl⟩
  obtain ⟨IR, hIR⟩ : ∃ I, I = ∫ z, gR G x X q ε z := ⟨_, rfl⟩
  rw [← hIA, ← hIR] at jD
  rw [← hIB] at jB
  rw [← hIR] at jR
  have vA2 : virtPol G 1 0 Pp Pm X q ε = Gamma (1 + ε) * vB ε * IA := by rw [hIA]; exact vA
  have vB2 : virtPol G 0 1 Pp Pm X q ε = Gamma (1 + ε) * vB ε * IB := by rw [hIB]; exact vB'
  have key : vtxDVG th.nf f e i G x Q ε = virtEndPre e ε * (cA i x Q / (1 - ε) * (IA - IR) + cB i x Q ε / (Pm : ℂ) ^ 2 * IB +
      (cA i x Q - regCoef i x) / (1 - ε) * IR) := by
    unfold vtxDVG
    rw [region_terms_gen e i k4 hε e2 (integrable_dens hG hs hx) iR, ← hIR]
    unfold vtxLinG
    dsimp only
    rw [w1, w2, q1, q2, ← hPp, ← hPm, vA2, vB2]
    unfold virtEndPre
    ring
  obtain ⟨a1, -, a3⟩ := cA_bounds i hx hx1 hQ0
  have i1 : ‖(1 - ε)‖⁻¹ ≤ 2 := by rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  have t1 : ‖cA i x Q / (1 - ε) * (IA - IR)‖ ≤ 2 * (C1 * 2) * Y := by
    rw [norm_mul, div_eq_mul_inv, norm_mul, norm_inv]
    calc _ ≤ 1 * 2 * (C1 * (2 * Y)) := by gcongr; exact jD.trans (by gcongr)
      _ = _ := by ring
  have t2 : ‖cB i x Q ε / (Pm : ℂ) ^ 2 * IB‖ ≤ c / ‖(Pm : ℂ) ^ 2‖ * (C2 * (2 / x)) * Y := by
    rw [norm_mul, norm_div]
    calc _ ≤ c / Q ^ 2 / ‖(Pm : ℂ) ^ 2‖ * (C2 * (2 / x * Q)) := by
          gcongr
          · exact hc Q hQ0 ε e2
          · exact jB.trans (by gcongr; exact Zs _ (by norm_num))
      _ = c / ‖(Pm : ℂ) ^ 2‖ * (C2 * (2 / x)) * Q⁻¹ := by field_simp
      _ ≤ _ := by gcongr
  have t3 : ‖(cA i x Q - regCoef i x) / (1 - ε) * IR‖ ≤ 4 * 2 * (C1 * (2 / x)) * Y := by
    rw [norm_mul, div_eq_mul_inv, norm_mul, norm_inv]
    calc _ ≤ 4 / Q ^ 2 * 2 * (C1 * (2 / x * Q)) := by gcongr; exact jR.trans (by gcongr; exact Zs _ (by linarith))
      _ = 4 * 2 * (C1 * (2 / x)) * Q⁻¹ := by field_simp
      _ ≤ _ := by gcongr
  rw [key, norm_mul, ← hY, mul_assoc N, add_mul, add_mul]
  have hNe := hN ε (mem_closedBall_zero_iff.2 e2)
  gcongr
  exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add t1 t2)) t3)

/-- **[P5.G.v.37] The virtual vertex cut minus its region terms is small at `ε ≠ 0`** for a general density, given the closed form. -/
theorem epsSmall_vtxDVG_of_closed (hG : GenDens G α M) (hs : GenShift G β) (hcl : VirtClosed G) (th : QCDTheory) (f : Fin th.nf) (e : ℝ)
    (i : StructFn) {x : ℝ} (hx : 0 < x) (hx1 : x < 1) : EpsSmall (vtxDVG th.nf f e i G x) := by
  have b0 := hs.1
  refine ⟨β / 16, by positivity, -(β / 2), β / 2, by positivity, fun δ hδ => ?_, fun δ hδ => ?_⟩ <;>
    obtain ⟨C, hC⟩ := vtxDVG_bound hG hs hcl th f e i hx hx1 hδ
  · exact ⟨C, (eventually_ge_atTop 2).mono fun Q hQ ε h1 h2 => hC Q hQ ε h1 h2⟩
  · refine ⟨C, (eventually_ge_atTop 2).mono fun Q hQ ε h1 h2 => hC Q hQ ε ?_ h2⟩
    have := abs_re_le_norm ε
    rwa [h1, abs_neg, abs_of_pos hδ] at this

/-! ### The clause of H3 -/

section Target

variable {nf : ℕ} (T : TargetSubgraph nf) (f : Fin nf) (a : Bool)
  (s : (j : Fin (TargetSubgraph.pairLegsOf f a).length) → ((TargetSubgraph.pairLegsOf f a).get j).1.spinIdx)
  (c : (j : Fin (TargetSubgraph.pairLegsOf f a).length) → ((TargetSubgraph.pairLegsOf f a).get j).1.colorIdx)

/-- **[P5.G.v.38] H3 implies the Hölder continuity in `k⁺` that is used,** for every component of a quark pair amplitude. Neither
`EdgeRegular` nor `MinusExpandable` enters. -/
theorem genShift_of_target (hT : T.CollinearScaling) : ∃ β, GenShift (pairDens T f a s c) β := by
  have hP := T.Pplus_pos
  have hm := T.m_pos
  obtain ⟨β, b0, b1, H⟩ := hT.holder
  refine ⟨β, b0, b1, fun δ hδ N => ?_⟩
  obtain ⟨C, hC⟩ := H (TargetSubgraph.pairLegsOf f a) s c δ hδ N
  have hlen : (TargetSubgraph.pairLegsOf f a).length = 2 := rfl
  have hin : ∀ (kp u : ℝ) (v : EuclideanSpace ℝ (Fin 2)), δ ≤ kp → kp ≤ 1 - δ → T.InteriorConserving δ
      (TargetSubgraph.pairLegsOf f a) fun _ => ⟨kp * T.Pplus, u * T.m ^ 2 / T.Pplus, T.m • v⟩ := fun kp u v h1 h2 => by
    have hq : 0 < kp := hδ.trans_le h1
    refine ⟨?_, ?_, fun j => ?_, ?_, ?_, ?_⟩
    · rw [pairLegs_sum f a (kp * T.Pplus) true, mul_div_cancel_right₀ _ hP.ne']; exact h1
    · rw [pairLegs_sum f a (kp * T.Pplus) true, mul_div_cancel_right₀ _ hP.ne']; exact h2
    · simp only
      rw [abs_of_pos (by positivity)]
      exact ⟨by gcongr, by gcongr⟩
    · exact (pairLegs_sum f a (kp * T.Pplus) true).trans (pairLegs_sum f a (kp * T.Pplus) false).symm
    · exact (pairLegs_sum f a (u * T.m ^ 2 / T.Pplus) true).trans (pairLegs_sum f a (u * T.m ^ 2 / T.Pplus) false).symm
    · exact (pairLegs_sum f a (T.m • v) true).trans (pairLegs_sum f a (T.m • v) false).symm
  have hdot : ∀ (kp u : ℝ) (v : EuclideanSpace ℝ (Fin 2)), LC.dot ⟨kp * T.Pplus, u * T.m ^ 2 / T.Pplus, T.m • v⟩
      ⟨kp * T.Pplus, u * T.m ^ 2 / T.Pplus, T.m • v⟩ = T.m ^ 2 * (2 * kp * u - ‖v‖ ^ 2) := fun kp u v => by
    simp only [LC.dot, real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs, abs_of_pos hm]
    field_simp; ring
  have hw : ∀ (kp u : ℝ) (v : EuclideanSpace ℝ (Fin 2)), T.decayWeight N (legs := TargetSubgraph.pairLegsOf f a)
      (fun _ => ⟨kp * T.Pplus, u * T.m ^ 2 / T.Pplus, T.m • v⟩) = ((1 + (|2 * kp * u - ‖v‖ ^ 2| + ‖v‖ ^ 2)) ^ (-N)) ^ 2 :=
    fun kp u v => by
      unfold TargetSubgraph.decayWeight
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, hlen, hdot]
      congr 3
      rw [abs_mul, abs_of_pos (by positivity : 0 < T.m ^ 2)]
      simp only [norm_smul, Real.norm_eq_abs, abs_of_pos hm]
      field_simp
  have hD : ∀ (kp kp' u : ℝ) (v : EuclideanSpace ℝ (Fin 2)), T.collinearDist (legs := TargetSubgraph.pairLegsOf f a)
      (fun _ => ⟨kp * T.Pplus, u * T.m ^ 2 / T.Pplus, T.m • v⟩) (fun _ => ⟨kp' * T.Pplus, u * T.m ^ 2 / T.Pplus, T.m • v⟩) =
        2 * |kp - kp'| := fun kp kp' u v => by
    simp only [TargetSubgraph.collinearDist, sub_self, abs_zero, norm_zero]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, hlen, ← sub_mul, abs_mul, abs_of_pos hP]
    simp only [nsmul_eq_mul]
    push_cast
    field_simp
    ring
  refine ⟨|C| * 2, fun kp kp' u v h1 h2 h3 h4 => ?_⟩
  have h := hC _ _ (hin kp u v h1 h2) (hin kp' u v h3 h4)
  rw [hw, hw, hD] at h
  refine h.trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  calc C * (2 * |kp - kp'|) ^ β ≤ |C| * (2 * |kp - kp'|) ^ β := by gcongr; exact le_abs_self C
    _ = |C| * (2 ^ β * |kp - kp'| ^ β) := by rw [Real.mul_rpow zero_le_two (abs_nonneg _)]
    _ ≤ |C| * (2 ^ (1 : ℝ) * |kp - kp'| ^ β) := by gcongr; exact one_le_two
    _ = _ := by rw [Real.rpow_one]; ring

end Target

end DISFact.NonVac
