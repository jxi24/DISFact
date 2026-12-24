import DISFact.Assembly.UVCtCurrentSlope
import DISFact.Assembly.FactorizeRemainder

/-!
# [R.15a.3.p2.v130]–[R.15a.3.p2.v134] The `ctCurrent` side of [R.15a.3.p2] at `k = 2` (rung V10)

The four `ctCurrent` handbags of a flavour have the value `δ₁(ε)` times the subtracted Born value; its slope at
`ε = 0` is `½ c_i (r⁻¹ F2 − F1)` ([R.15a.3.p2.v129]). The power bound comes from H4 and H5 at `k = 0`
([P3.e] on the forward graph of the handbag, whose two cuts are the quark and the antiquark handbag) for the
subtracted `F1`, `F2` values, and from `4x²m²/Q²` times the `Q`-independent projected value.
-/

namespace DISFact.CtGraphs

open DISFact.GE MeasureTheory Filter Topology Asymptotics Set

variable {th : QCDTheory}

/-- **[R.15a.3.p2.v130a]** On an order-zero DIS graph with a region of vertex set `A` the `d`-extended remainder
[R.15a.d2] is the value of the graph minus that of its term `T_A` (one region, no UV subtraction). -/
theorem remainderValueDExt_orderZero (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf) {Γ : CutGraph th.nf}
    (hΓ : Γ ∈ disGraphs th.nf 0) (r : Region Γ) (i : StructFn) (x Q μr : ℝ) (ε : ℂ) :
    remainderValueDExt radialDimReg th ct T Γ i x Q μr ε =
      evalD radialDimReg (disExpr th ct T Γ i x Q μr) ε -
        evalD radialDimReg (Finsupp.linearCombination ℂ (approxTerm r.A) (disExpr th ct T Γ i x Q μr)) ε := by
  have hall : ∀ R : Region Γ, R = r := fun R =>
    Subtype.ext ((born_region_eq_target hΓ R).trans (born_region_eq_target hΓ r).symm)
  have h3 := Subtraction.map_remainder_eq (fun R' => (approx T Γ R' x Q).toAddMonoidHom)
    (disExpr th ct T Γ i x Q μr) (evalD radialDimReg (Γ := Γ)).toAddMonoidHom
  simp only [LinearMap.toAddMonoidHom_coe] at h3
  have h4 : ∑ R, evalD radialDimReg (regionTermExpr th ct T Γ i x Q μr R) ε =
      evalD radialDimReg (Finsupp.linearCombination ℂ (approxTerm r.A) (disExpr th ct T Γ i x Q μr)) ε := by
    rw [sum_evalD_regionTermExpr, sum_subtractionTerm_one _ _ r hall, LinearMap.toAddMonoidHom_coe]
  rw [remainderValueDExt, remainderUVValueD_eq_zero_of_lowOrder radialDimReg ct T (by norm_num) hΓ,
    Pi.zero_apply, sub_zero, regionRemainderExpr, h3, ← h4]
  simp [regionTermExpr, Finset.sum_apply]

/-- **[R.15a.3.p2.v130] The `d`-extended remainder of the Born forward graph**, summed over its two cuts
[R.15a.3.p2.v126], is the subtracted Born value of quark plus antiquark handbag. -/
theorem sum_remainderValueDExt_handbag (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf) (f : Fin th.nf)
    (i : StructFn) (x Q μr : ℝ) (ε : ℂ) :
    ∑ s ∈ cutsOf th.nf 0 (handbag f).g, remainderValueDExt radialDimReg th ct T ⟨(handbag f).g, s⟩ i x Q μr ε =
      bornSum radialDimReg ct T f i x Q μr ε - bornSumT radialDimReg ct T f i x Q μr ε := by
  classical
  have hne : (![true, true, false] : Fin 3 → Bool) ≠ ![true, false, true] := by decide
  rw [cutsOf_handbag, Finset.sum_pair hne, handbag_swapCut_eq]
  have h1 : remainderValueDExt radialDimReg th ct T (handbag f) i x Q μr ε =
      evalD radialDimReg (disExpr th ct T (handbag f) i x Q μr) ε -
        evalD radialDimReg (Finsupp.linearCombination ℂ (approxTerm {0}) (disExpr th ct T (handbag f) i x Q μr)) ε :=
    remainderValueDExt_orderZero ct T (handbag_mem_disGraphs f) ⟨{0}, handbag_isRegion f⟩ i x Q μr ε
  have hl : (antiHandbagB f).relabel swapV swapH ∈ bornLabellings (.antiquark f) :=
    Finset.mem_image.mpr ⟨(swapV, swapH), Finset.mem_univ _, rfl⟩
  obtain ⟨r⟩ := nonempty_region_of_mem_bornLabellings hl
  have hΓ := bornLabellings_subset _ hl
  have hr : r.A = ({0} : Finset (Fin (antiHandbagB f).g.nV)).map swapV.toEmbedding := by
    have h0 : (({0} : Finset (Fin 3)).map swapV.toEmbedding) = {0} := by decide
    refine (born_region_eq_target hΓ r).trans (Eq.trans ?_ h0.symm)
    refine Finset.ext ?_
    change ∀ v : Fin 3, v ∈ (Finset.univ.filter fun w : Fin 3 =>
      (![.target, .current f, .current f] : Fin 3 → VertexKind th.nf) (swapV.symm w) = .target) ↔
        v ∈ ({0} : Finset (Fin 3))
    intro v
    rw [Finset.mem_filter, Finset.mem_singleton]
    fin_cases v
    · exact ⟨fun _ => rfl, fun _ => ⟨Finset.mem_univ _, rfl⟩⟩
    · exact ⟨fun h => absurd h.2 (by change VertexKind.current f ≠ _; simp), fun h => absurd h (by decide)⟩
    · exact ⟨fun h => absurd h.2 (by change VertexKind.current f ≠ _; simp), fun h => absurd h (by decide)⟩
  have h2 := remainderValueDExt_orderZero ct T hΓ r i x Q μr ε
  rw [hr] at h2
  have h3 := h2.trans (congrArg₂ (· - ·)
    (evalD_disExpr_antiHandbagB_relabel radialDimReg ct T f swapV swapH i x Q μr ε)
    (evalD_target_bornAntiHandbag_relabel radialDimReg ct T f swapV swapH i x Q μr ε))
  refine (congrArg₂ (· + ·) h1 h3).trans ?_
  rw [bornSum, bornSumT]
  ring

/-- **[R.15a.3.p2.v131a]** The subtracted Born value near `ε = 0` from its value and rest at `ε = 0`. -/
theorem bornSub_eq (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf) (hT : T.CollinearScaling) (f : Fin th.nf)
    (i : StructFn) {x Q : ℝ} (hx : 0 < x) (hx1 : x < 1) (hQ : Q ≠ 0) (μr : ℝ) {ε : ℂ} (hε : ε ≠ 1) :
    bornSum radialDimReg ct T f i x Q μr ε - bornSumT radialDimReg ct T f i x Q μr ε =
      (bornSum radialDimReg ct T f i x Q μr 0 - bornSumT radialDimReg ct T f i x Q μr 0) +
        epsSlope ε * (slopeWeight i (f2Ratio (disKin th ct T .F1 x Q μr)) * bornRest radialDimReg ct T f x Q μr) := by
  rw [bornSum_eq radialDimReg ct T f i μr hT hx hQ hε, bornSumT_eq radialDimReg ct T f i μr hT hx hx1 hQ hε,
    bornSumT_eq radialDimReg ct T f i μr hT hx hx1 hQ zero_ne_one]
  ring

/-- **[R.15a.3.p2.v131] The subtracted Born value at `ε = 0` is power suppressed** (H4, H5 at `k = 0`:
[P3.e] for the 4-d remainder, H5 `dimReg` for its dim-reg value). -/
theorem isBigO_bornSub {ren : MSbarScheme th radialDimReg} {T : TargetSubgraph th.nf} (hT : T.CollinearScaling)
    {hLR : LeadingRegions.InclusiveDIS ren T} (hPC : ApproximatorBounds ren T hLR) (f : Fin th.nf) (i : StructFn)
    (x : Ioo (0 : ℝ) 1) {μr : ℝ} (hμr : 0 < μr) :
    ∃ p > (0 : ℝ), ∃ N : ℕ, (fun Q => bornSum radialDimReg ren.ct T f i x Q μr 0 -
      bornSumT radialDimReg ren.ct T f i x Q μr 0) =O[atTop] powerScale T.m p N := by
  have hG : (handbag f).g ∈ forwardGraphs th.nf 0 := by
    simp only [forwardGraphs, Finset.mem_image]
    exact ⟨_, handbag_mem_disGraphs f, rfl⟩
  obtain ⟨p, hp, N, hO⟩ := remainder_isBigO_of_graph ren T hLR hPC (by norm_num : 0 ≤ 2) i x hμr _ hG
  refine ⟨p, hp, N, hO.congr' ?_ EventuallyEq.rfl⟩
  filter_upwards [tendsto_sum_remainderValueDExt_of_dimReg (hPC.dimReg 0 (by norm_num) i x μr hμr _ hG),
    eventually_gt_atTop 0] with Q h1 hQ
  refine tendsto_nhds_unique h1 ?_
  refine Tendsto.congr (fun ε => (sum_remainderValueDExt_handbag ren.ct T f i x Q μr ε).symm) ?_
  have hs : Tendsto epsSlope (𝓝[≠] 0) (𝓝 0) := by
    have := hasDerivAt_epsSlope.continuousAt.tendsto
    rw [epsSlope_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hl := (hs.mul_const (slopeWeight i (f2Ratio (disKin th ren.ct T .F1 x Q μr)) *
    bornRest radialDimReg ren.ct T f x Q μr)).const_add
      (bornSum radialDimReg ren.ct T f i x Q μr 0 - bornSumT radialDimReg ren.ct T f i x Q μr 0)
  rw [zero_mul, add_zero] at hl
  refine hl.congr' ?_
  have h01 : ∀ᶠ ε in 𝓝[≠] (0 : ℂ), ε ≠ 1 := nhdsWithin_le_nhds (isOpen_ne.mem_nhds zero_ne_one)
  filter_upwards [h01] with ε hε
  exact (bornSub_eq ren.ct T hT f i x.2.1 x.2.2 hQ.ne' μr hε).symm

/-- **[R.15a.3.p2.v132a]** A bounded coefficient keeps a power bound. -/
theorem isBigO_mul_powerScale {m p : ℝ} {N : ℕ} {c g : ℝ → ℂ} (hc : c =O[atTop] (fun _ => (1 : ℝ)))
    (hg : g =O[atTop] powerScale m p N) : (fun Q => c Q * g Q) =O[atTop] powerScale m p N := by
  simpa only [one_mul] using hc.mul hg

/-- **[R.15a.3.p2.v132b]** `(m/Q)²` is a power scale. -/
theorem isBigO_sq_powerScale (m c : ℝ) (a : ℂ) :
    (fun Q : ℝ => ((c * (m / Q) ^ 2 : ℝ) : ℂ) * a) =O[atTop] powerScale m 2 0 := by
  refine IsBigO.of_bound (|c| * ‖a‖) (Eventually.of_forall fun Q => ?_)
  have h : powerScale m 2 0 Q = (m / Q) ^ 2 := by
    rw [powerScale, pow_zero, mul_one]
    exact_mod_cast Real.rpow_natCast (m / Q) 2
  rw [h, norm_mul, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
  exact le_of_eq (by ring)

/-- **[R.15a.3.p2.v132] The rest `r⁻¹ F2 − F1` is power suppressed** ([R.15a.3.p2.v129f], [R.15a.3.p2.v131]). -/
theorem isBigO_bornRest {ren : MSbarScheme th radialDimReg} {T : TargetSubgraph th.nf} (hT : T.CollinearScaling)
    {hLR : LeadingRegions.InclusiveDIS ren T} (hPC : ApproximatorBounds ren T hLR) (f : Fin th.nf)
    (x : Ioo (0 : ℝ) 1) {μr : ℝ} (hμr : 0 < μr) :
    ∃ p > (0 : ℝ), ∃ N : ℕ, (fun Q => bornRest radialDimReg ren.ct T f x Q μr) =O[atTop] powerScale T.m p N := by
  obtain ⟨p1, hp1, N1, h1⟩ := isBigO_bornSub hT hPC f .F1 x hμr
  obtain ⟨p2, hp2, N2, h2⟩ := isBigO_bornSub hT hPC f .F2 x hμr
  have hx := x.2.1
  have hc : (fun Q : ℝ => (((1 + 4 * (x : ℝ) ^ 2 * T.m ^ 2 / Q ^ 2) / (2 * x) : ℝ) : ℂ)) =O[atTop]
      (fun _ => (1 : ℝ)) := by
    refine IsBigO.of_bound ((1 + 4 * (x : ℝ) ^ 2 * T.m ^ 2) / (2 * x)) ?_
    filter_upwards [eventually_ge_atTop 1] with Q hQ
    have hQ2 : (1 : ℝ) ≤ Q ^ 2 := one_le_pow₀ hQ
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), norm_one, mul_one]
    gcongr
    exact div_le_self (by positivity) hQ2
  obtain ⟨p3, hp3, N3, h3⟩ := isBigO_add_powerScale T.m_pos hp2 hp1 (isBigO_mul_powerScale hc h2) h1.neg_left
  obtain ⟨p4, hp4, N4, h4⟩ := isBigO_add_powerScale T.m_pos hp3 two_pos h3
    (isBigO_sq_powerScale T.m (4 * (x : ℝ) ^ 2) (bornTreeT T f x))
  refine ⟨p4, hp4, N4, h4.congr' ?_ EventuallyEq.rfl⟩
  filter_upwards [eventually_gt_atTop 0] with Q hQ
  rw [bornRest_eq radialDimReg ren.ct T f μr hT x.2.1 x.2.2 hQ.ne']
  ring

/-- **[R.15a.3.p2.v133a] The subtracted Born value of the `ctCurrent` side** of flavour `f`, as a function of `ε`. -/
noncomputable def bornSub (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf) (f : Fin th.nf) (i : StructFn)
    (x Q μr : ℝ) (ε : ℂ) : ℂ :=
  bornSum radialDimReg ct T f i x Q μr ε - bornSumT radialDimReg ct T f i x Q μr ε

/-- **[R.15a.3.p2.v133b] Its slope at `ε = 0`**: `½ c_i (r⁻¹ F2 − F1)`, `c_F1 = 1`, `c_F2 = r`. -/
noncomputable def bornSubSlope (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf) (f : Fin th.nf) (i : StructFn)
    (x Q μr : ℝ) : ℂ :=
  1 / 2 * (slopeWeight i (f2Ratio (disKin th ct T .F1 x Q μr)) * bornRest radialDimReg ct T f x Q μr)

/-- **[R.15a.3.p2.v133] Derivative at `ε = 0` of the subtracted Born value.** -/
theorem hasDerivAt_bornSub (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf) (hT : T.CollinearScaling)
    (f : Fin th.nf) (i : StructFn) {x Q : ℝ} (hx : 0 < x) (hx1 : x < 1) (hQ : Q ≠ 0) (μr : ℝ) :
    HasDerivAt (bornSub ct T f i x Q μr) (bornSubSlope ct T f i x Q μr) 0 := by
  have h := (hasDerivAt_epsSlope.mul_const (slopeWeight i (f2Ratio (disKin th ct T .F1 x Q μr)) *
    bornRest radialDimReg ct T f x Q μr)).const_add
      (bornSum radialDimReg ct T f i x Q μr 0 - bornSumT radialDimReg ct T f i x Q μr 0)
  refine h.congr_of_eventuallyEq ?_
  have h01 : ∀ᶠ ε in 𝓝 (0 : ℂ), ε ≠ 1 := isOpen_ne.mem_nhds zero_ne_one
  filter_upwards [h01] with ε hε
  exact bornSub_eq ct T hT f i hx hx1 hQ μr hε

/-- **[R.15a.3.p2.v134] The slope is power suppressed.** -/
theorem isBigO_bornSubSlope {ren : MSbarScheme th radialDimReg} {T : TargetSubgraph th.nf} (hT : T.CollinearScaling)
    {hLR : LeadingRegions.InclusiveDIS ren T} (hPC : ApproximatorBounds ren T hLR) (f : Fin th.nf) (i : StructFn)
    (x : Ioo (0 : ℝ) 1) {μr : ℝ} (hμr : 0 < μr) :
    ∃ p > (0 : ℝ), ∃ N : ℕ, (fun Q => bornSubSlope ren.ct T f i x Q μr) =O[atTop] powerScale T.m p N := by
  obtain ⟨p, hp, N, h⟩ := isBigO_bornRest hT hPC f x hμr
  have hw : (fun Q : ℝ => (1 / 2 : ℂ) * slopeWeight i (f2Ratio (disKin th ren.ct T .F1 x Q μr))) =O[atTop]
      (fun _ => (1 : ℝ)) := by
    refine IsBigO.of_bound (1 + 2 * x) ?_
    have hx := x.2.1
    filter_upwards [eventually_gt_atTop 0] with Q hQ
    have hr := norm_f2Ratio_le ren.ct T .F1 hx hQ.ne' μr
    rw [norm_mul, norm_one, mul_one]
    have h2 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    rw [h2]
    cases i
    · simp only [slopeWeight, norm_one]; linarith
    · simp only [slopeWeight]; linarith [norm_nonneg (f2Ratio (disKin th ren.ct T .F1 x Q μr))]
  refine ⟨p, hp, N, (isBigO_mul_powerScale hw h).congr_left fun Q => ?_⟩
  rw [bornSubSlope]
  ring

end DISFact.CtGraphs
