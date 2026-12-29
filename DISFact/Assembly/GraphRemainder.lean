import DISFact.Assembly.MatchingSplit
import DISFact.Assembly.OneLoopCoeff

/-!
# Chapter 8: one-loop factorization from power counting per forward graph (P5.S)

[P5.S.5] is the one-loop theorem [P5.1] with H4 and H5 replaced by one assumption per forward graph,
[P5.S.d2]: the dim-reg remainder of the graph, summed over its cuts, tends to a power-suppressed
function of `Q`. [P5.S.6] derives the statement of [P5.1] from it, by [P5.S.3].

* [P5.S.h1]–[P5.S.h9]: [P5.S.d2] at `k = 0` bounds the two order-zero quantities that appear in the UV
  comparison: the subtracted Born value, and the cat's-ears tree value.
* [P5.S.h10], [P5.S.h11]: hence the UV values [R.15a.d1], summed over all graphs, tend to a
  power-suppressed limit ([R.15a.3], [R.15a.3.E]).
* [P5.S.h12]: hence [P5.S.d2] gives [P5.S.d1], and [P5.S.1] applies.
* [P5.S.4]: the converse of [P5.S.1].

Several helpers repeat proofs that take H4 and H5 as hypotheses, although they use them at `k = 0`
only. Issue #341 will remove these copies.
-/

namespace DISFact.CtGraphs

open DISFact.GE MeasureTheory Filter Topology Asymptotics Set

variable {th : QCDTheory}

/-- **[P5.S.h1] The subtracted Born value at `ε = 0` is power suppressed**, from [P5.S.d2] at `k = 0` for the
handbag. Parallels [R.15a.3.p2.v131] `isBigO_bornSub`. -/
theorem isBigO_bornSub_of_graph {ren : MSbarScheme th radialDimReg} {T : TargetSubgraph th.nf} (hT : T.CollinearScaling)
    (hW : GraphRemainderSuppressed ren T 0) (f : Fin th.nf) (i : StructFn)
    (x : Ioo (0 : ℝ) 1) {μr : ℝ} (hμr : 0 < μr) :
    ∃ p > (0 : ℝ), ∃ N : ℕ, (fun Q => bornSum radialDimReg ren.ct T f i x Q μr 0 -
      bornSumT radialDimReg ren.ct T f i x Q μr 0) =O[atTop] powerScale T.m p N := by
  have hG : (handbag f).g ∈ forwardGraphs th.nf 0 := by
    simp only [forwardGraphs, Finset.mem_image]
    exact ⟨_, handbag_mem_disGraphs f, rfl⟩
  obtain ⟨L, ⟨p, hp, N, hO⟩, hlim⟩ := hW 0 (by norm_num) i x μr hμr _ hG
  refine ⟨p, hp, N, hO.congr' ?_ EventuallyEq.rfl⟩
  filter_upwards [hlim, eventually_gt_atTop 0] with Q h1 hQ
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

/-- **[P5.S.h2] The rest `r⁻¹ F2 − F1` is power suppressed**, from [P5.S.h1]. Parallels [R.15a.3.p2.v132]
`isBigO_bornRest`. -/
theorem isBigO_bornRest_of_graph {ren : MSbarScheme th radialDimReg} {T : TargetSubgraph th.nf}
    (hT : T.CollinearScaling) (hW : GraphRemainderSuppressed ren T 0) (f : Fin th.nf)
    (x : Ioo (0 : ℝ) 1) {μr : ℝ} (hμr : 0 < μr) :
    ∃ p > (0 : ℝ), ∃ N : ℕ, (fun Q => bornRest radialDimReg ren.ct T f x Q μr) =O[atTop] powerScale T.m p N := by
  obtain ⟨p1, hp1, N1, h1⟩ := isBigO_bornSub_of_graph hT hW f .F1 x hμr
  obtain ⟨p2, hp2, N2, h2⟩ := isBigO_bornSub_of_graph hT hW f .F2 x hμr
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

/-- **[P5.S.h3] The `ε`-slope of the subtracted Born value is power suppressed**, from [P5.S.h2]. Parallels
[R.15a.3.p2.v134] `isBigO_bornSubSlope`. -/
theorem isBigO_bornSubSlope_of_graph {ren : MSbarScheme th radialDimReg} {T : TargetSubgraph th.nf}
    (hT : T.CollinearScaling) (hW : GraphRemainderSuppressed ren T 0) (f : Fin th.nf) (i : StructFn)
    (x : Ioo (0 : ℝ) 1) {μr : ℝ} (hμr : 0 < μr) :
    ∃ p > (0 : ℝ), ∃ N : ℕ, (fun Q => bornSubSlope ren.ct T f i x Q μr) =O[atTop] powerScale T.m p N := by
  obtain ⟨p, hp, N, h⟩ := isBigO_bornRest_of_graph hT hW f x hμr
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

/-- **[P5.S.h4]** On an order-zero DIS graph with no region the `d`-extended remainder [R.15a.d2] is the
dim-reg value of the graph. The case without a region of [R.15a.3.p2.v130a]. -/
theorem remainderValueDExt_of_isEmpty (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf) {Γ : CutGraph th.nf}
    (hΓ : Γ ∈ disGraphs th.nf 0) (hE : IsEmpty (Region Γ)) (i : StructFn) (x Q μr : ℝ) (ε : ℂ) :
    remainderValueDExt radialDimReg th ct T Γ i x Q μr ε = evalD radialDimReg (disExpr th ct T Γ i x Q μr) ε := by
  rw [remainderValueDExt, remainderUVValueD_eq_zero_of_lowOrder radialDimReg ct T (by norm_num) hΓ, Pi.zero_apply,
    sub_zero]
  have h3 := Subtraction.map_remainder_eq (fun R' => (approx T Γ R' x Q).toAddMonoidHom)
    (disExpr th ct T Γ i x Q μr) (AddMonoidHom.id _)
  rw [Finset.univ_eq_empty, Finset.sum_empty, sub_zero] at h3
  exact congrArg (fun e => evalD radialDimReg e ε) h3

/-- **[P5.S.h5] The dim-reg `F1` value of tree cut 1 of the cat's ears** is `2/(d − 2)` times the integral of
its 4-d integrand, `d = 4 − 2ε`. Parallels [R.15a.3.E.h2z1c], without the counterterm coefficient. -/
theorem evalD_catEarsFGCut1_F1 (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf) (hT : T.CollinearScaling)
    (f g : Fin th.nf) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (Q μr : ℝ) (ε : ℂ) :
    evalD radialDimReg (disExpr th ct T (catEarsFGCut1 f g) .F1 x Q μr) ε = 2 / ((4 - 2 * ε) - 2) *
      ∫ ℓ, disIntegrand th ct T (catEarsFGCut1 f g) .F1 x Q μr ℓ ∂fwdMeasure (catEarsFG f g).g := by
  obtain ⟨⟨R, hR⟩, -⟩ := exists_routing_catEarsFG_cuts f g
  have hadj := tgtAdj_catEarsFGCut1 f g
  have hu := uvSubsOf_eq_nil_of_tgtAdj R hadj.1
  rw [evalD_disExpr_of_tree radialDimReg ct T .F1 x Q μr hR (GE.hardShape_eq_tree_of_target_lines R hadj.1)
    (fun t _ => onShellInsertion_eq_false_of_target t fun h _ => (hadj.1 h).imp_right Or.inl) ε, hu,
    base_with_uvSub_nil]
  have hc : ctCoeff (Term.base (disKin th ct T .F1 x Q μr) R) ε = 1 := by
    simp [ctCoeff, catEarsFGCut1, catEarsFG, Fin.prod_univ_succ, VertexKind.ctOrder]
  have hn : (catEarsFGCut1 f g).g.gPower - 2 * ctOrderSum (Γ := catEarsFGCut1 f g) = 0 := by
    simp [catEarsFGCut1, catEarsFG, FGraph.gPower, ctOrderSum, Fin.sum_univ_three, VertexKind.gPower, VertexKind.ctOrder]
  have hcf : FR.couplingFactor μr ε 0 = 1 := by simp [FR.couplingFactor]
  rw [hc, hn, hcf, one_mul, one_mul]
  let R' := routingTreeToCL f g R
  have h8 := treeValue_catEarsCtCurrentLeftFG_F1' f g (Equiv.refl _) (Equiv.refl _)
      (disKin th ct T .F1 x Q μr) rfl rfl R'
      (pinMeasure (pinPlus (Term.base (disKin th ct T .F1 x Q μr) R'))) ε
  have z1 := treeValue_zero_catEarsCtCurrentLeftFG th ct T hT f g .F1 hx0 hx1 Q μr R'
  have h9 := h8.trans (congrArg _ z1)
  refine Eq.trans ?_ h9
  rw [pinMeasure_of_none _ (pinPlus_dis _ rfl), pinMeasure_of_none _ (pinPlus_dis _ rfl)]
  refine congrArg _ (funext fun η => integral_congr_ae (ae_of_all _ fun ℓ => ?_))
  exact (termEvalDAt_catEarsCtCurrentLeftFG_eq_tree f g (disKin th ct T .F1 x Q μr) rfl R' ℓ η ε).symm

/-- **[P5.S.h6]** The swapped cut of the cat's ears has the dim-reg value of tree cut 1 with the flavours
exchanged ([R.15a.3.E.h2x1]). Parallels [R.15a.3.E.h2s10]. -/
theorem evalD_catEarsFG_cut_swap (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf) (f g : Fin th.nf)
    (i : StructFn) (x Q μr : ℝ) (ε : ℂ) :
    evalD radialDimReg (disExpr th ct T ((catEarsFG g f).relabel catEarsSwapV catEarsSwapH) i x Q μr) ε =
      evalD radialDimReg (disExpr th ct T (catEarsFGCut1 g f) i x Q μr) ε := by
  have hD := catEarsFG_mem_disGraphs g f
  simp only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hD
  exact evalD_disExpr_relabel_of_noCut_two radialDimReg ct T (by simp [FGraph.loops])
    (![0, 2] : Fin 2 → Fin 8) 0 1 (by decide) (cutReps_catEarsFG g f)
    (fun i => by fin_cases i <;> rfl) (fun i => by fin_cases i <;> simp)
    catEarsCombA8 catEarsCombB8 (comb_catEarsFG g f)
    (fun h : Fin 8 => signedUnit_of_two _ (by revert h; decide))
    (fun k R R' η ε => integral_termEvalDAt_eq_noCut_of_comb_two k R R' (cutReps_catEarsFG g f)
      (by simp [FGraph.loops]) (![0, 2] : Fin 2 → Fin 8) (fun i => by fin_cases i <;> rfl) catEarsCombA8 catEarsCombB8
      (comb_catEarsFG g f) η ε
      fun L L' hL => preIntegrandD_base_route k R R' L L' 0 true η _ hL (fun v => by fin_cases v <;> simp))
    hD.1.wf (Nat.zero_lt_succ _) (by simp [qSource, Fin.sum_univ_succ]) rfl
    (fun k R => onShellInsertion_eq_false_of_target _ fun h => by
      fin_cases h <;> simp [Canon.isCut, Fin.forall_fin_succ]) catEarsSwapV catEarsSwapH
    (fun k hk R η ε L => preIntegrandD_catEarsFG_unrelabel g f _ _ k hk R L η _) i x Q μr ε

/-- **[P5.S.h7]** `2/(d − 2) · V → V` as `ε → 0`, `d = 4 − 2ε`. -/
theorem tendsto_two_div_dim_sub_two_mul (V : ℂ) :
    Tendsto (fun ε : ℂ => 2 / ((4 - 2 * ε) - 2) * V) (𝓝[≠] 0) (𝓝 V) := by
  have hd : ContinuousAt (fun ε : ℂ => (4 - 2 * ε) - 2) 0 :=
    (continuousAt_const.sub (continuousAt_const.mul continuousAt_id)).sub continuousAt_const
  have h0 : (4 - 2 * (0 : ℂ)) - 2 ≠ 0 := by norm_num
  have hc : ContinuousAt (fun ε : ℂ => 2 / ((4 - 2 * ε) - 2) * V) 0 :=
    (continuousAt_const.div hd h0).mul continuousAt_const
  have h := hc.tendsto
  have h2 : (2 : ℂ) / ((4 - 2 * 0) - 2) * V = V := by norm_num
  rw [h2] at h
  exact h.mono_left nhdsWithin_le_nhds

/-- **[P5.S.h8] The `F1` cat's-ears tree value is power suppressed**, from [P5.S.d2] at `k = 0`: for every
`ε` the dim-reg remainder summed over the two cuts is `2/(d − 2)` times the tree value. Parallels
[R.15a.3.E.h2v10] `isBigO_catEarsTreeValueFG`. -/
theorem isBigO_catEarsTreeValueFG_of_graph {ren : MSbarScheme th radialDimReg} {T : TargetSubgraph th.nf}
    (hT : T.CollinearScaling)
    (hW : GraphRemainderSuppressed ren T 0) (f g : Fin th.nf)
    (x : Ioo (0 : ℝ) 1) {μr : ℝ} (hμr : 0 < μr) :
    ∃ p > (0 : ℝ), ∃ N : ℕ,
      (fun Q => catEarsTreeValueFG th ren.ct T f g .F1 x Q μr) =O[atTop] powerScale T.m p N := by
  obtain ⟨L, ⟨p, hp, N, hO⟩, hlim⟩ := hW 0 (by norm_num) .F1 x μr hμr _ (catEarsFG_g_mem_forwardGraphs f g)
  refine ⟨p, hp, N, hO.congr' ?_ EventuallyEq.rfl⟩
  filter_upwards [hlim] with Q h1
  refine tendsto_nhds_unique h1 ?_
  have hne : (![true, true, false] : Fin 3 → Bool) ≠ ![true, false, true] := fun h => by
    simpa using congrFun h 1
  have key : ∀ ε : ℂ, ∑ s ∈ cutsOf th.nf 0 (catEarsFG f g).g,
      remainderValueDExt radialDimReg th ren.ct T ⟨(catEarsFG f g).g, s⟩ .F1 x Q μr ε =
      2 / ((4 - 2 * ε) - 2) * catEarsTreeValueFG th ren.ct T f g .F1 x Q μr := by
    intro ε
    have e1 : remainderValueDExt radialDimReg th ren.ct T ⟨(catEarsFG f g).g, ![true, true, false]⟩ .F1 x Q μr ε = _ :=
      (remainderValueDExt_of_isEmpty ren.ct T (catEarsFG_mem_disGraphs f g) (catEarsFG_isEmpty_region_cut f g _)
        .F1 x Q μr ε).trans (evalD_catEarsFGCut1_F1 ren.ct T hT f g x.2.1 x.2.2 Q μr ε)
    have e2 : remainderValueDExt radialDimReg th ren.ct T ⟨(catEarsFG f g).g, ![true, false, true]⟩ .F1 x Q μr ε = _ :=
      (remainderValueDExt_of_isEmpty ren.ct T (catEarsFG_cut_swap_mem_disGraphs f g)
        (catEarsFG_isEmpty_region_cut f g _) .F1 x Q μr ε).trans
        ((congrArg (fun Γ => evalD radialDimReg (disExpr th ren.ct T Γ .F1 x Q μr) ε) (catEarsFG_cut_swap f g)).trans
          ((evalD_catEarsFG_cut_swap ren.ct T f g .F1 x Q μr ε).trans
            (evalD_catEarsFGCut1_F1 ren.ct T hT g f x.2.1 x.2.2 Q μr ε)))
    rw [cutsOf_catEarsFG, Finset.sum_pair hne, e1, e2]
    rw [catEarsTreeValueFG_eq_cut_add_cut th ren.ct T hT f g .F1 x.2.1 x.2.2 Q μr]
    ring
  simp only [key]
  exact tendsto_two_div_dim_sub_two_mul _

/-- **[P5.S.h9]** A combination of the cat's-ears tree values with bounded coefficients is power suppressed.
Parallels [R.15a.3.E.h2pFG] `isBigO_sum_catEarsTreeValueFG`. -/
theorem isBigO_sum_catEarsTreeValueFG_of_graph {ren : MSbarScheme th radialDimReg}
    {T : TargetSubgraph th.nf}
    (hT : T.CollinearScaling)
    (hW : GraphRemainderSuppressed ren T 0) (x : Ioo (0 : ℝ) 1) {μr : ℝ} (hμr : 0 < μr)
    (c : Fin th.nf → Fin th.nf → ℝ → ℂ) (hc : ∀ f g, c f g =O[atTop] (fun _ => (1 : ℝ))) :
    ∃ p > (0 : ℝ), ∃ N : ℕ,
      (fun Q => ∑ f, ∑ g, c f g Q * catEarsTreeValueFG th ren.ct T f g .F1 x Q μr)
        =O[atTop] powerScale T.m p N := by
  refine isBigO_sum_powerScale T.m_pos _
    (fun f Q => ∑ g, c f g Q * catEarsTreeValueFG th ren.ct T f g .F1 x Q μr) fun f _ => ?_
  refine isBigO_sum_powerScale T.m_pos _
    (fun g Q => c f g Q * catEarsTreeValueFG th ren.ct T f g .F1 x Q μr) fun g _ => ?_
  obtain ⟨p, hp, N, hV⟩ := isBigO_catEarsTreeValueFG_of_graph hT hW f g x hμr
  exact ⟨p, hp, N, by simpa only [one_mul] using (hc f g).mul hV⟩

/-- **[P5.S.h10] Pole plus counterterm of a class of graphs.** Let the UV values `S Q ε` of a class be the
pole `P̃(ε)/ε · a` plus `δ₂(ε) Σ_f M ·` the subtracted Born value, with `π a = C_F Σ_f M ·` that value at
`ε = 0`. Then the poles cancel, and `S Q` tends to `−C_F Σ_f M ·` the slope, which is power suppressed by
[P5.S.h3]. The common part of [R.15a.3.p2.v138] and [R.15a.3.p3.s124]. -/
theorem tendsto_class_of_pole {ren : MSbarScheme th radialDimReg} {T : TargetSubgraph th.nf}
    (hT : T.CollinearScaling) (hW : GraphRemainderSuppressed ren T 0) (i : StructFn) (x : Ioo (0 : ℝ) 1)
    {μr : ℝ} (hμr : 0 < μr) (M : ℂ) {S : ℝ → ℂ → ℂ}
    (hS : ∀ᶠ Q in atTop, ∃ a : ℂ,
      (Real.pi : ℂ) * a = FR.CF * ∑ f, M * bornSub ren.ct T f i x Q μr 0 ∧
      ∀ᶠ ε in 𝓝[≠] (0 : ℂ), S Q ε = CatEarsResidue.poleFactor ε / ε * a +
        SE.msbarDelta2 1 ε * ∑ f, M * bornSub ren.ct T f i x Q μr ε) :
    ∃ L : ℝ → ℂ, (∃ p > (0 : ℝ), ∃ N : ℕ, L =O[atTop] powerScale T.m p N) ∧
      ∀ᶠ Q in atTop, Tendsto (S Q) (𝓝[≠] 0) (𝓝 (L Q)) := by
  refine ⟨fun Q => ∑ f, -FR.CF * M * bornSubSlope ren.ct T f i x Q μr,
    isBigO_sum_powerScale T.m_pos _ (fun f Q => -FR.CF * M * bornSubSlope ren.ct T f i x Q μr) fun f _ => ?_, ?_⟩
  · obtain ⟨p, hp, N, h⟩ := isBigO_bornSubSlope_of_graph hT hW f i x hμr
    exact ⟨p, hp, N, h.const_mul_left _⟩
  filter_upwards [hS, eventually_gt_atTop 0] with Q ⟨a, ha, hs⟩ hQ
  have hd : HasDerivAt (fun ε => ∑ f, M * bornSub ren.ct T f i x Q μr ε)
      (∑ f, M * bornSubSlope ren.ct T f i x Q μr) 0 :=
    HasDerivAt.fun_sum fun f _ => (hasDerivAt_bornSub ren.ct T hT f i x.2.1 x.2.2 hQ.ne' μr).const_mul M
  have hlim := CatEarsResidue.tendsto_pair 1 a hd.differentiableAt (by rw [ha, Complex.ofReal_one, one_mul])
  rw [hd.deriv, Complex.ofReal_one, Finset.mul_sum] at hlim
  have hL : ∑ f, -(1 : ℂ) * FR.CF * (M * bornSubSlope ren.ct T f i x Q μr) =
      ∑ f, -FR.CF * M * bornSubSlope ren.ct T f i x Q μr := Finset.sum_congr rfl fun f _ => by ring
  rw [hL] at hlim
  exact hlim.congr' (hs.mono fun ε h => h.symm)

end DISFact.CtGraphs

namespace DISFact

open Filter Asymptotics Set Topology CtGraphs CtStruck

variable {th : QCDTheory}

/-- **[P5.S.h11] The UV values summed over all graphs tend to a power-suppressed limit**, for `k ≤ 2` at
`ξ = 1`, from [P5.S.d2] at `k = 0` only. At `k ≤ 1` every value is `0`. At `k = 2` the graphs that satisfy
`Keep` are the vertex class and the struck-line class ([P5.S.h10]), and the others are the cat's ears
([R.15a.3.E.h2n], [P5.S.h9]). Parallels [R.15a.3] and [R.15a.3.E] together. -/
theorem tendsto_sum_disGraphs_remainderUVValueD_of_graph (hξ : th.gaugeParam = 1)
    (ren : MSbarScheme th radialDimReg) (hren : ren.Valid) (T : TargetSubgraph th.nf)
    (hT : T.CollinearScaling) (hfin : ren.FiniteFor T 2) (hW : GraphRemainderSuppressed ren T 0)
    {k : ℕ} (hk : k ≤ 2) (i : StructFn) (x : Ioo (0 : ℝ) 1) {μr : ℝ} (hμr : 0 < μr) :
    ∃ L : ℝ → ℂ, (∃ p > (0 : ℝ), ∃ N : ℕ, L =O[atTop] powerScale T.m p N) ∧
      ∀ᶠ Q in atTop, Tendsto (fun ε => ∑ Γ ∈ disGraphs th.nf k,
        remainderUVValueD radialDimReg th ren.ct T Γ i x Q μr ε) (𝓝[≠] 0) (𝓝 (L Q)) := by
  rcases Nat.lt_or_ge k 2 with hk2 | hk2
  · refine ⟨fun _ => 0, ⟨1, one_pos, 0, isBigO_zero _ _⟩,
      Eventually.of_forall fun Q => tendsto_const_nhds.congr fun ε => ?_⟩
    refine (Finset.sum_eq_zero fun Γ hΓ => ?_).symm
    rw [remainderUVValueD_eq_zero_of_lowOrder radialDimReg ren.ct T (by omega) hΓ i x Q μr]
    rfl
  obtain rfl : k = 2 := le_antisymm hk hk2
  -- the vertex class: `uvSub` of the vertex graphs against the `ctCurrent` handbags
  have hV : VertexSide ren T i x μr := by
    refine vertexSide_of_input ren T i x hμr ?_
    filter_upwards [eventually_ne_atTop 0] with Q hQ f
    exact vertexInput_all hξ ren.ct T f i x.2.1 x.2.2 hQ μr
  obtain ⟨L₁, ⟨p₁, hp₁, N₁, hO₁⟩, h₁⟩ := tendsto_class_of_pole hT hW i x hμr
    (2 * ((Nat.factorial 3 * Nat.factorial 6 : ℕ) : ℂ))
    (S := fun Q ε => ∑ Γ ∈ ((disGraphs th.nf 2).filter (fun Γ => Keep Γ)).filter (fun Γ => ¬ StruckClass Γ),
      remainderUVValueD radialDimReg th ren.ct T Γ i x Q μr ε) <| by
    filter_upwards [hV] with Q ⟨a, ha, hs⟩
    refine ⟨a, ha, ?_⟩
    filter_upwards [hs, eventually_sum_ctCurrent_eq ren hren T hfin i x Q μr] with ε h1 h2
    rw [h1, h2, hξ]
  -- the struck-line class: `uvSub` of the self-energy against the cut-line `ctQuark` graphs
  obtain ⟨L₂, ⟨p₂, hp₂, N₂, hO₂⟩, h₂⟩ := tendsto_class_of_pole hT hW i x hμr
    (-((Nat.factorial 3 * Nat.factorial 6 : ℕ) : ℂ))
    (S := fun Q ε => ∑ Γ ∈ ((disGraphs th.nf 2).filter (fun Γ => Keep Γ)).filter (fun Γ => StruckClass Γ),
      remainderUVValueD radialDimReg th ren.ct T Γ i x Q μr ε) <| by
    filter_upwards [struckSide hξ ren T i x hμr] with Q ⟨a, ha, hs⟩
    refine ⟨a, ?_, ?_⟩
    · rw [ha, Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun f _ => by ring
    filter_upwards [hs, eventually_sum_ctStruck_eq hξ ren hren T hfin i x Q μr] with ε h1 h2
    rw [h1, h2, hξ]
  -- the graphs that fail `Keep`
  obtain ⟨c, hc, h₃⟩ := exists_coeff_tendsto_sum_notKeep hξ ren hren T hT hfin i x.2.1 x.2.2 hμr
  obtain ⟨p₃, hp₃, N₃, hO₃⟩ := isBigO_sum_catEarsTreeValueFG_of_graph hT hW x hμr c hc
  obtain ⟨q, hq, M, hq'⟩ := isBigO_add_powerScale T.m_pos hp₂ hp₁ hO₂ hO₁
  refine ⟨_, isBigO_add_powerScale T.m_pos hq hp₃ hq' hO₃, ?_⟩
  filter_upwards [h₁, h₂, h₃] with Q a b c
  refine ((b.add a).add c).congr fun ε => ?_
  rw [Finset.sum_filter_add_sum_filter_not, Finset.sum_filter_add_sum_filter_not]

/-- **[P5.S.h12] The bound per forward graph gives the bound for the sum over graphs**: [P5.S.d2] gives
[P5.S.d1] through `k = 2`, for a target obeying H3 and H1 finiteness, at `ξ = 1`. The two differ by the UV
values, which [P5.S.h11] bounds. -/
theorem summedRemainderSuppressed_of_graphRemainderSuppressed (hξ : th.gaugeParam = 1)
    (ren : MSbarScheme th radialDimReg) (hren : ren.Valid) (T : TargetSubgraph th.nf)
    (hT : T.CollinearScaling) (hfin : ren.FiniteFor T 2) (hW : GraphRemainderSuppressed ren T 2) :
    SummedRemainderSuppressed ren T 2 := by
  intro k hk i x μr hμr
  choose! L hL hlim using hW k hk i x μr hμr
  obtain ⟨p, hp, N, hO⟩ := isBigO_sum_powerScale T.m_pos (forwardGraphs th.nf k) L hL
  obtain ⟨L₁, ⟨p₁, hp₁, N₁, hO₁⟩, h₁⟩ := tendsto_sum_disGraphs_remainderUVValueD_of_graph hξ ren hren T hT hfin
    (fun j hj => hW j (hj.trans (by norm_num))) hk i x hμr
  refine ⟨_, isBigO_add_powerScale T.m_pos hp hp₁ hO hO₁, ?_⟩
  filter_upwards [(Filter.eventually_all_finset _).2 hlim, h₁] with Q a b
  refine ((tendsto_finsetSum _ a).add b).congr fun ε => ?_
  rw [← sum_disGraphs_eq_sum_forwardGraphs th.nf k
    (fun Γ => remainderValueDExt radialDimReg th ren.ct T Γ i x Q μr ε), ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun Γ _ => by simp [remainderValueDExt, regionRemainderValue]

/-- **[P5.S.4] Converse of [P5.S.1].** For a target obeying H3 and H1 finiteness, at `ξ = 1`: if the
one-loop bound holds for every `k ≤ 2`, structure function, `x` and scales, with `C := coeff ren`, then the
summed dim-reg remainder is power suppressed ([P5.S.d1]). So, given [P4] and H1 finiteness, [P5.S.d1] and
the conclusion are equivalent. The case `k = 2` rests on the open case of [P4], as in [P5.S.1]. -/
theorem summedRemainderSuppressed_of_factorization (hξ : th.gaugeParam = 1)
    (ren : MSbarScheme th radialDimReg) (hren : ren.Valid) (T : TargetSubgraph th.nf)
    (hT : T.CollinearScaling) (hfin : ren.FiniteFor T 2)
    (H : ∀ k ≤ 2, ∀ (i : StructFn) (x : Ioo (0 : ℝ) 1) (μr μf : ℝ), 0 < μr → 0 < μf →
      ∃ (p : ℝ) (_ : 0 < p) (N : ℕ),
        (fun Q => F ren T k i x Q μr
            - (i.weight x : ℂ) * ∑ j ∈ Finset.range (k / 2 + 1), ∑ a : Parton th.nf,
                conv (coeff ren j i a (μr / Q) (μf / Q)) (pdf ren T (k - 2 * j) a μf μr) x)
          =O[atTop] (fun Q => (T.m / Q) ^ p * Real.log (Q / T.m) ^ N)) :
    SummedRemainderSuppressed ren T 2 := by
  intro k hk i x μr hμr
  obtain ⟨p, hp, N, hO⟩ := H k hk i x μr 1 hμr one_pos
  refine ⟨_, ⟨p, hp, N, hO⟩, ?_⟩
  filter_upwards [tendsto_sum_regionTermValue hξ ren hren T hT hfin hk hk i x hμr one_pos,
    eventually_gt_atTop (0 : ℝ)] with Q h2 hQ
  have hF := tendsto_nhds_limUnder (hfin.dis_finite k hk i x Q μr x.2.1 x.2.2 hQ hμr)
  refine (hF.sub h2).congr fun ε => ?_
  rw [← sum_regionTermValue_add_remainderValue ren T hk i x Q μr 1]
  ring

/-- **[P5.S.5] One-loop factorization from power counting per forward graph** (approved by the project
lead, 2026-12-28). The statement of [P5.1] with H4 and H5 replaced by [P5.S.d2]: for each forward graph
the dim-reg remainder, summed over its cuts, tends to a power-suppressed function of `Q`.

* Power counting is assumed here, not proved. Summed over all graphs the assumption is equivalent to the
  conclusion, given [P4], H1 finiteness and the UV comparison ([P5.S.1], [P5.S.4], [P5.S.h11]).
* H4 and H5 imply the assumption ([P5.S.3]). So [P5.1] follows ([P5.S.6]).
* The assumption does not ask for absolute integrability. H5 does, and it is expected to fail for targets
  with a `γ⁻` component that is not `0` at `k⁻ = 0` (B103: paper argument and model numerics). That such targets
  satisfy [P5.S.d2] is supported by model numerics only. Neither is proved in Lean.
* For the gluon-pair amplitudes of a target the values are expected to be `0`, by the scope of [GE.15]
  (paper argument, B135). The theorem then says nothing about the gluon channel.
* That the hypotheses hold together for a target with nonzero `F` is not proved ([P5.V] is open).

The case `k = 2` rests on the open case of [P4], as in [P5.1]. -/
theorem dis_factorization_oneLoop_of_graphRemainder {th : QCDTheory} (hξ : th.gaugeParam = 1)
    (ren : MSbarScheme th radialDimReg) (hren : ren.Valid) :
    ∃ C : ℕ → StructFn → Parton th.nf → ℝ → ℝ → CoeffFn, (∀ j i a rr rf, (C j i a rr rf).Regular) ∧
    ∀ (T : TargetSubgraph th.nf) (_ : T.CollinearScaling) (_ : ren.FiniteFor T 2)
      (_ : GraphRemainderSuppressed ren T 2),
    ∀ (k : ℕ) (_ : k ≤ 2) (i : StructFn) (x : Ioo (0 : ℝ) 1) (μr μf : ℝ) (_ : 0 < μr)
      (_ : 0 < μf),
    ∃ (p : ℝ) (_ : 0 < p) (N : ℕ),
      (fun Q => F ren T k i x Q μr
          - (i.weight x : ℂ) * ∑ j ∈ Finset.range (k / 2 + 1), ∑ a : Parton th.nf,
              conv (C j i a (μr / Q) (μf / Q)) (pdf ren T (k - 2 * j) a μf μr) x)
        =O[atTop] (fun Q => (T.m / Q) ^ p * Real.log (Q / T.m) ^ N) := by
  refine ⟨oneLoopCoeff ren, fun j i a rr rf => oneLoopCoeff_regular ren hren j i a rr rf,
    fun T hT hfin hW k hk i x μr μf hμr hμf => ?_⟩
  simpa only [sum_conv_oneLoopCoeff_eq ren T hk] using
    factorization_of_summedRemainderSuppressed hξ ren hren T hT hfin
      (summedRemainderSuppressed_of_graphRemainderSuppressed hξ ren hren T hT hfin hW) hk i x hμr hμf

/-- **[P5.S.6] The statement of [P5.1] from [P5.S.5] and [P5.S.3].** Same type as
`dis_factorization_oneLoop` (`Main.lean`), which keeps its own proof. -/
theorem dis_factorization_oneLoop_of_H4_H5 {th : QCDTheory} (hξ : th.gaugeParam = 1)
    (ren : MSbarScheme th radialDimReg) (hren : ren.Valid) : -- H2
    ∃ C : ℕ → StructFn → Parton th.nf → ℝ → ℝ → CoeffFn, -- chosen before the target
    (∀ j i a rr rf, (C j i a rr rf).Regular) ∧
    ∀ (T : TargetSubgraph th.nf) (_ : T.CollinearScaling) -- H3
      (_ : ren.FiniteFor T 2) -- H1 finiteness through one loop
      (hLR : LeadingRegions.InclusiveDIS ren T) -- H4
      (_ : ApproximatorBounds ren T hLR), -- H5
    ∀ (k : ℕ) (_ : k ≤ 2) (i : StructFn) (x : Ioo (0 : ℝ) 1) (μr μf : ℝ) (_ : 0 < μr)
      (_ : 0 < μf),
    ∃ (p : ℝ) (_ : 0 < p) (N : ℕ),
      (fun Q => F ren T k i x Q μr
          - (i.weight x : ℂ) * ∑ j ∈ Finset.range (k / 2 + 1), ∑ a : Parton th.nf,
              conv (C j i a (μr / Q) (μf / Q)) (pdf ren T (k - 2 * j) a μf μr) x)
        =O[atTop] (fun Q => (T.m / Q) ^ p * Real.log (Q / T.m) ^ N) := by
  obtain ⟨C, hC, h⟩ := dis_factorization_oneLoop_of_graphRemainder hξ ren hren
  exact ⟨C, hC, fun T hT hfin hLR hPC =>
    h T hT hfin (graphRemainderSuppressed_of_H4_H5 ren T hLR hPC)⟩

end DISFact
