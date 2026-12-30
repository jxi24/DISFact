import DISFact.Assembly.GraphRemainder
import DISFact.Assembly.OrderTwoMatchingLimit

/-!
# Chapter 8: `dis_finite` at `k = 2` from the PDFs and the graph remainders ([P5.V.1], task R)

`NOTES/plan-nonvacuity.md`, section 5. Since [P4] is proved at finite `ε`, finiteness of the DIS sum at order
`g_s²` is not a separate calculation: it follows from `pdf_finite` at the same order and from a limit of the remainder.

* [P5.V.1.R1]–[P5.V.1.R4]: the UV values [R.15a.d1], summed over all graphs, have a limit at every `Q > 0`. The only part of
  H1 that is used is `se_finite`, given as the hypothesis `hse`. [P5.S.h11] has the same content for large `Q`, with all of H1.
* [P5.V.1.R5]: `dis_finite` at `k = 2` from the summed remainder; [P5.V.1.R6]: from the remainders per forward graph,
  the quantities in `GraphRemainderSuppressed`.

Nothing here uses H1 as an assumption on the DIS sum, [P5.S.4] or [P5.S.5]. [P5.V.1.R2] and [P5.V.1.R3] repeat proofs of
[R.15a.3.p2.v185] and [R.15a.3.E.h2n16], which are stated for large `Q` and with all of H1.
-/

namespace DISFact.CtGraphs

open DISFact.GE DISFact.CatEarsResidue MeasureTheory Filter Topology Set

variable {th : QCDTheory}

/-- **[P5.V.1.R1] The counterterms from `se_finite` alone:** for a valid scheme with finite one-loop quark
self-energies the current and quark field counterterms of all flavors are `δ₂` near `ε = 0`. -/
theorem eventually_ct_eq_msbarDelta2_of_se (ren : MSbarScheme th radialDimReg) (hren : ren.Valid)
    (hse : ∀ (f : Fin th.nf) (p2 μr : ℝ), p2 < 0 → 0 < μr →
      ∃ L, Tendsto (fun ε => quarkSelfEnergy th radialDimReg ren.ct f p2 μr ε) (𝓝[≠] 0) (𝓝 L)) :
    ∀ᶠ ε in 𝓝[≠] (0 : ℂ), ∀ f : Fin th.nf, ren.ct (.ctCurrent f 1) ε = SE.msbarDelta2 th.gaugeParam ε ∧
      ren.ct (.ctQuark f 1) ε = SE.msbarDelta2 th.gaugeParam ε := by
  refine Filter.eventually_all.2 fun f => ?_
  filter_upwards [SE.ct_ctQuark_eq_msbarDelta2 ren hren f (p2 := -1) (μ := 1) (by norm_num) one_pos
    (hse f (-1) 1 (by norm_num) one_pos), hren.ct_ward f] with ε h1 h2
  exact ⟨h2.trans h1, h1⟩

/-- **[P5.V.1.R2] The vertex side at one `Q`:** the pole form in `VertexSide` [R.15a.3.p2.v138a] for each `Q` at which the four vertex
graphs of each flavor have their input [R.15a.3.p2.v185]. -/
theorem vertexSide_at (ren : MSbarScheme th radialDimReg) (T : TargetSubgraph th.nf) (i : StructFn)
    (x : Ioo (0 : ℝ) 1) {Q μr : ℝ} (hμ : 0 < μr) (hQ : ∀ f c, VertexInput ren.ct T i x Q μr f c) :
    ∃ a : ℂ,
      (Real.pi : ℂ) * a = FR.CF * ∑ f, 2 * ((Nat.factorial 3 * Nat.factorial 6 : ℕ) : ℂ) * bornSub ren.ct T f i x Q μr 0 ∧
      ∀ᶠ ε in 𝓝[≠] (0 : ℂ),
        ∑ Γ ∈ ((disGraphs th.nf 2).filter (fun Γ => Keep Γ)).filter (fun Γ => ¬ StruckClass Γ),
            remainderUVValueD radialDimReg th ren.ct T Γ i x Q μr ε =
          CatEarsResidue.poleFactor ε / ε * a +
            ∑ p ∈ (Finset.univ : Finset (Fin th.nf)) ×ˢ curIdx, ∑ Γ ∈ labellings (repAll p.1 p.2),
              remainderUVValueD radialDimReg th ren.ct T Γ i x Q μr ε := by
  let N : ℂ := ((Nat.factorial 5 * Nat.factorial 12 : ℕ) : ℂ)
  refine ⟨∑ p ∈ (Finset.univ : Finset (Fin th.nf)) ×ˢ (Finset.univ : Finset (Fin 4)),
    N * vtxResidue ren.ct T (vtxFlow p.2) p.1 i x Q μr, ?_, ?_⟩
  · have hN : N ≠ 0 := Nat.cast_ne_zero.2 (Nat.mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _))
    rw [Finset.sum_product, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [Fin.sum_univ_four]
    have hb := bornSub1_add ren.ct T f i x Q μr 0
    simp only [vtxResidue, vtxFlow]
    generalize bornSub1 ren.ct T true f i x Q μr 0 = b1 at hb ⊢
    generalize bornSub1 ren.ct T false f i x Q μr 0 = b2 at hb ⊢
    generalize bornSub ren.ct T f i x Q μr 0 = b0 at hb ⊢
    change (Real.pi : ℂ) * (N * ((Real.pi : ℂ)⁻¹ * (FR.CF * _ / N) * b1) + N * ((Real.pi : ℂ)⁻¹ * (FR.CF * _ / N) * b2) +
      N * ((Real.pi : ℂ)⁻¹ * (FR.CF * _ / N) * b1) + N * ((Real.pi : ℂ)⁻¹ * (FR.CF * _ / N) * b2)) = _
    clear_value N
    exact vertex_const hN hb
  · have hv : ∀ᶠ ε in 𝓝[≠] (0 : ℂ), ∀ p : Fin th.nf × Fin 4, ∀ Γ ∈ labellings (repVtx p.1 p.2),
        remainderUVValueD radialDimReg th ren.ct T Γ i x Q μr ε =
          poleFactor ε / ε * vtxResidue ren.ct T (vtxFlow p.2) p.1 i x Q μr :=
      Filter.eventually_all.2 fun p => (Filter.eventually_all_finset _).2 fun Γ hΓ => (hQ p.1 p.2).value hμ Γ hΓ
    filter_upwards [hv] with ε hε
    rw [sum_keep_eq_sum_vertexClass (fun Γ => remainderUVValueD radialDimReg th ren.ct T Γ i x Q μr ε)]
    · congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.sum_congr rfl (hε p), Finset.sum_const, nsmul_eq_mul, card_repVtx]
      ring
    · intro Γ hΓ h1 h2
      obtain ⟨hD, hns⟩ := Finset.mem_filter.mp hΓ
      obtain ⟨hD, hk⟩ := Finset.mem_filter.mp hD
      exact congrFun (remainderUVValueD_eq_zero_of_not_vertexClass ren.ct T hD hk hns
        (fun hex => hex.elim fun f hf => not_vertexClass_of_reps Γ f (h1 f) (h2 f) hf) i x Q μr) ε

open Classical in
/-- **[P5.V.1.R3] The other graphs at one `Q`:** the UV values of the graphs that fail `Keep` add up to a function with a limit, from the
counterterm of [P5.V.1.R1]. The proof is that of [R.15a.3.E.h2n16]. -/
theorem tendsto_sum_notKeep_of_ct (hξ : th.gaugeParam = 1)
    (ren : MSbarScheme th radialDimReg) (T : TargetSubgraph th.nf) (hT : T.CollinearScaling)
    (hct : ∀ᶠ ε in 𝓝[≠] (0 : ℂ), ∀ f : Fin th.nf, ren.ct (.ctCurrent f 1) ε = SE.msbarDelta2 1 ε)
    (i : StructFn) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) {Q μr : ℝ} (hQ : Q ≠ 0) (hμ : 0 < μr) :
    Tendsto (fun ε => ∑ Γ ∈ (disGraphs th.nf 2).filter (fun Γ => ¬ Keep Γ),
        remainderUVValueD radialDimReg th ren.ct T Γ i x Q μr ε) (𝓝[≠] 0)
      (𝓝 (-FR.CF * ∑ f : Fin th.nf, ∑ g : Fin th.nf, ((Nat.factorial 3 * Nat.factorial 8 : ℕ) : ℂ) *
        ((match i with | .F1 => 1 | .F2 => f2Ratio (disKin th ren.ct T .F1 x Q μr)) *
          catEarsTreeValueFG th ren.ct T f g .F1 x Q μr))) := by
  set r := f2Ratio (disKin th ren.ct T .F1 x Q μr) with hr
  let N : ℂ := ((Nat.factorial 3 * Nat.factorial 8 : ℕ) : ℂ)
  let V : Fin th.nf → Fin th.nf → StructFn → ℂ := fun f g j => catEarsTreeValueFG th ren.ct T f g j x Q μr
  let W : ℂ → ℂ := fun ε => ∑ f : Fin th.nf, ∑ g : Fin th.nf, N * s8Value i r ε (V f g .F1) (V f g .F2)
  let v : Fin th.nf × Fin th.nf × Bool → ℂ := fun p =>
    n1ClassResidue th ren.ct T i x Q μr p.1 p.2.1 p.2.2
  let a : ℂ := ∑ p, ((Nat.factorial 5 * Nat.factorial 14 : ℕ) : ℂ) * v p
  have hW : HasDerivAt W (∑ f : Fin th.nf, ∑ g : Fin th.nf, N *
      ((match i with | .F1 => 1 | .F2 => r) * V f g .F1)) 0 :=
    HasDerivAt.fun_sum fun f _ => HasDerivAt.fun_sum fun g _ => (hasDerivAt_s8Value i r _ _).const_mul N
  have hW0 : W 0 = ∑ f : Fin th.nf, ∑ g : Fin th.nf, N * V f g i := by
    refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun g _ => ?_
    match i with
    | .F1 =>
      change N * (2 / ((4 - 2 * (0 : ℂ)) - 2) * V f g .F1) = N * V f g .F1
      norm_num
    | .F2 =>
      change N * (r * (2 / ((4 - 2 * (0 : ℂ)) - 2) - 1) * V f g .F1 + V f g .F2) = N * V f g .F2
      norm_num
  have hres : (Real.pi : ℂ) * a = ((1 : ℝ) : ℂ) * FR.CF * W 0 := by
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
    have h5 : ((Nat.factorial 5 * Nat.factorial 14 : ℕ) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.2 (Nat.mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _))
    simp only [a, hW0, Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun g _ => ?_
    simp only [Fintype.sum_bool, v, n1ClassResidue, n1Residue, V, N]
    rw [catEarsTreeValueFG_eq_cut_add_cut th ren.ct T hT f g i hx0 hx1 Q μr]
    generalize ((Nat.factorial 5 * Nat.factorial 14 : ℕ) : ℂ) = M at *
    generalize ((Nat.factorial 3 * Nat.factorial 8 : ℕ) : ℂ) = M'
    push_cast
    field_simp
    ring
  have hlim := tendsto_pair 1 a hW.differentiableAt hres
  rw [hW.deriv] at hlim
  have hord : ∀ᶠ ε in 𝓝[≠] (0 : ℂ), ∀ p : Fin th.nf × Fin th.nf × Bool, ∀ Γ ∈ labellings (n1Rep p.1 p.2.1 p.2.2),
      remainderUVValueD radialDimReg th ren.ct T Γ i x Q μr ε = poleFactor ε / ε * v p :=
    Filter.eventually_all.2 fun p => (Filter.eventually_all_finset _).2 fun Γ hΓ =>
      n1Rep_remainderUVValueD_eventually (n1Entry th.nf) hξ ren.ct T hT i hx0 hx1 hQ hμ p.1 p.2.1 p.2.2 Γ hΓ
  refine Tendsto.congr' ?_ (by simpa [N, V] using hlim)
  filter_upwards [eventually_sum_notKeep_remainderUVValueD_two_eq ren.ct T hT i hx0 hx1 Q μr, hord, hct]
    with ε h1 h2 h3
  rw [h1, sum_n1Rep _ (mem_ordinary_iff (n1Entry th.nf)) _ (fun p => poleFactor ε / ε * v p) h2, add_comm]
  congr 1
  · simp only [W, Finset.mul_sum, h3]
    rfl
  · simp only [a, Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ => by ring

end DISFact.CtGraphs

namespace DISFact

open Filter Set Topology CtGraphs CtStruck

variable {th : QCDTheory}

/-- **[P5.V.1.R4] The UV values summed over all graphs have a limit at every `Q > 0`**, for `k ≤ 2` at `ξ = 1`, from H2, H3 and
`se_finite`. It states no bound in `Q`; for that see [P5.S.h11]. -/
theorem exists_tendsto_sum_remainderUVValueD_of_se (hξ : th.gaugeParam = 1)
    (ren : MSbarScheme th radialDimReg) (hren : ren.Valid)
    (hse : ∀ (f : Fin th.nf) (p2 μr : ℝ), p2 < 0 → 0 < μr →
      ∃ L, Tendsto (fun ε => quarkSelfEnergy th radialDimReg ren.ct f p2 μr ε) (𝓝[≠] 0) (𝓝 L))
    (T : TargetSubgraph th.nf) (hT : T.CollinearScaling)
    {k : ℕ} (hk : k ≤ 2) (i : StructFn) (x : Ioo (0 : ℝ) 1) {Q μr : ℝ} (hQ : 0 < Q) (hμr : 0 < μr) :
    ∃ L, Tendsto (fun ε => ∑ Γ ∈ disGraphs th.nf k,
      remainderUVValueD radialDimReg th ren.ct T Γ i x Q μr ε) (𝓝[≠] 0) (𝓝 L) := by
  rcases Nat.lt_or_ge k 2 with hk2 | hk2
  · refine ⟨0, tendsto_const_nhds.congr fun ε => ?_⟩
    refine (Finset.sum_eq_zero fun Γ hΓ => ?_).symm
    rw [remainderUVValueD_eq_zero_of_lowOrder radialDimReg ren.ct T (by omega) hΓ i x Q μr]
    rfl
  obtain rfl : k = 2 := le_antisymm hk hk2
  have hct := eventually_ct_eq_msbarDelta2_of_se ren hren hse
  rw [hξ] at hct
  have hd : ∀ M : ℂ, DifferentiableAt ℂ (fun ε => ∑ f, M * bornSub ren.ct T f i x Q μr ε) 0 := fun M =>
    (HasDerivAt.fun_sum fun f _ => (hasDerivAt_bornSub ren.ct T hT f i x.2.1 x.2.2 hQ.ne' μr).const_mul M).differentiableAt
  -- the vertex class
  obtain ⟨a₁, ha₁, hs₁⟩ := vertexSide_at ren T i x hμr fun f => vertexInput_all hξ ren.ct T f i x.2.1 x.2.2 hQ.ne' μr
  have h₁ := CatEarsResidue.tendsto_pair 1 a₁ (hd (2 * ((Nat.factorial 3 * Nat.factorial 6 : ℕ) : ℂ)))
    (by rw [ha₁, Complex.ofReal_one, one_mul])
  -- the struck-line class
  obtain ⟨a₂, ha₂, hs₂⟩ := sum_seStruck hξ ren.ct T i x Q hμr
  have h₂ := CatEarsResidue.tendsto_pair 1 a₂ (hd (-((Nat.factorial 3 * Nat.factorial 6 : ℕ) : ℂ))) (by
    rw [ha₂, Complex.ofReal_one, one_mul]
    simp only [neg_mul, Finset.sum_neg_distrib, mul_neg])
  -- the graphs that fail `Keep`
  have h₃ := tendsto_sum_notKeep_of_ct hξ ren T hT (hct.mono fun ε h f => (h f).1) i x.2.1 x.2.2 hQ.ne' hμr
  refine ⟨_, ((h₂.add h₁).add h₃).congr' ?_⟩
  filter_upwards [hct, hs₁, hs₂] with ε hc e1 e2
  rw [← Finset.sum_filter_add_sum_filter_not (disGraphs th.nf 2) (fun Γ => Keep Γ),
    ← Finset.sum_filter_add_sum_filter_not ((disGraphs th.nf 2).filter fun Γ => Keep Γ) (fun Γ => StruckClass Γ),
    e1, sum_struckClass_eq, e2]
  congr 2
  · congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [sum_ctStruck_flavour hξ, (hc f).2]
  · congr 1
    rw [Finset.sum_product, Finset.mul_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [sum_ctCurrent_flavour, (hc f).1]

/-- **[P5.V.1.R5] `dis_finite` at `k = 2` from the PDFs and the summed remainder**, at each `Q > 0`: if the renormalized PDFs at
order two have limits at `ξ = x` and the remainders summed over all graphs have a limit, then the DIS sum has a limit. -/
theorem dis_finite_two_of_summedRemainder (hξ : th.gaugeParam = 1) (ren : MSbarScheme th radialDimReg) (hren : ren.Valid)
    (T : TargetSubgraph th.nf) (hT : T.CollinearScaling) (i : StructFn) (x : Ioo (0 : ℝ) 1) {Q μr : ℝ}
    (hQ : 0 < Q) (hμ : 0 < μr)
    (hpdf : ∀ a, ∃ L, Tendsto (fun ε => ren.pdfRenEps T 2 a μr μr ε x) (𝓝[≠] 0) (𝓝 L))
    (hrem : ∃ L, Tendsto (fun ε => ∑ Γ ∈ disGraphs th.nf 2, regionRemainderValue ren T Γ i x Q μr ε) (𝓝[≠] 0) (𝓝 L)) :
    ∃ L, Tendsto (ren.disSum T 2 i x Q μr) (𝓝[≠] 0) (𝓝 L) := by
  choose Lp hLp using hpdf
  obtain ⟨Lr, hLr⟩ := hrem
  have h1 := FiniteEps.sum_regionTermValue_two_finiteEps ren T i hren hξ hT x hQ hμ μr
    (fun f anti m s _ => WilsonOne.regionXClass i ren.ct hξ T hT μr x.2.1 x.2.2 hQ f anti m s)
    (fun f anti c => OrderTwo.regionWClass_of_poleRegular ren.ct T
      (OrderTwo.twoGluonPoleRegular_of_collinearScaling hT) i x.2.1 x.2.2 hQ.ne' μr f anti c)
  have h2 : ∀ p : Fin th.nf × Bool, Tendsto (fun ε => conv (HardKernel.hardKernel i μr μr (Q ^ 2) ε)
      (ren.pdfBare T 0 (if p.2 then .antiquark p.1 else .quark p.1) μr ε) x) (𝓝[≠] 0)
      (𝓝 (conv (HardKernel.hardLimit i (Real.log (Q ^ 2 / μr ^ 2)))
        (pdf ren T 0 (if p.2 then .antiquark p.1 else .quark p.1) μr μr) x)) := fun p => by
    refine (HardKernel.tendsto_conv_hardKernel_treePdf i ren hren T hT p.1 p.2 hμ hμ (by positivity) x.2).congr fun ε => ?_
    have e := pdfBare_tree_eq_pdf ren hren T p.1 p.2 μr μr ε
    unfold orderOneParton at e
    rw [e]
  refine ⟨_, Tendsto.congr (fun ε => sum_regionTermValue_add_remainderValue ren T le_rfl i x Q μr μr ε)
    (Tendsto.add (Tendsto.congr' (h1.mono fun _ h => h.symm)
      ((((tendsto_finsetSum _ fun a _ => (hLp a).const_mul _).add
        (tendsto_finsetSum _ fun p _ => (h2 p).const_mul _))).const_mul _)) hLr)⟩

/-- **[P5.V.1.R6] `dis_finite` at `k = 2` from the PDFs, `se_finite` and the remainder of each forward graph**, at each `Q > 0`.
The hypothesis `hG` is on the cut sums that `GraphRemainderSuppressed` [P5.S.d2] uses. So one limit per forward graph,
at every `Q > 0`, serves both H1 and the power counting. -/
theorem dis_finite_two_of_graphRemainder (hξ : th.gaugeParam = 1) (ren : MSbarScheme th radialDimReg) (hren : ren.Valid)
    (hse : ∀ (f : Fin th.nf) (p2 μr : ℝ), p2 < 0 → 0 < μr →
      ∃ L, Tendsto (fun ε => quarkSelfEnergy th radialDimReg ren.ct f p2 μr ε) (𝓝[≠] 0) (𝓝 L))
    (T : TargetSubgraph th.nf) (hT : T.CollinearScaling) (i : StructFn) (x : Ioo (0 : ℝ) 1) {Q μr : ℝ}
    (hQ : 0 < Q) (hμ : 0 < μr)
    (hpdf : ∀ a, ∃ L, Tendsto (fun ε => ren.pdfRenEps T 2 a μr μr ε x) (𝓝[≠] 0) (𝓝 L))
    (hG : ∀ G ∈ forwardGraphs th.nf 2, ∃ L, Tendsto (fun ε => ∑ s ∈ cutsOf th.nf 2 G,
      remainderValueDExt radialDimReg th ren.ct T ⟨G, s⟩ i x Q μr ε) (𝓝[≠] 0) (𝓝 L)) :
    ∃ L, Tendsto (ren.disSum T 2 i x Q μr) (𝓝[≠] 0) (𝓝 L) := by
  choose! L hL using hG
  obtain ⟨L₁, h₁⟩ := exists_tendsto_sum_remainderUVValueD_of_se hξ ren hren hse T hT le_rfl i x hQ hμ
  refine dis_finite_two_of_summedRemainder hξ ren hren T hT i x hQ hμ hpdf
    ⟨_, ((tendsto_finsetSum _ hL).add h₁).congr fun ε => ?_⟩
  rw [← sum_disGraphs_eq_sum_forwardGraphs th.nf 2
    (fun Γ => remainderValueDExt radialDimReg th ren.ct T Γ i x Q μr ε), ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun Γ _ => by simp [remainderValueDExt, regionRemainderValue]

end DISFact
