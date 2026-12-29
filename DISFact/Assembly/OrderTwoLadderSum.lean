import DISFact.Assembly.OrderTwoLadderReduce
import DISFact.Assembly.OrderTwoLadderIntegral

/-!
# [P4.h11.c] The class sum of the ladder region `{T, x, y}`

The matching of the representatives [P4.h11.c3] and the class sum that follows from it with
[P4.h11.c2], [P4.h11.c4].
-/

namespace DISFact

open Classical Filter Topology

variable {nf : ℕ}

namespace OrderTwo

open CutGraph

variable {Γ : CutGraph nf}

/-! ### Matching of the representatives -/

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
set_option linter.constructorNameAsVariable false in
/-- **[P4.h11.c3] Matching of the representatives:** `T_{T,x,y}` of the DIS ladder is
`i.weight x ×` the Born coefficient `×` the PDF ladder. True because, for `Re ε < 0` and each `η > 0`,
both sides are the same integral over the target leg `p` and the gluon `l`: the hard factor is that of the
Born term [P4.h7.h13], evaluated at `p⁺ − l⁺ = xP⁺`, which is the pin [GE.E31]; the cut gluon gives
`π θ(l⁺)/l⁺`, both graphs have two loops, `gPower = 2`, the label factor `1/(5! 12!)`, and the chain
`γ^α k̸ (γ⁺/2) k̸ γ_α` with `k = p − l`. The DIS side has `p⁻, p_T` outside and `l⁺, l_T` inside
[GE.E29n], the PDF side `p⁺, p_T` outside and `p⁻, l_T` inside, so Fubini is needed, with the continued
`l_T` integral ([P0.d41] uses only `Re ε < 0`). Details: `NOTES/design-p4-k2-class.md`, section 5. -/
theorem evalD_ladder_top_eq_pdfLadder {th : QCDTheory} (ct : CounterTerms th.nf)
    (hξ : th.gaugeParam = 1) (T : TargetSubgraph th.nf) (hT : T.CollinearScaling)
    (f : Fin th.nf) (anti : Bool) {V₀ : Fin 5 → Fin (OrderTwoShape.ladder.graph f f anti).g.nV}
    (H₀ : HasSkel (OrderTwoShape.ladder.graph f f anti) V₀ (OrderTwoShape.ladder.flav f f) (OrderTwoShape.ladder.next anti)
      OrderTwoShape.ladder.joined
      ![true, true, false, OrderTwoShape.ladder.sides.1, OrderTwoShape.ladder.sides.2])
    (i : StructFn) (x : Set.Ioo (0 : ℝ) 1) (μ : ℝ) {Q : ℝ} (hQ : Q ≠ 0) :
    ∀ᶠ ε in 𝓝[≠] (0 : ℂ),
      GE.evalD radialDimReg (Finsupp.linearCombination ℂ (approxTerm (skelSet V₀ (true, true)))
        (GE.disExpr th ct T (OrderTwoShape.ladder.graph f f anti) i x Q μ)) ε =
      (i.weight x : ℂ) * (((th.charge f : ℂ) ^ 2 * (if i = .F1 then 1 / 2 else 1)) *
        pdfGraphValue th radialDimReg ct T (ladderParton f anti) (pdfLadder f anti) x μ ε) := by
  have h := evalD_ladder_top_of_integral ct T f anti H₀ i x μ Q
    (C := (i.weight x : ℂ) * ((th.charge f : ℂ) ^ 2 * (if i = .F1 then 1 / 2 else 1)))
    fun R k j R₂ w s a b c h₁ h₂ hc hcs => ⟨min 1 (hT.topPower - 3), lt_min one_pos (sub_pos.2 hT.three_lt_topPower),
        fun z hz hre => by
      filter_upwards [self_mem_nhdsWithin] with η hη
      exact topValue_eq_pdfValue (GE.disKin th ct T i x Q μ) (pdfKin th ct T (ladderParton f anti) x μ) rfl rfl rfl
        hT x.2.1 hQ h₁ h₂ hc hcs hη hre ((mem_ball_zero_iff.1 hz).trans_le (min_le_left _ _)) ((mem_ball_zero_iff.1 hz).trans_le (min_le_right _ _))⟩
  filter_upwards [h] with ε hε
  exact hε.trans (mul_assoc _ _ _)

/-! ### The class sum -/

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
set_option linter.constructorNameAsVariable false in
/-- **[P4.h11.c] Matching of the ladder class:** the region terms `{T, x, y}` of all labellings of the
DIS ladder sum to `i.weight x ×` Born `×` the sum over the labellings of the PDF ladder. Uses [P4.h11.c3]. -/
theorem sum_ladder_top_eq_pdfLadder {th : QCDTheory} (ct : CounterTerms th.nf)
    (hξ : th.gaugeParam = 1) (T : TargetSubgraph th.nf) (hT : T.CollinearScaling)
    (f : Fin th.nf) (anti : Bool) (i : StructFn) (x : Set.Ioo (0 : ℝ) 1) (μ : ℝ) {Q : ℝ}
    (hQ : Q ≠ 0) :
    ∀ᶠ ε in 𝓝[≠] (0 : ℂ),
      (∑ Γ ∈ CtGraphs.labellings (OrderTwoShape.ladder.graph f f anti),
        ∑ R ∈ (Finset.univ : Finset (Region Γ)).filter (fun R => R.A.card = 3),
          GE.evalD radialDimReg (regionTermExpr th ct T Γ i x Q μ R) ε) =
      ((i.weight x : ℂ) * ((th.charge f : ℂ) ^ 2 * (if i = .F1 then 1 / 2 else 1))) *
        ∑ Γ ∈ CtGraphs.labellings (pdfLadder f anti),
          pdfGraphValue th radialDimReg ct T (ladderParton f anti) Γ x μ ε := by
  obtain ⟨-, V₀, H₀⟩ := OrderTwoShape.ladder.graph_spec f f anti
  have h2 : ∀ᶠ ε in 𝓝[≠] (0 : ℂ), ∀ Γ ∈ CtGraphs.labellings (pdfLadder f anti),
      pdfGraphValue th radialDimReg ct T (ladderParton f anti) Γ x μ ε =
        pdfGraphValue th radialDimReg ct T (ladderParton f anti) (pdfLadder f anti) x μ ε :=
    (Filter.eventually_all_finset _).2 fun Γ hΓ =>
      pdfGraphValue_ladder_relabel ct hξ T hT f anti hΓ x μ
  filter_upwards [ladder_top_class ct hξ T hT f anti H₀ i x μ hQ, h2,
    evalD_ladder_top_eq_pdfLadder ct hξ T hT f anti H₀ i x μ hQ] with ε h1 h2 h3
  exact sum_eq_mul_sum_of_const _ _ (card_labellings_ladder_eq f f anti) _ _ h1 h2
    (h3.trans (mul_assoc _ _ _).symm)

end OrderTwo

end DISFact
