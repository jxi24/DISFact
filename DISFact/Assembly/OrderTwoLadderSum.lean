import DISFact.Assembly.OrderTwoLadderTop

/-!
# [P4.h11.c] The class sum of the ladder region `{T, x, y}`

Relabelling invariance [P4.h11.c1], the open value lemmas [P4.h11.c2], [P4.h11.c3], and the class sum that follows from them.
-/

namespace DISFact

open Classical Filter Topology

variable {nf : ℕ}

namespace OrderTwo

open CutGraph

variable {Γ : CutGraph nf}

/-! ### Values: the open lemmas -/

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
set_option linter.constructorNameAsVariable false in
/-- **[P4.h11.c1] Relabelling invariance of the region term `T_{T,x,y}` of the ladder.** Two
labellings have the same value near `ε = 0`. True because the spanning tree [GE.7b6] first follows the
quark line `x c c' y` off the target, so for every labelling the loop variables are the target leg `p` and
the gluon `l`, up to signs and order; the change of variables has determinant `±1` and keeps the outer
`(p⁻, p_T)` and the inner `(l⁺, l_T)` of [GE.E29n]. The photon momentum runs through the line `c c'` only
([GE.7c'], a path of length one), so the cut gluon does not carry it and the choice of B126 does not
matter here. Model at `k = 1`: [P4.h8.r1]. -/
theorem evalD_ladder_top_relabel {th : QCDTheory} (ct : CounterTerms th.nf)
    (hξ : th.gaugeParam = 1) (T : TargetSubgraph th.nf) (hT : T.CollinearScaling)
    {Γ Γ₀ : CutGraph th.nf} (f : Fin th.nf) (anti : Bool) (hD : Γ.IsDIS) (hD₀ : Γ₀.IsDIS)
    {V : Fin 5 → Fin Γ.g.nV} {V₀ : Fin 5 → Fin Γ₀.g.nV}
    (H : HasSkel Γ V (OrderTwoShape.ladder.flav f f) (OrderTwoShape.ladder.next anti)
      OrderTwoShape.ladder.joined
      ![true, true, false, OrderTwoShape.ladder.sides.1, OrderTwoShape.ladder.sides.2])
    (H₀ : HasSkel Γ₀ V₀ (OrderTwoShape.ladder.flav f f) (OrderTwoShape.ladder.next anti)
      OrderTwoShape.ladder.joined
      ![true, true, false, OrderTwoShape.ladder.sides.1, OrderTwoShape.ladder.sides.2])
    (i : StructFn) (x : Set.Ioo (0 : ℝ) 1) (μ : ℝ) {Q : ℝ} (hQ : Q ≠ 0) :
    ∀ᶠ ε in 𝓝[≠] (0 : ℂ),
      GE.evalD radialDimReg (Finsupp.linearCombination ℂ (approxTerm (skelSet V (true, true)))
        (GE.disExpr th ct T Γ i x Q μ)) ε =
      GE.evalD radialDimReg (Finsupp.linearCombination ℂ (approxTerm (skelSet V₀ (true, true)))
        (GE.disExpr th ct T Γ₀ i x Q μ)) ε := by
  obtain ⟨σV, σH, h⟩ := evalD_ladder_of_skel ct T i x Q μ hD.wf H
  obtain ⟨τV, τH, h₀⟩ := evalD_ladder_of_skel ct T i x Q μ hD₀.wf H₀
  exact Filter.Eventually.of_forall fun ε =>
    (h ε).trans ((evalD_ladder_relabel_eq σV τV σH τH ct T i x Q μ ε).trans (h₀ ε).symm)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
set_option linter.constructorNameAsVariable false in
/-- **[P4.h11.c2] (TODO) Relabelling invariance of the PDF ladder.** For every labelling the loop
variables are the cut Wilson line, pinned at `ξP⁺`, and either a target leg or the gluon; [GE.E29m] moves
the second one so that the target leg is fixed, hence the value is the same integral. Model at `k = 1`:
[P4.h8.r2]. -/
theorem pdfGraphValue_ladder_relabel {th : QCDTheory} (ct : CounterTerms th.nf)
    (hξ : th.gaugeParam = 1) (T : TargetSubgraph th.nf) (hT : T.CollinearScaling)
    (f : Fin th.nf) (anti : Bool) {Γ : CutGraph th.nf}
    (hΓ : Γ ∈ CtGraphs.labellings (pdfLadder f anti)) (x : Set.Ioo (0 : ℝ) 1) (μ : ℝ) :
    ∀ᶠ ε in 𝓝[≠] (0 : ℂ),
      pdfGraphValue th radialDimReg ct T (ladderParton f anti) Γ x μ ε =
        pdfGraphValue th radialDimReg ct T (ladderParton f anti) (pdfLadder f anti) x μ ε := by
  sorry

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
set_option linter.constructorNameAsVariable false in
/-- **[P4.h11.c3] (TODO) Matching of the representatives:** `T_{T,x,y}` of the DIS ladder is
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
  sorry

/-! ### The class sum -/

/-- **[P4.h11.b6]** A relabelling of a representative [P4.h10.a.d6] is a DIS graph. -/
theorem isDIS_of_mem_labellings {S : OrderTwoShape} {f f' : Fin nf} {anti : Bool}
    (h : Γ ∈ CtGraphs.labellings (S.graph f f' anti)) : Γ.IsDIS :=
  ((Set.Finite.mem_toFinset _).mp
    (labellings_subset (S.graph_mem_disGraphs f f' anti) h)).1

/-- **[P4.h11.b7]** Two classes of equal size with constant values `C b` and `b`. -/
theorem sum_eq_mul_sum_of_const {α β : Type*} (s : Finset α) (t : Finset β) (hst : s.card = t.card)
    (u : α → ℂ) (v : β → ℂ) {a b C : ℂ} (hu : ∀ y ∈ s, u y = a) (hv : ∀ y ∈ t, v y = b)
    (h : a = C * b) : ∑ y ∈ s, u y = C * ∑ y ∈ t, v y := by
  rw [Finset.sum_congr rfl hu, Finset.sum_congr rfl hv, Finset.sum_const, Finset.sum_const, hst, h,
    nsmul_eq_mul, nsmul_eq_mul]
  ring

/-- **[P4.h11.b8]** The DIS ladder and the PDF ladder have the same number of labellings. -/
theorem card_labellings_ladder_eq (f f' : Fin nf) (anti : Bool) :
    (CtGraphs.labellings (OrderTwoShape.ladder.graph f f' anti)).card =
      (CtGraphs.labellings (pdfLadder f anti)).card :=
  (card_labellings_ladder f f' anti).trans (card_labellings_pdfLadder f anti).symm

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
set_option linter.constructorNameAsVariable false in
/-- **[P4.h11.c4]** The region terms `{T, x, y}` of all labellings of the DIS ladder have the value of the
representative. Rests on [P4.h11.c1]. -/
theorem ladder_top_class {th : QCDTheory} (ct : CounterTerms th.nf)
    (hξ : th.gaugeParam = 1) (T : TargetSubgraph th.nf) (hT : T.CollinearScaling)
    (f : Fin th.nf) (anti : Bool) {V₀ : Fin 5 → Fin (OrderTwoShape.ladder.graph f f anti).g.nV}
    (H₀ : HasSkel (OrderTwoShape.ladder.graph f f anti) V₀ (OrderTwoShape.ladder.flav f f)
      (OrderTwoShape.ladder.next anti) OrderTwoShape.ladder.joined
      ![true, true, false, OrderTwoShape.ladder.sides.1, OrderTwoShape.ladder.sides.2])
    (i : StructFn) (x : Set.Ioo (0 : ℝ) 1) (μ : ℝ) {Q : ℝ} (hQ : Q ≠ 0) :
    ∀ᶠ ε in 𝓝[≠] (0 : ℂ),
      ∀ Γ ∈ CtGraphs.labellings (OrderTwoShape.ladder.graph f f anti),
        (∑ R ∈ (Finset.univ : Finset (Region Γ)).filter (fun R => R.A.card = 3),
          GE.evalD radialDimReg (regionTermExpr th ct T Γ i x Q μ R) ε) =
        GE.evalD radialDimReg (Finsupp.linearCombination ℂ
          (approxTerm (skelSet V₀ (true, true)))
          (GE.disExpr th ct T (OrderTwoShape.ladder.graph f f anti) i x Q μ)) ε := by
  have hD₀ : (OrderTwoShape.ladder.graph f f anti).IsDIS :=
    ((Set.Finite.mem_toFinset _).mp (OrderTwoShape.ladder.graph_mem_disGraphs f f anti)).1
  refine (Filter.eventually_all_finset _).2 fun Γ hΓ => ?_
  have hD : Γ.IsDIS := isDIS_of_mem_labellings hΓ
  obtain ⟨V, H⟩ := hasSkel_of_mem_labellings hΓ
  filter_upwards [evalD_ladder_top_relabel ct hξ T hT f anti hD hD₀ H H₀ i x μ hQ] with ε hε
  rw [sum_region_card_three hD H, regionTermExpr_ladder_top ct T hD H i x Q μ, hε]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
set_option linter.constructorNameAsVariable false in
/-- **[P4.h11.c] Matching of the ladder class:** the region terms `{T, x, y}` of all labellings of the
DIS ladder sum to `i.weight x ×` Born `×` the sum over the labellings of the PDF ladder. Rests on the
(TODO) lemmas [P4.h11.c1], [P4.h11.c2], [P4.h11.c3]. -/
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
