import DISFact.Assembly.OrderTwoLadderClass

/-!
# [P4.h11.c3] The matching of the ladder as an identity of two explicit integrals

Both values are continued limits of explicit integrals ([P4.h11.c1.v6], [P4.h11.c2.v10]). The matching of
the representatives follows from the identity of these integrals for `Re ε < 0` near `0` and small `η`. This
identity is a hypothesis here; it is the open part of [P4.h11.c3].
-/

namespace DISFact

open Classical Filter Topology

variable {nf : ℕ}

namespace OrderTwo

open CutGraph GE

/-- **[P4.h11.c3.a]** The continued limit [P0.d41] of a constant multiple; the constant may be `0`. -/
theorem limCont_const_mul {v w : ℝ → ℂ → ℂ} {C : ℂ} {r : ℝ}
    (h : ∀ z ∈ Metric.ball (0 : ℂ) r, z.re < 0 → ∀ᶠ η in 𝓝[>] (0 : ℝ), v η z = C * w η z) {ε : ℂ}
    (hε : ε ∈ Metric.ball (0 : ℂ) r) : DR.limCont v ε = C * DR.limCont w ε := by
  by_cases hC : C = 0
  · subst hC
    have hv : DR.IsLimCont v (fun _ => 0) r := by
      refine ⟨fun z _ => analyticAt_const.meromorphicNFAt, fun z hz hre => ?_⟩
      refine (tendsto_const_nhds (x := (0 : ℂ))).congr' ((h z hz hre).mono fun η hη => ?_)
      exact (hη.trans (zero_mul _)).symm
    rw [DR.limCont_eq hv (mem_ball_zero_iff.1 hε), zero_mul]
  · exact limCont_eq_mul (C := fun _ => C) (fun z _ => analyticAt_const) (fun _ _ => hC) h hε

/-- **[P4.h11.c3.b]** The ladder and the PDF ladder have no counterterm vertex. -/
theorem ladder_ctCoeff (f : Fin nf) (anti : Bool) (K K' : Kin nf)
    (R : MomentumRouting (ladderRep f anti)) (R' : MomentumRouting (pdfLit f anti)) (ε : ℂ) :
    ctCoeff (Term.base K R) ε = 1 ∧ ctCoeff (Term.base K' R') ε = 1 := by
  constructor
  · unfold ctCoeff
    refine Finset.prod_eq_one fun v _ => ?_
    change Fin 5 at v
    fin_cases v <;> rfl
  · unfold ctCoeff
    refine Finset.prod_eq_one fun v _ => ?_
    change Fin 5 at v
    fin_cases v <;> rfl

/-- **[P4.h11.c3.c]** Both graphs have the coupling of order two. -/
theorem ladder_gPower_eq (f : Fin nf) (anti : Bool) :
    (ladderRep f anti).g.gPower - 2 * ctOrderSum (Γ := ladderRep f anti) =
      (pdfLit f anti).g.gPower - 2 * ctOrderSum (Γ := pdfLit f anti) := by
  rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
set_option linter.constructorNameAsVariable false in
/-- **[P4.h11.c3.d] The matching [P4.h11.c3] from the identity of the integrals** [P4.h11.c1.d8],
[P4.h11.c2.d6] at `Re ε < 0`. -/
theorem evalD_ladder_top_of_integral {th : QCDTheory} (ct : CounterTerms th.nf)
    (T : TargetSubgraph th.nf) (f : Fin th.nf) (anti : Bool)
    {V₀ : Fin 5 → Fin (OrderTwoShape.ladder.graph f f anti).g.nV}
    (H₀ : HasSkel (OrderTwoShape.ladder.graph f f anti) V₀ (OrderTwoShape.ladder.flav f f)
      (OrderTwoShape.ladder.next anti) OrderTwoShape.ladder.joined
      ![true, true, false, OrderTwoShape.ladder.sides.1, OrderTwoShape.ladder.sides.2])
    (i : StructFn) (x μ Q : ℝ) {C : ℂ}
    (hI : ∀ (R : MomentumRouting (ladderRep f anti)) (k j : Fin (ladderRep f anti).g.loops)
      (R₂ : MomentumRouting (pdfLit f anti)) (w s : Fin (pdfLit f anti).g.loops) (a b : ℤ)
      (c : Fin (pdfLit f anti).g.loops → ℤ), LadderRoute R k j → PdfRoute R₂ w s a b →
      (c w = 1 ∨ c w = -1) → c s = -(a * b) * c w →
      ∃ r : ℝ, 0 < r ∧ ∀ z ∈ Metric.ball (0 : ℂ) r, z.re < 0 → ∀ᶠ η in 𝓝[>] (0 : ℝ),
        topValue (disKin th ct T i x Q μ) R k j η z =
          C * pdfValue radialDimReg (pdfKin th ct T (ladderParton f anti) x μ) (x * T.Pplus) R₂ w a b c
            η z) :
    ∀ᶠ ε in 𝓝[≠] (0 : ℂ),
      GE.evalD radialDimReg (Finsupp.linearCombination ℂ (approxTerm (skelSet V₀ (true, true)))
        (GE.disExpr th ct T (OrderTwoShape.ladder.graph f f anti) i x Q μ)) ε =
      C * pdfGraphValue th radialDimReg ct T (ladderParton f anti) (pdfLadder f anti) x μ ε := by
  have hD₀ : (OrderTwoShape.ladder.graph f f anti).IsDIS :=
    ((Set.Finite.mem_toFinset _).mp (OrderTwoShape.ladder.graph_mem_disGraphs f f anti)).1
  obtain ⟨σV, σH, h⟩ := evalD_ladder_of_skel ct T i x Q μ hD₀.wf H₀
  obtain ⟨R, k, j, hR, h1⟩ := evalD_ladder_relabel σV σH ct T i x Q μ
  obtain ⟨R₂, w, s, a, b, c, hR₂, hc, hcs, h2⟩ := pdfGraphValue_ladder_closed (f := f) (anti := anti)
    radialDimReg ct T (Equiv.refl _) (Equiv.refl _) x μ
  obtain ⟨r, hr, hr'⟩ := hI R k j R₂ w s a b c hR hR₂ hc hcs
  filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) hr)] with ε hε
  have hL := limCont_const_mul hr' hε
  have h2' : pdfGraphValue th radialDimReg ct T (ladderParton f anti) (pdfLadder f anti) x μ ε = _ :=
    h2 ε
  obtain ⟨c1, c2⟩ := ladder_ctCoeff f anti (disKin th ct T i x Q μ)
    (pdfKin th ct T (ladderParton f anti) x μ) R R₂ ε
  refine ((h ε).trans (h1 ε)).trans (Eq.trans ?_ (congrArg (C * ·) h2').symm)
  dsimp only
  rw [c1, c2, ladder_gPower_eq, hL]
  ring

end OrderTwo

end DISFact
