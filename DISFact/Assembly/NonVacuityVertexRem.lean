import DISFact.Assembly.NonVacuityVertexGraph
import DISFact.Assembly.NonVacuityVertexRegion
import DISFact.Assembly.NonVacuityPdf
import DISFact.Assembly.UVVertexRightInput
import DISFact.Assembly.WilsonOneAnti

/-!
# [P5.V.1.X3] The remainder of the four vertex cuts near `ε = 0`

On every labelling the remainder is the exact value minus the region term `T_{T}`, minus the region term `T_{T,x}` (gluon in
the PDF), and for a virtual cut minus the UV value. The nested term is 0. The region terms are explicit functions near
`ε = 0`, the same for both orders.
-/

namespace DISFact.NonVac

open Complex Filter Set Topology MeasureTheory _root_.DISFact.GE _root_.DISFact.CtGraphs _root_.DISFact.RegionReal
  _root_.DISFact.HardKernelReal _root_.DISFact.OrderTwo _root_.DISFact.PartonicEval NonVacuityPdf _root_.DISFact.PdfTwo
  _root_.DISFact.WilsonOne _root_.DISFact.CatEarsResidue

attribute [local irreducible] CtGraphs.labellings

variable {nf : ℕ}

/-! ### UV entries -/

/-- **[P5.V.1.X3.g1]** The vertices on the quark line of the graphs `realG`, for a list of quark steps. -/
theorem outer_orders (f : Fin nf) : HasQuarkOrder (outerLeftG f).g f .vertexFirst (0 : Fin 5) (3 : Fin 5) (4 : Fin 5)
    (1 : Fin 5) (2 : Fin 5) ∧ HasQuarkOrder (outerRightG f).g f .vertexSecond (0 : Fin 5) (4 : Fin 5) (3 : Fin 5)
    (1 : Fin 5) (2 : Fin 5) := by
  refine ⟨{ verts := ?_, kp := rfl, kq := rfl, kx := rfl, ky := rfl, chain := ?_, gluon := ⟨(8 : Fin 12), rfl, rfl, rfl⟩ },
    { verts := ?_, kp := rfl, kq := rfl, kx := rfl, ky := rfl, chain := ?_, gluon := ⟨(11 : Fin 12), rfl, rfl, rfl⟩ }⟩
  · exact {
      wf := (isDIS_real f).2.1.wf
      nodup := by change ([0, 3, 4, 1, 2] : List (Fin 5)).Nodup; decide
      cover := by intro w; fin_cases w <;> simp
      kT := rfl
      kv := ⟨f, rfl⟩
      ku := ⟨f, rfl⟩
      kx := ⟨f, rfl⟩
      ky := ⟨f, rfl⟩
      out := by
        intro w; fin_cases w
        exacts [⟨(0 : Fin 12), f, rfl, rfl⟩, ⟨(2 : Fin 12), f, rfl, rfl⟩, ⟨(4 : Fin 12), f, rfl, rfl⟩,
          ⟨(6 : Fin 12), f, rfl, rfl⟩, ⟨(9 : Fin 12), f, rfl, rfl⟩]
      inn := by
        intro w; fin_cases w
        exacts [⟨(1 : Fin 12), f, rfl, rfl⟩, ⟨(3 : Fin 12), f, rfl, rfl⟩, ⟨(5 : Fin 12), f, rfl, rfl⟩,
          ⟨(7 : Fin 12), f, rfl, rfl⟩, ⟨(10 : Fin 12), f, rfl, rfl⟩]
      uniq := by intro h h'; fin_cases h <;> fin_cases h' <;> simp
      flav := by intro h h' g g'; fin_cases h <;> fin_cases h' <;> simp <;> (intros; simp_all)
      kflav := by intro h g g'; fin_cases h <;> simp <;> (intros; simp_all)
      species := by intro h; fin_cases h <;> simp
      gluon := by intro h; fin_cases h <;> simp
      gluon_ex := ⟨(8 : Fin 12), rfl, rfl⟩ }
  · simp only [QuarkLineOrder.word, List.cons_append, List.nil_append, List.isChain_cons_cons, List.isChain_singleton,
      and_true]
    exact ⟨⟨(0 : Fin 12), rfl, rfl, rfl⟩, ⟨(6 : Fin 12), rfl, rfl, rfl⟩, ⟨(2 : Fin 12), rfl, rfl, rfl⟩,
      ⟨(9 : Fin 12), rfl, rfl, rfl⟩, ⟨(4 : Fin 12), rfl, rfl, rfl⟩⟩
  · exact {
      wf := (isDIS_real f).2.2.1.wf
      nodup := by change ([0, 4, 3, 1, 2] : List (Fin 5)).Nodup; decide
      cover := by intro w; fin_cases w <;> simp
      kT := rfl
      kv := ⟨f, rfl⟩
      ku := ⟨f, rfl⟩
      kx := ⟨f, rfl⟩
      ky := ⟨f, rfl⟩
      out := by
        intro w; fin_cases w
        exacts [⟨(0 : Fin 12), f, rfl, rfl⟩, ⟨(2 : Fin 12), f, rfl, rfl⟩, ⟨(4 : Fin 12), f, rfl, rfl⟩,
          ⟨(6 : Fin 12), f, rfl, rfl⟩, ⟨(9 : Fin 12), f, rfl, rfl⟩]
      inn := by
        intro w; fin_cases w
        exacts [⟨(1 : Fin 12), f, rfl, rfl⟩, ⟨(3 : Fin 12), f, rfl, rfl⟩, ⟨(5 : Fin 12), f, rfl, rfl⟩,
          ⟨(7 : Fin 12), f, rfl, rfl⟩, ⟨(10 : Fin 12), f, rfl, rfl⟩]
      uniq := by intro h h'; fin_cases h <;> fin_cases h' <;> simp
      flav := by intro h h' g g'; fin_cases h <;> fin_cases h' <;> simp <;> (intros; simp_all)
      kflav := by intro h g g'; fin_cases h <;> simp <;> (intros; simp_all)
      species := by intro h; fin_cases h <;> simp
      gluon := by intro h; fin_cases h <;> simp
      gluon_ex := ⟨(11 : Fin 12), rfl, rfl⟩ }
  · simp only [QuarkLineOrder.word, List.cons_append, List.nil_append, List.isChain_cons_cons, List.isChain_singleton,
      and_true]
    exact ⟨⟨(0 : Fin 12), rfl, rfl, rfl⟩, ⟨(2 : Fin 12), rfl, rfl, rfl⟩, ⟨(9 : Fin 12), rfl, rfl, rfl⟩,
      ⟨(4 : Fin 12), rfl, rfl, rfl⟩, ⟨(6 : Fin 12), rfl, rfl, rfl⟩⟩

variable {th : QCDTheory} (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf) (f : Fin th.nf) (i : StructFn) (x Q μ : ℝ)

/-- **[P5.V.1.X3.g2]** The real cuts have no UV value, on every labelling. -/
theorem outer_uv_zero (σV : Equiv.Perm (Fin 5)) (σH : Equiv.Perm (Fin 12)) :
    remainderUVValueD radialDimReg th ct T ((outerLeftG f).relabel σV σH) i x Q μ = 0 ∧
      remainderUVValueD radialDimReg th ct T ((outerRightG f).relabel σV σH) i x Q μ = 0 := by
  constructor
  · refine remainderUVValueD_eq_zero_of_uvSubsOf_nil radialDimReg ct T i x Q μ ((hasCt_relabel (Γ := outerLeftG f) (σV := σV) (σH := σH)).trans
      (by simp (config := {decide := true}) [hasCt, List.finRange_succ, VertexKind.ctOrder])) fun R _ => ?_
    have hn : uvSubsOf R.unrelabel = [] := (outer_orders f).1.uvSubsOf_eq_nil_of_gluon_cut (s := (outerLeftG f).side)
      (show ¬ (true : Bool) = false by decide) R.unrelabel
    rw [← uvSubsOf_unrelabel (Γ := outerLeftG f) (isDIS_real f).2.1.wf R] at hn
    exact List.map_eq_nil_iff.1 hn
  · refine remainderUVValueD_eq_zero_of_uvSubsOf_nil radialDimReg ct T i x Q μ ((hasCt_relabel (Γ := outerRightG f) (σV := σV) (σH := σH)).trans
      (by simp (config := {decide := true}) [hasCt, List.finRange_succ, VertexKind.ctOrder])) fun R _ => ?_
    have hn : uvSubsOf R.unrelabel = [] := (outer_orders f).2.uvSubsOf_eq_nil_of_gluon_cut (s := (outerRightG f).side)
      (show ¬ (true : Bool) = false by decide) R.unrelabel
    rw [← uvSubsOf_unrelabel (Γ := outerRightG f) (isDIS_real f).2.2.1.wf R] at hn
    exact List.map_eq_nil_iff.1 hn

/-- **[P5.V.1.X3.g3] The remainder of a cut of a vertex order:** exact value minus the two region terms minus the UV value. -/
theorem outer_remainder {m s : Bool} {Γ : CutGraph th.nf} (hΓ : InClass Γ ((OrderTwoShape.outer m s).graph f f false)) (ε : ℂ) :
    remainderValueDExt radialDimReg th ct T Γ i x Q μ ε = evalD radialDimReg (disExpr th ct T Γ i x Q μ) ε -
      (targetRegionD ct T i x Q μ Γ ε + ∑ R ∈ (Finset.univ : Finset (Region Γ)).filter (fun R => R.A.card = 2),
        evalD radialDimReg (regionTermExpr th ct T Γ i x Q μ R) ε) - remainderUVValueD radialDimReg th ct T Γ i x Q μ ε := by
  unfold InClass at hΓ
  obtain ⟨V, H⟩ := hasSkel_of_mem_labellings hΓ
  have hD := OrderTwo.isDIS_of_mem_labellings hΓ
  have h3 : ∑ R ∈ (Finset.univ : Finset (Region Γ)).filter (fun R => R.A.card = 3),
      evalD radialDimReg (regionTermExpr th ct T Γ i x Q μ R) ε = 0 := by
    rw [Finset.filter_false_of_mem, Finset.sum_empty]
    intro R _ h3
    obtain ⟨c, hc, hR⟩ := FiniteEps.exists_content hD H R
    rw [hR, FiniteEps.card_skelSet H.bij.injective] at h3
    simp only [OrderTwoShape.contents, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;> exact absurd h3 (by decide)
  rw [remainderValueDExt_eq, FiniteEps.sum_region_split hD H, h3, add_zero]
  unfold targetRegionD
  congr!

end DISFact.NonVac
