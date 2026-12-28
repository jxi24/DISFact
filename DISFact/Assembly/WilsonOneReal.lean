import DISFact.Assembly.HardKernelRealPdfMatch
import DISFact.Assembly.OrderTwoLadder

/-!
# [P4.h12.a2] The region terms `{T, x}` of the interference cuts

The region sum over the two-vertex regions of a labelling is `T_{T,x} Γ`, because `{T, x}` is the smallest region in the order
[RG.8]. With [P4.h13.reg.c.z.s] the class sums are `weight(x)` times Born times the class sums of the PDF graphs with a gluon
between the quark and the Wilson line, cut gluon, for the quark flow, both sides of the cut, `F₁` and `F₂`.
-/

namespace DISFact.WilsonOne

open Filter Topology _root_.DISFact.GE _root_.DISFact.OrderTwo _root_.DISFact.CtGraphs CutGraph
  _root_.DISFact.HardKernelReal _root_.DISFact.RegionReal

variable {th : QCDTheory}

attribute [local irreducible] CtGraphs.labellings

/-- **[P4.h12.a2.h1]** A graph with two regions `R₁ < R₀`, of which only `R₁` has two vertices: on a labelling the region terms with
two collinear vertices are `T_{R₁} Γ`. -/
theorem sum_region_card_two_relabel (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf) {Γ : CutGraph th.nf}
    {R₀ R₁ : Region Γ} (hlt : R₁ < R₀) (hall : ∀ R, R = R₀ ∨ R = R₁) {A : Finset (Fin Γ.g.nV)} (hA : R₁.A = A)
    (h1 : A.card = 2) (h0 : R₀.A.card ≠ 2) (i : StructFn) (x Q μ : ℝ)
    (σV : Equiv.Perm (Fin Γ.g.nV)) (σH : Equiv.Perm (Fin Γ.g.nH)) (ε : ℂ) :
    (∑ R ∈ (Finset.univ : Finset (Region (Γ.relabel σV σH))).filter (fun R => R.A.card = 2),
      evalD radialDimReg (regionTermExpr th ct T (Γ.relabel σV σH) i x Q μ R) ε) =
    evalD radialDimReg (Finsupp.linearCombination ℂ (approxTerm (Γ := Γ.relabel σV σH) (A.map σV.toEmbedding))
      (disExpr th ct T (Γ.relabel σV σH) i x Q μ)) ε := by
  subst hA
  let e := (CutGraph.relabelIso Γ σV σH).regionIso
  have hc : ∀ R, (e R).A.card = R.A.card := fun R => Finset.card_map _
  have hf : (Finset.univ : Finset (Region (Γ.relabel σV σH))).filter (fun R => R.A.card = 2) = {e R₁} := by
    ext R
    obtain ⟨R, rfl⟩ := e.surjective R
    rw [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨-, h⟩
      have h' : R.A.card = 2 := (hc R).symm.trans h
      exact congrArg e ((hall R).resolve_left fun e => h0 (e ▸ h'))
    · intro h
      obtain rfl := e.injective h
      exact ⟨Finset.mem_univ _, (hc R).trans h1⟩
  have hmin : ∀ R', ¬ R' < e R₁ := fun R' hR' => by
    obtain ⟨R', rfl⟩ := e.surjective R'
    have h := e.lt_iff_lt.1 hR'
    rcases hall R' with rfl | rfl
    · exact lt_asymm h hlt
    · exact lt_irrefl _ h
  rw [hf, Finset.sum_singleton, regionTermExpr_of_isMin th ct T _ i x Q μ (e R₁) hmin]
  rfl

/-- **[P4.h12.a2.l] The interference `T x c | y c' T`:** the region terms `{T, x}` of all labellings sum to `weight(x)` times Born
times the sum over the labellings of the PDF graph with the quark-gluon vertex left and the Wilson-line gluon right of the cut. -/
theorem sum_region_interference_left (i : StructFn) (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf) (hT : T.CollinearScaling)
    {x Q : ℝ} (μ : ℝ) (hx : 0 < x) (hQ : 0 < Q) (f : Fin th.nf) {ε : ℂ} (hε : ‖ε‖ < 1) :
    (∑ Γ ∈ labellings ((OrderTwoShape.outer true false).graph f f false),
      ∑ R ∈ (Finset.univ : Finset (Region Γ)).filter (fun R => R.A.card = 2),
        evalD radialDimReg (regionTermExpr th ct T Γ i x Q μ R) ε) =
      ((i.weight x : ℂ) * ((th.charge f : ℂ) ^ 2 * (if i = .F1 then 1 / 2 else 1))) *
        ∑ Γ ∈ labellings (chainWilsonGraph f true), pdfGraphValue th radialDimReg ct T (.quark f) Γ x μ ε := by
  rw [(graph_eq f f).2.1]
  obtain ⟨R₀, R₁, hlt, hall, hA₀, hA₁⟩ := (regions_outer f).1
  refine sum_labellings_eq_mul ((card_labellings_outer f).1.trans (card_labellings_wG f true).symm)
    (F := fun Γ => ∑ R ∈ (Finset.univ : Finset (Region Γ)).filter (fun R => R.A.card = 2),
      evalD radialDimReg (regionTermExpr th ct T Γ i x Q μ R) ε)
    (G := fun Γ => pdfGraphValue th radialDimReg ct T (.quark f) Γ x μ ε) fun σV σH τV τH => ?_
  exact (sum_region_card_two_relabel ct T hlt hall hA₁ (show ({(0 : Fin 5), 3} : Finset (Fin 5)).card = 2 from by decide)
    (fun e => absurd ((congrArg Finset.card hA₀).symm.trans e) (show ¬ ({(0 : Fin 5)} : Finset (Fin 5)).card = 2 from by decide)) i x Q μ σV σH ε).trans
    (evalD_topLeft_eq_pdf i ct T hT μ hx hQ f σV σH τV τH hε)

/-- **[P4.h12.a2.r] The mirror interference `T c y | c' x T`**, with the mirror PDF graph. -/
theorem sum_region_interference_right (i : StructFn) (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf) (hT : T.CollinearScaling)
    {x Q : ℝ} (μ : ℝ) (hx : 0 < x) (hQ : 0 < Q) (f : Fin th.nf) {ε : ℂ} (hε : ‖ε‖ < 1) :
    (∑ Γ ∈ labellings ((OrderTwoShape.outer false true).graph f f false),
      ∑ R ∈ (Finset.univ : Finset (Region Γ)).filter (fun R => R.A.card = 2),
        evalD radialDimReg (regionTermExpr th ct T Γ i x Q μ R) ε) =
      ((i.weight x : ℂ) * ((th.charge f : ℂ) ^ 2 * (if i = .F1 then 1 / 2 else 1))) *
        ∑ Γ ∈ labellings (chainWilsonMirror f), pdfGraphValue th radialDimReg ct T (.quark f) Γ x μ ε := by
  rw [(graph_eq f f).2.2.1]
  obtain ⟨R₀, R₁, hlt, hall, hA₀, hA₁⟩ := (regions_outer f).2
  refine sum_labellings_eq_mul ((card_labellings_outer f).2.trans (card_labellings_wG f false).symm)
    (F := fun Γ => ∑ R ∈ (Finset.univ : Finset (Region Γ)).filter (fun R => R.A.card = 2),
      evalD radialDimReg (regionTermExpr th ct T Γ i x Q μ R) ε)
    (G := fun Γ => pdfGraphValue th radialDimReg ct T (.quark f) Γ x μ ε) fun σV σH τV τH => ?_
  exact (sum_region_card_two_relabel ct T hlt hall hA₁ (show ({(0 : Fin 5), 3} : Finset (Fin 5)).card = 2 from by decide)
    (fun e => absurd ((congrArg Finset.card hA₀).symm.trans e) (show ¬ ({(0 : Fin 5)} : Finset (Fin 5)).card = 2 from by decide)) i x Q μ σV σH ε).trans
    (evalD_topRight_eq_pdf i ct T hT μ hx hQ f σV σH τV τH hε)

end DISFact.WilsonOne
