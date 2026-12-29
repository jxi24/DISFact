import DISFact.Assembly.WilsonOnePdfValue
import DISFact.Assembly.WilsonOnePdfTransport

/-!
# [P4.h12.a3.m] The region terms `{T, x}` of the vertex cuts are Born times the virtual PDF graphs

The virtual quark–Wilson line PDF graphs have, on every labelling, the value [P4.h12.a3.s.d1] of the region term of the vertex. So the class sums
match, on both sides of the cut.
-/

namespace DISFact.WilsonOne

open _root_.DISFact.GE _root_.DISFact.OrderTwo _root_.DISFact.CtGraphs CutGraph

variable {th : QCDTheory}

attribute [local irreducible] CtGraphs.labellings

/-- **[P4.h12.a3.m.v] The value of the virtual PDF graphs** on every labelling, if the representative has the form
[P4.h12.a3.p.d5]. -/
theorem pdfGraphValue_vG (ct : CounterTerms th.nf) (hg : th.gaugeParam = 1) (T : TargetSubgraph th.nf) (hT : T.CollinearScaling)
    {f : Fin th.nf} {a s : Bool} (hF : PreForm a f s) (σV : Equiv.Perm (Fin (vG a f s).g.nV)) (σH : Equiv.Perm (Fin (vG a f s).g.nH))
    {ξ : ℝ} (hξ : 0 < ξ) (hξ1 : ξ < 1) (μ : ℝ) {ε : ℂ} (hε : ‖ε‖ < 1) :
    pdfGraphValue th radialDimReg ct T (ladderParton f a) ((vG a f s).relabel σV σH) ξ μ ε = virValue s a T f ξ μ ε :=
  pdfGraphValue_vG_of_transport ct hg T hT hF σV σH hξ hξ1 μ (fun K hK hgp R' H _ η d => xG_pre_unrelabel K hK hgp R' H η d) hε

/-- **[P4.h12.a3.m] The vertex cut on the side `s`:** the region terms `{T, x}` of all labellings sum to `weight(x)` times Born times the sum over
the labellings of the virtual PDF graph on the same side, quark flow. -/
theorem sum_region_vertex_eq_pdf (i : StructFn) (ct : CounterTerms th.nf) (hg : th.gaugeParam = 1) (T : TargetSubgraph th.nf)
    (hT : T.CollinearScaling) {x Q : ℝ} (μ : ℝ) (hx : 0 < x) (hx1 : x < 1) (hQ : 0 < Q) (f : Fin th.nf) {ε : ℂ} (hε : ‖ε‖ < 1)
    (s : Bool) :
    (∑ Γ ∈ labellings ((OrderTwoShape.outer s s).graph f f false),
      ∑ R ∈ (Finset.univ : Finset (Region Γ)).filter (fun R => R.A.card = 2),
        evalD radialDimReg (regionTermExpr th ct T Γ i x Q μ R) ε) =
      ((i.weight x : ℂ) * ((th.charge f : ℂ) ^ 2 * (if i = .F1 then 1 / 2 else 1))) *
        ∑ Γ ∈ labellings (PdfTwo.mixG f false s s), pdfGraphValue th radialDimReg ct T (.quark f) Γ x μ ε := by
  refine (sum_region_vertex i ct T hT μ hx hx1 hQ f hε s).trans (congrArg _ ?_)
  have hc : (labellings (PdfTwo.mixG f false s s)).card = Nat.factorial 5 * Nat.factorial 12 :=
    PdfTwo.PdfTwoShape.card_labellings f false (.mixed s s)
  rw [Finset.sum_congr rfl (g := fun _ => virValue s false T f x μ ε) fun Γ hΓ => by
    obtain ⟨σV, σH, rfl⟩ := OrderTwo.exists_relabel_of_mem hΓ
    exact pdfGraphValue_vG ct hg T hT (preForm_quark f s) σV σH hx hx1 μ hε, Finset.sum_const, hc, nsmul_eq_mul]

end DISFact.WilsonOne
