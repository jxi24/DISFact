import DISFact.Assembly.WilsonOneReal
import DISFact.Assembly.WilsonOneVertexDisRight

/-!
# [P4.h12.a3.s] The region terms `{T, x}` of the vertex cuts, summed over the labellings

The region sum over the two-vertex regions of a labelling is `T_{T,x} Γ` ([P4.h12.a2.h1]). Its value does not depend on the labelling,
so the class sum is `5! 12!` times `weight(x)` times Born times the continued limit of the common integral, on both sides of the cut. The partner
is the class sum of the virtual PDF graphs `mixG f false true true`, `mixG f false false false` ([P4.h10.c.4]).
-/

namespace DISFact.WilsonOne

open Filter Topology _root_.DISFact.GE _root_.DISFact.OrderTwo _root_.DISFact.CtGraphs CutGraph _root_.DISFact.DR
  _root_.DISFact.HardKernelReal _root_.DISFact.RegionReal

variable {th : QCDTheory}

attribute [local irreducible] CtGraphs.labellings

/-- **[P4.h12.a3.s.d1]** The value of a virtual quark–Wilson line graph on the side `s` of the cut: couplings times the continued limit
of the common integral [P4.h12.a3.k.d8]. -/
noncomputable def virValue (s a : Bool) (T : TargetSubgraph th.nf) (f : Fin th.nf) (x μ : ℝ) (ε : ℂ) : ℂ :=
  FR.couplingFactor μ ε 2 * limCont (virU s (x * T.Pplus) (legDens (flowDensity (!a) T f) (x * T.Pplus)) virConst) ε

/-- **[P4.h12.a3.s.h1]** The region terms with two collinear vertices on a labelling of the vertex left of the cut. -/
theorem sum_region_virLeft_relabel (i : StructFn) (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf) (hT : T.CollinearScaling)
    {x Q : ℝ} (μ : ℝ) (hx : 0 < x) (hx1 : x < 1) (hQ : 0 < Q) (a : Bool) (f : Fin th.nf)
    (σV : Equiv.Perm (Fin (vertexLeftQ a f).g.nV)) (σH : Equiv.Perm (Fin (vertexLeftQ a f).g.nH)) {ε : ℂ} (hε : ‖ε‖ < 1) :
    (∑ R ∈ (Finset.univ : Finset (Region ((vertexLeftQ a f).relabel σV σH))).filter (fun R => R.A.card = 2),
      evalD radialDimReg (regionTermExpr th ct T ((vertexLeftQ a f).relabel σV σH) i x Q μ R) ε) =
      ((i.weight x : ℂ) * ((th.charge f : ℂ) ^ 2 * (if i = .F1 then 1 / 2 else 1))) * virValue true a T f x μ ε := by
  obtain ⟨hlt, hall⟩ := vertexLeftQ_regions a f
  exact (sum_region_card_two_relabel ct T hlt hall (A := ({0, 3} : Finset (Fin (vertexLeftQ a f).g.nV))) rfl
    (show ({(0 : Fin 5), 3} : Finset (Fin 5)).card = 2 from by decide)
    (show ¬ ({(0 : Fin 5)} : Finset (Fin 5)).card = 2 from by decide) i x Q μ σV σH ε).trans
    (evalD_virLeft_relabel i ct T hT μ hx hx1 hQ a f σV σH hε)

/-- **[P4.h12.a3.s.h2]** The same right of the cut. -/
theorem sum_region_virRight_relabel (i : StructFn) (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf) (hT : T.CollinearScaling)
    {x Q : ℝ} (μ : ℝ) (hx : 0 < x) (hx1 : x < 1) (hQ : 0 < Q) (a : Bool) (f : Fin th.nf)
    (σV : Equiv.Perm (Fin (vertexRightQ a f).g.nV)) (σH : Equiv.Perm (Fin (vertexRightQ a f).g.nH)) {ε : ℂ} (hε : ‖ε‖ < 1) :
    (∑ R ∈ (Finset.univ : Finset (Region ((vertexRightQ a f).relabel σV σH))).filter (fun R => R.A.card = 2),
      evalD radialDimReg (regionTermExpr th ct T ((vertexRightQ a f).relabel σV σH) i x Q μ R) ε) =
      ((i.weight x : ℂ) * ((th.charge f : ℂ) ^ 2 * (if i = .F1 then 1 / 2 else 1))) * virValue false a T f x μ ε := by
  obtain ⟨hlt, hall⟩ := vertexRightQ_regions a f
  exact (sum_region_card_two_relabel ct T hlt hall (A := ({0, 3} : Finset (Fin (vertexRightQ a f).g.nV))) rfl
    (show ({(0 : Fin 5), 3} : Finset (Fin 5)).card = 2 from by decide)
    (show ¬ ({(0 : Fin 5)} : Finset (Fin 5)).card = 2 from by decide) i x Q μ σV σH ε).trans
    (evalD_virRight_relabel i ct T hT μ hx hx1 hQ a f σV σH hε)

/-- **[P4.h12.a3.s.h3]** A class with one value: a second class of the same size with the values `v` gives the matching of the
class sums. This is where the PDF graph enters. -/
theorem sum_labellings_eq_of_value {nf : ℕ} {Γ₁ Γ₂ : CutGraph nf} (hc : (labellings Γ₁).card = (labellings Γ₂).card)
    {F G : CutGraph nf → ℂ} {w v : ℂ} (h1 : ∀ σV σH, F (Γ₁.relabel σV σH) = w * v) (h2 : ∀ τV τH, G (Γ₂.relabel τV τH) = v) :
    ∑ Γ ∈ labellings Γ₁, F Γ = w * ∑ Γ ∈ labellings Γ₂, G Γ :=
  sum_labellings_eq_mul hc fun σV σH τV τH => (h1 σV σH).trans (congrArg _ (h2 τV τH).symm)

/-- **[P4.h12.a3.s] The region terms `{T, x}` of the vertex cuts** of a quark, summed over all labellings, left and right of the
cut. -/
theorem sum_region_vertex (i : StructFn) (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf) (hT : T.CollinearScaling)
    {x Q : ℝ} (μ : ℝ) (hx : 0 < x) (hx1 : x < 1) (hQ : 0 < Q) (f : Fin th.nf) {ε : ℂ} (hε : ‖ε‖ < 1) (s : Bool) :
    (∑ Γ ∈ labellings ((OrderTwoShape.outer s s).graph f f false),
      ∑ R ∈ (Finset.univ : Finset (Region Γ)).filter (fun R => R.A.card = 2),
        evalD radialDimReg (regionTermExpr th ct T Γ i x Q μ R) ε) =
      ((i.weight x : ℂ) * ((th.charge f : ℂ) ^ 2 * (if i = .F1 then 1 / 2 else 1))) *
        (((Nat.factorial 5 * Nat.factorial 12 : ℕ) : ℂ) * virValue s false T f x μ ε) := by
  have key : ∀ {Γ₀ : CutGraph th.nf} {v : ℂ}, (labellings Γ₀).card = Nat.factorial 5 * Nat.factorial 12 →
      (∀ σV σH, (∑ R ∈ (Finset.univ : Finset (Region (Γ₀.relabel σV σH))).filter (fun R => R.A.card = 2),
        evalD radialDimReg (regionTermExpr th ct T (Γ₀.relabel σV σH) i x Q μ R) ε) = v) →
      (∑ Γ ∈ labellings Γ₀, ∑ R ∈ (Finset.univ : Finset (Region Γ)).filter (fun R => R.A.card = 2),
        evalD radialDimReg (regionTermExpr th ct T Γ i x Q μ R) ε) = ((Nat.factorial 5 * Nat.factorial 12 : ℕ) : ℂ) * v := by
    intro Γ₀ v hc hv
    rw [Finset.sum_congr rfl (g := fun _ => v) fun Γ hΓ => by
      obtain ⟨σV, σH, rfl⟩ := OrderTwo.exists_relabel_of_mem hΓ
      exact hv σV σH, Finset.sum_const, hc, nsmul_eq_mul]
  cases s
  · rw [(graph_virt f f).2.1, (labellings_vertexG_eq f).2]
    refine (key (card_labellings_vertexQ false f).2 fun σV σH =>
      sum_region_virRight_relabel i ct T hT μ hx hx1 hQ false f σV σH hε).trans (by ring)
  · rw [(graph_virt f f).1, (labellings_vertexG_eq f).1]
    refine (key (card_labellings_vertexQ false f).1 fun σV σH =>
      sum_region_virLeft_relabel i ct T hT μ hx hx1 hQ false f σV σH hε).trans (by ring)

end DISFact.WilsonOne
