import DISFact.Assembly.HardKernelVertexNestedClass
import DISFact.Assembly.UVVertexSideSum

/-!
# [P4.h13.reg.g] The region term of the target on the vertex graphs

`C_{T} Γ = T_{T} Γ − T_{T} T_{T,3} Γ` [RG.13.d1] on every labelling; the nested term is `0` ([P4.h13.reg.g4]), so the
region term has the value of `T_{T} Γ`, and its sum over the classes is that of [P4.h13.reg.e14.h], [P4.h13.reg.e14.i].
-/

namespace DISFact.HardKernelReal

open MeasureTheory Complex Filter Topology _root_.DISFact.GE _root_.DISFact.CtGraphs _root_.DISFact.OrderTwo

variable {th : QCDTheory}

-- the kernel-size set of labellings of a concrete graph must not be unfolded by `whnf`
attribute [local irreducible] CtGraphs.labellings

/-- **[P4.h13.reg.g5.h1]** The region term of the larger of two regions `R₁ < R₀`: `T_{R₀} E − T_{R₀} T_{R₁} E`. -/
theorem regionTermExpr_of_two (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf) {Γ : CutGraph th.nf}
    {R₀ R₁ : Region Γ} (hlt : R₁ < R₀) (hall : ∀ R, R = R₀ ∨ R = R₁) (i : StructFn) (x Q μ : ℝ) :
    regionTermExpr th ct T Γ i x Q μ R₀ =
      Finsupp.linearCombination ℂ (approxTerm R₀.A) (disExpr th ct T Γ i x Q μ) -
        Finsupp.linearCombination ℂ (approxTerm R₀.A)
          (Finsupp.linearCombination ℂ (approxTerm R₁.A) (disExpr th ct T Γ i x Q μ)) := by
  have hT : IsTop R₀ := fun R => by
    rcases hall R with rfl | rfl
    · exact le_rfl
    · exact hlt.le
  unfold regionTermExpr
  rw [Subtraction.subtractionTerm_eq, Subtraction.beforeRegion_eq_of_two _ _ hT hlt.ne hall, map_sub]
  rfl

/-- **[P4.h13.reg.g5.h2]** The same on a labelling, for the region that is the image of `R₀`. -/
theorem regionTermExpr_relabel_of_two (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf) {Γ : CutGraph th.nf}
    {R₀ R₁ : Region Γ} (hlt : R₁ < R₀) (hall : ∀ R, R = R₀ ∨ R = R₁) (i : StructFn) (x Q μ : ℝ)
    (σV : Equiv.Perm (Fin Γ.g.nV)) (σH : Equiv.Perm (Fin Γ.g.nH)) (R : Region (Γ.relabel σV σH))
    (hR : R.A = R₀.A.map σV.toEmbedding) :
    regionTermExpr th ct T (Γ.relabel σV σH) i x Q μ R =
      Finsupp.linearCombination ℂ (approxTerm (Γ := Γ.relabel σV σH) (R₀.A.map σV.toEmbedding))
          (disExpr th ct T (Γ.relabel σV σH) i x Q μ) -
        Finsupp.linearCombination ℂ (approxTerm (Γ := Γ.relabel σV σH) (R₀.A.map σV.toEmbedding))
          (Finsupp.linearCombination ℂ (approxTerm (Γ := Γ.relabel σV σH) (R₁.A.map σV.toEmbedding))
            (disExpr th ct T (Γ.relabel σV σH) i x Q μ)) := by
  let e := (CutGraph.relabelIso Γ σV σH).regionIso
  obtain rfl : R = e R₀ := Subtype.ext hR
  refine regionTermExpr_of_two ct T (R₀ := e R₀) (R₁ := e R₁) (e.lt_iff_lt.2 hlt) (fun R => ?_) i x Q μ
  obtain ⟨R, rfl⟩ := e.surjective R
  exact (hall R).imp (congrArg e) (congrArg e)

open Classical in
/-- **[P4.h13.reg.g5.d1]** The dim-reg value of the region term `C_{T} Γ` [RG.13.d1]: the sum over the regions whose
collinear set is the set of target vertices (one region on the vertex graphs). -/
noncomputable def targetRegionD (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf) (i : StructFn) (x Q μ : ℝ)
    (Γ : CutGraph th.nf) (ε : ℂ) : ℂ :=
  ∑ R : Region Γ with R.A = Finset.univ.filter fun v => Γ.g.kind v = .target,
    evalD radialDimReg (regionTermExpr th ct T Γ i x Q μ R) ε

/-- **[P4.h13.reg.g5.h3]** On a labelling whose nested term is `0`, the region term is `T_{T} Γ`. -/
theorem targetRegionD_relabel (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf) {Γ : CutGraph th.nf}
    {R₀ R₁ : Region Γ} (hlt : R₁ < R₀) (hall : ∀ R, R = R₀ ∨ R = R₁) {A₀ A₁ : Finset (Fin Γ.g.nV)}
    (hA₀ : R₀.A = A₀) (hA₁ : R₁.A = A₁) (i : StructFn) (x Q μ : ℝ)
    (σV : Equiv.Perm (Fin Γ.g.nV)) (σH : Equiv.Perm (Fin Γ.g.nH))
    (hT : (Finset.univ.filter fun v => (Γ.relabel σV σH).g.kind v = .target) = A₀.map σV.toEmbedding)
    (h0 : evalD radialDimReg (Finsupp.linearCombination ℂ (approxTerm (Γ := Γ.relabel σV σH) (A₀.map σV.toEmbedding))
      (Finsupp.linearCombination ℂ (approxTerm (Γ := Γ.relabel σV σH) (A₁.map σV.toEmbedding))
        (disExpr th ct T (Γ.relabel σV σH) i x Q μ))) =ᶠ[𝓝[≠] 0] fun _ => 0) :
    targetRegionD ct T i x Q μ (Γ.relabel σV σH) =ᶠ[𝓝[≠] 0] targetTermD ct T i x Q μ (Γ.relabel σV σH) := by
  subst hA₀ hA₁
  classical
  let e := (CutGraph.relabelIso Γ σV σH).regionIso
  have hA : (e R₀).A = R₀.A.map σV.toEmbedding := rfl
  have hf : (Finset.univ.filter fun R : Region (Γ.relabel σV σH) =>
      R.A = Finset.univ.filter fun v => (Γ.relabel σV σH).g.kind v = .target) = {e R₀} := by
    ext R
    rw [Finset.mem_filter, Finset.mem_singleton, hT, ← hA]
    exact ⟨fun h => Subtype.ext h.2, fun h => ⟨Finset.mem_univ _, h ▸ rfl⟩⟩
  filter_upwards [h0] with ε hε
  unfold targetRegionD targetTermD
  have hs : (∑ R : Region (Γ.relabel σV σH) with R.A = Finset.univ.filter fun v => (Γ.relabel σV σH).g.kind v = .target,
      evalD radialDimReg (regionTermExpr th ct T (Γ.relabel σV σH) i x Q μ R) ε) =
      evalD radialDimReg (regionTermExpr th ct T (Γ.relabel σV σH) i x Q μ (e R₀)) ε := by
    rw [hf, Finset.sum_singleton]
  refine Eq.trans (by convert hs) ?_
  rw [regionTermExpr_relabel_of_two ct T hlt hall i x Q μ σV σH (e R₀) hA, map_sub, Pi.sub_apply, hε, sub_zero, hT]
  rfl

/-- **[P4.h13.reg.g5.h5]** The regions of the vertex graphs left of the cut, with their collinear sets. -/
theorem targetRegionD_left_relabel (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf) (i : StructFn) {x Q : ℝ}
    (μ : ℝ) (hx : 0 < x) (hQ : 0 < Q) (a : Bool) (f : Fin th.nf) (σV : Equiv.Perm (Fin (vertexLeftQ a f).g.nV))
    (σH : Equiv.Perm (Fin (vertexLeftQ a f).g.nH)) :
    targetRegionD ct T i x Q μ ((vertexLeftQ a f).relabel σV σH) =ᶠ[𝓝[≠] 0]
      targetTermD ct T i x Q μ ((vertexLeftQ a f).relabel σV σH) := by
  have hT := targetSet_vertexLeft a f σV σH
  have h0 := evalD_nestedLeft_relabel ct T i μ hx hQ a f σV σH
  obtain ⟨hlt, hall⟩ := vertexLeftQ_regions a f
  have hA₀ : (vertexLeftQR₀ a f).A = ({0} : Finset (Fin (vertexLeftQ a f).g.nV)) := rfl
  have hA₁ : (vertexLeftQR₁ a f).A = ({0, 3} : Finset (Fin (vertexLeftQ a f).g.nV)) := rfl
  generalize vertexLeftQR₀ a f = R₀ at *
  generalize vertexLeftQR₁ a f = R₁ at *
  generalize ({0} : Finset (Fin (vertexLeftQ a f).g.nV)) = A₀ at *
  generalize ({0, 3} : Finset (Fin (vertexLeftQ a f).g.nV)) = A₁ at *
  generalize vertexLeftQ a f = Γ at *
  exact targetRegionD_relabel ct T hlt hall hA₀ hA₁ i x Q μ σV σH hT h0

/-- **[P4.h13.reg.g5.h5]** The regions of the vertex graphs right of the cut, with their collinear sets. -/
theorem targetRegionD_right_relabel (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf) (i : StructFn) {x Q : ℝ}
    (μ : ℝ) (hx : 0 < x) (hQ : 0 < Q) (a : Bool) (f : Fin th.nf) (σV : Equiv.Perm (Fin (vertexRightQ a f).g.nV))
    (σH : Equiv.Perm (Fin (vertexRightQ a f).g.nH)) :
    targetRegionD ct T i x Q μ ((vertexRightQ a f).relabel σV σH) =ᶠ[𝓝[≠] 0]
      targetTermD ct T i x Q μ ((vertexRightQ a f).relabel σV σH) := by
  have hT := targetSet_vertexRight a f σV σH
  have h0 := evalD_nestedRight_relabel ct T i μ hx hQ a f σV σH
  obtain ⟨hlt, hall⟩ := vertexRightQ_regions a f
  have hA₀ : (vertexRightQR₀ a f).A = ({0} : Finset (Fin (vertexRightQ a f).g.nV)) := rfl
  have hA₁ : (vertexRightQR₁ a f).A = ({0, 3} : Finset (Fin (vertexRightQ a f).g.nV)) := rfl
  generalize vertexRightQR₀ a f = R₀ at *
  generalize vertexRightQR₁ a f = R₁ at *
  generalize ({0} : Finset (Fin (vertexRightQ a f).g.nV)) = A₀ at *
  generalize ({0, 3} : Finset (Fin (vertexRightQ a f).g.nV)) = A₁ at *
  generalize vertexRightQ a f = Γ at *
  exact targetRegionD_relabel ct T hlt hall hA₀ hA₁ i x Q μ σV σH hT h0

/-- **[P4.h13.reg.g5.a] The region term `C_{T} Γ` of every vertex graph** has near `ε = 0` the value of its first term
`T_{T} Γ`: both sides of the cut, both flows, every labelling. -/
theorem targetRegionD_vertex (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf) (i : StructFn) {x Q : ℝ} (μ : ℝ)
    (hx : 0 < x) (hQ : 0 < Q) (a : Bool) (f : Fin th.nf) :
    (∀ Γ ∈ labellings (vertexLeftQ a f), targetRegionD ct T i x Q μ Γ =ᶠ[𝓝[≠] 0] targetTermD ct T i x Q μ Γ) ∧
      ∀ Γ ∈ labellings (vertexRightQ a f), targetRegionD ct T i x Q μ Γ =ᶠ[𝓝[≠] 0] targetTermD ct T i x Q μ Γ := by
  constructor
  · intro Γ hΓ
    obtain ⟨σV, σH, rfl⟩ := OrderTwo.exists_relabel_of_mem hΓ
    exact targetRegionD_left_relabel ct T i μ hx hQ a f σV σH
  · intro Γ hΓ
    obtain ⟨σV, σH, rfl⟩ := OrderTwo.exists_relabel_of_mem hΓ
    exact targetRegionD_right_relabel ct T i μ hx hQ a f σV σH

/-- **[P4.h13.reg.g5.h4]** Sums over a finite set of graphs. -/
theorem sum_targetRegionD_eq (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf) (i : StructFn) (x Q μ : ℝ)
    {S : Finset (CutGraph th.nf)}
    (h : ∀ Γ ∈ S, targetRegionD ct T i x Q μ Γ =ᶠ[𝓝[≠] 0] targetTermD ct T i x Q μ Γ) :
    (fun ε => ∑ Γ ∈ S, targetRegionD ct T i x Q μ Γ ε) =ᶠ[𝓝[≠] 0] fun ε => ∑ Γ ∈ S, targetTermD ct T i x Q μ Γ ε := by
  filter_upwards [(Filter.eventually_all_finset _).2 h] with ε hε
  exact Finset.sum_congr rfl hε

/-- **[P4.h13.reg.g5.b] The region terms `C_{T} Γ` of the vertex summed over the labellings**, on each side of the cut
and for both flows: [P4.h13.reg.e14.h] for the full region term. -/
theorem sum_targetRegionD_vertex (hG : th.gaugeParam = 1) (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf)
    (hT : T.CollinearScaling) (i : StructFn) {x Q μ : ℝ} (hx : 0 < x) (hx1 : x < 1) (hQ : 0 < Q) (hμ : 0 < μ)
    (a : Bool) (f : Fin th.nf) :
    ((fun ε => ∑ Γ ∈ labellings (vertexLeftQ a f), targetRegionD ct T i x Q μ Γ ε) =ᶠ[𝓝[≠] 0] fun ε =>
      bornWeight th f i x * PartonicV.vertexFormFactor radialDimReg μ (Q ^ 2) ε *
        collinsTreePdf T (flowDensity (!a) T f) x) ∧
    ((fun ε => ∑ Γ ∈ labellings (vertexRightQ a f), targetRegionD ct T i x Q μ Γ ε) =ᶠ[𝓝[≠] 0] fun ε =>
      bornWeight th f i x * PartonicV.vertexFormFactor radialDimReg μ (Q ^ 2) ε *
        collinsTreePdf T (flowDensity (!a) T f) x) := by
  obtain ⟨l, r⟩ := targetRegionD_vertex ct T i μ hx hQ a f
  obtain ⟨sl, sr⟩ := sum_targetTermD_vertex hG ct T hT i hx hx1 hQ hμ a f
  exact ⟨(sum_targetRegionD_eq ct T i x Q μ l).trans sl, (sum_targetRegionD_eq ct T i x Q μ r).trans sr⟩

/-- **[P4.h13.reg.g] The region terms `C_{T} Γ` of the quark vertex** over the classes of [P4.h13.y16], with the bare
order-zero PDF: [P4.h13.reg.e14.i] for the full region term. -/
theorem sum_targetRegionD_vertex_pdfBare {D : DimReg} (ren : MSbarScheme th D) (hG : th.gaugeParam = 1)
    (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf) (hT : T.CollinearScaling) (i : StructFn) {x Q μ : ℝ}
    (hx : 0 < x) (hx1 : x < 1) (hQ : 0 < Q) (hμ : 0 < μ) (μr : ℝ) (f : Fin th.nf) :
    (fun ε => (∑ Γ ∈ labellings (vertexG f), targetRegionD ct T i x Q μ Γ ε) +
        ∑ Γ ∈ labellings (vertexRG f), targetRegionD ct T i x Q μ Γ ε) =ᶠ[𝓝[≠] 0] fun ε =>
      (i.weight x : ℂ) * (if i = .F1 then 1 / 2 else 1) *
        (2 * ((th.charge f : ℂ) ^ 2 * PartonicV.vertexFormFactor radialDimReg μ (Q ^ 2) ε)) *
          ren.pdfBare T 0 (.quark f) μr ε x := by
  have e1 : labellings (vertexG f) = labellings (vertexLeftQ false f) := (labellings_vertexG_eq f).1
  have e2 : labellings (vertexRG f) = labellings (vertexRightQ false f) := (labellings_vertexG_eq f).2
  obtain ⟨l, r⟩ := targetRegionD_vertex ct T i μ hx hQ false f
  have h := sum_targetTermD_vertex_pdfBare ren hG ct T hT i hx hx1 hQ hμ μr f
  have hl := sum_targetRegionD_eq ct T i x Q μ l
  have hr := sum_targetRegionD_eq ct T i x Q μ r
  rw [← e1] at hl
  rw [← e2] at hr
  filter_upwards [hl, hr, h] with ε h1 h2 h3
  exact (congrArg₂ (· + ·) h1 h2).trans h3

end DISFact.HardKernelReal
