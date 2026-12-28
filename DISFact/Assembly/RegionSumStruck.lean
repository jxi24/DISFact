import DISFact.Assembly.OrderTwoAntiRealSum

/-!
# [P4.h13.reg.c.s] The region terms `C_{T} Γ` of the struck line

The struck line has one region, `{T}`. So nothing is subtracted and `C_{T} Γ = T_{T} Γ` on every labelling, for the quark and the
antiquark graph; the values and class sums are those of `T_{T} Γ`.
-/

namespace DISFact.RegionReal

open Complex MeasureTheory Filter Topology _root_.DISFact.GE _root_.DISFact.PartonicEval _root_.DISFact.CtGraphs
  _root_.DISFact.OrderTwo _root_.DISFact.HardKernelReal

variable {th : QCDTheory}

/-- **[P4.h13.reg.c.s1]** In a graph whose only region is the target, the region term is `T_{T} Γ`. -/
theorem targetRegionD_of_unique (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf) (i : StructFn) (x Q μ : ℝ)
    {Γ : CutGraph th.nf} (R₀ : Region Γ) (hall : ∀ R : Region Γ, R = R₀)
    (hA : R₀.A = Finset.univ.filter fun v => Γ.g.kind v = .target) :
    targetRegionD ct T i x Q μ Γ = targetTermD ct T i x Q μ Γ := by
  classical
  have hf : (Finset.univ.filter fun R : Region Γ => R.A = Finset.univ.filter fun v => Γ.g.kind v = .target) = {R₀} := by
    ext R
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun _ => hall R, fun h => h ▸ hA⟩
  funext ε
  unfold targetRegionD targetTermD
  rw [hf, Finset.sum_singleton, regionTermExpr_of_isMin th ct T Γ i x Q μ R₀ fun R h => (hall R ▸ h).ne rfl, ← hA]
  rfl

/-- **[P4.h13.reg.c.s2]** The only region of the struck line is the target vertex. -/
theorem region_struck (f : Fin th.nf) :
    ∃ R₀ : Region (struckG f), (∀ R, R = R₀) ∧ R₀.A = ({(0 : Fin 5)} : Finset (Fin 5)) := by
  have key : ∃ R₀ : Region ((OrderTwoShape.struck none).graph f f false), (∀ R, R = R₀) ∧ ∀ v, v ∈ R₀.A ↔ v.1 = 0 := by
    have H : HasSkel ((OrderTwoShape.struck none).graph f f false) (id : Fin 5 → Fin 5) ((OrderTwoShape.struck none).flav f f)
        ((OrderTwoShape.struck none).next false) (OrderTwoShape.struck none).joined
        ![true, true, false, (OrderTwoShape.struck none).sides.1, (OrderTwoShape.struck none).sides.2] :=
      repGraph_hasSkel _ _ _ _ _ _ _ _ _ (by decide) (by decide) rfl rfl
    have hD : ((OrderTwoShape.struck none).graph f f false).IsDIS :=
      ((Set.Finite.mem_toFinset _).1 ((OrderTwoShape.struck none).graph_mem_disGraphs f f false)).1
    have hm := fun c i => mem_skelSet H.bij.injective c i
    refine ⟨skelRegion hD.wf H ⟨(false, false), by simp [OrderTwoShape.contents]⟩, fun R => ?_, fun v => ?_⟩
    · obtain ⟨c, hc, h⟩ := region_content hD R H
      simp only [OrderTwoShape.contents, List.mem_cons, List.not_mem_nil, or_false] at hc
      subst hc
      refine Subtype.ext (Finset.ext fun v => ?_)
      obtain ⟨i, rfl⟩ := H.bij.surjective v
      exact (h i).trans (hm _ i).symm
    · obtain ⟨i, rfl⟩ := H.bij.surjective v
      refine (hm (false, false) i).trans ?_
      fin_cases i <;> simp
  rw [(graph_eq f f).2.2.2] at key
  obtain ⟨R₀, h1, h2⟩ := key
  refine ⟨R₀, h1, ?_⟩
  ext v
  rw [h2]
  fin_cases v <;> simp

variable (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf) (i : StructFn) (x Q μ : ℝ)

/-- **[P4.h13.reg.c.s1a]** Class sums of `C_{T} Γ` and `T_{T} Γ` agree if the terms agree on every labelling. -/
theorem sum_targetRegionD_congr {Γ₀ : CutGraph th.nf}
    (h : ∀ σV σH, targetRegionD ct T i x Q μ (Γ₀.relabel σV σH) = targetTermD ct T i x Q μ (Γ₀.relabel σV σH)) :
    (fun ε => ∑ Γ ∈ labellings Γ₀, targetRegionD ct T i x Q μ Γ ε) = fun ε => ∑ Γ ∈ labellings Γ₀, targetTermD ct T i x Q μ Γ ε := by
  funext ε
  refine Finset.sum_congr rfl fun Γ hΓ => ?_
  obtain ⟨σV, σH, rfl⟩ := OrderTwo.exists_relabel_of_mem hΓ
  exact congrFun (h σV σH) ε

variable (f : Fin th.nf)

/-- **[P4.h13.reg.c.s3]** `C_{T} Γ = T_{T} Γ` on every labelling of the struck line. -/
theorem targetRegionD_struck_relabel (σV : Equiv.Perm (Fin (struckG f).g.nV)) (σH : Equiv.Perm (Fin (struckG f).g.nH)) :
    targetRegionD ct T i x Q μ ((struckG f).relabel σV σH) = targetTermD ct T i x Q μ ((struckG f).relabel σV σH) := by
  obtain ⟨R₀, hall, hA⟩ := region_struck f
  let e := (CutGraph.relabelIso (struckG f) σV σH).regionIso
  refine targetRegionD_of_unique ct T i x Q μ (e R₀) (fun R => ?_) ?_
  · obtain ⟨R', rfl⟩ := e.surjective R
    rw [hall R']
  · have h : (e R₀).A = R₀.A.map σV.toEmbedding := rfl
    rw [h, hA]
    exact (targetSet_relabel (Γ := struckG f) σV σH (0 : Fin 5) (struckG_oneGluonChain f).target).symm

/-- **[P4.h13.anti.s.t7]** `C_{T} Γ = T_{T} Γ` on every labelling of the antiquark struck line. -/
theorem targetRegionD_struck_relabel_anti (σV : Equiv.Perm (Fin (struckG f).g.nV)) (σH : Equiv.Perm (Fin (struckG f).g.nH)) :
    targetRegionD ct T i x Q μ ((struckG f).rev.relabel σV σH) = targetTermD ct T i x Q μ ((struckG f).rev.relabel σV σH) := by
  obtain ⟨R₀, hall, hA⟩ := region_struck f
  let S₀ : Region (struckG f).rev := ⟨R₀.1, CutGraph.IsRegion.rev R₀.2⟩
  have hall' : ∀ R, R = S₀ := fun R =>
    Subtype.ext (show R.1 = R₀.1 from congrArg Subtype.val (hall ⟨R.1, CutGraph.isRegion_rev_iff.1 R.2⟩))
  let e := (CutGraph.relabelIso (struckG f).rev σV σH).regionIso
  refine targetRegionD_of_unique ct T i x Q μ (e S₀) (fun R => ?_) ?_
  · obtain ⟨R', rfl⟩ := e.surjective R
    rw [hall' R']
  · have h : (e S₀).A = R₀.A.map (β := Fin (struckG f).rev.g.nV) σV.toEmbedding := rfl
    rw [h, hA]
    exact (targetSet_relabel (Γ := (struckG f).rev) σV σH (0 : Fin 5) (rev_oneGluonChain_struck f).target).symm

variable {x Q μ}

/-- **[P4.h13.reg.c.s4] The class sum** of the region terms `C_{T} Γ` over the labellings of the struck line, `F₁` and `F₂`. -/
theorem sum_targetRegionD_struck {D : DimReg} (ren : MSbarScheme th D) (hT : T.CollinearScaling) (hx : 0 < x) (hx1 : x < 1)
    (hQ : 0 < Q) (hμ : 0 < μ) (μr : ℝ) :
    (fun ε => ∑ Γ ∈ labellings (struckG f), targetRegionD ct T i x Q μ Γ ε) =ᶠ[𝓝[≠] 0] fun ε =>
      ((Nat.factorial 5 * Nat.factorial 12 : ℕ) : ℂ) * ((i.weight x : ℂ) *
        conv (disOneLoop th radialDimReg ct (.quark f) (struckG f) i Q μ ε) (ren.pdfBare T 0 (.quark f) μr ε) x) := by
  rw [sum_targetRegionD_congr ct T i x Q μ (targetRegionD_struck_relabel ct T i x Q μ f)]
  exact sum_targetTermD_of_relabel (card_labellings_real f).2.2.2 fun σV σH =>
    evalD_struck_relabel_all i ren ct T hT hx hx1 hQ hμ μr f σV σH

/-- **[P4.h13.anti.s.t8] The class sum** of the region terms `C_{T} Γ` over the labellings of the antiquark struck line, `F₁` and `F₂`,
in Feynman gauge. -/
theorem sum_targetRegionD_struck_anti (hG : th.gaugeParam = 1) {D : DimReg} (ren : MSbarScheme th D) (hT : T.CollinearScaling)
    (hx : 0 < x) (hx1 : x < 1) (hQ : 0 < Q) (hμ : 0 < μ) (μr : ℝ) :
    (fun ε => ∑ Γ ∈ labellings (struckG f).rev, targetRegionD ct T i x Q μ Γ ε) =ᶠ[𝓝[≠] 0] fun ε =>
      ((Nat.factorial 5 * Nat.factorial 12 : ℕ) : ℂ) * ((i.weight x : ℂ) *
        conv (disOneLoop th radialDimReg ct (.antiquark f) (struckG f).rev i Q μ ε) (ren.pdfBare T 0 (.antiquark f) μr ε) x) := by
  rw [sum_targetRegionD_congr ct T i x Q μ (targetRegionD_struck_relabel_anti ct T i x Q μ f)]
  exact sum_targetTermD_struck_anti hG i ren ct T hT hx hx1 hQ hμ μr f

end DISFact.RegionReal
