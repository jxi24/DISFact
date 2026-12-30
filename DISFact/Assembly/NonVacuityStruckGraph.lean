import DISFact.Assembly.NonVacuityStruckRem

/-!
# [P5.V.1.S3] The cuts of one struck-line forward graph

For the quark flow a struck-line forward graph has four DIS cuts: the real cut, the two virtual cuts, and the crossed cut
with four cut lines, whose values vanish. The remainders of the first three are given by the exact value, the region term
and the UV value.
-/

namespace DISFact.NonVac

open Complex Filter Set Topology MeasureTheory _root_.DISFact.GE _root_.DISFact.CtGraphs _root_.DISFact.RegionReal
  _root_.DISFact.OrderTwo _root_.DISFact.HardKernelReal

variable {nf : ℕ} {th : QCDTheory} (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf) (f : Fin th.nf) (i : StructFn)
  (x Q μ : ℝ) (ε : ℂ)

/-- **[P5.V.1.S3.b5c]** The representative of the real cut. -/
theorem graph_struck_none : (OrderTwoShape.struck none).graph f f false = struckCut f true false :=
  (HardKernelReal.graph_eq f f).2.2.2

/-- **[P5.V.1.S3.b5] The remainder of the real cut:** exact value minus the region term `T_{T}`. -/
theorem remainder_real (σV : Equiv.Perm (Fin (struckCut f true false).g.nV))
    (σH : Equiv.Perm (Fin (struckCut f true false).g.nH)) :
    remainderValueDExt radialDimReg th ct T ((struckCut f true false).relabel σV σH) i x Q μ ε =
      evalD radialDimReg (disExpr th ct T ((struckCut f true false).relabel σV σH) i x Q μ) ε -
        targetTermD ct T i x Q μ ((struckCut f true false).relabel σV σH) ε := by
  exact InClass.remainder ct T f i x Q μ ε (S := .struck none) rfl (inClass_relabel (graph_struck_none f) rfl)
    (hasCt_struckCut f true false σV σH) (uvSubsOf_struckCut f (by decide) σV σH)

/-- **[P5.V.1.S3.b6j]** The renumbering of the half-edges. -/
def halfEdge : Fin 12 → Fin 12 := ![0, 1, 2, 3, 6, 7, 8, 9, 10, 11, 4, 5]

/-- **[P5.V.1.S3.b6i]** The renumbering is a bijection. -/
theorem halfEdge_bijective : Function.Bijective halfEdge := by
  refine Function.bijective_iff_has_inverse.2 ⟨(![0, 1, 2, 3, 10, 11, 4, 5, 6, 7, 8, 9] : Fin 12 → Fin 12), ?_, ?_⟩
  · change ∀ h : Fin 12, (![0, 1, 2, 3, 10, 11, 4, 5, 6, 7, 8, 9] : Fin 12 → Fin 12) (halfEdge h) = h
    decide
  · change ∀ h : Fin 12, halfEdge ((![0, 1, 2, 3, 10, 11, 4, 5, 6, 7, 8, 9] : Fin 12 → Fin 12) h) = h
    decide

/-- **[P5.V.1.S3.b6w]** The identity of the five vertices. It is a constant so that the kernel compares each vertex number with
`5` and not the two graphs with each other. -/
def vertexId : Fin 5 → Fin 5 := fun v => v

/-- **[P5.V.1.S3.b6x]** It is a bijection. -/
theorem vertexId_bijective : Function.Bijective vertexId := Function.bijective_id

/-- **[P5.V.1.S3.b6k]** The incidences agree. -/
theorem struckCut_vtx {nf : ℕ} (f : Fin nf) (b : Bool) (h : Fin 12) :
    (struckCut f b b).g.vtx (halfEdge h) = vertexId ((_root_.DISFact.seG f b true).g.vtx h) := by
  change (![0, 0, 1, 1, 2, 2, 3, 3, 3, 4, 4, 4] : Fin 12 → Fin 5) (halfEdge h) =
    vertexId ((![0, 0, 1, 1, 3, 3, 3, 4, 4, 4, 2, 2] : Fin 12 → Fin 5) h)
  revert h
  decide

/-- **[P5.V.1.S3.b6l]** The propagators agree. -/
theorem struckCut_pair {nf : ℕ} (f : Fin nf) (b : Bool) (h : Fin 12) :
    (struckCut f b b).g.pair (halfEdge h) = halfEdge ((_root_.DISFact.seG f b true).g.pair h) := by
  change (![3, 4, 7, 0, 1, 9, 10, 2, 11, 5, 6, 8] : Fin 12 → Fin 12) (halfEdge h) =
    halfEdge ((![3, 10, 5, 0, 8, 2, 9, 11, 4, 6, 1, 7] : Fin 12 → Fin 12) h)
  revert h
  decide

/-- **[P5.V.1.S3.b6m]** The fields agree. -/
theorem struckCut_field {nf : ℕ} (f : Fin nf) (b : Bool) (h : Fin 12) :
    (struckCut f b b).g.field (halfEdge h) = (_root_.DISFact.seG f b true).g.field h := by fin_cases h <;> rfl

/-- **[P5.V.1.S3.b6n]** The vertices and sides agree. -/
theorem struckCut_kind {nf : ℕ} (f : Fin nf) (b : Bool) (v : Fin 5) :
    (struckCut f b b).g.kind (vertexId v) = (_root_.DISFact.seG f b true).g.kind v ∧
      (struckCut f b b).side (vertexId v) = (_root_.DISFact.seG f b true).side v := by
  fin_cases v <;> cases b <;> exact ⟨rfl, rfl⟩

section Maps

variable {nf : ℕ} (f : Fin nf) (b : Bool)

/-- **[P5.V.1.S3.b6o]** The map of the vertices. -/
def vMap : Fin (_root_.DISFact.seG f b true).g.nV → Fin (struckCut f b b).g.nV := vertexId

/-- **[P5.V.1.S3.b6p]** The map of the half-edges. -/
def hMap : Fin (_root_.DISFact.seG f b true).g.nH → Fin (struckCut f b b).g.nH := halfEdge

/-- **[P5.V.1.S3.b6q]** The maps are bijections. -/
theorem maps_bijective : Function.Bijective (vMap f b) ∧ Function.Bijective (hMap f b) :=
  ⟨vertexId_bijective, halfEdge_bijective⟩

/-- **[P5.V.1.S3.b6r]** Incidences. -/
theorem maps_vtx (h : Fin (_root_.DISFact.seG f b true).g.nH) : (struckCut f b b).g.vtx (hMap f b h) = vMap f b ((_root_.DISFact.seG f b true).g.vtx h) := struckCut_vtx f b h

/-- **[P5.V.1.S3.b6s]** Propagators. -/
theorem maps_pair (h : Fin (_root_.DISFact.seG f b true).g.nH) : (struckCut f b b).g.pair (hMap f b h) = hMap f b ((_root_.DISFact.seG f b true).g.pair h) := struckCut_pair f b h

/-- **[P5.V.1.S3.b6t]** Fields. -/
theorem maps_field (h : Fin (_root_.DISFact.seG f b true).g.nH) : (struckCut f b b).g.field (hMap f b h) = (_root_.DISFact.seG f b true).g.field h := struckCut_field f b h

/-- **[P5.V.1.S3.b6u]** Vertices. -/
theorem maps_kind (v : Fin (_root_.DISFact.seG f b true).g.nV) : (struckCut f b b).g.kind (vMap f b v) = (_root_.DISFact.seG f b true).g.kind v := (struckCut_kind f b v).1

/-- **[P5.V.1.S3.b6v]** Sides. -/
theorem maps_side (v : Fin (_root_.DISFact.seG f b true).g.nV) : (struckCut f b b).side (vMap f b v) = (_root_.DISFact.seG f b true).side v := (struckCut_kind f b v).2

end Maps

/-- **[P5.V.1.S3.b6]** The virtual cuts are labellings of the graphs [R.15a.3.p3.s133] with quark flow. -/
theorem struckCut_mem_labellings {nf : ℕ} (f : Fin nf) (b : Bool) : InClass (struckCut f b b) (_root_.DISFact.seG f b true) :=
  inClass_of_bijective (vMap f b) (hMap f b) (maps_bijective f b).1 (maps_bijective f b).2 (maps_vtx f b) (maps_kind f b)
    (maps_pair f b) (maps_field f b) (maps_side f b)

/-- **[P5.V.1.S3.b7a]** The representative of a virtual cut. -/
theorem graph_struck_some (b : Bool) : (OrderTwoShape.struck (some b)).graph f f false = struckCut f b b := by
  cases b
  · exact (HardKernelReal.graph_virt f f).2.2.2
  · exact (HardKernelReal.graph_virt f f).2.2.1

/-- **[P5.V.1.S3.b7] The remainder of a virtual cut** near `ε = 0`, `ξ = 1`: minus its UV value. -/
theorem remainder_virtual (hξ : th.gaugeParam = 1) (hμ : 0 < μ) (b : Bool) (σV : Equiv.Perm (Fin (struckCut f b b).g.nV))
    (σH : Equiv.Perm (Fin (struckCut f b b).g.nH)) :
    ∀ᶠ ε in 𝓝[≠] (0 : ℂ), remainderValueDExt radialDimReg th ct T ((struckCut f b b).relabel σV σH) i x Q μ ε =
      CatEarsResidue.poleFactor ε / ε * (1 / 2 * vtxResidue ct T true f i x Q μ) := by
  have h := InClass.remainder_virtual ct T f i x Q μ (S := .struck (some b)) rfl
    (inClass_relabel (graph_struck_some f b) (σV := σV) (σH := σH) rfl)
    (inClass_relabel_of (struckCut_mem_labellings f b) (σV := σV) (σH := σH) rfl)
    (_root_.DISFact.seG_labellings_value hξ ct T f b true i x Q hμ)
  filter_upwards [h] with ε hε
  rw [hε]
  ring

/-- **[P5.V.1.S3.b8] The crossed cut has remainder `0`:** two cut lines carry the same momentum. -/
theorem remainder_crossed (σV : Equiv.Perm (Fin (struckCut f false true).g.nV))
    (σH : Equiv.Perm (Fin (struckCut f false true).g.nH)) :
    remainderValueDExt radialDimReg th ct T ((struckCut f false true).relabel σV σH) i x Q μ ε = 0 := by
  have hm : ∀ h : Fin 12, (h = 2 ∨ h = 9) → σH h ∈ cutReps (Γ := (struckCut f false true).relabel σV σH) := by
    intro h hh
    refine List.mem_filter.2 ⟨List.mem_finRange _, ?_⟩
    rcases hh with rfl | rfl <;> simp [CutGraph.relabel, Canon.isCut]
  have h := evalD_zero_of_parallel ct T i x Q μ ε (hm 2 (.inl rfl)) (hm 9 (.inr rfl))
    (fun h => absurd (σH.injective h) (show ¬ (2 : Fin 12) = 9 by decide)) fun R j => by
      have key : R.unrelabel.loopCoeff (2 : Fin 12) j = R.unrelabel.loopCoeff (9 : Fin 12) j := by
        obtain ⟨pr, v0, v1, v2, v3, v4⟩ := HardKernelReal.flow_loop f R.unrelabel j
        have p2 := pr 2
        have p6 := pr 6
        have p8 := pr 8
        simp at p2 p6 p8 v0 v1 v2 v3 v4
        omega
      exact key
  rw [remainderValueDExt_eq, h.1, h.2, remainderUVValueD_eq_zero_of_uvSubsOf_nil radialDimReg ct T i x Q μ
    (hasCt_struckCut f false true σV σH) fun R _ => uvSubsOf_struckCut f (by decide) σV σH R]
  simp

/-- **[P5.V.1.S3.b9] The cut sum of a struck-line forward graph**, if the cuts with antiquark flow have remainder `0`:
the real cut and the two virtual cuts. -/
theorem struck_cut_sum (σV : Equiv.Perm (Fin 5)) (σH : Equiv.Perm (Fin 12))
    (hanti : ∀ s ∈ cutsOf th.nf 2 ((struckCut f true false).relabel σV σH).g, s (σV 1) = false →
      remainderValueDExt radialDimReg th ct T ⟨((struckCut f true false).relabel σV σH).g, s⟩ i x Q μ ε = 0) :
    ∑ s ∈ cutsOf th.nf 2 ((struckCut f true false).relabel σV σH).g,
        remainderValueDExt radialDimReg th ct T ⟨((struckCut f true false).relabel σV σH).g, s⟩ i x Q μ ε =
      remainderValueDExt radialDimReg th ct T ((struckCut f true false).relabel σV σH) i x Q μ ε +
        (remainderValueDExt radialDimReg th ct T ((struckCut f true true).relabel σV σH) i x Q μ ε +
          remainderValueDExt radialDimReg th ct T ((struckCut f false false).relabel σV σH) i x Q μ ε) := by
  classical
  set G := ((struckCut f true false).relabel σV σH).g with hG
  let c : Bool → Bool → Fin G.nV → Bool := fun b b' v => (![true, true, false, b, b'] : Fin 5 → Bool) (σV.symm v)
  have hc : ∀ b b', (⟨G, c b b'⟩ : CutGraph th.nf) = (struckCut f b b').relabel σV σH := fun _ _ => rfl
  have hmem : ∀ b b', (struckCut f b b').relabel σV σH ∈ disGraphs th.nf 2 → c b b' ∈ cutsOf th.nf 2 G := fun b b' h => by
    simp only [cutsOf, Finset.mem_filter, Finset.mem_univ, true_and]
    exact h
  have m1 : c true false ∈ cutsOf th.nf 2 G := hmem _ _ (InClass.mem_disGraphs (f := f) (inClass_relabel (graph_struck_none f) (σV := σV) (σH := σH) rfl))
  have m2 : c true true ∈ cutsOf th.nf 2 G := hmem _ _ (InClass.mem_disGraphs (f := f) (inClass_relabel (graph_struck_some f true) (σV := σV) (σH := σH) rfl))
  have m3 : c false false ∈ cutsOf th.nf 2 G := hmem _ _ (InClass.mem_disGraphs (f := f) (inClass_relabel (graph_struck_some f false) (σV := σV) (σH := σH) rfl))
  have hinj : ∀ b b' d d', c b b' = c d d' → b = d ∧ b' = d' := fun b b' d d' h => by
    have h3 := congrFun h (σV 3)
    have h4 := congrFun h (σV 4)
    simp only [c, Equiv.symm_apply_apply] at h3 h4
    exact ⟨h3, h4⟩
  have hsub : ({c true false, c true true, c false false} : Finset (Fin G.nV → Bool)) ⊆ cutsOf th.nf 2 G := by
    intro s hs
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl <;> assumption
  refine (Finset.sum_subset hsub fun s hs hns => ?_).symm.trans ?_
  swap
  · rw [Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
    · rfl
    · rw [Finset.mem_singleton]; intro h; exact absurd (hinj _ _ _ _ h).1 (by decide)
    · rw [Finset.mem_insert, Finset.mem_singleton]
      rintro (h | h)
      · exact absurd (hinj _ _ _ _ h).2 (by decide)
      · exact absurd (hinj _ _ _ _ h).1 (by decide)
  · have hs2 := hs
    simp only [cutsOf, Finset.mem_filter, Finset.mem_univ, true_and] at hs2
    have hD : (⟨G, s⟩ : CutGraph th.nf).IsDIS := ((Set.Finite.mem_toFinset _).1 hs2).1
    cases h1 : s (σV 1) with
    | false => exact hanti s hs h1
    | true =>
      have hk : ∀ v : Fin 5, G.kind (σV v) = (struckCut f true false).g.kind v := fun v =>
        congrArg (struckCut f true false).g.kind (σV.symm_apply_apply v)
      have h0 : s (σV 0) = true := hD.target_side (σV 0) (hk 0)
      have h2 : s (σV 2) = false := by
        obtain ⟨g, g', v, w, hvw, kv, kw, sv, sw, hu⟩ := hD.currents
        have e2 := hu (σV 2) f (by change (G.kind (σV 2)).photonFlavor = _; rw [hk 2]; rfl)
        have e1 := hu (σV 1) f (by change (G.kind (σV 1)).photonFlavor = _; rw [hk 1]; rfl)
        have e1' : σV 1 = v := e1.resolve_right fun h => by
          have hw : s (σV 1) = false := h ▸ sw
          rw [h1] at hw; exact absurd hw (by decide)
        have e2' : σV 2 = w := e2.resolve_left fun h => by
          exact absurd (σV.injective (h.trans e1'.symm)) (by decide)
        exact e2' ▸ sw
      have hs' : s = c (s (σV 3)) (s (σV 4)) := by
        funext v
        obtain ⟨v, rfl⟩ := σV.surjective v
        simp only [c, Equiv.symm_apply_apply]
        fin_cases v
        exacts [h0, h1, h2, rfl, rfl]
      cases h3 : s (σV 3) <;> cases h4 : s (σV 4) <;> rw [h3, h4] at hs'
      · exact absurd (by simp [← hs']) hns
      · rw [hs', hc]; exact remainder_crossed ct T f i x Q μ ε σV σH
      · exact absurd (by simp [← hs']) hns
      · exact absurd (by simp [← hs']) hns

end DISFact.NonVac
