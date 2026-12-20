import DISFact.Assembly.CtKeep
import DISFact.Assembly.CtClassify
import DISFact.Assembly.UVCancelNonCt

/-!
# [R.15a.3.E.h2] Reductions for the order-two graphs failing `Keep`

Helpers for [R.15a.3.E.h2] `tendsto_sum_notKeep_remainderUVValueD_two` (`Factorize.lean`; plan
and progress in `NOTES/blockers/B67.md`, "E.h2 lemma plan"). A graph failing [R.15a.3.keep] has
no region, so its remainder expression is its DIS expression ([R.15a.3.E.h2a]); a counterterm
graph's UV value is then its own dim-reg value ([R.15a.3.E.h2c]), and the `ctGluon`/`ctGhost`
graphs give `0` ([R.15a.3.E.h2d]). The order-two sum splits into the counterterm graphs and the
graphs without counterterm vertex that have a [GE.19a] entry ([R.15a.3.E.h2e]).

This file does not import `Factorize.lean`, so that `Factorize.lean` can import it.
-/

namespace DISFact

open Filter MeasureTheory Set Topology

variable {th : QCDTheory} {nf : ℕ}

/-- **[R.15a.3.E.h2a] No region, no subtraction:** a graph failing [R.15a.3.keep] has no region
[RG.5] ([R.15a.3.keep.h5]), so its remainder expression [RG.15.d1] is its DIS expression [GE.19]. -/
theorem regionRemainderExpr_eq_disExpr_of_not_keep (ct : CounterTerms th.nf)
    (T : TargetSubgraph th.nf) {Γ : CutGraph th.nf} (hk : ¬ Keep Γ) (i : StructFn)
    (x Q μr : ℝ) :
    regionRemainderExpr th ct T Γ i x Q μr = GE.disExpr th ct T Γ i x Q μr := by
  have : IsEmpty (Region Γ) := ⟨fun R => hk (keep_of_region R)⟩
  simp [regionRemainderExpr, Subtraction.remainder]

/-- **[R.15a.3.E.h2b]** For a graph failing [R.15a.3.keep], the UV value [R.15a.d1] of its
remainder is the linear extension of [R.15a.d1b] to its DIS expression [GE.19] ([R.15a.3.E.h2a]). -/
theorem remainderUVValueD_eq_of_not_keep (D : DimReg) (ct : CounterTerms th.nf)
    (T : TargetSubgraph th.nf) {Γ : CutGraph th.nf} (hk : ¬ Keep Γ) (i : StructFn)
    (x Q μr : ℝ) :
    remainderUVValueD D th ct T Γ i x Q μr =
      Finsupp.linearCombination ℂ (termUVValueD (th := th) D) (GE.disExpr th ct T Γ i x Q μr) := by
  rw [remainderUVValueD, regionRemainderExpr_eq_disExpr_of_not_keep ct T hk]

/-- **[R.15a.3.E.h2c] Counterterm graphs failing `Keep`:** for a graph failing [R.15a.3.keep]
with a counterterm vertex, the UV value [R.15a.d1] of its remainder is its own dim-reg value
[GE.17] ([R.15a.d1b] is the whole value of every term; no region terms, [R.15a.3.E.h2a]). -/
theorem remainderUVValueD_eq_evalD_of_not_keep_hasCt (D : DimReg) (ct : CounterTerms th.nf)
    (T : TargetSubgraph th.nf) {Γ : CutGraph th.nf} (hk : ¬ Keep Γ)
    (hct : GE.hasCt (Γ := Γ) = true) (i : StructFn) (x Q μr : ℝ) :
    remainderUVValueD D th ct T Γ i x Q μr = GE.evalD D (GE.disExpr th ct T Γ i x Q μr) := by
  have h1 : termUVValueD (th := th) D (Γ := Γ) = GE.termEvalD D := by
    funext t ε'
    simp [termUVValueD, hct]
  rw [remainderUVValueD_eq_of_not_keep D ct T hk, h1]
  rfl

/-- **[R.15a.3.E.h2d] `ctGluon`/`ctGhost` graphs failing `Keep` give `0`:** at `gPower = 2`, a
counterterm graph failing [R.15a.3.keep] whose counterterm vertex is not of kind `ctCurrent` or
`ctQuark` ([R.15a.3.p2h.h7]) has UV value [R.15a.d1] `0` for every `ε` ([R.15a.3.p2h.h4]). -/
theorem remainderUVValueD_eq_zero_of_not_keep_ctGluon_or_ctGhost (ct : CounterTerms th.nf)
    (T : TargetSubgraph th.nf) {Γ : CutGraph th.nf} (hΓ : Γ ∈ disGraphs th.nf 2) (hk : ¬ Keep Γ)
    (hct : GE.hasCt (Γ := Γ) = true)
    (hq : ∀ v f, Γ.g.kind v ≠ .ctCurrent f 1 ∧ Γ.g.kind v ≠ .ctQuark f 1)
    (i : StructFn) (x Q μr : ℝ) (ε : ℂ) :
    remainderUVValueD radialDimReg th ct T Γ i x Q μr ε = 0 := by
  rw [remainderUVValueD_eq_evalD_of_not_keep_hasCt radialDimReg ct T hk hct]
  obtain ⟨v, hv, -⟩ := CtGraphs.ctVertex_of_mem_disGraphs_two hΓ hct
  rcases hv with ⟨f, hv | hv⟩ | hv
  · exact absurd hv (hq v f).1
  · exact absurd hv (hq v f).2
  · exact (CtGraphs.evalD_disExpr_and_regions_of_ctGluon_or_ctGhost ct T i x Q μr ε v 1 hv).1

/-- **[R.15a.3.E.h2e] Splitting the order-two sum failing `Keep`:** the UV values [R.15a.d1]
summed over the DIS cut graphs with `gPower = 2` failing [R.15a.3.keep] are the dim-reg values
[GE.17] of the counterterm graphs ([R.15a.3.E.h2c]) plus the UV values of the graphs without
counterterm vertex that have a [GE.19a] entry (the others give `0`, [R.15a.3.p3.h1]). -/
theorem sum_notKeep_remainderUVValueD_two_split (D : DimReg) (ct : CounterTerms th.nf)
    (T : TargetSubgraph th.nf) (i : StructFn) (x Q μr : ℝ) (ε : ℂ) :
    ∑ Γ ∈ (disGraphs th.nf 2).filter (fun Γ => ¬ Keep Γ),
        remainderUVValueD D th ct T Γ i x Q μr ε =
      ∑ Γ ∈ ((disGraphs th.nf 2).filter (fun Γ => ¬ Keep Γ)).filter
          (fun Γ => GE.hasCt (Γ := Γ) = true),
          GE.evalD D (GE.disExpr th ct T Γ i x Q μr) ε +
        ∑ Γ ∈ ((disGraphs th.nf 2).filter (fun Γ => ¬ Keep Γ)).filter
            (fun Γ => GE.hasCt (Γ := Γ) = false ∧
              ((GE.routing Γ).any fun R => !(GE.uvSubsOf R).isEmpty) = true),
          remainderUVValueD D th ct T Γ i x Q μr ε := by
  rw [← Finset.sum_filter_add_sum_filter_not _ (fun Γ => GE.hasCt (Γ := Γ) = true)]
  congr 1
  · refine Finset.sum_congr rfl fun Γ hΓ => ?_
    obtain ⟨hΓ, hct⟩ := Finset.mem_filter.mp hΓ
    exact congrFun (remainderUVValueD_eq_evalD_of_not_keep_hasCt D ct T
      (Finset.mem_filter.mp hΓ).2 hct i x Q μr) ε
  · symm
    refine Finset.sum_subset (fun Γ hΓ => ?_) fun Γ hΓ hΓ' => ?_
    · obtain ⟨hΓ, hct, -⟩ := Finset.mem_filter.mp hΓ
      exact Finset.mem_filter.mpr ⟨hΓ, by simp [hct]⟩
    · obtain ⟨hΓ₀, hct⟩ := Finset.mem_filter.mp hΓ
      have hct' : GE.hasCt (Γ := Γ) = false := by simpa using hct
      refine congrFun (remainderUVValueD_eq_zero_of_uvSubsOf_nil D ct T i x Q μr hct'
        fun R hR => ?_) ε
      by_contra hne
      exact hΓ' (Finset.mem_filter.mpr ⟨hΓ₀, hct', by simp [hR, hne]⟩)

open Classical in
/-- **[R.15a.3.E.h2f] Only `ctCurrent`/`ctQuark` counterterm graphs remain:** in the counterterm
part of [R.15a.3.E.h2e], the graphs whose counterterm vertex is of kind `ctGluon`/`ctGhost` give
`0` ([R.15a.3.E.h2d]), so the sum runs over the graphs with a `ctCurrent` or `ctQuark` vertex. -/
theorem sum_notKeep_ct_two_eq_sum_quarkCt (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf)
    (i : StructFn) (x Q μr : ℝ) (ε : ℂ) :
    ∑ Γ ∈ ((disGraphs th.nf 2).filter (fun Γ => ¬ Keep Γ)).filter
        (fun Γ => GE.hasCt (Γ := Γ) = true),
        GE.evalD radialDimReg (GE.disExpr th ct T Γ i x Q μr) ε =
      ∑ Γ ∈ ((disGraphs th.nf 2).filter (fun Γ => ¬ Keep Γ)).filter
          (fun Γ => ∃ v f, Γ.g.kind v = .ctCurrent f 1 ∨ Γ.g.kind v = .ctQuark f 1),
        GE.evalD radialDimReg (GE.disExpr th ct T Γ i x Q μr) ε := by
  have hsub : ((disGraphs th.nf 2).filter (fun Γ => ¬ Keep Γ)).filter
      (fun Γ => ∃ v f, Γ.g.kind v = .ctCurrent f 1 ∨ Γ.g.kind v = .ctQuark f 1) ⊆
      ((disGraphs th.nf 2).filter (fun Γ => ¬ Keep Γ)).filter
        (fun Γ => GE.hasCt (Γ := Γ) = true) := by
    intro Γ hΓ
    obtain ⟨hΓ, v, f, hv⟩ := Finset.mem_filter.mp hΓ
    refine Finset.mem_filter.mpr ⟨hΓ, List.any_eq_true.mpr ⟨v, List.mem_finRange v, ?_⟩⟩
    rcases hv with hv | hv <;> simp [hv, VertexKind.ctOrder]
  refine (Finset.sum_subset hsub fun Γ hΓ hΓ' => ?_).symm
  obtain ⟨hΓ₀, hct⟩ := Finset.mem_filter.mp hΓ
  obtain ⟨hΓ₁, hk⟩ := Finset.mem_filter.mp hΓ₀
  have hq : ∀ v f, Γ.g.kind v ≠ .ctCurrent f 1 ∧ Γ.g.kind v ≠ .ctQuark f 1 := by
    intro v f
    by_contra h
    rw [not_and_or, not_not, not_not] at h
    exact hΓ' (Finset.mem_filter.mpr ⟨hΓ₀, v, f, h⟩)
  rw [← remainderUVValueD_eq_evalD_of_not_keep_hasCt radialDimReg ct T hk hct]
  exact remainderUVValueD_eq_zero_of_not_keep_ctGluon_or_ctGhost ct T hΓ₁ hk hct hq i x Q μr ε

/-! ### The cat's-ears counterterm graphs ([R.15a.3.E.h2g]) -/

/-- **[R.15a.3.E.h2g1] Cat's ears with the current counterterm on the left** for flavor `f`:
[G.45] `catEars f` with the left `current f` replaced by `ctCurrent f 1` (B67). Vertices `0`
target, `1` `ctCurrent f 1` (left), `2` current (right); lines target–`1` twice, target–`2`
twice. -/
abbrev catEarsCtCurrentLeft (f : Fin nf) : CutGraph nf where
  g :=
    { nV := 3
      nH := 8
      vtx := ![0, 0, 0, 0, 1, 1, 2, 2]
      kind := ![.target, .ctCurrent f 1, .current f]
      pair := ![5, 4, 7, 6, 1, 0, 3, 2]
      pair_invol := by decide
      field := ![.quark f, .antiquark f, .quark f, .antiquark f, .quark f, .antiquark f,
        .quark f, .antiquark f] }
  side := ![true, true, false]

/-- **[R.15a.3.E.h2g2] Cat's ears with the current counterterm on the right** for flavor `f`. -/
abbrev catEarsCtCurrentRight (f : Fin nf) : CutGraph nf where
  g :=
    { nV := 3
      nH := 8
      vtx := ![0, 0, 0, 0, 1, 1, 2, 2]
      kind := ![.target, .current f, .ctCurrent f 1]
      pair := ![5, 4, 7, 6, 1, 0, 3, 2]
      pair_invol := by decide
      field := ![.quark f, .antiquark f, .quark f, .antiquark f, .quark f, .antiquark f,
        .quark f, .antiquark f] }
  side := ![true, true, false]

/-- **[R.15a.3.E.h2g3] Cat's ears with the quark counterterm on a left target leg** for flavor
`f`: vertices `0` target, `1` current (left), `2` current (right), `3` `ctQuark f 1` (left) on
the line target(`0`)–`3`–`1`(`5`). -/
abbrev catEarsCtQuarkLeft (f : Fin nf) : CutGraph nf where
  g :=
    { nV := 4
      nH := 10
      vtx := ![0, 0, 0, 0, 1, 1, 2, 2, 3, 3]
      kind := ![.target, .current f, .current f, .ctQuark f 1]
      pair := ![9, 4, 7, 6, 1, 8, 3, 2, 5, 0]
      pair_invol := by decide
      field := ![.quark f, .antiquark f, .quark f, .antiquark f, .quark f, .antiquark f,
        .quark f, .antiquark f, .quark f, .antiquark f] }
  side := ![true, true, false, true]

/-- **[R.15a.3.E.h2g4]** The left current-counterterm cat's ears is a DIS cut graph with
`gPower = 2` (B67). -/
theorem catEarsCtCurrentLeft_mem_disGraphs (f : Fin nf) :
    catEarsCtCurrentLeft f ∈ disGraphs nf 2 := by
  simp only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  refine ⟨?_, by simp [FGraph.gPower, Fin.sum_univ_three, VertexKind.gPower]⟩
  exact
  { wf :=
      { no_external := by intro h; fin_cases h <;> simp
        dual := by intro h; fin_cases h <;> rfl
        no_target_selfloop := by intro h; fin_cases h <;> simp
        signature := by intro v sig hsig; fin_cases v <;> cases hsig <;> exact .inl rfl
        ct_pos := by intro v j hj; fin_cases v <;> simp_all [VertexKind.ctOrder]
        connected := FGraph.connected_of_root _ 0 fun v => by
          fin_cases v
          · rfl
          · exact .single ⟨0, rfl, rfl⟩
          · exact .single ⟨2, rfl, rfl⟩ }
    one_target := Finset.card_eq_one.mpr ⟨0, by
      ext v; fin_cases v <;> simp [CutGraph.verticesOfKind]⟩
    currents := ⟨f, f, 1, 2, by simp, rfl, rfl, rfl, rfl, by
      intro u f'' hu; fin_cases u <;> simp_all [VertexKind.photonFlavor]⟩
    no_eikonal := by intro v; fin_cases v <;> simp
    no_pdfOp := by intro v a; fin_cases v <;> simp
    cut_ok := by intro h _; fin_cases h <;> trivial
    target_side := by intro v hv; fin_cases v <;> simp_all
    target_cut := by
      intro v hv s; fin_cases v <;> simp at hv
      cases s; exacts [⟨2, rfl, rfl⟩, ⟨0, rfl, rfl⟩]
    photon_reach := by
      intro v hv; fin_cases v
      · simp at hv
      · exact ⟨1, f, rfl, .refl⟩
      · exact ⟨2, f, rfl, .refl⟩ }

/-- **[R.15a.3.E.h2g5]** The right current-counterterm cat's ears is a DIS cut graph with
`gPower = 2`. -/
theorem catEarsCtCurrentRight_mem_disGraphs (f : Fin nf) :
    catEarsCtCurrentRight f ∈ disGraphs nf 2 := by
  simp only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  refine ⟨?_, by simp [FGraph.gPower, Fin.sum_univ_three, VertexKind.gPower]⟩
  exact
  { wf :=
      { no_external := by intro h; fin_cases h <;> simp
        dual := by intro h; fin_cases h <;> rfl
        no_target_selfloop := by intro h; fin_cases h <;> simp
        signature := by intro v sig hsig; fin_cases v <;> cases hsig <;> exact .inl rfl
        ct_pos := by intro v j hj; fin_cases v <;> simp_all [VertexKind.ctOrder]
        connected := FGraph.connected_of_root _ 0 fun v => by
          fin_cases v
          · rfl
          · exact .single ⟨0, rfl, rfl⟩
          · exact .single ⟨2, rfl, rfl⟩ }
    one_target := Finset.card_eq_one.mpr ⟨0, by
      ext v; fin_cases v <;> simp [CutGraph.verticesOfKind]⟩
    currents := ⟨f, f, 1, 2, by simp, rfl, rfl, rfl, rfl, by
      intro u f'' hu; fin_cases u <;> simp_all [VertexKind.photonFlavor]⟩
    no_eikonal := by intro v; fin_cases v <;> simp
    no_pdfOp := by intro v a; fin_cases v <;> simp
    cut_ok := by intro h _; fin_cases h <;> trivial
    target_side := by intro v hv; fin_cases v <;> simp_all
    target_cut := by
      intro v hv s; fin_cases v <;> simp at hv
      cases s; exacts [⟨2, rfl, rfl⟩, ⟨0, rfl, rfl⟩]
    photon_reach := by
      intro v hv; fin_cases v
      · simp at hv
      · exact ⟨1, f, rfl, .refl⟩
      · exact ⟨2, f, rfl, .refl⟩ }

/-- **[R.15a.3.E.h2g6]** The left quark-counterterm cat's ears is a DIS cut graph with
`gPower = 2`. -/
theorem catEarsCtQuarkLeft_mem_disGraphs (f : Fin nf) :
    catEarsCtQuarkLeft f ∈ disGraphs nf 2 := by
  simp only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  refine ⟨?_, by simp [FGraph.gPower, Fin.sum_univ_four, VertexKind.gPower]⟩
  exact
  { wf :=
      { no_external := by intro h; fin_cases h <;> simp
        dual := by intro h; fin_cases h <;> rfl
        no_target_selfloop := by intro h; fin_cases h <;> simp
        signature := by intro v sig hsig; fin_cases v <;> cases hsig <;> exact .inl rfl
        ct_pos := by intro v j hj; fin_cases v <;> simp_all [VertexKind.ctOrder]
        connected := FGraph.connected_of_root _ 0 fun v => by
          fin_cases v
          · rfl
          · exact .single ⟨1, rfl, rfl⟩
          · exact .single ⟨2, rfl, rfl⟩
          · exact .single ⟨0, rfl, rfl⟩ }
    one_target := Finset.card_eq_one.mpr ⟨0, by
      ext v; fin_cases v <;> simp [CutGraph.verticesOfKind]⟩
    currents := ⟨f, f, 1, 2, by simp, rfl, rfl, rfl, rfl, by
      intro u f'' hu; fin_cases u <;> simp_all [VertexKind.photonFlavor]⟩
    no_eikonal := by intro v; fin_cases v <;> simp
    no_pdfOp := by intro v a; fin_cases v <;> simp
    cut_ok := by intro h _; fin_cases h <;> trivial
    target_side := by intro v hv; fin_cases v <;> simp_all
    target_cut := by
      intro v hv s; fin_cases v <;> simp at hv
      cases s; exacts [⟨2, rfl, rfl⟩, ⟨0, rfl, rfl⟩]
    photon_reach := by
      intro v hv; fin_cases v
      · simp at hv
      · exact ⟨1, f, rfl, .refl⟩
      · exact ⟨2, f, rfl, .refl⟩
      · exact ⟨1, f, rfl, .single ⟨by simp, by simp, 8, rfl, rfl⟩⟩ }

/-- **[R.15a.3.E.h2g7]** The cat's-ears counterterm graphs fail [R.15a.3.keep]: both left target
legs are quark-like. -/
theorem not_keep_catEarsCt (f : Fin nf) :
    ¬ Keep (catEarsCtCurrentLeft f) ∧ ¬ Keep (catEarsCtCurrentRight f) ∧
      ¬ Keep (catEarsCtQuarkLeft f) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;>
  · have := (keep_iff _).mp h true 0 ⟨⟨rfl, rfl⟩, by simp [CutGraph.isQuarkLike]⟩ 1
      ⟨⟨rfl, rfl⟩, by simp [CutGraph.isQuarkLike]⟩
    exact absurd (congrArg Fin.val this) (by simp)

/-- **[R.15a.3.E.h2g8a] Cat's ears with the quark counterterm on the other left target leg
(target(`1`)–`3`–`1`(`4`))** for flavor `f`; vertex `3` is
`ctQuark f 1`. -/
abbrev catEarsCtQuarkLeft' (f : Fin nf) : CutGraph nf where
  g :=
    { nV := 4
      nH := 10
      vtx := ![0, 0, 0, 0, 1, 1, 2, 2, 3, 3]
      kind := ![.target, .current f, .current f, .ctQuark f 1]
      pair := ![5, 8, 7, 6, 9, 0, 3, 2, 1, 4]
      pair_invol := by decide
      field := ![.quark f, .antiquark f, .quark f, .antiquark f, .quark f, .antiquark f,
        .quark f, .antiquark f, .quark f, .antiquark f] }
  side := ![true, true, false, true]

/-- **[R.15a.3.E.h2g8b]** `catEarsCtQuarkLeft' f` is a DIS cut graph with `gPower = 2` and fails
[R.15a.3.keep] (both left target legs are quark-like). -/
theorem catEarsCtQuarkLeft'_mem_disGraphs (f : Fin nf) :
    catEarsCtQuarkLeft' f ∈ disGraphs nf 2 ∧ ¬ Keep (catEarsCtQuarkLeft' f) := by
  refine ⟨?_, fun h => ?_⟩
  · simp only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    refine ⟨?_, by simp [FGraph.gPower, Fin.sum_univ_four, VertexKind.gPower]⟩
    exact
    { wf :=
        { no_external := by intro h; fin_cases h <;> simp
          dual := by intro h; fin_cases h <;> rfl
          no_target_selfloop := by intro h; fin_cases h <;> simp
          signature := by intro v sig hsig; fin_cases v <;> cases hsig <;> exact .inl rfl
          ct_pos := by intro v j hj; fin_cases v <;> simp_all [VertexKind.ctOrder]
          connected := FGraph.connected_of_root _ 0 fun v => by
            fin_cases v
            · rfl
            · exact .single ⟨0, rfl, rfl⟩
            · exact .single ⟨2, rfl, rfl⟩
            · exact .single ⟨1, rfl, rfl⟩ }
      one_target := Finset.card_eq_one.mpr ⟨0, by
        ext v; fin_cases v <;> simp [CutGraph.verticesOfKind]⟩
      currents := ⟨f, f, 1, 2, by simp, rfl, rfl, rfl, rfl, by
        intro u f'' hu; fin_cases u <;> simp_all [VertexKind.photonFlavor]⟩
      no_eikonal := by intro v; fin_cases v <;> simp
      no_pdfOp := by intro v a; fin_cases v <;> simp
      cut_ok := by intro h _; fin_cases h <;> trivial
      target_side := by intro v hv; fin_cases v <;> simp_all
      target_cut := by
        intro v hv s; fin_cases v <;> simp at hv
        cases s; exacts [⟨2, rfl, rfl⟩, ⟨0, rfl, rfl⟩]
      photon_reach := by
        intro v hv; fin_cases v
        · simp at hv
        · exact ⟨1, f, rfl, .refl⟩
        · exact ⟨2, f, rfl, .refl⟩
        · exact ⟨1, f, rfl, .single ⟨by simp, by simp, 9, rfl, rfl⟩⟩ }
  · have := (keep_iff _).mp h true 0 ⟨⟨rfl, rfl⟩, by simp [CutGraph.isQuarkLike]⟩ 1
      ⟨⟨rfl, rfl⟩, by simp [CutGraph.isQuarkLike]⟩
    exact absurd (congrArg Fin.val this) (by simp)

/-- **[R.15a.3.E.h2g9a] Cat's ears with the quark counterterm on a right target leg
(target(`2`)–`3`–`2`(`7`))** for flavor `f`; vertex `3` is
`ctQuark f 1`. -/
abbrev catEarsCtQuarkRight (f : Fin nf) : CutGraph nf where
  g :=
    { nV := 4
      nH := 10
      vtx := ![0, 0, 0, 0, 1, 1, 2, 2, 3, 3]
      kind := ![.target, .current f, .current f, .ctQuark f 1]
      pair := ![5, 4, 9, 6, 1, 0, 3, 8, 7, 2]
      pair_invol := by decide
      field := ![.quark f, .antiquark f, .quark f, .antiquark f, .quark f, .antiquark f,
        .quark f, .antiquark f, .quark f, .antiquark f] }
  side := ![true, true, false, false]

/-- **[R.15a.3.E.h2g9b]** `catEarsCtQuarkRight f` is a DIS cut graph with `gPower = 2` and fails
[R.15a.3.keep] (both left target legs are quark-like). -/
theorem catEarsCtQuarkRight_mem_disGraphs (f : Fin nf) :
    catEarsCtQuarkRight f ∈ disGraphs nf 2 ∧ ¬ Keep (catEarsCtQuarkRight f) := by
  refine ⟨?_, fun h => ?_⟩
  · simp only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    refine ⟨?_, by simp [FGraph.gPower, Fin.sum_univ_four, VertexKind.gPower]⟩
    exact
    { wf :=
        { no_external := by intro h; fin_cases h <;> simp
          dual := by intro h; fin_cases h <;> rfl
          no_target_selfloop := by intro h; fin_cases h <;> simp
          signature := by intro v sig hsig; fin_cases v <;> cases hsig <;> exact .inl rfl
          ct_pos := by intro v j hj; fin_cases v <;> simp_all [VertexKind.ctOrder]
          connected := FGraph.connected_of_root _ 0 fun v => by
            fin_cases v
            · rfl
            · exact .single ⟨0, rfl, rfl⟩
            · exact .single ⟨3, rfl, rfl⟩
            · exact .single ⟨2, rfl, rfl⟩ }
      one_target := Finset.card_eq_one.mpr ⟨0, by
        ext v; fin_cases v <;> simp [CutGraph.verticesOfKind]⟩
      currents := ⟨f, f, 1, 2, by simp, rfl, rfl, rfl, rfl, by
        intro u f'' hu; fin_cases u <;> simp_all [VertexKind.photonFlavor]⟩
      no_eikonal := by intro v; fin_cases v <;> simp
      no_pdfOp := by intro v a; fin_cases v <;> simp
      cut_ok := by intro h _; fin_cases h <;> trivial
      target_side := by intro v hv; fin_cases v <;> simp_all
      target_cut := by
        intro v hv s; fin_cases v <;> simp at hv
        cases s; exacts [⟨3, rfl, rfl⟩, ⟨0, rfl, rfl⟩]
      photon_reach := by
        intro v hv; fin_cases v
        · simp at hv
        · exact ⟨1, f, rfl, .refl⟩
        · exact ⟨2, f, rfl, .refl⟩
        · exact ⟨2, f, rfl, .single ⟨by simp, by simp, 8, rfl, rfl⟩⟩ }
  · have := (keep_iff _).mp h true 0 ⟨⟨rfl, rfl⟩, by simp [CutGraph.isQuarkLike]⟩ 1
      ⟨⟨rfl, rfl⟩, by simp [CutGraph.isQuarkLike]⟩
    exact absurd (congrArg Fin.val this) (by simp)

/-- **[R.15a.3.E.h2g10a] Cat's ears with the quark counterterm on the other right target leg
(target(`3`)–`3`–`2`(`6`))** for flavor `f`; vertex `3` is
`ctQuark f 1`. -/
abbrev catEarsCtQuarkRight' (f : Fin nf) : CutGraph nf where
  g :=
    { nV := 4
      nH := 10
      vtx := ![0, 0, 0, 0, 1, 1, 2, 2, 3, 3]
      kind := ![.target, .current f, .current f, .ctQuark f 1]
      pair := ![5, 4, 7, 8, 1, 0, 9, 2, 3, 6]
      pair_invol := by decide
      field := ![.quark f, .antiquark f, .quark f, .antiquark f, .quark f, .antiquark f,
        .quark f, .antiquark f, .quark f, .antiquark f] }
  side := ![true, true, false, false]

/-- **[R.15a.3.E.h2g10b]** `catEarsCtQuarkRight' f` is a DIS cut graph with `gPower = 2` and fails
[R.15a.3.keep] (both left target legs are quark-like). -/
theorem catEarsCtQuarkRight'_mem_disGraphs (f : Fin nf) :
    catEarsCtQuarkRight' f ∈ disGraphs nf 2 ∧ ¬ Keep (catEarsCtQuarkRight' f) := by
  refine ⟨?_, fun h => ?_⟩
  · simp only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    refine ⟨?_, by simp [FGraph.gPower, Fin.sum_univ_four, VertexKind.gPower]⟩
    exact
    { wf :=
        { no_external := by intro h; fin_cases h <;> simp
          dual := by intro h; fin_cases h <;> rfl
          no_target_selfloop := by intro h; fin_cases h <;> simp
          signature := by intro v sig hsig; fin_cases v <;> cases hsig <;> exact .inl rfl
          ct_pos := by intro v j hj; fin_cases v <;> simp_all [VertexKind.ctOrder]
          connected := FGraph.connected_of_root _ 0 fun v => by
            fin_cases v
            · rfl
            · exact .single ⟨0, rfl, rfl⟩
            · exact .single ⟨2, rfl, rfl⟩
            · exact .single ⟨3, rfl, rfl⟩ }
      one_target := Finset.card_eq_one.mpr ⟨0, by
        ext v; fin_cases v <;> simp [CutGraph.verticesOfKind]⟩
      currents := ⟨f, f, 1, 2, by simp, rfl, rfl, rfl, rfl, by
        intro u f'' hu; fin_cases u <;> simp_all [VertexKind.photonFlavor]⟩
      no_eikonal := by intro v; fin_cases v <;> simp
      no_pdfOp := by intro v a; fin_cases v <;> simp
      cut_ok := by intro h _; fin_cases h <;> trivial
      target_side := by intro v hv; fin_cases v <;> simp_all
      target_cut := by
        intro v hv s; fin_cases v <;> simp at hv
        cases s; exacts [⟨3, rfl, rfl⟩, ⟨0, rfl, rfl⟩]
      photon_reach := by
        intro v hv; fin_cases v
        · simp at hv
        · exact ⟨1, f, rfl, .refl⟩
        · exact ⟨2, f, rfl, .refl⟩
        · exact ⟨2, f, rfl, .single ⟨by simp, by simp, 9, rfl, rfl⟩⟩ }
  · have := (keep_iff _).mp h true 0 ⟨⟨rfl, rfl⟩, by simp [CutGraph.isQuarkLike]⟩ 1
      ⟨⟨rfl, rfl⟩, by simp [CutGraph.isQuarkLike]⟩
    exact absurd (congrArg Fin.val this) (by simp)

/-- **[R.15a.3.E.h2i1] Counterterm coefficients of the cat's-ears counterterm graphs**
([GE.15l]): `δ₁ = ct(ctCurrent f 1)` for the `ctCurrent` graphs, `δ₂ = ct(ctQuark f 1)` for the
four `ctQuark` graphs (B67; both `= −ξ C_F S_ε/ε` near `0` by [R.15a.3.E.h3]). -/
theorem ctCoeff_catEarsCt (f : Fin nf) (ε : ℂ) :
    (∀ t : GE.Term (catEarsCtCurrentLeft f), GE.ctCoeff t ε = t.kin.ct (.ctCurrent f 1) ε) ∧
    (∀ t : GE.Term (catEarsCtCurrentRight f), GE.ctCoeff t ε = t.kin.ct (.ctCurrent f 1) ε) ∧
    (∀ t : GE.Term (catEarsCtQuarkLeft f), GE.ctCoeff t ε = t.kin.ct (.ctQuark f 1) ε) ∧
    (∀ t : GE.Term (catEarsCtQuarkLeft' f), GE.ctCoeff t ε = t.kin.ct (.ctQuark f 1) ε) ∧
    (∀ t : GE.Term (catEarsCtQuarkRight f), GE.ctCoeff t ε = t.kin.ct (.ctQuark f 1) ε) ∧
    (∀ t : GE.Term (catEarsCtQuarkRight' f), GE.ctCoeff t ε = t.kin.ct (.ctQuark f 1) ε) := by
  refine ⟨fun t => ?_, fun t => ?_, fun t => ?_, fun t => ?_, fun t => ?_, fun t => ?_⟩
  · exact (GE.ctCoeff_single t 1 rfl
      (fun v hv => by fin_cases v <;> simp_all [VertexKind.ctOrder]) ε).1
  · exact (GE.ctCoeff_single t 2 rfl
      (fun v hv => by fin_cases v <;> simp_all [VertexKind.ctOrder]) ε).1
  all_goals exact (GE.ctCoeff_single t 3 rfl
      (fun v hv => by fin_cases v <;> simp_all [VertexKind.ctOrder]) ε).1

/-! ### Counterexample to the h2h list of the B67 plan ([R.15a.3.E.h2g11]) -/

/-- **[R.15a.3.E.h2g11] Cat's ears with the quark counterterm on the right target leg, on the
left of the cut, mixed flavors** (B67, h2h correction): vertices `0` target, `1` current `g`
(left), `2` current `f` (right), `3` `ctQuark f 1` on the line target(`2`)–`3`–`2`(`7`), with
`3` on the left side. The only line between non-target vertices is the cut line `3`–`2`, so no
term is an on-shell insertion ([GE.E27b]); the left chain's flavor `g` is independent of `f`. -/
abbrev catEarsCtQuarkRightCut (f g : Fin nf) : CutGraph nf where
  g :=
    { nV := 4
      nH := 10
      vtx := ![0, 0, 0, 0, 1, 1, 2, 2, 3, 3]
      kind := ![.target, .current g, .current f, .ctQuark f 1]
      pair := ![5, 4, 9, 6, 1, 0, 3, 8, 7, 2]
      pair_invol := by decide
      field := ![.quark g, .antiquark g, .quark f, .antiquark f, .quark g, .antiquark g,
        .quark f, .antiquark f, .quark f, .antiquark f] }
  side := ![true, true, false, true]

/-- **[R.15a.3.E.h2g12]** `catEarsCtQuarkRightCut f g` is a DIS cut graph with `gPower = 2`
and fails [R.15a.3.keep] (B67: a not-Keep counterterm graph missing from the plan's h2h list). -/
theorem catEarsCtQuarkRightCut_mem_disGraphs (f g : Fin nf) :
    catEarsCtQuarkRightCut f g ∈ disGraphs nf 2 ∧ ¬ Keep (catEarsCtQuarkRightCut f g) := by
  refine ⟨?_, fun h => ?_⟩
  · simp only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    refine ⟨?_, by simp [FGraph.gPower, Fin.sum_univ_four, VertexKind.gPower]⟩
    exact
    { wf :=
        { no_external := by intro h; fin_cases h <;> simp
          dual := by intro h; fin_cases h <;> rfl
          no_target_selfloop := by intro h; fin_cases h <;> simp
          signature := by intro v sig hsig; fin_cases v <;> cases hsig <;> exact .inl rfl
          ct_pos := by intro v j hj; fin_cases v <;> simp_all [VertexKind.ctOrder]
          connected := FGraph.connected_of_root _ 0 fun v => by
            fin_cases v
            · rfl
            · exact .single ⟨0, rfl, rfl⟩
            · exact .single ⟨3, rfl, rfl⟩
            · exact .single ⟨2, rfl, rfl⟩ }
      one_target := Finset.card_eq_one.mpr ⟨0, by
        ext v; fin_cases v <;> simp [CutGraph.verticesOfKind]⟩
      currents := ⟨g, f, 1, 2, by simp, rfl, rfl, rfl, rfl, by
        intro u f'' hu; fin_cases u <;> simp_all [VertexKind.photonFlavor]⟩
      no_eikonal := by intro v; fin_cases v <;> simp
      no_pdfOp := by intro v a; fin_cases v <;> simp
      cut_ok := by intro h _; fin_cases h <;> trivial
      target_side := by intro v hv; fin_cases v <;> simp_all
      target_cut := by
        intro v hv s; fin_cases v <;> simp at hv
        cases s; exacts [⟨3, rfl, rfl⟩, ⟨0, rfl, rfl⟩]
      photon_reach := by
        intro v hv; fin_cases v
        · simp at hv
        · exact ⟨1, g, rfl, .refl⟩
        · exact ⟨2, f, rfl, .refl⟩
        · exact ⟨2, f, rfl, .single ⟨by simp, by simp, 8, rfl, rfl⟩⟩ }
  · have := (keep_iff _).mp h true 0 ⟨⟨rfl, rfl⟩, by simp [CutGraph.isQuarkLike]⟩ 1
      ⟨⟨rfl, rfl⟩, by simp [CutGraph.isQuarkLike]⟩
    exact absurd (congrArg Fin.val this) (by simp)

/-- **[R.15a.3.E.h2g13]** No term of `catEarsCtQuarkRightCut f g` is an on-shell insertion
([GE.E27b]): every line between two non-target vertices is cut. So the zero lemmas named in the
B67 h2h plan ([R.15a.3.p2h] `…_of_onShellInsertion`) do not apply to it. -/
theorem onShellInsertion_catEarsCtQuarkRightCut (f g : Fin nf)
    (t : GE.Term (catEarsCtQuarkRightCut f g)) : GE.onShellInsertion t = false := by
  unfold GE.onShellInsertion
  simp only [List.any_eq_false, List.mem_finRange, true_implies]
  intro h
  fin_cases h <;> simp [GE.Canon.isCut]

/-! ### Two-flavor cat's-ears counterterm graphs ([R.15a.3.E.h2g14]–[R.15a.3.E.h2g23]) -/

/-- **[R.15a.3.E.h2g14a] Two-flavor cat's ears with the current counterterm `ctCurrent f 1` at the left photon vertex `1`, the right photon vertex `2` of flavor `g`** (B67, h2h list, lead option (a)):
vertices `0` target, `1`, `2` photon vertices (left, right); lines target–`1` twice, target–`2`
twice. -/
abbrev catEarsCtCurrentLeftFG (f g : Fin nf) : CutGraph nf where
  g :=
    { nV := 3
      nH := 8
      vtx := ![0, 0, 0, 0, 1, 1, 2, 2]
      kind := ![.target, .ctCurrent f 1, .current g]
      pair := ![5, 4, 7, 6, 1, 0, 3, 2]
      pair_invol := by decide
      field := ![.quark f, .antiquark f, .quark g, .antiquark g, .quark f, .antiquark f, .quark g, .antiquark g] }
  side := ![true, true, false]

/-- **[R.15a.3.E.h2g14b]** `catEarsCtCurrentLeftFG f g` is a DIS cut graph with `gPower = 2` and fails
[R.15a.3.keep] (both left target legs are quark-like). -/

theorem catEarsCtCurrentLeftFG_mem_disGraphs (f g : Fin nf) :
    catEarsCtCurrentLeftFG f g ∈ disGraphs nf 2 ∧ ¬ Keep (catEarsCtCurrentLeftFG f g) := by
  refine ⟨?_, fun h => ?_⟩
  · simp only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    refine ⟨?_, by simp [FGraph.gPower, Fin.sum_univ_three, VertexKind.gPower]⟩
    exact
    { wf :=
        { no_external := by intro h; fin_cases h <;> simp
          dual := by intro h; fin_cases h <;> rfl
          no_target_selfloop := by intro h; fin_cases h <;> simp
          signature := by intro v sig hsig; fin_cases v <;> cases hsig <;> exact .inl rfl
          ct_pos := by intro v j hj; fin_cases v <;> simp_all [VertexKind.ctOrder]
          connected := FGraph.connected_of_root _ 0 fun v => by
            fin_cases v
            · rfl
            · exact .single ⟨0, rfl, rfl⟩
            · exact .single ⟨2, rfl, rfl⟩ }
      one_target := Finset.card_eq_one.mpr ⟨0, by
        ext v; fin_cases v <;> simp [CutGraph.verticesOfKind]⟩
      currents := ⟨f, g, 1, 2, by simp, rfl, rfl, rfl, rfl, by
        intro u f'' hu; fin_cases u <;> simp_all [VertexKind.photonFlavor]⟩
      no_eikonal := by intro v; fin_cases v <;> simp
      no_pdfOp := by intro v a; fin_cases v <;> simp
      cut_ok := by intro h _; fin_cases h <;> trivial
      target_side := by intro v hv; fin_cases v <;> simp_all
      target_cut := by
        intro v hv s; fin_cases v <;> simp at hv
        cases s; exacts [⟨2, rfl, rfl⟩, ⟨0, rfl, rfl⟩]
      photon_reach := by
        intro v hv; fin_cases v
        · simp at hv
        · exact ⟨1, f, rfl, .refl⟩
        · exact ⟨2, g, rfl, .refl⟩ }
  · have := (keep_iff _).mp h true 0 ⟨⟨rfl, rfl⟩, by simp [CutGraph.isQuarkLike]⟩ 1
      ⟨⟨rfl, rfl⟩, by simp [CutGraph.isQuarkLike]⟩
    exact absurd (congrArg Fin.val this) (by simp)

/-- **[R.15a.3.E.h2g15a] Two-flavor cat's ears with the current counterterm `ctCurrent f 1` at the right photon vertex `2`, the left photon vertex `1` of flavor `g`** (B67, h2h list, lead option (a)):
vertices `0` target, `1`, `2` photon vertices (left, right); lines target–`1` twice, target–`2`
twice. -/
abbrev catEarsCtCurrentRightFG (f g : Fin nf) : CutGraph nf where
  g :=
    { nV := 3
      nH := 8
      vtx := ![0, 0, 0, 0, 1, 1, 2, 2]
      kind := ![.target, .current g, .ctCurrent f 1]
      pair := ![5, 4, 7, 6, 1, 0, 3, 2]
      pair_invol := by decide
      field := ![.quark g, .antiquark g, .quark f, .antiquark f, .quark g, .antiquark g, .quark f, .antiquark f] }
  side := ![true, true, false]

/-- **[R.15a.3.E.h2g15b]** `catEarsCtCurrentRightFG f g` is a DIS cut graph with `gPower = 2` and fails
[R.15a.3.keep] (both left target legs are quark-like). -/

theorem catEarsCtCurrentRightFG_mem_disGraphs (f g : Fin nf) :
    catEarsCtCurrentRightFG f g ∈ disGraphs nf 2 ∧ ¬ Keep (catEarsCtCurrentRightFG f g) := by
  refine ⟨?_, fun h => ?_⟩
  · simp only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    refine ⟨?_, by simp [FGraph.gPower, Fin.sum_univ_three, VertexKind.gPower]⟩
    exact
    { wf :=
        { no_external := by intro h; fin_cases h <;> simp
          dual := by intro h; fin_cases h <;> rfl
          no_target_selfloop := by intro h; fin_cases h <;> simp
          signature := by intro v sig hsig; fin_cases v <;> cases hsig <;> exact .inl rfl
          ct_pos := by intro v j hj; fin_cases v <;> simp_all [VertexKind.ctOrder]
          connected := FGraph.connected_of_root _ 0 fun v => by
            fin_cases v
            · rfl
            · exact .single ⟨0, rfl, rfl⟩
            · exact .single ⟨2, rfl, rfl⟩ }
      one_target := Finset.card_eq_one.mpr ⟨0, by
        ext v; fin_cases v <;> simp [CutGraph.verticesOfKind]⟩
      currents := ⟨g, f, 1, 2, by simp, rfl, rfl, rfl, rfl, by
        intro u f'' hu; fin_cases u <;> simp_all [VertexKind.photonFlavor]⟩
      no_eikonal := by intro v; fin_cases v <;> simp
      no_pdfOp := by intro v a; fin_cases v <;> simp
      cut_ok := by intro h _; fin_cases h <;> trivial
      target_side := by intro v hv; fin_cases v <;> simp_all
      target_cut := by
        intro v hv s; fin_cases v <;> simp at hv
        cases s; exacts [⟨2, rfl, rfl⟩, ⟨0, rfl, rfl⟩]
      photon_reach := by
        intro v hv; fin_cases v
        · simp at hv
        · exact ⟨1, g, rfl, .refl⟩
        · exact ⟨2, f, rfl, .refl⟩ }
  · have := (keep_iff _).mp h true 0 ⟨⟨rfl, rfl⟩, by simp [CutGraph.isQuarkLike]⟩ 1
      ⟨⟨rfl, rfl⟩, by simp [CutGraph.isQuarkLike]⟩
    exact absurd (congrArg Fin.val this) (by simp)

/-- **[R.15a.3.E.h2g16a] Two-flavor cat's ears with the quark counterterm `3` on the left target leg target(`0`)–`3`–`1`(`5`), on the left (its photon vertex's side)** (B67, h2h list, lead option (a)):
vertices `0` target, `1` current (left), `2` current (right), `3` `ctQuark f 1`; the chain through
`3` has flavor `f`, the other chain flavor `g`. -/
abbrev catEarsCtQuarkLeftFG (f g : Fin nf) : CutGraph nf where
  g :=
    { nV := 4
      nH := 10
      vtx := ![0, 0, 0, 0, 1, 1, 2, 2, 3, 3]
      kind := ![.target, .current f, .current g, .ctQuark f 1]
      pair := ![9, 4, 7, 6, 1, 8, 3, 2, 5, 0]
      pair_invol := by decide
      field := ![.quark f, .antiquark f, .quark g, .antiquark g, .quark f, .antiquark f, .quark g, .antiquark g, .quark f, .antiquark f] }
  side := ![true, true, false, true]

/-- **[R.15a.3.E.h2g16b]** `catEarsCtQuarkLeftFG f g` is a DIS cut graph with `gPower = 2` and fails
[R.15a.3.keep] (two quark-like target legs on one side). -/

theorem catEarsCtQuarkLeftFG_mem_disGraphs (f g : Fin nf) :
    catEarsCtQuarkLeftFG f g ∈ disGraphs nf 2 ∧ ¬ Keep (catEarsCtQuarkLeftFG f g) := by
  refine ⟨?_, fun h => ?_⟩
  · simp only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    refine ⟨?_, by simp [FGraph.gPower, Fin.sum_univ_four, VertexKind.gPower]⟩
    exact
    { wf :=
        { no_external := by intro h; fin_cases h <;> simp
          dual := by intro h; fin_cases h <;> rfl
          no_target_selfloop := by intro h; fin_cases h <;> simp
          signature := by intro v sig hsig; fin_cases v <;> cases hsig <;> exact .inl rfl
          ct_pos := by intro v j hj; fin_cases v <;> simp_all [VertexKind.ctOrder]
          connected := FGraph.connected_of_root _ 0 fun v => by
            fin_cases v
            · rfl
            · exact .single ⟨1, rfl, rfl⟩
            · exact .single ⟨2, rfl, rfl⟩
            · exact .single ⟨0, rfl, rfl⟩ }
      one_target := Finset.card_eq_one.mpr ⟨0, by
        ext v; fin_cases v <;> simp [CutGraph.verticesOfKind]⟩
      currents := ⟨f, g, 1, 2, by simp, rfl, rfl, rfl, rfl, by
        intro u f'' hu; fin_cases u <;> simp_all [VertexKind.photonFlavor]⟩
      no_eikonal := by intro v; fin_cases v <;> simp
      no_pdfOp := by intro v a; fin_cases v <;> simp
      cut_ok := by intro h _; fin_cases h <;> trivial
      target_side := by intro v hv; fin_cases v <;> simp_all
      target_cut := by
        intro v hv s; fin_cases v <;> simp at hv
        cases s; exacts [⟨3, rfl, rfl⟩, ⟨1, rfl, rfl⟩]
      photon_reach := by
        intro v hv; fin_cases v
        · simp at hv
        · exact ⟨1, f, rfl, .refl⟩
        · exact ⟨2, g, rfl, .refl⟩
        · exact ⟨1, f, rfl, .single ⟨by simp, by simp, 8, rfl, rfl⟩⟩ }
  · have := (keep_iff _).mp h true 0 ⟨⟨rfl, rfl⟩, by simp [CutGraph.isQuarkLike]⟩ 1
      ⟨⟨rfl, rfl⟩, by simp [CutGraph.isQuarkLike]⟩
    exact absurd (congrArg Fin.val this) (by simp)

/-- **[R.15a.3.E.h2g17a] Two-flavor cat's ears with the quark counterterm `3` on the other left target leg target(`1`)–`3`–`1`(`4`), on the left** (B67, h2h list, lead option (a)):
vertices `0` target, `1` current (left), `2` current (right), `3` `ctQuark f 1`; the chain through
`3` has flavor `f`, the other chain flavor `g`. -/
abbrev catEarsCtQuarkLeft'FG (f g : Fin nf) : CutGraph nf where
  g :=
    { nV := 4
      nH := 10
      vtx := ![0, 0, 0, 0, 1, 1, 2, 2, 3, 3]
      kind := ![.target, .current f, .current g, .ctQuark f 1]
      pair := ![5, 8, 7, 6, 9, 0, 3, 2, 1, 4]
      pair_invol := by decide
      field := ![.quark f, .antiquark f, .quark g, .antiquark g, .quark f, .antiquark f, .quark g, .antiquark g, .quark f, .antiquark f] }
  side := ![true, true, false, true]

/-- **[R.15a.3.E.h2g17b]** `catEarsCtQuarkLeft'FG f g` is a DIS cut graph with `gPower = 2` and fails
[R.15a.3.keep] (two quark-like target legs on one side). -/

theorem catEarsCtQuarkLeft'FG_mem_disGraphs (f g : Fin nf) :
    catEarsCtQuarkLeft'FG f g ∈ disGraphs nf 2 ∧ ¬ Keep (catEarsCtQuarkLeft'FG f g) := by
  refine ⟨?_, fun h => ?_⟩
  · simp only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    refine ⟨?_, by simp [FGraph.gPower, Fin.sum_univ_four, VertexKind.gPower]⟩
    exact
    { wf :=
        { no_external := by intro h; fin_cases h <;> simp
          dual := by intro h; fin_cases h <;> rfl
          no_target_selfloop := by intro h; fin_cases h <;> simp
          signature := by intro v sig hsig; fin_cases v <;> cases hsig <;> exact .inl rfl
          ct_pos := by intro v j hj; fin_cases v <;> simp_all [VertexKind.ctOrder]
          connected := FGraph.connected_of_root _ 0 fun v => by
            fin_cases v
            · rfl
            · exact .single ⟨0, rfl, rfl⟩
            · exact .single ⟨2, rfl, rfl⟩
            · exact .single ⟨1, rfl, rfl⟩ }
      one_target := Finset.card_eq_one.mpr ⟨0, by
        ext v; fin_cases v <;> simp [CutGraph.verticesOfKind]⟩
      currents := ⟨f, g, 1, 2, by simp, rfl, rfl, rfl, rfl, by
        intro u f'' hu; fin_cases u <;> simp_all [VertexKind.photonFlavor]⟩
      no_eikonal := by intro v; fin_cases v <;> simp
      no_pdfOp := by intro v a; fin_cases v <;> simp
      cut_ok := by intro h _; fin_cases h <;> trivial
      target_side := by intro v hv; fin_cases v <;> simp_all
      target_cut := by
        intro v hv s; fin_cases v <;> simp at hv
        cases s; exacts [⟨3, rfl, rfl⟩, ⟨0, rfl, rfl⟩]
      photon_reach := by
        intro v hv; fin_cases v
        · simp at hv
        · exact ⟨1, f, rfl, .refl⟩
        · exact ⟨2, g, rfl, .refl⟩
        · exact ⟨1, f, rfl, .single ⟨by simp, by simp, 9, rfl, rfl⟩⟩ }
  · have := (keep_iff _).mp h true 0 ⟨⟨rfl, rfl⟩, by simp [CutGraph.isQuarkLike]⟩ 1
      ⟨⟨rfl, rfl⟩, by simp [CutGraph.isQuarkLike]⟩
    exact absurd (congrArg Fin.val this) (by simp)

/-- **[R.15a.3.E.h2g18a] Two-flavor cat's ears with the quark counterterm `3` on the right target leg target(`2`)–`3`–`2`(`7`), on the right** (B67, h2h list, lead option (a)):
vertices `0` target, `1` current (left), `2` current (right), `3` `ctQuark f 1`; the chain through
`3` has flavor `f`, the other chain flavor `g`. -/
abbrev catEarsCtQuarkRightFG (f g : Fin nf) : CutGraph nf where
  g :=
    { nV := 4
      nH := 10
      vtx := ![0, 0, 0, 0, 1, 1, 2, 2, 3, 3]
      kind := ![.target, .current g, .current f, .ctQuark f 1]
      pair := ![5, 4, 9, 6, 1, 0, 3, 8, 7, 2]
      pair_invol := by decide
      field := ![.quark g, .antiquark g, .quark f, .antiquark f, .quark g, .antiquark g, .quark f, .antiquark f, .quark f, .antiquark f] }
  side := ![true, true, false, false]

/-- **[R.15a.3.E.h2g18b]** `catEarsCtQuarkRightFG f g` is a DIS cut graph with `gPower = 2` and fails
[R.15a.3.keep] (two quark-like target legs on one side). -/

theorem catEarsCtQuarkRightFG_mem_disGraphs (f g : Fin nf) :
    catEarsCtQuarkRightFG f g ∈ disGraphs nf 2 ∧ ¬ Keep (catEarsCtQuarkRightFG f g) := by
  refine ⟨?_, fun h => ?_⟩
  · simp only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    refine ⟨?_, by simp [FGraph.gPower, Fin.sum_univ_four, VertexKind.gPower]⟩
    exact
    { wf :=
        { no_external := by intro h; fin_cases h <;> simp
          dual := by intro h; fin_cases h <;> rfl
          no_target_selfloop := by intro h; fin_cases h <;> simp
          signature := by intro v sig hsig; fin_cases v <;> cases hsig <;> exact .inl rfl
          ct_pos := by intro v j hj; fin_cases v <;> simp_all [VertexKind.ctOrder]
          connected := FGraph.connected_of_root _ 0 fun v => by
            fin_cases v
            · rfl
            · exact .single ⟨0, rfl, rfl⟩
            · exact .single ⟨3, rfl, rfl⟩
            · exact .single ⟨2, rfl, rfl⟩ }
      one_target := Finset.card_eq_one.mpr ⟨0, by
        ext v; fin_cases v <;> simp [CutGraph.verticesOfKind]⟩
      currents := ⟨g, f, 1, 2, by simp, rfl, rfl, rfl, rfl, by
        intro u f'' hu; fin_cases u <;> simp_all [VertexKind.photonFlavor]⟩
      no_eikonal := by intro v; fin_cases v <;> simp
      no_pdfOp := by intro v a; fin_cases v <;> simp
      cut_ok := by intro h _; fin_cases h <;> trivial
      target_side := by intro v hv; fin_cases v <;> simp_all
      target_cut := by
        intro v hv s; fin_cases v <;> simp at hv
        cases s; exacts [⟨3, rfl, rfl⟩, ⟨0, rfl, rfl⟩]
      photon_reach := by
        intro v hv; fin_cases v
        · simp at hv
        · exact ⟨1, g, rfl, .refl⟩
        · exact ⟨2, f, rfl, .refl⟩
        · exact ⟨2, f, rfl, .single ⟨by simp, by simp, 8, rfl, rfl⟩⟩ }
  · have := (keep_iff _).mp h true 0 ⟨⟨rfl, rfl⟩, by simp [CutGraph.isQuarkLike]⟩ 1
      ⟨⟨rfl, rfl⟩, by simp [CutGraph.isQuarkLike]⟩
    exact absurd (congrArg Fin.val this) (by simp)

/-- **[R.15a.3.E.h2g19a] Two-flavor cat's ears with the quark counterterm `3` on the other right target leg target(`3`)–`3`–`2`(`6`), on the right** (B67, h2h list, lead option (a)):
vertices `0` target, `1` current (left), `2` current (right), `3` `ctQuark f 1`; the chain through
`3` has flavor `f`, the other chain flavor `g`. -/
abbrev catEarsCtQuarkRight'FG (f g : Fin nf) : CutGraph nf where
  g :=
    { nV := 4
      nH := 10
      vtx := ![0, 0, 0, 0, 1, 1, 2, 2, 3, 3]
      kind := ![.target, .current g, .current f, .ctQuark f 1]
      pair := ![5, 4, 7, 8, 1, 0, 9, 2, 3, 6]
      pair_invol := by decide
      field := ![.quark g, .antiquark g, .quark f, .antiquark f, .quark g, .antiquark g, .quark f, .antiquark f, .quark f, .antiquark f] }
  side := ![true, true, false, false]

/-- **[R.15a.3.E.h2g19b]** `catEarsCtQuarkRight'FG f g` is a DIS cut graph with `gPower = 2` and fails
[R.15a.3.keep] (two quark-like target legs on one side). -/

theorem catEarsCtQuarkRight'FG_mem_disGraphs (f g : Fin nf) :
    catEarsCtQuarkRight'FG f g ∈ disGraphs nf 2 ∧ ¬ Keep (catEarsCtQuarkRight'FG f g) := by
  refine ⟨?_, fun h => ?_⟩
  · simp only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    refine ⟨?_, by simp [FGraph.gPower, Fin.sum_univ_four, VertexKind.gPower]⟩
    exact
    { wf :=
        { no_external := by intro h; fin_cases h <;> simp
          dual := by intro h; fin_cases h <;> rfl
          no_target_selfloop := by intro h; fin_cases h <;> simp
          signature := by intro v sig hsig; fin_cases v <;> cases hsig <;> exact .inl rfl
          ct_pos := by intro v j hj; fin_cases v <;> simp_all [VertexKind.ctOrder]
          connected := FGraph.connected_of_root _ 0 fun v => by
            fin_cases v
            · rfl
            · exact .single ⟨0, rfl, rfl⟩
            · exact .single ⟨2, rfl, rfl⟩
            · exact .single ⟨3, rfl, rfl⟩ }
      one_target := Finset.card_eq_one.mpr ⟨0, by
        ext v; fin_cases v <;> simp [CutGraph.verticesOfKind]⟩
      currents := ⟨g, f, 1, 2, by simp, rfl, rfl, rfl, rfl, by
        intro u f'' hu; fin_cases u <;> simp_all [VertexKind.photonFlavor]⟩
      no_eikonal := by intro v; fin_cases v <;> simp
      no_pdfOp := by intro v a; fin_cases v <;> simp
      cut_ok := by intro h _; fin_cases h <;> trivial
      target_side := by intro v hv; fin_cases v <;> simp_all
      target_cut := by
        intro v hv s; fin_cases v <;> simp at hv
        cases s; exacts [⟨2, rfl, rfl⟩, ⟨0, rfl, rfl⟩]
      photon_reach := by
        intro v hv; fin_cases v
        · simp at hv
        · exact ⟨1, g, rfl, .refl⟩
        · exact ⟨2, f, rfl, .refl⟩
        · exact ⟨2, f, rfl, .single ⟨by simp, by simp, 9, rfl, rfl⟩⟩ }
  · have := (keep_iff _).mp h true 0 ⟨⟨rfl, rfl⟩, by simp [CutGraph.isQuarkLike]⟩ 1
      ⟨⟨rfl, rfl⟩, by simp [CutGraph.isQuarkLike]⟩
    exact absurd (congrArg Fin.val this) (by simp)

/-- **[R.15a.3.E.h2g20a] Two-flavor cat's ears with the quark counterterm `3` on the left target leg target(`0`)–`3`–`1`(`5`), on the right of the cut (the line `3`–`1` is cut)** (B67, h2h list, lead option (a)):
vertices `0` target, `1` current (left), `2` current (right), `3` `ctQuark f 1`; the chain through
`3` has flavor `f`, the other chain flavor `g`. -/
abbrev catEarsCtQuarkLeftCut (f g : Fin nf) : CutGraph nf where
  g :=
    { nV := 4
      nH := 10
      vtx := ![0, 0, 0, 0, 1, 1, 2, 2, 3, 3]
      kind := ![.target, .current f, .current g, .ctQuark f 1]
      pair := ![9, 4, 7, 6, 1, 8, 3, 2, 5, 0]
      pair_invol := by decide
      field := ![.quark f, .antiquark f, .quark g, .antiquark g, .quark f, .antiquark f, .quark g, .antiquark g, .quark f, .antiquark f] }
  side := ![true, true, false, false]

/-- **[R.15a.3.E.h2g20b]** `catEarsCtQuarkLeftCut f g` is a DIS cut graph with `gPower = 2` and fails
[R.15a.3.keep] (two quark-like target legs on one side). -/

theorem catEarsCtQuarkLeftCut_mem_disGraphs (f g : Fin nf) :
    catEarsCtQuarkLeftCut f g ∈ disGraphs nf 2 ∧ ¬ Keep (catEarsCtQuarkLeftCut f g) := by
  refine ⟨?_, fun h => ?_⟩
  · simp only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    refine ⟨?_, by simp [FGraph.gPower, Fin.sum_univ_four, VertexKind.gPower]⟩
    exact
    { wf :=
        { no_external := by intro h; fin_cases h <;> simp
          dual := by intro h; fin_cases h <;> rfl
          no_target_selfloop := by intro h; fin_cases h <;> simp
          signature := by intro v sig hsig; fin_cases v <;> cases hsig <;> exact .inl rfl
          ct_pos := by intro v j hj; fin_cases v <;> simp_all [VertexKind.ctOrder]
          connected := FGraph.connected_of_root _ 0 fun v => by
            fin_cases v
            · rfl
            · exact .single ⟨1, rfl, rfl⟩
            · exact .single ⟨2, rfl, rfl⟩
            · exact .single ⟨0, rfl, rfl⟩ }
      one_target := Finset.card_eq_one.mpr ⟨0, by
        ext v; fin_cases v <;> simp [CutGraph.verticesOfKind]⟩
      currents := ⟨f, g, 1, 2, by simp, rfl, rfl, rfl, rfl, by
        intro u f'' hu; fin_cases u <;> simp_all [VertexKind.photonFlavor]⟩
      no_eikonal := by intro v; fin_cases v <;> simp
      no_pdfOp := by intro v a; fin_cases v <;> simp
      cut_ok := by intro h _; fin_cases h <;> trivial
      target_side := by intro v hv; fin_cases v <;> simp_all
      target_cut := by
        intro v hv s; fin_cases v <;> simp at hv
        cases s; exacts [⟨3, rfl, rfl⟩, ⟨1, rfl, rfl⟩]
      photon_reach := by
        intro v hv; fin_cases v
        · simp at hv
        · exact ⟨1, f, rfl, .refl⟩
        · exact ⟨2, g, rfl, .refl⟩
        · exact ⟨1, f, rfl, .single ⟨by simp, by simp, 8, rfl, rfl⟩⟩ }
  · have := (keep_iff _).mp h false 2 ⟨⟨rfl, rfl⟩, by simp [CutGraph.isQuarkLike]⟩ 3
      ⟨⟨rfl, rfl⟩, by simp [CutGraph.isQuarkLike]⟩
    exact absurd (congrArg Fin.val this) (by simp)

/-- **[R.15a.3.E.h2g21a] Two-flavor cat's ears with the quark counterterm `3` on the other left target leg target(`1`)–`3`–`1`(`4`), on the right of the cut** (B67, h2h list, lead option (a)):
vertices `0` target, `1` current (left), `2` current (right), `3` `ctQuark f 1`; the chain through
`3` has flavor `f`, the other chain flavor `g`. -/
abbrev catEarsCtQuarkLeft'Cut (f g : Fin nf) : CutGraph nf where
  g :=
    { nV := 4
      nH := 10
      vtx := ![0, 0, 0, 0, 1, 1, 2, 2, 3, 3]
      kind := ![.target, .current f, .current g, .ctQuark f 1]
      pair := ![5, 8, 7, 6, 9, 0, 3, 2, 1, 4]
      pair_invol := by decide
      field := ![.quark f, .antiquark f, .quark g, .antiquark g, .quark f, .antiquark f, .quark g, .antiquark g, .quark f, .antiquark f] }
  side := ![true, true, false, false]

/-- **[R.15a.3.E.h2g21b]** `catEarsCtQuarkLeft'Cut f g` is a DIS cut graph with `gPower = 2` and fails
[R.15a.3.keep] (two quark-like target legs on one side). -/

theorem catEarsCtQuarkLeft'Cut_mem_disGraphs (f g : Fin nf) :
    catEarsCtQuarkLeft'Cut f g ∈ disGraphs nf 2 ∧ ¬ Keep (catEarsCtQuarkLeft'Cut f g) := by
  refine ⟨?_, fun h => ?_⟩
  · simp only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    refine ⟨?_, by simp [FGraph.gPower, Fin.sum_univ_four, VertexKind.gPower]⟩
    exact
    { wf :=
        { no_external := by intro h; fin_cases h <;> simp
          dual := by intro h; fin_cases h <;> rfl
          no_target_selfloop := by intro h; fin_cases h <;> simp
          signature := by intro v sig hsig; fin_cases v <;> cases hsig <;> exact .inl rfl
          ct_pos := by intro v j hj; fin_cases v <;> simp_all [VertexKind.ctOrder]
          connected := FGraph.connected_of_root _ 0 fun v => by
            fin_cases v
            · rfl
            · exact .single ⟨0, rfl, rfl⟩
            · exact .single ⟨2, rfl, rfl⟩
            · exact .single ⟨1, rfl, rfl⟩ }
      one_target := Finset.card_eq_one.mpr ⟨0, by
        ext v; fin_cases v <;> simp [CutGraph.verticesOfKind]⟩
      currents := ⟨f, g, 1, 2, by simp, rfl, rfl, rfl, rfl, by
        intro u f'' hu; fin_cases u <;> simp_all [VertexKind.photonFlavor]⟩
      no_eikonal := by intro v; fin_cases v <;> simp
      no_pdfOp := by intro v a; fin_cases v <;> simp
      cut_ok := by intro h _; fin_cases h <;> trivial
      target_side := by intro v hv; fin_cases v <;> simp_all
      target_cut := by
        intro v hv s; fin_cases v <;> simp at hv
        cases s; exacts [⟨3, rfl, rfl⟩, ⟨0, rfl, rfl⟩]
      photon_reach := by
        intro v hv; fin_cases v
        · simp at hv
        · exact ⟨1, f, rfl, .refl⟩
        · exact ⟨2, g, rfl, .refl⟩
        · exact ⟨1, f, rfl, .single ⟨by simp, by simp, 9, rfl, rfl⟩⟩ }
  · have := (keep_iff _).mp h false 2 ⟨⟨rfl, rfl⟩, by simp [CutGraph.isQuarkLike]⟩ 3
      ⟨⟨rfl, rfl⟩, by simp [CutGraph.isQuarkLike]⟩
    exact absurd (congrArg Fin.val this) (by simp)

/-- **[R.15a.3.E.h2g22a] Two-flavor cat's ears with the quark counterterm `3` on the other right target leg target(`3`)–`3`–`2`(`6`), on the left of the cut (the line `3`–`2` is cut)** (B67, h2h list, lead option (a)):
vertices `0` target, `1` current (left), `2` current (right), `3` `ctQuark f 1`; the chain through
`3` has flavor `f`, the other chain flavor `g`. -/
abbrev catEarsCtQuarkRight'Cut (f g : Fin nf) : CutGraph nf where
  g :=
    { nV := 4
      nH := 10
      vtx := ![0, 0, 0, 0, 1, 1, 2, 2, 3, 3]
      kind := ![.target, .current g, .current f, .ctQuark f 1]
      pair := ![5, 4, 7, 8, 1, 0, 9, 2, 3, 6]
      pair_invol := by decide
      field := ![.quark g, .antiquark g, .quark f, .antiquark f, .quark g, .antiquark g, .quark f, .antiquark f, .quark f, .antiquark f] }
  side := ![true, true, false, true]

/-- **[R.15a.3.E.h2g22b]** `catEarsCtQuarkRight'Cut f g` is a DIS cut graph with `gPower = 2` and fails
[R.15a.3.keep] (two quark-like target legs on one side). -/

theorem catEarsCtQuarkRight'Cut_mem_disGraphs (f g : Fin nf) :
    catEarsCtQuarkRight'Cut f g ∈ disGraphs nf 2 ∧ ¬ Keep (catEarsCtQuarkRight'Cut f g) := by
  refine ⟨?_, fun h => ?_⟩
  · simp only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    refine ⟨?_, by simp [FGraph.gPower, Fin.sum_univ_four, VertexKind.gPower]⟩
    exact
    { wf :=
        { no_external := by intro h; fin_cases h <;> simp
          dual := by intro h; fin_cases h <;> rfl
          no_target_selfloop := by intro h; fin_cases h <;> simp
          signature := by intro v sig hsig; fin_cases v <;> cases hsig <;> exact .inl rfl
          ct_pos := by intro v j hj; fin_cases v <;> simp_all [VertexKind.ctOrder]
          connected := FGraph.connected_of_root _ 0 fun v => by
            fin_cases v
            · rfl
            · exact .single ⟨0, rfl, rfl⟩
            · exact .single ⟨2, rfl, rfl⟩
            · exact .single ⟨3, rfl, rfl⟩ }
      one_target := Finset.card_eq_one.mpr ⟨0, by
        ext v; fin_cases v <;> simp [CutGraph.verticesOfKind]⟩
      currents := ⟨g, f, 1, 2, by simp, rfl, rfl, rfl, rfl, by
        intro u f'' hu; fin_cases u <;> simp_all [VertexKind.photonFlavor]⟩
      no_eikonal := by intro v; fin_cases v <;> simp
      no_pdfOp := by intro v a; fin_cases v <;> simp
      cut_ok := by intro h _; fin_cases h <;> trivial
      target_side := by intro v hv; fin_cases v <;> simp_all
      target_cut := by
        intro v hv s; fin_cases v <;> simp at hv
        cases s; exacts [⟨2, rfl, rfl⟩, ⟨0, rfl, rfl⟩]
      photon_reach := by
        intro v hv; fin_cases v
        · simp at hv
        · exact ⟨1, g, rfl, .refl⟩
        · exact ⟨2, f, rfl, .refl⟩
        · exact ⟨2, f, rfl, .single ⟨by simp, by simp, 9, rfl, rfl⟩⟩ }
  · have := (keep_iff _).mp h true 0 ⟨⟨rfl, rfl⟩, by simp [CutGraph.isQuarkLike]⟩ 1
      ⟨⟨rfl, rfl⟩, by simp [CutGraph.isQuarkLike]⟩
    exact absurd (congrArg Fin.val this) (by simp)

/-- **[R.15a.3.E.h2g23] The single-flavor cat's-ears counterterm graphs are the `f = g` case**
of the two-flavor ones ([R.15a.3.E.h2g1]–[R.15a.3.E.h2g10a]). -/
theorem catEarsCtFG_self (f : Fin nf) :
    catEarsCtCurrentLeftFG f f = catEarsCtCurrentLeft f ∧
      catEarsCtCurrentRightFG f f = catEarsCtCurrentRight f ∧
      catEarsCtQuarkLeftFG f f = catEarsCtQuarkLeft f ∧
      catEarsCtQuarkLeft'FG f f = catEarsCtQuarkLeft' f ∧
      catEarsCtQuarkRightFG f f = catEarsCtQuarkRight f ∧
      catEarsCtQuarkRight'FG f f = catEarsCtQuarkRight' f :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩


/-- **[R.15a.3.E.h2i2] Counterterm coefficients of the two-flavor cat's-ears counterterm
families** ([GE.15l], B67 h2i): `δ₁ = ct(ctCurrent f 1)` for `catEarsCtCurrent{Left,Right}FG f g`,
`δ₂ = ct(ctQuark f 1)` for the eight `catEarsCtQuark…{FG,Cut} f g` (each has a single counterterm
vertex, as [R.15a.3.E.h2i1]). -/
theorem ctCoeff_catEarsCtFG (f g : Fin nf) (ε : ℂ) :
    (∀ t : GE.Term (catEarsCtCurrentLeftFG f g), GE.ctCoeff t ε = t.kin.ct (.ctCurrent f 1) ε) ∧
    (∀ t : GE.Term (catEarsCtCurrentRightFG f g), GE.ctCoeff t ε = t.kin.ct (.ctCurrent f 1) ε) ∧
    (∀ t : GE.Term (catEarsCtQuarkLeftFG f g), GE.ctCoeff t ε = t.kin.ct (.ctQuark f 1) ε) ∧
    (∀ t : GE.Term (catEarsCtQuarkLeft'FG f g), GE.ctCoeff t ε = t.kin.ct (.ctQuark f 1) ε) ∧
    (∀ t : GE.Term (catEarsCtQuarkRightFG f g), GE.ctCoeff t ε = t.kin.ct (.ctQuark f 1) ε) ∧
    (∀ t : GE.Term (catEarsCtQuarkRight'FG f g), GE.ctCoeff t ε = t.kin.ct (.ctQuark f 1) ε) ∧
    (∀ t : GE.Term (catEarsCtQuarkLeftCut f g), GE.ctCoeff t ε = t.kin.ct (.ctQuark f 1) ε) ∧
    (∀ t : GE.Term (catEarsCtQuarkLeft'Cut f g), GE.ctCoeff t ε = t.kin.ct (.ctQuark f 1) ε) ∧
    (∀ t : GE.Term (catEarsCtQuarkRightCut f g), GE.ctCoeff t ε = t.kin.ct (.ctQuark f 1) ε) ∧
    (∀ t : GE.Term (catEarsCtQuarkRight'Cut f g), GE.ctCoeff t ε = t.kin.ct (.ctQuark f 1) ε) := by
  refine ⟨fun t => ?_, fun t => ?_, fun t => ?_, fun t => ?_, fun t => ?_, fun t => ?_,
    fun t => ?_, fun t => ?_, fun t => ?_, fun t => ?_⟩
  · exact (GE.ctCoeff_single t 1 rfl
      (fun v hv => by fin_cases v <;> simp_all [VertexKind.ctOrder]) ε).1
  · exact (GE.ctCoeff_single t 2 rfl
      (fun v hv => by fin_cases v <;> simp_all [VertexKind.ctOrder]) ε).1
  · exact (GE.ctCoeff_single t 3 rfl
      (fun v hv => by fin_cases v <;> simp_all [VertexKind.ctOrder]) ε).1
  · exact (GE.ctCoeff_single t 3 rfl
      (fun v hv => by fin_cases v <;> simp_all [VertexKind.ctOrder]) ε).1
  · exact (GE.ctCoeff_single t 3 rfl
      (fun v hv => by fin_cases v <;> simp_all [VertexKind.ctOrder]) ε).1
  · exact (GE.ctCoeff_single t 3 rfl
      (fun v hv => by fin_cases v <;> simp_all [VertexKind.ctOrder]) ε).1
  · exact (GE.ctCoeff_single t 3 rfl
      (fun v hv => by fin_cases v <;> simp_all [VertexKind.ctOrder]) ε).1
  · exact (GE.ctCoeff_single t 3 rfl
      (fun v hv => by fin_cases v <;> simp_all [VertexKind.ctOrder]) ε).1
  · exact (GE.ctCoeff_single t 3 rfl
      (fun v hv => by fin_cases v <;> simp_all [VertexKind.ctOrder]) ε).1
  · exact (GE.ctCoeff_single t 3 rfl
      (fun v hv => by fin_cases v <;> simp_all [VertexKind.ctOrder]) ε).1

end DISFact
