import DISFact.Assembly.NonVacuityLadderGraph
import DISFact.Assembly.NonVacuityClassify
import DISFact.Assembly.CtClassify

/-!
# [P5.V.1.L4] The cuts of a ladder graph

A forward graph with the ladder order of the quark line has at most one cut whose remainder is not `0` for the witness: the
gluon and the quark line between the two photon vertices are cut. This cut is a labelling of `ladderG`. In the crossed cut
two cut lines carry the same loop momentum, so the cut Jacobian is `0`.
-/

namespace DISFact.NonVac

open Complex Filter Set Topology MeasureTheory _root_.DISFact.GE _root_.DISFact.CtGraphs _root_.DISFact.RegionReal
  _root_.DISFact.HardKernelReal _root_.DISFact.OrderTwo NonVacuityPdf

variable {nf : ℕ} {G : FGraph nf} {f : Fin nf} {T p q y z : Fin G.nV}

/-- **[P5.V.1.L4.f1]** The steps of the quark line of a ladder graph. -/
theorem ladder_steps (H : HasQuarkOrder G f .ladder T p q y z) :
    QuarkStep G f T p ∧ QuarkStep G f p y ∧ QuarkStep G f y z ∧ QuarkStep G f z q ∧ QuarkStep G f q T := by
  have h := H.chain
  simp only [QuarkLineOrder.word, List.cons_append, List.nil_append, List.isChain_cons_cons, List.isChain_singleton,
    and_true] at h
  exact h

/-- **[P5.V.1.L4.f2]** A quark half-edge at the start of a step ends at the end of the step. -/
theorem quark_end {o : QuarkLineOrder} (H : HasQuarkOrder G f o T p q y z) {a b : Fin G.nV} (hs : QuarkStep G f a b)
    {h : Fin G.nH} (hv : G.vtx h = a) (hf : G.field h = .quark f) : G.vtx (G.pair h) = b := by
  obtain ⟨h', a1, a2, a3⟩ := hs
  rw [← a3, H.verts.uniq h h' (hv.trans a1.symm) (hf.trans a2.symm)]

/-- **[P5.V.1.L4.f3]** An antiquark half-edge at the end of a step comes from the start of the step. -/
theorem antiquark_end {o : QuarkLineOrder} (H : HasQuarkOrder G f o T p q y z) {a b : Fin G.nV} (hs : QuarkStep G f a b)
    {h : Fin G.nH} (hv : G.vtx h = b) (hf : G.field h = .antiquark f) : G.vtx (G.pair h) = a := by
  obtain ⟨h', a1, a2, a3⟩ := hs
  have h1 : G.pair h' = h := H.verts.uniq _ _ (a3.trans hv.symm) (by rw [H.verts.wf.dual, a2, hf]; rfl)
  rw [← h1, G.pair_invol, a1]

/-- **[P5.V.1.L4.f4]** The skeleton of the real cut of a ladder graph. -/
theorem ladder_skel (H : HasQuarkOrder G f .ladder T p q y z) {s : Fin G.nV → Bool} (hT : s T = true) (hp : s p = true)
    (hq : s q = false) (hy : s y = true) (hz : s z = false) :
    HasSkel (⟨G, s⟩ : CutGraph nf) ![T, y, z, p, q] (OrderTwoShape.ladder.flav f f) (OrderTwoShape.ladder.next false)
      OrderTwoShape.ladder.joined
      ![true, true, false, OrderTwoShape.ladder.sides.1, OrderTwoShape.ladder.sides.2] := by
  obtain ⟨s1, s2, s3, s4, s5⟩ := ladder_steps H
  have hn := H.verts.nodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true,
    and_true] at hn
  obtain ⟨⟨n1, n2, n3, n4⟩, ⟨n5, n6, n7⟩, ⟨n8, n9⟩, n10⟩ := hn
  obtain ⟨g, g1, g2, g3⟩ := H.gluon
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hl : List.ofFn (![T, y, z, p, q] : Fin 5 → Fin G.nV) = [T, y, z, p, q] := rfl
    refine List.nodup_ofFn.1 ?_
    rw [hl]
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true]
    exact ⟨⟨n3, n4, n1, n2⟩, ⟨n10, Ne.symm n6, Ne.symm n8⟩, ⟨Ne.symm n7, Ne.symm n9⟩, n5⟩
  · intro w
    rcases H.verts.cover w with rfl | rfl | rfl | rfl | rfl
    exacts [⟨0, rfl⟩, ⟨3, rfl⟩, ⟨4, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]
  · intro i
    fin_cases i
    exacts [H.verts.kT, H.kx, H.ky, H.kp, H.kq]
  · intro i
    fin_cases i
    exacts [hT, hy, hz, hp, hq]
  · intro i h hv hf
    fin_cases i
    exacts [quark_end H s3 hv hf, quark_end H s4 hv hf, quark_end H s2 hv hf, quark_end H s5 hv hf]
  · intro i h hv hf
    fin_cases i
    exacts [antiquark_end H s2 hv hf, antiquark_end H s3 hv hf, antiquark_end H s1 hv hf, antiquark_end H s4 hv hf]
  · intro h hv hf
    have : h = g := H.verts.uniq h g (hv.trans g1.symm) (hf.trans g2.symm)
    rw [this]; exact g3
  · intro h hv hf
    have : h = G.pair g := H.verts.uniq h _ (hv.trans g3.symm) (hf.trans (by rw [H.verts.wf.dual, g2]; rfl))
    rw [this]
    change G.vtx (G.pair (G.pair g)) = p
    rw [G.pair_invol, g1]

/-- **[P5.V.1.L4.f5]** Two cut lines with the same loop momentum: the graph value and the region terms are `0`. -/
theorem ladder_parallel_zero {th : QCDTheory} (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf) (i : StructFn)
    (x Q μ : ℝ) (ε : ℂ) {Γ : CutGraph th.nf} {h1 h2 : Fin Γ.g.nH} (m1 : h1 ∈ cutReps (Γ := Γ)) (m2 : h2 ∈ cutReps (Γ := Γ))
    (hne : h1 ≠ h2) (hR : ∀ R : MomentumRouting Γ, ∀ j, R.loopCoeff h1 j = R.loopCoeff h2 j) :
    evalD radialDimReg (disExpr th ct T Γ i x Q μ) ε = 0 ∧
      (∑ A, evalD radialDimReg (regionTermExpr th ct T Γ i x Q μ A) ε) = 0 := by
  obtain ⟨a, ha⟩ := List.mem_iff_get.1 m1
  obtain ⟨b, hb⟩ := List.mem_iff_get.1 m2
  have hab : a ≠ b := by
    rintro rfl
    exact hne (ha.symm.trans hb)
  refine evalD_disExpr_and_regions_of_routing ct T i x Q μ ε (fun _ => True) (fun _ _ => trivial) (fun t _ _ hp => ?_)
  have hdet : (cutMat t).det = 0 := by
    refine Matrix.det_zero_of_row_eq hab ?_
    funext col
    simp only [cutMat]
    cases (solveLoops t)[col.val]? with
    | none => rfl
    | some j =>
      change ((t.route.loopCoeff ((cutReps (Γ := Γ)).get a) j : ℤ) : ℝ) = ((t.route.loopCoeff ((cutReps (Γ := Γ)).get b) j : ℤ) : ℝ)
      rw [ha, hb, hR]
  rw [termEvalD_of_pdfCt_none _ _ hp]
  refine termEvalDBare_eq_zero_of_termEvalDAt t (fun r hard dir lsq ℓ η e => ?_) (fun hard dir lsq ℓ η e => by
    simp [termEvalDBlobAt, cutJac, hdet]) ε
  have h : (cutMat (t.withRes r)).det = 0 := hdet
  simp [termEvalDAt, cutJac, h]

/-- **[P5.V.1.L4.f6] The crossed cut of a ladder graph** has the remainder `0`: the quark lines on both sides of the photon
vertices are cut, and they carry the same loop momentum. -/
theorem ladder_crossed_zero {th : QCDTheory} (ct : CounterTerms th.nf) (T₀ : TargetSubgraph th.nf) (i : StructFn)
    (x Q μ : ℝ) (ε : ℂ) {G : FGraph th.nf} {f : Fin th.nf} {T p q y z : Fin G.nV} (H : HasQuarkOrder G f .ladder T p q y z)
    {s : Fin G.nV → Bool} (hp : s p = true) (hq : s q = false) (hy : s y = false) (hz : s z = true) :
    remainderValueDExt radialDimReg th ct T₀ ⟨G, s⟩ i x Q μ ε = 0 := by
  obtain ⟨-, ⟨h1, a1, a2, a3⟩, ⟨h2, b1, b2, b3⟩, ⟨h3, c1, c2, c3⟩, -⟩ := ladder_steps H
  have hn := H.verts.nodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true,
    and_true] at hn
  obtain ⟨⟨n1, n2, n3, n4⟩, ⟨n5, n6, n7⟩, ⟨n8, n9⟩, n10⟩ := hn
  have hng : ∀ w, w = y ∨ w = z → ∀ h ∈ (G.halfEdgesAt w).filter (fun h => G.field h = .gluon), False := by
    intro w hw h hh
    obtain ⟨e1, e2⟩ := Finset.mem_filter.1 hh
    have e3 : G.vtx h = w := by simpa [FGraph.halfEdgesAt] using e1
    rcases H.verts.gluon h e2 with e | e <;> rcases hw with rfl | rfl <;> simp_all
  have hR : ∀ R : MomentumRouting (⟨G, s⟩ : CutGraph th.nf), ∀ j, R.loopCoeff h1 j = R.loopCoeff h3 j := by
    intro R j
    have k1 := H.loopCoeff_step R j (a3.trans b1.symm) a2 b2
    have k2 := H.loopCoeff_step R j (b3.trans c1.symm) b2 c2
    rw [Finset.sum_eq_zero fun h hh => (hng _ (.inl b1) h hh).elim, sub_zero] at k1
    rw [Finset.sum_eq_zero fun h hh => (hng _ (.inr c1) h hh).elim, sub_zero] at k2
    exact (k2.trans k1).symm
  have hne : h1 ≠ h3 := fun h => n7 (by rw [← a1, h, c1])
  have hm : ∀ {h a b}, G.vtx h = a → G.vtx (G.pair h) = b → G.kind a ≠ .target → G.kind b ≠ .target → s a = true →
      s b = false → G.field h = .quark f → h ∈ cutReps (Γ := (⟨G, s⟩ : CutGraph th.nf)) := by
    intro h a b e1 e2 e3 e4 e5 e6 e7
    refine List.mem_filter.2 ⟨List.mem_finRange _, ?_⟩
    simp only [Canon.isCut, e1, e2, e5, e6, e7, Bool.and_eq_true, bne_iff_ne, ne_eq]
    exact ⟨⟨⟨⟨e3, e4⟩, by decide⟩, trivial⟩, by simp⟩
  have h := ladder_parallel_zero ct T₀ i x Q μ ε (Γ := ⟨G, s⟩)
    (hm a1 a3 (by rw [H.kp]; simp) (by rw [H.kx]; simp) hp hy a2)
    (hm c1 c3 (by rw [H.ky]; simp) (by rw [H.kq]; simp) hz hq c2) hne hR
  have hct : hasCt (Γ := (⟨G, s⟩ : CutGraph th.nf)) = false := by
    simp only [hasCt, List.any_eq_false]
    intro w _
    rcases H.verts.cover w with rfl | rfl | rfl | rfl | rfl
    exacts [by rw [H.verts.kT]; simp [VertexKind.ctOrder], by rw [H.kp]; simp [VertexKind.ctOrder],
      by rw [H.kq]; simp [VertexKind.ctOrder], by rw [H.kx]; simp [VertexKind.ctOrder], by rw [H.ky]; simp [VertexKind.ctOrder]]
  rw [ladder_remainder_split, h.1, h.2, remainderUVValueD_eq_zero_of_uvSubsOf_nil radialDimReg ct T₀ i x Q μ hct
    fun R _ => H.uvSubsOf_eq_nil_of_gluon_cut (by rw [hp, hq]; decide) R]
  simp

/-- **[P5.V.1.L4.d] The cut sum of a ladder graph for the witness.** Either it is `0` for all arguments, or it is the
remainder of one labelling of `ladderG`. -/
theorem ladder_cut_sum {th : QCDTheory} (ct : CounterTerms th.nf) (f : Fin th.nf) {G : FGraph th.nf} {T p q y z : Fin G.nV}
    (H : HasQuarkOrder G f .ladder T p q y z) :
    (∀ (i : StructFn) (x Q μ : ℝ) (ε : ℂ), ∑ s ∈ cutsOf th.nf 2 G,
        remainderValueDExt radialDimReg th ct (edgeQuarkTarget th.nf f) ⟨G, s⟩ i x Q μ ε = 0) ∨
      ∃ (σV : Equiv.Perm (Fin (ladderG f).g.nV)) (σH : Equiv.Perm (Fin (ladderG f).g.nH)),
        ∀ (i : StructFn) (x Q μ : ℝ) (ε : ℂ), ∑ s ∈ cutsOf th.nf 2 G,
          remainderValueDExt radialDimReg th ct (edgeQuarkTarget th.nf f) ⟨G, s⟩ i x Q μ ε =
            remainderValueDExt radialDimReg th ct (edgeQuarkTarget th.nf f) ((ladderG f).relabel σV σH) i x Q μ ε := by
  classical
  have hD : ∀ s ∈ cutsOf th.nf 2 G, (⟨G, s⟩ : CutGraph th.nf).IsDIS := fun s hs => by
    have h : (⟨G, s⟩ : CutGraph th.nf) ∈ disGraphs th.nf 2 := by
      simpa only [cutsOf, Finset.mem_filter, Finset.mem_univ, true_and] using hs
    simp only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at h
    exact h.1
  have hz : ∀ s ∈ cutsOf th.nf 2 G, ¬ (s p = true ∧ s q = false ∧ s y = true ∧ s z = false) →
      ∀ (i : StructFn) (x Q μ : ℝ) (ε : ℂ),
        remainderValueDExt radialDimReg th ct (edgeQuarkTarget th.nf f) ⟨G, s⟩ i x Q μ ε = 0 := by
    intro s hs hn i x Q μ ε
    by_cases hc : QuarkLineOrder.ladder.CutSides (s p) (s q) (s y) (s z)
    · obtain ⟨h1, h2, h3⟩ := hc
      cases h4 : s y
      · have h5 : s z = true := by cases h6 : s z; exacts [absurd (h4.trans h6.symm) h3, rfl]
        exact ladder_crossed_zero ct _ i x Q μ ε H h1 h2 h4 h5
      · have h5 : s z = false := by cases h6 : s z; exacts [rfl, absurd (h4.trans h6.symm) h3]
        exact absurd ⟨h1, h2, h4, h5⟩ hn
    · exact NonVacuityZero.remainder_eq_zero_of_not_cutSides ct f H hs hc i x Q μ ε
  by_cases hex : ∃ s ∈ cutsOf th.nf 2 G, s p = true ∧ s q = false ∧ s y = true ∧ s z = false
  swap
  · left
    intro i x Q μ ε
    exact Finset.sum_eq_zero fun s hs => hz s hs (fun h => hex ⟨s, hs, h⟩) i x Q μ ε
  obtain ⟨s, hs, h1, h2, h3, h4⟩ := hex
  have hT : ∀ s' ∈ cutsOf th.nf 2 G, s' T = true := fun s' hs' => (hD s' hs').target_side T H.verts.kT
  obtain ⟨σV, σH, e⟩ : ∃ (σV : Equiv.Perm (Fin (ladderG f).g.nV)) (σH : Equiv.Perm (Fin (ladderG f).g.nH)),
      (ladderG f).relabel σV σH = ⟨G, s⟩ := by
    have h := exists_relabel_of_skel (Γ := ⟨G, s⟩) H.verts.wf (S := .ladder) (anti := false)
      (ladder_skel H (hT s hs) h1 h2 h3 h4)
    have key : ∀ Γ₀ : CutGraph th.nf, OrderTwoShape.ladder.graph f f false = Γ₀ →
        ∃ (σV : Equiv.Perm (Fin Γ₀.g.nV)) (σH : Equiv.Perm (Fin Γ₀.g.nH)), Γ₀.relabel σV σH = ⟨G, s⟩ := by
      rintro _ rfl; exact h
    exact key _ (graph_eq f f).1
  right
  refine ⟨σV, σH, fun i x Q μ ε => ?_⟩
  rw [e]
  refine Finset.sum_eq_single_of_mem s hs fun s' hs' hne => hz s' hs' (fun h => hne ?_) i x Q μ ε
  funext w
  rcases H.verts.cover w with rfl | rfl | rfl | rfl | rfl
  exacts [(hT s' hs').trans (hT s hs).symm, h.1.trans h1.symm, h.2.1.trans h2.symm, h.2.2.1.trans h3.symm,
    h.2.2.2.trans h4.symm]

end DISFact.NonVac
