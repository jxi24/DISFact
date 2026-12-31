import DISFact.Assembly.NonVacuityStruckBorn
import DISFact.Assembly.WitnessQuarkCuts
import DISFact.Assembly.OrderTwoZeros
import DISFact.Assembly.OrderTwoFiniteEpsSum
import DISFact.Assembly.UVStruckLabelSide
import DISFact.Assembly.UVCancelNonCt

/-!
# [P5.V.1.S3] The struck line: vertex order and general remainder lemmas

For the quark flow a struck-line forward graph has four DIS cuts: the real cut, the two virtual cuts, and the crossed cut
with four cut lines, whose values vanish. The remainders of the first three are given by the exact value, the region term
and the UV value.
-/

namespace DISFact.NonVac

open Complex Filter Set Topology MeasureTheory _root_.DISFact.GE _root_.DISFact.CtGraphs _root_.DISFact.RegionReal
  _root_.DISFact.OrderTwo _root_.DISFact.HardKernelReal

variable {nf : ℕ}

/-- **[P5.V.1.S3.d1]** The uncut struck line with the sides `b`, `c` of the two gluon vertices, quark flow. -/
abbrev struckCut (f : Fin nf) (b c : Bool) : CutGraph nf :=
  HardKernelReal.realG f ![3, 4, 7, 0, 1, 9, 10, 2, 11, 5, 6, 8] (by decide) b c

/-- **[P5.V.1.S3.b5b]** A relabelled graph is in the labelling class. -/
theorem relabel_mem {Γ₁ Γ₀ : CutGraph nf} (h : Γ₁ = Γ₀) (σV : Equiv.Perm (Fin Γ₀.g.nV)) (σH : Equiv.Perm (Fin Γ₀.g.nH)) :
    Γ₀.relabel σV σH ∈ labellings Γ₁ := by
  classical
  subst h
  exact Finset.mem_image.mpr ⟨(σV, σH), Finset.mem_univ _, rfl⟩

/-- **[P5.V.1.S3.b5d]** A relabelled graph is in its own labelling class. -/
theorem relabel_mem_self (Γ₀ : CutGraph nf) (σV : Equiv.Perm (Fin Γ₀.g.nV)) (σH : Equiv.Perm (Fin Γ₀.g.nH)) :
    Γ₀.relabel σV σH ∈ labellings Γ₀ := relabel_mem rfl σV σH

/-- **[P5.V.1.S3.b6a]** Labelling classes are closed under relabelling. -/
theorem relabel_mem_of_mem {Γ Γ₀ : CutGraph nf} (h : Γ ∈ labellings Γ₀) (σV : Equiv.Perm (Fin Γ.g.nV))
    (σH : Equiv.Perm (Fin Γ.g.nH)) : Γ.relabel σV σH ∈ labellings Γ₀ := by
  classical
  obtain ⟨⟨a, b⟩, -, rfl⟩ := Finset.mem_image.mp h
  exact Finset.mem_image.mpr ⟨(a.trans σV, b.trans σH), Finset.mem_univ _, rfl⟩

/-- **[P5.V.1.S3.b1]** The order of the vertices on the quark line. -/
theorem struck_order (f : Fin nf) : HasQuarkOrder (struckCut f true false).g f .struck (0 : Fin 5) (3 : Fin 5) (4 : Fin 5)
    (1 : Fin 5) (2 : Fin 5) where
  verts := {
    wf := (HardKernelReal.isDIS_real f).2.2.2.wf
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
  kp := rfl
  kq := rfl
  kx := rfl
  ky := rfl
  chain := by
    simp only [QuarkLineOrder.word, List.cons_append, List.nil_append, List.isChain_cons_cons, List.isChain_singleton,
      and_true]
    exact ⟨⟨(0 : Fin 12), rfl, rfl, rfl⟩, ⟨(2 : Fin 12), rfl, rfl, rfl⟩, ⟨(6 : Fin 12), rfl, rfl, rfl⟩,
      ⟨(9 : Fin 12), rfl, rfl, rfl⟩, ⟨(4 : Fin 12), rfl, rfl, rfl⟩⟩
  gluon := ⟨(8 : Fin 12), rfl, rfl, rfl⟩

/-- **[P5.V.1.S3.b2]** No UV subtraction on the cuts of the gluon line, on every labelling. -/
theorem uvSubsOf_struckCut (f : Fin nf) {b c : Bool} (h : b ≠ c) (σV : Equiv.Perm (Fin (struckCut f b c).g.nV))
    (σH : Equiv.Perm (Fin (struckCut f b c).g.nH)) (R : MomentumRouting ((struckCut f b c).relabel σV σH)) :
    uvSubsOf R = [] := by
  have hn : uvSubsOf R.unrelabel = [] :=
    (struck_order f).uvSubsOf_eq_nil_of_gluon_cut (s := ![true, true, false, b, c]) h R.unrelabel
  rw [← uvSubsOf_unrelabel (Γ := struckCut f b c) (HardKernelReal.isDIS_real f).2.2.2.wf R] at hn
  exact List.map_eq_nil_iff.1 hn

/-- **[P5.V.1.S3.b3]** No counterterm vertex on any labelling. -/
theorem hasCt_struckCut (f : Fin nf) (b c : Bool) (σV : Equiv.Perm (Fin (struckCut f b c).g.nV))
    (σH : Equiv.Perm (Fin (struckCut f b c).g.nH)) : hasCt (Γ := (struckCut f b c).relabel σV σH) = false :=
  (hasCt_relabel (σV := σV) (σH := σH)).trans (by simp (config := {decide := true}) [hasCt, List.finRange_succ, VertexKind.ctOrder])

variable {th : QCDTheory} (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf) (f : Fin th.nf) (i : StructFn) (x Q μ : ℝ) (ε : ℂ)

/-- **[P5.V.1.S3.b4]** The remainder as graph value minus region terms minus UV value. -/
theorem remainderValueDExt_eq (Γ : CutGraph th.nf) : remainderValueDExt radialDimReg th ct T Γ i x Q μ ε =
    evalD radialDimReg (disExpr th ct T Γ i x Q μ) ε - (∑ R, evalD radialDimReg (regionTermExpr th ct T Γ i x Q μ R) ε) -
      remainderUVValueD radialDimReg th ct T Γ i x Q μ ε := by
  have h3 := Subtraction.map_remainder_eq (fun R' => (approx T Γ R' x Q).toAddMonoidHom)
    (disExpr th ct T Γ i x Q μ) (evalD radialDimReg (Γ := Γ)).toAddMonoidHom
  simp only [LinearMap.toAddMonoidHom_coe] at h3
  rw [remainderValueDExt, regionRemainderExpr, h3]
  simp [regionTermExpr, Finset.sum_apply]

/-- **[P5.V.1.S3.b5a]** The remainder of a graph with the region `{T}` only and without UV value. -/
theorem remainder_of_contents {S : OrderTwoShape} (hS : S.contents = [(false, false)]) {Γ : CutGraph th.nf}
    (hΓ : Γ ∈ labellings (S.graph f f false))
    (hU : remainderUVValueD radialDimReg th ct T Γ i x Q μ = 0) : remainderValueDExt radialDimReg th ct T Γ i x Q μ ε =
      evalD radialDimReg (disExpr th ct T Γ i x Q μ) ε - targetTermD ct T i x Q μ Γ ε := by
  obtain ⟨V, H⟩ := hasSkel_of_mem_labellings hΓ
  have hD := OrderTwo.isDIS_of_mem_labellings hΓ
  have hu : ∀ R : Region Γ, R.A = Finset.univ.filter fun v => Γ.g.kind v = .target := fun R => by
    obtain ⟨c, hc, hR⟩ := FiniteEps.exists_content hD H R
    rw [hS, List.mem_singleton] at hc
    rw [hR, hc, FiniteEps.targetSet_skel H]
  have r : Region Γ := skelRegion hD.wf H ⟨(false, false), by rw [hS]; exact List.mem_singleton.2 rfl⟩
  have hs : ∑ R, evalD radialDimReg (regionTermExpr th ct T Γ i x Q μ R) ε = targetTermD ct T i x Q μ Γ ε :=
    (Fintype.sum_eq_single r fun R' h => absurd (Subtype.ext ((hu R').trans (hu r).symm)) h).trans
      (RegionCt.evalD_regionTermExpr_of_unique ct T hu i x Q μ r ε)
  rw [remainderValueDExt_eq, hs, hU, Pi.zero_apply, sub_zero]

/-- **[P5.V.1.S3.b7b]** If the graph value and the region terms vanish, the remainder is minus the UV value. -/
theorem remainder_of_shape {S : OrderTwoShape} {b : Bool} (hS : S = .struck (some b)) {Γ : CutGraph th.nf}
    (hΓ : Γ ∈ labellings (S.graph f f false)) :
    remainderValueDExt radialDimReg th ct T Γ i x Q μ ε = -remainderUVValueD radialDimReg th ct T Γ i x Q μ ε := by
  obtain ⟨V, H⟩ := hasSkel_of_mem_labellings hΓ
  have hD := OrderTwo.isDIS_of_mem_labellings hΓ
  have h0 : evalD radialDimReg (disExpr th ct T Γ i x Q μ) ε = 0 ∧
      (∑ A, evalD radialDimReg (regionTermExpr th ct T Γ i x Q μ A) ε) = 0 := by
    clear hΓ
    subst hS
    exact evalD_struck_virtual ct T hD.wf H i x Q μ ε
  rw [remainderValueDExt_eq, h0.1, h0.2]
  ring

/-- **[P5.V.1.S3.b8a]** Two cut lines with the same routing: the cut Jacobian [GE.E14a] is `0`, also in the region terms. -/
theorem evalD_zero_of_parallel {Γ : CutGraph th.nf} {h1 h2 : Fin Γ.g.nH} (m1 : h1 ∈ cutReps (Γ := Γ))
    (m2 : h2 ∈ cutReps (Γ := Γ)) (hne : h1 ≠ h2)
    (hR : ∀ R : MomentumRouting Γ, ∀ j, R.loopCoeff h1 j = R.loopCoeff h2 j) :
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
      change ((t.route.loopCoeff ((cutReps (Γ := Γ)).get a) j : ℤ) : ℝ) =
        ((t.route.loopCoeff ((cutReps (Γ := Γ)).get b) j : ℤ) : ℝ)
      rw [ha, hb, hR]
  rw [termEvalD_of_pdfCt_none _ _ hp]
  refine termEvalDBare_eq_zero_of_termEvalDAt t (fun r hard dir lsq ℓ η e => ?_) (fun hard dir lsq ℓ η e => by
    simp [termEvalDBlobAt, cutJac, hdet]) ε
  replace hdet : (cutMat (t.withRes r)).det = 0 := hdet
  simp [termEvalDAt, cutJac, hdet]

/-- **[P5.V.1.S3.d2]** Membership in a labelling class, irreducible: unfolding it on a concrete graph would list all
permutations of its half-edges. -/
@[irreducible] def InClass (Γ Γ₀ : CutGraph nf) : Prop := Γ ∈ labellings Γ₀

/-- **[P5.V.1.S3.b6b]** The rules for [P5.V.1.S3.d2]. -/
theorem inClass_relabel {Γ₁ Γ₀ Γ : CutGraph nf} (h : Γ₁ = Γ₀) {σV : Equiv.Perm (Fin Γ₀.g.nV)} {σH : Equiv.Perm (Fin Γ₀.g.nH)}
    (hΓ : Γ = Γ₀.relabel σV σH) : InClass Γ Γ₁ := by
  subst hΓ
  unfold InClass
  exact relabel_mem h σV σH

/-- **[P5.V.1.S3.b6c]** [P5.V.1.S3.b6a] for [P5.V.1.S3.d2]. -/
theorem inClass_relabel_of {Γ' Γ Γ₀ : CutGraph nf} (h : InClass Γ Γ₀) {σV : Equiv.Perm (Fin Γ.g.nV)}
    {σH : Equiv.Perm (Fin Γ.g.nH)} (hΓ : Γ' = Γ.relabel σV σH) : InClass Γ' Γ₀ := by
  subst hΓ
  unfold InClass at h ⊢
  exact relabel_mem_of_mem h σV σH

/-- **[P5.V.1.S3.b6d]** A bijection of the vertices and half-edges gives [P5.V.1.S3.d2]. -/
theorem inClass_of_bijective {Γ₀ Γ : CutGraph nf} (V : Fin Γ₀.g.nV → Fin Γ.g.nV) (H : Fin Γ₀.g.nH → Fin Γ.g.nH)
    (hV : Function.Bijective V) (hH : Function.Bijective H) (hvtx : ∀ h, Γ.g.vtx (H h) = V (Γ₀.g.vtx h))
    (hkind : ∀ v, Γ.g.kind (V v) = Γ₀.g.kind v) (hpair : ∀ h, Γ.g.pair (H h) = H (Γ₀.g.pair h))
    (hfield : ∀ h, Γ.g.field (H h) = Γ₀.g.field h) (hside : ∀ v, Γ.side (V v) = Γ₀.side v) : InClass Γ Γ₀ := by
  unfold InClass
  exact mem_labellings_of_bijective V H hV hH hvtx hkind hpair hfield hside

/-- **[P5.V.1.S3.b6e]** A graph in the class is a relabelling. -/
theorem InClass.exists_relabel {Γ₀ Γ : CutGraph nf} (h : InClass Γ Γ₀) :
    ∃ (σV : Equiv.Perm (Fin Γ₀.g.nV)) (σH : Equiv.Perm (Fin Γ₀.g.nH)), Γ₀.relabel σV σH = Γ := by
  classical
  unfold InClass at h
  obtain ⟨⟨a, b⟩, -, h⟩ := Finset.mem_image.mp h
  exact ⟨a, b, h⟩

/-- **[P5.V.1.S3.b6f]** The class of a shape consists of DIS graphs. -/
theorem InClass.mem_disGraphs {S : OrderTwoShape} {Γ : CutGraph nf} {f : Fin nf} (h : InClass Γ (S.graph f f false)) :
    Γ ∈ disGraphs nf 2 := by
  unfold InClass at h
  exact labellings_subset (S.graph_mem_disGraphs f f false) h

/-- **[P5.V.1.S3.b6g]** [P5.V.1.S3.b5a] for [P5.V.1.S3.d2]. -/
theorem InClass.remainder {S : OrderTwoShape} (hS : S.contents = [(false, false)]) {Γ : CutGraph th.nf}
    (hΓ : InClass Γ (S.graph f f false)) (hc : hasCt (Γ := Γ) = false) (hu : ∀ R : MomentumRouting Γ, uvSubsOf R = []) :
    remainderValueDExt radialDimReg th ct T Γ i x Q μ ε =
      evalD radialDimReg (disExpr th ct T Γ i x Q μ) ε - targetTermD ct T i x Q μ Γ ε := by
  unfold InClass at hΓ
  exact remainder_of_contents ct T f i x Q μ ε hS hΓ
    (remainderUVValueD_eq_zero_of_uvSubsOf_nil radialDimReg ct T i x Q μ hc fun R _ => hu R)

/-- **[P5.V.1.S3.b6h]** The remainder of a graph in the class of a virtual cut, from the UV value `g` on a second class. -/
theorem InClass.remainder_virtual {b : Bool} {S : OrderTwoShape} (hS : S = .struck (some b)) {Γ Γ₀ : CutGraph th.nf}
    (h1 : InClass Γ (S.graph f f false)) (h2 : InClass Γ Γ₀) {g : ℂ → ℂ} (hg : ∀ Γ ∈ labellings Γ₀, ∀ᶠ ε in 𝓝[≠] (0 : ℂ),
      remainderUVValueD radialDimReg th ct T Γ i x Q μ ε = g ε) :
    ∀ᶠ ε in 𝓝[≠] (0 : ℂ), remainderValueDExt radialDimReg th ct T Γ i x Q μ ε = -g ε := by
  unfold InClass at h1 h2
  filter_upwards [hg Γ h2] with ε hε
  rw [remainder_of_shape ct T f i x Q μ ε hS h1, hε]

end DISFact.NonVac
