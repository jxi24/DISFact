import DISFact.Graphs.StruckLine
import DISFact.Assembly.RemainderPieces
import DISFact.DimReg.SplitUVTerms
import DISFact.Regions.TargetTop

/-!
# Vanishing cases for order-two DIS counterterm graphs

The region sum is written out as in [R.15a.3.p2k], so these lemmas can be imported by the
assembly proof.
-/

namespace DISFact.CtGraphs

open DISFact.GE Filter Set Topology

variable {th : QCDTheory} {nf : ℕ}

/-- **[R.15a.3.p2h.h1]** A vanishing criterion depending only on the routing and DIS kinematics
applies both to the graph expression and to every subtraction term. -/
theorem evalD_disExpr_and_regions_of_routing
    (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf) {Γ : CutGraph th.nf}
    (i : StructFn) (x Q μr : ℝ) (ε : ℂ) (P : MomentumRouting Γ → Prop)
    (hR : ∀ R, routing Γ = some R → P R)
    (hzero : ∀ t : Term Γ, P t.route → t.kin.pdf = none → t.pdfCt = none →
      termEvalD radialDimReg t ε = 0) :
    evalD radialDimReg (disExpr th ct T Γ i x Q μr) ε = 0 ∧
      (∑ A, evalD radialDimReg (regionTermExpr th ct T Γ i x Q μr A) ε) = 0 := by
  classical
  let S := Finsupp.supported ℂ ℂ {t : Term Γ | P t.route ∧ t.kin.pdf = none ∧ t.pdfCt = none}
  have hdis : disExpr th ct T Γ i x Q μr ∈ S := by
    unfold disExpr
    split
    · rename_i R h
      exact Finsupp.single_mem_supported ℂ _ ⟨hR R h, rfl, rfl⟩
    · exact S.zero_mem
  have happrox (A : Region Γ) (e : GraphExpr Γ) (he : e ∈ S) : approx T Γ A x Q e ∈ S := by
    rw [approx, Finsupp.linearCombination_apply]
    refine S.sum_mem fun t ht => S.smul_mem _ ?_
    apply (Finsupp.mem_supported ℂ _).2
    intro u hu
    obtain ⟨hroute, -, hkin, -, hpdf⟩ := approxTerm_support_fields A.A t u hu
    obtain ⟨hr, hk, hp⟩ := (Finsupp.mem_supported ℂ e).1 he ht
    change P u.route ∧ u.kin.pdf = none ∧ u.pdfCt = none
    rw [hroute, hkin, hpdf]
    exact ⟨hr, hk, hp⟩
  have hregion (A : Region Γ) : regionTermExpr th ct T Γ i x Q μr A ∈ S := by
    induction A using WellFounded.induction (wellFounded_lt (α := Region Γ)) with
    | h A ih =>
      rw [regionTermExpr, Subtraction.subtractionTerm_eq, Subtraction.beforeRegion]
      exact happrox A _ (S.sub_mem hdis (S.sum_mem fun B hB => ih B (Finset.mem_filter.mp hB).2))
  have heval (e : GraphExpr Γ) (he : e ∈ S) : evalD radialDimReg e ε = 0 := by
    rw [evalD, Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_apply]
    refine Finset.sum_eq_zero fun t ht => ?_
    obtain ⟨hr, hk, hp⟩ := (Finsupp.mem_supported ℂ e).1 he ht
    rw [Pi.smul_apply, hzero t hr hk hp, smul_zero]
  exact ⟨heval _ hdis, Finset.sum_eq_zero fun A _ => heval _ (hregion A)⟩

/-- **[R.15a.3.p2h.h2]** A cut-line insertion detected by [GE.E27b] vanishes before and after
the region subtractions, which preserve its routing, unless it is a cut-line `ctQuark` graph
(`hct`, B94-2, project lead 2026-12-22: those have the value [GE.15r]; old: no `hct`). -/
theorem evalD_disExpr_and_regions_of_onShellInsertion
    (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf) {Γ : CutGraph th.nf}
    (i : StructFn) (x Q μr : ℝ) (ε : ℂ)
    (h : ∀ R, routing Γ = some R →
      onShellInsertion (Term.base (disKin th ct T i x Q μr) R) = true)
    (hct : ∀ t : Term Γ, struckCt t = none) :
    evalD radialDimReg (disExpr th ct T Γ i x Q μr) ε = 0 ∧
      (∑ A, evalD radialDimReg (regionTermExpr th ct T Γ i x Q μr A) ε) = 0 := by
  refine evalD_disExpr_and_regions_of_routing ct T i x Q μr ε _ h ?_
  intro t ht _ hp
  rw [termEvalD_of_pdfCt_none _ _ hp]
  have hos : onShellInsertion t = true := ht
  simp [termEvalDBare, hos, struckValueD_of_none t (hct t)]

/-- **[R.15a.3.p2h.h3]** Vanishing of the reduced light-front integrand at every hard direction
implies vanishing of the bare radial dim-reg value. -/
theorem termEvalDBare_eq_zero_of_termEvalDAt {Γ : CutGraph nf} (t : Term Γ)
    (hr : ∀ r hard dir lsq ℓ η ε, termEvalDAt (t.withRes r) hard dir lsq ℓ η ε = 0)
    (hbl : ∀ hard dir lsq ℓ η ε, termEvalDBlobAt t hard dir lsq ℓ η ε = 0) (ε : ℂ) :
    termEvalDBare radialDimReg t ε = 0 := by
  have h : ∀ hard dir lsq ℓ η ε, termEvalDAt t hard dir lsq ℓ η ε = 0 := hr t.res
  have hrad (s : ℂ) : radialDimReg.integral s 2 0 = 0 := by
    change DR.splitDR 2 (fun _ _ => 0) s = 0
    have he := DR.eq_of_meromorphicNFOn_of_codiscrete
      (DR.meromorphicNFOn_splitDR 2 (fun _ _ => 0))
      (analyticOnNhd_const (v := (0 : ℂ))).meromorphicNFOn
      (DR.splitDR_const 2 0).2
    exact congrFun he s
  have hend (L : ℝ) (e : ℂ) : DR.endpointDR (fun _ _ => 0) L e = 0 := by
    unfold DR.endpointDR DR.endpointRegAny
    by_cases hd : Nonempty (DR.EndpointData (fun _ => 0) L)
    · rw [dite_eq_left hd, DR.endpointReg_eq_integral hd.some
        (by have := hd.some.L_pos; constructor <;> linarith) (by simp)]
      simp
    · rw [dite_eq_right hd]
  have hhard (j : Fin Γ.g.loops) (c : Fin Γ.g.loops → ℤ)
      (b : {k // k ≠ j} → LF.Momentum) (η : ℝ) (e : ℂ) :
      hardValue radialDimReg t j c b η e = 0 := by
    have hp (e' : ℂ) (lp : ℝ) : hardPlusIntegrand radialDimReg t j c b η e' lp = 0 := by
      have hz : (fun v ρ => hardIntegrand t j c b η e' lp v ρ) = 0 := by
        funext v ρ
        exact h _ _ _ _ _ _
      rw [hardPlusIntegrand, hz, hrad]
    unfold hardValue
    apply List.sum_eq_zero
    intro z hz
    obtain ⟨ab, -, rfl⟩ := List.mem_map.mp hz
    simp only [hp, hend]
  have hone (j : Fin Γ.g.loops) (c : Fin Γ.g.loops → ℤ)
      (b : {k // k ≠ j} → LF.Momentum) (η : ℝ) (e : ℂ) :
      hardValueOne radialDimReg t j c b η e = 0 := by
    have hrad' (s : ℂ) : radialDimReg.integral s 2 (fun _ _ => (0 : ℂ)) = 0 := hrad s
    unfold hardValueOne
    split
    · simp only [h, hrad']
    · split
      · split_ifs
        · simp only [hbl, DR.lebesgueDR_zero, MeasureTheory.integral_zero]
        · simp only [hbl, hrad', MeasureTheory.integral_zero]
      · exact hhard j c b η e
  unfold termEvalDBare
  split_ifs
  · exact struckValueD_eq_zero_of_termEvalDAt t (fun r ℓ η ε => hr r _ _ _ ℓ η ε) ε
  · cases hardShape t.route <;>
      simp [h, hone, MeasureTheory.integral_zero, tendsto_const_nhds.limUnder_eq, DR.limCont_zero]

/-- **[R.15a.3.p2h.h4]** A non-chain vertex of kind `ctGluon` or `ctGhost` prevents all three
DIS chain constructions and makes the graph and region sum vanish. -/
theorem evalD_disExpr_and_regions_of_ctGluon_or_ctGhost
    (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf) {Γ : CutGraph th.nf}
    (i : StructFn) (x Q μr : ℝ) (ε : ℂ) (v : Fin Γ.g.nV) (j : ℕ)
    (hv : Γ.g.kind v = .ctGluon j ∨ Γ.g.kind v = .ctGhost j) :
    evalD radialDimReg (disExpr th ct T Γ i x Q μr) ε = 0 ∧
      (∑ A, evalD radialDimReg (regionTermExpr th ct T Γ i x Q μr A) ε) = 0 := by
  refine evalD_disExpr_and_regions_of_routing ct T i x Q μr ε (fun _ => True) (by simp) ?_
  intro t _ hk hp
  have hc (u : Term Γ) : openChain u = none := by
    unfold openChain
    split
    · rfl
    · split
      · rfl
      · rw [ite_eq_right_iff]
        intro hh
        exfalso
        have hall := (Bool.and_eq_true _ _ ▸ hh).2
        rw [List.all_eq_true] at hall
        have hval := hall v (List.mem_finRange v)
        rcases hv with hv | hv <;> simp [hv] at hval
  have hm : openChains t = none := by
    unfold openChains
    split
    · rfl
    · rw [ite_eq_right_iff]
      intro hh
      exfalso
      have hall := (Bool.and_eq_true _ _ ▸ hh).2
      rw [List.all_eq_true] at hall
      have hval := hall v (List.mem_finRange v)
      rcases hv with hv | hv <;> simp [hv] at hval
  have hpair : pairChain t = none := by
    simp [pairChain, hc]
  have hg : openChainG t = none := by
    unfold openChainG
    split
    · rfl
    · split
      · rfl
      · rw [ite_eq_right_iff]
        intro hh
        exfalso
        have hall := (Bool.and_eq_true _ _ ▸ hh).2
        rw [List.all_eq_true] at hall
        have hval := hall v (List.mem_finRange v)
        rcases hv with hv | hv <;> simp [hv, gggTargetFed] at hval
  rw [termEvalD_of_pdfCt_none _ _ hp]
  refine termEvalDBare_eq_zero_of_termEvalDAt t ?_ (fun hard dir lsq ℓ η e => by
    simp [termEvalDBlobAt, preIntegrandD, preIntegrandMCD, preIntegrandPPD, preIntegrandGD, hk, hc,
      hm, hpair, hg, LF.minusValue_zero]) ε
  intro r hard dir lsq ℓ η e
  replace hk : (t.withRes r).kin.pdf = none := hk
  replace hc : openChain (t.withRes r) = none := hc _
  replace hm : openChains (t.withRes r) = none := hm
  replace hpair : pairChain (t.withRes r) = none := hpair
  replace hg : openChainG (t.withRes r) = none := hg
  simp [termEvalDAt, preIntegrandD, preIntegrandMCD, preIntegrandPPD, preIntegrandGD, hk, hc, hm,
    hpair, hg, LF.minusValue_zero]

/-- **[R.15a.3.p2h.h5]** Two oppositely routed cut lines have zero cut Jacobian, including after
region approximations. This supplies the vanishing criterion for the four-target-leg cases. -/
theorem evalD_disExpr_and_regions_of_opposite_cut_coeffs
    (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf) {Γ : CutGraph th.nf}
    (i : StructFn) (x Q μr : ℝ) (ε : ℂ)
    (a b : Fin (cutReps (Γ := Γ)).length) (hab : a ≠ b)
    (h : ∀ R, routing Γ = some R → ∀ j,
      R.loopCoeff ((cutReps (Γ := Γ)).get a) j =
        -R.loopCoeff ((cutReps (Γ := Γ)).get b) j) :
    evalD radialDimReg (disExpr th ct T Γ i x Q μr) ε = 0 ∧
      (∑ A, evalD radialDimReg (regionTermExpr th ct T Γ i x Q μr A) ε) = 0 := by
  refine evalD_disExpr_and_regions_of_routing ct T i x Q μr ε _ h ?_
  intro t ht _ hp
  have hrows : cutMat t a + cutMat t b = 0 := by
    funext col
    simp only [Pi.add_apply, Pi.zero_apply, cutMat]
    cases he : (solveLoops t)[col.val]? with
    | none => simp
    | some j =>
      change (t.route.loopCoeff ((cutReps (Γ := Γ)).get a) j : ℝ) +
        (t.route.loopCoeff ((cutReps (Γ := Γ)).get b) j : ℝ) = 0
      rw [ht j, Int.cast_neg, neg_add_cancel]
  have hdet : (cutMat t).det = 0 := by
    rw [← Matrix.det_updateRow_add_self (cutMat t) hab, hrows]
    exact Matrix.det_eq_zero_of_row_eq_zero a (fun j => by simp)
  rw [termEvalD_of_pdfCt_none _ _ hp]
  refine termEvalDBare_eq_zero_of_termEvalDAt t ?_ (fun hard dir lsq ℓ η e => by
    simp [termEvalDBlobAt, cutJac, hdet]) ε
  intro r hard dir lsq ℓ η e
  replace hdet : (cutMat (t.withRes r)).det = 0 := hdet
  simp [termEvalDAt, cutJac, hdet]

/-- **[R.15a.3.p2h.h6]** A non-target uncut quark line with the routing of an oriented cut quark
line supplies the LSZ witness. The cut witness may be either half of that line. -/
theorem onShellInsertion_of_matching_quark_lines {Γ : CutGraph nf} (t : Term Γ)
    (a b : Fin Γ.g.nH) (ha : Canon.isCut Γ a = false) (hb : Canon.isCut Γ b = true)
    (h₁ : Γ.g.kind (Γ.g.vtx a) ≠ .target)
    (h₂ : Γ.g.kind (Γ.g.vtx (Γ.g.pair a)) ≠ .target)
    (hae : Γ.g.field a ≠ .eikonal) (hbe : Γ.g.field b ≠ .eikonal)
    (hl : ∀ j, t.route.loopCoeff a j = t.route.loopCoeff b j)
    (hq : t.route.qCoeff a = t.route.qCoeff b) :
    onShellInsertion t = true := by
  unfold onShellInsertion
  apply List.any_eq_true.mpr
  refine ⟨a, List.mem_finRange a, ?_⟩
  have hloop : (List.finRange Γ.g.loops).all
      (fun j => t.route.loopCoeff a j == t.route.loopCoeff b j) = true :=
    List.all_eq_true.mpr fun j _ => by simp [hl j]
  have hcut : (List.finRange Γ.g.nH).any (fun h' =>
      Canon.isCut Γ h' && Γ.g.field h' != .eikonal &&
        (((List.finRange Γ.g.loops).all
          (fun j => t.route.loopCoeff a j == t.route.loopCoeff h' j) &&
            t.route.qCoeff a == t.route.qCoeff h') ||
          ((List.finRange Γ.g.loops).all
            (fun j => t.route.loopCoeff a j == t.route.loopCoeff (Γ.g.pair h') j) &&
              t.route.qCoeff a == t.route.qCoeff (Γ.g.pair h')))) = true := by
    apply List.any_eq_true.mpr
    exact ⟨b, List.mem_finRange b, by simp [hb, hbe, hloop, hq]⟩
  simpa [ha, h₁, h₂, hae] using hcut

/-- **[R.15a.3.p2h.h7]** At power two the unique counterterm consumes the power budget.
Every other vertex therefore has power zero. -/
theorem ctVertex_of_mem_disGraphs_two {Γ : CutGraph nf} (hΓ : Γ ∈ disGraphs nf 2)
    (hct : hasCt (Γ := Γ) = true) :
    ∃ v, ((∃ f, Γ.g.kind v = .ctCurrent f 1 ∨ Γ.g.kind v = .ctQuark f 1) ∨
      Γ.g.kind v = .ctGluon 1 ∨ Γ.g.kind v = .ctGhost 1) ∧
      ∀ w, w ≠ v → (Γ.g.kind w).gPower = 0 := by
  classical
  obtain ⟨hD, hpow⟩ := (Set.Finite.mem_toFinset _).mp hΓ
  obtain ⟨v, -, hv⟩ := List.any_eq_true.mp hct
  change (Γ.g.kind v).ctOrder.isSome = true at hv
  obtain ⟨j, hj⟩ := Option.isSome_iff_exists.mp hv
  have hpos := hD.wf.ct_pos v j hj
  have hle := Γ.g.gPower_kind_le v
  rw [hpow] at hle
  have hord : j = 1 := by
    cases hk : Γ.g.kind v <;> simp_all [VertexKind.ctOrder, VertexKind.gPower] <;> omega
  subst j
  have hkind : (∃ f, Γ.g.kind v = .ctCurrent f 1 ∨ Γ.g.kind v = .ctQuark f 1) ∨
      Γ.g.kind v = .ctGluon 1 ∨ Γ.g.kind v = .ctGhost 1 := by
    cases hk : Γ.g.kind v <;> simp_all [VertexKind.ctOrder, VertexKind.gPower]
  have hvpow : (Γ.g.kind v).gPower = 2 := by
    rcases hkind with ⟨f, hk | hk⟩ | hk | hk <;> simp [hk, VertexKind.gPower]
  refine ⟨v, hkind, fun w hw => ?_⟩
  have hsum := CutGraph.gPower_add_le (Γ := Γ) hw
  omega

/-- **[R.15a.3.p2h.h8]** At a bivalent vertex the two incident loop coefficients are opposite.
If the vertex has no photon source, traversing the insertion preserves both routing coefficients. -/
theorem routing_of_bivalent {Γ : CutGraph nf} (R : MomentumRouting Γ) (v : Fin Γ.g.nV)
    (a b : Fin Γ.g.nH) (hab : a ≠ b) (hlegs : Γ.g.halfEdgesAt v = {a, b}) :
    (∀ j, R.loopCoeff a j = -R.loopCoeff b j) ∧
      (qSource Γ v = 0 → R.qCoeff a = R.qCoeff (Γ.g.pair b)) := by
  constructor
  · intro j
    have hc := congrFun (R.cons_loop v) j
    simp only [hlegs, Finset.sum_pair hab, Pi.add_apply, Pi.zero_apply] at hc
    omega
  · intro hq
    have hc := R.cons_q v
    rw [hlegs, Finset.sum_pair hab, hq] at hc
    rw [R.pair_q]
    omega

/-- **[R.15a.3.p2h.h9]** When both legs of a bivalent right photon cross the cut, their rows
are opposite by conservation at that vertex. This includes the four-leg graphs with an isolated
right photon after removing the target. -/
theorem evalD_disExpr_and_regions_of_bivalent_cut_vertex
    (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf) {Γ : CutGraph th.nf}
    (i : StructFn) (x Q μr : ℝ) (ε : ℂ) (v : Fin Γ.g.nV)
    (a b : Fin (cutReps (Γ := Γ)).length)
    (hab : (cutReps (Γ := Γ)).get a ≠ (cutReps (Γ := Γ)).get b)
    (hlegs : Γ.g.halfEdgesAt v =
      {Γ.g.pair ((cutReps (Γ := Γ)).get a), Γ.g.pair ((cutReps (Γ := Γ)).get b)}) :
    evalD radialDimReg (disExpr th ct T Γ i x Q μr) ε = 0 ∧
      (∑ A, evalD radialDimReg (regionTermExpr th ct T Γ i x Q μr A) ε) = 0 := by
  refine evalD_disExpr_and_regions_of_opposite_cut_coeffs ct T i x Q μr ε a b
    (fun h => hab (congrArg (cutReps (Γ := Γ)).get h)) ?_
  intro R _ j
  have hpair : Function.Injective Γ.g.pair := Function.Involutive.injective Γ.g.pair_invol
  have hc := (routing_of_bivalent R v _ _ (fun h => hab (hpair h)) hlegs).1 j
  simp only [R.pair_loop, Pi.neg_apply, neg_neg] at hc
  omega

end DISFact.CtGraphs
