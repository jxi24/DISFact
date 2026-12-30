import DISFact.Graphs.GluonPdfTree
import DISFact.Graphs.GluonPdfRelabel

/-! # [G2.g1] Tree density under arbitrary vertex and half-edge labellings -/

namespace DISFact.GE
open GluonNet
section
variable {nf : ℕ} (v : Equiv.Perm (Fin 3)) (e : Equiv.Perm (Fin 6))

/-- **[G.38]** Relabelled internal gluon ports are the operator pair in either order. -/
private theorem tree_ports :
    ∃ rev : Bool, (List.finRange 6).filter (fun h : Fin 6 =>
      ((pdfTree (.gluon : Parton nf)).relabel v e).g.field h == .gluon && !(((pdfTree (.gluon : Parton nf)).relabel v e).g.kind (((pdfTree (.gluon : Parton nf)).relabel v e).g.vtx h) == .target)) =
      if rev then [e 4,e 2] else [e 2,e 4] := by
  suffices hp : ((List.finRange 6).filter (fun h : Fin 6 =>
      ((pdfTree (.gluon : Parton nf)).relabel v e).g.field h == .gluon && !(((pdfTree (.gluon : Parton nf)).relabel v e).g.kind (((pdfTree (.gluon : Parton nf)).relabel v e).g.vtx h) == .target))).Perm
        [e 2,e 4] by
    rcases List.perm_pair.1 hp with h|h
    · exact ⟨false,h⟩
    · exact ⟨true,h⟩
  apply (List.perm_ext_iff_of_nodup ((List.nodup_finRange _).filter _)
    (by simp [e.injective.eq_iff])).mpr
  intro y
  obtain ⟨x,rfl⟩ := e.surjective y
  simp only [List.mem_filter, List.mem_finRange, true_and, List.mem_cons, List.not_mem_nil,
    or_false, e.injective.eq_iff]
  erw [relabel_field, relabel_vtx, relabel_kind]
  fin_cases x <;> simp (config := {decide := true}) [Parton.toField, FieldKind.dual]

/-- **[G.38]** There are no internal gluon propagators on any labelled tree. -/
private theorem tree_no_inner : innerGluonReps (Γ := (pdfTree (.gluon : Parton nf)).relabel v e) = [] := by
  refine filter_eq_nil_of_none fun y hy => ?_
  obtain ⟨x,rfl⟩ := e.surjective y
  have hf := (Bool.and_eq_true _ _ |>.mp (List.mem_filter.mp hy).2).2
  erw [relabel_field] at hf
  erw [relabel_pair, relabel_vtx, relabel_vtx, relabel_kind, relabel_kind]
  fin_cases x <;> first | rfl | cases hf

/-- **[G.38]** The two possible target ends are read at the transported half-edges. -/
private theorem tree_pair_data (μ : Fin 6 → Fin 4) (rev : Bool) :
    (if rev then [e 4,e 2] else [e 2,e 4]).flatMap (fixedVertex ((pdfTree (.gluon : Parton nf)).relabel v e)) = [] ∧
    (if rev then [e 4,e 2] else [e 2,e 4]).flatMap (targetEnd ((pdfTree (.gluon : Parton nf)).relabel v e) μ) =
      if rev then [targetPiece (e 4) (μ (e 1)),targetPiece (e 2) (μ (e 0))]
      else [targetPiece (e 2) (μ (e 0)),targetPiece (e 4) (μ (e 1))] := by
  have A : ∀ i : Fin 6, fixedVertex ((pdfTree (.gluon : Parton nf)).relabel v e) (e i) = [] := by
    intro i
    dsimp only [fixedVertex]
    erw [relabel_vtx, relabel_kind]
    fin_cases i <;> rfl
  have B (i : Fin 6) (h : (pdfTree (.gluon : Parton nf)).g.kind ((pdfTree (.gluon : Parton nf)).g.vtx ((pdfTree (.gluon : Parton nf)).g.pair i)) = .target) :
      targetEnd ((pdfTree (.gluon : Parton nf)).relabel v e) μ (e i) = [targetPiece (e i) (μ (e ((pdfTree (.gluon : Parton nf)).g.pair i)))] := by
    dsimp only [targetEnd]
    erw [relabel_pair, relabel_vtx, relabel_kind, h]
    rfl
  cases rev <;> constructor
  · change fixedVertex ((pdfTree (.gluon : Parton nf)).relabel v e) (e 2) ++ (fixedVertex ((pdfTree (.gluon : Parton nf)).relabel v e) (e 4) ++ []) = []
    rw [A, A]; rfl
  · change targetEnd ((pdfTree (.gluon : Parton nf)).relabel v e) μ (e 2) ++ (targetEnd ((pdfTree (.gluon : Parton nf)).relabel v e) μ (e 4) ++ []) = _
    rw [B 2 rfl, B 4 rfl]; rfl
  · change fixedVertex ((pdfTree (.gluon : Parton nf)).relabel v e) (e 4) ++ (fixedVertex ((pdfTree (.gluon : Parton nf)).relabel v e) (e 2) ++ []) = []
    rw [A, A]; rfl
  · change targetEnd ((pdfTree (.gluon : Parton nf)).relabel v e) μ (e 4) ++ (targetEnd ((pdfTree (.gluon : Parton nf)).relabel v e) μ (e 2) ++ []) = _
    rw [B 2 rfl, B 4 rfl]; rfl

/-- **[G.38]** A relabelled tree has the same spin kernel on the
transported assignment, with momenta read at the two operator slots. -/
theorem lorentzNetD_tree_label (t : Term ((pdfTree (.gluon : Parton nf)).relabel v e)) (H : HardSplit ((pdfTree (.gluon : Parton nf)).relabel v e)) (η K : ℝ) (d : ℂ)
    (splitH : H.extra = true ∨ ∀ j, H.dir j = 0) (σ : Assign (pdfTree (.gluon : Parton nf))) :
    lorentzNetD t H η d (fun h => σ (e.symm h)) K (e 2) (e 4) =
      some (treeSpin K ⟨0,0,(lcNeg (t.propMom (e 2) H.loops)).perp⟩
        ⟨0,0,(t.propMom (e 4) H.loops).perp⟩
        (gluonOpDot (lcNeg (t.propMom (e 2) H.loops)) (t.propMom (e 4) H.loops)
          (ltCoeff t H.dir (e 2)) (ltCoeff t H.dir (e 4)) H.lsq / K) (σ 0).1 (σ 1).1) := by
  obtain ⟨rev,hh⟩ := tree_ports (nf := nf) v e
  let μ := fun h : Fin 6 => spin4 ((pdfTree (.gluon : Parton nf)).g.field (e.symm h)) (σ (e.symm h)).1
  have hm (i : Fin 6) : μ (e i) = spin4 ((pdfTree (.gluon : Parton nf)).g.field i) (σ i).1 := by
    unfold μ
    rw [Equiv.symm_apply_apply]
  obtain ⟨hf,he⟩ := tree_pair_data (nf := nf) v e μ rev
  rw [hm, hm] at he
  refine lorentzNetD_pair_value t H η K d splitH _ _ _ (e.injective.ne (by decide))
    _ _ rev (tree_no_inner v e) ?_ ?_ hh hf he
  · refine filter_eq_nil_of_none fun y _ => ?_
    obtain ⟨x,rfl⟩ := v.surjective y
    erw [relabel_kind]
    fin_cases x <;> rfl
  · refine filter_eq_nil_of_none fun y _ => ?_
    obtain ⟨x,rfl⟩ := e.surjective y
    erw [relabel_field]
    fin_cases x <;> rfl

/-- **[G.38]** The operator search is unique on each side of a labelled tree. -/
theorem gluonPdfEnd_tree_label :
    gluonPdfEnd ((pdfTree (.gluon : Parton nf)).relabel v e) true = some (e 2) ∧ gluonPdfEnd ((pdfTree (.gluon : Parton nf)).relabel v e) false = some (e 4) := by
  have key (l : Bool) (i : Fin 3) (x : Fin 6)
      (hi : (pdfTree (.gluon : Parton nf)).side i = l) (hk : (pdfTree (.gluon : Parton nf)).g.kind i = .pdfOp .gluon)
      (hx : (hList (pdfTree (.gluon : Parton nf)) i).filter (fun h => decide ((pdfTree (.gluon : Parton nf)).g.field h = .gluon)) = [x]) :
      gluonPdfEnd ((pdfTree (.gluon : Parton nf)).relabel v e) l = some (e x) := by
    unfold gluonPdfEnd
    erw [find?_eq_some_of_unique (p := fun w => ((pdfTree (.gluon : Parton nf)).relabel v e).side w == l && ((pdfTree (.gluon : Parton nf)).relabel v e).g.kind w == .pdfOp .gluon) (List.mem_finRange (v i)) (by
      erw [relabel_side, relabel_kind, hi, hk]; simp) (by
      intro y _ hy
      obtain ⟨z,rfl⟩ := v.surjective y
      erw [relabel_side, relabel_kind] at hy
      subst l
      fin_cases z <;> fin_cases i <;> first | rfl | (change false = true at hy; contradiction) | cases hk)]
    exact findField_relabelT (σV := v) (σH := e) .gluon i .gluon hx
  exact ⟨key true 1 2 rfl rfl rfl, key false 2 4 rfl rfl rfl⟩

/-- **[GE.E25]** The tree Wilson cut and all vertex colours commute with labelling. -/
theorem gluonColorD_tree_label (σ : Assign (pdfTree (.gluon : Parton nf))) :
    gluonColorD (fun h => σ (e.symm h) : Assign ((pdfTree (.gluon : Parton nf)).relabel v e)) (e 2) (e 4) =
      gluonColorD σ 2 4 := by
  let τ : Assign ((pdfTree (.gluon : Parton nf)).relabel v e) := fun h => σ (e.symm h)
  have path (i r : Fin 6) (x : Fin 3) (hi : (pdfTree (.gluon : Parton nf)).g.vtx i = x)
      (hr : (hList (pdfTree (.gluon : Parton nf)) x).filter (fun h => decide ((pdfTree (.gluon : Parton nf)).g.field h = .eikonal)) = [r])
      (cut : Canon.isCut (pdfTree (.gluon : Parton nf)) r = true) : wilsonPathColors τ (e i) = some [] := by
    have hc := (isCut_relabel (pdfTree (.gluon : Parton nf)) v e r).trans cut
    unfold wilsonPathColors
    erw [relabel_vtx, hi, findField_relabelT (σV := v) (σH := e) .gluon x .eikonal hr]
    change wilsonWalk τ (5+1) (e r) = _
    have doneCut (y : Fin ((pdfTree (.gluon : Parton nf)).relabel v e).g.nH) (hy : Canon.isCut ((pdfTree (.gluon : Parton nf)).relabel v e) y = true) :
        wilsonWalk τ (Nat.succ 5) y = some [] := by
      rw [wilsonWalk, ite_eq_left hy]
    exact doneCut _ hc
  have V (y : Fin 3) : gluonPdfVertexColor τ y = 1 := by
    obtain ⟨x,rfl⟩ := v.surjective y
    dsimp only [gluonPdfVertexColor]
    erw [relabel_kind]
    fin_cases x <;> rfl
  have V₀ (y : Fin 3) : gluonPdfVertexColor σ y = 1 := by fin_cases y <;> rfl
  have A (i : Fin 6) : adjOf (((pdfTree (.gluon : Parton nf)).relabel v e).g.field (e i)) (τ (e i)).2 =
      adjOf ((pdfTree (.gluon : Parton nf)).g.field i) (σ i).2 := by
    change adjOf ((pdfTree (.gluon : Parton nf)).g.field (e.symm (e i))) (σ (e.symm (e i))).2 = _
    rw [Equiv.symm_apply_apply]
  have W : wilsonColor τ (e 2) (e 4) = wilsonColor σ 2 4 := by
    rw [wilsonColor_of_nil _ _ _ (path 2 3 1 rfl rfl rfl) (path 4 5 2 rfl rfl rfl),
      A, A, wilsonColor_pdfTree]
    rfl
  unfold gluonColorD
  rw [show (∏ y, gluonPdfVertexColor τ y) = 1 from Finset.prod_eq_one fun y _ => V y,
    show (∏ y, gluonPdfVertexColor σ y) = 1 from Finset.prod_eq_one fun y _ => V₀ y, W]
  classical
  exact if_congr (gluonPdfLinesMatch_relabel v e σ) rfl rfl

/-- **[G2.g1]** Apply D1 after reindexing the assignment sum. Only the
common-colour assignments require a target matrix identity. -/
theorem tree_label_sum (t : Term ((pdfTree (.gluon : Parton nf)).relabel v e)) (H : HardSplit ((pdfTree (.gluon : Parton nf)).relabel v e)) (η K : ℝ) (d : ℂ)
    (splitH : H.extra = true ∨ ∀ j, H.dir j = 0)
    (M : Fin 8 → Fin 4 → Fin 4 → ℂ)
    (hm : ∀ x, targetFactor t (fun h => treeGluonAssign nf x (e.symm h))
        H.loops (v 0) = M x.1 x.2.1 x.2.2)
    (left : ∀ c b, M c 0 b = M c 3 b)
    (right : ∀ c a, M c a 0 = M c a 3) :
    (gluonPdfSum ((pdfTree (.gluon : Parton nf)).relabel v e) fun τ =>
      (lorentzNetD t.factorTerm H η d τ K (e 2) (e 4)).map fun z =>
        gluonColorD τ (e 2) (e 4) * targetFactor t τ H.loops (v 0) * z) =
      some ((K : ℂ) * ∑ c, (M c 1 1 + M c 2 2)) := by
  let u := t.factorTerm
  let p := lcNeg (u.propMom (e 2) H.loops)
  let q := u.propMom (e 4) H.loops
  let w := gluonOpDot p q (ltCoeff u H.dir (e 2)) (ltCoeff u H.dir (e 4)) H.lsq / K
  let S := treeSpin K ⟨0,0,p.perp⟩ ⟨0,0,q.perp⟩ w
  let A (σ : Assign (pdfTree (.gluon : Parton nf))) := targetFactor t (fun h => σ (e.symm h)) H.loops (v 0)
  let F (σ : Assign (pdfTree (.gluon : Parton nf))) := some (A σ * S (σ 0).1 (σ 1).1)
  refine (gluonPdfSum_relabel (Γ := pdfTree (.gluon : Parton nf)) v e
    (fun σ => (F σ).map fun z => gluonColorD σ 2 4 * z) _ ?_).trans ?_
  · intro σ _
    rw [lorentzNetD_tree_label v e _ _ _ _ _ splitH σ, gluonColorD_tree_label v e σ]
    simp only [Option.map_some, mul_assoc]
    rfl
  · rw [gluonPdfSum_tree F (fun _ _ => rfl)]
    have hx (x : Fin 8 × Fin 4 × Fin 4) :
        (F (treeGluonAssign nf x)).getD 0 = M x.1 x.2.1 x.2.2 * S x.2.1 x.2.2 :=
      congrArg (· * S x.2.1 x.2.2) (hm x)
    simp only [hx, Fintype.sum_prod_type]
    apply congrArg some
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    exact treeSpin_transverse _ ⟨0,0,p.perp⟩ ⟨0,0,q.perp⟩ w (M c) (left c) (right c)

/-- **[G2.g1]** Every labelling contributes the same weighted density,
even when the routing and split are chosen separately on each labelling. -/
theorem gluonOpPre_label_density (k : Kin nf) (R : MomentumRouting ((pdfTree (.gluon : Parton nf)).relabel v e))
    (hc : ∀ j, R.coord j = e 3) (hq : ∀ h, R.qCoeff h = 0)
    (H : HardSplit ((pdfTree (.gluon : Parton nf)).relabel v e)) (η ξ : ℝ) (d : ℂ)
    (pdf : k.pdf = some (.gluon, ξ)) (gauge : k.gaugeParam = 1)
    (splitH : H.extra = true ∨ ∀ j, H.dir j = 0)
    (l : LC) (hl : H.loops default = l) (slice : l.plus = ξ * k.T.Pplus)
    (left : ∀ c b, treePairMatrix k.T l c 0 b = treePairMatrix k.T l c 3 b)
    (right : ∀ c a, treePairMatrix k.T l c a 0 = treePairMatrix k.T l c a 3) :
    gluonOpPre (Term.base k R) H η d =
      some (1 / ((Nat.factorial 3 : ℂ) * (Nat.factorial 6 : ℂ)) * k.T.treeGluonDensity l) := by
  have hm (x : Fin 8 × Fin 4 × Fin 4) :
      targetFactor (Term.base k R) (fun h => treeGluonAssign nf x (e.symm h))
        H.loops (v 0) = treePairMatrix k.T l x.1 x.2.1 x.2.2 := by
    have h := targetFactor_relabelT (σV := v) (σH := e) .gluon k
      (by simp [pdf]) R hc hq (treeGluonAssign nf x) H.loops
    rw [hl] at h
    exact h
  have hs := tree_label_sum v e (Term.base k R) H η (ξ * k.T.Pplus) d splitH
    (treePairMatrix k.T l) hm left right
  have hp : ((pdfTree (.gluon : Parton nf)).relabel v e).g.gPower ≤ 2 := by
    rw [CutGraph.gPower_relabel, gPower_pdfTree]; decide
  have ht := gluonPdfEnd_tree_label (nf := nf) v e
  have hpdf : (Term.base k R).kin.pdf = some (.gluon, ξ) := pdf
  have hg : (Term.base k R).kin.gaugeParam = 1 := gauge
  unfold gluonOpPre
  rw [hpdf, ht.1, ht.2, findTarget_relabelT]
  simp only [closedFermionLoops_relabelT, eikLinesD_relabelT, pow_zero, mul_one]
  rw [ite_eq_left (by
    refine ⟨hg, hp, splitH, ?_⟩
    intro y
    obtain ⟨z,rfl⟩ := v.surjective y
    erw [relabel_kind]
    fin_cases z <;> trivial)]
  erw [hs]
  simp only [TargetSubgraph.treeGluonDensity, slice, Fin.sum_univ_two]
  rfl
end

/-- **[G2.g1]** The vertex and half-edge permutation groups exactly
cancel the tree weight. The sum uses every labelling once by [GE.E33z]. -/
theorem gluonOpPre_label_sum {nf : ℕ} (k : Kin nf) (η ξ : ℝ) (d : ℂ)
    (pdf : k.pdf = some (.gluon, ξ)) (gauge : k.gaugeParam = 1)
    (l : LC) (slice : l.plus = ξ * k.T.Pplus)
    (left : ∀ c b, treePairMatrix k.T l c 0 b = treePairMatrix k.T l c 3 b)
    (right : ∀ c a, treePairMatrix k.T l c a 0 = treePairMatrix k.T l c a 3)
    (R : ∀ (v : Equiv.Perm (Fin 3)) (e : Equiv.Perm (Fin 6)),
      MomentumRouting ((pdfTree (.gluon : Parton nf)).relabel v e))
    (H : ∀ (v : Equiv.Perm (Fin 3)) (e : Equiv.Perm (Fin 6)),
      HardSplit ((pdfTree (.gluon : Parton nf)).relabel v e))
    (hc : ∀ v e j, (R v e).coord j = e 3) (hq : ∀ v e h, (R v e).qCoeff h = 0)
    (hl : ∀ v e, (H v e).loops default = l)
    (splitH : ∀ v e, (H v e).extra = true ∨ ∀ j, (H v e).dir j = 0) :
    ∑ v, ∑ e, (gluonOpPre (Term.base k (R v e)) (H v e) η d).getD 0 =
      k.T.treeGluonDensity l := by
  have val v e := gluonOpPre_label_density v e k (R v e) (hc v e) (hq v e)
    (H v e) η ξ d pdf gauge (splitH v e) l (hl v e) slice left right
  simp only [val, Option.getD_some, Finset.sum_const, Finset.card_univ,
    Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  norm_num [Nat.factorial]
  ring

/-- **[G2.g1]** The canonical routing exists and pins the loop to the
transported cut Wilson edge, including for gluon operators. -/
theorem gluon_tree_routing {nf : ℕ} (v : Equiv.Perm (Fin 3)) (e : Equiv.Perm (Fin 6)) :
    ∃ R ∈ routing ((pdfTree (.gluon : Parton nf)).relabel v e),
      (∀ j, R.coord j = e 3) ∧ ∀ h, R.qCoeff h = 0 := by
  have hp := CutGraph.IsPDF.relabel (pdfTree_gluon_isPDF (nf := nf)) v e
  obtain ⟨R,hR,⟨j,hj⟩,hq⟩ := routing_pdf_cutWilson hp (e 3) (by
    erw [Canon.cutWilson_relabel]; rfl) (by erw [side_vtx_relabel]; rfl)
  exact ⟨R,hR,fun i => (congrArg R.coord (Subsingleton.elim i j)).trans hj,hq⟩

/-- **[G2.g1]** The labelled order-zero integrand at a common momentum.
The routing and contraction success proofs below justify the default. -/
noncomputable def gluonTreeSlice {nf : ℕ} (k : Kin nf) (η : ℝ) (d : ℂ) (l : LC) : ℂ :=
  ∑ v : Equiv.Perm (Fin 3), ∑ e : Equiv.Perm (Fin 6),
    ((routing ((pdfTree (.gluon : Parton nf)).relabel v e)).bind fun R =>
      gluonOpPre (Term.base k R) ⟨fun _ => 0, fun _ => l, 0, false⟩ η d).getD 0

/-- **[G2.g1]** The canonical labelled sum equals the transverse density,
without any external choice of momentum routing. -/
theorem gluonTreeSlice_eq {nf : ℕ} (k : Kin nf) (η ξ : ℝ) (d : ℂ)
    (pdf : k.pdf = some (.gluon, ξ)) (gauge : k.gaugeParam = 1)
    (l : LC) (slice : l.plus = ξ * k.T.Pplus)
    (left : ∀ c b, treePairMatrix k.T l c 0 b = treePairMatrix k.T l c 3 b)
    (right : ∀ c a, treePairMatrix k.T l c a 0 = treePairMatrix k.T l c a 3) :
    gluonTreeSlice k η d l = k.T.treeGluonDensity l := by
  classical
  choose R hR hdata using gluon_tree_routing (nf := nf)
  let H (v : Equiv.Perm (Fin 3)) (e : Equiv.Perm (Fin 6)) :
      HardSplit ((pdfTree (.gluon : Parton nf)).relabel v e) :=
    ⟨fun _ => 0, fun _ => l, 0, false⟩
  refine Eq.trans ?_ (gluonOpPre_label_sum k η ξ d pdf gauge l slice left right R H
    (fun v e => (hdata v e).1) (fun v e => (hdata v e).2)
    (fun _ _ => rfl) (fun _ _ => Or.inr fun _ => rfl))
  unfold gluonTreeSlice
  refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun e _ => ?_
  have hr : routing ((pdfTree (.gluon : Parton nf)).relabel v e) = some (R v e) := hR v e
  rw [hr]
  rfl

open MeasureTheory in
/-- **[G2.g1]** Collins's interior tree PDF as the integral of the staged
evaluator summed over all tree labellings on the measured slice. -/
theorem gluonTreeSlice_integral {nf : ℕ} (k : Kin nf) (η ξ : ℝ) (d : ℂ)
    (pdf : k.pdf = some (.gluon, ξ)) (gauge : k.gaugeParam = 1)
    (hT : k.T.CollinearScaling) (hξ : 0 < ξ) (hξ1 : ξ < 1)
    (left : ∀ l c b, treePairMatrix k.T l c 0 b = treePairMatrix k.T l c 3 b)
    (right : ∀ l c a, treePairMatrix k.T l c a 0 = treePairMatrix k.T l c a 3) :
    collinsTreePdf k.T k.T.treeGluonDensity ξ =
      ((2 * Real.pi : ℂ) ^ 4)⁻¹ * ∫ p : LF.Momentum,
        gluonTreeSlice k η d ⟨ξ * k.T.Pplus, p.1, p.2⟩ := by
  rw [collinsTreePdf_gluon_eq_integral hT hξ hξ1]
  refine congrArg _ (integral_congr_ae (ae_of_all _ fun p => ?_))
  exact (gluonTreeSlice_eq k η ξ d pdf gauge ⟨ξ * k.T.Pplus, p.1, p.2⟩ rfl
    (left _) (right _)).symm

end DISFact.GE
