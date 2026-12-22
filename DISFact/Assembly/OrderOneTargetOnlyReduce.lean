import DISFact.Assembly.OrderOneTargetOnlyMatch
import DISFact.Assembly.CtHandbagRelabelApproxEval

/-! # Target-only representatives as loop integrals (B90 (A), B92)

Every line of the representatives [P4.h8.d5], [P4.h8.d6] carries a combination of target-leg momenta,
so both values are tree integrals: an `η → 0⁺` limit of an integral over the target-leg loops. The
matching of the representatives follows from the equality of the two integrals at each `η > 0`,
provided the limit exists (B92). -/

namespace DISFact

open Filter Topology MeasureTheory
open _root_.DISFact.GE CtGraphs

variable {nf : ℕ}

/-- **[P4.h8.s4.h8]** No direction in loop space avoids the target legs. -/
def TargetSpans {Γ : CutGraph nf} (R : MomentumRouting Γ) : Prop :=
  ∀ c : Fin Γ.g.loops → ℚ, (∀ h, Γ.g.kind (Γ.g.vtx h) = .target →
    ∑ k, (R.loopCoeff h k : ℚ) * c k = 0) → c = 0

/-- **[P4.h8.s4.h9]** A routing whose target legs span the loops has the tree shape [GE.E27g]. -/
theorem hardShape_eq_tree_of_spans {Γ : CutGraph nf} {R : MomentumRouting Γ}
    (h : TargetSpans R) : hardShape R = .tree := by
  classical
  have hann : ∀ c : Fin Γ.g.loops → ℤ, annihTarget R c = true → c = 0 := by
    intro c hc
    have h0 := h (fun k => (c k : ℚ)) (fun e he => by
      have := List.all_eq_true.1 hc e (List.mem_finRange e)
      have h1 : ∑ k, R.loopCoeff e k * c k = 0 := by simpa [he] using this
      exact_mod_cast h1)
    funext k
    have h1 : (c k : ℚ) = 0 := congrFun h0 k
    have h2 : c k = 0 := by exact_mod_cast h1
    exact h2
  have hD : hardDirs R = [] := by
    unfold hardDirs
    rw [List.filter_eq_nil_iff]
    intro c hc ha
    have h0 := hann c ha
    simp only [List.mem_append, List.mem_map, List.mem_finRange, true_and, List.mem_flatMap,
      List.mem_filter, decide_eq_true_eq] at hc
    rcases hc with ⟨j, rfl⟩ | ⟨j, k, hjk, hc⟩
    · simpa using congrFun h0 j
    · have hne : j ≠ k := hjk.ne
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl <;> simpa [Pi.single_apply, hne] using congrFun h0 j
  have hrank : (targetRows R).rank = Γ.g.loops := by
    have hinj : Function.Injective (targetRows R).mulVecLin := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro c hc
      refine h c fun e he => ?_
      have := congrFun hc e
      simpa [Matrix.mulVec, dotProduct, targetRows, he] using this
    rw [Matrix.rank, LinearMap.finrank_range_of_inj hinj]
    simp
  unfold hardShape
  rw [hD]
  simp only
  rw [ite_eq_left hrank]

/-- **[P4.h8.s4.h10]** If the target legs span the loops, no loop is a UV subgraph [GE.19a]. -/
theorem uvSubsOf_eq_nil_of_spans {Γ : CutGraph nf} {R : MomentumRouting Γ}
    (hne : ∀ h, Γ.g.pair h ≠ h) (h : TargetSpans R) : uvSubsOf R = [] := by
  classical
  unfold uvSubsOf
  rw [List.filterMap_eq_nil_iff]
  intro u _
  obtain ⟨e, he, heu⟩ : ∃ e, Γ.g.kind (Γ.g.vtx e) = .target ∧ R.loopCoeff e u ≠ 0 := by
    by_contra hno
    push Not at hno
    have h0 := h (Pi.single u 1) (fun e he => by simp [Pi.single_apply, hno e he])
    simpa using congrFun h0 u
  dsimp only
  rw [ite_eq_left]
  rw [Bool.or_eq_true]
  left
  rw [List.any_eq_true]
  rcases lt_or_gt_of_ne (hne e) with hlt | hlt
  · refine ⟨Γ.g.pair e, List.mem_filter.2 ⟨List.mem_finRange _, ?_⟩, ?_⟩
    · simp [Γ.g.pair_invol, hlt, R.pair_loop, heu]
    · simp [Γ.g.pair_invol, he]
  · refine ⟨e, List.mem_filter.2 ⟨List.mem_finRange _, ?_⟩, ?_⟩
    · simp [hlt, heu]
    · simp [he]

/-- **[P4.h8.s4.h11]** The target legs span the loops if every line is a combination of them. -/
theorem targetSpans_of_lines {Γ : CutGraph nf} (R : MomentumRouting Γ)
    (h : ∀ S : Fin Γ.g.nH → ℚ, (∀ e, S (Γ.g.pair e) = -S e) →
      (∀ v, ∑ e ∈ Γ.g.halfEdgesAt v, S e = 0) →
      (∀ e, Γ.g.kind (Γ.g.vtx e) = .target → S e = 0) → ∀ e, S e = 0) : TargetSpans R := by
  classical
  intro c hc
  have := h (fun e => ∑ k, (R.loopCoeff e k : ℚ) * c k)
    (fun e => by simp [R.pair_loop, Finset.sum_neg_distrib])
    (fun v => by
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [← Finset.sum_mul]
      have := congrFun (R.cons_loop v) k
      rw [Finset.sum_apply] at this
      have h' : ∑ e ∈ Γ.g.halfEdgesAt v, (R.loopCoeff e k : ℚ) = 0 := by exact_mod_cast this
      rw [h', zero_mul]) hc
  funext j
  simpa [R.coord_loop, Pi.single_apply] using this (R.coord j)

/-- **[P4.h8.s4.h12]** Target legs span the loops of [P4.h8.d5]. -/
theorem targetSpans_targetOnlyDIS (f : Fin nf) (left anti : Bool)
    (R : MomentumRouting (targetOnlyDIS f left anti)) : TargetSpans R := by
  refine targetSpans_of_lines R fun S hp hv hT => ?_
  have h0 := hT (0 : Fin 10) rfl
  have h1 := hT (1 : Fin 10) rfl
  have h2 := hT (2 : Fin 10) rfl
  have p0 : S (7 : Fin 10) = -S (0 : Fin 10) := hp (0 : Fin 10)
  have p1 : S (6 : Fin 10) = -S (1 : Fin 10) := hp (1 : Fin 10)
  have p2 : S (9 : Fin 10) = -S (2 : Fin 10) := hp (2 : Fin 10)
  have p3 : S (8 : Fin 10) = -S (3 : Fin 10) := hp (3 : Fin 10)
  have p4 : S (5 : Fin 10) = -S (4 : Fin 10) := hp (4 : Fin 10)
  have s1 : (targetOnlyDIS f left anti).g.halfEdgesAt (1 : Fin 4) = ({3, 4} : Finset (Fin 10)) := by
    ext e; fin_cases e <;> simp [FGraph.halfEdgesAt]
  have s3 : (targetOnlyDIS f left anti).g.halfEdgesAt (3 : Fin 4) =
      ({7, 8, 9} : Finset (Fin 10)) := by
    ext e; fin_cases e <;> simp [FGraph.halfEdgesAt]
  have v1 := hv (1 : Fin 4)
  have v3 := hv (3 : Fin 4)
  rw [s1, Finset.sum_pair (show (3 : Fin 10) ≠ 4 by decide)] at v1
  rw [s3, Finset.sum_insert (show (7 : Fin 10) ∉ ({8, 9} : Finset (Fin 10)) by decide),
    Finset.sum_pair (show (8 : Fin 10) ≠ 9 by decide)] at v3
  intro e
  fin_cases e
  all_goals first
    | exact h0 | exact h1 | exact h2
    | (change S (3 : Fin 10) = 0; linarith) | (change S (4 : Fin 10) = 0; linarith)
    | (change S (5 : Fin 10) = 0; linarith) | (change S (6 : Fin 10) = 0; linarith)
    | (change S (7 : Fin 10) = 0; linarith) | (change S (8 : Fin 10) = 0; linarith)
    | (change S (9 : Fin 10) = 0; linarith)

/-- **[P4.h8.s4.h13]** Target legs span the loops of [P4.h8.d6]. -/
theorem targetSpans_targetOnlyPDF (f : Fin nf) (left anti : Bool)
    (R : MomentumRouting (targetOnlyPDF f left anti)) : TargetSpans R := by
  refine targetSpans_of_lines R fun S hp hv hT => ?_
  have h0 := hT (0 : Fin 10) rfl
  have h1 := hT (1 : Fin 10) rfl
  have h2 := hT (2 : Fin 10) rfl
  have p0 : S (7 : Fin 10) = -S (0 : Fin 10) := hp (0 : Fin 10)
  have p1 : S (5 : Fin 10) = -S (1 : Fin 10) := hp (1 : Fin 10)
  have p2 : S (9 : Fin 10) = -S (2 : Fin 10) := hp (2 : Fin 10)
  have p3 : S (8 : Fin 10) = -S (3 : Fin 10) := hp (3 : Fin 10)
  have p4 : S (6 : Fin 10) = -S (4 : Fin 10) := hp (4 : Fin 10)
  have s1 : (targetOnlyPDF f left anti).g.halfEdgesAt (1 : Fin 4) = ({3, 4} : Finset (Fin 10)) := by
    ext e; fin_cases e <;> simp [FGraph.halfEdgesAt]
  have s3 : (targetOnlyPDF f left anti).g.halfEdgesAt (3 : Fin 4) =
      ({7, 8, 9} : Finset (Fin 10)) := by
    ext e; fin_cases e <;> simp [FGraph.halfEdgesAt]
  have v1 := hv (1 : Fin 4)
  have v3 := hv (3 : Fin 4)
  rw [s1, Finset.sum_pair (show (3 : Fin 10) ≠ 4 by decide)] at v1
  rw [s3, Finset.sum_insert (show (7 : Fin 10) ∉ ({8, 9} : Finset (Fin 10)) by decide),
    Finset.sum_pair (show (8 : Fin 10) ≠ 9 by decide)] at v3
  intro e
  fin_cases e
  all_goals first
    | exact h0 | exact h1 | exact h2
    | (change S (3 : Fin 10) = 0; linarith) | (change S (4 : Fin 10) = 0; linarith)
    | (change S (5 : Fin 10) = 0; linarith) | (change S (6 : Fin 10) = 0; linarith)
    | (change S (7 : Fin 10) = 0; linarith) | (change S (8 : Fin 10) = 0; linarith)
    | (change S (9 : Fin 10) = 0; linarith)

/-- **[P4.h8.s4.d1]** The projected DIS term of [P4.h8.d5] at `A = {target, qqg}`. -/
noncomputable def targetOnlyDISTerm (f : Fin nf) (left anti : Bool) (k : Kin nf)
    (R : MomentumRouting (targetOnlyDIS f left anti)) : Term (targetOnlyDIS f left anti) :=
  addPair (Γ := targetOnlyDIS f left anti)
    (.quark (if left then (8 : Fin 10) else (1 : Fin 10)) (if left then (1 : Fin 10) else (8 : Fin 10)))
    (kGluonsExcept ({0, 3} : Finset (Fin 4)) ∅
      (onShellHard (momProj ({0, 3} : Finset (Fin 4)) (Term.base k R))))

/-- **[P4.h8.s4.h14]** The two quark attachments of `{target, qqg}` in [P4.h8.d5]. -/
theorem quarkAttach_targetOnlyDIS (f : Fin nf) (left anti s : Bool) :
    (quarkAttach (targetOnlyDIS f left anti) ({0, 3} : Finset (Fin 4)) s).toList =
      [if s = left then (8 : Fin 10) else (1 : Fin 10)] := by
  classical
  have h : quarkAttach (targetOnlyDIS f left anti) ({0, 3} : Finset (Fin 4)) s =
      ({if s = left then 8 else 1} : Finset (Fin 10)) := by
    unfold quarkAttach
    rw [attachments_targetOnlyDIS]
    refine Finset.filter_true_of_mem fun h hh => ?_
    rw [Finset.mem_singleton] at hh
    subst hh
    cases s <;> cases left <;> cases anti <;> trivial
  rw [h]
  exact Finset.toList_singleton _

/-- **[P4.h8.s4.h15]** The chosen routing of [P4.h8.d5] keeps `q` off the insertion and sends it
through the cut line, so no line is an on-shell insertion [GE.E27b]. -/
theorem onShellInsertion_targetOnlyDIS (f : Fin nf) (left anti : Bool) (k : Kin nf)
    {R : MomentumRouting (targetOnlyDIS f left anti)}
    (hR : routing (targetOnlyDIS f left anti) = some R) :
    onShellInsertion (Term.base k R) = false := by
  classical
  have hm := targetOnlyDIS_mem f left anti
  simp only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hm
  have hq8 : R.qCoeff (8 : Fin 10) = 0 :=
    routing_qAvoids_regionUnion hm.1 (by rw [hm.2]; norm_num) R hR (8 : Fin 10)
      ((CutGraph.mem_regionUnion _).mpr ⟨⟨_, isRegion_targetOnlyDIS f left anti⟩, by
        change (3 : Fin 4) ∈ ({0, 3} : Finset (Fin 4)); decide⟩)
  have hq3 : R.qCoeff (3 : Fin 10) = 0 := by
    have : R.qCoeff (3 : Fin 10) = -R.qCoeff (8 : Fin 10) := R.pair_q (8 : Fin 10)
    rw [this, hq8, neg_zero]
  have s1 : (targetOnlyDIS f left anti).g.halfEdgesAt (1 : Fin 4) = ({3, 4} : Finset (Fin 10)) := by
    ext e; fin_cases e <;> simp [FGraph.halfEdgesAt]
  have v1 := R.cons_q (1 : Fin 4)
  rw [s1, Finset.sum_pair (show (3 : Fin 10) ≠ 4 by decide), hq3, zero_add] at v1
  have hq4 : R.qCoeff (4 : Fin 10) ≠ 0 := by
    rw [v1]; cases left <;> simp [qSource, VertexKind.photonFlavor]
  have hq5 : R.qCoeff (5 : Fin 10) ≠ 0 := by
    have : R.qCoeff (5 : Fin 10) = -R.qCoeff (4 : Fin 10) := R.pair_q (4 : Fin 10)
    rw [this]; exact neg_ne_zero.2 hq4
  have hun : ∀ h : Fin 10, Canon.isCut (targetOnlyDIS f left anti) h = false →
      (targetOnlyDIS f left anti).g.kind ((targetOnlyDIS f left anti).g.vtx h) ≠ .target →
      (targetOnlyDIS f left anti).g.kind ((targetOnlyDIS f left anti).g.vtx
        ((targetOnlyDIS f left anti).g.pair h)) ≠ .target → h = 3 ∨ h = 8 := by
    intro h
    cases left <;> fin_cases h <;> simp [Canon.isCut]
  have hcu : ∀ h : Fin 10, Canon.isCut (targetOnlyDIS f left anti) h = true → h = 4 ∨ h = 5 := by
    intro h
    cases left <;> fin_cases h <;> simp [Canon.isCut]
  have hzero : ∀ h : Fin 10, h = 3 ∨ h = 8 → R.qCoeff h = 0 := by
    rintro h (rfl | rfl) <;> assumption
  have hnz : ∀ h : Fin 10, h = 4 ∨ h = 5 → R.qCoeff h ≠ 0 ∧
      R.qCoeff ((targetOnlyDIS f left anti).g.pair h) ≠ 0 := by
    rintro h (rfl | rfl)
    · exact ⟨hq4, hq5⟩
    · exact ⟨hq5, hq4⟩
  rw [Bool.eq_false_iff]
  intro ht
  unfold onShellInsertion at ht
  simp only [List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true, bne_iff_ne,
    Bool.not_eq_true', Bool.or_eq_true, beq_iff_eq] at ht
  obtain ⟨h, ⟨⟨⟨h1, h2⟩, h3⟩, -⟩, h', ⟨h4, -⟩, h5⟩ := ht
  have z := hzero h (hun h h1 h2 h3)
  obtain ⟨n1, n2⟩ := hnz h' (hcu h' h4)
  rcases h5 with ⟨-, h5⟩ | ⟨-, h5⟩
  · exact n1 (h5.symm.trans z)
  · exact n2 (h5.symm.trans z)

/-- **[P4.h8.s4.h16]** The projected DIS representative as a loop integral. -/
theorem evalD_targetOnlyDIS_eq {th : QCDTheory} (D : DimReg) (ct : CounterTerms th.nf)
    (T : TargetSubgraph th.nf) (f : Fin th.nf) (left anti : Bool) (i : StructFn) (x Q μ : ℝ) (ε : ℂ)
    {R : MomentumRouting (targetOnlyDIS f left anti)}
    (hR : routing (targetOnlyDIS f left anti) = some R) :
    evalD D (Finsupp.linearCombination ℂ
        (approxTerm (Γ := targetOnlyDIS f left anti) ({0, 3} : Finset (Fin 4)))
        (disExpr th ct T (targetOnlyDIS f left anti) i x Q μ)) ε =
      FR.couplingFactor μ ε 1 * limUnder (𝓝[>] (0 : ℝ)) fun η : ℝ =>
        ∫ ℓ, termEvalDAt (targetOnlyDISTerm f left anti (disKin th ct T i x Q μ) R)
          false 0 0 ℓ η ε := by
  classical
  have hm := targetOnlyDIS_mem f left anti
  simp only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hm
  have hsp := targetSpans_targetOnlyDIS f left anti R
  have hl : (quarkAttach (targetOnlyDIS f left anti) ({0, 3} : Finset (Fin 4)) true).toList =
      [if left then (8 : Fin 10) else (1 : Fin 10)] := by
    rw [quarkAttach_targetOnlyDIS]; cases left <;> rfl
  have hr : (quarkAttach (targetOnlyDIS f left anti) ({0, 3} : Finset (Fin 4)) false).toList =
      [if left then (1 : Fin 10) else (8 : Fin 10)] := by
    rw [quarkAttach_targetOnlyDIS]; cases left <;> rfl
  have hct : hasCt (Γ := targetOnlyDIS f left anti) = false := by
    cases left <;> cases anti <;> rfl
  have hc := ctCoeff_mul_couplingFactor_of_hasCt
    (Term.base (disKin th ct T i x Q μ) R) hct ε
  rw [evalD_approx_disExpr_of_tree D ct T i x Q μ hR (hardShape_eq_tree_of_spans hsp)
    (uvSubsOf_eq_nil_of_spans hm.1.wf.no_external hsp) ({0, 3} : Finset (Fin 4)) _ _ hl hr
    (onShellInsertion_targetOnlyDIS f left anti _ hR) ε]
  refine congrArg₂ (· * ·) ?_ ?_
  · rw [hm.2] at hc; rw [hm.2]; exact hc
  · rw [pinMeasure_of_none _ (pinPlus_dis _ rfl)]; rfl

/-- **[P4.h8.s4.d2]** The kinematic data of a PDF graph value [GE.20]. -/
def pdfKin (th : QCDTheory) (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf) (a : Parton th.nf)
    (ξ μ : ℝ) : Kin th.nf :=
  ⟨th.charge, th.gaugeParam, ct, T, .F2, ξ, μ, μ, some (a, ξ), false⟩

/-- **[P4.h8.s4.h17]** The PDF representative as a loop integral, with the plus component of the cut
Wilson line pinned [GE.E31a]. -/
theorem pdfGraphValue_targetOnlyPDF_eq {th : QCDTheory} (D : DimReg) (ct : CounterTerms th.nf)
    (T : TargetSubgraph th.nf) (f : Fin th.nf) (left anti : Bool) (ξ μ : ℝ) (ε : ℂ)
    {R : MomentumRouting (targetOnlyPDF f left anti)}
    (hR : routing (targetOnlyPDF f left anti) = some R) :
    pdfGraphValue th D ct T (orderOneParton f anti) (targetOnlyPDF f left anti) ξ μ ε =
      FR.couplingFactor μ ε 1 * limUnder (𝓝[>] (0 : ℝ)) fun η : ℝ =>
        ∫ ℓ, termEvalDAt (Term.base (pdfKin th ct T (orderOneParton f anti) ξ μ) R)
          false 0 0 ℓ η ε
          ∂pinMeasure (pinPlus (Term.base (pdfKin th ct T (orderOneParton f anti) ξ μ) R)) := by
  classical
  have hm := targetOnlyPDF_mem f left anti
  simp only [pdfGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hm
  -- the cut Wilson line is a coordinate line of the routing
  obtain ⟨h, hw, hl⟩ := exists_cutWilson_left hm.1
  obtain ⟨R', hR', ⟨j, hj⟩, -⟩ := routing_pdf_cutWilson hm.1 h hw hl
  have hRR : R' = R := Option.some_injective _ ((show routing _ = some R' from hR').symm.trans hR)
  subst hRR
  have hwil : ∀ e : Fin 10, (targetOnlyPDF f left anti).IsCutEikonal e → e = h ∨
      e = (targetOnlyPDF f left anti).g.pair h := by
    have hE := (Canon.cutWilson_iff _ h).1 hw
    have key : ∀ e : Fin 10, (targetOnlyPDF f left anti).IsCutEikonal e → e = 4 ∨ e = 6 := by
      intro e he
      have := he.2
      cases left <;> cases anti <;> fin_cases e <;> simp [FieldKind.dual] at this ⊢
    intro e he
    rcases key e he with rfl | rfl <;> rcases key h hE with rfl | rfl
    · exact .inl rfl
    · exact .inr rfl
    · exact .inr rfl
    · exact .inl rfl
  have hne : ¬ ∃ e, (targetOnlyPDF f left anti).IsCutEikonal e ∧ R'.loopCoeff e = 0 ∧
      R'.qCoeff e = 0 ∧ ξ * T.Pplus ≠ 0 := by
    rintro ⟨e, he, h0, -⟩
    have hh : R'.loopCoeff h = 0 := by
      rcases hwil e he with rfl | rfl
      · exact h0
      · rw [R'.pair_loop] at h0; exact neg_eq_zero.1 h0
    rw [← hj, R'.coord_loop] at hh
    simpa using congrFun hh j
  have hO : onShellInsertion (Term.base (pdfKin th ct T (orderOneParton f anti) ξ μ) R') =
      false := by
    rw [Bool.eq_false_iff]
    intro ht
    unfold onShellInsertion at ht
    simp only [List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true, bne_iff_ne] at ht
    obtain ⟨-, -, e, ⟨h4, h5⟩, -⟩ := ht
    apply h5
    revert h4
    clear hw hl hj hwil hne h
    cases left <;> cases anti <;> fin_cases e <;> simp [Canon.isCut, FieldKind.dual]
  have hct : hasCt (Γ := targetOnlyPDF f left anti) = false := by
    cases left <;> cases anti <;> rfl
  have hc := ctCoeff_mul_couplingFactor_of_hasCt
    (Term.base (pdfKin th ct T (orderOneParton f anti) ξ μ) R') hct ε
  have hS : hardShape (Term.base (pdfKin th ct T (orderOneParton f anti) ξ μ) R').route = .tree :=
    hardShape_eq_tree_of_spans (targetSpans_targetOnlyPDF f left anti R')
  unfold pdfGraphValue pdfExpr
  rw [hR]
  dsimp only
  rw [ite_eq_right hne, evalD_single, one_smul, termEvalD_of_pdfCt_none _ _ rfl]
  change termEvalDBare D (Term.base (pdfKin th ct T (orderOneParton f anti) ξ μ) R') ε = _
  unfold termEvalDBare
  rw [hO, hS, hc, hm.2]
  rfl

/-- **[P4.h8.s4.h18] Matching of the representatives, given the regulator limit** (B92). If the loop
integral of the PDF representative converges as `η → 0⁺`, and at each `η > 0` the projected DIS
integral is `w` times the PDF one, then the values match with the factor `w`. -/
theorem evalD_targetOnlyDIS_eq_pdf_of_tendsto {th : QCDTheory} (D : DimReg)
    (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf) (f : Fin th.nf) (left anti : Bool)
    (i : StructFn) (x Q μ : ℝ) (ε w L : ℂ)
    {R : MomentumRouting (targetOnlyDIS f left anti)}
    (hR : routing (targetOnlyDIS f left anti) = some R)
    {S : MomentumRouting (targetOnlyPDF f left anti)}
    (hS : routing (targetOnlyPDF f left anti) = some S)
    (hlim : Tendsto (fun η : ℝ =>
        ∫ ℓ, termEvalDAt (Term.base (pdfKin th ct T (orderOneParton f anti) x μ) S) false 0 0 ℓ η ε
          ∂pinMeasure (pinPlus (Term.base (pdfKin th ct T (orderOneParton f anti) x μ) S)))
      (𝓝[>] 0) (𝓝 L))
    (hint : ∀ η : ℝ, 0 < η →
      ∫ ℓ, termEvalDAt (targetOnlyDISTerm f left anti (disKin th ct T i x Q μ) R)
          false 0 0 ℓ η ε =
        w * ∫ ℓ, termEvalDAt (Term.base (pdfKin th ct T (orderOneParton f anti) x μ) S)
          false 0 0 ℓ η ε
          ∂pinMeasure (pinPlus (Term.base (pdfKin th ct T (orderOneParton f anti) x μ) S))) :
    evalD D (Finsupp.linearCombination ℂ
        (approxTerm (Γ := targetOnlyDIS f left anti) ({0, 3} : Finset (Fin 4)))
        (disExpr th ct T (targetOnlyDIS f left anti) i x Q μ)) ε =
      w * pdfGraphValue th D ct T (orderOneParton f anti) (targetOnlyPDF f left anti) x μ ε := by
  rw [evalD_targetOnlyDIS_eq D ct T f left anti i x Q μ ε hR,
    pdfGraphValue_targetOnlyPDF_eq D ct T f left anti x μ ε hS, hlim.limUnder_eq,
    ((hlim.const_mul w).congr' (eventually_mem_nhdsWithin.mono fun η hη =>
      (hint η hη).symm)).limUnder_eq]
  ring

/-- **[P4.h8.s4.h19] (TODO) Matching of the integrals at fixed regulator** (B90 (A)). At each
`η > 0` the projected DIS integral of [P4.h8.d5] is the weighted Born endpoint times the integral of
the PDF graph [P4.h8.d6]. Independent of B92. True factor by factor (check in
NOTES/blockers/B90.md): equal labelling and colour factors; the collinear piece [GE.E24z2] and the
PDF chain [GE.E32e] are the same product `γ⁺/2`, `k̸/(k² ± iη)`, `qqg` slot at the unprojected `k`;
the hard trace, cut Jacobian and on-shell map are those of the `k = 0` handbag [P4.h7.h62] and fix
`k⁺ = xP⁺`, the pinned value of the PDF graph; at `η > 0` the propagator is bounded, so H3 decay
gives the integrability needed to exchange the loop integrals. -/
theorem integral_targetOnlyDIS_eq_pdf {th : QCDTheory} (ct : CounterTerms th.nf)
    (T : TargetSubgraph th.nf) (hT : T.CollinearScaling) (f : Fin th.nf) (left anti : Bool)
    (i : StructFn) (x : Set.Ioo (0 : ℝ) 1) {Q : ℝ} (hQ : Q ≠ 0) (μ : ℝ) {ε : ℂ}
    (hε : (4 - 2 * ε : ℂ) ≠ 2)
    {R : MomentumRouting (targetOnlyDIS f left anti)}
    (hR : routing (targetOnlyDIS f left anti) = some R)
    {S : MomentumRouting (targetOnlyPDF f left anti)}
    (hS : routing (targetOnlyPDF f left anti) = some S) {η : ℝ} (hη : 0 < η) :
    ∫ ℓ, termEvalDAt (targetOnlyDISTerm f left anti (disKin th ct T i x Q μ) R)
        false 0 0 ℓ η ε =
      ((i.weight x : ℂ) * ((th.charge f : ℂ) ^ 2 * (if i = .F1 then 1 / 2 else 1))) *
        ∫ ℓ, termEvalDAt (Term.base (pdfKin th ct T (orderOneParton f anti) x μ) S)
          false 0 0 ℓ η ε
          ∂pinMeasure (pinPlus (Term.base (pdfKin th ct T (orderOneParton f anti) x μ) S)) := by
  sorry

/-- **[P4.h8.s4.h6] (TODO, BLOCKED: B92) Matching of the target-only representatives** (B90 (A)):
the projected term of [P4.h8.d5] at `A = {target, qqg}` is the weighted Born endpoint times the value
of the PDF graph [P4.h8.d6]. Reduced to [P4.h8.s4.h19] by [P4.h8.s4.h18]; the `sorry` is only the
existence of the `η → 0⁺` limit. **Not provable from the present H3 for every target (B92):** the
Hölder constant of the amplitude is not controlled as the quark's plus momentum goes to `0`. -/
theorem evalD_targetOnlyDIS_eq_pdf {th : QCDTheory} (D : DimReg) (ct : CounterTerms th.nf)
    (T : TargetSubgraph th.nf) (hT : T.CollinearScaling) (f : Fin th.nf) (left anti : Bool)
    (i : StructFn) (x : Set.Ioo (0 : ℝ) 1) {Q : ℝ} (hQ : Q ≠ 0) (μ : ℝ) {ε : ℂ}
    (hε : (4 - 2 * ε : ℂ) ≠ 2) :
    evalD D (Finsupp.linearCombination ℂ
        (approxTerm (Γ := targetOnlyDIS f left anti) ({0, 3} : Finset (Fin 4)))
        (disExpr th ct T (targetOnlyDIS f left anti) i x Q μ)) ε =
      ((i.weight x : ℂ) * ((th.charge f : ℂ) ^ 2 * (if i = .F1 then 1 / 2 else 1))) *
        pdfGraphValue th D ct T (if anti then Parton.antiquark f else Parton.quark f)
          (targetOnlyPDF f left anti) x μ ε := by
  have hm := targetOnlyDIS_mem f left anti
  have hp := targetOnlyPDF_mem f left anti
  simp only [disGraphs, pdfGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hm hp
  have hq : ∑ v, qSource (targetOnlyDIS f left anti) v = 0 := by
    cases left <;> simp [Fin.sum_univ_four, qSource, VertexKind.photonFlavor]
  obtain ⟨R, hR⟩ := exists_routing_of_canonical (targetOnlyDIS f left anti)
    (Canon.hasCutWilson_eq_false_of_isDIS hm.1)
    (canonicalRouting_isSome _ hm.1.wf (show 0 < 4 by norm_num) hq)
  obtain ⟨h, hw, hl⟩ := exists_cutWilson_left hp.1
  obtain ⟨S, hS, -⟩ := routing_pdf_cutWilson hp.1 h hw hl
  have hS' : routing (targetOnlyPDF f left anti) = some S := hS
  obtain ⟨L, hL⟩ : ∃ L : ℂ, Tendsto (fun η : ℝ =>
      ∫ ℓ, termEvalDAt (Term.base (pdfKin th ct T (orderOneParton f anti) x μ) S) false 0 0 ℓ η ε
        ∂pinMeasure (pinPlus (Term.base (pdfKin th ct T (orderOneParton f anti) x μ) S)))
      (𝓝[>] 0) (𝓝 L) := by
    -- BLOCKED (B92): not implied by the present H3
    sorry
  exact evalD_targetOnlyDIS_eq_pdf_of_tendsto D ct T f left anti i x Q μ ε _ L hR hS' hL
    fun η hη => integral_targetOnlyDIS_eq_pdf ct T hT f left anti i x hQ μ hε hR hS' hη

end DISFact
