import DISFact.Assembly.NonVacuityScheme
import DISFact.Assembly.PdfTwoSum
import DISFact.Assembly.GluonTreePdf
import DISFact.Assembly.AssemblyBorn
import DISFact.Assembly.HardKernelRegionCt
import DISFact.Regions.EdgeWitness

/-!
# Chapter 8: `pdf_finite` of [H1.fin] at `k = 2` for the witness, partons with value 0

`NOTES/plan-nonvacuity.md`, task P, step P1. For the scheme [P5.V.1.C2] and the witness [P5.V.1.W4] of flavor `f`,
the renormalized PDF at order two is 0 for the gluon, for every antiquark and for every quark of another flavor.
For the quark `f` the three graphs with two target gluons have value 0.
-/

namespace DISFact

open Filter Topology _root_.DISFact.GE OrderTwo PdfTwo CtGraphs

namespace NonVacuityPdf

variable {th : QCDTheory}

/-- **[P5.V.1.P1.h1]** A PDF graph has value 0 if every target vertex has a leg that is not in the leg list of the
witness. -/
theorem pdfGraphValue_eq_zero_of_leg (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf) (a : Parton th.nf)
    (Γ : CutGraph th.nf) (ξ μ : ℝ) (L : List (FieldKind th.nf × Bool))
    (hT : ∀ legs ks s c, T.amp legs ks s c ≠ 0 → legs = L)
    (hs : ∀ v, Γ.g.kind v = .target → ∃ h, Γ.g.vtx h = v ∧ (Γ.g.field h, Γ.side (Γ.g.vtx (Γ.g.pair h))) ∉ L) (ε : ℂ) :
    pdfGraphValue th radialDimReg ct T a Γ ξ μ ε = 0 := by
  refine pdfGraphValue_eq_zero_of_pre ct T _ Γ ξ μ (fun R r H η d => ?_) ε
  unfold pdfPreIntegrandD
  split
  · rename_i vT _ hvT
    have hk : Γ.g.kind vT = .target := by simpa using List.find?_some hvT
    split
    · dsimp only
      refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun σ _ => ?_)
      have h0 : targetFactor ((Term.base (pdfKin th ct T a ξ μ) R).withRes r) σ H.loops vT = 0 := by
        unfold targetFactor
        refine mul_eq_zero_of_right _ ?_
        unfold targetFactorOn
        dsimp only
        by_contra hne
        obtain ⟨h, hh, hb⟩ := hs vT hk
        refine hb ?_
        rw [← hT _ _ _ _ hne]
        exact List.mem_map.2 ⟨h, (mem_targetFactorEdges _ vT h).2 (by simpa [hList] using hh), rfl⟩
      rw [h0, mul_zero, zero_mul]
    · rfl
  · rfl

/-- **[P5.V.1.P1.h2]** The same for every labelling. -/
theorem classSum_eq_zero_of_leg (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf) (a : Parton th.nf)
    (Γ : CutGraph th.nf) (ξ μ : ℝ) (L : List (FieldKind th.nf × Bool))
    (hT : ∀ legs ks s c, T.amp legs ks s c ≠ 0 → legs = L)
    (hs : ∀ v, Γ.g.kind v = .target → ∃ h, Γ.g.vtx h = v ∧ (Γ.g.field h, Γ.side (Γ.g.vtx (Γ.g.pair h))) ∉ L) (ε : ℂ) :
    classSum ct T a Γ ξ μ ε = 0 := by
  refine Finset.sum_eq_zero fun Γ' hΓ => ?_
  obtain ⟨σV, σH, rfl⟩ := exists_relabel_of_mem hΓ
  refine pdfGraphValue_eq_zero_of_leg ct T a _ ξ μ L hT (fun v hv => ?_) ε
  obtain ⟨h, h1, h2⟩ := hs (σV.symm v) hv
  refine ⟨σH h, ?_, ?_⟩
  · simp only [CutGraph.relabel, Equiv.symm_apply_apply, h1]
    exact σV.apply_symm_apply v
  · simpa [CutGraph.relabel] using h2

/-- **[P5.V.1.P1.d1]** The leg list of the witness. -/
abbrev wLegs {nf : ℕ} (f : Fin nf) : List (FieldKind nf × Bool) := [(.quark f, true), (.antiquark f, false)]

/-- **[P5.V.1.P1.h3]** The witness is 0 on every other leg list. -/
theorem edge_legs (nf : ℕ) (f : Fin nf) (legs ks s c) (h : (edgeQuarkTarget nf f).amp legs ks s c ≠ 0) :
    legs = wLegs f := (edgeQuarkTarget_support nf f legs ks s c h).1

/-- **[P5.V.1.P1.h4]** The graphs with two target gluons have value 0 for the witness. -/
theorem classSum_wilG_edge (ct : CounterTerms th.nf) (a : Parton th.nf) (f g : Fin th.nf) (anti : Bool) (c : Option Bool)
    (ξ μ : ℝ) (ε : ℂ) : classSum ct (edgeQuarkTarget th.nf f) a (wilG g anti c) ξ μ ε = 0 := by
  refine classSum_eq_zero_of_leg ct _ a _ ξ μ _ (edge_legs _ f) (fun v hv => ⟨(2 : Fin 14), ?_, ?_⟩) ε
  · change Fin 5 at v
    fin_cases v
    · rfl
    all_goals exact absurd hv (by simp)
  · cases anti <;> simp [FieldKind.dual]

/-- **[P5.V.1.P1.h5]** Every order-two class of an antiquark or of a quark `g ≠ f` has value 0 for the witness. -/
theorem classSum_edge_eq_zero (ct : CounterTerms th.nf) (a : Parton th.nf) (f g : Fin th.nf) (anti : Bool)
    (hg : anti = true ∨ g ≠ f) (S : PdfTwoShape) (ξ μ : ℝ) (ε : ℂ) :
    classSum ct (edgeQuarkTarget th.nf f) a (S.graph g anti) ξ μ ε = 0 := by
  rcases S with _ | ⟨m, s⟩ | c
  · refine classSum_eq_zero_of_leg ct _ a _ ξ μ _ (edge_legs _ f) (fun v hv => ⟨(0 : Fin 12), ?_, ?_⟩) ε
    · change Fin 5 at v
      fin_cases v
      · rfl
      all_goals exact absurd hv (by simp [PdfTwoShape.graph])
    · cases anti
      · have hg' : g ≠ f := by simpa using hg
        simp [PdfTwoShape.graph, hg', OrderTwo.repVtx]
      · have h7 : (![true, true, false, true, false] : Fin 5 → Bool) (OrderTwo.repVtx 7) = true := by decide
        simp [PdfTwoShape.graph, FieldKind.dual]
        exact fun _ => h7
  · refine classSum_eq_zero_of_leg ct _ a _ ξ μ _ (edge_legs _ f) (fun v hv => ⟨(0 : Fin 12), ?_, ?_⟩) ε
    · change Fin 5 at v
      fin_cases v
      · rfl
      all_goals exact absurd hv (by simp [PdfTwoShape.graph])
    · cases anti
      · have hg' : g ≠ f := by simpa using hg
        simp [PdfTwoShape.graph, hg']
      · cases m <;> simp [PdfTwoShape.graph, FieldKind.dual]
  · exact classSum_wilG_edge ct a f g anti c ξ μ ε

/-- **[P5.V.1.P1.h6]** The bare gluon PDF at order two is 0 for every target (scope of the evaluator, B138). -/
theorem pdfBare_two_gluon (ren : MSbarScheme th radialDimReg) (T : TargetSubgraph th.nf) (μ : ℝ) (ε : ℂ) (ξ : ℝ) :
    ren.pdfBare T 2 .gluon μ ε ξ = 0 := by
  rw [ren.pdfBare_two, pdfFieldCt, zero_mul, add_zero]
  exact Finset.sum_eq_zero fun Γ _ => PdfTwo.pdfGraphValue_gluon_eq_zero ren.ct T Γ ξ μ ε

/-- **[P5.V.1.P1.h7]** The tree PDFs of the witness: 0 for antiquarks and for quarks `g ≠ f`. -/
theorem pdfBare_zero_edge {D : DimReg} (ren : MSbarScheme th D) (f g : Fin th.nf) (anti : Bool) (hg : anti = true ∨ g ≠ f)
    (μ : ℝ) (ε : ℂ) : ren.pdfBare (edgeQuarkTarget th.nf f) 0 (ladderParton g anti) μ ε = 0 := by
  have ha : ∀ legs ks s c, legs ≠ wLegs f → (edgeQuarkTarget th.nf f).amp legs ks s c = 0 := fun legs ks s c h => by
    by_contra h0; exact h (edge_legs _ f legs ks s c h0)
  funext ξ
  cases anti
  · have hg' : g ≠ f := by simpa using hg
    refine (CtGraphs.pdfBare_zero_eq_collins ren _ g μ ξ ε).1.trans ?_
    have h0 : (edgeQuarkTarget th.nf f).treeQuarkDensity g = 0 := by
      funext k
      unfold TargetSubgraph.treeQuarkDensity
      simp [ha [(.quark g, true), (.antiquark g, false)] _ _ _ (by simp [hg'])]
    simp [h0, collinsTreePdf]
  · refine (CtGraphs.pdfBare_zero_eq_collins ren _ g μ ξ ε).2.trans ?_
    have h0 : (edgeQuarkTarget th.nf f).treeAntiquarkDensity g = 0 := by
      funext k
      unfold TargetSubgraph.treeAntiquarkDensity
      simp [ha [(.antiquark g, true), (.quark g, false)] _ _ _ (by simp)]
    simp [h0, collinsTreePdf]

/-- **[P5.V.1.P1.h8]** The kernel of the scheme is diagonal: the renormalized PDF is the bare one plus the one-loop kernel on
the tree PDF of the same parton. -/
theorem pdfRenEps_two_scheme (T : TargetSubgraph th.nf) (a : Parton th.nf) (μf μr : ℝ) (ε : ℂ) (ξ : ℝ) :
    (nonVacuityScheme th).pdfRenEps T 2 a μf μr ε ξ = (nonVacuityScheme th).pdfBare T 2 a μr ε ξ +
      ((μf / μr : ℝ) : ℂ) ^ (-2 * ε : ℂ) *
        conv ((nonVacuityScheme th).Z 1 a a ε) ((nonVacuityScheme th).pdfBare T 0 a μr ε) ξ := by
  rw [pdfRenEps_two_eq_bare_add_ct _ (nonVacuityScheme_valid th)]
  refine congrArg _ (Finset.sum_eq_single a (fun b _ hb => ?_) (by simp))
  have hZ : (nonVacuityScheme th).Z 1 a b ε = 0 := by
    have h0 : MSbarScheme.quarkBlockKernel a b = 0 := by
      unfold MSbarScheme.quarkBlockKernel; rw [ite_eq_right (fun h => hb h.2.symm)]
    simp only [nonVacuityScheme, MSbarScheme.oneLoop, one_ne_zero, ite_false, ite_true, h0]
    change (⟨(0 : ℂ) * _, fun _ => (0 : ℂ) * _, fun _ => (0 : ℂ) * _⟩ : CoeffFn) = ⟨0, 0, 0⟩
    simp only [zero_mul]
    rfl
  rw [hZ, conv_zero, mul_zero]

/-- **[P5.V.1.P1.a] Gluon:** the renormalized gluon PDF at order two is 0, for every target, all scales and all `ε`. -/
theorem pdfRenEps_two_gluon (T : TargetSubgraph th.nf) (μf μr : ℝ) (ε : ℂ) (ξ : ℝ) :
    (nonVacuityScheme th).pdfRenEps T 2 .gluon μf μr ε ξ = 0 := by
  have hZ : (nonVacuityScheme th).Z 1 .gluon .gluon ε = 0 := by
    have h0 : MSbarScheme.quarkBlockKernel (nf := th.nf) .gluon .gluon = 0 := by
      simp [MSbarScheme.quarkBlockKernel]
    simp only [nonVacuityScheme, MSbarScheme.oneLoop, one_ne_zero, ite_false, ite_true, h0]
    change (⟨(0 : ℂ) * _, fun _ => (0 : ℂ) * _, fun _ => (0 : ℂ) * _⟩ : CoeffFn) = ⟨0, 0, 0⟩
    simp only [zero_mul]
    rfl
  rw [pdfRenEps_two_scheme, pdfBare_two_gluon, hZ, conv_zero, mul_zero, add_zero]

/-- **[P5.V.1.P1.b] Antiquarks and other flavors:** the renormalized PDF of the witness at order two is 0 for every antiquark
and for every quark `g ≠ f`, at `ξ > 0`, for all scales and all `ε`, in Feynman gauge. -/
theorem pdfRenEps_two_edge_zero (hgauge : th.gaugeParam = 1) (f g : Fin th.nf) (anti : Bool) (hg : anti = true ∨ g ≠ f)
    (μf μr : ℝ) (ε : ℂ) {ξ : ℝ} (hξ : 0 < ξ) :
    (nonVacuityScheme th).pdfRenEps (edgeQuarkTarget th.nf f) 2 (ladderParton g anti) μf μr ε ξ = 0 := by
  rw [pdfRenEps_two_scheme, MSbarScheme.pdfBare_two, pdfBare_zero_edge _ f g anti hg,
    sum_pdfGraphs_two_eq_classSum _ hgauge _ (edgeQuarkTarget_collinearScaling _ f) g anti hξ,
    Finset.sum_eq_zero fun S _ => classSum_edge_eq_zero _ _ f g anti hg S ξ μr ε]
  simp [conv]

/-- **[P5.V.1.P1] `pdf_finite` at `k = 2` for every parton except the quark `f`.** -/
theorem pdf_finite_two_of_ne (hgauge : th.gaugeParam = 1) (f : Fin th.nf) (a : Parton th.nf) (ha : a ≠ .quark f)
    (μf μr ξ : ℝ) (hξ : 0 < ξ) :
    ∃ L, Tendsto (fun ε => (nonVacuityScheme th).pdfRenEps (edgeQuarkTarget th.nf f) 2 a μf μr ε ξ) (𝓝[≠] 0) (𝓝 L) := by
  refine ⟨0, tendsto_const_nhds.congr fun ε => ?_⟩
  cases a with
  | gluon => exact (pdfRenEps_two_gluon _ μf μr ε ξ).symm
  | quark g => exact (pdfRenEps_two_edge_zero hgauge f g false (.inr fun h => ha (by rw [h])) μf μr ε hξ).symm
  | antiquark g => exact (pdfRenEps_two_edge_zero hgauge f g true (.inl rfl) μf μr ε hξ).symm

/-- **[P5.V.1.P1.h9]** A sum over the shapes without the ones with two target gluons. -/
theorem sum_shapes_of_wilson (F : PdfTwoShape → ℂ) (h : ∀ c, F (.wilson c) = 0) :
    ∑ S, F S = F .ladder + (F (.mixed true false) + F (.mixed false true)) +
      (F (.mixed true true) + F (.mixed false false)) := by
  rw [sum_shapes, h, h, h]; ring

/-- **[P5.V.1.P1.d2]** The value of a class of the quark operator for the witness. -/
noncomputable def edgeClass (ct : CounterTerms th.nf) (f : Fin th.nf) (ξ μ : ℝ) (ε : ℂ) (S : PdfTwoShape) : ℂ :=
  classSum ct (edgeQuarkTarget th.nf f) (.quark f) (S.graph f false) ξ μ ε

/-- **[P5.V.1.P1.c]** The order-two quark PDF of the witness: ladder, two real and two virtual Wilson classes. -/
theorem sum_pdfGraphs_two_edge (ct : CounterTerms th.nf) (hgauge : th.gaugeParam = 1) (f : Fin th.nf) {ξ : ℝ} (hξ : 0 < ξ)
    (μ : ℝ) (ε : ℂ) :
    ∑ Γ ∈ pdfGraphs th.nf (.quark f) 2, pdfGraphValue th radialDimReg ct (edgeQuarkTarget th.nf f) (.quark f) Γ ξ μ ε =
      edgeClass ct f ξ μ ε .ladder + (edgeClass ct f ξ μ ε (.mixed true false) + edgeClass ct f ξ μ ε (.mixed false true)) +
        (edgeClass ct f ξ μ ε (.mixed true true) + edgeClass ct f ξ μ ε (.mixed false false)) :=
  (sum_pdfGraphs_two_eq_classSum ct hgauge _ (edgeQuarkTarget_collinearScaling _ f) f false hξ μ ε).trans
    (sum_shapes_of_wilson (edgeClass ct f ξ μ ε) fun c => classSum_wilG_edge ct (.quark f) f f false c ξ μ ε)

end NonVacuityPdf

end DISFact
