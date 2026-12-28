import DISFact.Assembly.OrderTwoScope
import DISFact.Assembly.OrderOnePdfClassify
import DISFact.Assembly.OrderOnePdfVanish

/-!
# [P4.h10.c] Zero criteria for PDF graphs

Criteria for `pdfGraphValue = 0` that hold at any order with `radialDimReg`: a graph outside the scope of the quark
chain [GE.E32], a target with all legs on one side of the cut (H3), a gluon between two Wilson-line vertices
(`n·n = 0` in Feynman gauge), and an operator whose parton line and Wilson line are both cut (a cut line with
negative plus momentum).
-/

namespace DISFact

namespace PdfTwo

open MeasureTheory CutGraph DISFact.GE Filter Topology

variable {nf : ℕ} {Γ : CutGraph nf}

/-! ### Values from the integrand -/

/-- **[P4.h10.c.v1]** The kinematic data of a PDF graph value [GE.20]. -/
abbrev pdfKin (th : QCDTheory) (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf) (a : Parton th.nf) (ξ μ : ℝ) :
    Kin th.nf :=
  ⟨th.charge, th.gaugeParam, ct, T, .F2, ξ, μ, μ, some (a, ξ), false⟩

/-- **[P4.h10.c.v2]** A PDF graph has value `0` if its pre-integrand [GE.E26a] vanishes for every routing. -/
theorem pdfGraphValue_eq_zero_of_pre {th : QCDTheory} (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf)
    (a : Parton th.nf) (Γ : CutGraph th.nf) (ξ μ : ℝ)
    (h0 : ∀ (R : MomentumRouting Γ) r H η d,
      pdfPreIntegrandD ((Term.base (pdfKin th ct T a ξ μ) R).withRes r) H η d = 0) (ε : ℂ) :
    pdfGraphValue th radialDimReg ct T a Γ ξ μ ε = 0 := by
  unfold pdfGraphValue pdfExpr
  split
  · rename_i R _
    split_ifs
    · simp
    · simp only [evalD, Finsupp.linearCombination_single, one_smul]
      rw [termEvalD_of_pdfCt_none _ _ rfl]
      have hp (r) (H : HardSplit Γ) (η : ℝ) (d : ℂ) :
          preIntegrandD ((Term.base (pdfKin th ct T a ξ μ) R).withRes r) H η d = 0 := by
        unfold preIntegrandD
        rw [if_pos (by rfl)]
        exact h0 R r H η d
      refine CtGraphs.termEvalDBare_eq_zero_of_termEvalDAt _ ?_ ?_ ε
      · intro r hard dir lsq ℓ η e
        simp only [termEvalDAt]
        have hp' := hp r
        simp only [pdfKin] at hp'
        simp [hp', LF.minusValue_zero]
      · intro hard dir lsq ℓ η e
        have hp' : ∀ (H : HardSplit Γ) (η : ℝ) (d : ℂ),
            preIntegrandD (Term.base (pdfKin th ct T a ξ μ) R) H η d = 0 := fun H η d => by
          unfold preIntegrandD
          rw [if_pos (by rfl)]
          exact h0 R (Term.base (pdfKin th ct T a ξ μ) R).res H η d
        simp only [pdfKin] at hp'
        simp [termEvalDBlobAt, hp', LF.minusValue_zero]
  · simp

/-- **[P4.h10.c.v3]** Outside the scope of the quark chain [GE.E32] the pre-integrand is `0`. -/
theorem pre_eq_zero_of_chain (t : Term Γ) (h : pdfChain t = none) (H : HardSplit Γ) (η : ℝ) (d : ℂ) :
    pdfPreIntegrandD t H η d = 0 := by
  unfold pdfPreIntegrandD
  rw [h]

/-- **[P4.h10.c.v4]** The gluon operator is outside the scope of [GE.E32]: every gluon PDF graph has value `0`, at
every order. This is the scope of the evaluator, not a physical zero. -/
theorem pdfGraphValue_gluon_eq_zero {th : QCDTheory} (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf)
    (Γ : CutGraph th.nf) (ξ μ : ℝ) (ε : ℂ) : pdfGraphValue th radialDimReg ct T .gluon Γ ξ μ ε = 0 := by
  refine pdfGraphValue_eq_zero_of_pre ct T _ Γ ξ μ (fun R r H η d => pre_eq_zero_of_chain _ ?_ H η d) ε
  have hk : ((Term.base (pdfKin th ct T .gluon ξ μ) R).withRes r).kin.pdf = some (.gluon, ξ) := rfl
  unfold pdfChain
  rw [hk]
  dsimp only
  split
  · rename_i h1 _
    cases h1
    rfl
  · rfl

/-! ### One-sided targets -/

/-- **[P4.h10.c.v5]** If all legs of the target end on the same side of the cut, the target factor [GE.E11] is `0`:
by H3 the plus momentum leaving `T` on the left is positive and equals the one entering on the right. -/
theorem targetFactor_eq_zero_of_side (t : Term Γ) (hT : t.kin.T.CollinearScaling) (σ : Assign Γ) (ℓ : FullLoop Γ)
    (vT : Fin Γ.g.nV) (s : Bool) (hs : ∀ h, Γ.g.vtx h = vT → Γ.side (Γ.g.vtx (Γ.g.pair h)) = s) :
    targetFactor t σ ℓ vT = 0 := by
  unfold targetFactor
  refine mul_eq_zero_of_right _ ?_
  unfold targetFactorOn
  dsimp only
  by_contra hne
  have h1 := (hT.support _ _ _ _ hne).1
  have h2 := (hT.conservation _ _ _ _ hne).1
  have hside : ∀ j : Fin ((targetFactorEdges t vT).map fun h =>
      (Γ.g.field h, Γ.side (Γ.g.vtx (Γ.g.pair h)))).length,
      (((targetFactorEdges t vT).map fun h => (Γ.g.field h, Γ.side (Γ.g.vtx (Γ.g.pair h)))).get j).2 = s := by
    intro j
    obtain ⟨h, hh, he⟩ := List.mem_map.1 (List.get_mem _ j)
    rw [← he]
    exact hs h (by simpa [hList] using (mem_targetFactorEdges t vT h).1 hh)
  cases s
  · rw [Finset.sum_eq_zero (fun j hj => absurd (Finset.mem_filter.1 hj).2 (by rw [hside j]; simp)), zero_div] at h1
    exact lt_irrefl _ h1
  · rw [h2, Finset.sum_eq_zero (fun j hj => absurd (Finset.mem_filter.1 hj).2 (by rw [hside j]; simp)), zero_div] at h1
    exact lt_irrefl _ h1

/-- **[P4.h10.c.v6]** A PDF graph whose target legs all end on the same side of the cut has value `0`, at every
order. -/
theorem pdfGraphValue_eq_zero_of_side {th : QCDTheory} (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf)
    (hT : T.CollinearScaling) (a : Parton th.nf) (Γ : CutGraph th.nf) (ξ μ : ℝ) (s : Bool)
    (hs : ∀ h, Γ.g.kind (Γ.g.vtx h) = .target → Γ.side (Γ.g.vtx (Γ.g.pair h)) = s) (ε : ℂ) :
    pdfGraphValue th radialDimReg ct T a Γ ξ μ ε = 0 := by
  refine pdfGraphValue_eq_zero_of_pre ct T _ Γ ξ μ (fun R r H η d => ?_) ε
  unfold pdfPreIntegrandD
  split
  · rename_i vT _ hvT
    have hk : Γ.g.kind vT = .target := by simpa using List.find?_some hvT
    split
    · dsimp only
      refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun σ _ => ?_)
      rw [targetFactor_eq_zero_of_side ((Term.base (pdfKin th ct T a ξ μ) R).withRes r) hT σ H.loops vT s
        (fun h hh => hs h (by rw [hh]; exact hk)), mul_zero, zero_mul]
    · rfl
  · rfl

/-! ### A gluon between two Wilson-line vertices -/

/-- **[P4.h10.c.v7]** Flat lines with zero coefficients have the zero matrix. -/
theorem flatMatD_eq_zero (H : HardSplit Γ) (d : ℂ) (ts : List (Chain.FTerm (Fin 4 → ℂ))) (h : ∀ x ∈ ts, x.1 = 0) :
    flatMatD H d ts = 0 := by
  have hf : ts.filter (fun t => decide (t.1 ≠ 0)) = [] := List.filter_eq_nil_iff.2 fun x hx => by simp [h x hx]
  unfold flatMatD
  simp only [hf]
  cases H.extra <;> simp [Chain.uncrossSplitEps, Chain.uncrossSplit, Chain.toWord, Chain.eval_wsum]

/-- **[P4.h10.c.v8]** In Feynman gauge a gluon line without mark has equal Lorentz labels at its ends, up to terms
with coefficient `0`. -/
theorem gluonTermsD_label (t : Term Γ) (hξ : t.kin.gaugeParam = 1) (hg : ∀ h, t.gnum h = .feynman) (H : HardSplit Γ)
    (η : ℝ) (h : Fin Γ.g.nH) : ∀ x ∈ gluonTermsD t H η h, x.1 = 0 ∨ (x.2.1 = .label ∧ x.2.2 = .label) := by
  intro x hx
  unfold gluonTermsD at hx
  simp only [hg, hξ] at hx
  split_ifs at hx
  · simp only [List.mem_singleton] at hx
    subst hx; exact .inr ⟨rfl, rfl⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact .inr ⟨rfl, rfl⟩
    · left; simp

/-- **[P4.h10.c.v9]** The PDF line [GE.E32e] has zero coefficients if the gluon `g` of the `eikonalG` vertex `x` ends
at another `eikonalG` vertex: the vertex [GE.E32b] is `n·n = 0`. -/
theorem pdfLineD_coeff (t : Term Γ) (H : HardSplit Γ) (η : ℝ) (hs₁ hs₂ : List (Fin Γ.g.nH)) (s : ℂ)
    {x : Fin Γ.g.nV} {g : Fin Γ.g.nH} (hx : Γ.g.kind x = .eikonalG) (hg : findField Γ x .gluon 0 = some g)
    (hy : Γ.g.kind (Γ.g.vtx (Γ.g.pair g)) = .eikonalG) (ch : List (Fin Γ.g.nH × (ℂ × GEnd × GEnd)))
    (hch : ∀ e ∈ ch, (e.1 = g ∨ Γ.g.pair e.1 = g) → e.2.1 = 0 ∨ (e.2.2.1 = .label ∧ e.2.2.2 = .label)) :
    ∀ z ∈ pdfLineD t H η hs₁ hs₂ s ch, z.1 = 0 := by
  have h0 : (ch.map fun e => e.2.1).prod *
      (((List.finRange Γ.g.nV).filter fun v => Γ.g.kind v == .eikonalG).map (eikVertexD ch)).prod = 0 := by
    have hmem : x ∈ (List.finRange Γ.g.nV).filter fun v => Γ.g.kind v == .eikonalG := by simp [hx]
    by_cases hz : ∃ e ∈ ch, (e.1 = g ∨ Γ.g.pair e.1 = g) ∧ e.2.1 = 0
    · obtain ⟨e, he, -, hz⟩ := hz
      exact mul_eq_zero_of_left (List.prod_eq_zero (List.mem_map.2 ⟨e, he, hz⟩)) _
    · refine mul_eq_zero_of_right _ (List.prod_eq_zero (List.mem_map.2 ⟨x, hmem, ?_⟩))
      unfold eikVertexD
      rw [hg]
      dsimp only
      split
      · rfl
      · rename_i r c e1 e2 hf
        have hm := List.mem_of_find?_eq_some hf
        have hp : r = g ∨ Γ.g.pair r = g := by simpa using List.find?_some hf
        obtain ⟨h1, h2⟩ := (hch _ hm hp).resolve_left fun h => hz ⟨_, hm, hp, h⟩
        dsimp only at h1 h2
        subst h1 h2
        simp [hy]
  intro z hz
  unfold pdfLineD at hz
  rw [h0] at hz
  obtain ⟨w, -, rfl⟩ := List.mem_map.1 hz
  simp

/-- **[P4.h10.c.v10]** In Feynman gauge a PDF graph with a gluon between two `eikonalG` vertices has value `0`, at
every order. -/
theorem pdfGraphValue_eq_zero_of_eikonal_gluon {th : QCDTheory} (hξ : th.gaugeParam = 1) (ct : CounterTerms th.nf)
    (T : TargetSubgraph th.nf) (a : Parton th.nf) (Γ : CutGraph th.nf) (ξ μ : ℝ) {x : Fin Γ.g.nV} {g : Fin Γ.g.nH}
    (hx : Γ.g.kind x = .eikonalG) (hgx : Γ.g.vtx g = x) (hgf : Γ.g.field g = .gluon)
    (hgu : ∀ h, Γ.g.vtx h = x → Γ.g.field h = .gluon → h = g)
    (hy : Γ.g.kind (Γ.g.vtx (Γ.g.pair g)) = .eikonalG) (ε : ℂ) :
    pdfGraphValue th radialDimReg ct T a Γ ξ μ ε = 0 := by
  have hg : findField Γ x .gluon 0 = some g := by
    cases hf : findField Γ x .gluon 0 with
    | some g' =>
      obtain ⟨h1, h2⟩ := findField_spec' _ _ _ hf
      rw [hgu g' h1 h2]
    | none =>
      exfalso
      unfold findField at hf
      rw [List.getElem?_eq_none_iff] at hf
      have : g ∈ (hList Γ x).filter fun h => Γ.g.field h = .gluon := by simp [hList, hgx, hgf]
      rw [List.length_eq_zero_iff.1 (Nat.le_zero.1 hf)] at this
      cases this
  refine pdfGraphValue_eq_zero_of_pre ct T _ Γ ξ μ (fun R r H η d => ?_) ε
  have hsec : ∀ (t : Term Γ), t.kin.gaugeParam = 1 → (∀ h, t.gnum h = .feynman) → ∀ (l : List (Fin Γ.g.nH)),
      ∀ ch ∈ (l.map fun h => (gluonTermsD t H η h).map fun x => (h, x)).sections, ∀ e ∈ ch,
        e.2.1 = 0 ∨ (e.2.2.1 = .label ∧ e.2.2.2 = .label) := by
    intro t h1 h2 l
    induction l with
    | nil => intro ch hch e he; simp at hch; subst hch; cases he
    | cons b l ih =>
      intro ch hch e he
      simp only [List.map_cons, List.sections, List.mem_flatMap, List.mem_map] at hch
      obtain ⟨ch', hch', z, ⟨y, hy', rfl⟩, rfl⟩ := hch
      rcases List.mem_cons.1 he with rfl | he
      · exact gluonTermsD_label t h1 h2 H η b y hy'
      · exact ih ch' hch' e he
  unfold pdfPreIntegrandD
  split
  · split
    · dsimp only
      refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun σ _ => ?_)
      refine mul_eq_zero_of_right _ ?_
      split_ifs
      · rw [pdfTargetMatD, flatMatD_eq_zero]
        · rfl
        intro z hz
        obtain ⟨ch, hch, hz⟩ := List.mem_flatMap.1 hz
        refine pdfLineD_coeff _ H η _ _ _ hx hg hy _ (fun e he hge => ?_) z hz
        rcases List.mem_append.1 he with he | he
        · exact hsec _ hξ (fun _ => rfl) _ ch hch e he
        · exfalso
          obtain ⟨b, hb, rfl⟩ := List.mem_map.1 he
          have hb' := (List.mem_filter.1 hb).2
          simp only [tgtGluonEntry] at hge
          rcases hge with rfl | hge
          · simp [hgx, hx, hy] at hb'
          · have : b = Γ.g.pair g := by rw [← hge, Γ.g.pair_invol]
            subst this
            simp [Γ.g.pair_invol, hgx, hx, hy] at hb'
      · rw [pdfMatD, flatMatD_eq_zero]
        · rfl
        intro z hz
        obtain ⟨ch, hch, hz⟩ := List.mem_flatMap.1 hz
        exact pdfLineD_coeff _ H η _ _ _ hx hg hy _ (fun e he _ => hsec _ hξ (fun _ => rfl) _ ch hch e he) z hz
    · rfl
  · rfl

/-! ### An operator with two cut lines -/

/-- **[P4.h10.c.v11]** A pinned loop has its plus value almost everywhere in the loop measure [GE.E31a]. -/
theorem ae_pinMeasure {ι : Type*} [Fintype ι] (pin : ι → Option ℝ) {i : ι} {x : ℝ} (h : pin i = some x) :
    ∀ᵐ ℓ ∂pinMeasure pin, (ℓ i).1 = x := by
  have hs : ∀ i, SigmaFinite (match pin i with
      | some x => (Measure.dirac x).prod (volume : Measure (EuclideanSpace ℝ (Fin 2)))
      | none => (volume : Measure LF.Momentum)) := by
    intro i; split <;> infer_instance
  have h1 : ∀ᵐ p ∂(match pin i with
      | some x => (Measure.dirac x).prod (volume : Measure (EuclideanSpace ℝ (Fin 2)))
      | none => (volume : Measure LF.Momentum)), p.1 = x := by
    rw [h]
    refine Measure.quasiMeasurePreserving_fst.ae (p := fun y => y = x) ?_
    rw [ae_dirac_eq]
    exact rfl
  exact (Measure.tendsto_eval_ae_ae (μ := fun i => match pin i with
      | some x => (Measure.dirac x).prod (volume : Measure (EuclideanSpace ℝ (Fin 2)))
      | none => (volume : Measure LF.Momentum)) (i := i)).eventually h1

/-- **[P4.h10.c.v12]** The radial functional of the zero integrand. -/
theorem radial_zero (s : ℂ) : radialDimReg.integral s 2 (fun _ _ => (0 : ℂ)) = 0 := by
  change DR.splitDR 2 (fun _ _ => 0) s = 0
  exact congrFun (DR.eq_of_meromorphicNFOn_of_codiscrete (DR.meromorphicNFOn_splitDR 2 (fun _ _ => 0))
    (analyticOnNhd_const (v := (0 : ℂ))).meromorphicNFOn (DR.splitDR_const 2 0).2) s

/-- **[P4.h10.c.v13]** The endpoint functional of the zero integrand. -/
theorem endpoint_zero (L : ℝ) (e : ℂ) : DR.endpointDR (fun _ _ => 0) L e = 0 := by
  unfold DR.endpointDR DR.endpointRegAny
  by_cases hd : Nonempty (DR.EndpointData (fun _ => 0) L)
  · rw [dite_eq_left hd, DR.endpointReg_eq_integral hd.some
      (by have := hd.some.L_pos; constructor <;> linarith) (by simp)]
    simp
  · rw [dite_eq_right hd]

/-- **[P4.h10.c.v14]** A PDF graph with one cut Wilson line `c` has value `0` if its integrand [GE.E29] vanishes
where the loop of `c` has its pinned plus momentum [GE.E31]. -/
theorem pdfGraphValue_eq_zero_of_pinned {th : QCDTheory} (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf)
    {a : Parton th.nf} {Γ : CutGraph th.nf} (hP : Γ.IsPDF a) (ξ μ : ℝ) {c : Fin Γ.g.nH} (hc : Γ.IsCutEikonal c)
    (hl : Γ.side (Γ.g.vtx c) = true) (hu : ∀ e, Γ.IsCutEikonal e → e = c ∨ e = Γ.g.pair c)
    (h : ∀ (R : MomentumRouting Γ) i, R.coord i = c → (∀ e, R.qCoeff e = 0) → ∀ hard dir lsq ℓ η ε,
      (ℓ i).1 = ξ * T.Pplus → termEvalDAt (Term.base (pdfKin th ct T a ξ μ) R) hard dir lsq ℓ η ε = 0) (ε : ℂ) :
    pdfGraphValue th radialDimReg ct T a Γ ξ μ ε = 0 := by
  obtain ⟨R, hR, ⟨i, hi⟩, hq⟩ := routing_pdf_cutWilson hP c ((Canon.cutWilson_iff Γ c).2 hc) hl
  have hR' : routing Γ = some R := hR
  have h' := h R i hi hq
  unfold pdfGraphValue pdfExpr
  rw [hR']
  dsimp only
  split_ifs
  · simp
  simp only [evalD, Finsupp.linearCombination_single, one_smul]
  rw [termEvalD_of_pdfCt_none _ _ rfl]
  change termEvalDBare radialDimReg (Term.base (pdfKin th ct T a ξ μ) R) ε = 0
  have hk : (Term.base (pdfKin th ct T a ξ μ) R).kin.pdf = some (a, ξ) := rfl
  have hhp : (Term.base (pdfKin th ct T a ξ μ) R).hardPlus = none := rfl
  have hr : (Term.base (pdfKin th ct T a ξ μ) R).route = R := rfl
  have hTT : (Term.base (pdfKin th ct T a ξ μ) R).kin.T = T := rfl
  generalize Term.base (pdfKin th ct T a ξ μ) R = t at *
  subst hr
  have hpin : pinPlus t i = some (ξ * T.Pplus) := by
    have he : eikCoord t.route i = true := by
      unfold eikCoord; rw [hi]; exact (Canon.cutWilson_iff Γ c).2 hc
    unfold pinPlus
    rw [hk]
    dsimp only
    rw [if_pos he, hi, hq, if_pos hl, hTT]
    simp
  unfold termEvalDBare
  split_ifs
  · simp [struckValueD, hk]
  · cases hs : hardShape t.route with
    | other => simp
    | tree =>
      have hz : ∀ η : ℝ, ∫ ℓ : LoopMomenta Γ, termEvalDAt t false 0 0 ℓ η ε ∂pinMeasure (pinPlus t) = 0 := fun η =>
        integral_eq_zero_of_ae ((ae_pinMeasure _ hpin).mono fun ℓ hℓ => h' _ _ _ ℓ η ε hℓ)
      simp only [hz]
      rw [(tendsto_const_nhds (x := (0 : ℂ))).limUnder_eq, mul_zero]
    | one j d =>
      have hz : ∀ (η : ℝ) (e : ℂ), ∫ b : {k // k ≠ j} → LF.Momentum, hardValueOne radialDimReg t j d b η e
          ∂pinMeasure (fun k : {k // k ≠ j} => pinPlus t k.1) = 0 := by
        intro η e
        by_cases hij : i = j
        · subst hij
          have : ∀ b : {k // k ≠ i} → LF.Momentum, hardValueOne radialDimReg t i d b η e = 0 := by
            intro b
            unfold hardValueOne
            rw [hpin]
            dsimp only
            have : (fun (v : EuclideanSpace ℝ (Fin 2)) (ρ : ℝ) =>
                termEvalDAt t true d (-ρ ^ 2) (withHardDir i d b (ξ * T.Pplus) v) η e) = fun _ _ => 0 := by
              funext v ρ
              exact h' _ _ _ _ _ _ (by simp [withHardDir])
            rw [this, radial_zero]
          simp [this]
        · have hnone : pinPlus t j = none := by
            unfold pinPlus
            rw [hk]
            dsimp only
            refine if_neg fun he => ?_
            have hj := hu _ ((Canon.cutWilson_iff Γ (t.route.coord j)).1 he)
            have e1 := congrFun (t.route.coord_loop j) j
            have e2 := congrFun (t.route.coord_loop i) j
            rw [hi] at e2
            rw [Pi.single_eq_same] at e1
            rw [Pi.single_eq_of_ne (Ne.symm hij)] at e2
            rcases hj with hj | hj
            · rw [hj, e2] at e1; exact zero_ne_one e1
            · rw [hj, t.route.pair_loop, Pi.neg_apply, e2] at e1; simp at e1
          refine integral_eq_zero_of_ae ((ae_pinMeasure (fun k : {k // k ≠ j} => pinPlus t k.1)
            (i := ⟨i, hij⟩) hpin).mono fun b hb => ?_)
          change hardValueOne radialDimReg t j d b η e = 0
          rw [hardValueOne_of_none _ t j d b η e hnone hhp]
          have hp (e' : ℂ) (lp : ℝ) : hardPlusIntegrand radialDimReg t j d b η e' lp = 0 := by
            have hz : (fun v ρ => hardIntegrand t j d b η e' lp v ρ) = fun _ _ => 0 := by
              funext v ρ
              exact h' _ _ _ _ _ _ (by simpa [withHard, hij] using hb)
            rw [hardPlusIntegrand, hz, radial_zero]
          unfold hardValue
          apply List.sum_eq_zero
          intro z hz
          obtain ⟨ab, -, rfl⟩ := List.mem_map.mp hz
          simp only [hp, endpoint_zero]
      simp only [hz, DR.limCont_zero, mul_zero]

/-- **[P4.h10.c.v15]** If a cut line has a plus momentum `≤ 0` from left to right, [GE.E29] is `0`. -/
theorem termEvalDAt_eq_zero_of_cut (t : Term Γ) (hp : t.hardPlus = none) {e : Fin Γ.g.nH} (hc : Canon.isCut Γ e = true)
    (hs : Γ.side (Γ.g.vtx e) = true) (hf : Γ.g.field e ≠ .eikonal) (hard : Bool) (dir : Fin Γ.g.loops → ℤ) (lsq : ℝ)
    (ℓ : LoopMomenta Γ) (η : ℝ) (ε : ℂ) (h : (lineMomentum t.route t.kin.q e (fullOf ℓ 0)).plus ≤ 0) :
    termEvalDAt t hard dir lsq ℓ η ε = 0 := by
  have hn : hardCutOf t = none := by unfold hardCutOf; rw [hp]; rfl
  have hm : e ∈ cutReps (Γ := Γ) := by simp [cutReps, hc, hs, hf]
  obtain ⟨i, hi⟩ := List.get_of_mem hm
  have hj : cutJac t ℓ = 0 := by
    unfold cutJac
    refine mul_eq_zero_of_left (Finset.prod_eq_zero (Finset.mem_univ i) ?_) _
    rw [hn, if_neg (by simp), cutTerm_of_none t hn, hi, LF.cutFactor, if_neg (not_lt.2 h)]
  unfold termEvalDAt
  rw [hj]
  simp

/-- **[P4.h10.c.v16]** If the parton line `y` and the Wilson line `c` of the left operator are both cut, the PDF
graph has value `0` for `ξ > 0`: the Wilson line carries `ξP⁺`, so `y` carries `−ξP⁺ < 0` across the cut. -/
theorem pdfGraphValue_eq_zero_of_op_cut {th : QCDTheory} (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf)
    {a : Parton th.nf} {Γ : CutGraph th.nf} (hP : Γ.IsPDF a) {ξ : ℝ} (hξ : 0 < ξ) (μ : ℝ) {v : Fin Γ.g.nV}
    {y c : Fin Γ.g.nH} (hyv : Γ.g.vtx y = v) (hcv : Γ.g.vtx c = v) (hv : Γ.side v = true)
    (hat : ∀ z, Γ.g.vtx z = v → z = y ∨ z = c) (hy : Γ.IsCut y) (hyf : Γ.g.field y ≠ .eikonal)
    (hc : Γ.IsCutEikonal c) (hu : ∀ e, Γ.IsCutEikonal e → e = c ∨ e = Γ.g.pair c) (ε : ℂ) :
    pdfGraphValue th radialDimReg ct T a Γ ξ μ ε = 0 := by
  classical
  have hyc : y ≠ c := by rintro rfl; exact hyf hc.2
  refine pdfGraphValue_eq_zero_of_pinned ct T hP ξ μ hc (by rw [hcv]; exact hv) hu ?_ ε
  intro R i hi hq hard dir lsq ℓ η ε hℓ
  refine termEvalDAt_eq_zero_of_cut _ rfl (e := y) (by
    simpa [Canon.isCut, CutGraph.IsCut, and_assoc] using hy) (by rw [hyv]; exact hv) hyf _ _ _ _ _ _ ?_
  change (lineMomentum R _ y (fullOf ℓ 0)).plus ≤ 0
  have hset : Γ.g.halfEdgesAt v = {y, c} := by
    ext z
    simp only [FGraph.halfEdgesAt, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    exact ⟨hat z, by rintro (rfl | rfl) <;> assumption⟩
  have hl : R.loopCoeff y = -Pi.single i 1 := by
    have h := R.cons_loop v
    rw [hset, Finset.sum_pair hyc, ← hi, R.coord_loop] at h
    exact eq_neg_of_add_eq_zero_left h
  have hsum : ∑ j, ((R.loopCoeff y j : ℤ) : ℝ) * (fullOf ℓ 0 j).plus = -(ℓ i).1 := by
    rw [hl, Finset.sum_eq_single i]
    · simp [fullOf]
    · intro j _ hj; simp [Pi.single_eq_of_ne hj]
    · simp
  simp only [lineMomentum, lcAdd, zlin, lcZsmul, hq, hsum, hℓ, Int.cast_zero, zero_mul, add_zero]
  have := mul_pos hξ T.Pplus_pos
  linarith

end PdfTwo

end DISFact
