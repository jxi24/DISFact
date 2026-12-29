import DISFact.Assembly.NonVacuityClassify
import DISFact.Assembly.NonVacuityPdfZero
import DISFact.Assembly.BornCheckLimit
import DISFact.Assembly.UVCtCurrentPower

/-!
# Chapter 8: H1 and the graph remainders of the witness of [P5.V.1] at `k ≤ 1`

`NOTES/plan-nonvacuity.md`, task Z. At `k = 1` every graph has a gluon leg at the target (a parity count), so all
values are 0. At `k = 0` only the labellings of the quark handbag of flavour `f` contribute; the values are
explicit integrals and have limits at `ε = 0`, for every `Q > 0`.
-/

namespace DISFact

open Filter Topology

namespace NonVacuityZero

variable {th : QCDTheory}

/-! ### One target gluon at odd order -/

/-- **[P5.V.1.Z1.h1]** The number of gluon legs of a vertex has the parity of its power of `g_s`. -/
theorem gluon_count_parity {nf : ℕ} {G : FGraph nf} (hwf : G.WellFormed) (hop : ∀ v, G.kind v ≠ .pdfOp .gluon)
    (v : Fin G.nV) (hv : G.kind v ≠ .target) :
    ∑ h ∈ G.halfEdgesAt v, (if G.field h = .gluon then (1 : ZMod 2) else 0) = ((G.kind v).gPower : ZMod 2) := by
  have h2 : (2 : ZMod 2) = 0 := rfl
  have key : ∀ S : Multiset (FieldKind nf), (G.halfEdgesAt v).val.map G.field = S →
      ∑ h ∈ G.halfEdgesAt v, (if G.field h = .gluon then (1 : ZMod 2) else 0) =
        (S.map fun a => if a = .gluon then (1 : ZMod 2) else 0).sum := by
    rintro _ rfl
    rw [Multiset.map_map]
    rfl
  have h3 : (1 : ZMod 2) + (1 + 1) = 1 := by decide
  have h4 : (1 : ZMod 2) + (1 + (1 + 1)) = 0 := by decide
  have h5 : (1 : ZMod 2) + 1 = 0 := by decide
  cases hk : G.kind v with
  | target => exact absurd hk hv
  | pdfOp a =>
    have hs : ∃ F : FieldKind nf, F ≠ .gluon ∧ (G.halfEdgesAt v).val.map G.field = {F, .eikonal} := by
      cases a with
      | gluon => exact absurd hk (hop v)
      | quark f =>
        rcases hwf.signature v _ (by rw [hk]; rfl) with h | ⟨b, hb, h⟩
        · exact ⟨_, by simp, h⟩
        · rw [hk] at hb; cases hb; exact ⟨_, by simp [Parton.toField, FieldKind.dual], h⟩
      | antiquark f =>
        rcases hwf.signature v _ (by rw [hk]; rfl) with h | ⟨b, hb, h⟩
        · exact ⟨_, by simp, h⟩
        · rw [hk] at hb; cases hb; exact ⟨_, by simp [Parton.toField, FieldKind.dual], h⟩
    obtain ⟨F, hF, h⟩ := hs
    rw [key _ h]
    simp [VertexKind.gPower, hF]
  | _ =>
    rcases hwf.signature v _ (by rw [hk]; rfl) with h | ⟨b, hb, -⟩
    · rw [key _ h]
      simp [VertexKind.gPower, h2, h5]
    · rw [hk] at hb; cases hb

/-- **[P5.V.1.Z1.h2] A graph with an odd power of `g_s` has a gluon leg at the target.** -/
theorem exists_target_gluon {nf : ℕ} {G : FGraph nf} (hwf : G.WellFormed) (hop : ∀ v, G.kind v ≠ .pdfOp .gluon)
    (hodd : (G.gPower : ZMod 2) = 1) : ∃ h, G.kind (G.vtx h) = .target ∧ G.field h = .gluon := by
  classical
  by_contra! hn
  have h1 : ∑ h, (if G.field h = .gluon then (1 : ZMod 2) else 0) = 0 := by
    rw [← Finset.sum_filter]
    refine Finset.sum_involution (fun h _ => G.pair h) (fun h _ => by decide) (fun h _ _ => hwf.no_external h)
      (fun h hh => ?_) (fun h _ => G.pair_invol h)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hh ⊢
    rw [hwf.dual, hh]; rfl
  have h2 : ∑ h, (if G.field h = .gluon then (1 : ZMod 2) else 0) = ∑ v, ((G.kind v).gPower : ZMod 2) := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ) (g := G.vtx) fun _ _ => Finset.mem_univ _]
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases hv : G.kind v = .target
    · rw [hv]
      refine (Finset.sum_eq_zero fun h hh => ?_).trans (by simp [VertexKind.gPower])
      exact ite_eq_right (hn h (by rw [(Finset.mem_filter.1 hh).2, hv]))
    · exact gluon_count_parity hwf hop v hv
  rw [h2] at h1
  unfold FGraph.gPower at hodd
  push_cast at hodd
  rw [h1] at hodd
  exact absurd hodd (by decide)

/-- **[P5.V.1.Z2.h1]** A DIS cut graph of order one does not have the legs of the witness. -/
theorem notPair_of_order_one {nf : ℕ} {Γ : CutGraph nf} (hΓ : Γ ∈ disGraphs nf 1) (f : Fin nf) :
    Γ.IsDIS ∧ NotPair Γ f := by
  simp only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hΓ
  obtain ⟨h, hh, hg⟩ := exists_target_gluon hΓ.1.wf (fun v => hΓ.1.no_pdfOp v _) (by rw [hΓ.2]; rfl)
  exact ⟨hΓ.1, notPair_of_field hΓ.1 hh (by simp [hg])⟩

/-- **[P5.V.1.Z1.h3]** The bare PDFs of the witness at order one are 0. -/
theorem pdfBare_one_edge (ren : MSbarScheme th radialDimReg) (f : Fin th.nf) (a : Parton th.nf) (μ : ℝ) (ε : ℂ) :
    ren.pdfBare (edgeQuarkTarget th.nf f) 1 a μ ε = 0 := by
  funext ξ
  rw [ren.pdfBare_of_ne_two _ (by decide)]
  refine Finset.sum_eq_zero fun Γ hΓ => ?_
  by_cases ha : a = .gluon
  · subst ha; exact PdfTwo.pdfGraphValue_gluon_eq_zero ren.ct _ Γ ξ μ ε
  obtain ⟨hP, hg⟩ : Γ.IsPDF a ∧ Γ.g.gPower = 1 := (Set.Finite.mem_toFinset _).mp hΓ
  obtain ⟨v₀, w₀, -, hv₀, -, -, -, hall⟩ := hP.ops
  have hw₀ := hP.ops
  have hop : ∀ v, Γ.g.kind v ≠ .pdfOp .gluon := by
    obtain ⟨v₀, w₀, -, hv₀, hw₀, -, -, hall⟩ := hP.ops
    intro v hv
    rcases hall v _ hv with rfl | rfl
    · rw [hv₀] at hv; cases hv; exact ha rfl
    · rw [hw₀] at hv; cases hv; exact ha rfl
  obtain ⟨h, hh, hfg⟩ := exists_target_gluon hP.wf hop (by rw [hg]; rfl)
  obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hP.one_target
  have ht (w : Fin Γ.g.nV) (hw : Γ.g.kind w = .target) : w = u := by
    have : w ∈ Γ.verticesOfKind .target := by simpa [CutGraph.verticesOfKind] using hw
    rw [hu] at this; simpa using this
  refine NonVacuityPdf.pdfGraphValue_eq_zero_of_leg ren.ct _ a Γ ξ μ _ (NonVacuityPdf.edge_legs th.nf f)
    (fun v hv => ⟨h, (ht _ hh).trans (ht _ hv).symm, by simp [hfg]⟩) ε

/-- **[P5.V.1.Z1] `pdf_finite` of [H1.fin] at `k ≤ 1`** for every valid scheme and the witness: every parton, every `ξ`,
all scales. The regulated PDF does not depend on `ε`. -/
theorem pdf_finite_le_one (ren : MSbarScheme th radialDimReg) (hren : ren.Valid) (f : Fin th.nf) {k : ℕ} (hk : k ≤ 1)
    (a : Parton th.nf) (μf μr ξ : ℝ) :
    ∃ L, Tendsto (fun ε => ren.pdfRenEps (edgeQuarkTarget th.nf f) k a μf μr ε ξ) (𝓝[≠] 0) (𝓝 L) := by
  classical
  have h (ε : ℂ) : ren.pdfRenEps (edgeQuarkTarget th.nf f) k a μf μr ε ξ =
      ren.pdfBare (edgeQuarkTarget th.nf f) k a μr ε ξ := by
    rw [ren.pdfRenEps_of_lt_two _ (by omega), Finset.sum_eq_single a]
    · simp [hren.Z_zero, conv_deltaOne]
    · intro b _ hb
      simp [hren.Z_zero, Ne.symm hb, conv_zero]
    · simp
  simp only [h]
  interval_cases k
  · cases a with
    | gluon => exact ⟨0, by simp [MSbarScheme.pdfBare_zero_gluon]⟩
    | quark g => exact ⟨_, by simpa only [(CtGraphs.pdfBare_zero_eq_collins ren _ g μr ξ _).1] using tendsto_const_nhds⟩
    | antiquark g =>
      exact ⟨_, by simpa only [(CtGraphs.pdfBare_zero_eq_collins ren _ g μr ξ _).2] using tendsto_const_nhds⟩
  · exact ⟨0, by simp [pdfBare_one_edge ren f a μr]⟩

/-- **[P5.V.1.Z2.h2]** The DIS sum of the witness at order one is 0. -/
theorem disSum_one_edge (ren : MSbarScheme th radialDimReg) (f : Fin th.nf) (i : StructFn) (x Q μr : ℝ) (ε : ℂ) :
    ren.disSum (edgeQuarkTarget th.nf f) 1 i x Q μr ε = 0 :=
  Finset.sum_eq_zero fun _ hΓ => disGraphValue_eq_zero_of_notPair ren.ct (edge_onlyPair th.nf f)
    (notPair_of_order_one hΓ f).1 (notPair_of_order_one hΓ f).2 i x Q μr ε

/-- **[P5.V.1.Z3.h1]** The remainder of every cut graph of order one is 0. -/
theorem remainder_one_edge (ct : CounterTerms th.nf) (f : Fin th.nf) {G : FGraph th.nf} {s : Fin G.nV → Bool}
    (hs : s ∈ cutsOf th.nf 1 G) (i : StructFn) (x Q μr : ℝ) (ε : ℂ) :
    remainderValueDExt radialDimReg th ct (edgeQuarkTarget th.nf f) ⟨G, s⟩ i x Q μr ε = 0 := by
  have hΓ : (⟨G, s⟩ : CutGraph th.nf) ∈ disGraphs th.nf 1 := by
    classical
    simpa only [cutsOf, Finset.mem_filter, Finset.mem_univ, true_and] using hs
  exact remainder_eq_zero_of_notPair ct (edge_onlyPair th.nf f) (notPair_of_order_one hΓ f).1
    (notPair_of_order_one hΓ f).2 i x Q μr ε

/-! ### Order zero -/

open CtGraphs _root_.DISFact.GE

/-- **[P5.V.1.Z2.h3]** An order-zero DIS cut graph is a labelling of the quark handbag of flavour `f`, or it does not have
the legs of the witness (antiquark flow, other flavours, two currents on different quark lines). -/
theorem order_zero_cases {nf : ℕ} {Γ : CutGraph nf} (hΓ : Γ ∈ disGraphs nf 0) (f : Fin nf) :
    Γ.IsDIS ∧ (Γ ∈ labellings (handbag f) ∨ NotPair Γ f) := by
  classical
  have hD : Γ.IsDIS := by
    have := hΓ
    simp only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at this
    exact this.1
  refine ⟨hD, ?_⟩
  have key {Γ₀ : CutGraph nf} (h : Γ ∈ labellings Γ₀) (h0 : Fin Γ₀.g.nH) (ht : Γ₀.g.kind (Γ₀.g.vtx h0) = .target)
      (hf : (Γ₀.g.field h0, Γ₀.side (Γ₀.g.vtx (Γ₀.g.pair h0))) ∉ pairLegs f) : NotPair Γ f := by
    obtain ⟨⟨σV, σH⟩, -, rfl⟩ := Finset.mem_image.mp h
    refine notPair_of_field hD (h := σH h0) ?_ ?_
    · simpa [CutGraph.relabel] using ht
    · simpa [CutGraph.relabel] using hf
  rcases mem_disGraphs_zero hΓ with ⟨g, h | h⟩ | ⟨g, g', h⟩
  · by_cases hg : g = f
    · exact Or.inl (hg ▸ h)
    · exact Or.inr (key h 0 rfl (by simp [hg]))
  · exact Or.inr (key h 0 rfl (by simp [FieldKind.dual]))
  · exact Or.inr (key h 1 rfl (by simp))

/-- **[P5.V.1.Z2.h3a]** A graph is one of its labellings. -/
theorem self_mem_labellings {nf : ℕ} (Γ : CutGraph nf) : Γ ∈ labellings Γ := by
  classical
  exact Finset.mem_image.2 ⟨(Equiv.refl _, Equiv.refl _), Finset.mem_univ _, rfl⟩

/-- **[P5.V.1.Z3.h2a]** The target set of a labelling is the image of the target. -/
theorem targetFinset_relabel {nf : ℕ} {Γ : CutGraph nf} (σV : Equiv.Perm (Fin Γ.g.nV)) (σH : Equiv.Perm (Fin Γ.g.nH))
    (v₀ : Fin Γ.g.nV) (ht : ∀ v, Γ.g.kind v = .target ↔ v = v₀) :
    (Finset.univ.filter fun v => (Γ.relabel σV σH).g.kind v = .target) =
      ({v₀} : Finset (Fin Γ.g.nV)).map σV.toEmbedding := by
  classical
  ext v
  obtain ⟨v, rfl⟩ := σV.surjective v
  have hkind : (Γ.relabel σV σH).g.kind (σV v) = Γ.g.kind v := by simp [CutGraph.relabel]
  constructor
  · intro hv
    exact Finset.mem_map.mpr ⟨v, Finset.mem_singleton.mpr ((ht v).mp (hkind.symm.trans (Finset.mem_filter.mp hv).2)), rfl⟩
  · intro hv
    obtain ⟨a, ha, he⟩ := Finset.mem_map.mp hv
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkind.trans
      ((ht v).mpr ((σV.injective he).symm.trans (Finset.mem_singleton.mp ha)))⟩

/-- **[P5.V.1.Z2.d1]** Exact value of the quark handbag. -/
noncomputable def exactBorn (ct : CounterTerms th.nf) (f : Fin th.nf) (i : StructFn) (x Q μr : ℝ) (ε : ℂ) : ℂ :=
  evalD radialDimReg (disExpr th ct (edgeQuarkTarget th.nf f) (handbag f) i x Q μr) ε

/-- **[P5.V.1.Z2.h4]** The antiquark handbag does not have the legs of the witness. -/
theorem notPair_antiHandbagB {nf : ℕ} (f : Fin nf) : (antiHandbagB f).IsDIS ∧ NotPair (antiHandbagB f) f := by
  have hm : antiHandbagB f ∈ disGraphs nf 0 := bornLabellings_subset (.antiquark f) (self_mem_labellings _)
  simp only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hm
  exact ⟨hm.1, notPair_of_field hm.1 (h := (0 : Fin 6)) rfl (by simp [FieldKind.dual])⟩

/-- **[P5.V.1.Z2.h5]** The exact Born value of both flows is the one of the quark handbag. -/
theorem bornSum_edge (ct : CounterTerms th.nf) (f : Fin th.nf) (i : StructFn) (x Q μr : ℝ) (ε : ℂ) :
    bornSum radialDimReg ct (edgeQuarkTarget th.nf f) f i x Q μr ε = exactBorn ct f i x Q μr ε := by
  have h := disGraphValue_eq_zero_of_notPair ct (edge_onlyPair th.nf f) (notPair_antiHandbagB f).1
    (notPair_antiHandbagB f).2 i x Q μr ε
  unfold disGraphValue at h
  rw [bornSum, h, add_zero, exactBorn]

/-- **[P5.V.1.Z2.h6]** The DIS sum of the witness at order zero: `3!·6!` times the quark handbag. -/
theorem disSum_zero_edge (ren : MSbarScheme th radialDimReg) (f : Fin th.nf) (i : StructFn) (x Q μr : ℝ) (ε : ℂ) :
    ren.disSum (edgeQuarkTarget th.nf f) 0 i x Q μr ε =
      ((Nat.factorial 3 : ℂ) * (Nat.factorial 6 : ℂ)) *
        bornSum radialDimReg ren.ct (edgeQuarkTarget th.nf f) f i x Q μr ε := by
  classical
  rw [bornSum_edge, exactBorn]
  have hsub : labellings (handbag f) ⊆ disGraphs th.nf 0 := bornLabellings_subset (.quark f)
  have h1 := eq_and_sum_labellings_of_relabel (Γ₀ := handbag f)
    (fun Γ => evalD radialDimReg (disExpr th ren.ct (edgeQuarkTarget th.nf f) Γ i x Q μr) ε)
    fun σV σH => evalD_disExpr_handbag_relabel radialDimReg ren.ct (edgeQuarkTarget th.nf f) f σV σH i x Q μr ε
  have h2 := h1.2
  rw [(card_bornHandbagLabellings f).1, nsmul_eq_mul, Nat.cast_mul] at h2
  rw [← h2]
  refine (Finset.sum_subset hsub fun Γ hΓ hn => ?_).symm
  obtain ⟨hD, h⟩ := order_zero_cases hΓ f
  exact disGraphValue_eq_zero_of_notPair ren.ct (edge_onlyPair th.nf f) hD (h.resolve_left hn) i x Q μr ε

/-- **[P5.V.1.Z2.h7]** Continuity of [R.15a.3.p2.v127a] at 0. -/
theorem tendsto_epsSlope : Tendsto epsSlope (𝓝[≠] 0) (𝓝 0) := by
  have h := hasDerivAt_epsSlope.continuousAt.tendsto
  rw [show epsSlope 0 = 0 by norm_num [epsSlope]] at h
  exact h.mono_left nhdsWithin_le_nhds

/-- **[P5.V.1.Z2.h8]** Near `ε = 0` one has `ε ≠ 1`. -/
theorem eventually_ne_one : ∀ᶠ ε in 𝓝[≠] (0 : ℂ), ε ≠ 1 :=
  nhdsWithin_le_nhds (isOpen_ne.mem_nhds zero_ne_one)

/-- **[P5.V.1.Z2.h9]** The DIS sum of the witness at order zero tends to its value at `ε = 0`, for every `Q > 0`. -/
theorem tendsto_disSum_zero_edge (ren : MSbarScheme th radialDimReg) (f : Fin th.nf) (i : StructFn) {x Q : ℝ}
    (hx : 0 < x) (hQ : 0 < Q) (μr : ℝ) :
    Tendsto (ren.disSum (edgeQuarkTarget th.nf f) 0 i x Q μr) (𝓝[≠] 0)
      (𝓝 (ren.disSum (edgeQuarkTarget th.nf f) 0 i x Q μr 0)) := by
  have hT := edgeQuarkTarget_collinearScaling th.nf f
  rw [show ren.disSum (edgeQuarkTarget th.nf f) 0 i x Q μr = _ from funext (disSum_zero_edge ren f i x Q μr)]
  refine Tendsto.const_mul _ ?_
  have h := ((tendsto_epsSlope.mul_const (slopeWeight i (f2Ratio (disKin th ren.ct (edgeQuarkTarget th.nf f) .F1 x Q μr)))).mul_const
    (bornRest radialDimReg ren.ct (edgeQuarkTarget th.nf f) f x Q μr)).const_add
      (bornSum radialDimReg ren.ct (edgeQuarkTarget th.nf f) f i x Q μr 0)
  rw [zero_mul, zero_mul, add_zero] at h
  exact h.congr' (eventually_ne_one.mono fun ε hε => (bornSum_eq radialDimReg ren.ct _ f i μr hT hx hQ.ne' hε).symm)

/-- **[P5.V.1.Z2] `dis_finite` of [H1.fin] at `k ≤ 1`** for every scheme and the witness: every `i`, `0 < x`, `Q > 0` and `μ_r`. -/
theorem dis_finite_le_one (ren : MSbarScheme th radialDimReg) (f : Fin th.nf) {k : ℕ} (hk : k ≤ 1) (i : StructFn)
    {x Q : ℝ} (hx : 0 < x) (hQ : 0 < Q) (μr : ℝ) :
    ∃ L, Tendsto (ren.disSum (edgeQuarkTarget th.nf f) k i x Q μr) (𝓝[≠] 0) (𝓝 L) := by
  interval_cases k
  · exact ⟨_, tendsto_disSum_zero_edge ren f i hx hQ μr⟩
  · exact ⟨0, tendsto_const_nhds.congr fun ε => (disSum_one_edge ren f i x Q μr ε).symm⟩

/-- **[P5.V.1.Z3.h2b]** The region term of the antiquark handbag is 0 for the witness. -/
theorem regionTerm_antiHandbag_edge (ct : CounterTerms th.nf) (f : Fin th.nf) (i : StructFn) (x Q μr : ℝ) (ε : ℂ) :
    evalD radialDimReg (Finsupp.linearCombination ℂ (approxTerm {0})
      (disExpr th ct (edgeQuarkTarget th.nf f) (antiHandbagB f) i x Q μr)) ε = 0 := by
  classical
  have hm : antiHandbagB f ∈ bornLabellings (.antiquark f) := self_mem_labellings _
  have hd := bornLabellings_subset _ hm
  obtain ⟨r⟩ := nonempty_region_of_mem_bornLabellings hm
  have h1 := remainderValueDExt_orderZero ct (edgeQuarkTarget th.nf f) hd r i x Q μr ε
  have hr : r.A = {0} := by
    rw [born_region_eq_target hd r]
    ext v; fin_cases v <;> simp
  have h2 := disGraphValue_eq_zero_of_notPair ct (edge_onlyPair th.nf f) (notPair_antiHandbagB f).1
    (notPair_antiHandbagB f).2 i x Q μr ε
  unfold disGraphValue at h2
  rw [remainder_eq_zero_of_notPair ct (edge_onlyPair th.nf f) (notPair_antiHandbagB f).1 (notPair_antiHandbagB f).2,
    h2, hr, zero_sub] at h1
  exact neg_eq_zero.1 h1.symm

/-- **[P5.V.1.Z3.h2c]** The remainder of a relabelled quark handbag, for every target. -/
theorem remainder_handbag_relabel (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf) (f : Fin th.nf)
    (σV : Equiv.Perm (Fin (handbag f).g.nV)) (σH : Equiv.Perm (Fin (handbag f).g.nH)) (i : StructFn) (x Q μr : ℝ) (ε : ℂ) :
    remainderValueDExt radialDimReg th ct T ((handbag f).relabel σV σH) i x Q μr ε =
      evalD radialDimReg (disExpr th ct T (handbag f) i x Q μr) ε -
        evalD radialDimReg (Finsupp.linearCombination ℂ (approxTerm {0}) (disExpr th ct T (handbag f) i x Q μr)) ε := by
  classical
  have hm : (handbag f).relabel σV σH ∈ bornLabellings (.quark f) :=
    Finset.mem_image.2 ⟨(σV, σH), Finset.mem_univ _, rfl⟩
  have hd := bornLabellings_subset _ hm
  obtain ⟨r⟩ := nonempty_region_of_mem_bornLabellings hm
  have hr : r.A = ({0} : Finset (Fin (handbag f).g.nV)).map σV.toEmbedding :=
    (born_region_eq_target hd r).trans (targetFinset_relabel σV σH _ fun v => by fin_cases v <;> simp)
  have h1 := remainderValueDExt_orderZero ct T hd r i x Q μr ε
  rw [hr, evalD_disExpr_handbag_relabel] at h1
  rw [h1, sub_right_inj]
  exact evalD_target_bornHandbag_relabel radialDimReg ct T f σV σH i x Q μr ε

/-- **[P5.V.1.Z3.h2]** The remainder of a labelling of the quark handbag. -/
theorem remainder_handbag_edge (ct : CounterTerms th.nf) (f : Fin th.nf) {Γ : CutGraph th.nf}
    (h : Γ ∈ labellings (handbag f)) (i : StructFn) (x Q μr : ℝ) (ε : ℂ) :
    remainderValueDExt radialDimReg th ct (edgeQuarkTarget th.nf f) Γ i x Q μr ε =
      bornSum radialDimReg ct (edgeQuarkTarget th.nf f) f i x Q μr ε -
        bornSumT radialDimReg ct (edgeQuarkTarget th.nf f) f i x Q μr ε := by
  classical
  obtain ⟨σ, -, rfl⟩ := Finset.mem_image.mp h
  rw [remainder_handbag_relabel, bornSum_edge, bornSumT, regionTerm_antiHandbag_edge, add_zero, exactBorn]

/-- **[P5.V.1.Z3.h3]** The cut sum of the remainder at order zero: the number of quark handbag cuts of `G` times the
subtracted Born value. -/
theorem cutSum_zero_edge (ct : CounterTerms th.nf) (f : Fin th.nf) (G : FGraph th.nf) :
    ∃ n : ℕ, ∀ (i : StructFn) (x Q μr : ℝ) (ε : ℂ), ∑ s ∈ cutsOf th.nf 0 G,
      remainderValueDExt radialDimReg th ct (edgeQuarkTarget th.nf f) ⟨G, s⟩ i x Q μr ε =
        n * (bornSum radialDimReg ct (edgeQuarkTarget th.nf f) f i x Q μr ε -
          bornSumT radialDimReg ct (edgeQuarkTarget th.nf f) f i x Q μr ε) := by
  classical
  refine ⟨((cutsOf th.nf 0 G).filter fun s => (⟨G, s⟩ : CutGraph th.nf) ∈ labellings (handbag f)).card,
    fun i x Q μr ε => ?_⟩
  rw [← nsmul_eq_mul, ← Finset.sum_const, Finset.sum_filter]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hΓ : (⟨G, s⟩ : CutGraph th.nf) ∈ disGraphs th.nf 0 := by
    simpa only [cutsOf, Finset.mem_filter, Finset.mem_univ, true_and] using hs
  obtain ⟨hD, h⟩ := order_zero_cases hΓ f
  split_ifs with hm
  · exact remainder_handbag_edge ct f hm i x Q μr ε
  · exact remainder_eq_zero_of_notPair ct (edge_onlyPair th.nf f) hD (h.resolve_left hm) i x Q μr ε

/-- **[P5.V.1.Z3.h4]** The limit of the subtracted Born value, for every `Q > 0`. -/
theorem tendsto_bornSub_edge (ct : CounterTerms th.nf) (f : Fin th.nf) (i : StructFn) {x Q : ℝ} (hx : 0 < x) (hx1 : x < 1)
    (hQ : 0 < Q) (μr : ℝ) :
    Tendsto (fun ε => bornSum radialDimReg ct (edgeQuarkTarget th.nf f) f i x Q μr ε -
        bornSumT radialDimReg ct (edgeQuarkTarget th.nf f) f i x Q μr ε) (𝓝[≠] 0)
      (𝓝 (bornSum radialDimReg ct (edgeQuarkTarget th.nf f) f i x Q μr 0 -
        bornSumT radialDimReg ct (edgeQuarkTarget th.nf f) f i x Q μr 0)) := by
  have hT := edgeQuarkTarget_collinearScaling th.nf f
  have h := (tendsto_epsSlope.mul_const (slopeWeight i (f2Ratio (disKin th ct (edgeQuarkTarget th.nf f) .F1 x Q μr)) *
    bornRest radialDimReg ct (edgeQuarkTarget th.nf f) f x Q μr)).const_add
      (bornSum radialDimReg ct (edgeQuarkTarget th.nf f) f i x Q μr 0 -
        bornSumT radialDimReg ct (edgeQuarkTarget th.nf f) f i x Q μr 0)
  rw [zero_mul, add_zero] at h
  exact h.congr' (eventually_ne_one.mono fun ε hε => (bornSub_eq ct _ hT f i hx hx1 hQ.ne' μr hε).symm)

/-- **[P5.V.1.Z3.h5]** The clause of [P5.S.d2] at `k ≤ 1` for the witness, from a power bound of the subtracted Born
value at `ε = 0`. -/
theorem graphClause_le_one_of_bound (ct : CounterTerms th.nf) (f : Fin th.nf) {k : ℕ} (hk : k ≤ 1) (i : StructFn)
    (x : Set.Ioo (0 : ℝ) 1) (μr : ℝ) (G : FGraph th.nf)
    (hO : ∃ p > (0 : ℝ), ∃ N : ℕ, (fun Q => bornSum radialDimReg ct (edgeQuarkTarget th.nf f) f i x Q μr 0 -
      bornSumT radialDimReg ct (edgeQuarkTarget th.nf f) f i x Q μr 0) =O[atTop]
        powerScale (edgeQuarkTarget th.nf f).m p N) :
    ∃ L : ℝ → ℂ, (∃ p > (0 : ℝ), ∃ N : ℕ, L =O[atTop] powerScale (edgeQuarkTarget th.nf f).m p N) ∧
      ∀ᶠ Q in atTop, Tendsto (fun ε => ∑ s ∈ cutsOf th.nf k G,
        remainderValueDExt radialDimReg th ct (edgeQuarkTarget th.nf f) ⟨G, s⟩ i x Q μr ε) (𝓝[≠] 0) (𝓝 (L Q)) := by
  interval_cases k
  · obtain ⟨n, hn⟩ := cutSum_zero_edge ct f G
    obtain ⟨p, hp, N, hO⟩ := hO
    refine ⟨_, ⟨p, hp, N, hO.const_mul_left (n : ℂ)⟩, (eventually_gt_atTop 0).mono fun Q hQ => ?_⟩
    simp only [hn]
    exact (tendsto_bornSub_edge ct f i x.2.1 x.2.2 hQ μr).const_mul _
  · refine ⟨fun _ => 0, ⟨1, one_pos, 0, Asymptotics.isBigO_zero _ _⟩, Eventually.of_forall fun Q => ?_⟩
    exact tendsto_const_nhds.congr fun ε => (Finset.sum_eq_zero fun s hs => remainder_one_edge ct f hs i x Q μr ε).symm

end NonVacuityZero

end DISFact
