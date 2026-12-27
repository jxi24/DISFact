import DISFact.Assembly.HardKernelVertexRegionClass

/-!
# [P4.h13.reg.e14.h] The vertex region terms summed over the labellings

The sum over the `5! 12!` labellings of one vertex graph is the Born weight times `F_V` times the tree PDF. The
classes left and right of the cut together give `2 e_f² F_V`, as `sum_oneCut_noCt` [P4.h13.y17] on the partonic side.
-/

namespace DISFact.HardKernelReal

open MeasureTheory Complex Set Filter Topology _root_.DISFact.GE _root_.DISFact.CtGraphs

section Classes

variable {nf : ℕ}

/-- **[P4.h13.reg.e14.h.h1]** The target set of a labelling. -/
theorem targetSet_relabel {Γ : CutGraph nf} (σV : Equiv.Perm (Fin Γ.g.nV)) (σH : Equiv.Perm (Fin Γ.g.nH))
    (v₀ : Fin Γ.g.nV) (ht : ∀ v, Γ.g.kind v = .target ↔ v = v₀) :
    (Finset.univ.filter fun v => (Γ.relabel σV σH).g.kind v = .target) =
      ({v₀} : Finset (Fin Γ.g.nV)).map σV.toEmbedding := by
  classical
  ext v
  obtain ⟨v, rfl⟩ := σV.surjective v
  have hkind := relabel_kind (Γ := Γ) (σV := σV) (σH := σH) v
  constructor
  · intro hv
    have h1 := (Finset.mem_filter.mp hv).2
    exact Finset.mem_map.mpr ⟨v, Finset.mem_singleton.mpr ((ht v).mp (hkind.symm.trans h1)), rfl⟩
  · intro hv
    obtain ⟨a, ha, he⟩ := Finset.mem_map.mp hv
    have hv₀ : v = v₀ := (σV.injective he).symm.trans (Finset.mem_singleton.mp ha)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkind.trans ((ht v).mpr hv₀)⟩

set_option maxRecDepth 16384 in
/-- **[P4.h13.reg.e14.h.h2]** The vertex graphs have `5! 12!` labellings each. -/
theorem card_labellings_vertexQ (a : Bool) (f : Fin nf) :
    (labellings (vertexLeftQ a f)).card = Nat.factorial 5 * Nat.factorial 12 ∧
      (labellings (vertexRightQ a f)).card = Nat.factorial 5 * Nat.factorial 12 := by
  constructor
  · refine card_labellings_of_rigid_legs _ (fun v => ?_) ?_
    · change Fin 5 at v
      fin_cases v
      · exact ⟨(0 : Fin 12), rfl, fun h' => by change Fin 12 at h'; cases a <;> fin_cases h' <;> simp [FieldKind.dual]⟩
      · exact ⟨(5 : Fin 12), rfl, fun h' => by change Fin 12 at h'; cases a <;> fin_cases h' <;> simp [FieldKind.dual]⟩
      · exact ⟨(10 : Fin 12), rfl, fun h' => by change Fin 12 at h'; cases a <;> fin_cases h' <;> simp [FieldKind.dual]⟩
      · exact ⟨(3 : Fin 12), rfl, fun h' => by change Fin 12 at h'; cases a <;> fin_cases h' <;> simp [FieldKind.dual]⟩
      · exact ⟨(8 : Fin 12), rfl, fun h' => by change Fin 12 at h'; cases a <;> fin_cases h' <;> simp [FieldKind.dual]⟩
    · intro b c
      change Fin 12 at b c
      cases a <;> fin_cases b <;> fin_cases c <;> simp [FieldKind.dual]
  · refine card_labellings_of_rigid_legs _ (fun v => ?_) ?_
    · change Fin 5 at v
      fin_cases v
      · exact ⟨(0 : Fin 12), rfl, fun h' => by change Fin 12 at h'; cases a <;> fin_cases h' <;> simp [FieldKind.dual]⟩
      · exact ⟨(6 : Fin 12), rfl, fun h' => by change Fin 12 at h'; cases a <;> fin_cases h' <;> simp [FieldKind.dual]⟩
      · exact ⟨(11 : Fin 12), rfl, fun h' => by change Fin 12 at h'; cases a <;> fin_cases h' <;> simp [FieldKind.dual]⟩
      · exact ⟨(2 : Fin 12), rfl, fun h' => by change Fin 12 at h'; cases a <;> fin_cases h' <;> simp [FieldKind.dual]⟩
      · exact ⟨(7 : Fin 12), rfl, fun h' => by change Fin 12 at h'; cases a <;> fin_cases h' <;> simp [FieldKind.dual]⟩
    · intro b c
      change Fin 12 at b c
      cases a <;> fin_cases b <;> fin_cases c <;> simp [FieldKind.dual]

/-- **[P4.h13.reg.e14.h.h3]** The labellings of a labelling are labellings of the first graph. -/
theorem labellings_subset_of_mem {Γ Γ₀ : CutGraph nf} (h : Γ ∈ labellings Γ₀) : labellings Γ ⊆ labellings Γ₀ := by
  obtain ⟨σV, σH, rfl⟩ := OrderTwo.exists_relabel_of_mem h
  intro Γ' h'
  obtain ⟨τV, τH, rfl⟩ := OrderTwo.exists_relabel_of_mem h'
  have hH : ∀ z, σH.symm (τH.symm (τH (σH z))) = z := fun z =>
    (congrArg σH.symm (τH.symm_apply_apply (σH z))).trans (σH.symm_apply_apply z)
  have hV : ∀ z, σV.symm (τV.symm (τV (σV z))) = z := fun z =>
    (congrArg σV.symm (τV.symm_apply_apply (σV z))).trans (σV.symm_apply_apply z)
  refine mem_labellings_of_bijective (Γ₀ := Γ₀) (fun v => τV (σV v)) (fun e => τH (σH e))
    (τV.bijective.comp σV.bijective) (τH.bijective.comp σH.bijective) ?_ ?_ ?_ ?_ ?_
  · exact fun z => congrArg (fun w => τV (σV (Γ₀.g.vtx w))) (hH z)
  · exact fun z => congrArg Γ₀.g.kind (hV z)
  · exact fun z => congrArg (fun w => τH (σH (Γ₀.g.pair w))) (hH z)
  · exact fun z => congrArg Γ₀.g.field (hH z)
  · exact fun z => congrArg Γ₀.side (hV z)

/-- **[P4.h13.reg.e14.h.h4]** The half-edge map from `vertexG`, `vertexRG` to `vertexLeft`, `vertexRight`. -/
theorem bij_vertexSkeleton :
    Function.Bijective (![0, 1, 5, 6, 10, 11, 2, 3, 4, 7, 8, 9] : Fin 12 → Fin 12) :=
  Finite.injective_iff_bijective.1 (by decide +kernel)

/-- **[P4.h13.reg.e14.h.h4]** `vertexLeft` is a labelling of `vertexG`. -/
theorem vertexLeft_eq_vertexG (f : Fin nf) : ∃ σV σH, vertexLeft f = (vertexG f).relabel σV σH := by
  exact exists_relabel_of_bijective (Γ₀ := vertexG f) (Γ := vertexLeft f) (id : Fin 5 → Fin 5)
    (![0, 1, 5, 6, 10, 11, 2, 3, 4, 7, 8, 9] : Fin 12 → Fin 12) Function.bijective_id bij_vertexSkeleton
    (fun h : Fin 12 => by fin_cases h <;> simp) (fun h : Fin 5 => by fin_cases h <;> simp)
    (fun h : Fin 12 => by fin_cases h <;> simp) (fun h : Fin 12 => by fin_cases h <;> simp)
    (fun h : Fin 5 => by fin_cases h <;> simp)

/-- **[P4.h13.reg.e14.h.h4]** `vertexRight` is a labelling of `vertexRG`. -/
theorem vertexRight_eq_vertexRG (f : Fin nf) : ∃ σV σH, vertexRight f = (vertexRG f).relabel σV σH := by
  exact exists_relabel_of_bijective (Γ₀ := vertexRG f) (Γ := vertexRight f) (id : Fin 5 → Fin 5)
    (![0, 1, 5, 6, 10, 11, 2, 3, 4, 7, 8, 9] : Fin 12 → Fin 12) Function.bijective_id bij_vertexSkeleton
    (fun h : Fin 12 => by fin_cases h <;> simp) (fun h : Fin 5 => by fin_cases h <;> simp)
    (fun h : Fin 12 => by fin_cases h <;> simp) (fun h : Fin 12 => by fin_cases h <;> simp)
    (fun h : Fin 5 => by fin_cases h <;> simp)

/-- **[P4.h13.reg.e14.h.h4]** Two classes with a common element and equal size agree. -/
theorem labellings_eq_of_relabel {Γ Γ₀ : CutGraph nf} (h : ∃ σV σH, Γ = Γ₀.relabel σV σH) {n : ℕ} (h0 : (labellings Γ₀).card = n)
    (h1 : (labellings Γ).card = n) : labellings Γ₀ = labellings Γ := by
  classical
  obtain ⟨σV, σH, rfl⟩ := h
  have h : Γ₀.relabel σV σH ∈ labellings Γ₀ := Finset.mem_image.2 ⟨(σV, σH), Finset.mem_univ _, rfl⟩
  exact (Finset.eq_of_subset_of_card_le (labellings_subset_of_mem h) (h0.trans h1.symm).le).symm

/-- **[P4.h13.reg.e14.h.h4]** The classes of [P4.h13.y16] are those of `vertexLeft` and `vertexRight`. -/
theorem labellings_vertexG_eq (f : Fin nf) :
    labellings (vertexG f) = labellings (vertexLeft f) ∧ labellings (vertexRG f) = labellings (vertexRight f) :=
  ⟨labellings_eq_of_relabel (vertexLeft_eq_vertexG f) (labellings_vertex f).1 (card_labellings_vertexQ false f).1,
    labellings_eq_of_relabel (vertexRight_eq_vertexRG f) (labellings_vertex f).2.1 (card_labellings_vertexQ false f).2⟩

/-- **[P4.h13.reg.e14.h.h6]** The only target vertex of the vertex graphs. -/
theorem vertexQ_target_iff (a : Bool) (f : Fin nf) (v : Fin 5) :
    ((vertexLeftQ a f).g.kind v = .target ↔ v = 0) ∧ ((vertexRightQ a f).g.kind v = .target ↔ v = 0) := by
  cases a <;> fin_cases v <;> simp (config := {decide := true})

/-- **[P4.h13.reg.e14.h.h7]** The target sets of the labellings of the vertex graphs. -/
theorem targetSet_vertexLeft (a : Bool) (f : Fin nf) (σV : Equiv.Perm (Fin (vertexLeftQ a f).g.nV))
    (σH : Equiv.Perm (Fin (vertexLeftQ a f).g.nH)) :
    (Finset.univ.filter fun v => ((vertexLeftQ a f).relabel σV σH).g.kind v = .target) =
      ({0} : Finset (Fin (vertexLeftQ a f).g.nV)).map σV.toEmbedding :=
  targetSet_relabel (Γ := vertexLeftQ a f) σV σH 0 fun v => (vertexQ_target_iff a f v).1

/-- **[P4.h13.reg.e14.h.h7]** The same right of the cut. -/
theorem targetSet_vertexRight (a : Bool) (f : Fin nf) (σV : Equiv.Perm (Fin (vertexRightQ a f).g.nV))
    (σH : Equiv.Perm (Fin (vertexRightQ a f).g.nH)) :
    (Finset.univ.filter fun v => ((vertexRightQ a f).relabel σV σH).g.kind v = .target) =
      ({0} : Finset (Fin (vertexRightQ a f).g.nV)).map σV.toEmbedding :=
  targetSet_relabel (Γ := vertexRightQ a f) σV σH 0 fun v => (vertexQ_target_iff a f v).2

end Classes

variable {th : QCDTheory}

/-- **[P4.h13.reg.e14.h.d1]** The dim-reg value of `T_{T} Γ`: `T_{T}` [RG.11.d8] at the target set, applied to the
DIS expression [GE.19]. -/
noncomputable def targetTermD (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf) (i : StructFn) (x Q μ : ℝ)
    (Γ : CutGraph th.nf) : ℂ → ℂ :=
  evalD radialDimReg (Finsupp.linearCombination ℂ (approxTerm (Finset.univ.filter fun v => Γ.g.kind v = .target))
    (disExpr th ct T Γ i x Q μ))

/-- **[P4.h13.reg.e14.h.h5]** A class whose labellings share one value over the labelling factor. -/
theorem sum_labellings_eventuallyEq {Γ₀ : CutGraph th.nf} {F : CutGraph th.nf → ℂ → ℂ} {V : ℂ → ℂ}
    (hc : (labellings Γ₀).card = Nat.factorial 5 * Nat.factorial 12)
    (h : ∀ σV σH, F (Γ₀.relabel σV σH) =ᶠ[𝓝[≠] 0] fun ε =>
      1 / ((Nat.factorial 5 * Nat.factorial 12 : ℕ) : ℂ) * V ε) :
    (fun ε => ∑ Γ ∈ labellings Γ₀, F Γ ε) =ᶠ[𝓝[≠] 0] V := by
  have h' : ∀ Γ ∈ labellings Γ₀, F Γ =ᶠ[𝓝[≠] 0] fun ε =>
      1 / ((Nat.factorial 5 * Nat.factorial 12 : ℕ) : ℂ) * V ε := fun Γ hΓ => by
    obtain ⟨σV, σH, rfl⟩ := OrderTwo.exists_relabel_of_mem hΓ
    exact h σV σH
  filter_upwards [(Filter.eventually_all_finset _).2 h'] with ε hε
  have hN : ((Nat.factorial 5 * Nat.factorial 12 : ℕ) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.2 (mul_ne_zero (Nat.factorial_ne_zero 5) (Nat.factorial_ne_zero 12))
  rw [Finset.sum_congr rfl hε, Finset.sum_const, hc, nsmul_eq_mul, ← mul_assoc, mul_one_div_cancel hN, one_mul]

/-- **[P4.h13.reg.e14.h] The vertex region terms summed over the labellings**, on each side of the cut and for both
flows (`a = false` quark, `a = true` antiquark). -/
theorem sum_targetTermD_vertex (hG : th.gaugeParam = 1) (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf)
    (hT : T.CollinearScaling) (i : StructFn) {x Q μ : ℝ} (hx : 0 < x) (hx1 : x < 1) (hQ : 0 < Q) (hμ : 0 < μ)
    (a : Bool) (f : Fin th.nf) :
    ((fun ε => ∑ Γ ∈ labellings (vertexLeftQ a f), targetTermD ct T i x Q μ Γ ε) =ᶠ[𝓝[≠] 0] fun ε =>
      bornWeight th f i x * PartonicV.vertexFormFactor radialDimReg μ (Q ^ 2) ε *
        collinsTreePdf T (flowDensity (!a) T f) x) ∧
    ((fun ε => ∑ Γ ∈ labellings (vertexRightQ a f), targetTermD ct T i x Q μ Γ ε) =ᶠ[𝓝[≠] 0] fun ε =>
      bornWeight th f i x * PartonicV.vertexFormFactor radialDimReg μ (Q ^ 2) ε *
        collinsTreePdf T (flowDensity (!a) T f) x) := by
  obtain ⟨c1, c2⟩ := card_labellings_vertexQ a f
  constructor
  · refine sum_labellings_eventuallyEq c1 fun σV σH => ?_
    unfold targetTermD
    rw [targetSet_vertexLeft a f σV σH]
    exact evalD_vertexLeft_relabel hG ct T hT i hx hx1 hQ hμ a f σV σH
  · refine sum_labellings_eventuallyEq c2 fun σV σH => ?_
    unfold targetTermD
    rw [targetSet_vertexRight a f σV σH]
    exact evalD_vertexRight_relabel hG ct T hT i hx hx1 hQ hμ a f σV σH

/-- **[P4.h13.reg.e14.i] The vertex region terms of a quark**, over the classes of [P4.h13.y16], with the bare
order-zero PDF: the coefficient `2 e_f² F_V` (times `x`, or `1/2` for `F₁`) is that of `sum_oneCut_noCt` [P4.h13.y17]. -/
theorem sum_targetTermD_vertex_pdfBare {D : DimReg} (ren : MSbarScheme th D) (hG : th.gaugeParam = 1)
    (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf) (hT : T.CollinearScaling) (i : StructFn) {x Q μ : ℝ}
    (hx : 0 < x) (hx1 : x < 1) (hQ : 0 < Q) (hμ : 0 < μ) (μr : ℝ) (f : Fin th.nf) :
    (fun ε => (∑ Γ ∈ labellings (vertexG f), targetTermD ct T i x Q μ Γ ε) +
        ∑ Γ ∈ labellings (vertexRG f), targetTermD ct T i x Q μ Γ ε) =ᶠ[𝓝[≠] 0] fun ε =>
      (i.weight x : ℂ) * (if i = .F1 then 1 / 2 else 1) *
        (2 * ((th.charge f : ℂ) ^ 2 * PartonicV.vertexFormFactor radialDimReg μ (Q ^ 2) ε)) *
          ren.pdfBare T 0 (.quark f) μr ε x := by
  obtain ⟨e1, e2⟩ := labellings_vertexG_eq f
  rw [e1, e2]
  obtain ⟨h1, h2⟩ := sum_targetTermD_vertex hG ct T hT i hx hx1 hQ hμ false f
  filter_upwards [h1, h2] with ε h1 h2
  refine (congrArg₂ (· + ·) h1 h2).trans ?_
  rw [(pdfBare_zero_eq_collins ren T f μr x ε).1]
  change bornWeight th f i x * _ * collinsTreePdf T (T.treeQuarkDensity f) x +
    bornWeight th f i x * _ * collinsTreePdf T (T.treeQuarkDensity f) x = _
  unfold bornWeight
  ring

end DISFact.HardKernelReal
