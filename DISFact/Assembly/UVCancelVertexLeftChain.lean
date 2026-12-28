import DISFact.Assembly.UVCancelVertexLeftRouting
import DISFact.Assembly.UVCancelRemainderSupport
import DISFact.Assembly.PartnerIdentityAnti

/-!
# [R.15a.3.p3] Chain pairing on `vertexLeft` (B62, step 5)

The region poset of `vertexLeft` is `{0, 3} < {0}` (the order [RG.8] is reverse inclusion of the
collinear sets, so the region with the larger collinear set is the smaller one and is subtracted
first, [P2.d1]). The remainder [RG.15.d1] is therefore
`(1 − T_{0})(1 − T_{0,3}) b = b − T_{0,3} b − T_{0} b + T_{0} T_{0,3} b`, `b` the term of [GE.19].
Its nested term is `T_{0}(T_{0,3} b)`: the h5k chain with `A₀ = {0, 3}`, `A₁ = {0}`
(`t₀ ∈ T_{0,3} b`, `t₁ ∈ T_{0} b`, `t₂ ∈ T_{0} t₀`). Nothing here depends on the UV coefficients.
-/

namespace DISFact

open Filter MeasureTheory Set Topology CtGraphs

variable {nf : ℕ} {th : QCDTheory}

namespace Subtraction

/-- **[R.15a.3.p3.h5zz55] Remainder on a two-element region poset** `R₁ < R₀`:
`Γ − ∑ C = Γ − T_{R₁} Γ − T_{R₀} Γ + T_{R₀}(T_{R₁} Γ)` ([P2.d3], the smaller region first). -/
theorem remainder_eq_of_two {ι M : Type*} [PartialOrder ι] [Fintype ι] [AddCommGroup M]
    (T : ι → M →+ M) (Γ : M) {R₀ R₁ : ι} (h : R₁ < R₀) (hall : ∀ R, R = R₀ ∨ R = R₁) :
    remainder T Γ = Γ - T R₁ Γ - T R₀ Γ + T R₀ (T R₁ Γ) := by
  classical
  have hne : R₀ ≠ R₁ := ne_of_gt h
  have huniv : (Finset.univ : Finset ι) = {R₀, R₁} := by
    ext R
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact hall R
  have hb1 : beforeRegion T Γ R₁ = Γ := by
    rw [beforeRegion, Finset.sum_filter, huniv, Finset.sum_pair hne, ite_eq_right (lt_asymm h),
      ite_eq_right (lt_irrefl _), add_zero, sub_zero]
  have hb0 : beforeRegion T Γ R₀ = Γ - T R₁ Γ := by
    rw [beforeRegion, Finset.sum_filter, huniv, Finset.sum_pair hne, ite_eq_right (lt_irrefl _),
      ite_eq_left h, subtractionTerm_eq, hb1, zero_add]
  rw [remainder, huniv, Finset.sum_pair hne, subtractionTerm_eq, subtractionTerm_eq, hb0, hb1,
    map_sub]
  abel

end Subtraction

/-- **[R.15a.3.p3.h5zz56] The collinear set of a region of `vertexLeft`** is `{0}` or `{0, 3}`:
it contains the target `0` ([RG.5]) and lies in `⋃_R A(R) ⊆ {0, 3}` ([R.15a.3.p3.h5zz36]). -/
theorem vertexLeftQ_region_A (a : Bool) (f : Fin nf) (R : Region (vertexLeftQ a f)) :
    R.A = ({0} : Finset (Fin 5)) ∨ R.A = ({0, 3} : Finset (Fin 5)) := by
  have hsub : R.A ⊆ ({0, 3} : Finset (Fin 5)) := fun v hv =>
    GE.vertexLeftQ_regionUnion_subset a f ((CutGraph.mem_regionUnion v).2 ⟨R, hv⟩)
  have h0 : (0 : Fin 5) ∈ R.A := R.2.target_mem 0 rfl
  have hS : R.A ∈ ({0, 3} : Finset (Fin 5)).powerset := Finset.mem_powerset.mpr hsub
  have hp : ({0, 3} : Finset (Fin 5)).powerset = {∅, {0}, {3}, {0, 3}} := by decide
  rw [hp] at hS
  simp only [Finset.mem_insert, Finset.mem_singleton] at hS
  rcases hS with h | h | h | h
  · rw [h] at h0; simp at h0
  · exact Or.inl h
  · rw [h] at h0; simp at h0
  · exact Or.inr h

/-- **[R.15a.3.p3.h5zz56]** Wrapper (until the consumers use
`vertexLeftQ`): `vertexLeftQ_region_A` at `a = false`. -/
theorem vertexLeft_region_A (f : Fin nf) (R : Region (vertexLeft f)) :
    R.A = ({0} : Finset (Fin 5)) ∨ R.A = ({0, 3} : Finset (Fin 5)) :=
  vertexLeftQ_region_A false f R

/-- **[R.15a.3.p3.h5zz57] `{0}` (the target alone) is a region of `vertexLeft`** ([RG.5]). -/
theorem vertexLeft_isRegion_target (f : Fin nf) :
    (vertexLeft f).IsRegion ({0} : Finset (Fin 5)) := by
  have hT : (vertexLeft f).attachments ({0} : Finset (Fin 5)) true = {0} := by
    ext h; fin_cases h <;> simp [CutGraph.attachments]
  have hF : (vertexLeft f).attachments ({0} : Finset (Fin 5)) false = {1} := by
    ext h; fin_cases h <;> simp [CutGraph.attachments]
  have hLT : (vertexLeft f).targetLegs true = {0} := by
    ext h; fin_cases h <;> simp [CutGraph.targetLegs]
  have hLF : (vertexLeft f).targetLegs false = {1} := by
    ext h; fin_cases h <;> simp [CutGraph.targetLegs]
  exact
  { target_mem := by intro v hv; fin_cases v <;> simp_all
    current_not_mem := by intro v f' hv; fin_cases v <;> simp_all
    A_connected := FGraph.inducedConnected_of_root _ _ 0 fun v hv => by
      fin_cases v <;> simp at hv
      rfl
    H_connected := FGraph.inducedConnected_of_root _ _ 1 fun v hv => by
      fin_cases v <;> simp at hv
      · rfl
      · exact .tail (.single ⟨by simp, by simp, 5, rfl, rfl⟩) ⟨by simp, by simp, 7, rfl, rfl⟩
      · exact .single ⟨by simp, by simp, 6, rfl, rfl⟩
      · exact .single ⟨by simp, by simp, 5, rfl, rfl⟩
    attach_nonempty := by intro s; cases s <;> simp [hT, hF]
    attach_parton := by
      intro s h hh; cases s <;> simp only [hT, hF, Finset.mem_singleton] at hh <;> subst hh <;>
        trivial
    attach_one_quark := by
      intro s h hh h' hh' _ _
      cases s <;> simp only [hT, hF, Finset.mem_singleton] at hh hh' <;> rw [hh, hh']
    attach_not_cut := by
      intro s h hh
      cases s <;> simp only [hT, hF, Finset.mem_singleton] at hh <;> subst hh <;>
        simp [CutGraph.IsCut]
    target_one_quark := by
      intro s h hh h' hh' _ _
      cases s <;> simp only [hLT, hLF, Finset.mem_singleton] at hh hh' <;> rw [hh, hh']
    target_no_ghost := by
      intro s h hh
      cases s <;> simp only [hLT, hLF, Finset.mem_singleton] at hh <;> subst hh <;>
        simp [CutGraph.isGhostLike]
    no_target_selfEnergy := of_decide_eq_true rfl
    H_photon := of_decide_eq_true rfl }

/-- **[R.15a.3.p3.h5zz57]** Both flavours (route (Q)): `{0}` is a region of `vertexLeftQ a f`
(the dual case by [R.15a.3.p2m] `CutGraph.isRegion_dual_fields`). -/
theorem vertexLeftQ_isRegion_target (a : Bool) (f : Fin nf) :
    (vertexLeftQ a f).IsRegion ({0} : Finset (Fin 5)) := by
  cases a
  · exact vertexLeft_isRegion_target f
  · exact (CutGraph.isRegion_dual_fields (vertexLeft f) _).2 (vertexLeft_isRegion_target f)

/-- **[R.15a.3.p3.h5zz57] `{0, 3}` (target and the gluon vertex `3`) is a region of `vertexLeft`**
([RG.5]). -/
theorem vertexLeft_isRegion_pair (f : Fin nf) :
    (vertexLeft f).IsRegion ({0, 3} : Finset (Fin 5)) := by
  have hT : (vertexLeft f).attachments ({0, 3} : Finset (Fin 5)) true = {2, 4} := by
    ext h; fin_cases h <;> simp [CutGraph.attachments]
  have hF : (vertexLeft f).attachments ({0, 3} : Finset (Fin 5)) false = {1} := by
    ext h; fin_cases h <;> simp [CutGraph.attachments]
  have hLT : (vertexLeft f).targetLegs true = {0} := by
    ext h; fin_cases h <;> simp [CutGraph.targetLegs]
  have hLF : (vertexLeft f).targetLegs false = {1} := by
    ext h; fin_cases h <;> simp [CutGraph.targetLegs]
  exact
  { target_mem := by intro v hv; fin_cases v <;> simp_all
    current_not_mem := by intro v f' hv; fin_cases v <;> simp_all
    A_connected := FGraph.inducedConnected_of_root _ _ 0 fun v hv => by
      fin_cases v <;> simp at hv
      · rfl
      · exact .single ⟨by simp, by simp, 0, rfl, rfl⟩
    H_connected := FGraph.inducedConnected_of_root _ _ 1 fun v hv => by
      fin_cases v <;> simp at hv
      · rfl
      · exact .tail (.single ⟨by simp, by simp, 5, rfl, rfl⟩) ⟨by simp, by simp, 7, rfl, rfl⟩
      · exact .single ⟨by simp, by simp, 5, rfl, rfl⟩
    attach_nonempty := by intro s; cases s <;> simp [hT, hF]
    attach_parton := by
      intro s h hh
      cases s
      · simp only [hF, Finset.mem_singleton] at hh; subst hh; trivial
      · simp only [hT, Finset.mem_insert, Finset.mem_singleton] at hh
        rcases hh with rfl | rfl <;> trivial
    attach_one_quark := by
      intro s h hh h' hh' hq hq'
      cases s
      · simp only [hF, Finset.mem_singleton] at hh hh'; rw [hh, hh']
      · simp only [hT, Finset.mem_insert, Finset.mem_singleton] at hh hh'
        rcases hh with rfl | rfl <;> rcases hh' with rfl | rfl <;>
          first | rfl | (simp [CutGraph.isQuarkLike] at hq; done) |
            (simp [CutGraph.isQuarkLike] at hq')
    attach_not_cut := by
      intro s h hh
      cases s
      · simp only [hF, Finset.mem_singleton] at hh; subst hh; simp [CutGraph.IsCut]
      · simp only [hT, Finset.mem_insert, Finset.mem_singleton] at hh
        rcases hh with rfl | rfl <;> simp [CutGraph.IsCut, CutGraph.isQuarkLike]
    target_one_quark := by
      intro s h hh h' hh' _ _
      cases s <;> simp only [hLT, hLF, Finset.mem_singleton] at hh hh' <;> rw [hh, hh']
    target_no_ghost := by
      intro s h hh
      cases s <;> simp only [hLT, hLF, Finset.mem_singleton] at hh <;> subst hh <;>
        simp [CutGraph.isGhostLike]
    no_target_selfEnergy := of_decide_eq_true rfl
    H_photon := of_decide_eq_true rfl }

/-- **[R.15a.3.p3.h5zz57]** Both flavours (route (Q)): `{0, 3}` is a region of `vertexLeftQ a f`
(the dual case by [R.15a.3.p2m] `CutGraph.isRegion_dual_fields`). -/
theorem vertexLeftQ_isRegion_pair (a : Bool) (f : Fin nf) :
    (vertexLeftQ a f).IsRegion ({0, 3} : Finset (Fin 5)) := by
  cases a
  · exact vertexLeft_isRegion_pair f
  · exact (CutGraph.isRegion_dual_fields (vertexLeft f) _).2 (vertexLeft_isRegion_pair f)

/-- **[R.15a.3.p3.h5zz58] The region `{0}` of `vertexLeft`** (target alone). -/
def vertexLeftQR₀ (a : Bool) (f : Fin nf) : Region (vertexLeftQ a f) := ⟨{0}, vertexLeftQ_isRegion_target a f⟩

/-- **[R.15a.3.p3.h5zz58]** Wrapper (until the consumers use
`vertexLeftQ`): `vertexLeftQR₀` at `a = false`. -/
def vertexLeftR₀ (f : Fin nf) : Region (vertexLeft f) :=
  vertexLeftQR₀ false f

/-- **[R.15a.3.p3.h5zz58] The region `{0, 3}` of `vertexLeft`** (target and vertex `3`). -/
def vertexLeftQR₁ (a : Bool) (f : Fin nf) : Region (vertexLeftQ a f) := ⟨{0, 3}, vertexLeftQ_isRegion_pair a f⟩

/-- **[R.15a.3.p3.h5zz58]** Wrapper (until the consumers use
`vertexLeftQ`): `vertexLeftQR₁` at `a = false`. -/
def vertexLeftR₁ (f : Fin nf) : Region (vertexLeft f) :=
  vertexLeftQR₁ false f

/-- **[R.15a.3.p3.h5zz58] The region poset of `vertexLeft`:** exactly the two regions
`R₀ = {0}` and `R₁ = {0, 3}`, with `R₁ < R₀` ([RG.8]: reverse inclusion). -/
theorem vertexLeftQ_regions (a : Bool) (f : Fin nf) :
    vertexLeftQR₁ a f < vertexLeftQR₀ a f ∧
      ∀ R : Region (vertexLeftQ a f), R = vertexLeftQR₀ a f ∨ R = vertexLeftQR₁ a f := by
  have hle : vertexLeftQR₁ a f ≤ vertexLeftQR₀ a f :=
    (Region.le_iff _ _).2 (by decide : ({0} : Finset (Fin 5)) ⊆ {0, 3})
  refine ⟨lt_of_le_of_ne hle fun h => ?_, fun R => ?_⟩
  · have h' : ({0, 3} : Finset (Fin 5)) = {0} := congrArg Region.A h
    exact absurd h' (by decide)
  · rcases vertexLeftQ_region_A a f R with h | h
    · exact Or.inl (Subtype.ext h)
    · exact Or.inr (Subtype.ext h)

/-- **[R.15a.3.p3.h5zz58]** Wrapper (until the consumers use
`vertexLeftQ`): `vertexLeftQ_regions` at `a = false`. -/
theorem vertexLeft_regions (f : Fin nf) :
    vertexLeftR₁ f < vertexLeftR₀ f ∧
      ∀ R : Region (vertexLeft f), R = vertexLeftR₀ f ∨ R = vertexLeftR₁ f :=
  vertexLeftQ_regions false f

/-- **[R.15a.3.p3.h5zz59] The remainder of `vertexLeft`** [RG.15.d1]:
`(1 − T_{0})(1 − T_{0,3}) Γ = Γ − T_{0,3} Γ − T_{0} Γ + T_{0}(T_{0,3} Γ)`, `Γ` the expression
[GE.19]; the region `{0, 3}` is subtracted first. -/
theorem vertexLeftQ_regionRemainderExpr (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf)
    (a : Bool) (f : Fin th.nf) (i : StructFn) (x Q μr : ℝ) :
    regionRemainderExpr th ct T (vertexLeftQ a f) i x Q μr =
      GE.disExpr th ct T (vertexLeftQ a f) i x Q μr -
        approx T (vertexLeftQ a f) (vertexLeftQR₁ a f) x Q
          (GE.disExpr th ct T (vertexLeftQ a f) i x Q μr) -
        approx T (vertexLeftQ a f) (vertexLeftQR₀ a f) x Q
          (GE.disExpr th ct T (vertexLeftQ a f) i x Q μr) +
        approx T (vertexLeftQ a f) (vertexLeftQR₀ a f) x Q
          (approx T (vertexLeftQ a f) (vertexLeftQR₁ a f) x Q
            (GE.disExpr th ct T (vertexLeftQ a f) i x Q μr)) := by
  unfold regionRemainderExpr
  generalize GE.disExpr th ct T (vertexLeftQ a f) i x Q μr = E
  rw [Subtraction.remainder_eq_of_two _ E (vertexLeftQ_regions a f).1 (vertexLeftQ_regions a f).2]
  rfl

/-- **[R.15a.3.p3.h5zz59]** Wrapper (until the consumers use
`vertexLeftQ`): `vertexLeftQ_regionRemainderExpr` at `a = false`. -/
theorem vertexLeft_regionRemainderExpr (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf)
    (f : Fin th.nf) (i : StructFn) (x Q μr : ℝ) :
    regionRemainderExpr th ct T (vertexLeft f) i x Q μr =
      GE.disExpr th ct T (vertexLeft f) i x Q μr -
        approx T (vertexLeft f) (vertexLeftR₁ f) x Q
          (GE.disExpr th ct T (vertexLeft f) i x Q μr) -
        approx T (vertexLeft f) (vertexLeftR₀ f) x Q
          (GE.disExpr th ct T (vertexLeft f) i x Q μr) +
        approx T (vertexLeft f) (vertexLeftR₀ f) x Q
          (approx T (vertexLeft f) (vertexLeftR₁ f) x Q
            (GE.disExpr th ct T (vertexLeft f) i x Q μr)) :=
  vertexLeftQ_regionRemainderExpr ct T false f i x Q μr

/-- **[R.15a.3.p3.h5zz59] The expression [GE.19] of a routed graph** is its base term with unit
weight. -/
theorem disExpr_eq_single_of_routing (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf)
    {Γ : CutGraph th.nf} (i : StructFn) (x Q μr : ℝ) {R : GE.MomentumRouting Γ}
    (hR : GE.routing Γ = some R) :
    GE.disExpr th ct T Γ i x Q μr =
      Finsupp.single
        { GE.Term.base (GE.disKin th ct T i x Q μr) R with uvSub := GE.uvSubsOf R } 1 := by
  unfold GE.disExpr
  rw [hR]

set_option linter.constructorNameAsVariable false in
/-- **[R.15a.3.p3.h5zz59] The remainder of `vertexLeft` in terms:** with `b` the term of [GE.19]
(`routing = some R`), the remainder is `b − T_{0,3} b − T_{0} b + T_{0}(T_{0,3} b)` with unit
weights, `T_A b = approxTerm A b` [RG.11.1] and `T_{0}` extended linearly ([RG.11.2]). -/
theorem vertexLeftQ_regionRemainderExpr_eq_terms (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf)
    (a : Bool) (f : Fin th.nf) (i : StructFn) (x Q μr : ℝ) {R : GE.MomentumRouting (vertexLeftQ a f)}
    (hR : GE.routing (vertexLeftQ a f) = some R) {b : GE.Term (vertexLeftQ a f)}
    (hb : b = { GE.Term.base (GE.disKin th ct T i x Q μr) R with uvSub := GE.uvSubsOf R }) :
    regionRemainderExpr th ct T (vertexLeftQ a f) i x Q μr =
      Finsupp.single b 1 - approxTerm {0, 3} b - approxTerm {0} b +
        Finsupp.linearCombination ℂ (approxTerm {0}) (approxTerm {0, 3} b) := by
  have hE := disExpr_eq_single_of_routing ct T i x Q μr hR
  rw [← hb] at hE
  rw [vertexLeftQ_regionRemainderExpr, hE]
  simp only [approx, Finsupp.linearCombination_single, one_smul]
  rfl

/-- **[R.15a.3.p3.h5zz59]** Wrapper (until the consumers use
`vertexLeftQ`): `vertexLeftQ_regionRemainderExpr_eq_terms` at `a = false`. -/
theorem vertexLeft_regionRemainderExpr_eq_terms (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf)
    (f : Fin th.nf) (i : StructFn) (x Q μr : ℝ) {R : GE.MomentumRouting (vertexLeft f)}
    (hR : GE.routing (vertexLeft f) = some R) {b : GE.Term (vertexLeft f)}
    (hb : b = { GE.Term.base (GE.disKin th ct T i x Q μr) R with uvSub := GE.uvSubsOf R }) :
    regionRemainderExpr th ct T (vertexLeft f) i x Q μr =
      Finsupp.single b 1 - approxTerm {0, 3} b - approxTerm {0} b +
        Finsupp.linearCombination ℂ (approxTerm {0}) (approxTerm {0, 3} b) :=
  vertexLeftQ_regionRemainderExpr_eq_terms ct T false f i x Q μr hR hb

set_option linter.constructorNameAsVariable false in
/-- **[R.15a.3.p3.h5zz60] Terms of the remainder of `vertexLeftQ a f`** (the chain form of
[R.15a.3.p3.h5zz27]): every term is `b`, a term of `T_{0,3} b`, a term of `T_{0} b`, or a term of
`T_{0} t₀` for a term `t₀` of `T_{0,3} b`. -/
theorem vertexLeftQ_regionRemainderExpr_support (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf)
    (a : Bool) (f : Fin th.nf) (i : StructFn) (x Q μr : ℝ) {R : GE.MomentumRouting (vertexLeftQ a f)}
    (hR : GE.routing (vertexLeftQ a f) = some R) {b : GE.Term (vertexLeftQ a f)}
    (hb : b = { GE.Term.base (GE.disKin th ct T i x Q μr) R with uvSub := GE.uvSubsOf R })
    {u : GE.Term (vertexLeftQ a f)}
    (hu : u ∈ (regionRemainderExpr th ct T (vertexLeftQ a f) i x Q μr).support) :
    u = b ∨ u ∈ (approxTerm {0, 3} b).support ∨ u ∈ (approxTerm {0} b).support ∨
      ∃ t₀ ∈ (approxTerm {0, 3} b).support, u ∈ (approxTerm {0} t₀).support := by
  classical
  rw [vertexLeftQ_regionRemainderExpr_eq_terms ct T a f i x Q μr hR hb] at hu
  rcases Finset.mem_union.mp (Finsupp.support_add hu) with h | h
  · rcases Finset.mem_union.mp (Finsupp.support_sub h) with h | h
    · rcases Finset.mem_union.mp (Finsupp.support_sub h) with h | h
      · exact Or.inl (Finset.mem_singleton.mp (Finsupp.support_single_subset h))
      · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
  · right; right; right
    rw [Finsupp.linearCombination_apply] at h
    obtain ⟨t₀, ht₀, h⟩ := Finset.mem_biUnion.mp (Finsupp.support_sum h)
    exact ⟨t₀, ht₀, Finsupp.support_smul h⟩

set_option linter.constructorNameAsVariable false in
/-- **[R.15a.3.p3.h5zz60]** [R.15a.3.p3.h5zz60] at `a = false` (kept with its own proof: the defeq
wrapper hits max recursion; the chain form of [R.15a.3.p3.h5zz27]): every term is `b`, a term of `T_{0,3} b`, a term of `T_{0} b`, or a term of
`T_{0} t₀` for a term `t₀` of `T_{0,3} b`. -/
theorem vertexLeft_regionRemainderExpr_support (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf)
    (f : Fin th.nf) (i : StructFn) (x Q μr : ℝ) {R : GE.MomentumRouting (vertexLeft f)}
    (hR : GE.routing (vertexLeft f) = some R) {b : GE.Term (vertexLeft f)}
    (hb : b = { GE.Term.base (GE.disKin th ct T i x Q μr) R with uvSub := GE.uvSubsOf R })
    {u : GE.Term (vertexLeft f)}
    (hu : u ∈ (regionRemainderExpr th ct T (vertexLeft f) i x Q μr).support) :
    u = b ∨ u ∈ (approxTerm {0, 3} b).support ∨ u ∈ (approxTerm {0} b).support ∨
      ∃ t₀ ∈ (approxTerm {0, 3} b).support, u ∈ (approxTerm {0} t₀).support := by
  classical
  rw [vertexLeft_regionRemainderExpr_eq_terms ct T f i x Q μr hR hb] at hu
  rcases Finset.mem_union.mp (Finsupp.support_add hu) with h | h
  · rcases Finset.mem_union.mp (Finsupp.support_sub h) with h | h
    · rcases Finset.mem_union.mp (Finsupp.support_sub h) with h | h
      · exact Or.inl (Finset.mem_singleton.mp (Finsupp.support_single_subset h))
      · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
  · right; right; right
    rw [Finsupp.linearCombination_apply] at h
    obtain ⟨t₀, ht₀, h⟩ := Finset.mem_biUnion.mp (Finsupp.support_sum h)
    exact ⟨t₀, ht₀, Finsupp.support_smul h⟩

/-- **[R.15a.3.p3.h5zz60] h5k on the chain of the `vertexLeft` remainder:** for `t₀ ∈ T_{0,3} b`,
`t₁ ∈ T_{0} b`, `t₂ ∈ T_{0} t₀` (the terms `−T_{0} b` and `+T_{0} T_{0,3} b` of
[R.15a.3.p3.h5zz59]) the UV subtraction values agree, with `hbar` the only analytic input
([R.15a.3.p3.h5k] at `A₀ = {0, 3}`, `A₁ = {0}`). -/
theorem vertexLeftQ_chain_uvSubValueD (D : DimReg) (a : Bool) (f : Fin th.nf)
    {b t₀ t₁ t₂ : GE.Term (vertexLeftQ a f)}
    (h₀ : t₀ ∈ (approxTerm {0, 3} b).support) (h₁ : t₁ ∈ (approxTerm {0} b).support)
    (h₂ : t₂ ∈ (approxTerm {0} t₀).support) (u : Fin (vertexLeftQ a f).g.loops)
    (hbar : ∀ᵐ b ∂(GE.pinMeasure fun k : {k // k ≠ u} => GE.pinPlus t₁ k.1), ∀ᵐ lp : ℝ,
      ∃ L A : ℂ → ℂ,
        (∀ ε : ℂ, ε.re < 1 → Tendsto (GE.uvBarInput t₁ u (GE.withHard u b lp 0) ε) atTop (𝓝 (L ε))) ∧
        (∀ ε : ℂ, ε.re < 1 → Tendsto (fun s : ℝ => (s : ℂ) * (GE.uvBarInput t₁ u (GE.withHard u b lp 0) ε s - L ε))
          atTop (𝓝 (A ε))) ∧
        ∀ ε : ℂ, ε.re < 1 → Tendsto (fun s : ℝ => (s : ℂ) * (GE.uvBarInput t₁ u (GE.withHard u b lp 0) ε s -
          GE.uvBarInput t₂ u (GE.withHard u b lp 0) ε s)) atTop (𝓝 0))
    (ε : ℂ) (hε : ε.re < 1) :
    uvSubValueD D t₁ u ε = uvSubValueD D t₂ u ε :=
  uvSubValueD_nested_congr_of_tendsto_ae D h₀ h₁ h₂ u hbar ε hε

/-- **[R.15a.3.p3.h5zz60]** Wrapper (until the consumers use
`vertexLeftQ`): `vertexLeftQ_chain_uvSubValueD` at `a = false`. -/
theorem vertexLeft_chain_uvSubValueD (D : DimReg) (f : Fin th.nf)
    {b t₀ t₁ t₂ : GE.Term (vertexLeft f)}
    (h₀ : t₀ ∈ (approxTerm {0, 3} b).support) (h₁ : t₁ ∈ (approxTerm {0} b).support)
    (h₂ : t₂ ∈ (approxTerm {0} t₀).support) (u : Fin (vertexLeft f).g.loops)
    (hbar : ∀ᵐ b ∂(GE.pinMeasure fun k : {k // k ≠ u} => GE.pinPlus t₁ k.1), ∀ᵐ lp : ℝ,
      ∃ L A : ℂ → ℂ,
        (∀ ε : ℂ, ε.re < 1 → Tendsto (GE.uvBarInput t₁ u (GE.withHard u b lp 0) ε) atTop (𝓝 (L ε))) ∧
        (∀ ε : ℂ, ε.re < 1 → Tendsto (fun s : ℝ => (s : ℂ) * (GE.uvBarInput t₁ u (GE.withHard u b lp 0) ε s - L ε))
          atTop (𝓝 (A ε))) ∧
        ∀ ε : ℂ, ε.re < 1 → Tendsto (fun s : ℝ => (s : ℂ) * (GE.uvBarInput t₁ u (GE.withHard u b lp 0) ε s -
          GE.uvBarInput t₂ u (GE.withHard u b lp 0) ε s)) atTop (𝓝 0))
    (ε : ℂ) (hε : ε.re < 1) :
    uvSubValueD D t₁ u ε = uvSubValueD D t₂ u ε :=
  vertexLeftQ_chain_uvSubValueD D false f h₀ h₁ h₂ u hbar ε hε

/-- **[R.15a.3.p3.h5zz61] The `T₁V`/`T₀T₁V` pair of the `vertexLeft` remainder by UV coefficients:**
for `t₁, t₀ ∈ T_{0,3} b` and `t₂ ∈ T_{0} t₀` (the terms `−T_{0,3} b` and `+T_{0}(T_{0,3} b)` of
[R.15a.3.p3.h5zz59], operator order as in the remainder) the scale and pinned plus components agree,
so [R.15a.3.p3.h5h] needs only `hbar` for this pair. (The existing h5k instances on `vertexLeft` use
`t₂ ∈ T_{0,3}(T_{0} b)`, a term that is not in the remainder; B62, "Step 5".) -/
theorem vertexLeftQ_chain_uvSubValueD_T1 (D : DimReg) (a : Bool) (f : Fin th.nf)
    {b t₀ t₁ t₂ : GE.Term (vertexLeftQ a f)}
    (h₀ : t₀ ∈ (approxTerm {0, 3} b).support) (h₁ : t₁ ∈ (approxTerm {0, 3} b).support)
    (h₂ : t₂ ∈ (approxTerm {0} t₀).support) (u : Fin (vertexLeftQ a f).g.loops)
    (hbar : ∀ᵐ b ∂(GE.pinMeasure fun k : {k // k ≠ u} => GE.pinPlus t₁ k.1), ∀ᵐ lp : ℝ,
      ∃ L A : ℂ → ℂ,
        (∀ ε : ℂ, ε.re < 1 → Tendsto (GE.uvBarInput t₁ u (GE.withHard u b lp 0) ε) atTop (𝓝 (L ε))) ∧
        (∀ ε : ℂ, ε.re < 1 → Tendsto (fun s : ℝ => (s : ℂ) * (GE.uvBarInput t₁ u (GE.withHard u b lp 0) ε s - L ε))
          atTop (𝓝 (A ε))) ∧
        ∀ ε : ℂ, ε.re < 1 → Tendsto (fun s : ℝ => (s : ℂ) * (GE.uvBarInput t₁ u (GE.withHard u b lp 0) ε s -
          GE.uvBarInput t₂ u (GE.withHard u b lp 0) ε s)) atTop (𝓝 0))
    (ε : ℂ) (hε : ε.re < 1) :
    uvSubValueD D t₁ u ε = uvSubValueD D t₂ u ε := by
  obtain ⟨r0, -, k0, -⟩ := approxTerm_support_fields {0, 3} b t₀ h₀
  obtain ⟨r1, -, k1, -⟩ := approxTerm_support_fields {0, 3} b t₁ h₁
  obtain ⟨r2, -, k2, -⟩ := approxTerm_support_fields {0} t₀ t₂ h₂
  refine uvSubValueD_congr_of_tendsto_ae D u (by rw [k1, k2, k0]) (fun k => ?_) hbar ε hε
  simp only [GE.pinPlus, k1, k2, k0, r1, r2, r0]

/-- **[R.15a.3.p3.h5zz61]** Wrapper (until the consumers use
`vertexLeftQ`): `vertexLeftQ_chain_uvSubValueD_T1` at `a = false`. -/
theorem vertexLeft_chain_uvSubValueD_T1 (D : DimReg) (f : Fin th.nf)
    {b t₀ t₁ t₂ : GE.Term (vertexLeft f)}
    (h₀ : t₀ ∈ (approxTerm {0, 3} b).support) (h₁ : t₁ ∈ (approxTerm {0, 3} b).support)
    (h₂ : t₂ ∈ (approxTerm {0} t₀).support) (u : Fin (vertexLeft f).g.loops)
    (hbar : ∀ᵐ b ∂(GE.pinMeasure fun k : {k // k ≠ u} => GE.pinPlus t₁ k.1), ∀ᵐ lp : ℝ,
      ∃ L A : ℂ → ℂ,
        (∀ ε : ℂ, ε.re < 1 → Tendsto (GE.uvBarInput t₁ u (GE.withHard u b lp 0) ε) atTop (𝓝 (L ε))) ∧
        (∀ ε : ℂ, ε.re < 1 → Tendsto (fun s : ℝ => (s : ℂ) * (GE.uvBarInput t₁ u (GE.withHard u b lp 0) ε s - L ε))
          atTop (𝓝 (A ε))) ∧
        ∀ ε : ℂ, ε.re < 1 → Tendsto (fun s : ℝ => (s : ℂ) * (GE.uvBarInput t₁ u (GE.withHard u b lp 0) ε s -
          GE.uvBarInput t₂ u (GE.withHard u b lp 0) ε s)) atTop (𝓝 0))
    (ε : ℂ) (hε : ε.re < 1) :
    uvSubValueD D t₁ u ε = uvSubValueD D t₂ u ε :=
  vertexLeftQ_chain_uvSubValueD_T1 D false f h₀ h₁ h₂ u hbar ε hε


/-- **[R.15a.3.p3.h5zz62] Nested hard-part substitutions, other order:** if the inflow loops of
`A₀` are inflow loops of `A₁`, then `hardSub A₀ ∘ hardSub A₁ = hardSub A₁` ([RG.11.d4]; both are
diagonal, the collinear projection is idempotent). Companion of [R.15a.3.p3.h5g]. -/
theorem hardSub_comp_hardSub_of_subset' {Γ : CutGraph nf} (ρ : GE.MomentumRouting Γ)
    (A₀ A₁ : Finset (Fin Γ.g.nV)) (h : inflowLoops ρ A₀ ⊆ inflowLoops ρ A₁) :
    (hardSub ρ A₀).comp (hardSub ρ A₁) = hardSub ρ A₁ := by
  funext j k
  simp only [GE.MomSub.comp, hardSub]
  simp only [apply_ite GE.CompScale.plus, apply_ite GE.CompScale.minus,
    apply_ite GE.CompScale.perp, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  by_cases hjk : j = k
  · subst hjk
    by_cases h1 : j ∈ inflowLoops ρ A₁
    · by_cases h0 : j ∈ inflowLoops ρ A₀ <;> simp [h1, h0, GE.CompScale.collinear]
    · have h0 : j ∉ inflowLoops ρ A₀ := fun h0 => h1 (h h0)
      simp [h1, h0]
  · simp [hjk]

/-- **[R.15a.3.p3.h5zz63] `T_{0}(T_{0,3} b)` from `T_{0,3} b` on `vertexLeftQ a f`** (base term without
projection; the nested term of the remainder [R.15a.3.p3.h5zz59], route (A) of the lead): for
`t₁ ∈ T_{0,3} b` and `t₂ ∈ T_{0} t₁`, `t₂` is `t₁` with the extra target projection `hardSub {0}` at
vertex `3` and on the lines `3`–`1` (half-edges `2`, `6`) and `3`–`4` (`4`, `9`). All other fields
agree, including the pair projection `.quark 2 1` ([RG.11.d7]: the pair of `{0}` shares the half-edge `1`)
and the K-gluon marks. So this `t₂` is the old nested term of [R.15a.3.p3.h5s] with
`pairProj := [.quark 2 1]` instead of `[.quark 0 1]` (B62, "Step 5 (A)"). -/
theorem vertexLeftQ_chain_term (a : Bool) (f : Fin th.nf) {b t₁ t₂ : GE.Term (vertexLeftQ a f)}
    (hb : b.pairProj = []) (h₁ : t₁ ∈ (approxTerm {0, 3} b).support)
    (h₂ : t₂ ∈ (approxTerm {0} t₁).support) :
    t₂ = { t₁ with
      vsub := fun v => if v = 3 then (hardSub b.route {0}).comp (t₁.vsub v) else t₁.vsub v
      lsub := fun h => if h ∈ ({2, 4, 6, 9} : Finset (Fin (vertexLeftQ a f).g.nH)) then
        (hardSub b.route {0}).comp (t₁.lsub h) else t₁.lsub h } := by
  have hc := hardSub_comp_hardSub_of_subset' b.route {0} {0, 3}
    (by rw [CtGraphs.inflowLoops_vertexLeftQ_targetVertex]; exact Finset.subset_univ _)
  have e₁ := (vertexLeftQ_approxTerm a f b).2
  have e₂ := (vertexLeftQ_approxTerm a f t₁).1
  rw [e₁, Finsupp.support_single_ne_zero _ one_ne_zero, Finset.mem_singleton] at h₁
  rw [e₂, Finsupp.support_single_ne_zero _ one_ne_zero, Finset.mem_singleton] at h₂
  subst h₁ h₂
  simp only [addPair, kGluonsExcept, onShellHard, momProj, hb, targetLoop, List.any_nil, List.any_cons, sharesEnd_quark,
    Bool.false_eq_true, Bool.or_false, decide_eq_true_eq, or_true, true_or, ↓reduceIte]
  congr 1
  · funext v; fin_cases v <;> simp [← GE.MomSub.comp_assoc, hc]
  · funext h; fin_cases h <;> simp [← GE.MomSub.comp_assoc, hc]
  · funext h; cases a <;> fin_cases h <;> simp [hardAttach, FieldKind.dual]

/-- **[R.15a.3.p3.h5zz64] Fields of `T_{0}(T_{0,3} b)` on `vertexLeftQ a f`** (from [R.15a.3.p3.h5zz63]):
`t₂ ∈ T_{0} t₁`, `t₁ ∈ T_{0,3} b` share the pair projection (`.quark 2 1`), the K-gluon marks, the
insertions, the kinematics, the routing, the hard coordinate, the leading-power flag and the UV
subtractions; they differ only by `vsub 3` and `lsub` on the half-edges `2`, `4`, `6`, `9`. -/
theorem vertexLeftQ_chain_fields (a : Bool) (f : Fin th.nf) {b t₁ t₂ : GE.Term (vertexLeftQ a f)}
    (hb : b.pairProj = []) (h₁ : t₁ ∈ (approxTerm {0, 3} b).support)
    (h₂ : t₂ ∈ (approxTerm {0} t₁).support) :
    t₂.pairProj = t₁.pairProj ∧ t₂.gnum = t₁.gnum ∧ t₂.ins = t₁.ins ∧ t₂.kin = t₁.kin ∧
      t₂.route = t₁.route ∧ t₂.hardPlus = t₁.hardPlus ∧ t₂.leadingPower = t₁.leadingPower ∧
      t₂.uvSub = t₁.uvSub := by
  obtain rfl := vertexLeftQ_chain_term a f hb h₁ h₂
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **[R.15a.3.p3.h5zz64a] Vertex-type nesting keeps the inner projection** (B65 (n), B137 (A)): the pair
`.quark 0 1` of `{0}` shares the half-edge `1` with the pair `.quark 2 1` of `{0, 3}`, so
`T_{0} T_{0,3} b` carries only `.quark 2 1`. Compare the ladder [P4.h11.c1.g8b]. -/
theorem vertexLeftQ_chain_pairProj (a : Bool) (f : Fin th.nf) {b t₁ t₂ : GE.Term (vertexLeftQ a f)}
    (hb : b.pairProj = []) (h₁ : t₁ ∈ (approxTerm {0, 3} b).support)
    (h₂ : t₂ ∈ (approxTerm {0} t₁).support) : t₂.pairProj = [.quark 2 1] := by
  refine (vertexLeftQ_chain_fields a f hb h₁ h₂).1.trans ?_
  rw [(vertexLeftQ_approxTerm a f b).2, Finsupp.support_single_ne_zero _ one_ne_zero,
    Finset.mem_singleton] at h₁
  rw [h₁]
  exact addPair_pairProj_of_nil _ hb

/-- **[R.15a.3.p3.h5zz63]** [R.15a.3.p3.h5zz63] at `a = false` (wrapper until the consumers use
`vertexLeftQ`). -/
theorem vertexLeft_chain_term (f : Fin th.nf) {b t₁ t₂ : GE.Term (vertexLeft f)}
    (hb : b.pairProj = []) (h₁ : t₁ ∈ (approxTerm {0, 3} b).support)
    (h₂ : t₂ ∈ (approxTerm {0} t₁).support) :
    t₂ = { t₁ with
      vsub := fun v => if v = 3 then (hardSub b.route {0}).comp (t₁.vsub v) else t₁.vsub v
      lsub := fun h => if h ∈ ({2, 4, 6, 9} : Finset (Fin 12)) then
        (hardSub b.route {0}).comp (t₁.lsub h) else t₁.lsub h } :=
  vertexLeftQ_chain_term false f hb h₁ h₂

/-- **[R.15a.3.p3.h5zz64]** [R.15a.3.p3.h5zz64] at `a = false` (wrapper until the consumers use
`vertexLeftQ`). -/
theorem vertexLeft_chain_fields (f : Fin th.nf) {b t₁ t₂ : GE.Term (vertexLeft f)}
    (hb : b.pairProj = []) (h₁ : t₁ ∈ (approxTerm {0, 3} b).support)
    (h₂ : t₂ ∈ (approxTerm {0} t₁).support) :
    t₂.pairProj = t₁.pairProj ∧ t₂.gnum = t₁.gnum ∧ t₂.ins = t₁.ins ∧ t₂.kin = t₁.kin ∧
      t₂.route = t₁.route ∧ t₂.hardPlus = t₁.hardPlus ∧ t₂.leadingPower = t₁.leadingPower ∧
      t₂.uvSub = t₁.uvSub :=
  vertexLeftQ_chain_fields false f hb h₁ h₂

end DISFact
