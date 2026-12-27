import DISFact.Assembly.PartnerIdentityIntegrable
import DISFact.Graphs.PairChainNestExamples
import DISFact.Graphs.RegionMatPoly

/-!
# The regions of the counterterm handbags ([R.15a.3.p2j], B61 step 4)

The `ctCurrent` handbags have the single region `A = {target}`. Under B65 (c)
the `ctQuark` handbags have the single region `A = {target, ctQuark}`. Their sums
are `T_{0}Γ` and `T_{03}Γ`, respectively (`T_A` is the linear extension of [RG.11.d8]).
-/

namespace DISFact

variable {nf : ℕ}

namespace CtGraphs

open GE MeasureTheory Filter Topology

/-- **[R.15a.3.p2j.h126]** `A = {target}` is a region of the left `ctCurrent` handbag. -/
theorem isRegion_ctCurrentLeft (f : Fin nf) :
    (ctCurrentLeft f).IsRegion ({0} : Finset (Fin 3)) := by
  have hT : (ctCurrentLeft f).attachments ({0} : Finset (Fin 3)) true = {0} := by
    ext h; fin_cases h <;> simp [CutGraph.attachments]
  have hF : (ctCurrentLeft f).attachments ({0} : Finset (Fin 3)) false = {1} := by
    ext h; fin_cases h <;> simp [CutGraph.attachments]
  have hLT : (ctCurrentLeft f).targetLegs true = {0} := by
    ext h; fin_cases h <;> simp [CutGraph.targetLegs]
  have hLF : (ctCurrentLeft f).targetLegs false = {1} := by
    ext h; fin_cases h <;> simp [CutGraph.targetLegs]
  exact
  { target_mem := by intro v hv; fin_cases v <;> simp_all
    current_not_mem := by intro v f' hv; fin_cases v <;> simp_all
    A_connected := FGraph.inducedConnected_of_root _ _ 0 fun v hv => by
      fin_cases v <;> simp at hv; rfl
    H_connected := FGraph.inducedConnected_of_root _ _ 1 fun v hv => by
      fin_cases v <;> simp at hv
      · rfl
      · exact .single ⟨by simp, by simp, 2, rfl, rfl⟩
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

/-- **[R.15a.3.p2j.h127]** `A = {target}` is a region of the right `ctCurrent` handbag. -/
theorem isRegion_ctCurrentRight (f : Fin nf) :
    (ctCurrentRight f).IsRegion ({0} : Finset (Fin 3)) := by
  have hT : (ctCurrentRight f).attachments ({0} : Finset (Fin 3)) true = {0} := by
    ext h; fin_cases h <;> simp [CutGraph.attachments]
  have hF : (ctCurrentRight f).attachments ({0} : Finset (Fin 3)) false = {1} := by
    ext h; fin_cases h <;> simp [CutGraph.attachments]
  have hLT : (ctCurrentRight f).targetLegs true = {0} := by
    ext h; fin_cases h <;> simp [CutGraph.targetLegs]
  have hLF : (ctCurrentRight f).targetLegs false = {1} := by
    ext h; fin_cases h <;> simp [CutGraph.targetLegs]
  exact
  { target_mem := by intro v hv; fin_cases v <;> simp_all
    current_not_mem := by intro v f' hv; fin_cases v <;> simp_all
    A_connected := FGraph.inducedConnected_of_root _ _ 0 fun v hv => by
      fin_cases v <;> simp at hv; rfl
    H_connected := FGraph.inducedConnected_of_root _ _ 1 fun v hv => by
      fin_cases v <;> simp at hv
      · rfl
      · exact .single ⟨by simp, by simp, 2, rfl, rfl⟩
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

/-- **[R.15a.3.p2j.h128] The left quark-counterterm handbag excludes the target-only region.**
Old → new (B65 (c), lead 2026-12-14):
`{target}` was a region of the left `ctQuark` handbag → it fails [RG.5a]
at the singleton component containing the counterterm vertex. -/
theorem not_isRegion_ctQuarkLeft_target (f : Fin nf) :
    ¬ (ctQuarkLeft f).IsRegion ({0} : Finset (Fin 4)) := by
  intro h
  have hSE : ¬ (ctQuarkLeft f).NoTargetSelfEnergy ({0} : Finset (Fin 4)) :=
    of_decide_eq_true rfl
  exact hSE h.no_target_selfEnergy

/-- **[R.15a.3.p2j.h129]** `A = {target, ctQuark}` is a region of the left `ctQuark` handbag. -/
theorem isRegion_ctQuarkLeft_pair (f : Fin nf) :
    (ctQuarkLeft f).IsRegion ({0, 3} : Finset (Fin 4)) := by
  have hT : (ctQuarkLeft f).attachments ({0, 3} : Finset (Fin 4)) true = {6} := by
    ext h; fin_cases h <;> simp [CutGraph.attachments]
  have hF : (ctQuarkLeft f).attachments ({0, 3} : Finset (Fin 4)) false = {1} := by
    ext h; fin_cases h <;> simp [CutGraph.attachments]
  have hLT : (ctQuarkLeft f).targetLegs true = {0} := by
    ext h; fin_cases h <;> simp [CutGraph.targetLegs]
  have hLF : (ctQuarkLeft f).targetLegs false = {1} := by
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
      · exact .single ⟨by simp, by simp, 2, rfl, rfl⟩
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

/-- **[R.15a.3.p2j.h130] The right quark-counterterm handbag excludes the target-only region.**
Old → new (B65 (c), lead 2026-12-14):
`{target}` was a region of the right `ctQuark` handbag → it fails [RG.5a]
at the singleton component containing the counterterm vertex. -/
theorem not_isRegion_ctQuarkRight_target (f : Fin nf) :
    ¬ (ctQuarkRight f).IsRegion ({0} : Finset (Fin 4)) := by
  intro h
  have hSE : ¬ (ctQuarkRight f).NoTargetSelfEnergy ({0} : Finset (Fin 4)) :=
    of_decide_eq_true rfl
  exact hSE h.no_target_selfEnergy

/-- **[R.15a.3.p2j.h131]** `A = {target, ctQuark}` is a region of the right `ctQuark` handbag. -/
theorem isRegion_ctQuarkRight_pair (f : Fin nf) :
    (ctQuarkRight f).IsRegion ({0, 3} : Finset (Fin 4)) := by
  have hT : (ctQuarkRight f).attachments ({0, 3} : Finset (Fin 4)) true = {0} := by
    ext h; fin_cases h <;> simp [CutGraph.attachments]
  have hF : (ctQuarkRight f).attachments ({0, 3} : Finset (Fin 4)) false = {7} := by
    ext h; fin_cases h <;> simp [CutGraph.attachments]
  have hLT : (ctQuarkRight f).targetLegs true = {0} := by
    ext h; fin_cases h <;> simp [CutGraph.targetLegs]
  have hLF : (ctQuarkRight f).targetLegs false = {1} := by
    ext h; fin_cases h <;> simp [CutGraph.targetLegs]
  exact
  { target_mem := by intro v hv; fin_cases v <;> simp_all
    current_not_mem := by intro v f' hv; fin_cases v <;> simp_all
    A_connected := FGraph.inducedConnected_of_root _ _ 0 fun v hv => by
      fin_cases v <;> simp at hv
      · rfl
      · exact .single ⟨by simp, by simp, 1, rfl, rfl⟩
    H_connected := FGraph.inducedConnected_of_root _ _ 1 fun v hv => by
      fin_cases v <;> simp at hv
      · rfl
      · exact .single ⟨by simp, by simp, 2, rfl, rfl⟩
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

/-- **[R.15a.3.p2j.h132]** The regions of the left `ctCurrent` handbag: only `A = {target}`
(the target is in `A`, the photon vertices are not). -/
theorem region_A_ctCurrentLeft (f : Fin nf) (R : Region (ctCurrentLeft f)) : R.A = {0} := by
  have h0 := R.2.target_mem 0 rfl
  have h1 := R.2.current_not_mem 1 f rfl
  have h2 := R.2.current_not_mem 2 f rfl
  show R.1 = {0}
  ext v; fin_cases v <;> simp_all

/-- **[R.15a.3.p2j.h133]** The regions of the right `ctCurrent` handbag: only `A = {target}`. -/
theorem region_A_ctCurrentRight (f : Fin nf) (R : Region (ctCurrentRight f)) : R.A = {0} := by
  have h0 := R.2.target_mem 0 rfl
  have h1 := R.2.current_not_mem 1 f rfl
  have h2 := R.2.current_not_mem 2 f rfl
  show R.1 = {0}
  ext v; fin_cases v <;> simp_all

/-- **[R.15a.3.p2j.h134]** Old → new (B65 (c), lead 2026-12-14):
the left `ctQuark` handbag had regions `{target}` and `{target, ctQuark}`
→ its sole region is `{target, ctQuark}`. -/
theorem region_A_ctQuarkLeft (f : Fin nf) (R : Region (ctQuarkLeft f)) :
    R.A = {0, 3} := by
  have h0 := R.2.target_mem 0 rfl
  have h1 := R.2.current_not_mem 1 f rfl
  have h2 := R.2.current_not_mem 2 f rfl
  show R.1 = {0, 3}
  by_cases h3 : (3 : Fin 4) ∈ R.1
  · ext v; fin_cases v <;> simp_all
  · have ht : R.1 = {0} := by ext v; fin_cases v <;> simp_all
    exact (not_isRegion_ctQuarkLeft_target f (ht ▸ R.2)).elim

/-- **[R.15a.3.p2j.h135]** Old → new (B65 (c), lead 2026-12-14):
the right `ctQuark` handbag had regions `{target}` and `{target, ctQuark}`
→ its sole region is `{target, ctQuark}`. -/
theorem region_A_ctQuarkRight (f : Fin nf) (R : Region (ctQuarkRight f)) :
    R.A = {0, 3} := by
  have h0 := R.2.target_mem 0 rfl
  have h1 := R.2.current_not_mem 1 f rfl
  have h2 := R.2.current_not_mem 2 f rfl
  show R.1 = {0, 3}
  by_cases h3 : (3 : Fin 4) ∈ R.1
  · ext v; fin_cases v <;> simp_all
  · have ht : R.1 = {0} := by ext v; fin_cases v <;> simp_all
    exact (not_isRegion_ctQuarkRight_target f (ht ▸ R.2)).elim

/-- **[R.15a.3.p2j.h136]** Subtraction terms [P2.d1] over a poset with one element `r`:
`∑_R C_R Γ = T_r Γ`. -/
theorem sum_subtractionTerm_one {ι M : Type*} [PartialOrder ι] [Fintype ι] [AddCommGroup M]
    (T : ι → M →+ M) (Γ : M) (r : ι) (hall : ∀ R, R = r) :
    ∑ R, Subtraction.subtractionTerm T Γ R = T r Γ := by
  classical
  have hu : (Finset.univ : Finset ι) = {r} := by
    ext R; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]; exact hall R
  rw [hu, Finset.sum_singleton, Subtraction.subtractionTerm_eq, Subtraction.beforeRegion,
    Finset.sum_eq_zero, sub_zero]
  intro R hR
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hR
  rw [hall R] at hR
  exact absurd hR (lt_irrefl _)

/-- **[R.15a.3.p2j.h137]** Subtraction terms [P2.d1] over a poset with two elements `a < b`:
`∑_R C_R Γ = T_a Γ + (T_b Γ − T_b T_a Γ)`. -/
theorem sum_subtractionTerm_two {ι M : Type*} [PartialOrder ι] [Fintype ι] [AddCommGroup M]
    (T : ι → M →+ M) (Γ : M) {a b : ι} (hab : a < b) (hall : ∀ R, R = a ∨ R = b) :
    ∑ R, Subtraction.subtractionTerm T Γ R = T a Γ + (T b Γ - T b (T a Γ)) := by
  classical
  have hne : a ≠ b := ne_of_lt hab
  have hu : (Finset.univ : Finset ι) = {a, b} := by
    ext R; rcases hall R with rfl | rfl <;> simp
  have hCa : Subtraction.subtractionTerm T Γ a = T a Γ := by
    rw [Subtraction.subtractionTerm_eq, Subtraction.beforeRegion, Finset.sum_eq_zero, sub_zero]
    intro R hR
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hR
    rcases hall R with rfl | rfl
    · exact absurd hR (lt_irrefl _)
    · exact absurd (hR.trans hab) (lt_irrefl _)
  have hCb : Subtraction.subtractionTerm T Γ b = T b Γ - T b (T a Γ) := by
    rw [Subtraction.subtractionTerm_eq, Subtraction.beforeRegion,
      Finset.sum_eq_single a, hCa, map_sub]
    · intro R hR hRa
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hR
      rcases hall R with rfl | rfl
      · exact absurd rfl hRa
      · exact absurd hR (lt_irrefl _)
    · intro ha; simp [hab] at ha
  rw [hu, Finset.sum_pair hne, hCa, hCb]

/-- **[R.15a.3.p2j.h142]** The summed dim-reg values of the region terms are the value of the
summed subtraction terms, with `approx` [RG.11] the linear extension of [RG.11.d8]. -/
theorem sum_evalD_regionTermExpr {th : QCDTheory} (D : DimReg) (ct : CounterTerms th.nf)
    (T : TargetSubgraph th.nf) (Γ : CutGraph th.nf) (i : StructFn) (x Q μr : ℝ) (ε : ℂ) :
    ∑ R, evalD D (regionTermExpr th ct T Γ i x Q μr R) ε =
      evalD D (∑ R, Subtraction.subtractionTerm
        (fun R' : Region Γ => (Finsupp.linearCombination ℂ (approxTerm R'.A) :
          GraphExpr Γ →ₗ[ℂ] GraphExpr Γ).toAddMonoidHom) (disExpr th ct T Γ i x Q μr) R) ε := by
  rw [map_sum, Finset.sum_apply]
  rfl

/-- **[R.15a.3.p2j.h138] Region terms of the left `ctCurrent` handbag**: the summed dim-reg
values of the subtraction terms [RG.13.d1] are the value of `T_{0}Γ` ([RG.11.d8] with
`A = {target}`). -/
theorem sum_regionTerm_ctCurrentLeft (D : DimReg) {th : QCDTheory} (ct : CounterTerms th.nf)
    (T : TargetSubgraph th.nf) (f : Fin th.nf) (i : StructFn) (x Q μr : ℝ) (ε : ℂ) :
    ∑ R, evalD D (regionTermExpr th ct T (ctCurrentLeft f) i x Q μr R) ε =
      evalD D (Finsupp.linearCombination ℂ (approxTerm {0})
        (disExpr th ct T (ctCurrentLeft f) i x Q μr)) ε := by
  let r : Region (ctCurrentLeft f) := Subtype.mk {0} (isRegion_ctCurrentLeft f)
  have hall : ∀ R : Region (ctCurrentLeft f), R = r := fun R =>
    Subtype.ext (region_A_ctCurrentLeft f R)
  rw [sum_evalD_regionTermExpr, sum_subtractionTerm_one _ _ r hall, LinearMap.toAddMonoidHom_coe]
  rfl

/-- **[R.15a.3.p2j.h139] Region terms of the right `ctCurrent` handbag** (as [R.15a.3.p2j.h138]). -/
theorem sum_regionTerm_ctCurrentRight (D : DimReg) {th : QCDTheory} (ct : CounterTerms th.nf)
    (T : TargetSubgraph th.nf) (f : Fin th.nf) (i : StructFn) (x Q μr : ℝ) (ε : ℂ) :
    ∑ R, evalD D (regionTermExpr th ct T (ctCurrentRight f) i x Q μr R) ε =
      evalD D (Finsupp.linearCombination ℂ (approxTerm {0})
        (disExpr th ct T (ctCurrentRight f) i x Q μr)) ε := by
  let r : Region (ctCurrentRight f) := Subtype.mk {0} (isRegion_ctCurrentRight f)
  have hall : ∀ R : Region (ctCurrentRight f), R = r := fun R =>
    Subtype.ext (region_A_ctCurrentRight f R)
  rw [sum_evalD_regionTermExpr, sum_subtractionTerm_one _ _ r hall, LinearMap.toAddMonoidHom_coe]
  rfl

/-- **[R.15a.3.p2j.h140] Region sum of the left quark-counterterm handbag.**
Old → new (B65 (c), lead 2026-12-14):
the left `ctQuark` region sum `T_{03}Γ + T_{0}Γ − T_{0}T_{03}Γ` → `T_{03}Γ`,
evaluated in dim reg. -/
theorem sum_regionTerm_ctQuarkLeft (D : DimReg) {th : QCDTheory} (ct : CounterTerms th.nf)
    (T : TargetSubgraph th.nf) (f : Fin th.nf) (i : StructFn) (x Q μr : ℝ) (ε : ℂ) :
    ∑ R, evalD D (regionTermExpr th ct T (ctQuarkLeft f) i x Q μr R) ε =
      evalD D (Finsupp.linearCombination ℂ (approxTerm {0, 3})
        (disExpr th ct T (ctQuarkLeft f) i x Q μr)) ε := by
  let r : Region (ctQuarkLeft f) := Subtype.mk {0, 3} (isRegion_ctQuarkLeft_pair f)
  have hall : ∀ R : Region (ctQuarkLeft f), R = r := fun R =>
    Subtype.ext (region_A_ctQuarkLeft f R)
  rw [sum_evalD_regionTermExpr, sum_subtractionTerm_one _ _ r hall, LinearMap.toAddMonoidHom_coe]
  rfl

/-- **[R.15a.3.p2j.h141] Region sum of the right quark-counterterm handbag.**
Old → new (B65 (c), lead 2026-12-14):
the right `ctQuark` region sum `T_{03}Γ + T_{0}Γ − T_{0}T_{03}Γ` → `T_{03}Γ`,
evaluated in dim reg. -/
theorem sum_regionTerm_ctQuarkRight (D : DimReg) {th : QCDTheory} (ct : CounterTerms th.nf)
    (T : TargetSubgraph th.nf) (f : Fin th.nf) (i : StructFn) (x Q μr : ℝ) (ε : ℂ) :
    ∑ R, evalD D (regionTermExpr th ct T (ctQuarkRight f) i x Q μr R) ε =
      evalD D (Finsupp.linearCombination ℂ (approxTerm {0, 3})
        (disExpr th ct T (ctQuarkRight f) i x Q μr)) ε := by
  let r : Region (ctQuarkRight f) := Subtype.mk {0, 3} (isRegion_ctQuarkRight_pair f)
  have hall : ∀ R : Region (ctQuarkRight f), R = r := fun R =>
    Subtype.ext (region_A_ctQuarkRight f R)
  rw [sum_evalD_regionTermExpr, sum_subtractionTerm_one _ _ r hall, LinearMap.toAddMonoidHom_coe]
  rfl

/-- **[R.15a.3.p2j.h143]** The quark attachments [RG.11.d9] of `A = {target}` in [R.15a.3.c1]:
the target legs `0` (left) and `1` (right), so [RG.11.d8] is the single term with the projection
`.quark 0 1`. -/
theorem ctCurrentLeft_approxTerm_target (f : Fin nf) (t : Term (ctCurrentLeft f)) :
    approxTerm {0} t = Finsupp.single
      (addPair (.quark 0 1) (kGluonsExcept {0} ∅ (onShellHard (momProj {0} t)))) 1 := by
  have h1 : quarkAttach (ctCurrentLeft f) ({0} : Finset (Fin 3)) true = {0} := by
    ext h; fin_cases h <;>
      simp only [quarkAttach, Finset.mem_filter, CutGraph.attachments, Finset.mem_univ, true_and,
        Finset.mem_singleton, Finset.mem_insert] <;>
      simp [CutGraph.isQuarkLike]
  have h2 : quarkAttach (ctCurrentLeft f) ({0} : Finset (Fin 3)) false = {1} := by
    ext h; fin_cases h <;>
      simp only [quarkAttach, Finset.mem_filter, CutGraph.attachments, Finset.mem_univ, true_and,
        Finset.mem_singleton, Finset.mem_insert] <;>
      simp [CutGraph.isQuarkLike]
  simp only [approxTerm, h1, h2, Finset.toList_singleton]

/-- **[R.15a.3.p2j.h144]** The quark attachments [RG.11.d9] of `A = {target}` in [R.15a.3.c2]:
the target legs `0` (left) and `1` (right), so [RG.11.d8] is the single term with the projection
`.quark 0 1`. -/
theorem ctCurrentRight_approxTerm_target (f : Fin nf) (t : Term (ctCurrentRight f)) :
    approxTerm {0} t = Finsupp.single
      (addPair (.quark 0 1) (kGluonsExcept {0} ∅ (onShellHard (momProj {0} t)))) 1 := by
  have h1 : quarkAttach (ctCurrentRight f) ({0} : Finset (Fin 3)) true = {0} := by
    ext h; fin_cases h <;>
      simp only [quarkAttach, Finset.mem_filter, CutGraph.attachments, Finset.mem_univ, true_and,
        Finset.mem_singleton, Finset.mem_insert] <;>
      simp [CutGraph.isQuarkLike]
  have h2 : quarkAttach (ctCurrentRight f) ({0} : Finset (Fin 3)) false = {1} := by
    ext h; fin_cases h <;>
      simp only [quarkAttach, Finset.mem_filter, CutGraph.attachments, Finset.mem_univ, true_and,
        Finset.mem_singleton, Finset.mem_insert] <;>
      simp [CutGraph.isQuarkLike]
  simp only [approxTerm, h1, h2, Finset.toList_singleton]

/-- **[R.15a.3.p2j.h145]** The quark attachments [RG.11.d9] of `A = {target}` in [R.15a.3.c3]:
the target legs `0` (left) and `1` (right), so [RG.11.d8] is the single term with the projection
`.quark 0 1`. -/
theorem ctQuarkLeft_approxTerm_target (f : Fin nf) (t : Term (ctQuarkLeft f)) :
    approxTerm {0} t = Finsupp.single
      (addPair (.quark 0 1) (kGluonsExcept {0} ∅ (onShellHard (momProj {0} t)))) 1 := by
  have h1 : quarkAttach (ctQuarkLeft f) ({0} : Finset (Fin 4)) true = {0} := by
    ext h; fin_cases h <;>
      simp only [quarkAttach, Finset.mem_filter, CutGraph.attachments, Finset.mem_univ, true_and,
        Finset.mem_singleton, Finset.mem_insert] <;>
      simp [CutGraph.isQuarkLike]
  have h2 : quarkAttach (ctQuarkLeft f) ({0} : Finset (Fin 4)) false = {1} := by
    ext h; fin_cases h <;>
      simp only [quarkAttach, Finset.mem_filter, CutGraph.attachments, Finset.mem_univ, true_and,
        Finset.mem_singleton, Finset.mem_insert] <;>
      simp [CutGraph.isQuarkLike]
  simp only [approxTerm, h1, h2, Finset.toList_singleton]

/-- **[R.15a.3.p2j.h146]** The quark attachments [RG.11.d9] of `A = {target}` in [R.15a.3.c4]:
the target legs `0` (left) and `1` (right), so [RG.11.d8] is the single term with the projection
`.quark 0 1`. -/
theorem ctQuarkRight_approxTerm_target (f : Fin nf) (t : Term (ctQuarkRight f)) :
    approxTerm {0} t = Finsupp.single
      (addPair (.quark 0 1) (kGluonsExcept {0} ∅ (onShellHard (momProj {0} t)))) 1 := by
  have h1 : quarkAttach (ctQuarkRight f) ({0} : Finset (Fin 4)) true = {0} := by
    ext h; fin_cases h <;>
      simp only [quarkAttach, Finset.mem_filter, CutGraph.attachments, Finset.mem_univ, true_and,
        Finset.mem_singleton, Finset.mem_insert] <;>
      simp [CutGraph.isQuarkLike]
  have h2 : quarkAttach (ctQuarkRight f) ({0} : Finset (Fin 4)) false = {1} := by
    ext h; fin_cases h <;>
      simp only [quarkAttach, Finset.mem_filter, CutGraph.attachments, Finset.mem_univ, true_and,
        Finset.mem_singleton, Finset.mem_insert] <;>
      simp [CutGraph.isQuarkLike]
  simp only [approxTerm, h1, h2, Finset.toList_singleton]

/-- **[R.15a.3.p2j.h147]** Two quark pair projections with positions [GE.E24y1] `x`, `y`
(`x.1 ≤ y.1`) that are not strictly nested [GE.E24y2] have no cut positions [GE.E24y3]. -/
theorem pairCuts_pair_eq_none {Γ : CutGraph nf} (hs : List (Fin Γ.g.nH)) (p p' : PairProj Γ)
    {x y : ℕ × ℕ} (hp : pairPos hs p = some x) (hp' : pairPos hs p' = some y)
    (hle : x.1 ≤ y.1) (hn : ¬ (x.1 < y.1 ∧ y.2 < x.2)) : pairCuts hs [p, p'] = none := by
  have hm : [x, y].mergeSort (fun x y => decide (x.1 ≤ y.1)) = [x, y] :=
    List.mergeSort_of_pairwise (by simp [hle])
  have hmap : [p, p'].mapM (pairPos hs) = some [x, y] := by
    simp [List.mapM_cons, hp, hp']
  have hN : pairNested [x, y] = false := by
    simp only [pairNested, Bool.and_true, Bool.and_eq_false_iff, decide_eq_false_iff_not]
    tauto
  unfold pairCuts
  rw [hmap]
  dsimp only
  rw [hm, hN]
  simp

/-- **[R.15a.3.p2j.h148]** A pair-projected DIS term whose unprojected chain is `hs` and whose
projections are neither on the target lines [GE.E24y] nor nested [GE.E24y3] has no chain
[GE.E24u]. -/
theorem pairChain_eq_none_of {Γ : CutGraph nf} (w : Term Γ) (hs : List (Fin Γ.g.nH))
    (hc : openChain { w with pairProj := [] } = some hs)
    (hT : pairOnTargets hs w.pairProj = false) (hC : pairCuts hs w.pairProj = none) :
    pairChain w = none := by
  simp [pairChain, hc, hT, hC]

/-- **[R.15a.3.p2j.h149]** A pair-projected DIS term without a chain [GE.E24u] has
pre-integrand [GE.E26] `0`. -/
theorem preIntegrandD_eq_zero_of_pairChain {Γ : CutGraph nf} (w : Term Γ)
    (hpdf : w.kin.pdf = none) (hpp : w.pairProj ≠ []) (hc : pairChain w = none)
    (H : HardSplit Γ) (η : ℝ) (d : ℂ) : preIntegrandD w H η d = 0 := by
  have hg : openChainG w = none := by
    have he : w.pairProj.isEmpty = false := List.isEmpty_eq_false_iff.mpr hpp
    unfold openChainG
    split
    · rfl
    · split
      · rfl
      · simp [he]
  rw [preIntegrandD_eq_PPD w hpdf hpp]
  simp [preIntegrandPPD, hc, preIntegrandGD, hg]

/-- **[R.15a.3.p2j.h150]** A tree term [GE.E27g] whose pre-integrand [GE.E26] vanishes has
dim-reg value [GE.15] `0`. -/
theorem termEvalD_eq_zero_of_preIntegrandD {Γ : CutGraph nf} (D : DimReg) (w : Term Γ)
    (hct : w.pdfCt = none) (hS : hardShape w.route = .tree)
    (hr : ∀ r H η d, preIntegrandD (w.withRes r) H η d = 0) (ε : ℂ) : termEvalD D w ε = 0 := by
  have h0 : ∀ H η d, preIntegrandD w H η d = 0 := hr w.res
  rw [termEvalD_of_pdfCt_none _ _ hct]
  have hA : ∀ ℓ η, termEvalDAt w false 0 0 ℓ η ε = 0 := by
    intro ℓ η; simp [termEvalDAt, h0]
  have hl : limUnder (𝓝[>] (0 : ℝ)) (fun _ : ℝ => (0 : ℂ)) = 0 := tendsto_const_nhds.limUnder_eq
  unfold termEvalDBare
  rw [hS]
  simp [hA, hl, struckValueD_eq_zero_of_preIntegrandD w hr]

end CtGraphs

end DISFact
