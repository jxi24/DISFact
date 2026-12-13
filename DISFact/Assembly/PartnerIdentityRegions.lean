import DISFact.Assembly.PartnerIdentityIntegrable
import DISFact.Graphs.PairChainNestExamples
import DISFact.Graphs.RegionMatPoly

/-!
# The regions of the counterterm handbags ([R.15a.3.p2j], B61 step 4)

The region terms [R.15a.3.p2k] of the four counterterm handbags. The `ctCurrent` handbags
[R.15a.3.c1], [R.15a.3.c2] have the single region `A = {target}`; the `ctQuark` handbags
[R.15a.3.c3], [R.15a.3.c4] have the regions `A = {target}` and `A = {target, ctQuark}`, the second
below the first in the region order [RG.8]. So the sum of the subtraction terms [RG.13.d1] is
`T_{0}Γ` for `ctCurrent` and `T_{03}Γ + T_{0}Γ − T_{0}T_{03}Γ` for `ctQuark` (here `T_A` the
linear extension of [RG.11.d8]).
-/

namespace DISFact

variable {nf : ℕ}

namespace CtGraphs

open GE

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
        simp [CutGraph.isGhostLike] }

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
        simp [CutGraph.isGhostLike] }

/-- **[R.15a.3.p2j.h128]** `A = {target}` is a region of the left `ctQuark` handbag. -/
theorem isRegion_ctQuarkLeft_target (f : Fin nf) :
    (ctQuarkLeft f).IsRegion ({0} : Finset (Fin 4)) := by
  have hT : (ctQuarkLeft f).attachments ({0} : Finset (Fin 4)) true = {0} := by
    ext h; fin_cases h <;> simp [CutGraph.attachments]
  have hF : (ctQuarkLeft f).attachments ({0} : Finset (Fin 4)) false = {1} := by
    ext h; fin_cases h <;> simp [CutGraph.attachments]
  have hLT : (ctQuarkLeft f).targetLegs true = {0} := by
    ext h; fin_cases h <;> simp [CutGraph.targetLegs]
  have hLF : (ctQuarkLeft f).targetLegs false = {1} := by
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
      · exact .single ⟨by simp, by simp, 3, rfl, rfl⟩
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
        simp [CutGraph.isGhostLike] }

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
        simp [CutGraph.isGhostLike] }

/-- **[R.15a.3.p2j.h130]** `A = {target}` is a region of the right `ctQuark` handbag. -/
theorem isRegion_ctQuarkRight_target (f : Fin nf) :
    (ctQuarkRight f).IsRegion ({0} : Finset (Fin 4)) := by
  have hT : (ctQuarkRight f).attachments ({0} : Finset (Fin 4)) true = {0} := by
    ext h; fin_cases h <;> simp [CutGraph.attachments]
  have hF : (ctQuarkRight f).attachments ({0} : Finset (Fin 4)) false = {1} := by
    ext h; fin_cases h <;> simp [CutGraph.attachments]
  have hLT : (ctQuarkRight f).targetLegs true = {0} := by
    ext h; fin_cases h <;> simp [CutGraph.targetLegs]
  have hLF : (ctQuarkRight f).targetLegs false = {1} := by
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
      · exact Relation.ReflTransGen.tail (.single ⟨by simp, by simp, 2, rfl, rfl⟩)
          ⟨by simp, by simp, 4, rfl, rfl⟩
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
        simp [CutGraph.isGhostLike] }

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
        simp [CutGraph.isGhostLike] }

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

/-- **[R.15a.3.p2j.h134]** The regions of the left `ctQuark` handbag: `A = {target}` or
`A = {target, ctQuark}`. -/
theorem region_A_ctQuarkLeft (f : Fin nf) (R : Region (ctQuarkLeft f)) :
    R.A = {0} ∨ R.A = {0, 3} := by
  have h0 := R.2.target_mem 0 rfl
  have h1 := R.2.current_not_mem 1 f rfl
  have h2 := R.2.current_not_mem 2 f rfl
  show R.1 = {0} ∨ R.1 = {0, 3}
  by_cases h3 : (3 : Fin 4) ∈ R.1
  · right; ext v; fin_cases v <;> simp_all
  · left; ext v; fin_cases v <;> simp_all

/-- **[R.15a.3.p2j.h135]** The regions of the right `ctQuark` handbag: `A = {target}` or
`A = {target, ctQuark}`. -/
theorem region_A_ctQuarkRight (f : Fin nf) (R : Region (ctQuarkRight f)) :
    R.A = {0} ∨ R.A = {0, 3} := by
  have h0 := R.2.target_mem 0 rfl
  have h1 := R.2.current_not_mem 1 f rfl
  have h2 := R.2.current_not_mem 2 f rfl
  show R.1 = {0} ∨ R.1 = {0, 3}
  by_cases h3 : (3 : Fin 4) ∈ R.1
  · right; ext v; fin_cases v <;> simp_all
  · left; ext v; fin_cases v <;> simp_all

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

/-- **[R.15a.3.p2j.h140] Region terms of the left `ctQuark` handbag**: with `T_A` the linear
extension of [RG.11.d8], the summed values are those of `T_{03}Γ`, `T_{0}Γ` and minus the nested
term `T_{0}T_{03}Γ` (the region `{target, ctQuark}` is below `{target}`, [RG.8]). -/
theorem sum_regionTerm_ctQuarkLeft (D : DimReg) {th : QCDTheory} (ct : CounterTerms th.nf)
    (T : TargetSubgraph th.nf) (f : Fin th.nf) (i : StructFn) (x Q μr : ℝ) (ε : ℂ) :
    ∑ R, evalD D (regionTermExpr th ct T (ctQuarkLeft f) i x Q μr R) ε =
      evalD D (Finsupp.linearCombination ℂ (approxTerm {0, 3})
          (disExpr th ct T (ctQuarkLeft f) i x Q μr)) ε +
        evalD D (Finsupp.linearCombination ℂ (approxTerm {0})
          (disExpr th ct T (ctQuarkLeft f) i x Q μr)) ε -
        evalD D (Finsupp.linearCombination ℂ (approxTerm {0})
          (Finsupp.linearCombination ℂ (approxTerm {0, 3})
            (disExpr th ct T (ctQuarkLeft f) i x Q μr))) ε := by
  let a : Region (ctQuarkLeft f) := Subtype.mk {0, 3} (isRegion_ctQuarkLeft_pair f)
  let b : Region (ctQuarkLeft f) := Subtype.mk {0} (isRegion_ctQuarkLeft_target f)
  have hab : a < b := by
    refine lt_of_le_of_ne ((Region.le_iff a b).2 (by simp [Region.A, a, b])) fun h => ?_
    have := congrArg (fun R : Region (ctQuarkLeft f) => (3 : Fin 4) ∈ R.1) h
    simp [a, b] at this
  have hall : ∀ R : Region (ctQuarkLeft f), R = a ∨ R = b := fun R =>
    (region_A_ctQuarkLeft f R).elim (fun h => .inr (Subtype.ext h)) fun h => .inl (Subtype.ext h)
  rw [sum_evalD_regionTermExpr, sum_subtractionTerm_two _ _ hab hall]
  simp only [LinearMap.toAddMonoidHom_coe, map_add, map_sub, Pi.add_apply, Pi.sub_apply]
  rw [← add_sub_assoc]
  rfl

/-- **[R.15a.3.p2j.h141] Region terms of the right `ctQuark` handbag** (as [R.15a.3.p2j.h140]). -/
theorem sum_regionTerm_ctQuarkRight (D : DimReg) {th : QCDTheory} (ct : CounterTerms th.nf)
    (T : TargetSubgraph th.nf) (f : Fin th.nf) (i : StructFn) (x Q μr : ℝ) (ε : ℂ) :
    ∑ R, evalD D (regionTermExpr th ct T (ctQuarkRight f) i x Q μr R) ε =
      evalD D (Finsupp.linearCombination ℂ (approxTerm {0, 3})
          (disExpr th ct T (ctQuarkRight f) i x Q μr)) ε +
        evalD D (Finsupp.linearCombination ℂ (approxTerm {0})
          (disExpr th ct T (ctQuarkRight f) i x Q μr)) ε -
        evalD D (Finsupp.linearCombination ℂ (approxTerm {0})
          (Finsupp.linearCombination ℂ (approxTerm {0, 3})
            (disExpr th ct T (ctQuarkRight f) i x Q μr))) ε := by
  let a : Region (ctQuarkRight f) := Subtype.mk {0, 3} (isRegion_ctQuarkRight_pair f)
  let b : Region (ctQuarkRight f) := Subtype.mk {0} (isRegion_ctQuarkRight_target f)
  have hab : a < b := by
    refine lt_of_le_of_ne ((Region.le_iff a b).2 (by simp [Region.A, a, b])) fun h => ?_
    have := congrArg (fun R : Region (ctQuarkRight f) => (3 : Fin 4) ∈ R.1) h
    simp [a, b] at this
  have hall : ∀ R : Region (ctQuarkRight f), R = a ∨ R = b := fun R =>
    (region_A_ctQuarkRight f R).elim (fun h => .inr (Subtype.ext h)) fun h => .inl (Subtype.ext h)
  rw [sum_evalD_regionTermExpr, sum_subtractionTerm_two _ _ hab hall]
  simp only [LinearMap.toAddMonoidHom_coe, map_add, map_sub, Pi.add_apply, Pi.sub_apply]
  rw [← add_sub_assoc]
  rfl

end CtGraphs

end DISFact
