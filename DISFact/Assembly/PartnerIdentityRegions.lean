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

/-- **[R.15a.3.p2m.h6]** The region value of a graph with the sole region `A` is the value of
its approximation at `A`. -/
theorem sum_regionTerm_of_one (D : DimReg) {th : QCDTheory} (ct : CounterTerms th.nf)
    (T : TargetSubgraph th.nf) (Γ : CutGraph th.nf) (i : StructFn) (x Q μr : ℝ) (ε : ℂ)
    {A : Finset (Fin Γ.g.nV)} (hA : Γ.IsRegion A) (hall : ∀ R : Region Γ, R.A = A) :
    ∑ R, evalD D (regionTermExpr th ct T Γ i x Q μr R) ε =
      evalD D (Finsupp.linearCombination ℂ (approxTerm A) (disExpr th ct T Γ i x Q μr)) ε := by
  let r : Region Γ := ⟨A, hA⟩
  rw [sum_evalD_regionTermExpr, sum_subtractionTerm_one _ _ r (fun R => Subtype.ext (hall R)),
    LinearMap.toAddMonoidHom_coe]
  rfl

/-- **[R.15a.3.p2m.h7]** If the only regions are `A` and its strict superset `B`, the region
value is the sum of both approximations minus the approximation at `A` of the one at `B`. -/
theorem sum_regionTerm_of_two (D : DimReg) {th : QCDTheory} (ct : CounterTerms th.nf)
    (T : TargetSubgraph th.nf) (Γ : CutGraph th.nf) (i : StructFn) (x Q μr : ℝ) (ε : ℂ)
    {A B : Finset (Fin Γ.g.nV)} (hA : Γ.IsRegion A) (hB : Γ.IsRegion B) (hAB : A ⊂ B)
    (hall : ∀ R : Region Γ, R.A = A ∨ R.A = B) :
    ∑ R, evalD D (regionTermExpr th ct T Γ i x Q μr R) ε =
      evalD D (Finsupp.linearCombination ℂ (approxTerm B) (disExpr th ct T Γ i x Q μr)) ε +
        evalD D (Finsupp.linearCombination ℂ (approxTerm A) (disExpr th ct T Γ i x Q μr)) ε -
        evalD D (Finsupp.linearCombination ℂ (approxTerm A)
          (Finsupp.linearCombination ℂ (approxTerm B) (disExpr th ct T Γ i x Q μr))) ε := by
  let a : Region Γ := ⟨B, hB⟩
  let b : Region Γ := ⟨A, hA⟩
  have hab : a < b := lt_of_le_not_ge ((Region.le_iff a b).2 hAB.subset)
    (fun h => hAB.not_superset ((Region.le_iff b a).1 h))
  have hregions : ∀ R : Region Γ, R = a ∨ R = b := fun R =>
    (hall R).elim (fun h => .inr (Subtype.ext h)) (fun h => .inl (Subtype.ext h))
  rw [sum_evalD_regionTermExpr, sum_subtractionTerm_two _ _ hab hregions]
  simp only [LinearMap.toAddMonoidHom_coe, map_add, map_sub, Pi.add_apply, Pi.sub_apply]
  rw [← add_sub_assoc]
  rfl

/-- **[R.15a.3.p2j.h138] Region terms of the left `ctCurrent` handbag**: the summed dim-reg
values of the subtraction terms [RG.13.d1] are the value of `T_{0}Γ` ([RG.11.d8] with
`A = {target}`). -/
theorem sum_regionTerm_ctCurrentLeft (D : DimReg) {th : QCDTheory} (ct : CounterTerms th.nf)
    (T : TargetSubgraph th.nf) (f : Fin th.nf) (i : StructFn) (x Q μr : ℝ) (ε : ℂ) :
    ∑ R, evalD D (regionTermExpr th ct T (ctCurrentLeft f) i x Q μr R) ε =
      evalD D (Finsupp.linearCombination ℂ (approxTerm {0})
        (disExpr th ct T (ctCurrentLeft f) i x Q μr)) ε := by
  exact sum_regionTerm_of_one D ct T _ i x Q μr ε (isRegion_ctCurrentLeft f)
    (region_A_ctCurrentLeft f)

/-- **[R.15a.3.p2j.h139] Region terms of the right `ctCurrent` handbag** (as [R.15a.3.p2j.h138]). -/
theorem sum_regionTerm_ctCurrentRight (D : DimReg) {th : QCDTheory} (ct : CounterTerms th.nf)
    (T : TargetSubgraph th.nf) (f : Fin th.nf) (i : StructFn) (x Q μr : ℝ) (ε : ℂ) :
    ∑ R, evalD D (regionTermExpr th ct T (ctCurrentRight f) i x Q μr R) ε =
      evalD D (Finsupp.linearCombination ℂ (approxTerm {0})
        (disExpr th ct T (ctCurrentRight f) i x Q μr)) ε := by
  exact sum_regionTerm_of_one D ct T _ i x Q μr ε (isRegion_ctCurrentRight f)
    (region_A_ctCurrentRight f)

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
  refine sum_regionTerm_of_two D ct T _ i x Q μr ε (isRegion_ctQuarkLeft_target f)
    (isRegion_ctQuarkLeft_pair f) ?_ (region_A_ctQuarkLeft f)
  exact (by decide : ({0} : Finset (Fin 4)) ⊂ {0, 3})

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
  refine sum_regionTerm_of_two D ct T _ i x Q μr ε (isRegion_ctQuarkRight_target f)
    (isRegion_ctQuarkRight_pair f) ?_ (region_A_ctQuarkRight f)
  exact (by decide : ({0} : Finset (Fin 4)) ⊂ {0, 3})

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
  rw [preIntegrandD_eq_PPD w hpdf hpp]
  simp [preIntegrandPPD, hc]

/-- **[R.15a.3.p2j.h150]** A tree term [GE.E27g] whose pre-integrand [GE.E26] vanishes has
dim-reg value [GE.15] `0`. -/
theorem termEvalD_eq_zero_of_preIntegrandD {Γ : CutGraph nf} (D : DimReg) (w : Term Γ)
    (hct : w.pdfCt = none) (hS : hardShape w.route = .tree)
    (h0 : ∀ H η d, preIntegrandD w H η d = 0) (ε : ℂ) : termEvalD D w ε = 0 := by
  rw [termEvalD_of_pdfCt_none _ _ hct]
  have hA : ∀ ℓ η, termEvalDAt w false 0 0 ℓ η ε = 0 := by
    intro ℓ η; simp [termEvalDAt, h0]
  have hl : limUnder (𝓝[>] (0 : ℝ)) (fun _ : ℝ => (0 : ℂ)) = 0 := tendsto_const_nhds.limUnder_eq
  unfold termEvalDBare
  rw [hS]
  simp [hA, hl]

/-- **[R.15a.3.p2j.h151] The nested term of the left `ctQuark` handbag vanishes**:
`T_{0}T_{03}Γ` carries the projections `.quark 0 1` (positions `(0, 3)`) and `.quark 6 1`
(`(1, 3)`) on the chain `[0, 6, 2, 4]`; they share the right target line, so they are not
strictly nested [GE.E24y3], the term has no chain [GE.E24u] and its value is `0`. -/
theorem evalD_nested_ctQuarkLeft (D : DimReg) {th : QCDTheory} (ct : CounterTerms th.nf)
    (T : TargetSubgraph th.nf) (f : Fin th.nf) (i : StructFn) (x Q μr : ℝ) (ε : ℂ) :
    evalD D (Finsupp.linearCombination ℂ (approxTerm {0})
      (Finsupp.linearCombination ℂ (approxTerm {0, 3})
        (disExpr th ct T (ctQuarkLeft f) i x Q μr))) ε = 0 := by
  obtain ⟨R, hR, hS, -⟩ := routing_ctQuarkLeft f
  have hc0 : openChain (Term.base (disKin th ct T i x Q μr) R) = some [0, 6, 2, 4] := by
    simp (config := {decide := true}) [openChain, Term.base, hList, walkQuark, nextQuark,
      findField, List.finRange_succ, List.find?, List.filter, disKin]
  rw [disExpr, hR]
  dsimp only
  rw [Finsupp.linearCombination_single, one_smul, ctQuarkLeft_approxTerm,
    Finsupp.linearCombination_single, one_smul, ctQuarkLeft_approxTerm_target, evalD_single,
    one_smul]
  refine termEvalD_eq_zero_of_preIntegrandD D _ ?_ ?_ ?_ ε
  · rfl
  · exact hS
  intro H η d
  refine preIntegrandD_eq_zero_of_pairChain _ ?_ (List.cons_ne_nil _ _) ?_ H η d
  · rfl
  refine pairChain_eq_none_of _ [0, 6, 2, 4] ((openChain_congr _ _ rfl rfl).trans hc0) rfl ?_
  exact pairCuts_pair_eq_none _ _ _ (x := (0, 3)) (y := (1, 3)) rfl rfl (by norm_num)
    (by norm_num)

/-- **[R.15a.3.p2j.h152] The nested term of the right `ctQuark` handbag vanishes**: the
projections `.quark 0 1` (positions `(0, 3)`) and `.quark 0 7` (`(0, 2)`) on the chain
`[0, 2, 4, 6]` share the left target line (as [R.15a.3.p2j.h151]). -/
theorem evalD_nested_ctQuarkRight (D : DimReg) {th : QCDTheory} (ct : CounterTerms th.nf)
    (T : TargetSubgraph th.nf) (f : Fin th.nf) (i : StructFn) (x Q μr : ℝ) (ε : ℂ) :
    evalD D (Finsupp.linearCombination ℂ (approxTerm {0})
      (Finsupp.linearCombination ℂ (approxTerm {0, 3})
        (disExpr th ct T (ctQuarkRight f) i x Q μr))) ε = 0 := by
  obtain ⟨R, hR, hS, -⟩ := routing_ctQuarkRight f
  have hc0 : openChain (Term.base (disKin th ct T i x Q μr) R) = some [0, 2, 4, 6] := by
    simp (config := {decide := true}) [openChain, Term.base, hList, walkQuark, nextQuark,
      findField, List.finRange_succ, List.find?, List.filter, disKin]
  rw [disExpr, hR]
  dsimp only
  rw [Finsupp.linearCombination_single, one_smul, ctQuarkRight_approxTerm,
    Finsupp.linearCombination_single, one_smul, ctQuarkRight_approxTerm_target, evalD_single,
    one_smul]
  refine termEvalD_eq_zero_of_preIntegrandD D _ ?_ ?_ ?_ ε
  · rfl
  · exact hS
  intro H η d
  refine preIntegrandD_eq_zero_of_pairChain _ ?_ (List.cons_ne_nil _ _) ?_ H η d
  · rfl
  refine pairChain_eq_none_of _ [0, 2, 4, 6] ((openChain_congr _ _ rfl rfl).trans hc0) rfl ?_
  exact pairCuts_pair_eq_none _ _ _ (x := (0, 3)) (y := (0, 2)) rfl rfl (by norm_num)
    (by norm_num)

end CtGraphs

end DISFact
