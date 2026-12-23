import DISFact.Assembly.Archive.UVPlusValues
import DISFact.Assembly.Archive.UVCancelVertexLeftChainAE

/-!
# `vertexLeft`: the pointwise step of the chain pair and `hbar` without hypotheses

For `t₁ ∈ T_{0,3} b` and the chain term `t₂ ∈ T_{0} t₁` of the `vertexLeft` remainder
([R.15a.3.p3.h5zz63]) at a good point `(bb, lp)` of [R.15a.3.p3.h5zz71], all inputs of
[R.15a.3.p3.h5zz70] are produced (B62, "Step 5 (A), carry-over (5)", items 2–6), giving
`vertexLeft_hbar_chain` and the h5zz61 pair `uvSubValuePlusD D t₁ 1 = uvSubValuePlusD D t₂ 1` with no
`hbar` hypothesis (item 8). The hypotheses on `b` hold for `Term.base` ([R.15a.3.p3.h5zz78]).

**Archived 2026-12-23** (B99 A-4d): only about the old values in `(l⁺, l_T)` (`uvBarInputPlus` [R.15a.3.p2.v88b]), no longer the evaluator's.
-/

open MeasureTheory Filter Topology Polynomial

namespace DISFact

namespace GE

variable {nf : ℕ} {Γ : CutGraph nf}

/-- **[R.15a.3.p3.h5zz73]** The target factor [GE.E11] at `vT` of a term with other vertex and line
substitutions but the same substitution at `vT` is unchanged. -/
theorem targetFactor_sub_congr (t : Term Γ) (V : Fin Γ.g.nV → MomSub Γ)
    (L : Fin Γ.g.nH → MomSub Γ) (σ : Assign Γ) (ℓ : FullLoop Γ) (vT : Fin Γ.g.nV)
    (hV : V vT = t.vsub vT) :
    targetFactor { t with vsub := V, lsub := L } σ ℓ vT = targetFactor t σ ℓ vT := by
  have key : ∀ x ∈ targetFactorEdges t vT,
      ({ t with vsub := V, lsub := L } : Term Γ).vertexMom x ℓ = t.vertexMom x ℓ := by
    intro x hx
    have hx' : Γ.g.vtx x = vT := by
      have hx'' := (mem_targetFactorEdges t vT x).1 hx
      simpa [hList] using hx''
    simp only [Term.vertexMom, hx', hV]
  have hE : targetFactorEdges ({ t with vsub := V, lsub := L } : Term Γ) vT =
      targetFactorEdges t vT := rfl
  unfold targetFactor
  rw [hE]
  unfold targetFactorOn
  dsimp only
  congr 1
  funext j
  rw [key _ (List.get_mem _ _)]

end GE

variable {th : QCDTheory}

/-- **[R.15a.3.p3.h5zz74]** `vertexLeft_inflow_zero` over `vertexLeftQ a f`: an inflow loop of `{0}`
is loop `0` (line `3` does not carry loop `1`). -/
theorem vertexLeftQ_inflow_zero (a : Bool) (f : Fin th.nf) (R : GE.MomentumRouting (CtGraphs.vertexLeftQ a f))
    (hc0 : R.coord ⟨0, by simp [FGraph.loops]⟩ = 1)
    (j : Fin (CtGraphs.vertexLeftQ a f).g.loops) (hj : j ∈ inflowLoops R {0}) :
    j = ⟨0, by simp [FGraph.loops]⟩ := by
  have h31 := vertexLeftQ_loopCoeff_one_eq_zero a f R hc0 3 (by decide)
  rw [CtGraphs.inflowLoops_vertexLeftQ_target] at hj
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
  obtain ⟨j, hj2⟩ := j
  have hlt : j < 2 := by simpa [FGraph.loops] using hj2
  interval_cases j
  · rfl
  · exact absurd h31 hj

/-- **[R.15a.3.p3.h5zz74]** Over `vertexLeftQ a f`: line `4` does not carry loop `0`. -/
theorem vertexLeftQ_loopCoeff_zero_four (a : Bool) (f : Fin th.nf) (R : GE.MomentumRouting (CtGraphs.vertexLeftQ a f))
    (hc0 : R.coord ⟨0, by simp [FGraph.loops]⟩ = 1) (hc1 : R.coord ⟨1, by simp [FGraph.loops]⟩ = 4) :
    R.loopCoeff 4 ⟨0, by simp [FGraph.loops]⟩ = 0 :=
  (vertexLeft_loopCoeff_zero_two_four f
    (CtGraphs.routingOfFieldMap (CtGraphs.vertexLeft f) _ R) hc0 hc1).1

/-- **[R.15a.3.p3.h5zz74]** `vertexLeft_chain_propMom` over `vertexLeftQ a f`, lines `h ∈ {2, 4, 6}`. -/
theorem vertexLeftQ_chain_propMom (a : Bool) (f : Fin th.nf) {b t₁ t₂ : GE.Term (CtGraphs.vertexLeftQ a f)}
    (hl : ∀ h, b.lsub h = GE.MomSub.id _)
    (hb : b.pairProj = []) (h₁ : t₁ ∈ (approxTerm {0, 3} b).support)
    (h₂ : t₂ ∈ (approxTerm {0} t₁).support) (h : Fin (CtGraphs.vertexLeftQ a f).g.nH)
    (hh : h ∈ ({2, 4, 6} : Finset (Fin (CtGraphs.vertexLeftQ a f).g.nH)))
    (L : GE.FullLoop (CtGraphs.vertexLeftQ a f))
    (hL : ∀ j ∈ inflowLoops b.route {0}, b.route.loopCoeff h j ≠ 0 → LC.collinearProj (L j) = L j) :
    t₂.factorTerm.propMom h L = t₁.factorTerm.propMom h L := by
  obtain ⟨r1, -, -, -⟩ := approxTerm_support_fields {0, 3} b t₁ h₁
  have hl₁ : t₁.lsub h = b.lsub h := vertexLeftQ_approxTerm_lsub_two_four a f b t₁ h₁ h hh
  have hh' : h ∈ ({2, 4, 6, 9} : Finset (Fin (CtGraphs.vertexLeftQ a f).g.nH)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hh ⊢
    rcases hh with rfl | rfl | rfl <;> simp
  have e : t₂.lsub h = (hardSub b.route {0}).comp (t₁.lsub h) := by
    rw [vertexLeftQ_chain_term a f hb h₁ h₂]
    exact ite_eq_left_of_eq_true _ _ (eq_true hh')
  have er : t₂.route = t₁.route := (vertexLeftQ_chain_fields a f hb h₁ h₂).2.2.2.2.1
  have ek : t₂.kin = t₁.kin := (vertexLeftQ_chain_fields a f hb h₁ h₂).2.2.2.1
  have elp : t₂.leadingPower = t₁.leadingPower := (vertexLeftQ_chain_fields a f hb h₁ h₂).2.2.2.2.2.2.1
  simp only [GE.Term.factorTerm, GE.Term.propMom]
  rw [e, er, ek, elp, hl₁, hl h, GE.MomSub.apply_comp, GE.MomSub.id_apply]
  unfold GE.lineMomentum
  congr 1
  refine GE.zlin_congr_nonzero _ fun j hj => ?_
  rw [hardSub_apply]
  split_ifs with hin
  · rw [r1] at hj
    exact hL j hin hj
  · rfl

/-- **[R.15a.3.p3.h5zz74]** `vertexLeft_chain_propMom_four` over `vertexLeftQ a f`. -/
theorem vertexLeftQ_chain_propMom_four (a : Bool) (f : Fin th.nf) {b t₁ t₂ : GE.Term (CtGraphs.vertexLeftQ a f)}
    (hR : GE.routing (CtGraphs.vertexLeftQ a f) = some b.route) (hl : ∀ h, b.lsub h = GE.MomSub.id _)
    (hb : b.pairProj = []) (h₁ : t₁ ∈ (approxTerm {0, 3} b).support)
    (h₂ : t₂ ∈ (approxTerm {0} t₁).support) (L : GE.FullLoop (CtGraphs.vertexLeftQ a f)) :
    t₂.factorTerm.propMom 4 L = t₁.factorTerm.propMom 4 L := by
  obtain ⟨-, hc0, hc1⟩ := vertexLeftQ_routing_eq a f hR
  refine vertexLeftQ_chain_propMom a f hl hb h₁ h₂ 4 (by simp) L fun j hj hne => ?_
  rw [vertexLeftQ_inflow_zero a f _ hc0 j hj] at hne
  exact absurd (vertexLeftQ_loopCoeff_zero_four a f _ hc0 hc1) hne

/-- **[R.15a.3.p3.h5zz74]** The den lines of `vertexLeftQ a f` are among `2, 4, 6`. -/
theorem vertexLeftQDenLines_mem (a : Bool) (f : Fin th.nf) (j : Fin 2) :
    vertexLeftQDenLines a f j ∈ ({2, 4, 6} : Finset (Fin (CtGraphs.vertexLeftQ a f).g.nH)) := by
  cases a <;> fin_cases j <;> simp [vertexLeftQDenLines, vertexLeftDenLines, antiVertexLeftDenLines]

/-- **[R.15a.3.p3.h5zz74]** `vertexLeft_chain_ltCoeff` over `vertexLeftQ a f` (den lines
`vertexLeftQDenLines a f`). -/
theorem vertexLeftQ_chain_ltCoeff (a : Bool) (f : Fin th.nf) {b t₁ t₂ : GE.Term (CtGraphs.vertexLeftQ a f)}
    (hR : GE.routing (CtGraphs.vertexLeftQ a f) = some b.route) (hl : ∀ h, b.lsub h = GE.MomSub.id _)
    (hb : b.pairProj = []) (h₁ : t₁ ∈ (approxTerm {0, 3} b).support)
    (h₂ : t₂ ∈ (approxTerm {0} t₁).support) (j : Fin 2) :
    GE.ltCoeff t₂.factorTerm
        (Pi.single (⟨1, by simp [FGraph.loops]⟩ : Fin (CtGraphs.vertexLeftQ a f).g.loops) 1)
        (vertexLeftQDenLines a f j) =
      GE.ltCoeff t₁.factorTerm
        (Pi.single (⟨1, by simp [FGraph.loops]⟩ : Fin (CtGraphs.vertexLeftQ a f).g.loops) 1)
        (vertexLeftQDenLines a f j) := by
  obtain ⟨-, hc0, -⟩ := vertexLeftQ_routing_eq a f hR
  have hh := vertexLeftQDenLines_mem a f j
  unfold GE.ltCoeff
  dsimp only
  rw [vertexLeftQ_chain_propMom a f hl hb h₁ h₂ _ hh _ ?_,
    vertexLeftQ_chain_propMom a f hl hb h₁ h₂ _ hh _ ?_]
  · intro j' _ _
    simp [LC.collinearProj]
  · intro j' hj' _
    rw [vertexLeftQ_inflow_zero a f _ hc0 j' hj',
      Pi.single_eq_of_ne (by simp [Fin.ext_iff])]
    simp [LC.collinearProj]

/-- **[R.15a.3.p3.h5zz75]** `vertexLeft_chain_color_target` over `vertexLeftQ a f`. -/
theorem vertexLeftQ_chain_color_target (a : Bool) (f : Fin th.nf) {b t₁ t₂ : GE.Term (CtGraphs.vertexLeftQ a f)}
    (hb : b.pairProj = []) (h₁ : t₁ ∈ (approxTerm {0, 3} b).support)
    (h₂ : t₂ ∈ (approxTerm {0} t₁).support) (σ : GE.Assign (CtGraphs.vertexLeftQ a f))
    (L : GE.FullLoop (CtGraphs.vertexLeftQ a f)) :
    GE.colorFactorD t₂ σ * GE.targetFactor t₂ σ L 0 =
      GE.colorFactorD t₁ σ * GE.targetFactor t₁ σ L 0 := by
  rw [vertexLeftQ_chain_term a f hb h₁ h₂, GE.targetFactor_sub_congr _ _ _ σ L 0 (by simp)]
  rfl

/-- **[R.15a.3.p3.h5zz72]** `vertexLeft_chain_freeSlope` over `vertexLeftQ a f`, lines `h ∈ {2, 4, 6}`. -/
theorem vertexLeftQ_chain_freeSlope (a : Bool) (f : Fin th.nf) {b t₁ t₂ : GE.Term (CtGraphs.vertexLeftQ a f)}
    (hR : GE.routing (CtGraphs.vertexLeftQ a f) = some b.route) (hl : ∀ h, b.lsub h = GE.MomSub.id _)
    (hb : b.pairProj = []) (h₁ : t₁ ∈ (approxTerm {0, 3} b).support)
    (h₂ : t₂ ∈ (approxTerm {0} t₁).support) (h : Fin (CtGraphs.vertexLeftQ a f).g.nH)
    (hh : h ∈ ({2, 4, 6} : Finset (Fin (CtGraphs.vertexLeftQ a f).g.nH))) :
    GE.freeSlope t₂ h ⟨1, by simp [FGraph.loops]⟩ = GE.freeSlope t₁ h ⟨1, by simp [FGraph.loops]⟩ := by
  obtain ⟨-, hc0, -⟩ := vertexLeftQ_routing_eq a f hR
  have h31 := vertexLeftQ_loopCoeff_one_eq_zero a f b.route hc0 3 (by decide)
  have hnot : (⟨1, by simp [FGraph.loops]⟩ : Fin (CtGraphs.vertexLeftQ a f).g.loops) ∉
      inflowLoops b.route {0} := by
    rw [CtGraphs.inflowLoops_vertexLeftQ_target]; simp [h31]
  have hl₁ : t₁.lsub h = b.lsub h := vertexLeftQ_approxTerm_lsub_two_four a f b t₁ h₁ h hh
  have hh' : h ∈ ({2, 4, 6, 9} : Finset (Fin (CtGraphs.vertexLeftQ a f).g.nH)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hh ⊢
    rcases hh with rfl | rfl | rfl <;> simp
  have e : t₂.lsub h = (hardSub b.route {0}).comp (t₁.lsub h) := by
    rw [vertexLeftQ_chain_term a f hb h₁ h₂]
    exact ite_eq_left_of_eq_true _ _ (eq_true hh')
  have er : t₂.route = t₁.route := (vertexLeftQ_chain_fields a f hb h₁ h₂).2.2.2.2.1
  have key : ∀ j, ((hardSub b.route {0}).comp (GE.MomSub.id (CtGraphs.vertexLeftQ a f)) j
      ⟨1, by simp [FGraph.loops]⟩).minus =
      (GE.MomSub.id (CtGraphs.vertexLeftQ a f) j ⟨1, by simp [FGraph.loops]⟩).minus := by
    intro j
    by_cases hj : j = ⟨1, by simp [FGraph.loops]⟩
    · subst hj
      simp [GE.MomSub.comp, hardSub, GE.MomSub.id, hnot, apply_ite GE.CompScale.minus]
    · simp [GE.MomSub.comp, hardSub, GE.MomSub.id, hj, apply_ite GE.CompScale.minus]
  unfold GE.freeSlope
  rw [e, er, hl₁, hl h]
  exact Finset.sum_congr rfl fun j _ => by rw [key j]

/-- **[R.15a.3.p3.h5zz74] Item 2, lines `2`, `4` of the chain term:** `t₂ ∈ T_{0} t₁` and
`t₁ ∈ T_{0,3} b` have the same momentum on line `h ∈ {2, 4}` at every `L` whose inflow loops of
`{0}` met by `h` are collinear (`hardSub {0}` projects only those loops). -/
theorem vertexLeft_chain_propMom (f : Fin th.nf) {b t₁ t₂ : GE.Term (CtGraphs.vertexLeft f)}
    (hl : ∀ h, b.lsub h = GE.MomSub.id _)
    (hb : b.pairProj = []) (h₁ : t₁ ∈ (approxTerm {0, 3} b).support)
    (h₂ : t₂ ∈ (approxTerm {0} t₁).support) (h : Fin 12) (hh : h ∈ ({2, 4} : Finset (Fin 12)))
    (L : GE.FullLoop (CtGraphs.vertexLeft f))
    (hL : ∀ j ∈ inflowLoops b.route {0}, b.route.loopCoeff h j ≠ 0 → LC.collinearProj (L j) = L j) :
    t₂.factorTerm.propMom h L = t₁.factorTerm.propMom h L := by
  obtain ⟨r1, -, -, -⟩ := approxTerm_support_fields {0, 3} b t₁ h₁
  have hl₁ : t₁.lsub h = b.lsub h := vertexLeft_approxTerm_lsub_two_four f b t₁ h₁ h hh
  have hh' : h ∈ ({2, 4, 6, 9} : Finset (Fin 12)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hh ⊢
    rcases hh with rfl | rfl <;> simp
  have e : t₂.lsub h = (hardSub b.route {0}).comp (t₁.lsub h) := by
    rw [vertexLeft_chain_term f hb h₁ h₂]
    exact ite_eq_left_of_eq_true _ _ (eq_true hh')
  have er : t₂.route = t₁.route := (vertexLeft_chain_fields f hb h₁ h₂).2.2.2.2.1
  have ek : t₂.kin = t₁.kin := (vertexLeft_chain_fields f hb h₁ h₂).2.2.2.1
  have elp : t₂.leadingPower = t₁.leadingPower := (vertexLeft_chain_fields f hb h₁ h₂).2.2.2.2.2.2.1
  simp only [GE.Term.factorTerm, GE.Term.propMom]
  rw [e, er, ek, elp, hl₁, hl h, GE.MomSub.apply_comp, GE.MomSub.id_apply]
  unfold GE.lineMomentum
  congr 1
  refine GE.zlin_congr_nonzero _ fun j hj => ?_
  rw [hardSub_apply]
  split_ifs with hin
  · rw [r1] at hj
    exact hL j hin hj
  · rfl

/-- **[R.15a.3.p3.h5zz74]** Loop `1` is not an inflow loop of `{0}` on `vertexLeft`, so an inflow
loop of `{0}` is loop `0`. -/
theorem vertexLeft_inflow_zero (f : Fin th.nf) (R : GE.MomentumRouting (CtGraphs.vertexLeft f))
    (hc0 : R.coord ⟨0, by simp [FGraph.loops]⟩ = 1) (hc1 : R.coord ⟨1, by simp [FGraph.loops]⟩ = 4)
    (j : Fin (CtGraphs.vertexLeft f).g.loops) (hj : j ∈ inflowLoops R {0}) :
    j = ⟨0, by simp [FGraph.loops]⟩ := by
  have h31 := vertexLeft_loopCoeff_three_one f R hc0 hc1
  rw [CtGraphs.inflowLoops_vertexLeft_target] at hj
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
  obtain ⟨j, hj2⟩ := j
  have hlt : j < 2 := by simpa [FGraph.loops] using hj2
  interval_cases j
  · rfl
  · exact absurd h31 hj

/-- **[R.15a.3.p3.h5zz74] Item 2, `p₄`:** the chain term and `t₁` have the same line-`4` momentum
everywhere (line `4` does not carry loop `0`). -/
theorem vertexLeft_chain_propMom_four (f : Fin th.nf) {b t₁ t₂ : GE.Term (CtGraphs.vertexLeft f)}
    (hR : GE.routing (CtGraphs.vertexLeft f) = some b.route) (hl : ∀ h, b.lsub h = GE.MomSub.id _)
    (hb : b.pairProj = []) (h₁ : t₁ ∈ (approxTerm {0, 3} b).support)
    (h₂ : t₂ ∈ (approxTerm {0} t₁).support) (L : GE.FullLoop (CtGraphs.vertexLeft f)) :
    t₂.factorTerm.propMom 4 L = t₁.factorTerm.propMom 4 L := by
  obtain ⟨-, hc0, hc1⟩ := vertexLeft_routing_eq f hR
  refine vertexLeft_chain_propMom f hl hb h₁ h₂ 4 (by decide) L fun j hj hne => ?_
  rw [vertexLeft_inflow_zero f _ hc0 hc1 j hj] at hne
  exact absurd (vertexLeft_loopCoeff_zero_two_four f _ hc0 hc1).1 hne

/-- **[R.15a.3.p3.h5zz74] Item 5, `hc` for the chain term:** at `dir = Pi.single 1 1` the
transverse coefficients of lines `2`, `4` of `t₂` and `t₁` agree. -/
theorem vertexLeft_chain_ltCoeff (f : Fin th.nf) {b t₁ t₂ : GE.Term (CtGraphs.vertexLeft f)}
    (hR : GE.routing (CtGraphs.vertexLeft f) = some b.route) (hl : ∀ h, b.lsub h = GE.MomSub.id _)
    (hb : b.pairProj = []) (h₁ : t₁ ∈ (approxTerm {0, 3} b).support)
    (h₂ : t₂ ∈ (approxTerm {0} t₁).support) (j : Fin 2) :
    GE.ltCoeff t₂.factorTerm
        (Pi.single (⟨1, by simp [FGraph.loops]⟩ : Fin (CtGraphs.vertexLeft f).g.loops) 1)
        (vertexLeftDenLines f j) =
      GE.ltCoeff t₁.factorTerm
        (Pi.single (⟨1, by simp [FGraph.loops]⟩ : Fin (CtGraphs.vertexLeft f).g.loops) 1)
        (vertexLeftDenLines f j) := by
  obtain ⟨-, hc0, hc1⟩ := vertexLeft_routing_eq f hR
  have hh : vertexLeftDenLines f j ∈ ({2, 4} : Finset (Fin 12)) := by
    fin_cases j <;> simp [vertexLeftDenLines]
  unfold GE.ltCoeff
  dsimp only
  rw [vertexLeft_chain_propMom f hl hb h₁ h₂ _ hh _ ?_,
    vertexLeft_chain_propMom f hl hb h₁ h₂ _ hh _ ?_]
  · intro j' _ _
    simp [LC.collinearProj]
  · intro j' hj' _
    rw [vertexLeft_inflow_zero f _ hc0 hc1 j' hj',
      Pi.single_eq_of_ne (by simp [Fin.ext_iff])]
    simp [LC.collinearProj]

/-- **[R.15a.3.p3.h5zz75] Item 3, the target sum `A`:** the chain term and `t₁` have the same
colour factor and target factor (vertex `0`) at every assignment and momentum. -/
theorem vertexLeft_chain_color_target (f : Fin th.nf) {b t₁ t₂ : GE.Term (CtGraphs.vertexLeft f)}
    (hb : b.pairProj = []) (h₁ : t₁ ∈ (approxTerm {0, 3} b).support)
    (h₂ : t₂ ∈ (approxTerm {0} t₁).support) (σ : GE.Assign (CtGraphs.vertexLeft f))
    (L : GE.FullLoop (CtGraphs.vertexLeft f)) :
    GE.colorFactorD t₂ σ * GE.targetFactor t₂ σ L 0 =
      GE.colorFactorD t₁ σ * GE.targetFactor t₁ σ L 0 := by
  rw [vertexLeft_chain_term f hb h₁ h₂, GE.targetFactor_sub_congr _ _ _ σ L 0 (by simp)]
  rfl

/-- **[R.15a.3.p3.h5zz76] The pointwise step for the chain pair:** at a good point `(bb, lp)` of
[R.15a.3.p3.h5zz71] (conditions on `t₁` only, used at `tt = 0`, `m = 0`) the three limits of
`hbar` hold for `t₁ ∈ T_{0,3} b` and `t₂ ∈ T_{0} t₁`: all inputs of [R.15a.3.p3.h5zz70] (items 2–6
of B62, "Step 5 (A), carry-over (5)"), for `Re ε < 1` (decided by lead: (A), B62 "After #194"), with
`p₅⊥ = p₇⊥ = 0` at the frame from `q⊥ = 0` [GE.11b]. -/
theorem vertexLeft_chain_three_limits_pt (f : Fin th.nf) {b t₁ t₂ : GE.Term (CtGraphs.vertexLeft f)}
    (hR : GE.routing (CtGraphs.vertexLeft f) = some b.route) (hl : ∀ h, b.lsub h = GE.MomSub.id _)
    (hvb : ∀ v, b.vsub v = GE.MomSub.id _) (hinsb : ∀ h, b.ins h = 1) (hresb : ∀ e, b.res e = none)
    (hb : b.pairProj = []) (hpdf : b.kin.pdf = none) (hgn : b.gnum 4 ≠ .kGluon)
    (h₁ : t₁ ∈ (approxTerm {0, 3} b).support) (h₂ : t₂ ∈ (approxTerm {0} t₁).support)
    (bb : {k // k ≠ (⟨1, by simp [FGraph.loops]⟩ : Fin (CtGraphs.vertexLeft f).g.loops)} → LF.Momentum) (lp : ℝ)
    (G : ∀ (tt : ℝ) (m : GE.FreeLoop t₁ → ℝ),
        (t₁.factorTerm.propMom 4 (vertexLeftFrameL f t₁ bb lp tt m)).plus ≠ 0 ∧
        (t₁.factorTerm.propMom 2 (vertexLeftFrameL f t₁ bb lp tt m)).plus ≠ 0 ∧
        (t₁.factorTerm.propMom 2 (vertexLeftFrameL f t₁ bb lp tt m)).plus +
          (t₁.factorTerm.propMom 4 (vertexLeftFrameL f t₁ bb lp tt m)).plus ≠ 0 ∧
        ∀ (dir : Fin (CtGraphs.vertexLeft f).g.loops → ℤ) (lsq : ℝ) (e : Bool),
          GE.sqD t₁.factorTerm ⟨dir, vertexLeftFrameL f t₁ bb lp tt m, lsq, e⟩ 5 ≠ 0) :
    ∃ L A : ℂ → ℂ,
        (∀ ε : ℂ, ε.re < 1 → Tendsto (GE.uvBarInputPlus t₁ (⟨1, by simp [FGraph.loops]⟩ : Fin (CtGraphs.vertexLeft f).g.loops) (GE.withHard (⟨1, by simp [FGraph.loops]⟩ : Fin (CtGraphs.vertexLeft f).g.loops) bb lp 0) ε) atTop (𝓝 (L ε))) ∧
        (∀ ε : ℂ, ε.re < 1 → Tendsto (fun s : ℝ => (s : ℂ) * (GE.uvBarInputPlus t₁ (⟨1, by simp [FGraph.loops]⟩ : Fin (CtGraphs.vertexLeft f).g.loops) (GE.withHard (⟨1, by simp [FGraph.loops]⟩ : Fin (CtGraphs.vertexLeft f).g.loops) bb lp 0) ε s - L ε))
          atTop (𝓝 (A ε))) ∧
        ∀ ε : ℂ, ε.re < 1 → Tendsto (fun s : ℝ => (s : ℂ) * (GE.uvBarInputPlus t₁ (⟨1, by simp [FGraph.loops]⟩ : Fin (CtGraphs.vertexLeft f).g.loops) (GE.withHard (⟨1, by simp [FGraph.loops]⟩ : Fin (CtGraphs.vertexLeft f).g.loops) bb lp 0) ε s -
          GE.uvBarInputPlus t₂ (⟨1, by simp [FGraph.loops]⟩ : Fin (CtGraphs.vertexLeft f).g.loops) (GE.withHard (⟨1, by simp [FGraph.loops]⟩ : Fin (CtGraphs.vertexLeft f).g.loops) bb lp 0) ε s)) atTop (𝓝 0) := by
  obtain ⟨-, hc0, hc1⟩ := vertexLeft_routing_eq f hR
  obtain ⟨r1, -, -, -⟩ := approxTerm_support_fields {0, 3} b t₁ h₁
  have er : t₂.route = t₁.route := (vertexLeft_chain_fields f hb h₁ h₂).2.2.2.2.1
  have ek : t₂.kin = t₁.kin := (vertexLeft_chain_fields f hb h₁ h₂).2.2.2.1
  have elp : t₂.leadingPower = t₁.leadingPower :=
    (vertexLeft_chain_fields f hb h₁ h₂).2.2.2.2.2.2.1
  have hfk : t₂.factorTerm.kin = t₁.factorTerm.kin := by simp only [GE.Term.factorTerm, ek, elp]
  have hc0₁ : t₁.route.coord ⟨0, by simp [FGraph.loops]⟩ = 1 := by rw [r1]; exact hc0
  have hc1₁ : t₁.route.coord ⟨1, by simp [FGraph.loops]⟩ = 4 := by rw [r1]; exact hc1
  have hc0₂ : t₂.route.coord ⟨0, by simp [FGraph.loops]⟩ = 1 := by rw [er]; exact hc0₁
  have hc1₂ : t₂.route.coord ⟨1, by simp [FGraph.loops]⟩ = 4 := by rw [er]; exact hc1₁
  let _ := GE.vertexLeft_freeUnique f t₁ hc0₁ hc1₁
  let _ := GE.vertexLeft_freeUnique f t₂ hc0₂ hc1₂
  obtain ⟨t₀, h₀⟩ : ∃ t₀, t₀ ∈ (approxTerm {0} b).support :=
    ⟨_, by rw [(vertexLeft_approxTerm f _).1, Finsupp.support_single _ one_ne_zero]
           exact Finset.mem_singleton_self _⟩
  obtain ⟨t₃, h₃⟩ : ∃ t₃, t₃ ∈ (approxTerm {0, 3} t₀).support :=
    ⟨_, by rw [(vertexLeft_approxTerm f _).2, Finsupp.support_single _ one_ne_zero]
           exact Finset.mem_singleton_self _⟩
  have hF : vertexLeftFrameL f t₁ bb lp 0 0 = (GE.hardMap t₁ (Pi.single (⟨1, by simp [FGraph.loops]⟩ : Fin (CtGraphs.vertexLeft f).g.loops) 1) 0 (Function.update (GE.withHard (⟨1, by simp [FGraph.loops]⟩ : Fin (CtGraphs.vertexLeft f).g.loops) bb lp 0) (⟨1, by simp [FGraph.loops]⟩ : Fin (CtGraphs.vertexLeft f).g.loops) (((GE.withHard (⟨1, by simp [FGraph.loops]⟩ : Fin (CtGraphs.vertexLeft f).g.loops) bb lp 0) (⟨1, by simp [FGraph.loops]⟩ : Fin (CtGraphs.vertexLeft f).g.loops)).1, 0)) 0).1 := by
    unfold vertexLeftFrameL
    rw [neg_zero]
  obtain ⟨g4, g2, g24, g5⟩ := G 0 0
  rw [hF] at g4 g2 g24 g5
  set H := (GE.hardMap t₁ (Pi.single (⟨1, by simp [FGraph.loops]⟩ : Fin (CtGraphs.vertexLeft f).g.loops) 1) 0 (Function.update (GE.withHard (⟨1, by simp [FGraph.loops]⟩ : Fin (CtGraphs.vertexLeft f).g.loops) bb lp 0) (⟨1, by simp [FGraph.loops]⟩ : Fin (CtGraphs.vertexLeft f).g.loops) (((GE.withHard (⟨1, by simp [FGraph.loops]⟩ : Fin (CtGraphs.vertexLeft f).g.loops) bb lp 0) (⟨1, by simp [FGraph.loops]⟩ : Fin (CtGraphs.vertexLeft f).g.loops)).1, 0)) 0).1 with hH
  obtain ⟨l4, l2⟩ := vertexLeft_loopCoeff_two_four f _ hc0₁ hc1₁
  have fs : ∀ h ∈ ({2, 4} : Finset (Fin 12)),
      GE.freeSlope t₁ h (default : GE.FreeLoop t₁).1 = (t₁.route.loopCoeff h (⟨1, by simp [FGraph.loops]⟩ : Fin (CtGraphs.vertexLeft f).g.loops) : ℝ) := by
    intro h hh
    change GE.freeSlope t₁ h (⟨1, by simp [FGraph.loops]⟩ : Fin (CtGraphs.vertexLeft f).g.loops) = _
    unfold GE.freeSlope
    rw [(vertexLeft_approxTerm_lsub_two_four f b t₁ h₁ h hh).trans (hl h)]
    simp [GE.MomSub.id, apply_ite GE.CompScale.minus]
  have hfs : ∀ h ∈ ({2, 4} : Finset (Fin 12)),
      GE.freeSlope t₂ h (default : GE.FreeLoop t₂).1 = GE.freeSlope t₁ h (default : GE.FreeLoop t₁).1 :=
    fun h hh => vertexLeft_chain_freeSlope f hR hl hb h₁ h₂ h hh
  have p4 := vertexLeft_chain_propMom_four f hR hl hb h₁ h₂
  have p24 := vertexLeft_chain_plus_two_four f hR hl hb h₁ h₂ H
  have p57 := vertexLeft_chain_five_seven f hb h₁ h₂ ⟨Pi.single (⟨1, by simp [FGraph.loops]⟩ : Fin (CtGraphs.vertexLeft f).g.loops) 1, H, 0, false⟩ H
  have hd5 : ∀ j k, (b.lsub 5 j k).plus = if j = k then 1 else 0 := fun j k => by
    rw [hl 5]; simp only [GE.MomSub.id]; split_ifs <;> rfl
  have h5p : (t₁.factorTerm.propMom 5 H).perp = 0 := by
    simp [vertexLeft_propMom_five f b hc0 hc1 hd5 t₁ h₁ H, GE.Kin.q, GE.photonMom]
  have h7p : (t₁.factorTerm.propMom 7 H).perp = 0 := by
    simp [vertexLeft_propMom_seven f b hc0 hc1 hl t₁ h₁ H, GE.Kin.q, GE.photonMom]
  refine vertexLeft_three_limits_chain_re_lt_one f hR hl hvb hinsb hresb hb hpdf h₁ h₂ hgn (⟨1, by simp [FGraph.loops]⟩ : Fin (CtGraphs.vertexLeft f).g.loops) rfl (GE.withHard (⟨1, by simp [FGraph.loops]⟩ : Fin (CtGraphs.vertexLeft f).g.loops) bb lp 0) H hH
    (fun j => (t₁.factorTerm.propMom (vertexLeftDenLines f j) H).plus *
      GE.freeSlope t₁ (vertexLeftDenLines f j) (default : GE.FreeLoop t₁).1)
    (fun j => -(GE.sqD t₁.factorTerm ⟨Pi.single (⟨1, by simp [FGraph.loops]⟩ : Fin (CtGraphs.vertexLeft f).g.loops) 1, H, 0, false⟩ (vertexLeftDenLines f j)).re)
    (fun j => -(GE.sqD t₂.factorTerm ⟨Pi.single (⟨1, by simp [FGraph.loops]⟩ : Fin (CtGraphs.vertexLeft f).g.loops) 1, H, 0, false⟩ (vertexLeftDenLines f j)).re)
    ?_ ?_ ?_ _ _ (GE.sqD t₁.factorTerm ⟨Pi.single (⟨1, by simp [FGraph.loops]⟩ : Fin (CtGraphs.vertexLeft f).g.loops) 1, H, 0, false⟩ 5) (g5 _ _ _)
    (fun ε => vertexLeftN1k (t₁.factorTerm.kin.charge f) (4 - 2 * ε)
        (t₁.factorTerm.propMom 4 H) t₁.factorTerm.kin.projectorP
        (t₁.factorTerm.propMom 2 H) (t₁.factorTerm.propMom 5 H) (t₁.factorTerm.propMom 7 H)
        (GE.freeSlope t₁ 4 (default : GE.FreeLoop t₁).1) 0 0
        (GE.photonSplit (4 - 2 * ε) t₁.factorTerm.kin.projectorP t₁.factorTerm.kin.q t₁.kin.Q
          t₁.kin.i))
    (fun ε => vertexLeftN1k (t₂.factorTerm.kin.charge f) (4 - 2 * ε)
        (t₂.factorTerm.propMom 4 H) t₂.factorTerm.kin.projectorP
        (t₂.factorTerm.propMom 2 H) (t₂.factorTerm.propMom 5 H) (t₂.factorTerm.propMom 7 H)
        (GE.freeSlope t₂ 4 (default : GE.FreeLoop t₂).1) 0 0
        (GE.photonSplit (4 - 2 * ε) t₂.factorTerm.kin.projectorP t₂.factorTerm.kin.q t₂.kin.Q
          t₂.kin.i))
    (vertexLeft_ltCoeff_sq_T1V f hR hb hl h₀ h₁ h₃) (fun _ => rfl) (fun _ => rfl) rfl rfl rfl
    (fun _ => rfl) (fun j => by
      rw [vertexLeft_chain_ltCoeff f hR hl hb h₁ h₂ j]
      exact vertexLeft_ltCoeff_sq_T1V f hR hb hl h₀ h₁ h₃ j) ?_ (fun _ => rfl) ?_ ?_ ?_
    (fun _ => rfl) (fun ε => ?_) (fun ε => vertexLeft_N1k_coeff_one_T1V f hR hl h₁ _ 0 _ 0 _ _ _ _ _ _ _)
    (fun ε => vertexLeft_N1k_coeff_one_chain f hR hl hb h₁ h₂ _ 0 _ 0 _ _ _ _ _ _ _) h5p h7p
    (by rw [p57.2.1]; exact h5p) (by rw [p57.2.2]; exact h7p)
  · change (t₁.factorTerm.propMom 2 H).plus * GE.freeSlope t₁ 2 (default : GE.FreeLoop t₁).1 ≠ 0
    rw [fs 2 (by decide), l2]
    simpa using g2
  · change (t₁.factorTerm.propMom 4 H).plus * GE.freeSlope t₁ 4 (default : GE.FreeLoop t₁).1 ≠ 0
    rw [fs 4 (by decide), l4]
    simpa using g4
  · change (t₁.factorTerm.propMom 2 H).plus * GE.freeSlope t₁ 2 (default : GE.FreeLoop t₁).1 ≠
      (t₁.factorTerm.propMom 4 H).plus * GE.freeSlope t₁ 4 (default : GE.FreeLoop t₁).1
    rw [fs 2 (by decide), fs 4 (by decide), l2, l4]
    intro h
    apply g24
    push_cast at h
    linarith
  · intro j
    fin_cases j
    · change (t₁.factorTerm.propMom 2 H).plus * GE.freeSlope t₁ 2 (default : GE.FreeLoop t₁).1 =
        (t₂.factorTerm.propMom 2 H).plus * GE.freeSlope t₂ 2 (default : GE.FreeLoop t₂).1
      rw [p24.2, hfs 2 (by decide)]
    · change (t₁.factorTerm.propMom 4 H).plus * GE.freeSlope t₁ 4 (default : GE.FreeLoop t₁).1 =
        (t₂.factorTerm.propMom 4 H).plus * GE.freeSlope t₂ 4 (default : GE.FreeLoop t₂).1
      rw [p24.1, hfs 4 (by decide)]
  · simp only [vertexLeft_chain_color_target f hb h₁ h₂]
  · rw [p4 H]
  · rw [p57.1]
  · simp only [vertexLeftN1k, hfk, ek, p4 H, p57.2.1, p57.2.2, hfs 4 (by decide), p24.2]

/-- **[R.15a.3.p3.h5zz77] `hbar` for the chain pair** `t₁ ∈ T_{0,3} b`, `t₂ ∈ T_{0} t₁` (UV loop
`1`) with no good-point hypothesis, for `Re ε < 1`: [R.15a.3.p3.h5zz71] ∘ [R.15a.3.p3.h5zz76]. -/
theorem vertexLeft_hbar_chain (f : Fin th.nf) {b t₁ t₂ : GE.Term (CtGraphs.vertexLeft f)}
    (hR : GE.routing (CtGraphs.vertexLeft f) = some b.route) (hl : ∀ h, b.lsub h = GE.MomSub.id _)
    (hvb : ∀ v, b.vsub v = GE.MomSub.id _) (hinsb : ∀ h, b.ins h = 1) (hresb : ∀ e, b.res e = none)
    (hb : b.pairProj = []) (hpdf : b.kin.pdf = none) (hgn : b.gnum 4 ≠ .kGluon)
    (h₁ : t₁ ∈ (approxTerm {0, 3} b).support) (h₂ : t₂ ∈ (approxTerm {0} t₁).support) :
    ∀ᵐ bb ∂(GE.pinMeasure fun k : {k // k ≠ (⟨1, by simp [FGraph.loops]⟩ : Fin (CtGraphs.vertexLeft f).g.loops)} => GE.pinPlus t₁ k.1), ∀ᵐ lp : ℝ,
      ∃ L A : ℂ → ℂ,
        (∀ ε : ℂ, ε.re < 1 → Tendsto (GE.uvBarInputPlus t₁ (⟨1, by simp [FGraph.loops]⟩ : Fin (CtGraphs.vertexLeft f).g.loops) (GE.withHard (⟨1, by simp [FGraph.loops]⟩ : Fin (CtGraphs.vertexLeft f).g.loops) bb lp 0) ε) atTop (𝓝 (L ε))) ∧
        (∀ ε : ℂ, ε.re < 1 → Tendsto (fun s : ℝ => (s : ℂ) * (GE.uvBarInputPlus t₁ (⟨1, by simp [FGraph.loops]⟩ : Fin (CtGraphs.vertexLeft f).g.loops) (GE.withHard (⟨1, by simp [FGraph.loops]⟩ : Fin (CtGraphs.vertexLeft f).g.loops) bb lp 0) ε s - L ε))
          atTop (𝓝 (A ε))) ∧
        ∀ ε : ℂ, ε.re < 1 → Tendsto (fun s : ℝ => (s : ℂ) * (GE.uvBarInputPlus t₁ (⟨1, by simp [FGraph.loops]⟩ : Fin (CtGraphs.vertexLeft f).g.loops) (GE.withHard (⟨1, by simp [FGraph.loops]⟩ : Fin (CtGraphs.vertexLeft f).g.loops) bb lp 0) ε s -
          GE.uvBarInputPlus t₂ (⟨1, by simp [FGraph.loops]⟩ : Fin (CtGraphs.vertexLeft f).g.loops) (GE.withHard (⟨1, by simp [FGraph.loops]⟩ : Fin (CtGraphs.vertexLeft f).g.loops) bb lp 0) ε s)) atTop (𝓝 0) :=
  vertexLeft_hbar_chain_ae f hR hl hb h₁ h₂ fun bb lp G =>
    vertexLeft_chain_three_limits_pt f hR hl hvb hinsb hresb hb hpdf hgn h₁ h₂ bb lp G

/-- **[R.15a.3.p3.h5zz77] The h5zz61 pair without `hbar`:** for `t₀, t₁ ∈ T_{0,3} b` and
`t₂ ∈ T_{0} t₀`, `uvSubValuePlusD D t₁ 1 = uvSubValuePlusD D t₂ 1` ([R.15a.3.p3.h5zz61] with
[R.15a.3.p3.h5zz77] `vertexLeft_hbar_chain`), for `Re ε < 1` (a neighbourhood of `0`, enough for the
`ε → 0` limit of p3). -/
theorem vertexLeft_chain_uvSubValueD_T1_loop (D : DimReg) (f : Fin th.nf)
    {b t₀ t₁ t₂ : GE.Term (CtGraphs.vertexLeft f)}
    (hR : GE.routing (CtGraphs.vertexLeft f) = some b.route) (hl : ∀ h, b.lsub h = GE.MomSub.id _)
    (hvb : ∀ v, b.vsub v = GE.MomSub.id _) (hinsb : ∀ h, b.ins h = 1) (hresb : ∀ e, b.res e = none)
    (hb : b.pairProj = []) (hpdf : b.kin.pdf = none) (hgn : b.gnum 4 ≠ .kGluon)
    (h₀ : t₀ ∈ (approxTerm {0, 3} b).support) (h₁ : t₁ ∈ (approxTerm {0, 3} b).support)
    (h₂ : t₂ ∈ (approxTerm {0} t₀).support) (ε : ℂ) (hε : ε.re < 1) :
    uvSubValuePlusD D t₁ (⟨1, by simp [FGraph.loops]⟩ : Fin (CtGraphs.vertexLeft f).g.loops) ε = uvSubValuePlusD D t₂ (⟨1, by simp [FGraph.loops]⟩ : Fin (CtGraphs.vertexLeft f).g.loops) ε := by
  obtain rfl : t₀ = t₁ := by
    have e₁ := (vertexLeft_approxTerm f b).2
    have h₀' := h₀
    have h₁' := h₁
    rw [e₁, Finsupp.support_single _ one_ne_zero, Finset.mem_singleton] at h₀' h₁'
    rw [h₀', h₁']
  exact vertexLeft_chain_uvSubValuePlusD_T1 D f h₀ h₀ h₂ _
    (vertexLeft_hbar_chain f hR hl hvb hinsb hresb hb hpdf hgn h₀ h₂) ε hε

/-- **[R.15a.3.p3.h5zz77]** The h5zz61 pair at every UV subtraction `e ∈ uvSubsOf` of the routing
(`e.loop = 1`, [R.15a.3.p3.h5zz52] `vertexLeft_uvSubsOf_loop`). -/
theorem vertexLeft_chain_uvSubValueD_T1_uvSubs (D : DimReg) (f : Fin th.nf)
    {b t₀ t₁ t₂ : GE.Term (CtGraphs.vertexLeft f)}
    (hR : GE.routing (CtGraphs.vertexLeft f) = some b.route) (hl : ∀ h, b.lsub h = GE.MomSub.id _)
    (hvb : ∀ v, b.vsub v = GE.MomSub.id _) (hinsb : ∀ h, b.ins h = 1) (hresb : ∀ e, b.res e = none)
    (hb : b.pairProj = []) (hpdf : b.kin.pdf = none) (hgn : b.gnum 4 ≠ .kGluon)
    (h₀ : t₀ ∈ (approxTerm {0, 3} b).support) (h₁ : t₁ ∈ (approxTerm {0, 3} b).support)
    (h₂ : t₂ ∈ (approxTerm {0} t₀).support) {e : GE.UVSub (CtGraphs.vertexLeft f)}
    (he : e ∈ GE.uvSubsOf b.route) (ε : ℂ) (hε : ε.re < 1) :
    uvSubValuePlusD D t₁ e.loop ε = uvSubValuePlusD D t₂ e.loop ε := by
  rw [vertexLeft_uvSubsOf_loop f hR he]
  exact vertexLeft_chain_uvSubValueD_T1_loop D f hR hl hvb hinsb hresb hb hpdf hgn h₀ h₁ h₂ ε hε

/-- **[R.15a.3.p3.h5zz78]** The hypotheses on `b` of [R.15a.3.p3.h5zz76]–[R.15a.3.p3.h5zz77] hold
for the base term `Term.base k R` with `k.pdf = none`. -/
theorem vertexLeft_base_chainHyps (f : Fin th.nf) (k : GE.Kin th.nf)
    (R : GE.MomentumRouting (CtGraphs.vertexLeft f)) (hpdf : k.pdf = none) :
    (∀ h, (GE.Term.base k R).lsub h = GE.MomSub.id _) ∧
      (∀ v, (GE.Term.base k R).vsub v = GE.MomSub.id _) ∧ (∀ h, (GE.Term.base k R).ins h = 1) ∧
      (GE.Term.base k R).pairProj = [] ∧ (GE.Term.base k R).kin.pdf = none ∧
      (GE.Term.base k R).gnum 4 ≠ .kGluon :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, rfl, hpdf, by simp [GE.Term.base]⟩

end DISFact
