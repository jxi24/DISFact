import DISFact.Assembly.Archive.UVPlusValues
import DISFact.Assembly.Archive.UVCancelVertexLeftHG

/-!
# R.15a.3.p3 (k = 2): plus components at the hard-cut kinematics, a.e. wrapper

[R.15a.3.p3.h5zz51] The hypotheses `h4`, `h2`, `h24` of [R.15a.3.p3.h5zz50] `vertexLeft_hx_hinj`
are conditions on plus components. Lines `2`, `4` keep the identity plus scale on every term of
the chain, so their plus components are `∑ⱼ cₕⱼ Lⱼ⁺ + q_h q⁺`; at the hard-cut kinematics
[GE.E14m] loop `1`'s plus component is the input one (only the hard loop's plus is replaced).
The excluded set is therefore two points in the plus component of the gluon loop.

**Archived 2026-12-23** (B99 A-4d): only about the old values in `(l⁺, l_T)` (`uvBarInputPlus` [R.15a.3.p2.v88b]), no longer the evaluator's.
-/

namespace DISFact

open MeasureTheory

/-- **[R.15a.3.p3.h5zz51] A.e. wrapper:** a property that holds for every outer variable `x`
off two points `a x`, `c x` of the inner real variable holds for a.e. inner variable, `μ`-a.e. -/
theorem ae_ae_of_ne_ne {α : Type*} [MeasurableSpace α] (μ : Measure α) (a c : α → ℝ)
    (P : α → ℝ → Prop) (hP : ∀ x lp, lp ≠ a x → lp ≠ c x → P x lp) :
    ∀ᵐ x ∂μ, ∀ᵐ lp : ℝ, P x lp := by
  refine Filter.Eventually.of_forall fun x => ?_
  have ha : ∀ᵐ lp : ℝ, lp ∉ ({a x} : Set ℝ) :=
    measure_eq_zero_iff_ae_notMem.mp (measure_singleton (μ := (volume : Measure ℝ)) (a x))
  have hc : ∀ᵐ lp : ℝ, lp ∉ ({c x} : Set ℝ) :=
    measure_eq_zero_iff_ae_notMem.mp (measure_singleton (μ := (volume : Measure ℝ)) (c x))
  exact (ha.and hc).mono fun lp h => hP x lp h.1 h.2

namespace GE

variable {nf : ℕ} {Γ : CutGraph nf}

/-- **[R.15a.3.p3.h5zz51]** At the hard-cut kinematics [GE.E14m] every loop other than the hard
loop keeps its input plus component. -/
theorem hardMap_fst_plus_of_ne (t : Term Γ) (dir : Fin Γ.g.loops → ℤ) (lsq : ℝ)
    (ℓ : LoopMomenta Γ) (m : FreeLoop t → ℝ) {k j : Fin Γ.g.loops} (hk : t.hardPlus = some k)
    (hj : j ≠ k) : ((hardMap t dir lsq ℓ m).1 j).plus = (ℓ j).1 := by
  simp only [hardMap, hk]
  split <;> simp [Function.update_of_ne hj, assembleD]

/-- **[R.15a.3.p3.h5zz51]** A line whose substitution has the identity plus scales has plus
component `∑ⱼ cₕⱼ Lⱼ⁺ + q_h q⁺`. -/
theorem propMom_plus_of_plusDiag (t : Term Γ) (h : Fin Γ.g.nH)
    (hd : ∀ j k, (t.lsub h j k).plus = if j = k then 1 else 0) (L : FullLoop Γ) :
    (t.propMom h L).plus =
      ∑ j, (t.route.loopCoeff h j : ℝ) * (L j).plus + (t.route.qCoeff h : ℝ) * t.kin.q.plus := by
  simp only [Term.propMom, lineMomentum, lcAdd, zlin, lcZsmul, MomSub.apply, CompScale.apply, hd,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- **[R.15a.3.p3.h5zz51]** The identity substitution has identity plus scales. -/
theorem MomSub.id_plus (j k : Fin Γ.g.loops) :
    (MomSub.id Γ j k).plus = if j = k then 1 else 0 := by
  by_cases hjk : j = k <;> simp [MomSub.id, hjk]

end GE

/-- **[R.15a.3.p3.h5zz51]** The hard-part substitution after the identity has identity plus
scales (the collinear projection keeps `k⁺`). -/
theorem hardSub_comp_id_plus {nf : ℕ} {Γ : CutGraph nf} (ρ : GE.MomentumRouting Γ)
    (A : Finset (Fin Γ.g.nV)) (j k : Fin Γ.g.loops) :
    ((hardSub ρ A).comp (GE.MomSub.id Γ) j k).plus = if j = k then 1 else 0 := by
  simp only [GE.MomSub.comp, GE.MomSub.id_plus, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, hardSub]
  by_cases hjk : j = k <;> simp [hjk, apply_ite GE.CompScale.plus, GE.CompScale.collinear]

variable {th : QCDTheory}

/-- **[R.15a.3.p3.h5zz51]** Sums over the two loops of `vertexLeft`. -/
theorem vertexLeft_sum_loops (f : Fin th.nf) (g : Fin (CtGraphs.vertexLeft f).g.loops → ℝ) :
    ∑ j, g j = g ⟨0, by simp [FGraph.loops]⟩ + g ⟨1, by simp [FGraph.loops]⟩ := by
  have hne : (⟨0, by simp [FGraph.loops]⟩ : Fin (CtGraphs.vertexLeft f).g.loops) ≠
      ⟨1, by simp [FGraph.loops]⟩ := fun h => by simp [Fin.ext_iff] at h
  rw [Fintype.sum_eq_add _ _ hne]
  rintro ⟨v, hv⟩ ⟨h0, h1⟩
  have hv2 : v < 2 := by simpa [FGraph.loops] using hv
  interval_cases v <;> simp_all

/-- **[R.15a.3.p3.h5zz51]** Loop `0`'s coefficients on lines `4` and `2`: `0` resp. `−1` (the target
line `0`–`3` carries `+ℓ₀` into vertex `3`, which leaves through `3 → 1`). -/
theorem vertexLeft_loopCoeff_zero_two_four (f : Fin th.nf)
    (R : GE.MomentumRouting (CtGraphs.vertexLeft f))
    (hc0 : R.coord ⟨0, by simp [FGraph.loops]⟩ = 1) (hc1 : R.coord ⟨1, by simp [FGraph.loops]⟩ = 4) :
    R.loopCoeff 4 ⟨0, by simp [FGraph.loops]⟩ = 0 ∧ R.loopCoeff 2 ⟨0, by simp [FGraph.loops]⟩ = -1 := by
  have c0 := congrFun (R.coord_loop ⟨0, by simp [FGraph.loops]⟩) ⟨0, by simp [FGraph.loops]⟩
  rw [hc0, Pi.single_eq_same] at c0
  have c1 := congrFun (R.coord_loop ⟨1, by simp [FGraph.loops]⟩) ⟨0, by simp [FGraph.loops]⟩
  rw [hc1, Pi.single_eq_of_ne (fun h => by simp [Fin.ext_iff] at h)] at c1
  have p0 := congrFun (R.pair_loop 0) ⟨0, by simp [FGraph.loops]⟩
  change R.loopCoeff 3 _ = -R.loopCoeff 0 _ at p0
  have e0 := congrFun (R.cons_loop 0) ⟨0, by simp [FGraph.loops]⟩
  have e3 := congrFun (R.cons_loop 3) ⟨0, by simp [FGraph.loops]⟩
  simp (config := {decide := true}) [FGraph.halfEdgesAt, Finset.sum_filter, Fin.sum_univ_succ]
    at e0 e3
  exact ⟨c1, by omega⟩

/-- **[R.15a.3.p3.h5zz51]** Lines `2`, `4` (one end at `3 ∈ {0, 3}`) keep their substitution under
`approxTerm {0, 3}`. -/
theorem vertexLeft_approxTerm_lsub_two_four (f : Fin th.nf) (t : GE.Term (CtGraphs.vertexLeft f))
    (u : GE.Term (CtGraphs.vertexLeft f)) (hu : u ∈ (approxTerm {0, 3} t).support)
    (h : Fin 12) (hh : h ∈ ({2, 4} : Finset (Fin 12))) : u.lsub h = t.lsub h := by
  have hin : ¬((CtGraphs.vertexLeft f).g.vtx h ∉ ({0, 3} : Finset (Fin 5)) ∧
      (CtGraphs.vertexLeft f).g.vtx ((CtGraphs.vertexLeft f).g.pair h) ∉
        ({0, 3} : Finset (Fin 5))) := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hh
    rcases hh with rfl | rfl <;> simp (config := {decide := true})
  rw [approxTerm_support_lsub _ t u hu]
  simp only [momProj]
  exact if_neg hin

/-- **[R.15a.3.p3.h5zz51]** For `t₀ ∈ approxTerm {0} b` (`b` with identity substitutions), lines
`2`, `4` carry `hardSub b.route {0}` after the identity: identity plus scales. -/
theorem vertexLeft_lsub_plus_approx0 (f : Fin th.nf) (b : GE.Term (CtGraphs.vertexLeft f))
    (hl : ∀ h, b.lsub h = GE.MomSub.id _) (t₀ : GE.Term (CtGraphs.vertexLeft f))
    (h₀ : t₀ ∈ (approxTerm {0} b).support) (h : Fin 12) (hh : h ∈ ({2, 4} : Finset (Fin 12)))
    (j k : Fin (CtGraphs.vertexLeft f).g.loops) :
    (t₀.lsub h j k).plus = if j = k then 1 else 0 := by
  have hout : (CtGraphs.vertexLeft f).g.vtx h ∉ ({0} : Finset (Fin 5)) ∧
      (CtGraphs.vertexLeft f).g.vtx ((CtGraphs.vertexLeft f).g.pair h) ∉ ({0} : Finset (Fin 5)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hh
    rcases hh with rfl | rfl <;> simp (config := {decide := true})
  rw [approxTerm_support_lsub _ b t₀ h₀]
  simp only [momProj]
  rw [if_pos hout, hl h]
  exact hardSub_comp_id_plus _ _ j k

/-- **[R.15a.3.p3.h5zz51] Plus components of lines `4`, `2`** on a term of `approxTerm {0, 3} t`
(canonical coordinates, identity plus scales on lines `2`, `4` of `t`): `p₄⁺ = L₁⁺ + q₄ q⁺` and
`p₂⁺ + p₄⁺ = −L₀⁺ + (q₂ + q₄) q⁺` at any momenta `L`. -/
theorem vertexLeft_plus_two_four (f : Fin th.nf) (t : GE.Term (CtGraphs.vertexLeft f))
    (hc0 : t.route.coord ⟨0, by simp [FGraph.loops]⟩ = 1)
    (hc1 : t.route.coord ⟨1, by simp [FGraph.loops]⟩ = 4)
    (hd : ∀ h ∈ ({2, 4} : Finset (Fin 12)), ∀ j k, (t.lsub h j k).plus = if j = k then 1 else 0)
    (u : GE.Term (CtGraphs.vertexLeft f)) (hu : u ∈ (approxTerm {0, 3} t).support)
    (L : GE.FullLoop (CtGraphs.vertexLeft f)) :
    (u.factorTerm.propMom 4 L).plus =
        (L ⟨1, by simp [FGraph.loops]⟩).plus + (t.route.qCoeff 4 : ℝ) * u.factorTerm.kin.q.plus ∧
      (u.factorTerm.propMom 2 L).plus + (u.factorTerm.propMom 4 L).plus =
        -(L ⟨0, by simp [FGraph.loops]⟩).plus +
          ((t.route.qCoeff 2 : ℝ) + (t.route.qCoeff 4 : ℝ)) * u.factorTerm.kin.q.plus := by
  have hr := (approxTerm_support_fields _ t u hu).1
  have hd' : ∀ h ∈ ({2, 4} : Finset (Fin 12)), ∀ j k,
      (u.factorTerm.lsub h j k).plus = if j = k then 1 else 0 := by
    intro h hh j k
    change (u.lsub h j k).plus = _
    rw [vertexLeft_approxTerm_lsub_two_four f t u hu h hh]
    exact hd h hh j k
  have e4 := GE.propMom_plus_of_plusDiag u.factorTerm 4 (hd' 4 (by decide)) L
  have e2 := GE.propMom_plus_of_plusDiag u.factorTerm 2 (hd' 2 (by decide)) L
  change u.route = t.route at hr
  change _ = ∑ j, (u.route.loopCoeff 4 j : ℝ) * _ + (u.route.qCoeff 4 : ℝ) * _ at e4
  change _ = ∑ j, (u.route.loopCoeff 2 j : ℝ) * _ + (u.route.qCoeff 2 : ℝ) * _ at e2
  rw [hr, vertexLeft_sum_loops] at e4 e2
  obtain ⟨c4, c2⟩ := vertexLeft_loopCoeff_two_four f t.route hc0 hc1
  obtain ⟨d4, d2⟩ := vertexLeft_loopCoeff_zero_two_four f t.route hc0 hc1
  rw [c4, d4] at e4
  rw [c2, d2] at e2
  refine ⟨by rw [e4]; push_cast; ring, by rw [e4, e2]; push_cast; ring⟩

/-- **[R.15a.3.p3.h5zz51]** The hard-part substitution after the identity, when every loop flows
into `A`: each loop keeps only its plus component. -/
theorem hardSub_comp_id_apply_of_all {nf : ℕ} {Γ : CutGraph nf} (ρ : GE.MomentumRouting Γ)
    (A : Finset (Fin Γ.g.nV)) (hin : ∀ j, j ∈ inflowLoops ρ A) (L : GE.FullLoop Γ)
    (j : Fin Γ.g.loops) :
    ((hardSub ρ A).comp (GE.MomSub.id Γ)).apply L j = ⟨(L j).plus, 0, 0⟩ := by
  rw [GE.MomSub.apply_comp, GE.MomSub.id_apply]
  simp [GE.MomSub.apply, hardSub, hin, GE.CompScale.apply, GE.CompScale.collinear, apply_ite,
    ite_smul, Finset.sum_ite_eq]

/-- **[R.15a.3.p3.h5zz51] The hard cut line `7` on `t₁ ∈ approxTerm {0, 3} b`** (`b` with identity
substitutions, canonical coordinates) sees only `ℓ₀⁺` and `q`: `p₇ = (−L₀⁺ + q₇ q⁺, q₇ q⁻, q₇ q_T)`. -/
theorem vertexLeft_propMom_seven (f : Fin th.nf) (b : GE.Term (CtGraphs.vertexLeft f))
    (hc0 : b.route.coord ⟨0, by simp [FGraph.loops]⟩ = 1)
    (hc1 : b.route.coord ⟨1, by simp [FGraph.loops]⟩ = 4)
    (hl : ∀ h, b.lsub h = GE.MomSub.id _) (t₁ : GE.Term (CtGraphs.vertexLeft f))
    (h₁ : t₁ ∈ (approxTerm {0, 3} b).support) (L : GE.FullLoop (CtGraphs.vertexLeft f)) :
    t₁.factorTerm.propMom 7 L =
      ⟨-(L ⟨0, by simp [FGraph.loops]⟩).plus + (b.route.qCoeff 7 : ℝ) * t₁.factorTerm.kin.q.plus,
        (b.route.qCoeff 7 : ℝ) * t₁.factorTerm.kin.q.minus,
        (b.route.qCoeff 7 : ℝ) • t₁.factorTerm.kin.q.perp⟩ := by
  have hr := (approxTerm_support_fields _ b t₁ h₁).1
  have hout : (CtGraphs.vertexLeft f).g.vtx 7 ∉ ({0, 3} : Finset (Fin 5)) ∧
      (CtGraphs.vertexLeft f).g.vtx ((CtGraphs.vertexLeft f).g.pair 7) ∉ ({0, 3} : Finset (Fin 5)) := by
    simp (config := {decide := true})
  have hl7 : t₁.lsub 7 = (hardSub b.route {0, 3}).comp (GE.MomSub.id _) := by
    rw [approxTerm_support_lsub _ b t₁ h₁]
    simp only [momProj]
    rw [if_pos hout, hl 7]
  have c70 := GE.vertexLeft_loopCoeff_seven f b.route hc0
  have c71 := vertexLeft_loopCoeff_one_eq_zero f b.route hc0 7 (by decide)
  have ha := hardSub_comp_id_apply_of_all b.route {0, 3}
    (vertexLeft_mem_inflowLoops f b.route hc0 hc1) L
  change GE.lineMomentum t₁.route t₁.factorTerm.kin.q 7 ((t₁.lsub 7).apply L) = _
  rw [hl7, hr]
  simp only [GE.lineMomentum, GE.lcAdd, GE.zlin, GE.lcZsmul, ha, mul_zero, smul_zero,
    Finset.sum_const_zero, zero_add]
  rw [vertexLeft_sum_loops f, c70, c71]
  push_cast
  ring_nf

/-- **[R.15a.3.p3.h5zz51] `k̂⁺` is a constant:** at the hard-cut kinematics [GE.E14m] of
`t₁ ∈ approxTerm {0, 3} b` the hard loop's plus component does not depend on the input momenta,
the free minus components or the direction and `l_reg²` (line `7` sees `q` only, `ltCoeff 7 = 0`). -/
theorem vertexLeft_hardMap_plus_zero_const (f : Fin th.nf) (b : GE.Term (CtGraphs.vertexLeft f))
    (hc0 : b.route.coord ⟨0, by simp [FGraph.loops]⟩ = 1)
    (hc1 : b.route.coord ⟨1, by simp [FGraph.loops]⟩ = 4)
    (hl : ∀ h, b.lsub h = GE.MomSub.id _) (t₁ : GE.Term (CtGraphs.vertexLeft f))
    (h₁ : t₁ ∈ (approxTerm {0, 3} b).support)
    (hk : t₁.hardPlus = some ⟨0, by simp [FGraph.loops]⟩)
    {i : Fin (GE.cutReps (Γ := CtGraphs.vertexLeft f)).length}
    (hi : GE.hardCut t₁ ⟨0, by simp [FGraph.loops]⟩ = some i)
    (dir dir' : Fin (CtGraphs.vertexLeft f).g.loops → ℤ) (lsq lsq' : ℝ)
    (ℓ ℓ' : LoopMomenta (CtGraphs.vertexLeft f)) (m : GE.FreeLoop t₁ → ℝ)
    (m' : GE.FreeLoop t₁ → ℝ) :
    ((GE.hardMap t₁ dir lsq ℓ m).1 ⟨0, by simp [FGraph.loops]⟩).plus =
      ((GE.hardMap t₁ dir' lsq' ℓ' m').1 ⟨0, by simp [FGraph.loops]⟩).plus := by
  have hg : (GE.cutReps (Γ := CtGraphs.vertexLeft f)).get i = 7 := by
    have key : ∀ x ∈ GE.cutReps (Γ := CtGraphs.vertexLeft f), x = 7 := by
      rw [GE.vertexLeft_cutReps f]; simp
    exact key _ (List.get_mem _ _)
  have hr := (approxTerm_support_fields _ b t₁ h₁).1
  have hl7 : t₁.lsub 7 = (hardSub b.route {0, 3}).comp (GE.MomSub.id _) := by
    have hout : (CtGraphs.vertexLeft f).g.vtx 7 ∉ ({0, 3} : Finset (Fin 5)) ∧
        (CtGraphs.vertexLeft f).g.vtx ((CtGraphs.vertexLeft f).g.pair 7) ∉
          ({0, 3} : Finset (Fin 5)) := by
      simp (config := {decide := true})
    rw [approxTerm_support_lsub _ b t₁ h₁]
    simp only [momProj]
    rw [if_pos hout, hl 7]
  have hlt : ∀ d, GE.ltCoeff t₁ d 7 = 0 := by
    intro d
    have hcomp : (hardSub b.route {0, 3}).comp (GE.MomSub.id _) = hardSub b.route {0, 3} := by
      funext j k
      simp [GE.MomSub.comp, GE.MomSub.id, apply_ite GE.CompScale.plus,
        apply_ite GE.CompScale.minus, apply_ite GE.CompScale.perp]
    rw [GE.ltCoeff_of_hardSub t₁ d 7 b.route {0, 3} (by rw [hl7, hcomp])]
    simp [vertexLeft_mem_inflowLoops f b.route hc0 hc1]
  have hp := vertexLeft_propMom_seven f b hc0 hc1 hl t₁ h₁
  simp only [GE.hardMap, hk, hi, hg, hlt, hp, Function.update_self, Complex.zero_re, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, sub_zero]

end DISFact
