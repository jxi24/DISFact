import DISFact.Assembly.Archive.UVPlusValues
import DISFact.Assembly.Archive.UVCancelVertexLeftAntiHG
import DISFact.Assembly.Archive.UVCancelVertexLeftAE

/-!
# [R.15a.3.p3] Plus components on the antiquark graph, a.e. wrapper inputs (B62, route (Q))

[R.15a.3.p3.h5zz51] over `vertexLeftQ a f` where only the graph structure is used, and on the
antiquark graph `vertexLeftQ true f` for the den lines `6`, `4`: `p₄⁺ = L₁⁺ + q₄ q⁺` and
`p₆⁺ − p₄⁺ = L₀⁺ + (q₆ − q₄) q⁺`, so `h4`, `h6`, `h64` of `antiVertexLeft_hx_hinj` exclude two
points of the gluon loop's plus component and one of loop `0`'s, as on `vertexLeft`.

**Archived 2026-12-23** (B99 A-4d): only about the old values in `(l⁺, l_T)` (`uvBarInputPlus` [R.15a.3.p2.v88b]), no longer the evaluator's.
-/

namespace DISFact

open MeasureTheory

variable {th : QCDTheory}

/-- **[R.15a.3.p3.h5zz51]** Over `Q`: sums over the two loops of `vertexLeftQ a f`. -/
theorem vertexLeftQ_sum_loops (a : Bool) (f : Fin th.nf) (g : Fin (CtGraphs.vertexLeftQ a f).g.loops → ℝ) :
    ∑ j, g j = g ⟨0, by simp [FGraph.loops]⟩ + g ⟨1, by simp [FGraph.loops]⟩ :=
  vertexLeft_sum_loops f g

/-- **[R.15a.3.p3.h5zz51]** Antiquark graph: loop `0`'s coefficients on lines `4` and `6`: `0`
resp. `+1` (`vertexLeft_loopCoeff_zero_two_four` on the transported routing). -/
theorem antiVertexLeft_loopCoeff_zero_six_four (f : Fin th.nf) (R : GE.MomentumRouting (CtGraphs.vertexLeftQ true f))
    (hc0 : R.coord ⟨0, by simp [FGraph.loops]⟩ = 1) (hc1 : R.coord ⟨1, by simp [FGraph.loops]⟩ = 4) :
    R.loopCoeff 4 ⟨0, by simp [FGraph.loops]⟩ = 0 ∧ R.loopCoeff 6 ⟨0, by simp [FGraph.loops]⟩ = 1 := by
  obtain ⟨c4, c2⟩ := vertexLeft_loopCoeff_zero_two_four f
    (CtGraphs.routingOfFieldMap (CtGraphs.vertexLeft f) _ R) hc0 hc1
  have p2 := congrFun (R.pair_loop 2) ⟨0, by simp [FGraph.loops]⟩
  change R.loopCoeff 6 _ = -R.loopCoeff 2 _ at p2
  exact ⟨c4, by rw [p2, neg_eq_iff_eq_neg]; exact c2⟩

/-- **[R.15a.3.p3.h5zz51]** Over `Q`: lines `2`, `4`, `6` (one end at `3 ∈ {0, 3}`) keep their
substitution under `approxTerm {0, 3}`. -/
theorem vertexLeftQ_approxTerm_lsub_two_four (a : Bool) (f : Fin th.nf) (t : GE.Term (CtGraphs.vertexLeftQ a f))
    (u : GE.Term (CtGraphs.vertexLeftQ a f)) (hu : u ∈ (approxTerm {0, 3} t).support)
    (h : Fin (CtGraphs.vertexLeftQ a f).g.nH) (hh : h ∈ ({2, 4, 6} : Finset (Fin (CtGraphs.vertexLeftQ a f).g.nH))) :
    u.lsub h = t.lsub h := by
  have hin : ¬((CtGraphs.vertexLeftQ a f).g.vtx h ∉ ({0, 3} : Finset (Fin 5)) ∧
      (CtGraphs.vertexLeftQ a f).g.vtx ((CtGraphs.vertexLeftQ a f).g.pair h) ∉ ({0, 3} : Finset (Fin 5))) := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hh
    rcases hh with rfl | rfl | rfl <;> simp (config := {decide := true})
  rw [approxTerm_support_lsub _ t u hu]
  simp only [momProj]
  exact if_neg hin

/-- **[R.15a.3.p3.h5zz51]** Over `Q`: for `t₀ ∈ approxTerm {0} b` (`b` with identity
substitutions), lines `2`, `4`, `6` have identity plus scales. -/
theorem vertexLeftQ_lsub_plus_approx0 (a : Bool) (f : Fin th.nf) (b : GE.Term (CtGraphs.vertexLeftQ a f))
    (hl : ∀ h, b.lsub h = GE.MomSub.id _) (t₀ : GE.Term (CtGraphs.vertexLeftQ a f))
    (h₀ : t₀ ∈ (approxTerm {0} b).support) (h : Fin (CtGraphs.vertexLeftQ a f).g.nH)
    (hh : h ∈ ({2, 4, 6} : Finset (Fin (CtGraphs.vertexLeftQ a f).g.nH))) (j k : Fin (CtGraphs.vertexLeftQ a f).g.loops) :
    (t₀.lsub h j k).plus = if j = k then 1 else 0 := by
  have hout : (CtGraphs.vertexLeftQ a f).g.vtx h ∉ ({0} : Finset (Fin 5)) ∧
      (CtGraphs.vertexLeftQ a f).g.vtx ((CtGraphs.vertexLeftQ a f).g.pair h) ∉ ({0} : Finset (Fin 5)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hh
    rcases hh with rfl | rfl | rfl <;> simp (config := {decide := true})
  rw [approxTerm_support_lsub _ b t₀ h₀]
  simp only [momProj]
  rw [if_pos hout, hl h]
  exact hardSub_comp_id_plus _ _ j k

/-- **[R.15a.3.p3.h5zz51] Plus components of lines `4`, `6` on the antiquark graph** on a term of
`approxTerm {0, 3} t` (canonical coordinates, identity plus scales on lines `6`, `4` of `t`):
`p₄⁺ = L₁⁺ + q₄ q⁺` and `p₆⁺ − p₄⁺ = L₀⁺ + (q₆ − q₄) q⁺`. -/
theorem antiVertexLeft_plus_six_four (f : Fin th.nf) (t : GE.Term (CtGraphs.vertexLeftQ true f))
    (hc0 : t.route.coord ⟨0, by simp [FGraph.loops]⟩ = 1) (hc1 : t.route.coord ⟨1, by simp [FGraph.loops]⟩ = 4)
    (hd : ∀ h ∈ ({6, 4} : Finset (Fin (CtGraphs.vertexLeftQ true f).g.nH)), ∀ j k,
      (t.lsub h j k).plus = if j = k then 1 else 0)
    (u : GE.Term (CtGraphs.vertexLeftQ true f)) (hu : u ∈ (approxTerm {0, 3} t).support)
    (L : GE.FullLoop (CtGraphs.vertexLeftQ true f)) :
    (u.factorTerm.propMom 4 L).plus =
        (L ⟨1, by simp [FGraph.loops]⟩).plus + (t.route.qCoeff 4 : ℝ) * u.factorTerm.kin.q.plus ∧
      (u.factorTerm.propMom 6 L).plus - (u.factorTerm.propMom 4 L).plus =
        (L ⟨0, by simp [FGraph.loops]⟩).plus +
          ((t.route.qCoeff 6 : ℝ) - (t.route.qCoeff 4 : ℝ)) * u.factorTerm.kin.q.plus := by
  have hr := (approxTerm_support_fields _ t u hu).1
  have m6 : (6 : Fin (CtGraphs.vertexLeftQ true f).g.nH) ∈ ({6, 4} : Finset (Fin (CtGraphs.vertexLeftQ true f).g.nH)) :=
    Finset.mem_insert_self _ _
  have m4 : (4 : Fin (CtGraphs.vertexLeftQ true f).g.nH) ∈ ({6, 4} : Finset (Fin (CtGraphs.vertexLeftQ true f).g.nH)) :=
    Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have hd' : ∀ h ∈ ({6, 4} : Finset (Fin (CtGraphs.vertexLeftQ true f).g.nH)), ∀ j k,
      (u.factorTerm.lsub h j k).plus = if j = k then 1 else 0 := by
    intro h hh j k
    change (u.lsub h j k).plus = _
    have hh' : h ∈ ({2, 4, 6} : Finset (Fin (CtGraphs.vertexLeftQ true f).g.nH)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hh ⊢
      rcases hh with rfl | rfl <;> simp
    rw [vertexLeftQ_approxTerm_lsub_two_four true f t u hu h hh']
    exact hd h hh j k
  have e4 := GE.propMom_plus_of_plusDiag u.factorTerm 4 (hd' 4 m4) L
  have e6 := GE.propMom_plus_of_plusDiag u.factorTerm 6 (hd' 6 m6) L
  change u.route = t.route at hr
  change _ = ∑ j, (u.route.loopCoeff 4 j : ℝ) * _ + (u.route.qCoeff 4 : ℝ) * _ at e4
  change _ = ∑ j, (u.route.loopCoeff 6 j : ℝ) * _ + (u.route.qCoeff 6 : ℝ) * _ at e6
  rw [hr, vertexLeftQ_sum_loops] at e4 e6
  obtain ⟨c4, c6⟩ := antiVertexLeft_loopCoeff_six_four f t.route hc0 hc1
  obtain ⟨d4, d6⟩ := antiVertexLeft_loopCoeff_zero_six_four f t.route hc0 hc1
  rw [c4, d4] at e4
  rw [c6, d6] at e6
  refine ⟨by rw [e4]; push_cast; ring, by rw [e4, e6]; push_cast; ring⟩

/-- **[R.15a.3.p3.h5zz51] The hard cut line `7` over `Q`** on `t₁ ∈ approxTerm {0, 3} b` (`b` with
identity substitutions, canonical coordinates): `p₇ = (−L₀⁺ + q₇ q⁺, q₇ q⁻, q₇ q_T)`. -/
theorem vertexLeftQ_propMom_seven (a : Bool) (f : Fin th.nf) (b : GE.Term (CtGraphs.vertexLeftQ a f))
    (hc0 : b.route.coord ⟨0, by simp [FGraph.loops]⟩ = 1)
    (hl : ∀ h, b.lsub h = GE.MomSub.id _) (t₁ : GE.Term (CtGraphs.vertexLeftQ a f))
    (h₁ : t₁ ∈ (approxTerm {0, 3} b).support) (L : GE.FullLoop (CtGraphs.vertexLeftQ a f)) :
    t₁.factorTerm.propMom 7 L =
      ⟨-(L ⟨0, by simp [FGraph.loops]⟩).plus + (b.route.qCoeff 7 : ℝ) * t₁.factorTerm.kin.q.plus,
        (b.route.qCoeff 7 : ℝ) * t₁.factorTerm.kin.q.minus,
        (b.route.qCoeff 7 : ℝ) • t₁.factorTerm.kin.q.perp⟩ := by
  have hr := (approxTerm_support_fields _ b t₁ h₁).1
  have hout : (CtGraphs.vertexLeftQ a f).g.vtx 7 ∉ ({0, 3} : Finset (Fin 5)) ∧
      (CtGraphs.vertexLeftQ a f).g.vtx ((CtGraphs.vertexLeftQ a f).g.pair 7) ∉ ({0, 3} : Finset (Fin 5)) := by
    simp (config := {decide := true})
  have hl7 : t₁.lsub 7 = (hardSub b.route {0, 3}).comp (GE.MomSub.id _) := by
    rw [approxTerm_support_lsub _ b t₁ h₁]
    simp only [momProj]
    rw [if_pos hout, hl 7]
  have c70 := GE.vertexLeftQ_loopCoeff_seven a f b.route hc0
  have c71 := vertexLeft_loopCoeff_one_eq_zero f
    (CtGraphs.routingOfFieldMap (CtGraphs.vertexLeft f) _ b.route) hc0 7 (by decide)
  have ha := hardSub_comp_id_apply_of_all b.route {0, 3}
    (fun j => by rw [CtGraphs.inflowLoops_vertexLeftQ_targetVertex a f b.route];
                 exact Finset.mem_univ j) L
  change GE.lineMomentum t₁.route t₁.factorTerm.kin.q 7 ((t₁.lsub 7).apply L) = _
  rw [hl7, hr]
  simp only [GE.lineMomentum, GE.lcAdd, GE.zlin, GE.lcZsmul, ha, mul_zero, smul_zero,
    Finset.sum_const_zero, zero_add]
  rw [vertexLeftQ_sum_loops a f]
  change _ = (⟨-(L ⟨0, by simp [FGraph.loops]⟩).plus + _, _, _⟩ : LC)
  rw [c70, show b.route.loopCoeff 7 ⟨1, by simp [FGraph.loops]⟩ = 0 from c71]
  push_cast
  ring_nf

/-- **[R.15a.3.p3.h5zz51] `k̂⁺` is a constant over `Q`** (as `vertexLeft_hardMap_plus_zero_const`). -/
theorem vertexLeftQ_hardMap_plus_zero_const (a : Bool) (f : Fin th.nf) (b : GE.Term (CtGraphs.vertexLeftQ a f))
    (hc0 : b.route.coord ⟨0, by simp [FGraph.loops]⟩ = 1)
    (hl : ∀ h, b.lsub h = GE.MomSub.id _) (t₁ : GE.Term (CtGraphs.vertexLeftQ a f))
    (h₁ : t₁ ∈ (approxTerm {0, 3} b).support)
    (hk : t₁.hardPlus = some ⟨0, by simp [FGraph.loops]⟩)
    {i : Fin (GE.cutReps (Γ := CtGraphs.vertexLeftQ a f)).length}
    (hi : GE.hardCut t₁ ⟨0, by simp [FGraph.loops]⟩ = some i)
    (dir dir' : Fin (CtGraphs.vertexLeftQ a f).g.loops → ℤ) (lsq lsq' : ℝ)
    (ℓ ℓ' : LoopMomenta (CtGraphs.vertexLeftQ a f)) (m : GE.FreeLoop t₁ → ℝ)
    (m' : GE.FreeLoop t₁ → ℝ) :
    ((GE.hardMap t₁ dir lsq ℓ m).1 ⟨0, by simp [FGraph.loops]⟩).plus =
      ((GE.hardMap t₁ dir' lsq' ℓ' m').1 ⟨0, by simp [FGraph.loops]⟩).plus := by
  have hg : (GE.cutReps (Γ := CtGraphs.vertexLeftQ a f)).get i = 7 := GE.vertexLeftQ_cutReps_get a f i
  have hl7 : t₁.lsub 7 = (hardSub b.route {0, 3}).comp (GE.MomSub.id _) := by
    have hout : (CtGraphs.vertexLeftQ a f).g.vtx 7 ∉ ({0, 3} : Finset (Fin 5)) ∧
        (CtGraphs.vertexLeftQ a f).g.vtx ((CtGraphs.vertexLeftQ a f).g.pair 7) ∉ ({0, 3} : Finset (Fin 5)) := by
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
    simp [CtGraphs.inflowLoops_vertexLeftQ_targetVertex a f b.route]
  have hp := vertexLeftQ_propMom_seven a f b hc0 hl t₁ h₁
  simp only [GE.hardMap, hk, hi, hg, hlt, hp, Function.update_self, Complex.zero_re, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, sub_zero]

end DISFact
