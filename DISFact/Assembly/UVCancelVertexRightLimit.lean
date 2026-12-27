import DISFact.Assembly.UVCancelVertexRightHard
import DISFact.Assembly.UVCancelVertexLeftLimit

/-!
# [R.15a.3.p3] `T₁V`/`T₀T₁V` on `vertexRightQ a f`: `η`-limit and transverse coefficients (B62 stretch 16)

Mirror copy (route (R3)) of `UVCancelVertexLeftLimit.lean`. On `vertexRight` the target line at vertex
`3` is `0`–`3` (half-edge `2`), the other lines at `3` are `3`–`2` (half-edge `3`; the quark chain reads it
at `10`) and the gluon `3`–`4` (half-edge `4`).
-/

namespace DISFact

open Chain

variable {nf : ℕ} {th : QCDTheory}

set_option maxHeartbeats 1600000 in
/-- **[R.15a.3.p3.h5zz94] The `η → 0` limit of the `T₀T₁V` hard matrix on `vertexRightQ a f`** (mirror of
[R.15a.3.p3.h5zz2]; [R.15a.3.p3.h5zz91], [R.15a.3.p3.h5zz92]): continuous at `η = 0` off
`den(propMom (cond a 11 7)) = 0`, `den(propMom (cond a 3 10)) = 0`. -/
theorem vertexRightQ_hard_T0T1V_continuousAt (a : Bool) (f : Fin th.nf)
    (t : GE.Term (CtGraphs.vertexRightQ a f))
    (H : GE.HardSplit (CtGraphs.vertexRightQ a f)) (hx : H.extra = false) (d c : ℂ) (k : LC)
    (hins : ∀ h, t.ins h = 1) (hres : ∀ e, t.res e = none) (h7 : GE.ltCoeff t H.dir (cond a 11 7) = 0) (h5 : GE.ltCoeff t H.dir 5 = 0)
    (hd7 : GE.sqD t H (cond a 11 7) ≠ 0) (hd10 : GE.sqD t H (cond a 3 10) ≠ 0) (pm : GE.PhotonMode) :
    ContinuousAt (fun η : ℝ => GE.flatMatD H d ((GE.elemSlice (GE.chainElemsD t H η pm
        (cond a [1, 3, 11, 8, 6] [0, 5, 7, 10, 2])
        [(4, (c, .lin [(1, [Chain.Atom.vec (GE.cvec wilsonDir)])],
          .lin (GE.fsmul (-1) (GE.momLine t H 4 k))))]) 1 7).foldr GE.fmul GE.fone)) 0 := by
  have c7 := feynmanDenom_inv_continuousAt false _ hd7
  have c10 := feynmanDenom_inv_continuousAt false _ hd10
  cases a <;> cases pm
  · simp only [Bool.cond_false, vertexRight_hard_T0T1V f t H hx _ d c k hins hres h7 h5]
    exact continuousAt_hard_shape2 _ _ c7 c10 _ _ _ _ _ _ _ _ _
  · simp only [Bool.cond_false, vertexRight_hard_T0T1V_momenta f t H hx _ d c k hins hres h7 h5]
    exact continuousAt_hard_shape2 _ _ c7 c10 _ _ _ _ _ _ _ _ _
  · simp only [Bool.cond_true, antiVertexRight_hard_T0T1V f t H hx _ d c k hins hres h7 h5]
    exact continuousAt_hard_shape2 _ _ c7 c10 _ _ _ _ _ _ _ _ _
  · simp only [Bool.cond_true, antiVertexRight_hard_T0T1V_momenta f t H hx _ d c k hins hres h7 h5]
    exact continuousAt_hard_shape2 _ _ c7 c10 _ _ _ _ _ _ _ _ _

namespace CtGraphs

/-- **[R.15a.3.p3.h5zz95] Inflow loops of the target on `vertexRightQ a f`** (mirror of [R.15a.3.p3.h4z9];
both flavours): the loops in the momentum of the target line `0`–`3` (half-edge `2`). -/
theorem inflowLoops_vertexRightQ_target {nf : ℕ} (a : Bool) (f : Fin nf)
    (R : GE.MomentumRouting (vertexRightQ a f)) :
    inflowLoops R {0} = Finset.univ.filter fun j => R.loopCoeff 2 j ≠ 0 := by
  have hA : hardAttach (vertexRightQ a f) {0} = {2, 6} := by
    ext h; fin_cases h <;> simp [hardAttach]
  ext j
  have c0 : R.loopCoeff 0 j + R.loopCoeff 1 j = 0 := by
    have h := congrFun (R.cons_loop 0) j
    simp only [FGraph.halfEdgesAt, Finset.sum_apply, Finset.sum_filter, Fin.sum_univ_succ,
      Fin.sum_univ_zero] at h
    simp at h
    exact h
  have p0 : R.loopCoeff 6 j = -R.loopCoeff 0 j := congrFun (R.pair_loop 0) j
  have p1 : R.loopCoeff 2 j = -R.loopCoeff 1 j := congrFun (R.pair_loop 1) j
  have h6 : R.loopCoeff 6 j = -R.loopCoeff 2 j := by rw [p0, p1]; linarith
  simp only [inflowLoops, hA, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton, exists_eq_or_imp, exists_eq_left, h6, neg_ne_zero, or_self]

end CtGraphs

/-- **[R.15a.3.p3.h5zz96] `ltCoeff 3 = −ltCoeff 4` on `T₀T₁V`** (mirror of [R.15a.3.p3.h5zz4]; `vertexRightQ a f`, both flavours: the routing data are field-independent; base term without
projection and without line substitutions, [R.15a.3.p3.h5s]): the lines `3`–`1` (`2`) and `3`–`4`
(`4`) carry the target projection `hardSub {0}`, which removes the loops of the target line `0`–`3`
([R.15a.3.p3.h5zz95]); on the other loops conservation at vertex `3` gives opposite coefficients. -/
theorem vertexRightQ_ltCoeff_T0T1V (a : Bool) (f : Fin th.nf)
    {b t₀ t₁ t₂ : GE.Term (CtGraphs.vertexRightQ a f)}
    (hb : b.pairProj = []) (hbl : ∀ h, b.lsub h = GE.MomSub.id _)
    (h₀ : t₀ ∈ (approxTerm {0} b).support)
    (h₁ : t₁ ∈ (approxTerm {0, 3} b).support) (h₂ : t₂ ∈ (approxTerm {0, 3} t₀).support)
    (dir : Fin (CtGraphs.vertexRightQ a f).g.loops → ℤ) :
    GE.ltCoeff t₂ dir 3 = -GE.ltCoeff t₂ dir 4 := by
  have e := vertexRightQ_nested_term a f hb h₀ h₁ h₂
  have l1 := (approxTerm_support_subs _ b t₁ h₁).2
  obtain ⟨r0, -⟩ := approxTerm_support_fields _ b t₀ h₀
  obtain ⟨r1, -⟩ := approxTerm_support_fields _ b t₁ h₁
  obtain ⟨r2, -⟩ := approxTerm_support_fields _ t₀ t₂ h₂
  have hcid : ∀ σ : GE.MomSub (CtGraphs.vertexRightQ a f), σ.comp (GE.MomSub.id _) = σ := by
    intro σ; funext j k
    simp [GE.MomSub.comp, GE.MomSub.id, apply_ite GE.CompScale.plus, apply_ite GE.CompScale.minus,
      apply_ite GE.CompScale.perp]
  have s : ∀ h ∈ ({3, 4} : Finset (Fin (CtGraphs.vertexRightQ a f).g.nH)), t₂.lsub h = hardSub b.route {0} := by
    intro h hh
    have : t₁.lsub h = GE.MomSub.id _ := by
      rw [l1]; simp at hh; rcases hh with rfl | rfl <;> simp [momProj, hbl]
    rw [e]; simp at hh; rcases hh with rfl | rfl <;> simp [this, hcid]
  rw [GE.ltCoeff_of_hardSub _ _ _ _ _ (s 3 (by simp)), GE.ltCoeff_of_hardSub _ _ _ _ _ (s 4 (by simp)),
    r2, r0, CtGraphs.inflowLoops_vertexRightQ_target, ← Int.cast_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  have cv := congrFun (b.route.cons_loop 3) j
  simp only [FGraph.halfEdgesAt, Finset.sum_apply, Finset.sum_filter, Fin.sum_univ_succ,
    Fin.sum_univ_zero] at cv
  simp at cv
  by_cases hj : b.route.loopCoeff 2 j = 0 <;> simp [hj]
  rw [show b.route.loopCoeff 3 j = -b.route.loopCoeff 4 j by omega]
  ring

/-- **[R.15a.3.p3.h5zz97] `ltCoeff` of the lines `3`–`2`, `3`–`4` on `vertexRightQ`** (mirror of [R.15a.3.p3.h5zz5]) at the `uvBarInput` direction**
(`dir = Pi.single u 1`, [GE.E29]): on `T₀T₁V` it is the loop coefficient of `u` unless `u` flows in
through the target line `0`–`3` ([R.15a.3.p3.h5zz95]), where it vanishes; on `T₁V` (no substitution on
these lines) it is the loop coefficient. -/
theorem vertexRightQ_ltCoeff_single (a : Bool) (f : Fin th.nf)
    {b t₀ t₁ t₂ : GE.Term (CtGraphs.vertexRightQ a f)}
    (hb : b.pairProj = []) (hbl : ∀ h, b.lsub h = GE.MomSub.id _)
    (h₀ : t₀ ∈ (approxTerm {0} b).support)
    (h₁ : t₁ ∈ (approxTerm {0, 3} b).support) (h₂ : t₂ ∈ (approxTerm {0, 3} t₀).support)
    (u : Fin (CtGraphs.vertexRightQ a f).g.loops) (h : Fin (CtGraphs.vertexRightQ a f).g.nH)
    (hh : h ∈ ({3, 4} : Finset (Fin (CtGraphs.vertexRightQ a f).g.nH))) :
    GE.ltCoeff t₂ (Pi.single u 1) h =
        (if b.route.loopCoeff 2 u = 0 then (b.route.loopCoeff h u : ℂ) else 0) ∧
      GE.ltCoeff t₁ (Pi.single u 1) h = (b.route.loopCoeff h u : ℂ) := by
  have e := vertexRightQ_nested_term a f hb h₀ h₁ h₂
  have l1 := (approxTerm_support_subs _ b t₁ h₁).2
  obtain ⟨r0, -⟩ := approxTerm_support_fields _ b t₀ h₀
  obtain ⟨r1, -⟩ := approxTerm_support_fields _ b t₁ h₁
  obtain ⟨r2, -⟩ := approxTerm_support_fields _ t₀ t₂ h₂
  have hcid : ∀ σ : GE.MomSub (CtGraphs.vertexRightQ a f), σ.comp (GE.MomSub.id _) = σ := by
    intro σ; funext j k
    simp [GE.MomSub.comp, GE.MomSub.id, apply_ite GE.CompScale.plus, apply_ite GE.CompScale.minus,
      apply_ite GE.CompScale.perp]
  have s1 : t₁.lsub h = GE.MomSub.id _ := by
    rw [l1]; simp at hh; rcases hh with rfl | rfl <;> simp [momProj, hbl]
  have s2 : t₂.lsub h = hardSub b.route {0} := by
    rw [e]; simp at hh; rcases hh with rfl | rfl <;> simp [s1, hcid]
  constructor
  · rw [GE.ltCoeff_of_hardSub _ _ _ _ _ s2, r2, r0, CtGraphs.inflowLoops_vertexRightQ_target]
    rw [Finset.sum_eq_single u (fun j _ hj => by simp [Pi.single_apply, hj]) (by simp)]
    by_cases hu : b.route.loopCoeff 2 u = 0 <;> simp [hu]
  · rw [GE.ltCoeff_eq_sum _ _ _ s1, r1]
    simp [Pi.single_apply]

end DISFact
