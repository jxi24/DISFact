import DISFact.Assembly.UVCancelVertexLeftHard

/-!
# [R.15a.3.p3] The `T₁V`/`T₀T₁V` cancellation lemma: `η`-limit and transverse coefficients (B62)

Continues `UVCancelVertexLeftHard.lean`: continuity at `η = 0` of the `T₀T₁V` hard matrix (two
denominators) and the relation `ltCoeff 2 = −ltCoeff 4` on `T₀T₁V` (momentum conservation at
vertex `3` for the loops that do not flow in from the target).
-/

namespace DISFact

open Chain

variable {nf : ℕ} {th : QCDTheory}

/-- **[R.15a.3.p3.h5zz1]** Continuity at `η = 0` of the scalar shape of [R.15a.3.p3.h5zt]/
[R.15a.3.p3.h5zu]: `C(η) • A + l • (C(η) a b / e) • B` with `C(η) = c₁ D₅(η) c₃ D₂(η) c₄` and
`D₅`, `D₂` continuous at `0` (the denominators are kept opaque). -/
theorem continuousAt_hard_shape2 (D5 D2 : ℝ → ℂ) (h5 : ContinuousAt D5 0) (h2 : ContinuousAt D2 0)
    {M : Type*} [AddCommMonoid M] [Module ℂ M] [TopologicalSpace M] [ContinuousAdd M]
    [ContinuousSMul ℂ M] (c₁ c₃ c₄ l a b e : ℂ) (A B : M) :
    ContinuousAt (fun η : ℝ => (c₁ * D5 η * c₃ * D2 η * c₄) • A +
      l • ((c₁ * D5 η * c₃ * D2 η * c₄) * a * b / e) • B) 0 := by
  have hC : ContinuousAt (fun η : ℝ => c₁ * D5 η * c₃ * D2 η * c₄) 0 := by fun_prop
  have hC' : ContinuousAt (fun η : ℝ => (c₁ * D5 η * c₃ * D2 η * c₄) * a * b / e) 0 := by fun_prop
  exact (hC.smul continuousAt_const).add (continuousAt_const.smul (hC'.smul continuousAt_const))

/-- **[R.15a.3.p3.h5zz2] The `η → 0` limit of the `T₀T₁V` hard matrix** (both photon modes,
[R.15a.3.p3.h5zt], [R.15a.3.p3.h5zu], scheme `r = 0`): continuous at `η = 0` off `den(p₅) = 0`,
`den(p₂) = 0`. -/
theorem vertexLeft_hard_T0T1V_continuousAt (f : Fin th.nf) (t : GE.Term (CtGraphs.vertexLeft f))
    (H : GE.HardSplit (CtGraphs.vertexLeft f)) (hx : H.extra = false) (d c : ℂ) (k : LC)
    (hins : ∀ h, t.ins h = 1) (hres : ∀ e, t.res e = none) (h5 : GE.ltCoeff t H.dir 5 = 0) (h7 : GE.ltCoeff t H.dir 7 = 0)
    (hd5 : GE.sqD t H 5 ≠ 0) (hd2 : GE.sqD t H 2 ≠ 0) (pm : GE.PhotonMode) :
    ContinuousAt (fun η : ℝ => GE.flatMatD H d ((GE.elemSlice (GE.chainElemsD t H η pm [0, 2, 5, 7, 10]
        [(4, (c, .lin [(1, [Chain.Atom.vec (GE.cvec wilsonDir)])],
          .lin (GE.fsmul (-1) (GE.momLine t H 4 k))))]) 1 7).foldr GE.fmul GE.fone)) 0 := by
  have c5 := feynmanDenom_inv_continuousAt true _ hd5
  have c2 := feynmanDenom_inv_continuousAt true _ hd2
  cases pm
  · simp only [vertexLeft_hard_T0T1V f t H hx _ d c k hins hres h5 h7]
    exact continuousAt_hard_shape2 _ _ c5 c2 _ _ _ _ _ _ _ _ _
  · simp only [vertexLeft_hard_T0T1V_momenta f t H hx _ d c k hins hres h5 h7]
    exact continuousAt_hard_shape2 _ _ c5 c2 _ _ _ _ _ _ _ _ _

set_option maxHeartbeats 1600000 in
/-- **[R.15a.3.p3.h5zz2]** [R.15a.3.p3.h5zz2] over `vertexLeftQ a f` (`cases a`; antiquark graph:
the reversed-chain [R.15a.3.p3.h5zt]/[R.15a.3.p3.h5zu]): the `T₀T₁V` hard matrix is continuous at
`η = 0` off `den(propMom (cond a 8 5)) = 0`, `den(propMom (cond a 6 2)) = 0`. -/
theorem vertexLeftQ_hard_T0T1V_continuousAt (a : Bool) (f : Fin th.nf)
    (t : GE.Term (CtGraphs.vertexLeftQ a f))
    (H : GE.HardSplit (CtGraphs.vertexLeftQ a f)) (hx : H.extra = false) (d c : ℂ) (k : LC)
    (hins : ∀ h, t.ins h = 1) (hres : ∀ e, t.res e = none) (h5 : GE.ltCoeff t H.dir (cond a 8 5) = 0) (h7 : GE.ltCoeff t H.dir 7 = 0)
    (hd5 : GE.sqD t H (cond a 8 5) ≠ 0) (hd2 : GE.sqD t H (cond a 6 2) ≠ 0) (pm : GE.PhotonMode) :
    ContinuousAt (fun η : ℝ => GE.flatMatD H d ((GE.elemSlice (GE.chainElemsD t H η pm
        (cond a [1, 11, 8, 6, 3] [0, 2, 5, 7, 10])
        [(4, (c, .lin [(1, [Chain.Atom.vec (GE.cvec wilsonDir)])],
          .lin (GE.fsmul (-1) (GE.momLine t H 4 k))))]) 1 7).foldr GE.fmul GE.fone)) 0 := by
  cases a
  · exact vertexLeft_hard_T0T1V_continuousAt f t H hx d c k hins hres h5 h7 hd5 hd2 pm
  have c5 := feynmanDenom_inv_continuousAt true _ hd5
  have c2 := feynmanDenom_inv_continuousAt true _ hd2
  cases pm
  · simp only [cond_true, antiVertexLeft_hard_T0T1V f t H hx _ d c k hins hres h5 h7]
    exact continuousAt_hard_shape2 _ _ c5 c2 _ _ _ _ _ _ _ _ _
  · simp only [cond_true, antiVertexLeft_hard_T0T1V_momenta f t H hx _ d c k hins hres h5 h7]
    exact continuousAt_hard_shape2 _ _ c5 c2 _ _ _ _ _ _ _ _ _

/-- **[R.15a.3.p3.h5zz3]** [GE.E21a] on a line with the hard-part substitution [RG.11.d4]: the
inflow loops lose their transverse part, so the coefficient is the `dir`-weighted sum of the line's
loop coefficients over the other loops. -/
theorem GE.ltCoeff_of_hardSub {Γ : CutGraph nf} (t : GE.Term Γ) (dir : Fin Γ.g.loops → ℤ)
    (h : Fin Γ.g.nH) (ρ : GE.MomentumRouting Γ) (A : Finset (Fin Γ.g.nV))
    (hl : t.lsub h = hardSub ρ A) :
    GE.ltCoeff t dir h = ((∑ k, t.route.loopCoeff h k *
      (if k ∈ inflowLoops ρ A then 0 else dir k) : ℤ) : ℂ) := by
  have ha : ∀ dir' : Fin Γ.g.loops → ℤ,
      (hardSub ρ A).apply (fun k => ⟨0, 0, ((dir' k : ℤ) : ℝ) • EuclideanSpace.single 0 1⟩) =
        fun k => ⟨0, 0, (((if k ∈ inflowLoops ρ A then 0 else dir' k : ℤ) : ℤ) : ℝ) •
          EuclideanSpace.single 0 1⟩ := by
    intro dir'
    funext j
    simp only [GE.MomSub.apply, hardSub, GE.CompScale.apply, GE.CompScale.collinear]
    split_ifs <;> simp [apply_ite, ite_smul]
  rw [← GE.ltCoeff_eq_sum { t with lsub := fun _ => GE.MomSub.id Γ } _ h rfl]
  have h0 := ha (fun _ => 0)
  simp only [Int.cast_zero, zero_smul, ite_self] at h0
  simp only [GE.ltCoeff, GE.Term.propMom, hl, ha, h0, GE.MomSub.id_apply]

namespace CtGraphs

/-- **[R.15a.3.p3.h4z9] Inflow loops of the target on `vertexLeftQ a f`** (both flavours; the
routing data are field-independent): the loops in the momentum of the target line `0`–`3`. -/
theorem inflowLoops_vertexLeftQ_target {nf : ℕ} (a : Bool) (f : Fin nf)
    (R : GE.MomentumRouting (vertexLeftQ a f)) :
    inflowLoops R {0} = Finset.univ.filter fun j => R.loopCoeff 3 j ≠ 0 := by
  have hA : hardAttach (vertexLeftQ a f) {0} = {3, 10} := by
    ext h; fin_cases h <;> simp [hardAttach]
  ext j
  have c0 : R.loopCoeff 0 j + R.loopCoeff 1 j = 0 := by
    have h := congrFun (R.cons_loop 0) j
    simp only [FGraph.halfEdgesAt, Finset.sum_apply, Finset.sum_filter, Fin.sum_univ_succ,
      Fin.sum_univ_zero] at h
    simp at h
    exact h
  have p0 : R.loopCoeff 3 j = -R.loopCoeff 0 j := congrFun (R.pair_loop 0) j
  have p1 : R.loopCoeff 10 j = -R.loopCoeff 1 j := congrFun (R.pair_loop 1) j
  have h10 : R.loopCoeff 10 j = -R.loopCoeff 3 j := by rw [p0, p1]; linarith
  simp only [inflowLoops, hA, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton, exists_eq_or_imp, exists_eq_left, h10, neg_ne_zero, or_self]

end CtGraphs

/-- **[R.15a.3.p3.h5zz4] `ltCoeff 2 = −ltCoeff 4` on `T₀T₁V`** (`vertexLeftQ a f`, both flavours: the routing data are field-independent; base term without
projection and without line substitutions, [R.15a.3.p3.h5s]): the lines `3`–`1` (`2`) and `3`–`4`
(`4`) carry the target projection `hardSub {0}`, which removes the loops of the target line `0`–`3`
([R.15a.3.p3.h4z9]); on the other loops conservation at vertex `3` gives opposite coefficients. -/
theorem vertexLeftQ_ltCoeff_T0T1V (a : Bool) (f : Fin th.nf)
    {b t₀ t₁ t₂ : GE.Term (CtGraphs.vertexLeftQ a f)}
    (hb : b.pairProj = []) (hbl : ∀ h, b.lsub h = GE.MomSub.id _)
    (h₀ : t₀ ∈ (approxTerm {0} b).support)
    (h₁ : t₁ ∈ (approxTerm {0, 3} b).support) (h₂ : t₂ ∈ (approxTerm {0, 3} t₀).support)
    (dir : Fin (CtGraphs.vertexLeftQ a f).g.loops → ℤ) :
    GE.ltCoeff t₂ dir 2 = -GE.ltCoeff t₂ dir 4 := by
  have e := vertexLeftQ_nested_term a f hb h₀ h₁ h₂
  have l1 := (approxTerm_support_subs _ b t₁ h₁).2
  obtain ⟨r0, -⟩ := approxTerm_support_fields _ b t₀ h₀
  obtain ⟨r1, -⟩ := approxTerm_support_fields _ b t₁ h₁
  obtain ⟨r2, -⟩ := approxTerm_support_fields _ t₀ t₂ h₂
  have hcid : ∀ σ : GE.MomSub (CtGraphs.vertexLeftQ a f), σ.comp (GE.MomSub.id _) = σ := by
    intro σ; funext j k
    simp [GE.MomSub.comp, GE.MomSub.id, apply_ite GE.CompScale.plus, apply_ite GE.CompScale.minus,
      apply_ite GE.CompScale.perp]
  have s : ∀ h ∈ ({2, 4} : Finset (Fin (CtGraphs.vertexLeftQ a f).g.nH)), t₂.lsub h = hardSub b.route {0} := by
    intro h hh
    have : t₁.lsub h = GE.MomSub.id _ := by
      rw [l1]; simp at hh; rcases hh with rfl | rfl <;> simp [momProj, hbl]
    rw [e]; simp at hh; rcases hh with rfl | rfl <;> simp [this, hcid]
  rw [GE.ltCoeff_of_hardSub _ _ _ _ _ (s 2 (by simp)), GE.ltCoeff_of_hardSub _ _ _ _ _ (s 4 (by simp)),
    r2, r0, CtGraphs.inflowLoops_vertexLeftQ_target, ← Int.cast_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  have cv := congrFun (b.route.cons_loop 3) j
  simp only [FGraph.halfEdgesAt, Finset.sum_apply, Finset.sum_filter, Fin.sum_univ_succ,
    Fin.sum_univ_zero] at cv
  simp at cv
  by_cases hj : b.route.loopCoeff 3 j = 0 <;> simp [hj]
  rw [show b.route.loopCoeff 2 j = -b.route.loopCoeff 4 j by omega]
  ring

/-- **[R.15a.3.p3.h5zz5] `ltCoeff` of the lines `3`–`1`, `3`–`4` at the `uvBarInput` direction**
(`dir = Pi.single u 1`, [GE.E29]): on `T₀T₁V` it is the loop coefficient of `u` unless `u` flows in
through the target line `0`–`3` ([R.15a.3.p3.h4z9]), where it vanishes; on `T₁V` (no substitution on
these lines) it is the loop coefficient. -/
theorem vertexLeftQ_ltCoeff_single (a : Bool) (f : Fin th.nf)
    {b t₀ t₁ t₂ : GE.Term (CtGraphs.vertexLeftQ a f)}
    (hb : b.pairProj = []) (hbl : ∀ h, b.lsub h = GE.MomSub.id _)
    (h₀ : t₀ ∈ (approxTerm {0} b).support)
    (h₁ : t₁ ∈ (approxTerm {0, 3} b).support) (h₂ : t₂ ∈ (approxTerm {0, 3} t₀).support)
    (u : Fin (CtGraphs.vertexLeftQ a f).g.loops) (h : Fin (CtGraphs.vertexLeftQ a f).g.nH)
    (hh : h ∈ ({2, 4} : Finset (Fin (CtGraphs.vertexLeftQ a f).g.nH))) :
    GE.ltCoeff t₂ (Pi.single u 1) h =
        (if b.route.loopCoeff 3 u = 0 then (b.route.loopCoeff h u : ℂ) else 0) ∧
      GE.ltCoeff t₁ (Pi.single u 1) h = (b.route.loopCoeff h u : ℂ) := by
  have e := vertexLeftQ_nested_term a f hb h₀ h₁ h₂
  have l1 := (approxTerm_support_subs _ b t₁ h₁).2
  obtain ⟨r0, -⟩ := approxTerm_support_fields _ b t₀ h₀
  obtain ⟨r1, -⟩ := approxTerm_support_fields _ b t₁ h₁
  obtain ⟨r2, -⟩ := approxTerm_support_fields _ t₀ t₂ h₂
  have hcid : ∀ σ : GE.MomSub (CtGraphs.vertexLeftQ a f), σ.comp (GE.MomSub.id _) = σ := by
    intro σ; funext j k
    simp [GE.MomSub.comp, GE.MomSub.id, apply_ite GE.CompScale.plus, apply_ite GE.CompScale.minus,
      apply_ite GE.CompScale.perp]
  have s1 : t₁.lsub h = GE.MomSub.id _ := by
    rw [l1]; simp at hh; rcases hh with rfl | rfl <;> simp [momProj, hbl]
  have s2 : t₂.lsub h = hardSub b.route {0} := by
    rw [e]; simp at hh; rcases hh with rfl | rfl <;> simp [s1, hcid]
  constructor
  · rw [GE.ltCoeff_of_hardSub _ _ _ _ _ s2, r2, r0, CtGraphs.inflowLoops_vertexLeftQ_target]
    rw [Finset.sum_eq_single u (fun j _ hj => by simp [Pi.single_apply, hj]) (by simp)]
    by_cases hu : b.route.loopCoeff 3 u = 0 <;> simp [hu]
  · rw [GE.ltCoeff_eq_sum _ _ _ s1, r1]
    simp [Pi.single_apply]

/-- **[R.15a.3.p3.h5zz4]** [R.15a.3.p3.h5zz4] at `a = false`. On the antiquark graph the outer line
is read at `6` (`loopCoeff 6 = −loopCoeff 2`), so there `ltCoeff 6 = ltCoeff 4`. -/
theorem vertexLeft_ltCoeff_T0T1V (f : Fin th.nf) {b t₀ t₁ t₂ : GE.Term (CtGraphs.vertexLeft f)}
    (hb : b.pairProj = []) (hbl : ∀ h, b.lsub h = GE.MomSub.id _)
    (h₀ : t₀ ∈ (approxTerm {0} b).support)
    (h₁ : t₁ ∈ (approxTerm {0, 3} b).support) (h₂ : t₂ ∈ (approxTerm {0, 3} t₀).support)
    (dir : Fin (CtGraphs.vertexLeft f).g.loops → ℤ) :
    GE.ltCoeff t₂ dir 2 = -GE.ltCoeff t₂ dir 4 :=
  vertexLeftQ_ltCoeff_T0T1V false f hb hbl h₀ h₁ h₂ dir

/-- **[R.15a.3.p3.h5zz5]** [R.15a.3.p3.h5zz5] at `a = false`. -/
theorem vertexLeft_ltCoeff_single (f : Fin th.nf) {b t₀ t₁ t₂ : GE.Term (CtGraphs.vertexLeft f)}
    (hb : b.pairProj = []) (hbl : ∀ h, b.lsub h = GE.MomSub.id _)
    (h₀ : t₀ ∈ (approxTerm {0} b).support)
    (h₁ : t₁ ∈ (approxTerm {0, 3} b).support) (h₂ : t₂ ∈ (approxTerm {0, 3} t₀).support)
    (u : Fin (CtGraphs.vertexLeft f).g.loops) (h : Fin 12) (hh : h ∈ ({2, 4} : Finset (Fin 12))) :
    GE.ltCoeff t₂ (Pi.single u 1) h =
        (if b.route.loopCoeff 3 u = 0 then (b.route.loopCoeff h u : ℂ) else 0) ∧
      GE.ltCoeff t₁ (Pi.single u 1) h = (b.route.loopCoeff h u : ℂ) :=
  vertexLeftQ_ltCoeff_single false f hb hbl h₀ h₁ h₂ u h hh

end DISFact
