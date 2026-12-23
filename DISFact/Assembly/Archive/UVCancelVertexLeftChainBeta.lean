import DISFact.Assembly.Archive.UVPlusValues
import DISFact.Assembly.Archive.UVCancelVertexLeftChainK

/-!
# [R.15a.3.p3] The chain pair `T₁V` / `T_{0}(T_{0,3} b)` on `vertexLeft`: shared hard map, `β = 0`

B62 "Step 5 (A), carry-over (2)–(3)", steps (a) and (d):
* (a) `hardMap_lsub_congr`, `cutJac_lsub_congr`: a term `{t with vsub, lsub}` whose line
  substitutions agree with `t` on the cut representatives has the same hard-cut kinematics at
  `m = 0` and the same cut Jacobian; on `vertexLeft` (cut representative `7`) this gives
  `hardMap t₂ = hardMap t₁`, `cutJac t₂ = cutJac t₁` for the chain term `t₂ = T_{0}(T_{0,3} b)`.
* (d) `vertexLeftN1k_coeff_one`: the linear coefficient `β` of `N₁ₖ` vanishes when the projector
  momentum is along the plus direction and `p₇` along the minus direction (trace reversal cancels
  the first two traces; `p₇ ∝ e`, `e·e = 0` kills the `(2 − d)` and `ab.2` traces).

**Archived 2026-12-23** (B99 A-4d): only about the old values in `(l⁺, l_T)` (`uvBarInputPlus` [R.15a.3.p2.v88b]), no longer the evaluator's.
-/

open Filter Topology Polynomial

namespace DISFact

namespace GE

variable {nf : ℕ} {Γ : CutGraph nf}

/-- **[R.15a.3.p3.h5zz68]** Changing the vertex substitutions and the line substitutions off the
cut representatives does not change the plus coefficients of the cut representatives. -/
theorem plusCoeff_lsub_congr (t : Term Γ) (V : Fin Γ.g.nV → MomSub Γ) (L : Fin Γ.g.nH → MomSub Γ)
    (hL : ∀ i, L ((cutReps (Γ := Γ)).get i) = t.lsub ((cutReps (Γ := Γ)).get i))
    (j : Fin Γ.g.loops) (i : Fin (cutReps (Γ := Γ)).length) :
    plusCoeff { t with vsub := V, lsub := L } j ((cutReps (Γ := Γ)).get i) =
      plusCoeff t j ((cutReps (Γ := Γ)).get i) := by
  simp only [plusCoeff, Term.propMom, hL]

/-- **[R.15a.3.p3.h5zz68]** Same hard cut line for `{t with vsub, lsub}` (line substitutions equal
on the cut representatives). -/
theorem hardCut_lsub_congr (t : Term Γ) (V : Fin Γ.g.nV → MomSub Γ) (L : Fin Γ.g.nH → MomSub Γ)
    (hL : ∀ i, L ((cutReps (Γ := Γ)).get i) = t.lsub ((cutReps (Γ := Γ)).get i)) :
    hardCut { t with vsub := V, lsub := L } = hardCut t := by
  funext k
  simp only [hardCut, plusCoeff_lsub_congr t V L hL]

/-- **[R.15a.3.p3.h5zz68] Step (a): same hard-cut kinematics** at `m = 0` for `{t with vsub, lsub}`
when the line substitutions agree with `t` on the cut representatives. -/
theorem hardMap_lsub_congr (t : Term Γ) (V : Fin Γ.g.nV → MomSub Γ) (L : Fin Γ.g.nH → MomSub Γ)
    (hL : ∀ i, L ((cutReps (Γ := Γ)).get i) = t.lsub ((cutReps (Γ := Γ)).get i))
    {k : Fin Γ.g.loops} {i : Fin (cutReps (Γ := Γ)).length}
    (hk : t.hardPlus = some k) (hi : hardCut t k = some i)
    (dir : Fin Γ.g.loops → ℤ) (lsq : ℝ) (ℓ : LoopMomenta Γ) :
    hardMap { t with vsub := V, lsub := L } dir lsq ℓ 0 = hardMap t dir lsq ℓ 0 := by
  have hi' : hardCut { t with vsub := V, lsub := L } k = some i := by
    rw [hardCut_lsub_congr t V L hL]; exact hi
  refine hardMap_congr_zero { t with vsub := V, lsub := L } t rfl rfl rfl dir (fun i' => ?_) hk hk hi' hi
    (plusCoeff_lsub_congr t V L hL k i) (fun L' => ?_) lsq ℓ
  · simp only [ltCoeff, Term.propMom, hL]
  · simp only [Term.factorTerm, Term.propMom, hL]

/-- **[R.15a.3.p3.h5zz68] Step (a): same cut Jacobian** for `{t with vsub, lsub}` when the line
substitutions agree with `t` on the cut representatives. -/
theorem cutJac_lsub_congr (t : Term Γ) (V : Fin Γ.g.nV → MomSub Γ) (L : Fin Γ.g.nH → MomSub Γ)
    (hL : ∀ i, L ((cutReps (Γ := Γ)).get i) = t.lsub ((cutReps (Γ := Γ)).get i))
    (ℓ : LoopMomenta Γ) :
    cutJac { t with vsub := V, lsub := L } ℓ = cutJac t ℓ := by
  have h : hardCutOf { t with vsub := V, lsub := L } = hardCutOf t := by
    simp only [hardCutOf, hardCut_lsub_congr t V L hL]
  simp only [cutJac, h]
  rfl

/-- **[R.15a.3.p3.h5zz68]** A line whose substitution is unchanged in `{t with vsub, lsub}` keeps
its factor-term momentum. -/
theorem propMom_factorTerm_lsub_congr (t : Term Γ) (V : Fin Γ.g.nV → MomSub Γ)
    (L : Fin Γ.g.nH → MomSub Γ) (h : Fin Γ.g.nH) (hh : L h = t.lsub h) (X : FullLoop Γ) :
    ({ t with vsub := V, lsub := L } : Term Γ).factorTerm.propMom h X = t.factorTerm.propMom h X := by
  simp only [Term.factorTerm, Term.propMom, hh]

/-- **[R.15a.3.p3.h5zz68]** A line whose substitution is unchanged in `{t with vsub, lsub}` keeps
its regulated denominator `sqD`. -/
theorem sqD_factorTerm_lsub_congr (t : Term Γ) (V : Fin Γ.g.nV → MomSub Γ)
    (L : Fin Γ.g.nH → MomSub Γ) (h : Fin Γ.g.nH) (hh : L h = t.lsub h) (X : HardSplit Γ) :
    sqD ({ t with vsub := V, lsub := L } : Term Γ).factorTerm X h = sqD t.factorTerm X h := by
  simp only [sqD, ltCoeff, Term.factorTerm, Term.propMom, hh]

end GE

variable {th : QCDTheory}

/-- **[R.15a.3.p3.h5zz68]** `vertexLeft_hardMap_chain` over `vertexLeftQ a f`. -/
theorem vertexLeftQ_hardMap_chain (a : Bool) (f : Fin th.nf) {b t₁ t₂ : GE.Term (CtGraphs.vertexLeftQ a f)}
    (hR : GE.routing (CtGraphs.vertexLeftQ a f) = some b.route) (hl : ∀ h, b.lsub h = GE.MomSub.id _)
    (hb : b.pairProj = []) (h₁ : t₁ ∈ (approxTerm {0, 3} b).support)
    (h₂ : t₂ ∈ (approxTerm {0} t₁).support)
    (dir : Fin (CtGraphs.vertexLeftQ a f).g.loops → ℤ) (lsq : ℝ)
    (ℓ : LoopMomenta (CtGraphs.vertexLeftQ a f)) :
    GE.hardMap t₂ dir lsq ℓ 0 = GE.hardMap t₁ dir lsq ℓ 0 ∧ GE.cutJac t₂ ℓ = GE.cutJac t₁ ℓ := by
  have hL : ∀ i, (fun h => if h ∈ ({2, 4, 6, 9} : Finset (Fin (CtGraphs.vertexLeftQ a f).g.nH)) then
      (hardSub b.route {0}).comp (t₁.lsub h) else t₁.lsub h)
        ((GE.cutReps (Γ := CtGraphs.vertexLeftQ a f)).get i) =
      t₁.lsub ((GE.cutReps (Γ := CtGraphs.vertexLeftQ a f)).get i) := fun i => by
    rw [GE.vertexLeftQ_cutReps_get a f i]
    simp (config := {decide := true})
  obtain ⟨i, hi⟩ := vertexLeftQ_hardCut_approx a f hR hl h₁
  rw [vertexLeftQ_chain_term a f hb h₁ h₂]
  exact ⟨GE.hardMap_lsub_congr t₁ _ _ hL (vertexLeftQ_hardPlus_approx a f hR h₁) hi dir lsq ℓ,
    GE.cutJac_lsub_congr t₁ _ _ hL ℓ⟩

/-- **[R.15a.3.p3.h5zz68] Step (a) on `vertexLeft`:** the chain term `t₂ = T_{0}(T_{0,3} b)` and
`t₁ ∈ T_{0,3} b` have the same hard-cut kinematics at `m = 0` and the same cut Jacobian (they differ
only off the cut representative `7`). -/
theorem vertexLeft_hardMap_chain (f : Fin th.nf) {b t₁ t₂ : GE.Term (CtGraphs.vertexLeft f)}
    (hR : GE.routing (CtGraphs.vertexLeft f) = some b.route) (hl : ∀ h, b.lsub h = GE.MomSub.id _)
    (hb : b.pairProj = []) (h₁ : t₁ ∈ (approxTerm {0, 3} b).support)
    (h₂ : t₂ ∈ (approxTerm {0} t₁).support)
    (dir : Fin (CtGraphs.vertexLeft f).g.loops → ℤ) (lsq : ℝ)
    (ℓ : LoopMomenta (CtGraphs.vertexLeft f)) :
    GE.hardMap t₂ dir lsq ℓ 0 = GE.hardMap t₁ dir lsq ℓ 0 ∧ GE.cutJac t₂ ℓ = GE.cutJac t₁ ℓ := by
  exact vertexLeftQ_hardMap_chain false f hR hl hb h₁ h₂ dir lsq ℓ

/-- **[R.15a.3.p3.h5zz68]** `vertexLeft_chain_five_seven` over `vertexLeftQ a f`: the chain term and `t₁`
have the same line-`cond a 8 5` denominator and momentum and the same line-`7` momentum (the substitutions
change only on `2, 4, 6, 9`). -/
theorem vertexLeftQ_chain_five_seven (a : Bool) (f : Fin th.nf) {b t₁ t₂ : GE.Term (CtGraphs.vertexLeftQ a f)}
    (hb : b.pairProj = []) (h₁ : t₁ ∈ (approxTerm {0, 3} b).support)
    (h₂ : t₂ ∈ (approxTerm {0} t₁).support) (X : GE.HardSplit (CtGraphs.vertexLeftQ a f))
    (L : GE.FullLoop (CtGraphs.vertexLeftQ a f)) :
    GE.sqD t₂.factorTerm X (cond a 8 5) = GE.sqD t₁.factorTerm X (cond a 8 5) ∧
      t₂.factorTerm.propMom (cond a 8 5) L = t₁.factorTerm.propMom (cond a 8 5) L ∧
      t₂.factorTerm.propMom 7 L = t₁.factorTerm.propMom 7 L := by
  rw [vertexLeftQ_chain_term a f hb h₁ h₂]
  exact ⟨GE.sqD_factorTerm_lsub_congr t₁ _ _ _ (by cases a <;> simp (config := {decide := true})) X,
    GE.propMom_factorTerm_lsub_congr t₁ _ _ _ (by cases a <;> simp (config := {decide := true})) L,
    GE.propMom_factorTerm_lsub_congr t₁ _ _ 7 (by simp (config := {decide := true})) L⟩

/-- **[R.15a.3.p3.h5zz68] Step (c), `p5`:** the chain term and `t₁` have the same line-`5` (and
line-`7`) momenta and denominators (substitutions changed only on `2, 4, 6, 9`). -/
theorem vertexLeft_chain_five_seven (f : Fin th.nf) {b t₁ t₂ : GE.Term (CtGraphs.vertexLeft f)}
    (hb : b.pairProj = []) (h₁ : t₁ ∈ (approxTerm {0, 3} b).support)
    (h₂ : t₂ ∈ (approxTerm {0} t₁).support) (X : GE.HardSplit (CtGraphs.vertexLeft f))
    (L : GE.FullLoop (CtGraphs.vertexLeft f)) :
    GE.sqD t₂.factorTerm X 5 = GE.sqD t₁.factorTerm X 5 ∧
      t₂.factorTerm.propMom 5 L = t₁.factorTerm.propMom 5 L ∧
      t₂.factorTerm.propMom 7 L = t₁.factorTerm.propMom 7 L :=
  vertexLeftQ_chain_five_seven false f hb h₁ h₂ X L

/-- **[R.15a.3.p3.h5zz68] Step (b), plus components:** `hardSub {0}` keeps plus components, so the
chain term and `t₁` have the same plus components on lines `4` and `2` at all momenta. -/
theorem vertexLeft_chain_plus_two_four (f : Fin th.nf) {b t₁ t₂ : GE.Term (CtGraphs.vertexLeft f)}
    (hR : GE.routing (CtGraphs.vertexLeft f) = some b.route) (hl : ∀ h, b.lsub h = GE.MomSub.id _)
    (hb : b.pairProj = []) (h₁ : t₁ ∈ (approxTerm {0, 3} b).support)
    (h₂ : t₂ ∈ (approxTerm {0} t₁).support) (L : GE.FullLoop (CtGraphs.vertexLeft f)) :
    (t₂.factorTerm.propMom 4 L).plus = (t₁.factorTerm.propMom 4 L).plus ∧
      (t₂.factorTerm.propMom 2 L).plus = (t₁.factorTerm.propMom 2 L).plus := by
  obtain ⟨-, hc0, hc1⟩ := vertexLeft_routing_eq f hR
  have hm := vertexLeft_chain_mem_base f hb h₁ h₂
  have hdb : ∀ h ∈ ({2, 4} : Finset (Fin 12)), ∀ j k,
      (b.lsub h j k).plus = if j = k then 1 else 0 := fun h _ j k => by
    rw [hl h]; exact GE.MomSub.id_plus j k
  have hdc : ∀ h ∈ ({2, 4} : Finset (Fin 12)), ∀ j k,
      ((vertexLeftChainBase f b).lsub h j k).plus = if j = k then 1 else 0 := by
    intro h hh j k
    have e : (vertexLeftChainBase f b).lsub h = (hardSub b.route {0}).comp (b.lsub h) := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hh
      rcases hh with rfl | rfl <;> simp (config := {decide := true}) [vertexLeftChainBase]
    rw [e]
    exact hardSub_comp_plus_of_plusDiag _ _ _ (hdb h hh) j k
  obtain ⟨a4, a24⟩ := vertexLeft_plus_two_four f b hc0 hc1 hdb t₁ h₁ L
  obtain ⟨c4, c24⟩ := vertexLeft_plus_two_four f (vertexLeftChainBase f b) hc0 hc1 hdc t₂ hm L
  have hq : t₂.factorTerm.kin.q = t₁.factorTerm.kin.q := by
    rw [vertexLeft_chain_term f hb h₁ h₂]; rfl
  rw [(vertexLeftChainBase_fields f b).1, hq] at c4 c24
  exact ⟨c4.trans a4.symm, by linarith⟩

/-- **[R.15a.3.p3.h5zz68]** `vertexLeft_chain_plus_two_four` on the antiquark graph: the chain term and
`t₁` have the same plus components on lines `4` and `6`. -/
theorem antiVertexLeft_chain_plus_six_four (f : Fin th.nf) {b t₁ t₂ : GE.Term (CtGraphs.vertexLeftQ true f)}
    (hR : GE.routing (CtGraphs.vertexLeftQ true f) = some b.route) (hl : ∀ h, b.lsub h = GE.MomSub.id _)
    (hb : b.pairProj = []) (h₁ : t₁ ∈ (approxTerm {0, 3} b).support)
    (h₂ : t₂ ∈ (approxTerm {0} t₁).support) (L : GE.FullLoop (CtGraphs.vertexLeftQ true f)) :
    (t₂.factorTerm.propMom 4 L).plus = (t₁.factorTerm.propMom 4 L).plus ∧
      (t₂.factorTerm.propMom 6 L).plus = (t₁.factorTerm.propMom 6 L).plus := by
  obtain ⟨-, hc0, hc1⟩ := vertexLeftQ_routing_eq true f hR
  have hm := vertexLeftQ_chain_mem_base true f hb h₁ h₂
  have hdb : ∀ h ∈ ({6, 4} : Finset (Fin (CtGraphs.vertexLeftQ true f).g.nH)), ∀ j k,
      (b.lsub h j k).plus = if j = k then 1 else 0 := fun h _ j k => by
    rw [hl h]; exact GE.MomSub.id_plus j k
  have hdc : ∀ h ∈ ({6, 4} : Finset (Fin (CtGraphs.vertexLeftQ true f).g.nH)), ∀ j k,
      ((vertexLeftQChainBase true f b).lsub h j k).plus = if j = k then 1 else 0 := by
    intro h hh j k
    have e : (vertexLeftQChainBase true f b).lsub h = (hardSub b.route {0}).comp (b.lsub h) := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hh
      rcases hh with rfl | rfl <;> simp (config := {decide := true}) [vertexLeftQChainBase]
    rw [e]
    exact hardSub_comp_plus_of_plusDiag _ _ _ (hdb h hh) j k
  obtain ⟨a4, a24⟩ := antiVertexLeft_plus_six_four f b hc0 hc1 hdb t₁ h₁ L
  obtain ⟨c4, c24⟩ := antiVertexLeft_plus_six_four f (vertexLeftQChainBase true f b) hc0 hc1 hdc t₂ hm L
  have hq : t₂.factorTerm.kin.q = t₁.factorTerm.kin.q := by
    rw [vertexLeftQ_chain_term true f hb h₁ h₂]; rfl
  rw [(vertexLeftQChainBase_fields true f b).1, hq] at c4 c24
  exact ⟨c4.trans a4.symm, by linarith⟩

/-- **[R.15a.3.p3.h5zz68]** `vertexLeft_chain_plus_two_four` over `vertexLeftQ a f`: lines `4` and
`cond a 6 2` (`a = true`: `antiVertexLeft_chain_plus_six_four`). -/
theorem vertexLeftQ_chain_plus_two_four (a : Bool) (f : Fin th.nf) {b t₁ t₂ : GE.Term (CtGraphs.vertexLeftQ a f)}
    (hR : GE.routing (CtGraphs.vertexLeftQ a f) = some b.route) (hl : ∀ h, b.lsub h = GE.MomSub.id _)
    (hb : b.pairProj = []) (h₁ : t₁ ∈ (approxTerm {0, 3} b).support)
    (h₂ : t₂ ∈ (approxTerm {0} t₁).support) (L : GE.FullLoop (CtGraphs.vertexLeftQ a f)) :
    (t₂.factorTerm.propMom 4 L).plus = (t₁.factorTerm.propMom 4 L).plus ∧
      (t₂.factorTerm.propMom (cond a 6 2) L).plus = (t₁.factorTerm.propMom (cond a 6 2) L).plus := by
  cases a
  · exact vertexLeft_chain_plus_two_four f hR hl hb h₁ h₂ L
  · exact antiVertexLeft_chain_plus_six_four f hR hl hb h₁ h₂ L

/-- **[R.15a.3.p3.h5zz69] Step (d): `β = 0`.** With the projector momentum along the plus direction
(`P = (P⁺, 0, 0)`) and `p₇` along the minus direction (`p₇ = (0, c, 0)`), `N₁ₖ` at `s₅ = s₇ = 0`
does not depend on the free minus component: its linear coefficient is `0`. -/
theorem vertexLeftN1k_coeff_one (q d : ℂ) (k p2 p5 : LC) (Pp c sk : ℝ) (ab : ℂ × ℂ) :
    (vertexLeftN1k q d k ⟨Pp, 0, 0⟩ p2 p5 ⟨0, c, 0⟩ sk 0 0 ab).coeff 1 = 0 := by
  set N := vertexLeftN1k q d k ⟨Pp, 0, 0⟩ p2 p5 ⟨0, c, 0⟩ sk 0 0 ab with hN
  have e := eq_X_add_C_of_natDegree_le_one (vertexLeftN1k_natDegree_le_one q d k ⟨Pp, 0, 0⟩ p2 p5
    ⟨0, c, 0⟩ sk ab)
  have h1 := congrArg (eval ((1 : ℝ) : ℂ)) e
  have h0 := congrArg (eval ((0 : ℝ) : ℂ)) e
  simp only [eval_add, eval_mul, eval_C, eval_X] at h1 h0
  have key : N.eval ((1 : ℝ) : ℂ) = N.eval ((0 : ℝ) : ℂ) := by
    rw [hN]
    simp only [vertexLeftN1k, eval_mul, eval_add, eval_sub, eval_C, lcTr4Poly_eval, lcTr6Poly_eval]
    simp only [lcTr4, lcTr6, LC.dot, LC.minusShift, inner_zero_left, inner_zero_right]
    simp only [real_inner_comm k.perp p5.perp]
    push_cast
    ring
  rw [← hN] at h1 h0
  simp only [Complex.ofReal_one, Complex.ofReal_zero, mul_one, mul_zero, zero_add] at h1 h0 key
  linear_combination h0 + key - h1

/-- **[R.15a.3.p3.h5zz69]** `vertexLeft_propMom_seven_hardMap` over `vertexLeftQ a f`. -/
theorem vertexLeftQ_propMom_seven_hardMap (a : Bool) (f : Fin th.nf) {b t₁ : GE.Term (CtGraphs.vertexLeftQ a f)}
    (hR : GE.routing (CtGraphs.vertexLeftQ a f) = some b.route) (hl : ∀ h, b.lsub h = GE.MomSub.id _)
    (h₁ : t₁ ∈ (approxTerm {0, 3} b).support) (dir : Fin (CtGraphs.vertexLeftQ a f).g.loops → ℤ)
    (lsq : ℝ) (ℓ : LoopMomenta (CtGraphs.vertexLeftQ a f)) (m : GE.FreeLoop t₁ → ℝ) :
    t₁.factorTerm.propMom 7 (GE.hardMap t₁ dir lsq ℓ m).1 =
      ⟨0, (b.route.qCoeff 7 : ℝ) * t₁.factorTerm.kin.q.minus, 0⟩ := by
  obtain ⟨-, hc0, hc1⟩ := vertexLeftQ_routing_eq a f hR
  obtain ⟨i, hi⟩ := vertexLeftQ_hardCut_approx a f hR hl h₁
  have hperp : t₁.factorTerm.kin.q.perp = 0 := by simp [GE.Kin.q, GE.photonMom]
  rw [vertexLeftQ_propMom_seven a f b hc0 hl t₁ h₁, vertexLeftQ_hardMap_plus_zero_eq a f b hc0 hc1 hl
    t₁ h₁ (vertexLeftQ_hardPlus_approx a f hR h₁) hi, vertexLeftQ_plusCoeff_seven a f b hc0 hc1 hl t₁ h₁,
    hperp]
  simp

/-- **[R.15a.3.p3.h5zz69]** `vertexLeft_N1k_coeff_one_T1V` over `vertexLeftQ a f` (`p2`, `p5` arbitrary). -/
theorem vertexLeftQ_N1k_coeff_one_T1V (a : Bool) (f : Fin th.nf) {b t₁ : GE.Term (CtGraphs.vertexLeftQ a f)}
    (hR : GE.routing (CtGraphs.vertexLeftQ a f) = some b.route) (hl : ∀ h, b.lsub h = GE.MomSub.id _)
    (h₁ : t₁ ∈ (approxTerm {0, 3} b).support) (dir : Fin (CtGraphs.vertexLeftQ a f).g.loops → ℤ)
    (lsq : ℝ) (ℓ : LoopMomenta (CtGraphs.vertexLeftQ a f)) (m : GE.FreeLoop t₁ → ℝ)
    (q d : ℂ) (k p2 p5 : LC) (sk : ℝ) (ab : ℂ × ℂ) :
    (vertexLeftN1k q d k t₁.factorTerm.kin.projectorP p2 p5
      (t₁.factorTerm.propMom 7 (GE.hardMap t₁ dir lsq ℓ m).1) sk 0 0 ab).coeff 1 = 0 := by
  have hP : t₁.factorTerm.kin.projectorP = ⟨t₁.factorTerm.kin.T.Pplus, 0, 0⟩ := by
    simp [GE.Kin.projectorP, GE.Term.factorTerm, approxTerm_support_leadingPower _ b t₁ h₁]
  rw [hP, vertexLeftQ_propMom_seven_hardMap a f hR hl h₁]
  exact vertexLeftN1k_coeff_one _ _ _ _ _ _ _ _ _

/-- **[R.15a.3.p3.h5zz69]** `vertexLeft_N1k_coeff_one_chain` over `vertexLeftQ a f`. -/
theorem vertexLeftQ_N1k_coeff_one_chain (a : Bool) (f : Fin th.nf) {b t₁ t₂ : GE.Term (CtGraphs.vertexLeftQ a f)}
    (hR : GE.routing (CtGraphs.vertexLeftQ a f) = some b.route) (hl : ∀ h, b.lsub h = GE.MomSub.id _)
    (hb : b.pairProj = []) (h₁ : t₁ ∈ (approxTerm {0, 3} b).support)
    (h₂ : t₂ ∈ (approxTerm {0} t₁).support) (dir : Fin (CtGraphs.vertexLeftQ a f).g.loops → ℤ)
    (lsq : ℝ) (ℓ : LoopMomenta (CtGraphs.vertexLeftQ a f)) (m : GE.FreeLoop t₁ → ℝ)
    (q d : ℂ) (k p2 p5 : LC) (sk : ℝ) (ab : ℂ × ℂ) :
    (vertexLeftN1k q d k t₂.factorTerm.kin.projectorP p2 p5
      (t₂.factorTerm.propMom 7 (GE.hardMap t₁ dir lsq ℓ m).1) sk 0 0 ab).coeff 1 = 0 := by
  have e7 : ∀ L, t₂.factorTerm.propMom 7 L = t₁.factorTerm.propMom 7 L := fun L =>
    (vertexLeftQ_chain_five_seven a f hb h₁ h₂ ⟨0, L, 0, false⟩ L).2.2
  have eP : t₂.factorTerm.kin.projectorP = t₁.factorTerm.kin.projectorP := by
    rw [vertexLeftQ_chain_term a f hb h₁ h₂]; rfl
  rw [e7, eP]
  exact vertexLeftQ_N1k_coeff_one_T1V a f hR hl h₁ dir lsq ℓ m q d k p2 p5 sk ab

/-- **[R.15a.3.p3.h5zz69]** The hard cut line `7` of `t₁ ∈ T_{0,3} b` at the hard-cut kinematics is
along the minus direction: `p₇ = (0, q₇ q⁻, 0)` (`k̂⁺ = q₇ q⁺`, `q_T = 0`). -/
theorem vertexLeft_propMom_seven_hardMap (f : Fin th.nf) {b t₁ : GE.Term (CtGraphs.vertexLeft f)}
    (hR : GE.routing (CtGraphs.vertexLeft f) = some b.route) (hl : ∀ h, b.lsub h = GE.MomSub.id _)
    (h₁ : t₁ ∈ (approxTerm {0, 3} b).support) (dir : Fin (CtGraphs.vertexLeft f).g.loops → ℤ)
    (lsq : ℝ) (ℓ : LoopMomenta (CtGraphs.vertexLeft f)) (m : GE.FreeLoop t₁ → ℝ) :
    t₁.factorTerm.propMom 7 (GE.hardMap t₁ dir lsq ℓ m).1 =
      ⟨0, (b.route.qCoeff 7 : ℝ) * t₁.factorTerm.kin.q.minus, 0⟩ :=
  vertexLeftQ_propMom_seven_hardMap false f hR hl h₁ dir lsq ℓ m

/-- **[R.15a.3.p3.h5zz69] Step (d) for `t₁`:** `β = 0` at the hard-cut kinematics of
`t₁ ∈ T_{0,3} b` (leading-power projector along plus, `p₇` along minus). -/
theorem vertexLeft_N1k_coeff_one_T1V (f : Fin th.nf) {b t₁ : GE.Term (CtGraphs.vertexLeft f)}
    (hR : GE.routing (CtGraphs.vertexLeft f) = some b.route) (hl : ∀ h, b.lsub h = GE.MomSub.id _)
    (h₁ : t₁ ∈ (approxTerm {0, 3} b).support) (dir : Fin (CtGraphs.vertexLeft f).g.loops → ℤ)
    (lsq : ℝ) (ℓ : LoopMomenta (CtGraphs.vertexLeft f)) (m : GE.FreeLoop t₁ → ℝ)
    (q d : ℂ) (k p2 p5 : LC) (sk : ℝ) (ab : ℂ × ℂ) :
    (vertexLeftN1k q d k t₁.factorTerm.kin.projectorP p2 p5
      (t₁.factorTerm.propMom 7 (GE.hardMap t₁ dir lsq ℓ m).1) sk 0 0 ab).coeff 1 = 0 :=
  vertexLeftQ_N1k_coeff_one_T1V false f hR hl h₁ dir lsq ℓ m q d k p2 p5 sk ab

/-- **[R.15a.3.p3.h5zz69] Step (d) for the chain term:** `β = 0` for `t₂ = T_{0}(T_{0,3} b)` at the
hard-cut kinematics of `t₁` (same projector and line `7` as `t₁`). -/
theorem vertexLeft_N1k_coeff_one_chain (f : Fin th.nf) {b t₁ t₂ : GE.Term (CtGraphs.vertexLeft f)}
    (hR : GE.routing (CtGraphs.vertexLeft f) = some b.route) (hl : ∀ h, b.lsub h = GE.MomSub.id _)
    (hb : b.pairProj = []) (h₁ : t₁ ∈ (approxTerm {0, 3} b).support)
    (h₂ : t₂ ∈ (approxTerm {0} t₁).support) (dir : Fin (CtGraphs.vertexLeft f).g.loops → ℤ)
    (lsq : ℝ) (ℓ : LoopMomenta (CtGraphs.vertexLeft f)) (m : GE.FreeLoop t₁ → ℝ)
    (q d : ℂ) (k p2 p5 : LC) (sk : ℝ) (ab : ℂ × ℂ) :
    (vertexLeftN1k q d k t₂.factorTerm.kin.projectorP p2 p5
      (t₂.factorTerm.propMom 7 (GE.hardMap t₁ dir lsq ℓ m).1) sk 0 0 ab).coeff 1 = 0 :=
  vertexLeftQ_N1k_coeff_one_chain false f hR hl hb h₁ h₂ dir lsq ℓ m q d k p2 p5 sk ab

/-- **[R.15a.3.p3.A6.5] Step (d)(iv) with `β = γ = 0`:** if two compensator inputs are, for large
`s`, the same constant times `twoPoleG` at `1/s` with the same poles `x`, the same `α` and
`β = γ = 0` (only the `a` may differ), the three limits of [R.15a.3.p3.h5k] `hbar` hold. -/
theorem three_limits_twoPoleG_same {F₁ F₂ : ℂ → ℝ → ℂ} (K : ℂ → ℂ) (x a₁ a₂ : ℂ → Fin 2 → ℂ)
    (α : ℂ → ℂ) (S : ℂ → Finset (Fin 2)) (hx : ∀ ε, x ε 0 ≠ x ε 1)
    (h₁ : ∀ ε, ∀ᶠ s : ℝ in atTop, F₁ ε s = K ε * twoPoleG (x ε) (a₁ ε) (α ε) 0 0 (S ε) ((s : ℂ))⁻¹)
    (h₂ : ∀ ε, ∀ᶠ s : ℝ in atTop, F₂ ε s = K ε * twoPoleG (x ε) (a₂ ε) (α ε) 0 0 (S ε) ((s : ℂ))⁻¹) :
    ∃ L A : ℂ → ℂ,
      (∀ ε, Tendsto (F₁ ε) atTop (𝓝 (L ε))) ∧
      (∀ ε, Tendsto (fun s : ℝ => (s : ℂ) * (F₁ ε s - L ε)) atTop (𝓝 (A ε))) ∧
      ∀ ε, Tendsto (fun s : ℝ => (s : ℂ) * (F₁ ε s - F₂ ε s)) atTop (𝓝 0) :=
  three_limits_twoPoleG K K x a₁ x a₂ α (fun _ => 0) (fun _ => 0) α (fun _ => 0) (fun _ => 0) S S
    hx hx h₁ h₂ (fun ε => by simp) (fun ε => by simp)

/-- **[R.15a.3.p3.A6.6] The three `hbar` limits up to `O(s⁻²)`** (B62 "After #194", KH rework): if
`F₁, F₂` differ from `G₁, G₂` by `O(s⁻²)` and `G₁, G₂` satisfy the three limits of
[R.15a.3.p3.h5k] `hbar`, so do `F₁, F₂` (with the same `L`, `A`). Used to pass from the old-frame
`twoPoleG` values to the `σ`/`φ`-averaged input [GE.E30a]. -/
theorem three_limits_of_isBigO {F₁ F₂ G₁ G₂ : ℂ → ℝ → ℂ} {L A : ℂ → ℂ}
    (hL : ∀ ε, Tendsto (G₁ ε) atTop (𝓝 (L ε)))
    (hA : ∀ ε, Tendsto (fun s : ℝ => (s : ℂ) * (G₁ ε s - L ε)) atTop (𝓝 (A ε)))
    (hD : ∀ ε, Tendsto (fun s : ℝ => (s : ℂ) * (G₁ ε s - G₂ ε s)) atTop (𝓝 0))
    (h₁ : ∀ ε, Asymptotics.IsBigO atTop (fun s : ℝ => F₁ ε s - G₁ ε s) fun s : ℝ => (s ^ 2)⁻¹)
    (h₂ : ∀ ε, Asymptotics.IsBigO atTop (fun s : ℝ => F₂ ε s - G₂ ε s) fun s : ℝ => (s ^ 2)⁻¹) :
    (∀ ε, Tendsto (F₁ ε) atTop (𝓝 (L ε))) ∧
      (∀ ε, Tendsto (fun s : ℝ => (s : ℂ) * (F₁ ε s - L ε)) atTop (𝓝 (A ε))) ∧
      ∀ ε, Tendsto (fun s : ℝ => (s : ℂ) * (F₁ ε s - F₂ ε s)) atTop (𝓝 0) := by
  have hinv : Tendsto (fun s : ℝ => (s ^ 2)⁻¹) atTop (𝓝 0) :=
    (tendsto_pow_atTop two_ne_zero).inv_tendsto_atTop
  have key : ∀ E : ℝ → ℂ, Asymptotics.IsBigO atTop E (fun s : ℝ => (s ^ 2)⁻¹) →
      Tendsto (fun s : ℝ => (s : ℂ) * E s) atTop (𝓝 0) := by
    intro E hE
    have hs : Asymptotics.IsBigO atTop (fun s : ℝ => (s : ℂ)) fun s : ℝ => s :=
      Asymptotics.isBigO_of_le _ fun s => by simp
    refine (hs.mul hE).trans_tendsto ?_
    refine tendsto_inv_atTop_zero.congr' ?_
    filter_upwards [eventually_ne_atTop (0 : ℝ)] with s hs0
    rw [pow_two, mul_inv, ← mul_assoc, mul_inv_cancel₀ hs0, one_mul]
  refine ⟨fun ε => ?_, fun ε => ?_, fun ε => ?_⟩
  · have := (hL ε).add ((h₁ ε).trans_tendsto hinv)
    simp only [add_zero] at this
    exact this.congr fun s => by ring
  · have := (hA ε).add (key _ (h₁ ε))
    simp only [add_zero] at this
    exact this.congr fun s => by ring
  · have := ((hD ε).add (key _ (h₁ ε))).sub (key _ (h₂ ε))
    simp only [add_zero, sub_zero] at this
    exact this.congr fun s => by ring

set_option maxHeartbeats 800000 in
/-- **[R.15a.3.p3.h5zz70] `vertexLeft_three_limits_chain_re_lt_one` over `vertexLeftQ fl f`** (both flavours:
line `cond fl 8 5`, `(p₂, p₅) = cond fl (−p₆, −p₈) (p₂, p₅)`, `vertexLeftQSpin`, `vertexLeftQDenLines`). -/
theorem vertexLeftQ_three_limits_chain_re_lt_one (fl : Bool) (f : Fin th.nf) {b t₁ t₂ : GE.Term (CtGraphs.vertexLeftQ fl f)}
    (hR : GE.routing (CtGraphs.vertexLeftQ fl f) = some b.route) (hl : ∀ h, b.lsub h = GE.MomSub.id _)
    (hvb : ∀ v, b.vsub v = GE.MomSub.id _) (hinsb : ∀ h, b.ins h = 1) (hresb : ∀ e, b.res e = none)
    (hb : b.pairProj = []) (hpdf : b.kin.pdf = none)
    (h₁ : t₁ ∈ (approxTerm {0, 3} b).support) (h₂ : t₂ ∈ (approxTerm {0} t₁).support)
    (hgn : b.gnum 4 ≠ .kGluon) [Unique (GE.FreeLoop t₁)] [Unique (GE.FreeLoop t₂)]
    (u : Fin (CtGraphs.vertexLeftQ fl f).g.loops) (hu1 : u = ⟨1, by simp [FGraph.loops]⟩) (ℓ : LoopMomenta (CtGraphs.vertexLeftQ fl f))
    (H : GE.FullLoop (CtGraphs.vertexLeftQ fl f))
    (hH : H = (GE.hardMap t₁ (Pi.single u 1) 0 (Function.update ℓ u ((ℓ u).1, 0)) 0).1)
    (x a₁ a₂ : Fin 2 → ℝ) (hx0 : x 0 ≠ 0) (hx1 : x 1 ≠ 0) (hx : x 0 ≠ x 1)
    (A w p5 : ℂ) (hp5ne : p5 ≠ 0) (N₁ N₂ : ℂ → ℂ[X])
    (hc₁ : ∀ j, GE.ltCoeff t₁.factorTerm (Pi.single u 1) (vertexLeftQDenLines fl f j) ^ 2 = 1)
    (hx₁ : ∀ j, x j = (t₁.factorTerm.propMom (vertexLeftQDenLines fl f j) H).plus *
        GE.freeSlope t₁ (vertexLeftQDenLines fl f j) (default : GE.FreeLoop t₁).1)
    (ha₁ : ∀ j, a₁ j = -(GE.sqD t₁.factorTerm ⟨Pi.single u 1, H, 0, false⟩ (vertexLeftQDenLines fl f j)).re)
    (hA₁ : A = 1 / ((Nat.factorial (CtGraphs.vertexLeftQ fl f).g.nV : ℂ) *
          (Nat.factorial (CtGraphs.vertexLeftQ fl f).g.nH : ℂ)) * (1 / (4 * Real.pi : ℂ)) *
        (-1 : ℂ) ^ GE.closedFermionLoops (Γ := CtGraphs.vertexLeftQ fl f) *
        (∑ σ ∈ Finset.univ.filter (fun σ : GE.Assign (CtGraphs.vertexLeftQ fl f) => GE.tgtSpinOnly σ),
          GE.colorFactorD t₁ σ * GE.targetFactor t₁ σ H 0 *
            vertexLeftQSpin fl f σ))
    (hw₁ : w = Chain.sideConj true (-Complex.I) *
        (1 / (LC.dot wilsonDir (GE.lcNeg (t₁.factorTerm.propMom 4 H)) : ℂ)))
    (hp5₁ : p5 = GE.sqD t₁.factorTerm ⟨Pi.single u 1, H, 0, false⟩ (cond fl 8 5))
    (hN₁ : ∀ ε, N₁ ε = vertexLeftN1k (t₁.factorTerm.kin.charge f) (4 - 2 * ε)
        (t₁.factorTerm.propMom 4 H) t₁.factorTerm.kin.projectorP
        (cond fl (GE.lcNeg (t₁.factorTerm.propMom 6 H)) (t₁.factorTerm.propMom 2 H))
        (cond fl (GE.lcNeg (t₁.factorTerm.propMom 8 H)) (t₁.factorTerm.propMom 5 H)) (t₁.factorTerm.propMom 7 H)
        (GE.freeSlope t₁ 4 (default : GE.FreeLoop t₁).1) 0 0
        (GE.photonSplit (4 - 2 * ε) t₁.factorTerm.kin.projectorP t₁.factorTerm.kin.q t₁.kin.Q
          t₁.kin.i))
    (hc₂ : ∀ j, GE.ltCoeff t₂.factorTerm (Pi.single u 1) (vertexLeftQDenLines fl f j) ^ 2 = 1)
    (hx₂ : ∀ j, x j = (t₂.factorTerm.propMom (vertexLeftQDenLines fl f j) H).plus *
        GE.freeSlope t₂ (vertexLeftQDenLines fl f j) (default : GE.FreeLoop t₂).1)
    (ha₂ : ∀ j, a₂ j = -(GE.sqD t₂.factorTerm ⟨Pi.single u 1, H, 0, false⟩ (vertexLeftQDenLines fl f j)).re)
    (hA₂ : A = 1 / ((Nat.factorial (CtGraphs.vertexLeftQ fl f).g.nV : ℂ) *
          (Nat.factorial (CtGraphs.vertexLeftQ fl f).g.nH : ℂ)) * (1 / (4 * Real.pi : ℂ)) *
        (-1 : ℂ) ^ GE.closedFermionLoops (Γ := CtGraphs.vertexLeftQ fl f) *
        (∑ σ ∈ Finset.univ.filter (fun σ : GE.Assign (CtGraphs.vertexLeftQ fl f) => GE.tgtSpinOnly σ),
          GE.colorFactorD t₂ σ * GE.targetFactor t₂ σ H 0 *
            vertexLeftQSpin fl f σ))
    (hw₂ : w = Chain.sideConj true (-Complex.I) *
        (1 / (LC.dot wilsonDir (GE.lcNeg (t₂.factorTerm.propMom 4 H)) : ℂ)))
    (hp5₂ : p5 = GE.sqD t₂.factorTerm ⟨Pi.single u 1, H, 0, false⟩ (cond fl 8 5))
    (hN₂ : ∀ ε, N₂ ε = vertexLeftN1k (t₂.factorTerm.kin.charge f) (4 - 2 * ε)
        (t₂.factorTerm.propMom 4 H) t₂.factorTerm.kin.projectorP
        (cond fl (GE.lcNeg (t₂.factorTerm.propMom 6 H)) (t₂.factorTerm.propMom 2 H))
        (cond fl (GE.lcNeg (t₂.factorTerm.propMom 8 H)) (t₂.factorTerm.propMom 5 H)) (t₂.factorTerm.propMom 7 H)
        (GE.freeSlope t₂ 4 (default : GE.FreeLoop t₂).1) 0 0
        (GE.photonSplit (4 - 2 * ε) t₂.factorTerm.kin.projectorP t₂.factorTerm.kin.q t₂.kin.Q
          t₂.kin.i))
    (hN0 : ∀ ε, (N₂ ε).coeff 0 = (N₁ ε).coeff 0)
    (hβ₁ : ∀ ε, (N₁ ε).coeff 1 = 0) (hβ₂ : ∀ ε, (N₂ ε).coeff 1 = 0)
    (h5perp₁ : (t₁.factorTerm.propMom (cond fl 8 5) H).perp = 0) (h7perp₁ : (t₁.factorTerm.propMom 7 H).perp = 0)
    (h5perp₂ : (t₂.factorTerm.propMom (cond fl 8 5) H).perp = 0)
    (h7perp₂ : (t₂.factorTerm.propMom 7 H).perp = 0) :
    ∃ L A' : ℂ → ℂ,
      (∀ ε, ε.re < 1 → Tendsto (GE.uvBarInputPlus t₁ u ℓ ε) atTop (𝓝 (L ε))) ∧
      (∀ ε, ε.re < 1 →
        Tendsto (fun s : ℝ => (s : ℂ) * (GE.uvBarInputPlus t₁ u ℓ ε s - L ε)) atTop (𝓝 (A' ε))) ∧
      ∀ ε, ε.re < 1 →
        Tendsto (fun s : ℝ => (s : ℂ) * (GE.uvBarInputPlus t₁ u ℓ ε s - GE.uvBarInputPlus t₂ u ℓ ε s))
          atTop (𝓝 0) := by
  obtain ⟨t₀, h₀⟩ : ∃ t₀, t₀ ∈ (approxTerm {0} b).support :=
    ⟨_, by rw [(vertexLeftQ_approxTerm fl f _).1, Finsupp.support_single _ one_ne_zero]
           exact Finset.mem_singleton_self _⟩
  obtain ⟨t₃, h₃⟩ : ∃ t₃, t₃ ∈ (approxTerm {0, 3} t₀).support :=
    ⟨_, by rw [(vertexLeftQ_approxTerm fl f _).2, Finsupp.support_single _ one_ne_zero]
           exact Finset.mem_singleton_self _⟩
  obtain ⟨hm, hj⟩ := vertexLeftQ_hardMap_chain fl f hR hl hb h₁ h₂ (Pi.single u 1) 0
    (Function.update ℓ u ((ℓ u).1, 0))
  have hH₂ : H = (GE.hardMap t₂ (Pi.single u 1) 0 (Function.update ℓ u ((ℓ u).1, 0)) 0).1 := by
    rw [hm]; exact hH
  let K : ℂ → ℂ := fun _ => ((2 * Real.pi : ℂ) ^ (4 * (CtGraphs.vertexLeftQ fl f).g.loops))⁻¹ *
      (GE.cutJac t₁ (Function.update ℓ u ((ℓ u).1, 0)) : ℂ) *
      ((∏ j, (2 * ((x j : ℝ) : ℂ)))⁻¹ * (2 * Real.pi * Complex.I))
  let α : ℂ → ℂ := fun ε =>
    (((GE.hardMap t₁ (Pi.single u 1) 0 (Function.update ℓ u ((ℓ u).1, 0)) 0).2 : ℝ) : ℂ) *
      (A * (w * p5⁻¹) * (N₁ ε).coeff 0)
  let S : ℂ → Finset (Fin 2) := fun _ => Finset.univ.filter fun j => x j < 0
  let G₁ : ℂ → ℝ → ℂ := fun ε s =>
    K ε * twoPoleG (fun j => (x j : ℂ)) (fun j => (a₁ j : ℂ)) (α ε) 0 0 (S ε) ((s : ℂ))⁻¹
  let G₂ : ℂ → ℝ → ℂ := fun ε s =>
    K ε * twoPoleG (fun j => (x j : ℂ)) (fun j => (a₂ j : ℂ)) (α ε) 0 0 (S ε) ((s : ℂ))⁻¹
  obtain ⟨L, A', hL, hA', hD⟩ := three_limits_twoPoleG_same (F₁ := G₁) (F₂ := G₂) K
    (fun _ j => (x j : ℂ)) (fun _ j => (a₁ j : ℂ)) (fun _ j => (a₂ j : ℂ)) α S
    (fun _ => fun h => hx (Complex.ofReal_injective h))
    (fun _ => Eventually.of_forall fun _ => rfl) (fun _ => Eventually.of_forall fun _ => rfl)
  let F₁ : ℂ → ℝ → ℂ := fun ε => if ε.re < 1 then GE.uvBarInputPlus t₁ u ℓ ε else G₁ ε
  let F₂ : ℂ → ℝ → ℂ := fun ε => if ε.re < 1 then GE.uvBarInputPlus t₂ u ℓ ε else G₂ ε
  have key := three_limits_of_isBigO (F₁ := F₁) (F₂ := F₂) hL hA' hD (fun ε => ?_) (fun ε => ?_)
  · refine ⟨L, A', fun ε hε => ?_, fun ε hε => ?_, fun ε hε => ?_⟩
    · simpa only [F₁, hε, ↓reduceIte] using key.1 ε
    · simpa only [F₁, hε, ↓reduceIte] using key.2.1 ε
    · simpa only [F₁, F₂, hε, ↓reduceIte] using key.2.2 ε
  · by_cases hε : ε.re < 1
    · simp only [F₁, hε, ↓reduceIte]
      refine (vertexLeftQ_uvBarInput_T1V_isBigO fl f hR hl hvb hinsb hresb hb hpdf h₀ h₁ h₃ hgn u hu1 ℓ hε hc₁
        H hH _ rfl x a₁ hx₁ ha₁ hx0 hx1 hx A hA₁ w hw₁ p5 hp5₁ hp5ne (N₁ ε) (hN₁ ε) (hβ₁ ε)
        h5perp₁ h7perp₁).congr_left fun s => ?_
      simp only [G₁, K, α, S]
      ring
    · simp only [F₁, hε, ↓reduceIte, sub_self]
      exact Asymptotics.isBigO_zero _ _
  · by_cases hε : ε.re < 1
    · simp only [F₂, hε, ↓reduceIte]
      refine (vertexLeftQ_uvBarInput_chain_isBigO fl f hR hl hvb hinsb hresb hb hpdf h₁ h₂ hgn u hu1 ℓ hε
        hc₂ H hH₂ _ rfl x a₂ hx₂ ha₂ hx0 hx1 hx A hA₂ w hw₂ p5 hp5₂ hp5ne (N₂ ε) (hN₂ ε) (hβ₂ ε)
        h5perp₂ h7perp₂).congr_left fun s => ?_
      simp only [G₂, K, α, S]
      rw [hN0 ε, hm, hj]
      ring
    · simp only [F₂, hε, ↓reduceIte, sub_self]
      exact Asymptotics.isBigO_zero _ _

set_option maxHeartbeats 800000 in
/-- **[R.15a.3.p3.h5zz70] `Re ε < 1` form via the new KH** (B62 "After #194", KH.d step 4):
[R.15a.3.p3.h5zz70] for UV loop `1` with `Re ε < 1`, from the `O(tt⁻²)` statements
`vertexLeft_uvBarInput_T1V_isBigO`, `vertexLeft_uvBarInput_chain_isBigO` (A6.5 on the old-frame
`twoPoleG` values, then A6.6). Extra inputs `p₅⊥ = p₇⊥ = 0` at `H` (frame facts of the call site). -/
theorem vertexLeft_three_limits_chain_re_lt_one (f : Fin th.nf) {b t₁ t₂ : GE.Term (CtGraphs.vertexLeft f)}
    (hR : GE.routing (CtGraphs.vertexLeft f) = some b.route) (hl : ∀ h, b.lsub h = GE.MomSub.id _)
    (hvb : ∀ v, b.vsub v = GE.MomSub.id _) (hinsb : ∀ h, b.ins h = 1) (hresb : ∀ e, b.res e = none)
    (hb : b.pairProj = []) (hpdf : b.kin.pdf = none)
    (h₁ : t₁ ∈ (approxTerm {0, 3} b).support) (h₂ : t₂ ∈ (approxTerm {0} t₁).support)
    (hgn : b.gnum 4 ≠ .kGluon) [Unique (GE.FreeLoop t₁)] [Unique (GE.FreeLoop t₂)]
    (u : Fin (CtGraphs.vertexLeft f).g.loops) (hu1 : u = ⟨1, by simp [FGraph.loops]⟩) (ℓ : LoopMomenta (CtGraphs.vertexLeft f))
    (H : GE.FullLoop (CtGraphs.vertexLeft f))
    (hH : H = (GE.hardMap t₁ (Pi.single u 1) 0 (Function.update ℓ u ((ℓ u).1, 0)) 0).1)
    (x a₁ a₂ : Fin 2 → ℝ) (hx0 : x 0 ≠ 0) (hx1 : x 1 ≠ 0) (hx : x 0 ≠ x 1)
    (A w p5 : ℂ) (hp5ne : p5 ≠ 0) (N₁ N₂ : ℂ → ℂ[X])
    (hc₁ : ∀ j, GE.ltCoeff t₁.factorTerm (Pi.single u 1) (vertexLeftDenLines f j) ^ 2 = 1)
    (hx₁ : ∀ j, x j = (t₁.factorTerm.propMom (vertexLeftDenLines f j) H).plus *
        GE.freeSlope t₁ (vertexLeftDenLines f j) (default : GE.FreeLoop t₁).1)
    (ha₁ : ∀ j, a₁ j = -(GE.sqD t₁.factorTerm ⟨Pi.single u 1, H, 0, false⟩ (vertexLeftDenLines f j)).re)
    (hA₁ : A = 1 / ((Nat.factorial (CtGraphs.vertexLeft f).g.nV : ℂ) *
          (Nat.factorial (CtGraphs.vertexLeft f).g.nH : ℂ)) * (1 / (4 * Real.pi : ℂ)) *
        (-1 : ℂ) ^ GE.closedFermionLoops (Γ := CtGraphs.vertexLeft f) *
        (∑ σ ∈ Finset.univ.filter (fun σ : GE.Assign (CtGraphs.vertexLeft f) => GE.tgtSpinOnly σ),
          GE.colorFactorD t₁ σ * GE.targetFactor t₁ σ H 0 *
            DiracModel4.γ (GE.cvec ⟨0, 1, 0⟩)
              (GE.spin4 ((CtGraphs.vertexLeft f).g.field 1) (σ 1).1)
              (GE.spin4 ((CtGraphs.vertexLeft f).g.field 0) (σ 0).1)))
    (hw₁ : w = Chain.sideConj true (-Complex.I) *
        (1 / (LC.dot wilsonDir (GE.lcNeg (t₁.factorTerm.propMom 4 H)) : ℂ)))
    (hp5₁ : p5 = GE.sqD t₁.factorTerm ⟨Pi.single u 1, H, 0, false⟩ 5)
    (hN₁ : ∀ ε, N₁ ε = vertexLeftN1k (t₁.factorTerm.kin.charge f) (4 - 2 * ε)
        (t₁.factorTerm.propMom 4 H) t₁.factorTerm.kin.projectorP
        (t₁.factorTerm.propMom 2 H) (t₁.factorTerm.propMom 5 H) (t₁.factorTerm.propMom 7 H)
        (GE.freeSlope t₁ 4 (default : GE.FreeLoop t₁).1) 0 0
        (GE.photonSplit (4 - 2 * ε) t₁.factorTerm.kin.projectorP t₁.factorTerm.kin.q t₁.kin.Q
          t₁.kin.i))
    (hc₂ : ∀ j, GE.ltCoeff t₂.factorTerm (Pi.single u 1) (vertexLeftDenLines f j) ^ 2 = 1)
    (hx₂ : ∀ j, x j = (t₂.factorTerm.propMom (vertexLeftDenLines f j) H).plus *
        GE.freeSlope t₂ (vertexLeftDenLines f j) (default : GE.FreeLoop t₂).1)
    (ha₂ : ∀ j, a₂ j = -(GE.sqD t₂.factorTerm ⟨Pi.single u 1, H, 0, false⟩ (vertexLeftDenLines f j)).re)
    (hA₂ : A = 1 / ((Nat.factorial (CtGraphs.vertexLeft f).g.nV : ℂ) *
          (Nat.factorial (CtGraphs.vertexLeft f).g.nH : ℂ)) * (1 / (4 * Real.pi : ℂ)) *
        (-1 : ℂ) ^ GE.closedFermionLoops (Γ := CtGraphs.vertexLeft f) *
        (∑ σ ∈ Finset.univ.filter (fun σ : GE.Assign (CtGraphs.vertexLeft f) => GE.tgtSpinOnly σ),
          GE.colorFactorD t₂ σ * GE.targetFactor t₂ σ H 0 *
            DiracModel4.γ (GE.cvec ⟨0, 1, 0⟩)
              (GE.spin4 ((CtGraphs.vertexLeft f).g.field 1) (σ 1).1)
              (GE.spin4 ((CtGraphs.vertexLeft f).g.field 0) (σ 0).1)))
    (hw₂ : w = Chain.sideConj true (-Complex.I) *
        (1 / (LC.dot wilsonDir (GE.lcNeg (t₂.factorTerm.propMom 4 H)) : ℂ)))
    (hp5₂ : p5 = GE.sqD t₂.factorTerm ⟨Pi.single u 1, H, 0, false⟩ 5)
    (hN₂ : ∀ ε, N₂ ε = vertexLeftN1k (t₂.factorTerm.kin.charge f) (4 - 2 * ε)
        (t₂.factorTerm.propMom 4 H) t₂.factorTerm.kin.projectorP
        (t₂.factorTerm.propMom 2 H) (t₂.factorTerm.propMom 5 H) (t₂.factorTerm.propMom 7 H)
        (GE.freeSlope t₂ 4 (default : GE.FreeLoop t₂).1) 0 0
        (GE.photonSplit (4 - 2 * ε) t₂.factorTerm.kin.projectorP t₂.factorTerm.kin.q t₂.kin.Q
          t₂.kin.i))
    (hN0 : ∀ ε, (N₂ ε).coeff 0 = (N₁ ε).coeff 0)
    (hβ₁ : ∀ ε, (N₁ ε).coeff 1 = 0) (hβ₂ : ∀ ε, (N₂ ε).coeff 1 = 0)
    (h5perp₁ : (t₁.factorTerm.propMom 5 H).perp = 0) (h7perp₁ : (t₁.factorTerm.propMom 7 H).perp = 0)
    (h5perp₂ : (t₂.factorTerm.propMom 5 H).perp = 0)
    (h7perp₂ : (t₂.factorTerm.propMom 7 H).perp = 0) :
    ∃ L A' : ℂ → ℂ,
      (∀ ε, ε.re < 1 → Tendsto (GE.uvBarInputPlus t₁ u ℓ ε) atTop (𝓝 (L ε))) ∧
      (∀ ε, ε.re < 1 →
        Tendsto (fun s : ℝ => (s : ℂ) * (GE.uvBarInputPlus t₁ u ℓ ε s - L ε)) atTop (𝓝 (A' ε))) ∧
      ∀ ε, ε.re < 1 →
        Tendsto (fun s : ℝ => (s : ℂ) * (GE.uvBarInputPlus t₁ u ℓ ε s - GE.uvBarInputPlus t₂ u ℓ ε s))
          atTop (𝓝 0) := by
  letI : Unique (GE.FreeLoop (Γ := CtGraphs.vertexLeftQ false f) t₁) := ‹Unique (GE.FreeLoop t₁)›
  letI : Unique (GE.FreeLoop (Γ := CtGraphs.vertexLeftQ false f) t₂) := ‹Unique (GE.FreeLoop t₂)›
  exact vertexLeftQ_three_limits_chain_re_lt_one false f hR hl hvb hinsb hresb hb hpdf h₁ h₂ hgn u hu1 ℓ H hH
    x a₁ a₂ hx0 hx1 hx A w p5 hp5ne N₁ N₂ hc₁ hx₁ ha₁ hA₁ hw₁ hp5₁ hN₁ hc₂ hx₂ ha₂ hA₂ hw₂ hp5₂ hN₂ hN0
    hβ₁ hβ₂ h5perp₁ h7perp₁ h5perp₂ h7perp₂

end DISFact
