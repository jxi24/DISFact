import DISFact.Assembly.UVCancelVertexLeftKG
import DISFact.Assembly.UVCancelVertexLeftA6Res
import DISFact.Assembly.UVCancelVertexLeftKHAvg
import DISFact.Assembly.UVCancelVertexLeftKHd

/-!
# [R.15a.3.p3.A6.2] Step (d), part 2: the two hard maps agree at `m = 0`

The hard-cut kinematics [GE.E14m] of `t₁ ∈ approxTerm {0, 3} b` and `t₂ ∈ approxTerm {0, 3} t₀`
(`t₀ ∈ approxTerm {0} b`) coincide at vanishing free minus components: same routing, same `q`,
same solve loops, line `7` has `l_T`-coefficient `0` and the same factor-term momentum in both.
So the σ sums and the pole data of the two `hG` inputs of h5zz33 agree.
-/

open Filter Topology Polynomial

namespace DISFact

namespace GE

variable {nf : ℕ} {Γ : CutGraph nf}

/-- **[R.15a.3.p3.A6.2]** The solved momenta [GE.E14c] at vanishing free minus components depend on
the term only through the routing, `q`, the solve loops and the `l_T` coefficients of the cut lines. -/
theorem assembleD_congr_zero (t t' : Term Γ) (hr : t.route = t'.route) (hq : t.kin.q = t'.kin.q)
    (hs : solveLoops t = solveLoops t') (dir : Fin Γ.g.loops → ℤ)
    (hlt : ∀ i, ltCoeff t dir ((cutReps (Γ := Γ)).get i) = ltCoeff t' dir ((cutReps (Γ := Γ)).get i))
    (lsq : ℝ) (ℓ : LoopMomenta Γ) :
    assembleD t dir lsq ℓ 0 = assembleD t' dir lsq ℓ 0 := by
  have hc : cutLoop t = cutLoop t' := by funext j; simp only [cutLoop, hs]
  have hM : cutMat t = cutMat t' := by funext i i'; simp only [cutMat, hs, hr]
  have hF : freePart t ℓ 0 = freePart t' ℓ 0 := by funext j; simp [freePart]
  have hS : cutSolve t dir lsq ℓ 0 = cutSolve t' dir lsq ℓ 0 := by
    simp only [cutSolve, hM, hF, cutTarget, hr, hq, hlt]
  funext j
  simp [assembleD, hc, hs, hS]

/-- **[R.15a.3.p3.A6.2]** Congruence of the hard-cut kinematics [GE.E14m] at vanishing free minus
components: same data as `assembleD_congr_zero`, the same hard loop and hard cut line, equal plus
coefficients and equal factor-term momenta of the hard cut line. -/
theorem hardMap_congr_zero (t t' : Term Γ) (hr : t.route = t'.route) (hq : t.kin.q = t'.kin.q)
    (hs : solveLoops t = solveLoops t') (dir : Fin Γ.g.loops → ℤ)
    (hlt : ∀ i, ltCoeff t dir ((cutReps (Γ := Γ)).get i) = ltCoeff t' dir ((cutReps (Γ := Γ)).get i))
    {k : Fin Γ.g.loops} {i : Fin (cutReps (Γ := Γ)).length}
    (hk : t.hardPlus = some k) (hk' : t'.hardPlus = some k)
    (hi : hardCut t k = some i) (hi' : hardCut t' k = some i)
    (hα : plusCoeff t k ((cutReps (Γ := Γ)).get i) = plusCoeff t' k ((cutReps (Γ := Γ)).get i))
    (hfp : ∀ L, t.factorTerm.propMom ((cutReps (Γ := Γ)).get i) L =
      t'.factorTerm.propMom ((cutReps (Γ := Γ)).get i) L)
    (lsq : ℝ) (ℓ : LoopMomenta Γ) :
    hardMap t dir lsq ℓ 0 = hardMap t' dir lsq ℓ 0 := by
  have hA := assembleD_congr_zero t t' hr hq hs dir hlt lsq ℓ
  have hc : cutLoop t = cutLoop t' := by funext j; simp only [cutLoop, hs]
  have hM : cutMat t = cutMat t' := by funext i i'; simp only [cutMat, hs, hr]
  have hsl : cutSlope t dir lsq (assembleD t' dir lsq ℓ 0) k =
      cutSlope t' dir lsq (assembleD t' dir lsq ℓ 0) k := by
    simp only [cutSlope, hM, cutTarget, hr, hq, hlt]
  simp only [hardMap, hk, hk', hi, hi', hA, hα, hfp, hlt, hc, hs, hsl, hr]

end GE

variable {th : QCDTheory}

/-- **[R.15a.3.p3.A6.2] Step (d)(i): the hard maps of `t₁` and `t₂` agree at `m = 0`** (momenta and
Jacobian factor). In particular the σ sums `targetFactor t₁ σ (hardMap tᵢ … 0).1 0` of the two `hG`
inputs coincide, and the frame conditions of `hgood` at `m = 0` hold for `hardMap t₂`. -/
theorem vertexLeft_hardMap_zero_eq (f : Fin th.nf) {b t₀ t₁ t₂ : GE.Term (CtGraphs.vertexLeft f)}
    (hR : GE.routing (CtGraphs.vertexLeft f) = some b.route) (hl : ∀ h, b.lsub h = GE.MomSub.id _)
    (h₀ : t₀ ∈ (approxTerm {0} b).support) (h₁ : t₁ ∈ (approxTerm {0, 3} b).support)
    (h₂ : t₂ ∈ (approxTerm {0, 3} t₀).support)
    (dir : Fin (CtGraphs.vertexLeft f).g.loops → ℤ) (lsq : ℝ)
    (ℓ : LoopMomenta (CtGraphs.vertexLeft f)) :
    GE.hardMap t₁ dir lsq ℓ 0 = GE.hardMap t₂ dir lsq ℓ 0 := by
  obtain ⟨-, hc0, hc1⟩ := vertexLeft_routing_eq f hR
  have r0 := approxTerm_support_fields _ b t₀ h₀
  have r1 := approxTerm_support_fields _ b t₁ h₁
  have r2 := approxTerm_support_fields _ t₀ t₂ h₂
  have hR₀ : GE.routing (CtGraphs.vertexLeft f) = some t₀.route := by rw [r0.1]; exact hR
  have hr : t₁.route = t₂.route := by rw [r1.1, r2.1, r0.1]
  have hq : t₁.kin.q = t₂.kin.q := by rw [r1.2.2.1, r2.2.2.1, r0.2.2.1]
  have hs : GE.solveLoops t₁ = GE.solveLoops t₂ := by
    rw [GE.vertexLeft_solveLoops f t₁ (by rw [r1.1]; exact hc0) (by rw [r1.1]; exact hc1),
      GE.vertexLeft_solveLoops f t₂ (by rw [← hr, r1.1]; exact hc0) (by rw [← hr, r1.1]; exact hc1)]
  have hlt : ∀ i, GE.ltCoeff t₁ dir ((GE.cutReps (Γ := CtGraphs.vertexLeft f)).get i) =
      GE.ltCoeff t₂ dir ((GE.cutReps (Γ := CtGraphs.vertexLeft f)).get i) := fun i => by
    rw [GE.vertexLeft_cutReps_get f i, (vertexLeft_ltCoeff_hard f h₁ dir).2,
      (vertexLeft_ltCoeff_hard f h₂ dir).2]
  obtain ⟨i, hi⟩ := vertexLeft_hardCut_approx f hR hl h₁
  obtain ⟨i', hi'⟩ := vertexLeft_hardCut_approx₂ f hR hl h₀ h₂
  have hii : i' = i := by
    have hlen : (GE.cutReps (Γ := CtGraphs.vertexLeft f)).length = 1 := by
      rw [GE.vertexLeft_cutReps f]; rfl
    exact Fin.ext (by have := i.isLt; have := i'.isLt; omega)
  rw [hii] at hi'
  have hout : (CtGraphs.vertexLeft f).g.vtx 7 ∉ ({0, 3} : Finset (Fin 5)) ∧
      (CtGraphs.vertexLeft f).g.vtx ((CtGraphs.vertexLeft f).g.pair 7) ∉ ({0, 3} : Finset (Fin 5)) := by
    simp (config := {decide := true})
  have hout0 : (CtGraphs.vertexLeft f).g.vtx 7 ∉ ({0} : Finset (Fin 5)) ∧
      (CtGraphs.vertexLeft f).g.vtx ((CtGraphs.vertexLeft f).g.pair 7) ∉ ({0} : Finset (Fin 5)) := by
    simp (config := {decide := true})
  have hl1 : t₁.lsub 7 = (hardSub b.route {0, 3}).comp (GE.MomSub.id _) := by
    rw [approxTerm_support_lsub _ b t₁ h₁]
    simp only [momProj]
    rw [if_pos hout, hl 7]
  have hl2 : t₂.lsub 7 = (hardSub t₀.route {0, 3}).comp ((hardSub b.route {0}).comp (GE.MomSub.id _)) := by
    rw [approxTerm_support_lsub _ t₀ t₂ h₂]
    simp only [momProj]
    rw [if_pos hout, approxTerm_support_lsub _ b t₀ h₀]
    simp only [momProj]
    rw [if_pos hout0, hl 7]
  have hin := vertexLeft_mem_inflowLoops f b.route hc0 hc1
  have hap : ∀ L, (t₁.lsub 7).apply L = (t₂.lsub 7).apply L := fun L => by
    funext j
    rw [hl1, hl2, hardSub_comp_id_apply_of_all b.route {0, 3} hin L j, GE.MomSub.apply_comp,
      hardSub_apply, r0.1, if_pos (hin j), GE.MomSub.apply_comp, GE.MomSub.id_apply, hardSub_apply]
    split_ifs <;> rfl
  have hfp : ∀ L, t₁.factorTerm.propMom 7 L = t₂.factorTerm.propMom 7 L := fun L => by
    have hq' : t₁.factorTerm.kin.q = t₂.factorTerm.kin.q := by
      simp only [GE.Term.factorTerm, approxTerm_support_leadingPower _ _ t₁ h₁,
        approxTerm_support_leadingPower _ _ t₂ h₂, r1.2.2.1, r2.2.2.1, r0.2.2.1]
    change GE.lineMomentum t₁.route t₁.factorTerm.kin.q 7 ((t₁.lsub 7).apply L) =
      GE.lineMomentum t₂.route t₂.factorTerm.kin.q 7 ((t₂.lsub 7).apply L)
    rw [hr, hq', hap]
  refine GE.hardMap_congr_zero t₁ t₂ hr hq hs dir hlt (vertexLeft_hardPlus_approx f hR h₁)
    (vertexLeft_hardPlus_approx f hR₀ h₂) hi hi' ?_ (fun L => by rw [GE.vertexLeft_cutReps_get f i]; exact hfp L) lsq ℓ
  rw [GE.vertexLeft_cutReps_get f i, ← GE.plusCoeff_factorTerm, ← GE.plusCoeff_factorTerm t₂]
  simp only [GE.plusCoeff, hfp]

/-- **[R.15a.3.p3.A6.2] Step (d)(i), frame form:** at `m = 0` the frame momenta of `hgood`
(`vertexLeftFrameL f t₁`) are the hard-cut momenta of `t₂`, so the non-degeneracy conditions of
`hgood` at `m = 0` are conditions on `t₂`'s own hard map (the input of h5zz33 for `t₂`). -/
theorem vertexLeftFrameL_zero_eq (f : Fin th.nf) {b t₀ t₁ t₂ : GE.Term (CtGraphs.vertexLeft f)}
    (hR : GE.routing (CtGraphs.vertexLeft f) = some b.route) (hl : ∀ h, b.lsub h = GE.MomSub.id _)
    (h₀ : t₀ ∈ (approxTerm {0} b).support) (h₁ : t₁ ∈ (approxTerm {0, 3} b).support)
    (h₂ : t₂ ∈ (approxTerm {0, 3} t₀).support)
    (bb : {k // k ≠ (⟨1, by simp [FGraph.loops]⟩ : Fin (CtGraphs.vertexLeft f).g.loops)} →
      LF.Momentum) (lp tt : ℝ) :
    vertexLeftFrameL f t₁ bb lp tt 0 =
      (GE.hardMap t₂ (Pi.single ⟨1, by simp [FGraph.loops]⟩ 1) (-tt)
        (Function.update (GE.withHard ⟨1, by simp [FGraph.loops]⟩ bb lp 0) ⟨1, by simp [FGraph.loops]⟩
          ((GE.withHard ⟨1, by simp [FGraph.loops]⟩ bb lp 0 ⟨1, by simp [FGraph.loops]⟩).1, 0)) 0).1 := by
  unfold vertexLeftFrameL
  rw [vertexLeft_hardMap_zero_eq f hR hl h₀ h₁ h₂]

/-- **[R.15a.3.p3.A6.2] Step (d)(i), σ sums:** the target factors in the `hG` inputs of h5zz33 for
`t₁` (at `hardMap t₁ … 0`) and `t₂` (at `hardMap t₂ … 0`) agree. -/
theorem vertexLeft_targetFactor_hardMap_zero (f : Fin th.nf)
    {b t₀ t₁ t₂ : GE.Term (CtGraphs.vertexLeft f)}
    (hR : GE.routing (CtGraphs.vertexLeft f) = some b.route) (hl : ∀ h, b.lsub h = GE.MomSub.id _)
    (h₀ : t₀ ∈ (approxTerm {0} b).support) (h₁ : t₁ ∈ (approxTerm {0, 3} b).support)
    (h₂ : t₂ ∈ (approxTerm {0, 3} t₀).support) (t : GE.Term (CtGraphs.vertexLeft f))
    (σ : GE.Assign (CtGraphs.vertexLeft f)) (dir : Fin (CtGraphs.vertexLeft f).g.loops → ℤ)
    (lsq : ℝ) (ℓ : LoopMomenta (CtGraphs.vertexLeft f)) (v : Fin (CtGraphs.vertexLeft f).g.nV) :
    GE.targetFactor t σ (GE.hardMap t₂ dir lsq ℓ 0).1 v =
      GE.targetFactor t σ (GE.hardMap t₁ dir lsq ℓ 0).1 v := by
  rw [vertexLeft_hardMap_zero_eq f hR hl h₀ h₁ h₂]

/-! ### Step (d)(ii)–(iv): generic pieces -/

/-- **[R.15a.3.p3.A6.1]** On a line with `l_T`-coefficient `c`, `c² = 1`, the pole parameter
`E = −p²` of [LF.20] at `l_reg² = −tt` is `E(tt = 0) + tt` (input `a j + tt` of
`tendsto_residue_sum_twoPoleG`). -/
theorem GE.neg_sqD_re_neg_lsq {nf : ℕ} {Γ : CutGraph nf} (t : GE.Term Γ) (dir : Fin Γ.g.loops → ℤ)
    (L : GE.FullLoop Γ) (tt : ℝ) (e : Bool) (h : Fin Γ.g.nH) (hc : GE.ltCoeff t dir h ^ 2 = 1) :
    -(GE.sqD t ⟨dir, L, -tt, e⟩ h).re = -(GE.sqD t ⟨dir, L, 0, e⟩ h).re + tt := by
  have hs : GE.sqD t ⟨dir, L, -tt, e⟩ h = GE.sqD t ⟨dir, L, 0, e⟩ h - tt * GE.ltCoeff t dir h ^ 2 := by
    simp only [GE.sqD]
    push_cast
    ring
  rw [hs, hc]
  simp only [mul_one, Complex.sub_re, Complex.ofReal_re]
  ring

/-- **[R.15a.3.p3.A6.1] The `η → 0⁺` limit inside `uvBarInput`:** for large `tt`, the `limUnder` of
`K ·` (two-pole residue sum) is `K · twoPoleG … (1/tt)` (from `tendsto_residue_sum_twoPoleG`). -/
theorem limUnder_residue_sum_twoPoleG (x a : Fin 2 → ℝ) (hx0 : x 0 ≠ 0) (hx1 : x 1 ≠ 0)
    (hx : x 0 ≠ x 1) {α β γ : ℝ → ℂ} {α₀ β₀ γ₀ : ℂ} (hα : Tendsto α (𝓝[>] 0) (𝓝 α₀))
    (hβ : Tendsto β (𝓝[>] 0) (𝓝 β₀)) (hγ : Tendsto γ (𝓝[>] 0) (𝓝 γ₀)) (S : Finset (Fin 2))
    (K : ℂ) :
    ∀ᶠ tt : ℝ in atTop, limUnder (𝓝[>] (0 : ℝ)) (fun η : ℝ => K * ∑ j ∈ S, LF.residue
        (fun j => LF.lfPole (x j) 0 (a j + tt) η) (C (α η + tt * γ η) + C (β η) * X) j) =
      K * twoPoleG (fun j => (x j : ℂ)) (fun j => (a j : ℂ)) α₀ β₀ γ₀ S (tt : ℂ)⁻¹ := by
  filter_upwards [tendsto_residue_sum_twoPoleG x a hx0 hx1 hx hα hβ hγ S] with tt h
  exact (h.const_mul K).limUnder_eq

/-- **[R.15a.3.p3.A6.3] Derivative of `twoPoleG` at `0`** (closed form; the A6.5 comparison of the
two terms is the equality of these for `t₁`, `t₂`):
`∑_{j ∈ S} (x_k (2xⱼα + βaⱼ)(x_k − xⱼ) − x_k (2xⱼγ + β)(aⱼx_k − a_kxⱼ)) / (x_k − xⱼ)²`, `k = rev j`. -/
theorem hasDerivAt_twoPoleG (x a : Fin 2 → ℂ) (hx : x 0 ≠ x 1) (α β γ : ℂ) (S : Finset (Fin 2)) :
    HasDerivAt (twoPoleG x a α β γ S)
      (∑ j ∈ S, (x j.rev * (2 * x j * α + β * a j) * (x j.rev - x j) -
        x j.rev * (2 * x j * γ + β) * (a j * x j.rev - a j.rev * x j)) / (x j.rev - x j) ^ 2) 0 := by
  have hne : ∀ j : Fin 2, x j.rev - x j ≠ 0 := fun j => by
    fin_cases j
    · exact sub_ne_zero.mpr (Ne.symm hx)
    · exact sub_ne_zero.mpr hx
  unfold twoPoleG
  refine HasDerivAt.fun_sum fun j _ => ?_
  have hN : HasDerivAt (fun y : ℂ => x j.rev * (2 * x j * (α * y + γ) + β * (a j * y + 1)))
      (x j.rev * (2 * x j * α + β * a j)) 0 := by
    have h1 := ((hasDerivAt_id (0 : ℂ)).const_mul α).add_const γ
    have h2 := ((hasDerivAt_id (0 : ℂ)).const_mul (a j)).add_const 1
    have := ((h1.const_mul (2 * x j)).add (h2.const_mul β)).const_mul (x j.rev)
    convert this using 1
    · funext y
      simp only [Pi.add_apply, id]
    · ring
  have hD : HasDerivAt (fun y : ℂ => (a j * x j.rev - a j.rev * x j) * y + (x j.rev - x j))
      (a j * x j.rev - a j.rev * x j) 0 := by
    have := ((hasDerivAt_id (0 : ℂ)).const_mul (a j * x j.rev - a j.rev * x j)).add_const
      (x j.rev - x j)
    simpa using this
  have h := hN.div hD (by simpa using hne j)
  convert h using 1
  simp

/-- **[R.15a.3.p3.A6.5]** `three_limits_of_comp_inv` with the common derivative stated as an
equality of `deriv`s of functions differentiable at `0`. -/
theorem three_limits_of_comp_inv_deriv {F₁ F₂ : ℂ → ℝ → ℂ} (g₁ g₂ : ℂ → ℂ → ℂ)
    (h₁ : ∀ ε, ∀ᶠ s : ℝ in atTop, F₁ ε s = g₁ ε ((s : ℂ))⁻¹)
    (h₂ : ∀ ε, ∀ᶠ s : ℝ in atTop, F₂ ε s = g₂ ε ((s : ℂ))⁻¹)
    (hd₁ : ∀ ε, DifferentiableAt ℂ (g₁ ε) 0) (hd₂ : ∀ ε, DifferentiableAt ℂ (g₂ ε) 0)
    (h0 : ∀ ε, g₁ ε 0 = g₂ ε 0) (hd : ∀ ε, deriv (g₁ ε) 0 = deriv (g₂ ε) 0) :
    ∃ L A : ℂ → ℂ,
      (∀ ε, Tendsto (F₁ ε) atTop (𝓝 (L ε))) ∧
      (∀ ε, Tendsto (fun s : ℝ => (s : ℂ) * (F₁ ε s - L ε)) atTop (𝓝 (A ε))) ∧
      ∀ ε, Tendsto (fun s : ℝ => (s : ℂ) * (F₁ ε s - F₂ ε s)) atTop (𝓝 0) :=
  three_limits_of_comp_inv g₁ g₂ (fun ε _ => deriv (g₁ ε) 0) h₁ h₂
    (fun ε => (hd₁ ε).hasDerivAt) (fun ε => by rw [hd ε]; exact (hd₂ ε).hasDerivAt) h0

/-- **[R.15a.3.p3.A6.1] KH.a on `vertexLeft`:** for `t₁ ∈ approxTerm {0, 3} b` the hard map [GE.E14m]
at `ℓ` with loop `1`'s transverse momentum replaced by `v` is the one at `ℓ` with that replacement in
its momenta and the same Jacobian factor (the cut line `7` sees only `ℓ₀⁺` and `q`). With
`vertexLeft_hardMap_lsq`, the Jacobian factor and `k̂⁺` do not depend on `(l_reg², v)`. -/
theorem vertexLeft_hardMap_update_perp (f : Fin th.nf) {b t₁ : GE.Term (CtGraphs.vertexLeft f)}
    (hR : GE.routing (CtGraphs.vertexLeft f) = some b.route) (hl : ∀ h, b.lsub h = GE.MomSub.id _)
    (h₁ : t₁ ∈ (approxTerm {0, 3} b).support) (dir : Fin (CtGraphs.vertexLeft f).g.loops → ℤ)
    (lsq : ℝ) (ℓ : LoopMomenta (CtGraphs.vertexLeft f)) (v : EuclideanSpace ℝ (Fin 2))
    (m : GE.FreeLoop t₁ → ℝ) :
    GE.hardMap t₁ dir lsq (Function.update ℓ ⟨1, by simp [FGraph.loops]⟩
        ((ℓ ⟨1, by simp [FGraph.loops]⟩).1, v)) m =
      (Function.update (GE.hardMap t₁ dir lsq ℓ m).1 ⟨1, by simp [FGraph.loops]⟩
          ⟨((GE.hardMap t₁ dir lsq ℓ m).1 ⟨1, by simp [FGraph.loops]⟩).plus,
            ((GE.hardMap t₁ dir lsq ℓ m).1 ⟨1, by simp [FGraph.loops]⟩).minus, v⟩,
        (GE.hardMap t₁ dir lsq ℓ m).2) := by
  obtain ⟨-, hc0, hc1⟩ := vertexLeft_routing_eq f hR
  have hr1 := (approxTerm_support_fields _ b t₁ h₁).1
  have hc0' : t₁.route.coord ⟨0, by simp [FGraph.loops]⟩ = 1 := by rw [hr1]; exact hc0
  have h01 : (⟨0, by simp [FGraph.loops]⟩ : Fin (CtGraphs.vertexLeft f).g.loops) ≠
      ⟨1, by simp [FGraph.loops]⟩ := by
    intro h; simp [Fin.ext_iff] at h
  refine GE.hardMap_update_perp t₁ dir lsq ℓ _ v m (fun i => ?_) (fun i L w => ?_)
  · rw [GE.vertexLeft_cutReps_get f i]
    exact vertexLeft_loopCoeff_one_eq_zero f t₁.route hc0' 7 (by decide)
  · rw [GE.vertexLeft_cutReps_get f i, vertexLeft_propMom_seven f b hc0 hc1 hl t₁ h₁,
      vertexLeft_propMom_seven f b hc0 hc1 hl t₁ h₁, Function.update_of_ne h01]

/-- **[R.15a.3.p3.A6.1]** `vertexLeft_propMom_seven` with only line `7` of `b` unsubstituted (the
chain base `vertexLeftChainBase f b` substitutes lines `2, 4, 6, 9`). -/
theorem vertexLeft_propMom_seven' (f : Fin th.nf) (b : GE.Term (CtGraphs.vertexLeft f))
    (hc0 : b.route.coord ⟨0, by simp [FGraph.loops]⟩ = 1)
    (hc1 : b.route.coord ⟨1, by simp [FGraph.loops]⟩ = 4)
    (hl7 : b.lsub 7 = GE.MomSub.id _) (t₁ : GE.Term (CtGraphs.vertexLeft f))
    (h₁ : t₁ ∈ (approxTerm {0, 3} b).support) (L : GE.FullLoop (CtGraphs.vertexLeft f)) :
    t₁.factorTerm.propMom 7 L =
      ⟨-(L ⟨0, by simp [FGraph.loops]⟩).plus + (b.route.qCoeff 7 : ℝ) * t₁.factorTerm.kin.q.plus,
        (b.route.qCoeff 7 : ℝ) * t₁.factorTerm.kin.q.minus,
        (b.route.qCoeff 7 : ℝ) • t₁.factorTerm.kin.q.perp⟩ := by
  have hr := (approxTerm_support_fields _ b t₁ h₁).1
  have hout : (CtGraphs.vertexLeft f).g.vtx 7 ∉ ({0, 3} : Finset (Fin 5)) ∧
      (CtGraphs.vertexLeft f).g.vtx ((CtGraphs.vertexLeft f).g.pair 7) ∉ ({0, 3} : Finset (Fin 5)) := by
    simp (config := {decide := true})
  have hl7' : t₁.lsub 7 = (hardSub b.route {0, 3}).comp (GE.MomSub.id _) := by
    rw [approxTerm_support_lsub _ b t₁ h₁]
    simp only [momProj]
    rw [if_pos hout, hl7]
  have c70 := GE.vertexLeft_loopCoeff_seven f b.route hc0
  have c71 := vertexLeft_loopCoeff_one_eq_zero f b.route hc0 7 (by decide)
  have ha := hardSub_comp_id_apply_of_all b.route {0, 3}
    (vertexLeft_mem_inflowLoops f b.route hc0 hc1) L
  change GE.lineMomentum t₁.route t₁.factorTerm.kin.q 7 ((t₁.lsub 7).apply L) = _
  rw [hl7', hr]
  simp only [GE.lineMomentum, GE.lcAdd, GE.zlin, GE.lcZsmul, ha, mul_zero, smul_zero,
    Finset.sum_const_zero, zero_add]
  rw [vertexLeft_sum_loops f, c70, c71]
  push_cast
  ring_nf

/-- **[R.15a.3.p3.A6.1] KH.a on `vertexLeft`, general base:** `vertexLeft_hardMap_update_perp` for
`t ∈ approxTerm {0, 3} b` with `b` in canonical coordinates and only line `7` unsubstituted (covers
`t₁ ∈ T_{0,3} b` and the chain term `t₂′ ∈ T_{0,3} (vertexLeftChainBase f b)`). -/
theorem vertexLeft_hardMap_update_perp' (f : Fin th.nf) {b t₁ : GE.Term (CtGraphs.vertexLeft f)}
    (hc0 : b.route.coord ⟨0, by simp [FGraph.loops]⟩ = 1)
    (hc1 : b.route.coord ⟨1, by simp [FGraph.loops]⟩ = 4)
    (hl7 : b.lsub 7 = GE.MomSub.id _)
    (h₁ : t₁ ∈ (approxTerm {0, 3} b).support) (dir : Fin (CtGraphs.vertexLeft f).g.loops → ℤ)
    (lsq : ℝ) (ℓ : LoopMomenta (CtGraphs.vertexLeft f)) (v : EuclideanSpace ℝ (Fin 2))
    (m : GE.FreeLoop t₁ → ℝ) :
    GE.hardMap t₁ dir lsq (Function.update ℓ ⟨1, by simp [FGraph.loops]⟩
        ((ℓ ⟨1, by simp [FGraph.loops]⟩).1, v)) m =
      (Function.update (GE.hardMap t₁ dir lsq ℓ m).1 ⟨1, by simp [FGraph.loops]⟩
          ⟨((GE.hardMap t₁ dir lsq ℓ m).1 ⟨1, by simp [FGraph.loops]⟩).plus,
            ((GE.hardMap t₁ dir lsq ℓ m).1 ⟨1, by simp [FGraph.loops]⟩).minus, v⟩,
        (GE.hardMap t₁ dir lsq ℓ m).2) := by
  have hr1 := (approxTerm_support_fields _ b t₁ h₁).1
  have hc0' : t₁.route.coord ⟨0, by simp [FGraph.loops]⟩ = 1 := by rw [hr1]; exact hc0
  have h01 : (⟨0, by simp [FGraph.loops]⟩ : Fin (CtGraphs.vertexLeft f).g.loops) ≠
      ⟨1, by simp [FGraph.loops]⟩ := by
    intro h; simp [Fin.ext_iff] at h
  refine GE.hardMap_update_perp t₁ dir lsq ℓ _ v m (fun i => ?_) (fun i L w => ?_)
  · rw [GE.vertexLeft_cutReps_get f i]
    exact vertexLeft_loopCoeff_one_eq_zero f t₁.route hc0' 7 (by decide)
  · rw [GE.vertexLeft_cutReps_get f i, vertexLeft_propMom_seven' f b hc0 hc1 hl7 t₁ h₁,
      vertexLeft_propMom_seven' f b hc0 hc1 hl7 t₁ h₁, Function.update_of_ne h01]

namespace GE

variable {nf : ℕ} {Γ : CutGraph nf}

/-- **[R.15a.3.p3.h5zz33]** Factor-kinematics variant of `minusValue_hardMap_lfLoop`: the
denominators of `G` use `sqD t.factorTerm` and `t.factorTerm.propMom` (B68 (A)) while the momenta
are the hard map of `t`; same residue sum with `x = p_fac⁺ · freeSlope`, `E = −p_fac²` at `m = 0`. -/
theorem minusValue_hardMap_lfLoop_factor (t : Term Γ) [Unique (FreeLoop t)]
    (hv : virtFree t = fun _ => true) (dir : Fin Γ.g.loops → ℤ) (lsq : ℝ) (ℓ : LoopMomenta Γ)
    (e : Bool) (η : ℝ) (hη : 0 < η)
    {k : Fin Γ.g.loops} {i : Fin (cutReps (Γ := Γ)).length} (hk : t.hardPlus = some k)
    (hi : hardCut t k = some i)
    (hfree : ∀ (i : Fin (cutReps (Γ := Γ)).length) (j : Fin Γ.g.loops), cutLoop t j = false →
      t.route.loopCoeff ((cutReps (Γ := Γ)).get i) j = 0)
    (hlsub : ∀ j', cutLoop t j' = false →
      ∑ j, (t.route.loopCoeff ((cutReps (Γ := Γ)).get i) j : ℝ) *
        (t.lsub ((cutReps (Γ := Γ)).get i) j j').minus = 0)
    {n : ℕ} (hs : Fin n → Fin Γ.g.nH) (G : HardSplit Γ → ℂ) (P : ℂ[X])
    (hG : ∀ m : FreeLoop t → ℝ, G ⟨dir, (hardMap t dir lsq ℓ m).1, lsq, e⟩ =
      P.eval ((m default : ℝ) : ℂ) / ∏ j, Model.SM.feynmanDenom true
        (sqD t.factorTerm ⟨dir, (hardMap t dir lsq ℓ m).1, lsq, e⟩ (hs j)) η)
    (hx : ∀ j, (t.factorTerm.propMom (hs j) (hardMap t dir lsq ℓ 0).1).plus *
      freeSlope t (hs j) (default : FreeLoop t).1 ≠ 0)
    (hinj : Function.Injective fun j => LF.lfPole
      ((t.factorTerm.propMom (hs j) (hardMap t dir lsq ℓ 0).1).plus *
        freeSlope t (hs j) (default : FreeLoop t).1)
      0 (-(sqD t.factorTerm ⟨dir, (hardMap t dir lsq ℓ 0).1, lsq, e⟩ (hs j)).re) η)
    (hdeg : P.natDegree + 1 ≤ n) :
    LF.minusValue (virtFree t) (fun m : FreeLoop t → ℝ =>
        ((hardMap t dir lsq ℓ m).2 : ℂ) * G ⟨dir, (hardMap t dir lsq ℓ m).1, lsq, e⟩) =
      (∏ j, (2 * (((t.factorTerm.propMom (hs j) (hardMap t dir lsq ℓ 0).1).plus *
          freeSlope t (hs j) (default : FreeLoop t).1 : ℝ) : ℂ)))⁻¹ *
        (2 * Real.pi * Complex.I * ∑ j ∈ Finset.univ.filter (fun j =>
            (t.factorTerm.propMom (hs j) (hardMap t dir lsq ℓ 0).1).plus *
              freeSlope t (hs j) (default : FreeLoop t).1 < 0),
          LF.residue (fun j => LF.lfPole
            ((t.factorTerm.propMom (hs j) (hardMap t dir lsq ℓ 0).1).plus *
              freeSlope t (hs j) (default : FreeLoop t).1)
            0 (-(sqD t.factorTerm ⟨dir, (hardMap t dir lsq ℓ 0).1, lsq, e⟩ (hs j)).re) η)
            (Polynomial.C (((hardMap t dir lsq ℓ 0).2 : ℝ) : ℂ) * P) j) := by
  set x : Fin n → ℝ := fun j => (t.factorTerm.propMom (hs j) (hardMap t dir lsq ℓ 0).1).plus *
    freeSlope t (hs j) (default : FreeLoop t).1 with hxdef
  set E : Fin n → ℝ := fun j => -(sqD t.factorTerm ⟨dir, (hardMap t dir lsq ℓ 0).1, lsq, e⟩ (hs j)).re
    with hEdef
  have key := LF.minusValue_lfLoop (ι := FreeLoop t) x (fun _ => 0) E η hη hx hinj
    (Polynomial.C (((hardMap t dir lsq ℓ 0).2 : ℝ) : ℂ) * P)
    (by have := Polynomial.natDegree_C_mul_le (((hardMap t dir lsq ℓ 0).2 : ℝ) : ℂ) P; omega)
  rw [hv, ← key]
  congr 1
  funext m
  rw [hG m, hardMap_eq_freeShift t dir lsq ℓ hk hi hfree hlsub m, Polynomial.eval_mul,
    Polynomial.eval_C, mul_div_assoc]
  congr 2
  letI : Unique (FreeLoop t.factorTerm) := ‹Unique (FreeLoop t)›
  refine Finset.prod_congr rfl fun j _ => ?_
  have h := feynmanDenom_freeShift t.factorTerm dir (hardMap t dir lsq ℓ 0).1 lsq e (hs j) η m
  exact h

/-- **[R.15a.3.p3.A6.1] KH.d step 2a, two-pole residue with shifted energies:** for a constant
numerator `c` and poles `zⱼ = (Eⱼ + Dⱼ − iη)/(2xⱼ)` (`Dⱼ` the `v`-dependent cross terms), the
residue at `zⱼ` is `2xⱼxₖ c/(Qⱼ + (xₖDⱼ − xⱼDₖ))`, `Qⱼ = (Eⱼ − iη)xₖ − (Eₖ − iη)xⱼ` (`k = j.rev`):
the form `N₀/(Q + w r κ·e_φ)` of KH.b once `Dⱼ` is linear in `v`. -/
theorem twoPole_residue_C (x E D : Fin 2 → ℝ) (η : ℝ) (c : ℂ) (hx : ∀ j, x j ≠ 0) (j : Fin 2) :
    LF.residue (fun j => LF.lfPole (x j) 0 (E j + D j) η) (C c) j =
      2 * (x j : ℂ) * x j.rev * c /
        ((((E j : ℂ) - η * Complex.I) * x j.rev - ((E j.rev : ℂ) - η * Complex.I) * x j) +
          ((x j.rev : ℂ) * D j - x j * D j.rev)) := by
  have hj : (x j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hx j)
  have hk : (x j.rev : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hx j.rev)
  have hz : LF.lfPole (x j) 0 (E j + D j) η - LF.lfPole (x j.rev) 0 (E j.rev + D j.rev) η =
      ((((E j : ℂ) - η * Complex.I) * x j.rev - ((E j.rev : ℂ) - η * Complex.I) * x j) +
          ((x j.rev : ℂ) * D j - x j * D j.rev)) / (2 * x j * x j.rev) := by
    simp only [LF.lfPole]
    push_cast
    field_simp
    ring
  rw [residue_fin_two, Polynomial.eval_C, hz, div_div_eq_mul_div]
  ring

/-- **[R.15a.3.p3.A6.1] KH.d step 2c:** at the shell point the poles are
`Eⱼ = aⱼ + tt + 2cⱼ r κⱼ·e_φ`; the residue for a constant numerator `c₀` is then the cross-pole
term of `limUnder_crossShell_isBigO`: `2xⱼxₖc₀/((Aⱼtt + Bⱼ) + iηCⱼ + 2 r (pⱼ cos φ + qⱼ sin φ))`
with `Aⱼ = xₖ − xⱼ`, `Bⱼ = aⱼxₖ − aₖxⱼ`, `Cⱼ = −(xₖ − xⱼ)`, `pⱼ = xₖcⱼκⱼ,₀ − xⱼcₖκₖ,₀` (same for `q`). -/
theorem residue_shell_cross (x a c κ₀ κ₁ : Fin 2 → ℝ) (tt r φ η : ℝ) (c₀ : ℂ)
    (hx : ∀ j, x j ≠ 0) (j : Fin 2) :
    LF.residue (fun j => LF.lfPole (x j) 0
        (a j + tt + 2 * c j * r * (κ₀ j * Real.cos φ + κ₁ j * Real.sin φ)) η) (C c₀) j =
      2 * (x j : ℂ) * x j.rev * c₀ /
        ((((x j.rev - x j) * tt + (a j * x j.rev - a j.rev * x j) : ℝ) : ℂ) +
          ((η * (-(x j.rev - x j)) : ℝ) : ℂ) * Complex.I + ((2 : ℝ) : ℂ) *
            ((r * ((x j.rev * c j * κ₀ j - x j * c j.rev * κ₀ j.rev) * Real.cos φ +
              (x j.rev * c j * κ₁ j - x j * c j.rev * κ₁ j.rev) * Real.sin φ) : ℝ) : ℂ)) := by
  refine (twoPole_residue_C x (fun j => a j + tt)
    (fun j => 2 * c j * r * (κ₀ j * Real.cos φ + κ₁ j * Real.sin φ)) η c₀ hx j).trans ?_
  congr 1
  push_cast
  ring

/-- **[R.15a.3.p3.A6.1] KH.d step 1, frame lemma:** the pointwise compensator input [GE.E30b] at
`(l_reg² = lsq, v)` is the measure prefactor times the residue sum of [R.15a.3.p3.h5zz33] at the
momenta `ℓv = ℓ` with loop `u`'s transverse momentum `v`, split `extra = true`, numerators in
`d = 4 − 2ε`. -/
theorem uvBarPoint_eq_residue (t : Term Γ) [Unique (FreeLoop t)]
    (hv : virtFree t = fun _ => true) (u : Fin Γ.g.loops) (ℓ : LoopMomenta Γ) (ε : ℂ) (lsq : ℝ)
    (v : EuclideanSpace ℝ (Fin 2)) (η : ℝ) (hη : 0 < η)
    {k : Fin Γ.g.loops} {i : Fin (cutReps (Γ := Γ)).length} (hk : t.hardPlus = some k)
    (hi : hardCut t k = some i)
    (hfree : ∀ (i : Fin (cutReps (Γ := Γ)).length) (j : Fin Γ.g.loops), cutLoop t j = false →
      t.route.loopCoeff ((cutReps (Γ := Γ)).get i) j = 0)
    (hlsub : ∀ j', cutLoop t j' = false →
      ∑ j, (t.route.loopCoeff ((cutReps (Γ := Γ)).get i) j : ℝ) *
        (t.lsub ((cutReps (Γ := Γ)).get i) j j').minus = 0)
    {n : ℕ} (hs : Fin n → Fin Γ.g.nH) (P : ℂ[X])
    (hG : ∀ m : FreeLoop t → ℝ,
      preIntegrandD t ⟨Pi.single u 1,
          (hardMap t (Pi.single u 1) lsq (Function.update ℓ u ((ℓ u).1, v)) m).1, lsq, true⟩
          η (4 - 2 * ε) =
        P.eval ((m default : ℝ) : ℂ) / ∏ j, Model.SM.feynmanDenom true
          (sqD t.factorTerm ⟨Pi.single u 1,
            (hardMap t (Pi.single u 1) lsq (Function.update ℓ u ((ℓ u).1, v)) m).1, lsq, true⟩
            (hs j)) η)
    (hx : ∀ j, (t.factorTerm.propMom (hs j)
        (hardMap t (Pi.single u 1) lsq (Function.update ℓ u ((ℓ u).1, v)) 0).1).plus *
      freeSlope t (hs j) (default : FreeLoop t).1 ≠ 0)
    (hinj : Function.Injective fun j => LF.lfPole
      ((t.factorTerm.propMom (hs j)
          (hardMap t (Pi.single u 1) lsq (Function.update ℓ u ((ℓ u).1, v)) 0).1).plus *
        freeSlope t (hs j) (default : FreeLoop t).1)
      0 (-(sqD t.factorTerm ⟨Pi.single u 1,
          (hardMap t (Pi.single u 1) lsq (Function.update ℓ u ((ℓ u).1, v)) 0).1, lsq, true⟩
          (hs j)).re) η)
    (hdeg : P.natDegree + 1 ≤ n) :
    uvBarPoint t u ℓ ε lsq v η =
      ((2 * Real.pi : ℂ) ^ (4 * Γ.g.loops))⁻¹ *
          (cutJac t (Function.update ℓ u ((ℓ u).1, v)) : ℂ) *
        ((∏ j, (2 * (((t.factorTerm.propMom (hs j)
            (hardMap t (Pi.single u 1) lsq (Function.update ℓ u ((ℓ u).1, v)) 0).1).plus *
              freeSlope t (hs j) (default : FreeLoop t).1 : ℝ) : ℂ)))⁻¹ *
          (2 * Real.pi * Complex.I * ∑ j ∈ Finset.univ.filter (fun j =>
            (t.factorTerm.propMom (hs j)
              (hardMap t (Pi.single u 1) lsq (Function.update ℓ u ((ℓ u).1, v)) 0).1).plus *
                freeSlope t (hs j) (default : FreeLoop t).1 < 0),
            LF.residue (fun j => LF.lfPole
              ((t.factorTerm.propMom (hs j)
                (hardMap t (Pi.single u 1) lsq (Function.update ℓ u ((ℓ u).1, v)) 0).1).plus *
                  freeSlope t (hs j) (default : FreeLoop t).1)
              0 (-(sqD t.factorTerm ⟨Pi.single u 1,
                (hardMap t (Pi.single u 1) lsq (Function.update ℓ u ((ℓ u).1, v)) 0).1, lsq,
                  true⟩ (hs j)).re) η)
              (Polynomial.C (((hardMap t (Pi.single u 1) lsq
                (Function.update ℓ u ((ℓ u).1, v)) 0).2 : ℝ) : ℂ) * P) j)) := by
  simp only [uvBarPoint]
  rw [minusValue_hardMap_lfLoop_factor t hv _ _ _ true η hη hk hi hfree hlsub hs
    (fun H => preIntegrandD t H η (4 - 2 * ε)) P hG hx hinj hdeg]

/-- **[R.15a.3.p3.A6.1] Step (d)(ii), generic:** if a term with one free (virtual) loop has
an `l_reg²`-independent hard map (`hlsq`), lines `hs` with `ltCoeff² = 1` in the factor
kinematics, and pre-integrand `(C (α η + tt γ η) + C (β η) X)(m) / ∏ⱼ (p_{hs j}² + iη)` at the
hard momenta, then for large `tt` its compensator input [GE.E30a] is `twoPoleG` at `1/tt`
(h5zz33 in factor form, then `tendsto_residue_sum_twoPoleG`; the poles are distinct for every
`η > 0` since `x₀ ≠ x₁`).
TODO (B62 After #194): restate on the σ/φ average (hypotheses `hlsq`/`hG` describe the old
frame `v = 0`, `lsq = -tt`, `extra = false`). -/
theorem uvBarInput_eventually_twoPoleG (t : Term Γ) [Unique (FreeLoop t)]
    (hv : virtFree t = fun _ => true) (u : Fin Γ.g.loops) (ℓ : LoopMomenta Γ) (ε : ℂ)
    {k : Fin Γ.g.loops} {i : Fin (cutReps (Γ := Γ)).length} (hk : t.hardPlus = some k)
    (hi : hardCut t k = some i)
    (hfree : ∀ (i : Fin (cutReps (Γ := Γ)).length) (j : Fin Γ.g.loops), cutLoop t j = false →
      t.route.loopCoeff ((cutReps (Γ := Γ)).get i) j = 0)
    (hlsub : ∀ j', cutLoop t j' = false →
      ∑ j, (t.route.loopCoeff ((cutReps (Γ := Γ)).get i) j : ℝ) *
        (t.lsub ((cutReps (Γ := Γ)).get i) j j').minus = 0)
    (hlsq : ∀ (tt : ℝ) (m : FreeLoop t → ℝ),
      hardMap t (Pi.single u 1) (-tt) (Function.update ℓ u ((ℓ u).1, 0)) m =
        hardMap t (Pi.single u 1) 0 (Function.update ℓ u ((ℓ u).1, 0)) m)
    (hs : Fin 2 → Fin Γ.g.nH)
    (hc : ∀ j, ltCoeff t.factorTerm (Pi.single u 1) (hs j) ^ 2 = 1)
    (x a : Fin 2 → ℝ)
    (hxdef : ∀ j, x j = (t.factorTerm.propMom (hs j)
      (hardMap t (Pi.single u 1) 0 (Function.update ℓ u ((ℓ u).1, 0)) 0).1).plus *
        freeSlope t (hs j) (default : FreeLoop t).1)
    (hadef : ∀ j, a j = -(sqD t.factorTerm ⟨Pi.single u 1,
      (hardMap t (Pi.single u 1) 0 (Function.update ℓ u ((ℓ u).1, 0)) 0).1, 0, false⟩ (hs j)).re)
    (hx0 : x 0 ≠ 0) (hx1 : x 1 ≠ 0) (hx : x 0 ≠ x 1)
    {α β γ : ℝ → ℂ} {α₀ β₀ γ₀ : ℂ} (hα : Tendsto α (𝓝[>] 0) (𝓝 α₀))
    (hβ : Tendsto β (𝓝[>] 0) (𝓝 β₀)) (hγ : Tendsto γ (𝓝[>] 0) (𝓝 γ₀))
    (hG : ∀ (tt η : ℝ), 0 < η → ∀ m : FreeLoop t → ℝ,
      preIntegrandD t ⟨Pi.single u 1,
          (hardMap t (Pi.single u 1) (-tt) (Function.update ℓ u ((ℓ u).1, 0)) m).1, -tt, false⟩
          η (4 - 2 * ε) =
        (C (α η + tt * γ η) + C (β η) * X).eval ((m default : ℝ) : ℂ) /
          ∏ j, Model.SM.feynmanDenom true (sqD t.factorTerm ⟨Pi.single u 1,
            (hardMap t (Pi.single u 1) (-tt) (Function.update ℓ u ((ℓ u).1, 0)) m).1, -tt,
              false⟩ (hs j)) η) :
    ∀ᶠ tt : ℝ in atTop, uvBarInput t u ℓ ε tt =
      ((2 * Real.pi : ℂ) ^ (4 * Γ.g.loops))⁻¹ *
          (cutJac t (Function.update ℓ u ((ℓ u).1, 0)) : ℂ) *
        ((∏ j, (2 * ((x j : ℝ) : ℂ)))⁻¹ * (2 * Real.pi * Complex.I *
          twoPoleG (fun j => (x j : ℂ)) (fun j => (a j : ℂ))
            ((((hardMap t (Pi.single u 1) 0 (Function.update ℓ u ((ℓ u).1, 0)) 0).2 : ℝ) : ℂ) * α₀)
            ((((hardMap t (Pi.single u 1) 0 (Function.update ℓ u ((ℓ u).1, 0)) 0).2 : ℝ) : ℂ) * β₀)
            ((((hardMap t (Pi.single u 1) 0 (Function.update ℓ u ((ℓ u).1, 0)) 0).2 : ℝ) : ℂ) * γ₀)
            (Finset.univ.filter fun j => x j < 0) (tt : ℂ)⁻¹)) := by
  sorry

/-- **[R.15a.3.p3.A6.1]** The plus component of a line momentum does not see loop `u`'s
transverse momentum (`propMom_update_perp`). -/
theorem propMom_update_perp_plus (t : Term Γ) (h : Fin Γ.g.nH) (L : FullLoop Γ)
    (u : Fin Γ.g.loops) (w : EuclideanSpace ℝ (Fin 2)) :
    (t.propMom h (Function.update L u ⟨(L u).plus, (L u).minus, w⟩)).plus =
      (t.propMom h L).plus := by
  have e : Function.update L u ⟨(L u).plus, (L u).minus, (L u).perp⟩ = L :=
    Function.update_eq_self u L
  calc (t.propMom h (Function.update L u ⟨(L u).plus, (L u).minus, w⟩)).plus
      = (t.propMom h (Function.update L u ⟨(L u).plus, (L u).minus, 0⟩)).plus := by
        rw [propMom_update_perp t h L u w]
    _ = (t.propMom h (Function.update L u ⟨(L u).plus, (L u).minus, (L u).perp⟩)).plus := by
        rw [propMom_update_perp t h L u (L u).perp]
    _ = (t.propMom h L).plus := by rw [e]

set_option maxHeartbeats 1000000 in
/-- **[R.15a.3.p3.A6.1] KH.d (new KH), generic:** for a term with one free (virtual) loop whose
cut lines do not see loop `u`'s transverse momentum (`hu`, `hp`), with an `l_reg²`-independent hard
map at `ℓ0` (`hlsq`), lines `hs` with `ltCoeff² = 1` and pre-integrand `α η / ∏ⱼ (p_{hs j}² + iη)`
at the hard momenta of every point `(l_reg², v)` (split `extra = true`), the compensator input
[GE.E30a] is the old-frame `twoPoleG` value at `1/tt` up to `O(tt⁻²)` (`Re ε < 1`): step 2c
(`uvBarPoint_eq_residue` at the shell point, `sqD_hardMap_shell`, `residue_shell_cross`), then
`limUnder_crossShell_isBigO` and `twoPoleG_inv_eq_cross`. -/
theorem uvBarInput_isBigO_twoPoleG (t : Term Γ) [Unique (FreeLoop t)]
    (hv : virtFree t = fun _ => true) (u : Fin Γ.g.loops) (ℓ : LoopMomenta Γ) {ε : ℂ}
    (hε : ε.re < 1)
    {k : Fin Γ.g.loops} {i : Fin (cutReps (Γ := Γ)).length} (hk : t.hardPlus = some k)
    (hi : hardCut t k = some i)
    (hfree : ∀ (i : Fin (cutReps (Γ := Γ)).length) (j : Fin Γ.g.loops), cutLoop t j = false →
      t.route.loopCoeff ((cutReps (Γ := Γ)).get i) j = 0)
    (hlsub : ∀ j', cutLoop t j' = false →
      ∑ j, (t.route.loopCoeff ((cutReps (Γ := Γ)).get i) j : ℝ) *
        (t.lsub ((cutReps (Γ := Γ)).get i) j j').minus = 0)
    (hu : ∀ i, t.route.loopCoeff ((cutReps (Γ := Γ)).get i) u = 0)
    (hp : ∀ i (L : FullLoop Γ) (w : EuclideanSpace ℝ (Fin 2)),
      t.factorTerm.propMom ((cutReps (Γ := Γ)).get i)
          (Function.update L u ⟨(L u).plus, (L u).minus, w⟩) =
        t.factorTerm.propMom ((cutReps (Γ := Γ)).get i) L)
    (hlsq : ∀ (lsq : ℝ) (m : FreeLoop t → ℝ),
      hardMap t (Pi.single u 1) lsq (Function.update ℓ u ((ℓ u).1, 0)) m =
        hardMap t (Pi.single u 1) 0 (Function.update ℓ u ((ℓ u).1, 0)) m)
    (hs : Fin 2 → Fin Γ.g.nH)
    (hc : ∀ j, ltCoeff t.factorTerm (Pi.single u 1) (hs j) ^ 2 = 1)
    (x a : Fin 2 → ℝ)
    (hxdef : ∀ j, x j = (t.factorTerm.propMom (hs j)
      (hardMap t (Pi.single u 1) 0 (Function.update ℓ u ((ℓ u).1, 0)) 0).1).plus *
        freeSlope t (hs j) (default : FreeLoop t).1)
    (hadef : ∀ j, a j = -(sqD t.factorTerm ⟨Pi.single u 1,
      (hardMap t (Pi.single u 1) 0 (Function.update ℓ u ((ℓ u).1, 0)) 0).1, 0, false⟩ (hs j)).re)
    (hx0 : x 0 ≠ 0) (hx1 : x 1 ≠ 0) (hx : x 0 ≠ x 1)
    {α : ℝ → ℂ} {α₀ : ℂ} (hα : Tendsto α (𝓝[>] 0) (𝓝 α₀))
    (hG : ∀ (lsq : ℝ) (v : EuclideanSpace ℝ (Fin 2)) (η : ℝ), 0 < η → ∀ m : FreeLoop t → ℝ,
      preIntegrandD t ⟨Pi.single u 1,
          (hardMap t (Pi.single u 1) lsq (Function.update ℓ u ((ℓ u).1, v)) m).1, lsq, true⟩
          η (4 - 2 * ε) =
        (C (α η)).eval ((m default : ℝ) : ℂ) /
          ∏ j, Model.SM.feynmanDenom true (sqD t.factorTerm ⟨Pi.single u 1,
            (hardMap t (Pi.single u 1) lsq (Function.update ℓ u ((ℓ u).1, v)) m).1, lsq,
              true⟩ (hs j)) η) :
    Asymptotics.IsBigO atTop (fun tt : ℝ => uvBarInput t u ℓ ε tt -
      ((2 * Real.pi : ℂ) ^ (4 * Γ.g.loops))⁻¹ *
          (cutJac t (Function.update ℓ u ((ℓ u).1, 0)) : ℂ) *
        ((∏ j, (2 * ((x j : ℝ) : ℂ)))⁻¹ * (2 * Real.pi * Complex.I *
          twoPoleG (fun j => (x j : ℂ)) (fun j => (a j : ℂ))
            ((((hardMap t (Pi.single u 1) 0 (Function.update ℓ u ((ℓ u).1, 0)) 0).2 : ℝ) : ℂ) * α₀)
            0 0 (Finset.univ.filter fun j => x j < 0) (tt : ℂ)⁻¹)))
      fun tt : ℝ => (tt ^ 2)⁻¹ := by
  have hxne : ∀ j, x j ≠ 0 := fun j => by fin_cases j; exacts [hx0, hx1]
  have hc' : ∀ j, (∑ i, (t.factorTerm.route.loopCoeff (hs j) i : ℝ) *
      (t.factorTerm.lsub (hs j) i u).perp) ^ 2 = 1 := fun j => by
    have h := hc j
    rw [ltCoeff_single] at h
    exact_mod_cast h
  -- the hard map at `(lsq, v)` is the one at `(0, ℓ0)` with loop `u`'s transverse entry `v`
  have hHM : ∀ (lsq : ℝ) (v : EuclideanSpace ℝ (Fin 2)) (m : FreeLoop t → ℝ),
      hardMap t (Pi.single u 1) lsq (Function.update ℓ u ((ℓ u).1, v)) m =
        (Function.update (hardMap t (Pi.single u 1) 0 (Function.update ℓ u ((ℓ u).1, 0)) m).1 u
          ⟨((hardMap t (Pi.single u 1) 0 (Function.update ℓ u ((ℓ u).1, 0)) m).1 u).plus,
            ((hardMap t (Pi.single u 1) 0 (Function.update ℓ u ((ℓ u).1, 0)) m).1 u).minus, v⟩,
          (hardMap t (Pi.single u 1) 0 (Function.update ℓ u ((ℓ u).1, 0)) m).2) := by
    intro lsq v m
    have h := hardMap_update_perp t (Pi.single u 1) lsq (Function.update ℓ u ((ℓ u).1, 0)) u v m
      hu hp
    simp only [Function.update_idem, Function.update_self] at h
    rw [h, hlsq lsq m]
  have hxs : ∀ j (lsq : ℝ) (v : EuclideanSpace ℝ (Fin 2)),
      (t.factorTerm.propMom (hs j)
        (hardMap t (Pi.single u 1) lsq (Function.update ℓ u ((ℓ u).1, v)) 0).1).plus *
        freeSlope t (hs j) (default : FreeLoop t).1 = x j := by
    intro j lsq v
    rw [hxdef j, hHM lsq v 0, propMom_update_perp_plus]
  have hJ : ∀ (lsq : ℝ) (v : EuclideanSpace ℝ (Fin 2)),
      (hardMap t (Pi.single u 1) lsq (Function.update ℓ u ((ℓ u).1, v)) 0).2 =
        (hardMap t (Pi.single u 1) 0 (Function.update ℓ u ((ℓ u).1, 0)) 0).2 := by
    intro lsq v
    rw [hHM lsq v 0]
  have hE : ∀ j (tt σ φ : ℝ), 0 ≤ tt → σ ≤ 1 →
      -(sqD t.factorTerm ⟨Pi.single u 1, (hardMap t (Pi.single u 1) (-(tt * σ))
        (Function.update ℓ u ((ℓ u).1, Real.sqrt (tt * (1 - σ)) • !₂[Real.cos φ, Real.sin φ]))
          0).1, -(tt * σ), true⟩ (hs j)).re =
        a j + tt + 2 * (∑ i, (t.factorTerm.route.loopCoeff (hs j) i : ℝ) *
          (t.factorTerm.lsub (hs j) i u).perp) * Real.sqrt (tt * (1 - σ)) *
          ((t.factorTerm.propMom (hs j)
              (hardMap t (Pi.single u 1) 0 (Function.update ℓ u ((ℓ u).1, 0)) 0).1).perp 0 *
              Real.cos φ +
            (t.factorTerm.propMom (hs j)
              (hardMap t (Pi.single u 1) 0 (Function.update ℓ u ((ℓ u).1, 0)) 0).1).perp 1 *
              Real.sin φ) := by
    intro j tt σ φ htt hσ
    rw [sqD_hardMap_shell t (Pi.single u 1) (-(tt * σ)) ℓ u 0 hu hp htt hσ φ true (hs j),
      hlsq, hadef j, Complex.sub_re, Complex.ofReal_re]
    have h1 : sqD t.factorTerm ⟨Pi.single u 1,
        (hardMap t (Pi.single u 1) 0 (Function.update ℓ u ((ℓ u).1, 0)) 0).1, 0, true⟩ (hs j) =
      sqD t.factorTerm ⟨Pi.single u 1,
        (hardMap t (Pi.single u 1) 0 (Function.update ℓ u ((ℓ u).1, 0)) 0).1, 0, false⟩ (hs j) :=
      rfl
    rw [h1]
    linear_combination tt * hc' j
  obtain ⟨c, hcd⟩ : ∃ c : Fin 2 → ℝ, ∀ j, c j = ∑ i, (t.factorTerm.route.loopCoeff (hs j) i : ℝ) *
      (t.factorTerm.lsub (hs j) i u).perp := ⟨_, fun j => rfl⟩
  obtain ⟨κ₀, hκ₀⟩ : ∃ κ₀ : Fin 2 → ℝ, ∀ j, κ₀ j = (t.factorTerm.propMom (hs j)
      (hardMap t (Pi.single u 1) 0 (Function.update ℓ u ((ℓ u).1, 0)) 0).1).perp 0 :=
    ⟨_, fun j => rfl⟩
  obtain ⟨κ₁, hκ₁⟩ : ∃ κ₁ : Fin 2 → ℝ, ∀ j, κ₁ j = (t.factorTerm.propMom (hs j)
      (hardMap t (Pi.single u 1) 0 (Function.update ℓ u ((ℓ u).1, 0)) 0).1).perp 1 :=
    ⟨_, fun j => rfl⟩
  obtain ⟨h2, hh2⟩ : ∃ h2 : ℝ,
      (hardMap t (Pi.single u 1) 0 (Function.update ℓ u ((ℓ u).1, 0)) 0).2 = h2 := ⟨_, rfl⟩
  simp only [← hcd, ← hκ₀, ← hκ₁] at hE
  rw [hh2] at hJ
  rw [hh2]
  have hA : ∀ j, x j.rev - x j ≠ 0 := fun j => by
    fin_cases j
    · exact sub_ne_zero.mpr (Ne.symm hx)
    · exact sub_ne_zero.mpr hx
  set K : ℂ := ((2 * Real.pi : ℂ) ^ (4 * Γ.g.loops))⁻¹ *
    (cutJac t (Function.update ℓ u ((ℓ u).1, 0)) : ℂ) *
      ((∏ j, (2 * ((x j : ℝ) : ℂ)))⁻¹ * (2 * Real.pi * Complex.I)) with hK
  have hpt : ∀ tt σ η φ : ℝ, 0 ≤ tt → σ ≤ 1 → 0 < η →
      uvBarPoint t u ℓ ε (-(tt * σ)) (Real.sqrt (tt * (1 - σ)) • !₂[Real.cos φ, Real.sin φ]) η =
        K * α η * ∑ j ∈ Finset.univ.filter (fun j => x j < 0), 2 * (x j : ℂ) * x j.rev * h2 /
          ((((x j.rev - x j) * tt + (a j * x j.rev - a j.rev * x j) : ℝ) : ℂ) +
            ((η * (-(x j.rev - x j)) : ℝ) : ℂ) * Complex.I + ((2 : ℝ) : ℂ) *
              ((Real.sqrt (tt * (1 - σ)) *
                ((x j.rev * c j * κ₀ j - x j * c j.rev * κ₀ j.rev) * Real.cos φ +
                  (x j.rev * c j * κ₁ j - x j * c j.rev * κ₁ j.rev) * Real.sin φ) : ℝ) : ℂ)) := by
    intro tt σ η φ htt hσ hη
    rw [uvBarPoint_eq_residue t hv u ℓ ε (-(tt * σ)) _ η hη hk hi hfree hlsub hs (C (α η))
      (hG _ _ η hη) (fun j => by rw [hxs]; exact hxne j)
      (by simp only [hxs]; exact LF.lfPole_injective_two x _ η hη.ne' hxne hx) (by simp)]
    simp only [hxs, hE _ tt σ φ htt hσ, hJ, cutJac_update_perp, ← Polynomial.C_mul]
    rw [Finset.sum_congr rfl fun j _ =>
      residue_shell_cross x a c κ₀ κ₁ tt (Real.sqrt (tt * (1 - σ))) φ η _ hxne j]
    simp only [hK, Finset.mul_sum, cutJac_update_perp]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have main := limUnder_crossShell_isBigO (S := uvBarShell t u ℓ ε) hε K hα
    (Finset.univ.filter fun j => x j < 0) (fun j => 2 * (x j : ℂ) * x j.rev * h2)
    (fun j => x j.rev - x j) (fun j => a j * x j.rev - a j.rev * x j) (fun j => -(x j.rev - x j))
    (fun j => x j.rev * c j * κ₀ j - x j * c j.rev * κ₀ j.rev)
    (fun j => x j.rev * c j * κ₁ j - x j * c j.rev * κ₁ j.rev) hA 2 one_pos (by
      filter_upwards [eventually_ge_atTop 0] with tt htt η hη σ hσ
      simp only [uvBarShell]
      rw [intervalIntegral.integral_congr fun φ _ => hpt tt σ η φ htt hσ.2 hη.1,
        intervalIntegral.integral_const_mul]
      ring)
  refine main.congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_all.2 fun j =>
    eventually_crossQ_bounds (hA j) (a j * x j.rev - a j.rev * x j) 0] with tt htt
  have hden : ∀ j, (x j.rev - x j) * tt + (a j * x j.rev - a j.rev * x j) ≠ 0 := fun j => by
    intro h
    have h1 := (htt j).2.1
    rw [h, abs_zero] at h1
    have := mul_pos (abs_pos.mpr (hA j)) (htt j).1
    linarith
  beta_reduce
  rw [twoPoleG_inv_eq_cross x a _ _ (htt 0).1.ne' hden]
  congr 1
  simp only [hK, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-- **[R.15a.3.p3.A6.1]** A polynomial of degree `≤ 1` times a constant in the `C a + C b X` form
of `uvBarInput_eventually_twoPoleG` (`γ = 0`). -/
theorem C_mul_eq_linear (Q : ℂ[X]) (hQ : Q.natDegree ≤ 1) (c : ℂ) :
    C c * Q = C (c * Q.coeff 0) + C (c * Q.coeff 1) * X := by
  conv_lhs => rw [Polynomial.eq_X_add_C_of_natDegree_le_one hQ]
  simp only [C_mul]
  ring

/-- **[R.15a.3.p3.A6.1]** The inverse Feynman denominator of a line with `p² ≠ 0` (line `5` of
`vertexLeft`, hgood) tends to `1/p²` as `η → 0⁺` (the `α, β` limits of
`uvBarInput_eventually_twoPoleG`). -/
theorem tendsto_feynmanDenom_inv (left : Bool) (p2 : ℂ) (hp : p2 ≠ 0) :
    Tendsto (fun η : ℝ => (Model.SM.feynmanDenom left p2 η)⁻¹) (𝓝[>] 0) (𝓝 p2⁻¹) := by
  have hc : Continuous fun η : ℝ => Model.SM.feynmanDenom left p2 η := by
    unfold Model.SM.feynmanDenom
    fun_prop
  have h := (hc.tendsto 0).inv₀ (by simpa [Model.SM.feynmanDenom] using hp)
  simp only [Model.SM.feynmanDenom, mul_zero, Complex.ofReal_zero, zero_mul, add_zero] at h
  exact h.mono_left nhdsWithin_le_nhds

/-- **[R.15a.3.p3.A6.1]** A line with `l_T`-coefficient `0` has `sqD` independent of `l_reg²`. -/
theorem sqD_lsq_of_ltCoeff (t : Term Γ) (dir : Fin Γ.g.loops → ℤ) (L : FullLoop Γ) (lsq : ℝ)
    (e : Bool) (h : Fin Γ.g.nH) (hc : ltCoeff t dir h = 0) :
    sqD t ⟨dir, L, lsq, e⟩ h = sqD t ⟨dir, L, 0, e⟩ h := by
  have hs : sqD t ⟨dir, L, lsq, e⟩ h = sqD t ⟨dir, L, 0, e⟩ h + lsq * ltCoeff t dir h ^ 2 := by
    simp only [sqD]
    push_cast
    ring
  rw [hs, hc]
  ring


/-- **[R.15a.3.p3.A6.1]** On a line with zero `l_T`-coefficient for loop `u`, the line momentum
does not see loop `u`'s transverse momentum. -/
theorem propMom_update_perp_of_coeff_zero (t : Term Γ) (h : Fin Γ.g.nH) (L : FullLoop Γ)
    (u : Fin Γ.g.loops) (w : EuclideanSpace ℝ (Fin 2))
    (hc : ∑ j, (t.route.loopCoeff h j : ℝ) * (t.lsub h j u).perp = 0) :
    t.propMom h (Function.update L u ⟨(L u).plus, (L u).minus, w⟩) = t.propMom h L := by
  have e : Function.update L u ⟨(L u).plus, (L u).minus, (L u).perp⟩ = L :=
    Function.update_eq_self u L
  conv_rhs => rw [← e]
  rw [propMom_update_perp t h L u w, propMom_update_perp t h L u (L u).perp, hc, zero_smul,
    zero_smul]

/-- **[R.15a.3.p3.A6.1]** At the hard map, a line with `ltCoeff = 0` (loop `u`, `dir = e_u`) has
`sqD` independent of loop `u`'s transverse momentum `v` and of `l_reg²` (`sqD_hardMap_update_perp`). -/
theorem sqD_hardMap_update_perp_of_ltCoeff_zero (t : Term Γ) (dir : Fin Γ.g.loops → ℤ)
    (lsq' : ℝ) (ℓ : LoopMomenta Γ) (u : Fin Γ.g.loops) (v : EuclideanSpace ℝ (Fin 2))
    (m : FreeLoop t → ℝ)
    (hu : ∀ i, t.route.loopCoeff ((cutReps (Γ := Γ)).get i) u = 0)
    (hp : ∀ i (L : FullLoop Γ) (w : EuclideanSpace ℝ (Fin 2)),
      t.factorTerm.propMom ((cutReps (Γ := Γ)).get i)
          (Function.update L u ⟨(L u).plus, (L u).minus, w⟩) =
        t.factorTerm.propMom ((cutReps (Γ := Γ)).get i) L)
    (lsq : ℝ) (e : Bool) (h : Fin Γ.g.nH)
    (h0 : ltCoeff t.factorTerm (Pi.single u 1) h = 0) :
    sqD t.factorTerm ⟨Pi.single u 1, (hardMap t dir lsq' (Function.update ℓ u ((ℓ u).1, v)) m).1,
        lsq, e⟩ h =
      sqD t.factorTerm ⟨Pi.single u 1, (hardMap t dir lsq' (Function.update ℓ u ((ℓ u).1, 0)) m).1,
          0, e⟩ h := by
  have hc : ∑ j, (t.factorTerm.route.loopCoeff h j : ℝ) * (t.factorTerm.lsub h j u).perp = 0 := by
    rw [ltCoeff_single] at h0
    exact_mod_cast h0
  rw [sqD_hardMap_update_perp t dir lsq' ℓ u v m hu hp lsq e h, hc]
  simp

end GE

/-- **[R.15a.3.p3.A6.1]** A dot-product polynomial does not read the transverse part of its first
vector when the second has none. -/
theorem lcDotPoly_perp_left (p q : LC) (w : EuclideanSpace ℝ (Fin 2)) (s u : ℝ)
    (hq : q.perp = 0) : lcDotPoly ⟨p.plus, p.minus, w⟩ q s u = lcDotPoly p q s u := by
  simp [lcDotPoly, LC.dot, hq]

/-- **[R.15a.3.p3.A6.1]** `lcDotPoly_perp_left` in the second slot. -/
theorem lcDotPoly_perp_right (p q : LC) (w : EuclideanSpace ℝ (Fin 2)) (s u : ℝ)
    (hp : p.perp = 0) : lcDotPoly p ⟨q.plus, q.minus, w⟩ s u = lcDotPoly p q s u := by
  simp [lcDotPoly, LC.dot, hp]

/-- **[R.15a.3.p3.A6.1]** `vertexLeftN1k` does not read the transverse part of `k` when `P`, `p₅`,
`p₇` have none (every trace slot of `k` is dotted into `P`, `p₅`, `p₇` or `n = ⟨1, 0, 0⟩`). -/
theorem vertexLeftN1k_perp (q d : ℂ) (k P p2 p5 p7 : LC) (w : EuclideanSpace ℝ (Fin 2))
    (sk s5 s7 : ℝ) (ab : ℂ × ℂ) (hP : P.perp = 0) (h5 : p5.perp = 0) (h7 : p7.perp = 0) :
    vertexLeftN1k q d ⟨k.plus, k.minus, w⟩ P p2 p5 p7 sk s5 s7 ab =
      vertexLeftN1k q d k P p2 p5 p7 sk s5 s7 ab := by
  have hn : (⟨1, 0, 0⟩ : LC).perp = 0 := rfl
  simp only [vertexLeftN1k, lcTr4Poly, lcTr6Poly, lcDotPoly_perp_left _ _ _ _ _ hP,
    lcDotPoly_perp_left _ _ _ _ _ h5, lcDotPoly_perp_left _ _ _ _ _ h7,
    lcDotPoly_perp_left _ _ _ _ _ hn, lcDotPoly_perp_right _ _ _ _ _ hP,
    lcDotPoly_perp_right _ _ _ _ _ h5, lcDotPoly_perp_right _ _ _ _ _ h7]

namespace GE

variable {nf : ℕ} {Γ : CutGraph nf}
end GE

/-- **[R.15a.3.p3.A6.1]** On `vertexLeft`, line `5` of the factor term of `u ∈ approxTerm {0, 3} t`
has `sqD` independent of `l_reg²` (`vertexLeft_ltCoeff_hard`): the line-`5` denominator of `t₁`, `t₂`
does not depend on `tt`. -/
theorem vertexLeft_sqD_five_lsq {th : QCDTheory} (f : Fin th.nf)
    {t u : GE.Term (CtGraphs.vertexLeft f)} (hu : u ∈ (approxTerm {0, 3} t).support)
    (dir : Fin (CtGraphs.vertexLeft f).g.loops → ℤ) (L : GE.FullLoop (CtGraphs.vertexLeft f))
    (lsq : ℝ) (e : Bool) :
    GE.sqD u.factorTerm ⟨dir, L, lsq, e⟩ 5 = GE.sqD u.factorTerm ⟨dir, L, 0, e⟩ 5 :=
  GE.sqD_lsq_of_ltCoeff _ _ _ _ _ _ (by exact (vertexLeft_ltCoeff_hard f hu dir).1)

end DISFact
