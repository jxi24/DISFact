import DISFact.Assembly.UVCancelVertexLeftA6

/-!
# [R.15a.3.p3.A6.1] Two-pole residue sums: `η → 0⁺` and large-`tt` form

Generic part of A6.1/A6.3 for `vertexLeft` (lines `2`, `4` carry the two light-front poles of
[R.15a.3.p3.h5zz33]): the residue sum of [LF.20] with poles `zⱼ = lfPole xⱼ 0 (aⱼ + tt) η`
(the energies `E_j = −p_j²` are affine in `tt` with slope `ltCoeff_j² = 1`,
`vertexLeft_sqD_frame_tt`) and numerator `C (α + tt γ) + C β X` (the `l_reg²` term of `N₂` is
constant in the free minus component) has an `η → 0⁺` limit for large `tt`, and that limit is
`twoPoleG (1/tt)` with `twoPoleG` a rational function differentiable at `0`
(input of `three_limits_of_comp_inv`).
-/

open Filter Topology Polynomial MeasureTheory

namespace DISFact

/-- **[R.15a.3.p3.A6.1]** The residue [LF.12a] for two poles: `P(zⱼ)/(zⱼ − z_{rev j})`. -/
theorem residue_fin_two (z : Fin 2 → ℂ) (P : ℂ[X]) (j : Fin 2) :
    LF.residue z P j = P.eval (z j) / (z j - z j.rev) := by
  have h : (Finset.univ : Finset (Fin 2)).erase j = {j.rev} := by fin_cases j <;> decide
  rw [LF.residue, h, Finset.prod_singleton]

/-- **[R.15a.3.p3.A6.1]** Continuity of the two-pole residue in the poles at distinct poles. -/
theorem tendsto_residue_fin_two {α : Type*} {l : Filter α} {z : α → Fin 2 → ℂ} {z₀ : Fin 2 → ℂ}
    (hz : ∀ j, Tendsto (fun a => z a j) l (𝓝 (z₀ j))) (hne : z₀ 0 ≠ z₀ 1) (P : ℂ[X]) (j : Fin 2) :
    Tendsto (fun a => LF.residue (z a) P j) l (𝓝 (LF.residue z₀ P j)) := by
  simp only [residue_fin_two]
  have hj : z₀ j - z₀ j.rev ≠ 0 := by
    fin_cases j
    · exact sub_ne_zero.mpr hne
    · exact sub_ne_zero.mpr hne.symm
  exact ((P.continuous.tendsto _).comp (hz j)).div ((hz j).sub (hz j.rev)) hj

/-- **[R.15a.3.p3.A6.1]** The light-front pole [LF.20] is continuous in `η`. -/
theorem tendsto_lfPole_eta (x r E : ℝ) :
    Tendsto (fun η : ℝ => LF.lfPole x r E η) (𝓝[>] 0) (𝓝 (LF.lfPole x r E 0)) := by
  have hc : Continuous fun η : ℝ => LF.lfPole x r E η := by
    unfold LF.lfPole
    fun_prop
  exact (hc.tendsto 0).mono_left nhdsWithin_le_nhds

/-- **[R.15a.3.p3.A6.1]** The large-`tt` form of the two-pole residue sum, as a function of
`y = 1/tt`: `∑_{j ∈ S} x_k (2 xⱼ (α y + γ) + β (aⱼ y + 1)) / ((aⱼ x_k − a_k xⱼ) y + (x_k − xⱼ))`,
`k = rev j`. -/
noncomputable def twoPoleG (x a : Fin 2 → ℂ) (α β γ : ℂ) (S : Finset (Fin 2)) (y : ℂ) : ℂ :=
  ∑ j ∈ S, x j.rev * (2 * x j * (α * y + γ) + β * (a j * y + 1)) /
    ((a j * x j.rev - a j.rev * x j) * y + (x j.rev - x j))

/-- **[R.15a.3.p3.A6.1]** `twoPoleG` at `y = 0`: `∑_{j ∈ S} x_k (2 xⱼ γ + β)/(x_k − xⱼ)`. -/
theorem twoPoleG_zero (x a : Fin 2 → ℂ) (α β γ : ℂ) (S : Finset (Fin 2)) :
    twoPoleG x a α β γ S 0 = ∑ j ∈ S, x j.rev * (2 * x j * γ + β) / (x j.rev - x j) := by
  simp only [twoPoleG, mul_zero, zero_add, mul_one]

/-- **[R.15a.3.p3.A6.3]** `twoPoleG` is differentiable at `0` when `x₀ ≠ x₁`. -/
theorem differentiableAt_twoPoleG (x a : Fin 2 → ℂ) (hx : x 0 ≠ x 1) (α β γ : ℂ)
    (S : Finset (Fin 2)) : DifferentiableAt ℂ (twoPoleG x a α β γ S) 0 := by
  have r0 : (0 : Fin 2).rev = 1 := rfl
  have r1 : (1 : Fin 2).rev = 0 := rfl
  have hj : ∀ j : Fin 2, x j.rev - x j ≠ 0 := by
    intro j
    rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with h | h <;> subst h
    · rw [r0]; exact sub_ne_zero.mpr (Ne.symm hx)
    · rw [r1]; exact sub_ne_zero.mpr hx
  have hd : ∀ j : Fin 2, DifferentiableAt ℂ (fun y : ℂ => x j.rev * (2 * x j * (α * y + γ) +
      β * (a j * y + 1)) / ((a j * x j.rev - a j.rev * x j) * y + (x j.rev - x j))) 0 := by
    intro j
    have hden : DifferentiableAt ℂ (fun y : ℂ => (a j * x j.rev - a j.rev * x j) * y +
        (x j.rev - x j)) 0 :=
      ((differentiableAt_id.const_mul _).add_const _)
    have hnum : DifferentiableAt ℂ (fun y : ℂ => x j.rev * (2 * x j * (α * y + γ) +
        β * (a j * y + 1))) 0 :=
      (((differentiableAt_id.const_mul _).add_const _).const_mul _ |>.add
        (((differentiableAt_id.const_mul _).add_const _).const_mul _)).const_mul _
    refine hnum.div hden ?_
    simpa using hj j
  unfold twoPoleG
  exact DifferentiableAt.fun_sum fun j _ => hd j

/-- **[R.15a.3.p3.A6.1]** One residue term in the `y = 1/tt` form (scalar identity). -/
theorem twoPole_term (xj xk aj ak tt α β γ : ℂ) (hxj : xj ≠ 0) (hxk : xk ≠ 0) (htt : tt ≠ 0)
    (hD : (aj * xk - ak * xj) + (xk - xj) * tt ≠ 0) :
    (α + tt * γ + β * ((aj + tt) / (2 * xj))) / ((aj + tt) / (2 * xj) - (ak + tt) / (2 * xk)) =
      xk * (2 * xj * (α * tt⁻¹ + γ) + β * (aj * tt⁻¹ + 1)) /
        ((aj * xk - ak * xj) * tt⁻¹ + (xk - xj)) := by
  have h1 : (aj + tt) / (2 * xj) - (ak + tt) / (2 * xk) =
      ((aj * xk - ak * xj) + (xk - xj) * tt) / (2 * xj * xk) := by
    field_simp
    ring
  have h2 : (aj * xk - ak * xj) * tt⁻¹ + (xk - xj) = ((aj * xk - ak * xj) + (xk - xj) * tt) / tt := by
    field_simp
  rw [h1, h2]
  field_simp

/-- **[R.15a.3.p3.A6.1]** A real affine function with nonzero slope is eventually nonzero. -/
theorem eventually_affine_ne_zero {c s : ℝ} (hs : s ≠ 0) : ∀ᶠ tt : ℝ in atTop, c + s * tt ≠ 0 := by
  filter_upwards [eventually_gt_atTop |c / s|] with tt htt h
  have h' : tt * s = -c := by linarith
  have h'' : tt = -c / s := eq_div_of_mul_eq hs h'
  rw [h'', neg_div] at htt
  exact absurd (neg_le_abs (c / s)) (not_le.mpr htt)

/-- **[R.15a.3.p3.A6.1] The `η → 0⁺` limit of the two-pole residue sum, in `y = 1/tt` form.** For
`x₀, x₁ ≠ 0` distinct and large `tt`, the residue sum over `S` with poles
`lfPole xⱼ 0 (aⱼ + tt) η` and numerator `C (α + tt γ) + C β X` tends, as `η → 0⁺`, to
`twoPoleG x a α₀ β₀ γ₀ S (1/tt)`, where the coefficients `α, β, γ` may depend on `η` with limits
`α₀, β₀, γ₀` (the line-`5` denominator of [R.15a.3.p3.h5zz48] sits in them). -/
theorem tendsto_residue_sum_twoPoleG (x a : Fin 2 → ℝ) (hx0 : x 0 ≠ 0) (hx1 : x 1 ≠ 0)
    (hx : x 0 ≠ x 1) {α β γ : ℝ → ℂ} {α₀ β₀ γ₀ : ℂ} (hα : Tendsto α (𝓝[>] 0) (𝓝 α₀))
    (hβ : Tendsto β (𝓝[>] 0) (𝓝 β₀)) (hγ : Tendsto γ (𝓝[>] 0) (𝓝 γ₀)) (S : Finset (Fin 2)) :
    ∀ᶠ tt : ℝ in atTop, Tendsto (fun η : ℝ => ∑ j ∈ S, LF.residue
        (fun j => LF.lfPole (x j) 0 (a j + tt) η) (C (α η + tt * γ η) + C (β η) * X) j)
      (𝓝[>] 0) (𝓝 (twoPoleG (fun j => (x j : ℂ)) (fun j => (a j : ℂ)) α₀ β₀ γ₀ S (tt : ℂ)⁻¹)) := by
  have hs : x 1 - x 0 ≠ 0 := sub_ne_zero.mpr (Ne.symm hx)
  filter_upwards [eventually_affine_ne_zero (c := a 0 * x 1 - a 1 * x 0) hs,
    eventually_gt_atTop 0] with tt hD htt
  have hxc : ∀ j, (x j : ℂ) ≠ 0 := fun j => by
    fin_cases j
    · exact_mod_cast hx0
    · exact_mod_cast hx1
  have r0 : (0 : Fin 2).rev = 1 := rfl
  have r1 : (1 : Fin 2).rev = 0 := rfl
  have hDc : ∀ j : Fin 2, ((a j : ℂ) * x j.rev - a j.rev * x j) + (x j.rev - x j) * tt ≠ 0 := by
    intro j
    fin_cases j
    · simp only [Fin.zero_eta, r0]
      exact_mod_cast hD
    · simp only [Fin.mk_one, r1]
      intro h
      apply hD
      have h' : ((a 0 * x 1 - a 1 * x 0 + (x 1 - x 0) * tt : ℝ) : ℂ) = 0 := by
        push_cast
        linear_combination -h
      exact_mod_cast h'
  have hpole : ∀ j, LF.lfPole (x j) 0 (a j + tt) 0 = ((a j : ℂ) + tt) / (2 * x j) := fun j => by
    simp [LF.lfPole]
  have hne : LF.lfPole (x 0) 0 (a 0 + tt) 0 ≠ LF.lfPole (x 1) 0 (a 1 + tt) 0 := by
    rw [hpole, hpole]
    intro h
    apply hDc 0
    have h0 := hxc 0
    have h1 := hxc 1
    simp only [r0]
    field_simp at h
    linear_combination h
  have hne' : ∀ j : Fin 2, LF.lfPole (x j) 0 (a j + tt) 0 -
      LF.lfPole (x j.rev) 0 (a j.rev + tt) 0 ≠ 0 := by
    intro j
    rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with h | h <;> subst h
    · rw [r0]; exact sub_ne_zero.mpr hne
    · rw [r1]; exact sub_ne_zero.mpr hne.symm
  have hlim : Tendsto (fun η : ℝ => ∑ j ∈ S, LF.residue
        (fun j => LF.lfPole (x j) 0 (a j + tt) η) (C (α η + tt * γ η) + C (β η) * X) j)
      (𝓝[>] 0) (𝓝 (∑ j ∈ S, LF.residue
        (fun j => LF.lfPole (x j) 0 (a j + tt) 0) (C (α₀ + tt * γ₀) + C β₀ * X) j)) := by
    refine tendsto_finsetSum _ fun j _ => ?_
    simp only [residue_fin_two, eval_add, eval_C, eval_mul, eval_X]
    exact ((hα.add (tendsto_const_nhds.mul hγ)).add (hβ.mul (tendsto_lfPole_eta _ _ _))).div
      ((tendsto_lfPole_eta _ _ _).sub (tendsto_lfPole_eta _ _ _)) (hne' j)
  convert hlim using 2
  unfold twoPoleG
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [residue_fin_two, hpole, hpole]
  simp only [eval_add, eval_C, eval_mul, eval_X]
  exact (twoPole_term _ _ _ _ _ α₀ β₀ γ₀ (hxc j) (hxc j.rev) (by exact_mod_cast htt.ne') (hDc j)).symm

section HkHi

variable {th : QCDTheory}

/-- **[R.15a.3.p3.h5zz53] `hk` of `vertexLeft_hbar`:** every approximated term of a base term `b`
(routing `= b.route`) has `hardPlus = some 0`: `hardPlus` is `targetLoop b` (inherited,
[RG.11.d13c]), the single cut line `7` gives `(solveLoops b).head?`, and `solveLoops b = [0]`
([R.15a.3.p3.h5zz37]). -/
theorem vertexLeft_hardPlus_approx (f : Fin th.nf) {b t₁ : GE.Term (CtGraphs.vertexLeft f)}
    {A : Finset (Fin (CtGraphs.vertexLeft f).g.nV)}
    (hR : GE.routing (CtGraphs.vertexLeft f) = some b.route) (h₁ : t₁ ∈ (approxTerm A b).support) :
    t₁.hardPlus = some ⟨0, by simp [FGraph.loops]⟩ := by
  obtain ⟨-, hc0, hc1⟩ := vertexLeft_routing_eq f hR
  rw [(approxTerm_support_fields _ b t₁ h₁).2.1, targetLoop, GE.vertexLeft_solveLoops f b hc0 hc1]
  simp [GE.vertexLeft_cutReps f]

/-- **[R.15a.3.p3.h5zz53] `hi` of `vertexLeft_hbar`:** the hard cut [GE.E14n] of `t₁` for loop `0`
exists: the only cut line is `7` (`cutReps = [7]`) and its loop-`0` plus coefficient is `−1 ≠ 0`. -/
theorem vertexLeft_hardCut_approx (f : Fin th.nf) {b t₁ : GE.Term (CtGraphs.vertexLeft f)}
    (hR : GE.routing (CtGraphs.vertexLeft f) = some b.route) (hl : ∀ h, b.lsub h = GE.MomSub.id _)
    (h₁ : t₁ ∈ (approxTerm {0, 3} b).support) :
    ∃ i, GE.hardCut t₁ ⟨0, by simp [FGraph.loops]⟩ = some i := by
  obtain ⟨-, hc0, hc1⟩ := vertexLeft_routing_eq f hR
  have hp := vertexLeft_plusCoeff_seven f b hc0 hc1 hl t₁ h₁
  simp only [GE.hardCut]
  generalize hL : GE.cutReps (Γ := CtGraphs.vertexLeft f) = L
  rw [GE.vertexLeft_cutReps f] at hL
  subst hL
  simp [List.finRange_succ, hp]

/-- **[R.15a.3.p3.h5zz53] `vertexLeft_hbar` without `hk`, `hi`** (discharged by
`vertexLeft_hardPlus_approx`, `vertexLeft_hardCut_approx`); only `hgood` (A6) remains. -/
theorem vertexLeft_hbar' (f : Fin th.nf) {b t₀ t₁ t₂ : GE.Term (CtGraphs.vertexLeft f)}
    (hR : GE.routing (CtGraphs.vertexLeft f) = some b.route) (hl : ∀ h, b.lsub h = GE.MomSub.id _)
    (h₀ : t₀ ∈ (approxTerm {0} b).support) (h₁ : t₁ ∈ (approxTerm {0, 3} b).support)
    (h₂ : t₂ ∈ (approxTerm {0, 3} t₀).support)
    (hgood : ∀ bb lp, (∀ w, (w = t₁ ∨ w = t₂) → ∀ (tt : ℝ) (m : GE.FreeLoop t₁ → ℝ),
        (w.factorTerm.propMom 4 (vertexLeftFrameL f t₁ bb lp tt m)).plus ≠ 0 ∧
        (w.factorTerm.propMom 2 (vertexLeftFrameL f t₁ bb lp tt m)).plus ≠ 0 ∧
        (w.factorTerm.propMom 2 (vertexLeftFrameL f t₁ bb lp tt m)).plus +
          (w.factorTerm.propMom 4 (vertexLeftFrameL f t₁ bb lp tt m)).plus ≠ 0 ∧
        ∀ (dir : Fin (CtGraphs.vertexLeft f).g.loops → ℤ) (lsq : ℝ) (e : Bool),
          GE.sqD w.factorTerm ⟨dir, vertexLeftFrameL f t₁ bb lp tt m, lsq, e⟩ 5 ≠ 0) →
      ∃ L A : ℂ → ℂ,
        (∀ ε, Tendsto (GE.uvBarInput t₁ (⟨1, by simp [FGraph.loops]⟩ : Fin (CtGraphs.vertexLeft f).g.loops) (GE.withHard (⟨1, by simp [FGraph.loops]⟩ : Fin (CtGraphs.vertexLeft f).g.loops) bb lp 0) ε) atTop (𝓝 (L ε))) ∧
        (∀ ε, Tendsto (fun s : ℝ => (s : ℂ) * (GE.uvBarInput t₁ (⟨1, by simp [FGraph.loops]⟩ : Fin (CtGraphs.vertexLeft f).g.loops) (GE.withHard (⟨1, by simp [FGraph.loops]⟩ : Fin (CtGraphs.vertexLeft f).g.loops) bb lp 0) ε s - L ε))
          atTop (𝓝 (A ε))) ∧
        ∀ ε, Tendsto (fun s : ℝ => (s : ℂ) * (GE.uvBarInput t₁ (⟨1, by simp [FGraph.loops]⟩ : Fin (CtGraphs.vertexLeft f).g.loops) (GE.withHard (⟨1, by simp [FGraph.loops]⟩ : Fin (CtGraphs.vertexLeft f).g.loops) bb lp 0) ε s -
          GE.uvBarInput t₂ (⟨1, by simp [FGraph.loops]⟩ : Fin (CtGraphs.vertexLeft f).g.loops) (GE.withHard (⟨1, by simp [FGraph.loops]⟩ : Fin (CtGraphs.vertexLeft f).g.loops) bb lp 0) ε s)) atTop (𝓝 0)) :
    ∀ᵐ bb ∂(GE.pinMeasure fun k : {k // k ≠ (⟨1, by simp [FGraph.loops]⟩ : Fin (CtGraphs.vertexLeft f).g.loops)} => GE.pinPlus t₁ k.1), ∀ᵐ lp : ℝ,
      ∃ L A : ℂ → ℂ,
        (∀ ε, Tendsto (GE.uvBarInput t₁ (⟨1, by simp [FGraph.loops]⟩ : Fin (CtGraphs.vertexLeft f).g.loops) (GE.withHard (⟨1, by simp [FGraph.loops]⟩ : Fin (CtGraphs.vertexLeft f).g.loops) bb lp 0) ε) atTop (𝓝 (L ε))) ∧
        (∀ ε, Tendsto (fun s : ℝ => (s : ℂ) * (GE.uvBarInput t₁ (⟨1, by simp [FGraph.loops]⟩ : Fin (CtGraphs.vertexLeft f).g.loops) (GE.withHard (⟨1, by simp [FGraph.loops]⟩ : Fin (CtGraphs.vertexLeft f).g.loops) bb lp 0) ε s - L ε))
          atTop (𝓝 (A ε))) ∧
        ∀ ε, Tendsto (fun s : ℝ => (s : ℂ) * (GE.uvBarInput t₁ (⟨1, by simp [FGraph.loops]⟩ : Fin (CtGraphs.vertexLeft f).g.loops) (GE.withHard (⟨1, by simp [FGraph.loops]⟩ : Fin (CtGraphs.vertexLeft f).g.loops) bb lp 0) ε s -
          GE.uvBarInput t₂ (⟨1, by simp [FGraph.loops]⟩ : Fin (CtGraphs.vertexLeft f).g.loops) (GE.withHard (⟨1, by simp [FGraph.loops]⟩ : Fin (CtGraphs.vertexLeft f).g.loops) bb lp 0) ε s)) atTop (𝓝 0) := by
  obtain ⟨i, hi⟩ := vertexLeft_hardCut_approx f hR hl h₁
  exact vertexLeft_hbar f hR hl h₀ h₁ h₂ (vertexLeft_hardPlus_approx f hR h₁) hi hgood

end HkHi

end DISFact
