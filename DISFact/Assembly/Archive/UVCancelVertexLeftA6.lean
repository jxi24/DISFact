import DISFact.Assembly.Archive.UVPlusValues
import DISFact.Assembly.Archive.UVCancelVertexLeftZero

/-!
# [R.15a.3.p3.A6] Large-`tt` expansion for the `hgood` hypothesis of `vertexLeft_hbar`

Generic part (A6.4): functions of `s : ℝ` that are, for large `s`, a function `g` of `x = 1/s`
differentiable at `x = 0` have a limit `g 0` and a `1/s` coefficient `g' 0`; rational functions
`P(s)/Q(s)` with `deg P ≤ N`, `deg Q ≤ N`, `Q.coeff N ≠ 0` are of this form (reflected polynomials).

**Archived 2026-12-23** (B99 A-4d): only about the old values in `(l⁺, l_T)` (`uvBarInputPlus` [R.15a.3.p2.v88b]), no longer the evaluator's.
-/

open Filter Topology Polynomial MeasureTheory

namespace DISFact

/-- **[R.15a.3.p3.A6.4]** `(s : ℂ)⁻¹ → 0` in the punctured neighbourhood as `s → +∞`. -/
theorem tendsto_ofReal_inv_atTop_nhdsNE :
    Tendsto (fun s : ℝ => ((s : ℂ))⁻¹) atTop (𝓝[≠] (0 : ℂ)) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · have h := (Complex.continuous_ofReal.tendsto 0).comp (tendsto_inv_atTop_zero (𝕜 := ℝ))
    simpa [Function.comp_def, Complex.ofReal_inv] using h
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
    simpa using hs.ne'

section Generic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

omit [NormedSpace ℂ E] in
/-- **[R.15a.3.p3.A6.4]** Limit of `g (1/s)` as `s → +∞` for `g` continuous at `0`. -/
theorem tendsto_comp_ofReal_inv_atTop {g : ℂ → E} (hg : ContinuousAt g 0) :
    Tendsto (fun s : ℝ => g ((s : ℂ))⁻¹) atTop (𝓝 (g 0)) :=
  hg.tendsto.comp (tendsto_ofReal_inv_atTop_nhdsNE.mono_right nhdsWithin_le_nhds)

/-- **[R.15a.3.p3.A6.4]** The `1/s` coefficient: for `g` with derivative `g'` at `0`,
`s • (g (1/s) − g 0) → g'` as `s → +∞`. -/
theorem tendsto_smul_sub_comp_ofReal_inv_atTop {g : ℂ → E} {g' : E} (hg : HasDerivAt g g' 0) :
    Tendsto (fun s : ℝ => (s : ℂ) • (g ((s : ℂ))⁻¹ - g 0)) atTop (𝓝 g') := by
  have h := hg.tendsto_slope_zero.comp tendsto_ofReal_inv_atTop_nhdsNE
  refine h.congr' (Eventually.of_forall fun s => ?_)
  simp [inv_inv, zero_add]

/-- **[R.15a.3.p3.A6.4]** Two functions of `1/s` with the same value and derivative at `0` differ by
`o(1/s)`. -/
theorem tendsto_smul_sub_comp_ofReal_inv_atTop_of_eq {g₁ g₂ : ℂ → E} {g' : E}
    (h₁ : HasDerivAt g₁ g' 0) (h₂ : HasDerivAt g₂ g' 0) (h0 : g₁ 0 = g₂ 0) :
    Tendsto (fun s : ℝ => (s : ℂ) • (g₁ ((s : ℂ))⁻¹ - g₂ ((s : ℂ))⁻¹)) atTop (𝓝 0) := by
  have h := tendsto_smul_sub_comp_ofReal_inv_atTop (h₁.sub h₂)
  rw [sub_self] at h
  refine h.congr' (Eventually.of_forall fun s => ?_)
  simp [h0]

end Generic

/-- **[R.15a.3.p3.A6.4]** A polynomial of degree `≤ N` at `x ≠ 0` is its `N`-reflection at `1/x`
times `x ^ N`. -/
theorem eval_eq_eval_reflect_inv_mul_pow {P : ℂ[X]} {N : ℕ} (hP : P.natDegree ≤ N) {x : ℂ}
    (hx : x ≠ 0) : P.eval x = (reflect N P).eval x⁻¹ * x ^ N := by
  let _ := invertibleOfNonzero hx
  have h := eval₂_reflect_mul_pow (RingHom.id ℂ) x N P hP
  rw [invOf_eq_inv] at h
  exact h.symm

/-- **[R.15a.3.p3.A6.4] `tendsto_ratfun_atTop`.** For `P`, `Q` of degree `≤ N` (`1 ≤ N`) with
`Q.coeff N ≠ 0`: `P(s)/Q(s) → L = p_N/q_N` and `s (P(s)/Q(s) − L) → A = (p_{N−1} q_N − p_N q_{N−1})/q_N²`
as `s → +∞`. -/
theorem tendsto_ratfun_atTop {P Q : ℂ[X]} {N : ℕ} (hN : 1 ≤ N) (hP : P.natDegree ≤ N)
    (hQ : Q.natDegree ≤ N) (hq : Q.coeff N ≠ 0) :
    Tendsto (fun s : ℝ => P.eval (s : ℂ) / Q.eval (s : ℂ)) atTop (𝓝 (P.coeff N / Q.coeff N)) ∧
    Tendsto (fun s : ℝ => (s : ℂ) * (P.eval (s : ℂ) / Q.eval (s : ℂ) - P.coeff N / Q.coeff N))
      atTop (𝓝 ((P.coeff (N - 1) * Q.coeff N - P.coeff N * Q.coeff (N - 1)) / Q.coeff N ^ 2)) := by
  set g : ℂ → ℂ := fun x => (reflect N P).eval x / (reflect N Q).eval x with hg
  have r0 : ∀ R : ℂ[X], (reflect N R).eval 0 = R.coeff N := fun R => by
    rw [← coeff_zero_eq_eval_zero, coeff_reflect, revAt_zero]
  have r1 : ∀ R : ℂ[X], (derivative (reflect N R)).eval 0 = R.coeff (N - 1) := fun R => by
    rw [← coeff_zero_eq_eval_zero, coeff_derivative, coeff_reflect, revAt_le hN]
    simp
  have hQ0 : (reflect N Q).eval 0 ≠ 0 := by rw [r0]; exact hq
  have hd : HasDerivAt g ((P.coeff (N - 1) * Q.coeff N - P.coeff N * Q.coeff (N - 1)) /
      Q.coeff N ^ 2) 0 := by
    have := ((reflect N P).hasDerivAt 0).div ((reflect N Q).hasDerivAt 0) hQ0
    simp only [r0, r1] at this
    exact this
  have g0 : g 0 = P.coeff N / Q.coeff N := by simp only [hg, r0]
  have heq : ∀ᶠ s : ℝ in atTop, g ((s : ℂ))⁻¹ = P.eval (s : ℂ) / Q.eval (s : ℂ) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
    have hs' : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
    rw [eval_eq_eval_reflect_inv_mul_pow hP hs', eval_eq_eval_reflect_inv_mul_pow hQ hs',
      mul_div_mul_right _ _ (pow_ne_zero _ hs')]
  refine ⟨?_, ?_⟩
  · rw [← g0]
    exact (tendsto_comp_ofReal_inv_atTop hd.continuousAt).congr' heq
  · rw [← g0]
    refine (tendsto_smul_sub_comp_ofReal_inv_atTop hd).congr' ?_
    filter_upwards [heq] with s hs
    rw [smul_eq_mul, hs]

/-- **[R.15a.3.p3.A6.5] Assembly of the three limits** of `hgood` in `vertexLeft_hbar`: if, for large
`s`, `F₁ ε s = g₁ ε (1/s)` and `F₂ ε s = g₂ ε (1/s)` with `g₁ ε`, `g₂ ε` differentiable at `0` with the
same value and the same derivative there, then `F₁ ε` has a limit `L ε`, `s (F₁ ε s − L ε)` has a
limit `A ε`, and `s (F₁ ε s − F₂ ε s) → 0`. -/
theorem three_limits_of_comp_inv {F₁ F₂ : ℂ → ℝ → ℂ} (g₁ g₂ g' : ℂ → ℂ → ℂ)
    (h₁ : ∀ ε, ∀ᶠ s : ℝ in atTop, F₁ ε s = g₁ ε ((s : ℂ))⁻¹)
    (h₂ : ∀ ε, ∀ᶠ s : ℝ in atTop, F₂ ε s = g₂ ε ((s : ℂ))⁻¹)
    (hd₁ : ∀ ε, HasDerivAt (g₁ ε) (g' ε 0) 0) (hd₂ : ∀ ε, HasDerivAt (g₂ ε) (g' ε 0) 0)
    (h0 : ∀ ε, g₁ ε 0 = g₂ ε 0) :
    ∃ L A : ℂ → ℂ,
      (∀ ε, Tendsto (F₁ ε) atTop (𝓝 (L ε))) ∧
      (∀ ε, Tendsto (fun s : ℝ => (s : ℂ) * (F₁ ε s - L ε)) atTop (𝓝 (A ε))) ∧
      ∀ ε, Tendsto (fun s : ℝ => (s : ℂ) * (F₁ ε s - F₂ ε s)) atTop (𝓝 0) := by
  refine ⟨fun ε => g₁ ε 0, fun ε => g' ε 0, fun ε => ?_, fun ε => ?_, fun ε => ?_⟩
  · exact (tendsto_comp_ofReal_inv_atTop (hd₁ ε).continuousAt).congr'
      ((h₁ ε).mono fun s hs => hs.symm)
  · refine (tendsto_smul_sub_comp_ofReal_inv_atTop (hd₁ ε)).congr' ?_
    filter_upwards [h₁ ε] with s hs
    rw [smul_eq_mul, hs]
  · refine (tendsto_smul_sub_comp_ofReal_inv_atTop_of_eq (hd₁ ε) (hd₂ ε) (h0 ε)).congr' ?_
    filter_upwards [h₁ ε, h₂ ε] with s hs hs'
    rw [smul_eq_mul, hs, hs']

namespace GE

variable {nf : ℕ} {Γ : CutGraph nf}

/-- **[R.15a.3.p3.A6.2]** The on-shell minus target [GE.E14] of a line with regulated coefficient `0`
does not see `l_reg²`. -/
theorem cutTarget_lsq_of_ltCoeff (t : Term Γ) (dir : Fin Γ.g.loops → ℤ) (lsq : ℝ) (L : FullLoop Γ)
    (h : Fin Γ.g.nH) (h0 : ltCoeff t dir h = 0) : cutTarget t dir lsq L h = cutTarget t dir 0 L h := by
  simp [cutTarget, h0]

/-- **[R.15a.3.p3.A6.2]** If every cut line has regulated coefficient `0`, the hard-cut kinematics
[GE.E14m] and its Jacobian factor do not see `l_reg²`. -/
theorem hardMap_lsq_of_ltCoeff (t : Term Γ) (dir : Fin Γ.g.loops → ℤ) (lsq : ℝ) (ℓ : LoopMomenta Γ)
    (m : FreeLoop t → ℝ) (h0 : ∀ i, ltCoeff t dir ((cutReps (Γ := Γ)).get i) = 0) :
    hardMap t dir lsq ℓ m = hardMap t dir 0 ℓ m := by
  have hT : ∀ L i, cutTarget t dir lsq L ((cutReps (Γ := Γ)).get i) =
      cutTarget t dir 0 L ((cutReps (Γ := Γ)).get i) := fun L i =>
    cutTarget_lsq_of_ltCoeff t dir lsq L _ (h0 i)
  have hS : cutSolve t dir lsq ℓ m = cutSolve t dir 0 ℓ m := by
    unfold cutSolve; simp only [hT]
  have hA : assembleD t dir lsq ℓ m = assembleD t dir 0 ℓ m := by
    unfold assembleD; simp only [hS]
  have hSl : ∀ L k, cutSlope t dir lsq L k = cutSlope t dir 0 L k := by
    intro L k; unfold cutSlope; simp only [hT]
  rcases hP : t.hardPlus with _ | k
  · simp only [hardMap, hP, hA]
  rcases hC : hardCut t k with _ | i
  · simp only [hardMap, hP, hC, hA]
  · simp only [hardMap, hP, hC, hA, hSl, h0, Complex.zero_re, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, zero_mul, sub_zero]

end GE

variable {th : QCDTheory}

/-- **[R.15a.3.p3.A6.2]** On `vertexLeft`, the hard-cut kinematics of `u ∈ approxTerm {0, 3} t` (and
its Jacobian factor) does not depend on `l_reg²`: only line `7` is cut and it has no `l_T`
([R.15a.3.p3.h5zk]). Holds for `t₁` and `t₂`. -/
theorem vertexLeft_hardMap_lsq (f : Fin th.nf) (t : GE.Term (CtGraphs.vertexLeft f))
    (u : GE.Term (CtGraphs.vertexLeft f))
    (hu : u ∈ (approxTerm {0, 3} t).support) (dir : Fin (CtGraphs.vertexLeft f).g.loops → ℤ)
    (lsq : ℝ) (ℓ : LoopMomenta (CtGraphs.vertexLeft f)) (m : GE.FreeLoop u → ℝ) :
    GE.hardMap u dir lsq ℓ m = GE.hardMap u dir 0 ℓ m := by
  refine GE.hardMap_lsq_of_ltCoeff u dir lsq ℓ m fun i => ?_
  have key : ∀ x ∈ GE.cutReps (Γ := CtGraphs.vertexLeft f), x = 7 := by
    rw [GE.vertexLeft_cutReps f]; simp
  rw [key _ (List.get_mem _ _)]
  exact (vertexLeft_ltCoeff_hard f hu dir).2

/-- **[R.15a.3.p3.A6.2]** The frame momenta of `vertexLeft_hbar` do not depend on `tt`. -/
theorem vertexLeftFrameL_tt (f : Fin th.nf) (t : GE.Term (CtGraphs.vertexLeft f))
    (t₁ : GE.Term (CtGraphs.vertexLeft f))
    (h₁ : t₁ ∈ (approxTerm {0, 3} t).support)
    (bb : {k // k ≠ (⟨1, by simp [FGraph.loops]⟩ : Fin (CtGraphs.vertexLeft f).g.loops)} →
      LF.Momentum) (lp tt : ℝ) (m : GE.FreeLoop t₁ → ℝ) :
    vertexLeftFrameL f t₁ bb lp tt m = vertexLeftFrameL f t₁ bb lp 0 m := by
  unfold vertexLeftFrameL
  rw [vertexLeft_hardMap_lsq f t t₁ h₁ _ (-tt), vertexLeft_hardMap_lsq f t t₁ h₁ _ (-0)]

/-- **[R.15a.3.p3.A6.2] `vertexLeft_den_affine_tt`:** at the frame momenta, the `d`-dimensional
squared momentum [GE.E21c] of any line of a term `w` is `p²(tt = 0) − tt · c²`, affine in `tt`. -/
theorem vertexLeft_sqD_frame_tt (f : Fin th.nf) (t : GE.Term (CtGraphs.vertexLeft f))
    (t₁ w : GE.Term (CtGraphs.vertexLeft f))
    (h₁ : t₁ ∈ (approxTerm {0, 3} t).support)
    (bb : {k // k ≠ (⟨1, by simp [FGraph.loops]⟩ : Fin (CtGraphs.vertexLeft f).g.loops)} →
      LF.Momentum) (lp tt : ℝ) (m : GE.FreeLoop t₁ → ℝ)
    (dir : Fin (CtGraphs.vertexLeft f).g.loops → ℤ) (e : Bool) (h : Fin (CtGraphs.vertexLeft f).g.nH) :
    GE.sqD w ⟨dir, vertexLeftFrameL f t₁ bb lp tt m, -tt, e⟩ h =
      GE.sqD w ⟨dir, vertexLeftFrameL f t₁ bb lp 0 m, 0, e⟩ h - (tt : ℂ) * GE.ltCoeff w dir h ^ 2 := by
  rw [vertexLeftFrameL_tt f t t₁ h₁ bb lp tt m]
  simp only [GE.sqD]
  push_cast
  ring

/-- **[R.15a.3.p3.A6.1] (first step)** On `vertexLeft`, `l_reg²` enters the pointwise compensator
input [GE.E30b] of `u ∈ approxTerm {0, 3} t` only through the hard split: the hard-cut kinematics
and its Jacobian factor are taken at `l_reg² = 0` (B87 form). -/
theorem vertexLeft_uvBarPoint_lsq (f : Fin th.nf) (t : GE.Term (CtGraphs.vertexLeft f))
    (u : GE.Term (CtGraphs.vertexLeft f))
    (hu : u ∈ (approxTerm {0, 3} t).support) (w : Fin (CtGraphs.vertexLeft f).g.loops)
    (ℓ : LoopMomenta (CtGraphs.vertexLeft f)) (ε : ℂ) (lsq : ℝ) (v : EuclideanSpace ℝ (Fin 2))
    (η : ℝ) :
    GE.uvBarPointPlus u w ℓ ε lsq v η =
        ((2 * Real.pi : ℂ) ^ (4 * (CtGraphs.vertexLeft f).g.loops))⁻¹ *
          (GE.cutJac u (Function.update ℓ w ((ℓ w).1, v)) : ℂ) *
          LF.minusValue (GE.virtFree u) fun m : GE.FreeLoop u → ℝ =>
            ((GE.hardMap u (Pi.single w 1) 0 (Function.update ℓ w ((ℓ w).1, v)) m).2 : ℂ) *
              GE.preIntegrandD u ⟨Pi.single w 1,
                (GE.hardMap u (Pi.single w 1) 0 (Function.update ℓ w ((ℓ w).1, v)) m).1, lsq, true⟩
                η (4 - 2 * ε) := by
  simp only [GE.uvBarPointPlus, vertexLeft_hardMap_lsq f t u hu _ lsq]

end DISFact
