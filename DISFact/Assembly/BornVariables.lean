import DISFact.Assembly.PartnerIdentityMomenta
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# The two four-dimensional evaluators agree after integration for one loop and one cut (B99 (A))

The 4-d value [GE.E15] is in the variables `(ℓ⁻, ℓ_T)`; its predecessor [GE.E15p] in `(ℓ⁺, ℓ_T)` is the
`ε = 0` value of the dim-reg integrand ([R.15c.1.h85]). With one loop and one cut line `c`, the
substitution `p⁻ = p_T²/(2p⁺)` for the momentum `p` of `c` turns one into the other, pointwise with
its Jacobian `p_T²/(2p⁺²)`, for exact and for region terms (`NOTES/design-region-variables.md` §7.4).
-/

namespace DISFact

open MeasureTheory Set

/-! ### The substitution -/

/-- **[R.15c.1.m1]** `(p⁺, p_T) ↦ (p_T²/(2p⁺), p_T)`, the identity at `p_T = 0` (a null set), so that it
is an involution. -/
noncomputable def flipFun (z : LF.Momentum) : LF.Momentum :=
  open Classical in if z.2 = 0 then z else (‖z.2‖ ^ 2 / 2 / z.1, z.2)

/-- **[R.15c.1.m2]** [R.15c.1.m1] is an involution. -/
theorem flipFun_flipFun (z : LF.Momentum) : flipFun (flipFun z) = z := by
  obtain ⟨y, v⟩ := z
  by_cases hv : v = 0
  · simp [flipFun, hv]
  · have hC : ‖v‖ ^ 2 / 2 ≠ 0 := by have := norm_ne_zero_iff.mpr hv; positivity
    simp only [flipFun, hv, ite_false, Prod.mk.injEq, and_true]
    exact div_div_cancel₀ hC

/-- **[R.15c.1.m3]** [R.15c.1.m1] is measurable. -/
theorem measurable_flipFun : Measurable flipFun := by
  unfold flipFun
  refine Measurable.ite (measurableSet_eq_fun measurable_snd measurable_const) measurable_id ?_
  fun_prop

/-- **[R.15c.1.m4]** [R.15c.1.m1] as a measurable equivalence. -/
noncomputable def flipEquiv : LF.Momentum ≃ᵐ LF.Momentum where
  toFun := flipFun
  invFun := flipFun
  left_inv := flipFun_flipFun
  right_inv := flipFun_flipFun
  measurable_toFun := measurable_flipFun
  measurable_invFun := measurable_flipFun

/-- **[R.15c.1.m5]** The Jacobian `p_T²/(2p⁺²)` of [R.15c.1.m1]. -/
noncomputable def flipJac (z : LF.Momentum) : ℝ := ‖z.2‖ ^ 2 / 2 / z.1 ^ 2

/-- **[R.15c.1.m5]** It is nonnegative. -/
theorem flipJac_nonneg (z : LF.Momentum) : 0 ≤ flipJac z := by unfold flipJac; positivity

/-- **[R.15c.1.m5]** It is measurable. -/
theorem measurable_flipJac : Measurable flipJac := by unfold flipJac; fun_prop

/-- **[R.15c.1.m6]** One-dimensional substitution `x = C/y` on the whole line. -/
theorem lintegral_flip {C : ℝ} (hC : 0 < C) (g : ℝ → ENNReal) :
    ∫⁻ y, ENNReal.ofReal (C / y ^ 2) * g (C / y) = ∫⁻ x, g x := by
  have h0 : ∀ f : ℝ → ENNReal, ∫⁻ x, f x = ∫⁻ x in ({0}ᶜ : Set ℝ), f x := fun f => by
    rw [Measure.restrict_eq_self_of_ae_mem]
    exact compl_mem_ae_iff.mpr (measure_singleton 0)
  have him : (fun y : ℝ => C / y) '' ({0}ᶜ : Set ℝ) = {0}ᶜ := by
    ext x
    simp only [mem_image, mem_compl_iff, mem_singleton_iff]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact div_ne_zero hC.ne' hy
    · intro hx
      exact ⟨C / x, div_ne_zero hC.ne' hx, div_div_cancel₀ hC.ne'⟩
  have hd : ∀ y ∈ ({0}ᶜ : Set ℝ), HasDerivWithinAt (fun y : ℝ => C / y) (-C / y ^ 2) {0}ᶜ y := by
    intro y hy
    have h := ((hasDerivAt_inv (x := y) hy).const_mul C).hasDerivWithinAt (s := ({0}ᶜ : Set ℝ))
    simp only [div_eq_mul_inv]
    convert h using 1
    ring
  have hinj : InjOn (fun y : ℝ => C / y) ({0}ᶜ : Set ℝ) := by
    intro a _ b _ hab
    have h1 : C / (C / a) = C / (C / b) := congrArg (C / ·) hab
    rwa [div_div_cancel₀ hC.ne', div_div_cancel₀ hC.ne'] at h1
  have key := lintegral_image_eq_lintegral_abs_deriv_mul (measurableSet_singleton (0 : ℝ)).compl hd
    hinj g
  rw [him] at key
  rw [h0, h0 g, key]
  refine lintegral_congr fun y => ?_
  have : |-C / y ^ 2| = C / y ^ 2 := by rw [neg_div, abs_neg, abs_of_nonneg (by positivity)]
  rw [this]

/-- **[R.15c.1.m7]** [R.15c.1.m1] maps `flipJac dp⁺ d²p_T` to `dp⁻ d²p_T`. -/
theorem map_flip_withDensity :
    Measure.map flipEquiv ((volume : Measure LF.Momentum).withDensity
      fun z => ((flipJac z).toNNReal : ENNReal)) = volume := by
  have hd : Measurable fun z : LF.Momentum => ((flipJac z).toNNReal : ENNReal) :=
    measurable_flipJac.real_toNNReal.coe_nnreal_ennreal
  ext s hs
  rw [Measure.map_apply flipEquiv.measurable hs,
    withDensity_apply _ (flipEquiv.measurable hs), ← lintegral_indicator (flipEquiv.measurable hs)]
  have hm : Measurable ((flipEquiv ⁻¹' s).indicator
      fun z : LF.Momentum => ((flipJac z).toNNReal : ENNReal)) :=
    hd.indicator (flipEquiv.measurable hs)
  rw [← lintegral_indicator_one hs, Measure.volume_eq_prod, lintegral_prod_symm' _ hm,
    lintegral_prod_symm' _ (measurable_one.indicator hs)]
  have hv : ∀ᵐ v : EuclideanSpace ℝ (Fin 2), v ≠ 0 := compl_mem_ae_iff.mpr (measure_singleton 0)
  refine lintegral_congr_ae (hv.mono fun v hv => ?_)
  have hC : 0 < ‖v‖ ^ 2 / 2 := by have := norm_pos_iff.mpr hv; positivity
  simp only
  rw [← lintegral_flip hC fun x => s.indicator 1 (x, v)]
  refine lintegral_congr fun y => ?_
  have hf : flipEquiv (y, v) = (‖v‖ ^ 2 / 2 / y, v) := by
    change flipFun (y, v) = _
    simp [flipFun, hv]
  by_cases hmem : (‖v‖ ^ 2 / 2 / y, v) ∈ s
  · rw [indicator_of_mem (by rw [mem_preimage, hf]; exact hmem), indicator_of_mem hmem]
    simp [flipJac, ENNReal.ofReal]
  · rw [indicator_of_notMem (by rw [mem_preimage, hf]; exact hmem), indicator_of_notMem hmem,
      mul_zero]

/-- **[R.15c.1.m8]** Integrals and integrability under [R.15c.1.m1]. -/
theorem integrable_flip_iff (g : LF.Momentum → ℂ) :
    (Integrable (fun z => (flipJac z : ℂ) * g (flipFun z)) ↔ Integrable g) ∧
      ∫ z, (flipJac z : ℂ) * g (flipFun z) = ∫ z, g z := by
  have hm : Measurable fun z : LF.Momentum => (flipJac z).toNNReal :=
    measurable_flipJac.real_toNNReal
  have he : (fun z => (flipJac z).toNNReal • (g ∘ flipEquiv) z) =
      fun z => (flipJac z : ℂ) * g (flipFun z) := by
    funext z
    rw [NNReal.smul_def, Real.coe_toNNReal _ (flipJac_nonneg z), Complex.real_smul]
    rfl
  constructor
  · conv_rhs => rw [← map_flip_withDensity]
    rw [integrable_map_equiv, integrable_withDensity_iff_integrable_smul hm, he]
  · conv_rhs => rw [← map_flip_withDensity]
    rw [integral_map_equiv, ← he]
    exact (integral_withDensity_eq_integral_smul hm _).symm

namespace GE

open _root_.DISFact.CtGraphs

variable {nf : ℕ} {Γ : CutGraph nf}

/-! ### One loop and one cut line -/

/-- **[R.15c.1.m9]** The new coordinate of the loop at the old one: `ℓ⁻ = a (p⁻ − c q⁻)` with
`p⁻ = p_T²/(2p⁺)`, `p⁺ = a ℓ⁺ + c q⁺`, `p_T = a ℓ_T`, for `a = ±1` the loop and `c` the `q` coefficient of
the cut line. -/
noncomputable def flipLoop (a cq : ℝ) (q : LC) (z : LF.Momentum) : LF.Momentum :=
  let w := flipFun (a * z.1 + cq * q.plus, a • z.2)
  (a * (w.1 - cq * q.minus), a • w.2)

/-- **[R.15c.1.m10]** Affine changes `(y, v) ↦ (a y + b, a v)`, `a = ±1`, preserve the measure. -/
theorem measurePreserving_affine {a : ℝ} (ha : a = 1 ∨ a = -1) (b : ℝ) :
    MeasurePreserving (fun z : LF.Momentum => (a * z.1 + b, a • z.2)) := by
  have h1 : MeasurePreserving (fun y : ℝ => a * y + b) := by
    rcases ha with rfl | rfl
    · simpa using measurePreserving_add_right (volume : Measure ℝ) b
    · have h : (fun y : ℝ => (-1 : ℝ) * y + b) = (fun x => x + b) ∘ Neg.neg := by
        funext y; simp
      rw [h]
      exact (measurePreserving_add_right (volume : Measure ℝ) b).comp
        (Measure.measurePreserving_neg (volume : Measure ℝ))
  have h2 : MeasurePreserving (fun v : EuclideanSpace ℝ (Fin 2) => a • v) := by
    rcases ha with rfl | rfl
    · have h : (fun v : EuclideanSpace ℝ (Fin 2) => (1 : ℝ) • v) = id := by funext v; simp
      rw [h]
      exact MeasurePreserving.id _
    · simpa using Measure.measurePreserving_neg (volume : Measure (EuclideanSpace ℝ (Fin 2)))
  exact h1.prod h2

/-- **[R.15c.1.m11]** The affine changes [R.15c.1.m10] are measurable embeddings. -/
theorem measurableEmbedding_affine {a : ℝ} (ha : a = 1 ∨ a = -1) (b : ℝ) :
    MeasurableEmbedding (fun z : LF.Momentum => (a * z.1 + b, a • z.2)) := by
  have haa : a * a = 1 := by rcases ha with rfl | rfl <;> norm_num
  let e : LF.Momentum ≃ᵐ LF.Momentum :=
    { toFun := fun z => (a * z.1 + b, a • z.2)
      invFun := fun z => (a * (z.1 - b), a • z.2)
      left_inv := fun z => by
        refine Prod.ext ?_ ?_
        · change a * (a * z.1 + b - b) = z.1
          linear_combination z.1 * haa
        · change a • a • z.2 = z.2
          rw [smul_smul, haa, one_smul]
      right_inv := fun z => by
        refine Prod.ext ?_ ?_
        · change a * (a * (z.1 - b)) + b = z.1
          linear_combination (z.1 - b) * haa
        · change a • a • z.2 = z.2
          rw [smul_smul, haa, one_smul]
      measurable_toFun := by
        change Measurable fun z : LF.Momentum => (a * z.1 + b, a • z.2); fun_prop
      measurable_invFun := by
        change Measurable fun z : LF.Momentum => (a * (z.1 - b), a • z.2); fun_prop }
  exact e.measurableEmbedding

/-- **[R.15c.1.m12]** Change of variables for [R.15c.1.m9]. -/
theorem integrable_flipLoop_iff {a : ℝ} (ha : a = 1 ∨ a = -1) (cq : ℝ) (q : LC)
    (g : LF.Momentum → ℂ) :
    (Integrable (fun z : LF.Momentum => (flipJac (a * z.1 + cq * q.plus, a • z.2) : ℂ) *
        g (flipLoop a cq q z)) ↔ Integrable g) ∧
      ∫ z : LF.Momentum, (flipJac (a * z.1 + cq * q.plus, a • z.2) : ℂ) * g (flipLoop a cq q z) =
        ∫ z, g z := by
  have h1 := measurePreserving_affine ha (cq * q.plus)
  have e1 := measurableEmbedding_affine ha (cq * q.plus)
  have h2 := measurePreserving_affine ha (-(a * (cq * q.minus)))
  have e2 := measurableEmbedding_affine ha (-(a * (cq * q.minus)))
  let g' : LF.Momentum → ℂ := fun w => g (a * w.1 + -(a * (cq * q.minus)), a • w.2)
  let G : LF.Momentum → ℂ := fun w => (flipJac w : ℂ) * g' (flipFun w)
  have he : (fun z : LF.Momentum => (flipJac (a * z.1 + cq * q.plus, a • z.2) : ℂ) *
      g (flipLoop a cq q z)) = G ∘ fun z : LF.Momentum => (a * z.1 + cq * q.plus, a • z.2) := by
    funext z
    simp only [G, g', Function.comp, flipLoop, sub_eq_add_neg, mul_add, mul_neg]
  obtain ⟨hi, hI⟩ := integrable_flip_iff g'
  rw [he]
  refine ⟨(h1.integrable_comp_emb e1).trans (hi.trans (h2.integrable_comp_emb e2 (g := g))), ?_⟩
  exact (h1.integral_comp e1 G).trans (hI.trans (h2.integral_comp e2 g))

variable (t : Term Γ) (c : Fin Γ.g.nH) (j₀ : Fin Γ.g.loops)

/-- **[R.15c.1.m13]** The solved momenta [GE.E14c] of one loop with one cut line. -/
theorem assembleD_of_oneCut (hj : ∀ j, j = j₀) (hc : cutReps (Γ := Γ) = [c])
    (hne : t.route.loopCoeff c j₀ ≠ 0) (heik : eikCoord t.route j₀ = false) (ℓ : LoopMomenta Γ)
    (m : FreeLoop t → ℝ) :
    assembleD t 0 0 ℓ m j₀ = ⟨(ℓ j₀).1,
      (LF.onShellMinus (lfMom t.route t.kin.q c ℓ).1 (lfMom t.route t.kin.q c ℓ).2 -
        t.route.qCoeff c * t.kin.q.minus) / (t.route.loopCoeff c j₀ : ℝ), (ℓ j₀).2⟩ := by
  have hs := solveLoops_eq_of_oneCut t c j₀ hj hc hne heik
  have hsum : ∀ (M : Type) [AddCommMonoid M] (g : Fin Γ.g.loops → M), ∑ j, g j = g j₀ :=
    fun _ _ g => Fintype.sum_eq_single j₀ (fun j h => (h (hj j)).elim)
  have hcl : cutLoop t j₀ = true := by simp [cutLoop, hs]
  have hidx : (solveLoops t).idxOf j₀ < (cutReps (Γ := Γ)).length := by simp [hs, hc]
  have : Subsingleton (Fin (cutReps (Γ := Γ)).length) := ⟨fun i i' => Fin.ext
    ((cutIdx_val_eq_zero c hc i).trans (cutIdx_val_eq_zero c hc i').symm)⟩
  have hA : ∀ i, cutMat t i i = (t.route.loopCoeff c j₀ : ℝ) := by
    intro i
    simp only [cutMat, hs, cutIdx_val_eq_zero c hc i, cutReps_get_of_oneCut c hc i]
    rfl
  simp only [assembleD, hcl, hidx, dite_true, cutSolve, cutTerm_of_subsingleton]
  rw [inv_mulVec_of_subsingleton _ _ (by rw [hA]; exact_mod_cast hne), hA,
    cutReps_get_of_oneCut c hc]
  simp only [cutTarget, mul_zero, zero_div, sub_zero, lfMom]
  congr 2
  simp [lineMomentum, lcAdd, zlin, lcZsmul, hsum, freePart, fullOf, hcl]

/-- **[R.15c.1.m14]** The solved momenta [GE.E15m4] of one loop with one cut line. -/
theorem assembleMinusD_of_oneCut (hj : ∀ j, j = j₀) (hc : cutReps (Γ := Γ) = [c])
    (hne : t.route.loopCoeff c j₀ ≠ 0) (heik : eikCoord t.route j₀ = false) (ℓ : LoopMomenta Γ)
    (m : FreeLoop t → ℝ) :
    assembleMinusD t 0 0 ℓ m j₀ = ⟨if (hardCutOf t).isSome then 0 else
      (LF.onShellMinus ((t.route.loopCoeff c j₀ : ℝ) * (ℓ j₀).1 + t.route.qCoeff c * t.kin.q.minus)
          ((t.route.loopCoeff c j₀ : ℝ) • (ℓ j₀).2 + (t.route.qCoeff c : ℝ) • t.kin.q.perp) -
        t.route.qCoeff c * t.kin.q.plus) / (t.route.loopCoeff c j₀ : ℝ), (ℓ j₀).1, (ℓ j₀).2⟩ := by
  have hs := solveLoops_eq_of_oneCut t c j₀ hj hc hne heik
  have hsum : ∀ (M : Type) [AddCommMonoid M] (g : Fin Γ.g.loops → M), ∑ j, g j = g j₀ :=
    fun _ _ g => Fintype.sum_eq_single j₀ (fun j h => (h (hj j)).elim)
  have hcl : cutLoop t j₀ = true := by simp [cutLoop, hs]
  have hidx : (solveLoops t).idxOf j₀ < (cutReps (Γ := Γ)).length := by simp [hs, hc]
  have hsub : Subsingleton (Fin (cutReps (Γ := Γ)).length) := ⟨fun i i' => Fin.ext
    ((cutIdx_val_eq_zero c hc i).trans (cutIdx_val_eq_zero c hc i').symm)⟩
  have hA : ∀ i, cutMat t i i = (t.route.loopCoeff c j₀ : ℝ) := by
    intro i
    simp only [cutMat, hs, cutIdx_val_eq_zero c hc i, cutReps_get_of_oneCut c hc i]
    rfl
  have hh : ∀ i, (hardCutOf t = some i) ↔ (hardCutOf t).isSome = true := by
    intro i
    cases h : hardCutOf t with
    | none => simp
    | some i' => simp [hsub.elim i' i]
  simp only [assembleMinusD, hcl, hidx, dite_true, cutSolvePlus, cutTerm_of_subsingleton]
  rw [inv_mulVec_of_subsingleton _ _ (by rw [hA]; exact_mod_cast hne), hA,
    cutReps_get_of_oneCut c hc]
  simp only [hh]
  split_ifs
  · simp
  · simp only [cutTargetPlus, mul_zero, zero_div, sub_zero]
    congr 2
    simp [lineMomentum, lcAdd, zlin, lcZsmul, hsum, freePartMinus, hcl]

set_option maxHeartbeats 1000000 in
/-- **[R.15c.1.m15] The two evaluators agree pointwise up to the Jacobian** for one loop with one cut
line `c`, exact or with `hardPlus`: at `p⁺ ≠ 0`, `p_T ≠ 0`,
`termEvalPlusAt t ℓ η = p_T²/(2p⁺²) · termEvalAt t ℓ' η` with `ℓ'` the point [R.15c.1.m9]. -/
theorem termEvalPlusAt_eq_flip (hj : ∀ j, j = j₀) (hc : cutReps (Γ := Γ) = [c])
    (ha : t.route.loopCoeff c j₀ = 1 ∨ t.route.loopCoeff c j₀ = -1)
    (heik : eikCoord t.route j₀ = false) (hqT : t.kin.q.perp = 0) (ℓ : LoopMomenta Γ)
    (hp : (t.route.loopCoeff c j₀ : ℝ) * (ℓ j₀).1 + t.route.qCoeff c * t.kin.q.plus ≠ 0)
    (hT : (ℓ j₀).2 ≠ 0) (η : ℝ) :
    termEvalPlusAt t ℓ η =
      (flipJac ((t.route.loopCoeff c j₀ : ℝ) * (ℓ j₀).1 + (t.route.qCoeff c : ℝ) * t.kin.q.plus,
        (t.route.loopCoeff c j₀ : ℝ) • (ℓ j₀).2) : ℂ) *
      termEvalAt t (fun j => flipLoop (t.route.loopCoeff c j₀) (t.route.qCoeff c) t.kin.q (ℓ j))
        η := by
  have hne : t.route.loopCoeff c j₀ ≠ 0 := by rcases ha with h | h <;> simp [h]
  have hs := solveLoops_eq_of_oneCut t c j₀ hj hc hne heik
  have hcl : cutLoop t j₀ = true := by simp [cutLoop, hs]
  have hidx : (solveLoops t).idxOf j₀ < (cutReps (Γ := Γ)).length := by simp [hs, hc]
  have hsum : ∀ (M : Type) [AddCommMonoid M] (g : Fin Γ.g.loops → M), ∑ j, g j = g j₀ :=
    fun _ _ g => Fintype.sum_eq_single j₀ (fun j h => (h (hj j)).elim)
  have hlf : lfMom t.route t.kin.q c ℓ =
      ((t.route.loopCoeff c j₀ : ℝ) * (ℓ j₀).1 + (t.route.qCoeff c : ℝ) * t.kin.q.plus,
        (t.route.loopCoeff c j₀ : ℝ) • (ℓ j₀).2) := by
    rw [lfMom_eq _ _ c j₀ hj]
    simp [hqT, Prod.ext_iff]
  set a : ℝ := (t.route.loopCoeff c j₀ : ℝ) with hadef
  have ha' : a = 1 ∨ a = -1 := by rcases ha with h | h <;> simp [hadef, h]
  have haa : a * a = 1 := by rcases ha' with h | h <;> rw [h] <;> norm_num
  have ha0 : a ≠ 0 := by rcases ha' with h | h <;> rw [h] <;> norm_num
  have habs : |a| = 1 := by rcases ha' with h | h <;> rw [h] <;> norm_num
  set cq : ℝ := (t.route.qCoeff c : ℝ) with hcq
  set pp : ℝ := a * (ℓ j₀).1 + cq * t.kin.q.plus with hpp
  have hTa : a • (ℓ j₀).2 ≠ 0 := smul_ne_zero ha0 hT
  have hnv : ‖a • (ℓ j₀).2‖ = ‖(ℓ j₀).2‖ := by rw [norm_smul, Real.norm_eq_abs, habs, one_mul]
  have hN : ‖(ℓ j₀).2‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hT)
  set ℓ' : LoopMomenta Γ := fun j => flipLoop a cq t.kin.q (ℓ j) with hℓ'
  have hl' : ℓ' j₀ = (a * (‖(ℓ j₀).2‖ ^ 2 / 2 / pp - cq * t.kin.q.minus), (ℓ j₀).2) := by
    simp only [hℓ', flipLoop, flipFun, hTa, ite_false, ← hpp, hnv, smul_smul, haa, one_smul]
  have hpm : a * (ℓ' j₀).1 + cq * t.kin.q.minus = ‖(ℓ j₀).2‖ ^ 2 / 2 / pp := by
    rw [hl']
    linear_combination (‖(ℓ j₀).2‖ ^ 2 / 2 / pp - cq * t.kin.q.minus) * haa
  have hE := fun m => assembleD_of_oneCut t c j₀ hj hc hne heik ℓ m
  have hE' := fun m => assembleMinusD_of_oneCut t c j₀ hj hc hne heik ℓ' m
  simp only [hlf, ← hadef, ← hcq, ← hpp] at hE
  simp only [← hadef, ← hcq, hpm, hqT, smul_zero, add_zero] at hE'
  have hminus : ∀ m, (assembleMinusD t 0 0 ℓ' m j₀).minus = (assembleD t 0 0 ℓ m j₀).minus := by
    intro m
    rw [hE, hE', hl']
    simp only [LF.onShellMinus, hnv]
    rw [eq_div_iff ha0]
    have : ‖(ℓ j₀).2‖ ^ 2 / 2 / pp = ‖(ℓ j₀).2‖ ^ 2 / (2 * pp) := by rw [div_div]
    rw [this]
    linear_combination (‖(ℓ j₀).2‖ ^ 2 / (2 * pp) - cq * t.kin.q.minus) * haa
  have hperp : ∀ m, (assembleMinusD t 0 0 ℓ' m j₀).perp = (assembleD t 0 0 ℓ m j₀).perp := by
    intro m
    rw [hE, hE', hl']
  have hdet : |(cutMat t).det| = 1 := by
    let i₀ : Fin (cutReps (Γ := Γ)).length := ⟨0, by simp [hc]⟩
    let : Unique (Fin (cutReps (Γ := Γ)).length) := ⟨⟨i₀⟩, fun i => Fin.ext
      ((cutIdx_val_eq_zero c hc i).trans (cutIdx_val_eq_zero c hc i₀).symm)⟩
    rw [Matrix.det_unique]
    simp only [cutMat, hs, cutIdx_val_eq_zero c hc, cutReps_get_of_oneCut c hc]
    exact habs
  have hprod : ∀ f : Fin (cutReps (Γ := Γ)).length → ℝ, ∏ i, f i = f ⟨0, by simp [hc]⟩ := by
    intro f
    exact Fintype.prod_eq_single _ fun i hi =>
      (hi (Fin.ext (cutIdx_val_eq_zero c hc i))).elim
  haveI : Subsingleton (Fin (cutReps (Γ := Γ)).length) := ⟨fun i i' => Fin.ext
    ((cutIdx_val_eq_zero c hc i).trans (cutIdx_val_eq_zero c hc i').symm)⟩
  have hJ : cutJac t ℓ = if (hardCutOf t).isSome then 1 else LF.cutFactor pp := by
    rw [cutJac, hdet, inv_one, mul_one, hprod, cutReps_get_of_oneCut c hc, cutTerm_of_subsingleton]
    change (if _ then _ else LF.cutFactor (lfMom t.route t.kin.q c ℓ).1) = _
    rw [hlf]
    cases h : hardCutOf t with
    | none => simp
    | some i => simp [show i = ⟨0, by simp [hc]⟩ from Fin.ext (cutIdx_val_eq_zero c hc i)]
  have hJ' : cutJacMinus t ℓ' = if (hardCutOf t).isSome then 1 else
      LF.cutFactor (‖(ℓ j₀).2‖ ^ 2 / 2 / pp) := by
    have hm : (lineMomentum t.route t.kin.q c (freePartMinus t ℓ' 0)).minus =
        ‖(ℓ j₀).2‖ ^ 2 / 2 / pp := by
      rw [← hpm]
      simp [lineMomentum, lcAdd, zlin, lcZsmul, hsum, freePartMinus, hadef, hcq]
    rw [cutJacMinus, hdet, inv_one, mul_one, hprod, cutReps_get_of_oneCut c hc, cutTerm_of_subsingleton, hm]
    cases h : hardCutOf t with
    | none => simp
    | some i => simp [show i = ⟨0, by simp [hc]⟩ from Fin.ext (cutIdx_val_eq_zero c hc i)]
  have hflip : flipJac (pp, a • (ℓ j₀).2) = ‖(ℓ j₀).2‖ ^ 2 / 2 / pp ^ 2 := by
    simp only [flipJac, hnv]
  rw [hflip, termEvalPlusAt, termEvalAt]
  have hupd : ∀ (L L' : FullLoop Γ) (x : LC), Function.update L j₀ x = Function.update L' j₀ x := by
    intro L L' x
    funext j
    obtain rfl := hj j
    simp
  have hext : ∀ x y : LC, x.plus = y.plus → x.minus = y.minus → x.perp = y.perp → x = y := by
    rintro ⟨_, _, _⟩ ⟨_, _, _⟩ rfl rfl rfl
    rfl
  cases hhp : t.hardPlus with
  | none =>
    have hh : hardCutOf t = none := by simp [hardCutOf, hhp]
    have hEE : ∀ m, assembleMinusD t 0 0 ℓ' m = assembleD t 0 0 ℓ m := by
      intro m
      funext j
      obtain rfl := hj j
      refine hext _ _ ?_ (hminus m) (hperp m)
      rw [hE, hE', hh]
      simp only [Option.isSome_none, Bool.false_eq_true, ite_false, LF.onShellMinus, hl', hnv]
      rw [div_eq_iff ha0]
      have : ‖(ℓ j).2‖ ^ 2 / (2 * (‖(ℓ j).2‖ ^ 2 / 2 / pp)) = pp := by field_simp
      rw [this, hpp]
      ring
    have hfac : LF.cutFactor pp = ‖(ℓ j₀).2‖ ^ 2 / 2 / pp ^ 2 *
        LF.cutFactor (‖(ℓ j₀).2‖ ^ 2 / 2 / pp) := by
      have hNp : 0 < ‖(ℓ j₀).2‖ ^ 2 / 2 := by positivity
      by_cases h0 : 0 < pp
      · have : 0 < ‖(ℓ j₀).2‖ ^ 2 / 2 / pp := div_pos hNp h0
        rw [LF.cutFactor, LF.cutFactor, ite_eq_left h0, ite_eq_left this]
        field_simp
      · have : ¬ 0 < ‖(ℓ j₀).2‖ ^ 2 / 2 / pp :=
          not_lt.mpr (div_nonpos_of_nonneg_of_nonpos hNp.le (not_lt.mp h0))
        rw [LF.cutFactor, LF.cutFactor, ite_eq_right h0, ite_eq_right this, mul_zero]
    simp only [hardMap_of_none t hhp, hardMapMinus_of_none t hhp, hEE, hJ, hJ', hh,
      Option.isSome_none, Bool.false_eq_true, ite_false]
    rw [hfac]
    push_cast
    ring
  | some k =>
    obtain rfl := hj k
    cases hhc : hardCut t k with
    | none =>
      simp only [hardMap, hardMapMinus, hhp, hhc, Complex.ofReal_zero, zero_mul, LF.minusValue_zero,
        mul_zero]
    | some i =>
      have hh : (hardCutOf t).isSome = true := by simp [hardCutOf, hhp, hhc]
      have hget := cutReps_get_of_oneCut c hc i
      have hsl : ∀ m, |cutSlope t 0 0 (assembleD t 0 0 ℓ m) k ⟨_, hidx⟩| =
          ‖(ℓ k).2‖ ^ 2 / 2 / pp ^ 2 := by
        intro m
        have : Subsingleton (Fin (cutReps (Γ := Γ)).length) := ⟨fun i i' => Fin.ext
          ((cutIdx_val_eq_zero c hc i).trans (cutIdx_val_eq_zero c hc i').symm)⟩
        have hA : ∀ i, cutMat t i i = a := by
          intro i
          simp only [cutMat, hs, cutIdx_val_eq_zero c hc i, cutReps_get_of_oneCut c hc i]
          rfl
        have hplus : (lineMomentum t.route t.kin.q c (assembleD t 0 0 ℓ m)).plus = pp ∧
            (lineMomentum t.route t.kin.q c (assembleD t 0 0 ℓ m)).perp = a • (ℓ k).2 := by
          have := lineMomentum_assembleD_of_oneCut t c k hj hc hne heik 0 ℓ m
          change _ = LF.onShell (lfMom t.route t.kin.q c ℓ) at this
          rw [this, hlf]
          exact ⟨rfl, rfl⟩
        rw [cutSlope, inv_mulVec_of_subsingleton _ _ (by rw [hA]; exact ha0), hA]
        simp only [cutReps_get_of_oneCut c hc, cutTarget, hplus.1, hplus.2, LF.onShellMinus, hnv,
          mul_zero, zero_div, sub_zero, ← hadef]
        have hx : ‖(ℓ k).2‖ ^ 2 / (2 * pp) / pp = ‖(ℓ k).2‖ ^ 2 / 2 / pp ^ 2 := by
          rw [div_div, div_div]
          congr 1
          ring
        rw [mul_neg, neg_div, mul_div_assoc, div_self ha0, mul_one, abs_neg, hx,
          abs_of_nonneg (by positivity)]
      have hL0 : ∀ m, Function.update (assembleMinusD t 0 0 ℓ' m) k
          ⟨0, (assembleD t 0 0 ℓ m k).minus, (assembleD t 0 0 ℓ m k).perp⟩ =
          Function.update (assembleD t 0 0 ℓ m) k
            ⟨0, (assembleD t 0 0 ℓ m k).minus, (assembleD t 0 0 ℓ m k).perp⟩ := fun m => hupd _ _ _
      have h1 : ∀ m, (hardMapMinus t 0 0 ℓ' m).1 = (hardMap t 0 0 ℓ m).1 := by
        intro m
        simp only [hardMap, hardMapMinus, hhp, hhc, hminus m, hperp m, hL0 m]
        exact hupd _ _ _
      have h2 : ∀ m, (hardMap t 0 0 ℓ m).2 =
          ‖(ℓ k).2‖ ^ 2 / 2 / pp ^ 2 * (hardMapMinus t 0 0 ℓ' m).2 := by
        intro m
        simp only [hardMap, hardMapMinus, hhp, hhc, hminus m, hperp m, hL0 m, hcl, hidx,
          ite_true, dite_true, hsl m]
        ring
      have hfree : IsEmpty (FreeLoop t) := ⟨fun j => by
        have h := j.2
        rw [hj j.1, hcl] at h
        exact Bool.noConfusion h⟩
      simp only [hJ, hJ', hh, ite_true, LF.minusValue_of_isEmpty, h1, h2]
      push_cast
      ring

/-- **[R.15c.1.m16a]** Integrals over the variables of a single loop are integrals over its
momentum (for any σ-finite measure space `M` of momenta). -/
theorem integrable_oneLoop_iff {ι M : Type*} [inst : Fintype ι] [Unique ι] [MeasureSpace M]
    [SigmaFinite (volume : Measure M)] (F : (ι → M) → ℂ) :
    (Integrable (fun z : M => F fun _ => z) ↔ Integrable F) ∧
      ∫ z : M, F (fun _ => z) = ∫ ℓ, F ℓ := by
  -- Mathlib's lemma is stated with `Unique.fintype`
  obtain rfl : inst = Unique.fintype := Subsingleton.elim _ _
  have hev : MeasurePreserving (fun ℓ : ι → M => ℓ default) volume volume :=
    volume_preserving_funUnique ι M
  have hemb : MeasurableEmbedding (fun ℓ : ι → M => ℓ default) :=
    (MeasurableEquiv.funUnique ι M).measurableEmbedding
  have hF : ((fun z : M => F fun _ => z) ∘ fun ℓ : ι → M => ℓ default) = F := by
    funext ℓ
    exact congrArg F (funext fun i => congrArg ℓ (Subsingleton.elim _ _))
  have h1 := hev.integrable_comp_emb hemb (g := fun z : M => F fun _ => z)
  have h2 := hev.integral_comp hemb (fun z : M => F fun _ => z)
  rw [hF] at h1
  refine ⟨h1.symm, h2.symm.trans ?_⟩
  exact congrArg (fun f : (ι → M) → ℂ => ∫ ℓ, f ℓ) hF

set_option maxHeartbeats 1000000 in
/-- **[R.15c.1.m16] The integrals of the two evaluators agree** for one loop with one cut line
([R.15c.1.m15], [R.15c.1.m12]), at finite `η`; integrability is equivalent. -/
theorem integrable_termEvalPlusAt_iff (hj : ∀ j, j = j₀) (hc : cutReps (Γ := Γ) = [c])
    (ha : t.route.loopCoeff c j₀ = 1 ∨ t.route.loopCoeff c j₀ = -1)
    (heik : eikCoord t.route j₀ = false) (hqT : t.kin.q.perp = 0) (η : ℝ) :
    (Integrable (fun ℓ => termEvalPlusAt t ℓ η) ↔ Integrable (fun ℓ => termEvalAt t ℓ η)) ∧
      ∫ ℓ, termEvalPlusAt t ℓ η = ∫ ℓ, termEvalAt t ℓ η := by
  let : Unique (Fin Γ.g.loops) := ⟨⟨j₀⟩, hj⟩
  set a : ℝ := (t.route.loopCoeff c j₀ : ℝ) with hadef
  have ha' : a = 1 ∨ a = -1 := by rcases ha with h | h <;> simp [hadef, h]
  have ha0 : a ≠ 0 := by rcases ha' with h | h <;> rw [h] <;> norm_num
  let g : LF.Momentum → ℂ := fun z => termEvalAt t (fun _ => z) η
  let f : LF.Momentum → ℂ := fun z => termEvalPlusAt t (fun _ => z) η
  obtain ⟨hi, hI⟩ := integrable_flipLoop_iff ha' (t.route.qCoeff c : ℝ) t.kin.q g
  have h1 : ∀ᵐ z : LF.Momentum, a * z.1 + (t.route.qCoeff c : ℝ) * t.kin.q.plus ≠ 0 := by
    have hq : QuasiMeasurePreserving (Prod.fst : LF.Momentum → ℝ) volume volume :=
      Measure.quasiMeasurePreserving_fst
    have : ∀ᵐ y : ℝ, a * y + (t.route.qCoeff c : ℝ) * t.kin.q.plus ≠ 0 := by
      have h0 : ∀ᵐ y : ℝ, y ≠ -((t.route.qCoeff c : ℝ) * t.kin.q.plus) / a :=
        compl_mem_ae_iff.mpr (measure_singleton _)
      refine h0.mono fun y hy h => hy ?_
      rw [eq_div_iff ha0]
      linear_combination h
    exact QuasiMeasurePreserving.ae hq this
  have h2 : ∀ᵐ z : LF.Momentum, z.2 ≠ 0 := by
    have hq : QuasiMeasurePreserving
        (Prod.snd : LF.Momentum → EuclideanSpace ℝ (Fin 2)) volume volume :=
      Measure.quasiMeasurePreserving_snd
    exact QuasiMeasurePreserving.ae hq (compl_mem_ae_iff.mpr (measure_singleton 0))
  have hfg : f =ᵐ[volume] fun z : LF.Momentum =>
      (flipJac (a * z.1 + (t.route.qCoeff c : ℝ) * t.kin.q.plus, a • z.2) : ℂ) *
        g (flipLoop a (t.route.qCoeff c) t.kin.q z) := by
    filter_upwards [h1, h2] with z hz1 hz2
    exact termEvalPlusAt_eq_flip t c j₀ hj hc ha heik hqT (fun _ => z) hz1 hz2 η
  obtain ⟨hA, hA'⟩ := integrable_oneLoop_iff (ι := Fin Γ.g.loops) (M := LF.Momentum)
    fun ℓ => termEvalPlusAt t ℓ η
  obtain ⟨hB, hB'⟩ := integrable_oneLoop_iff (ι := Fin Γ.g.loops) (M := LF.Momentum)
    fun ℓ => termEvalAt t ℓ η
  exact ⟨hA.symm.trans ((integrable_congr hfg).trans (hi.trans hB)),
    hA'.symm.trans ((integral_congr_ae hfg).trans (hI.trans hB'))⟩

end GE

end DISFact
