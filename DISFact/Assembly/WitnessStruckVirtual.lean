import DISFact.Assembly.WitnessStruckReal
import DISFact.Assembly.WitnessStruckPole
import DISFact.Assembly.PartnerIdentityMomenta
import DISFact.Graphs.StruckLine

/-!
# The virtual cuts of the struck line in the evaluator [P5.V.d2] (B99 (A))

`StruckRoute`: one cut line `e`, two loops, one of them free. `tendsto_termEvalAt_struck_left`, `_right`: the
`i0 → 0⁺` limit of `termEvalAt` [GE.E15] of the residue term [GE.E27s] is a constant times `LF.struckVirtK`, for any
sign of the loop coefficient; the constant is that of the real cut. `struckEval_struck_left`, `_right`: the same for
[GE.14r]. Outside `0 < l⁻ < P⁻` the value is the arc constant (`StruckRoute.termEvalAt_outside`).
-/

namespace DISFact

namespace GE

open Finset Filter Topology Complex

variable {nf : ℕ} {Γ : CutGraph nf} {f : Fin nf} {T p q x y : Fin Γ.g.nV} {a b c g l r : Fin Γ.g.nH}

/-- **[P5.V.d2] Routing of a virtual cut:** `e` is the only cut line, `s` its solve loop, `j0` the free loop. -/
structure StruckRoute (t : Term Γ) (e g : Fin Γ.g.nH) (j0 s : Fin Γ.g.loops) : Prop where
  two : ∀ j, j = j0 ∨ j = s
  ne : j0 ≠ s
  reps : cutReps (Γ := Γ) = [e]
  solve : solveLoops t = [s]
  solve_ne : t.route.loopCoeff e s ≠ 0
  minor : t.route.loopCoeff e s * t.route.loopCoeff g j0 -
    t.route.loopCoeff e j0 * t.route.loopCoeff g s ≠ 0
  virt : tgtLoop t j0 = false
  eik : eikCoord t.route j0 = false

/-- **[P5.V.d2]** The routing minor of the cut line and the gluon. -/
def struckMinor (t : Term Γ) (e g : Fin Γ.g.nH) (j0 s : Fin Γ.g.loops) : ℤ :=
  t.route.loopCoeff e s * t.route.loopCoeff g j0 - t.route.loopCoeff e j0 * t.route.loopCoeff g s

/-- **[P5.V.d2]** The coefficient of the free plus component in the gluon's, at the solved cut line. -/
noncomputable def struckSlope (t : Term Γ) (e g : Fin Γ.g.nH) (j0 s : Fin Γ.g.loops) : ℝ :=
  (struckMinor t e g j0 s : ℝ) / (t.route.loopCoeff e s : ℝ)

namespace StruckRoute

variable {t : Term Γ} {e : Fin Γ.g.nH} {j0 s : Fin Γ.g.loops}

/-- **[P5.V.d2]** A sum over the two loops. -/
theorem sum_eq (R : StruckRoute t e g j0 s) (F : Fin Γ.g.loops → ℝ) : ∑ j, F j = F j0 + F s := by
  classical
  have h : (univ : Finset (Fin Γ.g.loops)) = {j0, s} := by
    ext j; simpa using R.two j
  rw [h, sum_pair R.ne]

/-- **[P5.V.d2]** `j0` is free. -/
theorem free (R : StruckRoute t e g j0 s) : cutLoop t j0 = false := by
  simp [cutLoop, R.solve, R.ne]

/-- **[P5.V.d2]** `j0` is the only free loop. -/
@[reducible] def unique (R : StruckRoute t e g j0 s) : Unique (FreeLoop t) where
  default := ⟨j0, R.free⟩
  uniq := by
    rintro ⟨j, hj⟩
    refine Subtype.ext ?_
    rcases R.two j with h | h
    · exact h
    · rw [h] at hj
      simp [cutLoop, R.solve] at hj

/-- **[P5.V.d2]** The index of the cut line. -/
theorem length_pos (R : StruckRoute t e g j0 s) : 0 < (cutReps (Γ := Γ)).length := by
  rw [R.reps]; exact Nat.one_pos

/-- **[P5.V.d2]** The cut matrix is `1 × 1`. -/
theorem det_eq (R : StruckRoute t e g j0 s) :
    (cutMat t).det = (t.route.loopCoeff e s : ℝ) := by
  haveI : Subsingleton (Fin (cutReps (Γ := Γ)).length) := ⟨fun i i' => Fin.ext (by
    rw [cutIdx_val_eq_zero e R.reps i, cutIdx_val_eq_zero e R.reps i'])⟩
  rw [Matrix.det_eq_elem_of_subsingleton _ ⟨0, R.length_pos⟩]
  simp only [cutMat, R.solve, cutReps_get_of_oneCut e R.reps, List.getElem?_cons_zero]

/-- **[P5.V.d2]** The cut Jacobian has one factor. -/
theorem cutJac_eq (R : StruckRoute t e g j0 s) (hh : t.hardPlus = none) (ℓ : LoopMomenta Γ) :
    cutJacMinus t ℓ = LF.cutFactor (lineMomentum t.route t.kin.q e (assembleMinusD t 0 0 ℓ 0)).minus *
      |(t.route.loopCoeff e s : ℝ)|⁻¹ := by
  haveI : Subsingleton (Fin (cutReps (Γ := Γ)).length) := ⟨fun i i' => Fin.ext (by
    rw [cutIdx_val_eq_zero e R.reps i, cutIdx_val_eq_zero e R.reps i'])⟩
  have hhc : hardCutOf t = none := by simp [hardCutOf, hh]
  rw [cutJacMinus, R.det_eq, Fintype.prod_subsingleton _ ⟨0, R.length_pos⟩, hhc,
    cutTerm_of_subsingleton, cutReps_get_of_oneCut e R.reps, (lineMomentum_assembleMinusD_minus_perp t 0 0 ℓ 0 e).1]
  simp

/-- **[P5.V.d2]** Minus and transverse components do not depend on the free plus components. -/
theorem _root_.DISFact.GE.assembleMinusD_indep (t : Term Γ) (ℓ : LoopMomenta Γ) (m : FreeLoop t → ℝ)
    (h : Fin Γ.g.nH) :
    (lineMomentum t.route t.kin.q h (assembleMinusD t 0 0 ℓ m)).minus =
        (lineMomentum t.route t.kin.q h (assembleMinusD t 0 0 ℓ 0)).minus ∧
      (lineMomentum t.route t.kin.q h (assembleMinusD t 0 0 ℓ m)).perp =
        (lineMomentum t.route t.kin.q h (assembleMinusD t 0 0 ℓ 0)).perp := by
  constructor <;> simp [lineMomentum, lcAdd, zlin, lcZsmul, assembleMinusD]

/-- **[P5.V.d2]** The cut line is on shell for every value of the free component. -/
theorem onShell (R : StruckRoute t e g j0 s) (hh : t.hardPlus = none) (ℓ : LoopMomenta Γ)
    (m : FreeLoop t → ℝ) :
    (lineMomentum t.route t.kin.q e (assembleMinusD t 0 0 ℓ m)).plus =
      ‖(lineMomentum t.route t.kin.q e (assembleMinusD t 0 0 ℓ 0)).perp‖ ^ 2 /
        (2 * (lineMomentum t.route t.kin.q e (assembleMinusD t 0 0 ℓ 0)).minus) := by
  have hhc : hardCutOf t = none := by simp [hardCutOf, hh]
  have hdet : (cutMat t).det ≠ 0 := by
    rw [R.det_eq]; exact_mod_cast R.solve_ne
  have h := lineMomentum_assembleMinusD_plus t 0 0 ℓ m (by rw [R.solve, R.reps]; rfl) hdet
    ⟨0, R.length_pos⟩ (by rw [hhc]; simp)
  obtain ⟨h2, h3⟩ := lineMomentum_assembleMinusD_minus_perp t 0 0 ℓ m e
  obtain ⟨i2, i3⟩ := assembleMinusD_indep t ℓ m e
  rw [cutTerm_of_none t hhc, cutReps_get_of_oneCut e R.reps, cutTargetPlus] at h
  simp only [mul_zero, zero_div, sub_zero, LF.onShellMinus, ← h2, ← h3, i2, i3] at h
  exact h

/-- **[P5.V.d2]** The slope is not `0`. -/
theorem slope_ne (R : StruckRoute t e g j0 s) : struckSlope t e g j0 s ≠ 0 :=
  div_ne_zero (by exact_mod_cast R.minor) (by exact_mod_cast R.solve_ne)

/-- **[P5.V.d2]** The gluon's plus component is affine in the free one. -/
theorem gluon_plus (R : StruckRoute t e g j0 s) (hh : t.hardPlus = none) (ℓ : LoopMomenta Γ) :
    ∃ ρ : ℝ, ∀ m : FreeLoop t → ℝ,
      (lineMomentum t.route t.kin.q g (assembleMinusD t 0 0 ℓ m)).plus =
        struckSlope t e g j0 s * m ⟨j0, R.free⟩ + ρ := by
  have hc : (t.route.loopCoeff e s : ℝ) ≠ 0 := by exact_mod_cast R.solve_ne
  refine ⟨(t.route.loopCoeff g s : ℝ) *
    (‖(lineMomentum t.route t.kin.q e (assembleMinusD t 0 0 ℓ 0)).perp‖ ^ 2 /
        (2 * (lineMomentum t.route t.kin.q e (assembleMinusD t 0 0 ℓ 0)).minus) -
      t.route.qCoeff e * t.kin.q.plus) / (t.route.loopCoeff e s : ℝ) +
    t.route.qCoeff g * t.kin.q.plus, fun m => ?_⟩
  have h1 := R.onShell hh ℓ m
  generalize ‖(lineMomentum t.route t.kin.q e (assembleMinusD t 0 0 ℓ 0)).perp‖ ^ 2 /
        (2 * (lineMomentum t.route t.kin.q e (assembleMinusD t 0 0 ℓ 0)).minus) = P0 at h1 ⊢
  have h0 : (assembleMinusD t 0 0 ℓ m j0).plus = m ⟨j0, R.free⟩ := by
    simp [assembleMinusD, R.free]
  rw [lineMomentum_plus_eq, R.sum_eq, h0] at h1
  rw [lineMomentum_plus_eq, R.sum_eq, h0]
  have hX : (assembleMinusD t 0 0 ℓ m s).plus = (P0 - (t.route.loopCoeff e j0 : ℝ) * m ⟨j0, R.free⟩ -
      t.route.qCoeff e * t.kin.q.plus) / (t.route.loopCoeff e s : ℝ) := by
    rw [eq_div_iff hc]; linarith
  rw [hX, struckSlope, struckMinor]
  push_cast
  field_simp
  ring

/-- **[P5.V.d2] One free loop in the evaluator.** If the pre-integrand is a function affine in `l⁺` over the
propagators of the gluon and the loop quark, with `i0` of sign `ς` (`+` left of the cut, `−` right), the
value is [LF.27a] in the form of `LF.minusValue_struck`. -/
theorem termEvalAt_eq (R : StruckRoute t e g j0 s) (hh : t.hardPlus = none) (ℓ : LoopMomenta Γ)
    (K A B : ℂ) {ς : ℝ} (hς : ς = 1 ∨ ς = -1) (P0 E₁ E₂ lm sm : ℝ)
    (hpre : ∀ η : ℝ, 0 < η → ∀ m : FreeLoop t → ℝ, ∀ kp : ℝ,
      kp = (lineMomentum t.route t.kin.q g (assembleMinusD t 0 0 ℓ m)).plus →
      preIntegrand t (assembleMinusD t 0 0 ℓ m) η = K * (A + B * (kp : ℂ)) /
        ((((2 * kp * lm - E₁ : ℝ) : ℂ) + (ς * η : ℝ) * I) *
          (((2 * (P0 - kp) * sm - E₂ : ℝ) : ℂ) + (ς * η : ℝ) * I))) :
    ∃ ρ : ℝ, ∀ η : ℝ, 0 < η → termEvalAt t ℓ η =
      ((2 * Real.pi : ℂ) ^ (4 * Γ.g.loops))⁻¹ * (cutJacMinus t ℓ : ℂ) *
      LF.minusValue (fun _ : FreeLoop t => true) fun m =>
        (K * A + ς * (K * B) * ((ς * struckSlope t e g j0 s * m ⟨j0, R.free⟩ + ρ : ℝ) : ℂ)) /
        ((((2 * (ς * struckSlope t e g j0 s * m ⟨j0, R.free⟩ + ρ) * lm - ς * E₁ : ℝ) : ℂ) + η * I) *
          (((2 * (ς * P0 - (ς * struckSlope t e g j0 s * m ⟨j0, R.free⟩ + ρ)) * sm - ς * E₂ : ℝ) : ℂ) +
            η * I)) := by
  obtain ⟨ρ, hρ⟩ := R.gluon_plus hh ℓ
  refine ⟨ς * ρ, fun η hη => ?_⟩
  have hv : virtFree t = fun _ => true := by
    funext j
    have : j = ⟨j0, R.free⟩ := R.unique.uniq j
    rw [this]
    simp [virtFree, R.virt, R.eik]
  rw [termEvalAt, hv]
  congr 2
  funext m
  simp only [hardMapMinus_of_none t hh, Complex.ofReal_one, one_mul]
  rw [hpre η hη m _ (hρ m).symm]
  rcases hς with rfl | rfl
  · congr 1 <;> · push_cast; ring
  · congr 1 <;> · push_cast; ring

/-- **[P5.V.d2] The `i0 → 0⁺` limit of a virtual cut**, `0 < l⁻ < P⁻`, `δ ≠ 0`, for either sign of the slope. -/
theorem tendsto_termEvalAt (R : StruckRoute t e g j0 s) (hh : t.hardPlus = none) (ℓ : LoopMomenta Γ)
    (K A B : ℂ) {ς : ℝ} (hς : ς = 1 ∨ ς = -1) (Pm lm : ℝ) (PT lT : EuclideanSpace ℝ (Fin 2))
    (hP : (lineMomentum t.route t.kin.q e (assembleMinusD t 0 0 ℓ 0)).minus = Pm)
    (h0 : 0 < lm) (h1 : lm < Pm) (hd : LF.struckRel Pm lm PT lT ≠ 0)
    (hpre : ∀ η : ℝ, 0 < η → ∀ m : FreeLoop t → ℝ, ∀ kp : ℝ,
      kp = (lineMomentum t.route t.kin.q g (assembleMinusD t 0 0 ℓ m)).plus →
      preIntegrand t (assembleMinusD t 0 0 ℓ m) η = K * (A + B * (kp : ℂ)) /
        ((((2 * kp * lm - ‖lT‖ ^ 2 : ℝ) : ℂ) + (ς * η : ℝ) * I) *
          (((2 * (‖PT‖ ^ 2 / (2 * Pm) - kp) * (Pm - lm) - ‖PT - lT‖ ^ 2 : ℝ) : ℂ) + (ς * η : ℝ) * I))) :
    Tendsto (fun η => termEvalAt t ℓ η) (𝓝[>] 0)
      (𝓝 (((2 * Real.pi : ℂ) ^ (4 * Γ.g.loops))⁻¹ * (|(struckMinor t e g j0 s : ℝ)|⁻¹ : ℝ) *
        (-(ς * I) * K * LF.struckVirtK A B Pm lm PT lT
          (if 0 < ς * struckSlope t e g j0 s then LF.struckLoopPlus Pm lm PT lT
            else ‖lT‖ ^ 2 / (2 * lm))))) := by
  obtain ⟨ρ, hρ⟩ := R.termEvalAt_eq hh ℓ K A B hς _ _ _ _ _ hpre
  have hPm : 0 < Pm := h0.trans h1
  have hsm : 0 < Pm - lm := sub_pos.mpr h1
  have hς0 : ς ≠ 0 := by rcases hς with rfl | rfl <;> norm_num
  have hn : ‖LF.struckRel Pm lm PT lT‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hd)
  have hden := LF.struck_virtual_denom h0.ne' hsm.ne' hPm.ne' PT lT
  have hΔ : 2 * lm * (Pm - lm) * (ς * (‖PT‖ ^ 2 / (2 * Pm))) - lm * (ς * ‖PT - lT‖ ^ 2) -
      (Pm - lm) * (ς * ‖lT‖ ^ 2) = -(ς * (Pm * ‖LF.struckRel Pm lm PT lT‖ ^ 2)) := by
    linear_combination ς * hden
  letI := R.unique
  have key := LF.tendsto_minusValue_struck (ι := FreeLoop t) (K * A) (ς * (K * B)) (ρ := ρ)
    (mul_ne_zero hς0 R.slope_ne) h0 hsm (P0 := ς * (‖PT‖ ^ 2 / (2 * Pm))) (E₁ := ς * ‖lT‖ ^ 2)
    (E₂ := ς * ‖PT - lT‖ ^ 2) (by
      rw [hΔ]; exact neg_ne_zero.mpr (mul_ne_zero hς0 (mul_ne_zero hPm.ne' hn)))
  have key' := key.const_mul (((2 * Real.pi : ℂ) ^ (4 * Γ.g.loops))⁻¹ * (cutJacMinus t ℓ : ℂ))
  refine Tendsto.congr' (f₁ := fun η : ℝ => ((2 * Real.pi : ℂ) ^ (4 * Γ.g.loops))⁻¹ *
    (cutJacMinus t ℓ : ℂ) * _) ?_ (Eq.mp (congrArg _ (congrArg _ ?_)) key')
  · filter_upwards [self_mem_nhdsWithin] with η hη
    exact (hρ η hη).symm
  · have hpole : LF.struckPoleR (ς * struckSlope t e g j0 s) (ς * (‖PT‖ ^ 2 / (2 * Pm)))
        (ς * ‖lT‖ ^ 2) (ς * ‖PT - lT‖ ^ 2) lm (Pm - lm) =
        ς * (if 0 < ς * struckSlope t e g j0 s then LF.struckLoopPlus Pm lm PT lT
            else ‖lT‖ ^ 2 / (2 * lm)) := by
      unfold LF.struckPoleR LF.struckLoopPlus
      split_ifs <;> ring
    have habs : |ς * struckSlope t e g j0 s| =
        |(struckMinor t e g j0 s : ℝ)| / |(t.route.loopCoeff e s : ℝ)| := by
      rw [abs_mul, struckSlope, abs_div]
      rcases hς with rfl | rfl <;> simp
    rw [hΔ, hpole, habs, R.cutJac_eq hh, hP, LF.cutFactor, ite_eq_left hPm, LF.struckVirtK]
    generalize (if 0 < ς * struckSlope t e g j0 s then LF.struckLoopPlus Pm lm PT lT
            else ‖lT‖ ^ 2 / (2 * lm)) = z
    have hu : |(struckMinor t e g j0 s : ℝ)| ≠ 0 := abs_ne_zero.mpr (by exact_mod_cast R.minor)
    have hv : |(t.route.loopCoeff e s : ℝ)| ≠ 0 := abs_ne_zero.mpr (by exact_mod_cast R.solve_ne)
    generalize |(struckMinor t e g j0 s : ℝ)| = u at hu ⊢
    generalize |(t.route.loopCoeff e s : ℝ)| = v at hv ⊢
    generalize ‖LF.struckRel Pm lm PT lT‖ ^ 2 = d at hn ⊢
    generalize ((2 * Real.pi : ℂ) ^ (4 * Γ.g.loops))⁻¹ = w
    have cu : (u : ℂ) ≠ 0 := ofReal_ne_zero.mpr hu
    have cv : (v : ℂ) ≠ 0 := ofReal_ne_zero.mpr hv
    have cd : (d : ℂ) ≠ 0 := ofReal_ne_zero.mpr hn
    have cP : (Pm : ℂ) ≠ 0 := ofReal_ne_zero.mpr hPm.ne'
    rcases hς with rfl | rfl
    · push_cast
      field_simp
    · push_cast
      field_simp
      try ring

/-- **[P5.V.d2] A virtual cut outside `0 < l⁻ < P⁻`** is the arc constant of [LF.27a] at every `η`: it depends on
`l⁻`, `P⁻` and the coefficient `B` of `l⁺`, not on `l_T`. -/
theorem termEvalAt_outside (R : StruckRoute t e g j0 s) (hh : t.hardPlus = none) (ℓ : LoopMomenta Γ)
    (K A B : ℂ) {ς : ℝ} (hς : ς = 1 ∨ ς = -1) (P0 E₁ E₂ lm sm : ℝ) (h : lm * sm < 0)
    (hs : lm + sm ≠ 0)
    (hpre : ∀ η : ℝ, 0 < η → ∀ m : FreeLoop t → ℝ, ∀ kp : ℝ,
      kp = (lineMomentum t.route t.kin.q g (assembleMinusD t 0 0 ℓ m)).plus →
      preIntegrand t (assembleMinusD t 0 0 ℓ m) η = K * (A + B * (kp : ℂ)) /
        ((((2 * kp * lm - E₁ : ℝ) : ℂ) + (ς * η : ℝ) * I) *
          (((2 * (P0 - kp) * sm - E₂ : ℝ) : ℂ) + (ς * η : ℝ) * I))) {η : ℝ} (hη : 0 < η) :
    termEvalAt t ℓ η = ((2 * Real.pi : ℂ) ^ (4 * Γ.g.loops))⁻¹ * (cutJacMinus t ℓ : ℂ) *
      if ς * struckSlope t e g j0 s * lm < 0 then
        -(Real.pi * I * (K * B)) / (2 * struckSlope t e g j0 s * lm * sm) else 0 := by
  obtain ⟨ρ, hρ⟩ := R.termEvalAt_eq hh ℓ K A B hς _ _ _ _ _ hpre
  have hς0 : ς ≠ 0 := by rcases hς with rfl | rfl <;> norm_num
  letI := R.unique
  rw [hρ η hη]
  congr 1
  refine (LF.minusValue_struck_outside (ι := FreeLoop t) (K * A) (ς * (K * B)) (ρ := ρ) hη
    (mul_ne_zero hς0 R.slope_ne) h hs).trans ?_
  split_ifs
  · rcases hς with rfl | rfl
    · push_cast; ring
    · push_cast
      rw [← neg_div_neg_eq]
      congr 1 <;> ring
  · rfl

/-- **[P5.V.d2]** No virtual cut at `P⁻ ≤ 0`. -/
theorem termEvalAt_of_nonpos (R : StruckRoute t e g j0 s) (hh : t.hardPlus = none) (ℓ : LoopMomenta Γ)
    (hP : (lineMomentum t.route t.kin.q e (assembleMinusD t 0 0 ℓ 0)).minus ≤ 0) (η : ℝ) :
    termEvalAt t ℓ η = 0 := by
  rw [termEvalAt, R.cutJac_eq hh, LF.cutFactor, ite_eq_right (not_lt.mpr hP)]
  simp

end StruckRoute

/-! ### The pre-integrand on the virtual cuts -/

/-- **[P5.V.d2]** The target legs carry the struck line's loop coefficients. -/
theorem StruckGraph.leg_coeffs (S : StruckGraph Γ f T p q x y a b c g l r) (R : MomentumRouting Γ) :
    R.loopCoeff l = R.loopCoeff a ∧ R.loopCoeff r = R.loopCoeff c := by
  classical
  have hn := S.nodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true,
    List.nodup_nil, and_true] at hn
  obtain ⟨⟨nTp, nTq, nTx, nTy⟩, ⟨npq, npx, npy⟩, ⟨nqx, nqy⟩, nxy⟩ := hn
  have hv : ∀ h, (h = a ∧ Γ.g.vtx h = x) ∨ (h = Γ.g.pair l ∧ Γ.g.vtx h = x) ∨
      (h = r ∧ Γ.g.vtx h = y) ∨ (h = Γ.g.pair c ∧ Γ.g.vtx h = y) ∨
      Γ.g.vtx h = T ∨ Γ.g.vtx h = p ∨ Γ.g.vtx h = q := by
    intro h
    have hp : ∀ {k : Fin Γ.g.nH}, Γ.g.pair h = k → h = Γ.g.pair k := by
      rintro k rfl; rw [Γ.g.pair_invol]
    rcases S.lines h with (e | e | e | e | e | e) | (e | e | e | e | e | e)
    · exact .inl ⟨e, e ▸ S.ax⟩
    · exact .inr (.inr (.inr (.inr (.inr (.inl (e ▸ S.legs.Vp.vo))))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr (e ▸ S.legs.Vq.vo))))))
    · exact .inr (.inr (.inr (.inr (.inr (.inl (e ▸ S.legs.Vp.vg))))))
    · exact .inr (.inr (.inr (.inr (.inl (e ▸ S.lT)))))
    · exact .inr (.inr (.inl ⟨e, e ▸ S.ry⟩))
    · exact .inr (.inr (.inr (.inr (.inr (.inl (hp e ▸ S.legs.Vp.vi))))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr (hp e ▸ S.legs.Vq.vi))))))
    · exact .inr (.inr (.inr (.inl ⟨hp e, hp e ▸ S.cy⟩)))
    · exact .inr (.inr (.inr (.inr (.inr (.inr (hp e ▸ S.legs.Vq.vg))))))
    · exact .inr (.inl ⟨hp e, hp e ▸ S.lx⟩)
    · exact .inr (.inr (.inr (.inr (.inl (hp e ▸ S.rT)))))
  have hsx : Γ.g.halfEdgesAt x = {Γ.g.pair l, a} := by
    ext h
    simp only [FGraph.halfEdgesAt, mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
    constructor
    · intro e
      rcases hv h with h1 | h1 | h1 | h1 | h1 | h1 | h1
      · exact .inr h1.1
      · exact .inl h1.1
      · exact absurd (e.symm.trans h1.2) nxy
      · exact absurd (e.symm.trans h1.2) nxy
      · exact absurd (h1.symm.trans e) nTx
      · exact absurd (h1.symm.trans e) npx
      · exact absurd (h1.symm.trans e) nqx
    · rintro (rfl | rfl)
      exacts [S.lx, S.ax]
  have hsy : Γ.g.halfEdgesAt y = {Γ.g.pair c, r} := by
    ext h
    simp only [FGraph.halfEdgesAt, mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
    constructor
    · intro e
      rcases hv h with h1 | h1 | h1 | h1 | h1 | h1 | h1
      · exact absurd (h1.2.symm.trans e) nxy
      · exact absurd (h1.2.symm.trans e) nxy
      · exact .inr h1.1
      · exact .inl h1.1
      · exact absurd (h1.symm.trans e) nTy
      · exact absurd (h1.symm.trans e) npy
      · exact absurd (h1.symm.trans e) nqy
    · rintro (rfl | rfl)
      exacts [S.cy, S.ry]
  have n1 : Γ.g.pair l ≠ a := fun e => by
    have h1 := S.legs.wf.dual l
    rw [e, S.legs.fa, S.fl] at h1; cases h1
  have n2 : Γ.g.pair c ≠ r := fun e => by
    have h1 := S.legs.wf.dual c
    rw [e, S.fr, S.legs.Vq.fo] at h1; cases h1
  have pl : ∀ h j, R.loopCoeff (Γ.g.pair h) j = -R.loopCoeff h j := fun h j =>
    congrFun (R.pair_loop h) j
  constructor <;> funext j
  · have := congrFun (R.cons_loop x) j
    rw [hsx, sum_pair n1] at this
    have h2 : R.loopCoeff (Γ.g.pair l) j + R.loopCoeff a j = 0 := this
    rw [pl] at h2
    omega
  · have := congrFun (R.cons_loop y) j
    rw [hsy, sum_pair n2] at this
    have h2 : R.loopCoeff (Γ.g.pair c) j + R.loopCoeff r j = 0 := this
    rw [pl] at h2
    omega

/-- **[P5.V.d2]** Lines with the same loop coefficients see changes of the loop momenta alike. -/
theorem lineMomentum_eq_of_coeff (R : MomentumRouting Γ) (k : LC) {h h' : Fin Γ.g.nH}
    (hc : R.loopCoeff h = R.loopCoeff h') {L L' : FullLoop Γ}
    (e : lineMomentum R k h' L = lineMomentum R k h' L') :
    lineMomentum R k h L = lineMomentum R k h L' := by
  have e1 := congrArg LC.plus e
  have e2 := congrArg LC.minus e
  have e3 := congrArg LC.perp e
  simp only [lineMomentum, lcAdd] at e1 e2 e3 ⊢
  rw [hc, add_right_cancel e1, add_right_cancel e2, add_right_cancel e3]

/-- **[P5.V.d2]** The common functional sees the loop momenta only through the struck line's momentum. -/
theorem struckPhi_eq_of_line (S : StruckGraph Γ f T p q x y a b c g l r)
    (sx : Γ.side x = true) (sy : Γ.side y = false) (t : Term Γ) (hins : ∀ h, t.ins h = 1)
    (hvs : ∀ v, t.vsub v = MomSub.id Γ) (hb : t.blobMap = none) {L L' : FullLoop Γ}
    (e : lineMomentum t.route t.kin.q a L = lineMomentum t.route t.kin.q a L') (η η' : ℝ)
    (N : Matrix (Fin 4) (Fin 4) ℂ) :
    struckPhi t L η T x y a c l r N = struckPhi t L' η' T x y a c l r N := by
  obtain ⟨c1, c2⟩ := S.leg_coeffs t.route
  have c3 : t.route.loopCoeff r = t.route.loopCoeff a := c2.trans (funext (S.coeffs t.route).2.2.1)
  refine struckPhi_congr (G := Γ.g) (s := Γ.side) (s' := Γ.side) S S rfl sx sy sx sy t t rfl rfl hins hins
    hb hb L L' η η' ?_ ?_ N
  · simp only [Term.vertexMom, hvs, MomSub.id_apply]
    exact lineMomentum_eq_of_coeff _ _ c1 e
  · simp only [Term.vertexMom, hvs, MomSub.id_apply]
    have h1 := lineMomentum_eq_of_coeff t.route t.kin.q c3 e
    exact (lineMomentum_pair_neg _ _ _ _).trans
      ((congrArg lcNeg h1).trans (lineMomentum_pair_neg _ _ _ _).symm)

/-- **[P5.V.d2]** Two light-cone vectors with equal components. -/
theorem lc_ext {u v : LC} (h1 : u.plus = v.plus) (h2 : u.minus = v.minus) (h3 : u.perp = v.perp) :
    u = v := by
  cases u; cases v; simp only at h1 h2 h3; subst h1 h2 h3; rfl

/-- **[P5.V.d2] The pre-integrand on a virtual cut** in the form of `StruckRoute.termEvalAt_eq`, from the insertion
`κ₀ /((s² + iςη)(l² + iςη)) · l̸`. -/
theorem preIntegrand_struck_virtual (S : StruckGraph Γ f T p q x y a b c g l r) (hD : Γ.IsDIS)
    (t : Term Γ) (hpdf : t.kin.pdf = none) (hpp : t.pairProj = []) (hgn : ∀ h, t.gnum h = .feynman)
    (hξ : t.kin.gaugeParam = 1) (hins : ∀ h, t.ins h = 1) (hls : ∀ h, t.lsub h = MomSub.id Γ)
    (hvs : ∀ v, t.vsub v = MomSub.id Γ) (hb : t.blobMap = none) (hlp : t.leadingPower = false)
    (hh : t.hardPlus = none) (sx : Γ.side x = true) (sy : Γ.side y = false)
    {e : Fin Γ.g.nH} {j0 s : Fin Γ.g.loops} (R : StruckRoute t e g j0 s)
    (hea : t.route.loopCoeff e = t.route.loopCoeff a ∧ t.route.qCoeff e = t.route.qCoeff a)
    (ℓ : LoopMomenta Γ) (κ₀ : ℂ) (ς η : ℝ)
    (hI : ∀ L, struckInsertion t L η p q a b c g =
      (κ₀ / (((LC.dot (t.propMom b L) (t.propMom b L) : ℂ) + (ς * η : ℝ) * I) *
          ((LC.dot (t.propMom g L) (t.propMom g L) : ℂ) + (ς * η : ℝ) * I))) •
        DiracModel4.γ (cvec (t.propMom g L)))
    (m : FreeLoop t → ℝ) (kp : ℝ)
    (hkp : kp = (lineMomentum t.route t.kin.q g (assembleMinusD t 0 0 ℓ m)).plus) :
    let L := assembleMinusD t 0 0 ℓ 0
    let P := lineMomentum t.route t.kin.q a L
    let k := lineMomentum t.route t.kin.q g L
    preIntegrand t (assembleMinusD t 0 0 ℓ m) η = κ₀ / (12 ^ 4 * 32 ^ 2) *
      (struckPhi t L 0 T x y a c l r (DiracModel4.γ (cvec ⟨0, k.minus, k.perp⟩)) +
        struckPhi t L 0 T x y a c l r (DiracModel4.γ (cvec ⟨1, 0, 0⟩)) * (kp : ℂ)) /
        ((((2 * kp * k.minus - ‖k.perp‖ ^ 2 : ℝ) : ℂ) + (ς * η : ℝ) * I) *
          (((2 * (‖P.perp‖ ^ 2 / (2 * P.minus) - kp) * (P.minus - k.minus) -
            ‖P.perp - k.perp‖ ^ 2 : ℝ) : ℂ) + (ς * η : ℝ) * I)) := by
  intro L P k
  have hft : t.factorTerm = t := factorTerm_of_exact t hlp
  have hprop : ∀ h L, t.propMom h L = lineMomentum t.route t.kin.q h L := by
    intro h L
    rw [Term.propMom, hls h, MomSub.id_apply]
  have hEa : ∀ L, lineMomentum t.route t.kin.q e L = lineMomentum t.route t.kin.q a L := by
    intro L
    simp only [lineMomentum, hea.1, hea.2]
  set Lm := assembleMinusD t 0 0 ℓ m with hLm
  obtain ⟨m1, m2, m3, m4⟩ := S.momenta t.route t.kin.q Lm
  obtain ⟨g2, g3⟩ := assembleMinusD_indep t ℓ m g
  obtain ⟨a2, a3⟩ := assembleMinusD_indep t ℓ m a
  have a1 : (lineMomentum t.route t.kin.q a Lm).plus = ‖P.perp‖ ^ 2 / (2 * P.minus) := by
    have h := R.onShell hh ℓ m
    rw [hEa, hEa] at h
    exact h
  have a1' : P.plus = ‖P.perp‖ ^ 2 / (2 * P.minus) := by
    have h := R.onShell hh ℓ 0
    rw [hEa] at h
    exact h
  have hPm : lineMomentum t.route t.kin.q a Lm = P := lc_ext (a1.trans a1'.symm) a2 a3
  have hgs : gluonScalar t.factorTerm Lm η (Γ.g.pair g) = gluonScalar t.factorTerm Lm η g := by
    refine gluonScalar_pair S _ Lm η ?_
    rw [hft, hprop, hprop, lineMomentum_pair_neg]
    simp [LC.dot, lcNeg]
  have h1 := preIntegrand_eq_struckPhi S hD t hpdf hpp hgn hξ Lm η hgs
  rw [hft, hI, struckPhi_smul, hprop, hprop,
    struckPhi_eq_of_line S sx sy t hins hvs hb (L' := L) hPm η 0, struckPhi_slash] at h1
  rw [g2, g3, ← hkp] at h1
  have dk : LC.dot (lineMomentum t.route t.kin.q g Lm) (lineMomentum t.route t.kin.q g Lm) =
      2 * kp * k.minus - ‖k.perp‖ ^ 2 := by
    rw [LC.dot, g2, g3, ← hkp, real_inner_self_eq_norm_sq]
    ring
  have ds : LC.dot (lineMomentum t.route t.kin.q b Lm) (lineMomentum t.route t.kin.q b Lm) =
      2 * (‖P.perp‖ ^ 2 / (2 * P.minus) - kp) * (P.minus - k.minus) - ‖P.perp - k.perp‖ ^ 2 := by
    have s1 : (lineMomentum t.route t.kin.q b Lm).plus = ‖P.perp‖ ^ 2 / (2 * P.minus) - kp := by
      rw [← a1, m1, ← hkp]; ring
    have s2 : (lineMomentum t.route t.kin.q b Lm).minus = P.minus - k.minus := by
      rw [← hPm, m2, g2]; ring
    have s3 : (lineMomentum t.route t.kin.q b Lm).perp = P.perp - k.perp := by
      rw [← hPm, m3, g3, add_sub_cancel_right]
    simp only [LC.dot, real_inner_self_eq_norm_sq, s1, s2, s3]
    ring
  rw [dk, ds] at h1
  have hN : ((12 : ℂ) ^ 4 * 32 ^ 2) ≠ 0 := by norm_num
  refine mul_left_cancel₀ hN (h1.trans ?_)
  rw [mul_comm ((((2 * (‖P.perp‖ ^ 2 / (2 * P.minus) - kp) * (P.minus - k.minus) -
            ‖P.perp - k.perp‖ ^ 2 : ℝ) : ℂ) + (ς * η : ℝ) * I))]
  generalize ((((2 * kp * k.minus - ‖k.perp‖ ^ 2 : ℝ) : ℂ) + (ς * η : ℝ) * I) *
          (((2 * (‖P.perp‖ ^ 2 / (2 * P.minus) - kp) * (P.minus - k.minus) -
            ‖P.perp - k.perp‖ ^ 2 : ℝ) : ℂ) + (ς * η : ℝ) * I)) = D
  ring

set_option maxHeartbeats 1600000 in
/-- **[P5.V.d2] The virtual cut with the loop left of the cut, in the evaluator:** the residue term [GE.E27s] as
`i0 → 0⁺`, `0 < l⁻ < P⁻`, any routing with one free loop. The constant is that of `tendsto_termEvalAt_struck_real`. -/
theorem tendsto_termEvalAt_struck_left (S : StruckGraph Γ f T p q x y a b c g l r) (hD : Γ.IsDIS)
    (t : Term Γ) (hpdf : t.kin.pdf = none) (hpp : t.pairProj = []) (hgn : ∀ h, t.gnum h = .feynman)
    (hξ : t.kin.gaugeParam = 1) (hins : ∀ h, t.ins h = 1) (hls : ∀ h, t.lsub h = MomSub.id Γ)
    (hvs : ∀ v, t.vsub v = MomSub.id Γ) (hb : t.blobMap = none) (hlp : t.leadingPower = false)
    (hh : t.hardPlus = none) (ra : t.res a = some .prop) (rb : t.res b = some (.num g))
    (rc : t.res c = some .cut)
    (sx : Γ.side x = true) (sp : Γ.side p = true) (sq : Γ.side q = true) (sy : Γ.side y = false)
    {j0 s : Fin Γ.g.loops} (R : StruckRoute t c g j0 s) (ℓ : LoopMomenta Γ) :
    let L := assembleMinusD t 0 0 ℓ 0
    let P := lineMomentum t.route t.kin.q a L
    let k := lineMomentum t.route t.kin.q g L
    0 < k.minus → k.minus < P.minus → LF.struckRel P.minus k.minus P.perp k.perp ≠ 0 →
    Tendsto (fun η => termEvalAt t ℓ η) (𝓝[>] 0)
      (𝓝 (((2 * Real.pi : ℂ) ^ (4 * Γ.g.loops))⁻¹ * (|(struckMinor t c g j0 s : ℝ)|⁻¹ : ℝ) *
        ((4 * Real.pi) ^ 2 / (12 ^ 4 * 32 ^ 2)) *
        (2 * LF.struckVirtK (struckPhi t L 0 T x y a c l r (DiracModel4.γ (cvec ⟨0, k.minus, k.perp⟩)))
          (struckPhi t L 0 T x y a c l r (DiracModel4.γ (cvec ⟨1, 0, 0⟩)))
          P.minus k.minus P.perp k.perp
          (if 0 < struckSlope t c g j0 s then LF.struckLoopPlus P.minus k.minus P.perp k.perp
            else ‖k.perp‖ ^ 2 / (2 * k.minus))))) := by
  intro L P k h0 h1 hd
  have hac : ∀ L, lineMomentum t.route t.kin.q c L = lineMomentum t.route t.kin.q a L := fun L =>
    (S.momenta t.route t.kin.q L).2.2.2
  have hca : t.route.loopCoeff c = t.route.loopCoeff a ∧ t.route.qCoeff c = t.route.qCoeff a :=
    ⟨funext (S.coeffs t.route).2.2.1, (S.coeffs t.route).2.2.2⟩
  have hI : ∀ η : ℝ, ∀ L, struckInsertion t L η p q a b c g =
      ((2 * I * (4 * Real.pi) ^ 2) /
        (((LC.dot (t.propMom b L) (t.propMom b L) : ℂ) + ((1 : ℝ) * η : ℝ) * I) *
          ((LC.dot (t.propMom g L) (t.propMom g L) : ℂ) + ((1 : ℝ) * η : ℝ) * I))) •
        DiracModel4.γ (cvec (t.propMom g L)) := by
    intro η L
    rw [struckInsertion_left S t L η hins ra rb rc sx sp sq sy]
    congr 3 <;> · push_cast; ring
  have key := R.tendsto_termEvalAt hh ℓ (2 * I * (4 * Real.pi) ^ 2 / (12 ^ 4 * 32 ^ 2))
    (struckPhi t L 0 T x y a c l r (DiracModel4.γ (cvec ⟨0, k.minus, k.perp⟩)))
    (struckPhi t L 0 T x y a c l r (DiracModel4.γ (cvec ⟨1, 0, 0⟩)))
    (ς := 1) (Or.inl rfl) P.minus k.minus P.perp k.perp
    (congrArg LC.minus (hac _)) h0 h1 hd
    (fun η _ m kp hkp => preIntegrand_struck_virtual S hD t hpdf hpp hgn hξ hins hls hvs hb hlp hh sx sy
      R hca ℓ _ _ η (hI η) m kp hkp)
  simp only [one_mul] at key
  convert key using 2
  push_cast
  linear_combination ((2 * Real.pi : ℂ) ^ (4 * Γ.g.loops))⁻¹ *
    ((|(struckMinor t c g j0 s : ℝ)| : ℝ) : ℂ)⁻¹ * (2 * (4 * Real.pi) ^ 2 / (12 ^ 4 * 32 ^ 2)) *
    (LF.struckVirtK (struckPhi t L 0 T x y a c l r (DiracModel4.γ (cvec ⟨0, k.minus, k.perp⟩)))
          (struckPhi t L 0 T x y a c l r (DiracModel4.γ (cvec ⟨1, 0, 0⟩)))
          P.minus k.minus P.perp k.perp
          (if 0 < struckSlope t c g j0 s then LF.struckLoopPlus P.minus k.minus P.perp k.perp
            else ‖k.perp‖ ^ 2 / (2 * k.minus))) * I_sq

set_option maxHeartbeats 1600000 in
/-- **[P5.V.d2] The virtual cut with the loop right of the cut, in the evaluator:** the residue term [GE.E27s] as
`i0 → 0⁺`, `0 < l⁻ < P⁻`, any routing with one free loop. The constant is that of `tendsto_termEvalAt_struck_real`. -/
theorem tendsto_termEvalAt_struck_right (S : StruckGraph Γ f T p q x y a b c g l r) (hD : Γ.IsDIS)
    (t : Term Γ) (hpdf : t.kin.pdf = none) (hpp : t.pairProj = []) (hgn : ∀ h, t.gnum h = .feynman)
    (hξ : t.kin.gaugeParam = 1) (hins : ∀ h, t.ins h = 1) (hls : ∀ h, t.lsub h = MomSub.id Γ)
    (hvs : ∀ v, t.vsub v = MomSub.id Γ) (hb : t.blobMap = none) (hlp : t.leadingPower = false)
    (hh : t.hardPlus = none) (ra : t.res a = some .cut) (rb : t.res b = some (.num g))
    (rc : t.res c = some .prop)
    (sx : Γ.side x = true) (sp : Γ.side p = false) (sq : Γ.side q = false) (sy : Γ.side y = false)
    {j0 s : Fin Γ.g.loops} (R : StruckRoute t a g j0 s) (ℓ : LoopMomenta Γ) :
    let L := assembleMinusD t 0 0 ℓ 0
    let P := lineMomentum t.route t.kin.q a L
    let k := lineMomentum t.route t.kin.q g L
    0 < k.minus → k.minus < P.minus → LF.struckRel P.minus k.minus P.perp k.perp ≠ 0 →
    Tendsto (fun η => termEvalAt t ℓ η) (𝓝[>] 0)
      (𝓝 (((2 * Real.pi : ℂ) ^ (4 * Γ.g.loops))⁻¹ * (|(struckMinor t a g j0 s : ℝ)|⁻¹ : ℝ) *
        ((4 * Real.pi) ^ 2 / (12 ^ 4 * 32 ^ 2)) *
        (2 * LF.struckVirtK (struckPhi t L 0 T x y a c l r (DiracModel4.γ (cvec ⟨0, k.minus, k.perp⟩)))
          (struckPhi t L 0 T x y a c l r (DiracModel4.γ (cvec ⟨1, 0, 0⟩)))
          P.minus k.minus P.perp k.perp
          (if 0 < -struckSlope t a g j0 s then LF.struckLoopPlus P.minus k.minus P.perp k.perp
            else ‖k.perp‖ ^ 2 / (2 * k.minus))))) := by
  intro L P k h0 h1 hd
  have hac : ∀ L, lineMomentum t.route t.kin.q c L = lineMomentum t.route t.kin.q a L := fun L =>
    (S.momenta t.route t.kin.q L).2.2.2
  have hca : t.route.loopCoeff c = t.route.loopCoeff a ∧ t.route.qCoeff c = t.route.qCoeff a :=
    ⟨funext (S.coeffs t.route).2.2.1, (S.coeffs t.route).2.2.2⟩
  have hI : ∀ η : ℝ, ∀ L, struckInsertion t L η p q a b c g =
      ((-(2 * I) * (4 * Real.pi) ^ 2) /
        (((LC.dot (t.propMom b L) (t.propMom b L) : ℂ) + ((-1 : ℝ) * η : ℝ) * I) *
          ((LC.dot (t.propMom g L) (t.propMom g L) : ℂ) + ((-1 : ℝ) * η : ℝ) * I))) •
        DiracModel4.γ (cvec (t.propMom g L)) := by
    intro η L
    rw [struckInsertion_right S t L η hins ra rb rc sx sp sq sy]
    congr 3 <;> · push_cast; ring
  have key := R.tendsto_termEvalAt hh ℓ (-(2 * I) * (4 * Real.pi) ^ 2 / (12 ^ 4 * 32 ^ 2))
    (struckPhi t L 0 T x y a c l r (DiracModel4.γ (cvec ⟨0, k.minus, k.perp⟩)))
    (struckPhi t L 0 T x y a c l r (DiracModel4.γ (cvec ⟨1, 0, 0⟩)))
    (ς := -1) (Or.inr rfl) P.minus k.minus P.perp k.perp
    (rfl) h0 h1 hd
    (fun η _ m kp hkp => preIntegrand_struck_virtual S hD t hpdf hpp hgn hξ hins hls hvs hb hlp hh sx sy
      R ⟨rfl, rfl⟩ ℓ _ _ η (hI η) m kp hkp)
  simp only [neg_one_mul] at key
  convert key using 2
  push_cast
  linear_combination ((2 * Real.pi : ℂ) ^ (4 * Γ.g.loops))⁻¹ *
    ((|(struckMinor t a g j0 s : ℝ)| : ℝ) : ℂ)⁻¹ * (2 * (4 * Real.pi) ^ 2 / (12 ^ 4 * 32 ^ 2)) *
    (LF.struckVirtK (struckPhi t L 0 T x y a c l r (DiracModel4.γ (cvec ⟨0, k.minus, k.perp⟩)))
          (struckPhi t L 0 T x y a c l r (DiracModel4.γ (cvec ⟨1, 0, 0⟩)))
          P.minus k.minus P.perp k.perp
          (if 0 < -struckSlope t a g j0 s then LF.struckLoopPlus P.minus k.minus P.perp k.perp
            else ‖k.perp‖ ^ 2 / (2 * k.minus))) * I_sq

/-! ### [GE.14r] on the virtual cuts -/

/-- **[P5.V.d2]** The residue rules [GE.E27s] of the struck line: `z` the cut line, `w` the uncut on-shell line. -/
def struckRules (z w b g : Fin Γ.g.nH) (h : Fin Γ.g.nH) : Option (LineRes Γ) :=
  if h = z then some .cut else if h = w then some .prop else if h = b then some (.num g) else none

/-- **[P5.V.d2]** The residue rules do not change the routing. -/
theorem StruckRoute.withRes {t : Term Γ} {e : Fin Γ.g.nH} {j0 s : Fin Γ.g.loops}
    (R : StruckRoute t e g j0 s) (ρ : Fin Γ.g.nH → Option (LineRes Γ)) :
    StruckRoute (t.withRes ρ) e g j0 s :=
  ⟨R.two, R.ne, R.reps, R.solve, R.solve_ne, R.minor, R.virt, R.eik⟩

/-- **[P5.V.d2]** The loop quark does not have the cut line's loop coefficients. -/
theorem StruckRoute.loopCoeff_ne {t : Term Γ} {e : Fin Γ.g.nH} {j0 s : Fin Γ.g.loops}
    (R : StruckRoute t e g j0 s) (S : StruckGraph Γ f T p q x y a b c g l r)
    (he : t.route.loopCoeff e = t.route.loopCoeff a) :
    t.route.loopCoeff b ≠ t.route.loopCoeff c := by
  intro hbc
  obtain ⟨h1, -, h3, -⟩ := S.coeffs t.route
  have hg : ∀ j, t.route.loopCoeff g j = 0 := fun j => by
    have e1 := h1 j
    have e2 := h3 j
    have e3 := congrFun hbc j
    omega
  exact R.minor (by rw [hg, hg, mul_zero, mul_zero, sub_zero])

set_option maxHeartbeats 1600000 in
/-- **[P5.V.d2] [GE.14r] on the cut with the loop left:** the kernel times the constant of the real cut, minus half
the ray subtractions of the residue term. -/
theorem struckEval_struck_left (S : StruckGraph Γ f T p q x y a b c g l r) (hD : Γ.IsDIS)
    (t : Term Γ) (hg2 : Γ.g.gPower = 2) (hct : hasCt (Γ := Γ) = false) (hpct : t.pdfCt = none)
    (hpdf : t.kin.pdf = none) (hpp : t.pairProj = []) (hgn : ∀ h, t.gnum h = .feynman)
    (hξ : t.kin.gaugeParam = 1) (hins : ∀ h, t.ins h = 1) (hls : ∀ h, t.lsub h = MomSub.id Γ)
    (hvs : ∀ v, t.vsub v = MomSub.id Γ) (hb : t.blobMap = none) (hlp : t.leadingPower = false)
    (hh : t.hardPlus = none)
    (sx : Γ.side x = true) (sp : Γ.side p = true) (sq : Γ.side q = true) (sy : Γ.side y = false)
    {j0 s : Fin Γ.g.loops} (R : StruckRoute t c g j0 s) (ℓ : LoopMomenta Γ) :
    let L := assembleMinusD t 0 0 ℓ 0
    let P := lineMomentum t.route t.kin.q a L
    let k := lineMomentum t.route t.kin.q g L
    let t' := t.withRes (struckRules c a b g)
    0 < k.minus → k.minus < P.minus → LF.struckRel P.minus k.minus P.perp k.perp ≠ 0 →
    struckEval t ℓ = ((2 * Real.pi : ℂ) ^ (4 * Γ.g.loops))⁻¹ * (|(struckMinor t c g j0 s : ℝ)|⁻¹ : ℝ) *
        ((4 * Real.pi) ^ 2 / (12 ^ 4 * 32 ^ 2)) *
        LF.struckVirtK (struckPhi t L 0 T x y a c l r (DiracModel4.γ (cvec ⟨0, k.minus, k.perp⟩)))
          (struckPhi t L 0 T x y a c l r (DiracModel4.γ (cvec ⟨1, 0, 0⟩)))
          P.minus k.minus P.perp k.perp
          (if 0 < struckSlope t c g j0 s then LF.struckLoopPlus P.minus k.minus P.perp k.perp
            else ‖k.perp‖ ^ 2 / (2 * k.minus)) -
      (1 / 2 : ℂ) * (t.uvSub.map fun u => uvSubtractionRay (uvRayInput t' u.loop ℓ)
        (uvBarInput t' u.loop ℓ) t.kin.μ (ℓ u.loop).2).sum := by
  intro L P k t' h0 h1 hd
  have hn := S.nodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true,
    List.nodup_nil, and_true] at hn
  obtain ⟨-, ⟨npq, npx, -⟩, ⟨nqx, -⟩, -⟩ := hn
  have nab : a ≠ b := fun e => npx (by rw [← S.legs.Vp.vo, ← e, S.ax])
  have nac : a ≠ c := fun e => nqx (by rw [← S.legs.Vq.vo, ← e, S.ax])
  have nbc : b ≠ c := fun e => npq (by rw [← S.legs.Vp.vo, e, S.legs.Vq.vo])
  obtain ⟨-, -, h3, h4⟩ := S.coeffs t.route
  have hse : struckSE t = some t' := struckSE_struck S t hg2 (z := c) (w := a) (.inl ⟨rfl, rfl⟩)
    (by rw [S.isCut_c]; simp [sx, sp, sq, sy]) (by rw [S.isCut_a]; simp [sx, sp, sq, sy])
    (by rw [S.isCut_b]; simp [sp, sq]) h4.symm (funext h3).symm (R.loopCoeff_ne S (funext h3))
  have hlim := (tendsto_termEvalAt_struck_left S hD t' hpdf hpp hgn hξ hins hls hvs hb hlp hh
    (by simp [t', Term.withRes, struckRules, nab, nac, nbc, nab.symm, nac.symm, nbc.symm])
    (by simp [t', Term.withRes, struckRules, nab, nac, nbc, nab.symm, nac.symm, nbc.symm])
    (by simp [t', Term.withRes, struckRules, nab, nac, nbc, nab.symm, nac.symm, nbc.symm])
    sx sp sq sy (R.withRes _) ℓ h0 h1 hd).limUnder_eq
  have hphi : ∀ N, struckPhi t' L 0 T x y a c l r N = struckPhi t L 0 T x y a c l r N := fun N =>
    struckPhi_congr (G := Γ.g) (s := Γ.side) (s' := Γ.side) S S rfl sx sy sx sy t' t rfl rfl hins hins
      hb hb L L 0 0 rfl rfl N
  have hcond : (t.pdfCt.isSome || t.kin.pdf.isSome || hasCt (Γ := Γ) ||
      decide (t.kin.gaugeParam ≠ 1)) = false := by simp [hpct, hpdf, hct, hξ]
  unfold struckEval
  simp only [hse]
  rw [ite_eq_right (by
    intro hc
    simp [hpct, hpdf, hct, hξ] at hc)]
  rw [hlim]
  have e1 : ∀ N, struckPhi t' (assembleMinusD t' 0 0 ℓ 0) 0 T x y a c l r N =
      struckPhi t L 0 T x y a c l r N := hphi
  simp only [e1]
  change (1 / 2 : ℂ) * (_ - _) = _
  rw [mul_sub]
  congr 1
  change (1 / 2 : ℂ) * (((2 * Real.pi : ℂ) ^ (4 * Γ.g.loops))⁻¹ *
    (|(struckMinor t c g j0 s : ℝ)|⁻¹ : ℝ) * ((4 * Real.pi) ^ 2 / (12 ^ 4 * 32 ^ 2)) *
      (2 * LF.struckVirtK (struckPhi t L 0 T x y a c l r (DiracModel4.γ (cvec ⟨0, k.minus, k.perp⟩)))
        (struckPhi t L 0 T x y a c l r (DiracModel4.γ (cvec ⟨1, 0, 0⟩))) P.minus k.minus P.perp k.perp
        (if 0 < struckSlope t c g j0 s then LF.struckLoopPlus P.minus k.minus P.perp k.perp
            else ‖k.perp‖ ^ 2 / (2 * k.minus)))) = _
  ring

set_option maxHeartbeats 1600000 in
/-- **[P5.V.d2] [GE.14r] on the cut with the loop right:** the kernel times the constant of the real cut, minus half
the ray subtractions of the residue term. -/
theorem struckEval_struck_right (S : StruckGraph Γ f T p q x y a b c g l r) (hD : Γ.IsDIS)
    (t : Term Γ) (hg2 : Γ.g.gPower = 2) (hct : hasCt (Γ := Γ) = false) (hpct : t.pdfCt = none)
    (hpdf : t.kin.pdf = none) (hpp : t.pairProj = []) (hgn : ∀ h, t.gnum h = .feynman)
    (hξ : t.kin.gaugeParam = 1) (hins : ∀ h, t.ins h = 1) (hls : ∀ h, t.lsub h = MomSub.id Γ)
    (hvs : ∀ v, t.vsub v = MomSub.id Γ) (hb : t.blobMap = none) (hlp : t.leadingPower = false)
    (hh : t.hardPlus = none)
    (sx : Γ.side x = true) (sp : Γ.side p = false) (sq : Γ.side q = false) (sy : Γ.side y = false)
    {j0 s : Fin Γ.g.loops} (R : StruckRoute t a g j0 s) (ℓ : LoopMomenta Γ) :
    let L := assembleMinusD t 0 0 ℓ 0
    let P := lineMomentum t.route t.kin.q a L
    let k := lineMomentum t.route t.kin.q g L
    let t' := t.withRes (struckRules a c b g)
    0 < k.minus → k.minus < P.minus → LF.struckRel P.minus k.minus P.perp k.perp ≠ 0 →
    struckEval t ℓ = ((2 * Real.pi : ℂ) ^ (4 * Γ.g.loops))⁻¹ * (|(struckMinor t a g j0 s : ℝ)|⁻¹ : ℝ) *
        ((4 * Real.pi) ^ 2 / (12 ^ 4 * 32 ^ 2)) *
        LF.struckVirtK (struckPhi t L 0 T x y a c l r (DiracModel4.γ (cvec ⟨0, k.minus, k.perp⟩)))
          (struckPhi t L 0 T x y a c l r (DiracModel4.γ (cvec ⟨1, 0, 0⟩)))
          P.minus k.minus P.perp k.perp
          (if 0 < -struckSlope t a g j0 s then LF.struckLoopPlus P.minus k.minus P.perp k.perp
            else ‖k.perp‖ ^ 2 / (2 * k.minus)) -
      (1 / 2 : ℂ) * (t.uvSub.map fun u => uvSubtractionRay (uvRayInput t' u.loop ℓ)
        (uvBarInput t' u.loop ℓ) t.kin.μ (ℓ u.loop).2).sum := by
  intro L P k t' h0 h1 hd
  have hn := S.nodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true,
    List.nodup_nil, and_true] at hn
  obtain ⟨-, ⟨npq, npx, -⟩, ⟨nqx, -⟩, -⟩ := hn
  have nab : a ≠ b := fun e => npx (by rw [← S.legs.Vp.vo, ← e, S.ax])
  have nac : a ≠ c := fun e => nqx (by rw [← S.legs.Vq.vo, ← e, S.ax])
  have nbc : b ≠ c := fun e => npq (by rw [← S.legs.Vp.vo, e, S.legs.Vq.vo])
  obtain ⟨-, -, h3, h4⟩ := S.coeffs t.route
  have hse : struckSE t = some t' := struckSE_struck S t hg2 (z := a) (w := c) (.inr ⟨rfl, rfl⟩)
    (by rw [S.isCut_a]; simp [sx, sp, sq, sy]) (by rw [S.isCut_c]; simp [sx, sp, sq, sy])
    (by rw [S.isCut_b]; simp [sp, sq]) h4.symm (funext h3).symm (R.loopCoeff_ne S rfl)
  have hlim := (tendsto_termEvalAt_struck_right S hD t' hpdf hpp hgn hξ hins hls hvs hb hlp hh
    (by simp [t', Term.withRes, struckRules, nab, nac, nbc, nab.symm, nac.symm, nbc.symm])
    (by simp [t', Term.withRes, struckRules, nab, nac, nbc, nab.symm, nac.symm, nbc.symm])
    (by simp [t', Term.withRes, struckRules, nab, nac, nbc, nab.symm, nac.symm, nbc.symm])
    sx sp sq sy (R.withRes _) ℓ h0 h1 hd).limUnder_eq
  have hphi : ∀ N, struckPhi t' L 0 T x y a c l r N = struckPhi t L 0 T x y a c l r N := fun N =>
    struckPhi_congr (G := Γ.g) (s := Γ.side) (s' := Γ.side) S S rfl sx sy sx sy t' t rfl rfl hins hins
      hb hb L L 0 0 rfl rfl N
  have hcond : (t.pdfCt.isSome || t.kin.pdf.isSome || hasCt (Γ := Γ) ||
      decide (t.kin.gaugeParam ≠ 1)) = false := by simp [hpct, hpdf, hct, hξ]
  unfold struckEval
  simp only [hse]
  rw [ite_eq_right (by
    intro hc
    simp [hpct, hpdf, hct, hξ] at hc)]
  rw [hlim]
  have e1 : ∀ N, struckPhi t' (assembleMinusD t' 0 0 ℓ 0) 0 T x y a c l r N =
      struckPhi t L 0 T x y a c l r N := hphi
  simp only [e1]
  change (1 / 2 : ℂ) * (_ - _) = _
  rw [mul_sub]
  congr 1
  change (1 / 2 : ℂ) * (((2 * Real.pi : ℂ) ^ (4 * Γ.g.loops))⁻¹ *
    (|(struckMinor t a g j0 s : ℝ)|⁻¹ : ℝ) * ((4 * Real.pi) ^ 2 / (12 ^ 4 * 32 ^ 2)) *
      (2 * LF.struckVirtK (struckPhi t L 0 T x y a c l r (DiracModel4.γ (cvec ⟨0, k.minus, k.perp⟩)))
        (struckPhi t L 0 T x y a c l r (DiracModel4.γ (cvec ⟨1, 0, 0⟩))) P.minus k.minus P.perp k.perp
        (if 0 < -struckSlope t a g j0 s then LF.struckLoopPlus P.minus k.minus P.perp k.perp
            else ‖k.perp‖ ^ 2 / (2 * k.minus)))) = _
  ring

end GE

end DISFact
