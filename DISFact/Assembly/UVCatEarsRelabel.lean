import DISFact.Assembly.CtHandbagRelabelRouting

/-!
# [R.15a.3.E.h2o] Cat's-ears relabel invariance: multi-loop change of loop variables (S3)

Step S3 of the E.h2 h2n plan (`NOTES/blockers/B67.md`, "E.h2 after #194"): the handbag relabel
invariance of the dim-reg value (`evalD_disExpr_relabel_of_handbag`) uses the one-loop change of
variables [R.15a.3.p2i.h23]; the cat's-ears graphs have several loops. Here:
* the light-front line momentum is affine in all loop variables ([R.15a.3.E.h2o1]);
* a measure-preserving change of loop variables that matches the light-front momenta of a family
  of lines preserves the integral of integrands that agree at matching momenta ([R.15a.3.E.h2o2]).
* a matrix map `ℓ ↦ (j ↦ ∑ i, A j i • ℓ i)` plus a shift preserves volume when `|det A| = 1`
  ([R.15a.3.E.h2o3]–[R.15a.3.E.h2o5]);
* two routings whose coefficient matrices on a family of lines (one per loop) are unimodular give
  equal integrals of integrands that agree at matching momenta of those lines ([R.15a.3.E.h2o7]).
-/

namespace DISFact.GE

open MeasureTheory

variable {nf : ℕ} {Γ : CutGraph nf}

/-- **[R.15a.3.E.h2o1] The light-front line momentum is affine in the loop variables** (any number
of loops; [R.15a.3.p2j.h67] is the one-loop case). -/
theorem lfMom_eq_sum (R : MomentumRouting Γ) (q : LC) (h : Fin Γ.g.nH) (ℓ : LoopMomenta Γ) :
    lfMom R q h ℓ =
      ∑ j, (R.loopCoeff h j : ℝ) • ℓ j + (R.qCoeff h : ℝ) • (q.plus, q.perp) := by
  refine Prod.ext ?_ ?_ <;>
    simp [lfMom, lineMomentum, lcAdd, zlin, lcZsmul, fullOf, smul_eq_mul, Prod.fst_sum,
      Prod.snd_sum]

/-- **[R.15a.3.E.h2o2] Change of loop variables matching cut momenta** (multi-loop form of
[R.15a.3.p2i.h23]): a measure-preserving equivalence `T` of the loop spaces under which the
light-front momenta of the lines `c i` (routing `R`) and `c' i` (routing `R'`) agree preserves the
integral of integrands that agree whenever those momenta agree. -/
theorem integral_eq_of_lfMom_eq_equiv {Γ' : CutGraph nf} (R : MomentumRouting Γ)
    (R' : MomentumRouting Γ') (q : LC) {ι : Type*} (c : ι → Fin Γ.g.nH) (c' : ι → Fin Γ'.g.nH)
    (T : LoopMomenta Γ ≃ᵐ LoopMomenta Γ') (hT : MeasurePreserving T volume volume)
    (hmatch : ∀ ℓ i, lfMom R q (c i) ℓ = lfMom R' q (c' i) (T ℓ))
    (F : LoopMomenta Γ → ℂ) (F' : LoopMomenta Γ' → ℂ)
    (hF : ∀ ℓ ℓ', (∀ i, lfMom R q (c i) ℓ = lfMom R' q (c' i) ℓ') → F ℓ = F' ℓ') :
    ∫ ℓ, F ℓ = ∫ ℓ', F' ℓ' := by
  rw [← hT.integral_comp' F']
  exact integral_congr_ae (ae_of_all _ fun ℓ => hF ℓ _ (hmatch ℓ))

section MatMap

variable {ι : Type*} [Fintype ι] {M : Type*} [NormedAddCommGroup M] [NormedSpace ℝ M]

/-- **[R.15a.3.E.h2o3] Matrix map on a product of copies of a vector space**:
`ℓ ↦ (j ↦ ∑ i, A j i • ℓ i)`. -/
noncomputable def matMap (A : Matrix ι ι ℝ) : (ι → M) →ₗ[ℝ] (ι → M) where
  toFun ℓ j := ∑ i, A j i • ℓ i
  map_add' ℓ ℓ' := by ext j; simp [smul_add, Finset.sum_add_distrib]
  map_smul' c ℓ := by ext j; simp [Finset.smul_sum, smul_comm c]

/-- **[R.15a.3.E.h2o3]** Unfolding of [matMap]. -/
theorem matMap_apply (A : Matrix ι ι ℝ) (ℓ : ι → M) (j : ι) :
    matMap A ℓ j = ∑ i, A j i • ℓ i := rfl

/-- **[R.15a.3.E.h2o3]** [matMap] is multiplicative. -/
theorem matMap_mul (A B : Matrix ι ι ℝ) (ℓ : ι → M) :
    matMap A (matMap B ℓ) = matMap (A * B) ℓ := by
  ext j
  simp only [matMap_apply, Finset.smul_sum, smul_smul, Matrix.mul_apply, Finset.sum_smul]
  exact Finset.sum_comm

/-- **[R.15a.3.E.h2o3]** [matMap] of the identity matrix. -/
theorem matMap_one [DecidableEq ι] (ℓ : ι → M) : matMap (1 : Matrix ι ι ℝ) ℓ = ℓ := by
  ext j
  simp [matMap_apply, Matrix.one_apply, ite_smul]

/-- **[R.15a.3.E.h2o4] Determinant of [matMap]**: `det (A ⊗ id_M) = (det A) ^ dim M`. -/
theorem det_matMap [DecidableEq ι] [FiniteDimensional ℝ M] (A : Matrix ι ι ℝ) :
    LinearMap.det (matMap (M := M) A) = A.det ^ Module.finrank ℝ M := by
  classical
  let b := Module.finBasis ℝ M
  let d := Module.finrank ℝ M
  let e₁ : (ι → M) ≃ₗ[ℝ] (ι → Fin d → ℝ) := LinearEquiv.piCongrRight fun _ => b.equivFun
  let e₂ : (ι → Fin d → ℝ) ≃ₗ[ℝ] (Fin d → ι → ℝ) :=
    { toFun := fun f k j => f j k, invFun := fun g j k => g k j, map_add' := fun _ _ => rfl,
      map_smul' := fun _ _ => rfl, left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  let e := e₁.trans e₂
  have hconj : (e : (ι → M) →ₗ[ℝ] _) ∘ₗ matMap A ∘ₗ (e.symm : _ →ₗ[ℝ] (ι → M)) =
      LinearMap.pi (fun k : Fin d => (Matrix.toLin' A).comp (LinearMap.proj k)) := by
    ext g k j
    simp [e, e₁, e₂, matMap, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, map_smul,
      Pi.single_apply, Finsupp.single_apply, ite_apply, Finset.sum_ite_eq, eq_comm]
  rw [← LinearMap.det_conj (matMap A) e, hconj, LinearMap.det_pi]
  simp [LinearMap.det_toLin', d]

/-- **[R.15a.3.E.h2o5] Unimodular affine maps preserve volume** (step S3(a) of B67): for
`|det A| = 1`, `ℓ ↦ A·ℓ + w` on `ι → M` is measure preserving. -/
theorem measurePreserving_matMap_add [DecidableEq ι] [FiniteDimensional ℝ M] [MeasureSpace M]
    [BorelSpace M]
    [(volume : Measure M).IsAddHaarMeasure] (A : Matrix ι ι ℝ) (hA : |A.det| = 1) (w : ι → M) :
    MeasurePreserving (fun ℓ : ι → M => matMap A ℓ + w) volume volume := by
  have hdet : |LinearMap.det (matMap (M := M) A)| = 1 := by
    rw [det_matMap, abs_pow, hA, one_pow]
  have hlin : MeasurePreserving (matMap (M := M) A) volume volume := by
    refine ⟨(LinearMap.continuous_of_finiteDimensional (matMap (M := M) A)).measurable, ?_⟩
    rw [Measure.map_linearMap_addHaar_eq_smul_addHaar _ (by intro h; simp [h] at hdet),
      abs_inv, hdet, inv_one, ENNReal.ofReal_one, one_smul]
  exact (measurePreserving_add_right volume w).comp hlin

/-- **[R.15a.3.E.h2o6] The affine map `ℓ ↦ A·ℓ + w` as a measurable equivalence** (`B * A = 1`). -/
noncomputable def matMapAddEquiv [DecidableEq ι] [FiniteDimensional ℝ M] [MeasurableSpace M]
    [BorelSpace M] (A B : Matrix ι ι ℝ)
    (hBA : B * A = 1) (hAB : A * B = 1) (w : ι → M) : (ι → M) ≃ᵐ (ι → M) where
  toFun ℓ := matMap A ℓ + w
  invFun ℓ := matMap B (ℓ - w)
  left_inv ℓ := by simp [matMap_mul, hBA, matMap_one]
  right_inv ℓ := by simp [matMap_mul, hAB, matMap_one]
  measurable_toFun :=
    ((LinearMap.continuous_of_finiteDimensional (matMap (M := M) A)).add
      continuous_const).measurable
  measurable_invFun :=
    ((LinearMap.continuous_of_finiteDimensional (matMap (M := M) B)).comp
      (continuous_id.sub continuous_const)).measurable

end MatMap

/-- **[R.15a.3.E.h2o7] Change of loop variables between two routings, unimodular case** (S3(b)
of B67): if for lines `c i`, `c' i` (one per loop) the loop-coefficient matrices of `R` and `R'`
have determinant `±1`, integrands that agree whenever the light-front momenta of `c i` (routing
`R`) and `c' i` (routing `R'`) agree have equal integrals. -/
theorem integral_eq_of_lfMom_eq_unimodular (R R' : MomentumRouting Γ) (q : LC)
    (c c' : Fin Γ.g.loops → Fin Γ.g.nH)
    (hC : |(Matrix.of fun i j => (R.loopCoeff (c i) j : ℝ)).det| = 1)
    (hC' : |(Matrix.of fun i j => (R'.loopCoeff (c' i) j : ℝ)).det| = 1)
    (F F' : LoopMomenta Γ → ℂ)
    (hF : ∀ ℓ ℓ', (∀ i, lfMom R q (c i) ℓ = lfMom R' q (c' i) ℓ') → F ℓ = F' ℓ') :
    ∫ ℓ, F ℓ = ∫ ℓ', F' ℓ' := by
  set C : Matrix (Fin Γ.g.loops) (Fin Γ.g.loops) ℝ := Matrix.of fun i j => (R.loopCoeff (c i) j : ℝ)
  set C' : Matrix (Fin Γ.g.loops) (Fin Γ.g.loops) ℝ :=
    Matrix.of fun i j => (R'.loopCoeff (c' i) j : ℝ)
  have hu : IsUnit C.det := isUnit_iff_ne_zero.2 fun h => by simp [h] at hC
  have hu' : IsUnit C'.det := isUnit_iff_ne_zero.2 fun h => by simp [h] at hC'
  let qv : LF.Momentum := (q.plus, q.perp)
  let w : LoopMomenta Γ := matMap C'⁻¹ fun i => ((R.qCoeff (c i) : ℝ) - R'.qCoeff (c' i)) • qv
  have hlf : ∀ (R : MomentumRouting Γ) (c : Fin Γ.g.loops → Fin Γ.g.nH) ℓ,
      (fun i => lfMom R q (c i) ℓ) =
        matMap (Matrix.of fun i j => (R.loopCoeff (c i) j : ℝ)) ℓ +
          fun i => (R.qCoeff (c i) : ℝ) • qv := by
    intro R c ℓ
    ext1 i
    rw [lfMom_eq_sum]
    rfl
  let T := matMapAddEquiv (M := LF.Momentum) (C'⁻¹ * C) (C⁻¹ * C')
    (by rw [Matrix.mul_assoc, ← Matrix.mul_assoc C', Matrix.mul_nonsing_inv _ hu',
      Matrix.one_mul, Matrix.nonsing_inv_mul _ hu])
    (by rw [Matrix.mul_assoc, ← Matrix.mul_assoc C, Matrix.mul_nonsing_inv _ hu,
      Matrix.one_mul, Matrix.nonsing_inv_mul _ hu']) w
  have hdet : |(C'⁻¹ * C).det| = 1 := by
    rw [Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv', abs_mul, abs_inv, hC, hC',
      inv_one, one_mul]
  have : (volume : Measure LF.Momentum).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  have hT : MeasurePreserving T volume volume := measurePreserving_matMap_add _ hdet w
  refine integral_eq_of_lfMom_eq_equiv R R' q c c' T hT (fun ℓ i => ?_) F F' hF
  have h1 := congrFun (hlf R c ℓ) i
  have h2 := congrFun (hlf R' c' (T ℓ)) i
  rw [h1, h2]
  change _ = matMap C' (matMap (C'⁻¹ * C) ℓ + w) i + _
  rw [map_add, matMap_mul, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hu', Matrix.one_mul]
  simp only [w, matMap_mul, Matrix.mul_nonsing_inv _ hu', matMap_one, Pi.add_apply, sub_smul]
  abel

end DISFact.GE
