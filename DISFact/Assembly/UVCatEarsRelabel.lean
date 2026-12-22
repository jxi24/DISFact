import DISFact.Assembly.CtHandbagRelabelRouting

/-!
# [R.15a.3.E.h2o] Cat's-ears relabel invariance: multi-loop change of loop variables (S3)

Step S3 of the E.h2 h2n plan (`NOTES/blockers/B67.md`, "E.h2 after #194"): the handbag relabel
invariance of the dim-reg value (`evalD_disExpr_relabel_of_handbag`) uses the one-loop change of
variables [R.15a.3.p2i.h23]; the cat's-ears graphs have several loops. Here:
* the light-front line momentum is affine in all loop variables ([R.15a.3.E.h2o1]);
* a measure-preserving change of loop variables that matches the light-front momenta of a family
  of lines preserves the integral of integrands that agree at matching momenta ([R.15a.3.E.h2o2]).
Open (B67): the measure-preserving affine map for a unimodular integer loop-coefficient matrix.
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

end DISFact.GE
