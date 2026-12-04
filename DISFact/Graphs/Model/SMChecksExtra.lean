import DISFact.Graphs.Model.SMChecks
import DISFact.Foundations.ColorQuartic

/-!
# Chapter 3 — Colour invariance of the four-gluon vertex (Agent N, follow-up to PR #15)

[N.K12]: the generated four-gluon vertex `gggg` (UFO `V_37`) is an invariant tensor under global
SU(3), all four gluon labels in the adjoint, completing [N.K11] (`qqg`, `ggg`, `ghost`).
-/

namespace DISFact

namespace Model.SM

open scoped Matrix

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- **[N.K12.aux]** The colour structure `C(a, b, c, d) = Σ_e f^{abe} f^{cde}` of SU(3). -/
noncomputable def quartic (a b c d : Adj) : ℂ :=
  ∑ e, SU3.su3.structConst a b e * SU3.su3.structConst c d e

/-- **[N.K12.aux]** Invariance of `C(a, b, c, d)` ([F2.18]). -/
theorem quartic_inv {U : Matrix (Fin 3) (Fin 3) ℂ} (hU : U * Uᴴ = 1) (a' b' c' d' : Adj) :
    ∑ a, ∑ b, ∑ c, ∑ d, SU3.su3.adj U a a' * SU3.su3.adj U b b' * SU3.su3.adj U c c' *
      SU3.su3.adj U d d' * quartic a b c d = quartic a' b' c' d' :=
  SU3.su3.quartic_invariant (by norm_num) hU a' b' c' d'

/-- **[N.K12.aux]** Invariance of `C(a, c, b, d)`. -/
theorem quartic_inv_acbd {U : Matrix (Fin 3) (Fin 3) ℂ} (hU : U * Uᴴ = 1) (a' b' c' d' : Adj) :
    ∑ a, ∑ b, ∑ c, ∑ d, SU3.su3.adj U a a' * SU3.su3.adj U b b' * SU3.su3.adj U c c' *
      SU3.su3.adj U d d' * quartic a c b d = quartic a' c' b' d' := by
  rw [← quartic_inv hU a' c' b' d']
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun d _ => by ring

/-- **[N.K12.aux]** Invariance of `C(a, d, b, c)`. -/
theorem quartic_inv_adbc {U : Matrix (Fin 3) (Fin 3) ℂ} (hU : U * Uᴴ = 1) (a' b' c' d' : Adj) :
    ∑ a, ∑ b, ∑ c, ∑ d, SU3.su3.adj U a a' * SU3.su3.adj U b b' * SU3.su3.adj U c c' *
      SU3.su3.adj U d d' * quartic a d b c = quartic a' d' b' c' := by
  rw [← quartic_inv hU a' d' b' c']
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [SUNGenerators.sum3_rot]
  exact Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun c _ => by ring

/-- **[N.K12] Colour invariance of the four-gluon vertex**: for unitary `U`, all four gluon labels
in the adjoint. -/
theorem gggg_invariant {U : Matrix (Fin 3) (Fin 3) ℂ} (hU : U * Uᴴ = 1)
    (g : LinearMap.BilinForm ℂ V) (G ee : ℝ) (a' b' c' d' : Adj) (x p : Fin 4 → V) :
    ∑ a, ∑ b, ∑ c, ∑ d, SU3.su3.adj U a a' * SU3.su3.adj U b b' * SU3.su3.adj U c c' *
      SU3.su3.adj U d d' * gggg g G ee ![a, b, c, d] x p = gggg g G ee ![a', b', c', d'] x p := by
  set L1 := g (x 0) (x 3) * g (x 1) (x 2) - g (x 0) (x 2) * g (x 1) (x 3)
  set L2 := g (x 0) (x 3) * g (x 1) (x 2) - g (x 0) (x 1) * g (x 2) (x 3)
  set L3 := g (x 0) (x 2) * g (x 1) (x 3) - g (x 0) (x 1) * g (x 2) (x 3)
  have hv : ∀ a b c d : Adj, gggg g G ee ![a, b, c, d] x p =
      Complex.I * (G : ℂ) ^ 2 * (quartic a b c d * L1 + quartic a c b d * L2 +
        quartic a d b c * L3) := by
    intro a b c d
    rw [gggg_eq]
    simp [quartic, L1, L2, L3]
  simp only [hv]
  rw [← quartic_inv hU, ← quartic_inv_acbd hU, ← quartic_inv_adbc hU]
  simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => by ring

end Model.SM

end DISFact
