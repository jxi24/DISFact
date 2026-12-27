import DISFact.Renorm.CouplingExpansion
import DISFact.Renorm.CouplingFlavor
import DISFact.Renorm.CouplingMatching

namespace DISFact.CouplingExpansion

open Polynomial

/-- **[H2.d5]** Raising a normalized factor to the j-th power multiplies
its first correction by j. -/
theorem linear_coeff_pow (Z : ℂ[X]) (hZ : Z.coeff 0 = 1) (j : ℕ) :
    (Z ^ j).coeff 1 = j * Z.coeff 1 := by
  have hc (n : ℕ) : (Z ^ n).coeff 0 = 1 := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, mul_coeff_zero, ih, hZ, one_mul]
  induction j with
  | zero => rw [pow_zero, Polynomial.coeff_one]; norm_num
  | succ j ih =>
    rw [pow_succ, mul_coeff_one, hc, ih, hZ, Nat.cast_succ]
    ring

/-- **[H2.d5]** For each flavor satisfying the squared QQG vertex identity,
the first off-diagonal coefficient of every power has the same scale dependence.
The inputs are normalized Z factors, before choosing raw counterterm signs. -/
theorem matchedCoeff_next_QQG {nf : ℕ} (V Q : Fin nf → ℂ[X]) (D Z : ℂ[X])
    (hV : ∀ f, (V f).coeff 0 = 1) (hQ : ∀ f, (Q f).coeff 0 = 1)
    (hD : D.coeff 0 = 1) (hZ : Z.coeff 0 = 1)
    (h : ∀ f, (Z * Q f ^ 2 * D).coeff 1 = (V f ^ 2).coeff 1)
    (f : Fin nf) (r : ℂ) (j : ℕ) :
    matchedCoeff Z r j 1 =
      j * firstZaQQG (fun g => (V g).coeff 1) (fun g => (Q g).coeff 1)
        (D.coeff 1) f * r ^ j * (1 - r) := by
  rw [matchedCoeff_next Z r hZ, linear_coeff_pow Z hZ,
    first_Za (V f) (Q f) D Z (hV f) (hQ f) hD hZ (h f)]
  rfl

/-- **[H2.d5]** A single normalized coupling factor satisfying the vertex
equations forces the relevant flavor independence, even if the vertex and
quark field coefficients individually depend on flavor. -/
theorem universal_difference_of_QQG {nf : ℕ} (V Q : Fin nf → ℂ[X]) (D Z : ℂ[X])
    (hV : ∀ f, (V f).coeff 0 = 1) (hQ : ∀ f, (Q f).coeff 0 = 1)
    (hD : D.coeff 0 = 1) (hZ : Z.coeff 0 = 1)
    (h : ∀ f, (Z * Q f ^ 2 * D).coeff 1 = (V f ^ 2).coeff 1)
    (f g : Fin nf) :
    (V f).coeff 1 - (Q f).coeff 1 = (V g).coeff 1 - (Q g).coeff 1 := by
  apply (firstZaQQG_eq_iff (fun a => (V a).coeff 1)
    (fun a => (Q a).coeff 1) (D.coeff 1) f g).mp
  exact (first_Za (V f) (Q f) D Z (hV f) (hQ f) hD hZ (h f)).symm.trans
    (first_Za (V g) (Q g) D Z (hV g) (hQ g) hD hZ (h g))

end DISFact.CouplingExpansion
