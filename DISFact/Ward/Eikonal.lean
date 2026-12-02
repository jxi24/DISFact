import DISFact.Foundations.Dirac

/-!
# Chapter 6 — Ward identity: the one-gluon eikonal identity (P1a)

The starting point of the graphical Ward identity: `k̸ = (p̸ + k̸) − p̸`, and its propagator form
`(p̸ + k̸) k̸ p̸ = (p+k)² p̸ − p² (p̸ + k̸)`, i.e. after dividing by `(p+k)² p²`,
`S(p+k) k̸ S(p) = S(p) − S(p+k)` with `S(p) = p̸/p²` (factors of `i` per the Feynman-rule
convention, `NOTES/questions.md` Q4).
-/

namespace DISFact.DiracTraceRules

variable {d : ℂ} {V : Type*} [AddCommGroup V] [Module ℂ V] {A : Type*} [Ring A] [Algebra ℂ A]
  (D : DiracTraceRules d V A)

/-- **[P1a.1]** `k̸ = (p̸ + k̸) − p̸`. -/
theorem slash_eq_sub (p k : V) : D.γ k = D.γ (p + k) - D.γ p := by
  rw [map_add]; abel

/-- **[P1a] One-gluon eikonal (Ward) identity, propagator form:**
`(p̸ + k̸) k̸ p̸ = (p+k)² p̸ − p² (p̸ + k̸)`. -/
theorem ward_one_gluon (p k : V) :
    D.γ (p + k) * D.γ k * D.γ p =
      D.g (p + k) (p + k) • D.γ p - D.g p p • D.γ (p + k) := by
  rw [D.slash_eq_sub p k, mul_sub, sub_mul, D.slash_mul_self, mul_assoc (D.γ (p + k)) (D.γ p),
    D.slash_mul_self, ← Algebra.smul_def, ← Algebra.commutes, ← Algebra.smul_def]

/-- **[P1a.2] Eikonal limit on an on-shell line:** for `p² = 0`, the longitudinal
insertion `(p̸ + k̸) k̸ p̸` reduces to `(p+k)² p̸`, the numerator of the eikonal factor. -/
theorem ward_one_gluon_onShell (p k : V) (hp : D.g p p = 0) :
    D.γ (p + k) * D.γ k * D.γ p = D.g (p + k) (p + k) • D.γ p := by
  rw [D.ward_one_gluon, hp, zero_smul, sub_zero]

end DISFact.DiracTraceRules
