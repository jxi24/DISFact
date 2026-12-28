import DISFact.Ward.Eikonal

/-!
# Chapter 6 — Ward identity: many gluons on one line (P1b) and the graphical identity (P1)

**P1b** iterates the one-gluon identity along a single fermion line with `n` longitudinal gluon
insertions. In the abelian (color-stripped) form, summing over the orderings of the insertions
telescopes. The two-gluon case is stated here; the `n`-gluon statement (by induction, with
color matrices) is added with the second wave.

**P1 (graph level) — STATEMENT TODO.** The graphical Ward identity — summed over attachments, the
`A⁺` gluons leaving `A` and attaching to `H` equal attachments to an eikonal (Wilson) line, with
ghost terms handled explicitly — is a statement about the Feynman-rule integrands [G.35] and the
approximator [RG.11]. Both are defined now; the general statement is not written yet (#56). The
one-gluon case that [P4] needs at `k = 1` is proved in `Assembly/OrderOneWardMatch.lean`.
-/

namespace DISFact.DiracTraceRules

variable {d : ℂ} {V : Type*} [AddCommGroup V] [Module ℂ V] {A : Type*} [Ring A] [Algebra ℂ A]
  (D : DiracTraceRules d V A)

/-- **[P1b] Two longitudinal gluons on an on-shell line, abelian form.** With
`N₁₂ = (p̸+k̸₁+k̸₂) k̸₂ (p̸+k̸₁) k̸₁ p̸` (insert `k₁` first) and `N₂₁` (insert `k₂` first), for
`p² = 0`:
`(p+k₂)² N₁₂ + (p+k₁)² N₂₁ = (p+k₁)² (p+k₂)² (p+k₁+k₂)² p̸`,
i.e. `N₁₂/((p+k₁)²(p+k₁+k₂)²) + N₂₁/((p+k₂)²(p+k₁+k₂)²) = p̸`: the sum over insertion orders
collapses (denominator-cleared form, no conditions on `k₁, k₂`).

**All-orders:** abelian, two gluons; the n-gluon and non-abelian K-gluon route (B5, Q18) is open
(#56). -/
theorem ward_two_gluons_onShell (p k₁ k₂ : V) (hp : D.g p p = 0) :
    D.g (p + k₂) (p + k₂) •
        (D.γ (p + k₁ + k₂) * D.γ k₂ * D.γ (p + k₁) * D.γ k₁ * D.γ p) +
      D.g (p + k₁) (p + k₁) •
        (D.γ (p + k₁ + k₂) * D.γ k₁ * D.γ (p + k₂) * D.γ k₂ * D.γ p) =
      (D.g (p + k₁) (p + k₁) * D.g (p + k₂) (p + k₂) * D.g (p + k₁ + k₂) (p + k₁ + k₂)) •
        D.γ p := by
  have h1 : D.γ (p + k₁ + k₂) * D.γ k₂ * D.γ (p + k₁) * D.γ k₁ * D.γ p =
      D.g (p + k₁) (p + k₁) • (D.γ (p + k₁ + k₂) * D.γ k₂ * D.γ p) := by
    rw [mul_assoc _ (D.γ (p + k₁)), mul_assoc _ (D.γ (p + k₁) * D.γ k₁),
      D.ward_one_gluon_onShell p k₁ hp, mul_smul_comm]
  have h2 : D.γ (p + k₁ + k₂) * D.γ k₁ * D.γ (p + k₂) * D.γ k₂ * D.γ p =
      D.g (p + k₂) (p + k₂) • (D.γ (p + k₁ + k₂) * D.γ k₁ * D.γ p) := by
    rw [mul_assoc _ (D.γ (p + k₂)), mul_assoc _ (D.γ (p + k₂) * D.γ k₂),
      D.ward_one_gluon_onShell p k₂ hp, mul_smul_comm]
  have h3 : D.γ (p + k₁ + k₂) * D.γ k₂ * D.γ p + D.γ (p + k₁ + k₂) * D.γ k₁ * D.γ p =
      D.g (p + k₁ + k₂) (p + k₁ + k₂) • D.γ p := by
    have := D.ward_one_gluon_onShell p (k₁ + k₂) hp
    rw [show D.γ (k₁ + k₂) = D.γ k₁ + D.γ k₂ from map_add _ _ _, ← add_assoc] at this
    rw [← this]; noncomm_ring
  rw [h1, h2, smul_smul, smul_smul, mul_comm (D.g (p + k₂) (p + k₂)), ← smul_add, h3, smul_smul]

end DISFact.DiracTraceRules
