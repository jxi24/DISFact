import DISFact.Renorm.Hypotheses

/-!
# Chapter 4 — Certificate of the H2 pure-pole defect (B9)

`MSbarScheme.Valid.ct_msbar` and `Z_msbar` (H2) ask that `ct ε / S_ε ^ j` be a pure pole **for
every** `ε`. In Mathlib `Γ` is `0` at its poles, so `S_ε = (4π)^ε / Γ(1 − ε)` vanishes at
`ε = 1, 2, 3, …` ([H2.v1], [H2.v2]). For `j ≥ 1` the quotient is then `0` at infinitely many
points `ε = n`, so the pure pole (a polynomial in `1/ε`) vanishes at the infinitely many points
`1/n`, hence identically, and the numerator vanishes wherever `S_ε ≠ 0` ([H2.v3]). Under the
current H2 every counterterm of order `≥ 1` and every `Z^{(j ≥ 1)}` is `0` off the positive
integers ([H2.v4], [H2.v5]).

The proposed fix (`NOTES/blockers.md` B9, awaiting approval) is the multiplicative form
`∃ c, IsPurePole c ∧ ∀ ε, f ε = S_ε ^ j * c ε` ([H2.v6]). It admits the nonzero one-loop
counterterm `S_ε / ε` ([H2.v7], [H2.v8]), which the current form rejects ([H2.v9]).

Nothing here changes H2; this file only certifies the defect.
-/

namespace DISFact

open Complex

/-- **[H2.v1] Zeros of the MS-bar factor:** `S_ε = 0` exactly at `ε = 1, 2, 3, …` (because
Mathlib sets `Γ(−m) = 0`). -/
theorem msbarFactor_eq_zero_iff (ε : ℂ) : msbarFactor ε = 0 ↔ ∃ n : ℕ, ε = n + 1 := by
  have h4π : (4 * Real.pi : ℂ) ≠ 0 := by
    have : (4 * Real.pi : ℝ) ≠ 0 := by positivity
    exact_mod_cast this
  rw [msbarFactor, div_eq_zero_iff, cpow_eq_zero_iff, Complex.Gamma_eq_zero_iff]
  simp only [h4π, false_and, false_or]
  constructor
  · rintro ⟨m, hm⟩
    exact ⟨m, by linear_combination -hm⟩
  · rintro ⟨n, rfl⟩
    exact ⟨n, by ring⟩

/-- **[H2.v2]** `S_n = 0` for every natural number `n ≥ 1`. -/
theorem msbarFactor_natCast {n : ℕ} (hn : 1 ≤ n) : msbarFactor n = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact (msbarFactor_eq_zero_iff _).2 ⟨m, by push_cast; ring⟩

/-- **[H2.v3] The pure-pole-quotient form forces the numerator to vanish.** If
`ε ↦ f ε / S_ε ^ j` is a pure pole (for all `ε`, as in H2) with `j ≥ 1`, then `f ε = 0` wherever
`S_ε ≠ 0`, i.e. for every `ε ∉ {1, 2, 3, …}`. -/
theorem eq_zero_of_isPurePole_div_msbarFactor_pow {f : ℂ → ℂ} {j : ℕ} (hj : 1 ≤ j)
    (h : IsPurePole fun ε => f ε / msbarFactor ε ^ j) {ε : ℂ} (hε : msbarFactor ε ≠ 0) :
    f ε = 0 := by
  obtain ⟨P, -, hP⟩ := h.exists_poly
  have hroot : ∀ n : ℕ, P.IsRoot ((n + 1 : ℕ) : ℂ)⁻¹ := by
    intro n
    have := hP ((n + 1 : ℕ) : ℂ)
    rw [msbarFactor_natCast (Nat.le_add_left 1 n), zero_pow (by omega), div_zero] at this
    exact this.symm
  have hP0 : P = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ => ((n + 1 : ℕ) : ℂ)⁻¹)
      (fun a b hab => ?_) hroot
    simpa using hab
  have := hP ε
  rw [hP0, Polynomial.eval_zero, div_eq_zero_iff] at this
  exact this.resolve_right (pow_ne_zero _ hε)

/-- **[H2.v4] Under the current H2, every counterterm of order `≥ 1` vanishes** at every
`ε ∉ {1, 2, 3, …}` (defect B9). -/
theorem MSbarScheme.Valid.ct_eq_zero {th : QCDTheory} {D : DimReg} {ren : MSbarScheme th D}
    (hren : ren.Valid) {k : VertexKind th.nf} {j : ℕ} (hk : k.ctOrder = some j) (hj : 1 ≤ j)
    {ε : ℂ} (hε : msbarFactor ε ≠ 0) : ren.ct k ε = 0 :=
  eq_zero_of_isPurePole_div_msbarFactor_pow hj (hren.ct_msbar k j hk) hε

/-- **[H2.v5] Under the current H2, every `Z^{(j)}` with `j ≥ 1` vanishes** (all three
components) at every `ε ∉ {1, 2, 3, …}` (defect B9). -/
theorem MSbarScheme.Valid.Z_eq_zero {th : QCDTheory} {D : DimReg} {ren : MSbarScheme th D}
    (hren : ren.Valid) {j : ℕ} (hj : 1 ≤ j) (a b : Parton th.nf) {ε : ℂ}
    (hε : msbarFactor ε ≠ 0) :
    (ren.Z j a b ε).delta = 0 ∧ (∀ z, (ren.Z j a b ε).plus z = 0) ∧
      ∀ z, (ren.Z j a b ε).reg z = 0 := by
  obtain ⟨hd, hp, hr⟩ := hren.Z_msbar j hj a b
  exact ⟨eq_zero_of_isPurePole_div_msbarFactor_pow hj hd hε,
    fun z => eq_zero_of_isPurePole_div_msbarFactor_pow hj (hp z) hε,
    fun z => eq_zero_of_isPurePole_div_msbarFactor_pow hj (hr z) hε⟩

/-- **[H2.v6] Proposed multiplicative MS-bar form** (B9 fix, awaiting approval; not used by H2):
`f` is `S_ε ^ j` times a pure pole, `f ε = S_ε ^ j · c(ε)` for all `ε`. -/
def IsMSbarPole (j : ℕ) (f : ℂ → ℂ) : Prop :=
  ∃ c, IsPurePole c ∧ ∀ ε, f ε = msbarFactor ε ^ j * c ε

/-- **[H2.v7] Non-vacuity of the proposed form:** the one-loop counterterm shape `S_ε / ε`
satisfies the order-1 multiplicative clause. -/
theorem isMSbarPole_one_msbarFactor_mul_inv :
    IsMSbarPole 1 fun ε => msbarFactor ε * ε⁻¹ :=
  ⟨fun ε => ε⁻¹, ⟨1, fun _ => 1, fun ε => by simp⟩, fun ε => by rw [pow_one]⟩

/-- **[H2.v8]** The counterterm `S_ε / ε` of [H2.v7] is not identically zero: at `ε = −1` it is
`−(4π)^{−1} ≠ 0`. -/
theorem msbarFactor_mul_inv_neg_one_ne_zero : msbarFactor (-1) * (-1 : ℂ)⁻¹ ≠ 0 := by
  refine mul_ne_zero (fun h => ?_) (by norm_num)
  obtain ⟨n, hn⟩ := (msbarFactor_eq_zero_iff _).1 h
  have := congrArg Complex.re hn
  simp at this
  linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]

/-- **[H2.v9] The current H2 form rejects it:** `ε ↦ (S_ε / ε) / S_ε ^ 1` is not a pure pole for
all `ε` (although it equals `1/ε` wherever `S_ε ≠ 0`). So the nonzero counterterm `S_ε / ε` fails
`ct_msbar` as stated, while it satisfies the proposed form [H2.v7]. -/
theorem not_isPurePole_msbarFactor_mul_inv_div :
    ¬ IsPurePole fun ε => (msbarFactor ε * ε⁻¹) / msbarFactor ε ^ 1 := by
  intro h
  refine msbarFactor_mul_inv_neg_one_ne_zero
    (eq_zero_of_isPurePole_div_msbarFactor_pow le_rfl h ?_)
  intro h0
  exact msbarFactor_mul_inv_neg_one_ne_zero (by rw [h0, zero_mul])

end DISFact
