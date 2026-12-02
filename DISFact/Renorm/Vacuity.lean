import DISFact.Renorm.Hypotheses
import DISFact.Renorm.Laurent

/-!
# Chapter 4 — The H2 pure-pole defect (B9) and its fix

**The defect.** H2's `ct_msbar` / `Z_msbar` used to ask that `ct ε / S_ε ^ j` be a pure pole for
**every** `ε`. In Mathlib `Γ` is `0` at its poles, so `S_ε = (4π)^ε / Γ(1 − ε)` vanishes at
`ε = 1, 2, 3, …` ([R.16]). For `j ≥ 1` the quotient is then `0` at infinitely many points, so the
pure pole (a polynomial in `1/ε`) vanishes at infinitely many points, hence identically, and the
numerator vanishes wherever `S_ε ≠ 0` ([H2.v3]). The nonzero one-loop counterterm `S_ε / ε` was
rejected ([H2.v9]).

**The fix** (project lead, 2026-12-02): pure pole near `ε = 0` ([R.1a] `IsPurePoleNear`). Any
`S_ε ^ j` times a pure pole satisfies it ([H2.v10]), in particular `S_ε / ε` ([H2.v11]).
-/

namespace DISFact

open Complex Filter Topology

/-- **[H2.v2]** `S_n = 0` for every natural number `n ≥ 1`. -/
theorem msbarFactor_natCast {n : ℕ} (hn : 1 ≤ n) : msbarFactor n = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact (msbarFactor_eq_zero_iff _).2 ⟨m, by push_cast; ring⟩

/-- **[H2.v3] The global pure-pole-quotient form forces the numerator to vanish** (defect B9 of
the pre-fix H2). If `ε ↦ f ε / S_ε ^ j` is a pure pole for all `ε` with `j ≥ 1`, then `f ε = 0`
wherever `S_ε ≠ 0`, i.e. for every `ε ∉ {1, 2, 3, …}`. -/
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

/-- **[H2.v8]** The counterterm `S_ε / ε` is not identically zero: at `ε = −1` it is
`−(4π)^{−1} ≠ 0`. -/
theorem msbarFactor_mul_inv_neg_one_ne_zero : msbarFactor (-1) * (-1 : ℂ)⁻¹ ≠ 0 := by
  refine mul_ne_zero (fun h => ?_) (by norm_num)
  obtain ⟨n, hn⟩ := (msbarFactor_eq_zero_iff _).1 h
  have := congrArg Complex.re hn
  simp at this
  linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]

/-- **[H2.v9] The pre-fix global form rejects `S_ε / ε`:** `ε ↦ (S_ε / ε) / S_ε ^ 1` is not a pure
pole for all `ε` (although it equals `1/ε` wherever `S_ε ≠ 0`). -/
theorem not_isPurePole_msbarFactor_mul_inv_div :
    ¬ IsPurePole fun ε => (msbarFactor ε * ε⁻¹) / msbarFactor ε ^ 1 := by
  intro h
  refine msbarFactor_mul_inv_neg_one_ne_zero
    (eq_zero_of_isPurePole_div_msbarFactor_pow le_rfl h ?_)
  intro h0
  exact msbarFactor_mul_inv_neg_one_ne_zero (by rw [h0, zero_mul])

/-- **[H2.v10] Non-vacuity of the H2 clauses:** if `f = S_ε ^ j · c` near `0` with `c` a pure
pole (the MS-bar shape of an order-`j` counterterm), then `f / S_ε ^ j` is a pure pole near `0`,
as `ct_msbar` and `Z_msbar` require. -/
theorem isPurePoleNear_div_msbarFactor_pow {f c : ℂ → ℂ} {j : ℕ} (hc : IsPurePole c)
    (hf : ∀ᶠ ε in 𝓝[≠] (0 : ℂ), f ε = msbarFactor ε ^ j * c ε) :
    IsPurePoleNear fun ε => f ε / msbarFactor ε ^ j := by
  refine ⟨c, hc, ?_⟩
  filter_upwards [hf, nhdsWithin_le_nhds msbarFactor_ne_zero_near] with ε hε h0
  rw [hε, mul_div_cancel_left₀ _ (pow_ne_zero _ h0)]

/-- **[H2.v11]** The nonzero one-loop counterterm `S_ε / ε` ([H2.v8]) satisfies the order-1
clause of H2. -/
theorem isPurePoleNear_msbarFactor_mul_inv_div :
    IsPurePoleNear fun ε => (msbarFactor ε * ε⁻¹) / msbarFactor ε ^ 1 :=
  isPurePoleNear_div_msbarFactor_pow (c := fun ε => ε⁻¹) ⟨1, fun _ => 1, fun ε => by simp⟩
    (Eventually.of_forall fun ε => by rw [pow_one])

end DISFact
