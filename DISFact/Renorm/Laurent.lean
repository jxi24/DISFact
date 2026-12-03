import DISFact.Renorm.MSbar
import DISFact.DimReg.Continuation

/-!
# Chapter 4 — Laurent expansions at `ε → 0`

Textbook dimensional regularization (Peskin & Schroeder App. A) expands `Γ` and `S_ε` around
`ε = 0` and keeps the poles. In Lean this is an exact identity with an analytic remainder:
`Γ(ε) = 1/ε + h(ε)` with `h` analytic at `0` and `h(0) = −γ_E` ([R.18]). The MS-bar factor `S_ε`
vanishes only at `ε = 1, 2, …` ([R.16]), so it is nonzero near `0` ([R.17]), which is why the
local pure-pole form [R.1a] of H2 is harmless.
-/

namespace DISFact

open Complex Filter Topology

/-- **[R.16] Zeros of the MS-bar factor:** `S_ε = 0` exactly at `ε = 1, 2, 3, …` (Mathlib sets
`Γ(−m) = 0`). -/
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

/-- **[R.17] `S_ε ≠ 0` near `ε = 0`** (on the disc `|ε| < 1`). -/
theorem msbarFactor_ne_zero_near : ∀ᶠ ε in 𝓝 (0 : ℂ), msbarFactor ε ≠ 0 := by
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) one_pos] with ε hε h0
  obtain ⟨n, rfl⟩ := (msbarFactor_eq_zero_iff _).1 h0
  rw [Metric.mem_ball, dist_zero_right] at hε
  have := Complex.re_le_norm ((n : ℂ) + 1)
  simp at this
  linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]

/-- **[R.18] Laurent expansion of `Γ` at `0`** (Peskin & Schroeder App. A):
`Γ(ε) = 1/ε − γ_E + O(ε)`, as the exact identity `Γ(ε) = ε⁻¹ + h(ε)` for every `ε ≠ 0`, with `h`
analytic at `0` and `h(0) = −γ_E`. -/
theorem Gamma_laurent_zero : ∃ h : ℂ → ℂ, AnalyticAt ℂ h 0 ∧
    h 0 = -Real.eulerMascheroniConstant ∧ ∀ ε : ℂ, ε ≠ 0 → Gamma ε = ε⁻¹ + h ε := by
  set g : ℂ → ℂ := fun ε => Gamma (1 + ε)
  have hg : AnalyticAt ℂ g 0 :=
    DR.analyticAt_Gamma_comp (by fun_prop) (by simp)
  have hd : HasDerivAt g (-Real.eulerMascheroniConstant) 0 := by
    have h1 : HasDerivAt Gamma (-(Real.eulerMascheroniConstant : ℂ)) (1 + 0) := by
      rw [add_zero]; exact Complex.hasDerivAt_Gamma_one
    have h2 : HasDerivAt (fun ε : ℂ => 1 + ε) 1 0 := (hasDerivAt_id 0).const_add 1
    have := h1.comp (0 : ℂ) h2
    rw [mul_one] at this
    exact this
  refine ⟨dslope g 0, hg.dslope 0, by rw [dslope_same, hd.deriv], fun ε hε => ?_⟩
  rw [dslope_of_ne _ hε, slope_def_field, sub_zero]
  simp only [g, add_zero, Complex.Gamma_one]
  rw [add_comm (1 : ℂ) ε, Complex.Gamma_add_one ε hε]
  field_simp
  ring

end DISFact
