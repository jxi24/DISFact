import DISFact.Assembly.LinePolesLone

/-!
# `∫ dl⁻ A₀` from almost-everywhere closed forms, and the sum of four terms (B62 V9.3 c)

Real and complex data only, no graphs.
-/

namespace DISFact.LF

open MeasureTheory

/-- **[R.15a.3.p2.v111a]** N1e [R.15a.3.E.h2y35h] for a function that is `loopA0` almost everywhere, with the minus
components `D + e`, `D`, `0`. -/
theorem integral_cross_of_ae {D e : ℝ} (hD : D ≠ 0) (he : e ≠ 0) (hs : D + e ≠ 0) {g : ℝ → ℂ} {r : Fin 3 → ℝ}
    {ρ : Fin 3 → Fin 2 → ℝ} {m : Fin 4 → Fin 4 → ℂ}
    (h : ∀ᵐ l : ℝ, g l = loopA0 (fun n => l + ![D + e, D, 0] n) r ρ m) :
    Integrable g ∧ ∫ l, g l = Real.pi * Complex.I * (-(m 0 1 + m 1 0) / 2 + (m 2 2 + m 3 3) / 2) := by
  have hM : Function.Injective ![D + e, D, 0] := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; simp at hij; first
      | exact hD hij | exact he hij | exact hs hij | exact hD hij.symm | exact hs hij.symm)
  obtain ⟨h1, h2⟩ := integral_loopA0 hM r ρ m
  exact ⟨h1.congr (h.mono fun l hl => hl.symm), (integral_congr_ae h).trans h2⟩

/-- **[R.15a.3.p2.v111b]** [R.15a.3.p2.v107] for a function that is `loopA0` almost everywhere, with the minus
components `0 + e`, `0`, `0` and no transverse momenta. -/
theorem integral_same_of_ae {e : ℝ} (he : e ≠ 0) {g : ℝ → ℂ} {r : Fin 3 → ℝ}
    {ρ : Fin 3 → Fin 2 → ℝ} (hρ : ρ = 0) {m : Fin 4 → Fin 4 → ℂ}
    (h : ∀ᵐ l : ℝ, g l = loopA0 (fun n => l + ![0 + e, 0, 0] n) r ρ m) :
    Integrable g ∧ ∫ l, g l =
      Real.pi * Complex.I * ((r 1 - r 2) / (2 * e) * m 0 0 + (m 1 0 - m 0 1 + m 2 2 + m 3 3) / 2) := by
  subst hρ
  simp only [zero_add] at h
  obtain ⟨h1, h2⟩ := integral_loopA0_degenerate he r m
  exact ⟨h1.congr (h.mono fun l hl => hl.symm), (integral_congr_ae h).trans h2⟩

/-- **[R.15a.3.p2.v111c]** [R.15a.3.p2.v100q] with integrability, for a function that is the step almost everywhere. -/
theorem integral_step_of_ae {δ : ℝ} {g : ℝ → ℂ} {K : ℂ}
    (h : ∀ᵐ l : ℝ, g l = K * ((if (1 : ℝ) * (2 * l) < 0 then 1 else 0) -
      (if (1 : ℝ) * (2 * (l + δ)) < 0 then 1 else 0))) : Integrable g ∧ ∫ l, g l = K * δ := by
  have hi : Integrable (fun l : ℝ => ((if (1 : ℝ) * (2 * l) < 0 then 1 else 0) -
      (if (1 : ℝ) * (2 * (l + δ)) < 0 then 1 else 0) : ℂ)) := by
    have e1 : (fun l : ℝ => ((if (1 : ℝ) * (2 * l) < 0 then 1 else 0) -
        (if (1 : ℝ) * (2 * (l + δ)) < 0 then 1 else 0) : ℂ)) = fun l =>
          (Set.Ico (-δ) 0).indicator (fun _ => (1 : ℂ)) l - (Set.Ico 0 (-δ)).indicator (fun _ => (1 : ℂ)) l := by
      funext l
      simp only [Set.indicator_apply, Set.mem_Ico]
      split_ifs <;> first | (norm_num; done) | (exfalso; grind)
    rw [e1]
    have hI : ∀ a b : ℝ, Integrable ((Set.Ico a b).indicator fun _ => (1 : ℂ)) := fun a b =>
      (integrable_indicator_iff measurableSet_Ico).2 (integrableOn_const (by simp))
    exact (hI _ _).sub (hI _ _)
  refine ⟨(hi.const_mul K).congr (h.mono fun l hl => hl.symm), ?_⟩
  rw [integral_congr_ae h, integral_const_mul, integral_step (Or.inl rfl)]
  simp

/-- **[R.15a.3.p2.v111d] The sum of the four terms:** `b − T₀ b − (T₁ b − T₀ T₁ b)` with the values `c B`, `−c T`, `2 c T`, `0`
integrates to `c (B − T)`. -/
theorem integral_four {g g₀ g₁ g₀₁ : ℝ → ℂ} {c B T : ℂ} (h : Integrable g ∧ ∫ l, g l = c * B)
    (h₀ : Integrable g₀ ∧ ∫ l, g₀ l = -(c * T)) (h₁ : Integrable g₁ ∧ ∫ l, g₁ l = 2 * (c * T))
    (h₀₁ : ∀ᵐ l : ℝ, g₀₁ l = 0) :
    Integrable (fun l => g l - g₀ l - (g₁ l - g₀₁ l)) ∧
      ∫ l, (g l - g₀ l - (g₁ l - g₀₁ l)) = c * (B - T) := by
  have e : (fun l => g l - g₀ l - (g₁ l - g₀₁ l)) =ᵐ[volume] fun l => g l - g₀ l - g₁ l :=
    h₀₁.mono fun l hl => by simp only [hl, sub_zero]
  have i := (h.1.sub h₀.1).sub h₁.1
  refine ⟨i.congr e.symm, ?_⟩
  have e1 := integral_sub (h.1.sub h₀.1) h₁.1
  have e2 := integral_sub h.1 h₀.1
  simp only [Pi.sub_apply] at e1
  rw [integral_congr_ae e, e1, e2, h.2, h₀.2, h₁.2]
  ring

/-- **[R.15a.3.p2.v111e]** The arithmetic of the target trace for `T₀ b`: only `m₁₀` is left. -/
theorem target_arith (H κ p T a Q r c : ℂ) {m00 m01 m10 m22 m33 : ℂ}
    (h00 : m00 = -(1 / 2) * (H * (κ * (p * T * (1 / 2) * 0))))
    (h01 : m01 = -(1 / 2) * (H * (κ * (p * T * (1 / 2) * 0))))
    (h10 : m10 = -(1 / 2) * (H * (κ * (p * T * (1 / 2) * (32 * a * Q)))))
    (h22 : m22 = -(1 / 2) * (H * (κ * (p * T * (1 / 2) * 0))))
    (h33 : m33 = -(1 / 2) * (H * (κ * (p * T * (1 / 2) * 0)))) :
    c * (r * m00 + (m10 - m01 + m22 + m33) / 2) = -(c * κ * (H * (p * T * 4 * a * Q))) := by
  rw [h00, h01, h10, h22, h33]; ring

/-- **[R.15a.3.p2.v111f]** The arithmetic of `K` in [R.15a.3.p2.v105]: `iπ K s/(2 e)`, `e = s Q`, is `2 c T`. -/
theorem pair_arith {H p T a s Q δ q2 : ℂ} (hs : s * s = 1) (hQ : Q ≠ 0) (hδ : δ ≠ 0) :
    2 * Real.pi * Complex.I * (H * (p * (2 * T) * (64 * Real.pi ^ 2 * q2 ^ 2 * Complex.I * (a * (2 - 4)) * Q ^ 2)) * s) /
        (4 * (s * Q) * δ) * δ =
      2 * (Real.pi * Complex.I * (-Complex.I * (Complex.I * q2) * (-Complex.I * q2) *
        ((Complex.I * (4 * Real.pi)) ^ 2 * Complex.I * Complex.I)) * (H * (p * T * 4 * a * Q))) := by
  have h0 : s ≠ 0 := by rintro rfl; simp at hs
  have h7 : Complex.I ^ 7 = -Complex.I := by
    rw [show 7 = 2 * 3 + 1 from rfl, pow_succ, pow_mul, Complex.I_sq]; ring
  have hκ : -Complex.I * (Complex.I * q2) * (-Complex.I * q2) *
      ((Complex.I * (4 * Real.pi)) ^ 2 * Complex.I * Complex.I) = -(16 * Real.pi ^ 2 * q2 ^ 2 * Complex.I) := by
    linear_combination 16 * Real.pi ^ 2 * q2 ^ 2 * h7
  rw [hκ]
  field_simp
  ring

end DISFact.LF
