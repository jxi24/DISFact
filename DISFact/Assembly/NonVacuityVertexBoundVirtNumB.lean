import DISFact.Assembly.NonVacuityVertexBoundVirtNum

/-!
# [P5.V.1.X10] The numerator of the virtual vertex cut on the simplex, momenta mode
-/

namespace DISFact.NonVac

open Complex

set_option maxHeartbeats 4000000

/-- **[P5.V.1.X10.d7]** The coefficients of the numerator, times `(k⁺)²`: momenta mode. -/
noncomputable def vcB (Pp Pm : ℝ) (ε : ℂ) (X q K h : ℝ) : Fin 3 → Fin 3 → ℂ :=
  vCof
    (-2*K*Pm*h*(K^2*Pm*X + K^2*Pp*ε*q + 2*K*Pm*X^2 - K*Pp*X*ε*h + K*Pp*X*ε*q + K*Pp*X*h + K*Pp*X*q + Pm*X^3 + Pp*X^2*q))
    (2*K*Pm*(K^3*Pm*ε*q - K^3*Pm*q - 2*K^2*Pm*X*ε*h + 3*K^2*Pm*X*ε*q + 3*K^2*Pm*X*h - 3*K^2*Pm*X*q + 2*K^2*Pp*ε*h*q + K^2*Pp*ε*q^2 -
      K^2*Pp*h*q - K^2*Pp*q^2 - 4*K*Pm*X^2*ε*h + 3*K*Pm*X^2*ε*q + 6*K*Pm*X^2*h - 3*K*Pm*X^2*q - 3*K*Pp*X*ε*h^2 + 2*K*Pp*X*ε*q^2 +
      3*K*Pp*X*h^2 + 2*K*Pp*X*h*q - 2*K*Pp*X*q^2 - 2*Pm*X^3*ε*h + Pm*X^3*ε*q + 3*Pm*X^3*h - Pm*X^3*q + Pp*X^2*ε*h^2 - 2*Pp*X^2*ε*h*q
      + Pp*X^2*ε*q^2 - Pp*X^2*h^2 + 3*Pp*X^2*h*q - Pp*X^2*q^2))
    (2*K*Pm*(K^3*Pm*ε*q - K^3*Pm*q - K^2*Pm*X*ε*h + 2*K^2*Pm*X*ε*q + 2*K^2*Pm*X*h - 2*K^2*Pm*X*q + 2*K^2*Pp*ε*h*q + K^2*Pp*ε*q^2 -
      K^2*Pp*h*q - K^2*Pp*q^2 - K*Pm*X^2*ε*h + K*Pm*X^2*ε*q + 3*K*Pm*X^2*h - K*Pm*X^2*q - 2*K*Pp*X*ε*h^2 + K*Pp*X*ε*q^2 +
      2*K*Pp*X*h^2 + 2*K*Pp*X*h*q - K*Pp*X*q^2 + Pm*X^3*h + Pp*X^2*h*q))
    (-2*K*Pm*(ε - 1)*(K*q - 2*X*h + X*q)*(K^2*Pm + 2*K*Pm*X + K*Pp*h + K*Pp*q + Pm*X^2 - Pp*X*h + Pp*X*q))
    (-2*K*Pm*(ε - 1)*(2*K^3*Pm*q - 3*K^2*Pm*X*h + 4*K^2*Pm*X*q + 2*K^2*Pp*h*q + 2*K^2*Pp*q^2 - 4*K*Pm*X^2*h + 2*K*Pm*X^2*q -
      3*K*Pp*X*h^2 - 3*K*Pp*X*h*q + 2*K*Pp*X*q^2 - Pm*X^3*h + Pp*X^2*h^2 - Pp*X^2*h*q))
    (-2*K^2*Pm*(ε - 1)*(K*q - X*h)*(K*Pm + Pm*X + Pp*h + Pp*q))

/-- **[P5.V.1.X10.d8]** The coefficient of the UV pole, times `(k⁺)²`: momenta mode. -/
noncomputable def vnB (Pp Pm : ℝ) (ε : ℂ) (X K : ℝ) : ℂ := -Pm*Pp*(K - X)*(ε - 1)

/-- **[P5.V.1.X10.d9]** The two coefficients of the tadpole, times `k⁺`: momenta mode. -/
noncomputable def vwB (Pp Pm : ℝ) (ε : ℂ) (X q K h : ℝ) : ℂ × ℂ :=
  (-2*K*Pm*Pp*(ε - 1)*(K*q - X*h + X*q),
    2*K*Pm*(ε - 1)*(K*Pm*X + K*Pp*q + Pm*X^2 - Pp*X*h + 2*Pp*X*q))
/-- **[P5.V.1.X10.h13]** The numerator as a polynomial in `l⁻`: momenta mode. -/
theorem virtF_momenta (Pp Pm p km K h T l : ℝ) (ε t M : ℂ) : virtF 0 1 ε Pp Pm p km K h T l t (2 * l * M) M =
      (Pm*(K*Pm*T + K*Pm*ε*t - 2*K*Pm*t - 2*K*Pp*ε*h*km + 2*K*Pp*h*km - Pm*T*ε*l + Pm*T*l - Pm*T*p + Pm*ε*l*t - Pm*l*t + Pm*p*t +
        Pp*T*ε*km - Pp*T*h - Pp*ε*km*t + Pp*h*t)) +
      (Pm*(ε - 1)*(-2*K*Pm*l + 2*K*Pp*h + 2*K*Pp*km - Pp*T + Pp*t)) * M +
      (-2*K*Pm*Pp*(ε - 1)) * M ^ 2 := by
  unfold virtF
  ring

/-- **[P5.V.1.X10.6] The momenta mode.** -/
theorem vNum_momenta (Pp Pm : ℝ) (ε : ℂ) {X q K h : ℝ} (hp : X + K ≠ 0) :
    VNum 0 1 Pp Pm ε X q K h (vcB Pp Pm ε X q K h) (vnB Pp Pm ε X K) (vwB Pp Pm ε X q K h) := by
  have h1 : (X : ℂ) + K ≠ 0 := by exact_mod_cast hp
  have key := virtF_momenta Pp Pm (X + K) (h - q) K h (2 * K * h)
  refine ⟨fun y a u e => ?_, fun y => ?_, fun y => ?_⟩
  · obtain ⟨v, hv⟩ : ∃ v, v = (1 - a) * u := ⟨_, rfl⟩
    unfold vcB
    rw [virtNL_eq _ _ _ Pp Pm hp, virtF_momenta, vPoly_vCof (a := (a : ℂ)) (u := (u : ℂ)) (v := (v : ℂ)) (by rw [hv]; push_cast; ring), e, ← hv]
    refine quad_div h1 ?_
    unfold vMom
    push_cast
    ring
  · unfold virtNL2 virtQ2 virtQ virtG
    unfold vnB
    simp only [virtF]
    push_cast
    field_simp
    ring
  · unfold virtWH virtW virtG virtF virtF2 vwB
    push_cast
    field_simp
    ring

end DISFact.NonVac
