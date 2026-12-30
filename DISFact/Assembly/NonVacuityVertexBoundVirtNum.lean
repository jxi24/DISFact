import DISFact.Assembly.NonVacuityVertexBoundVirtSimplex
import DISFact.Assembly.NonVacuityVertexVirtReal

/-!
# [P5.V.1.X10] The numerator of the virtual vertex cut on the simplex, metric mode

With `K = K⁺`, `h = K⁻`, `k⁺ = X + K`, `k_T² = 2 K h` the numerators of both regions are the same polynomial in `l⁺ = k⁺ x₁ + K x₂` and
`⟨k_T, l_T⟩ = (x₁ + x₂) k_T²`. It has degree 2 in `(x₁, x₂)`. The coefficients are from computer algebra.
-/

namespace DISFact.NonVac

open Complex

set_option maxHeartbeats 4000000

/-- **[P5.V.1.X10.d3]** The coefficients of `aⁱ uʲ` of a quadratic polynomial in `x₁ = a`, `x₂ = (1 - a) u`. -/
def vCof (d00 d10 d01 d20 d11 d02 : ℂ) : Fin 3 → Fin 3 → ℂ :=
  ![![d00, d01, d02], ![d10, d11 - d01, -2 * d02], ![d20, -d11, d02]]

/-- **[P5.V.1.X10.d4]** The coefficients of the numerator, times `(k⁺)²`: metric mode. -/
noncomputable def vcA (ε : ℂ) (X q K h : ℝ) : Fin 3 → Fin 3 → ℂ :=
  vCof
    (-2*h*(ε - 1)*(K^3*ε*q - K^2*X*ε*h + 2*K^2*X*ε*q - K*X^2*ε*h + K*X^2*ε*q - K*X^2*h - K*X^2*q - X^3*q))
    (-2*(ε - 1)*(-K^3*ε*h*q + K^3*h*q + K^3*q^2 + K^2*X*ε*h^2 - K^2*X*ε*h*q - K^2*X*h^2 + 2*K^2*X*q^2 + K*X^2*ε*h*q + 2*K*X^2*h^2 +
      K*X^2*h*q + K*X^2*q^2 - X^3*ε*h^2 + X^3*ε*h*q - X^3*h^2 + 2*X^3*h*q))
    (-2*K*(ε - 1)*(-K^2*ε*h*q + K^2*h*q + K^2*q^2 + K*X*ε*h^2 - K*X*ε*h*q - K*X*h^2 - K*X*h*q + K*X*q^2 + X^2*ε*h^2 + X^2*h^2))
    (2*(ε - 1)*(K*h + K*q - X*h + X*q)*(K^2*q - K*X*h + K*X*q + X^2*h))
    (4*K*(ε - 1)*(K^2*h*q + K^2*q^2 - K*X*h^2 - K*X*h*q + K*X*q^2 + X^2*h^2))
    (2*K^2*(ε - 1)*(h + q)*(K*q - X*h))

/-- **[P5.V.1.X10.d5]** The coefficient of the UV pole, times `(k⁺)²`: metric mode. -/
noncomputable def vnA (ε : ℂ) (X : ℝ) : ℂ := -2*X*(ε - 1)

/-- **[P5.V.1.X10.d6]** The two coefficients of the tadpole, times `k⁺`: metric mode. -/
noncomputable def vwA (ε : ℂ) (X q K h : ℝ) : ℂ × ℂ :=
  (2*(ε - 1)*(K^2*q - K*X*ε*h - K*X*h + K*X*q - X^2*ε*h),
    -2*(ε - 1)*(K^2*q + 2*K*X*q + X^2*h))

/-- **[P5.V.1.X10.d10]** The polynomial with coefficients `c`. -/
noncomputable def vPoly (c : Fin 3 → Fin 3 → ℂ) (a u : ℂ) : ℂ := ∑ i : Fin 3, ∑ j : Fin 3, c i j * (a ^ (i : ℕ) * u ^ (j : ℕ))

/-- **[P5.V.1.X10.h9]** The polynomial in the variables `x₁`, `x₂`. -/
theorem vPoly_vCof {d00 d10 d01 d20 d11 d02 : ℂ} {a u v : ℂ} (hv : v = (1 - a) * u) :
    vPoly (vCof d00 d10 d01 d20 d11 d02) a u = d00 + d10 * a + d01 * v + d20 * a ^ 2 + d11 * (a * v) + d02 * v ^ 2 := by
  subst hv
  unfold vPoly vCof
  simp only [Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- **[P5.V.1.X10.d11]** `k⁺ l⁻` on the triple cut. -/
def vMom (p km K h l : ℝ) (t : ℂ) : ℂ := t - K * h + (p - l) * km

/-- **[P5.V.1.X10.h10]** A quadratic polynomial of a quotient. -/
theorem quad_div {e0 e1 e2 p M S : ℂ} (hp : p ≠ 0) (h : e0 * p ^ 2 + e1 * M * p + e2 * M ^ 2 = S) :
    e0 + e1 * (M / p) + e2 * (M / p) ^ 2 = S / p ^ 2 := by
  field_simp
  linear_combination h

/-- **[P5.V.1.X10.h11]** The numerators of the two regions as values of one polynomial. -/
theorem virtNL_eq (A B ε : ℂ) (Pp Pm : ℝ) {X q K h : ℝ} (hp : X + K ≠ 0) (y : ℝ) (t : ℂ) :
    virtNL A B Pp Pm X q ε (X + K) (X + K)⁻¹ h (2 * K * h) y t = virtF A B ε Pp Pm (X + K) (h - q) K h (2 * K * h) (K * y) t
      (2 * (K * y : ℝ) * (vMom (X + K) (h - q) K h (K * y) t / (X + K))) (vMom (X + K) (h - q) K h (K * y) t / (X + K)) := by
  have h1 : (X : ℂ) + K ≠ 0 := by exact_mod_cast hp
  unfold virtNL virtQ virtG
  rw [add_sub_cancel_left]
  have e : (((X + K)⁻¹ : ℝ) : ℂ) * t + ((-(K * y * (X + K)⁻¹ * (2 * K * h) + (1 - K * y * (X + K)⁻¹) * (2 * K * h - 2 * (X + K) * (h - q))) *
      (X + K)⁻¹ / 2 : ℝ) : ℂ) = vMom (X + K) (h - q) K h (K * y) t / (X + K) := by
    unfold vMom; push_cast; field_simp; ring
  rw [e]
  congr 1
  push_cast; ring

/-- **[P5.V.1.X10.h12]** The numerators of the two regions agree as functions of `l⁺` and of the transverse product. -/
theorem virtNH_eq_NL (A B ε : ℂ) (Pp Pm : ℝ) {X q K h y y' : ℝ} (hp : X + K ≠ 0) (hy : K * y = X + K - X * y') :
    (∀ t : ℂ, virtNH A B Pp Pm X q ε (X + K) (X + K)⁻¹ h (2 * K * h) y' t = virtNL A B Pp Pm X q ε (X + K) (X + K)⁻¹ h (2 * K * h) y t) ∧
    virtNH2 A B Pp Pm X q ε (X + K) (X + K)⁻¹ h (2 * K * h) y' = virtNL2 A B Pp Pm X q ε (X + K) (X + K)⁻¹ h (2 * K * h) y := by
  have h1 : (X : ℂ) + K ≠ 0 := by exact_mod_cast hp
  have key : ∀ t : ℂ, virtNH A B Pp Pm X q ε (X + K) (X + K)⁻¹ h (2 * K * h) y' t =
      virtNL A B Pp Pm X q ε (X + K) (X + K)⁻¹ h (2 * K * h) y t := fun t => by
    rw [virtNL_eq A B ε Pp Pm hp]
    have e1 : X * y' = X + K - K * y := by linarith
    unfold virtNH virtQ virtG
    rw [e1, add_sub_cancel_left, sub_sub_cancel]
    generalize K * y = l
    have e : (((X + K)⁻¹ : ℝ) : ℂ) * t + ((-((1 - (X + K - l) * (X + K)⁻¹) * (2 * K * h) + (X + K - l) * (X + K)⁻¹ *
        (2 * K * h - 2 * (X + K) * (h - q))) * (X + K)⁻¹ / 2 : ℝ) : ℂ) = vMom (X + K) (h - q) K h l t / (X + K) := by
      unfold vMom; push_cast; field_simp; ring
    rw [e]
    congr 1
    unfold vMom; push_cast; field_simp; ring
  refine ⟨key, ?_⟩
  change (virtNH A B Pp Pm X q ε (X + K) (X + K)⁻¹ h (2 * K * h) y' 1 + virtNH A B Pp Pm X q ε (X + K) (X + K)⁻¹ h (2 * K * h) y' (-1)) / 2 -
    virtNH A B Pp Pm X q ε (X + K) (X + K)⁻¹ h (2 * K * h) y' 0 =
    (virtNL A B Pp Pm X q ε (X + K) (X + K)⁻¹ h (2 * K * h) y 1 + virtNL A B Pp Pm X q ε (X + K) (X + K)⁻¹ h (2 * K * h) y (-1)) / 2 -
    virtNL A B Pp Pm X q ε (X + K) (X + K)⁻¹ h (2 * K * h) y 0
  rw [key, key, key]

/-- **[P5.V.1.X10.d12] The numerators of one photon mode on the simplex:** `c` for the triple cut, `n` for the UV pole, `w` for the tadpole. -/
structure VNum (A B : ℂ) (Pp Pm : ℝ) (ε : ℂ) (X q K h : ℝ) (c : Fin 3 → Fin 3 → ℂ) (n : ℂ) (w : ℂ × ℂ) : Prop where
  triple : ∀ y a u : ℝ, K * y = (X + K) * a + K * ((1 - a) * u) →
    virtNL A B Pp Pm X q ε (X + K) (X + K)⁻¹ h (2 * K * h) y (((a + (1 - a) * u) * (2 * K * h) : ℝ) : ℂ) = vPoly c a u / ((X : ℂ) + K) ^ 2
  uv : ∀ y : ℝ, virtNL2 A B Pp Pm X q ε (X + K) (X + K)⁻¹ h (2 * K * h) y = n / ((X : ℂ) + K) ^ 2
  tad : ∀ y : ℝ, virtWH A B Pp Pm X q ε (X + K) (X + K)⁻¹ h (2 * K * h) y = (w.1 + w.2 * y) / ((X : ℂ) + K)

/-- **[P5.V.1.X10.h12]** The numerator as a polynomial in `l⁻`: metric mode. -/
theorem virtF_metric (Pp Pm p km K h T l : ℝ) (ε t M : ℂ) : virtF 1 0 ε Pp Pm p km K h T l t (2 * l * M) M =
      ((ε - 1)*(-2*K*ε*h*km + 2*K*h*km + T*ε*km - 2*T*h + 2*ε*h*km*l - ε*h*t - ε*km*t - 2*h^2*l + 2*h^2*p + 2*h*t)) +
      (-2*(ε - 1)*(-K*ε*h + K*h + K*km - T - h*l + h*p + t)) * M +
      (2*K*(ε - 1)) * M ^ 2 := by
  unfold virtF
  ring

/-- **[P5.V.1.X10.5] The metric mode.** -/
theorem vNum_metric (Pp Pm : ℝ) (ε : ℂ) {X q K h : ℝ} (hp : X + K ≠ 0) :
    VNum 1 0 Pp Pm ε X q K h (vcA ε X q K h) (vnA ε X) (vwA ε X q K h) := by
  have h1 : (X : ℂ) + K ≠ 0 := by exact_mod_cast hp
  have key := virtF_metric Pp Pm (X + K) (h - q) K h (2 * K * h)
  refine ⟨fun y a u e => ?_, fun y => ?_, fun y => ?_⟩
  · obtain ⟨v, hv⟩ : ∃ v, v = (1 - a) * u := ⟨_, rfl⟩
    unfold vcA
    rw [virtNL_eq _ _ _ Pp Pm hp, virtF_metric, vPoly_vCof (a := (a : ℂ)) (u := (u : ℂ)) (v := (v : ℂ)) (by rw [hv]; push_cast; ring), e, ← hv]
    refine quad_div h1 ?_
    unfold vMom
    push_cast
    ring
  · unfold virtNL2 virtQ2 virtQ virtG
    unfold vnA
    simp only [virtF]
    push_cast
    field_simp
    ring
  · unfold virtWH virtW virtG virtF virtF2 vwA
    push_cast
    field_simp
    ring

end DISFact.NonVac
