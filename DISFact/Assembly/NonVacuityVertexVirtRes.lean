import DISFact.Assembly.NonVacuityVertexVirtForm

/-!
# [P5.V.1.X5] The residues of the exact virtual vertex cut and the Feynman bracket

With `u = l⁺/k⁺`, `κ = -k²`, `X = -q⁺`, `Q² = 2 X q⁻` the two denominators left after the `l⁻` integral are
`A = |l_T - u k_T|² + ρ² + u(1-u) κ - iη` and
* for `0 < l⁺ < K⁺`: `B = |l_T - (l⁺/K⁺) k_T|² + ρ² - iη`,
* for `K⁺ < l⁺ < k⁺`: `B' = |l_T - k_T|² + ρ² + t(1-t) Q² - iη`, `t = (k⁺ - l⁺)/X`.
Joined with one parameter `τ` they give in both regions the bracket `Δ = x₁ (x₀ κ + x₂ Q²)` of the covariant formula.
-/

namespace DISFact.NonVac

open Complex Filter Set Topology MeasureTheory _root_.DISFact.GE

/-- **[P5.V.1.X5.d16]** A transverse denominator with centre `c`, mass term `Δ` and `i0 = η`. -/
noncomputable def virtDn (c v : EuclideanSpace ℝ (Fin 2)) (ρ Δ η : ℝ) : ℂ := ((‖v - c‖ ^ 2 + ρ ^ 2 + Δ : ℝ) : ℂ) - η * I

/-- **[P5.V.1.X5.h13]** `|v - c kT|²` in terms of scalars. -/
theorem norm_sub_smul_sq (c : ℝ) (kT v : EuclideanSpace ℝ (Fin 2)) :
    ‖v - c • kT‖ ^ 2 = ‖v‖ ^ 2 - 2 * c * inner ℝ v kT + c ^ 2 * ‖kT‖ ^ 2 := by
  rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  ring

/-- **[P5.V.1.X5.h14]** The product over the two other poles. -/
theorem threeRes_div (x r E : Fin 3 → ℝ) (η : ℝ) (hx : ∀ j, x j ≠ 0) (A₀ A₁ A₂ : ℂ) :
    let p := fun j => LF.lfPole (x j) (r j) (E j) η
    let D := fun (i : Fin 3) (M : ℂ) => 2 * (x i : ℂ) * (M + r i) - E i + η * I
    ((∏ j, (2 * (x j : ℂ)))⁻¹ * threeRes p A₀ A₁ A₂ 0 =
        (A₀ + A₁ * p 0 + A₂ * p 0 ^ 2) / (2 * x 0 * (D 1 (p 0) * D 2 (p 0)))) ∧
      (∏ j, (2 * (x j : ℂ)))⁻¹ * threeRes p A₀ A₁ A₂ 1 =
        (A₀ + A₁ * p 1 + A₂ * p 1 ^ 2) / (2 * x 1 * (D 0 (p 1) * D 2 (p 1))) := by
  intro p D
  have hxC : ∀ j, (x j : ℂ) ≠ 0 := fun j => by exact_mod_cast hx j
  have hD : ∀ i M, D i M = 2 * (x i : ℂ) * (M - p i) := fun i M => by
    have := hxC i
    simp only [D, p, LF.lfPole]
    field_simp
    ring
  have e0 : (Finset.univ.erase (0 : Fin 3)) = {1, 2} := by decide
  have e1 : (Finset.univ.erase (1 : Fin 3)) = {0, 2} := by decide
  constructor
  · rw [hD, hD, threeRes, e0, Finset.prod_pair (by decide), Fin.prod_univ_three]
    simp only [div_eq_mul_inv, mul_inv]
    ring
  · rw [hD, hD, threeRes, e1, Finset.prod_pair (by decide), Fin.prod_univ_three]
    simp only [div_eq_mul_inv, mul_inv]
    ring

section Brackets

variable {pp X qm lp ρ η : ℝ} {kT v : EuclideanSpace ℝ (Fin 2)}

/-- **[P5.V.1.X5.d17]** `κ = -k²` for `k = K - q`, `K` on shell with `K⁺ = k⁺ - X`. -/
noncomputable def virtKappa (pp X qm : ℝ) (kT : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ‖kT‖ ^ 2 - 2 * pp * (LF.onShellMinus (pp - X) kT - qm)

/-- **[P5.V.1.X5.e2] The two other denominators at the gluon pole.** -/
theorem dens_at_gluon (hp : pp ≠ 0) (hK : pp - X ≠ 0) (hl : lp ≠ 0) :
    let x := virtX pp (pp - X) lp
    let r := virtR (LF.onShellMinus (pp - X) kT - qm) (LF.onShellMinus (pp - X) kT)
    let E := virtE kT v ρ
    let M := LF.lfPole (x 0) (r 0) (E 0) η
    2 * (x 1 : ℂ) * (M + r 1) - E 1 + η * I =
        -(pp / lp : ℝ) * virtDn ((lp / pp) • kT) v ρ (lp / pp * (1 - lp / pp) * virtKappa pp X qm kT) η ∧
      2 * (x 2 : ℂ) * (M + r 2) - E 2 + η * I = -((pp - X) / lp : ℝ) * virtDn ((lp / (pp - X)) • kT) v ρ 0 η := by
  have hpC : (pp : ℂ) ≠ 0 := by exact_mod_cast hp
  have hlC : (lp : ℂ) ≠ 0 := by exact_mod_cast hl
  have hKC : (pp : ℂ) - X ≠ 0 := by exact_mod_cast hK
  have n0 : ‖kT - v‖ ^ 2 = ‖v‖ ^ 2 - 2 * inner ℝ v kT + ‖kT‖ ^ 2 := by
    rw [norm_sub_sq_real, real_inner_comm]; ring
  simp only [virtX, virtR, virtE, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, LF.lfPole, virtDn,
    norm_sub_smul_sq, virtKappa, LF.onShellMinus, n0]
  generalize inner ℝ v kT = w
  generalize ‖v‖ = a
  generalize ‖kT‖ = b
  push_cast
  constructor <;> field_simp <;> ring

/-- **[P5.V.1.X5.e3] The two other denominators at the pole of the quark line `r`.** -/
theorem dens_at_quark (hp : pp ≠ 0) (hX : X ≠ 0) (hl : lp - pp ≠ 0) (hK : pp - X ≠ 0) :
    let x := virtX pp (pp - X) lp
    let r := virtR (LF.onShellMinus (pp - X) kT - qm) (LF.onShellMinus (pp - X) kT)
    let E := virtE kT v ρ
    let M := LF.lfPole (x 1) (r 1) (E 1) η
    2 * (x 0 : ℂ) * (M + r 0) - E 0 + η * I =
        -(pp / (pp - lp) : ℝ) * virtDn ((lp / pp) • kT) v ρ (lp / pp * (1 - lp / pp) * virtKappa pp X qm kT) η ∧
      2 * (x 2 : ℂ) * (M + r 2) - E 2 + η * I = -(X / (pp - lp) : ℝ) *
        virtDn ((1 : ℝ) • kT) v ρ ((pp - lp) / X * (1 - (pp - lp) / X) * (2 * X * qm)) η := by
  have hpC : (pp : ℂ) ≠ 0 := by exact_mod_cast hp
  have hXC : (X : ℂ) ≠ 0 := by exact_mod_cast hX
  have hlC : (lp : ℂ) - pp ≠ 0 := by exact_mod_cast hl
  have hl' : (pp : ℂ) - lp ≠ 0 := fun h => hlC (by linear_combination -h)
  have hKC : (pp : ℂ) - X ≠ 0 := by exact_mod_cast hK
  have n0 : ‖kT - v‖ ^ 2 = ‖v‖ ^ 2 - 2 * inner ℝ v kT + ‖kT‖ ^ 2 := by
    rw [norm_sub_sq_real, real_inner_comm]; ring
  simp only [virtX, virtR, virtE, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, LF.lfPole, virtDn,
    norm_sub_smul_sq, virtKappa, LF.onShellMinus, n0]
  generalize inner ℝ v kT = w
  generalize ‖v‖ = a
  generalize ‖kT‖ = b
  have e : (lp : ℂ) - pp = -(pp - lp) := by ring
  push_cast
  rw [e]
  constructor <;> field_simp <;> ring

/-- **[P5.V.1.X5.e4] Completing the square** for two transverse denominators joined with a parameter `τ`. -/
theorem virtDn_join (τ c₁ c₂ Δ₁ Δ₂ : ℝ) :
    (τ : ℂ) * virtDn (c₁ • kT) v ρ Δ₁ η + (1 - τ : ℝ) * virtDn (c₂ • kT) v ρ Δ₂ η =
      virtDn ((τ * c₁ + (1 - τ) * c₂) • kT) v ρ
        (τ * Δ₁ + (1 - τ) * Δ₂ + τ * (1 - τ) * (c₁ - c₂) ^ 2 * ‖kT‖ ^ 2) η := by
  simp only [virtDn, norm_sub_smul_sq]
  push_cast
  ring

/-- **[P5.V.1.X5.d18] The Feynman bracket** `Δ = x₁ ((1 - x₁ - x₂) κ + x₂ Q²)`. -/
def virtDelta (κ Q2 x₁ x₂ : ℝ) : ℝ := x₁ * ((1 - x₁ - x₂) * κ + x₂ * Q2)

/-- **[P5.V.1.X5.e5]** The joined mass term for `0 < l⁺ < K⁺` is the Feynman bracket at `x₁ = τ l⁺/k⁺`,
`x₂ = (1 - τ) l⁺/K⁺`; there `x₁ k⁺ + x₂ K⁺ = l⁺`. -/
theorem delta_low (τ : ℝ) (hp : pp ≠ 0) (hK : pp - X ≠ 0) :
    τ * (lp / pp * (1 - lp / pp) * virtKappa pp X qm kT) + (1 - τ) * 0 +
        τ * (1 - τ) * (lp / pp - lp / (pp - X)) ^ 2 * ‖kT‖ ^ 2 =
      virtDelta (virtKappa pp X qm kT) (2 * X * qm) (τ * (lp / pp)) ((1 - τ) * (lp / (pp - X))) ∧
    τ * (lp / pp) * pp + (1 - τ) * (lp / (pp - X)) * (pp - X) = lp := by
  unfold virtDelta virtKappa LF.onShellMinus
  constructor
  · field_simp; ring
  · field_simp; ring

/-- **[P5.V.1.X5.e6]** The same for `K⁺ < l⁺ < k⁺`, at `x₀ = τ (1 - l⁺/k⁺)`, `x₂ = (1 - τ) (k⁺ - l⁺)/X`. -/
theorem delta_high (τ : ℝ) (hp : pp ≠ 0) (hK : pp - X ≠ 0) (hX : X ≠ 0) :
    τ * (lp / pp * (1 - lp / pp) * virtKappa pp X qm kT) + (1 - τ) * ((pp - lp) / X * (1 - (pp - lp) / X) * (2 * X * qm)) +
        τ * (1 - τ) * (lp / pp - 1) ^ 2 * ‖kT‖ ^ 2 =
      virtDelta (virtKappa pp X qm kT) (2 * X * qm)
        (1 - τ * (1 - lp / pp) - (1 - τ) * ((pp - lp) / X)) ((1 - τ) * ((pp - lp) / X)) ∧
    (1 - τ * (1 - lp / pp) - (1 - τ) * ((pp - lp) / X)) * pp + (1 - τ) * ((pp - lp) / X) * (pp - X) = lp := by
  unfold virtDelta virtKappa LF.onShellMinus
  constructor
  · field_simp; ring
  · field_simp; ring

end Brackets

end DISFact.NonVac
