import DISFact.Assembly.GenericVertexDirac
import DISFact.Assembly.GenericVertexVirtEps

/-!
# [P5.G.d-v] The closed form of the vertex virtual cut for a general target Dirac matrix

After the Feynman shift `r = (1-x₁)k - x₂K`, `s = (1-x₂)K - x₁k` and the contraction `lᵃ lᵇ → gᵃᵇ` the loop integral of the numerators
[P5.G.d-v.d4], [P5.G.d-v.d5] is a sum of `J₀, J₁, J₂`. For the `γ⁻` component this is the closed form [P5.V.1.X10.d15] of the exact cut
([P5.G.d-v.21], [P5.G.d-v.22]). For the other components it is taken as the definition of the cut.
-/

namespace DISFact.NonVac

open Complex Set MeasureTheory Filter Topology _root_.DISFact.GE _root_.DISFact.RegionReal

set_option maxHeartbeats 3200000

/-! ### Shift and contraction -/

/-- **[P5.G.d-v.d6]** The coefficients on the simplex of a form `B r s` bilinear in the two lines, after the Feynman shift. -/
noncomputable def shiftC (B : LC → LC → ℂ) (k K : LC) : Fin 3 → Fin 3 → ℂ :=
  vCof (B k K) (-(B k k) - B k K) (-(B K K) - B k K) (B k k) (B k K + B K k) (B K K)

/-- **[P5.G.d-v.d7]** The numerator of the metric mode as a form in the two lines. -/
noncomputable def dB1 (ε : ℂ) (K : LC) (Φ : Matrix (Fin 4) (Fin 4) ℂ) (r s : LC) : ℂ := diracN1 ε (LC.dot r s) K r s Φ

/-- **[P5.G.d-v.d8]** The numerator of the momentum mode as a form in the two lines. -/
noncomputable def dB2 (ε : ℂ) (P K : LC) (Φ : Matrix (Fin 4) (Fin 4) ℂ) (r s : LC) : ℂ := diracN2 ε (LC.dot r s) P K r s Φ

/-- **[P5.G.d-v.17]** The components of a light-cone vector. -/
theorem cvec_split (p m : ℝ) (v : EuclideanSpace ℝ (Fin 2)) : cvec ⟨p, m, v⟩ =
    (p : ℂ) • cvec ⟨1, 0, 0⟩ + (m : ℂ) • cvec ⟨0, 1, 0⟩ + (((v 0 : ℝ) : ℂ) • cvec ⟨0, 0, EuclideanSpace.single 0 1⟩ +
      ((v 1 : ℝ) : ℂ) • cvec ⟨0, 0, EuclideanSpace.single 1 1⟩) := by
  ext i
  fin_cases i <;> simp [cvec, LC.toMink, DiracModel4.η] <;> ring

/-- **[P5.G.d-v.18]** Combinations of two light-cone vectors. -/
theorem cvec_comb (a b : ℝ) (k K : LC) : cvec ⟨a * k.plus + b * K.plus, a * k.minus + b * K.minus, a • k.perp + b • K.perp⟩ =
    (a : ℂ) • cvec k + (b : ℂ) • cvec K := by
  rw [cvec_split, show cvec k = cvec ⟨k.plus, k.minus, k.perp⟩ from rfl, show cvec K = cvec ⟨K.plus, K.minus, K.perp⟩ from rfl,
    cvec_split k.plus, cvec_split K.plus]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  push_cast; module

/-- **[P5.G.d-v.19] The numerators at the shifted lines** are the polynomial with the coefficients [P5.G.d-v.d6], in both modes. -/
theorem shift_poly (ε : ℂ) (P K k : LC) (Φ : Matrix (Fin 4) (Fin 4) ℂ) {a u y : ℝ} (hy : y = (1 - a) * u) :
    let r : LC := ⟨(1 - a) * k.plus + (-y) * K.plus, (1 - a) * k.minus + (-y) * K.minus, (1 - a) • k.perp + (-y) • K.perp⟩
    let s : LC := ⟨(-a) * k.plus + (1 - y) * K.plus, (-a) * k.minus + (1 - y) * K.minus, (-a) • k.perp + (1 - y) • K.perp⟩
    dB1 ε K Φ r s = vPoly (shiftC (dB1 ε K Φ) k K) a u ∧ dB2 ε P K Φ r s = vPoly (shiftC (dB2 ε P K Φ) k K) a u := by
  intro r s
  have hr : cvec r = ((1 - a : ℝ) : ℂ) • cvec k + ((-y : ℝ) : ℂ) • cvec K := cvec_comb _ _ k K
  have hs : cvec s = ((-a : ℝ) : ℂ) • cvec k + ((1 - y : ℝ) : ℂ) • cvec K := cvec_comb _ _ k K
  have l := trace_gamma_dirDot Φ
  have d1 : dirDot Φ (cvec r) = (1 - a : ℝ) * dirDot Φ (cvec k) + (-y : ℝ) * dirDot Φ (cvec K) := by
    rw [hr, (l _ _ 0).2.1, (l _ 0 _).2.2.2, (l _ 0 _).2.2.2]
  have d2 : dirDot Φ (cvec s) = (-a : ℝ) * dirDot Φ (cvec k) + (1 - y : ℝ) * dirDot Φ (cvec K) := by
    rw [hs, (l _ _ 0).2.1, (l _ 0 _).2.2.2, (l _ 0 _).2.2.2]
  have D1 : ∀ w, LC.dot w r = (1 - a) * LC.dot w k + (-y) * LC.dot w K := fun w => by
    simp only [LC.dot, r, inner_add_right, inner_smul_right]; ring
  have D2 : ∀ w, LC.dot w s = (-a) * LC.dot w k + (1 - y) * LC.dot w K := fun w => by
    simp only [LC.dot, s, inner_add_right, inner_smul_right]; ring
  have sy : ∀ v w, LC.dot v w = LC.dot w v := fun v w => by simp only [LC.dot, real_inner_comm]; ring
  have e1 : ∀ A B, axDot Φ A B (cvec r) = (1 - a : ℝ) * axDot Φ A B (cvec k) + (-y : ℝ) * axDot Φ A B (cvec K) := fun A B => by
    unfold axDot; rw [hr, (axM_lin A B 0 _ _ _ _).1, add_mul, smul_mul_assoc, smul_mul_assoc, Matrix.trace_add, Matrix.trace_smul,
      Matrix.trace_smul, smul_eq_mul, smul_eq_mul]; ring
  have e2 : ∀ A B, axDot Φ A B (cvec s) = (-a : ℝ) * axDot Φ A B (cvec k) + (1 - y : ℝ) * axDot Φ A B (cvec K) := fun A B => by
    unfold axDot; rw [hs, (axM_lin A B 0 _ _ _ _).1, add_mul, smul_mul_assoc, smul_mul_assoc, Matrix.trace_add, Matrix.trace_smul,
      Matrix.trace_smul, smul_eq_mul, smul_eq_mul]; ring
  have e3 : ∀ A B, axDot Φ A (cvec r) B = (1 - a : ℝ) * axDot Φ A (cvec k) B + (-y : ℝ) * axDot Φ A (cvec K) B := fun A B => by
    unfold axDot; rw [hr, (axM_lin A 0 B _ _ _ _).2, add_mul, smul_mul_assoc, smul_mul_assoc, Matrix.trace_add, Matrix.trace_smul,
      Matrix.trace_smul, smul_eq_mul, smul_eq_mul]; ring
  have e4 : ∀ A B, axDot Φ A (cvec s) B = (-a : ℝ) * axDot Φ A (cvec k) B + (1 - y : ℝ) * axDot Φ A (cvec K) B := fun A B => by
    unfold axDot; rw [hs, (axM_lin A 0 B _ _ _ _).2, add_mul, smul_mul_assoc, smul_mul_assoc, Matrix.trace_add, Matrix.trace_smul,
      Matrix.trace_smul, smul_eq_mul, smul_eq_mul]; ring
  have hv : (y : ℂ) = (1 - (a : ℂ)) * u := by rw [hy]; push_cast; ring
  have rs : LC.dot r s = (1 - a) * ((-a) * LC.dot k k + (1 - y) * LC.dot k K) + (-y) * ((-a) * LC.dot k K + (1 - y) * LC.dot K K) := by
    rw [D2 r, sy r k, sy r K, D1 k, D1 K, sy K k]; ring
  constructor <;> unfold shiftC <;> rw [vPoly_vCof hv] <;>
    simp only [dB1, dB2, diracN1, diracN2, rs, d1, d2, sy s K, D1, D2, e1, e2, e3, e4, sy K k, sy P K, sy P k] <;> push_cast <;> ring

/-- **[P5.G.d-v.d9]** The contraction `lᵃ lᵇ → gᵃᵇ` of the two numerators, `r·s → d = 4 - 2ε`. -/
noncomputable def ctr1 (ε : ℂ) (K : LC) (Φ : Matrix (Fin 4) (Fin 4) ℂ) : ℂ := -2 * (1 - ε) ^ 3 * dirDot Φ (cvec K)

/-- **[P5.G.d-v.d10]** The same for the momentum mode. -/
noncomputable def ctr2 (ε : ℂ) (P K : LC) (Φ : Matrix (Fin 4) (Fin 4) ℂ) : ℂ :=
  (1 - ε) ^ 2 * (2 * LC.dot K P * dirDot Φ (cvec P) - LC.dot P P * dirDot Φ (cvec K))

/-- **[P5.G.d-v.d11]** The contraction of a form with the metric in light-cone components. -/
noncomputable def gSum (B : LC → LC → ℂ) : ℂ := B ⟨1, 0, 0⟩ ⟨0, 1, 0⟩ + B ⟨0, 1, 0⟩ ⟨1, 0, 0⟩ -
  B ⟨0, 0, EuclideanSpace.single 0 1⟩ ⟨0, 0, EuclideanSpace.single 0 1⟩ - B ⟨0, 0, EuclideanSpace.single 1 1⟩ ⟨0, 0, EuclideanSpace.single 1 1⟩

/-- **[P5.G.d-v.20] The contraction.** `r·s` is a separate argument of the numerators and gives `d`; the axial terms cancel. -/
theorem contraction (ε : ℂ) (P K : LC) (Φ : Matrix (Fin 4) (Fin 4) ℂ) :
    gSum (fun r s => diracN1 ε 0 K r s Φ) + (4 - 2 * ε) * (diracN1 ε 1 K ⟨0, 0, 0⟩ ⟨0, 0, 0⟩ Φ) = ctr1 ε K Φ ∧
    gSum (fun r s => diracN2 ε 0 P K r s Φ) + (4 - 2 * ε) * (diracN2 ε 1 P K ⟨0, 0, 0⟩ ⟨0, 0, 0⟩ Φ) = ctr2 ε P K Φ := by
  obtain ⟨p, hp⟩ : ∃ p, p = cvec ⟨1, 0, 0⟩ := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ p, p = cvec ⟨0, 1, 0⟩ := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ p, p = cvec ⟨0, 0, EuclideanSpace.single 0 1⟩ := ⟨_, rfl⟩
  obtain ⟨e', he'⟩ : ∃ p, p = cvec ⟨0, 0, EuclideanSpace.single 1 1⟩ := ⟨_, rfl⟩
  have z : cvec ⟨0, 0, 0⟩ = 0 := by rw [cvec_split]; simp
  have l := trace_gamma_dirDot Φ
  have l0 : dirDot Φ 0 = 0 := by unfold dirDot; simp
  have a0 : ∀ a b, axDot Φ a b 0 = 0 := fun a b => by unfold axDot axM; simp
  have sp : ∀ A : LC, cvec A = (A.plus : ℂ) • p + (A.minus : ℂ) • m + (((A.perp 0 : ℝ) : ℂ) • e + ((A.perp 1 : ℝ) : ℂ) • e') := fun A => by
    rw [hp, hm, he, he']; exact cvec_split A.plus A.minus A.perp
  have dv : ∀ A : LC, dirDot Φ (cvec A) = A.plus * dirDot Φ p + A.minus * dirDot Φ m + ((A.perp 0 : ℝ) * dirDot Φ e + (A.perp 1 : ℝ) * dirDot Φ e') :=
    fun A => by rw [sp A]; simp only [(l _ _ 0).2.1, (l _ 0 _).2.2.2]
  have ax2 : ∀ A b c, axDot Φ A b c = -axDot Φ A c b := fun A b c => by
    unfold axDot; rw [(axM_alt A c b).2.2.2.2, neg_mul, Matrix.trace_neg]; ring
  have ax3 : ∀ A b, axDot Φ A b b = 0 := fun A b => by unfold axDot; rw [(axM_alt A b b).2.1]; simp
  have axl : ∀ A B x y (α β : ℂ), axDot Φ A B (α • x + β • y) = α * axDot Φ A B x + β * axDot Φ A B y := fun A B x y α β => by
    unfold axDot; rw [(axM_lin A B 0 x y α β).1, add_mul, smul_mul_assoc, smul_mul_assoc, Matrix.trace_add, Matrix.trace_smul,
      Matrix.trace_smul, smul_eq_mul, smul_eq_mul]; ring
  have axP : ∀ A : LC, axDot Φ (cvec P) (cvec K) (cvec A) = A.plus * axDot Φ (cvec P) (cvec K) p + A.minus * axDot Φ (cvec P) (cvec K) m +
      ((A.perp 0 : ℝ) * axDot Φ (cvec P) (cvec K) e + (A.perp 1 : ℝ) * axDot Φ (cvec P) (cvec K) e') := fun A => by
    have h1 := axl (cvec P) (cvec K) ((A.plus : ℂ) • p + (A.minus : ℂ) • m) (((A.perp 0 : ℝ) : ℂ) • e + ((A.perp 1 : ℝ) : ℂ) • e') 1 1
    rw [one_smul, one_smul, ← sp A] at h1
    rw [h1, axl, axl]; ring
  have axPP := axP P
  rw [show axDot Φ (cvec P) (cvec K) (cvec P) = 0 by unfold axDot; rw [(axM_alt _ _ 0).2.2.1]; simp] at axPP
  have i0 : ∀ v : EuclideanSpace ℝ (Fin 2), inner ℝ v (EuclideanSpace.single 0 1) = v 0 ∧ inner ℝ v (EuclideanSpace.single 1 1) = v 1 ∧
      inner ℝ (EuclideanSpace.single 0 1) v = v 0 ∧ inner ℝ (EuclideanSpace.single 1 1) v = v 1 := fun v => by
    simp [EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right]
  have i2 : ∀ v w : EuclideanSpace ℝ (Fin 2), inner ℝ v w = v 0 * w 0 + v 1 * w 1 := fun v w => by
    simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]
  constructor
  · simp only [gSum, diracN1, ctr1, z, l0, a0, ← hp, ← hm, ← he, ← he', ax3, LC.dot, i0, inner_zero_left, inner_zero_right]
    rw [ax2 (cvec K) m p, dv K]; push_cast; ring
  · simp only [gSum, diracN2, ctr2, z, l0, a0, ← hp, ← hm, ← he, ← he', ax3, LC.dot, i0, inner_zero_right]
    rw [ax2 (cvec K) m p, ax2 (cvec P) m p, dv K, dv P, i2, i2]; push_cast
    linear_combination (1 - ε) * axPP

/-! ### The closed form -/

/-- **[P5.G.d-v.d12]** The coefficients of `J₀, J₁, J₂` from the numerator on the simplex and the contraction. -/
noncomputable def covB (c : Fin 3 → Fin 3 → ℂ) (n ε κ Q2 : ℂ) : Fin 3 → ℂ := fun j =>
  -(1 - 2 * ε) * c 0 j + ε * (c 1 j + c 2 j / 2) - n / 4 * (![κ, Q2 - κ, 0] : Fin 3 → ℂ) j

/-- **[P5.G.d-v.d13]** `ε` times the closed form, without `Γ(1+ε) B(1-ε, 1-ε)`. -/
noncomputable def covW (b : Fin 3 → ℂ) (κ Q2 : ℝ) (ε : ℂ) : ℂ := ∑ j : Fin 3, b j * vJ κ Q2 j ε

section old

variable {X q K h : ℝ} {v : EuclideanSpace ℝ (Fin 2)}

/-- **[P5.G.d-v.21] The `γ⁻` component, metric mode: the closed form is the proved one** [P5.V.1.X10.d15]. -/
theorem covW_metric (c ε : ℂ) (hv : ‖v‖ ^ 2 = 2 * K * h) (hκ : 0 < gKap X q K h) (hQ : 0 < 2 * X * q) :
    covW (covB (shiftC (dB1 ε ⟨K, h, v⟩ (c • ((1 / 2 : ℂ) • DiracModel4.γ (cvec ⟨1, 0, 0⟩)))) ⟨X + K, h - q, v⟩ ⟨K, h, v⟩)
        (ctr1 ε ⟨K, h, v⟩ (c • ((1 / 2 : ℂ) • DiracModel4.γ (cvec ⟨1, 0, 0⟩)))) ε (gKap X q K h : ℝ) (2 * X * q : ℝ))
      (gKap X q K h) (2 * X * q) ε * ((X : ℂ) + K) ^ 2 =
    c * vW (vcA ε X q K h) (vnA ε X) (vwA ε X q K h) ε (gKap X q K h) (2 * X * q) (2 * K * h) := by
  have r0 := vJ_succ hκ hQ 0 ε
  have r1 := vJ_succ hκ hQ 1 ε
  unfold covW vW
  generalize (((2 * X * q : ℝ) : ℂ)) ^ (-ε) = Y at *
  simp only [Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two, zero_add, one_add_one_eq_two] at *
  generalize vJ (gKap X q K h) (2 * X * q) 0 ε = J0 at *
  generalize vJ (gKap X q K h) (2 * X * q) 1 ε = J1 at *
  generalize vJ (gKap X q K h) (2 * X * q) 2 ε = J2 at *
  simp only [covB, shiftC, vCof, dB1, (diracN_gammaMinus ε c _ ⟨0, 0, 0⟩ _ _ _).1, ctr1, dirDot_vector, g_cvec, virtN1, LC.dot, inner_zero_right,
    real_inner_self_eq_norm_sq, hv, vcA, vnA, vwA, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, gKap] at *
  push_cast at *
  linear_combination (c * (h * (K + X) * (ε - 1) * (K + 2 * X * ε + X) / 2)) * r0 + (c * (-K ^ 2 * (ε - 1) * (h + q) / 2)) * r1

/-- **[P5.G.d-v.22] The `γ⁻` component, momentum mode: the closed form is the proved one,** with the sign of [P5.V.1.X5.d6]. -/
theorem covW_momenta (Pp Pm : ℝ) (c ε : ℂ) (hv : ‖v‖ ^ 2 = 2 * K * h) (hκ : 0 < gKap X q K h) (hQ : 0 < 2 * X * q) :
    -covW (covB (shiftC (dB2 ε ⟨Pp, Pm, 0⟩ ⟨K, h, v⟩ (c • ((1 / 2 : ℂ) • DiracModel4.γ (cvec ⟨1, 0, 0⟩)))) ⟨X + K, h - q, v⟩ ⟨K, h, v⟩)
        (ctr2 ε ⟨Pp, Pm, 0⟩ ⟨K, h, v⟩ (c • ((1 / 2 : ℂ) • DiracModel4.γ (cvec ⟨1, 0, 0⟩)))) ε (gKap X q K h : ℝ) (2 * X * q : ℝ))
      (gKap X q K h) (2 * X * q) ε * ((X : ℂ) + K) ^ 2 =
    c * vW (vcB Pp Pm ε X q K h) (vnB Pp Pm ε X K) (vwB Pp Pm ε X q K h) ε (gKap X q K h) (2 * X * q) (2 * K * h) := by
  have r0 := vJ_succ hκ hQ 0 ε
  have r1 := vJ_succ hκ hQ 1 ε
  unfold covW vW
  generalize (((2 * X * q : ℝ) : ℂ)) ^ (-ε) = Y at *
  simp only [Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two, zero_add, one_add_one_eq_two] at *
  generalize vJ (gKap X q K h) (2 * X * q) 0 ε = J0 at *
  generalize vJ (gKap X q K h) (2 * X * q) 1 ε = J1 at *
  generalize vJ (gKap X q K h) (2 * X * q) 2 ε = J2 at *
  simp only [covB, shiftC, vCof, dB2, (diracN_gammaMinus ε c _ _ _ _ _).2, ctr2, dirDot_vector, g_cvec, virtN2, LC.dot, inner_zero_right,
    inner_zero_left, real_inner_self_eq_norm_sq, hv, vcB, vnB, vwB, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, gKap] at *
  push_cast at *
  linear_combination (c * (-K * Pm * (K + X) * (ε - 1) * (K * Pm + Pm * X + Pp * h) / 2)) * r0 +
    (c * (K ^ 2 * Pm * (ε - 1) * (K * Pm + Pm * X + Pp * h + Pp * q) / 2)) * r1

end old

end DISFact.NonVac
