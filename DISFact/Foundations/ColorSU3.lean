import DISFact.Foundations.Color

/-!
# Chapter 1 — Foundations: SU(3) colour algebra (Agent N, F2)

The colour factors needed by the one-loop graph values (`NOTES/plan-wave3.md`, decision 1B), with
FeynCalc's `SUNSimplify` as the reference for the conventions:

* `T^a = λ^a/2` with the Gell-Mann matrices `λ^a` (explicit, `gellMann`), packaged as
  `SUNGenerators 3` (`su3`, [F2.3]);
* `f^{abc} = −2i tr([T^a, T^b] T^c)` ([F1.C7]), so `[T^a, T^b] = i f^{abc} T^c` ([F2.6]) and
  `f^{123} = 1` ([F2.7]) as in FeynCalc's `SUNF[1, 2, 3]`;
* `C_F = 4/3`, `C_A = 3`, `T_F = 1/2` ([F1.C1]–[F1.C5]);
* the identities of one-loop colour factors:
  `T^a T^a = C_F 1` ([F2.8]), `f^{acd} f^{bcd} = C_A δ^{ab}` ([F2.9]),
  `tr(T^a T^b) = T_F δ^{ab}` ([F2.10]), `T^b T^a T^b = (C_F − C_A/2) T^a` ([F2.5], [F2.11]).

The SU(N) identities are proved for any normalized generators (`SUNGenerators N`, N ≥ 2) and
specialised to the explicit `su3` (decision Q17: SU(3) now, SU(N_c) later).
-/

namespace DISFact

open Matrix BigOperators Complex

namespace SUNGenerators

variable {N : ℕ} (G : SUNGenerators N)

/-- **[F2.4]** `C_F − C_A/2 = −1/(2N)`. -/
theorem colorCF_sub_half_colorCA (hN : 1 ≤ N) :
    colorCF N - colorCA N / 2 = -1 / (2 * N) := by
  have hN0 : (N : ℚ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  simp only [colorCF, colorCA]
  field_simp
  ring

/-- **[F2.5] `T^b T^a T^b = (C_F − C_A/2) T^a`** for normalized SU(N) generators. -/
theorem sum_mul_gen_mul (hN : 2 ≤ N) (a : Fin (N ^ 2 - 1)) :
    ∑ b, G.t b * G.t a * G.t b = ((colorCF N - colorCA N / 2 : ℚ) : ℂ) • G.t a := by
  have hN1 : 1 ≤ N := by omega
  rw [G.sum_mul_mul hN1, G.traceless, zero_smul, zero_sub, colorCF_sub_half_colorCA hN1,
    smul_neg, smul_smul, ← neg_smul]
  congr 1
  push_cast
  ring

/-- **[F2.6] Commutator** `[T^a, T^b] = i ∑_c f^{abc} T^c`. -/
theorem comm_eq (hN : 1 ≤ N) (a b : Fin (N ^ 2 - 1)) :
    G.t a * G.t b - G.t b * G.t a = ∑ c, (I * G.structConst a b c) • G.t c := by
  have h := G.expand hN (G.t a * G.t b - G.t b * G.t a)
  rw [Matrix.trace_sub, Matrix.trace_mul_comm (G.t a), sub_self, zero_div, zero_smul,
    add_zero] at h
  rw [h]
  refine Finset.sum_congr rfl fun c _ => ?_
  congr 1
  simp only [structConst]
  ring_nf
  rw [I_sq]
  ring

/-- **[F2.6a]** The structure constants are cyclic: `f^{abc} = f^{bca}`. -/
theorem structConst_cyclic (a b c : Fin (N ^ 2 - 1)) :
    G.structConst a b c = G.structConst b c a := by
  simp only [structConst, sub_mul, Matrix.trace_sub]
  rw [Matrix.trace_mul_cycle (G.t b) (G.t c) (G.t a),
    Matrix.trace_mul_cycle (G.t c) (G.t b) (G.t a), Matrix.trace_mul_cycle (G.t a) (G.t c) (G.t b)]

/-- **[F2.6b]** The structure constants are antisymmetric: `f^{bac} = −f^{abc}`. -/
theorem structConst_swap (a b c : Fin (N ^ 2 - 1)) :
    G.structConst b a c = -G.structConst a b c := by
  simp only [structConst]
  rw [← neg_sub (G.t a * G.t b), Matrix.neg_mul, Matrix.trace_neg]
  ring

end SUNGenerators

/-! ### The Gell-Mann matrices -/

namespace SU3

/-- **[F2.1] The Gell-Mann matrices** `λ¹, …, λ⁸` (indices `0, …, 7`). -/
noncomputable def gellMann : Fin 8 → Matrix (Fin 3) (Fin 3) ℂ :=
  ![!![0, 1, 0; 1, 0, 0; 0, 0, 0],
    !![0, -I, 0; I, 0, 0; 0, 0, 0],
    !![1, 0, 0; 0, -1, 0; 0, 0, 0],
    !![0, 0, 1; 0, 0, 0; 1, 0, 0],
    !![0, 0, -I; 0, 0, 0; I, 0, 0],
    !![0, 0, 0; 0, 0, 1; 0, 1, 0],
    !![0, 0, 0; 0, 0, -I; 0, I, 0],
    !![1 / √3, 0, 0; 0, 1 / √3, 0; 0, 0, -2 / √3]]

/-- **[F2.2] The SU(3) generators** `T^a = λ^a/2` in the fundamental representation. -/
noncomputable def T (a : Fin 8) : Matrix (Fin 3) (Fin 3) ℂ := (1 / 2 : ℂ) • gellMann a

/-- **[F2.2.aux]** `(√3)² = 3` in `ℂ`. -/
theorem sqrt3_sq : ((√3 : ℝ) : ℂ) ^ 2 = 3 := by
  rw [← ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num

/-- **[F2.2.aux]** `conj (1/√3) = 1/√3`. -/
theorem star_inv_sqrt3 : (starRingEnd ℂ) (1 / ((√3 : ℝ) : ℂ)) = 1 / ((√3 : ℝ) : ℂ) := by
  simp [Complex.conj_ofReal]

/-- **[F2.2.aux]** `√3 ≠ 0` in `ℂ`. -/
theorem sqrt3_ne_zero : ((√3 : ℝ) : ℂ) ≠ 0 := by
  exact_mod_cast (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)).ne'

/-- **[F2.2.aux]** The `Fin 3 → Fin 3` cast of `Fin (3 ^ 2 - 1)` to `Fin 8`. -/
theorem three_sq_sub_one : 3 ^ 2 - 1 = 8 := by norm_num

/-- **[F2.2.aux]** The Gell-Mann matrices are Hermitian. -/
theorem gellMann_isHermitian (a : Fin 8) : (gellMann a).IsHermitian := by
  rw [Matrix.IsHermitian]
  ext i j
  fin_cases a <;> fin_cases i <;> fin_cases j <;>
    simp [gellMann, Matrix.conjTranspose_apply, Complex.conj_ofReal]

/-- **[F2.2.aux]** The Gell-Mann matrices are traceless. -/
theorem gellMann_trace (a : Fin 8) : (gellMann a).trace = 0 := by
  fin_cases a <;> simp [gellMann, Matrix.trace, Fin.sum_univ_three] <;> ring

/-- **[F2.2.aux]** `tr(λ^a λ^b) = 2 δ^{ab}`. -/
theorem gellMann_trace_mul (a b : Fin 8) :
    (gellMann a * gellMann b).trace = if a = b then 2 else 0 := by
  have h3 := sqrt3_sq
  have h3' := sqrt3_ne_zero
  fin_cases a <;> fin_cases b <;>
    simp [gellMann, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_three] <;>
    field_simp <;> ring_nf <;> simp [h3, I_sq] <;> norm_num

/-- **[F2.2.aux]** `tr(T^a T^b) = ½ δ^{ab}`. -/
theorem T_trace_mul (a b : Fin 8) :
    (T a * T b).trace = if a = b then (colorTF : ℂ) else 0 := by
  simp only [T, smul_mul_assoc, mul_smul_comm, Matrix.trace_smul, smul_smul,
    gellMann_trace_mul, smul_eq_mul, colorTF]
  split_ifs <;> push_cast <;> ring

/-- **[F2.3] The explicit SU(3) generators** `T^a = λ^a/2` as normalized generators. -/
noncomputable def su3 : SUNGenerators 3 where
  t a := T (Fin.cast three_sq_sub_one a)
  herm a := by
    have h := gellMann_isHermitian (Fin.cast three_sq_sub_one a)
    rw [Matrix.IsHermitian] at h ⊢
    rw [T, Matrix.conjTranspose_smul, h]
    congr 1
    simp
  traceless a := by simp [T, Matrix.trace_smul, gellMann_trace]
  normalized a b := by
    rw [T_trace_mul]
    simp only [(Fin.cast_injective three_sq_sub_one).eq_iff]

/-- **[F2.3.aux]** Numerals in `Fin (3 ^ 2 − 1)`. -/
instance : NeZero (3 ^ 2 - 1) := ⟨by norm_num⟩

/-- **[F2.3]** The generators of `su3` are the `T^a`. -/
@[simp] theorem su3_t (a : Fin (3 ^ 2 - 1)) : su3.t a = T (Fin.cast three_sq_sub_one a) := rfl

/-- **[F2.7]** Normalization check against FeynCalc: `f^{123} = 1` (indices `0, 1, 2`). -/
theorem structConst_123 : su3.structConst 0 1 2 = 1 := by
  simp only [SUNGenerators.structConst, su3_t, T]
  simp [gellMann, Matrix.trace, Fin.sum_univ_three, Fin.cast]
  ring_nf
  simp [I_sq]

/-- **[F2.7]** Normalization check against FeynCalc: `f^{147} = 1/2` (indices `0, 3, 6`). -/
theorem structConst_147 : su3.structConst 0 3 6 = 1 / 2 := by
  simp only [SUNGenerators.structConst, su3_t, T]
  simp [gellMann, Matrix.trace, Fin.sum_univ_three, Fin.cast]
  ring_nf
  simp [I_sq]
  ring

/-- **[F2.8] `T^a T^a = C_F 1 = (4/3) 1`** for SU(3). -/
theorem casimir_fundamental : ∑ a, su3.t a * su3.t a = (4 / 3 : ℂ) • 1 := by
  rw [su3.casimir_fundamental (by norm_num), colorCF_three]
  push_cast; ring_nf

/-- **[F2.9] `f^{acd} f^{bcd} = C_A δ^{ab} = 3 δ^{ab}`** for SU(3). -/
theorem casimir_adjoint (a b : Fin (3 ^ 2 - 1)) :
    ∑ c, ∑ e, su3.structConst a c e * su3.structConst b c e = if a = b then 3 else 0 := by
  rw [su3.casimir_adjoint (by norm_num), colorCA_three]
  push_cast; rfl

/-- **[F2.10] `tr(T^a T^b) = T_F δ^{ab} = ½ δ^{ab}`** for SU(3). -/
theorem trace_mul (a b : Fin (3 ^ 2 - 1)) :
    (su3.t a * su3.t b).trace = if a = b then 1 / 2 else 0 := by
  rw [su3.normalized]; simp [colorTF]

/-- **[F2.11] `T^b T^a T^b = (C_F − C_A/2) T^a = −(1/6) T^a`** for SU(3). -/
theorem sum_mul_gen_mul (a : Fin (3 ^ 2 - 1)) :
    ∑ b, su3.t b * su3.t a * su3.t b = (-1 / 6 : ℂ) • su3.t a := by
  rw [su3.sum_mul_gen_mul (by norm_num), colorCF_three, colorCA_three]
  norm_num

/-- **[F2.12] Colour factor of a quark loop with two gluons**, `tr(T^a T^a) = C_F N_c = 4`
(sum over `a`; the `γ* g → q q̄` colour factor before the `1/(N_c² − 1)` average is
`T_F δ^{aa} = 4`). -/
theorem sum_trace_mul_self : ∑ a, (su3.t a * su3.t a).trace = 4 := by
  rw [← Matrix.trace_sum, casimir_fundamental, Matrix.trace_smul, Matrix.trace_one]
  simp

end SU3

end DISFact
