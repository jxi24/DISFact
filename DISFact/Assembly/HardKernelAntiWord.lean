import DISFact.Assembly.UVCrossedRev
import DISFact.Assembly.HardKernelRegionRealWord

/-!
# Reversal of contracted Dirac words (P4.h13.c)

`cjM` [R.15a.3.p2.v140] is the charge conjugation `M ↦ C Mᵀ C`. It reverses a product of slashes up to the sign `(−1)^{n+1}`, and it
keeps the trace against one slash. Here it is shown to commute with the `d`-dimensional contraction `γ^a M γ_a` of every label-free
word `M` [N.U3], and with the nested and the crossed contraction of two pairs. So a word with an odd number of slashes and the reversed word
have the same trace against the external momentum, in every complex `d`.
-/

namespace DISFact.HardKernelAnti

open DiracModel4

/-- **[P4.h13.c1]** The product of the slashes of a list of vectors. -/
noncomputable def sl (l : List (Fin 4 → ℂ)) : Matrix (Fin 4) (Fin 4) ℂ := (l.map fun v => γ v).prod

theorem sl_nil : sl [] = 1 := rfl

theorem sl_cons (x : Fin 4 → ℂ) (l : List (Fin 4 → ℂ)) : sl (x :: l) = γ x * sl l := by simp [sl]

theorem sl_append (l l' : List (Fin 4 → ℂ)) : sl (l ++ l') = sl l * sl l' := by simp [sl]

theorem sl_snoc (x : Fin 4 → ℂ) (l : List (Fin 4 → ℂ)) : sl (l ++ [x]) = sl l * γ x := by simp [sl]

/-- **[P4.h13.c2]** Charge conjugation reverses a word of `n` slashes, with the sign `(−1)^{n+1}`. -/
theorem cjM_sl (l : List (Fin 4 → ℂ)) : cjM (sl l) = (-1 : ℂ) ^ (l.length + 1) • sl l.reverse := by
  induction l with
  | nil =>
    change C * (1 : Matrix (Fin 4) (Fin 4) ℂ).transpose * C = _
    rw [Matrix.transpose_one, mul_one, C_mul_C_eq]
    simp [sl]
  | cons x l ih =>
    rw [sl_cons, cjM_mul, cjM_slash, ih, List.reverse_cons, sl_snoc, List.length_cons, pow_succ _ (l.length + 1), smul_mul_assoc,
      mul_neg_one, neg_smul]

/-- **[P4.h13.c3]** The contraction `γ^a M γ_a` in `d` dimensions on the reversed interior, the recursion [N.U3]. -/
noncomputable def swRev (d : ℂ) : List (Fin 4 → ℂ) → Matrix (Fin 4) (Fin 4) ℂ
  | [] => d • 1
  | x :: R => (2 : ℂ) • (γ x * sl R.reverse) - swRev d R * γ x

/-- **[P4.h13.c3]** The contraction `γ^a M γ_a` of a word `M` in `d` dimensions. -/
noncomputable def sw (d : ℂ) (M : List (Fin 4 → ℂ)) : Matrix (Fin 4) (Fin 4) ℂ := swRev d M.reverse

theorem sw_nil (d : ℂ) : sw d [] = d • 1 := rfl

/-- **[P4.h13.c3]** The recursion at the last slash. -/
theorem sw_snoc (d : ℂ) (M : List (Fin 4 → ℂ)) (x : Fin 4 → ℂ) :
    sw d (M ++ [x]) = (2 : ℂ) • (γ x * sl M) - sw d M * γ x := by
  simp [sw, swRev]

/-- **[P4.h13.c4]** The recursion at the first slash. An anticommutator is a number, so both recursions define the same contraction. -/
theorem sw_cons (d : ℂ) (x : Fin 4 → ℂ) (M : List (Fin 4 → ℂ)) :
    sw d (x :: M) = (2 : ℂ) • (sl M * γ x) - γ x * sw d M := by
  induction M using List.reverseRecOn with
  | nil =>
    have h := sw_snoc d [] x
    rw [List.nil_append] at h
    rw [h, sw_nil, sl_nil, mul_one, one_mul, smul_mul_assoc, one_mul, mul_smul_comm, mul_one]
  | append_singleton M y ih =>
    have hc : (γ x * γ y + γ y * γ x) * sl M = sl M * (γ x * γ y + γ y * γ x) := by
      rw [anticomm]
      exact Algebra.commutes _ _
    rw [show x :: (M ++ [y]) = (x :: M) ++ [y] from rfl, sw_snoc, ih, sw_snoc, sl_cons, sl_snoc]
    simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, mul_assoc]
    simp only [add_mul, mul_add, mul_assoc] at hc
    have hc' : γ y * (γ x * sl M) = sl M * (γ x * γ y) + sl M * (γ y * γ x) - γ x * (γ y * sl M) := by
      rw [← hc]; abel
    rw [hc']
    module

/-- **[P4.h13.c5] Charge conjugation commutes with the contraction:** for a word of `n` slashes, up to the sign `(−1)^{n+1}`. -/
theorem cjM_sw (d : ℂ) (M : List (Fin 4 → ℂ)) : cjM (sw d M) = (-1 : ℂ) ^ (M.length + 1) • sw d M.reverse := by
  induction M using List.reverseRecOn with
  | nil =>
    have h := cjM_sl []
    rw [sl_nil] at h
    rw [sw_nil, map_smul, h, List.reverse_nil, sl_nil, sw_nil, smul_comm]
  | append_singleton M x ih =>
    rw [sw_snoc, map_sub, map_smul, cjM_mul, cjM_mul, cjM_slash, ih, cjM_sl, List.reverse_append, List.reverse_singleton,
      List.singleton_append, sw_cons, List.length_append, List.length_singleton, pow_succ _ (M.length + 1)]
    simp only [smul_mul_assoc, mul_smul_comm, mul_neg_one, neg_smul, smul_sub]
    module

/-- **[P4.h13.c6]** One contracted pair between label-free words, `n` slashes in all: the conjugate is the reversed word. -/
theorem cjM_pair (d : ℂ) (L M R : List (Fin 4 → ℂ)) :
    cjM (sl L * sw d M * sl R) =
      (-1 : ℂ) ^ (L.length + M.length + R.length + 1) • (sl R.reverse * sw d M.reverse * sl L.reverse) := by
  rw [cjM_mul, cjM_mul, cjM_sl, cjM_sl, cjM_sw]
  simp only [smul_mul_assoc, mul_smul_comm, mul_neg, smul_smul, neg_neg, mul_assoc]
  congr 1
  ring

/-- **[P4.h13.c7]** Two nested pairs [P4.h13.reg.c1.d2]. -/
theorem cjM_nestMat (d : ℂ) (a b c : Fin 4 → ℂ) :
    cjM (RegionReal.nestMat d a b c) = RegionReal.nestMat d c b a := by
  have h : γ b * (γ a * γ c) + γ b * (γ c * γ a) = γ a * (γ c * γ b) + γ c * (γ a * γ b) := by
    rw [← mul_add, anticomm, ← mul_assoc, ← mul_assoc, ← add_mul, anticomm]
    exact (Algebra.commutes _ _).symm
  have h' : γ b * (γ a * γ c) = γ a * (γ c * γ b) + γ c * (γ a * γ b) - γ b * (γ c * γ a) := by
    rw [← h]; abel
  have e : ∀ x y z : Fin 4 → ℂ, cjM (γ x * (γ y * γ z)) = γ z * (γ y * γ x) := fun x y z => by
    rw [← mul_assoc, cjM_three, mul_assoc]
  simp only [RegionReal.nestMat, map_smul, map_add, map_sub, e]
  rw [h']
  module

/-- **[P4.h13.c7]** Two crossed pairs [R.15a.3.p2.v94c], without the regulated part. -/
theorem cjM_crossMat_zero (d : ℂ) (a b c : Fin 4 → ℂ) : cjM (crossMat d 0 c b a) = crossMat d 0 a b c := by
  rw [cjM_crossMat, zero_mul, zero_smul, add_zero]

/-- **[P4.h13.c8]** The trace against the external momentum: a matrix and its conjugate give the same number. -/
theorem trace_eq_of_cjM {M N : Matrix (Fin 4) (Fin 4) ℂ} (h : cjM M = N) (v : Fin 4 → ℂ) :
    Matrix.trace (N * γ v) = Matrix.trace (M * γ v) := by
  rw [← h, trace_cjM_mul_slash]

end DISFact.HardKernelAnti
