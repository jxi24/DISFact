import DISFact.Foundations.ColorSU3

/-!
# Chapter 1 — Foundations: colour invariance of the four-gluon structure (Agent N)

Follow-up to [F2.13]–[F2.15] (lead request, 2026-12-03): the colour structures
`C(a, b, c, d) = Σ_e f^{abe} f^{cde}` of the four-gluon vertex are invariant tensors, all four
labels in the adjoint. The proof uses that the adjoint matrix `R(U)` is orthogonal ([F2.16]) and the
partial invariance `Σ_{ab} R_{aa'} R_{bb'} f^{abe} = Σ_{e'} R_{ee'} f^{a'b'e'}` ([F2.17]).
-/

namespace DISFact

open Matrix BigOperators

namespace SUNGenerators

variable {N : ℕ} (G : SUNGenerators N)

/-- **[F2.16.aux]** `tr(X Y)` for `X = Σ α_a T^a`, `Y = Σ β_b T^b` is `½ Σ_a α_a β_a`. -/
theorem trace_sum_mul_sum (α β : Fin (N ^ 2 - 1) → ℂ) :
    ((∑ a, α a • G.t a) * (∑ b, β b • G.t b)).trace = (1 / 2) * ∑ a, α a * β a := by
  simp only [Finset.sum_mul, Finset.mul_sum, Matrix.trace_sum, smul_mul_assoc, mul_smul_comm,
    Matrix.trace_smul, G.normalized, smul_eq_mul, mul_ite, mul_zero, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, colorTF]
  push_cast
  refine Finset.sum_congr rfl fun a _ => by ring

/-- **[F2.16] The adjoint matrix is orthogonal:** `Σ_a R_{ab} R_{ac} = δ_{bc}` for unitary `U`. -/
theorem adj_orthogonal (hN : 1 ≤ N) {U : Matrix (Fin N) (Fin N) ℂ} (hU : U * Uᴴ = 1)
    (b c : Fin (N ^ 2 - 1)) :
    ∑ a, G.adj U a b * G.adj U a c = if b = c then 1 else 0 := by
  have hU' : Uᴴ * U = 1 := mul_eq_one_comm.1 hU
  have h : ((U * G.t b * Uᴴ) * (U * G.t c * Uᴴ)).trace = (G.t b * G.t c).trace := by
    have e : (U * G.t b * Uᴴ) * (U * G.t c * Uᴴ) = U * (G.t b * G.t c) * Uᴴ := by
      calc (U * G.t b * Uᴴ) * (U * G.t c * Uᴴ) = U * G.t b * (Uᴴ * U) * G.t c * Uᴴ := by
            simp only [mul_assoc]
        _ = _ := by rw [hU', mul_one]; simp only [mul_assoc]
    rw [e, Matrix.trace_mul_comm, ← mul_assoc, hU', one_mul]
  rw [G.conj_gen hN hU, G.conj_gen hN hU, G.trace_sum_mul_sum, G.normalized] at h
  by_cases hbc : b = c
  · rw [if_pos hbc] at h ⊢; simp only [colorTF] at h; push_cast at h; linear_combination 2 * h
  · rw [if_neg hbc] at h ⊢; linear_combination 2 * h

/-- **[F2.16]** `R(U†)_{e'e} = R(U)_{ee'}`. -/
theorem adj_conjTranspose (U : Matrix (Fin N) (Fin N) ℂ) (e e' : Fin (N ^ 2 - 1)) :
    G.adj Uᴴ e' e = G.adj U e e' := by
  unfold SUNGenerators.adj
  rw [conjTranspose_conjTranspose]
  refine congrArg (2 * ·) ?_
  calc (G.t e' * (Uᴴ * G.t e * U)).trace = ((G.t e' * Uᴴ) * (G.t e * U)).trace := by
        simp only [Matrix.mul_assoc]
    _ = ((G.t e * U) * (G.t e' * Uᴴ)).trace := Matrix.trace_mul_comm _ _
    _ = (G.t e * (U * G.t e' * Uᴴ)).trace := by simp only [Matrix.mul_assoc]

/-- **[F2.17] Partial invariance of the structure constants:**
`Σ_{a,b} R_{aa'} R_{bb'} f^{abe} = Σ_{e'} R_{ee'} f^{a'b'e'}` for unitary `U`. -/
theorem structConst_partial (hN : 1 ≤ N) {U : Matrix (Fin N) (Fin N) ℂ} (hU : U * Uᴴ = 1)
    (a' b' e : Fin (N ^ 2 - 1)) :
    ∑ a, ∑ b, G.adj U a a' * G.adj U b b' * G.structConst a b e =
      ∑ e', G.adj U e e' * G.structConst a' b' e' := by
  have hU' : Uᴴ * U = 1 := mul_eq_one_comm.1 hU
  have hUh : Uᴴ * Uᴴᴴ = 1 := by rw [conjTranspose_conjTranspose, hU']
  have hf : ∀ a b c, G.structConst a b c = fTri (G.t a) (G.t b) (G.t c) := fun _ _ _ => rfl
  have hte : G.t e = U * (Uᴴ * G.t e * U) * Uᴴ := by
    simp only [Matrix.mul_assoc, hU, Matrix.mul_one]
    rw [← Matrix.mul_assoc, hU, Matrix.one_mul]
  calc ∑ a, ∑ b, G.adj U a a' * G.adj U b b' * G.structConst a b e
      = ∑ a, G.adj U a a' * ∑ b, G.adj U b b' * fTri (G.t a) (G.t b) (G.t e) := by
        simp only [hf, Finset.mul_sum]
        exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    _ = fTri (U * G.t a' * Uᴴ) (U * G.t b' * Uᴴ) (U * (Uᴴ * G.t e * U) * Uᴴ) := by
        simp only [fTri_sum_mid, fTri_sum_left, G.conj_gen hN hU, ← hte]
    _ = fTri (G.t a') (G.t b') (Uᴴ * G.t e * Uᴴᴴ) := by
        rw [fTri_conj hU, conjTranspose_conjTranspose]
    _ = ∑ e', G.adj U e e' * G.structConst a' b' e' := by
        rw [G.conj_gen hN hUh, ← fTri_sum_right]
        simp only [adj_conjTranspose, hf]

omit G in
/-- **[F2.18.aux]** Rotating three nested finite sums. -/
theorem sum3_rot {M : Type*} [AddCommMonoid M] {α β γ : Type*} [Fintype α] [Fintype β]
    [Fintype γ] (F : α → β → γ → M) :
    ∑ x, ∑ y, ∑ z, F x y z = ∑ z, ∑ x, ∑ y, F x y z := by
  calc ∑ x, ∑ y, ∑ z, F x y z = ∑ x, ∑ z, ∑ y, F x y z :=
        Finset.sum_congr rfl fun x _ => Finset.sum_comm
    _ = ∑ z, ∑ x, ∑ y, F x y z := Finset.sum_comm

/-- **[F2.18] The four-gluon colour structure is invariant:** with
`C(a, b, c, d) = Σ_e f^{abe} f^{cde}`, `Σ R_{aa'} R_{bb'} R_{cc'} R_{dd'} C(a, b, c, d) =
C(a', b', c', d')` for unitary `U`, all labels in the adjoint. -/
theorem quartic_invariant (hN : 1 ≤ N) {U : Matrix (Fin N) (Fin N) ℂ} (hU : U * Uᴴ = 1)
    (a' b' c' d' : Fin (N ^ 2 - 1)) :
    ∑ a, ∑ b, ∑ c, ∑ d, G.adj U a a' * G.adj U b b' * G.adj U c c' * G.adj U d d' *
      ∑ e, G.structConst a b e * G.structConst c d e =
      ∑ e, G.structConst a' b' e * G.structConst c' d' e := by
  set X : Fin (N ^ 2 - 1) → Fin (N ^ 2 - 1) → Fin (N ^ 2 - 1) → ℂ :=
    fun a b e => G.adj U a a' * G.adj U b b' * G.structConst a b e
  set Y : Fin (N ^ 2 - 1) → Fin (N ^ 2 - 1) → Fin (N ^ 2 - 1) → ℂ :=
    fun c d e => G.adj U c c' * G.adj U d d' * G.structConst c d e
  calc ∑ a, ∑ b, ∑ c, ∑ d, G.adj U a a' * G.adj U b b' * G.adj U c c' * G.adj U d d' *
        ∑ e, G.structConst a b e * G.structConst c d e
      = ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, X a b e * Y c d e := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
          Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun e _ => by simp only [X, Y]; ring
    _ = ∑ a, ∑ b, ∑ e, ∑ c, ∑ d, X a b e * Y c d e := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        exact sum3_rot _
    _ = ∑ e, ∑ a, ∑ b, ∑ c, ∑ d, X a b e * Y c d e := (sum3_rot _).trans rfl
    _ = ∑ e, (∑ a, ∑ b, X a b e) * (∑ c, ∑ d, Y c d e) := by
        refine Finset.sum_congr rfl fun e _ => ?_
        symm
        simp only [Finset.sum_mul]
        simp only [Finset.mul_sum]
    _ = ∑ e, (∑ x, G.adj U e x * G.structConst a' b' x) *
          (∑ y, G.adj U e y * G.structConst c' d' y) := by
        simp only [X, Y, G.structConst_partial hN hU]
    _ = ∑ e, ∑ x, ∑ y, G.adj U e x * G.adj U e y *
          (G.structConst a' b' x * G.structConst c' d' y) := by
        refine Finset.sum_congr rfl fun e _ => ?_
        simp only [Finset.sum_mul]
        simp only [Finset.mul_sum]
        exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
    _ = ∑ x, ∑ y, (∑ e, G.adj U e x * G.adj U e y) *
          (G.structConst a' b' x * G.structConst c' d' y) := by
        rw [sum3_rot (fun e x y => G.adj U e x * G.adj U e y *
          (G.structConst a' b' x * G.structConst c' d' y))]
        rw [← sum3_rot]
        simp only [Finset.sum_mul]
        rw [← sum3_rot]
    _ = ∑ e, G.structConst a' b' e * G.structConst c' d' e := by
        simp only [G.adj_orthogonal hN hU, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
          Finset.mem_univ, ite_true]

end SUNGenerators

end DISFact
