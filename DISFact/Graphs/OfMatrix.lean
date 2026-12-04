import DISFact.Graphs.CDR

/-!
# Chapter 3 — Dirac words for arbitrary 4 × 4 insertions (Agent N, follow-up to PR #15)

`ofMatrix M` ([N.F3]) is a `DiracWord` whose value is `M` in `DiracModelD.rules d` for **every**
`d` ([N.F4]), so an insertion matrix (G's `Term.ins`, Agent I's projectors) can sit inside a
fermion-line word, e.g. between the two `l̸_T` of a CDR pair ([N.D9]). It is the Clifford-basis
expansion `M = Σ_I ¼ tr(Γ̃_I M) Γ_I` over the 16 ordered products `Γ_I = γ_{μ₁} ⋯ γ_{μₖ}`
(`μ₁ < ⋯ < μₖ`, [N.F1]), with `Γ̃_I = Γ_I⁻¹` ([N.F2]). The word contains no sandwich, so its value
does not depend on `d`.

The explicit matrices `basisLit`, `dualLit` were computed numerically and are checked against the
products of Dirac matrices by Lean (`basisMat_eq`, `dualMat_eq`); completeness `Σ_I Γ̃_I(i,j)
Γ_I(k,l) = 4 δ_il δ_jk` is checked entry by entry ([N.F2c]).
-/

namespace DISFact

namespace Chain

namespace Clifford

open DiracModel4 Complex

/-- **[N.F1] The 16 index lists** `μ₁ < ⋯ < μₖ` of the Clifford basis. -/
def idx : Fin 16 → List (Fin 4) :=
  ![[], [0], [1], [2], [3], [0, 1], [0, 2], [0, 3], [1, 2], [1, 3], [2, 3], [0, 1, 2], [0, 1, 3],
    [0, 2, 3], [1, 2, 3], [0, 1, 2, 3]]

/-- **[N.F1] Clifford basis word** `Γ_I = e̸_{μ₁} ⋯ e̸_{μₖ}`. -/
noncomputable def basisWord (I : Fin 16) : DiracWord (Fin 4 → ℂ) :=
  DiracWord.prod ((idx I).map fun μ => DiracWord.slash (Pi.single μ 1))

/-- **[N.F1]** The matrix `Γ_I` (Dirac representation, `DiracModel4.γ`). -/
noncomputable def basisMat (I : Fin 16) : Matrix (Fin 4) (Fin 4) ℂ :=
  ((idx I).map fun μ => DiracModel4.γ (Pi.single μ 1)).prod

/-- **[N.F2] Dual basis** `Γ̃_I = Γ_I⁻¹ = η_{μₖ} γ_{μₖ} ⋯ η_{μ₁} γ_{μ₁}`. -/
noncomputable def dualMat (I : Fin 16) : Matrix (Fin 4) (Fin 4) ℂ :=
  ((idx I).reverse.map fun μ => η μ • DiracModel4.γ (Pi.single μ 1)).prod

/-- **[N.F2a]** Explicit `Γ_I`. -/
def basisLit : Fin 16 → Matrix (Fin 4) (Fin 4) ℂ :=
  ![!![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1],
    !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, -1, 0; 0, 0, 0, -1],
    !![0, 0, 0, 1; 0, 0, 1, 0; 0, -1, 0, 0; -1, 0, 0, 0],
    !![0, 0, 0, -I; 0, 0, I, 0; 0, I, 0, 0; -I, 0, 0, 0],
    !![0, 0, 1, 0; 0, 0, 0, -1; -1, 0, 0, 0; 0, 1, 0, 0],
    !![0, 0, 0, 1; 0, 0, 1, 0; 0, 1, 0, 0; 1, 0, 0, 0],
    !![0, 0, 0, -I; 0, 0, I, 0; 0, -I, 0, 0; I, 0, 0, 0],
    !![0, 0, 1, 0; 0, 0, 0, -1; 1, 0, 0, 0; 0, -1, 0, 0],
    !![-I, 0, 0, 0; 0, I, 0, 0; 0, 0, -I, 0; 0, 0, 0, I],
    !![0, 1, 0, 0; -1, 0, 0, 0; 0, 0, 0, 1; 0, 0, -1, 0],
    !![0, -I, 0, 0; -I, 0, 0, 0; 0, 0, 0, -I; 0, 0, -I, 0],
    !![-I, 0, 0, 0; 0, I, 0, 0; 0, 0, I, 0; 0, 0, 0, -I],
    !![0, 1, 0, 0; -1, 0, 0, 0; 0, 0, 0, -1; 0, 0, 1, 0],
    !![0, -I, 0, 0; -I, 0, 0, 0; 0, 0, 0, I; 0, 0, I, 0],
    !![0, 0, -I, 0; 0, 0, 0, -I; I, 0, 0, 0; 0, I, 0, 0],
    !![0, 0, -I, 0; 0, 0, 0, -I; -I, 0, 0, 0; 0, -I, 0, 0]]

/-- **[N.F2a]** Explicit `Γ̃_I`. -/
def dualLit : Fin 16 → Matrix (Fin 4) (Fin 4) ℂ :=
  ![!![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1],
    !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, -1, 0; 0, 0, 0, -1],
    !![0, 0, 0, -1; 0, 0, -1, 0; 0, 1, 0, 0; 1, 0, 0, 0],
    !![0, 0, 0, I; 0, 0, -I, 0; 0, -I, 0, 0; I, 0, 0, 0],
    !![0, 0, -1, 0; 0, 0, 0, 1; 1, 0, 0, 0; 0, -1, 0, 0],
    !![0, 0, 0, 1; 0, 0, 1, 0; 0, 1, 0, 0; 1, 0, 0, 0],
    !![0, 0, 0, -I; 0, 0, I, 0; 0, -I, 0, 0; I, 0, 0, 0],
    !![0, 0, 1, 0; 0, 0, 0, -1; 1, 0, 0, 0; 0, -1, 0, 0],
    !![I, 0, 0, 0; 0, -I, 0, 0; 0, 0, I, 0; 0, 0, 0, -I],
    !![0, -1, 0, 0; 1, 0, 0, 0; 0, 0, 0, -1; 0, 0, 1, 0],
    !![0, I, 0, 0; I, 0, 0, 0; 0, 0, 0, I; 0, 0, I, 0],
    !![I, 0, 0, 0; 0, -I, 0, 0; 0, 0, -I, 0; 0, 0, 0, I],
    !![0, -1, 0, 0; 1, 0, 0, 0; 0, 0, 0, 1; 0, 0, -1, 0],
    !![0, I, 0, 0; I, 0, 0, 0; 0, 0, 0, -I; 0, 0, -I, 0],
    !![0, 0, -I, 0; 0, 0, 0, -I; I, 0, 0, 0; 0, I, 0, 0],
    !![0, 0, I, 0; 0, 0, 0, I; I, 0, 0, 0; 0, I, 0, 0]]

/-- **[N.F2a]** Explicit `γ(e_μ)`. -/
def gammaLit : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ :=
  ![!![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, -1, 0; 0, 0, 0, -1],
    !![0, 0, 0, 1; 0, 0, 1, 0; 0, -1, 0, 0; -1, 0, 0, 0],
    !![0, 0, 0, -I; 0, 0, I, 0; 0, I, 0, 0; -I, 0, 0, 0],
    !![0, 0, 1, 0; 0, 0, 0, -1; -1, 0, 0, 0; 0, 1, 0, 0]]

/-- **[N.F2a]** `γ(e_μ)` explicitly. -/
theorem γ_single (μ : Fin 4) : DiracModel4.γ (Pi.single μ 1) = gammaLit μ := by
  fin_cases μ <;> (ext i j; fin_cases i <;> fin_cases j <;>
    simp [DiracModel4.γ, slashM, gammaLit, Pi.single_apply])

set_option maxHeartbeats 4000000 in
/-- **[N.F2b]** The basis matrices are the explicit ones. -/
theorem basisMat_eq (I : Fin 16) : basisMat I = basisLit I := by
  fin_cases I <;> simp only [basisMat, idx, List.map, List.prod_cons, List.prod_nil, γ_single] <;>
    (ext i j; fin_cases i <;> fin_cases j <;>
      simp [basisLit, gammaLit, Matrix.mul_apply, Fin.sum_univ_four])

set_option maxHeartbeats 4000000 in
/-- **[N.F2b]** The dual matrices are the explicit ones. -/
theorem dualMat_eq (I : Fin 16) : dualMat I = dualLit I := by
  fin_cases I <;> simp only [dualMat, idx, List.reverse_cons, List.reverse_nil, List.nil_append,
      List.cons_append, List.map, List.prod_cons, List.prod_nil, γ_single] <;>
    (ext i j; fin_cases i <;> fin_cases j <;>
      simp [gammaLit, dualLit, η, Matrix.mul_apply, Fin.sum_univ_four])

set_option maxHeartbeats 4000000 in
/-- **[N.F2c] Completeness of the Clifford basis:** `M = Σ_I ¼ tr(Γ̃_I M) Γ_I`. -/
theorem expand (M : Matrix (Fin 4) (Fin 4) ℂ) :
    ∑ I, ((1 / 4 : ℂ) * (dualLit I * M).trace) • basisLit I = M := by
  ext k l
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.trace, Matrix.diag,
    Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_succ, Fin.sum_univ_zero]
  fin_cases k <;> fin_cases l <;> simp [basisLit, dualLit] <;> ring_nf <;> (try simp only [I_sq]) <;> ring

/-- **[N.F3] The Dirac word of a 4 × 4 matrix**, `Σ_I ¼ tr(Γ̃_I M) Γ_I`. -/
noncomputable def ofMatrix (M : Matrix (Fin 4) (Fin 4) ℂ) : DiracWord (Fin 4 → ℂ) :=
  wsum (List.ofFn fun I => DiracWord.smul ((1 / 4 : ℂ) * (dualLit I * M).trace) (basisWord I))

/-- **[N.F4] `ofMatrix` is exact in every dimension:** `eval (rules d) (ofMatrix M) = M`. -/
theorem eval_ofMatrix (d : ℂ) (M : Matrix (Fin 4) (Fin 4) ℂ) :
    (ofMatrix M).eval (DiracModelD.rules d) = M := by
  have hb : ∀ I, (basisWord I).eval (DiracModelD.rules d) = basisLit I := by
    intro I
    rw [← basisMat_eq, basisWord, DiracWord.eval_prod, List.map_map]
    rfl
  rw [ofMatrix, eval_wsum, List.map_ofFn, List.sum_ofFn]
  conv_rhs => rw [← expand M]
  refine Finset.sum_congr rfl fun I _ => ?_
  simp only [Function.comp_apply, DiracWord.eval_smul, hb]

end Clifford

end Chain

end DISFact
