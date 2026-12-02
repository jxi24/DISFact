import Mathlib

/-!
# Chapter 1 — Foundations: the Dirac algebra in `d` dimensions

The `d`-dimensional Dirac algebra is stated axiomatically (blueprint ch. 1): an abstract
`ℂ`-algebra `A` with a linear map `γ : V → A` from an abstract "vector" space `V` carrying a
symmetric bilinear metric `g`, the Clifford relation, a cyclic trace with `tr 1 = 4`, vanishing
traces of odd products (no `γ₅` is needed for unpolarized photon DIS), and an abstract index
contraction realising `g^μ_μ = d` and `γ^μ γ_μ = d`.

**Convention (pending confirmation, `NOTES/questions.md` Q2):** `tr 1 = 4` in `d` dimensions.
-/

namespace DISFact

/-- **[F1.D1a] Sandwich bilinear map** `(x, y) ↦ x̸ X y̸`. Its index contraction is `γ^μ X γ_μ`
(design-dimreg §2(d), approved 2026-12-02). -/
def DiracTraceRules.sandwich {V : Type*} [AddCommGroup V] [Module ℂ V] {A : Type*} [Ring A]
    [Algebra ℂ A] (γ : V →ₗ[ℂ] A) (X : A) : V →ₗ[ℂ] V →ₗ[ℂ] A :=
  (LinearMap.mul ℂ A).compl₁₂ ((LinearMap.mulRight ℂ X).comp γ) γ

/-- **[F1.D1a]** `sandwich γ X x y = x̸ X y̸`. -/
@[simp] theorem DiracTraceRules.sandwich_apply {V : Type*} [AddCommGroup V] [Module ℂ V]
    {A : Type*} [Ring A] [Algebra ℂ A] (γ : V →ₗ[ℂ] A) (X : A) (x y : V) :
    DiracTraceRules.sandwich γ X x y = γ x * X * γ y := rfl

/-- **[F1.D1] Dirac trace rules in `d` dimensions** (axiomatic; no `γ₅`).
`slash v = γ v` is `v̸`. -/
structure DiracTraceRules (d : ℂ) (V : Type*) [AddCommGroup V] [Module ℂ V]
    (A : Type*) [Ring A] [Algebra ℂ A] where
  /-- the metric `g(v, w) = v·w` -/
  g : LinearMap.BilinForm ℂ V
  /-- the metric is symmetric -/
  g_symm : ∀ v w, g v w = g w v
  /-- Dirac matrices: `v ↦ v̸` -/
  γ : V →ₗ[ℂ] A
  /-- the Dirac trace -/
  tr : A →ₗ[ℂ] ℂ
  /-- Clifford relation `{v̸, w̸} = 2 v·w` -/
  anticomm : ∀ v w, γ v * γ w + γ w * γ v = algebraMap ℂ A (2 * g v w)
  /-- normalization `tr 1 = 4` -/
  tr_one : tr 1 = 4
  /-- cyclicity of the trace -/
  tr_mul_comm : ∀ a b, tr (a * b) = tr (b * a)
  /-- traces of odd numbers of Dirac matrices vanish -/
  tr_odd : ∀ l : List V, Odd l.length → tr (l.map γ).prod = 0
  /-- abstract index contraction `X ↦ X^μ_μ` of a bilinear `A`-valued expression -/
  contract : (V →ₗ[ℂ] V →ₗ[ℂ] A) →ₗ[ℂ] A
  /-- `g^μ_μ = d` -/
  contract_metric : contract (g.compr₂ (Algebra.linearMap ℂ A)) = algebraMap ℂ A d
  /-- `γ^μ γ_μ = d` -/
  contract_gamma : contract ((LinearMap.mul ℂ A).compl₁₂ γ γ) = algebraMap ℂ A d
  /-- `γ^μ a̸ γ_μ = −(d−2) a̸` (Peskin–Schroeder (A.29) continued to `d` dimensions; design-dimreg
  §2(d), approved 2026-12-02) -/
  contract_sandwich_one : ∀ a, contract (DiracTraceRules.sandwich γ (γ a)) = (-(d - 2)) • γ a
  /-- `γ^μ a̸ b̸ γ_μ = 4 a·b − (4−d) a̸ b̸` (design-dimreg §2(d), approved 2026-12-02) -/
  contract_sandwich_two : ∀ a b, contract (DiracTraceRules.sandwich γ (γ a * γ b)) =
    algebraMap ℂ A (4 * g a b) - (4 - d) • (γ a * γ b)
  /-- `γ^μ a̸ b̸ c̸ γ_μ = −2 c̸ b̸ a̸ + (4−d) a̸ b̸ c̸` (design-dimreg §2(d), approved
  2026-12-02) -/
  contract_sandwich_three : ∀ a b c, contract (DiracTraceRules.sandwich γ (γ a * γ b * γ c)) =
    (-2 : ℂ) • (γ c * γ b * γ a) + (4 - d) • (γ a * γ b * γ c)
  /-- trace reversal `tr(a̸₁ ⋯ a̸ₙ) = tr(a̸ₙ ⋯ a̸₁)` (Peskin–Schroeder (A.28); design-dimreg §2(d),
  approved 2026-12-02) -/
  tr_reverse : ∀ l : List V, tr (l.map γ).prod = tr (l.reverse.map γ).prod

namespace DiracTraceRules

variable {d : ℂ} {V : Type*} [AddCommGroup V] [Module ℂ V] {A : Type*} [Ring A] [Algebra ℂ A]
  (D : DiracTraceRules d V A)

/-- **[F1.D2]** `v̸ v̸ = v²`. -/
theorem slash_mul_self (v : V) : D.γ v * D.γ v = algebraMap ℂ A (D.g v v) := by
  have h := D.anticomm v v
  have h2 : (2 : ℂ) • (D.γ v * D.γ v) = (2 : ℂ) • algebraMap ℂ A (D.g v v) := by
    rw [two_smul, h, map_mul, Algebra.smul_def, map_ofNat]
  exact smul_right_injective A (two_ne_zero : (2 : ℂ) ≠ 0) h2

/-- **[F1.D4.aux1]** Anticommutation in the form used to move a slashed vector to the right:
`a̸ b̸ = 2 a·b − b̸ a̸`. -/
theorem slash_mul_slash (a b : V) :
    D.γ a * D.γ b = algebraMap ℂ A (2 * D.g a b) - D.γ b * D.γ a := by
  rw [← D.anticomm a b]; abel

/-- **[F1.D3.aux]** Trace of a scalar times an algebra element. -/
theorem tr_algebraMap_mul (c : ℂ) (x : A) : D.tr (algebraMap ℂ A c * x) = c * D.tr x := by
  rw [← Algebra.smul_def, map_smul, smul_eq_mul]

/-- **[F1.D3]** Two-gamma trace `tr(a̸ b̸) = 4 a·b`. -/
theorem tr_two (a b : V) : D.tr (D.γ a * D.γ b) = 4 * D.g a b := by
  have h := congrArg D.tr (D.anticomm a b)
  rw [map_add, D.tr_mul_comm (D.γ b), ← mul_one (algebraMap ℂ A _), D.tr_algebraMap_mul,
    D.tr_one] at h
  linear_combination h / 2

/-- **[F1.D4]** Four-gamma trace
`tr(a̸ b̸ c̸ e̸) = 4 (a·b c·e − a·c b·e + a·e b·c)`. -/
theorem tr_four (a b c e : V) :
    D.tr (D.γ a * D.γ b * D.γ c * D.γ e) =
      4 * (D.g a b * D.g c e - D.g a c * D.g b e + D.g a e * D.g b c) := by
  have key : D.γ a * D.γ b * D.γ c * D.γ e =
      algebraMap ℂ A (2 * D.g a b) * (D.γ c * D.γ e)
        - algebraMap ℂ A (2 * D.g a c) * (D.γ b * D.γ e)
        + algebraMap ℂ A (2 * D.g a e) * (D.γ b * D.γ c)
        - D.γ b * D.γ c * D.γ e * D.γ a := by
    have h1 := D.slash_mul_slash a b
    have h2 := D.slash_mul_slash a c
    have h3 := D.slash_mul_slash a e
    calc D.γ a * D.γ b * D.γ c * D.γ e
        = (D.γ a * D.γ b) * D.γ c * D.γ e := rfl
      _ = algebraMap ℂ A (2 * D.g a b) * (D.γ c * D.γ e)
            - D.γ b * (D.γ a * D.γ c) * D.γ e := by
          rw [h1]
          simp only [Algebra.algebraMap_eq_smul_one, sub_mul, smul_mul_assoc, one_mul,
            mul_assoc]
      _ = algebraMap ℂ A (2 * D.g a b) * (D.γ c * D.γ e)
            - algebraMap ℂ A (2 * D.g a c) * (D.γ b * D.γ e)
            + D.γ b * D.γ c * (D.γ a * D.γ e) := by
          rw [h2]
          simp only [Algebra.algebraMap_eq_smul_one, mul_sub, sub_mul, smul_mul_assoc,
            mul_smul_comm, one_mul, mul_one, mul_assoc]
          abel
      _ = _ := by
          rw [h3]
          simp only [Algebra.algebraMap_eq_smul_one, mul_sub, smul_mul_assoc,
            mul_smul_comm, one_mul, mul_one, mul_assoc]
          abel
  have hcyc : D.tr (D.γ b * D.γ c * D.γ e * D.γ a) = D.tr (D.γ a * D.γ b * D.γ c * D.γ e) := by
    rw [D.tr_mul_comm]; simp only [mul_assoc]
  have h := congrArg D.tr key
  simp only [map_add, map_sub, D.tr_algebraMap_mul, D.tr_two, hcyc] at h
  linear_combination h / 2

end DiracTraceRules

/-! ### An explicit model at `d = 4` (Dirac representation) -/

namespace DiracModel4

open Matrix Complex

/-- **[F1.D5.aux]** Metric signs `η = diag(1, −1, −1, −1)`. -/
def η (μ : Fin 4) : ℂ := if μ = 0 then 1 else -1

/-- **[F1.D5.aux]** The Minkowski metric `g(v, w) = v⁰w⁰ − v¹w¹ − v²w² − v³w³` on `ℂ⁴`. -/
noncomputable def g : LinearMap.BilinForm ℂ (Fin 4 → ℂ) :=
  LinearMap.mk₂ ℂ (fun v w => v 0 * w 0 - v 1 * w 1 - v 2 * w 2 - v 3 * w 3)
    (by intros; simp only [Pi.add_apply]; ring)
    (by intros; simp only [Pi.smul_apply, smul_eq_mul]; ring)
    (by intros; simp only [Pi.add_apply]; ring)
    (by intros; simp only [Pi.smul_apply, smul_eq_mul]; ring)

/-- **[F1.D5.aux]** `v̸ = v_μ γ^μ` in the Dirac representation,
`γ⁰ = diag(1, 1, −1, −1)`, `γᵏ = ((0, σᵏ), (−σᵏ, 0))`. -/
def slashM (v : Fin 4 → ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  !![v 0, 0, v 3, v 1 - I * v 2;
     0, v 0, v 1 + I * v 2, -v 3;
     -v 3, -v 1 + I * v 2, -v 0, 0;
     -v 1 - I * v 2, v 3, 0, -v 0]

/-- **[F1.D5.aux]** `v ↦ v̸` as a linear map. -/
def γ : (Fin 4 → ℂ) →ₗ[ℂ] Matrix (Fin 4) (Fin 4) ℂ where
  toFun := slashM
  map_add' v w := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [slashM] <;> ring
  map_smul' c v := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [slashM] <;> ring

/-- **[F1.D5.aux]** `γ₅ = ((0, 1), (1, 0))` in the Dirac representation. -/
def γ5 : Matrix (Fin 4) (Fin 4) ℂ :=
  !![0, 0, 1, 0;
     0, 0, 0, 1;
     1, 0, 0, 0;
     0, 1, 0, 0]

/-- **[F1.D5.aux]** Clifford relation for the model. -/
theorem anticomm (v w : Fin 4 → ℂ) :
    γ v * γ w + γ w * γ v = algebraMap ℂ (Matrix (Fin 4) (Fin 4) ℂ) (2 * g v w) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [γ, slashM, g, Matrix.algebraMap_matrix_apply] <;>
    ring_nf <;> simp only [I_sq] <;> ring

/-- **[F1.D5.aux]** `γ₅` anticommutes with every `v̸`. -/
theorem slash_mul_γ5 (v : Fin 4 → ℂ) : γ v * γ5 = -(γ5 * γ v) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [γ, slashM, γ5, Matrix.mul_apply, Fin.sum_univ_four] <;> ring

/-- **[F1.D5.aux]** `γ₅² = 1`. -/
theorem γ5_mul_self : γ5 * γ5 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [γ5, Matrix.mul_apply, Fin.sum_univ_four]

/-- **[F1.D5.aux]** Moving `γ₅` through a product of `n` slashed vectors gives `(−1)ⁿ`. -/
theorem prod_mul_γ5 (l : List (Fin 4 → ℂ)) :
    (l.map γ).prod * γ5 = (-1 : ℂ) ^ l.length • (γ5 * (l.map γ).prod) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.prod_cons, mul_assoc, ih, mul_smul_comm, ← mul_assoc, slash_mul_γ5,
      List.length_cons, pow_succ, mul_comm _ (-1 : ℂ), ← smul_smul, neg_mul, neg_one_smul,
      smul_neg, ← mul_assoc]

/-- **[F1.D5.aux]** Index contraction `X^μ_μ = ∑_μ η_μμ X(e_μ, e_μ)`. -/
def contract :
    ((Fin 4 → ℂ) →ₗ[ℂ] (Fin 4 → ℂ) →ₗ[ℂ] Matrix (Fin 4) (Fin 4) ℂ) →ₗ[ℂ]
      Matrix (Fin 4) (Fin 4) ℂ where
  toFun B := ∑ μ, η μ • B (Pi.single μ 1) (Pi.single μ 1)
  map_add' B B' := by simp [Finset.sum_add_distrib]
  map_smul' c B := by simp [Finset.smul_sum, smul_smul, mul_comm]

/-- **[F1.D5.aux]** Traces of odd products of slashed vectors vanish in the model. -/
theorem trace_prod_odd (l : List (Fin 4 → ℂ)) (hl : Odd l.length) :
    Matrix.trace (l.map γ).prod = 0 := by
  set P := (l.map γ).prod
  have h := prod_mul_γ5 l
  rw [hl.neg_one_pow, neg_one_smul] at h
  have h1 : Matrix.trace P = Matrix.trace (P * γ5 * γ5) := by rw [mul_assoc, γ5_mul_self, mul_one]
  have h2 : Matrix.trace (P * γ5 * γ5) = -Matrix.trace P := by
    rw [h, neg_mul, Matrix.trace_neg, mul_assoc, Matrix.trace_mul_comm, mul_assoc,
      γ5_mul_self, mul_one]
  linear_combination (h1.trans h2) / 2

/-- **[F1.D5.aux]** Completeness of the basis: `∑_μ η_μμ g(e_μ, a) e_μ = a`. -/
theorem sum_η_g_single (a : Fin 4 → ℂ) :
    ∑ μ, (η μ * g (Pi.single μ 1) a) • (Pi.single μ 1 : Fin 4 → ℂ) = a := by
  funext i
  fin_cases i <;> simp [g, η, Fin.sum_univ_four, Pi.single_apply]

/-- **[F1.D5.aux]** The model contraction of a sandwich: `γ^μ X γ_μ = ∑_μ η_μμ γ_μ X γ_μ`. -/
theorem contract_sandwich (X : Matrix (Fin 4) (Fin 4) ℂ) :
    contract (DiracTraceRules.sandwich γ X) =
      ∑ μ, η μ • (γ (Pi.single μ 1) * X * γ (Pi.single μ 1)) := rfl

/-- **[F1.D5.aux]** Sandwich recursion in the model: `γ^μ a̸ Y γ_μ = 2 Y a̸ − a̸ (γ^μ Y γ_μ)`. -/
theorem contract_sandwich_slash_mul (a : Fin 4 → ℂ) (Y : Matrix (Fin 4) (Fin 4) ℂ) :
    contract (DiracTraceRules.sandwich γ (γ a * Y)) =
      (2 : ℂ) • (Y * γ a) - γ a * contract (DiracTraceRules.sandwich γ Y) := by
  rw [contract_sandwich, contract_sandwich]
  have h : ∀ μ : Fin 4, γ (Pi.single μ 1) * (γ a * Y) * γ (Pi.single μ 1) =
      (2 * g (Pi.single μ 1) a) • (Y * γ (Pi.single μ 1)) -
        γ a * (γ (Pi.single μ 1) * Y * γ (Pi.single μ 1)) := by
    intro μ
    have hc : γ (Pi.single μ 1) * γ a =
        algebraMap ℂ _ (2 * g (Pi.single μ 1) a) - γ a * γ (Pi.single μ 1) := by
      rw [← anticomm]; abel
    rw [← mul_assoc, hc]
    simp only [Algebra.algebraMap_eq_smul_one, sub_mul, smul_mul_assoc, one_mul, mul_assoc]
  have hsum : ∑ μ : Fin 4, η μ • ((2 * g (Pi.single μ 1) a) • (Y * γ (Pi.single μ 1))) =
      (2 : ℂ) • (Y * γ a) := by
    conv_rhs => rw [← sum_η_g_single a]
    rw [map_sum, Finset.mul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [map_smul, mul_smul_comm, smul_smul, smul_smul]
    ring_nf
  simp_rw [h, smul_sub, Finset.sum_sub_distrib, hsum, Finset.mul_sum, mul_smul_comm]

/-- **[F1.D5.aux]** `v̸ v̸ = v²` in the model. -/
theorem slash_mul_self (v : Fin 4 → ℂ) :
    γ v * γ v = (g v v) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
  have h := anticomm v v
  have h2 : (2 : ℂ) • (γ v * γ v) = (2 : ℂ) • ((g v v) • (1 : Matrix (Fin 4) (Fin 4) ℂ)) := by
    rw [two_smul, h, Algebra.algebraMap_eq_smul_one, mul_smul]
  exact smul_right_injective _ (two_ne_zero : (2 : ℂ) ≠ 0) h2

/-- **[F1.D5.aux]** `γ^μ γ_μ = 4` in the model, as a sandwich of `1`. -/
theorem contract_sandwich_one' :
    contract (DiracTraceRules.sandwich γ 1) = (4 : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
  rw [contract_sandwich]
  simp only [mul_one, slash_mul_self, smul_smul, ← Finset.sum_smul]
  congr 1
  simp [g, η, Fin.sum_univ_four]
  norm_num

/-- **[F1.D5.aux]** `a̸ b̸ = 2 a·b − b̸ a̸` in the model (written for `b̸ a̸`). -/
theorem slash_swap (a b : Fin 4 → ℂ) :
    γ b * γ a = (2 * g a b) • (1 : Matrix (Fin 4) (Fin 4) ℂ) - γ a * γ b := by
  have h := anticomm b a
  have hs : g b a = g a b := by simp [g]; ring
  rw [Algebra.algebraMap_eq_smul_one, hs] at h
  rw [← h]; abel

/-- **[F1.D5.aux]** `γ^μ a̸ γ_μ = −2 a̸` in the model. -/
theorem contract_sandwich_slash (a : Fin 4 → ℂ) :
    contract (DiracTraceRules.sandwich γ (γ a)) = (-2 : ℂ) • γ a := by
  have h := contract_sandwich_slash_mul a 1
  rw [mul_one, one_mul, contract_sandwich_one'] at h
  rw [h, mul_smul_comm, mul_one]
  module

/-- **[F1.D5.aux]** `γ^μ a̸ b̸ γ_μ = 4 a·b` in the model. -/
theorem contract_sandwich_slash_two (a b : Fin 4 → ℂ) :
    contract (DiracTraceRules.sandwich γ (γ a * γ b)) =
      (4 * g a b) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
  rw [contract_sandwich_slash_mul, contract_sandwich_slash, slash_swap, mul_smul_comm]
  module

/-- **[F1.D5.aux]** `γ^μ a̸ b̸ c̸ γ_μ = −2 c̸ b̸ a̸` in the model. -/
theorem contract_sandwich_slash_three (a b c : Fin 4 → ℂ) :
    contract (DiracTraceRules.sandwich γ (γ a * γ b * γ c)) = (-2 : ℂ) • (γ c * γ b * γ a) := by
  rw [mul_assoc, contract_sandwich_slash_mul, contract_sandwich_slash_two, mul_smul_comm,
    mul_one, slash_swap c b]
  simp only [sub_mul, smul_mul_assoc, one_mul]
  have hs : g c b = g b c := by simp [g]; ring
  rw [hs]
  module

/-- **[F1.D5.aux]** Charge conjugation `C = i γ² γ⁰` in the Dirac representation. -/
def C : Matrix (Fin 4) (Fin 4) ℂ :=
  !![0, 0, 0, -1;
     0, 0, 1, 0;
     0, -1, 0, 0;
     1, 0, 0, 0]

/-- **[F1.D5.aux]** `C⁻¹ = −C`, i.e. `C (−C) = 1`. -/
theorem C_mul_neg_C : C * (-C) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [C, Matrix.mul_apply, Fin.sum_univ_four]

/-- **[F1.D5.aux]** `(−C) C = 1`. -/
theorem neg_C_mul_C : -C * C = 1 := by
  rw [neg_mul, ← mul_neg, C_mul_neg_C]

/-- **[F1.D5.aux]** `v̸ᵀ = −C v̸ C⁻¹`, i.e. `v̸ᵀ = C v̸ C` (as `C⁻¹ = −C`). -/
theorem slash_transpose (v : Fin 4 → ℂ) : (γ v)ᵀ = C * γ v * C := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [γ, slashM, C, Matrix.mul_apply, Fin.sum_univ_four] <;> ring

/-- **[F1.D5.aux]** Transpose of a product of slashed vectors:
`(a̸₁ ⋯ a̸ₙ)ᵀ = (−1)ⁿ C (a̸ₙ ⋯ a̸₁) (−C)`. -/
theorem prod_transpose (l : List (Fin 4 → ℂ)) :
    ((l.map γ).prod)ᵀ = (-1 : ℂ) ^ l.length • (C * (l.reverse.map γ).prod * (-C)) := by
  induction l with
  | nil => simpa [mul_neg] using C_mul_neg_C.symm
  | cons a l ih =>
    set R := (l.reverse.map γ).prod
    have key : C * R * (-C) * (C * γ a * C) = -(C * (R * γ a) * (-C)) := by
      calc C * R * (-C) * (C * γ a * C) = C * R * (-C * C) * γ a * C := by
            simp only [mul_assoc]
        _ = _ := by rw [neg_C_mul_C]; simp only [mul_one, mul_neg, neg_neg, mul_assoc]
    rw [List.map_cons, List.prod_cons, Matrix.transpose_mul, ih, slash_transpose, smul_mul_assoc,
      key, List.reverse_cons, List.map_append, List.prod_append, List.length_cons, pow_succ]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, mul_neg_one,
      neg_smul, smul_neg, R]

end DiracModel4

/-- **[F1.D5]** Consistency: the trace rules are realized at `d = 4` by `4 × 4` complex
matrices (so the structure is not vacuous). -/
theorem diracTraceRules_four_nonempty :
    Nonempty (DiracTraceRules 4 (Fin 4 → ℂ) (Matrix (Fin 4) (Fin 4) ℂ)) := by
  open DiracModel4 in
  refine ⟨{
    g := g
    g_symm := fun v w => by simp [g]; ring
    γ := γ
    tr := Matrix.traceLinearMap (Fin 4) ℂ ℂ
    anticomm := anticomm
    tr_one := by simp
    tr_mul_comm := fun a b => Matrix.trace_mul_comm a b
    tr_odd := fun l hl => ?_
    contract := contract
    contract_metric := ?_
    contract_gamma := ?_
    contract_sandwich_one := fun a => ?_
    contract_sandwich_two := fun a b => ?_
    contract_sandwich_three := fun a b c => ?_
    tr_reverse := fun l => ?_ }⟩
  · exact trace_prod_odd l hl
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [contract, g, η, Fin.sum_univ_four, Matrix.algebraMap_matrix_apply] <;> norm_num
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [contract, γ, slashM, η, Fin.sum_univ_four, Matrix.algebraMap_matrix_apply] <;>
      norm_num
  · rw [contract_sandwich_slash]; norm_num
  · rw [contract_sandwich_slash_two, Algebra.algebraMap_eq_smul_one]; simp
  · rw [contract_sandwich_slash_three]; simp
  · have h := congrArg Matrix.trace (prod_transpose l)
    rw [Matrix.trace_transpose, Matrix.trace_smul, mul_assoc, Matrix.trace_mul_comm,
      mul_assoc, neg_C_mul_C, mul_one] at h
    simp only [Matrix.traceLinearMap_apply]
    rcases Nat.even_or_odd l.length with he | ho
    · rw [h, he.neg_one_pow, one_smul]
    · rw [trace_prod_odd l ho, trace_prod_odd l.reverse (by rwa [List.length_reverse])]

end DISFact
