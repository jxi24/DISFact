import DISFact.Assembly.UVCrossedFlat
import DISFact.Assembly.UVCatEarsN1Coeff
import DISFact.Assembly.UVCancelVertexLeftFourPre

/-!
# [R.15a.3.p2] The crossed numerator at `d = 4` as a bilinear form in the two loop lines (B62 V9.3 a, c)

The numerator matrix [R.15a.3.p2.v95g] of the crossed line in the light-cone basis `(n̸, n̸', T₁, T₂)` of the lines
`b̸`, `a̸`; the contraction of N1e gives the tree matrix, and under the target trace only `m₁₀` survives.
Matrices only, except [R.15a.3.p2.v108c].
-/

namespace DISFact

open Chain GE

/-- **[R.15a.3.p2.v108a]** The numerator of the crossed line at `d = 4`, `l_reg = 0`, as a bilinear form in `X = b̸`,
`Y = a̸`; `ab` is the photon split, `P` the slashed projector vector, `c` the slashed momentum of the cut line. -/
noncomputable def crossBil (ab : ℂ × ℂ) (P c : (Matrix (Fin 4) (Fin 4) ℂ)) : (Matrix (Fin 4) (Fin 4) ℂ) →ₗ[ℂ] (Matrix (Fin 4) (Fin 4) ℂ) →ₗ[ℂ] (Matrix (Fin 4) (Fin 4) ℂ) :=
  LinearMap.mk₂ ℂ (fun X Y => (4 * ab.1) • (Y * c * X + c * Y * X) +
      ab.2 • (P * c * ((2 : ℂ) • (Y * X * P) - (2 : ℂ) • (P * X * Y) - (2 : ℂ) • (X * P * Y))))
    (fun X X' Y => by simp only [add_mul, mul_add, mul_sub, smul_add, mul_smul_comm]; module)
    (fun k X Y => by simp only [smul_mul_assoc, mul_smul_comm, mul_sub]; module)
    (fun X Y Y' => by simp only [add_mul, mul_add, mul_sub, smul_add, mul_smul_comm]; module)
    (fun k X Y => by simp only [smul_mul_assoc, mul_smul_comm, mul_sub]; module)

/-- **[R.15a.3.p2.v108a]** -/
theorem crossBil_apply (ab : ℂ × ℂ) (P c X Y : (Matrix (Fin 4) (Fin 4) ℂ)) : crossBil ab P c X Y =
    (4 * ab.1) • (Y * c * X + c * Y * X) +
      ab.2 • (P * c * ((2 : ℂ) • (Y * X * P) - (2 : ℂ) • (P * X * Y) - (2 : ℂ) • (X * P * Y))) := rfl

/-- **[R.15a.3.p2.v108b]** [R.15a.3.p2.v94c], [R.15a.3.p2.v94d] at `d = 4`. -/
theorem crossMat_four (x y : ℂ) (P c b a : Fin 4 → ℂ) :
    (-x) • crossMat 4 0 c b a + y • crossMatP 4 0 P c b a = crossBil (x, y) (DiracModel4.γ P) (DiracModel4.γ c) (DiracModel4.γ b) (DiracModel4.γ a) := by
  simp only [crossMat, crossMatP, crossBil_apply, mul_sub, mul_add, mul_smul_comm]
  module

/-- **[R.15a.3.p2.v108b] The expansion in the light-cone basis:** both lines carry the sign `s = ±1` of the loop. -/
theorem crossBil_basis (ab : ℂ × ℂ) (P c : (Matrix (Fin 4) (Fin 4) ℂ)) (φ : (Matrix (Fin 4) (Fin 4) ℂ) →ₗ[ℂ] ℂ) {s : ℝ} (hs : s * s = 1) (p m p' m' : ℝ)
    (t t' : EuclideanSpace ℝ (Fin 2)) :
    φ (crossBil ab P c (DiracModel4.γ (cvec ⟨s * p, s * m, s • t⟩)) (DiracModel4.γ (cvec ⟨s * p', s * m', s • t'⟩))) =
      ∑ μ, ∑ ν, (LF.lineVec p m (fun i => t i) μ * LF.lineVec p' m' (fun i => t' i) ν : ℂ) *
        φ (crossBil ab P c (lcBasis μ) (lcBasis ν)) := by
  have hv : ∀ (p m : ℝ) (t : EuclideanSpace ℝ (Fin 2)) μ,
      LF.lineVec (s * p) (s * m) (fun i => (s • t) i) μ = s * LF.lineVec p m (fun i => t i) μ := by
    intro p m t μ
    fin_cases μ <;> simp [LF.lineVec]
  have hsc : (s : ℂ) * s = 1 := by exact_mod_cast hs
  rw [slash_eq_sum, slash_eq_sum]
  simp only [hv, map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
  push_cast
  linear_combination ((LF.lineVec p m (fun i => t i) μ : ℂ) * LF.lineVec p' m' (fun i => t' i) ν *
    φ (crossBil ab P c (lcBasis μ) (lcBasis ν))) * hsc

/-- **[R.15a.3.p2.v108d]** Clifford relations of the light-cone basis. -/
theorem lcBasis_clifford : lcBasis 0 * lcBasis 1 + lcBasis 1 * lcBasis 0 = (2 : ℂ) • (1 : (Matrix (Fin 4) (Fin 4) ℂ)) ∧
    lcBasis 0 * lcBasis 0 = 0 ∧ lcBasis 1 * lcBasis 1 = 0 ∧
    lcBasis 2 * lcBasis 2 = (-1 : ℂ) • (1 : (Matrix (Fin 4) (Fin 4) ℂ)) ∧ lcBasis 3 * lcBasis 3 = (-1 : ℂ) • (1 : (Matrix (Fin 4) (Fin 4) ℂ)) ∧
    lcBasis 1 * lcBasis 2 + lcBasis 2 * lcBasis 1 = 0 ∧ lcBasis 1 * lcBasis 3 + lcBasis 3 * lcBasis 1 = 0 := by
  have h2 : ((√2 : ℝ) : ℂ) * ((√2 : ℝ) : ℂ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  have h2' : ((√2 : ℝ) : ℂ) ≠ 0 := left_ne_zero_of_mul (h2 ▸ two_ne_zero)
  have hc : (((√2 : ℝ) : ℂ))⁻¹ * (((√2 : ℝ) : ℂ))⁻¹ = 1 / 2 := by rw [← mul_inv, h2]; norm_num
  have sq : ∀ (a : Fin 4 → ℂ) (g : ℂ), DiracModel4.g a a = g → DiracModel4.γ a * DiracModel4.γ a = g • (1 : (Matrix (Fin 4) (Fin 4) ℂ)) := by
    intro a g hg
    have h := DiracModel4.anticomm a a
    rw [hg, Algebra.algebraMap_eq_smul_one, ← two_smul ℂ, mul_smul] at h
    exact smul_right_injective _ two_ne_zero h
  have ac : ∀ (a b : Fin 4 → ℂ) (g : ℂ), DiracModel4.g a b = g → DiracModel4.γ a * DiracModel4.γ b + DiracModel4.γ b * DiracModel4.γ a = (2 * g) • (1 : (Matrix (Fin 4) (Fin 4) ℂ)) := by
    intro a b g hg
    rw [DiracModel4.anticomm, hg, Algebra.algebraMap_eq_smul_one]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine (ac _ _ 1 ?_).trans (by rw [mul_one])
    simp [DiracModel4.g, cvec, LC.toMink, DiracModel4.η, neg_div]
    linear_combination 2 * hc
  · refine (sq _ 0 ?_).trans (zero_smul _ _)
    simp [DiracModel4.g, cvec, LC.toMink, DiracModel4.η, neg_div]
  · refine (sq _ 0 ?_).trans (zero_smul _ _)
    simp [DiracModel4.g, cvec, LC.toMink, DiracModel4.η, neg_div]
  · refine sq _ (-1) ?_
    simp [DiracModel4.g, cvec, LC.toMink, DiracModel4.η]
  · refine sq _ (-1) ?_
    simp [DiracModel4.g, cvec, LC.toMink, DiracModel4.η]
  · refine (ac _ _ 0 ?_).trans (by rw [mul_zero, zero_smul])
    simp [DiracModel4.g, cvec, LC.toMink, DiracModel4.η]
  · refine (ac _ _ 0 ?_).trans (by rw [mul_zero, zero_smul])
    simp [DiracModel4.g, cvec, LC.toMink, DiracModel4.η]

/-- **[R.15a.3.p2.v108e] The tree matrix** of the vertex correction at `d = 4`: `−a γ^μ c̸ γ_μ + b P̸ c̸ P̸` with
`γ^μ c̸ γ_μ = −2 c̸`. -/
noncomputable def crossBorn (ab : ℂ × ℂ) (P c : (Matrix (Fin 4) (Fin 4) ℂ)) : (Matrix (Fin 4) (Fin 4) ℂ) := (2 * ab.1) • c + ab.2 • (P * c * P)

/-- **[R.15a.3.p2.v108e] The matrix identity of N1e for the crossed line:** the contraction
`−½ (m₀₁ + m₁₀) + ½ (m₂₂ + m₃₃)` of `m = −½ crossBil` is the tree matrix. -/
theorem crossBil_contract (ab : ℂ × ℂ) (vP vc : Fin 4 → ℂ) :
    (1 / 4 : ℂ) • (crossBil ab (DiracModel4.γ vP) (DiracModel4.γ vc) (lcBasis 0) (lcBasis 1) +
        crossBil ab (DiracModel4.γ vP) (DiracModel4.γ vc) (lcBasis 1) (lcBasis 0)) -
      (1 / 4 : ℂ) • (crossBil ab (DiracModel4.γ vP) (DiracModel4.γ vc) (lcBasis 2) (lcBasis 2) +
        crossBil ab (DiracModel4.γ vP) (DiracModel4.γ vc) (lcBasis 3) (lcBasis 3)) = crossBorn ab (DiracModel4.γ vP) (DiracModel4.γ vc) := by
  obtain ⟨h01, -, -, h2, h3, -, -⟩ := lcBasis_clifford
  have sP := lcBasis_sandwich vP
  have sc := lcBasis_sandwich vc
  generalize DiracModel4.γ vP = P at *
  generalize DiracModel4.γ vc = c at *
  generalize lcBasis 0 = B0 at *
  generalize lcBasis 1 = B1 at *
  generalize lcBasis 2 = B2 at *
  generalize lcBasis 3 = B3 at *
  -- `Σ w Y Z X` for `Z = c`, `P`, `1`
  have hk : ∀ Z : (Matrix (Fin 4) (Fin 4) ℂ), (-(1 / 2) : ℂ) • (B0 * Z * B1 + B1 * Z * B0) + (1 / 2 : ℂ) • (B2 * Z * B2 + B3 * Z * B3) = Z →
      (1 / 4 : ℂ) • (B1 * Z * B0 + B0 * Z * B1) - (1 / 4 : ℂ) • (B2 * Z * B2 + B3 * Z * B3) = (-(1 / 2) : ℂ) • Z := by
    intro Z h
    have e : (1 / 4 : ℂ) • (B1 * Z * B0 + B0 * Z * B1) - (1 / 4 : ℂ) • (B2 * Z * B2 + B3 * Z * B3) = (-(1 / 2) : ℂ) •
        ((-(1 / 2) : ℂ) • (B0 * Z * B1 + B1 * Z * B0) + (1 / 2 : ℂ) • (B2 * Z * B2 + B3 * Z * B3)) := by module
    rw [e, h]
  have k1 : (1 / 4 : ℂ) • (B1 * B0 + B0 * B1) - (1 / 4 : ℂ) • (B2 * B2 + B3 * B3) = (1 : (Matrix (Fin 4) (Fin 4) ℂ)) := by
    rw [add_comm (B1 * B0), h01, h2, h3]; module
  have kc := hk c sc
  have kP := hk P sP
  have e : (1 / 4 : ℂ) • (crossBil ab P c B0 B1 + crossBil ab P c B1 B0) -
      (1 / 4 : ℂ) • (crossBil ab P c B2 B2 + crossBil ab P c B3 B3) =
      (4 * ab.1) • (((1 / 4 : ℂ) • (B1 * c * B0 + B0 * c * B1) - (1 / 4 : ℂ) • (B2 * c * B2 + B3 * c * B3)) +
        c * ((1 / 4 : ℂ) • (B1 * B0 + B0 * B1) - (1 / 4 : ℂ) • (B2 * B2 + B3 * B3))) +
      ab.2 • (P * c * ((2 : ℂ) • (((1 / 4 : ℂ) • (B1 * B0 + B0 * B1) - (1 / 4 : ℂ) • (B2 * B2 + B3 * B3)) * P) -
        (2 : ℂ) • (P * ((1 / 4 : ℂ) • (B1 * B0 + B0 * B1) - (1 / 4 : ℂ) • (B2 * B2 + B3 * B3))) -
        (2 : ℂ) • ((1 / 4 : ℂ) • (B1 * P * B0 + B0 * P * B1) - (1 / 4 : ℂ) • (B2 * P * B2 + B3 * P * B3)))) := by
    simp only [crossBil_apply, mul_add, add_mul, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_assoc]
    module
  rw [e, kc, kP, k1, crossBorn]
  simp only [mul_one, one_mul, mul_sub, mul_smul_comm]
  module

/-- **[R.15a.3.p2.v108f]** Under the target trace, for `c = Q n̸'` and `P = p n̸`, only `m₁₀` of the components that enter
[R.15a.3.p2.v107] survives, and it is `−2` times (for `m = −½ crossBil`) the trace of the tree matrix. -/
theorem crossBil_trace (ab : ℂ × ℂ) (Q p : ℂ) :
    let T := fun X Y => Matrix.trace (crossBil ab (p • lcBasis 0) (Q • lcBasis 1) X Y * lcBasis 0)
    T (lcBasis 0) (lcBasis 0) = 0 ∧ T (lcBasis 0) (lcBasis 1) = 0 ∧ T (lcBasis 2) (lcBasis 2) = 0 ∧
      T (lcBasis 3) (lcBasis 3) = 0 ∧ T (lcBasis 1) (lcBasis 0) = 32 * ab.1 * Q ∧
      Matrix.trace (crossBorn ab (p • lcBasis 0) (Q • lcBasis 1) * lcBasis 0) = 8 * ab.1 * Q := by
  intro T
  simp only [T]
  clear T
  obtain ⟨h01, h00, h11, h2, h3, h12, h13⟩ := lcBasis_clifford
  generalize lcBasis 0 = B0 at *
  generalize lcBasis 1 = B1 at *
  generalize lcBasis 2 = B2 at *
  generalize lcBasis 3 = B3 at *
  have t10 : Matrix.trace (B1 * B0) = 4 := by
    have h := congrArg Matrix.trace h01
    rw [Matrix.trace_add, Matrix.trace_mul_comm B0 B1, Matrix.trace_smul, Matrix.trace_one] at h
    simp only [Fintype.card_fin, smul_eq_mul] at h
    push_cast at h
    linear_combination h / 2
  -- the momenta part dies on the left of the trace
  have hP : ∀ Z : (Matrix (Fin 4) (Fin 4) ℂ), Matrix.trace (B0 * (B1 * Z) * B0) = 0 := fun Z => by
    rw [Matrix.trace_mul_comm, ← mul_assoc, h00, zero_mul, Matrix.trace_zero]
  have hbil : ∀ X Y, Matrix.trace (crossBil ab (p • B0) (Q • B1) X Y * B0) =
      4 * ab.1 * Q * (Matrix.trace (Y * B1 * X * B0) + Matrix.trace (B1 * Y * X * B0)) := by
    intro X Y
    have : crossBil ab (p • B0) (Q • B1) X Y * B0 = (4 * ab.1 * Q) • (Y * B1 * X * B0 + B1 * Y * X * B0) +
        (ab.2 * (p * Q)) • (B0 * (B1 * ((2 : ℂ) • (Y * X * (p • B0)) - (2 : ℂ) • ((p • B0) * X * Y) -
          (2 : ℂ) • (X * (p • B0) * Y))) * B0) := by
      simp only [crossBil_apply, mul_add, add_mul, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_assoc]
      module
    rw [this, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, hP, Matrix.trace_add]
    simp only [smul_eq_mul]
    ring
  have hT : ∀ T : (Matrix (Fin 4) (Fin 4) ℂ), B1 * T + T * B1 = 0 → Matrix.trace (T * B1 * T * B0) + Matrix.trace (B1 * T * T * B0) = 0 := by
    intro T h
    rw [← Matrix.trace_add, ← add_mul, ← add_mul, add_comm (T * B1), h, zero_mul, zero_mul, Matrix.trace_zero]
  have h101 : B1 * B0 * B1 = (2 : ℂ) • B1 := by
    have h := congrArg (fun M => B1 * M) h01
    simp only [mul_add, ← mul_assoc, h11, zero_mul, add_zero, mul_smul_comm, mul_one] at h
    exact h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hbil, mul_assoc (B0 * B1), h00, mul_assoc (B1 * B0), h00]; simp
  · rw [hbil, h11]; simp [mul_assoc, h00]
  · rw [hbil, hT _ h12, mul_zero]
  · rw [hbil, hT _ h13, mul_zero]
  · rw [hbil, mul_assoc B0 B1 B1, h11, h101, smul_mul_assoc, Matrix.trace_smul, t10]; simp; ring
  · have : crossBorn ab (p • B0) (Q • B1) * B0 = (2 * ab.1 * Q) • (B1 * B0) +
        (ab.2 * (p * Q)) • (B0 * (B1 * (p • B0)) * B0) := by
      simp only [crossBorn, add_mul, mul_smul_comm, smul_mul_assoc, mul_assoc]
      module
    rw [this, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, hP, t10]
    simp only [smul_eq_mul]; ring

variable {th : QCDTheory}

/-- **[R.15a.3.p2.v108c]** The numerator matrix [R.15a.3.p2.v95g] at `d = 4`, `l_reg = 0`. -/
theorem vertexLeftNumMat_four (f : Fin th.nf) (t : GE.Term (CtGraphs.vertexLeft f))
    (dir : Fin (CtGraphs.vertexLeft f).g.loops → ℤ) (L : GE.FullLoop (CtGraphs.vertexLeft f)) :
    vertexLeftNumMat f t ⟨dir, L, 0, true⟩ (4 - 2 * 0) =
      crossBil (GE.photonSplit 4 t.kin.projectorP t.kin.q t.kin.Q t.kin.i) (DiracModel4.γ (cvec t.kin.projectorP))
        (DiracModel4.γ (cvec (t.propMom 7 L))) (DiracModel4.γ (cvec (t.propMom 5 L))) (DiracModel4.γ (cvec (t.propMom 2 L))) := by
  rw [← crossMat_four]
  simp only [vertexLeftNumMat, mul_zero, sub_zero, Complex.ofReal_zero, zero_mul]

end DISFact
