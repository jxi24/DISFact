import DISFact.Assembly.ThreeLineLoopIntegral
import DISFact.Assembly.UVCatEarsN1EtaAe

/-!
# [R.15a.3.E.h2y37] N1c-tt and N1e at vertex level: the Dirac matrices

The numerator `vertexCoeff` [R.15a.3.E.h2y24d] of the vertex `V̸` between two slashed momenta is the bilinear
numerator of [R.15a.3.E.h2y34c] with `m_{μν} = s_a s_b (M_μ V̸ M_ν)`, `M = (n̸, n̸', T₁, T₂)`, and
`−½ (n̸ V̸ n̸' + n̸' V̸ n̸) + ½ (T₁ V̸ T₁ + T₂ V̸ T₂) = V̸`.
-/

namespace DISFact.GE

open Chain

/-- **[R.15a.3.E.h2y37a]** The slashed basis `(n̸, n̸', T₁, T₂)`: `γ` of the unit plus, minus and transverse momenta. -/
noncomputable def lcBasis : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ :=
  ![DiracModel4.γ (cvec ⟨1, 0, 0⟩), DiracModel4.γ (cvec ⟨0, 1, 0⟩), DiracModel4.γ (cvec ⟨0, 0, !₂[1, 0]⟩), DiracModel4.γ (cvec ⟨0, 0, !₂[0, 1]⟩)]

/-- **[R.15a.3.E.h2y37a]** A slashed momentum in this basis. -/
theorem slash_eq_sum (p m : ℝ) (t : EuclideanSpace ℝ (Fin 2)) :
    DiracModel4.γ (cvec ⟨p, m, t⟩) = ∑ μ, (LF.lineVec p m (fun i => t i) μ : ℂ) • lcBasis μ := by
  have h : cvec ⟨p, m, t⟩ = (p : ℂ) • cvec ⟨1, 0, 0⟩ + (m : ℂ) • cvec ⟨0, 1, 0⟩ +
      (t 0 : ℂ) • cvec ⟨0, 0, !₂[1, 0]⟩ + (t 1 : ℂ) • cvec ⟨0, 0, !₂[0, 1]⟩ := by
    funext μ
    fin_cases μ <;> simp [cvec, LC.toMink] <;> ring
  rw [h, Fin.sum_univ_four]
  simp only [map_add, map_smul]
  rfl

/-- **[R.15a.3.E.h2y37b]** The vertex numerator of slashed vectors is `−2 a̸ V̸ b̸` (Clifford relation). -/
theorem vertexNum_slash (A : Matrix (Fin 4) (Fin 4) ℂ) (v b : Fin 4 → ℂ) :
    vertexNum A (DiracModel4.γ v) (DiracModel4.γ b) = (-2 : ℂ) • (A * DiracModel4.γ v * DiracModel4.γ b) + (2 : ℂ) • (A * (DiracModel4.γ v * DiracModel4.γ b + DiracModel4.γ b * DiracModel4.γ v) -
      (DiracModel4.γ v * DiracModel4.γ b + DiracModel4.γ b * DiracModel4.γ v) * A) := by
  simp only [vertexNum, mul_add, add_mul, Matrix.mul_assoc]
  module

/-- **[R.15a.3.E.h2y37b]** -/
theorem vertexNum_slash' (A : Matrix (Fin 4) (Fin 4) ℂ) (v b : Fin 4 → ℂ) :
    vertexNum A (DiracModel4.γ v) (DiracModel4.γ b) = (-2 : ℂ) • (A * DiracModel4.γ v * DiracModel4.γ b) := by
  rw [vertexNum_slash, DiracModel4.anticomm, Algebra.commutes, sub_self, smul_zero, add_zero]

/-- **[R.15a.3.E.h2y37c]** A symmetrized sandwich of slashed vectors, from the Clifford relation. -/
theorem slash_sandwich (a b v : Fin 4 → ℂ) : DiracModel4.γ a * DiracModel4.γ v * DiracModel4.γ b + DiracModel4.γ b * DiracModel4.γ v * DiracModel4.γ a =
    DiracModel4.γ ((2 * DiracModel4.g a v) • b + (2 * DiracModel4.g b v) • a - (2 * DiracModel4.g a b) • v) := by
  have h : DiracModel4.γ a * DiracModel4.γ v * DiracModel4.γ b + DiracModel4.γ b * DiracModel4.γ v * DiracModel4.γ a = (DiracModel4.γ a * DiracModel4.γ v + DiracModel4.γ v * DiracModel4.γ a) * DiracModel4.γ b + (DiracModel4.γ b * DiracModel4.γ v + DiracModel4.γ v * DiracModel4.γ b) * DiracModel4.γ a -
      DiracModel4.γ v * (DiracModel4.γ a * DiracModel4.γ b + DiracModel4.γ b * DiracModel4.γ a) := by noncomm_ring
  rw [h, DiracModel4.anticomm, DiracModel4.anticomm, DiracModel4.anticomm]
  simp only [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, map_add, map_sub,
    map_smul]

/-- **[R.15a.3.E.h2y37c] The matrix identity of N1e:** `−½ (n̸ V̸ n̸' + n̸' V̸ n̸) + ½ (T₁ V̸ T₁ + T₂ V̸ T₂) = V̸`. -/
theorem lcBasis_sandwich (v : Fin 4 → ℂ) :
    (-(1 / 2) : ℂ) • (lcBasis 0 * DiracModel4.γ v * lcBasis 1 + lcBasis 1 * DiracModel4.γ v * lcBasis 0) +
      (1 / 2 : ℂ) • (lcBasis 2 * DiracModel4.γ v * lcBasis 2 + lcBasis 3 * DiracModel4.γ v * lcBasis 3) = DiracModel4.γ v := by
  obtain ⟨v0, v1, v2, v3, rfl⟩ : ∃ v0 v1 v2 v3 : ℂ, v = ![v0, v1, v2, v3] :=
    ⟨v 0, v 1, v 2, v 3, by ext μ; fin_cases μ <;> rfl⟩
  set c : ℂ := ((√2 : ℝ) : ℂ)⁻¹ with hcdef
  have hc : c * c = 1 / 2 := by
    have h : ((√2 : ℝ) : ℂ) * ((√2 : ℝ) : ℂ) = 2 := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
    rw [hcdef, ← mul_inv, h]; norm_num
  have h0 : lcBasis 0 = c • DiracModel4.γ ![1, 0, 0, -1] := by
    rw [← map_smul]
    refine congrArg (fun w => DiracModel4.γ w) (funext fun μ => ?_)
    fin_cases μ <;> simp [cvec, LC.toMink, DiracModel4.η, hcdef]
  have h1 : lcBasis 1 = c • DiracModel4.γ ![1, 0, 0, 1] := by
    rw [← map_smul]
    refine congrArg (fun w => DiracModel4.γ w) (funext fun μ => ?_)
    fin_cases μ <;> simp [cvec, LC.toMink, DiracModel4.η, hcdef, neg_div]
  have h2 : lcBasis 2 = DiracModel4.γ ![0, -1, 0, 0] := by
    refine congrArg (fun w => DiracModel4.γ w) (funext fun μ => ?_)
    fin_cases μ <;> simp [cvec, LC.toMink, DiracModel4.η]
  have h3 : lcBasis 3 = DiracModel4.γ ![0, 0, -1, 0] := by
    refine congrArg (fun w => DiracModel4.γ w) (funext fun μ => ?_)
    fin_cases μ <;> simp [cvec, LC.toMink, DiracModel4.η]
  have hd : ∀ a : Fin 4 → ℂ, DiracModel4.γ a * DiracModel4.γ ![v0, v1, v2, v3] * DiracModel4.γ a = (1 / 2 : ℂ) •
      (DiracModel4.γ a * DiracModel4.γ ![v0, v1, v2, v3] * DiracModel4.γ a + DiracModel4.γ a * DiracModel4.γ ![v0, v1, v2, v3] * DiracModel4.γ a) := fun a => by
    module
  rw [h0, h1, h2, h3, hd ![0, -1, 0, 0], hd ![0, 0, -1, 0]]
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul, hc, ← smul_add]
  rw [slash_sandwich, slash_sandwich, slash_sandwich]
  simp only [← map_smul, ← map_add]
  refine congrArg (fun w => DiracModel4.γ w) (funext fun μ => ?_)
  fin_cases μ <;> simp [DiracModel4.g] <;> ring

/-- **[R.15a.3.E.h2y37d]** The bilinear numerator of the vertex `V` at the entry `(i, j)`. -/
noncomputable def lcNum (V : Matrix (Fin 4) (Fin 4) ℂ) (i j : Fin 4) (μ ν : Fin 4) : ℂ :=
  (lcBasis μ * V * lcBasis ν) i j

/-- **[R.15a.3.E.h2y37d]** The coefficients `vertexCoeff` in terms of `quadCoeff`: the lines have momenta
`s (r, y, t)`, `s' (r', y', t')`. -/
theorem vertexCoeff_eq_quadCoeff (s s' p m p' m' : ℝ) (t t' : EuclideanSpace ℝ (Fin 2)) (v : Fin 4 → ℂ)
    (i j : Fin 4) :
    vertexCoeff (DiracModel4.γ (cvec ⟨s * p, s * m, s • t⟩)) ((s : ℂ) • DiracModel4.γ (cvec ⟨1, 0, 0⟩)) (DiracModel4.γ v)
      (DiracModel4.γ (cvec ⟨s' * p', s' * m', s' • t'⟩)) ((s' : ℂ) • DiracModel4.γ (cvec ⟨1, 0, 0⟩)) i j =
    LF.quadCoeff (fun μ ν => -2 * ((s * s' : ℂ) * lcNum (DiracModel4.γ v) i j μ ν)) (LF.lineVec p m fun i => t i)
      (LF.lineVec p' m' fun i => t' i) := by
  have hs : ∀ (s p m : ℝ) (t : EuclideanSpace ℝ (Fin 2)), DiracModel4.γ (cvec ⟨s * p, s * m, s • t⟩) =
      (s : ℂ) • ∑ μ, (LF.lineVec p m (fun i => t i) μ : ℂ) • lcBasis μ := fun s p m t => by
    rw [← slash_eq_sum, ← map_smul]
    refine congrArg _ (funext fun μ => ?_)
    fin_cases μ <;> simp [cvec, LC.toMink] <;> ring
  have hn : ∀ A : Matrix (Fin 4) (Fin 4) ℂ, vertexNum A (DiracModel4.γ v) ((s' : ℂ) • DiracModel4.γ (cvec ⟨1, 0, 0⟩)) =
      (-2 : ℂ) • (A * DiracModel4.γ v * ((s' : ℂ) • lcBasis 0)) := fun A => by
    rw [← map_smul, vertexNum_slash', map_smul]; rfl
  have hN : DiracModel4.γ (cvec ⟨1, 0, 0⟩) = lcBasis 0 := rfl
  have key : ∀ a c : Fin 4 → ℂ, ((∑ μ, a μ • lcBasis μ) * DiracModel4.γ v * ∑ ν, c ν • lcBasis ν) i j =
      ∑ μ, ∑ ν, a μ * c ν * lcNum (DiracModel4.γ v) i j μ ν := fun a c => by
    rw [Finset.sum_mul, Finset.sum_mul, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [Finset.mul_sum, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun ν _ => ?_
    simp only [smul_mul_assoc, mul_smul_comm, Matrix.smul_apply, smul_eq_mul, lcNum]
    ring
  have hB : lcBasis 0 = ∑ μ, (if μ = 0 then (1 : ℂ) else 0) • lcBasis μ := by simp
  have k0 : ∀ a : Fin 4 → ℂ, ((∑ μ, a μ • lcBasis μ) * DiracModel4.γ v * lcBasis 0) i j =
      ∑ μ, a μ * lcNum (DiracModel4.γ v) i j μ 0 := fun a => by
    conv_lhs => rw [hB]
    rw [key]; simp
  have k1 : ∀ c : Fin 4 → ℂ, (lcBasis 0 * DiracModel4.γ v * ∑ ν, c ν • lcBasis ν) i j =
      ∑ ν, c ν * lcNum (DiracModel4.γ v) i j 0 ν := fun c => by
    conv_lhs => rw [hB]
    rw [key]; simp
  have k2 : (lcBasis 0 * DiracModel4.γ v * lcBasis 0) i j = lcNum (DiracModel4.γ v) i j 0 0 := rfl
  unfold vertexCoeff
  rw [hn, hn, vertexNum_slash', vertexNum_slash', hs, hs, hN]
  simp only [smul_mul_assoc, mul_smul_comm, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, key, k0, k1, k2,
    LF.quadCoeff]
  clear key k0 k1 k2 hB hs hn
  generalize lcNum (DiracModel4.γ v) i j = q
  generalize LF.lineVec p m (fun i => t i) = P
  generalize LF.lineVec p' m' (fun i => t' i) = Q
  funext n
  fin_cases n
  · simp only [Fin.sum_univ_four]; simp; ring
  · simp only [Fin.sum_univ_four]; simp; ring
  · simp; ring

end DISFact.GE
