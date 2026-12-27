import DISFact.Assembly.UVCrossedFlat

/-!
# [R.15a.3.p2] The crossed line read against the flow (B62 V9.5, step a2)

`cjM M = C Mᵀ C` reverses every word with an odd number of slashed vectors ([F1.D5.aux] `slash_transpose`).
The crossed line of the antiquark graph is the image of the line on `vertexLeft`.
-/

namespace DISFact

open Chain DiracModel4

/-- **[R.15a.3.p2.v140]** `M ↦ C Mᵀ C`. -/
noncomputable def cjM : Matrix (Fin 4) (Fin 4) ℂ →ₗ[ℂ] Matrix (Fin 4) (Fin 4) ℂ where
  toFun M := C * M.transpose * C
  map_add' A B := by simp [Matrix.mul_add, Matrix.add_mul]
  map_smul' c A := by simp

/-- **[R.15a.3.p2.v140]** `C² = −1`. -/
theorem C_mul_C_eq : C * C = -1 := by
  have h := C_mul_neg_C
  rw [mul_neg] at h
  rw [← h, neg_neg]

/-- **[R.15a.3.p2.v140a]** One slashed vector is fixed. -/
theorem cjM_slash (v : Fin 4 → ℂ) : cjM (γ v) = γ v := by
  change C * (γ v).transpose * C = _
  rw [slash_transpose]
  calc C * (C * γ v * C) * C = (C * C) * γ v * (C * C) := by noncomm_ring
    _ = γ v := by rw [C_mul_C_eq]; noncomm_ring

/-- **[R.15a.3.p2.v140b]** Products are reversed, with a sign. -/
theorem cjM_mul (A B : Matrix (Fin 4) (Fin 4) ℂ) : cjM (A * B) = -(cjM B * cjM A) := by
  change C * (A * B).transpose * C = -((C * B.transpose * C) * (C * A.transpose * C))
  rw [Matrix.transpose_mul]
  calc C * (B.transpose * A.transpose) * C = -((C * B.transpose) * (-1) * (A.transpose * C)) := by
        noncomm_ring
    _ = _ := by rw [← C_mul_C_eq]; noncomm_ring

/-- **[R.15a.3.p2.v140c]** The trace against one slashed vector does not see `cjM`. -/
theorem trace_cjM_mul_slash (M : Matrix (Fin 4) (Fin 4) ℂ) (v : Fin 4 → ℂ) :
    Matrix.trace (cjM M * γ v) = Matrix.trace (M * γ v) := by
  change Matrix.trace ((C * M.transpose * C) * γ v) = _
  have h : Matrix.trace ((C * M.transpose * C) * γ v) = Matrix.trace (M.transpose * (C * γ v * C)) := by
    rw [show (C * M.transpose * C) * γ v = C * (M.transpose * C * γ v) by noncomm_ring, Matrix.trace_mul_comm]
    congr 1
    noncomm_ring
  rw [h, ← slash_transpose, ← Matrix.transpose_mul, Matrix.trace_transpose, Matrix.trace_mul_comm]

/-- **[R.15a.3.p2.v140d]** Three factors. -/
theorem cjM_three (a b c : Fin 4 → ℂ) : cjM (γ a * γ b * γ c) = γ c * γ b * γ a := by
  rw [cjM_mul, cjM_mul, cjM_slash, cjM_slash, cjM_slash]
  noncomm_ring

/-- **[R.15a.3.p2.v140e]** Five factors. -/
theorem cjM_five (a b c d e : Fin 4 → ℂ) :
    cjM (γ a * γ b * γ c * γ d * γ e) = γ e * γ d * γ c * γ b * γ a := by
  rw [cjM_mul, cjM_mul, cjM_three, cjM_slash, cjM_slash]
  noncomm_ring

/-- **[R.15a.3.p2.v140f]** The contraction with a blob matrix: `cjM M` against `Φ` is `M` against `C Φ C`. -/
theorem sum_mul_cjM (Φ M : Matrix (Fin 4) (Fin 4) ℂ) :
    ∑ a, ∑ b, Φ a b * cjM M a b = ∑ i, ∑ j, (∑ a, ∑ b, C a i * C j b * Φ a b) * M j i := by
  have h : ∀ a b, cjM M a b = ∑ j, ∑ i, C a i * M j i * C j b := fun a b => by
    change (C * M.transpose * C) a b = _
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  simp only [h, Finset.mul_sum, Finset.sum_mul]
  simp only [Fin.sum_univ_four]
  ring

/-- **[R.15a.3.p2.v141a]** The image of the metric matrix [R.15a.3.p2.v94c]: the same form with the word reversed. -/
theorem cjM_crossMat (d s : ℂ) (c b a : Fin 4 → ℂ) :
    cjM (crossMat d s c b a) = crossMat d 0 a b c + (s * ((d - 2) * (4 - d))) • γ c := by
  have h1 : γ c * γ a * γ b = (algebraMap ℂ (Matrix (Fin 4) (Fin 4) ℂ) (2 * g a c)) * γ b - γ a * γ c * γ b := by
    rw [← anticomm]; noncomm_ring
  have h2 : γ b * γ c * γ a = (algebraMap ℂ (Matrix (Fin 4) (Fin 4) ℂ) (2 * g a c)) * γ b - γ b * γ a * γ c := by
    rw [Algebra.commutes, ← anticomm]; noncomm_ring
  simp only [crossMat, map_add, map_sub, map_smul, cjM_three, cjM_slash]
  rw [h1, h2]
  module

/-- **[R.15a.3.p2.v141b]** The image of the momenta matrix [R.15a.3.p2.v94d]. -/
theorem cjM_crossMatP (d s : ℂ) (P c b a : Fin 4 → ℂ) :
    cjM (crossMatP d s P c b a) = ((2 : ℂ) • (γ b * γ a * γ P) - (2 : ℂ) • (γ P * γ a * γ b) +
      (2 - d) • (γ a * γ P * γ b)) * (γ c * γ P) + (s * (d - 2)) • (γ P * γ c * γ P) := by
  have h1 : γ P * γ b * γ a = (algebraMap ℂ (Matrix (Fin 4) (Fin 4) ℂ) (2 * g a b)) * γ P - γ P * γ a * γ b := by
    rw [Algebra.commutes, ← anticomm]; noncomm_ring
  have h2 : γ b * γ a * γ P = (algebraMap ℂ (Matrix (Fin 4) (Fin 4) ℂ) (2 * g a b)) * γ P - γ a * γ b * γ P := by
    rw [← anticomm]; noncomm_ring
  have e : crossMatP d s P c b a = (2 : ℂ) • (γ P * γ c * γ a * γ b * γ P) - (2 : ℂ) • (γ P * γ c * γ P * γ b * γ a) +
      (2 - d) • (γ P * γ c * γ b * γ P * γ a) + (s * (d - 2)) • (γ P * γ c * γ P) := by
    simp only [crossMatP, mul_add, mul_sub, mul_smul_comm, mul_assoc]
  rw [e]
  simp only [map_add, map_sub, map_smul, cjM_three, cjM_five]
  rw [h2]
  simp only [show γ P * γ b * γ a * γ c * γ P = (γ P * γ b * γ a) * (γ c * γ P) by noncomm_ring, h1,
    sub_mul, add_mul, smul_mul_assoc, mul_assoc]
  module

set_option maxHeartbeats 3200000 in
/-- **[R.15a.3.p2.v141c]** [GE.E24g] of the crossed line read against the flow, metric photon mode: the image of
[R.15a.3.p2.v94e]. -/
theorem GE.flatMatD_cross_metric_rev {nf : ℕ} {Γ : CutGraph nf} (H : GE.HardSplit Γ) (hx : H.extra = true)
    (d c₀ c₁ c₂ c₃ : ℂ) (a b c : Fin 4 → ℂ) :
    GE.flatMatD H d [(c₀, [.idx 4, .vec a, .idx 12, .vec b, .idx 4, .vec c, .idx 12]),
        (c₁, [.idx 4, .vec a, .idx 12, .lT, .idx 4, .vec c, .idx 12]),
        (c₂, [.idx 4, .lT, .idx 12, .vec b, .idx 4, .vec c, .idx 12]),
        (c₃, [.idx 4, .lT, .idx 12, .lT, .idx 4, .vec c, .idx 12])] =
      cjM (c₀ • crossMat d 0 c b a + (c₃ * (H.lsq * ((d - 2) * (4 - d)))) • γ c) := by
  rw [map_add, map_smul, map_smul, cjM_crossMat, cjM_slash, zero_mul, zero_smul, add_zero]
  obtain ⟨hn, h1', h2'⟩ := gamma_lc_squares
  have hS := gamma_lc_sandwich c
  have hn' := fun X => (gamma_lc_squares_mul X).1
  have h1'' := fun X => (gamma_lc_squares_mul X).2.1
  have h2'' := fun X => (gamma_lc_squares_mul X).2.2
  have key : ∃ r : ℂ, c₃ / (d - 4) = r ∧ c₃ * (d - 4) = r * (d - 4) ^ 2 := by
    refine ⟨_, rfl, ?_⟩
    by_cases h : d - 4 = 0
    · simp [h]
    · field_simp
  obtain ⟨r, hr, hr'⟩ := key
  have hc : c₃ * (H.lsq * ((d - 2) * (4 - d))) = -(H.lsq * (d - 2) * (r * (d - 4) ^ 2)) := by
    rw [← hr']; ring
  rw [hc]
  by_cases h0 : c₀ = 0 <;> by_cases h1 : c₁ = 0 <;> by_cases h2 : c₂ = 0 <;>
    by_cases h3 : c₃ = 0 <;>
    simp [-Complex.coe_smul, GE.flatMatD, h0, h1, h2, h3, hx, Chain.uncrossSplitEps,
      Chain.cdrTermEps, Chain.toWord, Chain.wsum, Chain.Atom.vecOf, Chain.ltCount, Chain.labelFree,
      Chain.DiracWord.prod, Chain.rules_γ, Chain.Atom.isLT, Chain.LPoly.zeroW, List.countP_cons,
      Chain.elimN, Chain.pickLabel, List.filterMap, Chain.innermost, Chain.Atom.label?,
      Chain.elimTerm, Chain.splitPair, Chain.splitAux, Chain.Atom.hasLabel, Chain.cpair,
      Chain.cpairRev, Chain.splitLT2, Chain.splitLT, Chain.freshLabel, List.findSome?_cons,
      mul_assoc, crossMat] <;>
    first
    | (have hr0 : r = 0 := by rw [← hr, h3, zero_div]
       first
         | (simp [hr0]; done)
         | (simp only [hr0]; module))
    | (simp only [hr, hS, hn, h1', h2', hn', h1'', h2'', mul_add, mul_sub, mul_smul_comm, mul_one]
       module)

set_option maxHeartbeats 3200000 in
/-- **[R.15a.3.p2.v141d]** [GE.E24g] of the crossed line read against the flow, momenta photon mode: the image of
[R.15a.3.p2.v94f]. -/
theorem GE.flatMatD_cross_momenta_rev {nf : ℕ} {Γ : CutGraph nf} (H : GE.HardSplit Γ) (hx : H.extra = true)
    (d c₀ c₁ c₂ c₃ : ℂ) (hd : d ≠ 4 ∨ H.lsq = 0) (P a b c : Fin 4 → ℂ) :
    GE.flatMatD H d [(c₀, [.idx 4, .vec a, .vec P, .vec b, .idx 4, .vec c, .vec P]),
        (c₁, [.idx 4, .vec a, .vec P, .lT, .idx 4, .vec c, .vec P]),
        (c₂, [.idx 4, .lT, .vec P, .vec b, .idx 4, .vec c, .vec P]),
        (c₃, [.idx 4, .lT, .vec P, .lT, .idx 4, .vec c, .vec P])] =
      cjM (c₀ • crossMatP d 0 P c b a + (c₃ * (H.lsq * (d - 2))) • (γ P * γ c * γ P)) := by
  rw [map_add, map_smul, map_smul, cjM_crossMatP, cjM_three, zero_mul, zero_smul, add_zero]
  obtain ⟨hn, h1', h2'⟩ := gamma_lc_squares
  have hS := gamma_lc_sandwich P
  have hS' : ∀ X, γ FourD.nP * (γ P * (γ FourD.nM * X)) = (-2 : ℂ) • (γ P * X) - γ FourD.nM * (γ P * (γ FourD.nP * X)) +
      γ FourD.e1 * (γ P * (γ FourD.e1 * X)) + γ FourD.e2 * (γ P * (γ FourD.e2 * X)) := fun X => by
    have h := congrArg (· * X) hS
    simpa only [mul_assoc, add_mul, sub_mul, smul_mul_assoc] using h
  have hn' := fun X => (gamma_lc_squares_mul X).1
  have h1'' := fun X => (gamma_lc_squares_mul X).2.1
  have h2'' := fun X => (gamma_lc_squares_mul X).2.2
  obtain ⟨r, hr⟩ : ∃ r : ℂ, c₃ / (d - 4) = r := ⟨_, rfl⟩
  have hc' : c₃ * (H.lsq * (d - 2)) = r * (d - 4) * (H.lsq * (d - 2)) := by
    rcases hd with hd | hd
    · rw [← hr, div_mul_cancel₀ _ (sub_ne_zero.mpr hd)]
    · simp [hd]
  rw [hc']
  by_cases h0 : c₀ = 0 <;> by_cases h1 : c₁ = 0 <;> by_cases h2 : c₂ = 0 <;>
    by_cases h3 : c₃ = 0 <;>
    simp [-Complex.coe_smul, GE.flatMatD, h0, h1, h2, h3, hx, Chain.uncrossSplitEps,
      Chain.cdrTermEps, Chain.toWord, Chain.wsum, Chain.Atom.vecOf, Chain.ltCount, Chain.labelFree,
      Chain.DiracWord.prod, Chain.rules_γ, Chain.Atom.isLT, Chain.LPoly.zeroW, List.countP_cons,
      Chain.elimN, Chain.pickLabel, List.filterMap, Chain.innermost, Chain.Atom.label?,
      Chain.elimTerm, Chain.splitPair, Chain.splitAux, Chain.Atom.hasLabel, Chain.cpair,
      Chain.cpairRev, Chain.splitLT2, Chain.splitLT, Chain.freshLabel, List.findSome?_cons,
      mul_assoc, sub_mul, add_mul, smul_mul_assoc] <;>
    first
    | (have hr0 : r = 0 := by rw [← hr, h3, zero_div]
       try simp only [hr0, mul_add, mul_sub, mul_smul_comm]
       module)
    | (simp only [hr, hS, hS', hn, h1', h2', hn', h1'', h2'', mul_add, mul_sub, mul_smul_comm, mul_one]
       module)

end DISFact
