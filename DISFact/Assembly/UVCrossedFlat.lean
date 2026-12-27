import DISFact.Assembly.UVCancelVertexLeftScalar

/-!
# [R.15a.3.p2] The crossed seven-atom line of the vertex correction in `d` dimensions (B62 V9.1)

The Dirac line of the vertex correction with a Feynman-gauge gluon is
`γ^μ c̸ γ^ρ (b̸ | l̸_T) γ_μ (a̸ | l̸_T) γ_ρ` (metric photon mode) or `P̸ c̸ γ^ρ (b̸ | l̸_T) P̸ (a̸
| l̸_T) γ_ρ`
(momenta mode). Closed forms of its flat matrix [GE.E24g] in the scheme `H.extra = true`
(`l_reg` in the extra `−2ε` dimensions, [N.E2]). No graph data.
-/

namespace DISFact

open Chain

variable {nf : ℕ}

set_option maxHeartbeats 1600000 in
/-- **[R.15a.3.p2.v94a]** The four-dimensional contraction in light-cone form:
`n̸ v̸ n̸̄ + n̸̄ v̸ n̸ − e̸₁ v̸ e̸₁ − e̸₂ v̸ e̸₂ = −2 v̸`. -/
theorem gamma_lc_sandwich (v : Fin 4 → ℂ) :
    DiracModel4.γ FourD.nP * (DiracModel4.γ v * DiracModel4.γ FourD.nM) = (-2 : ℂ) • DiracModel4.γ v - DiracModel4.γ FourD.nM * (DiracModel4.γ v * DiracModel4.γ FourD.nP) +
      DiracModel4.γ FourD.e1 * (DiracModel4.γ v * DiracModel4.γ FourD.e1) + DiracModel4.γ FourD.e2 * (DiracModel4.γ v * DiracModel4.γ FourD.e2) := by
  have hI : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq]; ring
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [DiracModel4.γ, DiracModel4.slashM, FourD.nP, FourD.nM, FourD.e1, FourD.e2,
      Matrix.mul_apply, Fin.sum_univ_four] <;>
    ring_nf <;> try (simp only [hI, Complex.I_sq]; ring_nf)

/-- **[R.15a.3.p2.v94b]** `n̸̄ n̸ = 2 − n̸ n̸̄`, `e̸₁² = e̸₂² = −1`. -/
theorem gamma_lc_squares :
    DiracModel4.γ FourD.nM * DiracModel4.γ FourD.nP = (2 : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) - DiracModel4.γ FourD.nP * DiracModel4.γ FourD.nM ∧
      DiracModel4.γ FourD.e1 * DiracModel4.γ FourD.e1 = (-1 : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) ∧
      DiracModel4.γ FourD.e2 * DiracModel4.γ FourD.e2 = (-1 : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
  refine ⟨?_, ?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [DiracModel4.γ, DiracModel4.slashM, FourD.nP, FourD.nM, FourD.e1, FourD.e2,
      Matrix.mul_apply, Fin.sum_univ_four] <;>
    ring_nf

/-- **[R.15a.3.p2.v94b1]** [R.15a.3.p2.v94b] inside a product. -/
theorem gamma_lc_squares_mul (X : Matrix (Fin 4) (Fin 4) ℂ) :
    DiracModel4.γ FourD.nM * (DiracModel4.γ FourD.nP * X) = (2 : ℂ) • X - DiracModel4.γ FourD.nP * (DiracModel4.γ FourD.nM * X) ∧
      DiracModel4.γ FourD.e1 * (DiracModel4.γ FourD.e1 * X) = (-1 : ℂ) • X ∧ DiracModel4.γ FourD.e2 * (DiracModel4.γ FourD.e2 * X) = (-1 : ℂ) • X := by
  obtain ⟨h0, h1, h2⟩ := gamma_lc_squares
  simp only [← mul_assoc, h0, h1, h2, sub_mul, smul_mul_assoc, one_mul, and_self]

/-- **[R.15a.3.p2.v94c]** The matrix of the metric photon mode: `γ^μ c̸ γ^ρ b̸ γ_μ a̸ γ_ρ` in `d`
dimensions, plus `s = l_reg²` times the part with both `b̸`, `a̸` replaced by `l̸_T`. -/
noncomputable def crossMat (d s : ℂ) (c b a : Fin 4 → ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  (8 - 2 * d) • (DiracModel4.γ b * DiracModel4.γ c * DiracModel4.γ a) - (4 : ℂ) • (DiracModel4.γ a * DiracModel4.γ c * DiracModel4.γ b) - ((d - 2) * (d - 4)) • (DiracModel4.γ c * DiracModel4.γ b * DiracModel4.γ a) +
    (4 - 2 * d) • (DiracModel4.γ c * DiracModel4.γ a * DiracModel4.γ b) + (s * ((d - 2) * (4 - d))) • DiracModel4.γ c

/-- **[R.15a.3.p2.v94d]** The matrix of the momenta photon mode: `P̸ c̸ γ^ρ b̸ P̸ a̸ γ_ρ` in `d`
dimensions, plus the `l_reg²` part `(d − 2) l_reg² P̸ c̸ P̸`. -/
noncomputable def crossMatP (d s : ℂ) (P c b a : Fin 4 → ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  DiracModel4.γ P * DiracModel4.γ c * ((2 : ℂ) • (DiracModel4.γ a * DiracModel4.γ b * DiracModel4.γ P) - (2 : ℂ) • (DiracModel4.γ P * DiracModel4.γ b * DiracModel4.γ a) + (2 - d) • (DiracModel4.γ b * DiracModel4.γ P * DiracModel4.γ a)) +
    (s * (d - 2)) • (DiracModel4.γ P * DiracModel4.γ c * DiracModel4.γ P)

set_option maxHeartbeats 3200000 in
/-- **[R.15a.3.p2.v94e]** [GE.E24g] of the crossed line, metric photon mode (`H.extra = true`).
The terms with one
`l̸_T` drop out. Also at `d = 4`, where the `l_reg²` part vanishes on both sides. -/
theorem GE.flatMatD_cross_metric {Γ : CutGraph nf} (H : GE.HardSplit Γ) (hx : H.extra = true)
    (d c₀ c₁ c₂ c₃ : ℂ) (a b c : Fin 4 → ℂ) :
    GE.flatMatD H d [(c₀, [.idx 12, .vec c, .idx 4, .vec b, .idx 12, .vec a, .idx 4]),
        (c₁, [.idx 12, .vec c, .idx 4, .vec b, .idx 12, .lT, .idx 4]),
        (c₂, [.idx 12, .vec c, .idx 4, .lT, .idx 12, .vec a, .idx 4]),
        (c₃, [.idx 12, .vec c, .idx 4, .lT, .idx 12, .lT, .idx 4])] =
      c₀ • crossMat d 0 c b a + (c₃ * (H.lsq * ((d - 2) * (4 - d)))) • DiracModel4.γ c := by
  obtain ⟨hn, h1', h2'⟩ := gamma_lc_squares
  have hS := gamma_lc_sandwich c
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
    | (simp only [hr, hS, hn, h1', h2', mul_sub, mul_smul_comm, mul_one]
       module)

set_option maxHeartbeats 3200000 in
/-- **[R.15a.3.p2.v94f]** [GE.E24g] of the crossed line, momenta photon mode (`H.extra = true`),
`d ≠ 4` or `l_reg² = 0`: at
`d = 4` the pipeline [N.E2] divides by `d − 4 = 0`, and the `l_reg²` part of the Lean value is
`0`. -/
theorem GE.flatMatD_cross_momenta {Γ : CutGraph nf} (H : GE.HardSplit Γ) (hx : H.extra = true)
    (d c₀ c₁ c₂ c₃ : ℂ) (hd : d ≠ 4 ∨ H.lsq = 0) (P a b c : Fin 4 → ℂ) :
    GE.flatMatD H d [(c₀, [.vec P, .vec c, .idx 4, .vec b, .vec P, .vec a, .idx 4]),
        (c₁, [.vec P, .vec c, .idx 4, .vec b, .vec P, .lT, .idx 4]),
        (c₂, [.vec P, .vec c, .idx 4, .lT, .vec P, .vec a, .idx 4]),
        (c₃, [.vec P, .vec c, .idx 4, .lT, .vec P, .lT, .idx 4])] =
      c₀ • crossMatP d 0 P c b a + (c₃ * (H.lsq * (d - 2))) • (DiracModel4.γ P * DiracModel4.γ c * DiracModel4.γ P) := by
  obtain ⟨hn, h1', h2'⟩ := gamma_lc_squares
  have hS := gamma_lc_sandwich P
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
      mul_assoc, crossMatP] <;>
    first
    | (have hr0 : r = 0 := by rw [← hr, h3, zero_div]
       try simp only [hr0, mul_add, mul_sub, mul_smul_comm]
       module)
    | (simp only [hr, hS, hn, h1', h2', hn', h1'', h2'', mul_add, mul_sub, mul_smul_comm, mul_one]
       module)

end DISFact
