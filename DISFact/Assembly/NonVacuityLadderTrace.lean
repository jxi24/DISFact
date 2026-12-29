import DISFact.Assembly.HardKernelRegionRealRungTrace
import DISFact.Assembly.NonVacuityStruckTrace

/-!
# [P5.V.1.L2] The traces of the exact ladder cut

The chain `γ^α r̸ (photon) k̸ (photon) r̸ γ_α` with the off-shell quark momentum `r` on both uncut lines and `k = r + q` on the
cut line. For the momentum photon mode the target vector `P` is massive, so the words of the region term are not enough.
-/

namespace DISFact.NonVac

open Complex Filter Set Topology MeasureTheory Chain _root_.DISFact.GE _root_.DISFact.PartonicEval _root_.DISFact.RegionReal
  _root_.DISFact.HardKernelReal

variable {nf : ℕ} {f : Fin nf} {Γ : CutGraph nf} {H : HardSplit Γ} {d k : ℂ}

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 12800000 in
/-- **[P5.V.1.L2.h1]** The rung in the momentum photon mode with a massive `P`, with its pairs of `l̸_T`. -/
theorem rawMat_rung_massive (hd : d ≠ 4) (P a b c v : Fin 4 → ℂ) :
    rawMat H d [(k, [.idx 8, .vec a, .vec P, .vec b, .vec P, .vec c, .idx 8])] = some (k • rungMat d P a b c) ∧
    rawMat H d [(k, [.idx 8, .lT, .vec P, .lT, .vec P, .vec v, .idx 8])] =
      some (k • ((-(H.lsq * (2 - d) * DiracModel4.g P P) : ℂ) • DiracModel4.γ v)) ∧
    rawMat H d [(k, [.idx 8, .vec v, .vec P, .lT, .vec P, .lT, .idx 8])] =
      some (k • ((-(H.lsq * (2 - d) * DiracModel4.g P P) : ℂ) • DiracModel4.γ v)) ∧
    rawMat H d [(k, [.idx 8, .lT, .vec P, .vec v, .vec P, .lT, .idx 8])] =
      some (k • ((-(H.lsq * (2 - d)) * (2 * DiracModel4.g P v) : ℂ) • DiracModel4.γ P +
        (H.lsq * (2 - d) * DiracModel4.g P P : ℂ) • DiracModel4.γ v)) := by
  obtain ⟨hs, h1', h2'⟩ := gamma_lc_squares
  have hS := gamma_lc_sandwich P
  have hSv := gamma_lc_sandwich v
  have hn' := fun X => (gamma_lc_squares_mul X).1
  have h1'' := fun X => (gamma_lc_squares_mul X).2.1
  have h2'' := fun X => (gamma_lc_squares_mul X).2.2
  have hPP : DiracModel4.γ P * DiracModel4.γ P = (DiracModel4.g P P) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
    rw [DiracModel4.slash_mul_self]
  have hPX : ∀ X, DiracModel4.γ P * (DiracModel4.γ P * X) = (DiracModel4.g P P) • X := fun X => by
    rw [← mul_assoc, hPP, smul_mul_assoc, one_mul]
  have hw := fun w => slash_sandwich P w
  have hwX : ∀ w X, DiracModel4.γ P * (DiracModel4.γ w * (DiracModel4.γ P * X)) =
      (2 * DiracModel4.g P w) • (DiracModel4.γ P * X) - (DiracModel4.g P P) • (DiracModel4.γ w * X) := fun w X => by
    rw [← mul_assoc (DiracModel4.γ w), ← mul_assoc, hw, sub_mul, smul_mul_assoc, smul_mul_assoc]
  have hvP : DiracModel4.g v P = DiracModel4.g P v := (DiracModelD.rules 4).g_symm v P
  have hT : ∀ w X, DiracModel4.γ FourD.nP * (DiracModel4.γ w * (DiracModel4.γ FourD.nM * X)) =
      ((-2 : ℂ) • DiracModel4.γ w - DiracModel4.γ FourD.nM * (DiracModel4.γ w * DiracModel4.γ FourD.nP) +
        DiracModel4.γ FourD.e1 * (DiracModel4.γ w * DiracModel4.γ FourD.e1) +
        DiracModel4.γ FourD.e2 * (DiracModel4.γ w * DiracModel4.γ FourD.e2)) * X := fun w X => by
    rw [← gamma_lc_sandwich w]; simp only [mul_assoc]
  have hS2 := gamma_lc_sandwich_two
  have hS2X : ∀ a b X, DiracModel4.γ FourD.nP * (DiracModel4.γ a * (DiracModel4.γ b * (DiracModel4.γ FourD.nM * X))) =
      ((4 * DiracModel4.g a b) • (1 : Matrix (Fin 4) (Fin 4) ℂ) -
        DiracModel4.γ FourD.nM * (DiracModel4.γ a * (DiracModel4.γ b * DiracModel4.γ FourD.nP)) +
        DiracModel4.γ FourD.e1 * (DiracModel4.γ a * (DiracModel4.γ b * DiracModel4.γ FourD.e1)) +
        DiracModel4.γ FourD.e2 * (DiracModel4.γ a * (DiracModel4.γ b * DiracModel4.γ FourD.e2))) * X := fun a b X => by
    rw [← hS2]; simp only [mul_assoc]
  obtain ⟨r, hr⟩ : ∃ r : ℂ, k / (d - 4) = r := ⟨_, rfl⟩
  have hk : k = r * (d - 4) := by rw [← hr, div_mul_cancel₀ _ (sub_ne_zero.mpr hd)]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [-Complex.coe_smul, rawMat, uncrossSplitEps, cdrTermEps, toWord, wsum, Atom.vecOf, ltCount, labelFree,
      DiracWord.prod, rules_γ, Atom.isLT, LPoly.zeroW, List.countP_cons, List.findSome?_cons, elimN, pickLabel,
      List.filterMap, innermost, Atom.label?, elimTerm, splitPair, splitAux, Atom.hasLabel, cpair, cpairRev,
      splitLT2, splitLT, freshLabel, mul_assoc, rungMat]
    try module
  all_goals
    simp [-Complex.coe_smul, rawMat, uncrossSplitEps, cdrTermEps, toWord, wsum, Atom.vecOf, ltCount, labelFree,
      DiracWord.prod, rules_γ, Atom.isLT, LPoly.zeroW, List.countP_cons, List.findSome?_cons, elimN, pickLabel,
      List.filterMap, innermost, Atom.label?, elimTerm, splitPair, splitAux, Atom.hasLabel, cpair, cpairRev,
      splitLT2, splitLT, freshLabel, mul_assoc]
  all_goals
    simp only [hr, hS, hSv, hT, hS2, hS2X, hs, h1', h2', hn', h1'', h2'', hPP, hPX, mul_add, mul_sub, add_mul, sub_mul,
      mul_smul_comm, smul_mul_assoc, mul_one, one_mul, mul_assoc, mul_zero, smul_zero, hw v, hwX v, hvP]
    rw [hk]
    try module

/-- **[P5.V.1.L2.h2]** The trace of the momentum words with `γ⁻/2`, massive `P`, `z` the square of the extra part of `r`. -/
theorem trace_rung_massive (d z : ℂ) (P n r k : Fin 4 → ℂ) :
    ((rungMat d P r k r + ((-(z * (2 - d) * DiracModel4.g P P)) • DiracModel4.γ r +
      ((-(z * (2 - d)) * (2 * DiracModel4.g P k)) • DiracModel4.γ P + (z * (2 - d) * DiracModel4.g P P) • DiracModel4.γ k +
        (-(z * (2 - d) * DiracModel4.g P P)) • DiracModel4.γ r))) * ((1 / 2 : ℂ) • DiracModel4.γ n)).trace =
      2 * (2 - d) * (2 * (2 * DiracModel4.g P k * DiracModel4.g P r - DiracModel4.g P P * (DiracModel4.g r k + z)) *
        DiracModel4.g r n - (DiracModel4.g r r + z) * (2 * DiracModel4.g P k * DiracModel4.g P n -
          DiracModel4.g P P * DiracModel4.g k n)) := by
  have hPP : DiracModel4.γ P * DiracModel4.γ P = (DiracModel4.g P P) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
    rw [DiracModel4.slash_mul_self]
  have hPX : ∀ X, DiracModel4.γ P * (DiracModel4.γ P * X) = (DiracModel4.g P P) • X := fun X => by
    rw [← mul_assoc, hPP, smul_mul_assoc, one_mul]
  have hw := fun w => slash_sandwich P w
  have hwX : ∀ w X, DiracModel4.γ P * (DiracModel4.γ w * (DiracModel4.γ P * X)) =
      (2 * DiracModel4.g P w) • (DiracModel4.γ P * X) - (DiracModel4.g P P) • (DiracModel4.γ w * X) := fun w X => by
    rw [← mul_assoc (DiracModel4.γ w), ← mul_assoc, hw, sub_mul, smul_mul_assoc, smul_mul_assoc]
  have h2 : ∀ v w X, DiracModel4.γ P * (DiracModel4.γ v * (DiracModel4.γ w * (DiracModel4.γ P * X))) =
      (2 * DiracModel4.g P w) • (DiracModel4.γ P * (DiracModel4.γ v * X)) -
        ((2 * DiracModel4.g P v) • (DiracModel4.γ P * (DiracModel4.γ w * X)) -
          (DiracModel4.g P P) • (DiracModel4.γ v * (DiracModel4.γ w * X))) := fun v w X => by
    have h := DiracModel4.anticomm P w
    rw [Algebra.algebraMap_eq_smul_one] at h
    have h1 : DiracModel4.γ w * DiracModel4.γ P = (2 * DiracModel4.g P w) • 1 - DiracModel4.γ P * DiracModel4.γ w :=
      eq_sub_of_add_eq' h
    rw [← mul_assoc (DiracModel4.γ w), h1, sub_mul, smul_mul_assoc, one_mul, mul_sub, mul_sub, mul_smul_comm, mul_smul_comm,
      mul_assoc, hwX]
  have s1 : DiracModel4.g r P = DiracModel4.g P r := (DiracModelD.rules 4).g_symm r P
  have s2 : DiracModel4.g k P = DiracModel4.g P k := (DiracModelD.rules 4).g_symm k P
  have s3 : DiracModel4.g k r = DiracModel4.g r k := (DiracModelD.rules 4).g_symm k r
  unfold rungMat
  simp only [add_mul, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, hwX, h2, hPX, mul_sub, Matrix.trace_add,
    Matrix.trace_sub, Matrix.trace_smul, trace4, RegionReal.trace_two, smul_eq_mul, s1, s2, s3, smul_sub, smul_add]
  ring

/-! ### The matrices of the hard line -/

/-- **[P5.V.1.L2.d1]** The matrices of the eight words of the rung in the momentum photon mode, massive `P`. -/
noncomputable def rungWordM (d z : ℂ) (P r k : Fin 4 → ℂ) : Bool → Bool → Bool → Matrix (Fin 4) (Fin 4) ℂ
  | false, false, false => rungMat d P r k r
  | false, true, true => (-(z * (2 - d) * DiracModel4.g P P)) • DiracModel4.γ r
  | true, true, false => (-(z * (2 - d) * DiracModel4.g P P)) • DiracModel4.γ r
  | true, false, true => (-(z * (2 - d)) * (2 * DiracModel4.g P k)) • DiracModel4.γ P +
      (z * (2 - d) * DiracModel4.g P P) • DiracModel4.γ k
  | _, _, _ => 0

/-- **[P5.V.1.L2.d2]** The numerator of the metric photon mode: `2 (r·k) r⁻ - r² k⁻`, with `X = r²`, `D = r·k` in `d` dimensions. -/
noncomputable def ladN1 (X D : ℝ) (r k : LC) : ℝ := 2 * D * r.minus - X * k.minus

/-- **[P5.V.1.L2.d3]** The numerator of the momentum photon mode, massive `P`. -/
noncomputable def ladN2 (X D : ℝ) (P r k : LC) : ℝ :=
  2 * (2 * LC.dot P k * LC.dot P r - LC.dot P P * D) * r.minus - X * (2 * LC.dot P k * P.minus - LC.dot P P * k.minus)

set_option maxHeartbeats 3200000 in
/-- **[P5.V.1.L2.a] The two traces of the exact ladder cut.** The uncut lines carry `r`, the cut line `k`, each with
`σ l̸_T` in the extra dimensions; `X` is the square of `r`. -/
theorem trace_ladder_exact (t : Term (ladderG f)) (hins : ∀ h, t.ins h = 1) (hres : ∀ h, t.res h = none)
    (H : HardSplit (ladderG f)) (hx : H.extra = true) (η : ℝ) {d : ℂ} (hd : d ≠ 4) {r k P : LC} {σ : ℂ}
    {X : ℝ} (hσ : σ * σ = 1) (m6 : t.propMom (6 : Fin 12) H.loops = r) (m2 : t.propMom (2 : Fin 12) H.loops = k)
    (m4 : t.propMom (4 : Fin 12) H.loops = r) (c6 : ltCoeff t H.dir (6 : Fin 12) = σ)
    (c2 : ltCoeff t H.dir (2 : Fin 12) = σ) (c4 : ltCoeff t H.dir (4 : Fin 12) = σ)
    (hX : X = LC.dot r r + H.lsq) (hP : t.kin.projectorP = P) :
    Matrix.trace (hardMat t H η d [0, 6, 2, 4, 9] .metric * ((1 / 2 : ℂ) • DiracModel4.γ (cvec ⟨1, 0, 0⟩))) =
      (-((4 * Real.pi) ^ 2 * (t.kin.charge f : ℂ) ^ 2 / ((X ^ 2 + η ^ 2 : ℝ) : ℂ))) *
        (2 * (2 - d) ^ 2 * (ladN1 X (LC.dot r k + H.lsq) r k : ℂ)) ∧
    Matrix.trace (hardMat t H η d [0, 6, 2, 4, 9] .momenta * ((1 / 2 : ℂ) • DiracModel4.γ (cvec ⟨1, 0, 0⟩))) =
      (-((4 * Real.pi) ^ 2 * (t.kin.charge f : ℂ) ^ 2 / ((X ^ 2 + η ^ 2 : ℝ) : ℂ))) *
        (2 * (2 - d) * (ladN2 X (LC.dot r k + H.lsq) P r k : ℂ)) := by
  unfold ladN1 ladN2
  have hn : ∀ A : LC, LC.dot A ⟨1, 0, 0⟩ = A.minus := fun A => by simp [LC.dot]
  have s6 : sqD t H (6 : Fin 12) = X := by
    unfold sqD; rw [m6, c6, sq, hσ, hX]; push_cast; ring
  have s4 : sqD t H (4 : Fin 12) = X := by
    unfold sqD; rw [m4, c4, sq, hσ, hX]; push_cast; ring
  have L1 := line_prop t hins hres H η (ho := (6 : Fin 12)) rfl rfl
  have L2 := line_cut t hins hres H η (ho := (2 : Fin 12)) rfl rfl rfl
  have L3 := line_prop t hins hres H η (ho := (4 : Fin 12)) rfl rfl
  rw [m6, c6] at L1
  rw [m2, c2] at L2
  rw [m4, c4] at L3
  have V1 := fun pm => vertex_qqg t H pm (ho := (6 : Fin 12)) (hg := (8 : Fin 12)) (r := (8 : Fin 12)) (f := f) (-1) rfl
    (by simp (config := {decide := true}) [findField, hList, List.finRange_succ]) rfl (by simp)
  have V2 := fun pm => vertex_current t H pm [((8 : Fin 12), (-1, .label, .label))] (ho := (2 : Fin 12)) (f := f) rfl
  have V3 := fun pm => vertex_current t H pm [((8 : Fin 12), (-1, .label, .label))] (ho := (4 : Fin 12)) (f := f) rfl
  have V4 := fun pm => vertex_qqg t H pm (ho := (9 : Fin 12)) (hg := (11 : Fin 12)) (r := (8 : Fin 12)) (f := f) (-1) rfl
    (by simp (config := {decide := true}) [findField, hList, List.finRange_succ]) rfl (by simp)
  have hf := rung_factor (t.kin.charge f) X η
  have p6 : propFac t H η (6 : Fin 12) = Chain.sideConj true I / Model.SM.feynmanDenom true X η := by
    unfold propFac; rw [s6]; rfl
  have p4 : propFac t H η (4 : Fin 12) = Chain.sideConj false I / Model.SM.feynmanDenom false X η := by
    unfold propFac; rw [s4]; rfl
  constructor
  · have h := chain5_mat t H hx η d .metric (8 : Fin 12) (-1) (h0 := (0 : Fin 12)) L1 L2 L3 (V1 _) (V2 _) (V3 _) (V4 _)
      (rungWord d H.lsq (cvec r) (cvec k)) (by
        intro i j l a ha _ _ _
        have n0 := rawMat_nested H (d := d) (m := 8) (n := 12) ha (by decide) (cvec r) (cvec k) (cvec r)
        obtain ⟨n1, n2, -⟩ := rawMat_nested_lT H (k := a) (m := 8) (n := 12) hd (by decide) (.inl rfl) (.inr rfl) (cvec r)
        obtain ⟨-, -, n3⟩ := rawMat_nested_lT H (k := a) (m := 8) (n := 12) hd (by decide) (.inl rfl) (.inr rfl) (cvec k)
        cases i <;> cases j <;> cases l
        · exact n0
        · exact rawMat_odd H d a rfl
        · exact rawMat_odd H d a rfl
        · exact n2
        · exact rawMat_odd H d a rfl
        · exact n3
        · exact n1
        · exact rawMat_odd H d a (by simp [ltCount, lineAtom, photonAtom, Atom.isLT, List.countP_cons]))
    have h' : hardMat t H η d [0, 6, 2, 4, 9] .metric = (-((4 * Real.pi) ^ 2 * (t.kin.charge f : ℂ) ^ 2 /
        ((X ^ 2 + η ^ 2 : ℝ) : ℂ))) • (nestMat d (cvec r) (cvec k) (cvec r) +
          ((H.lsq * (2 - d) ^ 2 : ℂ) • DiracModel4.γ (cvec r) + ((-(H.lsq * (2 - d) ^ 2) : ℂ) • DiracModel4.γ (cvec k) +
            (H.lsq * (2 - d) ^ 2 : ℂ) • DiracModel4.γ (cvec r)))) := by
      refine h.trans ?_
      rw [p6, p4]
      refine congrArg₂ (· • ·) hf ?_
      simp only [rungWord, hσ, smul_zero, add_zero, one_smul]
      abel
    rw [h', smul_mul_assoc, Matrix.trace_smul, trace_rungWord, smul_eq_mul]
    simp only [g_cvec, hn]
    rw [hX]
    push_cast
    ring
  · have h := chain5_mat t H hx η d .momenta (8 : Fin 12) (-1) (h0 := (0 : Fin 12)) L1 L2 L3 (V1 _) (V2 _) (V3 _) (V4 _)
      (rungWordM d H.lsq (cvec P) (cvec r) (cvec k)) (by
        intro i j l a ha _ _ _
        obtain ⟨n0, n1, n2, -⟩ := rawMat_rung_massive (H := H) (k := a) hd (cvec P) (cvec r) (cvec k) (cvec r) (cvec r)
        obtain ⟨-, -, -, n3⟩ := rawMat_rung_massive (H := H) (k := a) hd (cvec P) (cvec r) (cvec k) (cvec r) (cvec k)
        simp only [photonAtom, hP]
        cases i <;> cases j <;> cases l
        · exact n0
        · exact rawMat_odd H d a rfl
        · exact rawMat_odd H d a rfl
        · exact n2
        · exact rawMat_odd H d a rfl
        · exact n3
        · exact n1
        · exact rawMat_odd H d a (by simp [ltCount, lineAtom, photonAtom, Atom.isLT, List.countP_cons]))
    have h' : hardMat t H η d [0, 6, 2, 4, 9] .momenta = (-((4 * Real.pi) ^ 2 * (t.kin.charge f : ℂ) ^ 2 /
        ((X ^ 2 + η ^ 2 : ℝ) : ℂ))) • (rungMat d (cvec P) (cvec r) (cvec k) (cvec r) +
          ((-(H.lsq * (2 - d) * DiracModel4.g (cvec P) (cvec P)) : ℂ) • DiracModel4.γ (cvec r) +
          ((-(H.lsq * (2 - d)) * (2 * DiracModel4.g (cvec P) (cvec k)) : ℂ) • DiracModel4.γ (cvec P) +
            (H.lsq * (2 - d) * DiracModel4.g (cvec P) (cvec P) : ℂ) • DiracModel4.γ (cvec k) +
            (-(H.lsq * (2 - d) * DiracModel4.g (cvec P) (cvec P)) : ℂ) • DiracModel4.γ (cvec r)))) := by
      refine h.trans ?_
      rw [p6, p4]
      refine congrArg₂ (· • ·) hf ?_
      simp only [rungWordM, hσ, smul_zero, add_zero, one_smul]
      abel
    rw [h', smul_mul_assoc, Matrix.trace_smul, trace_rung_massive, smul_eq_mul]
    simp only [g_cvec, hn]
    rw [hX]
    push_cast
    ring

end DISFact.NonVac
