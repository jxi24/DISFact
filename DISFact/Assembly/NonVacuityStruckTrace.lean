import DISFact.Assembly.NonVacuityStruckPre

/-!
# [P5.V.1.S1] The traces of the exact real cut of the struck line

`K` is the momentum of the two uncut struck lines, `K - l` the one of the cut quark. On shell `K · (K - l) = K²/2`. The
metric photon mode gives `K² l⁻`, the momenta mode gives `K² (P⁻)² l⁺`.
-/

namespace DISFact.NonVac

open Complex _root_.DISFact.GE _root_.DISFact.PartonicEval _root_.DISFact.CtGraphs
  _root_.DISFact.OrderTwo _root_.DISFact.HardKernelReal _root_.DISFact.RegionReal

variable {nf : ℕ} {f : Fin nf}

/-- **[P5.V.1.S1.c7]** `a̸ b̸ a̸ = 2 (a·b) a̸ - a² b̸`. -/
theorem slash_sandwich (a b : Fin 4 → ℂ) : DiracModel4.γ a * (DiracModel4.γ b * DiracModel4.γ a) =
    (2 * DiracModel4.g a b) • DiracModel4.γ a - DiracModel4.g a a • DiracModel4.γ b := by
  have h := DiracModel4.anticomm a b
  rw [Algebra.algebraMap_eq_smul_one] at h
  have h1 : DiracModel4.γ b * DiracModel4.γ a = (2 * DiracModel4.g a b) • 1 - DiracModel4.γ a * DiracModel4.γ b :=
    eq_sub_of_add_eq' h
  rw [h1, mul_sub, mul_smul_comm, mul_one, ← mul_assoc, DiracModel4.slash_mul_self, smul_mul_assoc, one_mul]

/-- **[P5.V.1.S1.c8]** The momenta-mode trace, `P_T = 0`. -/
theorem trace_momenta_exact (d : ℂ) (P K Q : LC) (hP : P.perp = 0) (hKQ : 2 * LC.dot K Q = LC.dot K K) :
    (DiracModel4.γ (cvec P) * ((2 - d) • (DiracModel4.γ (cvec K) * (DiracModel4.γ (cvec Q) *
      (DiracModel4.γ (cvec K) * DiracModel4.γ (cvec P))))) * ((1 / 2 : ℂ) • DiracModel4.γ (cvec ⟨1, 0, 0⟩))).trace =
      4 * (2 - d) * ((LC.dot K K * P.minus ^ 2 * (K.plus - Q.plus) : ℝ) : ℂ) := by
  have e : DiracModel4.γ (cvec K) * (DiracModel4.γ (cvec Q) * (DiracModel4.γ (cvec K) * DiracModel4.γ (cvec P))) =
      (LC.dot K K : ℂ) • (DiracModel4.γ (cvec K) * DiracModel4.γ (cvec P)) -
        (LC.dot K K : ℂ) • (DiracModel4.γ (cvec Q) * DiracModel4.γ (cvec P)) := by
    have h1 := slash_sandwich (cvec K) (cvec Q)
    rw [g_cvec, g_cvec, show (2 * (LC.dot K Q : ℂ)) = (LC.dot K K : ℂ) by exact_mod_cast hKQ] at h1
    rw [← mul_assoc (DiracModel4.γ (cvec Q)), ← mul_assoc, h1, sub_mul, smul_mul_assoc, smul_mul_assoc]
  rw [e]
  simp only [mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, smul_sub, Matrix.trace_smul, Matrix.trace_sub, mul_assoc,
    trace4, g_cvec, smul_eq_mul]
  simp only [LC.dot, hP, inner_zero_left, inner_zero_right]
  push_cast
  ring

/-- **[P5.V.1.S1.d10]** The common factor of both traces: couplings and propagators at `i0 = η`. -/
noncomputable def struckFac (e η KK : ℝ) : ℂ :=
  (4 * Real.pi) ^ 2 * (e : ℂ) ^ 2 / (Model.SM.feynmanDenom true (KK : ℝ) η * Model.SM.feynmanDenom false (KK : ℝ) η)

set_option maxHeartbeats 1600000 in
/-- **[P5.V.1.S1.c9] The two traces of the exact struck line**, real cut: `K` on both uncut lines, `Q = K - l` on the cut
line, with `K · Q = K²/2`. -/
theorem trace_struck_exact (t : Term (struckG f)) (hins : ∀ h, t.ins h = 1) (hres : ∀ h, t.res h = none)
    (H : HardSplit (struckG f)) (hx : H.extra = true) (η : ℝ) (ε : ℂ) (hε : ε ≠ 0) {K Q P : LC} {s : ℂ}
    (m1 : t.propMom (2 : Fin 12) H.loops = K) (t1 : ltCoeff t H.dir (2 : Fin 12) = 0)
    (m2 : t.propMom (6 : Fin 12) H.loops = Q) (t2 : ltCoeff t H.dir (6 : Fin 12) = s)
    (m3 : t.propMom (9 : Fin 12) H.loops = K) (t3 : ltCoeff t H.dir (9 : Fin 12) = 0)
    (hP : t.kin.projectorP = P) (hP0 : P.perp = 0) (hKQ : 2 * LC.dot K Q = LC.dot K K) :
    Matrix.trace (hardMat t H η (4 - 2 * ε) [0, 2, 6, 9, 4] .metric * ((1 / 2 : ℂ) • DiracModel4.γ (cvec ⟨1, 0, 0⟩))) =
      -struckFac (t.kin.charge f) η (LC.dot K K) *
        (8 * (1 - ε) ^ 2 * ((LC.dot K K * (K.minus - Q.minus) : ℝ) : ℂ)) ∧
    Matrix.trace (hardMat t H η (4 - 2 * ε) [0, 2, 6, 9, 4] .momenta * ((1 / 2 : ℂ) • DiracModel4.γ (cvec ⟨1, 0, 0⟩))) =
      -struckFac (t.kin.charge f) η (LC.dot K K) *
        (-8 * (1 - ε) * ((LC.dot K K * P.minus ^ 2 * (K.plus - Q.plus) : ℝ) : ℂ)) := by
  have hd : (4 - 2 * ε : ℂ) ≠ 4 := by
    intro hh; apply hε; linear_combination (-1 / 2 : ℂ) * hh
  have z1 : sqD t H (2 : Fin 12) = (LC.dot K K : ℝ) := by unfold sqD; rw [m1, t1]; ring
  have z3 : sqD t H (9 : Fin 12) = (LC.dot K K : ℝ) := by unfold sqD; rw [m3, t3]; ring
  have L1 := line_prop t hins hres H η (ho := (2 : Fin 12)) rfl rfl
  have L2 := line_cut t hins hres H η (ho := (6 : Fin 12)) rfl rfl rfl
  have L3 := line_prop t hins hres H η (ho := (9 : Fin 12)) rfl rfl
  rw [m1, t1] at L1
  rw [m2, t2] at L2
  rw [m3, t3] at L3
  have V1 := fun pm => vertex_current t H pm [((8 : Fin 12), (-1, .label, .label))] (ho := (2 : Fin 12)) (f := f) rfl
  have V2 := fun pm => vertex_qqg t H pm (ho := (6 : Fin 12)) (hg := (8 : Fin 12)) (r := (8 : Fin 12)) (f := f) (-1) rfl
    (by simp (config := {decide := true}) [findField, hList, List.finRange_succ]) rfl (by simp)
  have V3 := fun pm => vertex_qqg t H pm (ho := (9 : Fin 12)) (hg := (11 : Fin 12)) (r := (8 : Fin 12)) (f := f) (-1) rfl
    (by simp (config := {decide := true}) [findField, hList, List.finRange_succ]) rfl (by simp)
  have V4 := fun pm => vertex_current t H pm [((8 : Fin 12), (-1, .label, .label))] (ho := (4 : Fin 12)) (f := f) rfl
  have hf := line_factor (t.kin.charge f) (4 * Real.pi) (4 * Real.pi) (t.kin.charge f) (LC.dot K K) (LC.dot K K) η
  have p1 : propFac t H η (2 : Fin 12) = Chain.sideConj true I / Model.SM.feynmanDenom true (LC.dot K K : ℝ) η := by
    unfold propFac; rw [z1]; rfl
  have p3 : propFac t H η (9 : Fin 12) = Chain.sideConj false I / Model.SM.feynmanDenom false (LC.dot K K : ℝ) η := by
    unfold propFac; rw [z3]; rfl
  constructor
  · have hh := chain5_mat t H hx η (4 - 2 * ε) .metric (8 : Fin 12) (-1) (h0 := (0 : Fin 12)) L1 L2 L3 (V1 _) (V2 _)
      (V3 _) (V4 _) (wordMat (nestMat (4 - 2 * ε) (cvec K) (cvec Q) (cvec K)) 0 0) (by
        intro i j l a ha h3 _ h1
        have n0 := rawMat_nested H (d := 4 - 2 * ε) (m := 12) (n := 8) ha (by decide) (cvec K) (cvec Q) (cvec K)
        cases i <;> cases j <;> cases l
        · exact n0
        · exact absurd rfl (h1 rfl)
        · exact rawMat_odd H _ a rfl
        · exact absurd rfl (h1 rfl)
        · exact absurd rfl (h3 rfl)
        · exact absurd rfl (h3 rfl)
        · exact absurd rfl (h3 rfl)
        · exact absurd rfl (h3 rfl))
    refine (congrArg (fun M => Matrix.trace (M * ((1 / 2 : ℂ) • DiracModel4.γ (cvec ⟨1, 0, 0⟩)))) hh).trans ?_
    rw [p1, p3, smul_mul_assoc, Matrix.trace_smul, smul_eq_mul]
    refine congrArg₂ (· * ·) (Eq.trans (by push_cast; rfl) (hf.trans (by unfold struckFac; push_cast; ring))) ?_
    simp only [wordMat, smul_zero, add_zero, trace_nestMat, g_cvec]
    have h2 : (2 * (LC.dot K Q : ℂ)) = (LC.dot K K : ℂ) := by exact_mod_cast hKQ
    have h3 : ∀ A : LC, LC.dot A ⟨1, 0, 0⟩ = A.minus := fun A => by simp [LC.dot]
    rw [h2, h3, h3]
    push_cast
    ring
  · have hh := chain5_mat t H hx η (4 - 2 * ε) .momenta (8 : Fin 12) (-1) (h0 := (0 : Fin 12)) L1 L2 L3 (V1 _) (V2 _)
      (V3 _) (V4 _) (wordMat (DiracModel4.γ (cvec P) * ((2 - (4 - 2 * ε) : ℂ) • (DiracModel4.γ (cvec K) *
        (DiracModel4.γ (cvec Q) * (DiracModel4.γ (cvec K) * DiracModel4.γ (cvec P)))))) 0 0) (by
        intro i j l a ha h3 _ h1
        have n0 := (rawMat_momenta H (k := a) hd (cvec P) (cvec K) (cvec Q) (cvec K)).1
        simp only [photonAtom, hP]
        cases i <;> cases j <;> cases l
        · exact n0
        · exact absurd rfl (h1 rfl)
        · exact rawMat_odd H _ a rfl
        · exact absurd rfl (h1 rfl)
        · exact absurd rfl (h3 rfl)
        · exact absurd rfl (h3 rfl)
        · exact absurd rfl (h3 rfl)
        · exact absurd rfl (h3 rfl))
    refine (congrArg (fun M => Matrix.trace (M * ((1 / 2 : ℂ) • DiracModel4.γ (cvec ⟨1, 0, 0⟩)))) hh).trans ?_
    rw [p1, p3, smul_mul_assoc, Matrix.trace_smul, smul_eq_mul]
    refine congrArg₂ (· * ·) (Eq.trans (by push_cast; rfl) (hf.trans (by unfold struckFac; push_cast; ring))) ?_
    simp only [wordMat, smul_zero, add_zero]
    rw [trace_momenta_exact _ P K Q hP0 hKQ]
    ring

end DISFact.NonVac
