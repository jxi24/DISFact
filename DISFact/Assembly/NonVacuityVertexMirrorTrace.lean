import DISFact.Assembly.NonVacuityVertexRealPre

/-!
# [P5.V.1.X8.4] Traces of the exact cuts of the second vertex order

The hard line of `outerRightG` and of `vertexRG` is the reversed line of `outerLeftG` and `vertexG`. The traces with `γ⁻/2` are the
same, [P5.V.1.X5.d1] and [P5.V.1.X5.d2]; the propagators and vertices are conjugated.
-/

namespace DISFact.NonVac

open Complex _root_.DISFact.GE _root_.DISFact.CtGraphs _root_.DISFact.RegionReal
  _root_.DISFact.HardKernelReal _root_.DISFact.OrderTwo _root_.DISFact.PartonicEval
open scoped ComplexConjugate

variable {nf : ℕ} {f : Fin nf}

/-- **[P5.V.1.X8.4a]** The momenta word of the reversed line, with the extra-dimensional part `z`. -/
noncomputable def crossMatPR (d z : ℂ) (P K s r : Fin 4 → ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  (((2 : ℂ) • (DiracModel4.γ s * (DiracModel4.γ r * DiracModel4.γ P)) - (2 : ℂ) • (DiracModel4.γ P * (DiracModel4.γ r * DiracModel4.γ s)) +
    (2 - d) • (DiracModel4.γ r * (DiracModel4.γ P * DiracModel4.γ s))) * DiracModel4.γ K) * DiracModel4.γ P +
    ((z * (d - 2)) • (DiracModel4.γ P * DiracModel4.γ K)) * DiracModel4.γ P

/-- **[P5.V.1.X8.4b]** The trace of the metric word of the reversed line. -/
theorem trace_mirror_metric (ε z : ℂ) (K r s n : Fin 4 → ℂ) :
    ((crossMat (4 - 2 * ε) 0 r s K + (z * ((4 - 2 * ε - 2) * (4 - (4 - 2 * ε)))) • DiracModel4.γ K) *
      ((1 / 2 : ℂ) • DiracModel4.γ n)).trace =
      8 * (1 - ε) * (ε * (DiracModel4.g s K * DiracModel4.g r n + (DiracModel4.g r s + z) * DiracModel4.g K n) -
        (2 + ε) * (DiracModel4.g K r * DiracModel4.g s n)) := by
  have s1 : DiracModel4.g s r = DiracModel4.g r s := (DiracModelD.rules 4).g_symm s r
  have s2 : DiracModel4.g K s = DiracModel4.g s K := (DiracModelD.rules 4).g_symm K s
  have s3 : DiracModel4.g r K = DiracModel4.g K r := (DiracModelD.rules 4).g_symm r K
  rw [add_mul, Matrix.trace_add, smul_mul_assoc, Matrix.trace_smul, trace_half, RegionReal.trace_crossMat,
    s1, s2, s3, smul_eq_mul]
  ring

/-- **[P5.V.1.X8.4c]** The trace of the momenta word of the reversed line is that of the line [P5.V.1.X5.h2]. -/
theorem trace_mirror_momenta (ε z : ℂ) (P K r s n : Fin 4 → ℂ) :
    (crossMatPR (4 - 2 * ε) z P K s r * ((1 / 2 : ℂ) • DiracModel4.γ n)).trace =
      8 * ((1 - ε) * ((DiracModel4.g r s + z) * (DiracModel4.g K P * DiracModel4.g P n -
          DiracModel4.g P P * DiracModel4.g K n / 2) + DiracModel4.g K n * DiracModel4.g P r * DiracModel4.g P s) +
        ε * (DiracModel4.g K P * DiracModel4.g P r * DiracModel4.g s n +
          DiracModel4.g K r * DiracModel4.g P n * DiracModel4.g P s) -
        (DiracModel4.g K P * DiracModel4.g P s * DiracModel4.g r n +
          DiracModel4.g K s * DiracModel4.g P n * DiracModel4.g P r) -
        (1 + ε) / 2 * (DiracModel4.g P P * (DiracModel4.g K r * DiracModel4.g s n - DiracModel4.g K s * DiracModel4.g r n))) := by
  have ac : ∀ a b : Fin 4 → ℂ, DiracModel4.γ a * DiracModel4.γ b =
      (2 * DiracModel4.g a b) • (1 : Matrix (Fin 4) (Fin 4) ℂ) - DiracModel4.γ b * DiracModel4.γ a := fun a b => by
    have h := DiracModel4.anticomm a b
    rw [Algebra.algebraMap_eq_smul_one] at h
    exact eq_sub_of_add_eq h
  have acX : ∀ (a b : Fin 4 → ℂ) X, DiracModel4.γ a * (DiracModel4.γ b * X) =
      (2 * DiracModel4.g a b) • X - DiracModel4.γ b * (DiracModel4.γ a * X) := fun a b X => by
    rw [← mul_assoc, ac, sub_mul, smul_mul_assoc, one_mul, mul_assoc]
  have tr6 : ∀ a b c d e g : Fin 4 → ℂ, (DiracModel4.γ a * (DiracModel4.γ b * (DiracModel4.γ c * (DiracModel4.γ d *
      (DiracModel4.γ e * DiracModel4.γ g))))).trace =
      DiracModel4.g a b * (DiracModel4.γ c * (DiracModel4.γ d * (DiracModel4.γ e * DiracModel4.γ g))).trace -
      DiracModel4.g a c * (DiracModel4.γ b * (DiracModel4.γ d * (DiracModel4.γ e * DiracModel4.γ g))).trace +
      DiracModel4.g a d * (DiracModel4.γ b * (DiracModel4.γ c * (DiracModel4.γ e * DiracModel4.γ g))).trace -
      DiracModel4.g a e * (DiracModel4.γ b * (DiracModel4.γ c * (DiracModel4.γ d * DiracModel4.γ g))).trace +
      DiracModel4.g a g * (DiracModel4.γ b * (DiracModel4.γ c * (DiracModel4.γ d * DiracModel4.γ e))).trace := by
    intro a b c d e g
    have hc : (DiracModel4.γ b * (DiracModel4.γ c * (DiracModel4.γ d * (DiracModel4.γ e * (DiracModel4.γ g *
        DiracModel4.γ a))))).trace = (DiracModel4.γ a * (DiracModel4.γ b * (DiracModel4.γ c * (DiracModel4.γ d *
      (DiracModel4.γ e * DiracModel4.γ g))))).trace := by
      rw [Matrix.trace_mul_comm (DiracModel4.γ a)]
      simp only [mul_assoc]
    have h := congrArg Matrix.trace (acX a b (DiracModel4.γ c * (DiracModel4.γ d * (DiracModel4.γ e * DiracModel4.γ g))))
    rw [acX a c, acX a d, acX a e, ac a g] at h
    simp only [mul_sub, mul_smul_comm, mul_one, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, hc] at h
    linear_combination h / 2
  have sy : ∀ a b : Fin 4 → ℂ, DiracModel4.g a b = DiracModel4.g b a := (DiracModelD.rules 4).g_symm
  unfold crossMatPR
  simp only [add_mul, sub_mul, mul_add, mul_sub, smul_mul_assoc, mul_smul_comm, mul_assoc, Matrix.trace_add,
    Matrix.trace_sub, Matrix.trace_smul, tr6, trace4, smul_eq_mul, smul_sub, smul_add]
  simp only [sy s P, sy r P, sy P K, sy s r, sy s K, sy r K]
  ring

/-- **[P5.V.1.X8.4d]** The matrices of the reversed line: `K` first (no `l̸_T`), then `s`, `r`. -/
theorem rawMat_mirror {Γ : CutGraph nf} (H : HardSplit Γ) {d : ℂ} (hd : d ≠ 4) (P K s r : Fin 4 → ℂ) (i j l : Bool) (a : ℂ)
    (hl : l = true → (0 : ℂ) ≠ 0) :
    rawMat H d [(a, [.idx 8, lineAtom r i, .idx 12, lineAtom s j, .idx 8, lineAtom K l, .idx 12])] =
        some (a • wordMat (crossMat d 0 r s K) 0 ((H.lsq * ((d - 2) * (4 - d)) : ℂ) • DiracModel4.γ K) i j l) ∧
      rawMat H d [(a, [.idx 8, lineAtom r i, .vec P, lineAtom s j, .idx 8, lineAtom K l, .vec P])] =
        some (a • wordMat (crossMatPR d 0 P K s r) 0 (((H.lsq * (d - 2) : ℂ) • (DiracModel4.γ P * DiracModel4.γ K)) *
          DiracModel4.γ P) i j l) := by
  obtain ⟨n0, -, n1⟩ := rawMat_crossed H (k := a) (m := 8) (n := 12) hd (.inl ⟨rfl, rfl⟩) K s r K
  obtain ⟨-, -, -, m0, -⟩ := rawMat_momenta H (k := a) hd P r s K
  obtain ⟨-, -, -, -, m1⟩ := rawMat_momenta H (k := a) hd P K s K
  have e : crossMatPR d 0 P K s r = (((2 : ℂ) • (DiracModel4.γ s * (DiracModel4.γ r * DiracModel4.γ P)) -
      (2 : ℂ) • (DiracModel4.γ P * (DiracModel4.γ r * DiracModel4.γ s)) +
        (2 - d) • (DiracModel4.γ r * (DiracModel4.γ P * DiracModel4.γ s))) * DiracModel4.γ K) * DiracModel4.γ P := by
    simp only [crossMatPR, zero_mul, zero_smul, add_zero]
  rw [e]
  cases l
  · cases i <;> cases j
    · exact ⟨n0, m0⟩
    · exact ⟨rawMat_odd H _ a rfl, rawMat_odd H _ a rfl⟩
    · exact ⟨rawMat_odd H _ a rfl, rawMat_odd H _ a rfl⟩
    · exact ⟨n1, m1⟩
  · exact absurd rfl (hl rfl)

set_option maxHeartbeats 3200000 in
/-- **[P5.V.1.X8.4] The two traces of the exact real cut `outerRightG`.** The line `K` is left of the cut, `r` right of it; the
numerators are those of `outerLeftG` [P5.V.1.X7.1a]. -/
theorem trace_real_right (t : Term (outerRightG f)) (hins : ∀ h, t.ins h = 1) (hres : ∀ h, t.res h = none)
    (H : HardSplit (outerRightG f)) (hx : H.extra = true) (η : ℝ) {ε : ℂ} (hε : ε ≠ 0) {r s K P : LC} {σ : ℂ}
    {rr kk rs : ℝ} (hσ : σ * σ = 1) (m4 : t.propMom (4 : Fin 12) H.loops = r) (m9 : t.propMom (9 : Fin 12) H.loops = s)
    (m2 : t.propMom (2 : Fin 12) H.loops = K) (c4 : ltCoeff t H.dir (4 : Fin 12) = σ)
    (c9 : ltCoeff t H.dir (9 : Fin 12) = σ) (c2 : ltCoeff t H.dir (2 : Fin 12) = 0)
    (hr : rr = LC.dot r r + H.lsq) (hk : kk = LC.dot K K) (hrs : rs = LC.dot r s + H.lsq)
    (hP : t.kin.projectorP = P) :
    Matrix.trace (hardMat t H η (4 - 2 * ε) [0, 2, 9, 4, 6] .metric * ((1 / 2 : ℂ) • DiracModel4.γ (cvec ⟨1, 0, 0⟩))) =
      -((4 * Real.pi) ^ 2 * (t.kin.charge f : ℂ) ^ 2 / realDen kk rr η) * (8 * (1 - ε) * virtN1 ε rs K r s) ∧
    Matrix.trace (hardMat t H η (4 - 2 * ε) [0, 2, 9, 4, 6] .momenta * ((1 / 2 : ℂ) • DiracModel4.γ (cvec ⟨1, 0, 0⟩))) =
      -((4 * Real.pi) ^ 2 * (t.kin.charge f : ℂ) ^ 2 / realDen kk rr η) * (8 * virtN2 ε rs P K r s) := by
  have hd : (4 - 2 * ε : ℂ) ≠ 4 := by
    intro hh; apply hε; linear_combination (-1 / 2 : ℂ) * hh
  have hn : ∀ A : LC, LC.dot A ⟨1, 0, 0⟩ = A.minus := fun A => by simp [LC.dot]
  have s4 : sqD t H (4 : Fin 12) = rr := by
    unfold sqD; rw [m4, c4, sq, hσ, hr]; push_cast; ring
  have s2 : sqD t H (2 : Fin 12) = kk := by
    unfold sqD; rw [m2, c2, hk]; ring
  have L1 := line_prop t hins hres H η (ho := (2 : Fin 12)) rfl rfl
  have L2 := line_cut t hins hres H η (ho := (9 : Fin 12)) rfl rfl rfl
  have L3 := line_prop t hins hres H η (ho := (4 : Fin 12)) rfl rfl
  rw [m2, c2] at L1
  rw [m9, c9] at L2
  rw [m4, c4] at L3
  have V1 := fun pm => vertex_current t H pm [((8 : Fin 12), (-1, .label, .label))] (ho := (2 : Fin 12)) (f := f) rfl
  have V2 := fun pm => vertex_qqg t H pm (ho := (9 : Fin 12)) (hg := (11 : Fin 12)) (r := (8 : Fin 12)) (f := f) (-1) rfl
    (by simp (config := {decide := true}) [findField, hList, List.finRange_succ]) rfl (by simp)
  have V3 := fun pm => vertex_current t H pm [((8 : Fin 12), (-1, .label, .label))] (ho := (4 : Fin 12)) (f := f) rfl
  have V4 := fun pm => vertex_qqg t H pm (ho := (6 : Fin 12)) (hg := (8 : Fin 12)) (r := (8 : Fin 12)) (f := f) (-1) rfl
    (by simp (config := {decide := true}) [findField, hList, List.finRange_succ]) rfl (by simp)
  have hf := line_factor (t.kin.charge f) (4 * Real.pi) (t.kin.charge f) (4 * Real.pi) kk rr η
  have p2 : propFac t H η (2 : Fin 12) = Chain.sideConj true I / Model.SM.feynmanDenom true (kk : ℂ) η := by
    unfold propFac; rw [s2]; rfl
  have p4 : propFac t H η (4 : Fin 12) = Chain.sideConj false I / Model.SM.feynmanDenom false (rr : ℂ) η := by
    unfold propFac; rw [s4]; rfl
  have hC : -(((t.kin.charge f * (4 * Real.pi) * t.kin.charge f * (4 * Real.pi) : ℝ) : ℂ) /
      (Model.SM.feynmanDenom true (kk : ℂ) η * Model.SM.feynmanDenom false (rr : ℂ) η)) =
      -((4 * Real.pi) ^ 2 * (t.kin.charge f : ℂ) ^ 2 / realDen kk rr η) := by
    unfold realDen; push_cast; ring
  constructor
  · have h := chain5_mat t H hx η (4 - 2 * ε) .metric (8 : Fin 12) (-1) (h0 := (0 : Fin 12)) L1 L2 L3 (V1 _) (V2 _) (V3 _) (V4 _)
      _ (fun i j l a _ _ _ hl => (rawMat_mirror H hd (cvec P) (cvec K) (cvec s) (cvec r) i j l a hl).1)
    have h' : hardMat t H η (4 - 2 * ε) [0, 2, 9, 4, 6] .metric =
        (-((4 * Real.pi) ^ 2 * (t.kin.charge f : ℂ) ^ 2 / realDen kk rr η)) • (crossMat (4 - 2 * ε) 0 (cvec r) (cvec s) (cvec K) +
          (H.lsq * ((4 - 2 * ε - 2) * (4 - (4 - 2 * ε))) : ℂ) • DiracModel4.γ (cvec K)) := by
      refine h.trans ?_
      rw [p2, p4]
      refine congrArg₂ (· • ·) (Eq.trans (by push_cast; rfl) (hf.trans hC)) ?_
      simp only [wordMat, hσ, smul_zero, zero_smul, mul_zero, add_zero, one_smul]
    rw [h', smul_mul_assoc, Matrix.trace_smul, trace_mirror_metric, smul_eq_mul]
    simp only [g_cvec, hn, virtN1]
    rw [hrs]
    push_cast
    ring
  · have h := chain5_mat t H hx η (4 - 2 * ε) .momenta (8 : Fin 12) (-1) (h0 := (0 : Fin 12)) L1 L2 L3 (V1 _) (V2 _) (V3 _) (V4 _)
      (wordMat (crossMatPR (4 - 2 * ε) 0 (cvec P) (cvec K) (cvec s) (cvec r)) 0 (((H.lsq * (4 - 2 * ε - 2) : ℂ) •
        (DiracModel4.γ (cvec P) * DiracModel4.γ (cvec K))) * DiracModel4.γ (cvec P)))
      (fun i j l a _ _ _ hl => by
        simp only [photonAtom, hP]
        exact (rawMat_mirror H hd (cvec P) (cvec K) (cvec s) (cvec r) i j l a hl).2)
    have h' : hardMat t H η (4 - 2 * ε) [0, 2, 9, 4, 6] .momenta =
        (-((4 * Real.pi) ^ 2 * (t.kin.charge f : ℂ) ^ 2 / realDen kk rr η)) •
          crossMatPR (4 - 2 * ε) H.lsq (cvec P) (cvec K) (cvec s) (cvec r) := by
      refine h.trans ?_
      rw [p2, p4]
      refine congrArg₂ (· • ·) (Eq.trans (by push_cast; rfl) (hf.trans hC)) ?_
      simp only [wordMat, hσ, smul_zero, zero_smul, zero_mul, mul_zero, add_zero, one_smul, crossMatPR]
    rw [h', smul_mul_assoc, Matrix.trace_smul, trace_mirror_momenta, smul_eq_mul]
    simp only [g_cvec, hn, virtN2]
    rw [hrs]
    push_cast
    ring

/-- **[P5.V.1.X8.5a]** The matrix of the hard line of `vertexRG`: the metric term of the uncut gluon with its propagator `c`. -/
noncomputable def virtMatR (t : Term (vertexRG f)) (H : HardSplit (vertexRG f)) (η : ℝ) (d c : ℂ) (pm : PhotonMode) :
    Matrix (Fin 4) (Fin 4) ℂ :=
  flatMatD H d (pairHardLineD t H η pm [(0 : Fin 12), 2, 9, 4, 6] [((8 : Fin 12), (c, .label, .label))])

set_option maxHeartbeats 3200000 in
/-- **[P5.V.1.X8.5] The two traces of the exact virtual cut `vertexRG`**: those of `vertexG` [P5.V.1.X5.a] with the conjugate
prefactor. -/
theorem trace_virt_right (t : Term (vertexRG f)) (hins : ∀ h, t.ins h = 1) (hres : ∀ h, t.res h = none)
    (H : HardSplit (vertexRG f)) (hx : H.extra = true) (η : ℝ) {ε : ℂ} (hε : ε ≠ 0) {r s K P : LC} {σ : ℂ}
    {ll rr ss rs : ℝ} (hσ : σ * σ = 1) (m4 : t.propMom (4 : Fin 12) H.loops = r) (m9 : t.propMom (9 : Fin 12) H.loops = s)
    (m2 : t.propMom (2 : Fin 12) H.loops = K) (c4 : ltCoeff t H.dir (4 : Fin 12) = σ)
    (c9 : ltCoeff t H.dir (9 : Fin 12) = σ) (c2 : ltCoeff t H.dir (2 : Fin 12) = 0)
    (hr : rr = LC.dot r r + H.lsq) (hs : ss = LC.dot s s + H.lsq) (hrs : rs = LC.dot r s + H.lsq)
    (hP : t.kin.projectorP = P) :
    let C : ℂ := I * ((4 * Real.pi) ^ 2 * (t.kin.charge f : ℂ) ^ 2) / conj (virtDen ll rr ss η)
    let c : ℂ := I / Model.SM.feynmanDenom false (ll : ℂ) η
    Matrix.trace (virtMatR t H η (4 - 2 * ε) c .metric * ((1 / 2 : ℂ) • DiracModel4.γ (cvec ⟨1, 0, 0⟩))) =
      C * (8 * (1 - ε) * virtN1 ε rs K r s) ∧
    Matrix.trace (virtMatR t H η (4 - 2 * ε) c .momenta * ((1 / 2 : ℂ) • DiracModel4.γ (cvec ⟨1, 0, 0⟩))) =
      C * (8 * virtN2 ε rs P K r s) := by
  intro C c
  have hd : (4 - 2 * ε : ℂ) ≠ 4 := by
    intro hh; apply hε; linear_combination (-1 / 2 : ℂ) * hh
  have hn : ∀ A : LC, LC.dot A ⟨1, 0, 0⟩ = A.minus := fun A => by simp [LC.dot]
  have s4 : sqD t H (4 : Fin 12) = rr := by
    unfold sqD; rw [m4, c4, sq, hσ, hr]; push_cast; ring
  have s9 : sqD t H (9 : Fin 12) = ss := by
    unfold sqD; rw [m9, c9, sq, hσ, hs]; push_cast; ring
  have L1 := line_cut t hins hres H η (ho := (2 : Fin 12)) rfl rfl rfl
  have L2 := line_prop t hins hres H η (ho := (9 : Fin 12)) rfl rfl
  have L3 := line_prop t hins hres H η (ho := (4 : Fin 12)) rfl rfl
  rw [m2, c2] at L1
  rw [m9, c9] at L2
  rw [m4, c4] at L3
  have V1 := fun pm => vertex_current t H pm [((8 : Fin 12), (c, .label, .label))] (ho := (2 : Fin 12)) (f := f) rfl
  have V2 := fun pm => vertex_qqg t H pm (ho := (9 : Fin 12)) (hg := (11 : Fin 12)) (r := (8 : Fin 12)) (f := f) c rfl
    (by simp (config := {decide := true}) [findField, hList, List.finRange_succ]) rfl (by simp)
  have V3 := fun pm => vertex_current t H pm [((8 : Fin 12), (c, .label, .label))] (ho := (4 : Fin 12)) (f := f) rfl
  have V4 := fun pm => vertex_qqg t H pm (ho := (6 : Fin 12)) (hg := (8 : Fin 12)) (r := (8 : Fin 12)) (f := f) c rfl
    (by simp (config := {decide := true}) [findField, hList, List.finRange_succ]) rfl (by simp)
  have p4 : propFac t H η (4 : Fin 12) = star I / Model.SM.feynmanDenom false (rr : ℂ) η := by
    unfold propFac; rw [s4]; rfl
  have p9 : propFac t H η (9 : Fin 12) = star I / Model.SM.feynmanDenom false (ss : ℂ) η := by
    unfold propFac; rw [s9]; rfl
  have hC : c * (star (I * ((4 * Real.pi : ℝ) : ℂ)) * (star I / Model.SM.feynmanDenom false (rr : ℂ) η) *
      star (I * (t.kin.charge f : ℂ)) * (star I / Model.SM.feynmanDenom false (ss : ℂ) η) *
      star (I * ((4 * Real.pi : ℝ) : ℂ)) * 1 * (I * (t.kin.charge f : ℂ))) = C := by
    simp only [C, c, virtDen, map_mul, conj_feynmanDenom]
    generalize Model.SM.feynmanDenom false (ll : ℂ) η = D1
    generalize Model.SM.feynmanDenom false (rr : ℂ) η = D2
    generalize Model.SM.feynmanDenom false (ss : ℂ) η = D3
    have h7 : I ^ 7 = -I := by rw [show 7 = 4 + 3 from rfl, pow_add, I_pow_four, I_pow_three]; ring
    simp only [star_mul', Complex.star_def, conj_I, conj_ofReal, div_eq_mul_inv, mul_inv]
    push_cast
    linear_combination (-(4 * Real.pi) ^ 2 * (t.kin.charge f : ℂ) ^ 2 * D1⁻¹ * D2⁻¹ * D3⁻¹) * h7
  constructor
  · have h := chain5_mat t H hx η (4 - 2 * ε) .metric (8 : Fin 12) c (h0 := (0 : Fin 12)) L1 L2 L3 (V1 _) (V2 _) (V3 _) (V4 _)
      _ (fun i j l a _ _ _ hl => (rawMat_mirror H hd (cvec P) (cvec K) (cvec s) (cvec r) i j l a hl).1)
    have h' : virtMatR t H η (4 - 2 * ε) c .metric = C • (crossMat (4 - 2 * ε) 0 (cvec r) (cvec s) (cvec K) +
          (H.lsq * ((4 - 2 * ε - 2) * (4 - (4 - 2 * ε))) : ℂ) • DiracModel4.γ (cvec K)) := by
      refine h.trans ?_
      rw [p4, p9]
      refine congrArg₂ (· • ·) hC ?_
      simp only [wordMat, hσ, smul_zero, zero_smul, mul_zero, add_zero, one_smul]
    rw [h', smul_mul_assoc, Matrix.trace_smul, trace_mirror_metric, smul_eq_mul]
    simp only [g_cvec, hn, virtN1]
    rw [hrs]
    push_cast
    ring
  · have h := chain5_mat t H hx η (4 - 2 * ε) .momenta (8 : Fin 12) c (h0 := (0 : Fin 12)) L1 L2 L3 (V1 _) (V2 _) (V3 _) (V4 _)
      (wordMat (crossMatPR (4 - 2 * ε) 0 (cvec P) (cvec K) (cvec s) (cvec r)) 0 (((H.lsq * (4 - 2 * ε - 2) : ℂ) •
        (DiracModel4.γ (cvec P) * DiracModel4.γ (cvec K))) * DiracModel4.γ (cvec P)))
      (fun i j l a _ _ _ hl => by
        simp only [photonAtom, hP]
        exact (rawMat_mirror H hd (cvec P) (cvec K) (cvec s) (cvec r) i j l a hl).2)
    have h' : virtMatR t H η (4 - 2 * ε) c .momenta = C • crossMatPR (4 - 2 * ε) H.lsq (cvec P) (cvec K) (cvec s) (cvec r) := by
      refine h.trans ?_
      rw [p4, p9]
      refine congrArg₂ (· • ·) hC ?_
      simp only [wordMat, hσ, smul_zero, zero_smul, zero_mul, mul_zero, add_zero, one_smul, crossMatPR]
    rw [h', smul_mul_assoc, Matrix.trace_smul, trace_mirror_momenta, smul_eq_mul]
    simp only [g_cvec, hn, virtN2]
    rw [hrs]
    push_cast
    ring

/-- **[P5.V.1.X8.5b]** The numerator [P5.V.1.X5.d6] is real for real `ε`. -/
theorem virtNum_conj (K : Kin nf) (ε : ℂ) (rs : ℝ) (k r s : LC) : conj (virtNum K (conj ε) rs k r s) = virtNum K ε rs k r s := by
  have h2 : conj (2 : ℂ) = 2 := map_ofNat _ 2
  have hd : (4 - 2 * conj ε : ℂ) = conj (4 - 2 * ε) := by rw [map_sub, map_mul, h2, map_ofNat]
  unfold virtNum virtN1 virtN2
  rw [hd, photonSplit_conj]
  simp only [map_sub, map_add, map_mul, map_div₀, map_one, h2, conj_conj, conj_ofReal]

/-- **[P5.V.1.X8.5b]** The constant [P5.V.1.X5.d5] is real. -/
theorem virtC_conj (e : ℝ) : conj (virtC e) = virtC e := by
  unfold virtC
  simp only [map_mul, map_div₀, map_one, map_pow, map_natCast, map_ofNat, conj_ofReal]

end DISFact.NonVac
