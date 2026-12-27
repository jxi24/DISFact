import DISFact.Assembly.HardKernelRegionRealGraphs
import DISFact.Assembly.HardKernelRegionRealRungValue
import DISFact.Assembly.UVCrossedFlat

/-!
# [P4.h13.reg.c12] The hard traces of the struck line and of the interference cuts

The metric photon mode gives `numS`, `numO` over the two propagators. The momenta mode gives `0`: one photon is next to
the target leg, so the line starts or ends with `P̸`.
-/

namespace DISFact.RegionReal

open Complex _root_.DISFact.GE _root_.DISFact.PartonicEval _root_.DISFact.CtGraphs
  _root_.DISFact.OrderTwo _root_.DISFact.HardKernelReal

variable {nf : ℕ} {f : Fin nf}

/-- **[P4.h13.reg.c12.d1]** The matrices of the eight words of a hard line: no `l̸_T`, and `l̸_T` on two neighbours. -/
noncomputable def wordMat (X Y Z : Matrix (Fin 4) (Fin 4) ℂ) : Bool → Bool → Bool → Matrix (Fin 4) (Fin 4) ℂ
  | false, false, false => X
  | false, true, true => Y
  | true, true, false => Z
  | _, _, _ => 0

/-- **[P4.h13.reg.c12.d2]** The propagator of the line `k̂ + q̂`. -/
def denK (xP qm kh _lm : ℝ) : ℝ := 2 * (kh - xP) * qm

/-- **[P4.h13.reg.c12.d3]** The propagator of the line `k̂ − l`. -/
def denR (_xP _qm kh lm : ℝ) : ℝ := -(2 * kh * lm)

/-- **[P4.h13.reg.c12.d4]** The metric trace of the struck line. -/
noncomputable def numS (xP qm : ℝ) (ε : ℂ) (kh lm : ℝ) : ℂ := 16 * (1 - ε) ^ 2 * ((lm * (kh - xP) * qm : ℝ) : ℂ)

/-- **[P4.h13.reg.c12.d5]** The metric trace of the interference. -/
noncomputable def numO (xP qm : ℝ) (ε : ℂ) (kh lm : ℝ) : ℂ :=
  -(16 * (1 - ε)) * qm * (((xP * (qm - lm) : ℝ) : ℂ) + ε * ((lm * (kh - xP) : ℝ) : ℂ))

/-- **[P4.h13.reg.c12.h1]** The scalar factor of a hard line with couplings `a₁, …, a₄`. -/
theorem line_factor (a1 a2 a3 a4 A B η : ℝ) :
    (-1 : ℂ) * (Chain.sideConj false (I * (a4 : ℂ)) *
      (Chain.sideConj false I / Model.SM.feynmanDenom false (B : ℂ) η) * Chain.sideConj false (I * (a3 : ℂ)) * 1 *
      Chain.sideConj true (I * (a2 : ℂ)) * (Chain.sideConj true I / Model.SM.feynmanDenom true (A : ℂ) η) *
      Chain.sideConj true (I * (a1 : ℂ))) =
      -(((a1 * a2 * a3 * a4 : ℝ) : ℂ) / (Model.SM.feynmanDenom true (A : ℂ) η * Model.SM.feynmanDenom false (B : ℂ) η)) := by
  simp only [Chain.sideConj, ite_true, Bool.false_eq_true, ite_false, star_mul', Complex.star_def, conj_I, conj_ofReal]
  generalize Model.SM.feynmanDenom true (A : ℂ) η = A'
  generalize Model.SM.feynmanDenom false (B : ℂ) η = B'
  push_cast
  linear_combination ((a1 : ℂ) * a2 * a3 * a4 * A'⁻¹ * B'⁻¹ * (I ^ 4 - I ^ 2 + 1)) * I_sq

/-- **[P4.h13.reg.c12.h2]** `tr(a̸ n̸)/2`. -/
theorem trace_half (a n : Fin 4 → ℂ) :
    (DiracModel4.γ a * ((1 / 2 : ℂ) • DiracModel4.γ n)).trace = 2 * DiracModel4.g a n := by
  rw [mul_smul_comm, Matrix.trace_smul, trace_two, smul_eq_mul]; ring

/-- **[P4.h13.reg.c12.h3]** The trace of the nested word. -/
theorem trace_nestMat (d : ℂ) (r k n : Fin 4 → ℂ) : (nestMat d r k r * ((1 / 2 : ℂ) • DiracModel4.γ n)).trace =
    2 * (2 - d) ^ 2 * (2 * DiracModel4.g r k * DiracModel4.g r n - DiracModel4.g r r * DiracModel4.g k n) := by
  have := trace_rungWord d 0 r k n
  simpa using this

/-- **[P4.h13.reg.c12.h4]** The trace of the crossed word. -/
theorem trace_crossMat (d : ℂ) (c b a n : Fin 4 → ℂ) :
    (crossMat d 0 c b a * ((1 / 2 : ℂ) • DiracModel4.γ n)).trace =
      (8 - 2 * d) * (2 * (DiracModel4.g b c * DiracModel4.g a n - DiracModel4.g b a * DiracModel4.g c n +
        DiracModel4.g b n * DiracModel4.g c a)) -
      4 * (2 * (DiracModel4.g a c * DiracModel4.g b n - DiracModel4.g a b * DiracModel4.g c n +
        DiracModel4.g a n * DiracModel4.g c b)) -
      (d - 2) * (d - 4) * (2 * (DiracModel4.g c b * DiracModel4.g a n - DiracModel4.g c a * DiracModel4.g b n +
        DiracModel4.g c n * DiracModel4.g b a)) +
      (4 - 2 * d) * (2 * (DiracModel4.g c a * DiracModel4.g b n - DiracModel4.g c b * DiracModel4.g a n +
        DiracModel4.g c n * DiracModel4.g a b)) := by
  simp only [crossMat, zero_mul, zero_smul, add_zero, add_mul, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc,
    Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul, trace4, smul_eq_mul]
  ring

/-- **[P4.h13.reg.c12.h5]** A factor `P̸` at the end of the line kills the trace with `γ⁻`. -/
theorem trace_left_P (P : ℝ) (Z : Matrix (Fin 4) (Fin 4) ℂ) :
    (DiracModel4.γ (cvec ⟨P, 0, 0⟩) * Z * ((1 / 2 : ℂ) • DiracModel4.γ (cvec ⟨1, 0, 0⟩))).trace = 0 := by
  have hn : DiracModel4.g (cvec ⟨1, 0, 0⟩) (cvec ⟨1, 0, 0⟩) = 0 := by rw [g_cvec]; simp [LC.dot]
  have hγ : DiracModel4.γ ((P : ℂ) • cvec ⟨1, 0, 0⟩) = (P : ℂ) • DiracModel4.γ (cvec ⟨1, 0, 0⟩) := map_smul _ _ _
  rw [cvec_plus, hγ, Matrix.trace_mul_comm, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, ← mul_assoc, slash_sq_zero hn]
  simp

/-- **[P4.h13.reg.c12.h6]** The same with `P̸` at the other end. -/
theorem trace_right_P (P : ℝ) (Z : Matrix (Fin 4) (Fin 4) ℂ) :
    (Z * DiracModel4.γ (cvec ⟨P, 0, 0⟩) * ((1 / 2 : ℂ) • DiracModel4.γ (cvec ⟨1, 0, 0⟩))).trace = 0 := by
  have hn : DiracModel4.g (cvec ⟨1, 0, 0⟩) (cvec ⟨1, 0, 0⟩) = 0 := by rw [g_cvec]; simp [LC.dot]
  have hγ : DiracModel4.γ ((P : ℂ) • cvec ⟨1, 0, 0⟩) = (P : ℂ) • DiracModel4.γ (cvec ⟨1, 0, 0⟩) := map_smul _ _ _
  rw [cvec_plus, hγ, mul_assoc]
  simp only [smul_mul_assoc, mul_smul_comm, slash_sq_zero hn, smul_zero, mul_zero, Matrix.trace_zero]

section Sq

variable {p : Fin 12 → Fin 12} {hp : ∀ h, p (p h) = h} {sx sy : Bool} {R : MomentumRouting (realG f p hp sx sy)}
  {hg : Fin 12} {k j : Fin (realG f p hp sx sy).g.loops} {t : Term (realG f p hp sx sy)}
  {H : HardSplit (realG f p hp sx sy)} {xP qm kh lp lm ρ : ℝ} {w : EuclideanSpace ℝ (Fin 2)} {e : Fin 12}

/-- **[P4.h13.reg.c12.h7]** The invariant of the line `k̂ + q̂`. -/
theorem sq_K (hk : HardKin R hg k j t H xP qm kh lp lm ρ w)
    (e1 : t.propMom e H.loops = hardVec xP qm kh lp lm w 0 1)
    (e2 : ltCoeff t H.dir e = -(((0 : ℤ) : ℂ) * (R.loopCoeff hg j : ℂ))) : sqD t H e = (denK xP qm kh lm : ℝ) := by
  unfold sqD denK
  rw [e1, e2, (dot_hardVec _ _ _ _ _ _ _ _ _ _).1, hk.lsq]
  push_cast
  ring

/-- **[P4.h13.reg.c12.h8]** The invariant of the line `k̂ − l`. -/
theorem sq_r (hk : HardKin R hg k j t H xP qm kh lp lm ρ w)
    (e1 : t.propMom e H.loops = hardVec xP qm kh lp lm w 1 0)
    (e2 : ltCoeff t H.dir e = -(((1 : ℤ) : ℂ) * (R.loopCoeff hg j : ℂ))) : sqD t H e = (denR xP qm kh lm : ℝ) := by
  have h1 := congrArg (fun y : ℝ => (y : ℂ)) hk.on1
  have hs := hk.sgn
  unfold sqD denR
  rw [e1, e2, (dot_hardVec _ _ _ _ _ _ _ _ _ _).1, hk.lsq]
  push_cast at h1 ⊢
  linear_combination h1 - (ρ : ℂ) ^ 2 * hs

end Sq

set_option maxHeartbeats 1600000 in
/-- **[P4.h13.reg.c12.a1] The two traces** of the hard line with `γ⁻/2`: the struck line. -/
theorem trace_struck {R : MomentumRouting (struckG f)} {k j : Fin (struckG f).g.loops}
    (h : LoopRoute R (6 : Fin 12) (8 : Fin 12) k j) (K : Kin nf) (l : List (UVSub (struckG f)))
    {P x qm : ℝ} (hP : (factorKin K).projectorP = ⟨P, 0, 0⟩) (H : HardSplit (struckG f)) (η : ℝ) (ε : ℂ)
    (kh lp lm ρ : ℝ) (w : EuclideanSpace ℝ (Fin 2)) (hε : ε ≠ 0)
    (hk : HardKin R (8 : Fin 12) k j (realT0 K R l).factorTerm H (x * P) qm kh lp lm ρ w) :
    Matrix.trace (hardMat (realT0 K R l).factorTerm H η (4 - 2 * ε) [0, 2, 6, 9, 4] .metric *
        ((1 / 2 : ℂ) • DiracModel4.γ (cvec ⟨1, 0, 0⟩))) =
      -((4 * Real.pi) ^ 2 * (K.charge f : ℂ) ^ 2 / (Model.SM.feynmanDenom true (denK (x * P) qm kh lm : ℝ) η *
        Model.SM.feynmanDenom false (denK (x * P) qm kh lm : ℝ) η)) * numS (x * P) qm ε kh lm ∧
    Matrix.trace (hardMat (realT0 K R l).factorTerm H η (4 - 2 * ε) [0, 2, 6, 9, 4] .momenta *
        ((1 / 2 : ℂ) • DiracModel4.γ (cvec ⟨1, 0, 0⟩))) = 0 := by
  have hd : (4 - 2 * ε : ℂ) ≠ 4 := by
    intro hh; apply hε; linear_combination (-1 / 2 : ℂ) * hh
  obtain ⟨E1, E2, E3⟩ := lines_struck h
  obtain ⟨m1, t1⟩ := hk.line 2 (by decide) 0 1 E1.1 E1.2.1 E1.2.2
  obtain ⟨m2, t2⟩ := hk.line 6 (by decide) 1 1 E2.1 E2.2.1 E2.2.2
  obtain ⟨m3, t3⟩ := hk.line 9 (by decide) 0 1 E3.1 E3.2.1 E3.2.2
  have z1 := sq_K hk m1 t1
  have z3 := sq_K hk m3 t3
  set t := (realT0 K R l).factorTerm with ht
  have hins : ∀ h, t.ins h = 1 := fun _ => rfl
  have hres : ∀ h, t.res h = none := fun _ => rfl
  have hP' : t.kin.projectorP = ⟨P, 0, 0⟩ := hP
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
  have hf := line_factor (K.charge f) (4 * Real.pi) (4 * Real.pi) (K.charge f) (denK (x * P) qm kh lm) (denK (x * P) qm kh lm) η
  have p1 : propFac t H η (2 : Fin 12) = Chain.sideConj true I /
      Model.SM.feynmanDenom true (denK (x * P) qm kh lm : ℝ) η := by
    unfold propFac; rw [z1]; rfl
  have p3 : propFac t H η (9 : Fin 12) = Chain.sideConj false I /
      Model.SM.feynmanDenom false (denK (x * P) qm kh lm : ℝ) η := by
    unfold propFac; rw [z3]; rfl
  constructor
  · have hh := chain5_mat t H hk.extra η (4 - 2 * ε) .metric (8 : Fin 12) (-1) (h0 := (0 : Fin 12)) L1 L2 L3 (V1 _) (V2 _)
      (V3 _) (V4 _) (wordMat (nestMat (4 - 2 * ε) (cvec (hardVec (x * P) qm kh lp lm w 0 1)) (cvec (hardVec (x * P) qm kh lp lm w 1 1)) (cvec (hardVec (x * P) qm kh lp lm w 0 1)))
        0 0) (by
        intro i j l a ha h3 _ h1
        have n0 := rawMat_nested H (d := 4 - 2 * ε) (m := 12) (n := 8) ha (by decide) (cvec (hardVec (x * P) qm kh lp lm w 0 1)) (cvec (hardVec (x * P) qm kh lp lm w 1 1)) (cvec (hardVec (x * P) qm kh lp lm w 0 1))
        cases i <;> cases j <;> cases l
        · exact n0
        · exact absurd (by simp) (h1 rfl)
        · exact rawMat_odd H _ a rfl
        · exact absurd (by simp) (h1 rfl)
        · exact absurd (by simp) (h3 rfl)
        · exact absurd (by simp) (h3 rfl)
        · exact absurd (by simp) (h3 rfl)
        · exact absurd (by simp) (h3 rfl))
    refine (congrArg (fun M => Matrix.trace (M * ((1 / 2 : ℂ) • DiracModel4.γ (cvec ⟨1, 0, 0⟩)))) hh).trans ?_
    rw [p1, p3, smul_mul_assoc, Matrix.trace_smul, smul_eq_mul]
    refine congrArg₂ (· * ·) (Eq.trans (by push_cast; rfl) (hf.trans (by push_cast; ring))) ?_
    have h1 := congrArg (fun y : ℝ => (y : ℂ)) hk.on1
    have h2 := congrArg (fun y : ℝ => (y : ℂ)) hk.on2
    have hs := hk.sgn
    simp only [wordMat, smul_zero, add_zero, 
      trace_nestMat, g_cvec, (dot_hardVec _ _ _ _ _ _ _ _ _ _).1,
      (dot_hardVec _ _ _ _ _ _ _ _ 0 0).2]
    unfold numS
    push_cast at h1 h2 ⊢
    linear_combination 8 * (1 - ε) ^ 2 * qm * (h2 - h1)
  · have hh := chain5_mat t H hk.extra η (4 - 2 * ε) .momenta (8 : Fin 12) (-1) (h0 := (0 : Fin 12)) L1 L2 L3 (V1 _) (V2 _)
      (V3 _) (V4 _) (wordMat (DiracModel4.γ (cvec ⟨P, 0, 0⟩) * ((2 - (4 - 2 * ε) : ℂ) • (DiracModel4.γ (cvec (hardVec (x * P) qm kh lp lm w 0 1)) * (DiracModel4.γ (cvec (hardVec (x * P) qm kh lp lm w 1 1)) * (DiracModel4.γ (cvec (hardVec (x * P) qm kh lp lm w 0 1)) * DiracModel4.γ (cvec ⟨P, 0, 0⟩))))))
        0 0) (by
        intro i j l a ha h3 _ h1
        have n0 := (rawMat_momenta H (k := a) hd (cvec ⟨P, 0, 0⟩) (cvec (hardVec (x * P) qm kh lp lm w 0 1)) (cvec (hardVec (x * P) qm kh lp lm w 1 1)) (cvec (hardVec (x * P) qm kh lp lm w 0 1))).1
        simp only [photonAtom, hP']
        cases i <;> cases j <;> cases l
        · exact n0
        · exact absurd (by simp) (h1 rfl)
        · exact rawMat_odd H _ a rfl
        · exact absurd (by simp) (h1 rfl)
        · exact absurd (by simp) (h3 rfl)
        · exact absurd (by simp) (h3 rfl)
        · exact absurd (by simp) (h3 rfl)
        · exact absurd (by simp) (h3 rfl))
    refine (congrArg (fun M => Matrix.trace (M * ((1 / 2 : ℂ) • DiracModel4.γ (cvec ⟨1, 0, 0⟩)))) hh).trans ?_
    simp only [wordMat, smul_zero, add_zero, smul_mul_assoc, Matrix.trace_smul, trace_left_P]

set_option maxHeartbeats 1600000 in
/-- **[P4.h13.reg.c12.b1] The two traces** of the hard line with `γ⁻/2`: the interference, gluon from the left target leg. -/
theorem trace_outerLeft {R : MomentumRouting (outerLeftG f)} {k j : Fin (outerLeftG f).g.loops}
    (h : LoopRoute R (2 : Fin 12) (8 : Fin 12) k j) (K : Kin nf) (l : List (UVSub (outerLeftG f)))
    {P x qm : ℝ} (hP : (factorKin K).projectorP = ⟨P, 0, 0⟩) (H : HardSplit (outerLeftG f)) (η : ℝ) (ε : ℂ)
    (kh lp lm ρ : ℝ) (w : EuclideanSpace ℝ (Fin 2)) (hε : ε ≠ 0)
    (hk : HardKin R (8 : Fin 12) k j (realT0 K R l).factorTerm H (x * P) qm kh lp lm ρ w) :
    Matrix.trace (hardMat (realT0 K R l).factorTerm H η (4 - 2 * ε) [0, 6, 2, 9, 4] .metric *
        ((1 / 2 : ℂ) • DiracModel4.γ (cvec ⟨1, 0, 0⟩))) =
      -((4 * Real.pi) ^ 2 * (K.charge f : ℂ) ^ 2 / (Model.SM.feynmanDenom true (denR (x * P) qm kh lm : ℝ) η *
        Model.SM.feynmanDenom false (denK (x * P) qm kh lm : ℝ) η)) * numO (x * P) qm ε kh lm ∧
    Matrix.trace (hardMat (realT0 K R l).factorTerm H η (4 - 2 * ε) [0, 6, 2, 9, 4] .momenta *
        ((1 / 2 : ℂ) • DiracModel4.γ (cvec ⟨1, 0, 0⟩))) = 0 := by
  have hd : (4 - 2 * ε : ℂ) ≠ 4 := by
    intro hh; apply hε; linear_combination (-1 / 2 : ℂ) * hh
  obtain ⟨E1, E2, E3⟩ := lines_outerLeft h
  obtain ⟨m1, t1⟩ := hk.line 6 (by decide) 1 0 E1.1 E1.2.1 E1.2.2
  obtain ⟨m2, t2⟩ := hk.line 2 (by decide) 1 1 E2.1 E2.2.1 E2.2.2
  obtain ⟨m3, t3⟩ := hk.line 9 (by decide) 0 1 E3.1 E3.2.1 E3.2.2
  have z1 := sq_r hk m1 t1
  have z3 := sq_K hk m3 t3
  set t := (realT0 K R l).factorTerm with ht
  have hins : ∀ h, t.ins h = 1 := fun _ => rfl
  have hres : ∀ h, t.res h = none := fun _ => rfl
  have hP' : t.kin.projectorP = ⟨P, 0, 0⟩ := hP
  have L1 := line_prop t hins hres H η (ho := (6 : Fin 12)) rfl rfl
  have L2 := line_cut t hins hres H η (ho := (2 : Fin 12)) rfl rfl rfl
  have L3 := line_prop t hins hres H η (ho := (9 : Fin 12)) rfl rfl
  rw [m1, t1] at L1
  rw [m2, t2] at L2
  rw [m3, t3] at L3
  have V1 := fun pm => vertex_qqg t H pm (ho := (6 : Fin 12)) (hg := (8 : Fin 12)) (r := (8 : Fin 12)) (f := f) (-1) rfl
    (by simp (config := {decide := true}) [findField, hList, List.finRange_succ]) rfl (by simp)
  have V2 := fun pm => vertex_current t H pm [((8 : Fin 12), (-1, .label, .label))] (ho := (2 : Fin 12)) (f := f) rfl
  have V3 := fun pm => vertex_qqg t H pm (ho := (9 : Fin 12)) (hg := (11 : Fin 12)) (r := (8 : Fin 12)) (f := f) (-1) rfl
    (by simp (config := {decide := true}) [findField, hList, List.finRange_succ]) rfl (by simp)
  have V4 := fun pm => vertex_current t H pm [((8 : Fin 12), (-1, .label, .label))] (ho := (4 : Fin 12)) (f := f) rfl
  have hf := line_factor (4 * Real.pi) (K.charge f) (4 * Real.pi) (K.charge f) (denR (x * P) qm kh lm) (denK (x * P) qm kh lm) η
  have p1 : propFac t H η (6 : Fin 12) = Chain.sideConj true I /
      Model.SM.feynmanDenom true (denR (x * P) qm kh lm : ℝ) η := by
    unfold propFac; rw [z1]; rfl
  have p3 : propFac t H η (9 : Fin 12) = Chain.sideConj false I /
      Model.SM.feynmanDenom false (denK (x * P) qm kh lm : ℝ) η := by
    unfold propFac; rw [z3]; rfl
  constructor
  · have hh := chain5_mat t H hk.extra η (4 - 2 * ε) .metric (8 : Fin 12) (-1) (h0 := (0 : Fin 12)) L1 L2 L3 (V1 _) (V2 _)
      (V3 _) (V4 _) (wordMat (crossMat (4 - 2 * ε) 0 (cvec (hardVec (x * P) qm kh lp lm w 0 1)) (cvec (hardVec (x * P) qm kh lp lm w 1 1)) (cvec (hardVec (x * P) qm kh lp lm w 1 0)))
        ((H.lsq * ((4 - 2 * ε - 2) * (4 - (4 - 2 * ε))) : ℂ) • DiracModel4.γ (cvec (hardVec (x * P) qm kh lp lm w 0 1))) 0) (by
        intro i j l a ha h3 _ h1
        obtain ⟨n0, n1, -⟩ := rawMat_crossed H (k := a) (m := 12) (n := 8) hd (.inr ⟨rfl, rfl⟩) (cvec (hardVec (x * P) qm kh lp lm w 1 0)) (cvec (hardVec (x * P) qm kh lp lm w 1 1)) (cvec (hardVec (x * P) qm kh lp lm w 0 1)) (cvec (hardVec (x * P) qm kh lp lm w 0 1))
        cases i <;> cases j <;> cases l
        · exact n0
        · exact rawMat_odd H _ a rfl
        · exact rawMat_odd H _ a rfl
        · exact n1
        · exact absurd (by simp) (h3 rfl)
        · exact absurd (by simp) (h3 rfl)
        · exact absurd (by simp) (h3 rfl)
        · exact absurd (by simp) (h3 rfl))
    refine (congrArg (fun M => Matrix.trace (M * ((1 / 2 : ℂ) • DiracModel4.γ (cvec ⟨1, 0, 0⟩)))) hh).trans ?_
    rw [p1, p3, smul_mul_assoc, Matrix.trace_smul, smul_eq_mul]
    refine congrArg₂ (· * ·) (Eq.trans (by push_cast; rfl) (hf.trans (by push_cast; ring))) ?_
    have h1 := congrArg (fun y : ℝ => (y : ℂ)) hk.on1
    have h2 := congrArg (fun y : ℝ => (y : ℂ)) hk.on2
    have hs := hk.sgn
    simp only [wordMat, smul_zero, add_zero, add_mul, smul_mul_assoc, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul,
      trace_crossMat, trace_half, g_cvec, (dot_hardVec _ _ _ _ _ _ _ _ _ _).1,
      (dot_hardVec _ _ _ _ _ _ _ _ 0 0).2, hk.lsq]
    unfold numO
    push_cast at h1 h2 ⊢
    linear_combination (-8 * ε * qm * (ε - 1)) * h1 + (-8 * (ε - 1) * (lm - qm)) * (h2 - h1) +
      (-(ρ : ℂ) ^ 2 * ((4 - 2 * ε - 2) * (4 - (4 - 2 * ε))) * (2 * qm)) * hs
  · have hh := chain5_mat t H hk.extra η (4 - 2 * ε) .momenta (8 : Fin 12) (-1) (h0 := (0 : Fin 12)) L1 L2 L3 (V1 _) (V2 _)
      (V3 _) (V4 _) (wordMat (DiracModel4.γ (cvec ⟨P, 0, 0⟩) * (DiracModel4.γ (cvec (hardVec (x * P) qm kh lp lm w 0 1)) * ((2 : ℂ) • (DiracModel4.γ (cvec (hardVec (x * P) qm kh lp lm w 1 0)) * (DiracModel4.γ (cvec (hardVec (x * P) qm kh lp lm w 1 1)) * DiracModel4.γ (cvec ⟨P, 0, 0⟩))) -
        (2 : ℂ) • (DiracModel4.γ (cvec ⟨P, 0, 0⟩) * (DiracModel4.γ (cvec (hardVec (x * P) qm kh lp lm w 1 1)) * DiracModel4.γ (cvec (hardVec (x * P) qm kh lp lm w 1 0)))) + (2 - (4 - 2 * ε) : ℂ) • (DiracModel4.γ (cvec (hardVec (x * P) qm kh lp lm w 1 1)) * (DiracModel4.γ (cvec ⟨P, 0, 0⟩) * DiracModel4.γ (cvec (hardVec (x * P) qm kh lp lm w 1 0)))))))
        (DiracModel4.γ (cvec ⟨P, 0, 0⟩) * ((H.lsq * (4 - 2 * ε - 2) : ℂ) • (DiracModel4.γ (cvec (hardVec (x * P) qm kh lp lm w 0 1)) * DiracModel4.γ (cvec ⟨P, 0, 0⟩)))) 0) (by
        intro i j l a ha h3 _ h1
        obtain ⟨-, n0, n1, -⟩ := rawMat_momenta H (k := a) hd (cvec ⟨P, 0, 0⟩) (cvec (hardVec (x * P) qm kh lp lm w 0 1)) (cvec (hardVec (x * P) qm kh lp lm w 1 1)) (cvec (hardVec (x * P) qm kh lp lm w 1 0))
        simp only [photonAtom, hP']
        cases i <;> cases j <;> cases l
        · exact n0
        · exact rawMat_odd H _ a rfl
        · exact rawMat_odd H _ a rfl
        · exact n1
        · exact absurd (by simp) (h3 rfl)
        · exact absurd (by simp) (h3 rfl)
        · exact absurd (by simp) (h3 rfl)
        · exact absurd (by simp) (h3 rfl))
    refine (congrArg (fun M => Matrix.trace (M * ((1 / 2 : ℂ) • DiracModel4.γ (cvec ⟨1, 0, 0⟩)))) hh).trans ?_
    simp only [wordMat, smul_zero, add_zero, add_mul, smul_mul_assoc, Matrix.trace_add, Matrix.trace_smul, trace_left_P]

set_option maxHeartbeats 1600000 in
/-- **[P4.h13.reg.c12.c1] The two traces** of the hard line with `γ⁻/2`: the interference, gluon from the right target leg. -/
theorem trace_outerRight {R : MomentumRouting (outerRightG f)} {k j : Fin (outerRightG f).g.loops}
    (h : LoopRoute R (9 : Fin 12) (11 : Fin 12) k j) (K : Kin nf) (l : List (UVSub (outerRightG f)))
    {P x qm : ℝ} (hP : (factorKin K).projectorP = ⟨P, 0, 0⟩) (H : HardSplit (outerRightG f)) (η : ℝ) (ε : ℂ)
    (kh lp lm ρ : ℝ) (w : EuclideanSpace ℝ (Fin 2)) (hε : ε ≠ 0)
    (hk : HardKin R (11 : Fin 12) k j (realT0 K R l).factorTerm H (x * P) qm kh lp lm ρ w) :
    Matrix.trace (hardMat (realT0 K R l).factorTerm H η (4 - 2 * ε) [0, 2, 9, 4, 6] .metric *
        ((1 / 2 : ℂ) • DiracModel4.γ (cvec ⟨1, 0, 0⟩))) =
      -((4 * Real.pi) ^ 2 * (K.charge f : ℂ) ^ 2 / (Model.SM.feynmanDenom true (denK (x * P) qm kh lm : ℝ) η *
        Model.SM.feynmanDenom false (denR (x * P) qm kh lm : ℝ) η)) * numO (x * P) qm ε kh lm ∧
    Matrix.trace (hardMat (realT0 K R l).factorTerm H η (4 - 2 * ε) [0, 2, 9, 4, 6] .momenta *
        ((1 / 2 : ℂ) • DiracModel4.γ (cvec ⟨1, 0, 0⟩))) = 0 := by
  have hd : (4 - 2 * ε : ℂ) ≠ 4 := by
    intro hh; apply hε; linear_combination (-1 / 2 : ℂ) * hh
  obtain ⟨E1, E2, E3⟩ := lines_outerRight h
  obtain ⟨m1, t1⟩ := hk.line 2 (by decide) 0 1 E1.1 E1.2.1 E1.2.2
  obtain ⟨m2, t2⟩ := hk.line 9 (by decide) 1 1 E2.1 E2.2.1 E2.2.2
  obtain ⟨m3, t3⟩ := hk.line 4 (by decide) 1 0 E3.1 E3.2.1 E3.2.2
  have z1 := sq_K hk m1 t1
  have z3 := sq_r hk m3 t3
  set t := (realT0 K R l).factorTerm with ht
  have hins : ∀ h, t.ins h = 1 := fun _ => rfl
  have hres : ∀ h, t.res h = none := fun _ => rfl
  have hP' : t.kin.projectorP = ⟨P, 0, 0⟩ := hP
  have L1 := line_prop t hins hres H η (ho := (2 : Fin 12)) rfl rfl
  have L2 := line_cut t hins hres H η (ho := (9 : Fin 12)) rfl rfl rfl
  have L3 := line_prop t hins hres H η (ho := (4 : Fin 12)) rfl rfl
  rw [m1, t1] at L1
  rw [m2, t2] at L2
  rw [m3, t3] at L3
  have V1 := fun pm => vertex_current t H pm [((8 : Fin 12), (-1, .label, .label))] (ho := (2 : Fin 12)) (f := f) rfl
  have V2 := fun pm => vertex_qqg t H pm (ho := (9 : Fin 12)) (hg := (11 : Fin 12)) (r := (8 : Fin 12)) (f := f) (-1) rfl
    (by simp (config := {decide := true}) [findField, hList, List.finRange_succ]) rfl (by simp)
  have V3 := fun pm => vertex_current t H pm [((8 : Fin 12), (-1, .label, .label))] (ho := (4 : Fin 12)) (f := f) rfl
  have V4 := fun pm => vertex_qqg t H pm (ho := (6 : Fin 12)) (hg := (8 : Fin 12)) (r := (8 : Fin 12)) (f := f) (-1) rfl
    (by simp (config := {decide := true}) [findField, hList, List.finRange_succ]) rfl (by simp)
  have hf := line_factor (K.charge f) (4 * Real.pi) (K.charge f) (4 * Real.pi) (denK (x * P) qm kh lm) (denR (x * P) qm kh lm) η
  have p1 : propFac t H η (2 : Fin 12) = Chain.sideConj true I /
      Model.SM.feynmanDenom true (denK (x * P) qm kh lm : ℝ) η := by
    unfold propFac; rw [z1]; rfl
  have p3 : propFac t H η (4 : Fin 12) = Chain.sideConj false I /
      Model.SM.feynmanDenom false (denR (x * P) qm kh lm : ℝ) η := by
    unfold propFac; rw [z3]; rfl
  constructor
  · have hh := chain5_mat t H hk.extra η (4 - 2 * ε) .metric (8 : Fin 12) (-1) (h0 := (0 : Fin 12)) L1 L2 L3 (V1 _) (V2 _)
      (V3 _) (V4 _) (wordMat (crossMat (4 - 2 * ε) 0 (cvec (hardVec (x * P) qm kh lp lm w 1 0)) (cvec (hardVec (x * P) qm kh lp lm w 1 1)) (cvec (hardVec (x * P) qm kh lp lm w 0 1)))
        0 ((H.lsq * ((4 - 2 * ε - 2) * (4 - (4 - 2 * ε))) : ℂ) • DiracModel4.γ (cvec (hardVec (x * P) qm kh lp lm w 0 1)))) (by
        intro i j l a ha h3 _ h1
        obtain ⟨n0, -, n1⟩ := rawMat_crossed H (k := a) (m := 8) (n := 12) hd (.inl ⟨rfl, rfl⟩) (cvec (hardVec (x * P) qm kh lp lm w 0 1)) (cvec (hardVec (x * P) qm kh lp lm w 1 1)) (cvec (hardVec (x * P) qm kh lp lm w 1 0)) (cvec (hardVec (x * P) qm kh lp lm w 0 1))
        cases i <;> cases j <;> cases l
        · exact n0
        · exact absurd (by simp) (h1 rfl)
        · exact rawMat_odd H _ a rfl
        · exact absurd (by simp) (h1 rfl)
        · exact rawMat_odd H _ a rfl
        · exact absurd (by simp) (h1 rfl)
        · exact n1
        · exact absurd (by simp) (h1 rfl))
    refine (congrArg (fun M => Matrix.trace (M * ((1 / 2 : ℂ) • DiracModel4.γ (cvec ⟨1, 0, 0⟩)))) hh).trans ?_
    rw [p1, p3, smul_mul_assoc, Matrix.trace_smul, smul_eq_mul]
    refine congrArg₂ (· * ·) (Eq.trans (by push_cast; rfl) (hf.trans (by push_cast; ring))) ?_
    have h1 := congrArg (fun y : ℝ => (y : ℂ)) hk.on1
    have h2 := congrArg (fun y : ℝ => (y : ℂ)) hk.on2
    have hs := hk.sgn
    simp only [wordMat, smul_zero, add_zero, add_mul, smul_mul_assoc, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul,
      trace_crossMat, trace_half, g_cvec, (dot_hardVec _ _ _ _ _ _ _ _ _ _).1,
      (dot_hardVec _ _ _ _ _ _ _ _ 0 0).2, hk.lsq]
    unfold numO
    push_cast at h1 h2 ⊢
    linear_combination (-8 * ε * qm * (ε - 1)) * h1 + (-8 * (ε - 1) * (lm - qm)) * (h2 - h1) +
      (-(ρ : ℂ) ^ 2 * ((4 - 2 * ε - 2) * (4 - (4 - 2 * ε))) * (2 * qm)) * hs
  · have hh := chain5_mat t H hk.extra η (4 - 2 * ε) .momenta (8 : Fin 12) (-1) (h0 := (0 : Fin 12)) L1 L2 L3 (V1 _) (V2 _)
      (V3 _) (V4 _) (wordMat ((((2 : ℂ) • (DiracModel4.γ (cvec (hardVec (x * P) qm kh lp lm w 1 1)) * (DiracModel4.γ (cvec (hardVec (x * P) qm kh lp lm w 1 0)) * DiracModel4.γ (cvec ⟨P, 0, 0⟩))) - (2 : ℂ) • (DiracModel4.γ (cvec ⟨P, 0, 0⟩) * (DiracModel4.γ (cvec (hardVec (x * P) qm kh lp lm w 1 0)) * DiracModel4.γ (cvec (hardVec (x * P) qm kh lp lm w 1 1)))) +
        (2 - (4 - 2 * ε) : ℂ) • (DiracModel4.γ (cvec (hardVec (x * P) qm kh lp lm w 1 0)) * (DiracModel4.γ (cvec ⟨P, 0, 0⟩) * DiracModel4.γ (cvec (hardVec (x * P) qm kh lp lm w 1 1))))) * DiracModel4.γ (cvec (hardVec (x * P) qm kh lp lm w 0 1))) * DiracModel4.γ (cvec ⟨P, 0, 0⟩))
        0 (((H.lsq * (4 - 2 * ε - 2) : ℂ) • (DiracModel4.γ (cvec ⟨P, 0, 0⟩) * DiracModel4.γ (cvec (hardVec (x * P) qm kh lp lm w 0 1)))) * DiracModel4.γ (cvec ⟨P, 0, 0⟩))) (by
        intro i j l a ha h3 _ h1
        obtain ⟨-, -, -, n0, -⟩ := rawMat_momenta H (k := a) hd (cvec ⟨P, 0, 0⟩) (cvec (hardVec (x * P) qm kh lp lm w 1 0)) (cvec (hardVec (x * P) qm kh lp lm w 1 1)) (cvec (hardVec (x * P) qm kh lp lm w 0 1))
        obtain ⟨-, -, -, -, n1⟩ := rawMat_momenta H (k := a) hd (cvec ⟨P, 0, 0⟩) (cvec (hardVec (x * P) qm kh lp lm w 0 1)) (cvec (hardVec (x * P) qm kh lp lm w 1 1)) (cvec (hardVec (x * P) qm kh lp lm w 0 1))
        simp only [photonAtom, hP']
        cases i <;> cases j <;> cases l
        · exact n0
        · exact absurd (by simp) (h1 rfl)
        · exact rawMat_odd H _ a rfl
        · exact absurd (by simp) (h1 rfl)
        · exact rawMat_odd H _ a rfl
        · exact absurd (by simp) (h1 rfl)
        · exact n1
        · exact absurd (by simp) (h1 rfl))
    refine (congrArg (fun M => Matrix.trace (M * ((1 / 2 : ℂ) • DiracModel4.γ (cvec ⟨1, 0, 0⟩)))) hh).trans ?_
    simp only [wordMat, smul_zero, add_zero, add_mul, smul_mul_assoc, Matrix.trace_add, Matrix.trace_smul, trace_right_P]

end DISFact.RegionReal
