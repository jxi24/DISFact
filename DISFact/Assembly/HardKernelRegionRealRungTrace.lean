import DISFact.Assembly.HardKernelRegionRealLadder

/-!
# [P4.h13.reg.c5] The rung: traces of the hard line and the hard factor

`hardMat` of the rung from [P4.h13.reg.c2.a] and the word lemmas [P4.h13.reg.c1], its traces with `γ⁻/2`, and the
conditions [P4.h13.reg.b.d7] on the resulting hard factor. The traces do not depend on the split of `l_T²` into the
physical and the regulated part (checked in `scripts/real_region_traces.py`).
-/

namespace DISFact.RegionReal

open Complex Filter Set Topology MeasureTheory Chain _root_.DISFact.GE _root_.DISFact.PartonicEval
  _root_.DISFact.CtGraphs _root_.DISFact.OrderTwo _root_.DISFact.HardKernelReal

/-! ### Traces -/

/-- **[P4.h13.reg.c5.h1]** The trace of two slashes. -/
theorem trace_two (a b : Fin 4 → ℂ) : (DiracModel4.γ a * DiracModel4.γ b).trace = 4 * DiracModel4.g a b :=
  (DiracModelD.rules 4).tr_two a b

/-- **[P4.h13.reg.c5.d1]** The matrices of the eight words of the rung in the metric photon mode. -/
noncomputable def rungWord (d z : ℂ) (r k : Fin 4 → ℂ) : Bool → Bool → Bool → Matrix (Fin 4) (Fin 4) ℂ
  | false, false, false => nestMat d r k r
  | false, true, true => (z * (2 - d) ^ 2) • DiracModel4.γ r
  | true, true, false => (z * (2 - d) ^ 2) • DiracModel4.γ r
  | true, false, true => (-(z * (2 - d) ^ 2)) • DiracModel4.γ k
  | _, _, _ => 0

/-- **[P4.h13.reg.c5.d2]** The matrices of the eight words of the rung in the momenta photon mode. -/
noncomputable def rungWordP (d z : ℂ) (P r k : Fin 4 → ℂ) : Bool → Bool → Bool → Matrix (Fin 4) (Fin 4) ℂ
  | false, false, false => rungMat d P r k r
  | true, false, true => (-(z * (2 - d)) * (2 * DiracModel4.g P k)) • DiracModel4.γ P
  | _, _, _ => 0

/-- **[P4.h13.reg.c5.a]** The trace of the metric words with `γ⁻/2`. -/
theorem trace_rungWord (d z : ℂ) (r k n : Fin 4 → ℂ) :
    ((nestMat d r k r + ((z * (2 - d) ^ 2) • DiracModel4.γ r + ((-(z * (2 - d) ^ 2)) • DiracModel4.γ k +
      (z * (2 - d) ^ 2) • DiracModel4.γ r))) * ((1 / 2 : ℂ) • DiracModel4.γ n)).trace =
      2 * (2 - d) ^ 2 * (2 * (DiracModel4.g r k + z) * DiracModel4.g r n -
        (DiracModel4.g r r + z) * DiracModel4.g k n) := by
  have hs : DiracModel4.g k r = DiracModel4.g r k := (DiracModelD.rules 4).g_symm k r
  simp only [nestMat, add_mul, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, Matrix.trace_add,
    Matrix.trace_sub, Matrix.trace_smul, trace4, trace_two, smul_eq_mul, hs]
  ring

/-- **[P4.h13.reg.c5.b]** The trace of the momenta words with `γ⁻/2`, for `P` along the lightlike `n`. -/
theorem trace_rungWordP (d c : ℂ) {n : Fin 4 → ℂ} (hn : DiracModel4.g n n = 0) (r k : Fin 4 → ℂ) :
    (rungMat d (c • n) r k r * ((1 / 2 : ℂ) • DiracModel4.γ n)).trace =
      8 * (2 - d) * c ^ 2 * (DiracModel4.g n k * DiracModel4.g n r * DiracModel4.g n r) := by
  have hnn := slash_sq_zero hn
  have hX : ∀ X, DiracModel4.γ n * (DiracModel4.γ n * X) = 0 := fun X => by rw [← mul_assoc, hnn, zero_mul]
  have hs := DISFact.PartonicEval.slash_sandwich hn
  have hsX : ∀ w X, DiracModel4.γ n * (DiracModel4.γ w * (DiracModel4.γ n * X)) =
      (2 * DiracModel4.g n w) • (DiracModel4.γ n * X) := fun w X => by
    rw [← mul_assoc (DiracModel4.γ w), ← mul_assoc, hs, smul_mul_assoc]
  have hγ : DiracModel4.γ (c • n) = c • DiracModel4.γ n := map_smul _ _ _
  have ht : ∀ X, (DiracModel4.γ n * X * DiracModel4.γ n).trace = 0 := fun X => by
    rw [Matrix.trace_mul_comm, ← mul_assoc, hnn, zero_mul, Matrix.trace_zero]
  have t3 := ht (DiracModel4.γ k * DiracModel4.γ r)
  have h1 : DiracModel4.g r n = DiracModel4.g n r := (DiracModelD.rules 4).g_symm r n
  have h2 : DiracModel4.g k n = DiracModel4.g n k := (DiracModelD.rules 4).g_symm k n
  simp only [mul_assoc] at t3
  simp only [rungMat, hγ, add_mul, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, Matrix.trace_add,
    Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, hnn, hX, hs, hsX, mul_zero, zero_mul, smul_zero,
    Matrix.trace_zero, trace4, trace_two, t3, hn, h1, h2]
  ring

/-! ### The matrix of the hard line -/

variable {nf : ℕ} {f : Fin nf}

/-- **[P4.h13.reg.c5.h2]** The scalar factor of the hard line of the rung. -/
theorem rung_factor (e X η : ℝ) :
    (-1 : ℂ) * (Chain.sideConj false (I * (4 * Real.pi : ℝ)) *
      (Chain.sideConj false I / Model.SM.feynmanDenom false X η) * Chain.sideConj false (I * (e : ℂ)) * 1 *
      Chain.sideConj true (I * (e : ℂ)) * (Chain.sideConj true I / Model.SM.feynmanDenom true X η) *
      Chain.sideConj true (I * (4 * Real.pi : ℝ))) = -((4 * Real.pi) ^ 2 * (e : ℂ) ^ 2 / ((X ^ 2 + η ^ 2 : ℝ) : ℂ)) := by
  have h1 : (X + η * I : ℂ) * (X - η * I) = ((X ^ 2 + η ^ 2 : ℝ) : ℂ) := by
    push_cast; linear_combination -(η : ℂ) ^ 2 * I_sq
  have e1 : Model.SM.feynmanDenom true X η = X + η * I := by simp [Model.SM.feynmanDenom, Chain.i0Sign]
  have e2 : Model.SM.feynmanDenom false X η = X - η * I := by
    simp [Model.SM.feynmanDenom, Chain.i0Sign, sub_eq_add_neg]
  rw [e1, e2, ← h1]
  simp only [Chain.sideConj, ite_true, Bool.false_eq_true, ite_false, star_mul', Complex.star_def, conj_I, conj_ofReal]
  generalize (X + η * I : ℂ) = A
  generalize (X - η * I : ℂ) = B
  push_cast
  linear_combination (16 * (Real.pi : ℂ) ^ 2 * (e : ℂ) ^ 2 * A⁻¹ * B⁻¹ * (I ^ 4 - I ^ 2 + 1)) * I_sq

/-- **[P4.h13.reg.c5.c] The matrices of the hard line of the rung**, for a term with plain insertions whose target
lines carry `r` and whose cut line carries `k`, with `l̸_T` coefficient `σ = ±1`. -/
theorem hardMat_rung (t : Term (ladderG f)) (hins : ∀ h, t.ins h = 1) (hres : ∀ h, t.res h = none)
    (H : HardSplit (ladderG f)) (hx : H.extra = true) (η : ℝ) {d : ℂ} (hd : d ≠ 4) {r k : LC} {σ : ℂ}
    {X P : ℝ} (hσ : σ * σ = 1) (m6 : t.propMom (6 : Fin 12) H.loops = r) (m2 : t.propMom (2 : Fin 12) H.loops = k)
    (m4 : t.propMom (4 : Fin 12) H.loops = r) (c6 : ltCoeff t H.dir (6 : Fin 12) = σ)
    (c2 : ltCoeff t H.dir (2 : Fin 12) = σ) (c4 : ltCoeff t H.dir (4 : Fin 12) = σ)
    (s6 : sqD t H (6 : Fin 12) = X) (s4 : sqD t H (4 : Fin 12) = X) (hP : t.kin.projectorP = ⟨P, 0, 0⟩) :
    hardMat t H η d [0, 6, 2, 4, 9] .metric = (-((4 * Real.pi) ^ 2 * (t.kin.charge f : ℂ) ^ 2 /
        ((X ^ 2 + η ^ 2 : ℝ) : ℂ))) • (nestMat d (cvec r) (cvec k) (cvec r) +
          ((H.lsq * (2 - d) ^ 2 : ℂ) • DiracModel4.γ (cvec r) + ((-(H.lsq * (2 - d) ^ 2) : ℂ) • DiracModel4.γ (cvec k) +
            (H.lsq * (2 - d) ^ 2 : ℂ) • DiracModel4.γ (cvec r)))) ∧
    hardMat t H η d [0, 6, 2, 4, 9] .momenta = (-((4 * Real.pi) ^ 2 * (t.kin.charge f : ℂ) ^ 2 /
        ((X ^ 2 + η ^ 2 : ℝ) : ℂ))) • (rungMat d (cvec ⟨P, 0, 0⟩) (cvec r) (cvec k) (cvec r) +
          (-(H.lsq * (2 - d)) * (2 * DiracModel4.g (cvec ⟨P, 0, 0⟩) (cvec k)) : ℂ) •
            DiracModel4.γ (cvec ⟨P, 0, 0⟩)) := by
  have hPP : DiracModel4.g (cvec ⟨P, 0, 0⟩) (cvec ⟨P, 0, 0⟩) = 0 := by rw [g_cvec]; simp [LC.dot]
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
    refine h.trans ?_
    rw [p6, p4]
    refine congrArg₂ (· • ·) hf ?_
    simp only [rungWord, hσ, smul_zero, add_zero, one_smul]
    abel
  · have h := chain5_mat t H hx η d .momenta (8 : Fin 12) (-1) (h0 := (0 : Fin 12)) L1 L2 L3 (V1 _) (V2 _) (V3 _) (V4 _)
      (rungWordP d H.lsq (cvec ⟨P, 0, 0⟩) (cvec r) (cvec k)) (by
        intro i j l a ha _ _ _
        obtain ⟨n0, n1, n2, -⟩ := rawMat_rung H (k := a) hd hPP (cvec r) (cvec k) (cvec r) (cvec r)
        obtain ⟨-, -, -, n3⟩ := rawMat_rung H (k := a) hd hPP (cvec r) (cvec k) (cvec r) (cvec k)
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
    refine h.trans ?_
    rw [p6, p4]
    refine congrArg₂ (· • ·) hf ?_
    simp only [rungWordP, hσ, smul_zero, add_zero, one_smul]

/-! ### The hard factor -/

/-- **[P4.h13.reg.c5.d3]** The metric part of the hard factor of the rung at gluon plus momentum `lp`, `t = l_T²`. -/
noncomputable def rungG1 (P x qm η lp t : ℝ) : ℝ :=
  gluonMinus lp t * (realPlus (-(x * P)) qm lp t - x * P) * qm /
    ((2 * realPlus (-(x * P)) qm lp t * gluonMinus lp t) ^ 2 + η ^ 2)

/-- **[P4.h13.reg.c5.d4]** The momenta part of the hard factor of the rung. -/
noncomputable def rungG2 (P x qm η lp t : ℝ) : ℝ :=
  P ^ 2 * (qm - gluonMinus lp t) * gluonMinus lp t ^ 2 /
    ((2 * realPlus (-(x * P)) qm lp t * gluonMinus lp t) ^ 2 + η ^ 2)

/-- **[P4.h13.reg.c5.d5]** The hard factor of the rung. -/
noncomputable def rungH (C1 C2 : ℂ) (P x qm η lp t : ℝ) : ℂ :=
  C1 * (rungG1 P x qm η lp t : ℝ) + C2 * (rungG2 P x qm η lp t : ℝ)

variable {P x qm : ℝ}

/-- **[P4.h13.reg.c5.h3]** The two parts at the point `(ξ, u)`. -/
theorem rungG_at (hP : 0 < P) (hq : 0 < qm) (η : ℝ) {ξ u : ℝ} (hξ : x < ξ) (hu0 : 0 < u) (hu1 : u < 1) :
    rungG1 P x qm η (lpOf P x ξ u) (ttOf P x qm ξ u) =
        qm * u * ((ξ - x) * P) * qm / ((2 * (ξ * P) * (qm * u)) ^ 2 + η ^ 2) ∧
      rungG2 P x qm η (lpOf P x ξ u) (ttOf P x qm ξ u) =
        P ^ 2 * (qm * (1 - u)) * (qm * u) ^ 2 / ((2 * (ξ * P) * (qm * u)) ^ 2 + η ^ 2) := by
  obtain ⟨-, -, -, h1, h2⟩ := kin_at hP hq hξ hu0 hu1
  have h3 : gluonMinus (lpOf P x ξ u) (ttOf P x qm ξ u) = qm * u := by linarith
  have h4 : realPlus (-(x * P)) qm (lpOf P x ξ u) (ttOf P x qm ξ u) = ξ * P := (div_eq_iff hP.ne').1 h2
  unfold rungG1 rungG2
  rw [h3, h4]
  constructor
  · congr 1; ring
  · congr 2; ring

/-- **[P4.h13.reg.c5.h4]** The limit value of the two parts. -/
theorem rungG_zero (hP : 0 < P) (hq : 0 < qm) (hx : 0 < x) {ξ u : ℝ} (hξ : x < ξ) (hu0 : 0 < u) (hu1 : u < 1) :
    rungG1 P x qm 0 (lpOf P x ξ u) (ttOf P x qm ξ u) = (ξ - x) / (4 * ξ ^ 2 * P * u) ∧
      rungG2 P x qm 0 (lpOf P x ξ u) (ttOf P x qm ξ u) = qm * (1 - u) / (4 * ξ ^ 2) := by
  obtain ⟨h1, h2⟩ := rungG_at hP hq 0 hξ hu0 hu1
  have hξ0 := hx.trans hξ
  rw [h1, h2]
  constructor <;> field_simp <;> ring

/-- **[P4.h13.reg.c5.d] The conditions [P4.h13.reg.b.d7]** hold for the hard factor of the rung. -/
theorem realHard_rung (hP : 0 < P) (hq : 0 < qm) (hx : 0 < x) (C1 C2 : ℂ) :
    RealHard (rungH C1 C2 P x qm) (fun ξ u => rungH C1 C2 P x qm 0 (lpOf P x ξ u) (ttOf P x qm ξ u)) P x qm := by
  refine ⟨fun η => ?_, ⟨‖C1‖ / (4 * x ^ 2 * P) + ‖C2‖ * (qm / (4 * x ^ 2)), fun η hη ξ hξ u hu => ?_⟩,
    fun η hη lp hl => ⟨‖C1‖ * (qm * P * qm / η ^ 2) + ‖C2‖ * (P ^ 2 * qm * qm ^ 2 / η ^ 2), fun t ht0 ht1 hk => ?_⟩,
    fun ξ hξ u hu => ?_⟩
  · unfold Function.uncurry rungH rungG1 rungG2 realPlus
    simp only [gluonMinus]
    fun_prop
  · obtain ⟨g1, g2⟩ := rungG_at hP hq η hξ.1 hu.1 hu.2
    obtain ⟨z1, z2⟩ := rungG_zero hP hq hx hξ.1 hu.1 hu.2
    obtain ⟨o1, o2⟩ := rungG_at hP hq 0 hξ.1 hu.1 hu.2
    rw [z1] at o1
    rw [z2] at o2
    have hξ0 := hx.trans hξ.1
    have hd := sub_pos.2 hξ.1
    have hu' := sub_pos.2 hu.2
    have hu0 := hu.1
    have hd1 : ξ - x ≤ 1 := by linarith [hξ.2]
    have hD : 0 < (2 * (ξ * P) * (qm * u)) ^ 2 + 0 ^ 2 := by positivity
    have hle : (2 * (ξ * P) * (qm * u)) ^ 2 + 0 ^ 2 ≤ (2 * (ξ * P) * (qm * u)) ^ 2 + η ^ 2 := by
      nlinarith [sq_nonneg η]
    have b1 : rungG1 P x qm η (lpOf P x ξ u) (ttOf P x qm ξ u) ≤ 1 / (4 * x ^ 2 * P) / ((ξ - x) * u) := by
      rw [g1]
      refine (div_le_div_of_nonneg_left (by positivity) hD hle).trans (o1.symm.le.trans ?_)
      rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have e1 : x ^ 2 ≤ ξ ^ 2 := by nlinarith [hξ.1]
      have e2 : (ξ - x) * (ξ - x) ≤ 1 := by nlinarith
      have e3 : x ^ 2 * ((ξ - x) * (ξ - x)) ≤ ξ ^ 2 * 1 := mul_le_mul e1 e2 (by positivity) (by positivity)
      have e4 : 0 < P * u := by positivity
      nlinarith [mul_le_mul_of_nonneg_left e3 e4.le]
    have b2 : rungG2 P x qm η (lpOf P x ξ u) (ttOf P x qm ξ u) ≤ qm / (4 * x ^ 2) / ((ξ - x) * u) := by
      rw [g2]
      refine (div_le_div_of_nonneg_left (by positivity) hD hle).trans (o2.symm.le.trans ?_)
      rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have e1 : x ^ 2 ≤ ξ ^ 2 := by nlinarith [hξ.1]
      have e2 : (1 - u) * ((ξ - x) * u) ≤ 1 := by
        have : (ξ - x) * u ≤ 1 := by nlinarith [hu.2]
        nlinarith [mul_pos hd hu0]
      have e3 : x ^ 2 * ((1 - u) * ((ξ - x) * u)) ≤ ξ ^ 2 * 1 := mul_le_mul e1 e2 (by positivity) (by positivity)
      nlinarith [mul_le_mul_of_nonneg_left e3 hq.le]
    have p1 : 0 ≤ rungG1 P x qm η (lpOf P x ξ u) (ttOf P x qm ξ u) := by rw [g1]; positivity
    have p2 : 0 ≤ rungG2 P x qm η (lpOf P x ξ u) (ttOf P x qm ξ u) := by rw [g2]; positivity
    unfold rungH
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_real, norm_real, Real.norm_of_nonneg p1, Real.norm_of_nonneg p2]
    calc _ ≤ ‖C1‖ * (1 / (4 * x ^ 2 * P) / ((ξ - x) * u)) + ‖C2‖ * (qm / (4 * x ^ 2) / ((ξ - x) * u)) := by gcongr
      _ = _ := by ring
  · have hm0 : 0 < gluonMinus lp t := by unfold gluonMinus; positivity
    have hm1 : gluonMinus lp t < qm := by
      unfold gluonMinus; rw [div_lt_iff₀ (by positivity)]; linarith
    have hk0 : 0 ≤ realPlus (-(x * P)) qm lp t - x * P := by
      have : 0 ≤ t / (2 * (qm - gluonMinus lp t)) := div_nonneg ht0.le (by linarith)
      unfold realPlus; linarith
    have hk1 : realPlus (-(x * P)) qm lp t - x * P ≤ P := by nlinarith [mul_pos hx hP]
    have hm2 := sub_pos.2 hm1
    have hD : η ^ 2 ≤ (2 * realPlus (-(x * P)) qm lp t * gluonMinus lp t) ^ 2 + η ^ 2 :=
      le_add_of_nonneg_left (sq_nonneg _)
    have hη2 : 0 < η ^ 2 := by positivity
    have p1 : 0 ≤ rungG1 P x qm η lp t := by unfold rungG1; positivity
    have p2 : 0 ≤ rungG2 P x qm η lp t := by unfold rungG2; positivity
    have b1 : rungG1 P x qm η lp t ≤ qm * P * qm / η ^ 2 := by
      unfold rungG1
      exact div_le_div₀ (by positivity) (by gcongr) hη2 hD
    have b2 : rungG2 P x qm η lp t ≤ P ^ 2 * qm * qm ^ 2 / η ^ 2 := by
      unfold rungG2
      exact div_le_div₀ (by positivity) (by gcongr; linarith) hη2 hD
    unfold rungH
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_real, norm_real, Real.norm_of_nonneg p1, Real.norm_of_nonneg p2]
    gcongr
  · have hξ0 := hx.trans hξ.1
    have hu0 := hu.1
    have hne : (2 * (ξ * P) * (qm * u)) ^ 2 + (0 : ℝ) ^ 2 ≠ 0 := by positivity
    have hc : ContinuousAt (fun η : ℝ => rungH C1 C2 P x qm η (lpOf P x ξ u) (ttOf P x qm ξ u)) 0 := by
      unfold rungH
      simp only [fun η => (rungG_at hP hq η hξ.1 hu.1 hu.2).1, fun η => (rungG_at hP hq η hξ.1 hu.1 hu.2).2]
      have h1 : ∀ a b : ℝ, b + (0 : ℝ) ^ 2 ≠ 0 → ContinuousAt (fun η : ℝ => a / (b + η ^ 2)) 0 := fun a b hb =>
        continuousAt_const.div (continuous_const.add (continuous_pow 2)).continuousAt hb
      exact (continuousAt_const.mul (continuous_ofReal.continuousAt.comp (h1 _ _ hne))).add
        (continuousAt_const.mul (continuous_ofReal.continuousAt.comp (h1 _ _ hne)))
    exact hc.tendsto.mono_left nhdsWithin_le_nhds

end DISFact.RegionReal
