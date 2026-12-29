import DISFact.Assembly.NonVacuityLadderExact
import DISFact.Assembly.HardKernelVertexLoop
import DISFact.Assembly.UVCatEarsN1EtaChain

/-!
# [P5.V.1.X5] The pre-integrand of the exact virtual vertex cut

The chain `γ^μ K̸ γ^α s̸ γ_μ r̸ γ_α` with off-shell quark momentum `k`: `r = k - l`, `s = K - l`, `K = k + q` on the cut.
The numerators are bilinear in `(r, s)`; in them `r·s` is the product in `d` dimensions.
-/

namespace DISFact.NonVac

open Complex Filter Set Topology MeasureTheory Chain _root_.DISFact.GE _root_.DISFact.CtGraphs _root_.DISFact.RegionReal
  _root_.DISFact.HardKernelReal _root_.DISFact.OrderTwo _root_.DISFact.PartonicEval

variable {nf : ℕ} {f : Fin nf}

/-- **[P5.V.1.X5.d1]** The numerator of the metric photon mode, `rs = r·s` in `d` dimensions. -/
noncomputable def virtN1 (ε : ℂ) (rs : ℝ) (K r s : LC) : ℂ :=
  ε * ((LC.dot s K * r.minus + rs * K.minus : ℝ) : ℂ) - (2 + ε) * ((LC.dot K r * s.minus : ℝ) : ℂ)

/-- **[P5.V.1.X5.d2]** The numerator of the momenta photon mode with a massive `P`, `rs = r·s` in `d` dimensions. -/
noncomputable def virtN2 (ε : ℂ) (rs : ℝ) (P K r s : LC) : ℂ :=
  (1 - ε) * ((rs * (LC.dot K P * P.minus - LC.dot P P * K.minus / 2) + K.minus * LC.dot P r * LC.dot P s : ℝ) : ℂ) +
    ε * ((LC.dot K P * LC.dot P r * s.minus + LC.dot K r * P.minus * LC.dot P s : ℝ) : ℂ) -
    ((LC.dot K P * LC.dot P s * r.minus + LC.dot K s * P.minus * LC.dot P r : ℝ) : ℂ) -
    (1 + ε) / 2 * ((LC.dot P P * (LC.dot K r * s.minus - LC.dot K s * r.minus) : ℝ) : ℂ)

/-! ### The two traces -/

/-- **[P5.V.1.X5.h1]** The trace of the crossed word with `γ⁻/2`, with the extra-dimensional part `z`. -/
theorem trace_virt_metric (ε z : ℂ) (K r s n : Fin 4 → ℂ) :
    (crossMat (4 - 2 * ε) z K s r * ((1 / 2 : ℂ) • DiracModel4.γ n)).trace =
      8 * (1 - ε) * (ε * (DiracModel4.g s K * DiracModel4.g r n + (DiracModel4.g r s + z) * DiracModel4.g K n) -
        (2 + ε) * (DiracModel4.g K r * DiracModel4.g s n)) := by
  have e : crossMat (4 - 2 * ε) z K s r = crossMat (4 - 2 * ε) 0 K s r +
      (z * ((4 - 2 * ε - 2) * (4 - (4 - 2 * ε)))) • DiracModel4.γ K := by
    simp only [crossMat]; module
  have s1 : DiracModel4.g s r = DiracModel4.g r s := (DiracModelD.rules 4).g_symm s r
  have s2 : DiracModel4.g K s = DiracModel4.g s K := (DiracModelD.rules 4).g_symm K s
  have s3 : DiracModel4.g r K = DiracModel4.g K r := (DiracModelD.rules 4).g_symm r K
  rw [e, add_mul, Matrix.trace_add, smul_mul_assoc, Matrix.trace_smul, trace_half, RegionReal.trace_crossMat,
    s1, s2, s3, smul_eq_mul]
  ring

/-- **[P5.V.1.X5.h2]** The trace of the momenta word with `γ⁻/2`, massive `P`. -/
theorem trace_virt_momenta (ε z : ℂ) (P K r s n : Fin 4 → ℂ) :
    (crossMatP (4 - 2 * ε) z P K s r * ((1 / 2 : ℂ) • DiracModel4.γ n)).trace =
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
  -- the trace of six slashes: move the first one through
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
  unfold crossMatP
  simp only [add_mul, sub_mul, mul_add, mul_sub, smul_mul_assoc, mul_smul_comm, mul_assoc, Matrix.trace_add,
    Matrix.trace_sub, Matrix.trace_smul, tr6, trace4, smul_eq_mul, smul_sub, smul_add]
  simp only [sy s P, sy r P, sy P K, sy s r]
  ring

/-! ### The matrix of the hard line -/

/-- **[P5.V.1.X5.d3]** The product of the three Feynman denominators at `i0 = η`, invariants `l²`, `r²`, `s²` in `d` dimensions. -/
noncomputable def virtDen (ll rr ss η : ℝ) : ℂ :=
  Model.SM.feynmanDenom true (ll : ℂ) η * Model.SM.feynmanDenom true (rr : ℂ) η * Model.SM.feynmanDenom true (ss : ℂ) η

/-- **[P5.V.1.X5.d4]** The matrix of the hard line of `vertexG`: the metric term of the uncut gluon with its propagator `c`. -/
noncomputable def virtMat (t : Term (vertexG f)) (H : HardSplit (vertexG f)) (η : ℝ) (d c : ℂ) (pm : PhotonMode) :
    Matrix (Fin 4) (Fin 4) ℂ :=
  flatMatD H d (pairHardLineD t H η pm [(0 : Fin 12), 6, 2, 9, 4] [((8 : Fin 12), (c, .label, .label))])

set_option maxHeartbeats 3200000 in
/-- **[P5.V.1.X5.a] The two traces of the exact virtual vertex cut.** The lines `r`, `s` carry `σ l̸_T` in the extra
dimensions, the cut line `K` none. -/
theorem trace_virt_exact (t : Term (vertexG f)) (hins : ∀ h, t.ins h = 1) (hres : ∀ h, t.res h = none)
    (H : HardSplit (vertexG f)) (hx : H.extra = true) (η : ℝ) {ε : ℂ} (hε : ε ≠ 0) {r s K P : LC} {σ : ℂ}
    {ll rr ss rs : ℝ} (hσ : σ * σ = 1) (m6 : t.propMom (6 : Fin 12) H.loops = r) (m2 : t.propMom (2 : Fin 12) H.loops = s)
    (m9 : t.propMom (9 : Fin 12) H.loops = K) (c6 : ltCoeff t H.dir (6 : Fin 12) = σ)
    (c2 : ltCoeff t H.dir (2 : Fin 12) = σ) (c9 : ltCoeff t H.dir (9 : Fin 12) = 0)
    (hr : rr = LC.dot r r + H.lsq) (hs : ss = LC.dot s s + H.lsq) (hrs : rs = LC.dot r s + H.lsq)
    (hP : t.kin.projectorP = P) :
    let C : ℂ := -I * ((4 * Real.pi) ^ 2 * (t.kin.charge f : ℂ) ^ 2) / virtDen ll rr ss η
    let c : ℂ := -I / Model.SM.feynmanDenom true (ll : ℂ) η
    Matrix.trace (virtMat t H η (4 - 2 * ε) c .metric * ((1 / 2 : ℂ) • DiracModel4.γ (cvec ⟨1, 0, 0⟩))) =
      C * (8 * (1 - ε) * virtN1 ε rs K r s) ∧
    Matrix.trace (virtMat t H η (4 - 2 * ε) c .momenta * ((1 / 2 : ℂ) • DiracModel4.γ (cvec ⟨1, 0, 0⟩))) =
      C * (8 * virtN2 ε rs P K r s) := by
  intro C c
  have hd : (4 - 2 * ε : ℂ) ≠ 4 := by
    intro hh; apply hε; linear_combination (-1 / 2 : ℂ) * hh
  have hn : ∀ A : LC, LC.dot A ⟨1, 0, 0⟩ = A.minus := fun A => by simp [LC.dot]
  have s6 : sqD t H (6 : Fin 12) = rr := by
    unfold sqD; rw [m6, c6, sq, hσ, hr]; push_cast; ring
  have s2 : sqD t H (2 : Fin 12) = ss := by
    unfold sqD; rw [m2, c2, sq, hσ, hs]; push_cast; ring
  have L1 := line_prop t hins hres H η (ho := (6 : Fin 12)) rfl rfl
  have L2 := line_prop t hins hres H η (ho := (2 : Fin 12)) rfl rfl
  have L3 := line_cut t hins hres H η (ho := (9 : Fin 12)) rfl rfl rfl
  rw [m6, c6] at L1
  rw [m2, c2] at L2
  rw [m9, c9] at L3
  have V1 := fun pm => vertex_qqg t H pm (ho := (6 : Fin 12)) (hg := (8 : Fin 12)) (r := (8 : Fin 12)) (f := f) c rfl
    (by simp (config := {decide := true}) [findField, hList, List.finRange_succ]) rfl (by simp)
  have V2 := fun pm => vertex_current t H pm [((8 : Fin 12), (c, .label, .label))] (ho := (2 : Fin 12)) (f := f) rfl
  have V3 := fun pm => vertex_qqg t H pm (ho := (9 : Fin 12)) (hg := (11 : Fin 12)) (r := (8 : Fin 12)) (f := f) c rfl
    (by simp (config := {decide := true}) [findField, hList, List.finRange_succ]) rfl (by simp)
  have V4 := fun pm => vertex_current t H pm [((8 : Fin 12), (c, .label, .label))] (ho := (4 : Fin 12)) (f := f) rfl
  have p6 : propFac t H η (6 : Fin 12) = I / Model.SM.feynmanDenom true (rr : ℂ) η := by
    unfold propFac; rw [s6]; rfl
  have p2 : propFac t H η (2 : Fin 12) = I / Model.SM.feynmanDenom true (ss : ℂ) η := by
    unfold propFac; rw [s2]; rfl
  have hC : c * (star (I * (t.kin.charge f : ℂ)) * 1 * (I * ((4 * Real.pi : ℝ) : ℂ)) *
      (I / Model.SM.feynmanDenom true (ss : ℂ) η) * (I * (t.kin.charge f : ℂ)) *
      (I / Model.SM.feynmanDenom true (rr : ℂ) η) * (I * ((4 * Real.pi : ℝ) : ℂ))) = C := by
    simp only [C, c, virtDen]
    generalize Model.SM.feynmanDenom true (ll : ℂ) η = D1
    generalize Model.SM.feynmanDenom true (rr : ℂ) η = D2
    generalize Model.SM.feynmanDenom true (ss : ℂ) η = D3
    have h7 : I ^ 7 = -I := by rw [show 7 = 4 + 3 from rfl, pow_add, I_pow_four, I_pow_three]; ring
    simp only [star_mul', Complex.star_def, conj_I, conj_ofReal, div_eq_mul_inv, mul_inv]
    push_cast
    linear_combination ((4 * Real.pi) ^ 2 * (t.kin.charge f : ℂ) ^ 2 * D1⁻¹ * D2⁻¹ * D3⁻¹) * h7
  constructor
  · have h := chain5_mat t H hx η (4 - 2 * ε) .metric (8 : Fin 12) c (h0 := (0 : Fin 12)) L1 L2 L3 (V1 _) (V2 _) (V3 _) (V4 _)
      (fun i j l => match i, j, l with
        | false, false, false => crossMat (4 - 2 * ε) 0 (cvec K) (cvec s) (cvec r)
        | false, true, true => (H.lsq * ((4 - 2 * ε - 2) * (4 - (4 - 2 * ε))) : ℂ) • DiracModel4.γ (cvec K)
        | _, _, _ => 0) (by
        intro i j l a ha h3 _ _
        obtain ⟨n0, n1, -⟩ := rawMat_crossed H (d := 4 - 2 * ε) (k := a) (m := 12) (n := 8) hd (.inr ⟨rfl, rfl⟩)
          (cvec r) (cvec s) (cvec K) (cvec K)
        cases i
        · cases j <;> cases l
          · exact n0
          · exact rawMat_odd H _ a rfl
          · exact rawMat_odd H _ a rfl
          · exact n1
        · exact absurd rfl (h3 rfl))
    have h' : virtMat t H η (4 - 2 * ε) c .metric =
        C • crossMat (4 - 2 * ε) H.lsq (cvec K) (cvec s) (cvec r) := by
      refine h.trans ?_
      rw [p6, p2]
      refine congrArg₂ (· • ·) hC ?_
      simp only [hσ, smul_zero, zero_smul, zero_mul, add_zero, one_smul, crossMat]
    rw [h', smul_mul_assoc, Matrix.trace_smul, trace_virt_metric, smul_eq_mul]
    simp only [g_cvec, hn, virtN1]
    rw [hrs]
    push_cast
    ring
  · have h := chain5_mat t H hx η (4 - 2 * ε) .momenta (8 : Fin 12) c (h0 := (0 : Fin 12)) L1 L2 L3 (V1 _) (V2 _) (V3 _) (V4 _)
      (fun i j l => match i, j, l with
        | false, false, false => crossMatP (4 - 2 * ε) 0 (cvec P) (cvec K) (cvec s) (cvec r)
        | false, true, true => (H.lsq * (4 - 2 * ε - 2) : ℂ) •
            (DiracModel4.γ (cvec P) * DiracModel4.γ (cvec K) * DiracModel4.γ (cvec P))
        | _, _, _ => 0) (by
        intro i j l a ha h3 _ _
        obtain ⟨-, n0, n1, -⟩ := rawMat_momenta H (d := 4 - 2 * ε) (k := a) hd (cvec P) (cvec K) (cvec s) (cvec r)
        simp only [photonAtom, hP]
        cases i
        · cases j <;> cases l
          · refine n0.trans (congrArg some ?_)
            simp only [crossMatP, zero_mul, zero_smul, add_zero, mul_assoc]
          · exact rawMat_odd H _ a rfl
          · exact rawMat_odd H _ a rfl
          · refine n1.trans (congrArg some ?_)
            simp only [mul_smul_comm, mul_assoc]
        · exact absurd rfl (h3 rfl))
    have h' : virtMat t H η (4 - 2 * ε) c .momenta =
        C • crossMatP (4 - 2 * ε) H.lsq (cvec P) (cvec K) (cvec s) (cvec r) := by
      refine h.trans ?_
      rw [p6, p2]
      refine congrArg₂ (· • ·) hC ?_
      simp only [hσ, smul_zero, zero_smul, zero_mul, add_zero, one_smul, crossMatP]
    rw [h', smul_mul_assoc, Matrix.trace_smul, trace_virt_momenta, smul_eq_mul]
    simp only [g_cvec, hn, virtN2]
    rw [hrs]
    push_cast
    ring

end DISFact.NonVac
