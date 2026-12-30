import DISFact.Assembly.NonVacuityVertexVirtPre
import DISFact.Assembly.HardKernelRegionRealTrace

/-!
# [P5.V.1.X7] The pre-integrand of the exact real vertex cut

The chain `γ^μ K̸ γ^α c̸ γ_μ r̸ γ_α` with an off-shell quark `k`: `r = k - l` uncut on the left, `c = r + q` on the cut, and
`K = k + q` uncut on the right. It is the chain of the virtual cut, so the numerators [P5.V.1.X5.d1], [P5.V.1.X5.d2] are reused.
-/

namespace DISFact.NonVac

open Complex Filter Set Topology MeasureTheory Chain _root_.DISFact.GE _root_.DISFact.CtGraphs _root_.DISFact.RegionReal
  _root_.DISFact.HardKernelReal _root_.DISFact.OrderTwo _root_.DISFact.PartonicEval

variable {nf : ℕ} {f : Fin nf}

/-- **[P5.V.1.X7.d1]** The product of the two Feynman denominators at `i0 = η`: `r²` left and `K²` right of the cut. -/
noncomputable def realDen (rr kk η : ℝ) : ℂ :=
  Model.SM.feynmanDenom true (rr : ℂ) η * Model.SM.feynmanDenom false (kk : ℂ) η

set_option maxHeartbeats 3200000 in
/-- **[P5.V.1.X7.1a] The two traces of the exact real vertex cut.** The lines `r`, `c` carry `σ l̸_T` in the extra dimensions,
the line `K` none; `rs = r·c` in `d` dimensions. -/
theorem trace_real_exact (t : Term (outerLeftG f)) (hins : ∀ h, t.ins h = 1) (hres : ∀ h, t.res h = none)
    (H : HardSplit (outerLeftG f)) (hx : H.extra = true) (η : ℝ) {ε : ℂ} (hε : ε ≠ 0) {r s K P : LC} {σ : ℂ}
    {rr kk rs : ℝ} (hσ : σ * σ = 1) (m6 : t.propMom (6 : Fin 12) H.loops = r) (m2 : t.propMom (2 : Fin 12) H.loops = s)
    (m9 : t.propMom (9 : Fin 12) H.loops = K) (c6 : ltCoeff t H.dir (6 : Fin 12) = σ)
    (c2 : ltCoeff t H.dir (2 : Fin 12) = σ) (c9 : ltCoeff t H.dir (9 : Fin 12) = 0)
    (hr : rr = LC.dot r r + H.lsq) (hk : kk = LC.dot K K) (hrs : rs = LC.dot r s + H.lsq)
    (hP : t.kin.projectorP = P) :
    Matrix.trace (hardMat t H η (4 - 2 * ε) [0, 6, 2, 9, 4] .metric * ((1 / 2 : ℂ) • DiracModel4.γ (cvec ⟨1, 0, 0⟩))) =
      -((4 * Real.pi) ^ 2 * (t.kin.charge f : ℂ) ^ 2 / realDen rr kk η) * (8 * (1 - ε) * virtN1 ε rs K r s) ∧
    Matrix.trace (hardMat t H η (4 - 2 * ε) [0, 6, 2, 9, 4] .momenta * ((1 / 2 : ℂ) • DiracModel4.γ (cvec ⟨1, 0, 0⟩))) =
      -((4 * Real.pi) ^ 2 * (t.kin.charge f : ℂ) ^ 2 / realDen rr kk η) * (8 * virtN2 ε rs P K r s) := by
  have hd : (4 - 2 * ε : ℂ) ≠ 4 := by
    intro hh; apply hε; linear_combination (-1 / 2 : ℂ) * hh
  have hn : ∀ A : LC, LC.dot A ⟨1, 0, 0⟩ = A.minus := fun A => by simp [LC.dot]
  have s6 : sqD t H (6 : Fin 12) = rr := by
    unfold sqD; rw [m6, c6, sq, hσ, hr]; push_cast; ring
  have s9 : sqD t H (9 : Fin 12) = kk := by
    unfold sqD; rw [m9, c9, hk]; ring
  have L1 := line_prop t hins hres H η (ho := (6 : Fin 12)) rfl rfl
  have L2 := line_cut t hins hres H η (ho := (2 : Fin 12)) rfl rfl rfl
  have L3 := line_prop t hins hres H η (ho := (9 : Fin 12)) rfl rfl
  rw [m6, c6] at L1
  rw [m2, c2] at L2
  rw [m9, c9] at L3
  have V1 := fun pm => vertex_qqg t H pm (ho := (6 : Fin 12)) (hg := (8 : Fin 12)) (r := (8 : Fin 12)) (f := f) (-1) rfl
    (by simp (config := {decide := true}) [findField, hList, List.finRange_succ]) rfl (by simp)
  have V2 := fun pm => vertex_current t H pm [((8 : Fin 12), (-1, .label, .label))] (ho := (2 : Fin 12)) (f := f) rfl
  have V3 := fun pm => vertex_qqg t H pm (ho := (9 : Fin 12)) (hg := (11 : Fin 12)) (r := (8 : Fin 12)) (f := f) (-1) rfl
    (by simp (config := {decide := true}) [findField, hList, List.finRange_succ]) rfl (by simp)
  have V4 := fun pm => vertex_current t H pm [((8 : Fin 12), (-1, .label, .label))] (ho := (4 : Fin 12)) (f := f) rfl
  have hf := line_factor (4 * Real.pi) (t.kin.charge f) (4 * Real.pi) (t.kin.charge f) rr kk η
  have p6 : propFac t H η (6 : Fin 12) = Chain.sideConj true I / Model.SM.feynmanDenom true (rr : ℂ) η := by
    unfold propFac; rw [s6]; rfl
  have p9 : propFac t H η (9 : Fin 12) = Chain.sideConj false I / Model.SM.feynmanDenom false (kk : ℂ) η := by
    unfold propFac; rw [s9]; rfl
  have hC : -(((4 * Real.pi * t.kin.charge f * (4 * Real.pi) * t.kin.charge f : ℝ) : ℂ) /
      (Model.SM.feynmanDenom true (rr : ℂ) η * Model.SM.feynmanDenom false (kk : ℂ) η)) =
      -((4 * Real.pi) ^ 2 * (t.kin.charge f : ℂ) ^ 2 / realDen rr kk η) := by
    unfold realDen; push_cast; ring
  constructor
  · have h := chain5_mat t H hx η (4 - 2 * ε) .metric (8 : Fin 12) (-1) (h0 := (0 : Fin 12)) L1 L2 L3 (V1 _) (V2 _) (V3 _) (V4 _)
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
    have h' : hardMat t H η (4 - 2 * ε) [0, 6, 2, 9, 4] .metric =
        (-((4 * Real.pi) ^ 2 * (t.kin.charge f : ℂ) ^ 2 / realDen rr kk η)) •
          crossMat (4 - 2 * ε) H.lsq (cvec K) (cvec s) (cvec r) := by
      refine h.trans ?_
      rw [p6, p9]
      refine congrArg₂ (· • ·) (Eq.trans (by push_cast; rfl) (hf.trans hC)) ?_
      simp only [hσ, smul_zero, zero_smul, zero_mul, add_zero, one_smul, crossMat]
    rw [h', smul_mul_assoc, Matrix.trace_smul, trace_virt_metric, smul_eq_mul]
    simp only [g_cvec, hn, virtN1]
    rw [hrs]
    push_cast
    ring
  · have h := chain5_mat t H hx η (4 - 2 * ε) .momenta (8 : Fin 12) (-1) (h0 := (0 : Fin 12)) L1 L2 L3 (V1 _) (V2 _) (V3 _) (V4 _)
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
    have h' : hardMat t H η (4 - 2 * ε) [0, 6, 2, 9, 4] .momenta =
        (-((4 * Real.pi) ^ 2 * (t.kin.charge f : ℂ) ^ 2 / realDen rr kk η)) •
          crossMatP (4 - 2 * ε) H.lsq (cvec P) (cvec K) (cvec s) (cvec r) := by
      refine h.trans ?_
      rw [p6, p9]
      refine congrArg₂ (· • ·) (Eq.trans (by push_cast; rfl) (hf.trans hC)) ?_
      simp only [hσ, smul_zero, zero_smul, zero_mul, add_zero, one_smul, crossMatP]
    rw [h', smul_mul_assoc, Matrix.trace_smul, trace_virt_momenta, smul_eq_mul]
    simp only [g_cvec, hn, virtN2]
    rw [hrs]
    push_cast
    ring

/-! ### The pre-integrand -/

/-- **[P5.V.1.X7.2a]** The target legs of the exact term. -/
theorem leg_exact_real {R : MomentumRouting (outerLeftG f)} {k j : Fin (outerLeftG f).g.loops}
    (h : LoopRoute R (2 : Fin 12) (8 : Fin 12) k j) (K : Kin nf) (l : List (UVSub (outerLeftG f))) (L : FullLoop (outerLeftG f)) :
    (exactT K R l).vertexMom (0 : Fin 12) L = ⟨R.loopCoeff (0 : Fin 12) k * (L k).plus,
        R.loopCoeff (0 : Fin 12) k * (L k).minus, (R.loopCoeff (0 : Fin 12) k : ℝ) • (L k).perp⟩ ∧
      (exactT K R l).vertexMom (1 : Fin 12) L = lcNeg ⟨R.loopCoeff (0 : Fin 12) k * (L k).plus,
        R.loopCoeff (0 : Fin 12) k * (L k).minus, (R.loopCoeff (0 : Fin 12) k : ℝ) • (L k).perp⟩ := by
  have q1 : R.qCoeff (1 : Fin 12) = 0 := by
    have := (flow_q f R).v0
    have := h.q0
    omega
  have hv : ∀ e, (exactT K R l).vertexMom e L = lineMomentum R K.q e L := fun e => by
    unfold Term.vertexMom
    exact congrArg _ (funext fun i => by simp only [Term.base, MomSub.id_apply])
  constructor
  · rw [hv, lineMomentum_two _ _ _ h.ne h.all, h.pj, h.q0]; simp
  · rw [hv, lineMomentum_two _ _ _ h.ne h.all, h.one, h.one, h.pj, q1]; simp [lcNeg]

set_option maxHeartbeats 1600000 in
/-- **[P5.V.1.X7.2b]** The pre-integrand of the exact real vertex cut in terms of the matrices of the hard line. -/
theorem preIntegrandD_exact_real {R : MomentumRouting (outerLeftG f)} {k j : Fin (outerLeftG f).g.loops}
    (h : LoopRoute R (2 : Fin 12) (8 : Fin 12) k j) (K : Kin nf) (hpdf : K.pdf = none) (hT : GammaTarget K.T f)
    (l : List (UVSub (outerLeftG f))) (H : HardSplit (outerLeftG f)) (η : ℝ) (d : ℂ) :
    preIntegrandD (exactT K R l) H η d = 1 / ((Nat.factorial 5 : ℂ) * (Nat.factorial 12 : ℂ)) *
      (1 / (4 * Real.pi : ℂ)) *
      (Matrix.trace (((-(photonSplit d K.projectorP K.q K.Q K.i).1) • hardMat (exactT K R l) H η d [0, 6, 2, 9, 4] .metric +
        (photonSplit d K.projectorP K.q K.Q K.i).2 • hardMat (exactT K R l) H η d [0, 6, 2, 9, 4] .momenta) *
            ((1 / 2 : ℂ) • D4.γ (cvec ⟨1, 0, 0⟩))) *
        (4 / 3 * K.T.treeQuarkDensity f ⟨R.loopCoeff (0 : Fin 12) k * (H.loops k).plus,
          R.loopCoeff (0 : Fin 12) k * (H.loops k).minus,
          (R.loopCoeff (0 : Fin 12) k : ℝ) • (H.loops k).perp⟩)) := by
  refine preIntegrandD_exact (p := ![7, 4, 10, 6, 1, 9, 3, 0, 11, 5, 2, 8]) (sx := true) (sy := false) (by rfl) (by rfl)
    (exactT K R l) (factorTerm_exactT K R l) hT hpdf rfl (fun _ => rfl) H η d
    (h1 := 6) (h2 := 2) (h3 := 9) ?_ ?_ ?_ ?_ (gluonTermsD_cut _ H η (h := (8 : Fin 12)) rfl (fun _ => rfl))
    (colourSum_real (p := ![7, 4, 10, 6, 1, 9, 3, 0, 11, 5, 2, 8]) (sx := true) (sy := false) f _
      ![0, 2, 1, 1, 2, 2, 1, 0, 0, 2, 1, 0] 2 (by decide) (by decide) rfl rfl rfl rfl rfl (by decide)
      rfl rfl (by decide) (by
      intro c hc h23 h45 h h8 h11
      have e0 := hc 0 (by decide) (by decide)
      have e1 := hc 1 (by decide) (by decide)
      have e2 := hc 2 (by decide) (by decide)
      have e4 := hc 4 (by decide) (by decide)
      have e5 := hc 5 (by decide) (by decide)
      have e6 := hc 6 (by decide) (by decide)
      have e9 := hc 9 (by decide) (by decide)
      simp at e0 e1 e2 e4 e5 e6 e9
      fin_cases h <;> simp at h8 h11 ⊢ <;> grind))
    (leg_exact_real h K l H.loops).1 (leg_exact_real h K l H.loops).2
  · simp (config := {decide := true}) [openChain, Term.base, hList, walkQuark, nextQuark, findField,
      List.finRange_succ, List.find?, List.filter, hpdf]
  · simp (config := {decide := true}) [innerGluonReps, gluonReps, List.finRange_succ]
  · simp (config := {decide := true}) [tgtGluonReps, gluonReps, List.finRange_succ]
  · refine closedFermionLoops_of_uncut (a := false) rfl ?_
    simp (config := {decide := true}) [uncutFermionLoops, walkQuark, nextQuark, findField, hList, List.finRange_succ]

/-- **[P5.V.1.X7.2c]** The algebra of the two photon modes. -/
theorem real_pre_algebra (M₁ M₂ N : Matrix (Fin 4) (Fin 4) ℂ) {c₀ c₁ A B e D ε dn n₁ n₂ : ℂ}
    (T1 : Matrix.trace (M₁ * N) = -(e / D) * (8 * (1 - ε) * n₁))
    (T2 : Matrix.trace (M₂ * N) = -(e / D) * (8 * n₂)) :
    c₀ * c₁ * (Matrix.trace ((-A • M₁ + B • M₂) * N) * (4 / 3 * dn)) =
      c₀ * c₁ * e * 8 * (4 / 3) / D * (A * (1 - ε) * n₁ - B * n₂) * dn := by
  rw [add_mul, Matrix.trace_add, smul_mul_assoc, smul_mul_assoc, Matrix.trace_smul, Matrix.trace_smul, T1, T2]
  simp only [smul_eq_mul]
  ring

set_option maxHeartbeats 1600000 in
/-- **[P5.V.1.X7.2] The pre-integrand of the exact real vertex cut**, representative labelling, at `ε ≠ 0`: `r` on the uncut
line left of the cut, `s` on the cut quark, `K'` on the uncut line right of the cut. -/
theorem real_pre {R : MomentumRouting (outerLeftG f)} {k j : Fin (outerLeftG f).g.loops}
    (h : LoopRoute R (2 : Fin 12) (8 : Fin 12) k j) (K : Kin nf) (hpdf : K.pdf = none) (hT : GammaTarget K.T f)
    (u : List (UVSub (outerLeftG f))) (L : FullLoop (outerLeftG f)) (ρ η : ℝ) {ε : ℂ} (hε : ε ≠ 0)
    {r s K' : LC} (hr : lineMomentum R K.q (6 : Fin 12) L = r)
    (hs : lineMomentum R K.q (2 : Fin 12) L = s) (hK : lineMomentum R K.q (9 : Fin 12) L = K') :
    preIntegrandD (exactT K R u) ⟨Pi.single j 1, L, -ρ ^ 2, true⟩ η (4 - 2 * ε) =
      virtC (K.charge f) / realDen (LC.dot r r - ρ ^ 2) (LC.dot K' K') η * virtNum K ε (LC.dot r s - ρ ^ 2) K' r s *
        K.T.treeQuarkDensity f ⟨R.loopCoeff (0 : Fin 12) k * (L k).plus, R.loopCoeff (0 : Fin 12) k * (L k).minus,
          (R.loopCoeff (0 : Fin 12) k : ℝ) • (L k).perp⟩ := by
  obtain ⟨⟨-, a6, -⟩, ⟨-, a2, -⟩, ⟨-, a9, -⟩⟩ := lines_outerLeft h
  set H : HardSplit (outerLeftG f) := ⟨Pi.single j 1, L, -ρ ^ 2, true⟩ with hH
  have hprop : ∀ e, (exactT K R u).propMom e H.loops = lineMomentum R K.q e L := fun e => by
    unfold Term.propMom
    exact congrArg _ (funext fun i => by simp only [Term.base, MomSub.id_apply]; rfl)
  have hlc : ∀ e, ltCoeff (exactT K R u) (Pi.single j 1) e = (R.loopCoeff e j : ℂ) := fun e => by
    rw [ltCoeff_eq_sum _ _ _ rfl, Fintype.sum_eq_add k j h.ne (fun i hi => ((h.all i).elim hi.1 hi.2).elim)]
    simp [h.ne, Term.base]
  have hσ : (R.loopCoeff (6 : Fin 12) j : ℂ) * (R.loopCoeff (6 : Fin 12) j : ℂ) = 1 := by
    rw [a6]
    rcases h.gj with e | e <;> rw [e] <;> norm_num
  obtain ⟨T1, T2⟩ := trace_real_exact (exactT K R u) (fun _ => rfl) (fun _ => rfl) H rfl η hε
    (rr := LC.dot r r - ρ ^ 2) (kk := LC.dot K' K') (rs := LC.dot r s - ρ ^ 2) hσ
    ((hprop 6).trans hr) ((hprop 2).trans hs) ((hprop 9).trans hK) (hlc 6) ((hlc 2).trans (by rw [a2, a6]))
    ((hlc 9).trans (by rw [a9]; simp)) (by rw [hH]; ring) rfl (by rw [hH]; ring) (P := K.projectorP) rfl
  refine (preIntegrandD_exact_real h K hpdf hT u H η (4 - 2 * ε)).trans ?_
  refine (real_pre_algebra _ _ _ T1 T2).trans ?_
  unfold virtC virtNum
  rfl

end DISFact.NonVac
