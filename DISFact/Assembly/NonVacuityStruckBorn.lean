import DISFact.Assembly.NonVacuityStruckRegion
import DISFact.Assembly.UVCtCurrentLimit
import DISFact.Assembly.UVVertexSideSum

/-!
# [P5.V.1.S3] The Born values of the witness and the cancellation of the final-state pole

The exact Born handbag at `ε = 0` is the target-leg integral [P5.V.1.S1.d18] of the real cut at virtuality `K = 0`, and its
region term is [P5.V.1.S2.d1] at `K = 0`. So the pole of the real cut is minus the UV pole of the two virtual cuts
(`struck_pole_cancel`).
-/

namespace DISFact.NonVac

open Complex Filter Set Topology MeasureTheory _root_.DISFact.GE _root_.DISFact.CtGraphs _root_.DISFact.RegionReal
  _root_.DISFact.HardKernelReal _root_.DISFact.OrderTwo

/-- **[P5.V.1.S3.a1]** The two Born traces with `γ⁻/2`. -/
theorem trace_born_exact (P l : LC) (hP : P.perp = 0) :
    (DiracModel4.γ (cvec l) * ((1 / 2 : ℂ) • DiracModel4.γ (cvec ⟨1, 0, 0⟩))).trace = 2 * (l.minus : ℂ) ∧
    (DiracModel4.γ (cvec P) * DiracModel4.γ (cvec l) * DiracModel4.γ (cvec P) *
      ((1 / 2 : ℂ) • DiracModel4.γ (cvec ⟨1, 0, 0⟩))).trace = 4 * (P.minus : ℂ) ^ 2 * l.plus := by
  have h1 : ∀ m : LC, (DiracModel4.γ (cvec m) * ((1 / 2 : ℂ) • DiracModel4.γ (cvec ⟨1, 0, 0⟩))).trace = 2 * (m.minus : ℂ) := by
    intro m
    rw [mul_smul_comm, Matrix.trace_smul, trace_two, g_cvec]
    simp [LC.dot]
    ring
  refine ⟨h1 l, ?_⟩
  rw [mul_assoc (DiracModel4.γ (cvec P)), slash_sandwich, sub_mul, smul_mul_assoc, smul_mul_assoc, Matrix.trace_sub,
    Matrix.trace_smul, Matrix.trace_smul, h1, h1, g_cvec, g_cvec]
  simp [LC.dot, hP]
  ring

/-- **[P5.V.1.S3.a2]** The integrand of the exact Born handbag for a target `∝ γ⁻`. -/
theorem ctCurrentVal_gamma {nf : ℕ} (k : Kin nf) (f : Fin nf) (hT : GammaTarget k.T f) (hP : k.projectorP.perp = 0)
    (p : LF.Momentum) : ctCurrentVal k f 4 p = (LF.cutFactor p.1 : ℂ) * (4 * (k.charge f : ℂ) ^ 2 *
      (k.T.treeQuarkDensity f (CtGraphs.legMom k.q p) *
        (struckA k 0 * (LF.onShellMinus p.1 p.2 : ℝ) + struckB k 0 * (p.1 : ℝ)))) := by
  set M := ((k.charge f : ℂ) ^ 2) • handbagMat k 4 (LF.onShell p) with hM
  have hsum : ∑ x : Fin 3 × Fin 4 × Fin 4, handbagAmp k f (CtGraphs.legMom k.q p) (CtGraphs.legMom k.q p) x * M x.2.2 x.2.1 =
      k.T.treeQuarkDensity f (CtGraphs.legMom k.q p) * (M * ((1 / 2 : ℂ) • gammaMinus)).trace := by
    have h : ∀ x : Fin 3 × Fin 4 × Fin 4, handbagAmp k f (CtGraphs.legMom k.q p) (CtGraphs.legMom k.q p) x =
        k.T.treeQuarkDensity f (CtGraphs.legMom k.q p) / 6 * gammaMinus x.2.1 x.2.2 := fun x => by
      unfold handbagAmp; rw [hT, ite_eq_left rfl, mul_one]
    simp only [h, Fintype.sum_prod_type, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    push_cast
    ring
  have hg : gammaMinus = DiracModel4.γ (cvec ⟨1, 0, 0⟩) := gamma_cvec_plus_eq_gammaMinus.symm
  obtain ⟨t1, t2⟩ := trace_born_exact k.projectorP (LF.onShell p) hP
  unfold ctCurrentVal
  rw [← hM, hsum, hM, hg]
  simp only [handbagMat, photonChainMat, struckA, struckB, smul_mul_assoc, add_mul, Matrix.trace_smul, Matrix.trace_add,
    t1, t2, smul_eq_mul]
  simp only [LF.onShell, mul_zero, sub_zero, mul_one]
  ring

variable (th : QCDTheory) (f : Fin th.nf) (ct : CounterTerms th.nf) (i : StructFn)

/-- **[P5.V.1.S3.a3] The exact Born handbag of the witness at `ε = 0`:** the target-leg integral of the real cut at `K = 0`. -/
theorem born_exact_edge (x Q μ : ℝ) :
    let K := disKin th ct (edgeQuarkTarget th.nf f) i x Q μ
    evalD radialDimReg (disExpr th ct (edgeQuarkTarget th.nf f) (handbag f) i x Q μ) 0 =
      handbagConst * (4 * Real.pi * (th.charge f : ℂ) ^ 2) *
        outPsi (edgeDens th.nf f) (-K.q.plus) K.q.minus (struckA K 0) (struckB K 0) 0 := by
  intro K
  rw [(evalD_handbag_eq radialDimReg ct _ f i x Q μ 0).1, mul_assoc]
  congr 1
  unfold outPsi
  have : (volume : Measure LF.Momentum).IsAddRightInvariant := by
    change ((volume : Measure ℝ).prod (volume : Measure (EuclideanSpace ℝ (Fin 2)))).IsAddRightInvariant
    infer_instance
  rw [← integral_add_right_eq_self (fun p => outH (edgeDens th.nf f) (-K.q.plus) K.q.minus (struckA K 0) (struckB K 0) p 0)
    ((-K.q.plus, 0) : LF.Momentum), ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  have hq : K.q.perp = 0 := rfl
  obtain ⟨l1, l2, l3⟩ := legMom_comps K.q hq p
  have hl : CtGraphs.legMom K.q p = ⟨p.1 - K.q.plus, LF.onShellMinus p.1 p.2 - K.q.minus, p.2⟩ := by
    rw [← l1, ← l2]
    exact congrArg (LC.mk _ _) l3
  have h4 : (4 - 2 * 0 : ℂ) = 4 := by ring
  beta_reduce
  rw [h4, ctCurrentVal_gamma K f (gammaTarget_edge th.nf f) rfl p, hl]
  simp only [outH, Prod.fst_add, Prod.snd_add, add_zero, add_sub_cancel_right, zero_add]
  unfold LF.cutFactor LF.onShellMinus edgeDens
  split_ifs with h
  · have hp : (p.1 : ℂ) ≠ 0 := by exact_mod_cast h.ne'
    rw [show K.T = edgeQuarkTarget th.nf f from rfl, show K.charge f = th.charge f from rfl,
      show p.1 + -K.q.plus = p.1 - K.q.plus by ring]
    push_cast
    field_simp
  · simp

/-- **[P5.V.1.S3.a4] The region term of the Born handbag of the witness at `ε = 0`.** -/
theorem born_region_edge {x Q : ℝ} (hx : 0 < x) (hx1 : x < 1) (hQ : 0 < Q) (μ : ℝ) :
    evalD radialDimReg (Finsupp.linearCombination ℂ (approxTerm {0})
      (disExpr th ct (edgeQuarkTarget th.nf f) (handbag f) i x Q μ)) 0 =
      handbagConst * (4 * Real.pi * (th.charge f : ℂ) ^ 2) * (regCoef i x * regPsi th.nf f x Q 0) := by
  obtain ⟨R, hR, -, -⟩ := routing_bornHandbag f
  rw [evalD_target_bornHandbag_explicit radialDimReg ct _ (edgeQuarkTarget_collinearScaling th.nf f) f i μ 0 hx hx1 hQ.ne'
    (by norm_num) hR]
  have e : ∫ kT : EuclideanSpace ℝ (Fin 2), ∫ m : ℝ,
      (edgeQuarkTarget th.nf f).treeQuarkDensity f ⟨x * (edgeQuarkTarget th.nf f).Pplus, m, kT⟩ = regPsi th.nf f x Q 0 := by
    unfold regPsi edgeDens
    rw [show x * (edgeQuarkTarget th.nf f).Pplus = x + x * 0 / Q ^ 2 by
      rw [show (edgeQuarkTarget th.nf f).Pplus = 1 from rfl]; ring]
  have hc : FR.couplingFactor μ 0 (handbag f).g.gPower = 1 := by simp [FR.couplingFactor]
  have hw : (i.weight x : ℂ) * (if i = .F1 then 1 / 2 else 1) = regCoef i x := by
    cases i <;> simp [StructFn.weight, regCoef]
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  rw [hc, ← hw, handbagConst]
  refine (congrArg _ e).trans ?_
  field_simp

/-- **[P5.V.1.S3] The poles cancel:** the residue of the real cut (exact minus region term) at `ε = 0` is the UV residue of
the two virtual cuts, `P̃(0)` times [R.15a.3.p2.v184]. -/
theorem struck_pole_cancel {x Q : ℝ} (hx : 0 < x) (hx1 : x < 1) (hQ : 0 < Q) (μ : ℝ) :
    let K := disKin th ct (edgeQuarkTarget th.nf f) i x Q μ
    struckN (struckC (th.charge f)) 0 *
      (outPsi (edgeDens th.nf f) (-K.q.plus) K.q.minus (struckA K 0) (struckB K 0) 0 - regCoef i x * regPsi th.nf f x Q 0) =
      CatEarsResidue.poleFactor 0 * vtxResidue ct (edgeQuarkTarget th.nf f) true f i x Q μ := by
  intro K
  have hb : bornSub1 ct (edgeQuarkTarget th.nf f) true f i x Q μ 0 = _ :=
    congrArg₂ (· - ·) (born_exact_edge th f ct i x Q μ) (born_region_edge th f ct i hx hx1 hQ μ)
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  have hbeta : betaIntegral 2 1 = 1 / 2 := by
    have h := Gamma_mul_Gamma_eq_betaIntegral (s := 2) (t := 1) (by simp) (by simp)
    have g2 : Gamma 2 = 1 := by simp
    have g3 : Gamma (2 + 1) = 2 := by simpa using Gamma_nat_eq_factorial 2
    rw [Gamma_one, g2, g3] at h
    linear_combination (-1 / 2 : ℂ) * h
  have hCF : FR.CF = 4 / 3 := by norm_num [FR.CF, colorCF]
  have hF : ∀ n : ℕ, ((Nat.factorial n : ℕ) : ℂ) ≠ 0 := fun n => Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  unfold vtxResidue
  rw [hb]
  simp only [struckN, hbeta, struckC, loopNorm, CatEarsResidue.poleFactor, handbagConst, hCF, mul_zero, cpow_zero,
    sub_zero, cpow_one, Gamma_one, add_zero, mul_one, Nat.cast_mul]
  generalize outPsi (edgeDens th.nf f) (-K.q.plus) K.q.minus (struckA K 0) (struckB K 0) 0 = a
  generalize regCoef i x * regPsi th.nf f x Q 0 = b
  have h3 := hF 3
  have h6 := hF 6
  have h5 := hF 5
  have h12 := hF 12
  generalize ((Nat.factorial 3 : ℕ) : ℂ) = n3 at *
  generalize ((Nat.factorial 6 : ℕ) : ℂ) = n6 at *
  generalize ((Nat.factorial 5 : ℕ) : ℂ) = n5 at *
  generalize ((Nat.factorial 12 : ℕ) : ℂ) = n12 at *
  field_simp
  ring

end DISFact.NonVac
