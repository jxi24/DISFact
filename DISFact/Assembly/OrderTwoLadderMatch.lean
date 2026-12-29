import DISFact.Assembly.OrderTwoLadderDisPoint
import DISFact.Assembly.OrderTwoLadderFubini
import DISFact.Assembly.OrderTwoLadderAmp

/-!
# [P4.h11.c3.f] Both ladder integrands in the form of [P4.h11.c3.g.d4]

The PDF integrand is the kernel `ladKer` with weights built from the target amplitude; the DIS integrand is the
Born weight times the same kernel at the leg momentum `(s l⁺ + X, a p⁻, a p_T)` and `v = a p_T − s l_T`.
-/

open MeasureTheory Complex

namespace DISFact

namespace OrderTwo

open CutGraph _root_.DISFact.GE CtGraphs

variable {nf : ℕ} {f : Fin nf} {anti : Bool}

/-- **[P4.h11.c3.f.d15]** The weight of the ladder kernel for the Dirac matrix `M` and the constant `κ`. -/
noncomputable def ladWt (T : TargetSubgraph nf) (u : Term (pdfLit f anti)) (κ : ℂ) (M : Matrix (Fin 4) (Fin 4) ℂ)
    (p : ℝ) (y : LF.Momentum) : ℂ :=
  ∑ τ ∈ Finset.univ.filter (fun τ : Assign (pdfLit f anti) => tgtSpinOnly τ),
    ladAmp T f anti τ p y * (κ * colorFactorD u τ * M (ladRow f anti τ) (ladCol f anti τ))

/-- **[P4.h11.c3.f.h35]** The weights have the support and the decay of the target amplitude (H3). -/
theorem ladderAmp_ladWt {T : TargetSubgraph nf} (hT : T.CollinearScaling) {X : ℝ} (hX : 0 < X)
    (u : Term (pdfLit f anti)) (κ : ℂ) (M : Matrix (Fin 4) (Fin 4) ℂ) :
    LadderAmp hT.topPower X T.Pplus (ladWt T u κ M) :=
  LadderAmp.sum _ hT.three_lt_topPower _ fun _ _ => ladderAmp_of_H3 hT hX _ _ _ _

/-- **[P4.h11.c3.f.d16]** The Dirac matrix of the constant term of `ladNum`. -/
noncomputable def ladM0 (X : ℝ) : Matrix (Fin 4) (Fin 4) ℂ := (2 * X ^ 2 : ℂ) • DiracModel4.γ (cvec ⟨1, 0, 0⟩)

/-- **[P4.h11.c3.f.d17]** The Dirac matrix of the quadratic term of `ladNum`. -/
noncomputable def ladM2 : Matrix (Fin 4) (Fin 4) ℂ := DiracModel4.γ (cvec ⟨0, 1, 0⟩)

/-- **[P4.h11.c3.f.d18]** The Dirac matrices of the linear term of `ladNum`. -/
noncomputable def ladM1 (X : ℝ) (j : Fin 2) : Matrix (Fin 4) (Fin 4) ℂ :=
  (2 * X : ℂ) • DiracModel4.γ (cvec ⟨0, 0, EuclideanSpace.single j 1⟩)

/-- **[P4.h11.c3.f.d19]** The ladder kernel with the weights of the target amplitude. -/
noncomputable def ladK (T : TargetSubgraph nf) (u : Term (pdfLit f anti)) (κ : ℂ) (X η : ℝ) (p m : ℝ)
    (kT v : EuclideanSpace ℝ (Fin 2)) (ρ : ℝ) : ℂ :=
  ladKer X η (ladWt T u κ (ladM0 X)) (ladWt T u κ ladM2) (fun j => ladWt T u κ (ladM1 X j)) p m kT v ρ

/-- **[P4.h11.c3.f.h36]** The index sum of the ladder is the kernel. -/
theorem ladK_eq (T : TargetSubgraph nf) (u : Term (pdfLit f anti)) (κ : ℂ) (X η p m : ℝ)
    (kT v : EuclideanSpace ℝ (Fin 2)) (ρ : ℝ) {S : ℝ} (hS : ladVirt X p m kT v ρ = S) :
    ladK T u κ X η p m kT v ρ = (LF.cutFactor (p - X) : ℂ) *
      ∑ τ ∈ Finset.univ.filter (fun τ : Assign (pdfLit f anti) => tgtSpinOnly τ),
        colorFactorD u τ * (ladAmp T f anti τ p (m, kT) *
          (κ * (((S : ℂ) + I * η) * ((S : ℂ) - I * η))⁻¹ * ladNum X v ρ (ladRow f anti τ) (ladCol f anti τ))) := by
  have hN : ∀ r c, ladNum X v ρ r c = ladM0 X r c + ((‖v‖ ^ 2 + ρ ^ 2 : ℝ) : ℂ) * ladM2 r c +
      (((v 0 : ℝ) : ℂ) * ladM1 X 0 r c + ((v 1 : ℝ) : ℂ) * ladM1 X 1 r c) := by
    intro r c
    simp only [ladNum, ladM0, ladM2, ladM1, Fin.sum_univ_two, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  unfold ladK ladKer
  rw [hS]
  refine congrArg _ ?_
  simp only [ladWt, Fin.sum_univ_two, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [hN, div_eq_mul_inv]
  ring

/-- **[P4.h11.c3.f.d20]** The constant of the PDF ladder at `d = 4 - 2ε`. -/
noncomputable def ladConst (ε : ℂ) : ℂ :=
  ((2 * Real.pi : ℂ) ^ (4 * 2))⁻¹ * (2 * Real.pi : ℂ) ^ (2 * ε) *
    (1 / ((Nat.factorial 5 : ℂ) * (Nat.factorial 12 : ℂ))) * (-1 * (8 * Real.pi ^ 2 * (2 - (4 - 2 * ε))))

/-- **[P4.h11.c3.f.h37] The PDF integrand is the ladder kernel**, integrated over `k⁻`. -/
theorem pdfInt_eq_ladK (K : Kin nf) {ξ : ℝ} (hK : K.pdf = some (ladderParton f anti, ξ)) (X : ℝ)
    {R : MomentumRouting (pdfLit f anti)} {w s : Fin (pdfLit f anti).g.loops} {a b : ℤ}
    (h : PdfRoute R w s a b) {c : Fin (pdfLit f anti).g.loops → ℤ} (hc : c w = 1 ∨ c w = -1)
    (hcs : c s = -(a * b) * c w) (η : ℝ) {ε : ℂ} (hε : ε ≠ 0) (P : LF.Momentum)
    (v : EuclideanSpace ℝ (Fin 2)) (ρ : ℝ) :
    pdfInt K X R w a b c η ε P v ρ =
      ∫ m : ℝ, ladK K.T (Term.base K R) (ladConst ε) X η P.1 (m + pdfGluonMinus X P v ρ) P.2 v ρ := by
  have hd : (4 - 2 * ε : ℂ) ≠ 4 := fun e => hε (by linear_combination (-1 / 2 : ℂ) * e)
  have hL : ((2 * Real.pi : ℂ) ^ (4 * (pdfLit f anti).g.loops))⁻¹ = ((2 * Real.pi : ℂ) ^ (4 * 2))⁻¹ := by
    rw [show (pdfLit f anti).g.loops = 2 from ladderRep_loops (f := f) (anti := anti)]
  unfold pdfInt
  rw [← integral_const_mul, hL]
  refine integral_congr_ae (Filter.Eventually.of_forall fun m => ?_)
  dsimp only
  rw [pdf_point K hK X h hc hcs P v ρ m η hd, ladK_eq (S := 2 * X * m - ‖v‖ ^ 2 - ρ ^ 2) (hS := by
    simp only [ladVirt, Prod.mk.eta, add_sub_cancel_right])]
  simp only [Finset.mul_sum, ladCoef, ladConst]
  refine Finset.sum_congr rfl fun τ _ => ?_
  ring

/-- **[P4.h11.c3.f.h38] The DIS integrand is the Born weight times the ladder kernel.** -/
theorem topInt_eq_ladK (K : Kin nf) (hK : K.pdf = none) (hx : 0 < K.x) (hP : 0 < K.T.Pplus) (hQ : K.Q ≠ 0)
    {R : MomentumRouting (ladderRep f anti)} {k j : Fin (ladderRep f anti).g.loops} (h : LadderRoute R k j)
    (u : Term (pdfLit f anti)) (η : ℝ) {ε : ℂ} (hε : ε ≠ 0) (hε1 : ε ≠ 1) (p : LF.Momentum) (lp : ℝ)
    (v : EuclideanSpace ℝ (Fin 2)) (ρ : ℝ) :
    topInt K R k j η ε p lp v ρ =
      ((K.i.weight K.x : ℂ) * ((K.charge f : ℂ) ^ 2 * (if K.i = .F1 then 1 / 2 else 1))) *
        ladK K.T u (ladConst ε) (K.x * K.T.Pplus) η (R.loopCoeff (8 : Fin 12) j * lp + K.x * K.T.Pplus)
          (R.loopCoeff (0 : Fin 12) k * p.1) ((R.loopCoeff (0 : Fin 12) k : ℝ) • p.2)
          ((R.loopCoeff (0 : Fin 12) k : ℝ) • p.2 - (R.loopCoeff (8 : Fin 12) j : ℝ) • v) ρ := by
  have hd : (4 - 2 * ε : ℂ) ≠ 4 := fun e => hε (by linear_combination (-1 / 2 : ℂ) * e)
  have hd2 : (4 - 2 * ε : ℂ) ≠ 2 := fun e => hε1 (by linear_combination (-1 / 2 : ℂ) * e)
  have hL : ((2 * Real.pi : ℂ) ^ (4 * (ladderRep f anti).g.loops))⁻¹ = ((2 * Real.pi : ℂ) ^ (4 * 2))⁻¹ := by
    rw [ladderRep_loops]
  set X := K.x * K.T.Pplus with hX
  set qm := K.Q ^ 2 / (2 * K.x * K.T.Pplus) with hqm
  have hqm0 : 0 < qm := by positivity
  have hxN : xNachtmann 0 K.x K.Q = K.x := by
    simp only [xNachtmann, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_div, add_zero,
      Real.sqrt_one]
    ring
  have hq : (factorKin K).q = ⟨-X, qm, 0⟩ := by
    simp only [Kin.q, Bool.or_true, ↓reduceIte, photonMom, hxN]
    refine lc_ext' ?_ ?_ rfl
    · simp only [hX]; try ring
    · simp only [hqm]
  have hpP : (factorKin K).projectorP = ⟨K.T.Pplus, 0, 0⟩ := by
    simp [Kin.projectorP]
  have hB := bornHardMatrix_cut_weight K.T.Pplus K.x K.Q K.i (4 - 2 * ε) (K.charge f) hP.ne' hx.ne' hQ hd2
  dsimp only at hB
  rw [← hqm, ← hX] at hB
  have hV : ladVirt X (R.loopCoeff (8 : Fin 12) j * lp + X) (R.loopCoeff (0 : Fin 12) k * p.1)
      ((R.loopCoeff (0 : Fin 12) k : ℝ) • p.2) (disPerp R k j p v) ρ =
        2 * X * disMinus R k j X ρ p lp v - ‖disPerp R k j p v‖ ^ 2 - ρ ^ 2 := rfl
  have hpt := dis_point K hK h hq u ρ p lp v η hd
  unfold topInt
  rw [hL, hq]
  dsimp only
  rw [if_pos hqm0, abs_of_pos hqm0, mul_one]
  refine (congrArg (fun z => _ * ((Real.pi / qm : ℝ) : ℂ) * z) hpt |> fun e => (mul_assoc _ _ _).symm.trans e).trans ?_
  rw [hpP, hq]
  rw [show ((R.loopCoeff (0 : Fin 12) k : ℝ) • p.2 - (R.loopCoeff (8 : Fin 12) j : ℝ) • v) = disPerp R k j p v from
    rfl, ladK_eq _ _ _ _ _ _ _ _ _ _ hV, add_sub_cancel_right, ← hB]
  have hm : disMinus R k j X ρ p lp v + pdfGluonMinus X (disLeg R k j X p lp) (disPerp R k j p v) ρ =
      R.loopCoeff (0 : Fin 12) k * p.1 := by simp only [disMinus, sub_add_cancel]
  rw [hm]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  simp only [disLeg, ladConst, Matrix.smul_apply, smul_eq_mul, smul_add, smul_comm ((K.charge f : ℂ) ^ 2),
    Complex.ofReal_div]
  ring

end OrderTwo

end DISFact
