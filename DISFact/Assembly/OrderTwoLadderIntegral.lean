import DISFact.Assembly.OrderTwoLadderMatch

/-!
# [P4.h11.c3] The two ladder integrals agree up to the Born weight

The DIS integral `topValue` and the PDF integral `pdfValue` at `Re ε < 0`, from the pointwise form
[P4.h11.c3.f.h37], [P4.h11.c3.f.h38] and the exchange of the integrations [P4.h11.c3.g].
-/

open MeasureTheory Complex DISFact.DR

namespace DISFact

namespace OrderTwo

open CutGraph _root_.DISFact.GE CtGraphs

variable {nf : ℕ} {f : Fin nf} {anti : Bool}

/-- **[P4.h11.c3.f.h39]** The weights are linear in the constant. -/
theorem ladWt_mul (T : TargetSubgraph nf) (u : Term (pdfLit f anti)) (C κ : ℂ) (M : Matrix (Fin 4) (Fin 4) ℂ)
    (p : ℝ) (y : LF.Momentum) : ladWt T u (C * κ) M p y = C * ladWt T u κ M p y := by
  simp only [ladWt, Finset.mul_sum]
  exact Finset.sum_congr rfl fun τ _ => by ring

/-- **[P4.h11.c3.f.h40]** The kernel is linear in the constant. -/
theorem ladK_mul (T : TargetSubgraph nf) (u : Term (pdfLit f anti)) (C κ : ℂ) (X η p m : ℝ)
    (kT v : EuclideanSpace ℝ (Fin 2)) (ρ : ℝ) :
    ladK T u (C * κ) X η p m kT v ρ = C * ladK T u κ X η p m kT v ρ := by
  simp only [ladK, ladKer, ladWt_mul, Fin.sum_univ_two, div_eq_mul_inv]
  ring

/-- **[P4.h11.c3.f.h41]** The transverse integral of the kernel is linear in the constant. -/
theorem splitDR_ladK_mul (T : TargetSubgraph nf) (u : Term (pdfLit f anti)) (C κ : ℂ) {X η : ℝ} (hX : 0 < X)
    (hη : 0 < η) {ε : ℂ} (hε : ε ≠ 0) (hε1 : ‖ε‖ < 1) (p : ℝ) (y : LF.Momentum) :
    splitDR 2 (fun v ρ => ladK T u (C * κ) X η p y.1 y.2 (y.2 - v) ρ) (2 - 2 * ε) =
      C * splitDR 2 (fun v ρ => ladK T u κ X η p y.1 y.2 (y.2 - v) ρ) (2 - 2 * ε) := by
  unfold ladK
  rw [splitDR_ladKer hX hη hε hε1, splitDR_ladKer hX hη hε hε1]
  simp only [ladPhi, ladA0, ladA1, ladA2, ladWt_mul, Fin.sum_univ_two]
  ring

/-- **[P4.h11.c3.f.h42] The two integrals of the ladder agree up to the Born weight** at `Re ε < 0`. -/
theorem topValue_eq_pdfValue (K K' : Kin nf) (hK : K.pdf = none) {ξ : ℝ}
    (hK' : K'.pdf = some (ladderParton f anti, ξ)) (hTT : K'.T = K.T) (hT : K.T.CollinearScaling) (hx : 0 < K.x)
    (hQ : K.Q ≠ 0) {R : MomentumRouting (ladderRep f anti)} {k j : Fin (ladderRep f anti).g.loops}
    (h : LadderRoute R k j) {R₂ : MomentumRouting (pdfLit f anti)} {w s : Fin (pdfLit f anti).g.loops} {a b : ℤ}
    (h₂ : PdfRoute R₂ w s a b) {c : Fin (pdfLit f anti).g.loops → ℤ} (hc : c w = 1 ∨ c w = -1)
    (hcs : c s = -(a * b) * c w) {η : ℝ} (hη : 0 < η) {ε : ℂ} (hre : ε.re < 0) (hε1 : ‖ε‖ < 1)
    (hεσ : ‖ε‖ < hT.topPower - 3) :
    topValue K R k j η ε = ((K.i.weight K.x : ℂ) * ((K.charge f : ℂ) ^ 2 * (if K.i = .F1 then 1 / 2 else 1))) *
      pdfValue radialDimReg K' (K.x * K.T.Pplus) R₂ w a b c η ε := by
  have hP := K.T.Pplus_pos
  have hX : 0 < K.x * K.T.Pplus := mul_pos hx hP
  have hε : ε ≠ 0 := by rintro rfl; simp at hre
  have hε2 : ε ≠ 1 := by rintro rfl; simp at hε1
  set X := K.x * K.T.Pplus with hXd
  set C : ℂ := (K.i.weight K.x : ℂ) * ((K.charge f : ℂ) ^ 2 * (if K.i = .F1 then 1 / 2 else 1)) with hC
  set u : Term (pdfLit f anti) := Term.base K' R₂
  have hD : ∀ F : DRIntegrand 2, splitDR 2 (fun v ρ => F ((R.loopCoeff (8 : Fin 12) j : ℝ) • v) ρ) =
      splitDR 2 F := by
    intro F
    rcases h.gj with z | z <;> rw [z]
    · simp only [Int.cast_one, one_smul]
    · simp only [Int.cast_neg, Int.cast_one, neg_smul, one_smul]
      exact DR.splitDR_reflect F
  have hL : ∀ F : ℝ → ℂ, ∫ lp, F (R.loopCoeff (8 : Fin 12) j * lp) = ∫ lp, F lp := by
    intro F
    rcases h.gj with z | z <;> rw [z]
    · simp only [Int.cast_one, one_mul]
    · simp only [Int.cast_neg, Int.cast_one, neg_mul, one_mul]
      exact integral_neg_eq_self F volume
  have hPi : ∀ F : LF.Momentum → ℂ, ∫ p, F ((R.loopCoeff (0 : Fin 12) k : ℝ) • p) = ∫ p, F p := by
    intro F
    rcases h.pk with z | z <;> rw [z]
    · simp only [Int.cast_one, one_smul]
    · simp only [Int.cast_neg, Int.cast_one, neg_smul, one_smul]
      have hm : MeasurePreserving (fun p : LF.Momentum => -p) volume volume :=
        (Measure.measurePreserving_neg (volume : Measure ℝ)).prod
          (Measure.measurePreserving_neg (volume : Measure (EuclideanSpace ℝ (Fin 2))))
      exact hm.integral_comp (MeasurableEquiv.neg LF.Momentum).measurableEmbedding F
  have hin : ∀ p : LF.Momentum, ∀ lp : ℝ, radialDimReg.integral (FR.transverseDim ε) 2
      (fun v ρ => topInt K R k j η ε p lp v ρ) =
        (fun q : LF.Momentum => fun l : ℝ => C * splitDR 2 (fun v ρ => ladK K.T u (ladConst ε) X η (l + X) q.1 q.2
          (q.2 - v) ρ) (2 - 2 * ε)) ((R.loopCoeff (0 : Fin 12) k : ℝ) • p) (R.loopCoeff (8 : Fin 12) j * lp) := by
    intro p lp
    dsimp only
    rw [← splitDR_ladK_mul K.T u C (ladConst ε) hX hη hε hε1, ← hD]
    refine congrArg (fun F : DRIntegrand 2 => splitDR 2 F (2 - 2 * ε)) (funext fun v => funext fun ρ => ?_)
    rw [topInt_eq_ladK K hK hx hP hQ h u η hε hε2, ladK_mul]
    rfl
  have e1 : topValue K R k j η ε = C * ∫ q : LF.Momentum, ∫ l : ℝ,
      splitDR 2 (fun v ρ => ladK K.T u (ladConst ε) X η (l + X) q.1 q.2 (q.2 - v) ρ) (2 - 2 * ε) := by
    unfold topValue
    simp only [hin]
    rw [hPi fun q => ∫ lp : ℝ, (fun q : LF.Momentum => fun l : ℝ => C * splitDR 2 (fun v ρ =>
      ladK K.T u (ladConst ε) X η (l + X) q.1 q.2 (q.2 - v) ρ) (2 - 2 * ε)) q (R.loopCoeff (8 : Fin 12) j * lp),
      ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
    dsimp only
    rw [hL fun l => C * splitDR 2 (fun v ρ => ladK K.T u (ladConst ε) X η (l + X) q.1 q.2 (q.2 - v) ρ)
      (2 - 2 * ε), integral_const_mul]
  rw [e1]
  refine congrArg (C * ·) ?_
  refine (integral_ladKer_exchange hX hη (ladderAmp_ladWt hT hX u _ _) (ladderAmp_ladWt hT hX u _ _)
    (fun _ => ladderAmp_ladWt hT hX u _ _) hre hε1 hεσ).trans ?_
  unfold pdfValue
  refine integral_congr_ae (Filter.Eventually.of_forall fun P => ?_)
  refine congrArg (fun F : DRIntegrand 2 => splitDR 2 F (2 - 2 * ε)) (funext fun v => funext fun ρ => ?_)
  rw [pdfInt_eq_ladK K' hK' X h₂ hc hcs η hε P v ρ, hTT]
  rfl

end OrderTwo

end DISFact
