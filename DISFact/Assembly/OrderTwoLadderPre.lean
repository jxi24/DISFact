import DISFact.Assembly.OrderTwoLadderIndex
import DISFact.Assembly.OrderTwoLadderPoint
import DISFact.Assembly.UVCancelVertexLeftFourReg
import DISFact.Assembly.UVCatEarsChange

/-!
# [P4.h11.c3.f] The integrands of the two ladders at a point

Both integrands are the same index sum over the target amplitude and the numerator `ladNum`; the DIS side
has the Born weight as a factor.
-/

namespace DISFact

namespace OrderTwo

open CutGraph _root_.DISFact.GE CtGraphs

variable {nf : ℕ} {f : Fin nf} {anti : Bool}

/-- **[P4.h11.c3.f.d7]** The target amplitude of the ladder at the leg momentum `(p, y)` on both sides, with
the labels of an index assignment of the PDF ladder. -/
noncomputable def ladAmp (T : TargetSubgraph nf) (f : Fin nf) (anti : Bool) (τ : Assign (pdfLit f anti)) (p : ℝ)
    (y : LF.Momentum) : ℂ :=
  T.amp [((pdfLit f anti).g.field (0 : Fin 12), true), ((pdfLit f anti).g.field (1 : Fin 12), false)]
    ![(⟨p, y.1, y.2⟩ : LC), ⟨p, y.1, y.2⟩]
    (Fin.cons (τ (0 : Fin 12)).1 (Fin.cons (τ (1 : Fin 12)).1 finZeroElim))
    (Fin.cons (toColorIdx _ (τ (0 : Fin 12)).2) (Fin.cons (toColorIdx _ (τ (1 : Fin 12)).2) finZeroElim))

/-- **[P4.h11.c3.f.d8]** Row label of the Dirac matrix: the target leg at the end of the flow. -/
def ladRow (f : Fin nf) (anti : Bool) (τ : Assign (pdfLit f anti)) : Fin 4 :=
  spin4 ((pdfLit f anti).g.field ((pdfLit f anti).g.pair (pdfEnds anti).2.2))
    (τ ((pdfLit f anti).g.pair (pdfEnds anti).2.2)).1

/-- **[P4.h11.c3.f.d9]** Column label of the Dirac matrix: the target leg at the start of the flow. -/
def ladCol (f : Fin nf) (anti : Bool) (τ : Assign (pdfLit f anti)) : Fin 4 :=
  spin4 ((pdfLit f anti).g.field (pdfEnds anti).1.1) (τ (pdfEnds anti).1.1).1

/-- **[P4.h11.c3.f.h21]** The target factor of the PDF ladder. -/
theorem targetFactor_pdfLit (t : Term (pdfLit f anti)) (ht : t.blobMap = none) (L : FullLoop (pdfLit f anti))
    (τ : Assign (pdfLit f anti)) {p : ℝ} {y : LF.Momentum} (h0 : t.vertexMom (0 : Fin 12) L = ⟨p, y.1, y.2⟩)
    (h1 : lcNeg (t.vertexMom (1 : Fin 12) L) = ⟨p, y.1, y.2⟩) :
    targetFactor t τ L (0 : Fin 5) = ladAmp t.kin.T f anti τ p y := by
  have he : targetFactorEdges t (0 : Fin 5) = [(0 : Fin 12), (1 : Fin 12)] := by
    cases anti <;> simp (config := {decide := true}) [targetFactorEdges, hList, List.finRange_succ] <;> rfl
  rw [targetFactor_eq_on_of_edges he (by simp)]
  simp only [targetFactorOn, ht, reduceCtorEq, ↓reduceIte]
  unfold ladAmp
  rw [← h0]
  have h1' : lcNeg (t.vertexMom (1 : Fin 12) L) = t.vertexMom (0 : Fin 12) L := h1.trans h0.symm
  cases anti
  all_goals
    congr 1
    · funext j; fin_cases j
      · rfl
      · exact h1'
    · funext j; fin_cases j <;> rfl
    · funext j; fin_cases j <;> rfl

/-- **[P4.h11.c3.f.h22]** The target factor of the DIS ladder at an assignment that comes from the PDF
ladder. -/
theorem targetFactor_ladder (t : Term (ladderLit f anti)) (ht : t.blobMap = none)
    (L : FullLoop (ladderLit f anti)) (τ : Assign (pdfLit f anti)) {p : ℝ} {y : LF.Momentum}
    (h0 : t.vertexMom (0 : Fin 12) L = ⟨p, y.1, y.2⟩)
    (h1 : lcNeg (t.vertexMom (1 : Fin 12) L) = ⟨p, y.1, y.2⟩) :
    targetFactor t (fun h => conv ((pdfLit f anti).g.field h) ((ladderLit f anti).g.field h) (τ h)) L (0 : Fin 5) =
      ladAmp t.kin.T f anti τ p y := by
  have he : targetFactorEdges t (0 : Fin 5) = [(0 : Fin 12), (1 : Fin 12)] := by
    cases anti <;> simp (config := {decide := true}) [targetFactorEdges, hList, List.finRange_succ] <;> rfl
  rw [targetFactor_eq_on_of_edges he (by simp)]
  simp only [targetFactorOn, ht, reduceCtorEq, ↓reduceIte]
  unfold ladAmp
  rw [← h0]
  have h1' : lcNeg (t.vertexMom (1 : Fin 12) L) = t.vertexMom (0 : Fin 12) L := h1.trans h0.symm
  cases anti
  all_goals
    congr 1
    · funext j; fin_cases j
      · rfl
      · exact h1'
    · funext j; fin_cases j <;> rfl
    · funext j; fin_cases j <;> rfl

/-- **[P4.h11.c3.f.h23]** Signed copies of a momentum as slashed vectors. -/
theorem cvec_signed {k k' : LC} (s : Bool) (h : k = if s then lcNeg k' else k') :
    cvec k = (if s then (-1 : ℂ) else 1) • cvec k' := by
  cases s
  · simp [h]
  · rw [h]; simp only [ite_true, cvec_lcNeg_eq, neg_smul, one_smul]

/-- **[P4.h11.c3.f.h24a]** The momenta of the PDF ladder at the point `(P, v, ρ, m)`. -/
theorem pdf_propMom (K : Kin nf) {R : MomentumRouting (pdfLit f anti)} {w s : Fin (pdfLit f anti).g.loops}
    {a b : ℤ} (h : PdfRoute R w s a b) (X : ℝ) (P : LF.Momentum) (v : EuclideanSpace ℝ (Fin 2)) (ρ m : ℝ)
    (e : Fin 12) : (Term.base K R).propMom e (pdfMom w a b X P v ρ m) =
      ⟨(ladderFrame f anti).α e * P.1 + (ladderFrame f anti).β e * (P.1 - X),
        (ladderFrame f anti).α e * (m + pdfGluonMinus X P v ρ) +
          (ladderFrame f anti).β e * pdfGluonMinus X P v ρ,
        ((ladderFrame f anti).α e : ℝ) • P.2 + ((ladderFrame f anti).β e : ℝ) • (P.2 - v)⟩ :=
  (congrArg (lineMomentum R K.q e) (MomSub.id_apply _)).trans (h.lineMom K.q X P v ρ m e)

/-- **[P4.h11.c3.f.h24b]** The momenta of the PDF ladder at the point `(P, v, ρ, m)`. -/
theorem pdf_vertexMom (K : Kin nf) {R : MomentumRouting (pdfLit f anti)} {w s : Fin (pdfLit f anti).g.loops}
    {a b : ℤ} (h : PdfRoute R w s a b) (X : ℝ) (P : LF.Momentum) (v : EuclideanSpace ℝ (Fin 2)) (ρ m : ℝ)
    (e : Fin 12) : (Term.base K R).vertexMom e (pdfMom w a b X P v ρ m) =
      ⟨(ladderFrame f anti).α e * P.1 + (ladderFrame f anti).β e * (P.1 - X),
        (ladderFrame f anti).α e * (m + pdfGluonMinus X P v ρ) +
          (ladderFrame f anti).β e * pdfGluonMinus X P v ρ,
        ((ladderFrame f anti).α e : ℝ) • P.2 + ((ladderFrame f anti).β e : ℝ) • (P.2 - v)⟩ :=
  (congrArg (lineMomentum R K.q e) (MomSub.id_apply _)).trans (h.lineMom K.q X P v ρ m e)

/-- **[P4.h11.c3.f.h24c]** Two sides of the quark line of the PDF ladder at a rung end. -/
theorem pdf_quarkMom (K : Kin nf) {R : MomentumRouting (pdfLit f anti)} {w s : Fin (pdfLit f anti).g.loops}
    {a b : ℤ} (h : PdfRoute R w s a b) (X : ℝ) (P : LF.Momentum) (v : EuclideanSpace ℝ (Fin 2)) (ρ m : ℝ)
    {e : Fin 12} (he : e = (pdfEnds anti).1.2 ∨ e = (pdfEnds anti).2.1) :
    (Term.base K R).propMom e (pdfMom w a b X P v ρ m) = if anti then lcNeg ⟨X, m, v⟩ else ⟨X, m, v⟩ := by
  refine (pdf_propMom K h X P v ρ m e).trans ?_
  cases anti <;> rcases he with rfl | rfl <;> refine lc_ext' ?_ ?_ ?_ <;>
    simp [pdfEnds, ladderFrame, lcNeg] <;> first | ring | module

/-- **[P4.h11.c3.f.h24]** The rung data of the PDF ladder. -/
theorem pdf_rungData (K : Kin nf) {X : ℝ} {R : MomentumRouting (pdfLit f anti)}
    {w s : Fin (pdfLit f anti).g.loops} {a b : ℤ} (h : PdfRoute R w s a b)
    {c : Fin (pdfLit f anti).g.loops → ℤ} (hc : c w = 1 ∨ c w = -1) (hcs : c s = -(a * b) * c w)
    (P : LF.Momentum) (v : EuclideanSpace ℝ (Fin 2)) (ρ m l : ℝ) :
    RungData (Term.base K R) ⟨c, pdfMom w a b X P v ρ m, l, true⟩ (8 : Fin 12) (pdfEnds anti).1.1
      (pdfEnds anti).1.2 (pdfEnds anti).2.1 (pdfEnds anti).2.2 anti X m v (if anti then (-1 : ℂ) else 1)
      (((if anti then -(c w) else c w : ℤ)) : ℂ) := by
  refine
    { ins := fun _ => rfl
      res := fun _ => rfl
      t0 := by cases anti <;> rfl
      t1 := by cases anti <;> rfl
      t2 := by cases anti <;> rfl
      t3 := by cases anti <;> rfl
      c1 := by cases anti <;> rfl
      c2 := by cases anti <;> rfl
      s1 := by cases anti <;> rfl
      s2 := by cases anti <;> rfl
      s3 := by cases anti <;> rfl
      v1 := ⟨f, by cases anti <;> rfl⟩
      v3 := ⟨f, by cases anti <;> rfl⟩
      g1 := ?_
      g3 := ?_
      m1 := cvec_signed anti (pdf_quarkMom K h X P v ρ m (.inl rfl))
      m2 := cvec_signed anti (pdf_quarkMom K h X P v ρ m (.inr rfl))
      l1 := (h.ltCoeff K hcs _).trans ?_
      l2 := (h.ltCoeff K hcs _).trans ?_
      hσ := by cases anti <;> simp
      hc := ?_ }
  · cases anti
    · exact ⟨(8 : Fin 12), by simp (config := {decide := true}) [findField, hList, List.finRange_succ, List.filter,
        pdfEnds, FieldKind.dual], rfl, by simp (config := {decide := true})⟩
    · exact ⟨(11 : Fin 12), by simp (config := {decide := true}) [findField, hList, List.finRange_succ, List.filter,
        pdfEnds, FieldKind.dual], rfl, by simp (config := {decide := true})⟩
  · cases anti
    · exact ⟨(11 : Fin 12), by simp (config := {decide := true}) [findField, hList, List.finRange_succ, List.filter,
        pdfEnds, FieldKind.dual], rfl, by simp (config := {decide := true})⟩
    · exact ⟨(8 : Fin 12), by simp (config := {decide := true}) [findField, hList, List.finRange_succ, List.filter,
        pdfEnds, FieldKind.dual], rfl, by simp (config := {decide := true})⟩
  · cases anti <;> simp [pdfEnds, ladderFrame]
  · cases anti <;> simp [pdfEnds, ladderFrame]
  · cases anti <;> rcases hc with z | z <;> simp [z]

/-- **[P4.h11.c3.f.d10]** The rung's coefficient. -/
noncomputable def ladCoef (d : ℂ) (S η : ℝ) : ℂ :=
  -1 * (8 * Real.pi ^ 2 * (2 - d)) * ((S + Complex.I * η) * (S - Complex.I * η))⁻¹

/-- **[P4.h11.c3.f.h25] The integrand of the PDF ladder at a point.** -/
theorem pdf_point (K : Kin nf) {ξ : ℝ} (hK : K.pdf = some (ladderParton f anti, ξ)) (X : ℝ)
    {R : MomentumRouting (pdfLit f anti)} {w s : Fin (pdfLit f anti).g.loops} {a b : ℤ}
    (h : PdfRoute R w s a b) {c : Fin (pdfLit f anti).g.loops → ℤ} (hc : c w = 1 ∨ c w = -1)
    (hcs : c s = -(a * b) * c w) (P : LF.Momentum) (v : EuclideanSpace ℝ (Fin 2)) (ρ m η : ℝ) {d : ℂ}
    (hd : d ≠ 4) :
    preIntegrandD (Term.base K R) ⟨c, pdfMom w a b X P v ρ m, -ρ ^ 2, true⟩ η d =
      1 / ((Nat.factorial 5 : ℂ) * (Nat.factorial 12 : ℂ)) *
        ∑ τ ∈ Finset.univ.filter (fun τ : Assign (pdfLit f anti) => tgtSpinOnly τ),
          colorFactorD (Term.base K R) τ * (ladAmp K.T f anti τ P.1 (m + pdfGluonMinus X P v ρ, P.2) *
            (ladCoef d (2 * X * m - ‖v‖ ^ 2 - ρ ^ 2) η * ladNum X v ρ (ladRow f anti τ) (ladCol f anti τ))) := by
  refine (pdfLadder_pre_eq (σV := Equiv.refl _) (σH := Equiv.refl _) K hK R _ η d).trans ?_
  refine congrArg _ (Finset.sum_congr rfl fun τ _ => ?_)
  have hM := pdfMatD_ladder (Term.base K R) ⟨c, pdfMom w a b X P v ρ m, -ρ ^ 2, true⟩ rfl
    (fun η => gluonTermsD_cut_base (Term.base K R) _ η (k := K) (R := R) (by cases anti <;> rfl) rfl rfl)
    (pdf_rungData K h hc hcs P v ρ m _) rfl η hd rfl
  have hT := targetFactor_pdfLit (Term.base K R) rfl (pdfMom w a b X P v ρ m) τ (p := P.1)
    (y := (m + pdfGluonMinus X P v ρ, P.2))
    ((pdf_vertexMom K h X P v ρ m 0).trans (by refine lc_ext' ?_ ?_ ?_ <;> simp [ladderFrame]))
    ((congrArg lcNeg (pdf_vertexMom K h X P v ρ m 1)).trans (by refine lc_ext' ?_ ?_ ?_ <;> simp [ladderFrame, lcNeg] <;> ring))
  refine (mul_assoc _ _ _).trans (congrArg (colorFactorD (Term.base K R) τ * ·) ?_)
  refine congrArg₂ (· * ·) hT ?_
  exact congrFun (congrFun hM (ladRow f anti τ)) (ladCol f anti τ)

end OrderTwo

end DISFact
