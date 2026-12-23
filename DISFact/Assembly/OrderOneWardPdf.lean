import DISFact.Assembly.OrderOneWardSlice

/-! # Wilson side of the order-one Ward step

The loop integral of the one-emission Wilson graph as the common pole integral [P4.h8.w.d14] of the
contracted three-leg amplitude. Used for [P4.h8.m15]. -/

namespace DISFact

namespace OrderOne

open _root_.DISFact.GE CtGraphs MeasureTheory Filter Topology

variable {nf : ℕ}

/-- **[P4.h8.w.d31]** Labelling factor, coupling and orientation sign of both representatives. -/
noncomputable def wardConst (anti : Bool) : ℂ :=
  1 / ((Nat.factorial 4 : ℂ) * (Nat.factorial 10 : ℂ)) * (4 * Real.pi) * if anti then -1 else 1

/-- **[P4.h8.w.h44]** Wilson propagator and coupling ([P4.h8.h14]). -/
theorem eikonalProp_mul_coupling (left : Bool) (s η : ℝ) :
    Model.SM.eikonalProp left (-s) η *
        Chain.sideConj left (Complex.I * ((4 * Real.pi : ℝ) : ℂ)) =
      4 * Real.pi * wardKernel left η s := by
  have h : ((-s : ℝ) : ℂ) + (Chain.i0Sign left * η : ℝ) * Complex.I =
      -((s : ℂ) - ((Chain.i0Sign left * η : ℝ) : ℂ) * Complex.I) := by push_cast; ring
  unfold Model.SM.eikonalProp wardKernel
  rw [h, div_neg, div_eq_mul_inv]
  have hI : Chain.sideConj left Complex.I *
      Chain.sideConj left (Complex.I * ((4 * Real.pi : ℝ) : ℂ)) = -(4 * Real.pi) := by
    cases left
    · simp only [Chain.sideConj_right, star_mul', Complex.star_def, Complex.conj_I,
        Complex.conj_ofReal]
      push_cast
      linear_combination (4 * Real.pi : ℂ) * Complex.I_mul_I
    · simp only [Chain.sideConj_left]
      push_cast
      linear_combination (4 * Real.pi : ℂ) * Complex.I_mul_I
  linear_combination (-((s : ℂ) - ((Chain.i0Sign left * η : ℝ) : ℂ) * Complex.I)⁻¹) * hI

/-- **[P4.h8.w.h45]** Chain matrix of the Wilson graph. -/
theorem wilsonChainMat_eq {Γ : CutGraph nf} (H : HardSplit Γ) (d : ℂ) (left : Bool) (μ : Fin 4) :
    wilsonChainMat H d left μ (fmul (matLine 1) (fmul fone (matLine 1)))
        (fmul (matLine 1) (fmul fone (matLine 1))) =
      (Chain.sideConj left (Complex.I * ((4 * Real.pi : ℝ) : ℂ)) *
        DiracModel4.g (cvec wilsonDir) (Chain.basisSlot μ)) •
        ((1 / 2 : ℂ) • D4.γ (cvec ⟨0, 1, 0⟩)) := by
  have hm : matLine 1 = (fone : List (Chain.FTerm (Fin 4 → ℂ))) := by simp [matLine]
  have hl : fsmul (1 * (Chain.sideConj left (Complex.I * ((4 * Real.pi : ℝ) : ℂ)) *
      ndotLine [(1, [Chain.Atom.vec (Chain.basisSlot μ)])]))
      ([fmul (matLine 1) (fmul fone (matLine 1)), pdfJunction 1,
        fmul (matLine 1) (fmul fone (matLine 1))].foldr fmul fone) =
      [((Chain.sideConj left (Complex.I * ((4 * Real.pi : ℝ) : ℂ)) *
        DiracModel4.g (cvec wilsonDir) (Chain.basisSlot μ)) * (1 / 2 : ℂ),
        [Chain.Atom.vec (cvec ⟨0, 1, 0⟩)])] := by
    rw [hm]
    simp [fmul, fone, fsmul, pdfJunction, ndotLine]
  unfold wilsonChainMat
  rw [hl, flatMatD_vec, mul_smul]
  rfl

/-- **[P4.h8.w.h46]** The Wilson graph has no closed loop. -/
theorem closedFermionLoops_wilson_zero (f : Fin nf) (left anti : Bool) :
    closedFermionLoops (Γ := orderOneWilsonGraph f left anti) = 0 := by
  cases left <;> cases anti <;>
    simp (config := {decide := true}) [closedFermionLoops, walkQuark, nextQuark, findField, hList,
      List.finRange_succ, Canon.isCut, FieldKind.dual]

set_option maxHeartbeats 1000000 in
/-- **[P4.h8.w.h47]** Pre-integrand of the Wilson graph at total momentum `K` and gluon momentum
`g`. -/
theorem preIntegrandD_wilson_eq (f : Fin nf) (left anti : Bool) (k : Kin nf) {ξ : ℝ}
    (hk : k.pdf = some (if anti then Parton.antiquark f else Parton.quark f, ξ))
    (L : FullLoop (orderOneWilsonGraph f left anti)) (η : ℝ) (d : ℂ) :
    preIntegrandD (Term.base k (wilsonRouting f left anti)) ⟨0, L, 0, true⟩ η d =
      wardConst anti * (wardKernel left η (L (wilK f left anti 1)).plus *
        wardSum k.T f left anti (L (wilK f left anti 0)) (L (wilK f left anti 1))) := by
  have h := pdfPreIntegrandD_wilson_relabel_eq (σV := Equiv.refl _) (σH := Equiv.refl _)
    f left anti k hk (wilsonRouting f left anti) L η d
  rw [closedFermionLoops_wilson_relabel f left anti, closedFermionLoops_wilson_zero] at h
  have hnp : (lineMomentum (wilsonRouting f left anti) k.q (wilsonPropEnd left) L).plus =
      -(L (wilK f left anti 1)).plus := by
    rw [lineMomentum_wilsonRouting]
    cases left <;> simp [wilsonPropEnd, wilsonCoeff, lcComb]
  obtain ⟨c0, c1, c2⟩ := lcComb_target left (L (wilK f left anti 0)) (L (wilK f left anti 1)) k.q
  have hs := sum_wilson f left anti (Term.base k (wilsonRouting f left anti))
    (Term.base k (wilsonRouting f left anti)) rfl L (K := L (wilK f left anti 0)) (g := L (wilK f left anti 1))
    (((lineMomentum_wilsonRouting f left anti k.q 0 L).trans (by cases left <;> rfl)).trans c0)
    ((congrArg lcNeg ((lineMomentum_wilsonRouting f left anti k.q 1 L).trans
      (by cases left <;> rfl))).trans c1)
    (by
      have e : (Term.base k (wilsonRouting f left anti)).vertexMom (2 : Fin 10) L =
          lcComb 0 (if left then 1 else -1) 0 (L (wilK f left anti 0)) (L (wilK f left anti 1)) k.q :=
        (lineMomentum_wilsonRouting f left anti k.q 2 L).trans (by cases left <;> rfl)
      rw [e]; exact c2)
    (wardProj anti)
  refine h.trans ?_
  have hP := eikonalProp_mul_coupling left (L (wilK f left anti 1)).plus η
  have hsum : ∀ (S : Finset (Assign (orderOneWilsonGraph f left anti)))
      (F G : Assign (orderOneWilsonGraph f left anti) → ℂ) (c : ℂ), (∀ σ, F σ = c * G σ) →
      ∑ σ ∈ S, F σ = c * ∑ σ ∈ S, G σ := fun S F G c hFG => by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun σ _ => hFG σ
  have hrw := hsum (Finset.univ.filter
      (fun σ : Assign (orderOneWilsonGraph f left anti) => tgtSpinOnly σ))
    (fun σ => colorFactorD (Term.base k (wilsonRouting f left anti)) σ *
      targetFactor (Term.base k (wilsonRouting f left anti)) σ L (0 : Fin 4) *
      wilsonChainMat (Γ := orderOneWilsonGraph f left anti) ⟨0, L, 0, true⟩ d left
        (spin4 ((orderOneWilsonGraph f left anti).g.field (2 : Fin 10)) (σ (2 : Fin 10)).1)
        (fmul (matLine 1) (fmul fone (matLine 1))) (fmul (matLine 1) (fmul fone (matLine 1)))
        (spin4 ((orderOneWilsonGraph f left anti).g.field
          ((orderOneWilsonGraph f left anti).g.pair (wilsonChainEnds anti).2))
          (σ ((orderOneWilsonGraph f left anti).g.pair (wilsonChainEnds anti).2)).1)
        (spin4 ((orderOneWilsonGraph f left anti).g.field (wilsonChainEnds anti).1)
          (σ (wilsonChainEnds anti).1).1)) _
    (Chain.sideConj left (Complex.I * ((4 * Real.pi : ℝ) : ℂ))) (fun σ => by
      rw [wilsonChainMat_eq]
      have : ∀ (c t s g m : ℂ), c * t * (s * g * m) = s * (c * t * (g * m)) := fun c t s g m => by
        ring
      simp only [Matrix.smul_apply, smul_eq_mul]
      exact this _ _ _ _ _)
  refine (congrArg₂ (· * ·) (congrArg (_ * ·) (congrArg
    (fun z => Model.SM.eikonalProp left z η) hnp)) (hrw.trans (congrArg (_ * ·)
      (Eq.trans (Finset.sum_congr rfl fun σ _ => congrArg (_ * ·) ?_) hs)))).trans ?_
  · cases anti
    · simp only [wardProj, Bool.false_eq_true, ite_false, Matrix.smul_apply, smul_eq_mul]; rfl
    · simp only [wardProj, ite_true, Matrix.smul_apply, smul_eq_mul]; rfl
  · rw [pow_zero, mul_one]
    unfold wardConst wardSum
    linear_combination (1 / ((Nat.factorial 4 : ℂ) * (Nat.factorial 10 : ℂ)) *
      ((if anti then -1 else 1) * ∑ x : WardIdx, wardColor anti x *
        wardAmp k.T f left anti (L (wilK f left anti 0)) (L (wilK f left anti 1)) x *
          wardProj anti x.2.1 x.2.2.1 x.2.2.2)) * hP

/-- **[P4.h8.w.h47a]** Integral over two loops with the first plus component pinned, for an integrand
that depends on the full loop momenta. -/
theorem integral_pinned_loops {N : ℕ} (hN : N = 2) (μ : Fin N → Measure LF.Momentum)
    [∀ i, SigmaFinite (μ i)] {A : ℝ} (h0 : μ (loopIx hN 0) = (Measure.dirac A).prod volume)
    (h1 : μ (loopIx hN 1) = volume) (P : (Fin N → LC) → ℂ) (G : ℝ → WardVar × ℝ → ℂ)
    (hP : ∀ K g : LC, ∀ L : Fin N → LC, L (loopIx hN 0) = K → L (loopIx hN 1) = g →
      P L = G K.plus (((K.minus, K.perp), (g.minus, g.perp)), g.plus))
    (hG : Integrable (G A)) :
    ∫ ℓ : Fin N → LF.Momentum, (∫ x : Fin N → ℝ, P fun j => ⟨(ℓ j).1, x j, (ℓ j).2⟩)
      ∂Measure.pi μ = ∫ q, G A q := by
  subst hN
  have e0 : μ (0 : Fin 2) = (Measure.dirac A).prod volume := h0
  have e1 : μ (1 - 0 : Fin 2) = volume := h1
  have h2 := integral_two_loops μ 0 (fun u v : LF.Momentum =>
    ∫ x : Fin 2 → ℝ, G u.1 (((x 0, u.2), (x 1, v.2)), v.1))
  rw [e0, e1] at h2
  refine Eq.trans (integral_congr_ae (ae_of_all _ fun ℓ => integral_congr_ae
    (ae_of_all _ fun x => hP _ _ _ rfl rfl))) (h2.trans (integral_pinned_slice A G hG))

set_option maxHeartbeats 1000000 in
/-- **[P4.h8.w.h48] Loop integral of the Wilson representative** at fixed `η > 0`. -/
theorem integral_wilson_eq (f : Fin nf) (left anti : Bool) (k : Kin nf) {ξ : ℝ}
    (hk : k.pdf = some (if anti then Parton.antiquark f else Parton.quark f, ξ))
    (hT : k.T.CollinearScaling) (hξ : 0 < ξ) (hξ1 : ξ < 1) {η : ℝ} (hη : 0 < η) (ε : ℂ) :
    ∫ ℓ, termEvalDAt (Term.base k (wilsonRouting f left anti)) false 0 0 ℓ η ε
        ∂pinMeasure (pinPlus (Term.base k (wilsonRouting f left anti))) =
      ((2 * Real.pi : ℂ) ^ 8)⁻¹ * wardConst anti *
        ∫ q : WardVar × ℝ, wardKernel left η q.2 *
          wardSlice k.T f left anti (ξ * k.T.Pplus) q.1 q.2 := by
  have hP := k.T.Pplus_pos
  have hcr := (orderOneWard_cutReps f left anti).2
  have hval : ∀ ℓ, termEvalDAt (Term.base k (wilsonRouting f left anti)) false 0 0 ℓ η ε = _ :=
    fun ℓ => termEvalDAt_of_noCut (Term.base k (wilsonRouting f left anti)) hcr rfl
      (fun x => tgtLoop_of_spans _ (targetSpans_wilson f left anti _) x) ℓ η ε
  simp only [hval, integral_const_mul]
  have hL := (ward_loops f left anti).2
  obtain ⟨p1, p2⟩ := pinPlus_wilson f left anti k hk (wilsonRouting f left anti) (fun _ => rfl)
    (wilK f left anti 0) (wilK f left anti 1) (loopIx_ne hL) (by cases left <;> rfl)
  let M : Option ℝ → Measure LF.Momentum := fun o => match o with
    | some x => (Measure.dirac x).prod volume
    | none => volume
  have hM : ∀ o, SigmaFinite (M o) := by
    intro o; cases o <;> dsimp only [M] <;> infer_instance
  let G : ℝ → WardVar × ℝ → ℂ := fun A q => wardConst anti *
    (wardKernel left η q.2 * wardSlice k.T f left anti A q.1 q.2)
  obtain ⟨a, α, ha, hα, hreg⟩ := exists_poleRegular_wardSlice k.T hT f left anti
    (mul_pos hξ hP) (by nlinarith : ξ * k.T.Pplus < k.T.Pplus)
  have hint : Integrable (G (ξ * k.T.Pplus)) :=
    (integrable_mul_wardKernel hreg.1 left hη).const_mul _
  have h3 := integral_pinned_loops hL
    (fun i => M (pinPlus (Term.base k (wilsonRouting f left anti)) i)) (congrArg M p1)
    (congrArg M p2) (fun L => preIntegrandD (Term.base k (wilsonRouting f left anti))
      ⟨0, L, 0, true⟩ η (4 - 2 * ε)) G
    (fun K g L hK hg => by
      subst hK; subst hg
      exact preIntegrandD_wilson_eq f left anti k hk L η _) hint
  have hpow : 4 * (orderOneWilsonGraph f left anti).g.loops = 8 := by rw [hL]
  rw [hpow, mul_assoc]
  exact congrArg (_ * ·) (h3.trans (integral_const_mul _ _))

end OrderOne

end DISFact
