import DISFact.Assembly.HardKernelVertexRegionNum

/-!
# [P4.h13.reg.e11], [P4.h13.reg.e12] The value of the region term of the vertex graph at finite `i0`

The pre-integrand at the region momenta is the Collins density [H3.d4] of the target times the kernel
`vertexM` [P4.h13.u24]; the hard loop's value [GE.E29n] is its `X`, `l_T` and `l⁻` integral.
-/

namespace DISFact.HardKernelReal

open MeasureTheory Complex _root_.DISFact.GE _root_.DISFact.PartonicEval _root_.DISFact.CtGraphs

variable {th : QCDTheory} {f : Fin th.nf} {R : MomentumRouting (vertexLeft f)}
  {o u : Fin (vertexLeft f).g.loops}

/-- **[P4.h13.reg.e11.h4]** The target legs of the region term at the hard kinematics. -/
theorem VertexRoute.legs (h : VertexRoute R o u) (K : Kin th.nf) (l : List (UVSub (vertexLeft f)))
    (qp : ℝ) (ℓ : LoopMomenta (vertexLeft f)) (m : ℝ) :
    (vertexTerm f K R l).vertexMom 0 (oneCutMom o u (R.loopCoeff 7 o) qp ℓ m) =
        ⟨-qp, R.loopCoeff 7 o * (ℓ o).1, (R.loopCoeff 7 o : ℝ) • (ℓ o).2⟩ ∧
      (vertexTerm f K R l).vertexMom 1 (oneCutMom o u (R.loopCoeff 7 o) qp ℓ m) =
        lcNeg ⟨-qp, R.loopCoeff 7 o * (ℓ o).1, (R.loopCoeff 7 o : ℝ) • (ℓ o).2⟩ := by
  obtain ⟨c1, hcu, -⟩ := h.coeffs
  obtain ⟨a0, a1, q0, q1⟩ := vertexLeft_target_coeffs f R
  have hv : (vertexTerm f K R l).vsub 0 = MomSub.id _ :=
    (vertexLeft_region_marks f (.quark 0 1) (vertexBase f K R l)).2.2.2.1
  have hκ : (R.loopCoeff 7 o : ℝ) * (-qp / R.loopCoeff 7 o) = -qp := by
    rcases c1 with e | e <;> rw [e] <;> simp
  have Lo : oneCutMom o u (R.loopCoeff 7 o) qp ℓ m o = ⟨-qp / R.loopCoeff 7 o, (ℓ o).1, (ℓ o).2⟩ := by
    simp [oneCutMom]
  have e0 : (vertexLeft f).g.vtx 0 = 0 := rfl
  have e1 : (vertexLeft f).g.vtx 1 = 0 := rfl
  constructor
  · rw [Term.vertexMom, e0, hv, MomSub.id_apply]
    change lineMomentum R K.q 0 _ = _
    rw [lineMomentum_two _ _ _ h.centre.ne h.centre.all, a0, a0, q0, h.q7, hcu, Lo]
    simp [hκ]
  · rw [Term.vertexMom, e1, hv, MomSub.id_apply]
    change lineMomentum R K.q 1 _ = _
    rw [lineMomentum_two _ _ _ h.centre.ne h.centre.all, a1, a1, q1, h.q7, hcu, Lo]
    simp [lcNeg, hκ]

/-- **[P4.h13.reg.e11.d1]** The constant of the region pre-integrand: labelling, colour, couplings and the
metric part of the photon split; `pp = k̂⁺`. -/
noncomputable def vertexPre (K : Kin th.nf) (f : Fin th.nf) (pp : ℝ) (ε : ℂ) : ℂ :=
  1 / ((Nat.factorial 5 * Nat.factorial 12 : ℕ) : ℂ) * FR.CF * (2 * Real.pi * I * (K.charge f : ℂ) ^ 2) *
    (photonSplit (4 - 2 * ε) K.projectorP K.q K.Q K.i).1 / pp

set_option maxHeartbeats 1600000 in
/-- **[P4.h13.reg.e11] The pre-integrand of the region term**: the target density at `(k̂⁺, k⁻, k_T)` times
the vertex kernel at `X = l⁺/k̂⁺`, `l_T² + ρ²` and `m = k̂⁺ l⁻`. -/
theorem VertexRoute.preIntegrandD_eq (h : VertexRoute R o u) (K : Kin th.nf) (hpdf : K.pdf = none)
    (hG : K.gaugeParam = 1) (l : List (UVSub (vertexLeft f))) {Q pp qm Pp : ℝ}
    (hq : (factorKin K).q = ⟨-pp, qm, 0⟩) (hP : (factorKin K).projectorP = ⟨Pp, 0, 0⟩)
    (hQ : 2 * pp * qm = Q ^ 2) (hp : pp ≠ 0) (ℓ : LoopMomenta (vertexLeft f)) (m ρ η : ℝ) {ε : ℂ}
    (hε : ε ≠ 0) :
    preIntegrandD (vertexTerm f K R l) ⟨Pi.single u 1,
        oneCutMom o u (R.loopCoeff 7 o) (factorKin K).q.plus ℓ m, -ρ ^ 2, true⟩ η (4 - 2 * ε) =
      vertexPre (factorKin K) f pp ε *
        K.T.treeQuarkDensity f ⟨pp, R.loopCoeff 7 o * (ℓ o).1, (R.loopCoeff 7 o : ℝ) • (ℓ o).2⟩ *
          vertexM true Q (-(R.loopCoeff 2 u * (ℓ u).1) / pp) (‖(ℓ u).2‖ ^ 2 + ρ ^ 2) ε η
            (pp * -(R.loopCoeff 2 u * m)) := by
  obtain ⟨c1, -, c2, -, -, -⟩ := h.coeffs
  set L := oneCutMom o u (R.loopCoeff 7 o) (factorKin K).q.plus ℓ m with hL
  set H : HardSplit (vertexLeft f) := ⟨Pi.single u 1, L, -ρ ^ 2, true⟩ with hH
  set s : ℤ := R.loopCoeff 2 u with hs
  set t := vertexTerm f K R l with ht
  have hF : t.factorTerm = vertexTerm f (factorKin K) R l := rfl
  have hqp : (factorKin K).q.plus = -pp := by rw [hq]
  have hqm : (factorKin K).q.minus = qm := by rw [hq]
  have hκ : (R.loopCoeff 7 o : ℝ) * (L o).plus = pp := by
    have : L o = ⟨-(factorKin K).q.plus / R.loopCoeff 7 o, (ℓ o).1, (ℓ o).2⟩ := by simp [hL, oneCutMom]
    rw [this, hqp]
    rcases c1 with e | e <;> rw [e] <;> push_cast <;> ring
  have Lu : L u = ⟨(ℓ u).1, m, (ℓ u).2⟩ := by simp [hL, oneCutMom, h.centre.ne.symm]
  have hss : (s : ℝ) * s = 1 := by rcases c2 with e | e <;> rw [e] <;> norm_num
  have hssC : (s : ℂ) * s = 1 := by exact_mod_cast hss
  set lg : LC := ⟨-(s * (ℓ u).1), -(s * m), -((s : ℝ) • (ℓ u).2)⟩ with hlg
  obtain ⟨m7, m4, m2, m5⟩ := h.moms (factorKin K) l L
  rw [← hF, hκ, hqp, hqm, add_neg_cancel] at m7
  rw [← hF, Lu, ← hs] at m4
  rw [← hF, hκ, Lu, ← hs] at m2
  rw [← hF, hκ, Lu, ← hs, hqp, hqm] at m5
  have hkin := vertexKinAt_of (X := -(s * (ℓ u).1) / pp) (m := pp * -(s * m)) (lp := -(s * (ℓ u).1))
    (lm := -(s * m)) (-((s : ℝ) • (ℓ u).2)) hQ (by field_simp) rfl
  have e2 : (⟨pp - -(s * (ℓ u).1), - -(s * m), - -((s : ℝ) • (ℓ u).2)⟩ : LC) =
      ⟨pp + s * (ℓ u).1, s * m, (s : ℝ) • (ℓ u).2⟩ := by simp
  have e5 : (⟨- -(s * (ℓ u).1), qm - -(s * m), - -((s : ℝ) • (ℓ u).2)⟩ : LC) =
      ⟨pp + s * (ℓ u).1 + -pp, s * m + qm, (s : ℝ) • (ℓ u).2⟩ := by
    simp only [neg_neg, sub_neg_eq_add, LC.mk.injEq, and_true]; constructor <;> ring
  have hv2 : ‖-((s : ℝ) • (ℓ u).2)‖ ^ 2 = ‖(ℓ u).2‖ ^ 2 := by
    rw [norm_neg, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, sq, hss, one_mul]
  rw [e2, e5, hv2, ← m2, ← m5, ← m7, ← m4] at hkin
  obtain ⟨t7, t4, t2, t5⟩ := h.lts (factorKin K) l
  rw [← hF] at t7 t4 t2 t5
  have q4 : sqD t.factorTerm H 4 = ((2 * (-(s * (ℓ u).1) / pp) * (pp * -(s * m)) -
      (‖(ℓ u).2‖ ^ 2 + ρ ^ 2) : ℝ) : ℂ) := by
    unfold sqD
    rw [show H.loops = L from rfl, show H.dir = Pi.single u 1 from rfl, show H.lsq = -ρ ^ 2 from rfl,
      hkin.ll, t4, neg_sq, sq (s : ℂ), hssC]
    push_cast; ring
  have q2 : sqD t.factorTerm H 2 = ((2 * (-(s * (ℓ u).1) / pp) * (pp * -(s * m)) -
      (‖(ℓ u).2‖ ^ 2 + ρ ^ 2) - 2 * (pp * -(s * m)) : ℝ) : ℂ) := by
    unfold sqD
    rw [show H.loops = L from rfl, show H.dir = Pi.single u 1 from rfl, show H.lsq = -ρ ^ 2 from rfl,
      hkin.rr, t2, sq (s : ℂ), hssC]
    push_cast; ring
  have q5 : sqD t.factorTerm H 5 = ((2 * (-(s * (ℓ u).1) / pp) * (pp * -(s * m)) -
      (‖(ℓ u).2‖ ^ 2 + ρ ^ 2) - -(s * (ℓ u).1) / pp * Q ^ 2 : ℝ) : ℂ) := by
    unfold sqD
    rw [show H.loops = L from rfl, show H.dir = Pi.single u 1 from rfl, show H.lsq = -ρ ^ 2 from rfl,
      hkin.ss, t5, sq (s : ℂ), hssC]
    push_cast; ring
  have hgn : t.gnum = fun _ => .feynman :=
    (vertexLeft_region_marks f (.quark 0 1) (vertexBase f K R l)).1
  obtain ⟨e, hg⟩ := vertexLeft_gluonTermsD_feynman f t.factorTerm H η
    (by change t.gnum 4 = _; rw [hgn]) (by change t.gnum 9 = _; rw [hgn]) hG
  rw [vertexLeft_preIntegrandD_target f t rfl hpdf H rfl η (4 - 2 * ε) _
    (Or.inl fun h4 => hε (by linear_combination (-1 / 2 : ℂ) * h4)) e e (fun _ => rfl) (fun _ => rfl)
    t7 hg]
  -- the trace
  have hT : Matrix.trace (vertexLeftNumMat f t.factorTerm H (4 - 2 * ε) *
      ((1 / 2 : ℂ) • D4.γ (cvec ⟨1, 0, 0⟩))) =
      -(photonSplit (4 - 2 * ε) (factorKin K).projectorP (factorKin K).q (factorKin K).Q (factorKin K).i).1 *
        (8 * (1 - ε) * (-Q ^ 4 + 2 * Q ^ 2 * ((pp * -(s * m) : ℝ) : ℂ) +
          2 * Q ^ 2 * ((-(s * (ℓ u).1) / pp * Q ^ 2 / 2 : ℝ) : ℂ) +
          ε * Q ^ 2 * ((2 * (-(s * (ℓ u).1) / pp) * (pp * -(s * m)) - ‖(ℓ u).2‖ ^ 2 + -ρ ^ 2 : ℝ) : ℂ) -
          4 * ((pp * -(s * m) : ℝ) : ℂ) * ((-(s * (ℓ u).1) / pp * Q ^ 2 / 2 : ℝ) : ℂ)) / (2 * pp)) := by
    have hK : t.factorTerm.kin = factorKin K := rfl
    unfold vertexLeftNumMat
    dsimp only
    rw [hK, show H.loops = L from rfl, show H.dir = Pi.single u 1 from rfl,
      show (H.lsq : ℂ) = ((-ρ ^ 2 : ℝ) : ℂ) from rfl, t5, t2, hssC, mul_one, Matrix.add_mul,
      Matrix.trace_add, smul_mul_assoc, smul_mul_assoc, Matrix.trace_smul, Matrix.trace_smul,
      trace_crossMat hkin hp, hP, trace_crossMatP]
    simp only [smul_eq_mul, mul_zero, add_zero]
  -- the target
  obtain ⟨g0, g1⟩ := h.legs K l (factorKin K).q.plus ℓ m
  rw [← hL, ← ht, hqp, neg_neg] at g0 g1
  have hS := vL_sum_amp f t t.factorTerm rfl L _ g0 g1 ((1 / 2 : ℂ) • D4.γ (cvec ⟨0, 1, 0⟩))
  rw [(sum_handbagAmp_gammaPlus _ _ _).1] at hS
  have hS' : ∀ c : ℂ, ∑ σ ∈ Finset.univ.filter (fun σ : Assign (vertexLeft f) => tgtSpinOnly σ),
      colorFactorD t.factorTerm σ * targetFactor t σ H.loops 0 *
        (c * ((1 / 2 : ℂ) • D4.γ (cvec ⟨0, 1, 0⟩)) (spin4 ((vertexLeft f).g.field 1) (σ 1).1)
          (spin4 ((vertexLeft f).g.field 0) (σ 0).1)) =
      c * (FR.CF * K.T.treeQuarkDensity f ⟨pp, R.loopCoeff 7 o * (ℓ o).1,
        (R.loopCoeff 7 o : ℝ) • (ℓ o).2⟩) := fun c => by
    refine Eq.trans ?_ (congrArg (c * ·) hS)
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun σ _ => by ring
  rw [hS', hT, vertexLeftPref_eq]
  unfold vertexLeftK
  rw [q4, q2, q5]
  simp only [vertexM, ite_true, vertexMinus, vertexPre]
  rw [show t.factorTerm.kin.charge f = (factorKin K).charge f from rfl]
  generalize -(s * (ℓ u).1) / pp = X
  generalize pp * -(s * m) = m'
  generalize ‖(ℓ u).2‖ = w
  generalize Model.SM.feynmanDenom true _ η = D1
  generalize Model.SM.feynmanDenom true _ η = D2
  generalize Model.SM.feynmanDenom true _ η = D3
  generalize (photonSplit (4 - 2 * ε) _ _ _ _).1 = a
  generalize K.T.treeQuarkDensity f _ = dens
  generalize ((Nat.factorial 5 * Nat.factorial 12 : ℕ) : ℂ) = F
  have hpC : (pp : ℂ) ≠ 0 := by exact_mod_cast hp
  have hpi : (Real.pi : ℂ)⁻¹ * (Real.pi : ℂ) ^ 2 = Real.pi := by
    have : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    field_simp
  have h7 : I ^ 7 = -I := by rw [show 7 = 4 + 3 from rfl, pow_add, I_pow_four, I_pow_three]; ring
  push_cast
  simp only [div_eq_mul_inv, mul_inv]
  linear_combination (-2 * ((K.charge f : ℂ) ^ 2 * D1⁻¹ * D2⁻¹ * D3⁻¹ * (8 * (1 - ε) *
    (-Q ^ 4 + 2 * Q ^ 2 * m' + Q ^ 4 * X + ε * Q ^ 2 * (2 * X * m' - (w ^ 2 + ρ ^ 2)) - 2 * m' * X * Q ^ 2)) *
      a * (pp : ℂ)⁻¹ * F⁻¹ * FR.CF * dens) * (Real.pi : ℂ)⁻¹ * (Real.pi : ℂ) ^ 2) * h7 +
    (2 * ((K.charge f : ℂ) ^ 2 * D1⁻¹ * D2⁻¹ * D3⁻¹ * (8 * (1 - ε) *
    (-Q ^ 4 + 2 * Q ^ 2 * m' + Q ^ 4 * X + ε * Q ^ 2 * (2 * X * m' - (w ^ 2 + ρ ^ 2)) - 2 * m' * X * Q ^ 2)) *
      a * (pp : ℂ)⁻¹ * F⁻¹ * FR.CF * dens) * I) * hpi

end DISFact.HardKernelReal
