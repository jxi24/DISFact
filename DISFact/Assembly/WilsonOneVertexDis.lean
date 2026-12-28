import DISFact.Assembly.WilsonOneVertexForm
import DISFact.Assembly.HardKernelVertexNestedSum

/-!
# [P4.h12.a3.l] The region term `T_{T,x} Γ` of the vertex left of the cut

`T_{T,x} Γ` of `vertexLeftQ a f` has the form [P4.h12.a3.f.d2], for both flows. So on every labelling, for `F₁` and `F₂`, its value is
`weight(x) e_f² (1/2 | 1)` times the continued limit of the common integral [P4.h12.a3.k.d8] of the virtual quark–Wilson line PDF
graph.
-/

namespace DISFact.WilsonOne

open MeasureTheory Complex Set Filter Topology _root_.DISFact.GE _root_.DISFact.CtGraphs _root_.DISFact.DR
  _root_.DISFact.HardKernelReal _root_.DISFact.RegionReal

variable {th : QCDTheory}

/-- **[P4.h12.a3.l.d1]** The region term `T_{T,x} Γ` left of the cut, UV entries free. -/
noncomputable abbrev leftT1 (a : Bool) (f : Fin th.nf) (K : Kin th.nf) (R : MomentumRouting (vertexLeftQ a f))
    (l : List (UVSub (vertexLeftQ a f))) : Term (vertexLeftQ a f) :=
  pairRegionTerm (.quark (2 : Fin 12) (1 : Fin 12)) {0, 3} { Term.base K R with uvSub := l }

/-- **[P4.h12.a3.l.d2]** The constant without the Born factor: labelling factor, couplings and `C_F`. -/
noncomputable def virFac : ℂ :=
  1 / ((Nat.factorial 5 : ℂ) * (Nat.factorial 12 : ℂ)) * (-(4 * Real.pi : ℂ) ^ 2 * (4 / 3))

/-- **[P4.h12.a3.l.d3]** The constant of the common integral: `(2π)` powers and [P4.h12.a3.l.d2]. -/
noncomputable def virConst (ε : ℂ) : ℂ := loopNorm ε * virFac

/-- **[P4.h12.a3.l.d4]** The constant of the pre-integrand of `T_{T,x} Γ`: Born factor times [P4.h12.a3.l.d2]. -/
noncomputable def virPre (K : Kin th.nf) (f : Fin th.nf) (qm : ℝ) (ε : ℂ) : ℂ := bornX K f qm (4 - 2 * ε) * virFac

/-- **[P4.h12.a3.l.h1]** The hard quark line with `k̂⁺ + q̂⁺ = 0` is the eikonal propagator at `η/(2 q̂⁻)`. -/
theorem inv_eikonalDenom {pp qm Q : ℝ} (y : ℝ) (hqm : qm ≠ 0) (hQ : 2 * pp * qm = Q ^ 2) (η : ℝ) :
    (Model.SM.feynmanDenom true ((-(y * Q ^ 2) : ℝ) : ℂ) η)⁻¹ =
      -I / (2 * qm) * Model.SM.eikonalProp (!true) (y * pp) ((2 * qm)⁻¹ * η) := by
  have hq : (qm : ℂ) ≠ 0 := by exact_mod_cast hqm
  have e1 : Model.SM.feynmanDenom false ((2 * (y * pp) * qm : ℝ) : ℂ) η =
      -Model.SM.feynmanDenom true ((-(y * Q ^ 2) : ℝ) : ℂ) η := by
    rw [← hQ]
    simp only [Model.SM.feynmanDenom, Chain.i0Sign, ite_true, Bool.false_eq_true, ite_false]
    push_cast; ring
  rw [show (2 * qm)⁻¹ * η = η / (2 * qm) by rw [div_eq_inv_mul], Bool.not_true, eikonalProp_scaled false _ η hqm, e1, inv_neg]
  generalize (Model.SM.feynmanDenom true _ η)⁻¹ = D
  have h1 : Chain.sideConj false I = -I := by simp [Chain.sideConj]
  have h2 : (qm : ℂ) * (qm : ℂ)⁻¹ = 1 := mul_inv_cancel₀ hq
  rw [h1, div_eq_mul_inv, mul_inv]
  linear_combination (D * (qm * (qm : ℂ)⁻¹)) * I_sq - D * h2

/-- **[P4.h12.a3.l.h2]** The constant of the nested term [P4.h13.reg.g2.d3] and that of `T_{T,x} Γ`. -/
theorem nestedPre_mul (K : Kin th.nf) (f : Fin th.nf) (pp : ℝ) {qm : ℝ} (hqm : qm ≠ 0) (ε : ℂ) :
    nestedPre K f pp qm ε * (-I / (2 * qm)) = virPre K f qm ε * (2 * pp) := by
  have hq : (qm : ℂ) ≠ 0 := by exact_mod_cast hqm
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have h2 : closedFermionLoops (Γ := vertexLeft f) = 0 :=
    closedFermionLoops_eq_zero_of_oneWay (a := false) (fun h => by
      fin_cases h <;> simp (config := {decide := true})
        [walkQuark, nextQuark, findField, hList, List.finRange_succ, List.filter, FieldKind.dual]) rfl
  have hn : vertexLeftPref f = 1 / ((Nat.factorial 5 : ℂ) * (Nat.factorial 12 : ℂ)) * (1 / (4 * Real.pi : ℂ)) := by
    unfold vertexLeftPref
    rw [h2, pow_zero, mul_one]
  have hN : ((Nat.factorial 5 : ℂ) * (Nat.factorial 12 : ℂ)) ≠ 0 := by
    exact_mod_cast mul_ne_zero (Nat.factorial_ne_zero 5) (Nat.factorial_ne_zero 12)
  unfold nestedPre virPre bornX virFac
  rw [hn, FR.CF_eq]
  generalize ((Nat.factorial 5 : ℂ) * (Nat.factorial 12 : ℂ)) = N at hN ⊢
  generalize (photonSplit (4 - 2 * ε) _ _ _ _).1 = A
  generalize (K.charge f : ℂ) = c
  have h1 : 1 / N * (1 / (4 * (Real.pi : ℂ))) * (2 * (4 / 3)) * (64 * (Real.pi : ℂ) ^ 2 * c ^ 2 * I * (A * (2 - (4 - 2 * ε))) *
      (qm : ℂ) ^ 2) * pp * (-I / (2 * qm)) = -(1 / N * (1 / (4 * (Real.pi : ℂ))) * (2 * (4 / 3)) * (64 * (Real.pi : ℂ) ^ 2 * c ^ 2 *
      (A * (2 - (4 - 2 * ε))) * (qm : ℂ) ^ 2) * pp * (1 / (2 * qm))) * I ^ 2 := by ring
  rw [h1, I_sq]
  field_simp
  ring

section Quark

variable {f : Fin th.nf} {R : MomentumRouting (vertexLeft f)} {o u : Fin (vertexLeft f).g.loops}

/-- **[P4.h12.a3.l.h3]** The line substitutions of `T_{T,x} Γ` on the lines `7`, `5`, `4`, `2`: the lines `4`, `2` at the target
vertices keep their momenta. -/
theorem leftT1_lsub (h : VertexRoute R o u) (K : Kin th.nf) (l : List (UVSub (vertexLeft f)))
    (L : FullLoop (vertexLeft f)) :
    ((leftT1 false f K R l).lsub (7 : Fin 12)).apply L o = ⟨(L o).plus, 0, 0⟩ ∧
      (∀ j, ((leftT1 false f K R l).lsub (5 : Fin 12)).apply L j = ⟨(L j).plus, 0, 0⟩) ∧
      ((leftT1 false f K R l).lsub (4 : Fin 12)).apply L = L ∧ ((leftT1 false f K R l).lsub (2 : Fin 12)).apply L = L := by
  let b : Term (vertexLeft f) := { Term.base K R with uvSub := l }
  obtain ⟨-, -, ia⟩ := vertexLeft_inflow f b.route h.centre
  have hid : ∀ e L, (b.lsub e).apply L = L := fun e L => MomSub.id_apply L
  have a1 : ∀ (e : Fin 12) L j, ((leftT1 false f K R l).lsub e).apply L j =
      if (e = 5 ∨ e = 7 ∨ e = 8 ∨ e = 11) then LC.collinearProj (L j) else L j := by
    intro e L j
    refine (pairRegionTerm_lsub_apply (Γ := vertexLeft f) (.quark (2 : Fin 12) (1 : Fin 12)) {0, 3} b e L j).trans ?_
    rw [hid]
    simp only [ia j, and_true]
    refine if_congr ?_ rfl rfl
    fin_cases e <;> simp
  refine ⟨?_, fun j => ?_, funext fun j => ?_, funext fun j => ?_⟩
  · rw [a1, if_pos (by decide)]; rfl
  · rw [a1, if_pos (by decide)]; rfl
  · rw [a1, if_neg (by decide)]
  · rw [a1, if_neg (by decide)]

/-- **[P4.h12.a3.l.h4]** The momenta of the lines `7`, `4`, `2`, `5` of `T_{T,x} Γ`: gluon and quark line at the exact target
momentum. -/
theorem leftT1_moms (h : VertexRoute R o u) (K : Kin th.nf) (l : List (UVSub (vertexLeft f)))
    (L : FullLoop (vertexLeft f)) :
    (leftT1 false f K R l).propMom (7 : Fin 12) L =
        ⟨R.loopCoeff (7 : Fin 12) o * (L o).plus + K.q.plus, K.q.minus, 0⟩ ∧
      (leftT1 false f K R l).propMom (4 : Fin 12) L = ⟨-(R.loopCoeff (2 : Fin 12) u * (L u).plus),
        -(R.loopCoeff (2 : Fin 12) u * (L u).minus), -((R.loopCoeff (2 : Fin 12) u : ℝ) • (L u).perp)⟩ ∧
      (leftT1 false f K R l).propMom (2 : Fin 12) L =
        ⟨R.loopCoeff (7 : Fin 12) o * (L o).plus + R.loopCoeff (2 : Fin 12) u * (L u).plus,
          R.loopCoeff (7 : Fin 12) o * (L o).minus + R.loopCoeff (2 : Fin 12) u * (L u).minus,
          (R.loopCoeff (7 : Fin 12) o : ℝ) • (L o).perp + (R.loopCoeff (2 : Fin 12) u : ℝ) • (L u).perp⟩ ∧
      (leftT1 false f K R l).propMom (5 : Fin 12) L =
        ⟨R.loopCoeff (7 : Fin 12) o * (L o).plus + R.loopCoeff (2 : Fin 12) u * (L u).plus + K.q.plus,
          K.q.minus, 0⟩ := by
  obtain ⟨-, hcu, -, hto, h5, h4⟩ := h.coeffs
  have h4o : R.loopCoeff (4 : Fin 12) o = 0 := by rw [h4, hto, sub_self]
  have h4u : R.loopCoeff (4 : Fin 12) u = -R.loopCoeff (2 : Fin 12) u := by rw [h4, hcu, zero_sub]
  obtain ⟨l7, l5, l4, l2⟩ := leftT1_lsub h K l L
  have hm : ∀ e : Fin 12, (leftT1 false f K R l).propMom e L =
      lineMomentum R K.q e (((leftT1 false f K R l).lsub e).apply L) := fun _ => rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hm, lineMomentum_two _ _ _ h.centre.ne h.centre.all, l7, hcu, h.q7, Kin.q_perp]; simp
  · rw [hm, lineMomentum_two _ _ _ h.centre.ne h.centre.all, l4, h4o, h4u, h.q4, Kin.q_perp]; simp
  · rw [hm, lineMomentum_two _ _ _ h.centre.ne h.centre.all, l2, hto, h.q2, Kin.q_perp]; simp
  · rw [hm, lineMomentum_two _ _ _ h.centre.ne h.centre.all, l5, l5, h5, h5, hto, h.q5, Kin.q_perp]; simp

/-- **[P4.h12.a3.l.h5]** The regulated coefficients [GE.E21a] of the same lines. -/
theorem leftT1_lts (h : VertexRoute R o u) (K : Kin th.nf) (l : List (UVSub (vertexLeft f))) :
    ltCoeff (leftT1 false f K R l) (Pi.single u 1) (7 : Fin 12) = 0 ∧
      ltCoeff (leftT1 false f K R l) (Pi.single u 1) (4 : Fin 12) = -(R.loopCoeff (2 : Fin 12) u : ℂ) ∧
      ltCoeff (leftT1 false f K R l) (Pi.single u 1) (2 : Fin 12) = R.loopCoeff (2 : Fin 12) u ∧
      ltCoeff (leftT1 false f K R l) (Pi.single u 1) (5 : Fin 12) = 0 := by
  have hm := fun L => leftT1_moms h K l L
  have ho : (Pi.single u 1 : Fin (vertexLeft f).g.loops → ℤ) o = 0 := Pi.single_eq_of_ne h.centre.ne _
  refine ⟨?_, ?_, ?_, ?_⟩ <;> unfold ltCoeff <;> dsimp only
  · rw [(hm _).1, (hm _).1]; simp
  · rw [(hm _).2.1, (hm _).2.1]; simp
  · rw [(hm _).2.2.1, (hm _).2.2.1]; simp [ho]
  · rw [(hm _).2.2.2, (hm _).2.2.2]; simp

/-- **[P4.h12.a3.l.h6]** The marks of `T_{T,x} Γ`: the gluon end `9` is K-marked, the target vertex is free. -/
theorem leftT1_marks (f : Fin th.nf) (K : Kin th.nf) (R : MomentumRouting (vertexLeft f)) (l : List (UVSub (vertexLeft f))) :
    (leftT1 false f K R l).gnum (4 : Fin 12) = .feynman ∧ (leftT1 false f K R l).gnum (9 : Fin 12) = .kGluon ∧
      (leftT1 false f K R l).vsub (0 : Fin 5) = MomSub.id _ := by
  let b : Term (vertexLeft f) := { Term.base K R with uvSub := l }
  obtain ⟨-, g4, g9, -, v1⟩ := vertexLeft_region_marks f (.quark (2 : Fin 12) (1 : Fin 12)) b
  exact ⟨g4, g9, v1⟩

set_option maxHeartbeats 3200000 in
/-- **[P4.h12.a3.l.p] The pre-integrand of `T_{T,x} Γ`**, quark flow: a constant times the kernel [P4.h12.a3.k.d1] at
`y = −s ℓ_u⁺/k̂⁺ ≠ 0`. -/
theorem leftT1_preIntegrandD (h : VertexRoute R o u) (K : Kin th.nf) (hpdf : K.pdf = none)
    (l : List (UVSub (vertexLeft f))) {Q pp qm : ℝ}
    (hq : (factorKin K).q = ⟨-pp, qm, 0⟩) (hQ : 2 * pp * qm = Q ^ 2) (hp : pp ≠ 0) (hqm0 : qm ≠ 0)
    (ℓ : LoopMomenta (vertexLeft f)) (m ρ η : ℝ) (ε : ℂ)
    (hy : -(R.loopCoeff (2 : Fin 12) u * (ℓ u).1) / pp ≠ 0) :
    preIntegrandD (leftT1 false f K R l) ⟨Pi.single u 1,
        oneCutMom o u (R.loopCoeff (7 : Fin 12) o) (factorKin K).q.plus ℓ m, -ρ ^ 2, true⟩ η (4 - 2 * ε) =
      virPre (factorKin K) f qm ε * virKer true pp η ((2 * qm)⁻¹ * η) (legDens (K.T.treeQuarkDensity f) pp)
        (-(R.loopCoeff (2 : Fin 12) u * (ℓ u).1) / pp) (R.loopCoeff (7 : Fin 12) o * (ℓ o).1)
        ((R.loopCoeff (7 : Fin 12) o : ℝ) • (ℓ o).2) (pp * -(R.loopCoeff (2 : Fin 12) u * m))
        ((-R.loopCoeff (2 : Fin 12) u : ℝ) • (ℓ u).2) ρ := by
  obtain ⟨c1, -, c2, -, -, -⟩ := h.coeffs
  set κ : ℤ := R.loopCoeff (7 : Fin 12) o with hκ
  set s : ℤ := R.loopCoeff (2 : Fin 12) u with hs
  set t := leftT1 false f K R l with ht
  have hF : t.factorTerm = leftT1 false f (factorKin K) R l := rfl
  have hqp : (factorKin K).q.plus = -pp := by rw [hq]
  have hqm : (factorKin K).q.minus = qm := by rw [hq]
  have hκκ : (κ : ℝ) * κ = 1 := by rcases c1 with e | e <;> rw [e] <;> norm_num
  have hss : (s : ℝ) * s = 1 := by rcases c2 with e | e <;> rw [e] <;> norm_num
  have hssC : (s : ℂ) * s = 1 := by exact_mod_cast hss
  have hκd : pp / (κ : ℝ) = κ * pp := by
    have hk0 : (κ : ℝ) ≠ 0 := left_ne_zero_of_mul_eq_one hκκ
    rw [div_eq_iff hk0]; linear_combination -pp * hκκ
  have hy0 : (ℓ u).1 ≠ 0 := fun e => hy (by rw [e]; simp)
  obtain ⟨g4, g9, hv⟩ := leftT1_marks f K R l
  set ℓ' : LoopMomenta (vertexLeft f) := Function.update ℓ u (m, (ℓ u).2) with hℓ'
  have hP : -(t.route.loopCoeff (7 : Fin 12) o * (t.route.qCoeff (7 : Fin 12) * t.factorTerm.kin.q.plus)) = κ * pp := by
    change -((κ : ℝ) * ((R.qCoeff (7 : Fin 12) : ℝ) * (factorKin K).q.plus)) = _
    rw [h.q7, hqp]; push_cast; ring
  have hL : oneCutMom o u κ (factorKin K).q.plus ℓ m = frameLoops o u ℓ' (ℓ u).2 (κ * pp) (ℓ u).1 := by
    rw [oneCutMom_eq_frameLoops h.centre.ne h.centre.all, hqp, neg_neg, hκd]
  have hline := vertexLeft_preIntegrandD_pair_line_vtx f t rfl hpdf rfl (fun _ => rfl) (fun _ => rfl)
    (by rw [g4]; simp) g9 hv h.centre h.q2 h.q4 (h.q5.trans h.q7.symm)
    (fun L => (leftT1_lsub h K l L).1) (fun L => (leftT1_lsub h K l L).2.1)
    (fun L => congrFun (leftT1_lsub h K l L).2.2.1 u)
    (fun L j => by rw [(leftT1_lsub h K l L).2.2.2])
    (fun L => by
      refine (pairRegionTerm_vsub_plus (Γ := vertexLeft f) _ _ _ (4 : Fin 5) L u).trans ?_
      exact congrArg (fun z : FullLoop (vertexLeft f) => (z u).plus) (MomSub.id_apply L))
    ℓ' (-ρ ^ 2) (4 - 2 * ε) (ℓ u).2 η (ℓ u).1 hy0
  dsimp only at hline
  rw [hP] at hline
  rw [hL]
  refine hline.trans ?_
  rw [Fin.prod_univ_three]
  simp only [vertexLeftLines, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  rw [← feynmanDenom_frameLoops t.factorTerm _ h.centre.ne h.centre.all,
    ← feynmanDenom_frameLoops t.factorTerm _ h.centre.ne h.centre.all,
    ← feynmanDenom_frameLoops t.factorTerm _ h.centre.ne h.centre.all]
  set L := frameLoops o u ℓ' (ℓ u).2 (κ * pp) (ℓ u).1 with hLd
  have Lo : L o = ⟨κ * pp, (ℓ o).1, (ℓ o).2⟩ := by simp [hLd, frameLoops, hℓ', h.centre.ne]
  have Lu : L u = ⟨(ℓ u).1, m, (ℓ u).2⟩ := by simp [hLd, frameLoops, hℓ', h.centre.ne.symm]
  obtain ⟨-, m4, m2, m5⟩ := leftT1_moms h (factorKin K) l L
  obtain ⟨-, t4, t2, t5⟩ := leftT1_lts h (factorKin K) l
  rw [← hF] at m4 m2 m5 t4 t2 t5
  rw [← hs, Lu] at m4
  rw [← hs, ← hκ, Lo, Lu] at m2 m5
  have hkk : (κ : ℝ) * (κ * pp) = pp := by linear_combination pp * hκκ
  have hsm : ‖(s : ℝ) • (ℓ u).2‖ ^ 2 = ‖(ℓ u).2‖ ^ 2 := by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, sq, hss, one_mul]
  have hsm' : ‖(-s : ℝ) • (ℓ u).2‖ ^ 2 = ‖(ℓ u).2‖ ^ 2 := by rw [neg_smul, norm_neg, hsm]
  set X : ℝ := -(s * (ℓ u).1) / pp with hX
  have hXp : X * pp = -(s * (ℓ u).1) := by rw [hX]; field_simp
  have q4 : sqD t.factorTerm ⟨Pi.single u 1, L, -ρ ^ 2, true⟩ (4 : Fin 12) =
      ((2 * X * (pp * -(s * m)) - (‖(ℓ u).2‖ ^ 2 + ρ ^ 2) : ℝ) : ℂ) := by
    unfold sqD
    dsimp only
    rw [m4, t4, neg_sq, sq (s : ℂ), hssC, one_mul, ← ofReal_add]
    refine congrArg _ ?_
    simp only [LC.dot, inner_neg_neg, real_inner_self_eq_norm_sq, hsm]
    linear_combination (2 * (s * m)) * hXp
  have q2 : sqD t.factorTerm ⟨Pi.single u 1, L, -ρ ^ 2, true⟩ (2 : Fin 12) =
      ((2 * (1 - X) * (pp * (κ * (ℓ o).1) - pp * -(s * m)) -
        (‖(κ : ℝ) • (ℓ o).2 - (-s : ℝ) • (ℓ u).2‖ ^ 2 + ρ ^ 2) : ℝ) : ℂ) := by
    unfold sqD
    dsimp only
    rw [m2, t2, sq (s : ℂ), hssC, one_mul, ← ofReal_add]
    refine congrArg _ ?_
    rw [neg_smul, sub_neg_eq_add]
    simp only [LC.dot, real_inner_self_eq_norm_sq]
    linear_combination (2 * (κ * (ℓ o).1 + s * m)) * hkk + (2 * (κ * (ℓ o).1 + s * m)) * hXp
  have q5 : sqD t.factorTerm ⟨Pi.single u 1, L, -ρ ^ 2, true⟩ (5 : Fin 12) = ((-(X * Q ^ 2) : ℝ) : ℂ) := by
    unfold sqD
    dsimp only
    rw [m5, t5, hqp, hqm]
    simp only [LC.dot, inner_zero_left]
    rw [← hQ]
    push_cast
    have hXC : (X : ℂ) * pp = -(s * (ℓ u).1) := by exact_mod_cast hXp
    have hkC : (κ : ℂ) * (κ * pp) = pp := by exact_mod_cast hkk
    linear_combination (2 * qm : ℂ) * hkC + (2 * qm : ℂ) * hXC
  rw [q4, q2, q5]
  -- the numerator
  have hS : ∑ σ ∈ Finset.univ.filter (fun σ : Assign (vertexLeft f) => tgtSpinOnly σ),
      colorFactorD t.factorTerm σ * targetFactor t σ (frameLoops o u (Function.update ℓ' u 0) 0 (κ * pp) 0) 0 *
        DiracModel4.γ (cvec ⟨0, 1, 0⟩) (spin4 ((vertexLeft f).g.field 1) (σ 1).1)
          (spin4 ((vertexLeft f).g.field 0) (σ 0).1) =
      2 * (FR.CF * K.T.treeQuarkDensity f ⟨pp, κ * (ℓ o).1, (κ : ℝ) • (ℓ o).2⟩) := by
    set L0 := frameLoops o u (Function.update ℓ' u 0) 0 (κ * pp) 0 with hL0
    have Lo0 : L0 o = ⟨κ * pp, (ℓ o).1, (ℓ o).2⟩ := by simp [hL0, frameLoops, hℓ', h.centre.ne]
    obtain ⟨g0, g1⟩ := legs_of_vsub h (t := t) rfl hv L0
    rw [← hκ, Lo0] at g0 g1
    dsimp only at g0 g1
    rw [hkk] at g0 g1
    have hS := vL_sum_amp f t t.factorTerm rfl L0 _ g0 g1 ((1 / 2 : ℂ) • D4.γ (cvec ⟨0, 1, 0⟩))
    rw [(sum_handbagAmp_gammaPlus _ _ _).1] at hS
    refine Eq.trans ?_ (congrArg (2 * ·) hS)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Matrix.smul_apply, smul_eq_mul]
    change _ * DiracModel4.γ _ _ _ = 2 * (_ * (_ * DiracModel4.γ _ _ _))
    ring
  have hN : (vertexLeftPairNum f t o u ℓ' (4 - 2 * ε)).eval (((ℓ u).1 : ℝ) : ℂ) =
      nestedPre (factorKin K) f pp qm ε *
        K.T.treeQuarkDensity f ⟨pp, κ * (ℓ o).1, (κ : ℝ) • (ℓ o).2⟩ * (1 - (X : ℂ)) := by
    have hq7 : ((t.route.qCoeff (7 : Fin 12) : ℤ) : ℝ) = 1 := by
      change ((R.qCoeff (7 : Fin 12) : ℤ) : ℝ) = 1
      rw [h.q7]; norm_num
    have hq1 : t.factorTerm.kin.q.plus = -pp := hqp
    have hq2 : t.factorTerm.kin.q.minus = qm := hqm
    unfold vertexLeftPairNum vertexLeftPairConst
    dsimp only
    have hch : t.kin.charge f = (factorKin K).charge f := rfl
    have hsp : photonSplit (4 - 2 * ε) t.factorTerm.kin.projectorP t.factorTerm.kin.q t.kin.Q t.kin.i =
      photonSplit (4 - 2 * ε) (factorKin K).projectorP (factorKin K).q (factorKin K).Q (factorKin K).i := rfl
    rw [hP, hS, hq7, hq1, hq2, hch, hsp]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, one_mul, neg_neg]
    have hXC : (X : ℂ) * pp = -(s * (ℓ u).1) := by exact_mod_cast hXp
    change (_ * ((s : ℝ) : ℂ)) * _ + _ = _
    unfold nestedPre
    push_cast
    generalize (photonSplit (4 - 2 * ε) _ _ _ _).1 = A
    generalize K.T.treeQuarkDensity f _ = dn
    linear_combination (vertexLeftPref f * (2 * (FR.CF * dn)) * (64 * Real.pi ^ 2 *
      ((factorKin K).charge f : ℂ) ^ 2 * I * (A * (2 - (4 - 2 * ε))) * (qm : ℂ) ^ 2)) * hXC
  refine (congrArg (· / _) hN).trans ?_
  have hD := inv_eikonalDenom X hqm0 hQ η
  have h3 : ∀ a b c : ℂ, (a * b * c)⁻¹ = (a * c)⁻¹ * b⁻¹ := fun a b c => by rw [mul_right_comm, mul_inv]
  have hC := nestedPre_mul (factorKin K) f pp hqm0 ε
  unfold virKer legDens
  dsimp only
  rw [hsm', div_eq_mul_inv, h3, hD]
  generalize Model.SM.eikonalProp _ _ _ = ek
  generalize (Model.SM.feynmanDenom true _ η * Model.SM.feynmanDenom true _ η)⁻¹ = D
  generalize K.T.treeQuarkDensity f _ = dn
  linear_combination (dn * (1 - (X : ℂ)) * ek * D) * hC

end Quark

/-- **[P4.h12.a3.l.f1]** The form of `T_{T,x} Γ` left of the cut, quark flow. -/
theorem leftVir_quark (f : Fin th.nf) {R : MomentumRouting (vertexLeft f)} {o u : Fin (vertexLeft f).g.loops}
    (h : VertexRoute R o u) (K : Kin th.nf) (hpdf : K.pdf = none)
    (l : List (UVSub (vertexLeft f))) {Q pp qm : ℝ} (hq : (factorKin K).q = ⟨-pp, qm, 0⟩)
    (hQ : 2 * pp * qm = Q ^ 2) (hp : pp ≠ 0) (hqm : qm ≠ 0) :
    VirForm (leftT1 false f K R l) true o u (7 : Fin 12) (R.loopCoeff (7 : Fin 12) o)
      (R.loopCoeff (2 : Fin 12) u) pp qm (virPre (factorKin K) f qm) (K.T.treeQuarkDensity f) where
  one := by
    have c := vertexLeftQ_oneCut false f { Term.base K R with uvSub := l } h.centre
    exact oneCutLoop_of_mom h.centre.ne h.centre.all (vertexLeft_cutReps f) h.coeffs.1 rfl h.coeffs.2.1 (c.eik o)
      (c.region_hardPlus _ _) (fun L => (leftT1_moms h K l L).1) (fun L => (leftT1_moms h (factorKin K) l L).1)
  loops := by simp [FGraph.loops]
  pdf := hpdf
  pct := rfl
  ons := vertexLeftQ_onShellInsertion_any false f _
  shape := (leftNested_quark f h K hpdf l hq hQ hp).shape
  q := hq
  hb := h.coeffs.2.2.1
  pre := fun ℓ m ρ η ε hy => leftT1_preIntegrandD h K hpdf l hq hQ hp hqm ℓ m ρ η ε hy

/-- **[P4.h12.a3.l.h7]** The momentum of the cut line of `T_{T,x} Γ` left of the cut, both flows. -/
theorem leftT1_mom (a : Bool) (f : Fin th.nf) {R : MomentumRouting (vertexLeftQ a f)}
    {o u : Fin (vertexLeftQ a f).g.loops} (h : LeftRoute a f R o u) (K : Kin th.nf)
    (l : List (UVSub (vertexLeftQ a f))) (L : FullLoop (vertexLeftQ a f)) :
    (leftT1 a f K R l).propMom (7 : Fin 12) L =
      ⟨R.loopCoeff (7 : Fin 12) o * (L o).plus + K.q.plus, K.q.minus, 0⟩ := by
  cases a
  · exact (leftT1_moms ⟨h.centre, h.q2, h.q4, h.q5.trans h.q7, h.q7⟩ K l L).1
  · let b : Term (vertexLeftQ true f) := { Term.base K R with uvSub := l }
    have hC' : Centre (vertexLeftQFrame false f) (antiMirror f b).route 1 o u := centre_antiMirror (t := b) h.centre
    exact (leftT1_moms (f := f) (R := (antiMirror f b).route) ⟨hC', h.q2, h.q4, h.q5.trans h.q7, h.q7⟩ K [] L).1

set_option maxHeartbeats 1600000 in
/-- **[P4.h12.a3.l.f] The form of `T_{T,x} Γ` left of the cut, both flows**; the antiquark graph through its charge mirror. -/
theorem leftVir (a : Bool) (f : Fin th.nf) {R : MomentumRouting (vertexLeftQ a f)}
    {o u : Fin (vertexLeftQ a f).g.loops} (h : LeftRoute a f R o u) (K : Kin th.nf) (hpdf : K.pdf = none)
    (l : List (UVSub (vertexLeftQ a f))) {Q pp qm : ℝ}
    (hq : (factorKin K).q = ⟨-pp, qm, 0⟩) (hQ : 2 * pp * qm = Q ^ 2) (hp : pp ≠ 0) (hqm : qm ≠ 0) :
    VirForm (leftT1 a f K R l) true o u (7 : Fin 12) (R.loopCoeff (7 : Fin 12) o)
      (R.loopCoeff (2 : Fin 12) u) pp qm (virPre (factorKin K) f qm) (flowDensity (!a) K.T f) := by
  cases a
  · exact leftVir_quark f ⟨h.centre, h.q2, h.q4, h.q5.trans h.q7, h.q7⟩ K hpdf l hq hQ hp hqm
  · let b : Term (vertexLeftQ true f) := { Term.base K R with uvSub := l }
    let K' : Kin th.nf := { K with T := cjTarget K.T }
    have hC' : Centre (vertexLeftQFrame false f) (antiMirror f b).route 1 o u := centre_antiMirror (t := b) h.centre
    have c := vertexLeftQ_oneCut true f b h.centre
    have c' := vertexLeftQ_oneCut false f (antiMirror f b) hC'
    have hR : VertexRoute (f := f) (antiMirror f b).route o u := ⟨hC', h.q2, h.q4, h.q5.trans h.q7, h.q7⟩
    have hm : antiMirror f (leftT1 true f K R l) = leftT1 false f K' (antiMirror f b).route [] :=
      antiMirror_region f b 2 1 {0, 3} c c'
    have F := leftVir_quark f hR K' hpdf [] (Q := Q) (pp := pp) (qm := qm) hq hQ hp hqm
    have O : OneCutLoop (leftT1 true f K R l) o u (7 : Fin 12) (R.loopCoeff (7 : Fin 12) o) :=
      oneCutLoop_of_mom h.centre.ne h.centre.all (vertexLeftQ_cutReps true f) h.centre.co rfl h.centre.cu
        (c.eik o) (c.region_hardPlus _ _) (leftT1_mom true f h K l) (leftT1_mom true f h (factorKin K) l)
    refine ⟨O, F.loops, hpdf, rfl, vertexLeftQ_onShellInsertion_any true f _, antiLeft_hardShape f h.centre, hq, F.hb, ?_⟩
    intro ℓ m ρ η ε hy
    set H : HardSplit (vertexLeftQ true f) := ⟨Pi.single u 1, oneCutMom o u (R.loopCoeff (7 : Fin 12) o)
      (leftT1 true f K R l).factorTerm.kin.q.plus ℓ m, -ρ ^ 2, true⟩ with hH
    obtain ⟨g4, g9, -⟩ := leftT1_marks f K' (antiMirror f b).route []
    obtain ⟨c₀, k₀, x₀, hg⟩ := vertexLeft_gluonTermsD_kGluon_vtx f (antiMirror f (leftT1 true f K R l)).factorTerm
      (mirrorSplit H) η (by rw [hm]; exact g4) (by rw [hm]; exact g9)
    have r8 : (leftT1 true f K R l).lsub (8 : Fin 12) = (leftT1 true f K R l).lsub (5 : Fin 12) :=
      region_lsub_pair _ _ b (5 : Fin 12) rfl
    have r6 : (leftT1 true f K R l).lsub (6 : Fin 12) = (leftT1 true f K R l).lsub (2 : Fin 12) :=
      region_lsub_pair _ _ b (2 : Fin 12) rfl
    refine (antiVertexLeft_preIntegrandD_pair_lin f (leftT1 true f K R l) rfl hpdf H η (4 - 2 * ε) c₀ k₀ x₀
      (fun _ => rfl) (fun _ => rfl) r8 r6 (leftT1_lts hR (factorKin K) []).2.2.2 O.lq hg).trans ?_
    rw [hm]
    refine (F.pre ℓ m ρ η ε hy).trans ?_
    rw [show K'.T.treeQuarkDensity f = K.T.treeAntiquarkDensity f from treeQuarkDensity_cj K.T f]
    rfl

/-! ### Every labelling -/

/-- **[P4.h12.a3.l.h8]** The constants of the form: `weight(x)` times Born times [P4.h12.a3.l.d3]. -/
theorem vertexFormConst_virPre (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf) (i : StructFn) {x Q : ℝ} (μ : ℝ)
    (hx : 0 < x) (hQ : 0 < Q) (f : Fin th.nf) {ε : ℂ} (hre : ε.re < 0) :
    vertexFormConst (virPre (factorKin (disKin th ct T i x Q μ)) f (Q ^ 2 / (2 * x * T.Pplus))) (Q ^ 2 / (2 * x * T.Pplus)) ε =
      ((i.weight x : ℂ) * ((th.charge f : ℂ) ^ 2 * (if i = .F1 then 1 / 2 else 1))) * virConst ε := by
  have hP := T.Pplus_pos
  have hqm : 0 < Q ^ 2 / (2 * x * T.Pplus) := by positivity
  obtain ⟨k1, k2⟩ := factorKin_disKin_q_projectorP ct T i x Q μ
  have hB := bornX_eq (factorKin (disKin th ct T i x Q μ)) f (d := 4 - 2 * ε)
    (fun e => by have : ε = 1 := by linear_combination (-1 / 2 : ℂ) * e
                 rw [this] at hre; norm_num at hre) hP hx hqm k2 k1
      (show Q ^ 2 = 2 * (x * T.Pplus) * (Q ^ 2 / (2 * x * T.Pplus)) by field_simp)
  change _ = (i.weight x : ℂ) * ((th.charge f : ℂ) ^ 2 * (if i = .F1 then 1 / 2 else 1)) at hB
  rw [← hB]
  unfold vertexFormConst virPre virConst loopNorm
  push_cast
  ring

/-- **[P4.h12.a3.l.h9]** From the form of the pull-back to the value on the labelling, for a graph with one gluon line. -/
theorem termEvalDBare_of_virForm {Γ : CutGraph th.nf} {σV : Equiv.Perm (Fin Γ.g.nV)} {σH : Equiv.Perm (Fin Γ.g.nH)}
    {vT : Fin Γ.g.nV} {r : Fin Γ.g.nH} {gs : List (Fin Γ.g.nH)} (hG : OneGluonChain Γ vT r gs)
    {A : Finset (Fin Γ.g.nV)} (hvA : vT ∈ A) (hrA : r ∉ hardAttach Γ A) {y z : Fin Γ.g.nH}
    (hyz : (pairOnTargets gs [.quark y z] || (pairCuts gs [.quark y z]).isSome) = true)
    {K : Kin th.nf} (hK : K.pdf = none)
    {t : Term (Γ.relabel σV σH)} (h1 : t.pdfCt = none) (h2 : t.kin = K) {R : MomentumRouting Γ} {l : List (UVSub Γ)}
    (h3 : t.unrelabel = pairRegionTerm (.quark y z) A { Term.base K R with uvSub := l })
    {o u : Fin Γ.g.loops} {hq : Fin Γ.g.nH} {α β : ℤ} {s : Bool} {X qm : ℝ} {C : ℂ → ℂ} {dens : LC → ℂ}
    (F : VirForm (pairRegionTerm (.quark y z) A { Term.base K R with uvSub := l }) s o u hq α β X qm C dens)
    (hX : 0 < X) (hqm : 0 < qm) (hB : LegAmp (legDens dens X))
    (hs : ∀ k, legDens dens X k ≠ 0 → 2 * X * k.1 ≤ ‖k.2‖ ^ 2) {w₀ : ℂ} {C' : ℂ → ℂ}
    (hC : ∀ ε : ℂ, ε.re < 0 → vertexFormConst C qm ε = w₀ * C' ε) {ε : ℂ} (hε : ‖ε‖ < 1) :
    termEvalDBare radialDimReg t ε = ctCoeff t ε * FR.couplingFactor t.kin.μ ε ((Γ.relabel σV σH).g.gPower -
      2 * ctOrderSum (Γ := Γ.relabel σV σH)) * (w₀ * limCont (virU s X (legDens dens X) C') ε) := by
  let S : Fin Γ.g.nH → Fin Γ.g.nH → Prop := fun a b =>
    (pairOnTargets gs [.quark a b] || (pairCuts gs [.quark a b]).isSome) = true
  have hc : PairClass S vT r t.unrelabel := by
    rw [h3]; exact (PairClass.base S vT r _ R l).approx hvA hrA hyz (fun _ h => (List.not_mem_nil h).elim)
  rw [← h3] at F
  exact (F.of_unrelabel h1 fun L lsq η d =>
    hc.preIntegrandD hG (fun _ _ h => h) (by rw [h2]; exact hK) ⟨Pi.single u 1, L, lsq, true⟩ rfl η d).termEvalDBare_eq
      hX hqm hB hs hC hε

attribute [local irreducible] CtGraphs.labellings

/-- **[P4.h12.a3.l] The value of `T_{T,x} Γ` of the vertex left of the cut**, every labelling, both flows, `F₁` and `F₂`. -/
theorem evalD_virLeft_relabel (i : StructFn) (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf) (hT : T.CollinearScaling)
    {x Q : ℝ} (μ : ℝ) (hx : 0 < x) (hx1 : x < 1) (hQ : 0 < Q) (a : Bool) (f : Fin th.nf)
    (σV : Equiv.Perm (Fin (vertexLeftQ a f).g.nV)) (σH : Equiv.Perm (Fin (vertexLeftQ a f).g.nH)) {ε : ℂ} (hε : ‖ε‖ < 1) :
    evalD radialDimReg (Finsupp.linearCombination ℂ
        (approxTerm (Γ := (vertexLeftQ a f).relabel σV σH) (({0, 3} : Finset (Fin (vertexLeftQ a f).g.nV)).map σV.toEmbedding))
        (disExpr th ct T ((vertexLeftQ a f).relabel σV σH) i x Q μ)) ε =
      ((i.weight x : ℂ) * ((th.charge f : ℂ) ^ 2 * (if i = .F1 then 1 / 2 else 1))) *
        (FR.couplingFactor μ ε 2 *
          limCont (virU true (x * T.Pplus) (legDens (flowDensity (!a) T f) (x * T.Pplus)) virConst) ε) := by
  have hI := vertexLeftQ_isDIS a f
  have hP := T.Pplus_pos
  have hX : 0 < x * T.Pplus := mul_pos hx hP
  have hqm : 0 < Q ^ 2 / (2 * x * T.Pplus) := by positivity
  obtain ⟨R', hR'⟩ := exists_routing_relabel hI.1.wf (Nat.succ_pos 4) (vertexQ_qSource a f).1
    (Canon.hasCutWilson_eq_false_of_isDIS hI.1.toIsDISBase) σV σH
  obtain ⟨hcan, -⟩ := canonical_of_routing_relabel hI.1.wf (Nat.succ_pos 4) (vertexQ_qSource a f).1
    (Canon.hasCutWilson_eq_false_of_isDIS hI.1.toIsDISBase) (vertexLeftQ_seenQ a f σV σH) hR'
  obtain ⟨o, u, h⟩ : ∃ o u, LeftRoute a f R'.unrelabel o u := by
    cases a
    · obtain ⟨⟨o, u, hC⟩, q2, q4, q5, q7⟩ := vertexLeft_routing_facts f hcan
      exact ⟨o, u, hC, q2, q4, q5, q7⟩
    · obtain ⟨⟨o, u, hC⟩, q2, q4, q5, q7⟩ := antiVertexLeft_routing_facts f hcan
      exact ⟨o, u, hC, q2, q4, q5, q7⟩
  obtain ⟨-, -, t3, t4⟩ := vertexLeftQ_quarkAttach a f
  obtain ⟨t, l, h1, h2, h3, h4⟩ := evalD_approx_relabel radialDimReg (σV := σV) (σH := σH) {0, 3} t3 t4 ct T i x Q μ hR'
  obtain ⟨k1, -⟩ := factorKin_disKin_q_projectorP ct T i x Q μ
  have F := leftVir a f h (disKin th ct T i x Q μ) rfl l (Q := Q) (pp := x * T.Pplus)
    (qm := Q ^ 2 / (2 * x * T.Pplus)) k1 (by field_simp) hX.ne' hqm.ne'
  have hG := vertexLeftQ_oneGluonChain a f
  have hr : (4 : Fin 12) ∉ hardAttach (vertexLeftQ a f) ({(0 : Fin 5), 3} : Finset (Fin 5)) := by
    cases a <;> simp (config := {decide := true}) [hardAttach]
  have hv := termEvalDBare_of_virForm hG (A := {0, 3}) (Finset.mem_insert_self _ _) hr
    (by rw [pairCuts_singleton]; cases a <;> rfl) rfl h1 h2 h3 F hX hqm
    (legAmp_flow hT (!a) f hX (by simpa using mul_lt_mul_of_pos_right hx1 hP)).1
    (legAmp_flow hT (!a) f hX (by simpa using mul_lt_mul_of_pos_right hx1 hP)).2
    (fun ε hre => vertexFormConst_virPre ct T i μ hx hQ f hre) hε
  refine (congrFun h4 ε).trans (hv.trans ?_)
  have c1 : ctCoeff t ε = 1 := by
    rw [ctCoeff_relabel (vertexLeftQ a f) σV σH t t.unrelabel rfl]
    unfold ctCoeff
    refine Finset.prod_eq_one fun v _ => ?_
    change Fin 5 at v
    cases a <;> fin_cases v <;> rfl
  have c2 : FR.couplingFactor t.kin.μ ε (((vertexLeftQ a f).relabel σV σH).g.gPower -
      2 * ctOrderSum (Γ := (vertexLeftQ a f).relabel σV σH)) = FR.couplingFactor μ ε 2 := by
    rw [couplingFactor_relabel, h2]
    cases a <;> rfl
  rw [c1, c2, one_mul]
  exact mul_left_comm _ _ _

end DISFact.WilsonOne
