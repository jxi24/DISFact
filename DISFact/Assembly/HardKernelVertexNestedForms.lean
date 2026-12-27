import DISFact.Assembly.HardKernelVertexNested
import DISFact.Assembly.HardKernelVertexRegionForms

/-!
# [P4.h13.reg.g2] The nested term left of the cut has the nested kernel

`T_{T} T_{T,3} Γ` on `vertexLeftQ a f`: the gluon is K-marked at the hard end, the pair projection stands behind
vertex `3`. With `k̂ = (k̂⁺, 0, 0)` the lines `4`, `2` keep the loop momentum, the line `5` sees its plus component
only. The numerator `1/n·l` cancels ([R.15a.3.p2.v97d]) and leaves `k̂⁺ − l⁺`.
-/

namespace DISFact.HardKernelReal

open MeasureTheory Complex _root_.DISFact.GE _root_.DISFact.CtGraphs
open scoped ComplexConjugate

variable {th : QCDTheory}

/-- **[P4.h13.reg.g2.d1]** The nested term `T_{T} T_{T,3} Γ` left of the cut, UV entries free. -/
noncomputable abbrev leftT01 (a : Bool) (f : Fin th.nf) (K : Kin th.nf) (R : MomentumRouting (vertexLeftQ a f))
    (l : List (UVSub (vertexLeftQ a f))) : Term (vertexLeftQ a f) :=
  pairRegionTerm (.quark (0 : Fin 12) (1 : Fin 12)) {0}
    (pairRegionTerm (.quark (2 : Fin 12) (1 : Fin 12)) {0, 3} { Term.base K R with uvSub := l })

/-- **[P4.h13.reg.g2.d2]** The nested term right of the cut. -/
noncomputable abbrev rightT01 (a : Bool) (f : Fin th.nf) (K : Kin th.nf) (R : MomentumRouting (vertexRightQ a f))
    (l : List (UVSub (vertexRightQ a f))) : Term (vertexRightQ a f) :=
  pairRegionTerm (.quark (0 : Fin 12) (1 : Fin 12)) {0}
    (pairRegionTerm (.quark (0 : Fin 12) (3 : Fin 12)) {0, 3} { Term.base K R with uvSub := l })

/-- **[P4.h13.reg.g2.d3]** The constant of the nested pre-integrand; `pp = k̂⁺`, `qm = q̂⁻`. -/
noncomputable def nestedPre (K : Kin th.nf) (f : Fin th.nf) (pp qm : ℝ) (ε : ℂ) : ℂ :=
  vertexLeftPref f * (2 * FR.CF) * (64 * Real.pi ^ 2 * (K.charge f : ℂ) ^ 2 * I *
    ((photonSplit (4 - 2 * ε) K.projectorP K.q K.Q K.i).1 * (2 - (4 - 2 * ε))) * (qm : ℂ) ^ 2) * pp

section Quark

variable {f : Fin th.nf} {R : MomentumRouting (vertexLeft f)} {o u : Fin (vertexLeft f).g.loops}

/-- **[P4.h13.reg.g2.h1]** The line substitutions of the nested term on the lines `7`, `5`, `4`, `2`. -/
theorem leftT01_lsub (h : VertexRoute R o u) (K : Kin th.nf) (l : List (UVSub (vertexLeft f)))
    (L : FullLoop (vertexLeft f)) :
    ((leftT01 false f K R l).lsub (7 : Fin 12)).apply L o = ⟨(L o).plus, 0, 0⟩ ∧
      (∀ j, ((leftT01 false f K R l).lsub (5 : Fin 12)).apply L j = ⟨(L j).plus, 0, 0⟩) ∧
      ((leftT01 false f K R l).lsub (4 : Fin 12)).apply L u = L u ∧
      ((leftT01 false f K R l).lsub (2 : Fin 12)).apply L u = L u ∧
      ((leftT01 false f K R l).lsub (2 : Fin 12)).apply L o = ⟨(L o).plus, 0, 0⟩ := by
  let b : Term (vertexLeft f) := { Term.base K R with uvSub := l }
  obtain ⟨io, iu, ia⟩ := vertexLeft_inflow f b.route h.centre
  have hid : ∀ e L, (b.lsub e).apply L = L := fun e L => MomSub.id_apply L
  have a1 : ∀ (e : Fin 12) L j, ((pairRegionTerm (Γ := vertexLeft f) (.quark (2 : Fin 12) (1 : Fin 12)) {0, 3} b).lsub e).apply L j =
      if (e = 5 ∨ e = 7 ∨ e = 8 ∨ e = 11) then LC.collinearProj (L j) else L j := by
    intro e L j
    rw [pairRegionTerm_lsub_apply, hid]
    simp only [ia j, and_true]
    refine if_congr ?_ rfl rfl
    fin_cases e <;> simp
  have a2 : ∀ (e : Fin 12) L j, ((leftT01 false f K R l).lsub e).apply L j =
      if ((vertexLeft f).g.vtx e ∉ ({0} : Finset (Fin 5)) ∧
        (vertexLeft f).g.vtx ((vertexLeft f).g.pair e) ∉ ({0} : Finset (Fin 5))) ∧
          j ∈ inflowLoops b.route {0} then
        LC.collinearProj (if (e = 5 ∨ e = 7 ∨ e = 8 ∨ e = 11) then LC.collinearProj (L j) else L j)
      else if (e = 5 ∨ e = 7 ∨ e = 8 ∨ e = 11) then LC.collinearProj (L j) else L j := by
    intro e L j
    refine (pairRegionTerm_lsub_apply (Γ := vertexLeft f) _ _ _ e L j).trans ?_
    rw [a1]
    rfl
  refine ⟨(a2 7 L o).trans (collinearProj_ite _ _ (by simp) _),
    fun j => (a2 5 L j).trans (collinearProj_ite _ _ (by simp) _), ?_, ?_, ?_⟩
  · rw [a2, ite_eq_right fun h => iu h.2]; rfl
  · rw [a2, ite_eq_right fun h => iu h.2]; rfl
  · rw [a2, ite_eq_left ⟨by simp, io⟩]; rfl

/-- **[P4.h13.reg.g2.h2]** The momenta of the lines `7`, `4`, `2`, `5` of the nested term. -/
theorem leftT01_moms (h : VertexRoute R o u) (K : Kin th.nf) (l : List (UVSub (vertexLeft f)))
    (L : FullLoop (vertexLeft f)) :
    (leftT01 false f K R l).propMom (7 : Fin 12) L =
        ⟨R.loopCoeff (7 : Fin 12) o * (L o).plus + K.q.plus, K.q.minus, 0⟩ ∧
      (leftT01 false f K R l).propMom (4 : Fin 12) L = ⟨-(R.loopCoeff (2 : Fin 12) u * (L u).plus),
        -(R.loopCoeff (2 : Fin 12) u * (L u).minus), -((R.loopCoeff (2 : Fin 12) u : ℝ) • (L u).perp)⟩ ∧
      (leftT01 false f K R l).propMom (2 : Fin 12) L =
        ⟨R.loopCoeff (7 : Fin 12) o * (L o).plus + R.loopCoeff (2 : Fin 12) u * (L u).plus,
          R.loopCoeff (2 : Fin 12) u * (L u).minus, (R.loopCoeff (2 : Fin 12) u : ℝ) • (L u).perp⟩ ∧
      (leftT01 false f K R l).propMom (5 : Fin 12) L =
        ⟨R.loopCoeff (7 : Fin 12) o * (L o).plus + R.loopCoeff (2 : Fin 12) u * (L u).plus + K.q.plus,
          K.q.minus, 0⟩ := by
  obtain ⟨-, hcu, -, hto, h5, h4⟩ := h.coeffs
  have h4o : R.loopCoeff (4 : Fin 12) o = 0 := by rw [h4, hto, sub_self]
  have h4u : R.loopCoeff (4 : Fin 12) u = -R.loopCoeff (2 : Fin 12) u := by rw [h4, hcu, zero_sub]
  obtain ⟨l7, l5, l4, l2, l2o⟩ := leftT01_lsub h K l L
  have hm : ∀ e : Fin 12, (leftT01 false f K R l).propMom e L =
      lineMomentum R K.q e (((leftT01 false f K R l).lsub e).apply L) := fun _ => rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hm, lineMomentum_two _ _ _ h.centre.ne h.centre.all, l7, hcu, h.q7, Kin.q_perp]; simp
  · rw [hm, lineMomentum_two _ _ _ h.centre.ne h.centre.all, l4, h4o, h4u, h.q4, Kin.q_perp]; simp
  · rw [hm, lineMomentum_two _ _ _ h.centre.ne h.centre.all, l2, l2o, hto, h.q2, Kin.q_perp]; simp
  · rw [hm, lineMomentum_two _ _ _ h.centre.ne h.centre.all, l5, l5, h5, h5, hto, h.q5, Kin.q_perp]; simp

/-- **[P4.h13.reg.g2.h3]** The regulated coefficients [GE.E21a] of the same lines. -/
theorem leftT01_lts (h : VertexRoute R o u) (K : Kin th.nf) (l : List (UVSub (vertexLeft f))) :
    ltCoeff (leftT01 false f K R l) (Pi.single u 1) (7 : Fin 12) = 0 ∧
      ltCoeff (leftT01 false f K R l) (Pi.single u 1) (4 : Fin 12) = -(R.loopCoeff (2 : Fin 12) u : ℂ) ∧
      ltCoeff (leftT01 false f K R l) (Pi.single u 1) (2 : Fin 12) = R.loopCoeff (2 : Fin 12) u ∧
      ltCoeff (leftT01 false f K R l) (Pi.single u 1) (5 : Fin 12) = 0 := by
  have hm := fun L => leftT01_moms h K l L
  refine ⟨?_, ?_, ?_, ?_⟩ <;> unfold ltCoeff <;> dsimp only
  · rw [(hm _).1, (hm _).1]; simp
  · rw [(hm _).2.1, (hm _).2.1]; simp
  · rw [(hm _).2.2.1, (hm _).2.2.1]; simp
  · rw [(hm _).2.2.2, (hm _).2.2.2]; simp

/-- **[P4.h13.reg.g2.h4]** The marks of the nested term: the gluon end `9` is K-marked, the target vertex is free. -/
theorem leftT01_marks (f : Fin th.nf) (K : Kin th.nf) (R : MomentumRouting (vertexLeft f))
    (l : List (UVSub (vertexLeft f))) :
    (leftT01 false f K R l).gnum (4 : Fin 12) = .feynman ∧ (leftT01 false f K R l).gnum (9 : Fin 12) = .kGluon ∧
      (leftT01 false f K R l).vsub (0 : Fin 5) = MomSub.id _ := by
  let b : Term (vertexLeft f) := { Term.base K R with uvSub := l }
  obtain ⟨-, g4, g9, -, v1⟩ := vertexLeft_region_marks f (.quark (2 : Fin 12) (1 : Fin 12)) b
  obtain ⟨g0, -, -, v0, -⟩ := vertexLeft_region_marks f (.quark (0 : Fin 12) (1 : Fin 12))
    (pairRegionTerm (.quark (2 : Fin 12) (1 : Fin 12)) {0, 3} b)
  exact ⟨(congrFun g0 4).trans g4, (congrFun g0 9).trans g9, v0.trans v1⟩

/-- **[P4.h13.reg.g2.h5]** The target legs of a term with free target vertex, at loop momenta with `κ ℓ_o = k`. -/
theorem legs_of_vsub (h : VertexRoute R o u) {t : Term (vertexLeft f)} (hr : t.route = R)
    (hv : t.vsub (0 : Fin 5) = MomSub.id _) (L : FullLoop (vertexLeft f)) :
    t.vertexMom (0 : Fin 12) L = ⟨R.loopCoeff (7 : Fin 12) o * (L o).plus, R.loopCoeff (7 : Fin 12) o * (L o).minus,
        (R.loopCoeff (7 : Fin 12) o : ℝ) • (L o).perp⟩ ∧
      t.vertexMom (1 : Fin 12) L = lcNeg ⟨R.loopCoeff (7 : Fin 12) o * (L o).plus,
        R.loopCoeff (7 : Fin 12) o * (L o).minus, (R.loopCoeff (7 : Fin 12) o : ℝ) • (L o).perp⟩ := by
  subst hr
  obtain ⟨-, hcu, -⟩ := h.coeffs
  obtain ⟨a0, a1, q0, q1⟩ := vertexLeft_target_coeffs f t.route
  have e0 : (vertexLeft f).g.vtx (0 : Fin 12) = (0 : Fin 5) := rfl
  have e1 : (vertexLeft f).g.vtx (1 : Fin 12) = (0 : Fin 5) := rfl
  constructor
  · rw [Term.vertexMom, e0, hv, MomSub.id_apply, lineMomentum_two _ _ _ h.centre.ne h.centre.all, a0, a0, q0, h.q7, hcu]
    simp
  · rw [Term.vertexMom, e1, hv, MomSub.id_apply, lineMomentum_two _ _ _ h.centre.ne h.centre.all, a1, a1, q1, h.q7, hcu]
    simp [lcNeg]

/-- **[P4.h13.reg.g2.h6]** The one-cut momenta [P4.h13.reg.e9.d2] in the frame of [R.15a.3.p2.v91a]. -/
theorem oneCutMom_eq_frameLoops {nf : ℕ} {Γ : CutGraph nf} {o u : Fin Γ.g.loops} (hne : o ≠ u)
    (all : ∀ j, j = o ∨ j = u) (a : ℤ) (qp : ℝ) (ℓ : LoopMomenta Γ) (m : ℝ) :
    oneCutMom o u a qp ℓ m =
      frameLoops o u (Function.update ℓ u (m, (ℓ u).2)) (ℓ u).2 (-qp / a) (ℓ u).1 := by
  funext j
  rcases all j with rfl | rfl
  · simp [oneCutMom, frameLoops, hne]
  · simp [oneCutMom, frameLoops, hne.symm]

set_option maxHeartbeats 3200000 in
/-- **[P4.h13.reg.g2.a] The pre-integrand of the nested term**, quark flow: constant times target density times the
nested kernel at `X = −s ℓ_u⁺/k̂⁺`, for `X ≠ 0`. -/
theorem leftT01_preIntegrandD (h : VertexRoute R o u) (K : Kin th.nf) (hpdf : K.pdf = none)
    (l : List (UVSub (vertexLeft f))) {Q pp qm : ℝ}
    (hq : (factorKin K).q = ⟨-pp, qm, 0⟩) (hQ : 2 * pp * qm = Q ^ 2) (hp : pp ≠ 0)
    (ℓ : LoopMomenta (vertexLeft f)) (m ρ η : ℝ) (ε : ℂ)
    (hy : -(R.loopCoeff (2 : Fin 12) u * (ℓ u).1) / pp ≠ 0) :
    preIntegrandD (leftT01 false f K R l) ⟨Pi.single u 1,
        oneCutMom o u (R.loopCoeff (7 : Fin 12) o) (factorKin K).q.plus ℓ m, -ρ ^ 2, true⟩ η (4 - 2 * ε) =
      nestedPre (factorKin K) f pp qm ε *
        K.T.treeQuarkDensity f ⟨pp, R.loopCoeff (7 : Fin 12) o * (ℓ o).1, (R.loopCoeff (7 : Fin 12) o : ℝ) • (ℓ o).2⟩ *
          nestedM true Q (-(R.loopCoeff (2 : Fin 12) u * (ℓ u).1) / pp) (‖(ℓ u).2‖ ^ 2 + ρ ^ 2) η
            (pp * -(R.loopCoeff (2 : Fin 12) u * m)) := by
  obtain ⟨c1, -, c2, -, -, -⟩ := h.coeffs
  set κ : ℤ := R.loopCoeff (7 : Fin 12) o with hκ
  set s : ℤ := R.loopCoeff (2 : Fin 12) u with hs
  set t := leftT01 false f K R l with ht
  have hF : t.factorTerm = leftT01 false f (factorKin K) R l := rfl
  have hqp : (factorKin K).q.plus = -pp := by rw [hq]
  have hqm : (factorKin K).q.minus = qm := by rw [hq]
  have hκκ : (κ : ℝ) * κ = 1 := by rcases c1 with e | e <;> rw [e] <;> norm_num
  have hss : (s : ℝ) * s = 1 := by rcases c2 with e | e <;> rw [e] <;> norm_num
  have hssC : (s : ℂ) * s = 1 := by exact_mod_cast hss
  have hκd : pp / (κ : ℝ) = κ * pp := by
    have hk0 : (κ : ℝ) ≠ 0 := left_ne_zero_of_mul_eq_one hκκ
    rw [div_eq_iff hk0]; linear_combination -pp * hκκ
  have hy0 : (ℓ u).1 ≠ 0 := fun e => hy (by rw [e]; simp)
  obtain ⟨g4, g9, hv⟩ := leftT01_marks f K R l
  set ℓ' : LoopMomenta (vertexLeft f) := Function.update ℓ u (m, (ℓ u).2) with hℓ'
  have hP : -(t.route.loopCoeff (7 : Fin 12) o * (t.route.qCoeff (7 : Fin 12) * t.factorTerm.kin.q.plus)) = κ * pp := by
    change -((κ : ℝ) * ((R.qCoeff (7 : Fin 12) : ℝ) * (factorKin K).q.plus)) = _
    rw [h.q7, hqp]; push_cast; ring
  have hL : oneCutMom o u κ (factorKin K).q.plus ℓ m = frameLoops o u ℓ' (ℓ u).2 (κ * pp) (ℓ u).1 := by
    rw [oneCutMom_eq_frameLoops h.centre.ne h.centre.all, hqp, neg_neg, hκd]
  have hline := vertexLeft_preIntegrandD_pair_line_vtx f t rfl hpdf rfl (fun _ => rfl) (fun _ => rfl)
    (by rw [g4]; simp) g9 hv h.centre h.q2 h.q4 (h.q5.trans h.q7.symm)
    (fun L => (leftT01_lsub h K l L).1) (fun L => (leftT01_lsub h K l L).2.1)
    (fun L => (leftT01_lsub h K l L).2.2.1)
    (fun L j => by
      rcases h.centre.all j with rfl | rfl
      · rw [(leftT01_lsub h K l L).2.2.2.2]
      · rw [(leftT01_lsub h K l L).2.2.2.1])
    (fun L => by
      refine (pairRegionTerm_vsub_plus (Γ := vertexLeft f) _ _ _ (4 : Fin 5) L u).trans
        ((pairRegionTerm_vsub_plus (Γ := vertexLeft f) _ _ _ (4 : Fin 5) L u).trans ?_)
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
  obtain ⟨-, m4, m2, m5⟩ := leftT01_moms h (factorKin K) l L
  obtain ⟨-, t4, t2, t5⟩ := leftT01_lts h (factorKin K) l
  rw [← hF] at m4 m2 m5 t4 t2 t5
  rw [← hs, Lu] at m4
  rw [← hs, ← hκ, Lo, Lu] at m2 m5
  have hkk : (κ : ℝ) * (κ * pp) = pp := by linear_combination pp * hκκ
  have hsm : ‖(s : ℝ) • (ℓ u).2‖ ^ 2 = ‖(ℓ u).2‖ ^ 2 := by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, sq, hss, one_mul]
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
      ((2 * X * (pp * -(s * m)) - (‖(ℓ u).2‖ ^ 2 + ρ ^ 2) - 2 * (pp * -(s * m)) : ℝ) : ℂ) := by
    unfold sqD
    dsimp only
    rw [m2, t2, sq (s : ℂ), hssC, one_mul, ← ofReal_add]
    refine congrArg _ ?_
    simp only [LC.dot, real_inner_self_eq_norm_sq, hsm]
    linear_combination (2 * (s * m)) * hXp + 2 * (s * m) * hkk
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
  simp only [nestedM, ite_true, nestedMinus, div_eq_mul_inv, mul_inv]
  ring

end Quark

/-- **[P4.h13.reg.g2.b]** The nested form left of the cut, quark flow. -/
theorem leftNested_quark (f : Fin th.nf) {R : MomentumRouting (vertexLeft f)} {o u : Fin (vertexLeft f).g.loops}
    (h : VertexRoute R o u) (K : Kin th.nf) (hpdf : K.pdf = none)
    (l : List (UVSub (vertexLeft f))) {Q pp qm : ℝ} (hq : (factorKin K).q = ⟨-pp, qm, 0⟩)
    (hQ : 2 * pp * qm = Q ^ 2) (hp : pp ≠ 0) :
    NestedForm (leftT01 false f K R l) true o u (7 : Fin 12) (R.loopCoeff (7 : Fin 12) o)
      (R.loopCoeff (2 : Fin 12) u) Q pp qm (nestedPre (factorKin K) f pp qm) (K.T.treeQuarkDensity f) where
  one := by
    have c := (vertexLeftQ_oneCut false f { Term.base K R with uvSub := l } h.centre).region
      (.quark (2 : Fin 12) (1 : Fin 12)) {0, 3}
    exact oneCutLoop_of_mom h.centre.ne h.centre.all (vertexLeft_cutReps f) h.coeffs.1 rfl h.coeffs.2.1 (c.eik o)
      (c.region_hardPlus _ _) (fun L => (leftT01_moms h K l L).1) (fun L => (leftT01_moms h (factorKin K) l L).1)
  loops := by simp [FGraph.loops]
  pdf := hpdf
  pct := rfl
  ons := vertexLeftQ_onShellInsertion_any false f _
  shape := (hardShape_of_hardDirs R _ u h.hardDirs_eq (fun _ _ => eikCoord_false R (by
      intro e; change Fin 12 at e; fin_cases e <;> exact fun hk => by cases hk) _) (by
      refine find?_eq_some_of_unique (List.mem_finRange _) ?_ fun i _ hi => ?_
      · simp [eikCoord_false R (by intro e; change Fin 12 at e; fin_cases e <;> exact fun hk => by cases hk)]
      · by_contra hn
        simp [Pi.single_eq_of_ne hn] at hi))
  q := hq
  hb := h.coeffs.2.2.1
  pre := fun ℓ m ρ η ε _ hy => leftT01_preIntegrandD h K hpdf l hq hQ hp ℓ m ρ η ε hy

/-- **[P4.h13.reg.g2.h7]** The momentum of the cut line of the nested term left of the cut, both flows. -/
theorem leftT01_mom (a : Bool) (f : Fin th.nf) {R : MomentumRouting (vertexLeftQ a f)}
    {o u : Fin (vertexLeftQ a f).g.loops} (h : LeftRoute a f R o u) (K : Kin th.nf)
    (l : List (UVSub (vertexLeftQ a f))) (L : FullLoop (vertexLeftQ a f)) :
    (leftT01 a f K R l).propMom (7 : Fin 12) L =
      ⟨R.loopCoeff (7 : Fin 12) o * (L o).plus + K.q.plus, K.q.minus, 0⟩ := by
  cases a
  · exact (leftT01_moms ⟨h.centre, h.q2, h.q4, h.q5.trans h.q7, h.q7⟩ K l L).1
  · let b : Term (vertexLeftQ true f) := { Term.base K R with uvSub := l }
    have hC' : Centre (vertexLeftQFrame false f) (antiMirror f b).route 1 o u := centre_antiMirror (t := b) h.centre
    exact (leftT01_moms (f := f) (R := (antiMirror f b).route) ⟨hC', h.q2, h.q4, h.q5.trans h.q7, h.q7⟩ K [] L).1

set_option maxHeartbeats 1600000 in
/-- **[P4.h13.reg.g2] The nested form left of the cut, both flows**; the antiquark graph through its charge mirror. -/
theorem leftNested (a : Bool) (f : Fin th.nf) {R : MomentumRouting (vertexLeftQ a f)}
    {o u : Fin (vertexLeftQ a f).g.loops} (h : LeftRoute a f R o u) (K : Kin th.nf) (hpdf : K.pdf = none)
    (l : List (UVSub (vertexLeftQ a f))) {Q pp qm : ℝ}
    (hq : (factorKin K).q = ⟨-pp, qm, 0⟩) (hQ : 2 * pp * qm = Q ^ 2) (hp : pp ≠ 0) :
    NestedForm (leftT01 a f K R l) true o u (7 : Fin 12) (R.loopCoeff (7 : Fin 12) o)
      (R.loopCoeff (2 : Fin 12) u) Q pp qm (nestedPre (factorKin K) f pp qm) (flowDensity (!a) K.T f) := by
  cases a
  · exact leftNested_quark f ⟨h.centre, h.q2, h.q4, h.q5.trans h.q7, h.q7⟩ K hpdf l hq hQ hp
  · let b : Term (vertexLeftQ true f) := { Term.base K R with uvSub := l }
    let b₁ : Term (vertexLeftQ true f) := pairRegionTerm (.quark (2 : Fin 12) (1 : Fin 12)) {0, 3} b
    let K' : Kin th.nf := { K with T := cjTarget K.T }
    have hC' : Centre (vertexLeftQFrame false f) (antiMirror f b).route 1 o u := centre_antiMirror (t := b) h.centre
    have c := vertexLeftQ_oneCut true f b h.centre
    have c' := vertexLeftQ_oneCut false f (antiMirror f b) hC'
    have hR : VertexRoute (f := f) (antiMirror f b).route o u := ⟨hC', h.q2, h.q4, h.q5.trans h.q7, h.q7⟩
    have hm1 : antiMirror f b₁ = pairRegionTerm (.quark (2 : Fin 12) (1 : Fin 12)) {0, 3} (antiMirror f b) :=
      antiMirror_region f b 2 1 {0, 3} c c'
    have hm : antiMirror f (leftT01 true f K R l) = leftT01 false f K' (antiMirror f b).route [] :=
      (antiMirror_region f b₁ 0 1 {0} (c.region _ _) (by rw [hm1]; exact c'.region _ _)).trans
        (congrArg (pairRegionTerm (.quark (0 : Fin 12) (1 : Fin 12)) {0}) hm1)
    have F := leftNested_quark f hR K' hpdf [] (Q := Q) (pp := pp) (qm := qm) hq hQ hp
    have O : OneCutLoop (leftT01 true f K R l) o u (7 : Fin 12) (R.loopCoeff (7 : Fin 12) o) :=
      oneCutLoop_of_mom h.centre.ne h.centre.all (vertexLeftQ_cutReps true f) h.centre.co rfl h.centre.cu
        (c.eik o) ((c.region _ _).region_hardPlus _ _) (leftT01_mom true f h K l)
        (leftT01_mom true f h (factorKin K) l)
    refine ⟨O, F.loops, hpdf, rfl, vertexLeftQ_onShellInsertion_any true f _, antiLeft_hardShape f h.centre, hq, F.hb, ?_⟩
    intro ℓ m ρ η ε hε hy
    set H : HardSplit (vertexLeftQ true f) := ⟨Pi.single u 1, oneCutMom o u (R.loopCoeff (7 : Fin 12) o)
      (leftT01 true f K R l).factorTerm.kin.q.plus ℓ m, -ρ ^ 2, true⟩ with hH
    obtain ⟨g4, g9, -⟩ := leftT01_marks f K' (antiMirror f b).route []
    obtain ⟨c₀, k₀, x₀, hg⟩ := vertexLeft_gluonTermsD_kGluon_vtx f (antiMirror f (leftT01 true f K R l)).factorTerm
      (mirrorSplit H) η (by rw [hm]; exact g4) (by rw [hm]; exact g9)
    have r8 : (leftT01 true f K R l).lsub (8 : Fin 12) = (leftT01 true f K R l).lsub (5 : Fin 12) :=
      region_lsub_pair _ _ b₁ (5 : Fin 12) (region_lsub_pair _ _ b (5 : Fin 12) rfl)
    have r6 : (leftT01 true f K R l).lsub (6 : Fin 12) = (leftT01 true f K R l).lsub (2 : Fin 12) :=
      region_lsub_pair _ _ b₁ (2 : Fin 12) (region_lsub_pair _ _ b (2 : Fin 12) rfl)
    refine (antiVertexLeft_preIntegrandD_pair_lin f (leftT01 true f K R l) rfl hpdf H η (4 - 2 * ε) c₀ k₀ x₀
      (fun _ => rfl) (fun _ => rfl) r8 r6 (leftT01_lts hR (factorKin K) []).2.2.2 O.lq hg).trans ?_
    rw [hm]
    refine (F.pre ℓ m ρ η ε hε hy).trans ?_
    rw [show K'.T.treeQuarkDensity f = K.T.treeAntiquarkDensity f from treeQuarkDensity_cj K.T f]
    rfl

end DISFact.HardKernelReal
