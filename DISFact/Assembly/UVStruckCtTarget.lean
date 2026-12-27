import DISFact.Assembly.UVStruckCtLoop
import DISFact.Assembly.UVCtCurrentLimit

/-!
# [R.15a.3.p3.s104]–[R.15a.3.p3.s108] The projected cut-line `ctQuark` graphs at the hard light-front map

The hard map [GE.E14m] of a one-loop, one-cut term whose cut line carries the collinear projection of the loop, and the loop
integral of the residue term of `T_{0}Γ`: `−3! 6!/(4! 8!)` times that of the projected Born handbag.
-/

namespace DISFact.CtStruck

open DISFact.GE DISFact.CtGraphs MeasureTheory

variable {nf : ℕ} {Γ : CutGraph nf} {f : Fin nf} {left anti : Bool} {h0 x1 x2 h3 cl : Fin Γ.g.nH}

/-- **[R.15a.3.p3.s104]** What the hard map [GE.E14m] reads of a one-loop term with cut line `cl`. -/
structure HardTerm (t : Term Γ) (k : Kin nf) (R : MomentumRouting Γ) (cl : Fin Γ.g.nH) (j0 : Fin Γ.g.loops) : Prop where
  route : t.route = R
  kin : t.kin = k
  hp : t.hardPlus = some j0
  pc : plusCoeff t j0 cl = R.loopCoeff cl j0
  pm : ∀ L, t.factorTerm.propMom cl L = lineMomentum R (factorKin k).q cl (fun j => ⟨(L j).plus, 0, 0⟩)
  one : ∀ j, j = j0
  cut : cutReps (Γ := Γ) = [cl]
  a1 : R.loopCoeff cl j0 = 1 ∨ R.loopCoeff cl j0 = -1
  eik : eikCoord R j0 = false
  q1 : R.qCoeff cl = 1

/-- **[R.15a.3.p3.s105] Loop momentum and target legs at the hard map** (as [R.15a.3.p2j.h253]). -/
theorem HardTerm.moms {t : Term Γ} {k : Kin nf} {R : MomentumRouting Γ} {j0 : Fin Γ.g.loops}
    (U : HardTerm t k R cl j0) (hq : k.q.perp = 0) {a0 a1 : Fin Γ.g.nH}
    (C1 : ∀ j, R.loopCoeff a1 j = -R.loopCoeff a0 j) (Q1 : R.qCoeff a1 = -R.qCoeff a0)
    (C3 : ∀ j, R.loopCoeff a0 j = R.loopCoeff cl j) (Q3 : R.qCoeff a0 = R.qCoeff cl + -1) (ℓ : LoopMomenta Γ) :
    (∀ j, ((hardMap t 0 0 ℓ 0).1 j).plus = -(factorKin k).q.plus * R.loopCoeff cl j) ∧
    lineMomentum R k.q a0 (hardMap t 0 0 ℓ 0).1 =
      ⟨-(factorKin k).q.plus, (legMom k.q (lfMom R k.q cl ℓ)).minus, (legMom k.q (lfMom R k.q cl ℓ)).perp⟩ ∧
    lcNeg (lineMomentum R k.q a1 (hardMap t 0 0 ℓ 0).1) =
      ⟨-(factorKin k).q.plus, (legMom k.q (lfMom R k.q cl ℓ)).minus, (legMom k.q (lfMom R k.q cl ℓ)).perp⟩ := by
  have hj := U.one
  have ha := U.a1
  have hq2 := U.q1
  have hr := U.route
  have hkq := U.kin
  have hne : R.loopCoeff cl j0 ≠ 0 := by rcases ha with h | h <;> simp [h]
  have hα : plusCoeff t j0 cl ≠ 0 := by rw [U.pc]; exact_mod_cast hne
  obtain ⟨i, hi⟩ := hardCut_isSome_of_oneCut t cl U.cut j0 hα
  have hasm := lineMomentum_assembleD_of_oneCut t cl j0 hj U.cut (by rw [hr]; exact hne) (by rw [hr]; exact U.eik) 0 ℓ 0
  rw [hr, hkq] at hasm
  simp only [legMom, lfMom]
  rw [← hasm]
  have hP2 : ∀ L, t.factorTerm.propMom ((cutReps (Γ := Γ)).get i) L =
      lineMomentum R (factorKin k).q cl (fun j => ⟨(L j).plus, 0, 0⟩) := by
    intro L
    rw [cutReps_get_of_oneCut cl U.cut i]
    exact U.pm L
  have hpc : plusCoeff t j0 ((cutReps (Γ := Γ)).get i) = R.loopCoeff cl j0 := by
    rw [cutReps_get_of_oneCut cl U.cut i]
    exact U.pc
  have hqFactor : (factorKin k).q.perp = 0 := rfl
  have hs : ∀ (M : Type) [AddCommMonoid M] (g : Fin Γ.g.loops → M), ∑ x, g x = g j0 :=
    fun _ _ g => Fintype.sum_eq_single j0 (fun x h => (h (hj x)).elim)
  refine ⟨fun j => ?_, ?_⟩
  · obtain rfl := (hj j).symm
    unfold hardMap
    simp only [U.hp, hi, hP2, hpc]
    simp only [lineMomentum, lcAdd, zlin, lcZsmul, hs, Function.update_self, hq2, hqFactor]
    rcases ha with h | h <;> simp [h]
  · unfold hardMap
    simp only [U.hp, hi, hP2, hpc]
    simp only [lineMomentum, lcAdd, zlin, lcZsmul, lcNeg, hs, Function.update_self, LC.mk.injEq,
      C1 j0, C3 j0, Q1, Q3, hq2, hqFactor]
    rcases ha with h | h <;>
      simp [h]

/-- **[R.15a.3.p3.s106] Jacobian factor of the hard map** (as [R.15a.3.p2j.h254]). -/
theorem HardTerm.jac {t : Term Γ} {k : Kin nf} {R : MomentumRouting Γ} {j0 : Fin Γ.g.loops}
    (U : HardTerm t k R cl j0) (ℓ : LoopMomenta Γ) :
    (hardMap t 0 0 ℓ 0).2 = Real.pi * (if 0 < (factorKin k).q.minus then 1 else 0) / |(factorKin k).q.minus| *
        |‖(lfMom R k.q cl ℓ).2‖ ^ 2 / 2 * (-((lfMom R k.q cl ℓ).1 ^ 2)⁻¹)| := by
  have hj := U.one
  have ha := U.a1
  have hq2 := U.q1
  have hr := U.route
  have hkq := U.kin
  have hne : R.loopCoeff cl j0 ≠ 0 := by rcases ha with h | h <;> simp [h]
  have hα : plusCoeff t j0 cl ≠ 0 := by rw [U.pc]; exact_mod_cast hne
  obtain ⟨i, hi⟩ := hardCut_isSome_of_oneCut t cl U.cut j0 hα
  have hne' : t.route.loopCoeff cl j0 ≠ 0 := by rw [hr]; exact hne
  have heik : eikCoord t.route j0 = false := by rw [hr]; exact U.eik
  have hasm := lineMomentum_assembleD_of_oneCut t cl j0 hj U.cut hne' heik 0 ℓ 0
  rw [hr, hkq] at hasm
  have hsl := solveLoops_eq_of_oneCut t cl j0 hj U.cut hne' heik
  have hcl : cutLoop t j0 = true := by simp [cutLoop, hsl]
  have hidx : (solveLoops t).idxOf j0 < (cutReps (Γ := Γ)).length := by simp [hsl, U.cut]
  have hs : ∀ (M : Type) [AddCommMonoid M] (g : Fin Γ.g.loops → M), ∑ x, g x = g j0 :=
    fun _ _ g => Fintype.sum_eq_single j0 (fun x h => (h (hj x)).elim)
  have hP2 : ∀ (L : FullLoop Γ) (m : ℝ) (v : EuclideanSpace ℝ (Fin 2)),
      t.factorTerm.propMom ((cutReps (Γ := Γ)).get i) (Function.update L j0 ⟨0, m, v⟩) =
          ⟨(factorKin k).q.plus, (factorKin k).q.minus, (factorKin k).q.perp⟩ := by
    intro L m v
    rw [cutReps_get_of_oneCut cl U.cut i]
    refine (U.pm _).trans ?_
    simp [lineMomentum, lcAdd, zlin, lcZsmul, hs, hq2]
  have hpc : plusCoeff t j0 ((cutReps (Γ := Γ)).get i) = R.loopCoeff cl j0 := by
    rw [cutReps_get_of_oneCut cl U.cut i]
    exact U.pc
  have hlc : t.route.loopCoeff ((cutReps (Γ := Γ)).get i) j0 = R.loopCoeff cl j0 := by
    rw [hr, cutReps_get_of_oneCut cl U.cut i]
  have hsl' : ∀ k', cutSlope t 0 0 (assembleD t 0 0 ℓ 0) j0 k' =
      -(‖(lfMom R k.q cl ℓ).2‖ ^ 2 / (2 * (lfMom R k.q cl ℓ).1) / (lfMom R k.q cl ℓ).1) := by
    intro k'
    rw [cutSlope_of_oneCut t cl j0 hj U.cut hne' heik _ k']
    simp only [cutTarget, hr, hkq, hasm, LF.onShell, LF.onShellMinus, mul_zero, zero_div,
      sub_zero, lfMom]
  have habs : |(R.loopCoeff cl j0 : ℝ)| = 1 := by rcases ha with h | h <;> simp [h]
  unfold hardMap
  simp only [U.hp, hi, hP2, hpc, hlc, hcl, hidx, ↓reduceDIte, hsl', habs, ↓reduceIte]
  have e : ∀ X p : ℝ, -(X / (2 * p) / p) = X / 2 * (-(p ^ 2)⁻¹) := by intro X p; ring
  rw [e]
  ring

/-- **[R.15a.3.p3.s107a]** The approximated residue term: `T_{vT}` of the base term [RG.11] with the rules [GE.E27r]. -/
noncomputable def ctApp (k : Kin nf) (R : MomentumRouting Γ) (vT : Fin Γ.g.nV) (P : PairProj Γ)
    (r : Fin Γ.g.nH → Option (LineRes Γ)) : Term Γ :=
  (addPair P (kGluonsExcept {vT} ∅ (onShellHard (momProj {vT} (Term.base k R))))).withRes r

/-- **[R.15a.3.p3.s107b]** Every loop flows into the target. -/
theorem CtRoute.inflow {R : MomentumRouting Γ} {vT : Fin Γ.g.nV} {a0 a1 : Fin Γ.g.nH}
    (M : CtRoute Γ f anti R vT h0 x1 x2 h3 cl a0 a1) (j : Fin Γ.g.loops) : j ∈ inflowLoops R {vT} := by
  simp only [inflowLoops, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨Γ.g.pair a0, ?_, ?_⟩
  · simp only [hardAttach, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨M.pv0, (congrArg Γ.g.vtx (Γ.g.pair_invol a0)).trans M.v0⟩
  · have e : R.loopCoeff (Γ.g.pair a0) j = -R.loopCoeff a0 j := congrFun (R.pair_loop a0) j
    rw [e, M.l0 j]
    rcases M.pm j with h | h <;> simp [h]

/-- **[R.15a.3.p3.s107c]** The hard substitution [RG.11.d4] on a one-loop graph keeps the plus component only. -/
theorem hardSub_apply_one {R : MomentumRouting Γ} {vT : Fin Γ.g.nV} (hin : ∀ j, j ∈ inflowLoops R {vT}) (L : FullLoop Γ)
    (j0 : Fin Γ.g.loops) (hj : ∀ j, j = j0) :
    ((hardSub R {vT}).comp (MomSub.id Γ)).apply L = fun j => ⟨(L j).plus, 0, 0⟩ := by
  have hs : ∀ (M : Type) [AddCommMonoid M] (g : Fin Γ.g.loops → M), ∑ x, g x = g j0 :=
    fun _ _ g => Fintype.sum_eq_single j0 (fun x h => (h (hj x)).elim)
  have hid : ∀ a b, MomSub.id Γ a b = ⟨1, 1, 1⟩ := by
    intro a b
    rw [hj a, hj b]
    simp [MomSub.id]
  funext j
  rw [hj j]
  simp [MomSub.apply, CompScale.apply, MomSub.comp, hardSub, hin, CompScale.collinear, hid, hs]

/-- **[R.15a.3.p3.s107d]** Line and vertex momenta of the approximated residue term. -/
theorem ctApp_moms {R : MomentumRouting Γ} {vT : Fin Γ.g.nV} {a0 a1 : Fin Γ.g.nH}
    (M : CtRoute Γ f anti R vT h0 x1 x2 h3 cl a0 a1) (k : Kin nf) (P : PairProj Γ)
    (r : Fin Γ.g.nH → Option (LineRes Γ)) (j0 : Fin Γ.g.loops) (hj : ∀ j, j = j0) (L : FullLoop Γ) :
    (ctApp k R vT P r).propMom cl L = lineMomentum R k.q cl (fun j => ⟨(L j).plus, 0, 0⟩) ∧
    (ctApp k R vT P r).vertexMom x2 L = lineMomentum R k.q x2 (fun j => ⟨(L j).plus, 0, 0⟩) ∧
    (ctApp k R vT P r).vertexMom a0 L = lineMomentum R k.q a0 L ∧
    (ctApp k R vT P r).vertexMom a1 L = lineMomentum R k.q a1 L ∧
    (ctApp k R vT P r).vsub vT = MomSub.id _ := by
  have hA := hardSub_apply_one M.inflow L j0 hj
  have h1 : (ctApp k R vT P r).lsub cl = (hardSub R {vT}).comp (MomSub.id Γ) :=
    ite_eq_left ⟨by simpa using M.nc, by simpa using M.npc⟩
  have h2 : (ctApp k R vT P r).vsub (Γ.g.vtx x2) = (hardSub R {vT}).comp (MomSub.id Γ) :=
    ite_eq_right (by simpa using M.n2)
  have h3 : (ctApp k R vT P r).vsub vT = MomSub.id Γ := ite_eq_left (Finset.mem_singleton_self vT)
  refine ⟨?_, ?_, ?_, ?_, h3⟩
  · unfold Term.propMom; rw [h1, hA]; rfl
  · unfold Term.vertexMom; rw [h2, hA]; rfl
  · unfold Term.vertexMom; rw [M.v0, h3, MomSub.id_apply]; rfl
  · unfold Term.vertexMom; rw [M.v1, h3, MomSub.id_apply]; rfl

/-- **[R.15a.3.p3.s107] The approximated residue term at the hard map.** -/
theorem hardTerm_ctApp (S : CtLine Γ f left anti h0 x1 x2 h3 cl) {R : MomentumRouting Γ} {vT : Fin Γ.g.nV}
    {a0 a1 : Fin Γ.g.nH} (M : CtRoute Γ f anti R vT h0 x1 x2 h3 cl a0 a1) (hqc : R.qCoeff cl = 1) (k : Kin nf)
    (P : PairProj Γ) (r : Fin Γ.g.nH → Option (LineRes Γ)) (j0 : Fin Γ.g.loops) (hj : ∀ j, j = j0) :
    HardTerm (ctApp k R vT P r) k R cl j0 where
  route := rfl
  kin := rfl
  hp := by
    have hl : List.finRange Γ.g.loops = [j0] :=
      List.ext_get (by rw [List.length_finRange, List.length_singleton, S.loops]) fun n _ _ =>
        (hj _).trans (hj _).symm
    change targetLoop (Term.base k R) = some j0
    exact targetLoop_of_oneCut_oneLoop _ S.cut hl (by
      change R.loopCoeff cl j0 ≠ 0
      rcases M.pm j0 with h | h <;> simp [h]) (M.eik j0)
  pc := by
    have hs : ∀ (N : Type) [AddCommMonoid N] (g : Fin Γ.g.loops → N), ∑ x, g x = g j0 :=
      fun _ _ g => Fintype.sum_eq_single j0 (fun x h => (h (hj x)).elim)
    have h := fun L => (ctApp_moms M k P r j0 hj L).1
    simp only [plusCoeff, h]
    simp [lineMomentum, lcAdd, zlin, lcZsmul, hs]
  pm := fun L => (ctApp_moms M (factorKin k) P r j0 hj L).1
  one := hj
  cut := S.cut
  a1 := M.pm j0
  eik := M.eik j0
  q1 := hqc

/-- **[R.15a.3.p3.s108a]** Tree density of the flow. -/
noncomputable def flowDens (T : TargetSubgraph nf) (anti : Bool) (f : Fin nf) : LC → ℂ :=
  match anti with
  | false => T.treeQuarkDensity f
  | true => T.treeAntiquarkDensity f

/-- **[R.15a.3.p3.s108b]** The contraction with `γ⁺/2` is the tree density. -/
theorem sum_flowEntry_dens (k : Kin nf) (anti : Bool) (f : Fin nf) (c : ℂ) (A m : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    ∑ x : Fin 3 × Fin 4 × Fin 4, flowAmp anti k f ⟨A, m, v⟩ ⟨A, m, v⟩ x *
        flowEntry anti (c • ((1 / 2 : ℂ) • D4.γ (cvec ⟨0, 1, 0⟩))) x = c * flowDens k.T anti f ⟨A, m, v⟩ := by
  have hg : D4.γ (cvec ⟨0, 1, 0⟩) = gammaPlus := gamma_cvec_n_eq_gammaPlus
  rw [hg]
  cases anti
  · rw [show flowDens k.T false f = k.T.treeQuarkDensity f from rfl, treeQuarkDensity_eq_sum_handbagAmp, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [flowAmp, flowEntry, Matrix.smul_apply, smul_eq_mul]
    ring
  · rw [show flowDens k.T true f = k.T.treeAntiquarkDensity f from rfl, treeAntiquarkDensity_eq_sum_antiHandbagAmp,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [flowAmp, flowEntry, Matrix.smul_apply, smul_eq_mul]
    ring

/-- **[R.15a.3.p3.s108c]** The Dirac projection is linear. -/
theorem projTr_neg_smul (c : ℂ) (N : Matrix (Fin 4) (Fin 4) ℂ) : projTr ((-c) • N) = -projTr (c • N) := by
  rw [projTr_eq_trace, projTr_eq_trace, neg_smul, Matrix.neg_mul, Matrix.trace_neg]

/-- **[R.15a.3.p3.s108] Loop integral of the approximated residue term**: `−3! 6!/(4! 8!)` times that of the projected Born
handbag of the same flow. -/
theorem integral_ctApp (S : CtLine Γ f left anti h0 x1 x2 h3 cl) {R : MomentumRouting Γ} {vT : Fin Γ.g.nV}
    {a0 a1 : Fin Γ.g.nH} (M : CtRoute Γ f anti R vT h0 x1 x2 h3 cl a0 a1) (hqc : R.qCoeff cl = 1) (k : Kin nf)
    (hk : k.pdf = none) (hq : k.q.perp = 0) (hq' : (factorKin k).q.perp = 0) {P : PairProj Γ}
    (hfl : pairFlow P = .quark h0 (Γ.g.pair h3)) (hon : pairOnTargets [h0, x1, x2, h3] [P] = true) (η : ℝ) (ε : ℂ) :
    ∫ ℓ, termEvalDAt (ctApp k R vT P (ctRes left anti x1 x2)) false 0 0 ℓ η ε =
      -ctRatio * (((2 * Real.pi : ℂ) ^ 4)⁻¹ * ∫ p, bornTargetVal k f (flowDens k.T anti f) (4 - 2 * ε) p) := by
  let j0 : Fin Γ.g.loops := ⟨0, by rw [S.loops]; exact one_pos⟩
  have hj : ∀ j, j = j0 := fun j => loop_eq_of_loops_one S.loops j j0
  rw [← integral_const_mul, ← integral_const_mul, ← integral_of_lfMom R k.q cl j0 hj (M.pm j0)]
  refine integral_congr_ae (ae_of_all _ fun ℓ => ?_)
  have U := hardTerm_ctApp S M hqc k P (ctRes left anti x1 x2) j0 hj
  have hα : plusCoeff (ctApp k R vT P (ctRes left anti x1 x2)) j0 cl ≠ 0 := by
    rw [U.pc]; rcases U.a1 with h | h <;> simp [h]
  obtain ⟨b1, b2, b3⟩ := U.moms hq M.l1 M.q1 M.l0 M.q0 ℓ
  have e1 := termEvalDAt_of_oneCut_hardPlus _ cl j0 hj S.cut U.a1 U.eik U.hp hα ℓ η ε
  have hJ := U.jac ℓ
  dsimp only
  rw [e1, hJ]
  generalize hL : (hardMap (ctApp k R vT P (ctRes left anti x1 x2)) 0 0 ℓ 0).1 = L at b1 b2 b3 ⊢
  obtain ⟨-, -, v0, v1, vs⟩ := ctApp_moms M k P (ctRes left anti x1 x2) j0 hj L
  have hcut : lineMomentum R (factorKin k).q cl (fun j => ⟨(L j).plus, 0, 0⟩) = ⟨0, (factorKin k).q.minus, 0⟩ := by
    simp only [b1]
    exact lineMomentum_bornCut R S.loops cl hqc M.pm _ hq'
  have hp : cvec ((ctApp k R vT P (ctRes left anti x1 x2)).factorTerm.vertexMom x2 L) =
      (if anti then (-1 : ℂ) else 1) • cvec ⟨0, (factorKin k).q.minus, 0⟩ := by
    rw [← hcut, ← cvec_lineMomentum_x2 R (factorKin k).q _ M.l2 M.q2]
    exact congrArg cvec (ctApp_moms M (factorKin k) P (ctRes left anti x1 x2) j0 hj L).2.1
  have hpre := preIntegrandD_ctRes_target_flow S M (ctApp k R vT P (ctRes left anti x1 x2)) ⟨0, L, 0, true⟩ rfl η
    (4 - 2 * ε) (fun _ => rfl) rfl _ hp rfl hfl hon hk rfl vs
  have hpre' : preIntegrandD (ctApp k R vT P (ctRes left anti x1 x2)) ⟨0, L, 0, true⟩ η (4 - 2 * ε) =
      1 / ((Nat.factorial 4 : ℂ) * (Nat.factorial 8 : ℂ)) * (1 / (4 * Real.pi : ℂ)) *
      ∑ x : Fin 3 × Fin 4 × Fin 4, flowAmp anti k f
        ⟨-(factorKin k).q.plus, (legMom k.q (lfMom R k.q cl ℓ)).minus, (legMom k.q (lfMom R k.q cl ℓ)).perp⟩
        ⟨-(factorKin k).q.plus, (legMom k.q (lfMom R k.q cl ℓ)).minus, (legMom k.q (lfMom R k.q cl ℓ)).perp⟩ x *
        flowEntry anti (projTr ((-((k.charge f : ℂ) ^ 2)) • handbagMat (factorKin k) (4 - 2 * ε) ⟨0, (factorKin k).q.minus, 0⟩) •
          ((1 / 2 : ℂ) • D4.γ (cvec ⟨0, 1, 0⟩))) x := by
    refine hpre.trans (congrArg _ (Finset.sum_congr rfl fun x _ => congrArg₂ _ ?_ rfl))
    exact congrArg₂ (fun u v => flowAmp anti k f u v x) (v0.trans b2) ((congrArg lcNeg v1).trans b3)
  have h4 : 4 * Γ.g.loops = 4 := by rw [S.loops]
  rw [hpre', sum_flowEntry_dens, projTr_neg_smul, ctRatio_mul, h4, (legMom_target k.q hq _).1,
    (legMom_target k.q hq _).2, bornTargetVal]
  generalize projTr _ = c1
  generalize flowDens k.T anti f _ = c2
  push_cast
  ring

end DISFact.CtStruck
