import DISFact.Assembly.PartnerIdentityProjected

/-!
# Projected values of the `{target, ctQuark}` region terms ([R.15a.3.p2j], B61 step 4)

The pre-integrands [GE.E26e] of `T_{03}Γ_q` (left and right `ctQuark` handbags) in closed form:
the target amplitude at the target-leg momenta contracted with
`tr(Q_f² M̂ γ⁻/2) · (−k²/(k² ± iη)) · γ⁺/2`, `M̂` the projected Born matrix [R.15a.3.p2j.h47] of the
projected cut momentum and `k` the exact momentum of the `ctQuark` lines ([R.15a.3.p2j.h168],
[R.15a.3.p2j.h170]).
-/

namespace DISFact

variable {nf : ℕ}

namespace CtGraphs

open GE

/-- **[R.15a.3.p2j.h178]** `projTr` is linear. -/
theorem projTr_add_smul (a b : ℂ) (M N : Matrix (Fin 4) (Fin 4) ℂ) :
    projTr (a • M + b • N) = a * projTr M + b * projTr N := by
  simp only [projTr, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, add_mul,
    Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]

/-- **[R.15a.3.p2j.h179]** The photon split of `projTr` of the `ctCurrent` hard matrices is
`projTr` of `Q_f²` times the projected Born matrix [R.15a.3.p2j.h47]. -/
theorem projTr_handbagMat (k : Kin nf) (f : Fin nf) (d : ℂ) (v : LC) :
    (-(photonSplit d k.projectorP k.q k.Q k.i).1) *
        projTr (((k.charge f : ℂ) ^ 2) • photonChainMat d (cvec k.projectorP) (cvec v) .metric) +
      (photonSplit d k.projectorP k.q k.Q k.i).2 *
        projTr (((k.charge f : ℂ) ^ 2) • photonChainMat d (cvec k.projectorP) (cvec v) .momenta) =
      projTr (((k.charge f : ℂ) ^ 2) • handbagMat k d v) := by
  rw [handbagMat, smul_add, smul_smul, smul_smul, mul_comm ((k.charge f : ℂ) ^ 2),
    mul_comm ((k.charge f : ℂ) ^ 2), ← smul_smul, ← smul_smul, projTr_add_smul]

/-- **[R.15a.3.p2j.h180]** The `{target, ctQuark}` term of the left `ctQuark` handbag
([GE.15.pex2]): the projection `.quark 6 1` on the projected base term. -/
noncomputable abbrev pairTermLeft (f : Fin nf) (k : Kin nf) (R : MomentumRouting (ctQuarkLeft f)) :
    Term (ctQuarkLeft f) :=
  addPair (.quark 6 1) (kGluonsExcept {0, 3} ∅ (onShellHard (momProj {0, 3} (Term.base k R))))

/-- **[R.15a.3.p2j.h181]** The pieces of `T_{03}Γ` of the left `ctQuark` handbag have closed Lorentz
labels [GE.E24z3] (the two photon labels sit in the hard piece). -/
theorem labelsPaired_ctQuarkLeft (f : Fin nf) (t : Term (ctQuarkLeft f))
    (hins : t.ins = fun _ => 1)
    (hres : ∀ e, t.res e = none) (H : HardSplit (ctQuarkLeft f)) (hH : H.dir = 0) (η : ℝ)
    (pm : PhotonMode) :
    (pairPieceLines t H η pm [0, 6, 2, 4] [(1, 3)] []).all labelsPaired = true := by
  have hl : ∀ h, ltCoeff t H.dir h = 0 := by
    intro h; simp [ltCoeff, hH]
  cases pm <;>
  simp (config := {decide := true}) [pairPieceLines, elemSlice, labelsPaired,
    chainElemsD, quarkLineD, vertexLineD, ctVertexLineD, hins, hres, matLine, fone, fmul, fsmul, momLine,
    hl, Canon.isCut, findField, Model.SM.lineRule, hList, List.finRange_succ, Chain.sideConj,
    gPlusLine]

-- the projected term and the `pairChain` match need extra unfolding
set_option maxHeartbeats 1000000 in
/-- **[R.15a.3.p2j.h182] Pre-integrand of `T_{03}Γ` of the left `ctQuark` handbag** [GE.E26e] at
regulated direction `0`: the target amplitude at the target-leg momenta contracted with
`tr(Q_f² M̂ γ⁻/2) · (−k²/(k² + iη)) · γ⁺/2`, `M̂` the projected Born matrix [R.15a.3.p2j.h47] of
the projected cut momentum, `k` the exact momentum of the line `ctQuark → photon`. -/
theorem preIntegrandD_ctQuarkLeft_pair (f : Fin nf) (k : Kin nf) (hk : k.pdf = none)
    (R : MomentumRouting (ctQuarkLeft f)) (H : HardSplit (ctQuarkLeft f)) (hH : H.dir = 0)
    (η : ℝ) (d : ℂ) :
    preIntegrandD (pairTermLeft f k R) H η d =
      1 / ((Nat.factorial 4 : ℂ) * (Nat.factorial 8 : ℂ)) * (1 / (4 * Real.pi : ℂ)) *
        ∑ x : Fin 3 × Fin 4 × Fin 4,
          handbagAmp k f ((Term.base k R).vertexMom 0 H.loops)
              (lcNeg ((Term.base k R).vertexMom 1 H.loops)) x *
            ((projTr (((k.charge f : ℂ) ^ 2) •
                handbagMat (factorKin k) d ((pairTermLeft f k R).factorTerm.propMom 2 H.loops)) *
              -selfRatio true ((pairTermLeft f k R).factorTerm.propMom 6 H.loops) η) •
              ((2⁻¹ : ℂ) • D4.γ (cvec ⟨0, 1, 0⟩))) x.2.2 x.2.1 := by
  have hmem : pairTermLeft f k R ∈ (approxTerm {0, 3} (Term.base k R)).support := by
    rw [ctQuarkLeft_approxTerm, Finsupp.support_single _ one_ne_zero]
    exact Finset.mem_singleton_self _
  obtain ⟨hch, hT, hcut⟩ := pairChain_ctQuarkLeft_approxTerm f k hk R _ hmem
  have hfind : (List.finRange (ctQuarkLeft f).g.nV).find?
      (fun v => (ctQuarkLeft f).g.kind v == .target) = some 0 := by
    simp (config := {decide := true}) [List.finRange_succ, List.find?]
  have hcl : closedFermionLoops (Γ := ctQuarkLeft f) = 0 := by
    refine closedFermionLoops_of_uncut (a := false) rfl ?_
    simp (config := {decide := true}) [uncutFermionLoops, walkQuark, nextQuark, findField, hList,
      List.finRange_succ, Canon.isCut]
  have hi : innerGluonReps (Γ := ctQuarkLeft f) = [] := by
    simp (config := {decide := true}) [innerGluonReps, gluonReps, List.finRange_succ]
  have ht : tgtGluonReps (Γ := ctQuarkLeft f) = [] := by
    simp (config := {decide := true}) [tgtGluonReps, gluonReps, List.finRange_succ]
  have hv : (pairTermLeft f k R).factorTerm.vertexMom 6 H.loops =
      (pairTermLeft f k R).factorTerm.propMom 6 H.loops :=
    Term.vertexMom_eq_propMom _ 6 (by simp [addPair, kGluonsExcept, onShellHard, momProj,
      Term.base, Term.factorTerm]) H.loops
  have hP : ∀ pm, (pairPieceLines (pairTermLeft f k R).factorTerm H η pm [0, 6, 2, 4] [(1, 3)] []).all
      labelsPaired = true := fun pm => labelsPaired_ctQuarkLeft f _ rfl (fun _ => rfl) H hH η pm
  have hA : ∀ pm a b, pairNestAmpD H d
      (pairPieceLines (pairTermLeft f k R).factorTerm H η pm [0, 6, 2, 4] [(1, 3)] []) a b =
        projTr (((k.charge f : ℂ) ^ 2) • photonChainMat d (cvec (factorKin k).projectorP)
            (cvec ((pairTermLeft f k R).factorTerm.propMom 2 H.loops)) pm) *
          (-selfRatio true ((pairTermLeft f k R).factorTerm.propMom 6 H.loops) η) *
          (2⁻¹ * D4.γ (cvec ⟨0, 1, 0⟩) a b) :=
    fun pm a b => pairNestAmpD_ctQuarkLeft f _ rfl (fun _ => rfl) H hH hv η d pm a b
  have hp4 : (ctQuarkLeft f).g.pair 4 = 1 := rfl
  have e4 : (![7, 4, 5, 6, 1, 2, 3, 0] : Fin 8 → Fin 8) 4 = 1 := rfl
  have hkin : (pairTermLeft f k R).factorTerm.kin = factorKin k := rfl
  have htf : ∀ σ, targetFactor (pairTermLeft f k R) σ H.loops 0 =
      targetFactor (Term.base k R) σ H.loops 0 := by
    intro σ
    refine targetFactor_congr _ _ σ H.loops 0 rfl rfl fun h hh => ?_
    simp only [Term.vertexMom, momProj, addPair, kGluonsExcept, onShellHard]
    split_ifs with hc
    · rfl
    · exact (hc (by rw [Finset.mem_insert]; exact Or.inl hh)).elim
  rw [preIntegrandD_eq_PPD _ hk (List.cons_ne_nil _ _)]
  unfold preIntegrandPPD
  rw [hch, hfind]
  simp only [hT, Bool.false_eq_true, ite_false]
  unfold preIntegrandPPN
  rw [hcut]
  simp only [hi, ht, hcl, hp4, hP, hA, List.map_nil, List.sections, List.append_nil,
    List.map_cons, List.all_cons, List.all_nil, Bool.and_true, ite_true, ↓reduceIte, List.prod_nil, one_mul,
    List.sum_cons, List.sum_nil, add_zero, pow_zero, mul_one, List.head?_cons,
    List.getLast?_cons_cons, List.getLast?_singleton]
  rw [← sum_ctQuarkLeft f k hk R H.loops]
  refine congrArg (HMul.hMul _) (Finset.sum_congr rfl fun σ _ => ?_)
  rw [htf, colorFactorD_factorTerm (pairTermLeft f k R) σ, colorFactorD_congr (pairTermLeft f k R) (Term.base k R) σ rfl, hkin,
    ← projTr_handbagMat (factorKin k)]
  simp only [Matrix.smul_apply, smul_eq_mul, hp4, e4, Matrix.cons_val]
  ring

/-- **[R.15a.3.p2j.h183] Fixed-`η` pre-integrand identity for the projected left terms**: if the
target legs and the projected cut lines carry the same momenta, the pre-integrand of `T_{03}Γ` of
the left `ctQuark` handbag is `−k²/(k² + iη)` times that of `T_{0}Γ` of its `ctCurrent` partner,
up to the ratio of the labelling factors (as [R.15a.3.p2j.h53]). -/
theorem preIntegrandD_pairTermLeft_eq (f : Fin nf) (k : Kin nf) (hk : k.pdf = none)
    (R : MomentumRouting (ctQuarkLeft f)) (R' : MomentumRouting (ctCurrentLeft f))
    (H : HardSplit (ctQuarkLeft f)) (H' : HardSplit (ctCurrentLeft f)) (hH : H.dir = 0)
    (hH' : H'.dir = 0)
    (hm0 : (Term.base k R).vertexMom 0 H.loops = (Term.base k R').vertexMom 0 H'.loops)
    (hm1 : (Term.base k R).vertexMom 1 H.loops = (Term.base k R').vertexMom 1 H'.loops)
    (hcut : (pairTermLeft f k R).factorTerm.propMom 2 H.loops = (addPair (.quark 0 1) (kGluonsExcept {0} ∅
        (onShellHard (momProj {0} (Term.base k R'))))).factorTerm.propMom 2 H'.loops)
    (η : ℝ) (d : ℂ) :
    preIntegrandD (pairTermLeft f k R) H η d =
      (Nat.factorial 3 * Nat.factorial 6 : ℂ) / (Nat.factorial 4 * Nat.factorial 8) *
        (-selfRatio true ((pairTermLeft f k R).factorTerm.propMom 6 H.loops) η) *
          preIntegrandD (addPair (.quark 0 1) (kGluonsExcept {0} ∅
            (onShellHard (momProj {0} (Term.base k R'))))) H' η d := by
  rw [preIntegrandD_ctQuarkLeft_pair f k hk R H hH,
    preIntegrandD_ctCurrentLeft_target f k hk R' H' hH', hm0, hm1, hcut]
  simp only [Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [Nat.factorial, Nat.succ_eq_add_one]
  push_cast
  ring

/-- **[R.15a.3.p2j.h184]** The `{target, ctQuark}` term of the right `ctQuark` handbag
([GE.15.pex5]): the projection `.quark 0 7` on the projected base term. -/
noncomputable abbrev pairTermRight (f : Fin nf) (k : Kin nf) (R : MomentumRouting (ctQuarkRight f)) :
    Term (ctQuarkRight f) :=
  addPair (.quark 0 7) (kGluonsExcept {0, 3} ∅ (onShellHard (momProj {0, 3} (Term.base k R))))

/-- **[R.15a.3.p2j.h185]** The pieces of `T_{03}Γ` of the right `ctQuark` handbag have closed
Lorentz labels [GE.E24z3] (as [R.15a.3.p2j.h181]). -/
theorem labelsPaired_ctQuarkRight (f : Fin nf) (t : Term (ctQuarkRight f))
    (hins : t.ins = fun _ => 1)
    (hres : ∀ e, t.res e = none) (H : HardSplit (ctQuarkRight f)) (hH : H.dir = 0) (η : ℝ)
    (pm : PhotonMode) :
    (pairPieceLines t H η pm [0, 2, 4, 6] [(0, 2)] []).all labelsPaired = true := by
  have hl : ∀ h, ltCoeff t H.dir h = 0 := by
    intro h; simp [ltCoeff, hH]
  cases pm <;>
  simp (config := {decide := true}) [pairPieceLines, elemSlice, labelsPaired,
    chainElemsD, quarkLineD, vertexLineD, ctVertexLineD, hins, hres, matLine, fone, fmul, fsmul, momLine,
    hl, Canon.isCut, findField, Model.SM.lineRule, hList, List.finRange_succ, Chain.sideConj,
    gPlusLine]

/-- **[R.15a.3.p2j.h186]** In `T_{03}Γ` of the right `ctQuark` handbag the `ctQuark` vertex
(in `A`, exact) sees the exact momentum of the line `photon → ctQuark` (an `A`–`H` line), by
conservation [R.15a.3.p2j.h30]. -/
theorem vertexMom_pairTermRight (f : Fin nf) (k : Kin nf) (R : MomentumRouting (ctQuarkRight f))
    (L : FullLoop (ctQuarkRight f)) :
    (pairTermRight f k R).vertexMom 6 L = (pairTermRight f k R).propMom 4 L := by
  have e1 : (pairTermRight f k R).vertexMom 6 L = (Term.base k R).vertexMom 6 L := by
    simp only [Term.vertexMom, momProj, addPair, kGluonsExcept, onShellHard]
    split_ifs with hc
    · rfl
    · exact absurd (by simp) hc
  have e2 : (pairTermRight f k R).propMom 4 L = (Term.base k R).propMom 4 L := by
    simp only [Term.propMom, momProj, addPair, kGluonsExcept, onShellHard]
    split_ifs with hc
    · exact absurd hc (by simp)
    · rfl
  rw [e1, e2, Term.vertexMom_base, propMom_ctQuarkRight_six]

-- the projected term and the `pairChain` match need extra unfolding
set_option maxHeartbeats 1000000 in
/-- **[R.15a.3.p2j.h187] Pre-integrand of `T_{03}Γ` of the right `ctQuark` handbag** [GE.E26e] at
regulated direction `0` (as [R.15a.3.p2j.h182], with [R.15a.3.p2j.h170]): `k` the exact momentum
of the line `photon → ctQuark`, `−k²/(k² − iη)`. -/
theorem preIntegrandD_ctQuarkRight_pair (f : Fin nf) (k : Kin nf) (hk : k.pdf = none)
    (R : MomentumRouting (ctQuarkRight f)) (H : HardSplit (ctQuarkRight f)) (hH : H.dir = 0)
    (η : ℝ) (d : ℂ) :
    preIntegrandD (pairTermRight f k R) H η d =
      1 / ((Nat.factorial 4 : ℂ) * (Nat.factorial 8 : ℂ)) * (1 / (4 * Real.pi : ℂ)) *
        ∑ x : Fin 3 × Fin 4 × Fin 4,
          handbagAmp k f ((Term.base k R).vertexMom 0 H.loops)
              (lcNeg ((Term.base k R).vertexMom 1 H.loops)) x *
            ((projTr (((k.charge f : ℂ) ^ 2) •
                handbagMat (factorKin k) d ((pairTermRight f k R).factorTerm.propMom 2 H.loops)) *
              -selfRatio false ((pairTermRight f k R).factorTerm.propMom 4 H.loops) η) •
              ((2⁻¹ : ℂ) • D4.γ (cvec ⟨0, 1, 0⟩))) x.2.2 x.2.1 := by
  have hmem : pairTermRight f k R ∈ (approxTerm {0, 3} (Term.base k R)).support := by
    rw [ctQuarkRight_approxTerm, Finsupp.support_single _ one_ne_zero]
    exact Finset.mem_singleton_self _
  obtain ⟨hch, hT, hcut⟩ := pairChain_ctQuarkRight_approxTerm f k hk R _ hmem
  have hfind : (List.finRange (ctQuarkRight f).g.nV).find?
      (fun v => (ctQuarkRight f).g.kind v == .target) = some 0 := by
    simp (config := {decide := true}) [List.finRange_succ, List.find?]
  have hcl : closedFermionLoops (Γ := ctQuarkRight f) = 0 := by
    refine closedFermionLoops_of_uncut (a := false) rfl ?_
    simp (config := {decide := true}) [uncutFermionLoops, walkQuark, nextQuark, findField, hList,
      List.finRange_succ, Canon.isCut]
  have hi : innerGluonReps (Γ := ctQuarkRight f) = [] := by
    simp (config := {decide := true}) [innerGluonReps, gluonReps, List.finRange_succ]
  have ht : tgtGluonReps (Γ := ctQuarkRight f) = [] := by
    simp (config := {decide := true}) [tgtGluonReps, gluonReps, List.finRange_succ]
  have hfac : (pairTermRight f k R).factorTerm = pairTermRight f (factorKin k) R := rfl
  have hP : ∀ pm, (pairPieceLines (pairTermRight f k R).factorTerm H η pm [0, 2, 4, 6] [(0, 2)]
      []).all labelsPaired = true := fun pm => labelsPaired_ctQuarkRight f _ rfl (fun _ => rfl) H hH η pm
  have hA : ∀ pm a b, pairNestAmpD H d
      (pairPieceLines (pairTermRight f k R).factorTerm H η pm [0, 2, 4, 6] [(0, 2)] []) a b =
        projTr (((k.charge f : ℂ) ^ 2) • photonChainMat d (cvec (factorKin k).projectorP)
            (cvec ((pairTermRight f k R).factorTerm.propMom 2 H.loops)) pm) *
          (-selfRatio false ((pairTermRight f k R).factorTerm.propMom 4 H.loops) η) *
          (2⁻¹ * D4.γ (cvec ⟨0, 1, 0⟩) a b) :=
    fun pm a b => pairNestAmpD_ctQuarkRight f _ rfl (fun _ => rfl) H hH
      (by rw [hfac]; exact vertexMom_pairTermRight f (factorKin k) R H.loops) η d pm a b
  have hp6 : (ctQuarkRight f).g.pair 6 = 1 := rfl
  have e6 : (![3, 6, 5, 0, 7, 2, 1, 4] : Fin 8 → Fin 8) 6 = 1 := rfl
  have hkin : (pairTermRight f k R).factorTerm.kin = factorKin k := rfl
  have htf : ∀ σ, targetFactor (pairTermRight f k R) σ H.loops 0 =
      targetFactor (Term.base k R) σ H.loops 0 := by
    intro σ
    refine targetFactor_congr _ _ σ H.loops 0 rfl rfl fun h hh => ?_
    simp only [Term.vertexMom, momProj, addPair, kGluonsExcept, onShellHard]
    split_ifs with hc
    · rfl
    · exact (hc (by rw [Finset.mem_insert]; exact Or.inl hh)).elim
  rw [preIntegrandD_eq_PPD _ hk (List.cons_ne_nil _ _)]
  unfold preIntegrandPPD
  rw [hch, hfind]
  simp only [hT, Bool.false_eq_true, ite_false]
  unfold preIntegrandPPN
  rw [hcut]
  simp only [hi, ht, hcl, hp6, hP, hA, List.map_nil, List.sections, List.append_nil,
    List.map_cons, List.all_cons, List.all_nil, Bool.and_true, ite_true, ↓reduceIte,
    List.prod_nil, one_mul, List.sum_cons, List.sum_nil, add_zero, pow_zero, mul_one,
    List.head?_cons, List.getLast?_cons_cons, List.getLast?_singleton]
  rw [← sum_ctQuarkRight f k hk R H.loops]
  refine congrArg (HMul.hMul _) (Finset.sum_congr rfl fun σ _ => ?_)
  rw [htf, colorFactorD_factorTerm (pairTermRight f k R) σ, colorFactorD_congr (pairTermRight f k R) (Term.base k R) σ rfl, hkin,
    ← projTr_handbagMat (factorKin k)]
  simp only [Matrix.smul_apply, smul_eq_mul, hp6, e6, Matrix.cons_val]
  ring

open MeasureTheory in
/-- **[R.15a.3.p2j.h188] Value at fixed light-front variables of a term without free loops**
[GE.E29]: the free-loop integral is over a point, so the value is `(2π)^{−4·loops}` times the cut
Jacobian [GE.E14a], the factor of [GE.E14m] and the pre-integrand at the momenta of [GE.E14m]
(any `hardPlus`; first step of the analogue of [R.15a.3.p2j.h63] for `T_{03}Γ`). -/
theorem termEvalDAt_of_isEmpty {Γ : CutGraph nf} (t : Term Γ) [IsEmpty (FreeLoop t)]
    (dir : Fin Γ.g.loops → ℤ) (lsq : ℝ) (ℓ : LoopMomenta Γ) (η : ℝ) (ε : ℂ) :
    termEvalDAt t false dir lsq ℓ η ε =
      ((2 * Real.pi : ℂ) ^ (4 * Γ.g.loops))⁻¹ * (cutJac t ℓ : ℂ) *
        (((hardMap t dir lsq ℓ 0).2 : ℂ) *
          preIntegrandD t ⟨dir, (hardMap t dir lsq ℓ 0).1, lsq, true⟩ η (4 - 2 * ε)) := by
  rw [termEvalDAt]
  simp only [Bool.false_eq_true, if_false, mul_one]
  rw [LF.minusValue_of_isEmpty]

end CtGraphs

end DISFact
