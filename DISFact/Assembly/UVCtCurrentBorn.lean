import DISFact.Assembly.AssemblyBornExplicit
import DISFact.Assembly.PartnerIdentityAntiProjectedLimit
import DISFact.Assembly.PartnerIdentityProjectedLimit

/-!
# [R.15a.3.p2.v120]–[R.15a.3.p2.v122] The bare Born handbags and one-cut loop integrals

Rung V10 of [R.15a.3.p2] at `k = 2` (`NOTES/blockers/B62.md`): the `ctCurrent` handbags are the
counterterm coefficient times the order-zero handbags. Here: the pre-integrand of the two bare Born
handbags in the form of [R.15a.3.p2j.h48], and the loop integral of any one-cut handbag as an integral
over the light-front part of the cut momentum.
-/

namespace DISFact.CtGraphs

open DISFact.GE MeasureTheory Filter Topology

variable {nf : ℕ}

/-- **[R.15a.3.p2.v120a]** Chain matrix [GE.E24l] of the bare Born quark handbag at regulated direction `0`. -/
theorem chainMatTD_handbag (f : Fin nf) (k : Kin nf) (R : MomentumRouting (handbag f))
    (H : HardSplit (handbag f)) (hH : H.dir = 0) (η : ℝ) (d : ℂ) (pm : PhotonMode)
    (μT : Fin 6 → Fin 4) :
    chainMatTD (Term.base k R) H η d pm [0, 2, 4] μT =
      ((k.charge f : ℂ) ^ 2) •
        photonChainMat d (cvec k.projectorP) (cvec ((Term.base k R).propMom 2 H.loops)) pm := by
  have hl : ∀ h, ltCoeff (Term.base k R) H.dir h = 0 := by
    intro h; simp [ltCoeff, hH]
  have hins : (Term.base k R).ins = fun _ => 1 := rfl
  have hkin : (Term.base k R).kin = k := rfl
  have hi : innerGluonReps (Γ := handbag f) = [] := by
    simp (config := {decide := true}) [innerGluonReps, gluonReps, List.finRange_succ]
  have ht : tgtGluonReps (Γ := handbag f) = [] := by
    simp (config := {decide := true}) [tgtGluonReps, gluonReps, List.finRange_succ]
  cases pm <;>
  simp (config := {decide := true}) [chainMatTD, hi, ht, chainLineD, chainElemsD, quarkLineD,
    vertexLineD, ctVertexLineD, hins, hkin, matLine, fone, fmul, fsmul, momLine, hl, Canon.isCut,
    findField, Model.SM.lineRule, hList, List.finRange_succ, Chain.sideConj] <;>
  first
  | rw [flatMatD_metric_lT, photonChainMat, smul_smul]
  | rw [flatMatD_momenta_lT, photonChainMat]
  all_goals
    congr 1
    first
    | linear_combination (-(2 - d) * (k.charge f : ℂ) ^ 2) * Complex.I_sq
    | linear_combination (-(k.charge f : ℂ) ^ 2) * Complex.I_sq

/-- **[R.15a.3.p2.v120b]** Chain matrix of the bare Born antiquark handbag (as [R.15a.3.p2.v120a]). -/
theorem chainMatTD_antiHandbagB (f : Fin nf) (k : Kin nf) (R : MomentumRouting (antiHandbagB f))
    (H : HardSplit (antiHandbagB f)) (hH : H.dir = 0) (η : ℝ) (d : ℂ) (pm : PhotonMode)
    (μT : Fin 6 → Fin 4) :
    chainMatTD (Term.base k R) H η d pm [1, 5, 3] μT =
      ((k.charge f : ℂ) ^ 2) •
        photonChainMat d (cvec k.projectorP) (cvec ((Term.base k R).propMom 2 H.loops)) pm := by
  have hl : ∀ h, ltCoeff (Term.base k R) H.dir h = 0 := by
    intro h; simp [ltCoeff, hH]
  have hins : (Term.base k R).ins = fun _ => 1 := rfl
  have hkin : (Term.base k R).kin = k := rfl
  have hi : innerGluonReps (Γ := antiHandbagB f) = [] := by
    simp (config := {decide := true}) [innerGluonReps, gluonReps, List.finRange_succ, FieldKind.dual]
  have ht : tgtGluonReps (Γ := antiHandbagB f) = [] := by
    simp (config := {decide := true}) [tgtGluonReps, gluonReps, List.finRange_succ, FieldKind.dual]
  cases pm <;>
  simp (config := {decide := true}) [chainMatTD, hi, ht, chainLineD, chainElemsD, quarkLineD,
    vertexLineD, ctVertexLineD, hins, hkin, matLine, fone, fmul, fsmul, momLine, hl, Canon.isCut, FieldKind.dual,
    findField, Model.SM.lineRule, hList, List.finRange_succ, Chain.sideConj] <;>
  first
  | rw [flatMatD_metric_lT, photonChainMat, smul_smul]
  | rw [flatMatD_momenta_lT, photonChainMat]
  all_goals
    congr 1
    first
    | linear_combination (-(2 - d) * (k.charge f : ℂ) ^ 2) * Complex.I_sq
    | linear_combination (-(k.charge f : ℂ) ^ 2) * Complex.I_sq

/-- **[R.15a.3.p2.v120c]** The antiquark handbag has no closed loop and the chain `[1, 5, 3]`. -/
theorem antiHandbagB_chain (f : Fin nf) (k : Kin nf) (hk : k.pdf = none)
    (S : MomentumRouting (antiHandbagB f)) :
    openChain (Term.base k S) = some [1, 5, 3] ∧ closedFermionLoops (Γ := antiHandbagB f) = 0 := by
  rw [closedFermionLoops_eq_uncut (Γ := antiHandbagB f) (a := true) rfl]
  simp (config := {decide := true}) [openChain, Term.base, hList, walkQuark, nextQuark, findField,
    List.finRange_succ, List.find?, List.filter, hk, Canon.isCut,
    uncutFermionLoops, FieldKind.dual]

/-- **[R.15a.3.p2.v120d]** The quark handbag has no closed loop and the chain `[0, 2, 4]`. -/
theorem handbag_chain (f : Fin nf) (k : Kin nf) (hk : k.pdf = none)
    (S : MomentumRouting (handbag f)) :
    openChain (Term.base k S) = some [0, 2, 4] ∧ closedFermionLoops (Γ := handbag f) = 0 := by
  rw [closedFermionLoops_eq_uncut (Γ := handbag f) (a := false) rfl]
  simp (config := {decide := true}) [openChain, Term.base, hList, walkQuark, nextQuark, findField,
    List.finRange_succ, List.find?, List.filter, hk, Canon.isCut,
    uncutFermionLoops]

/-- **[R.15a.3.p2.v120] Pre-integrand of the bare Born quark handbag** [GE.E26] at regulated direction `0`:
that of the `ctCurrent` handbag [R.15a.3.p2j.h48]. -/
theorem preIntegrandD_handbag (f : Fin nf) (k : Kin nf) (hk : k.pdf = none)
    (R : MomentumRouting (handbag f)) (H : HardSplit (handbag f)) (hH : H.dir = 0)
    (η : ℝ) (d : ℂ) :
    preIntegrandD (Term.base k R) H η d =
      1 / ((Nat.factorial 3 : ℂ) * (Nat.factorial 6 : ℂ)) * (1 / (4 * Real.pi : ℂ)) *
        ∑ x : Fin 3 × Fin 4 × Fin 4,
          handbagAmp k f ((Term.base k R).vertexMom 0 H.loops)
              (lcNeg ((Term.base k R).vertexMom 1 H.loops)) x *
            (((k.charge f : ℂ) ^ 2) • handbagMat k d ((Term.base k R).propMom 2 H.loops))
              x.2.2 x.2.1 := by
  have hkin : (Term.base k R).kin = k := rfl
  let S : MomentumRouting (antiHandbagB f) := { R with }
  have hfind : (List.finRange (handbag f).g.nV).find?
      (fun v => (handbag f).g.kind v == .target) = some 0 := by
    simp (config := {decide := true}) [List.finRange_succ, List.find?]
  have hM : ∀ μ μ' : Fin 6 → Fin 4,
      (-(photonSplit d k.projectorP k.q k.Q k.i).1) •
          chainMatTD (Term.base k R) H η d .metric [0, 2, 4] μ +
        (photonSplit d k.projectorP k.q k.Q k.i).2 •
          chainMatTD (Term.base k R) H η d .momenta [0, 2, 4] μ' =
      ((k.charge f : ℂ) ^ 2) • handbagMat k d ((Term.base k R).propMom 2 H.loops) := by
    intro μ μ'
    rw [chainMatTD_handbag f k R H hH, chainMatTD_handbag f k R H hH, handbagMat,
      smul_add, smul_smul, smul_smul, smul_smul, smul_smul, mul_comm ((k.charge f : ℂ) ^ 2),
      mul_comm ((k.charge f : ℂ) ^ 2)]
  simp only [preIntegrandD, Term.factorTerm_base, hkin, hk, Option.isSome_none, Bool.false_eq_true, ite_false,
    (handbag_chain f k hk R).1, hfind, (handbag_chain f k hk R).2, List.head?_cons, List.getLast?_cons_cons,
    List.getLast?_singleton, hM, pow_zero, mul_one]
  exact congrArg _ (sum_bornHandbag f (Term.base k R) (Term.base k S) (Term.base k R) (Term.base k S) rfl rfl
    H.loops H.loops (((k.charge f : ℂ) ^ 2) • handbagMat k d ((Term.base k R).propMom 2 H.loops))).1

/-- **[R.15a.3.p2.v120e] Pre-integrand of the bare Born antiquark handbag** (as [R.15a.3.p2.v120]). -/
theorem preIntegrandD_antiHandbagB (f : Fin nf) (k : Kin nf) (hk : k.pdf = none)
    (R : MomentumRouting (antiHandbagB f)) (H : HardSplit (antiHandbagB f)) (hH : H.dir = 0)
    (η : ℝ) (d : ℂ) :
    preIntegrandD (Term.base k R) H η d =
      1 / ((Nat.factorial 3 : ℂ) * (Nat.factorial 6 : ℂ)) * (1 / (4 * Real.pi : ℂ)) *
        ∑ x : Fin 3 × Fin 4 × Fin 4,
          antiHandbagAmp k f ((Term.base k R).vertexMom 0 H.loops)
              (lcNeg ((Term.base k R).vertexMom 1 H.loops)) x *
            (((k.charge f : ℂ) ^ 2) • handbagMat k d ((Term.base k R).propMom 2 H.loops))
              x.2.1 x.2.2 := by
  have hkin : (Term.base k R).kin = k := rfl
  let S : MomentumRouting (handbag f) := { R with }
  have hfind : (List.finRange (antiHandbagB f).g.nV).find?
      (fun v => (antiHandbagB f).g.kind v == .target) = some 0 := by
    simp (config := {decide := true}) [List.finRange_succ, List.find?]
  have hM : ∀ μ μ' : Fin 6 → Fin 4,
      (-(photonSplit d k.projectorP k.q k.Q k.i).1) •
          chainMatTD (Term.base k R) H η d .metric [1, 5, 3] μ +
        (photonSplit d k.projectorP k.q k.Q k.i).2 •
          chainMatTD (Term.base k R) H η d .momenta [1, 5, 3] μ' =
      ((k.charge f : ℂ) ^ 2) • handbagMat k d ((Term.base k R).propMom 2 H.loops) := by
    intro μ μ'
    rw [chainMatTD_antiHandbagB f k R H hH, chainMatTD_antiHandbagB f k R H hH, handbagMat,
      smul_add, smul_smul, smul_smul, smul_smul, smul_smul, mul_comm ((k.charge f : ℂ) ^ 2),
      mul_comm ((k.charge f : ℂ) ^ 2)]
  simp only [preIntegrandD, Term.factorTerm_base, hkin, hk, Option.isSome_none, Bool.false_eq_true, ite_false,
    (antiHandbagB_chain f k hk R).1, hfind, (antiHandbagB_chain f k hk R).2, List.head?_cons,
    List.getLast?_cons_cons, List.getLast?_singleton, hM, pow_zero, mul_one]
  exact congrArg _ (sum_bornHandbag f (Term.base k S) (Term.base k R) (Term.base k S) (Term.base k R) rfl rfl
    H.loops H.loops (((k.charge f : ℂ) ^ 2) • handbagMat k d ((Term.base k R).propMom 2 H.loops))).2

/-- **[R.15a.3.p2.v121a]** A loop integral that reads the loop only through the light-front part of the cut
momentum is the integral over that momentum ([R.15a.3.p2j.h67]; the change of variables in [P4.h7.h32]). -/
theorem integral_of_lfMom {Γ : CutGraph nf} (R : MomentumRouting Γ) (q : LC) (c : Fin Γ.g.nH)
    (j0 : Fin Γ.g.loops) (hj : ∀ j, j = j0)
    (ha : R.loopCoeff c j0 = 1 ∨ R.loopCoeff c j0 = -1) (F : LF.Momentum → ℂ) :
    ∫ ℓ : LoopMomenta Γ, F (lfMom R q c ℓ) = ∫ p, F p := by
  have hs : ((R.loopCoeff c j0 : ℤ) : ℝ) = 1 ∨ ((R.loopCoeff c j0 : ℤ) : ℝ) = -1 := by
    rcases ha with h | h <;> simp [h]
  simp only [lfMom_eq R q c j0 hj]
  rw [integral_comp_affine_loop (ι' := Unit) j0 hj () (fun _ => rfl) (fun ℓ' => F (ℓ' ())) _ hs]
  exact (volume_preserving_funUnique Unit LF.Momentum).integral_comp' F

/-- **[R.15a.3.p2.v121] Loop integral of a bare one-cut handbag**: if the pre-integrand is a function `F d` of
the two target-leg momenta and the cut momentum, the integral of [GE.E29] is `(2π)⁻⁴` times the integral over
the light-front part `p` of the cut momentum of the cut factor times `F` at `k = p − q`, `p` on shell. -/
theorem integral_termEvalDAt_bare {Γ : CutGraph nf} (k : Kin nf) (R : MomentumRouting Γ)
    (hL : Γ.g.loops = 1) (c h0 h1 : Fin Γ.g.nH) (hc : cutReps (Γ := Γ) = [c])
    (ha : ∀ j, R.loopCoeff c j = 1 ∨ R.loopCoeff c j = -1) (heik : ∀ j, eikCoord R j = false)
    (hco : (∀ j, R.loopCoeff h1 j = -R.loopCoeff h0 j) ∧ R.qCoeff h1 = -R.qCoeff h0 ∧
      (∀ j, R.loopCoeff h0 j = R.loopCoeff c j) ∧ R.qCoeff h0 = R.qCoeff c + -1)
    (F : ℂ → LC → LC → LC → ℂ)
    (hF : ∀ (L : FullLoop Γ) (η : ℝ) (d : ℂ), preIntegrandD (Term.base k R) ⟨0, L, 0, true⟩ η d =
      F d ((Term.base k R).vertexMom h0 L) (lcNeg ((Term.base k R).vertexMom h1 L))
        ((Term.base k R).propMom c L)) (η : ℝ) (ε : ℂ) :
    ∫ ℓ, termEvalDAt (Term.base k R) false 0 0 ℓ η ε =
      ((2 * Real.pi : ℂ) ^ 4)⁻¹ * ∫ p : LF.Momentum, (LF.cutFactor p.1 : ℂ) *
        F (4 - 2 * ε) (legMom k.q p) (legMom k.q p) (LF.onShell p) := by
  let j0 : Fin Γ.g.loops := ⟨0, by omega⟩
  have hj : ∀ j, j = j0 := fun j => loop_eq_of_loops_one hL j j0
  obtain ⟨C1, C2, C3, C4⟩ := hco
  rw [← integral_const_mul, ← integral_of_lfMom R k.q c j0 hj (ha j0)]
  refine integral_congr_ae (ae_of_all _ fun ℓ => ?_)
  obtain ⟨m1, m2, m3⟩ := handbag_moms k R c h0 h1 j0 hj hc (ha j0) (heik j0) C1 C2 C3 C4 ℓ
  dsimp only
  rw [termEvalDAt_base_of_oneCut k R c j0 hj hc (ha j0) (heik j0) ℓ η ε, hF, m1, m2, m3,
    lcNeg_lcNeg_eq, show 4 * Γ.g.loops = 4 by omega]
  simp only [legMom, lfMom, mul_one, mul_assoc]

end DISFact.CtGraphs
