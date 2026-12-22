import DISFact.Assembly.PartnerIdentityAntiLift
import DISFact.Assembly.PartnerIdentityProjectedR

/-!
# Projected antiquark handbag matrices (B63)
-/

namespace DISFact

open GE

namespace CtGraphs

variable {nf : ℕ}

/-- **[R.15a.3.p2m.h58]** The projected left antiquark handbag contracts its
Born hard matrix with the outer counterterm ratio and `γ⁺/2`. -/
theorem pairNestAmpD_antiCtQuarkLeft (f : Fin nf) (t : Term (antiCtQuarkLeft f))
    (hins : t.ins = fun _ => 1)
    (hres : ∀ e, t.res e = none) (H : HardSplit (antiCtQuarkLeft f)) (hH : H.dir = 0)
    (hv : t.vertexMom 7 H.loops = t.propMom 3 H.loops) (η : ℝ) (d : ℂ) (pm : PhotonMode)
    (a b : Fin 4) :
    pairNestAmpD H d (pairPieceLines t H η pm [1, 5, 3, 7] [(0, 2)] []) a b =
      (∑ u : Fin 4, ∑ v : Fin 4,
          (((t.kin.charge f : ℂ) ^ 2) •
            photonChainMat d (cvec t.kin.projectorP) (cvec (t.propMom 2 H.loops)) pm) u v *
          (2⁻¹ * D4.γ (cvec ⟨1, 0, 0⟩) v u)) *
        (-selfRatio true (t.propMom 3 H.loops) η) *
          (2⁻¹ * D4.γ (cvec ⟨0, 1, 0⟩) a b) := by
  have hD : D4.γ = DiracModel4.γ := rfl
  have hQ : -(Complex.I * (t.kin.charge f : ℂ) * (Complex.I * (t.kin.charge f : ℂ))) =
      (t.kin.charge f : ℂ) ^ 2 := by
    linear_combination (-(t.kin.charge f : ℂ) ^ 2) * Complex.I_sq
  have hM1 : ∀ v : Fin 4 → ℂ,
      (-(Complex.I * (t.kin.charge f : ℂ) * (Complex.I * (t.kin.charge f : ℂ))) * (2 - d)) •
        DiracModel4.γ v = ((t.kin.charge f : ℂ) ^ 2) • photonChainMat d (cvec t.kin.projectorP) v .metric := by
    intro v; rw [hQ, photonChainMat, smul_smul]
  have hM2 : ∀ v : Fin 4 → ℂ,
      (-(Complex.I * (t.kin.charge f : ℂ) * (Complex.I * (t.kin.charge f : ℂ)))) •
        (DiracModel4.γ (cvec t.kin.projectorP) * DiracModel4.γ v * DiracModel4.γ (cvec t.kin.projectorP)) =
        ((t.kin.charge f : ℂ) ^ 2) • photonChainMat d (cvec t.kin.projectorP) v .momenta := by
    intro v; rw [hQ, photonChainMat]
  have hl : ∀ h, ltCoeff t H.dir h = 0 := by
    intro h; simp [ltCoeff, hH]
  have hsq : sqD t H 3 = (LC.dot (t.propMom 3 H.loops) (t.propMom 3 H.loops) : ℂ) := by
    simp [sqD, hl]
  have hk : DiracModel4.γ (cvec (t.propMom 3 H.loops)) * DiracModel4.γ (cvec (t.propMom 3 H.loops))
      * DiracModel4.γ (cvec ⟨0, 1, 0⟩) =
      (LC.dot (t.propMom 3 H.loops) (t.propMom 3 H.loops) : ℂ) • DiracModel4.γ (cvec ⟨0, 1, 0⟩) := by
    rw [DiracModel4.slash_mul_self, g_cvec, smul_mul_assoc, one_mul]
  cases pm <;>
  conv_lhs => simp (config := {decide := true}) [pairNestAmpD, pairPieceLines, elemSlice,
    chainElemsD, quarkLineD, vertexLineD, ctVertexLineD, hins, hres, matLine, fone, fmul, fsmul, momLine,
    hl, Canon.isCut, findField, Model.SM.lineRule, hList, List.finRange_succ, Chain.sideConj,
    gPlusLine, hv, hsq, FieldKind.dual]
  all_goals first
    | rw [flatMatD_metric_lT, flatMatD_vec3_lT', hM1]
    | rw [flatMatD_momenta_lT, flatMatD_vec3_lT', hM2]
  all_goals
    rw [hk, smul_smul, Matrix.smul_apply, smul_eq_mul]
    simp only [selfRatio, hD, div_eq_mul_inv]
    ring_nf
    simp only [Complex.I_sq]
    ring

/-- **[R.15a.3.p2m.h59]** The projected right antiquark handbag contracts its
Born hard matrix with the outer counterterm ratio and `γ⁺/2`. -/
theorem pairNestAmpD_antiCtQuarkRight (f : Fin nf) (t : Term (antiCtQuarkRight f))
    (hins : t.ins = fun _ => 1)
    (hres : ∀ e, t.res e = none) (H : HardSplit (antiCtQuarkRight f)) (hH : H.dir = 0)
    (hv : t.vertexMom 7 H.loops = t.propMom 7 H.loops) (η : ℝ) (d : ℂ) (pm : PhotonMode)
    (a b : Fin 4) :
    pairNestAmpD H d (pairPieceLines t H η pm [1, 7, 5, 3] [(1, 3)] []) a b =
      (∑ u : Fin 4, ∑ v : Fin 4,
          (((t.kin.charge f : ℂ) ^ 2) •
            photonChainMat d (cvec t.kin.projectorP) (cvec (t.propMom 2 H.loops)) pm) u v *
          (2⁻¹ * D4.γ (cvec ⟨1, 0, 0⟩) v u)) *
        (-selfRatio false (t.propMom 7 H.loops) η) *
          (2⁻¹ * D4.γ (cvec ⟨0, 1, 0⟩) a b) := by
  have hD : D4.γ = DiracModel4.γ := rfl
  have hQ : -(Complex.I * (t.kin.charge f : ℂ) * (Complex.I * (t.kin.charge f : ℂ))) =
      (t.kin.charge f : ℂ) ^ 2 := by
    linear_combination (-(t.kin.charge f : ℂ) ^ 2) * Complex.I_sq
  have hM1 : ∀ v : Fin 4 → ℂ,
      (-(Complex.I * (t.kin.charge f : ℂ) * (Complex.I * (t.kin.charge f : ℂ))) * (2 - d)) •
        DiracModel4.γ v = ((t.kin.charge f : ℂ) ^ 2) • photonChainMat d (cvec t.kin.projectorP) v .metric := by
    intro v; rw [hQ, photonChainMat, smul_smul]
  have hM2 : ∀ v : Fin 4 → ℂ,
      (-(Complex.I * (t.kin.charge f : ℂ) * (Complex.I * (t.kin.charge f : ℂ)))) •
        (DiracModel4.γ (cvec t.kin.projectorP) * DiracModel4.γ v * DiracModel4.γ (cvec t.kin.projectorP)) =
        ((t.kin.charge f : ℂ) ^ 2) • photonChainMat d (cvec t.kin.projectorP) v .momenta := by
    intro v; rw [hQ, photonChainMat]
  have hl : ∀ h, ltCoeff t H.dir h = 0 := by
    intro h; simp [ltCoeff, hH]
  have hsq : sqD t H 7 = (LC.dot (t.propMom 7 H.loops) (t.propMom 7 H.loops) : ℂ) := by
    simp [sqD, hl]
  cases pm <;>
  conv_lhs => simp (config := {decide := true}) [pairNestAmpD, pairPieceLines, elemSlice,
    chainElemsD, quarkLineD, vertexLineD, ctVertexLineD, hins, hres, matLine, fone, fmul, fsmul, momLine,
    hl, Canon.isCut, findField, Model.SM.lineRule, hList, List.finRange_succ, Chain.sideConj,
    gPlusLine, hv, hsq, FieldKind.dual]
  all_goals first
    | rw [flatMatD_metric_lT, flatMatD_vec3_lT, hM1]
    | rw [flatMatD_momenta_lT, flatMatD_vec3_lT, hM2]
  all_goals
    rw [gPlus_mul_slash_self, smul_smul, Matrix.smul_apply, smul_eq_mul]
    simp only [selfRatio, hD, div_eq_mul_inv]
    ring_nf
    simp only [Complex.I_sq]
    ring

/-- **[R.15a.3.p2m.h71]** The left antiquark target projection contracts the hard trace with `γ⁺/2`. -/
theorem pairSpin_sum_antiCtCurrentLeft (f : Fin nf) (t : Term (antiCtCurrentLeft f))
    (hins : t.ins = fun _ => 1) (L : FullLoop (antiCtCurrentLeft f)) (η : ℝ)
    (M : Matrix (Fin 4) (Fin 4) ℂ) (μT : Fin 6 → Fin 4) :
    ∑ u : Fin 4, ∑ v : Fin 4, M u v * pairSpinFactor t L η
        (Function.update (Function.update μT 3 u) ((antiCtCurrentLeft f).g.pair 1) v)
        (pairFlow (.quark 0 1)) =
      (projTr M • ((2⁻¹ : ℂ) • D4.γ (cvec ⟨0, 1, 0⟩))) (μT 0) (μT 1) := by
  have hp1 : (antiCtCurrentLeft f).g.pair 1 = 4 := rfl
  have hps : ∀ sp : Fin 6 → Fin 4, pairSpinFactor t L η sp (pairFlow (.quark 0 1)) =
      (2⁻¹ * D4.γ (cvec ⟨1, 0, 0⟩) (sp 4) (sp 3)) * (2⁻¹ * D4.γ (cvec ⟨0, 1, 0⟩) (sp 0) (sp 1)) := by
    intro sp
    simp (config := {decide := true}) [pairSpinFactor, pairFlow, quarkLineMat, hins, FieldKind.dual]
  rw [hp1]
  simp only [hps, projTr, Matrix.smul_apply, smul_eq_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  simp (config := {decide := true})
  ring

set_option maxHeartbeats 2000000 in
/-- **[R.15a.3.p2m.h73]** The projected left current counterterm pre-integrand for the antiquark target. -/
theorem preIntegrandD_antiCtCurrentLeft_target (f : Fin nf) (k : Kin nf) (hk : k.pdf = none)
    (R : MomentumRouting (antiCtCurrentLeft f)) (H : HardSplit (antiCtCurrentLeft f)) (hH : H.dir = 0)
    (η : ℝ) (d : ℂ) :
    preIntegrandD (addPair (.quark 0 1) (kGluonsExcept {0} ∅
        (onShellHard (momProj {0} (Term.base k R))))) H η d =
      1 / ((Nat.factorial 3 : ℂ) * (Nat.factorial 6 : ℂ)) * (1 / (4 * Real.pi : ℂ)) *
        ∑ x : Fin 3 × Fin 4 × Fin 4,
          antiHandbagAmp k f ((Term.base k R).vertexMom 0 H.loops)
              (lcNeg ((Term.base k R).vertexMom 1 H.loops)) x *
            (projTr (((k.charge f : ℂ) ^ 2) • handbagMat (factorKin k) d ((addPair (.quark 0 1)
                (kGluonsExcept {0} ∅ (onShellHard (momProj {0} (Term.base k R))))).factorTerm.propMom 2
                  H.loops)) • ((2⁻¹ : ℂ) • D4.γ (cvec ⟨0, 1, 0⟩))) x.2.1 x.2.2 := by
  obtain ⟨Rother, _, _⟩ := routing_antiCtCurrentRight f
  have hc0 := (openChain_antiCtCurrent f k hk R Rother).1
  have hc : openChain { addPair (.quark 0 1) (kGluonsExcept {0} ∅
      (onShellHard (momProj {0} (Term.base k R)))) with pairProj := [] } =
        some [1, 5, 3] :=
    (openChain_congr _ (Term.base k R) rfl rfl).trans hc0
  have hT : pairOnTargets (Γ := antiCtCurrentLeft f) [1, 5, 3] [.quark 0 1] = true := rfl
  have hp : (addPair (.quark 0 1) (kGluonsExcept {0} ∅
      (onShellHard (momProj {0} (Term.base k R))))).pairProj = [.quark 0 1] := rfl
  have hch : pairChain (addPair (.quark 0 1) (kGluonsExcept {0} ∅
      (onShellHard (momProj {0} (Term.base k R))))) = some [1, 5, 3] := by
    simp only [pairChain, hp, hc, hT, List.isEmpty_cons, Bool.true_or, ite_true, Bool.false_eq_true,
      ite_false]
  have hfind : (List.finRange (antiCtCurrentLeft f).g.nV).find?
      (fun v => (antiCtCurrentLeft f).g.kind v == .target) = some 0 := by
    simp (config := {decide := true}) [List.finRange_succ]
  have hcl := (cut_data_antiCtCurrent f).1
  have hM := pairHardMatD_antiCtCurrentLeft f (addPair (.quark 0 1) (kGluonsExcept {0} ∅
      (onShellHard (momProj {0} (Term.base k R))))).factorTerm rfl (fun _ => rfl) H hH η d
  have hMM : ∀ μ μ' : Fin 6 → Fin 4,
      (-(photonSplit d (addPair (.quark 0 1) (kGluonsExcept {0} ∅ (onShellHard (momProj {0} (Term.base k R))))).factorTerm.kin.projectorP (addPair (.quark 0 1) (kGluonsExcept {0} ∅ (onShellHard (momProj {0} (Term.base k R))))).factorTerm.kin.q
          (addPair (.quark 0 1) (kGluonsExcept {0} ∅ (onShellHard (momProj {0} (Term.base k R))))).factorTerm.kin.Q (addPair (.quark 0 1) (kGluonsExcept {0} ∅ (onShellHard (momProj {0} (Term.base k R))))).factorTerm.kin.i).1) • pairHardMatD (addPair (.quark 0 1)
          (kGluonsExcept {0} ∅ (onShellHard (momProj {0} (Term.base k R))))).factorTerm H η d .metric
          [1, 5, 3] μ +
        (photonSplit d (addPair (.quark 0 1) (kGluonsExcept {0} ∅ (onShellHard (momProj {0} (Term.base k R))))).factorTerm.kin.projectorP (addPair (.quark 0 1) (kGluonsExcept {0} ∅ (onShellHard (momProj {0} (Term.base k R))))).factorTerm.kin.q
          (addPair (.quark 0 1) (kGluonsExcept {0} ∅ (onShellHard (momProj {0} (Term.base k R))))).factorTerm.kin.Q (addPair (.quark 0 1) (kGluonsExcept {0} ∅ (onShellHard (momProj {0} (Term.base k R))))).factorTerm.kin.i).2 • pairHardMatD (addPair (.quark 0 1)
          (kGluonsExcept {0} ∅ (onShellHard (momProj {0} (Term.base k R))))).factorTerm H η d .momenta
          [1, 5, 3] μ' =
      ((k.charge f : ℂ) ^ 2) • handbagMat (factorKin k) d ((addPair (.quark 0 1) (kGluonsExcept {0} ∅
        (onShellHard (momProj {0} (Term.base k R))))).factorTerm.propMom 2 H.loops) := by
    intro μ μ'
    rw [hM, hM, handbagMat, smul_add, smul_smul, smul_smul, smul_smul, smul_smul,
      mul_comm ((k.charge f : ℂ) ^ 2), mul_comm ((k.charge f : ℂ) ^ 2)]
    rfl
  rw [preIntegrandD_eq_PPD _ hk (List.cons_ne_nil _ _)]
  unfold preIntegrandPPD
  rw [hch, hfind]
  simp only [hp, hT, ite_true]
  unfold preIntegrandPPT
  rw [← sum_antiCtCurrentLeft f k hk R H.loops]
  simp only [hp, hcl, pow_zero, mul_one, List.head?_cons, List.getLast?_cons_cons,
    List.getLast?_singleton]
  refine congrArg (HMul.hMul _) (Finset.sum_congr rfl fun σ _ => ?_)
  have htf : ∀ σ, targetFactor (addPair (.quark 0 1) (kGluonsExcept {0} ∅
      (onShellHard (momProj {0} (Term.base k R))))) σ H.loops 0 =
      targetFactor (Term.base k R) σ H.loops 0 := by
    intro σ
    refine targetFactor_congr _ _ σ H.loops 0 rfl rfl fun h hh => ?_
    simp only [Term.vertexMom, momProj, addPair, kGluonsExcept, onShellHard, Finset.mem_singleton]
    rw [if_pos hh]
  rw [htf, colorFactorD_congr _ (Term.base k R) σ rfl]
  refine congrArg (HMul.hMul (colorFactorD (Term.base k R) σ *
    targetFactor (Term.base k R) σ H.loops 0)) ?_
  rw [hMM]
  exact pairSpin_sum_antiCtCurrentLeft f _ rfl _ _ _ _

/-- **[R.15a.3.p2m.h75]** The extended projection of the left antiquark quark counterterm. -/
noncomputable abbrev antiPairTermLeft (f : Fin nf) (k : Kin nf) (R : MomentumRouting (antiCtQuarkLeft f)) :
    Term (antiCtQuarkLeft f) :=
  addPair (.quark 6 1) (kGluonsExcept {0, 3} ∅ (onShellHard (momProj {0, 3} (Term.base k R))))

/-- **[R.15a.3.p2m.h77]** The left antiquark pair pieces have closed Lorentz labels. -/
theorem labelsPaired_antiCtQuarkLeft (f : Fin nf) (t : Term (antiCtQuarkLeft f))
    (hins : t.ins = fun _ => 1)
    (hres : ∀ e, t.res e = none) (H : HardSplit (antiCtQuarkLeft f)) (hH : H.dir = 0) (η : ℝ)
    (pm : PhotonMode) :
    (pairPieceLines t H η pm [1, 5, 3, 7] [(0, 2)] []).all labelsPaired = true := by
  have hl : ∀ h, ltCoeff t H.dir h = 0 := by
    intro h; simp [ltCoeff, hH]
  cases pm <;>
  simp (config := {decide := true}) [pairPieceLines, elemSlice, labelsPaired,
    chainElemsD, quarkLineD, vertexLineD, ctVertexLineD, hins, hres, matLine, fone, fmul, fsmul, momLine,
    hl, Canon.isCut, findField, Model.SM.lineRule, hList, List.finRange_succ, Chain.sideConj,
    gPlusLine, FieldKind.dual]

set_option maxHeartbeats 2000000 in
/-- **[R.15a.3.p2m.h79]** The projected left antiquark quark counterterm pre-integrand. -/
theorem preIntegrandD_antiCtQuarkLeft_pair (f : Fin nf) (k : Kin nf) (hk : k.pdf = none)
    (R : MomentumRouting (antiCtQuarkLeft f)) (H : HardSplit (antiCtQuarkLeft f)) (hH : H.dir = 0)
    (η : ℝ) (d : ℂ) :
    preIntegrandD (antiPairTermLeft f k R) H η d =
      1 / ((Nat.factorial 4 : ℂ) * (Nat.factorial 8 : ℂ)) * (1 / (4 * Real.pi : ℂ)) *
        ∑ x : Fin 3 × Fin 4 × Fin 4,
          antiHandbagAmp k f ((Term.base k R).vertexMom 0 H.loops)
              (lcNeg ((Term.base k R).vertexMom 1 H.loops)) x *
            ((projTr (((k.charge f : ℂ) ^ 2) •
                handbagMat (factorKin k) d ((antiPairTermLeft f k R).factorTerm.propMom 2 H.loops)) *
              -selfRatio true ((antiPairTermLeft f k R).factorTerm.propMom 3 H.loops) η) •
              ((2⁻¹ : ℂ) • D4.γ (cvec ⟨0, 1, 0⟩))) x.2.1 x.2.2 := by
  obtain ⟨hcut, hpre⟩ := preIntegrandD_antiCtQuarkLeft_extended f k hk R H η d
  have hcl := (cut_data_antiCtQuark f).1
  have hi : innerGluonReps (Γ := antiCtQuarkLeft f) = [] := by
    simp (config := {decide := true}) [innerGluonReps, gluonReps, List.finRange_succ, FieldKind.dual]
  have ht : tgtGluonReps (Γ := antiCtQuarkLeft f) = [] := by
    simp (config := {decide := true}) [tgtGluonReps, gluonReps, List.finRange_succ, FieldKind.dual]
  have hv : (antiPairTermLeft f k R).factorTerm.vertexMom 7 H.loops =
      (antiPairTermLeft f k R).factorTerm.propMom 3 H.loops := by
    obtain ⟨hl, hq⟩ := coeff_seven_three_antiCtQuarkLeft f R
    simp only [antiPairTermLeft, Term.factorTerm, Term.vertexMom, Term.propMom, addPair, kGluonsExcept, onShellHard,
      momProj, Term.base]
    first
      | (change lineMomentum R (factorKin k).q 7 _ = lineMomentum R (factorKin k).q 3 _
         rw [lineMomentum_congr R (factorKin k).q 7 3 (congrFun hl) hq]
         simp (config := {decide := true}))
      | simp (config := {decide := true}) [lineMomentum_congr R (factorKin k).q 7 3 (congrFun hl) hq]
  have hP : ∀ pm, (pairPieceLines (antiPairTermLeft f k R).factorTerm H η pm [1, 5, 3, 7] [(0, 2)] []).all
      labelsPaired = true := fun pm => labelsPaired_antiCtQuarkLeft f _ rfl (fun _ => rfl) H hH η pm
  have hA : ∀ pm a b, pairNestAmpD H d
      (pairPieceLines (antiPairTermLeft f k R).factorTerm H η pm [1, 5, 3, 7] [(0, 2)] []) a b =
        projTr (((k.charge f : ℂ) ^ 2) • photonChainMat d (cvec (factorKin k).projectorP)
            (cvec ((antiPairTermLeft f k R).factorTerm.propMom 2 H.loops)) pm) *
          (-selfRatio true ((antiPairTermLeft f k R).factorTerm.propMom 3 H.loops) η) *
          (2⁻¹ * D4.γ (cvec ⟨0, 1, 0⟩) a b) :=
    fun pm a b => pairNestAmpD_antiCtQuarkLeft f _ rfl (fun _ => rfl) H hH hv η d pm a b
  have hp : (antiCtQuarkLeft f).g.pair 7 = 0 := rfl
  have hkin : (antiPairTermLeft f k R).factorTerm.kin = factorKin k := rfl
  have htf : ∀ σ, targetFactor (antiPairTermLeft f k R) σ H.loops 0 =
      targetFactor (Term.base k R) σ H.loops 0 := by
    intro σ
    refine targetFactor_congr _ _ σ H.loops 0 rfl rfl fun h hh => ?_
    simp only [Term.vertexMom, momProj, addPair, kGluonsExcept, onShellHard]
    split_ifs with hc
    · rfl
    · exact (hc (by rw [Finset.mem_insert]; exact Or.inl hh)).elim
  rw [hpre]
  unfold preIntegrandPPN
  rw [hcut]
  simp only [hi, ht, hcl, hp, hP, hA, List.map_nil, List.sections, List.append_nil,
    List.map_cons, List.all_cons, List.all_nil, Bool.and_true, ite_true, ↓reduceIte, List.prod_nil, one_mul,
    List.sum_cons, List.sum_nil, add_zero, pow_zero, mul_one, List.head?_cons,
    List.getLast?_cons_cons, List.getLast?_singleton]
  rw [← sum_antiCtQuarkLeft f k hk R H.loops]
  refine congrArg (HMul.hMul _) (Finset.sum_congr rfl fun σ _ => ?_)
  rw [htf, colorFactorD_factorTerm (antiPairTermLeft f k R) σ, colorFactorD_congr (antiPairTermLeft f k R) (Term.base k R) σ rfl, hkin,
    ← projTr_handbagMat (factorKin k)]
  simp only [Matrix.smul_apply, smul_eq_mul, hp, Matrix.cons_val]
  ring

/-- **[R.15a.3.p2m.h72]** The right antiquark target projection contracts the hard trace with `γ⁺/2`. -/
theorem pairSpin_sum_antiCtCurrentRight (f : Fin nf) (t : Term (antiCtCurrentRight f))
    (hins : t.ins = fun _ => 1) (L : FullLoop (antiCtCurrentRight f)) (η : ℝ)
    (M : Matrix (Fin 4) (Fin 4) ℂ) (μT : Fin 6 → Fin 4) :
    ∑ u : Fin 4, ∑ v : Fin 4, M u v * pairSpinFactor t L η
        (Function.update (Function.update μT 3 u) ((antiCtCurrentRight f).g.pair 1) v)
        (pairFlow (.quark 0 1)) =
      (projTr M • ((2⁻¹ : ℂ) • D4.γ (cvec ⟨0, 1, 0⟩))) (μT 0) (μT 1) := by
  have hp1 : (antiCtCurrentRight f).g.pair 1 = 4 := rfl
  have hps : ∀ sp : Fin 6 → Fin 4, pairSpinFactor t L η sp (pairFlow (.quark 0 1)) =
      (2⁻¹ * D4.γ (cvec ⟨1, 0, 0⟩) (sp 4) (sp 3)) * (2⁻¹ * D4.γ (cvec ⟨0, 1, 0⟩) (sp 0) (sp 1)) := by
    intro sp
    simp (config := {decide := true}) [pairSpinFactor, pairFlow, quarkLineMat, hins, FieldKind.dual]
  rw [hp1]
  simp only [hps, projTr, Matrix.smul_apply, smul_eq_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  simp (config := {decide := true})
  ring


set_option maxHeartbeats 2000000 in
/-- **[R.15a.3.p2m.h74]** The projected right current counterterm pre-integrand for the antiquark target. -/
theorem preIntegrandD_antiCtCurrentRight_target (f : Fin nf) (k : Kin nf) (hk : k.pdf = none)
    (R : MomentumRouting (antiCtCurrentRight f)) (H : HardSplit (antiCtCurrentRight f)) (hH : H.dir = 0)
    (η : ℝ) (d : ℂ) :
    preIntegrandD (addPair (.quark 0 1) (kGluonsExcept {0} ∅
        (onShellHard (momProj {0} (Term.base k R))))) H η d =
      1 / ((Nat.factorial 3 : ℂ) * (Nat.factorial 6 : ℂ)) * (1 / (4 * Real.pi : ℂ)) *
        ∑ x : Fin 3 × Fin 4 × Fin 4,
          antiHandbagAmp k f ((Term.base k R).vertexMom 0 H.loops)
              (lcNeg ((Term.base k R).vertexMom 1 H.loops)) x *
            (projTr (((k.charge f : ℂ) ^ 2) • handbagMat (factorKin k) d ((addPair (.quark 0 1)
                (kGluonsExcept {0} ∅ (onShellHard (momProj {0} (Term.base k R))))).factorTerm.propMom 2
                  H.loops)) • ((2⁻¹ : ℂ) • D4.γ (cvec ⟨0, 1, 0⟩))) x.2.1 x.2.2 := by
  obtain ⟨Rother, _, _⟩ := routing_antiCtCurrentLeft f
  have hc0 := (openChain_antiCtCurrent f k hk Rother R).2
  have hc : openChain { addPair (.quark 0 1) (kGluonsExcept {0} ∅
      (onShellHard (momProj {0} (Term.base k R)))) with pairProj := [] } =
        some [1, 5, 3] :=
    (openChain_congr _ (Term.base k R) rfl rfl).trans hc0
  have hT : pairOnTargets (Γ := antiCtCurrentRight f) [1, 5, 3] [.quark 0 1] = true := rfl
  have hp : (addPair (.quark 0 1) (kGluonsExcept {0} ∅
      (onShellHard (momProj {0} (Term.base k R))))).pairProj = [.quark 0 1] := rfl
  have hch : pairChain (addPair (.quark 0 1) (kGluonsExcept {0} ∅
      (onShellHard (momProj {0} (Term.base k R))))) = some [1, 5, 3] := by
    simp only [pairChain, hp, hc, hT, List.isEmpty_cons, Bool.true_or, ite_true, Bool.false_eq_true,
      ite_false]
  have hfind : (List.finRange (antiCtCurrentRight f).g.nV).find?
      (fun v => (antiCtCurrentRight f).g.kind v == .target) = some 0 := by
    simp (config := {decide := true}) [List.finRange_succ]
  have hcl := (cut_data_antiCtCurrent f).2.1
  have hM := pairHardMatD_antiCtCurrentRight f (addPair (.quark 0 1) (kGluonsExcept {0} ∅
      (onShellHard (momProj {0} (Term.base k R))))).factorTerm rfl (fun _ => rfl) H hH η d
  have hMM : ∀ μ μ' : Fin 6 → Fin 4,
      (-(photonSplit d (addPair (.quark 0 1) (kGluonsExcept {0} ∅ (onShellHard (momProj {0} (Term.base k R))))).factorTerm.kin.projectorP (addPair (.quark 0 1) (kGluonsExcept {0} ∅ (onShellHard (momProj {0} (Term.base k R))))).factorTerm.kin.q
          (addPair (.quark 0 1) (kGluonsExcept {0} ∅ (onShellHard (momProj {0} (Term.base k R))))).factorTerm.kin.Q (addPair (.quark 0 1) (kGluonsExcept {0} ∅ (onShellHard (momProj {0} (Term.base k R))))).factorTerm.kin.i).1) • pairHardMatD (addPair (.quark 0 1)
          (kGluonsExcept {0} ∅ (onShellHard (momProj {0} (Term.base k R))))).factorTerm H η d .metric
          [1, 5, 3] μ +
        (photonSplit d (addPair (.quark 0 1) (kGluonsExcept {0} ∅ (onShellHard (momProj {0} (Term.base k R))))).factorTerm.kin.projectorP (addPair (.quark 0 1) (kGluonsExcept {0} ∅ (onShellHard (momProj {0} (Term.base k R))))).factorTerm.kin.q
          (addPair (.quark 0 1) (kGluonsExcept {0} ∅ (onShellHard (momProj {0} (Term.base k R))))).factorTerm.kin.Q (addPair (.quark 0 1) (kGluonsExcept {0} ∅ (onShellHard (momProj {0} (Term.base k R))))).factorTerm.kin.i).2 • pairHardMatD (addPair (.quark 0 1)
          (kGluonsExcept {0} ∅ (onShellHard (momProj {0} (Term.base k R))))).factorTerm H η d .momenta
          [1, 5, 3] μ' =
      ((k.charge f : ℂ) ^ 2) • handbagMat (factorKin k) d ((addPair (.quark 0 1) (kGluonsExcept {0} ∅
        (onShellHard (momProj {0} (Term.base k R))))).factorTerm.propMom 2 H.loops) := by
    intro μ μ'
    rw [hM, hM, handbagMat, smul_add, smul_smul, smul_smul, smul_smul, smul_smul,
      mul_comm ((k.charge f : ℂ) ^ 2), mul_comm ((k.charge f : ℂ) ^ 2)]
    rfl
  rw [preIntegrandD_eq_PPD _ hk (List.cons_ne_nil _ _)]
  unfold preIntegrandPPD
  rw [hch, hfind]
  simp only [hp, hT, ite_true]
  unfold preIntegrandPPT
  rw [← sum_antiCtCurrentRight f k hk R H.loops]
  simp only [hp, hcl, pow_zero, mul_one, List.head?_cons, List.getLast?_cons_cons,
    List.getLast?_singleton]
  refine congrArg (HMul.hMul _) (Finset.sum_congr rfl fun σ _ => ?_)
  have htf : ∀ σ, targetFactor (addPair (.quark 0 1) (kGluonsExcept {0} ∅
      (onShellHard (momProj {0} (Term.base k R))))) σ H.loops 0 =
      targetFactor (Term.base k R) σ H.loops 0 := by
    intro σ
    refine targetFactor_congr _ _ σ H.loops 0 rfl rfl fun h hh => ?_
    simp only [Term.vertexMom, momProj, addPair, kGluonsExcept, onShellHard, Finset.mem_singleton]
    rw [if_pos hh]
  rw [htf, colorFactorD_congr _ (Term.base k R) σ rfl]
  refine congrArg (HMul.hMul (colorFactorD (Term.base k R) σ *
    targetFactor (Term.base k R) σ H.loops 0)) ?_
  rw [hMM]
  exact pairSpin_sum_antiCtCurrentRight f _ rfl _ _ _ _


/-- **[R.15a.3.p2m.h76]** The extended projection of the right antiquark quark counterterm. -/
noncomputable abbrev antiPairTermRight (f : Fin nf) (k : Kin nf) (R : MomentumRouting (antiCtQuarkRight f)) :
    Term (antiCtQuarkRight f) :=
  addPair (.quark 0 7) (kGluonsExcept {0, 3} ∅ (onShellHard (momProj {0, 3} (Term.base k R))))

/-- **[R.15a.3.p2m.h78]** The right antiquark pair pieces have closed Lorentz labels. -/
theorem labelsPaired_antiCtQuarkRight (f : Fin nf) (t : Term (antiCtQuarkRight f))
    (hins : t.ins = fun _ => 1)
    (hres : ∀ e, t.res e = none) (H : HardSplit (antiCtQuarkRight f)) (hH : H.dir = 0) (η : ℝ)
    (pm : PhotonMode) :
    (pairPieceLines t H η pm [1, 7, 5, 3] [(1, 3)] []).all labelsPaired = true := by
  have hl : ∀ h, ltCoeff t H.dir h = 0 := by
    intro h; simp [ltCoeff, hH]
  cases pm <;>
  simp (config := {decide := true}) [pairPieceLines, elemSlice, labelsPaired,
    chainElemsD, quarkLineD, vertexLineD, ctVertexLineD, hins, hres, matLine, fone, fmul, fsmul, momLine,
    hl, Canon.isCut, findField, Model.SM.lineRule, hList, List.finRange_succ, Chain.sideConj,
    gPlusLine, FieldKind.dual]

set_option maxHeartbeats 2000000 in
/-- **[R.15a.3.p2m.h80]** The projected right antiquark quark counterterm pre-integrand. -/
theorem preIntegrandD_antiCtQuarkRight_pair (f : Fin nf) (k : Kin nf) (hk : k.pdf = none)
    (R : MomentumRouting (antiCtQuarkRight f)) (H : HardSplit (antiCtQuarkRight f)) (hH : H.dir = 0)
    (η : ℝ) (d : ℂ) :
    preIntegrandD (antiPairTermRight f k R) H η d =
      1 / ((Nat.factorial 4 : ℂ) * (Nat.factorial 8 : ℂ)) * (1 / (4 * Real.pi : ℂ)) *
        ∑ x : Fin 3 × Fin 4 × Fin 4,
          antiHandbagAmp k f ((Term.base k R).vertexMom 0 H.loops)
              (lcNeg ((Term.base k R).vertexMom 1 H.loops)) x *
            ((projTr (((k.charge f : ℂ) ^ 2) •
                handbagMat (factorKin k) d ((antiPairTermRight f k R).factorTerm.propMom 2 H.loops)) *
              -selfRatio false ((antiPairTermRight f k R).factorTerm.propMom 7 H.loops) η) •
              ((2⁻¹ : ℂ) • D4.γ (cvec ⟨0, 1, 0⟩))) x.2.1 x.2.2 := by
  obtain ⟨hcut, hpre⟩ := preIntegrandD_antiCtQuarkRight_extended f k hk R H η d
  have hcl := (cut_data_antiCtQuark f).2.1
  have hi : innerGluonReps (Γ := antiCtQuarkRight f) = [] := by
    simp (config := {decide := true}) [innerGluonReps, gluonReps, List.finRange_succ, FieldKind.dual]
  have ht : tgtGluonReps (Γ := antiCtQuarkRight f) = [] := by
    simp (config := {decide := true}) [tgtGluonReps, gluonReps, List.finRange_succ, FieldKind.dual]
  have hP : ∀ pm, (pairPieceLines (antiPairTermRight f k R).factorTerm H η pm [1, 7, 5, 3] [(1, 3)] []).all
      labelsPaired = true := fun pm => labelsPaired_antiCtQuarkRight f _ rfl (fun _ => rfl) H hH η pm
  have hA : ∀ pm a b, pairNestAmpD H d
      (pairPieceLines (antiPairTermRight f k R).factorTerm H η pm [1, 7, 5, 3] [(1, 3)] []) a b =
        projTr (((k.charge f : ℂ) ^ 2) • photonChainMat d (cvec (factorKin k).projectorP)
            (cvec ((antiPairTermRight f k R).factorTerm.propMom 2 H.loops)) pm) *
          (-selfRatio false ((antiPairTermRight f k R).factorTerm.propMom 7 H.loops) η) *
          (2⁻¹ * D4.γ (cvec ⟨0, 1, 0⟩) a b) :=
    fun pm a b => pairNestAmpD_antiCtQuarkRight f _ rfl (fun _ => rfl) H hH (by rfl) η d pm a b
  have hp : (antiCtQuarkRight f).g.pair 3 = 0 := rfl
  have hkin : (antiPairTermRight f k R).factorTerm.kin = factorKin k := rfl
  have htf : ∀ σ, targetFactor (antiPairTermRight f k R) σ H.loops 0 =
      targetFactor (Term.base k R) σ H.loops 0 := by
    intro σ
    refine targetFactor_congr _ _ σ H.loops 0 rfl rfl fun h hh => ?_
    simp only [Term.vertexMom, momProj, addPair, kGluonsExcept, onShellHard]
    split_ifs with hc
    · rfl
    · exact (hc (by rw [Finset.mem_insert]; exact Or.inl hh)).elim
  rw [hpre]
  unfold preIntegrandPPN
  rw [hcut]
  simp only [hi, ht, hcl, hp, hP, hA, List.map_nil, List.sections, List.append_nil,
    List.map_cons, List.all_cons, List.all_nil, Bool.and_true, ite_true, ↓reduceIte,
    List.prod_nil, one_mul, List.sum_cons, List.sum_nil, add_zero, pow_zero, mul_one,
    List.head?_cons, List.getLast?_cons_cons, List.getLast?_singleton]
  rw [← sum_antiCtQuarkRight f k hk R H.loops]
  refine congrArg (HMul.hMul _) (Finset.sum_congr rfl fun σ _ => ?_)
  rw [htf, colorFactorD_factorTerm (antiPairTermRight f k R) σ, colorFactorD_congr (antiPairTermRight f k R) (Term.base k R) σ rfl, hkin,
    ← projTr_handbagMat (factorKin k)]
  simp only [Matrix.smul_apply, smul_eq_mul, hp, Matrix.cons_val]
  ring

end CtGraphs

end DISFact
