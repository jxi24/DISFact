import DISFact.Assembly.HardKernelRegionRealTrace
import DISFact.Regions.EdgeWitness

/-!
# [P5.V.1.S1] The pre-integrand of the exact real cut of the struck line

The witness amplitude is `ρ(k) γ⁻ δ_{cc'}`. For such a target the exact term has the same form as the region term
`T_{T} Γ`: the trace of the hard line with `γ⁻/2` times the target density. The line momenta are exact, and the
projector uses the massive `P`, so the momenta photon mode gives a term with `l⁺`.
-/

namespace DISFact.NonVac

open Complex _root_.DISFact.GE _root_.DISFact.PartonicEval _root_.DISFact.CtGraphs
  _root_.DISFact.OrderTwo _root_.DISFact.HardKernelReal _root_.DISFact.RegionReal

variable {nf : ℕ} {f : Fin nf}

/-- **[P5.V.1.S1.d8]** The quark pair amplitude of the target is its density times `γ⁻ δ_{cc'}/6`. -/
def GammaTarget (T : TargetSubgraph nf) (f : Fin nf) : Prop :=
  ∀ (m : LC) (s r : Fin 4) (i i' : Fin 3), T.amp [(.quark f, true), (.antiquark f, false)] ![m, m]
    (Fin.cons s (Fin.cons r finZeroElim)) (Fin.cons i (Fin.cons i' finZeroElim)) =
      T.treeQuarkDensity f m / 6 * (gammaMinus s r * if i = i' then 1 else 0)

/-- **[P5.V.1.S1.c1]** [P5.V.1.S1.d8] from any scalar factor in front of `γ⁻ δ`. -/
theorem GammaTarget.of_amp {T : TargetSubgraph nf} (A : LC → ℂ) (h : ∀ (m : LC) (s r : Fin 4) (i i' : Fin 3),
    T.amp [(.quark f, true), (.antiquark f, false)] ![m, m] (Fin.cons s (Fin.cons r finZeroElim))
      (Fin.cons i (Fin.cons i' finZeroElim)) = A m * (gammaMinus s r * if i = i' then 1 else 0)) :
    GammaTarget T f := by
  have hd : ∀ m, T.treeQuarkDensity f m = 6 * A m := by
    intro m
    unfold TargetSubgraph.treeQuarkDensity
    simp only [h, ite_true, mul_one, mul_left_comm _ (A m) (gammaMinus _ _), ← Finset.mul_sum,
      trace_half_gammaPlus_mul_gammaMinus, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  intro m s r i i'
  rw [h, hd]
  ring

/-- **[P5.V.1.S1.c2]** The witness has the form [P5.V.1.S1.d8]. -/
theorem gammaTarget_edge (nf : ℕ) (f : Fin nf) : GammaTarget (edgeQuarkTarget nf f) f := by
  refine .of_amp (fun m => edgeWeight [(.quark f, true), (.antiquark f, false)] ![m, m]
      (Fin.cons (0 : Fin 4) (Fin.cons (0 : Fin 4) finZeroElim)) (Fin.cons (0 : Fin 3) (Fin.cons (0 : Fin 3) finZeroElim)) *
    (spacelikeWeight [(.quark f, true), (.antiquark f, false)] ![m, m]
      (Fin.cons (0 : Fin 4) (Fin.cons (0 : Fin 4) finZeroElim)) (Fin.cons (0 : Fin 3) (Fin.cons (0 : Fin 3) finZeroElim)) *
    (gaussTarget nf).amp [(.quark f, true), (.antiquark f, false)] ![m, m]
      (Fin.cons (0 : Fin 4) (Fin.cons (0 : Fin 4) finZeroElim)) (Fin.cons (0 : Fin 3) (Fin.cons (0 : Fin 3) finZeroElim)))) ?_
  intro m s r i i'
  have hq : quarkPairWeight f [(.quark f, true), (.antiquark f, false)] (Fin.cons s (Fin.cons r finZeroElim))
      (Fin.cons i (Fin.cons i' finZeroElim)) = gammaMinus s r * if i = i' then 1 else 0 := by
    unfold quarkPairWeight
    simp only [and_self, ite_true]
    refine congrArg _ ?_
    by_cases hi : i = i'
    · rw [ite_eq_left hi]; exact ite_eq_left hi
    · rw [ite_eq_right hi]; exact ite_eq_right hi
  rw [← hq]
  change edgeWeight _ _ _ _ * (spacelikeWeight _ _ _ _ * (quarkPairWeight f _ _ _ * (gaussTarget nf).amp _ _ _ _)) =
    edgeWeight _ _ _ _ * (spacelikeWeight _ _ _ _ * (gaussTarget nf).amp _ _ _ _) * _
  rw [mul_assoc, mul_assoc, mul_comm (quarkPairWeight f _ _ _)]
  rfl

/-- **[P5.V.1.S1.c2a]** `γ(cvec (1,0,0)) = γ⁻`. -/
theorem gamma_cvec_plus_eq_gammaMinus : DiracModel4.γ (cvec ⟨1, 0, 0⟩) = gammaMinus := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [gammaMinus, DiracModel4.γ, DiracModel4.slashM, DiracModel4.η, cvec, LC.toMink]

/-- **[P5.V.1.S1.d9]** The exact term, UV entries free. -/
abbrev exactT {Γ : CutGraph nf} (K : Kin nf) (R : MomentumRouting Γ) (l : List (UVSub Γ)) : Term Γ :=
  { Term.base K R with uvSub := l }

/-- **[P5.V.1.S1.c3]** The exact term is its own factor term. -/
theorem factorTerm_exactT {Γ : CutGraph nf} (K : Kin nf) (R : MomentumRouting Γ) (l : List (UVSub Γ)) :
    (exactT K R l).factorTerm = exactT K R l := by
  simp [Term.factorTerm, Term.base]

/-- **[P5.V.1.S1.c4a]** The unit flat line is a left unit. -/
theorem fone_fmul {V : Type*} (x : List (Chain.FTerm V)) : fmul fone x = x := by simp [fmul, fone]

/-- **[P5.V.1.S1.c4]** The full flat line is the hard line if both ends are at the target. -/
theorem chainLineD_eq_hard {Γ : CutGraph nf} (t : Term Γ) (H : HardSplit Γ) (η : ℝ) (pm : PhotonMode)
    (ch : List (Fin Γ.g.nH × (ℂ × GEnd × GEnd))) {h0 h1 h2 h3 h4 : Fin Γ.g.nH}
    (L0 : quarkLineD t H η h0 = fone) (L4 : quarkLineD t H η h4 = fone) :
    chainLineD t H η pm [h0, h1, h2, h3, h4] ch = pairHardLineD t H η pm [h0, h1, h2, h3, h4] ch := by
  simp [chainLineD, pairHardLineD, chainElemsD, L0, L4, fone_fmul]

section Real

variable {p : Fin 12 → Fin 12} {hp : ∀ h, p (p h) = h} {sx sy : Bool}

set_option maxRecDepth 4000 in
/-- **[P5.V.1.S1.c5] The target sum of the exact term**: `C_F`, the density, and the trace with `γ⁻/2`. -/
theorem sum_exact_target (hs0 : (realG f p hp sx sy).side ((realG f p hp sx sy).g.vtx (p 0)) = true)
    (hs1 : (realG f p hp sx sy).side ((realG f p hp sx sy).g.vtx (p 1)) = false)
    (t t' : Term (realG f p hp sx sy)) (hb : t.blobMap = none) (hT : GammaTarget t.kin.T f)
    (L : FullLoop (realG f p hp sx sy)) {m : LC} (m0 : t.vertexMom (0 : Fin 12) L = m)
    (m1 : t.vertexMom (1 : Fin 12) L = lcNeg m)
    (hcol : ∀ F : Fin 4 → Fin 4 → Fin 3 → Fin 3 → ℂ,
      ∑ σ ∈ Finset.univ.filter (fun σ : Assign (realG f p hp sx sy) => tgtSpinOnly σ),
        colorFactorD t' σ * F (spin4 (.quark f) (σ (0 : Fin 12)).1) (spin4 (.antiquark f) (σ (1 : Fin 12)).1)
          (col3 (.quark f) (σ (0 : Fin 12)).2) (col3 (.antiquark f) (σ (1 : Fin 12)).2) =
        4 / 3 * ∑ s, ∑ r, ∑ i, F s r i i) (M : Matrix (Fin 4) (Fin 4) ℂ) :
    ∑ σ ∈ Finset.univ.filter (fun σ : Assign (realG f p hp sx sy) => tgtSpinOnly σ),
      colorFactorD t' σ * targetFactor t σ L (0 : Fin 5) *
        M (spin4 (.antiquark f) (σ (1 : Fin 12)).1) (spin4 (.quark f) (σ (0 : Fin 12)).1) =
      Matrix.trace (M * ((1 / 2 : ℂ) • D4.γ (cvec ⟨1, 0, 0⟩))) * (4 / 3 * t.kin.T.treeQuarkDensity f m) := by
  have he : targetFactorEdges t (0 : Fin 5) = [(0 : Fin 12), (1 : Fin 12)] := by
    have hl : hList (realG f p hp sx sy) (0 : Fin 5) = [(0 : Fin 12), (1 : Fin 12)] := by
      simp (config := {decide := true}) [hList, List.finRange_succ]
    have a0 : (realG f p hp sx sy).side ((realG f p hp sx sy).g.vtx ((realG f p hp sx sy).g.pair (0 : Fin 12))) =
        true := hs0
    have a1 : (realG f p hp sx sy).side ((realG f p hp sx sy).g.vtx ((realG f p hp sx sy).g.pair (1 : Fin 12))) =
        false := hs1
    unfold targetFactorEdges
    rw [hl]
    simp at a0 a1
    simp [a0, a1]
  have h1 := hcol fun s r i i' => t.kin.T.amp [(.quark f, true), (.antiquark f, false)] ![m, m]
    (Fin.cons s (Fin.cons r finZeroElim)) (Fin.cons i (Fin.cons i' finZeroElim)) * M r s
  have htf : ∀ σ : Assign (realG f p hp sx sy), targetFactor t σ L (0 : Fin 5) =
      t.kin.T.amp [(.quark f, true), (.antiquark f, false)] ![m, m]
        (Fin.cons (spin4 (.quark f) (σ (0 : Fin 12)).1) (Fin.cons (spin4 (.antiquark f) (σ (1 : Fin 12)).1) finZeroElim))
        (Fin.cons (col3 (.quark f) (σ (0 : Fin 12)).2)
          (Fin.cons (col3 (.antiquark f) (σ (1 : Fin 12)).2) finZeroElim)) := by
    intro σ
    have e1 : lcNeg (t.vertexMom (1 : Fin 12) L) = m := (congrArg lcNeg m1).trans (lcNeg_lcNeg_eq _)
    have aux : ∀ b0 b1 : Bool, b0 = true → b1 = false → t.kin.T.amp [(.quark f, b0), (.antiquark f, b1)] ![m, m]
        (Fin.cons (spin4 (.quark f) (σ (0 : Fin 12)).1) (Fin.cons (spin4 (.antiquark f) (σ (1 : Fin 12)).1) finZeroElim))
        (Fin.cons (col3 (.quark f) (σ (0 : Fin 12)).2)
          (Fin.cons (col3 (.antiquark f) (σ (1 : Fin 12)).2) finZeroElim)) =
      t.kin.T.amp [(.quark f, true), (.antiquark f, false)] ![m, m]
        (Fin.cons (spin4 (.quark f) (σ (0 : Fin 12)).1) (Fin.cons (spin4 (.antiquark f) (σ (1 : Fin 12)).1) finZeroElim))
        (Fin.cons (col3 (.quark f) (σ (0 : Fin 12)).2)
          (Fin.cons (col3 (.antiquark f) (σ (1 : Fin 12)).2) finZeroElim)) := by
      rintro _ _ rfl rfl
      rfl
    rw [targetFactor_eq_on_of_edges he (by simp), ← aux _ _ hs0 hs1]
    unfold targetFactorOn
    simp only [hb, reduceCtorEq, ite_false]
    refine congr (congr (congrArg _ ?_) ?_) ?_
    · funext x
      match x with
      | ⟨0, _⟩ => exact (ite_eq_left (show (realG f p hp sx sy).side ((realG f p hp sx sy).g.vtx (p 0)) = true
          from hs0)).trans m0
      | ⟨1, _⟩ => exact (ite_eq_right (show ¬ (realG f p hp sx sy).side ((realG f p hp sx sy).g.vtx (p 1)) = true by
          rw [hs1]; exact Bool.false_ne_true)).trans e1
    · funext x
      match x with
      | ⟨0, _⟩ => rfl
      | ⟨1, _⟩ => rfl
    · funext x
      match x with
      | ⟨0, _⟩ => rfl
      | ⟨1, _⟩ => rfl
  refine Eq.trans (Finset.sum_congr rfl fun σ _ => ?_) (h1.trans ?_)
  · rw [htf σ, mul_assoc]
  · rw [show D4.γ (cvec ⟨1, 0, 0⟩) = gammaMinus from gamma_cvec_plus_eq_gammaMinus]
    simp only [hT m, ite_true, mul_one, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
    push_cast
    ring

/-- **[P5.V.1.S1.c6] The pre-integrand of an exact real-emission term** with a target of the form [P5.V.1.S1.d8]: as
`preIntegrandD_real` [P4.h13.reg.c3.f], with exact momenta. -/
theorem preIntegrandD_exact (hs0 : (realG f p hp sx sy).side ((realG f p hp sx sy).g.vtx (p 0)) = true)
    (hs1 : (realG f p hp sx sy).side ((realG f p hp sx sy).g.vtx (p 1)) = false)
    (t : Term (realG f p hp sx sy)) (hft : t.factorTerm = t) (hT : GammaTarget t.kin.T f)
    (hpdf : t.kin.pdf = none) (hb : t.blobMap = none) (hins : ∀ h, t.ins h = 1)
    (H : HardSplit (realG f p hp sx sy)) (η : ℝ) (d : ℂ) {h1 h2 h3 : Fin 12}
    (hoc : openChain t = some [(0 : Fin 12), h1, h2, h3, p 1])
    (hin : innerGluonReps (Γ := realG f p hp sx sy) = [(8 : Fin 12)])
    (htg : tgtGluonReps (Γ := realG f p hp sx sy) = [])
    (hcl : closedFermionLoops (Γ := realG f p hp sx sy) = 0)
    (hgt : gluonTermsD t H η (8 : Fin 12) = [(-1, .label, .label)])
    (hcol : ∀ F : Fin 4 → Fin 4 → Fin 3 → Fin 3 → ℂ,
      ∑ σ ∈ Finset.univ.filter (fun σ : Assign (realG f p hp sx sy) => tgtSpinOnly σ),
        colorFactorD t σ * F (spin4 (.quark f) (σ (0 : Fin 12)).1)
          (spin4 (.antiquark f) (σ (1 : Fin 12)).1) (col3 (.quark f) (σ (0 : Fin 12)).2)
            (col3 (.antiquark f) (σ (1 : Fin 12)).2) = 4 / 3 * ∑ s, ∑ r, ∑ i, F s r i i)
    {m : LC} (m0 : t.vertexMom (0 : Fin 12) H.loops = m) (m1 : t.vertexMom (1 : Fin 12) H.loops = lcNeg m) :
    preIntegrandD t H η d = 1 / ((Nat.factorial 5 : ℂ) * (Nat.factorial 12 : ℂ)) * (1 / (4 * Real.pi : ℂ)) *
      (Matrix.trace (((-(photonSplit d t.kin.projectorP t.kin.q t.kin.Q t.kin.i).1) •
          hardMat t H η d [0, h1, h2, h3, p 1] .metric +
        (photonSplit d t.kin.projectorP t.kin.q t.kin.Q t.kin.i).2 •
          hardMat t H η d [0, h1, h2, h3, p 1] .momenta) * ((1 / 2 : ℂ) • D4.γ (cvec ⟨1, 0, 0⟩))) *
        (4 / 3 * t.kin.T.treeQuarkDensity f m)) := by
  have L0 : quarkLineD t H η (0 : Fin 12) = fone := line_target t hins H η (by simp)
  have L4 : quarkLineD t H η (p 1) = fone := line_target t hins H η (by simp [hp])
  have hM : ∀ pm μT, chainMatTD t H η d pm [(0 : Fin 12), h1, h2, h3, p 1] μT =
      hardMat t H η d [0, h1, h2, h3, p 1] pm := by
    intro pm μT
    unfold chainMatTD
    rw [hin, htg]
    simp only [List.map_cons, List.map_nil, hgt, List.sections, List.flatMap_cons, List.flatMap_nil,
      List.append_nil]
    rw [chainLineD_eq_hard t H η pm _ L0 L4]
    rfl
  have hv : (List.finRange (realG f p hp sx sy).g.nV).find? (fun v => (realG f p hp sx sy).g.kind v == .target) =
      some (0 : Fin 5) := by simp (config := {decide := true}) [List.finRange_succ]
  unfold preIntegrandD
  rw [hoc, hv, hpdf]
  simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, List.head?_cons, List.getLast?_cons_cons,
    List.getLast?_singleton]
  rw [hft, hcl]
  refine congrArg₂ (· * ·) (by rw [pow_zero, mul_one]) ?_
  refine Eq.trans (Finset.sum_congr rfl fun σ _ => ?_) (sum_exact_target hs0 hs1 t t hb hT H.loops m0 m1 hcol _)
  rw [hM, hM]
  have h1' : (realG f p hp sx sy).g.pair (p 1) = (1 : Fin 12) := hp 1
  have key : ∀ e : Fin 12, e = 1 → spin4 ((realG f p hp sx sy).g.field e) (σ e).1 =
      spin4 (.antiquark f) (σ (1 : Fin 12)).1 := by rintro _ rfl; rfl
  exact congrArg (fun z => colorFactorD t σ * targetFactor t σ H.loops (0 : Fin 5) *
    (_ : Matrix (Fin 4) (Fin 4) ℂ) z (spin4 (.quark f) (σ (0 : Fin 12)).1)) (key _ h1')

end Real

end DISFact.NonVac
