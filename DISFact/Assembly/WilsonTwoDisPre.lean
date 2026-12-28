import DISFact.Assembly.WilsonTwoPdfPre

/-!
# [P4.h12.b] Pre-integrand of the region term with two target K gluons

At fixed loop momenta the pre-integrand of the target-projected DIS graph `wilD` [P4.h12.b.d3a] is the Born factor times the
pre-integrand of its PDF partner [P4.h12.b.13] with the Wilson poles at `η/(2q̂⁻)`. Model: `preIntegrandD_adjacent_eq` [P4.h8.w.h52].
-/

namespace DISFact

namespace OrderTwo

open _root_.DISFact.PdfTwo (wilG)
open _root_.DISFact.GE CtGraphs OrderOne

variable {nf : ℕ}

/-- **[P4.h12.b.f1]** `wilD` has no closed fermion loop. -/
theorem closedFermionLoops_wilD (f : Fin nf) (anti : Bool) (c : Option Bool) : closedFermionLoops (Γ := wilD f anti (c.getD true) (c.getD false)) = 0 := by
  have hacyclic : ∀ h : Fin (wilD f anti (c.getD true) (c.getD false)).g.nH, h ∉ walkQuark (wilD f anti (c.getD true) (c.getD false)).g.nH h := by
    cases anti <;> intro h <;> fin_cases h <;> simp (config := {decide := true})
      [walkQuark, nextQuark, findField, hList, List.finRange_succ, List.filter, FieldKind.dual]
  exact closedFermionLoops_eq_zero_of_oneWay (a := anti) hacyclic (by rcases c with _ | _ | _ <;> cases anti <;> rfl)

set_option maxHeartbeats 1000000 in
/-- **[P4.h12.b.f2]** Pair-projected pre-integrand [GE.E26d] of `wilD` on its quark flow. -/
theorem preIntegrandPPT_wilChain (f : Fin nf) (anti : Bool) (c : Option Bool) (t : Term (wilD f anti (c.getD true) (c.getD false)))
    (hp : t.pairProj = [.quark (0 : Fin 14) (1 : Fin 14)]) (L : FullLoop (wilD f anti (c.getD true) (c.getD false))) (η : ℝ) (d : ℂ) :
    preIntegrandPPT t ⟨0, L, 0, true⟩ η d (wilChain anti) (0 : Fin 5) =
      1 / ((Nat.factorial 5 : ℂ) * (Nat.factorial 14 : ℂ)) * (1 / (4 * Real.pi : ℂ)) *
        ∑ σ ∈ Finset.univ.filter (fun σ : Assign (wilD f anti (c.getD true) (c.getD false)) => tgtSpinOnly σ),
          colorFactorD t.factorTerm σ * targetFactor t σ L (0 : Fin 5) *
            ∑ u : Fin 4, ∑ v : Fin 4,
              ((-(photonSplit d t.factorTerm.kin.projectorP t.factorTerm.kin.q t.factorTerm.kin.Q t.factorTerm.kin.i).1) •
                  pairHardMatD t.factorTerm ⟨0, L, 0, true⟩ η d .metric (wilChain anti)
                    (fun h => spin4 ((wilD f anti (c.getD true) (c.getD false)).g.field h) (σ h).1) +
                (photonSplit d t.factorTerm.kin.projectorP t.factorTerm.kin.q t.factorTerm.kin.Q t.factorTerm.kin.i).2 •
                  pairHardMatD t.factorTerm ⟨0, L, 0, true⟩ η d .momenta (wilChain anti)
                    (fun h => spin4 ((wilD f anti (c.getD true) (c.getD false)).g.field h) (σ h).1)) u v *
              pairSpinFactor t L η (Function.update (Function.update
                (fun h => spin4 ((wilD f anti (c.getD true) (c.getD false)).g.field h) (σ h).1)
                (if anti then (3 : Fin 14) else 4) u) (if anti then (4 : Fin 14) else 3) v)
                (pairFlow (.quark (0 : Fin 14) (1 : Fin 14))) := by
  have hc := closedFermionLoops_wilD f anti c
  unfold preIntegrandPPT
  rw [hp]
  cases anti <;>
    simp only [wilChain, List.head?_cons, List.getLast?_cons_cons, List.getLast?_singleton, hc,
      pow_zero, mul_one, ite_true, ite_false, Bool.false_eq_true] <;>
    rfl

set_option maxHeartbeats 1000000 in
/-- **[P4.h12.b.f3]** The pair projection turns the Born matrix into its trace with `γ⁻/2` times `γ⁺/2` on the target legs. -/
theorem pairSpin_wilD (f : Fin nf) (anti sx sy : Bool) (t : Term (wilD f anti sx sy)) (hins : ∀ h, t.ins h = 1)
    (L : FullLoop (wilD f anti sx sy)) (η : ℝ) (B : Matrix (Fin 4) (Fin 4) ℂ) (μT : Fin 14 → Fin 4) :
    ∑ u : Fin 4, ∑ v : Fin 4, B u v *
        pairSpinFactor t L η (Function.update (Function.update μT (if anti then (3 : Fin 14) else 4) u)
          (if anti then (4 : Fin 14) else 3) v) (pairFlow (.quark (0 : Fin 14) (1 : Fin 14))) =
      Matrix.trace (B * ((1 / 2 : ℂ) • D4.γ (cvec ⟨1, 0, 0⟩))) *
        (if anti then ((1 / 2 : ℂ) • D4.γ (cvec ⟨0, 1, 0⟩)) (μT 0) (μT 1)
          else ((1 / 2 : ℂ) • D4.γ (cvec ⟨0, 1, 0⟩)) (μT 1) (μT 0)) := by
  cases anti
  · have h4 : quarkLineMat t L η (4 : Fin 14) = 1 := by
      change t.ins (1 : Fin 14) * 1 * t.ins (4 : Fin 14) = 1
      rw [hins, hins, mul_one, mul_one]
    have h0 : quarkLineMat t L η (0 : Fin 14) = 1 := by
      change t.ins (3 : Fin 14) * 1 * t.ins (0 : Fin 14) = 1
      rw [hins, hins, mul_one, mul_one]
    have hs := sum_pairSpinFactor_update t L η μT B (0 : Fin 14) (1 : Fin 14)
      (by change (4 : Fin 14) ≠ 3; decide) (by change (1 : Fin 14) ≠ 4; decide)
      (by change (1 : Fin 14) ≠ 3; decide) (by change (0 : Fin 14) ≠ 4; decide)
      (by change (0 : Fin 14) ≠ 3; decide)
    change quarkLineMat t L η ((wilD f false sx sy).g.pair (1 : Fin 14)) = 1 at h4
    rw [h4, h0, one_mul, mul_one] at hs
    exact hs
  · have h3 : quarkLineMat t L η (3 : Fin 14) = 1 := by
      change t.ins (0 : Fin 14) * 1 * t.ins (3 : Fin 14) = 1
      rw [hins, hins, mul_one, mul_one]
    have h1 : quarkLineMat t L η (1 : Fin 14) = 1 := by
      change t.ins (4 : Fin 14) * 1 * t.ins (1 : Fin 14) = 1
      rw [hins, hins, mul_one, mul_one]
    have hs := sum_pairSpinFactor_pairFlow_of_antiquark t L η μT B (0 : Fin 14) (1 : Fin 14) f rfl
      (by change (3 : Fin 14) ≠ 4; decide) (by change (0 : Fin 14) ≠ 3; decide)
      (by change (0 : Fin 14) ≠ 4; decide) (by change (1 : Fin 14) ≠ 3; decide)
      (by change (1 : Fin 14) ≠ 4; decide)
    change quarkLineMat t L η ((wilD f true sx sy).g.pair (0 : Fin 14)) = 1 at h3
    rw [h3, h1, one_mul, mul_one] at hs
    exact hs

set_option maxHeartbeats 1000000 in
/-- **[P4.h12.b.14] Pre-integrand of the region term with two target K gluons:** the Born trace times the expression of the PDF partner
[P4.h12.b.13] with its poles at `η/(2q̂⁻)`, for a term `t` projected on the target legs whose hard part has the collinear momenta:
`r₁`, `r₂` on the gluons, `-gᵢ⁺` and `q̂⁻` on the struck lines. -/
theorem preIntegrandD_wilD (f : Fin nf) (anti : Bool) (c : Option Bool) (t : Term (wilD f anti (c.getD true) (c.getD false)))
    (hk : t.kin.pdf = none) (hp : t.pairProj = [.quark (0 : Fin 14) (1 : Fin 14)]) (hb : t.blobMap = none)
    (hins : ∀ h, t.ins h = 1) (hch : pairChain t = some (wilChain anti)) (hinsF : t.factorTerm.ins = fun _ => 1)
    (hresF : ∀ h, t.factorTerm.res h = none) (hg8 : t.factorTerm.gnum (8 : Fin 14) = .kGluon)
    (hg11 : t.factorTerm.gnum (11 : Fin 14) = .kGluon) (L : FullLoop (wilD f anti (c.getD true) (c.getD false)))
    {r₁ r₂ p₁ p₂ p₃ : ℝ} (hqm : 0 < t.factorTerm.kin.q.minus) (hr₁ : r₁ ≠ 0) (hr₂ : r₂ ≠ 0)
    (h8 : t.factorTerm.vertexMom (8 : Fin 14) L = ⟨r₁, 0, 0⟩) (h11 : t.factorTerm.vertexMom (11 : Fin 14) L = ⟨r₂, 0, 0⟩)
    (h2 : t.factorTerm.propMom (2 : Fin 14) L = ⟨-p₁, t.factorTerm.kin.q.minus, 0⟩)
    (h7 : t.factorTerm.propMom (7 : Fin 14) L = ⟨p₁, -t.factorTerm.kin.q.minus, 0⟩)
    (h6 : t.factorTerm.propMom (6 : Fin 14) L = ⟨-p₂, t.factorTerm.kin.q.minus, 0⟩)
    (h10 : t.factorTerm.propMom (10 : Fin 14) L = ⟨p₂, -t.factorTerm.kin.q.minus, 0⟩)
    (h9 : t.factorTerm.propMom (9 : Fin 14) L = ⟨-p₃, t.factorTerm.kin.q.minus, 0⟩)
    (h5 : t.factorTerm.propMom (5 : Fin 14) L = ⟨p₃, -t.factorTerm.kin.q.minus, 0⟩) {K g₁ g₂ : LC}
    (v0 : t.vertexMom (0 : Fin 14) L = (twoLegs c K g₁ g₂).1) (v1 : lcNeg (t.vertexMom (1 : Fin 14) L) = (twoLegs c K g₁ g₂).2)
    (v2 : (if c.getD true then t.vertexMom (12 : Fin 14) L else lcNeg (t.vertexMom (12 : Fin 14) L)) = g₁)
    (v3 : (if c.getD false then t.vertexMom (13 : Fin 14) L else lcNeg (t.vertexMom (13 : Fin 14) L)) = g₂) (η : ℝ) (d : ℂ) :
    preIntegrandD t ⟨0, L, 0, true⟩ η d =
      (1 / (4 * Real.pi : ℂ) * Matrix.trace (wardBorn t.factorTerm.kin f d * ((1 / 2 : ℂ) • D4.γ (cvec ⟨1, 0, 0⟩)))) *
        (twoConst * (twoPoles c (η / (2 * t.factorTerm.kin.q.minus)) p₁ p₂ p₃ * twoSum t.kin.T f anti c K g₁ g₂)) := by
  have ho : pairOnTargets (wilChain anti : List (Fin (wilD f anti (c.getD true) (c.getD false)).g.nH)) t.pairProj = true := by
    rw [hp]; cases anti <;> rfl
  set Tr := Matrix.trace (wardBorn t.factorTerm.kin f d * ((1 / 2 : ℂ) • D4.γ (cvec ⟨1, 0, 0⟩))) with hTr
  set κ := (4 * Real.pi : ℂ) ^ 2 * twoPoles c (η / (2 * t.factorTerm.kin.q.minus)) p₁ p₂ p₃ with hκ
  have hM : ∀ μT : Fin 14 → Fin 4,
      (-(photonSplit d t.factorTerm.kin.projectorP t.factorTerm.kin.q t.factorTerm.kin.Q t.factorTerm.kin.i).1) •
          pairHardMatD t.factorTerm ⟨0, L, 0, true⟩ η d .metric (wilChain anti) μT +
        (photonSplit d t.factorTerm.kin.projectorP t.factorTerm.kin.q t.factorTerm.kin.Q t.factorTerm.kin.i).2 •
          pairHardMatD t.factorTerm ⟨0, L, 0, true⟩ η d .momenta (wilChain anti) μT =
      (κ * (DiracModel4.g (cvec wilsonDir) (Chain.basisSlot (μT 12)) * DiracModel4.g (cvec wilsonDir) (Chain.basisSlot (μT 13)))) •
        wardBorn t.factorTerm.kin f d := by
    intro μT
    have e := fun md => pairHardMatD_eq_twoPoles f anti c t.factorTerm L hinsF hresF hg8 hg11 hqm hr₁ hr₂ h8 h11 h2 h7 h6 h10 h9 h5
      η d md μT
    refine (congrArg₂ (· + ·) (congrArg _ (e .metric)) (congrArg _ (e .momenta))).trans ?_
    simp only [wardBorn, smul_add, smul_smul]
    refine congrArg₂ (· + ·) (congrArg (· • _) ?_) (congrArg (· • _) ?_) <;> ring
  have hs := sum_wilD f anti c t t.factorTerm hb L v0 v1 v2 v3
    (fun s0 s1 μ₁ μ₂ => DiracModel4.g (cvec wilsonDir) (Chain.basisSlot μ₂) * wardProj anti s0 s1 μ₁)
  rw [preIntegrandD_of_pairProj t hk (by rw [hp]; exact List.cons_ne_nil _ _) _ η d,
    preIntegrandPPD_of_pairOnTargets t _ (0 : Fin 5) hch rfl ho, preIntegrandPPT_wilChain f anti c t hp L η d]
  have e : ∀ σ : Assign (wilD f anti (c.getD true) (c.getD false)), _ = _ := fun σ =>
    (congrArg (fun M : Matrix (Fin 4) (Fin 4) ℂ => ∑ u : Fin 4, ∑ v : Fin 4, M u v * pairSpinFactor t L η
      (Function.update (Function.update (fun h => spin4 ((wilD f anti (c.getD true) (c.getD false)).g.field h) (σ h).1)
        (if anti then (3 : Fin 14) else 4) u) (if anti then (4 : Fin 14) else 3) v) (pairFlow (.quark (0 : Fin 14) (1 : Fin 14))))
      (hM fun h => spin4 ((wilD f anti (c.getD true) (c.getD false)).g.field h) (σ h).1)).trans
    (pairSpin_wilD f anti _ _ t hins L η _ _)
  refine (congrArg _ ((Finset.sum_congr rfl fun σ _ => congrArg _ (e σ)).trans ?_)).trans
    (b := 1 / ((Nat.factorial 5 : ℂ) * (Nat.factorial 14 : ℂ)) * (1 / (4 * Real.pi : ℂ)) *
      (κ * Tr * twoSum t.kin.T f anti c K g₁ g₂)) ?_
  · change _ = κ * Tr * ∑ x : TwoIdx, _
    rw [← hs, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [smul_mul_assoc, Matrix.trace_smul, ← hTr, smul_eq_mul]
    simp only [wardProj]
    ring
  · rw [hκ]
    unfold twoConst
    generalize 1 / ((Nat.factorial 5 : ℂ) * (Nat.factorial 14 : ℂ)) = z
    ring

end OrderTwo

end DISFact
