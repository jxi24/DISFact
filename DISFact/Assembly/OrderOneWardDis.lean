import DISFact.Assembly.OrderOneWardPdf

/-! # DIS side of the order-one Ward step

The loop integral of the projected cut-adjacent graph as the common pole integral [P4.h8.w.d14] at
the rescaled regulator `η/(2q⁻)`, times the Born factor. Used for [P4.h8.m15]. -/

namespace DISFact

namespace OrderOne

open _root_.DISFact.GE CtGraphs MeasureTheory Filter Topology

variable {nf : ℕ}

/-- **[P4.h8.w.d32]** Born matrix of the projected photon at cut-quark momentum `(0, q̂⁻, 0)`. -/
noncomputable def wardBorn (k : Kin nf) (f : Fin nf) (d : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  let ab := photonSplit d k.projectorP k.q k.Q k.i
  (-ab.1) • ((k.charge f : ℂ) ^ 2 •
      photonChainMat d (cvec k.projectorP) (cvec ⟨0, k.q.minus, 0⟩) .metric) +
    ab.2 • ((k.charge f : ℂ) ^ 2 •
      photonChainMat d (cvec k.projectorP) (cvec ⟨0, k.q.minus, 0⟩) .momenta)

/-- **[P4.h8.w.h49]** The struck-line propagator with the Ward numerator is the Wilson pole at
`η/(2q⁻)` ([P4.h8.h14]). -/
theorem ward_propagator (left : Bool) {qm : ℝ} (hqm : 0 < qm) (s η : ℝ) :
    -((4 * Real.pi : ℝ) : ℂ) * (2 * qm) /
        Model.SM.feynmanDenom left (-(2 * qm * s) : ℝ) η =
      4 * Real.pi * wardKernel left (η / (2 * qm)) s := by
  have hq : (qm : ℂ) ≠ 0 := by exact_mod_cast hqm.ne'
  have h : Model.SM.feynmanDenom left (-(2 * qm * s) : ℝ) η =
      -(2 * qm) * ((s : ℂ) - ((Chain.i0Sign left * (η / (2 * qm)) : ℝ) : ℂ) * Complex.I) := by
    unfold Model.SM.feynmanDenom
    push_cast
    field_simp
    ring
  rw [h]
  unfold wardKernel
  have h2 : (-(2 * (qm : ℂ))) ≠ 0 := neg_ne_zero.2 (mul_ne_zero two_ne_zero hq)
  rw [show -((4 * Real.pi : ℝ) : ℂ) * (2 * qm) = -(2 * (qm : ℂ)) * (4 * Real.pi) by push_cast; ring,
    mul_div_mul_left _ _ h2, div_eq_mul_inv]

/-- **[P4.h8.w.h50]** The cut-adjacent graph has no closed loop. -/
theorem closedFermionLoops_adjacent_zero (f : Fin nf) (left anti : Bool) :
    closedFermionLoops (Γ := orderOneAdjacentGraph f left anti) = 0 := by
  have hacyclic : ∀ h : Fin (orderOneAdjacentGraph f left anti).g.nH,
      h ∉ walkQuark (orderOneAdjacentGraph f left anti).g.nH h := by
    cases anti <;> intro h <;> fin_cases h <;> simp (config := {decide := true})
      [walkQuark, nextQuark, findField, hList, List.finRange_succ, List.filter, FieldKind.dual]
  have hslots := fun v f' => slots_adjacent f left anti v (.quark f')
  have hzero (G : CutGraph nf) (ha : ∀ h : Fin G.g.nH, h ∉ walkQuark G.g.nH h) :
      closedFermionLoops (Γ := G) = 0 := by
    unfold closedFermionLoops
    rw [filter_eq_nil_of_none]
    · rfl
    · intro h _
      simp [ha h]
  exact hzero _ hacyclic

set_option maxHeartbeats 1000000 in
/-- **[P4.h8.w.h50a]** Pair-projected pre-integrand [GE.E26d] of the cut-adjacent graph on its quark
flow, in the labels of the representative. -/
theorem preIntegrandPPT_adjChain (f : Fin nf) (left anti : Bool)
    (t : Term (orderOneAdjacentGraph f left anti))
    (hp : t.pairProj = [.quark (0 : Fin 10) (1 : Fin 10)])
    (L : FullLoop (orderOneAdjacentGraph f left anti)) (η : ℝ) (d : ℂ) :
    preIntegrandPPT t ⟨0, L, 0, true⟩ η d (adjChain anti) (0 : Fin 4) =
      1 / ((Nat.factorial 4 : ℂ) * (Nat.factorial 10 : ℂ)) * (1 / (4 * Real.pi : ℂ)) *
        ∑ σ ∈ Finset.univ.filter
            (fun σ : Assign (orderOneAdjacentGraph f left anti) => tgtSpinOnly σ),
          colorFactorD t.factorTerm σ * targetFactor t σ L (0 : Fin 4) *
            ∑ u : Fin 4, ∑ v : Fin 4,
              ((-(photonSplit d t.factorTerm.kin.projectorP t.factorTerm.kin.q t.factorTerm.kin.Q
                    t.factorTerm.kin.i).1) •
                  pairHardMatD t.factorTerm ⟨0, L, 0, true⟩ η d .metric (adjChain anti)
                    (fun h => spin4 ((orderOneAdjacentGraph f left anti).g.field h) (σ h).1) +
                (photonSplit d t.factorTerm.kin.projectorP t.factorTerm.kin.q t.factorTerm.kin.Q
                    t.factorTerm.kin.i).2 •
                  pairHardMatD t.factorTerm ⟨0, L, 0, true⟩ η d .momenta (adjChain anti)
                    (fun h => spin4 ((orderOneAdjacentGraph f left anti).g.field h) (σ h).1)) u v *
              pairSpinFactor t L η (Function.update (Function.update
                (fun h => spin4 ((orderOneAdjacentGraph f left anti).g.field h) (σ h).1)
                (if anti then (3 : Fin 10) else 6) u) (if anti then (6 : Fin 10) else 3) v)
                (pairFlow (.quark (0 : Fin 10) (1 : Fin 10))) := by
  have hc := closedFermionLoops_adjacent_zero f left anti
  unfold preIntegrandPPT
  rw [hp]
  cases anti <;>
    simp only [adjChain, List.head?_cons, List.getLast?_cons_cons, List.getLast?_singleton, hc,
      pow_zero, mul_one, ite_true, ite_false, Bool.false_eq_true] <;>
    rfl

/-- **[P4.h8.w.h51]** Momenta of the projected term in the routing by `K` and `g`. -/
theorem adjTerm₀_momenta (f : Fin nf) (left anti : Bool) (k : Kin nf)
    (L : FullLoop (orderOneAdjacentGraph f left anti)) (e : Fin 10) :
    ((orderOneAdjacentGraph f left anti).g.vtx e = (0 : Fin 4) →
      (adjTerm₀ f left anti k (adjRouting f left anti)).vertexMom e L =
        lcComb (adjCoeff left e 0) (adjCoeff left e 1) (adjQ e) (L (adjK f left anti 0)) (L (adjK f left anti 1))
          k.q) ∧
    ((orderOneAdjacentGraph f left anti).g.vtx e ≠ (0 : Fin 4) →
      (adjTerm₀ f left anti k (adjRouting f left anti)).factorTerm.vertexMom e L =
        lcComb (adjCoeff left e 0) (adjCoeff left e 1) (adjQ e) ⟨(L (adjK f left anti 0)).plus, 0, 0⟩
          ⟨(L (adjK f left anti 1)).plus, 0, 0⟩ (factorKin k).q) ∧
    ((orderOneAdjacentGraph f left anti).g.vtx e ≠ (0 : Fin 4) →
      (orderOneAdjacentGraph f left anti).g.vtx ((orderOneAdjacentGraph f left anti).g.pair e) ≠
        (0 : Fin 4) →
      (adjTerm₀ f left anti k (adjRouting f left anti)).factorTerm.propMom e L =
        lcComb (adjCoeff left e 0) (adjCoeff left e 1) (adjQ e) ⟨(L (adjK f left anti 0)).plus, 0, 0⟩
          ⟨(L (adjK f left anti 1)).plus, 0, 0⟩ (factorKin k).q) := by
  have hin := inflow_adjacent f left anti (adjRouting f left anti)
  have hq : ({ k with leadingPower := k.leadingPower || true } : Kin nf).q = (factorKin k).q := by
    cases h : k.leadingPower <;> simp [factorKin, Kin.q, h]
  have hm := fun (k' : Kin nf) => projTerm_momenta (Γ := orderOneAdjacentGraph f left anti)
    (.quark (0 : Fin 10) (1 : Fin 10)) ({0} : Finset (Fin 4)) k' (adjRouting f left anti) hin e L
  refine ⟨fun h => ?_, fun h => ?_, fun h h' => ?_⟩
  · refine (hm k).2.trans ?_
    rw [ite_eq_left (Finset.mem_singleton.2 h)]
    exact lineMomentum_adjRouting f left anti k.q e L
  · refine (hm { k with leadingPower := k.leadingPower || true }).2.trans ?_
    rw [ite_eq_right (fun h2 => h (Finset.mem_singleton.1 h2)), hq]
    exact lineMomentum_adjRouting f left anti _ e (projLoops L)
  · refine (hm { k with leadingPower := k.leadingPower || true }).1.trans ?_
    rw [ite_eq_left ⟨fun h2 => h (Finset.mem_singleton.1 h2),
      fun h2 => h' (Finset.mem_singleton.1 h2)⟩, hq]
    exact lineMomentum_adjRouting f left anti _ e (projLoops L)

set_option maxHeartbeats 2000000 in
/-- **[P4.h8.w.h52]** Pre-integrand of the projected cut-adjacent term at total momentum `K` with
`K⁺ = −q̂⁺` and gluon momentum `g`, off `g⁺ = 0`. -/
theorem preIntegrandD_adjacent_eq (f : Fin nf) (left anti : Bool) (k : Kin nf)
    (hk : k.pdf = none) (hqm : 0 < (factorKin k).q.minus) (hqT : (factorKin k).q.perp = 0)
    (L : FullLoop (orderOneAdjacentGraph f left anti))
    (hK : (L (adjK f left anti 0)).plus = -(factorKin k).q.plus) (hg : (L (adjK f left anti 1)).plus ≠ 0)
    (η : ℝ) (d : ℂ) :
    preIntegrandD (adjTerm₀ f left anti k (adjRouting f left anti)) ⟨0, L, 0, true⟩ η d =
      (1 / (4 * Real.pi : ℂ) *
        Matrix.trace (wardBorn (factorKin k) f d * ((1 / 2 : ℂ) • D4.γ (cvec ⟨1, 0, 0⟩)))) *
      (wardConst anti * (wardKernel left (η / (2 * (factorKin k).q.minus)) (L (adjK f left anti 1)).plus *
        wardSum k.T f left anti (L (adjK f left anti 0)) (L (adjK f left anti 1)))) := by
  set t := adjTerm₀ f left anti k (adjRouting f left anti) with htd
  set qh := (factorKin k).q with hqh
  set s := (L (adjK f left anti 1)).plus with hs
  have h1 := (openChain_adjacent_relabel (σV := Equiv.refl _) (σH := Equiv.refl _)
    f left anti k hk (adjRouting f left anti)).1
  have hch : pairChain t = some (adjChain anti) :=
    (pairChain_of_single rfl ((openChain_congr _ (Term.base k (adjRouting f left anti)) rfl
      rfl).trans h1)).trans (by cases anti <;> rfl)
  have ho : pairOnTargets (adjChain anti : List (Fin (orderOneAdjacentGraph f left anti).g.nH))
      t.pairProj = true := by cases anti <;> rfl
  have hv := fun e => (adjTerm₀_momenta f left anti k L e).1
  have hvF := fun e => (adjTerm₀_momenta f left anti k L e).2.1
  have hpF := fun e => (adjTerm₀_momenta f left anti k L e).2.2
  obtain ⟨c0, c1, c2⟩ := lcComb_target left (L (adjK f left anti 0)) (L (adjK f left anti 1)) k.q
  -- hard matrix
  have hg9 : t.factorTerm.gnum (9 : Fin 10) = .kGluon := by
    refine ite_eq_left ⟨?_, by cases anti <;> rfl, Finset.notMem_empty _⟩
    simp [hardAttach]
  have pm : ∀ (e : Fin 10) (P M : ℝ),
      (orderOneAdjacentGraph f left anti).g.vtx e ≠ (0 : Fin 4) →
      (orderOneAdjacentGraph f left anti).g.vtx ((orderOneAdjacentGraph f left anti).g.pair e) ≠
        (0 : Fin 4) →
      ((adjCoeff left e 0 : ℝ) * -qh.plus + adjCoeff left e 1 * s + adjQ e * qh.plus = P) →
      ((adjQ e : ℝ) * qh.minus = M) → t.factorTerm.propMom e L = ⟨P, M, 0⟩ := by
    intro e P M a1 a2 a3 a4
    refine (hpF e a1 a2).trans ?_
    rw [← a3, ← a4, ← hK]
    change lcComb _ _ _ _ _ qh = _
    simp only [lcComb, hqT, smul_zero, mul_zero, add_zero, zero_add]
    rfl
  have hhard : ∀ (md : PhotonMode) (μT : Fin 10 → Fin 4),
      pairHardMatD t.factorTerm ⟨0, L, 0, true⟩ η d md (adjChain anti) μT =
      ((if anti then -1 else 1) * (4 * Real.pi * wardKernel left (η / (2 * qh.minus)) s) *
        DiracModel4.g (cvec wilsonDir) (Chain.basisSlot (μT 2))) •
      ((k.charge f : ℂ) ^ 2 •
        photonChainMat d (cvec (factorKin k).projectorP) (cvec ⟨0, qh.minus, 0⟩) md) := by
    intro md μT
    have hr : (if left then -s else s) ≠ 0 := by cases left <;> simpa using hg
    have := pairHardMatD_adjChain f left anti t.factorTerm L rfl (fun _ => rfl) hg9
      (qm := qh.minus) (gp := s) hr
      ((hvF 9 (by simp)).trans (by
        cases left <;> simp [lcComb, adjCoeff, adjQ, hs]))
      (pm 8 _ _ (by simp) (by simp) (by cases left <;> simp [adjCoeff, adjQ]) (by simp [adjQ]))
      (pm 4 _ _ (by simp) (by simp) (by cases left <;> simp [adjCoeff, adjQ]) (by simp [adjQ]))
      (pm 5 _ _ (by simp) (by simp) (by cases left <;> simp [adjCoeff, adjQ]) (by simp [adjQ]))
      (pm 7 _ _ (by simp) (by simp) (by cases left <;> simp [adjCoeff, adjQ]) (by simp [adjQ]))
      η d md μT
    rw [this, ward_propagator left hqm, smul_smul]
    refine congrArg₂ (· • ·) ?_ rfl
    change (k.charge f : ℂ) ^ 2 * _ * _ * _ = _
    ring
  have hsum := (sum_adjacent f left anti t t.factorTerm rfl L (K := L (adjK f left anti 0))
    (g := L (adjK f left anti 1))
    (((hv 0 rfl).trans (by cases left <;> rfl)).trans c0)
    ((congrArg lcNeg ((hv 1 rfl).trans (by cases left <;> rfl))).trans c1)
    (by
      have e : t.vertexMom (2 : Fin 10) L =
          lcComb 0 (if left then 1 else -1) 0 (L (adjK f left anti 0)) (L (adjK f left anti 1)) k.q :=
        (hv 2 rfl).trans (by cases left <;> rfl)
      rw [e]; exact c2)
    (wardProj anti)).trans (wardSum_eq k.T f left anti (L (adjK f left anti 0))
      (L (adjK f left anti 1))).1.symm
  set Tr := Matrix.trace (wardBorn (factorKin k) f d * ((1 / 2 : ℂ) • D4.γ (cvec ⟨1, 0, 0⟩)))
    with hTr
  set κ := (if anti then (-1 : ℂ) else 1) * (4 * Real.pi * wardKernel left (η / (2 * qh.minus)) s)
    with hκ
  -- the matrix and its contraction
  have hM : ∀ μT : Fin 10 → Fin 4,
      (-(photonSplit d (factorKin k).projectorP qh (factorKin k).Q (factorKin k).i).1) •
          pairHardMatD t.factorTerm ⟨0, L, 0, true⟩ η d .metric (adjChain anti) μT +
        (photonSplit d (factorKin k).projectorP qh (factorKin k).Q (factorKin k).i).2 •
          pairHardMatD t.factorTerm ⟨0, L, 0, true⟩ η d .momenta (adjChain anti) μT =
      (κ * DiracModel4.g (cvec wilsonDir) (Chain.basisSlot (μT 2))) •
        wardBorn (factorKin k) f d := by
    intro μT
    rw [hhard, hhard]
    simp only [wardBorn, smul_add]
    refine congrArg₂ (· + ·) (smul_comm _ _ _) (smul_comm _ _ _)
  have hpp : ∀ μT : Fin 10 → Fin 4,
      ∑ u : Fin 4, ∑ v : Fin 4,
        ((κ * DiracModel4.g (cvec wilsonDir) (Chain.basisSlot (μT 2))) •
          wardBorn (factorKin k) f d) u v *
        pairSpinFactor t L η (Function.update (Function.update μT
          (if anti then (3 : Fin 10) else 6) u) (if anti then (6 : Fin 10) else 3) v)
          (pairFlow (.quark (0 : Fin 10) (1 : Fin 10))) =
      κ * Tr * wardProj anti (μT 0) (μT 1) (μT 2) := by
    intro μT
    cases anti
    · have h4 : quarkLineMat t L η (6 : Fin 10) = 1 := by
        change t.ins (1 : Fin 10) * 1 * t.ins (6 : Fin 10) = 1
        exact (mul_one _).trans (mul_one _)
      have h0 : quarkLineMat t L η (0 : Fin 10) = 1 := by
        change t.ins (3 : Fin 10) * 1 * t.ins (0 : Fin 10) = 1
        exact (mul_one _).trans (mul_one _)
      have hs := sum_pairSpinFactor_update t L η μT
        ((κ * DiracModel4.g (cvec wilsonDir) (Chain.basisSlot (μT 2))) •
          wardBorn (factorKin k) f d) (0 : Fin 10) (1 : Fin 10)
        (by change (6 : Fin 10) ≠ 3; decide) (by change (1 : Fin 10) ≠ 6; decide)
        (by change (1 : Fin 10) ≠ 3; decide) (by change (0 : Fin 10) ≠ 6; decide)
        (by change (0 : Fin 10) ≠ 3; decide)
      change quarkLineMat t L η ((orderOneAdjacentGraph f left false).g.pair (1 : Fin 10)) = 1 at h4
      rw [h4, h0, one_mul, mul_one, smul_mul_assoc, Matrix.trace_smul, ← hTr] at hs
      refine Eq.trans hs ?_
      simp only [wardProj, Bool.false_eq_true, ite_false, smul_eq_mul]
      ring
    · have h3 : quarkLineMat t L η (3 : Fin 10) = 1 := by
        change t.ins (0 : Fin 10) * 1 * t.ins (3 : Fin 10) = 1
        exact (mul_one _).trans (mul_one _)
      have h1 : quarkLineMat t L η (1 : Fin 10) = 1 := by
        change t.ins (6 : Fin 10) * 1 * t.ins (1 : Fin 10) = 1
        exact (mul_one _).trans (mul_one _)
      have hs := sum_pairSpinFactor_pairFlow_of_antiquark t L η μT
        ((κ * DiracModel4.g (cvec wilsonDir) (Chain.basisSlot (μT 2))) •
          wardBorn (factorKin k) f d) (0 : Fin 10) (1 : Fin 10) f rfl
        (by change (3 : Fin 10) ≠ 6; decide) (by change (0 : Fin 10) ≠ 3; decide)
        (by change (0 : Fin 10) ≠ 6; decide) (by change (1 : Fin 10) ≠ 3; decide)
        (by change (1 : Fin 10) ≠ 6; decide)
      change quarkLineMat t L η ((orderOneAdjacentGraph f left true).g.pair (0 : Fin 10)) = 1 at h3
      rw [h3, h1, one_mul, mul_one, smul_mul_assoc, Matrix.trace_smul, ← hTr] at hs
      refine Eq.trans hs ?_
      simp only [wardProj, ite_true, smul_eq_mul]
      ring
  have hPPT := preIntegrandPPT_adjChain f left anti t rfl L η d
  have hfin : ∀ X : ℂ, X = κ * Tr * wardSum k.T f left anti (L (adjK f left anti 0))
        (L (adjK f left anti 1)) →
      1 / ((Nat.factorial 4 : ℂ) * (Nat.factorial 10 : ℂ)) * (1 / (4 * Real.pi : ℂ)) * X =
        (1 / (4 * Real.pi : ℂ) * Tr) * (wardConst anti *
          (wardKernel left (η / (2 * qh.minus)) s * wardSum k.T f left anti
            (L (adjK f left anti 0)) (L (adjK f left anti 1)))) := by
    rintro X rfl
    rw [hκ]
    unfold wardConst
    generalize 1 / ((Nat.factorial 4 : ℂ) * (Nat.factorial 10 : ℂ)) = c
    ring
  have hpne : t.pairProj ≠ [] := List.cons_ne_nil _ _
  rw [preIntegrandD_of_pairProj t hk hpne _ η d,
    preIntegrandPPD_of_pairOnTargets t _ (0 : Fin 4) hch rfl ho, hPPT]
  refine hfin _ ?_
  rw [← hsum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have e1 := hM (fun h => spin4 ((orderOneAdjacentGraph f left anti).g.field h) (σ h).1)
  have e2 := hpp (fun h => spin4 ((orderOneAdjacentGraph f left anti).g.field h) (σ h).1)
  rw [← e1] at e2
  refine (congrArg (colorFactorD t.factorTerm σ * targetFactor t σ L (0 : Fin 4) * ·) e2).trans ?_
  ring

set_option maxHeartbeats 1000000 in
/-- **[P4.h8.w.h53] Loop integral of the projected cut-adjacent representative** at fixed `η > 0`:
the Born factor with the cut weight `π/q̂⁻`, times the common pole integral at `η/(2q̂⁻)`. -/
theorem integral_adjacent_eq (f : Fin nf) (left anti : Bool) (k : Kin nf)
    (hk : k.pdf = none) (hT : k.T.CollinearScaling) (hqT : k.q.perp = 0)
    (hqm : 0 < (factorKin k).q.minus) (hqhT : (factorKin k).q.perp = 0)
    (hA : 0 < -(factorKin k).q.plus) (hAP : -(factorKin k).q.plus < k.T.Pplus)
    {η : ℝ} (hη : 0 < η) (ε : ℂ) :
    ∫ ℓ, termEvalDAt (adjTerm₀ f left anti k (adjRouting f left anti)) false 0 0 ℓ η ε =
      ((2 * Real.pi : ℂ) ^ 8)⁻¹ * ((Real.pi : ℂ) / (factorKin k).q.minus * (1 / (4 * Real.pi : ℂ) *
        Matrix.trace (wardBorn (factorKin k) f (4 - 2 * ε) *
          ((1 / 2 : ℂ) • D4.γ (cvec ⟨1, 0, 0⟩))))) * wardConst anti *
        ∫ q : WardVar × ℝ, wardKernel left (η / (2 * (factorKin k).q.minus)) q.2 *
          wardSlice k.T f left anti (-(factorKin k).q.plus) q.1 q.2 := by
  set qh := (factorKin k).q with hqh
  set A := -qh.plus with hAd
  set B := 1 / (4 * Real.pi : ℂ) * Matrix.trace (wardBorn (factorKin k) f (4 - 2 * ε) *
    ((1 / 2 : ℂ) • D4.γ (cvec ⟨1, 0, 0⟩))) with hB
  have hη' : 0 < η / (2 * qh.minus) := by positivity
  have hq0 : ∀ h : Fin 10, (orderOneAdjacentGraph f left anti).g.vtx h = (0 : Fin 4) →
      adjQ h = 0 := by
    intro h hh
    have : (![0, 0, 0, 1, 1, 2, 2, 3, 3, 3] : Fin 10 → Fin 4) h = 0 := hh
    clear hh; revert this; revert h; decide
  obtain ⟨j, i, hij, hsj, hV⟩ := termEvalDAt_adjTerm₀_cut f left anti k (adjRouting f left anti)
    hq0 hqm
  -- the cut line carries `K`
  have hL2 := (ward_loops f left anti).1
  have hcj : (adjRouting f left anti).loopCoeff (adjCutEnd left) (adjK f left anti 0) = 1 := by
    cases left <;> rfl
  have hci : (adjRouting f left anti).loopCoeff (adjCutEnd left) (adjK f left anti 1) = 0 := by
    cases left <;> rfl
  have hne : adjK f left anti 1 ≠ adjK f left anti 0 := loopIx_ne hL2
  have hj : j = adjK f left anti 0 := by
    rcases eq_or_eq_of_two hL2 hne j with h | h
    · exact h
    · rw [h, hci] at hsj
      exact absurd hsj (by decide)
  subst hj
  have hi : i = adjK f left anti 1 := (eq_or_eq_of_two hL2 hne i).resolve_left hij
  subst hi
  refine (integral_congr_ae (ae_of_all _ fun ℓ => hV ℓ η ε)).trans ?_
  rw [integral_const_mul]
  have hpow : 4 * (orderOneAdjacentGraph f left anti).g.loops = 8 := by rw [hL2]
  rw [hpow, mul_assoc, mul_assoc]
  refine congrArg (((2 * Real.pi : ℂ) ^ 8)⁻¹ * ·) ?_
  let P : FullLoop (orderOneAdjacentGraph f left anti) → ℂ := fun L =>
    preIntegrandD (adjTerm₀ f left anti k (adjRouting f left anti)) ⟨0, L, 0, true⟩ η (4 - 2 * ε)
  let F : LF.Momentum → LF.Momentum → ℂ := fun κ z => ∫ y : ℝ, (cutWeight k.q qh κ : ℂ) *
    P (cutLoops (adjK f left anti 0)
      ((adjRouting f left anti).loopCoeff (adjCutEnd left) (adjK f left anti 0))
      ((adjRouting f left anti).loopCoeff (adjCutEnd left) (adjK f left anti 1)) (cutHat k.q qh κ)
      ⟨z.1, y, z.2⟩)
  have h1 := integral_cut_line hL2 (adjRouting f left anti) hij hsj F
  refine Eq.trans (b := ∫ p : LF.Momentum × LF.Momentum, F p.1 p.2) h1 ?_
  -- shift of the light-front variables by the exact photon momentum
  let G : WardVar × ℝ → ℂ := fun q => (Real.pi : ℂ) / qh.minus * (B * (wardConst anti *
    (wardKernel left (η / (2 * qh.minus)) q.2 * wardSlice k.T f left anti A q.1 q.2)))
  obtain ⟨a, α, ha, hα, hreg⟩ := exists_poleRegular_wardSlice k.T hT f left anti hA hAP
  have hi := hreg.1
  rw [Function.uncurry_def] at hi
  have hGi : Integrable G :=
    (((integrable_mul_wardKernel hi left hη').const_mul (wardConst anti)).const_mul B).const_mul
      ((Real.pi : ℂ) / qh.minus)
  let v : LF.Momentum := (k.q.plus, 0)
  let H : LF.Momentum × LF.Momentum → ℂ := fun p => ∫ y : ℝ,
    (cutSlopeAbs p.1 : ℂ) * G ((cutMinusMap (-k.q.minus) p.1, (y, p.2.2)), p.2.1)
  have hae : ∀ᵐ p : LF.Momentum × LF.Momentum, F p.1 p.2 = H (p.1 + v, p.2) := by
    have h0 : ∀ᵐ s : ℝ, s ≠ 0 := by simp [ae_iff]
    have h01 : ∀ᵐ z : LF.Momentum, z.1 ≠ 0 := Measure.quasiMeasurePreserving_fst.ae h0
    have h02 : ∀ᵐ p : LF.Momentum × LF.Momentum, p.2.1 ≠ 0 :=
      Measure.quasiMeasurePreserving_snd.ae h01
    filter_upwards [h02] with p hp
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    set L' := cutLoops (adjK f left anti 0)
        ((adjRouting f left anti).loopCoeff (adjCutEnd left) (adjK f left anti 0))
        ((adjRouting f left anti).loopCoeff (adjCutEnd left) (adjK f left anti 1))
        (cutHat k.q qh p.1) ⟨p.2.1, y, p.2.2⟩ with hL'
    have l0 : L' (adjK f left anti 0) = cutHat k.q qh p.1 := by
      rw [hL', hcj, hci]
      simp [cutLoops]
    have l1 : L' (adjK f left anti 1) = ⟨p.2.1, y, p.2.2⟩ := by
      rw [hL']
      simp only [cutLoops, hne, ite_false]
    have hpre := preIntegrandD_adjacent_eq f left anti k hk hqm hqhT L' (by rw [l0]; rfl)
      (by rw [l1]; exact hp) η (4 - 2 * ε)
    rw [l0, l1] at hpre
    have v1 : (p.1 + v).1 = p.1.1 + k.q.plus := rfl
    have v2 : (p.1 + v).2 = p.1.2 := add_zero _
    have hw : cutWeight k.q qh p.1 = Real.pi / qh.minus * cutSlopeAbs (p.1 + v) := by
      have e : ∀ w a : ℝ, w / 2 * (-(a ^ 2)⁻¹) = -(w / (2 * a) / a) := fun w a => by ring
      unfold cutWeight cutSlopeAbs LF.onShellMinus
      rw [v1, v2, hqT, add_zero, e, abs_neg]
      ring
    have hKv : cutHat k.q qh p.1 = ⟨A, (cutMinusMap (-k.q.minus) (p.1 + v)).1,
        (cutMinusMap (-k.q.minus) (p.1 + v)).2⟩ := by
      have hm : ∀ w a c : ℝ, w / (2 * a) - c = w / 2 * a⁻¹ + -c := fun w a c => by ring
      unfold cutHat cutMinusMap LF.onShellMinus
      rw [v1, v2, hqT, add_zero]
      exact congrArg (fun m => LC.mk (-qh.plus) m p.1.2) (hm _ _ _)
    change (cutWeight k.q qh p.1 : ℂ) * P L' = (cutSlopeAbs (p.1 + v) : ℂ) * G _
    refine (congrArg (_ * ·) hpre).trans ?_
    change (cutWeight k.q qh p.1 : ℂ) * (B * (wardConst anti * (wardKernel left (η / (2 * qh.minus))
      p.2.1 * wardSum k.T f left anti (cutHat k.q qh p.1) ⟨p.2.1, y, p.2.2⟩))) = _
    rw [hw, hKv]
    dsimp only [G]
    rw [show wardSlice k.T f left anti A (cutMinusMap (-k.q.minus) (p.1 + v), (y, p.2.2)) p.2.1 =
      wardSum k.T f left anti ⟨A, (cutMinusMap (-k.q.minus) (p.1 + v)).1,
        (cutMinusMap (-k.q.minus) (p.1 + v)).2⟩ ⟨p.2.1, y, p.2.2⟩ from
      (wardSum_eq k.T f left anti ⟨A, (cutMinusMap (-k.q.minus) (p.1 + v)).1,
        (cutMinusMap (-k.q.minus) (p.1 + v)).2⟩ ⟨p.2.1, y, p.2.2⟩).2]
    push_cast
    ring
  refine (integral_congr_ae hae).trans ?_
  haveI := momentum_volume_invariant.1
  let e : LF.Momentum × LF.Momentum ≃ᵐ LF.Momentum × LF.Momentum :=
    (MeasurableEquiv.addRight v).prodCongr (MeasurableEquiv.refl _)
  have he : MeasurePreserving e volume volume :=
    (measurePreserving_add_right (volume : Measure LF.Momentum) v).prod
      (MeasurePreserving.id (volume : Measure LF.Momentum))
  refine (he.integral_comp' H).trans ?_
  refine (integral_cut_slice (-k.q.minus) hGi).trans ?_
  change ∫ q : WardVar × ℝ, (Real.pi : ℂ) / qh.minus * (B * (wardConst anti *
    (wardKernel left (η / (2 * qh.minus)) q.2 * wardSlice k.T f left anti A q.1 q.2))) = _
  rw [integral_const_mul, integral_const_mul, integral_const_mul]
  ring

end OrderOne

end DISFact
