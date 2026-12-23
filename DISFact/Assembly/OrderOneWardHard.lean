import DISFact.Assembly.OrderOneWardStep
import DISFact.Assembly.OrderOneMatch

/-! # Hard matrix of the cut-adjacent representative

The pair-projected hard matrix [GE.E24x] of the representative [P4.h8.d1] on its quark flow: one
K-gluon entry, one uncut propagator, and `2 (p̂·n̄)` times the Born matrix. Used for [P4.h8.m15]. -/

namespace DISFact

namespace OrderOne

open _root_.DISFact.GE CtGraphs MeasureTheory Filter Topology

variable {nf : ℕ}

/-- **[P4.h8.w.h5a]** [P4.h8.w.h4] for multiples of the three vectors. -/
theorem flatMatD_ward_smul {Γ : CutGraph nf} (H : HardSplit Γ) (hx : H.extra = true) (j : ℕ)
    (d c : ℂ) (P p n : Fin 4 → ℂ) (a s₁ s₂ r : ℂ) (hp : DiracModel4.g p p = 0)
    (hn : DiracModel4.g n n = 0) {v w n' : Fin 4 → ℂ} (hn' : n' = r • n)
    (hvw : v = s₁ • p ∧ w = s₂ • (p + a • n) ∨ v = s₁ • (p + a • n) ∧ w = s₂ • p) :
    flatMatD H d [(c, [.idx j, .vec v, .vec n', .vec w, .idx j]),
        (0, [.idx j, .vec v, .vec n', .lT, .idx j]), (0, [.idx j, .lT, .vec n', .vec w, .idx j]),
        (0, [.idx j, .lT, .vec n', .lT, .idx j])] =
        (c * (s₁ * r * s₂) * (2 * DiracModel4.g p n)) • photonChainMat d P p .metric ∧
      flatMatD H d [(c, [.vec P, .vec v, .vec n', .vec w, .vec P]),
        (0, [.vec P, .vec v, .vec n', .lT, .vec P]), (0, [.vec P, .lT, .vec n', .vec w, .vec P]),
        (0, [.vec P, .lT, .vec n', .lT, .vec P])] =
        (c * (s₁ * r * s₂) * (2 * DiracModel4.g p n)) • photonChainMat d P p .momenta := by
  obtain ⟨v₀, w₀, hv, hw, h0⟩ : ∃ v₀ w₀, v = s₁ • v₀ ∧ w = s₂ • w₀ ∧
      (v₀ = p ∧ w₀ = p + a • n ∨ v₀ = p + a • n ∧ w₀ = p) := by
    rcases hvw with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨_, _, h1, h2, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨_, _, h1, h2, Or.inr ⟨rfl, rfl⟩⟩
  obtain ⟨w1, w2⟩ := ward_contraction p n a hp hn h0
  rw [flatMatD_metric_vec3_lT H hx, flatMatD_momenta_vec3_lT H hx, hv, hw, hn']
  constructor
  · simp only [map_smul, smul_mul_assoc, mul_smul_comm, w1, w2, photonChainMat]; module
  · simp only [map_smul, smul_mul_assoc, mul_smul_comm, w1, photonChainMat]; module

set_option maxHeartbeats 4000000 in
/-- **[P4.h8.w.h5]** Hard matrix of the representative on the quark flow. -/
theorem pairHardMatD_adjChain (f : Fin nf) (left anti : Bool)
    (t : Term (orderOneAdjacentGraph f left anti)) (L : FullLoop (orderOneAdjacentGraph f left anti))
    (ht : t.ins = fun _ => 1) (htr : ∀ e, t.res e = none) (hg9 : t.gnum (9 : Fin 10) = .kGluon)
    {qm gp r : ℝ} (hr : r ≠ 0)
    (h9 : t.vertexMom (9 : Fin 10) L = ⟨r, 0, 0⟩)
    (h8 : t.propMom (8 : Fin 10) L = ⟨if left then 0 else -gp, qm, 0⟩)
    (h4 : t.propMom (4 : Fin 10) L = ⟨if left then -gp else 0, qm, 0⟩)
    (h5 : t.propMom (5 : Fin 10) L = ⟨if left then 0 else gp, -qm, 0⟩)
    (h7 : t.propMom (7 : Fin 10) L = ⟨if left then gp else 0, -qm, 0⟩)
    (η : ℝ) (d : ℂ) (pm : PhotonMode) (μT : Fin 10 → Fin 4) :
    pairHardMatD t ⟨0, L, 0, true⟩ η d pm (adjChain anti) μT =
      ((t.kin.charge f : ℂ) ^ 2 * (if anti then -1 else 1) *
        (-((4 * Real.pi : ℝ) : ℂ) * (2 * qm) /
          Model.SM.feynmanDenom left (-(2 * qm * gp) : ℝ) η) *
        DiracModel4.g (cvec wilsonDir) (Chain.basisSlot (μT 2))) •
      photonChainMat d (cvec t.kin.projectorP) (cvec ⟨0, qm, 0⟩) pm := by
  have hl : ∀ h, ltCoeff t 0 h = 0 := ltCoeff_zero t
  have hgl : innerGluonReps (Γ := orderOneAdjacentGraph f left anti) = [] ∧
      tgtGluonReps (Γ := orderOneAdjacentGraph f left anti) = [(2 : Fin 10)] := by
    cases left <;> cases anti <;> 
    simp (config := {decide := true}) [innerGluonReps, tgtGluonReps, gluonReps,
      List.finRange_succ, FieldKind.dual]
  have eg : ∀ k l : LC, DiracModel4.g (cvec k) (cvec l) = (LC.dot k l : ℂ) := fun k l =>
    g_cvec k l
  have hn : DiracModel4.g (cvec ⟨1, 0, 0⟩) (cvec ⟨1, 0, 0⟩) = 0 := by rw [eg]; simp [LC.dot]
  have hp : DiracModel4.g (cvec ⟨0, qm, 0⟩) (cvec ⟨0, qm, 0⟩) = 0 := by rw [eg]; simp [LC.dot]
  have hpn : DiracModel4.g (cvec ⟨0, qm, 0⟩) (cvec ⟨1, 0, 0⟩) = qm := by rw [eg]; simp [LC.dot]
  have e1 : cvec ⟨r, 0, 0⟩ = (r : ℂ) • cvec ⟨1, 0, 0⟩ := by
    funext μ; fin_cases μ <;> simp [cvec, LC.toMink] <;> ring
  have e0 : cvec ⟨0, qm, 0⟩ = (1 : ℂ) • cvec ⟨0, qm, 0⟩ := (one_smul _ _).symm
  have e2 : cvec ⟨-gp, qm, 0⟩ =
      (1 : ℂ) • (cvec ⟨0, qm, 0⟩ + (-gp : ℂ) • cvec ⟨1, 0, 0⟩) := by
    funext μ; fin_cases μ <;> simp [cvec, LC.toMink] <;> ring
  have e3 : cvec ⟨gp, -qm, 0⟩ =
      (-1 : ℂ) • (cvec ⟨0, qm, 0⟩ + (-gp : ℂ) • cvec ⟨1, 0, 0⟩) := by
    funext μ; fin_cases μ <;> simp [cvec, LC.toMink] <;> ring
  have d1 : LC.dot wilsonDir ⟨r, 0, 0⟩ = r := by simp [LC.dot, wilsonDir]
  have d2 : LC.dot ⟨-gp, qm, 0⟩ ⟨-gp, qm, 0⟩ = -(2 * qm * gp) := by simp [LC.dot]; ring
  have d3 : LC.dot ⟨gp, -qm, 0⟩ ⟨gp, -qm, 0⟩ = -(2 * qm * gp) := by simp [LC.dot]; ring
  have hrC : (r : ℂ) ≠ 0 := by exact_mod_cast hr
  cases left <;> cases anti <;> cases pm <;>
    simp (config := {decide := true}) only [ite_true, ite_false] at h8 h4 h5 h7
  all_goals
    simp (config := {decide := true}) [pairHardMatD, pairHardLineD, hgl, chainElemsD, adjChain,
      quarkLineD, vertexLineD, ctVertexLineD, ht, htr, matLine, fone, fmul, fsmul, momLine, hl,
      Canon.isCut, FieldKind.dual, findField, Model.SM.lineRule, Model.SM.qqg, Model.SM.V_74, Model.SM.GC_11, hList,
      List.finRange_succ,
      Chain.sideConj, tgtGluonKEntry, hg9, h9, h8, h4, h5, h7, sqD, d1, d2, d3]
  all_goals
    first
    | refine ((flatMatD_ward_smul _ rfl _ d _ (cvec t.kin.projectorP) _ _ _ _ _ _ hp hn e1
        (Or.inl ⟨e0, e2⟩)).1).trans ?_
    | refine ((flatMatD_ward_smul _ rfl _ d _ (cvec t.kin.projectorP) _ _ _ _ _ _ hp hn e1
        (Or.inl ⟨e0, e3⟩)).1).trans ?_
    | refine ((flatMatD_ward_smul _ rfl _ d _ (cvec t.kin.projectorP) _ _ _ _ _ _ hp hn e1
        (Or.inr ⟨e2, e0⟩)).1).trans ?_
    | refine ((flatMatD_ward_smul _ rfl _ d _ (cvec t.kin.projectorP) _ _ _ _ _ _ hp hn e1
        (Or.inr ⟨e3, e0⟩)).1).trans ?_
    | refine ((flatMatD_ward_smul _ rfl 0 d _ (cvec t.kin.projectorP) _ _ _ _ _ _ hp hn e1
        (Or.inl ⟨e0, e2⟩)).2).trans ?_
    | refine ((flatMatD_ward_smul _ rfl 0 d _ (cvec t.kin.projectorP) _ _ _ _ _ _ hp hn e1
        (Or.inl ⟨e0, e3⟩)).2).trans ?_
    | refine ((flatMatD_ward_smul _ rfl 0 d _ (cvec t.kin.projectorP) _ _ _ _ _ _ hp hn e1
        (Or.inr ⟨e2, e0⟩)).2).trans ?_
    | refine ((flatMatD_ward_smul _ rfl 0 d _ (cvec t.kin.projectorP) _ _ _ _ _ _ hp hn e1
        (Or.inr ⟨e3, e0⟩)).2).trans ?_
  all_goals
    rw [hpn]
    try rw [← neg_smul]
    refine congrArg (· • _) ?_
    clear * - hrC
    generalize Model.SM.feynmanDenom _ _ η = D
    by_cases hD : D = 0
    · simp [hD]
    field_simp
    ring_nf
    simp only [Complex.I_pow_four, map_ofNat]
    ring

end OrderOne

end DISFact
