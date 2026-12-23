import DISFact.Assembly.OrderOneCutRouting
import DISFact.Assembly.PartnerIdentityChain

/-! # Dirac algebra of the order-one Ward step

`d`-dimensional reduction of the hard line of the cut-adjacent graph (three slashed vectors between
the two photon vertices) and the on-shell Ward contraction that turns it into the Born matrix. Used
for [P4.h8.m15]. -/

namespace DISFact

namespace OrderOne

open _root_.DISFact.GE CtGraphs

variable {nf : ℕ}

/-- **[P4.h8.w.h1]** [GE.E24g] of the metric line `c γ^μ a̸ b̸ e̸ γ_μ` plus the zero `l̸_T` terms of two
quark lines: `c (2 e̸ a̸ b̸ − 2 b̸ a̸ e̸ + (2 − d) a̸ b̸ e̸)`. -/
theorem flatMatD_metric_vec3_lT {Γ : CutGraph nf} (H : HardSplit Γ) (hx : H.extra = true) (j : ℕ)
    (d c : ℂ) (a b e : Fin 4 → ℂ) :
    flatMatD H d [(c, [.idx j, .vec a, .vec b, .vec e, .idx j]),
        (0, [.idx j, .vec a, .vec b, .lT, .idx j]), (0, [.idx j, .lT, .vec b, .vec e, .idx j]),
        (0, [.idx j, .lT, .vec b, .lT, .idx j])] =
      c • ((2 : ℂ) • (DiracModel4.γ e * DiracModel4.γ a * DiracModel4.γ b) -
        (2 : ℂ) • (DiracModel4.γ b * DiracModel4.γ a * DiracModel4.γ e) +
        (2 - d) • (DiracModel4.γ a * DiracModel4.γ b * DiracModel4.γ e)) := by
  by_cases hc : c = 0
  · simp [flatMatD, hc, hx, Chain.uncrossSplitEps, Chain.cdrTermEps, Chain.toWord, Chain.wsum,
      Chain.LPoly.zeroW]
  · simp [flatMatD, hc, hx, Chain.uncrossSplitEps, Chain.uncrossSplit, Chain.cdrTermEps,
      Chain.cdrTerm, Chain.toWord, Chain.wsum, Chain.Atom.vecOf, Chain.ltCount, Chain.labelFree,
      Chain.DiracWord.prod, Chain.rules_γ, Chain.Atom.isLT, Chain.LPoly.zeroW, List.countP_cons,
      Chain.splitLT2, Chain.freshLabel, Chain.elimN, Chain.pickLabel, List.filterMap,
      Chain.innermost, Chain.Atom.label?, Chain.elimTerm, Chain.splitPair, Chain.splitAux,
      Chain.Atom.hasLabel, Chain.cpair, Chain.cpairRev, Chain.splitLT, mul_assoc,
      List.findSome?_cons]
    module

/-- **[P4.h8.w.h2]** [GE.E24g] of the momenta line `c P̸ a̸ b̸ e̸ P̸` plus the zero `l̸_T` terms. -/
theorem flatMatD_momenta_vec3_lT {Γ : CutGraph nf} (H : HardSplit Γ) (hx : H.extra = true)
    (d c : ℂ) (P a b e : Fin 4 → ℂ) :
    flatMatD H d [(c, [.vec P, .vec a, .vec b, .vec e, .vec P]),
        (0, [.vec P, .vec a, .vec b, .lT, .vec P]), (0, [.vec P, .lT, .vec b, .vec e, .vec P]),
        (0, [.vec P, .lT, .vec b, .lT, .vec P])] =
      c • (DiracModel4.γ P * (DiracModel4.γ a * DiracModel4.γ b * DiracModel4.γ e) *
        DiracModel4.γ P) := by
  by_cases hc : c = 0 <;>
    simp [flatMatD, hc, hx, Chain.uncrossSplitEps, Chain.uncrossSplit, Chain.cdrTermEps,
      Chain.cdrTerm, Chain.toWord, Chain.wsum, Chain.Atom.vecOf, Chain.ltCount, Chain.labelFree,
      Chain.DiracWord.prod, Chain.rules_γ, Chain.Atom.isLT, Chain.LPoly.zeroW, List.countP_cons,
      Chain.splitLT2, Chain.freshLabel, Chain.elimN, Chain.pickLabel, List.filterMap,
      Chain.innermost, Chain.Atom.label?, Chain.elimTerm, Chain.splitPair, Chain.splitAux,
      Chain.Atom.hasLabel, Chain.cpair, Chain.cpairRev, Chain.splitLT, mul_assoc,
      List.findSome?_cons]

/-- **[P4.h8.w.h3]** On-shell Ward contraction in both orders: for `p² = 0` and `n² = 0`,
`p̸ n̸ (p̸ + a n̸) = (p̸ + a n̸) n̸ p̸ = 2 (p·n) p̸`, and the exchange terms of [P4.h8.w.h1] cancel. -/
theorem ward_contraction (p n : Fin 4 → ℂ) (a : ℂ) (hp : DiracModel4.g p p = 0)
    (hn : DiracModel4.g n n = 0) {v w : Fin 4 → ℂ}
    (hvw : v = p ∧ w = p + a • n ∨ v = p + a • n ∧ w = p) :
    DiracModel4.γ v * DiracModel4.γ n * DiracModel4.γ w =
        (2 * DiracModel4.g p n) • DiracModel4.γ p ∧
      DiracModel4.γ w * DiracModel4.γ v * DiracModel4.γ n =
        DiracModel4.γ n * DiracModel4.γ v * DiracModel4.γ w := by
  have hpp : DiracModel4.γ p * DiracModel4.γ p = 0 := by
    rw [DiracModel4.slash_mul_self, hp, zero_smul]
  have hnn : DiracModel4.γ n * DiracModel4.γ n = 0 := by
    rw [DiracModel4.slash_mul_self, hn, zero_smul]
  have hc : DiracModel4.γ n * DiracModel4.γ p =
      (2 * DiracModel4.g p n) • (1 : Matrix (Fin 4) (Fin 4) ℂ) -
        DiracModel4.γ p * DiracModel4.γ n := by
    rw [eq_sub_iff_add_eq, add_comm]
    rw [DiracModel4.anticomm, Algebra.algebraMap_eq_smul_one]
  have h1 : DiracModel4.γ p * DiracModel4.γ n * DiracModel4.γ p =
      (2 * DiracModel4.g p n) • DiracModel4.γ p := by
    rw [mul_assoc, hc, mul_sub, ← mul_assoc, hpp, zero_mul, sub_zero, mul_smul_comm, mul_one]
  rcases hvw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · constructor
    · rw [map_add, map_smul, mul_add, h1, mul_smul_comm, mul_assoc _ (DiracModel4.γ n), hnn,
        mul_zero, smul_zero, add_zero]
    · rw [map_add, map_smul, add_mul, add_mul, hpp, zero_mul, zero_add, mul_add, mul_assoc _ _ (DiracModel4.γ v),
        hpp, mul_zero, zero_add, smul_mul_assoc, smul_mul_assoc, mul_smul_comm]
  · constructor
    · rw [map_add, map_smul, add_mul, add_mul, h1, smul_mul_assoc, hnn, smul_zero, zero_mul,
        add_zero]
    · rw [map_add, map_smul, mul_add, hpp, zero_add, mul_smul_comm, smul_mul_assoc,
        mul_assoc _ (DiracModel4.γ n), hnn, mul_zero, smul_zero, mul_add, mul_smul_comm, hnn,
        smul_zero, add_zero, mul_assoc, hpp, mul_zero]

/-- **[P4.h8.w.h4]** The hard line of the cut-adjacent graph with an on-shell cut quark `p` is
`2 (p·n)` times the Born matrix [R.15a.3.p2j.h22], in both photon modes and both orders of the cut
and the uncut line. -/
theorem flatMatD_ward {Γ : CutGraph nf} (H : HardSplit Γ) (hx : H.extra = true) (j : ℕ)
    (d c : ℂ) (P p n : Fin 4 → ℂ) (a : ℂ) (hp : DiracModel4.g p p = 0)
    (hn : DiracModel4.g n n = 0) {v w : Fin 4 → ℂ}
    (hvw : v = p ∧ w = p + a • n ∨ v = p + a • n ∧ w = p) :
    flatMatD H d [(c, [.idx j, .vec v, .vec n, .vec w, .idx j]),
        (0, [.idx j, .vec v, .vec n, .lT, .idx j]), (0, [.idx j, .lT, .vec n, .vec w, .idx j]),
        (0, [.idx j, .lT, .vec n, .lT, .idx j])] =
        (c * (2 * DiracModel4.g p n)) • photonChainMat d P p .metric ∧
      flatMatD H d [(c, [.vec P, .vec v, .vec n, .vec w, .vec P]),
        (0, [.vec P, .vec v, .vec n, .lT, .vec P]), (0, [.vec P, .lT, .vec n, .vec w, .vec P]),
        (0, [.vec P, .lT, .vec n, .lT, .vec P])] =
        (c * (2 * DiracModel4.g p n)) • photonChainMat d P p .momenta := by
  obtain ⟨w1, w2⟩ := ward_contraction p n a hp hn hvw
  rw [flatMatD_metric_vec3_lT H hx, flatMatD_momenta_vec3_lT H hx, w1, w2]
  constructor
  · simp only [photonChainMat]; module
  · simp only [photonChainMat, mul_smul_comm, smul_mul_assoc, smul_smul]

end OrderOne

end DISFact
