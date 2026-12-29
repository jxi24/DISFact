import DISFact.Assembly.OrderOneWardHard

/-!
# [P4.h12.b] Dirac algebra of the hard line with two K gluons

The hard line of a region term with two target K gluons is `v̸₁ n̸ v̸₂ n̸ v̸₃` between the photon vertices, with `vᵢ = p + aᵢ n`,
`p` the cut quark and `n` the direction of the projected gluons (`p² = n² = 0`). For every position of the cut among the three
quark lines it is `(2 p·n)²` times the Born line `p̸`, also after the `d`-dimensional photon contraction.
-/

namespace DISFact

namespace OrderTwo

open _root_.DISFact.GE CtGraphs OrderOne

variable {nf : ℕ}

section Algebra

variable (p n : Fin 4 → ℂ) (hp : DiracModel4.g p p = 0) (hn : DiracModel4.g n n = 0)

include hn in
/-- **[P4.h12.b.a1]** `n̸ n̸ = 0`. -/
theorem slash_null : DiracModel4.γ n * DiracModel4.γ n = 0 := by
  rw [DiracModel4.slash_mul_self, hn, zero_smul]

include hp in
/-- **[P4.h12.b.a2]** `p̸ n̸ p̸ = 2 (p·n) p̸` for `p² = 0`. -/
theorem slash_sandwich : DiracModel4.γ p * DiracModel4.γ n * DiracModel4.γ p =
    (2 * DiracModel4.g p n) • DiracModel4.γ p := by
  have hc : DiracModel4.γ n * DiracModel4.γ p = (2 * DiracModel4.g p n) • (1 : Matrix (Fin 4) (Fin 4) ℂ) -
      DiracModel4.γ p * DiracModel4.γ n := by
    rw [eq_sub_iff_add_eq, add_comm, DiracModel4.anticomm, Algebra.algebraMap_eq_smul_one]
  rw [mul_assoc, hc, mul_sub, ← mul_assoc, slash_null p hp, zero_mul, sub_zero, mul_smul_comm, mul_one]

include hp hn in
/-- **[P4.h12.b.a3] One K gluon on the hard line:** `(p̸ + a n̸) n̸ (p̸ + b n̸) = 2 (p·n) p̸`, with both lines off shell. -/
theorem ward_step (a b : ℂ) : DiracModel4.γ (p + a • n) * DiracModel4.γ n * DiracModel4.γ (p + b • n) =
    (2 * DiracModel4.g p n) • DiracModel4.γ p := by
  have h1 : DiracModel4.γ (p + a • n) * DiracModel4.γ n = DiracModel4.γ p * DiracModel4.γ n := by
    rw [map_add, map_smul, add_mul, smul_mul_assoc, slash_null n hn, smul_zero, add_zero]
  rw [h1, map_add, map_smul, mul_add, slash_sandwich p n hp, mul_smul_comm, mul_assoc, slash_null n hn, mul_zero, smul_zero,
    add_zero]

include hp hn in
/-- **[P4.h12.b.a4] Two K gluons on the hard line:** `v̸₁ n̸ v̸₂ n̸ v̸₃ = (2 p·n)² p̸`, `vᵢ = p + aᵢ n`. -/
theorem ward_step_two (a b c : ℂ) :
    DiracModel4.γ (p + a • n) * DiracModel4.γ n * DiracModel4.γ (p + b • n) * DiracModel4.γ n * DiracModel4.γ (p + c • n) =
      (2 * DiracModel4.g p n) ^ 2 • DiracModel4.γ p := by
  have h := ward_step p n hp hn 0 c
  rw [zero_smul, add_zero] at h
  rw [ward_step p n hp hn, smul_mul_assoc, smul_mul_assoc, h, smul_smul, sq]

include hp hn in
/-- **[P4.h12.b.a5]** The exchange terms of the photon contraction of five slashed vectors cancel: `e̸ (v̸₁ n̸ v̸₂ n̸) = n̸ (v̸₁ n̸ v̸₂) e̸`. -/
theorem ward_exchange_outer (a b c : ℂ) :
    DiracModel4.γ (p + c • n) * (DiracModel4.γ (p + a • n) * DiracModel4.γ n * DiracModel4.γ (p + b • n) * DiracModel4.γ n) =
      DiracModel4.γ n * (DiracModel4.γ (p + a • n) * DiracModel4.γ n * DiracModel4.γ (p + b • n)) * DiracModel4.γ (p + c • n) := by
  rw [ward_step p n hp hn]
  simp only [map_add, map_smul, smul_mul_assoc, mul_smul_comm, add_mul, mul_add]
  rw [← mul_assoc, slash_null p hp, mul_assoc (DiracModel4.γ n) _ (DiracModel4.γ p), slash_null p hp]
  simp only [mul_assoc, smul_zero, zero_add, slash_null n hn, mul_zero]
  first | done | exact smul_comm _ _ _ | (simp [smul_comm c])

include hn in
/-- **[P4.h12.b.a6]** The inner exchange terms vanish: `v̸₂ v̸₁ n̸ n̸ v̸₃ = 0`. -/
theorem ward_exchange_inner (u v w : Fin 4 → ℂ) : DiracModel4.γ v * (DiracModel4.γ u * DiracModel4.γ n) * DiracModel4.γ n *
    DiracModel4.γ w = 0 := by
  rw [mul_assoc (DiracModel4.γ v), mul_assoc (DiracModel4.γ u), slash_null n hn, mul_zero, mul_zero, zero_mul]

include hp hn in
/-- **[P4.h12.b.a7]** The inner exchange terms vanish: `n̸ v̸₁ v̸₂ n̸ v̸₃ = 2 (p·n) (a₂ − a₁) n̸ n̸ …`, that is `0`. -/
theorem ward_exchange_inner' (a b : ℂ) (w : Fin 4 → ℂ) : DiracModel4.γ n * DiracModel4.γ (p + a • n) * DiracModel4.γ (p + b • n) *
    DiracModel4.γ n * DiracModel4.γ w = 0 := by
  have h : DiracModel4.γ n * DiracModel4.γ (p + a • n) * DiracModel4.γ (p + b • n) * DiracModel4.γ n = 0 := by
    have h1 : DiracModel4.γ n * DiracModel4.γ (p + a • n) = DiracModel4.γ n * DiracModel4.γ p := by
      rw [map_add, map_smul, mul_add, mul_smul_comm, slash_null n hn, smul_zero, add_zero]
    have h2 : DiracModel4.γ (p + b • n) * DiracModel4.γ n = DiracModel4.γ p * DiracModel4.γ n := by
      rw [map_add, map_smul, add_mul, smul_mul_assoc, slash_null n hn, smul_zero, add_zero]
    rw [h1, mul_assoc, h2, mul_assoc, ← mul_assoc (DiracModel4.γ p), slash_null p hp, zero_mul, mul_zero]
  rw [h, zero_mul]

end Algebra

/-- **[P4.h12.b.d2]** The five-vector hard line between two photon atoms, with the zero `l̸_T` terms of its three quark lines. -/
def hardLineFive (x y : Chain.Atom (Fin 4 → ℂ)) (c : ℂ) (v₁ n₁ v₂ n₂ v₃ : Fin 4 → ℂ) : List (Chain.FTerm (Fin 4 → ℂ)) :=
  [(c, [x, .vec v₁, .vec n₁, .vec v₂, .vec n₂, .vec v₃, y]), (0, [x, .vec v₁, .vec n₁, .vec v₂, .vec n₂, .lT, y]),
    (0, [x, .vec v₁, .vec n₁, .lT, .vec n₂, .vec v₃, y]), (0, [x, .vec v₁, .vec n₁, .lT, .vec n₂, .lT, y]),
    (0, [x, .lT, .vec n₁, .vec v₂, .vec n₂, .vec v₃, y]), (0, [x, .lT, .vec n₁, .vec v₂, .vec n₂, .lT, y]),
    (0, [x, .lT, .vec n₁, .lT, .vec n₂, .vec v₃, y]), (0, [x, .lT, .vec n₁, .lT, .vec n₂, .lT, y])]

set_option maxHeartbeats 4000000 in
/-- **[P4.h12.b.a8]** [GE.E24g] of the metric line `c γ^μ a̸ b̸ e̸ f̸ g̸ γ_μ`, [P4.h8.w.h1] for five vectors. -/
theorem flatMatD_metric_vec5_lT {Γ : CutGraph nf} (H : HardSplit Γ) (hx : H.extra = true) (j : ℕ) (d c : ℂ)
    (a b e f g : Fin 4 → ℂ) :
    flatMatD H d (hardLineFive (.idx j) (.idx j) c a b e f g) =
      c • ((2 : ℂ) • (DiracModel4.γ g * DiracModel4.γ a * DiracModel4.γ b * DiracModel4.γ e * DiracModel4.γ f) -
        (2 : ℂ) • (DiracModel4.γ f * DiracModel4.γ a * DiracModel4.γ b * DiracModel4.γ e * DiracModel4.γ g) +
        (2 : ℂ) • (DiracModel4.γ e * DiracModel4.γ a * DiracModel4.γ b * DiracModel4.γ f * DiracModel4.γ g) -
        (2 : ℂ) • (DiracModel4.γ b * DiracModel4.γ a * DiracModel4.γ e * DiracModel4.γ f * DiracModel4.γ g) +
        (2 - d) • (DiracModel4.γ a * DiracModel4.γ b * DiracModel4.γ e * DiracModel4.γ f * DiracModel4.γ g)) := by
  by_cases hc : c = 0
  · simp [hardLineFive, flatMatD, hc, hx, Chain.uncrossSplitEps, Chain.cdrTermEps, Chain.toWord, Chain.wsum,
      Chain.LPoly.zeroW]
  · simp [hardLineFive, flatMatD, hc, hx, Chain.uncrossSplitEps, Chain.uncrossSplit, Chain.cdrTermEps,
      Chain.cdrTerm, Chain.toWord, Chain.wsum, Chain.Atom.vecOf, Chain.ltCount, Chain.labelFree,
      Chain.DiracWord.prod, Chain.rules_γ, Chain.Atom.isLT, Chain.LPoly.zeroW, List.countP_cons,
      Chain.splitLT2, Chain.freshLabel, Chain.elimN, Chain.pickLabel, List.filterMap,
      Chain.innermost, Chain.Atom.label?, Chain.elimTerm, Chain.splitPair, Chain.splitAux,
      Chain.Atom.hasLabel, Chain.cpair, Chain.cpairRev, Chain.splitLT, mul_assoc,
      List.findSome?_cons]
    module

set_option maxHeartbeats 4000000 in
/-- **[P4.h12.b.a9]** [GE.E24g] of the momenta line `c P̸ a̸ b̸ e̸ f̸ g̸ P̸`, [P4.h8.w.h2] for five vectors. -/
theorem flatMatD_momenta_vec5_lT {Γ : CutGraph nf} (H : HardSplit Γ) (hx : H.extra = true) (d c : ℂ)
    (P a b e f g : Fin 4 → ℂ) :
    flatMatD H d (hardLineFive (.vec P) (.vec P) c a b e f g) =
      c • (DiracModel4.γ P * (DiracModel4.γ a * DiracModel4.γ b * DiracModel4.γ e * DiracModel4.γ f * DiracModel4.γ g) *
        DiracModel4.γ P) := by
  by_cases hc : c = 0 <;>
    simp [hardLineFive, flatMatD, hc, hx, Chain.uncrossSplitEps, Chain.uncrossSplit, Chain.cdrTermEps,
      Chain.cdrTerm, Chain.toWord, Chain.wsum, Chain.Atom.vecOf, Chain.ltCount, Chain.labelFree,
      Chain.DiracWord.prod, Chain.rules_γ, Chain.Atom.isLT, Chain.LPoly.zeroW, List.countP_cons,
      Chain.splitLT2, Chain.freshLabel, Chain.elimN, Chain.pickLabel, List.filterMap,
      Chain.innermost, Chain.Atom.label?, Chain.elimTerm, Chain.splitPair, Chain.splitAux,
      Chain.Atom.hasLabel, Chain.cpair, Chain.cpairRev, Chain.splitLT, mul_assoc,
      List.findSome?_cons]

/-- **[P4.h12.b.3] The hard line with two K gluons is the Born line:** `c (2 p·n)²` times the photon matrix of the Born chain
[R.15a.3.p2j.h22], in both photon modes, in `d` dimensions, for every position of the cut. -/
theorem flatMatD_ward_two {Γ : CutGraph nf} (H : HardSplit Γ) (hx : H.extra = true) (j : ℕ) (d c : ℂ)
    (P p n : Fin 4 → ℂ) (a₁ a₂ a₃ : ℂ) (hp : DiracModel4.g p p = 0) (hn : DiracModel4.g n n = 0) :
    flatMatD H d (hardLineFive (.idx j) (.idx j) c (p + a₁ • n) n (p + a₂ • n) n (p + a₃ • n)) =
        (c * (2 * DiracModel4.g p n) ^ 2) • photonChainMat d P p .metric ∧
      flatMatD H d (hardLineFive (.vec P) (.vec P) c (p + a₁ • n) n (p + a₂ • n) n (p + a₃ • n)) =
        (c * (2 * DiracModel4.g p n) ^ 2) • photonChainMat d P p .momenta := by
  have h1 := ward_exchange_outer p n hp hn a₁ a₂ a₃
  have h2 := ward_exchange_inner n hn (p + a₁ • n) (p + a₂ • n) (p + a₃ • n)
  have h3 := ward_exchange_inner' p n hp hn a₁ a₂ (p + a₃ • n)
  have h4 := ward_step_two p n hp hn a₁ a₂ a₃
  simp only [← mul_assoc] at h1 h2 h3
  rw [flatMatD_metric_vec5_lT H hx, flatMatD_momenta_vec5_lT H hx, h1, h2, h3, h4]
  constructor
  · simp only [photonChainMat]; module
  · simp only [photonChainMat, mul_smul_comm, smul_mul_assoc, smul_smul]

end OrderTwo

end DISFact
