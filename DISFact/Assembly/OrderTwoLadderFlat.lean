import DISFact.Assembly.OrderTwoLadderExchange
import DISFact.Graphs.PartonicQuarkChain
import DISFact.Assembly.PartnerIdentity
import DISFact.Assembly.UVCrossedFlat

/-!
# [P4.h11.c3.f] The Dirac line of the ladder

The flat line `γ^α k̸ (γ⁺/2) k̸ γ_α` of the ladder with the regulated transverse part of `k`, reduced in
`d` dimensions, and the quark lines [GE.E22] it is made of.
-/

namespace DISFact

namespace OrderTwo

open CutGraph _root_.DISFact.GE CtGraphs

variable {nf : ℕ} {Γ : CutGraph nf}

set_option maxHeartbeats 1600000 in
open Chain in
/-- **[P4.h11.c3.f.h1]** The rung `γ^α (a̸ + c l̸_T) g̸ (a̸ + c l̸_T) γ_α` in the scheme `r = 2`, `d ≠ 4`. -/
theorem flatMatD_ladder (H : HardSplit Γ) (hx : H.extra = true) {d : ℂ} (hd : d ≠ 4) (C c : ℂ)
    (a g : Fin 4 → ℂ) (r : ℕ) :
    flatMatD H d [(C, [.idx r, .vec a, .vec g, .vec a, .idx r]),
        (C * c, [.idx r, .vec a, .vec g, .lT, .idx r]),
        (C * c, [.idx r, .lT, .vec g, .vec a, .idx r]),
        (C * c ^ 2, [.idx r, .lT, .vec g, .lT, .idx r])] =
      (C * (2 - d)) • (DiracModel4.γ a * (DiracModel4.γ g * DiracModel4.γ a) -
        (c ^ 2 * (H.lsq : ℂ)) • DiracModel4.γ g) := by
  obtain ⟨hn, h1, h2⟩ := gamma_lc_squares
  obtain ⟨hn', h1', h2'⟩ := gamma_lc_squares_mul (DiracModel4.γ g)
  have hS := gamma_lc_sandwich g
  have ha := DiracModel4.slash_mul_self a
  have ha' : ∀ X : Matrix (Fin 4) (Fin 4) ℂ, DiracModel4.γ a * (DiracModel4.γ a * X) =
      DiracModel4.g a a • X := fun X => by rw [← mul_assoc, ha, smul_mul_assoc, one_mul]
  obtain ⟨u, hu, hu'⟩ : ∃ u : ℂ, C * c ^ 2 / (d - 4) = u ∧ C * c ^ 2 = u * (d - 4) :=
    ⟨_, rfl, (div_mul_cancel₀ _ (sub_ne_zero.2 hd)).symm⟩
  have hR : (C * (2 - d)) • (DiracModel4.γ a * (DiracModel4.γ g * DiracModel4.γ a) -
        (c ^ 2 * (H.lsq : ℂ)) • DiracModel4.γ g) =
      (C * (2 - d)) • (DiracModel4.γ a * (DiracModel4.γ g * DiracModel4.γ a)) -
        (u * (d - 4) * (2 - d) * (H.lsq : ℂ)) • DiracModel4.γ g := by
    rw [← hu']; module
  rw [hR]
  by_cases hC : C = 0
  · have : u = 0 := by rw [← hu, hC]; simp
    simp [flatMatD, hC, hx, this, uncrossSplitEps, toWord, wsum, LPoly.zeroW]
  by_cases hc : c = 0
  · have : u = 0 := by rw [← hu, hc]; simp
    simp [flatMatD, hC, hc, hx, this, uncrossSplitEps, cdrTermEps, toWord,
      wsum, Atom.vecOf, ltCount, labelFree, DiracWord.prod, rules_γ, Atom.isLT, LPoly.zeroW,
      List.countP_cons, List.findSome?_cons, elimN, pickLabel, List.filterMap, innermost, Atom.label?, elimTerm,
      splitPair, splitAux, Atom.hasLabel, cpair, cpairRev, ha, ha']
    module
  · simp [-Complex.coe_smul, flatMatD, hC, hc, hx, uncrossSplitEps, cdrTermEps, toWord,
      wsum, Atom.vecOf, ltCount, labelFree, DiracWord.prod, rules_γ, Atom.isLT, LPoly.zeroW,
      List.countP_cons, List.findSome?_cons, elimN, pickLabel, List.filterMap, innermost, Atom.label?, elimTerm,
      splitPair, splitAux, Atom.hasLabel, cpair, cpairRev, mul_assoc, splitLT2, freshLabel, splitLT, ha, ha']
    simp only [hu, hS, hn, h1, h2, hn', h1', h2', mul_sub, mul_smul_comm, mul_one]
    module

/-- **[P4.h11.c3.f.d1] Numerator of the ladder** `2X² γ⁻ + 2X v̸_T + (v² + ρ²) γ⁺`: the matrix
`k̸ γ⁺ k̸ − k² γ⁺` for `k = (X, k⁻, v)`; `k⁻` drops out. -/
noncomputable def ladNum (X : ℝ) (v : EuclideanSpace ℝ (Fin 2)) (ρ : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  (2 * X ^ 2 : ℂ) • DiracModel4.γ (cvec ⟨1, 0, 0⟩) +
    ((‖v‖ ^ 2 + ρ ^ 2 : ℝ) : ℂ) • DiracModel4.γ (cvec ⟨0, 1, 0⟩) +
    ∑ j, ((v j : ℝ) : ℂ) • ((2 * X : ℂ) • DiracModel4.γ (cvec ⟨0, 0, EuclideanSpace.single j 1⟩))

/-- **[P4.h11.c3.f.h2]** Light-cone components of a slashed vector. -/
theorem gamma_cvec (X m : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    DiracModel4.γ (cvec ⟨X, m, v⟩) = (X : ℂ) • DiracModel4.γ (cvec ⟨1, 0, 0⟩) +
      (m : ℂ) • DiracModel4.γ (cvec ⟨0, 1, 0⟩) +
        ∑ j, ((v j : ℝ) : ℂ) • DiracModel4.γ (cvec ⟨0, 0, EuclideanSpace.single j 1⟩) := by
  have h : cvec ⟨X, m, v⟩ = (X : ℂ) • cvec ⟨1, 0, 0⟩ + (m : ℂ) • cvec ⟨0, 1, 0⟩ +
      (((v 0 : ℝ) : ℂ) • cvec ⟨0, 0, EuclideanSpace.single 0 1⟩ +
        ((v 1 : ℝ) : ℂ) • cvec ⟨0, 0, EuclideanSpace.single 1 1⟩) := by
    funext μ
    fin_cases μ <;> simp [cvec, LC.toMink] <;> ring
  rw [h, Fin.sum_univ_two]
  simp only [map_add, map_smul]

/-- **[P4.h11.c3.f.h3]** `k̸ γ⁺ k̸ + ρ² γ⁺` is the numerator [P4.h11.c3.f.d1]. -/
theorem slash_plus_slash (X m : ℝ) (v : EuclideanSpace ℝ (Fin 2)) (ρ : ℝ) :
    DiracModel4.γ (cvec ⟨X, m, v⟩) * (DiracModel4.γ (cvec ⟨0, 1, 0⟩) * DiracModel4.γ (cvec ⟨X, m, v⟩)) +
      ((ρ ^ 2 : ℝ) : ℂ) • DiracModel4.γ (cvec ⟨0, 1, 0⟩) = ladNum X v ρ := by
  rw [DiracModel4.slash_swap (cvec ⟨X, m, v⟩) (cvec ⟨0, 1, 0⟩), mul_sub, mul_smul_comm, mul_one, ← mul_assoc,
    DiracModel4.slash_mul_self, smul_mul_assoc, one_mul, g_cvec, g_cvec, gamma_cvec X m v]
  have e1 : LC.dot ⟨X, m, v⟩ ⟨0, 1, 0⟩ = X := by simp [LC.dot]
  have e2 : LC.dot ⟨X, m, v⟩ ⟨X, m, v⟩ = 2 * X * m - ‖v‖ ^ 2 := by
    rw [LC.dot, real_inner_self_eq_norm_sq]; ring
  rw [e1, e2]
  unfold ladNum
  rw [Fin.sum_univ_two, Fin.sum_univ_two]
  push_cast
  module

/-! ### Lines and vertices -/

/-- **[P4.h11.c3.f.h4]** A quark line at the target. -/
theorem quarkLineD_target (t : Term Γ) (hins : ∀ h, t.ins h = 1) (H : HardSplit Γ) (η : ℝ)
    {ho : Fin Γ.g.nH} (hT : (Γ.g.kind (Γ.g.vtx ho) == .target ||
      Γ.g.kind (Γ.g.vtx (Γ.g.pair ho)) == .target) = true) : quarkLineD t H η ho = fone := by
  simp only [quarkLineD, hT, ite_true, hins, PartonicEval.matLine_one]
  simp [fmul, fone]

/-- **[P4.h11.c3.f.h5]** An uncut quark line. -/
theorem quarkLineD_uncut (t : Term Γ) (hins : ∀ h, t.ins h = 1) (hres : ∀ h, t.res h = none)
    (H : HardSplit Γ) (η : ℝ) {ho : Fin Γ.g.nH}
    (hT : (Γ.g.kind (Γ.g.vtx ho) == .target || Γ.g.kind (Γ.g.vtx (Γ.g.pair ho)) == .target) = false)
    (hc : Canon.isCut Γ ho = false) :
    quarkLineD t H η ho = fsmul (Chain.sideConj (Γ.side (Γ.g.vtx ho)) Complex.I /
      Model.SM.feynmanDenom (Γ.side (Γ.g.vtx ho)) (sqD t H ho) η) (momLine t H ho (t.propMom ho H.loops)) := by
  simp only [quarkLineD, hT, hc, hres, Bool.false_eq_true, ite_false, hins, PartonicEval.matLine_one]
  simp [fmul, fone, fsmul, momLine]

/-- **[P4.h11.c3.f.h6]** A cut quark line whose regulated coefficient is `0`; `hc` is its half-edge on
the left. -/
theorem quarkLineD_cut (t : Term Γ) (hins : ∀ h, t.ins h = 1) (hres : ∀ h, t.res h = none)
    (H : HardSplit Γ) (η : ℝ) {ho hl : Fin Γ.g.nH}
    (hT : (Γ.g.kind (Γ.g.vtx ho) == .target || Γ.g.kind (Γ.g.vtx (Γ.g.pair ho)) == .target) = false)
    (hc : Canon.isCut Γ ho = true) (hl' : (if Γ.side (Γ.g.vtx ho) then ho else Γ.g.pair ho) = hl)
    (h0 : ltCoeff t H.dir hl = 0) :
    quarkLineD t H η ho = [(1, [.vec (cvec (t.propMom hl H.loops))]), (0, [.lT])] := by
  simp only [quarkLineD, hT, hc, hres, Bool.false_eq_true, ite_false, ite_true, hins,
    PartonicEval.matLine_one, hl']
  simp [fmul, fone, momLine, h0]

/-- **[P4.h11.c3.f.h7] The rung of the ladder:** vertex, propagator, `γ⁺/2`, propagator on the other side of the cut,
vertex, for the momentum `σk`, `σ = ±1`, on both lines. -/
theorem flatMatD_rungLine (H : HardSplit Γ) (hx : H.extra = true) {d : ℂ} (hd : d ≠ 4) (g : ℂ) (r : ℕ)
    (X m : ℝ) (v : EuclideanSpace ℝ (Fin 2)) (ρ η : ℝ) (hlsq : H.lsq = -ρ ^ 2) {σ c S : ℂ} (s : Bool)
    (hσ : σ = 1 ∨ σ = -1) (hc : c ^ 2 = 1) :
    flatMatD H d (fsmul g (fmul (fsmul (Chain.sideConj s (Complex.I * (4 * Real.pi : ℝ))) [(1, [.idx r])])
      (fmul (fsmul (Chain.sideConj s Complex.I / Model.SM.feynmanDenom s S η)
          [(1, [.vec (σ • cvec ⟨X, m, v⟩)]), (c, [.lT])])
        (fmul gPlusLine
          (fmul (fsmul (Chain.sideConj (!s) Complex.I / Model.SM.feynmanDenom (!s) S η)
              [(1, [.vec (σ • cvec ⟨X, m, v⟩)]), (c, [.lT])])
            (fsmul (Chain.sideConj (!s) (Complex.I * (4 * Real.pi : ℝ))) [(1, [.idx r])])))))) =
      (g * (8 * Real.pi ^ 2 * (2 - d)) *
        ((S + Complex.I * η) * (S - Complex.I * η))⁻¹) • ladNum X v ρ := by
  set C : ℂ := g * (8 * Real.pi ^ 2) * ((S + Complex.I * η) * (S - Complex.I * η))⁻¹ with hC
  have e : ∀ z : ℂ, g * (Chain.sideConj s (Complex.I * (4 * Real.pi : ℝ)) *
      (Chain.sideConj s Complex.I / Model.SM.feynmanDenom s S η * (1 / 2 *
        (Chain.sideConj (!s) Complex.I / Model.SM.feynmanDenom (!s) S η *
          (Chain.sideConj (!s) (Complex.I * (4 * Real.pi : ℝ)) * z))))) = C * z := by
    intro z
    have s1 : star (Complex.I * ((4 * Real.pi : ℝ) : ℂ)) = -(Complex.I * ((4 * Real.pi : ℝ) : ℂ)) := by
      change (starRingEnd ℂ) _ = _
      rw [map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul]
    have s2 : star Complex.I = -Complex.I := Complex.conj_I
    have hI : Complex.I ^ 4 = 1 := Complex.I_pow_four
    cases s <;>
      simp only [Chain.sideConj, Model.SM.feynmanDenom, Chain.i0Sign, ite_true, Bool.false_eq_true, ite_false,
        Bool.not_false, Bool.not_true, s1, s2, hC, mul_inv, div_eq_mul_inv] <;>
      push_cast <;> ring_nf <;> rw [hI] <;> ring_nf
  have key := flatMatD_ladder H hx hd C c (σ • cvec ⟨X, m, v⟩) (cvec ⟨0, 1, 0⟩) r
  have hl : fsmul g (fmul (fsmul (Chain.sideConj s (Complex.I * (4 * Real.pi : ℝ))) [(1, [.idx r])])
      (fmul (fsmul (Chain.sideConj s Complex.I / Model.SM.feynmanDenom s S η)
          [(1, [.vec (σ • cvec ⟨X, m, v⟩)]), (c, [.lT])])
        (fmul gPlusLine
          (fmul (fsmul (Chain.sideConj (!s) Complex.I / Model.SM.feynmanDenom (!s) S η)
              [(1, [.vec (σ • cvec ⟨X, m, v⟩)]), (c, [.lT])])
            (fsmul (Chain.sideConj (!s) (Complex.I * (4 * Real.pi : ℝ))) [(1, [.idx r])]))))) =
      [(C, [.idx r, .vec (σ • cvec ⟨X, m, v⟩), .vec (cvec ⟨0, 1, 0⟩), .vec (σ • cvec ⟨X, m, v⟩), .idx r]),
        (C * c, [.idx r, .vec (σ • cvec ⟨X, m, v⟩), .vec (cvec ⟨0, 1, 0⟩), .lT, .idx r]),
        (C * c, [.idx r, .lT, .vec (cvec ⟨0, 1, 0⟩), .vec (σ • cvec ⟨X, m, v⟩), .idx r]),
        (C * c ^ 2, [.idx r, .lT, .vec (cvec ⟨0, 1, 0⟩), .lT, .idx r])] := by
    have e1 := e 1
    have ec := e c
    have ecc := e (c ^ 2)
    simp only [mul_one] at e1
    simp only [fmul, fsmul, gPlusLine, List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.cons_append, List.nil_append, mul_one, List.cons.injEq, Prod.mk.injEq, and_true]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [← e1]
    · rw [← ec]; ring
    · rw [← ec]; ring
    · rw [← ecc]; ring
  rw [hl, key, hlsq, hc, one_mul, map_smul, smul_mul_assoc, mul_smul_comm, mul_smul_comm, smul_smul]
  have hσ2 : σ * σ = 1 := by rcases hσ with h | h <;> rw [h] <;> norm_num
  rw [hσ2, one_smul, ← slash_plus_slash X m v ρ, hC]
  push_cast
  module

end OrderTwo

end DISFact
