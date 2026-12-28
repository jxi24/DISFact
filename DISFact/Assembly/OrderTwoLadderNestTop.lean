import DISFact.Assembly.OrderTwoLadderNestForm

/-!
# [P4.h13.reg.c.t] The nested term `T_{T} T_{T,x,y} Γ` of the rung

The term carries the pairs of `{T}` and `{T, x, y}` (B137 (A)). Its pre-integrand has the scaleless form
[P4.h13.reg.c.s.d3], so its value is `0` near `ε = 0` on every labelling, for `F₁` and `F₂`.
-/

namespace DISFact.RegionReal

open Complex Chain MeasureTheory Filter Topology _root_.DISFact.GE _root_.DISFact.PartonicEval _root_.DISFact.CtGraphs
  _root_.DISFact.OrderTwo _root_.DISFact.HardKernelReal

/-! ### Words -/

section Words

variable {nf : ℕ} {Γ : CutGraph nf} (H : HardSplit Γ) {d : ℂ}

/-- **[P4.h13.reg.c.t.a1]** One vector, and one vector between two equal labels or two vectors. -/
theorem rawMat_one (k : ℂ) (n : ℕ) (P c : Fin 4 → ℂ) :
    rawMat H d [(k, [.vec c])] = some (k • DiracModel4.γ c) ∧
    rawMat H d [(k, [.idx n, .vec c, .idx n])] = some (k • ((2 - d) • DiracModel4.γ c)) ∧
    rawMat H d [(k, [.vec P, .vec c, .vec P])] = some (k • (DiracModel4.γ P * (DiracModel4.γ c * DiracModel4.γ P))) := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · simp [rawMat, uncrossSplitEps, cdrTermEps, toWord, wsum, Atom.vecOf, ltCount, labelFree,
      DiracWord.prod, rules_γ, Atom.isLT, LPoly.zeroW, List.findSome?_cons, elimN, pickLabel,
      List.filterMap, innermost, Atom.label?, elimTerm, splitPair, splitAux, Atom.hasLabel, cpair, cpairRev, mul_assoc]
    try module

set_option maxHeartbeats 3200000 in
/-- **[P4.h13.reg.c.t.a2]** The middle word `γ^μ a̸ n̸ b̸ γ_μ c̸`, and with `l̸_T` on both lines. -/
theorem rawMat_mid (hd : d ≠ 4) (k : ℂ) (a N b c : Fin 4 → ℂ) :
    rawMat H d [(k, [.idx 8, .vec a, .vec N, .vec b, .idx 8, .vec c])] = some (k • (threeMat d a N b * DiracModel4.γ c)) ∧
    rawMat H d [(k, [.idx 8, .lT, .vec N, .lT, .idx 8, .vec c])] =
      some (k • ((-(H.lsq * (2 - d)) : ℂ) • (DiracModel4.γ N * DiracModel4.γ c))) := by
  constructor
  · simp [rawMat, threeMat, uncrossSplitEps, cdrTermEps, toWord, wsum, Atom.vecOf, ltCount, labelFree,
      DiracWord.prod, rules_γ, Atom.isLT, LPoly.zeroW, List.findSome?_cons, elimN, pickLabel,
      List.filterMap, innermost, Atom.label?, elimTerm, splitPair, splitAux, Atom.hasLabel, cpair, cpairRev, mul_assoc,
      add_mul, sub_mul]
    try module
  · obtain ⟨hs, h1', h2'⟩ := gamma_lc_squares
    have hS := gamma_lc_sandwich N
    have hT : ∀ X, DiracModel4.γ FourD.nP * (DiracModel4.γ N * (DiracModel4.γ FourD.nM * X)) =
        ((-2 : ℂ) • DiracModel4.γ N - DiracModel4.γ FourD.nM * (DiracModel4.γ N * DiracModel4.γ FourD.nP) +
          DiracModel4.γ FourD.e1 * (DiracModel4.γ N * DiracModel4.γ FourD.e1) +
          DiracModel4.γ FourD.e2 * (DiracModel4.γ N * DiracModel4.γ FourD.e2)) * X := fun X => by
      rw [← hS]; simp only [mul_assoc]
    have hn' := fun X => (gamma_lc_squares_mul X).1
    have h1'' := fun X => (gamma_lc_squares_mul X).2.1
    have h2'' := fun X => (gamma_lc_squares_mul X).2.2
    obtain ⟨r, hr⟩ : ∃ r : ℂ, k / (d - 4) = r := ⟨_, rfl⟩
    have hk : k = r * (d - 4) := by rw [← hr, div_mul_cancel₀ _ (sub_ne_zero.mpr hd)]
    simp [-Complex.coe_smul, rawMat, uncrossSplitEps, cdrTermEps, toWord, wsum, Atom.vecOf, ltCount, labelFree,
      DiracWord.prod, rules_γ, Atom.isLT, LPoly.zeroW, List.countP_cons, List.findSome?_cons, elimN, pickLabel,
      List.filterMap, innermost, Atom.label?, elimTerm, splitPair, splitAux, Atom.hasLabel, cpair, cpairRev,
      splitLT2, splitLT, freshLabel, mul_assoc]
    simp only [hr, hS, hT, hs, h1', h2', hn', h1'', h2'', mul_add, mul_sub, add_mul, sub_mul,
      mul_smul_comm, smul_mul_assoc, mul_one, one_mul, mul_assoc]
    rw [hk]
    try module

/-- **[P4.h13.reg.c.t.a0]** `a̸ v̸ a̸ = 2 (a v) a̸ − a² v̸`. -/
theorem gamma_sandwich_full (a v : Fin 4 → ℂ) : DiracModel4.γ a * (DiracModel4.γ v * DiracModel4.γ a) =
    (2 * DiracModel4.g a v) • DiracModel4.γ a - DiracModel4.g a a • DiracModel4.γ v := by
  have h := DiracModel4.slash_swap a v
  rw [h, mul_sub, mul_smul_comm, mul_one, ← mul_assoc, DiracModel4.slash_mul_self, smul_mul_assoc, one_mul]

/-- **[P4.h13.reg.c.t.a3]** The trace of the middle word: `4 (2 − d) S_T²`. -/
theorem trace_mid (d : ℂ) (S : LC) :
    Matrix.trace (threeMat d (cvec S) (cvec ⟨0, 1, 0⟩) (cvec S) * DiracModel4.γ (cvec ⟨1, 0, 0⟩)) =
      4 * (2 - d) * ((‖S.perp‖ ^ 2 : ℝ) : ℂ) := by
  have h1 := gamma_sandwich_full (cvec S) (cvec ⟨0, 1, 0⟩)
  have g1 : DiracModel4.g (cvec S) (cvec S) = ((2 * S.plus * S.minus - ‖S.perp‖ ^ 2 : ℝ) : ℂ) := by
    rw [g_cvec]; simp only [LC.dot, real_inner_self_eq_norm_sq]; congr 1; ring
  have g2 : DiracModel4.g (cvec S) (cvec ⟨0, 1, 0⟩) = (S.plus : ℂ) := by rw [g_cvec]; simp [LC.dot]
  have g3 : DiracModel4.g (cvec S) (cvec ⟨1, 0, 0⟩) = (S.minus : ℂ) := by rw [g_cvec]; simp [LC.dot]
  have g4 : DiracModel4.g (cvec ⟨0, 1, 0⟩) (cvec ⟨1, 0, 0⟩) = 1 := by rw [g_cvec]; simp [LC.dot]
  have e : threeMat d (cvec S) (cvec ⟨0, 1, 0⟩) (cvec S) = (2 - d) • (DiracModel4.γ (cvec S) *
      (DiracModel4.γ (cvec ⟨0, 1, 0⟩) * DiracModel4.γ (cvec S))) := by
    unfold threeMat
    rw [← mul_assoc (DiracModel4.γ (cvec S)) (DiracModel4.γ (cvec S)), DiracModel4.slash_mul_self]
    simp only [smul_mul_assoc, mul_smul_comm, one_mul, mul_one, sub_self, zero_add]
  rw [e, h1, g1, g2]
  simp only [smul_mul_assoc, sub_mul, Matrix.trace_smul, Matrix.trace_sub, trace_two, g3, g4, smul_eq_mul]
  push_cast
  ring

end Words

/-! ### The three pieces as words -/

section PieceWords

variable {nf : ℕ} {Γ : CutGraph nf} (H : HardSplit Γ) {d : ℂ}

/-- **[P4.h13.reg.c.t.a4]** The hard piece: one cut line without `l_T` between the currents. -/
theorem flatMatD_hardLine (hx : H.extra = true) (t : Term Γ) (p₁ p₂ : ℂ) (κ : Fin 4 → ℂ) :
    ∀ pm, flatMatD H d (fmul [(p₁, [photonAtom t pm])] (fmul [(1, [.vec κ]), (0, [.lT])]
      (fmul [(p₂, [photonAtom t pm])] fone))) = (p₁ * p₂) • (match pm with
        | .metric => (2 - d) • DiracModel4.γ κ
        | .momenta => DiracModel4.γ (cvec t.kin.projectorP) * (DiracModel4.γ κ * DiracModel4.γ (cvec t.kin.projectorP))) := by
  intro pm
  cases pm
  · refine Eq.trans (flatMatD_words_of_ne H hx d [(p₁ * (1 * (p₂ * 1)), [.idx (Γ.g.nH + 0), .vec κ, .idx (Γ.g.nH + 0)], (2 - d) • DiracModel4.γ κ),
      (p₁ * (0 * (p₂ * 1)), [.idx (Γ.g.nH + 0), .lT, .idx (Γ.g.nH + 0)], 0)] ?_) ?_
    · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
      exact ⟨fun _ => (rawMat_one H _ _ κ κ).2.1, fun h => absurd (by ring) h⟩
    · simp
  · refine Eq.trans (flatMatD_words_of_ne H hx d [(p₁ * (1 * (p₂ * 1)), [.vec (cvec t.kin.projectorP), .vec κ, .vec (cvec t.kin.projectorP)],
        DiracModel4.γ (cvec t.kin.projectorP) * (DiracModel4.γ κ * DiracModel4.γ (cvec t.kin.projectorP))),
      (p₁ * (0 * (p₂ * 1)), [.vec (cvec t.kin.projectorP), .lT, .vec (cvec t.kin.projectorP)], 0)] ?_) ?_
    · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
      exact ⟨fun _ => (rawMat_one H _ 0 _ κ).2.2, fun h => absurd (by ring) h⟩
    · simp

/-- **[P4.h13.reg.c.t.a5]** The trace of the middle piece. -/
theorem trace_midPiece (hx : H.extra = true) (hd : d ≠ 4) (v l₄ s₄ l₆ s₆ w : ℂ) (S : LC) :
    Matrix.trace (flatMatD H d (fmul (fmul [(v, [.idx 8])] (fmul [(l₄, [.vec (cvec S)]), (l₄ * s₄, [.lT])] fone))
      (fmul gPlusLine (fmul (fmul [(l₆, [.vec (cvec S)]), (l₆ * s₆, [.lT])] (fmul [(w, [.idx 8])] fone)) gMinusLine)))) =
      v * l₄ * l₆ * w * (2 - d) * (((‖S.perp‖ ^ 2 : ℝ) : ℂ) - s₄ * s₆ * H.lsq) := by
  have h1 := fun k : ℂ => (rawMat_mid H hd k (cvec S) (cvec ⟨0, 1, 0⟩) (cvec S) (cvec ⟨1, 0, 0⟩)).1
  have h2 := fun k : ℂ => (rawMat_mid H hd k (cvec S) (cvec ⟨0, 1, 0⟩) (cvec S) (cvec ⟨1, 0, 0⟩)).2
  have g4 : DiracModel4.g (cvec ⟨0, 1, 0⟩) (cvec ⟨1, 0, 0⟩) = 1 := by rw [g_cvec]; simp [LC.dot]
  have key := flatMatD_words_of_ne H hx d
    [(v * (l₄ * 1) * (1 / 2 * (l₆ * (w * 1) * (1 / 2))), [.idx 8, .vec (cvec S), .vec (cvec ⟨0, 1, 0⟩), .vec (cvec S), .idx 8, .vec (cvec ⟨1, 0, 0⟩)],
        threeMat d (cvec S) (cvec ⟨0, 1, 0⟩) (cvec S) * DiracModel4.γ (cvec ⟨1, 0, 0⟩)),
      (v * (l₄ * 1) * (1 / 2 * (l₆ * s₆ * (w * 1) * (1 / 2))), [.idx 8, .vec (cvec S), .vec (cvec ⟨0, 1, 0⟩), .lT, .idx 8, .vec (cvec ⟨1, 0, 0⟩)], 0),
      (v * (l₄ * s₄ * 1) * (1 / 2 * (l₆ * (w * 1) * (1 / 2))), [.idx 8, .lT, .vec (cvec ⟨0, 1, 0⟩), .vec (cvec S), .idx 8, .vec (cvec ⟨1, 0, 0⟩)], 0),
      (v * (l₄ * s₄ * 1) * (1 / 2 * (l₆ * s₆ * (w * 1) * (1 / 2))), [.idx 8, .lT, .vec (cvec ⟨0, 1, 0⟩), .lT, .idx 8, .vec (cvec ⟨1, 0, 0⟩)],
        (-(H.lsq * (2 - d)) : ℂ) • (DiracModel4.γ (cvec ⟨0, 1, 0⟩) * DiracModel4.γ (cvec ⟨1, 0, 0⟩)))] (by
      simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, smul_zero]
      exact ⟨fun _ => h1 _, fun _ => rawMat_lT H _ _ rfl, fun _ => rawMat_lT H _ _ rfl, fun _ => h2 _⟩)
  refine (congrArg Matrix.trace (Eq.trans (by rfl) key)).trans ?_
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, smul_zero, add_zero, zero_add, Matrix.trace_add,
    Matrix.trace_smul, trace_mid, trace_two, g4, smul_eq_mul]
  ring

/-- **[P4.h13.reg.c.t.a6]** The outer piece. -/
theorem flatMatD_outerLine (hx : H.extra = true) :
    flatMatD H d (fmul (fmul [(1, [])] fone) (fmul gPlusLine (fmul [(1, [])] fone))) =
      (1 / 2 : ℂ) • DiracModel4.γ (cvec ⟨0, 1, 0⟩) := by
  refine Eq.trans (flatMatD_words_of_ne H hx d [(1 * 1 * (1 / 2 * (1 * 1)), [.vec (cvec ⟨0, 1, 0⟩)], DiracModel4.γ (cvec ⟨0, 1, 0⟩))] ?_) ?_
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact fun _ => (rawMat_one H _ 0 0 _).1
  · simp

end PieceWords

/-! ### Three pieces -/

section Pieces

variable {nf : ℕ} {Γ : CutGraph nf}

/-- **[P4.h13.reg.c.t.b1]** The pre-integrand [GE.E26e] of a term with one gluon term and two projected pairs, from its three
pieces. As [P4.h13.reg.c.p.b3]. -/
theorem preIntegrandPPN_three (t : Term Γ) (H : HardSplit Γ) (η : ℝ) (d : ℂ)
    {hs : List (Fin Γ.g.nH)} (vT : Fin Γ.g.nV) {cs : List (ℕ × ℕ)} {h0 hk r : Fin Γ.g.nH}
    (hcs : pairCuts hs t.pairProj = some cs) (hh : hs.head? = some h0) (hl : hs.getLast? = some hk)
    (hi : innerGluonReps (Γ := Γ) = [r]) (ht : tgtGluonReps (Γ := Γ) = []) {e : ℂ × GEnd × GEnd}
    (hg : gluonTermsD t.factorTerm H η r = [e]) (hf : closedFermionLoops (Γ := Γ) = 0)
    {hard : PhotonMode → List (Chain.FTerm (Fin 4 → ℂ))} {mid outer : List (Chain.FTerm (Fin 4 → ℂ))}
    (hp : ∀ pm, pairPieceLines t.factorTerm H η pm hs cs [(r, e)] = [hard pm, mid, outer])
    (h1 : ∀ pm, labelsPaired (hard pm) = true) (h2 : labelsPaired mid = true) (h3 : labelsPaired outer = true)
    {A : PhotonMode → Matrix (Fin 4) (Fin 4) ℂ} {M : ℂ} {B : Matrix (Fin 4) (Fin 4) ℂ}
    (hA : ∀ pm, flatMatD H d (hard pm) = A pm) (hM : Matrix.trace (flatMatD H d mid) = M) (hB : flatMatD H d outer = B) :
    preIntegrandPPN t H η d hs vT =
      1 / ((Nat.factorial Γ.g.nV : ℂ) * (Nat.factorial Γ.g.nH : ℂ)) * (1 / (4 * Real.pi : ℂ)) *
        ∑ σ ∈ Finset.univ.filter (fun σ : Assign Γ => tgtSpinOnly σ),
          colorFactorD t.factorTerm σ * targetFactor t σ H.loops vT *
            (((-(photonSplit d t.factorTerm.kin.projectorP t.factorTerm.kin.q t.factorTerm.kin.Q t.factorTerm.kin.i).1) *
                Matrix.trace (A .metric * ((1 / 2 : ℂ) • D4.γ (cvec ⟨1, 0, 0⟩))) +
              (photonSplit d t.factorTerm.kin.projectorP t.factorTerm.kin.q t.factorTerm.kin.Q t.factorTerm.kin.i).2 *
                Matrix.trace (A .momenta * ((1 / 2 : ℂ) • D4.γ (cvec ⟨1, 0, 0⟩)))) * e.1 * M *
              B (spin4 (Γ.g.field (Γ.g.pair hk)) (σ (Γ.g.pair hk)).1) (spin4 (Γ.g.field h0) (σ h0).1)) := by
  have htr : ∀ M : Matrix (Fin 4) (Fin 4) ℂ, (∑ u : Fin 4, ∑ v : Fin 4, M u v *
      ((1 / 2 : ℂ) • D4.γ (cvec ⟨1, 0, 0⟩)) v u) =
        Matrix.trace (M * ((1 / 2 : ℂ) • D4.γ (cvec ⟨1, 0, 0⟩))) := fun M => rfl
  unfold preIntegrandPPN
  rw [hcs, hh, hl]
  dsimp only
  rw [hi, ht, hf, pow_zero, mul_one, List.map_cons, List.map_nil, hg]
  refine congrArg _ (Finset.sum_congr rfl fun σ _ => ?_)
  have hsec : (([[e].map fun x => (r, x)] : List (List (Fin Γ.g.nH × _))).sections).map
      (fun ch => ch ++ [].map (tgtGluonEntry fun h => spin4 (Γ.g.field h) (σ h).1)) = [[(r, e)]] := by
    simp [List.sections]
  rw [hsec]
  simp only [List.all_cons, List.all_nil, Bool.and_true, hp, h1, h2, h3, ↓reduceIte, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, List.sum_cons, List.sum_nil, pairNestAmpD, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.cons_append, hA, hM, hB, htr]
  ring

end Pieces

/-! ### The term -/

section Rung

variable {nf : ℕ} {f : Fin nf} {R : MomentumRouting (ladderG f)} {k j : Fin (ladderG f).g.loops}

/-- **[P4.h13.reg.c.t.d1]** The nested term `T_{T} T_{T,x,y} Γ`, UV entries free. -/
noncomputable abbrev rungTT (K : Kin nf) (R : MomentumRouting (ladderG f)) (l : List (UVSub (ladderG f))) : Term (ladderG f) :=
  pairRegionTerm (Γ := ladderG f) (.quark (0 : Fin 12) (1 : Fin 12)) ({0} : Finset (Fin 5))
    (pairRegionTerm (Γ := ladderG f) (.quark (6 : Fin 12) (10 : Fin 12)) ({0, 3, 4} : Finset (Fin 5))
      { Term.base K R with uvSub := l })

/-- **[P4.h13.reg.c.t.c1]** The coefficients on the quark lines of the rung. -/
theorem lines_rung (h : LoopRoute R (2 : Fin 12) (8 : Fin 12) k j) :
    LineCo R (0 : Fin 12) (8 : Fin 12) k j (6 : Fin 12) 1 0 ∧ LineCo R (0 : Fin 12) (8 : Fin 12) k j (4 : Fin 12) 1 0 ∧
      LineCo R (0 : Fin 12) (8 : Fin 12) k j (2 : Fin 12) 1 1 := by
  have q0 := h.q0
  have pj := h.pj
  have gk := h.gk
  have Q : R.qCoeff (6 : Fin 12) = 0 - 1 * R.qCoeff (8 : Fin 12) ∧ R.qCoeff (4 : Fin 12) = 0 - 1 * R.qCoeff (8 : Fin 12) ∧
      R.qCoeff (2 : Fin 12) = 1 - 1 * R.qCoeff (8 : Fin 12) := by
    obtain ⟨pr, v0, v1, v2, v3, v4⟩ := flow_q f R
    have p0 := pr 0
    have p1 := pr 1
    have p2 := pr 2
    have p3 := pr 3
    have p4 := pr 4
    have p8 := pr 8
    simp at p0 p1 p2 p3 p4 p8 v0 v1 v2 v3 v4 q0
    refine ⟨?_, ?_, ?_⟩ <;> omega
  have C : ∀ i, R.loopCoeff (6 : Fin 12) i = R.loopCoeff (0 : Fin 12) i - R.loopCoeff (8 : Fin 12) i ∧
      R.loopCoeff (4 : Fin 12) i = R.loopCoeff (0 : Fin 12) i - R.loopCoeff (8 : Fin 12) i ∧
      R.loopCoeff (2 : Fin 12) i = R.loopCoeff (0 : Fin 12) i - R.loopCoeff (8 : Fin 12) i := by
    intro i
    obtain ⟨pr, v0, v1, v2, v3, v4⟩ := flow_loop f R i
    have p0 := pr 0
    have p1 := pr 1
    have p2 := pr 2
    have p3 := pr 3
    have p4 := pr 4
    have p8 := pr 8
    simp at p0 p1 p2 p3 p4 p8 v0 v1 v2 v3 v4
    refine ⟨?_, ?_, ?_⟩ <;> omega
  refine ⟨⟨?_, ?_, Q.1⟩, ⟨?_, ?_, Q.2.1⟩, ⟨?_, ?_, Q.2.2⟩⟩
  · rw [(C k).1, gk, sub_zero]
  · rw [(C j).1, pj]; ring
  · rw [(C k).2.1, gk, sub_zero]
  · rw [(C j).2.1, pj]; ring
  · rw [(C k).2.2, gk, sub_zero]
  · rw [(C j).2.2, pj]; ring

/-- **[P4.h13.reg.c.t.c2]** Both loops enter the hard part of `{T, x, y}`. -/
theorem inflow_top (h : LoopRoute R (2 : Fin 12) (8 : Fin 12) k j) (i : Fin (ladderG f).g.loops) :
    i ∈ inflowLoops R ({0, 3, 4} : Finset (Fin 5)) := by
  obtain ⟨⟨c1, c2, -⟩, -, -⟩ := lines_rung h
  refine Finset.mem_filter.2 ⟨Finset.mem_univ _, (3 : Fin 12), Finset.mem_filter.2 ⟨Finset.mem_univ _,
      (by decide : (1 : Fin 5) ∉ ({0, 3, 4} : Finset (Fin 5))), (by decide : (3 : Fin 5) ∈ ({0, 3, 4} : Finset (Fin 5)))⟩, ?_⟩
  have h1 : R.loopCoeff (3 : Fin 12) i = -R.loopCoeff (6 : Fin 12) i := (flow_loop f R i).pair 6
  rw [h1]
  rcases h.all i with rfl | rfl
  · rw [c1]; rcases h.pk with e | e <;> rw [e] <;> decide
  · rw [c2]; rcases h.gj with e | e <;> rw [e] <;> decide

/-- **[P4.h13.reg.c.t.c3]** Lines of the collinear part see the projection of `{T}` only. -/
theorem mom_top_in (h : LoopRoute R (2 : Fin 12) (8 : Fin 12) k j) (K : Kin nf) (l : List (UVSub (ladderG f))) {e : Fin 12}
    (he : e = 6 ∨ e = 4 ∨ e = 8) (L : FullLoop (ladderG f)) :
    (rungTT K R l).propMom e L =
      ⟨R.loopCoeff e k * (L k).plus + R.loopCoeff e j * (L j).plus + R.qCoeff e * K.q.plus,
        R.loopCoeff e j * (L j).minus + R.qCoeff e * K.q.minus, (R.loopCoeff e j : ℝ) • (L j).perp⟩ := by
  refine Eq.trans ?_ (h.mom (by decide) K l (e := e) (by rcases he with rfl | rfl | rfl <;> decide) L)
  have hh : ((rungTT K R l).lsub e).apply L = ((realT0 K R l).lsub e).apply L := by
    funext i
    refine (pairRegionTerm_lsub_apply _ _ _ _ _ _).trans (Eq.trans ?_ (pairRegionTerm_lsub_apply _ _ _ _ _ _).symm)
    have h3 : ((pairRegionTerm (Γ := ladderG f) (.quark (6 : Fin 12) (10 : Fin 12)) ({0, 3, 4} : Finset (Fin 5))
        { Term.base K R with uvSub := l }).lsub e).apply L i =
        (({ Term.base K R with uvSub := l } : Term (ladderG f)).lsub e).apply L i := by
      refine (pairRegionTerm_lsub_apply _ _ _ _ _ _).trans (ite_eq_right fun hh => ?_)
      rcases he with rfl | rfl | rfl
      · exact hh.1.1 (by decide : (3 : Fin 5) ∈ ({0, 3, 4} : Finset (Fin 5)))
      · exact hh.1.2 (by decide : (4 : Fin 5) ∈ ({0, 3, 4} : Finset (Fin 5)))
      · exact hh.1.1 (by decide : (3 : Fin 5) ∈ ({0, 3, 4} : Finset (Fin 5)))
    rw [h3]
    rfl
  exact congrArg (lineMomentum R K.q e) hh

/-- **[P4.h13.reg.c.t.c4]** The hard cut line sees the plus components only. -/
theorem mom_top_cut (h : LoopRoute R (2 : Fin 12) (8 : Fin 12) k j) (K : Kin nf) (l : List (UVSub (ladderG f)))
    (L : FullLoop (ladderG f)) : (rungTT K R l).propMom (2 : Fin 12) L =
      ⟨R.loopCoeff (2 : Fin 12) k * (L k).plus + R.loopCoeff (2 : Fin 12) j * (L j).plus + R.qCoeff (2 : Fin 12) * K.q.plus,
        R.qCoeff (2 : Fin 12) * K.q.minus, 0⟩ := by
  have hh : ∀ i, ((rungTT K R l).lsub (2 : Fin 12)).apply L i = ⟨(L i).plus, 0, 0⟩ := by
    intro i
    have h3 : ((pairRegionTerm (Γ := ladderG f) (.quark (6 : Fin 12) (10 : Fin 12)) ({0, 3, 4} : Finset (Fin 5))
        { Term.base K R with uvSub := l }).lsub (2 : Fin 12)).apply L i = ⟨(L i).plus, 0, 0⟩ := by
      refine (pairRegionTerm_lsub_apply _ _ _ _ _ _).trans ((ite_eq_left
        ⟨⟨(by decide : (1 : Fin 5) ∉ ({0, 3, 4} : Finset (Fin 5))), (by decide : (2 : Fin 5) ∉ ({0, 3, 4} : Finset (Fin 5)))⟩,
          inflow_top h i⟩).trans ?_)
      simp only [Term.base, MomSub.id_apply, LC.collinearProj]
    refine (pairRegionTerm_lsub_apply _ _ _ _ _ _).trans ?_
    rw [h3]
    split_ifs <;> rfl
  change lineMomentum R K.q (2 : Fin 12) (((rungTT K R l).lsub (2 : Fin 12)).apply L) = _
  rw [lineMomentum_two _ _ _ h.ne h.all, hh, hh, Kin.q_perp]
  simp

/-- **[P4.h13.reg.c.t.c5]** The target legs see the full loop momenta. -/
theorem leg_top (h : LoopRoute R (2 : Fin 12) (8 : Fin 12) k j) (K : Kin nf) (l : List (UVSub (ladderG f)))
    (L : FullLoop (ladderG f)) :
    (rungTT K R l).vertexMom (0 : Fin 12) L = ⟨R.loopCoeff (0 : Fin 12) k * (L k).plus,
        R.loopCoeff (0 : Fin 12) k * (L k).minus, (R.loopCoeff (0 : Fin 12) k : ℝ) • (L k).perp⟩ ∧
      (rungTT K R l).vertexMom (1 : Fin 12) L = lcNeg ⟨R.loopCoeff (0 : Fin 12) k * (L k).plus,
        R.loopCoeff (0 : Fin 12) k * (L k).minus, (R.loopCoeff (0 : Fin 12) k : ℝ) • (L k).perp⟩ := by
  have hv : (rungTT K R l).vsub (0 : Fin 5) = (realT0 K R l).vsub (0 : Fin 5) := by
    simp (config := {decide := true}) [pairRegionTerm, addPair, kGluonsExcept, onShellHard, momProj, Term.base]
  obtain ⟨g0, g1⟩ := h.leg K l L
  exact ⟨(congrArg (fun σ : MomSub (ladderG f) => lineMomentum R K.q (0 : Fin 12) (σ.apply L)) hv).trans g0,
    (congrArg (fun σ : MomSub (ladderG f) => lineMomentum R K.q (1 : Fin 12) (σ.apply L)) hv).trans g1⟩

set_option maxHeartbeats 3200000 in
/-- **[P4.h13.reg.c.t.c6] The two-cut data of the nested term.** -/
theorem twoCutNest_top (h : LoopRoute R (2 : Fin 12) (8 : Fin 12) k j) (hq0 : R.qCoeff (8 : Fin 12) = 0) (K : Kin nf)
    (l : List (UVSub (ladderG f))) : TwoCutNest (rungTT K R l) k j (2 : Fin 12) (8 : Fin 12) (R.loopCoeff (0 : Fin 12) k)
      (-R.loopCoeff (8 : Fin 12) j) (R.loopCoeff (8 : Fin 12) j) := by
  have T := twoCutReal_ladder h K l
  obtain ⟨-, -, qk, qj, qq⟩ := lines_rung h
  rw [one_mul] at qj qq
  have hm := fun (K : Kin nf) L => mom_top_cut h K l L
  have hm8 := fun (K : Kin nf) L => mom_top_in h K l (.inr (.inr rfl)) L
  rw [qk, qj, qq, hq0] at hm
  rw [h.gk, hq0] at hm8
  refine
    { ne := h.ne, all := h.all, nqg := (by decide : (2 : Fin 12) ≠ 8), solve := T.solve, len := T.len, det := T.det, ha := h.pk
      hs := h.gj, qk := qk, gk := h.gk, gj := rfl, gq := hq0, reps := T.reps, hard := T.hard, pq := ?_, pg := ?_, lg := ?_
      lq := ?_, mom := ?_ }
  · unfold plusCoeff
    dsimp only
    rw [hm, hm]
    simp [h.ne.symm]
  · unfold plusCoeff
    dsimp only
    rw [hm8, hm8]
    simp [h.ne.symm]
  · intro i
    have hm9 := fun L => mom_top_in h (cutTerm (rungTT K R l) i).kin l (.inr (.inr rfl)) L
    change ltCoeff (rungTT (cutTerm (rungTT K R l) i).kin R l) _ _ = _
    unfold ltCoeff
    dsimp only
    rw [hm9, hm9]
    simp
  · unfold ltCoeff
    dsimp only
    rw [hm, hm]
    simp
  · intro L
    refine (hm (factorKin K) L).trans ?_
    rw [show (rungTT K R l).factorTerm.kin = factorKin K from rfl]
    congr 1 <;> push_cast <;> ring

/-- **[P4.h13.reg.c.t.d2]** The constant of the nested term. -/
noncomputable def rungC (K : Kin nf) (f : Fin nf) (qm : ℝ) (ε : ℂ) : ℂ :=
  1 / ((Nat.factorial 5 : ℂ) * (Nat.factorial 12 : ℂ)) * (1 / (4 * Real.pi : ℂ)) *
    ((photonSplit (4 - 2 * ε) K.projectorP K.q K.Q K.i).1 * (K.charge f : ℂ) ^ 2 * ((2 - (4 - 2 * ε)) * (2 * qm)) *
      ((4 * Real.pi) ^ 2 * (2 - (4 - 2 * ε))) * (4 / 3))

set_option maxHeartbeats 3200000 in
/-- **[P4.h13.reg.c.t.x] The pre-integrand of the nested term** `T_{T} T_{T,x,y} Γ`. -/
theorem preIntegrandD_rungTT (h : LoopRoute R (2 : Fin 12) (8 : Fin 12) k j) (hq0 : R.qCoeff (8 : Fin 12) = 0) (K : Kin nf)
    (hpdf : K.pdf = none) (l : List (UVSub (ladderG f))) {P X qm : ℝ} (hK : (factorKin K).q = ⟨-X, qm, 0⟩)
    (hP : (factorKin K).projectorP = ⟨P, 0, 0⟩) (ℓ : LoopMomenta (ladderG f)) (ρ η : ℝ) (ε : ℂ) (hε : ε ≠ 0)
    (hl : 0 < R.loopCoeff (8 : Fin 12) j * (ℓ j).1) :
    preIntegrandD (rungTT K R l) ⟨Pi.single j 1, twoCutMom k j (R.loopCoeff (0 : Fin 12) k)
        (-R.loopCoeff (8 : Fin 12) j) (R.loopCoeff (8 : Fin 12) j) (-X) ρ ℓ, -ρ ^ 2, true⟩ η (4 - 2 * ε) =
      rungC (factorKin K) f qm ε * K.T.treeQuarkDensity f ⟨R.loopCoeff (8 : Fin 12) j * (ℓ j).1 + X,
        R.loopCoeff (0 : Fin 12) k * (ℓ k).1, (R.loopCoeff (0 : Fin 12) k : ℝ) • (ℓ k).2⟩ *
        rungG X η (R.loopCoeff (8 : Fin 12) j * (ℓ j).1) (‖(ℓ j).2‖ ^ 2 + ρ ^ 2) := by
  have hd : (4 - 2 * ε : ℂ) ≠ 4 := fun hh => hε (by linear_combination (-1 / 2 : ℂ) * hh)
  set lp : ℝ := R.loopCoeff (8 : Fin 12) j * (ℓ j).1 with hlp
  set T : ℝ := ‖(ℓ j).2‖ ^ 2 + ρ ^ 2 with hT
  set L := twoCutMom k j (R.loopCoeff (0 : Fin 12) k) (-R.loopCoeff (8 : Fin 12) j) (R.loopCoeff (8 : Fin 12) j) (-X) ρ ℓ
    with hL
  set H : HardSplit (ladderG f) := ⟨Pi.single j 1, L, -ρ ^ 2, true⟩ with hH
  have ha0 : (R.loopCoeff (0 : Fin 12) k : ℝ) ≠ 0 := by rcases h.pk with e | e <;> rw [e] <;> norm_num
  have hss : (R.loopCoeff (8 : Fin 12) j : ℝ) * R.loopCoeff (8 : Fin 12) j = 1 := by
    rcases h.gj with e | e <;> rw [e] <;> norm_num
  have hssC : (R.loopCoeff (8 : Fin 12) j : ℂ) * R.loopCoeff (8 : Fin 12) j = 1 := by exact_mod_cast hss
  have hn : ‖(R.loopCoeff (8 : Fin 12) j : ℝ) • (ℓ j).2‖ ^ 2 = ‖(ℓ j).2‖ ^ 2 := by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, sq, hss, one_mul]
  have Lk : (R.loopCoeff (0 : Fin 12) k : ℝ) * (L k).plus = lp + X := by
    rw [hL]; unfold twoCutMom
    rw [ite_eq_left rfl]
    dsimp only
    rw [mul_div_cancel₀ _ ha0, hlp]; push_cast; ring
  have Lj : L j = ⟨(ℓ j).1, R.loopCoeff (8 : Fin 12) j * (T / (2 * lp)), (ℓ j).2⟩ := by
    rw [hL]; unfold twoCutMom
    rw [ite_eq_right h.ne.symm, LF.onShellMinus, hn, hT, hlp]
    congr 1
    ring
  set t := (rungTT K R l).factorTerm with ht
  have hins : ∀ h, t.ins h = 1 := fun _ => rfl
  have hres : ∀ h, t.res h = none := fun _ => rfl
  have hP' : t.kin.projectorP = ⟨P, 0, 0⟩ := hP
  obtain ⟨F6, F4, F2⟩ := lines_rung h
  set S : LC := ⟨X, -(T / (2 * lp)), -((R.loopCoeff (8 : Fin 12) j : ℝ) • (ℓ j).2)⟩ with hS
  have line : ∀ e : Fin 12, (e = 6 ∨ e = 4 ∨ e = 8) → LineCo R (0 : Fin 12) (8 : Fin 12) k j e 1 0 →
      t.propMom e L = S ∧ ltCoeff t (Pi.single j 1) e = -(R.loopCoeff (8 : Fin 12) j : ℂ) := by
    intro e he E
    obtain ⟨ck, cj, cq⟩ := E
    rw [hq0] at cq
    have hm := fun L => mom_top_in h (factorKin K) l he L
    constructor
    · refine (hm L).trans ?_
      rw [ck, Lk, Lj, cj, cq, hK, hS]
      simp only [LC.mk.injEq]
      refine ⟨?_, ?_, ?_⟩
      · push_cast; rw [hlp]; ring
      · push_cast; linear_combination (-(T / (2 * lp))) * hss
      · push_cast; module
    · unfold ltCoeff
      dsimp only
      change ((((rungTT (factorKin K) R l).propMom e _).perp 0 - ((rungTT (factorKin K) R l).propMom e _).perp 0 : ℝ) : ℂ) = _
      rw [hm, hm, cj]
      simp
  obtain ⟨m6, t6⟩ := line 6 (.inl rfl) F6
  obtain ⟨m4, t4⟩ := line 4 (.inr (.inl rfl)) F4
  have hm2 := fun L => mom_top_cut h (factorKin K) l L
  have m2 : t.propMom (2 : Fin 12) L = ⟨0, qm, 0⟩ := by
    obtain ⟨ck, cj, cq⟩ := F2
    rw [hq0] at cq
    refine (hm2 L).trans ?_
    rw [ck, Lk, Lj, cj, cq, hK]
    simp only [LC.mk.injEq, and_true]
    constructor
    · push_cast; rw [hlp]; ring
    · push_cast; ring
  have t2 : ltCoeff t (Pi.single j 1) (2 : Fin 12) = 0 := by
    unfold ltCoeff
    dsimp only
    change (((rungTT (factorKin K) R l).propMom (2 : Fin 12) _).perp 0 - ((rungTT (factorKin K) R l).propMom (2 : Fin 12) _).perp 0 : ℝ) = (0 : ℂ)
    rw [hm2, hm2]
    simp
  have hSn : ‖S.perp‖ ^ 2 = T - ρ ^ 2 := by
    rw [hS]; dsimp only
    rw [norm_neg, hn, hT]; ring
  have sq : ∀ e : Fin 12, t.propMom e L = S → ltCoeff t (Pi.single j 1) e = -(R.loopCoeff (8 : Fin 12) j : ℂ) →
      sqD t H e = ((-(T * (lp + X) / lp) : ℝ) : ℂ) := by
    intro e me te
    have hl0 := hl.ne'
    have hdot : LC.dot S S = -(T * X / lp) - (T - ρ ^ 2) := by
      rw [← hSn]
      simp only [LC.dot, real_inner_self_eq_norm_sq]
      rw [hS]; dsimp only
      field_simp
      ring
    unfold sqD
    rw [show t.propMom e H.loops = S from me, show ltCoeff t H.dir e = _ from te, neg_sq, pow_two (R.loopCoeff (8 : Fin 12) j : ℂ),
      hssC, hdot, show H.lsq = -ρ ^ 2 from rfl]
    have hlC : (lp : ℂ) ≠ 0 := by exact_mod_cast hl0
    push_cast
    field_simp
    ring
  have p6 : propFac t H η (6 : Fin 12) = Chain.sideConj true I / Model.SM.feynmanDenom true ((-(T * (lp + X) / lp) : ℝ) : ℂ) η := by
    unfold propFac; rw [sq 6 m6 t6]; rfl
  have p4 : propFac t H η (4 : Fin 12) = Chain.sideConj false I / Model.SM.feynmanDenom false ((-(T * (lp + X) / lp) : ℝ) : ℂ) η := by
    unfold propFac; rw [sq 4 m4 t4]; rfl
  have L6 := line_prop t hins hres H η (ho := (6 : Fin 12)) rfl rfl
  have L2 := line_cut t hins hres H η (ho := (2 : Fin 12)) rfl rfl rfl
  have L4 := line_prop t hins hres H η (ho := (4 : Fin 12)) rfl rfl
  have T0 := line_target t hins H η (ho := (0 : Fin 12)) rfl
  have T1 := line_target t hins H η (ho := (9 : Fin 12)) rfl
  rw [show t.propMom (6 : Fin 12) H.loops = S from m6, show ltCoeff t H.dir (6 : Fin 12) = _ from t6, p6] at L6
  rw [show t.propMom (4 : Fin 12) H.loops = S from m4, show ltCoeff t H.dir (4 : Fin 12) = _ from t4, p4] at L4
  rw [show t.propMom (2 : Fin 12) H.loops = _ from m2, show ltCoeff t H.dir (2 : Fin 12) = _ from t2, mul_zero] at L2
  have V6 := fun pm => vertex_qqg t H pm (ho := (6 : Fin 12)) (hg := (8 : Fin 12)) (r := (8 : Fin 12)) (f := f) (-1) rfl
    (by simp (config := {decide := true}) [findField, hList, List.finRange_succ]) rfl (by simp)
  have V2 := fun pm => vertex_current t H pm [((8 : Fin 12), (-1, .label, .label))] (ho := (2 : Fin 12)) (f := f) rfl
  have V4 := fun pm => vertex_current t H pm [((8 : Fin 12), (-1, .label, .label))] (ho := (4 : Fin 12)) (f := f) rfl
  have V9 := fun pm => vertex_qqg t H pm (ho := (9 : Fin 12)) (hg := (11 : Fin 12)) (r := (8 : Fin 12)) (f := f) (-1) rfl
    (by simp (config := {decide := true}) [findField, hList, List.finRange_succ]) rfl (by simp)
  have hg : ∀ e, t.gnum e = .feynman := by
    intro e
    rw [ht]
    fin_cases e <;> simp (config := {decide := true}) [Term.factorTerm, pairRegionTerm, addPair, kGluonsExcept,
      hardAttach, onShellHard, momProj, Term.base]
  have hgt := gluonTermsD_cut t H η (h := (8 : Fin 12)) rfl hg
  have hpp : (rungTT K R l).pairProj = [.quark (0 : Fin 12) (1 : Fin 12), .quark (6 : Fin 12) (10 : Fin 12)] := by
    simp (config := {decide := true}) [pairRegionTerm, addPair, kGluonsExcept, onShellHard, momProj, Term.base, sharesEnd, pairEnds]
  obtain ⟨-, -, -, c3, o3⟩ := rung_cuts f
  have hG := ladderG_oneGluonChain f
  have hTv : (List.finRange (ladderG f).g.nV).find? (fun v => (ladderG f).g.kind v == .target) = some (0 : Fin 5) := by
    simp (config := {decide := true}) [List.finRange_succ]
  have hoc : openChain { rungTT K R l with pairProj := [] } = some [(0 : Fin 12), 6, 2, 4, 9] :=
    (openChain_eq_base _ rfl).trans (hG.chain _ _ hpdf)
  have hcl : closedFermionLoops (Γ := ladderG f) = 0 := by
    refine closedFermionLoops_of_uncut (a := false) rfl ?_
    simp (config := {decide := true}) [uncutFermionLoops, walkQuark, nextQuark, findField, hList, List.finRange_succ]
  have hcol := colourSum_real (p := ![7, 9, 5, 6, 10, 2, 3, 0, 11, 1, 4, 8]) (sx := true) (sy := false) f t
      ![0, 2, 1, 1, 1, 1, 1, 0, 0, 2, 1, 0] 2 (by decide) (by decide) rfl rfl rfl rfl rfl (by decide)
      rfl rfl (by decide) (by
      intro c hc h23 h45 h h8 h11
      have e0 := hc 0 (by decide) (by decide)
      have e1 := hc 1 (by decide) (by decide)
      have e2 := hc 2 (by decide) (by decide)
      have e4 := hc 4 (by decide) (by decide)
      have e5 := hc 5 (by decide) (by decide)
      have e6 := hc 6 (by decide) (by decide)
      have e9 := hc 9 (by decide) (by decide)
      simp at e0 e1 e2 e4 e5 e6 e9
      fin_cases h <;> simp at h8 h11 ⊢ <;> grind)
  have hLk : (⟨R.loopCoeff (0 : Fin 12) k * (L k).plus, R.loopCoeff (0 : Fin 12) k * (L k).minus,
      (R.loopCoeff (0 : Fin 12) k : ℝ) • (L k).perp⟩ : LC) =
      ⟨lp + X, R.loopCoeff (0 : Fin 12) k * (ℓ k).1, (R.loopCoeff (0 : Fin 12) k : ℝ) • (ℓ k).2⟩ := by
    rw [Lk, hL]; unfold twoCutMom
    rw [ite_eq_left rfl]
  have hleg := leg_top h K l L
  rw [hLk] at hleg
  rw [preIntegrandD_eq_PPD (rungTT K R l) hpdf (by rw [hpp]; exact List.cons_ne_nil _ _),
    preIntegrandPPD_of_not_pairOnTargets _ _ _ (pairChain_of_pairCuts _ _ _ hoc (hpp ▸ c3)) hTv (hpp ▸ o3) H η _,
    preIntegrandPPN_three (rungTT K R l) H η (4 - 2 * ε) (0 : Fin 5) (hpp ▸ c3) rfl rfl hG.line.inner hG.line.tgt hgt hcl
      (hard := fun pm => fmul [(Chain.sideConj false (I * (t.kin.charge f : ℂ)), [photonAtom t pm])]
        (fmul [(1, [.vec (cvec ⟨0, qm, 0⟩)]), (0, [.lT])] (fmul [(Chain.sideConj true (I * (t.kin.charge f : ℂ)), [photonAtom t pm])] fone)))
      (fun pm => (pairPieceLines_rung t H η pm (0 : Fin 12) 6 2 4 9 _).2.trans (congrArg₂ List.cons
        (congrArg₂ fmul (V4 pm) (congrArg₂ fmul L2 (congrArg₂ fmul (V2 pm) rfl)))
        (congrArg₂ List.cons (congrArg₂ fmul (congrArg₂ fmul (V9 pm) (congrArg₂ fmul L4 rfl))
          (congrArg₂ fmul rfl (congrArg₂ fmul (congrArg₂ fmul L6 (congrArg₂ fmul (V6 pm) rfl)) rfl)))
          (congrArg₂ List.cons (congrArg₂ fmul (congrArg₂ fmul T1 rfl) (congrArg₂ fmul rfl (congrArg₂ fmul T0 rfl))) rfl))))
      (fun pm => by cases pm <;> simp [labelsPaired, fmul, fone, photonAtom])
      (by simp [labelsPaired, fmul, fone, gPlusLine, gMinusLine]) (by simp [labelsPaired, fmul, fone, gPlusLine])
      (flatMatD_hardLine H rfl t _ _ _) (trace_midPiece H rfl hd (Chain.sideConj false (I * (4 * Real.pi : ℝ))) _ _ _ _
        (Chain.sideConj true (I * (4 * Real.pi : ℝ))) S) (flatMatD_outerLine H rfl)]
  refine (congrArg _ ((Finset.sum_congr rfl fun σ _ => rfl).trans
    (sum_target (p := ![7, 9, 5, 6, 10, 2, 3, 0, 11, 1, 4, 8]) (sx := true) (sy := false) rfl rfl (rungTT K R l) t rfl H.loops hleg.1 hleg.2 hcol _))).trans ?_
  have g1 : DiracModel4.g (cvec ⟨0, qm, 0⟩) (cvec ⟨1, 0, 0⟩) = (qm : ℂ) := by rw [g_cvec]; simp [LC.dot]
  have tr1 : Matrix.trace (DiracModel4.γ (cvec ⟨0, qm, 0⟩) * ((1 / 2 : ℂ) • D4.γ (cvec ⟨1, 0, 0⟩))) = 2 * qm :=
    (trace_half _ _).trans (by rw [g1])
  have tr2 : Matrix.trace (DiracModel4.γ (cvec (factorKin K).projectorP) * (DiracModel4.γ (cvec ⟨0, qm, 0⟩) *
      DiracModel4.γ (cvec (factorKin K).projectorP)) * ((1 / 2 : ℂ) • D4.γ (cvec ⟨1, 0, 0⟩))) = 0 := by
    rw [hP]; exact trace_left_P P _
  have hkin : (rungTT K R l).factorTerm.kin = factorKin K := rfl
  have hch' : (factorKin K).charge f = K.charge f := rfl
  have hkT : (rungTT K R l).kin.T = K.T := rfl
  rw [show H.lsq = -ρ ^ 2 from rfl, ht, hkin, hkT]
  dsimp only
  simp only [smul_mul_assoc, Matrix.trace_smul, tr1, tr2, smul_eq_mul, mul_zero, add_zero, hSn]
  unfold rungC rungG
  rw [hch', neg_mul_neg, hssC]
  have hI : I ^ 6 = -1 := by rw [show (6 : ℕ) = 2 * 3 by rfl, pow_mul, I_sq]; norm_num
  simp only [Chain.sideConj, Complex.star_def, map_mul, conj_I, conj_ofReal, ↓reduceIte, Bool.false_eq_true]
  push_cast
  generalize Model.SM.feynmanDenom true _ η = D1
  generalize Model.SM.feynmanDenom false _ η = D2
  generalize (photonSplit (4 - 2 * ε) _ _ _ _).1 = a1
  generalize K.T.treeQuarkDensity f _ = dn
  linear_combination (exp := 1) (1 / ((Nat.factorial 5 : ℂ) * (Nat.factorial 12 : ℂ)) * (1 / (4 * Real.pi : ℂ)) *
    (a1 * (K.charge f : ℂ) ^ 2 * ((2 - (4 - 2 * ε)) * (2 * qm)) * ((4 * Real.pi) ^ 2 * (2 - (4 - 2 * ε))) * (4 / 3)) * dn *
      (T * D1⁻¹ * D2⁻¹)) * (-hI)

/-- **[P4.h13.reg.c.t.f] The scaleless form** [P4.h13.reg.c.s.d3] of the nested term `T_{T} T_{T,x,y} Γ`. -/
theorem rungForm_top (h : LoopRoute R (2 : Fin 12) (8 : Fin 12) k j) (hq0 : R.qCoeff (8 : Fin 12) = 0) (K : Kin nf)
    (hpdf : K.pdf = none) (l : List (UVSub (ladderG f))) {P x qm : ℝ} (hK : (factorKin K).q = ⟨-(x * P), qm, 0⟩)
    (hP : (factorKin K).projectorP = ⟨P, 0, 0⟩) :
    RungForm (rungTT K R l) k j (2 : Fin 12) (8 : Fin 12) (R.loopCoeff (0 : Fin 12) k) (R.loopCoeff (8 : Fin 12) j) P x qm
      (rungC (factorKin K) f qm) (K.T.treeQuarkDensity f) where
  two := twoCutNest_top h hq0 K l
  loops := by simp [FGraph.loops]
  pdf := hpdf
  pct := rfl
  ons := (insertions_ladder f R _ rfl).2
  shape := h.shape
  q := hK
  pre := fun ℓ ρ η ε hε _ hl => preIntegrandD_rungTT h hq0 K hpdf l hK hP ℓ ρ η ε hε hl

end Rung

end DISFact.RegionReal
