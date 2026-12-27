import DISFact.Assembly.HardKernelRegionRealForm
import DISFact.Assembly.HardKernelRealNum
import DISFact.Assembly.UVCrossedFlat

/-!
# [P4.h13.reg.c1] The Dirac words of the real-emission graphs with `l̸_T` on the hard lines

In the region term the hard direction is the gluon loop, so every hard quark line is `v̸ + s l̸_T`. A flat line is then
a sum of words, and [GE.E24g] is additive over them (`flatMatD_words`). Words with an odd number of `l̸_T` give `0`;
a pair gives `l_reg²` times the word in which `l̸_T l̸_T = l_reg²` and `l̸_T` anticommutes with the other vectors, for
`d ≠ 4`.
-/

namespace DISFact.RegionReal

open Complex Chain _root_.DISFact.GE _root_.DISFact.PartonicEval

variable {nf : ℕ} {Γ : CutGraph nf}

/-- **[P4.h13.reg.c1.d1]** The matrix [GE.E24g] of a flat line without the removal of zero words; `none` if the
pipeline fails. -/
noncomputable def rawMat (H : HardSplit Γ) (d : ℂ) (ts : List (FTerm (Fin 4 → ℂ))) :
    Option (Matrix (Fin 4) (Fin 4) ℂ) :=
  (uncrossSplitEps FourD.nP FourD.nM FourD.e1 FourD.e2 d ts).map fun w =>
    (toWord w.1).eval (DiracModelD.rules d) + (H.lsq : ℂ) • (toWord w.2).eval (DiracModelD.rules d)

/-- **[P4.h13.reg.c1.h1]** The evaluation of a sum of words is additive. -/
theorem eval_toWord_append (d : ℂ) (ts us : List (FTerm (Fin 4 → ℂ))) :
    (toWord (ts ++ us)).eval (DiracModelD.rules d) =
      (toWord ts).eval (DiracModelD.rules d) + (toWord us).eval (DiracModelD.rules d) := by
  simp only [toWord, eval_wsum, List.map_append, List.sum_append]

/-- **[P4.h13.reg.c1.h2]** The pipeline is additive. -/
theorem rawMat_append (H : HardSplit Γ) (d : ℂ) {ts us : List (FTerm (Fin 4 → ℂ))}
    {A B : Matrix (Fin 4) (Fin 4) ℂ} (hA : rawMat H d ts = some A) (hB : rawMat H d us = some B) :
    rawMat H d (ts ++ us) = some (A + B) := by
  unfold rawMat uncrossSplitEps at hA hB ⊢
  rw [List.mapM_append]
  cases h1 : ts.mapM (cdrTermEps FourD.nP FourD.nM FourD.e1 FourD.e2 d) with
  | none => rw [h1] at hA; simp at hA
  | some p =>
    cases h2 : us.mapM (cdrTermEps FourD.nP FourD.nM FourD.e1 FourD.e2 d) with
    | none => rw [h2] at hB; simp at hB
    | some q =>
      rw [h1] at hA
      rw [h2] at hB
      dsimp only at hA hB
      split_ifs at hA with c1
      · split_ifs at hB with c2
        · simp only [Option.map_some, Option.some.injEq] at hA hB
          change Option.map _ (if _ then _ else _) = _
          have c3 : ((((p ++ q).map Prod.fst).flatten.flatMap fun t => elimN d t.2.length t) ++
              (((p ++ q).map Prod.snd).flatten.flatMap fun t => elimN d t.2.length t)).all
                (fun t => labelFree t.2) = true := by
            simp only [List.map_append, List.flatten_append, List.flatMap_append, List.all_append,
              Bool.and_eq_true] at c1 c2 ⊢
            exact ⟨⟨c1.1, c2.1⟩, c1.2, c2.2⟩
          rw [ite_eq_left c3]
          simp only [Option.map_some, Option.some.injEq, List.map_append, List.flatten_append,
            List.flatMap_append, eval_toWord_append, ← hA, ← hB]
          module
        · simp at hB
      · simp at hA

/-- **[P4.h13.reg.c1.h3a] [GE.E24g] is additive over words**, the matrices needed only for nonzero coefficients. -/
theorem flatMatD_words_of_ne (H : HardSplit Γ) (hx : H.extra = true) (d : ℂ) :
    ∀ L : List (ℂ × List (Atom (Fin 4 → ℂ)) × Matrix (Fin 4) (Fin 4) ℂ),
      (∀ x ∈ L, x.1 ≠ 0 → rawMat H d [(x.1, x.2.1)] = some (x.1 • x.2.2)) →
      flatMatD H d (L.map fun x => (x.1, x.2.1)) = (L.map fun x => x.1 • x.2.2).sum := by
  have h0 : rawMat H d [] = some 0 := by simp [rawMat, uncrossSplitEps, toWord, eval_wsum]
  have key : ∀ L : List (ℂ × List (Atom (Fin 4 → ℂ)) × Matrix (Fin 4) (Fin 4) ℂ),
      (∀ x ∈ L, x.1 ≠ 0 → rawMat H d [(x.1, x.2.1)] = some (x.1 • x.2.2)) →
      rawMat H d ((L.map fun x => (x.1, x.2.1)).filter fun t => decide (t.1 ≠ 0)) =
        some (L.map fun x => x.1 • x.2.2).sum := by
    intro L
    induction L with
    | nil => intro _; simpa using h0
    | cons x L ih =>
      intro h
      have h1 := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
      by_cases hc : x.1 = 0
      · simpa [List.filter_cons, hc] using h1
      · have h2 := rawMat_append H d (h x List.mem_cons_self hc) h1
        simpa [List.filter_cons, hc] using h2
  intro L h
  have h1 := key L h
  unfold flatMatD
  unfold rawMat at h1
  dsimp only
  rw [hx, ite_eq_left rfl]
  revert h1
  cases uncrossSplitEps FourD.nP FourD.nM FourD.e1 FourD.e2 d _ with
  | none => intro h1; simp at h1
  | some w => intro h1; simpa using h1

/-- **[P4.h13.reg.c1.h3]** [P4.h13.reg.c1.h3a] for words whose matrices are known. -/
theorem flatMatD_words (H : HardSplit Γ) (hx : H.extra = true) (d : ℂ)
    (L : List (ℂ × List (Atom (Fin 4 → ℂ)) × Matrix (Fin 4) (Fin 4) ℂ))
    (h : ∀ x ∈ L, ∀ c, c ≠ 0 → rawMat H d [(c, x.2.1)] = some (c • x.2.2)) :
    flatMatD H d (L.map fun x => (x.1, x.2.1)) = (L.map fun x => x.1 • x.2.2).sum :=
  flatMatD_words_of_ne H hx d L fun x hx' hc => h x hx' _ hc

/-- **[P4.h13.reg.c1.h4]** A word with an odd number of `l̸_T` gives `0`. -/
theorem rawMat_odd (H : HardSplit Γ) (d c : ℂ) {w : List (Atom (Fin 4 → ℂ))} (h : ltCount w % 2 = 1) :
    rawMat H d [(c, w)] = some (c • (0 : Matrix (Fin 4) (Fin 4) ℂ)) := by
  have h0 : ltCount w ≠ 0 := by omega
  simp [rawMat, uncrossSplitEps, cdrTermEps, h, h0, toWord, eval_wsum]

/-- **[P4.h13.reg.c1.d2]** The matrix of `γ^m a̸ γ^n b̸ γ_n c̸ γ_m`. -/
noncomputable def nestMat (d : ℂ) (a b c : Fin 4 → ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  (2 - d) • ((2 : ℂ) • (DiracModel4.γ c * (DiracModel4.γ a * DiracModel4.γ b)) -
    (2 : ℂ) • (DiracModel4.γ b * (DiracModel4.γ a * DiracModel4.γ c)) +
    (2 - d) • (DiracModel4.γ a * (DiracModel4.γ b * DiracModel4.γ c)))

section words

variable (H : HardSplit Γ) {d k : ℂ} {m n : ℕ}

set_option maxHeartbeats 1600000 in
/-- **[P4.h13.reg.c1.a]** The nested word. -/
theorem rawMat_nested (_ : k ≠ 0) (hmn : m ≠ n) (a b c : Fin 4 → ℂ) :
    rawMat H d [(k, [.idx m, .vec a, .idx n, .vec b, .idx n, .vec c, .idx m])] = some (k • nestMat d a b c) := by
  simp [rawMat, nestMat, hmn, uncrossSplitEps, cdrTermEps, toWord, wsum, Atom.vecOf, ltCount, labelFree,
    DiracWord.prod, rules_γ, Atom.isLT, LPoly.zeroW, List.findSome?_cons, elimN, pickLabel,
    List.filterMap, innermost, Atom.label?, elimTerm, splitPair, splitAux, Atom.hasLabel, cpair, cpairRev, mul_assoc]
  try module

set_option maxHeartbeats 3200000 in
/-- **[P4.h13.reg.c1.b]** The nested word with `l̸_T` on two lines. -/
theorem rawMat_nested_lT (hd : d ≠ 4) (hmn : m ≠ n) (hm : m = 8 ∨ m = 12) (hn : n = 8 ∨ n = 12)
    (v : Fin 4 → ℂ) :
    rawMat H d [(k, [.idx m, .lT, .idx n, .lT, .idx n, .vec v, .idx m])] =
      some (k • ((H.lsq * (2 - d) ^ 2 : ℂ) • DiracModel4.γ v)) ∧
    rawMat H d [(k, [.idx m, .vec v, .idx n, .lT, .idx n, .lT, .idx m])] =
      some (k • ((H.lsq * (2 - d) ^ 2 : ℂ) • DiracModel4.γ v)) ∧
    rawMat H d [(k, [.idx m, .lT, .idx n, .vec v, .idx n, .lT, .idx m])] =
      some (k • ((-(H.lsq * (2 - d) ^ 2) : ℂ) • DiracModel4.γ v)) := by
  obtain ⟨hs, h1', h2'⟩ := gamma_lc_squares
  have hS := gamma_lc_sandwich v
  have hn' := fun X => (gamma_lc_squares_mul X).1
  have h1'' := fun X => (gamma_lc_squares_mul X).2.1
  have h2'' := fun X => (gamma_lc_squares_mul X).2.2
  obtain ⟨r, hr⟩ : ∃ r : ℂ, k / (d - 4) = r := ⟨_, rfl⟩
  have hk : k = r * (d - 4) := by rw [← hr, div_mul_cancel₀ _ (sub_ne_zero.mpr hd)]
  have hcase : (m = 8 ∧ n = 12) ∨ (m = 12 ∧ n = 8) := by omega
  refine ⟨?_, ?_, ?_⟩ <;> rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp [-Complex.coe_smul, rawMat, uncrossSplitEps, cdrTermEps, toWord, wsum, Atom.vecOf, ltCount, labelFree,
      DiracWord.prod, rules_γ, Atom.isLT, LPoly.zeroW, List.countP_cons, List.findSome?_cons, elimN, pickLabel,
      List.filterMap, innermost, Atom.label?, elimTerm, splitPair, splitAux, Atom.hasLabel, cpair, cpairRev,
      splitLT2, splitLT, freshLabel, mul_assoc] <;>
    simp only [hr, hS, hs, h1', h2', hn', h1'', h2'', mul_sub, mul_smul_comm, mul_one] <;>
    (rw [hk]; module)

set_option maxHeartbeats 3200000 in
/-- **[P4.h13.reg.c1.c]** The crossed word and its pairs of `l̸_T` next to each other in the loop. -/
theorem rawMat_crossed (hd : d ≠ 4) (hmn : (m = 8 ∧ n = 12) ∨ (m = 12 ∧ n = 8)) (a b c v : Fin 4 → ℂ) :
    rawMat H d [(k, [.idx m, .vec c, .idx n, .vec b, .idx m, .vec a, .idx n])] = some (k • crossMat d 0 c b a) ∧
    rawMat H d [(k, [.idx m, .vec v, .idx n, .lT, .idx m, .lT, .idx n])] =
      some (k • ((H.lsq * ((d - 2) * (4 - d)) : ℂ) • DiracModel4.γ v)) ∧
    rawMat H d [(k, [.idx m, .lT, .idx n, .lT, .idx m, .vec v, .idx n])] =
      some (k • ((H.lsq * ((d - 2) * (4 - d)) : ℂ) • DiracModel4.γ v)) := by
  obtain ⟨hs, h1', h2'⟩ := gamma_lc_squares
  have hS := gamma_lc_sandwich v
  have hn' := fun X => (gamma_lc_squares_mul X).1
  have h1'' := fun X => (gamma_lc_squares_mul X).2.1
  have h2'' := fun X => (gamma_lc_squares_mul X).2.2
  obtain ⟨r, hr⟩ : ∃ r : ℂ, k / (d - 4) = r := ⟨_, rfl⟩
  have hk : k = r * (d - 4) := by rw [← hr, div_mul_cancel₀ _ (sub_ne_zero.mpr hd)]
  refine ⟨?_, ?_, ?_⟩ <;> rcases hmn with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp [-Complex.coe_smul, rawMat, uncrossSplitEps, cdrTermEps, toWord, wsum, Atom.vecOf, ltCount, labelFree,
      DiracWord.prod, rules_γ, Atom.isLT, LPoly.zeroW, List.countP_cons, List.findSome?_cons, elimN, pickLabel,
      List.filterMap, innermost, Atom.label?, elimTerm, splitPair, splitAux, Atom.hasLabel, cpair, cpairRev,
      splitLT2, splitLT, freshLabel, mul_assoc, crossMat] <;>
    (try simp only [hr, hS, hs, h1', h2', hn', h1'', h2'', mul_sub, mul_smul_comm, mul_one]) <;>
    (try rw [hk]) <;> module

/-- **[P4.h13.reg.c1.d3]** The matrix of `γ^m a̸ P̸ b̸ P̸ c̸ γ_m`. -/
noncomputable def rungMat (d : ℂ) (P a b c : Fin 4 → ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  (2 : ℂ) • (DiracModel4.γ c * (DiracModel4.γ a * (DiracModel4.γ P * (DiracModel4.γ b * DiracModel4.γ P)))) -
    (2 : ℂ) • (DiracModel4.γ P * (DiracModel4.γ a * (DiracModel4.γ P * (DiracModel4.γ b * DiracModel4.γ c)))) +
    (2 : ℂ) • (DiracModel4.γ b * (DiracModel4.γ a * (DiracModel4.γ P * (DiracModel4.γ P * DiracModel4.γ c)))) -
    (2 : ℂ) • (DiracModel4.γ P * (DiracModel4.γ a * (DiracModel4.γ b * (DiracModel4.γ P * DiracModel4.γ c)))) +
    (2 - d) • (DiracModel4.γ a * (DiracModel4.γ P * (DiracModel4.γ b * (DiracModel4.γ P * DiracModel4.γ c))))

set_option maxHeartbeats 3200000 in
/-- **[P4.h13.reg.c1.h5]** The four-dimensional contraction around two vectors:
`n̸ a̸ b̸ n̸̄ + n̸̄ a̸ b̸ n̸ − e̸₁ a̸ b̸ e̸₁ − e̸₂ a̸ b̸ e̸₂ = 4 a·b`. -/
theorem gamma_lc_sandwich_two (a b : Fin 4 → ℂ) :
    DiracModel4.γ FourD.nP * (DiracModel4.γ a * (DiracModel4.γ b * DiracModel4.γ FourD.nM)) =
      (4 * DiracModel4.g a b) • (1 : Matrix (Fin 4) (Fin 4) ℂ) -
        DiracModel4.γ FourD.nM * (DiracModel4.γ a * (DiracModel4.γ b * DiracModel4.γ FourD.nP)) +
        DiracModel4.γ FourD.e1 * (DiracModel4.γ a * (DiracModel4.γ b * DiracModel4.γ FourD.e1)) +
        DiracModel4.γ FourD.e2 * (DiracModel4.γ a * (DiracModel4.γ b * DiracModel4.γ FourD.e2)) := by
  have hI : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq]; ring
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [DiracModel4.γ, DiracModel4.slashM, DiracModel4.g, FourD.nP, FourD.nM, FourD.e1, FourD.e2,
      Matrix.mul_apply, Fin.sum_univ_four] <;>
    ring_nf <;> try (simp only [hI, Complex.I_sq, Complex.I_pow_four]; ring_nf)

set_option maxHeartbeats 6400000 in
/-- **[P4.h13.reg.c1.d]** The rung in the momenta photon mode, `P̸ P̸ = 0`, with its pairs of `l̸_T`. -/
theorem rawMat_rung (hd : d ≠ 4) {P : Fin 4 → ℂ} (hP : DiracModel4.g P P = 0) (a b c v : Fin 4 → ℂ) :
    rawMat H d [(k, [.idx 8, .vec a, .vec P, .vec b, .vec P, .vec c, .idx 8])] = some (k • rungMat d P a b c) ∧
    rawMat H d [(k, [.idx 8, .lT, .vec P, .lT, .vec P, .vec v, .idx 8])] =
      some (k • (0 : Matrix (Fin 4) (Fin 4) ℂ)) ∧
    rawMat H d [(k, [.idx 8, .vec v, .vec P, .lT, .vec P, .lT, .idx 8])] =
      some (k • (0 : Matrix (Fin 4) (Fin 4) ℂ)) ∧
    rawMat H d [(k, [.idx 8, .lT, .vec P, .vec v, .vec P, .lT, .idx 8])] =
      some (k • ((-(H.lsq * (2 - d)) * (2 * DiracModel4.g P v) : ℂ) • DiracModel4.γ P)) := by
  obtain ⟨hs, h1', h2'⟩ := gamma_lc_squares
  have hS := gamma_lc_sandwich P
  have hT : ∀ X, DiracModel4.γ FourD.nP * (DiracModel4.γ P * (DiracModel4.γ FourD.nM * X)) =
      ((-2 : ℂ) • DiracModel4.γ P - DiracModel4.γ FourD.nM * (DiracModel4.γ P * DiracModel4.γ FourD.nP) +
        DiracModel4.γ FourD.e1 * (DiracModel4.γ P * DiracModel4.γ FourD.e1) +
        DiracModel4.γ FourD.e2 * (DiracModel4.γ P * DiracModel4.γ FourD.e2)) * X := fun X => by
    rw [← hS]; simp only [mul_assoc]
  have hS2 := gamma_lc_sandwich_two
  have hn' := fun X => (gamma_lc_squares_mul X).1
  have h1'' := fun X => (gamma_lc_squares_mul X).2.1
  have h2'' := fun X => (gamma_lc_squares_mul X).2.2
  have hPP := slash_sq_zero hP
  have hPX : ∀ X, DiracModel4.γ P * (DiracModel4.γ P * X) = 0 := fun X => by rw [← mul_assoc, hPP, zero_mul]
  have hPv := slash_sandwich hP
  have hPvX : ∀ w X, DiracModel4.γ P * (DiracModel4.γ w * (DiracModel4.γ P * X)) =
      (2 * DiracModel4.g P w) • (DiracModel4.γ P * X) := fun w X => by
    rw [← mul_assoc (DiracModel4.γ w), ← mul_assoc, hPv, smul_mul_assoc]
  have hvP : DiracModel4.g v P = DiracModel4.g P v := (DiracModelD.rules 4).g_symm v P
  have hS2X : ∀ a b X, DiracModel4.γ FourD.nP * (DiracModel4.γ a * (DiracModel4.γ b * (DiracModel4.γ FourD.nM * X))) =
      ((4 * DiracModel4.g a b) • (1 : Matrix (Fin 4) (Fin 4) ℂ) -
        DiracModel4.γ FourD.nM * (DiracModel4.γ a * (DiracModel4.γ b * DiracModel4.γ FourD.nP)) +
        DiracModel4.γ FourD.e1 * (DiracModel4.γ a * (DiracModel4.γ b * DiracModel4.γ FourD.e1)) +
        DiracModel4.γ FourD.e2 * (DiracModel4.γ a * (DiracModel4.γ b * DiracModel4.γ FourD.e2))) * X := fun a b X => by
    rw [← hS2]; simp only [mul_assoc]
  obtain ⟨r, hr⟩ : ∃ r : ℂ, k / (d - 4) = r := ⟨_, rfl⟩
  have hk : k = r * (d - 4) := by rw [← hr, div_mul_cancel₀ _ (sub_ne_zero.mpr hd)]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [-Complex.coe_smul, rawMat, uncrossSplitEps, cdrTermEps, toWord, wsum, Atom.vecOf, ltCount, labelFree,
      DiracWord.prod, rules_γ, Atom.isLT, LPoly.zeroW, List.countP_cons, List.findSome?_cons, elimN, pickLabel,
      List.filterMap, innermost, Atom.label?, elimTerm, splitPair, splitAux, Atom.hasLabel, cpair, cpairRev,
      splitLT2, splitLT, freshLabel, mul_assoc, rungMat]
    try module
  all_goals
    simp [-Complex.coe_smul, rawMat, uncrossSplitEps, cdrTermEps, toWord, wsum, Atom.vecOf, ltCount, labelFree,
      DiracWord.prod, rules_γ, Atom.isLT, LPoly.zeroW, List.countP_cons, List.findSome?_cons, elimN, pickLabel,
      List.filterMap, innermost, Atom.label?, elimTerm, splitPair, splitAux, Atom.hasLabel, cpair, cpairRev,
      splitLT2, splitLT, freshLabel, mul_assoc]
  · simp only [hr, hS, hT, hS2, hs, h1', h2', hn', h1'', h2'', hPP, hPX, mul_add, mul_sub, add_mul, sub_mul,
      mul_smul_comm, smul_mul_assoc, mul_one, one_mul, mul_assoc, mul_zero, smul_zero]
    try module
  · simp only [hr, hS, hT, hS2, hS2X, hs, h1', h2', hn', h1'', h2'', hPP, hPX, mul_add, mul_sub, add_mul, sub_mul,
      mul_smul_comm, smul_mul_assoc, mul_one, one_mul, mul_assoc, mul_zero, smul_zero, hPv v, hPvX v, hvP]
    try module
  · simp only [hr, hS, hT, hS2, hS2X, hs, h1', h2', hn', h1'', h2'', hPP, hPX, mul_add, mul_sub, add_mul, sub_mul,
      mul_smul_comm, smul_mul_assoc, mul_one, one_mul, mul_assoc, mul_zero, smul_zero, hPv v, hPvX v, hvP]
    rw [hk]
    try module

set_option maxHeartbeats 3200000 in
/-- **[P4.h13.reg.c1.e]** The momenta photon mode of the struck line and of the interference: a factor `P̸` at the
end where the photon attaches to the target leg. -/
theorem rawMat_momenta (hd : d ≠ 4) (P a b c : Fin 4 → ℂ) :
    rawMat H d [(k, [.vec P, .vec a, .idx 8, .vec b, .idx 8, .vec c, .vec P])] =
      some (k • (DiracModel4.γ P * ((2 - d) • (DiracModel4.γ a * (DiracModel4.γ b * (DiracModel4.γ c *
        DiracModel4.γ P)))))) ∧
    rawMat H d [(k, [.vec P, .vec a, .idx 8, .vec b, .vec P, .vec c, .idx 8])] =
      some (k • (DiracModel4.γ P * (DiracModel4.γ a * ((2 : ℂ) • (DiracModel4.γ c * (DiracModel4.γ b *
        DiracModel4.γ P)) - (2 : ℂ) • (DiracModel4.γ P * (DiracModel4.γ b * DiracModel4.γ c)) +
          (2 - d) • (DiracModel4.γ b * (DiracModel4.γ P * DiracModel4.γ c)))))) ∧
    rawMat H d [(k, [.vec P, .vec a, .idx 8, .lT, .vec P, .lT, .idx 8])] =
      some (k • (DiracModel4.γ P * ((H.lsq * (d - 2) : ℂ) • (DiracModel4.γ a * DiracModel4.γ P)))) ∧
    rawMat H d [(k, [.idx 8, .vec a, .vec P, .vec b, .idx 8, .vec c, .vec P])] =
      some (k • ((((2 : ℂ) • (DiracModel4.γ b * (DiracModel4.γ a * DiracModel4.γ P)) -
        (2 : ℂ) • (DiracModel4.γ P * (DiracModel4.γ a * DiracModel4.γ b)) +
          (2 - d) • (DiracModel4.γ a * (DiracModel4.γ P * DiracModel4.γ b))) * DiracModel4.γ c) *
            DiracModel4.γ P)) ∧
    rawMat H d [(k, [.idx 8, .lT, .vec P, .lT, .idx 8, .vec a, .vec P])] =
      some (k • (((H.lsq * (d - 2) : ℂ) • (DiracModel4.γ P * DiracModel4.γ a)) * DiracModel4.γ P)) := by
  obtain ⟨hs, h1', h2'⟩ := gamma_lc_squares
  have hS := gamma_lc_sandwich P
  have hT : ∀ X, DiracModel4.γ FourD.nP * (DiracModel4.γ P * (DiracModel4.γ FourD.nM * X)) =
      ((-2 : ℂ) • DiracModel4.γ P - DiracModel4.γ FourD.nM * (DiracModel4.γ P * DiracModel4.γ FourD.nP) +
        DiracModel4.γ FourD.e1 * (DiracModel4.γ P * DiracModel4.γ FourD.e1) +
        DiracModel4.γ FourD.e2 * (DiracModel4.γ P * DiracModel4.γ FourD.e2)) * X := fun X => by
    rw [← hS]; simp only [mul_assoc]
  have hn' := fun X => (gamma_lc_squares_mul X).1
  have h1'' := fun X => (gamma_lc_squares_mul X).2.1
  have h2'' := fun X => (gamma_lc_squares_mul X).2.2
  obtain ⟨r, hr⟩ : ∃ r : ℂ, k / (d - 4) = r := ⟨_, rfl⟩
  have hk : k = r * (d - 4) := by rw [← hr, div_mul_cancel₀ _ (sub_ne_zero.mpr hd)]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [-Complex.coe_smul, rawMat, uncrossSplitEps, cdrTermEps, toWord, wsum, Atom.vecOf, ltCount, labelFree,
      DiracWord.prod, rules_γ, Atom.isLT, LPoly.zeroW, List.countP_cons, List.findSome?_cons, elimN, pickLabel,
      List.filterMap, innermost, Atom.label?, elimTerm, splitPair, splitAux, Atom.hasLabel, cpair, cpairRev,
      splitLT2, splitLT, freshLabel, mul_assoc] <;>
    (try simp only [hr, hS, hT, hs, h1', h2', hn', h1'', h2'', mul_add, mul_sub, add_mul, sub_mul, mul_smul_comm,
      smul_mul_assoc, mul_one, mul_assoc]) <;>
    (try rw [hk]) <;> module

end words

end DISFact.RegionReal
