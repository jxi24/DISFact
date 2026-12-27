import DISFact.Assembly.HardKernelRealNested

/-!
# [P4.h13.reg.c.p] The pre-integrand of the nested term of the interference cuts

`T_{T} T_{T,x} Γ` for a `LoopRoute` of `realG`: the momenta of its lines, its two-cut data, and the pre-integrand from the
two pieces of the chain. The gluon is K-marked at the vertex on the hard side (`11`); the hard piece is
`K̸ n̸̄ p̸' ∝ p̸'`, the target piece `n̸ Ŝ̸ n̸ ∝ n̸`.
-/

namespace DISFact.RegionReal

open Complex Chain MeasureTheory _root_.DISFact.GE _root_.DISFact.PartonicEval _root_.DISFact.CtGraphs
  _root_.DISFact.OrderTwo _root_.DISFact.HardKernelReal

/-! ### Words -/

section Words

variable {nf : ℕ} {Γ : CutGraph nf} (H : HardSplit Γ) {d : ℂ}

/-- **[P4.h13.reg.c.p.d1]** The matrix of `γ^μ a̸ b̸ c̸ γ_μ`. -/
noncomputable def threeMat (d : ℂ) (a b c : Fin 4 → ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  (2 : ℂ) • (DiracModel4.γ c * (DiracModel4.γ a * DiracModel4.γ b)) -
    (2 : ℂ) • (DiracModel4.γ b * (DiracModel4.γ a * DiracModel4.γ c)) +
    (2 - d) • (DiracModel4.γ a * (DiracModel4.γ b * DiracModel4.γ c))

/-- **[P4.h13.reg.c.p.a1]** Three vectors between two equal labels. -/
theorem rawMat_three (k : ℂ) (n : ℕ) (a b c : Fin 4 → ℂ) :
    rawMat H d [(k, [.idx n, .vec a, .vec b, .vec c, .idx n])] = some (k • threeMat d a b c) := by
  simp [rawMat, threeMat, uncrossSplitEps, cdrTermEps, toWord, wsum, Atom.vecOf, ltCount, labelFree,
    DiracWord.prod, rules_γ, Atom.isLT, LPoly.zeroW, List.findSome?_cons, elimN, pickLabel,
    List.filterMap, innermost, Atom.label?, elimTerm, splitPair, splitAux, Atom.hasLabel, cpair, cpairRev, mul_assoc]
  try module

/-- **[P4.h13.reg.c.p.a2]** Words of vectors only. -/
theorem rawMat_vecs (k : ℂ) (P a b c : Fin 4 → ℂ) :
    rawMat H d [(k, [.vec a, .vec b, .vec c])] =
      some (k • (DiracModel4.γ a * (DiracModel4.γ b * DiracModel4.γ c))) ∧
    rawMat H d [(k, [.vec P, .vec a, .vec b, .vec c, .vec P])] =
      some (k • (DiracModel4.γ P * (DiracModel4.γ a * (DiracModel4.γ b * (DiracModel4.γ c * DiracModel4.γ P))))) := by
  constructor <;>
  simp [rawMat, uncrossSplitEps, cdrTermEps, toWord, wsum, Atom.vecOf, ltCount, labelFree,
    DiracWord.prod, rules_γ, Atom.isLT, LPoly.zeroW, List.findSome?_cons, elimN, pickLabel,
    List.filterMap, innermost, Atom.label?, elimTerm, splitPair, splitAux, Atom.hasLabel, cpair, cpairRev, mul_assoc]

/-- **[P4.h13.reg.c.p.d2]** The matrix of the hard piece `V a̸ b̸ c̸ V` for a photon mode. -/
noncomputable def hardThree (t : Term Γ) (d : ℂ) (a b c : Fin 4 → ℂ) : PhotonMode → Matrix (Fin 4) (Fin 4) ℂ
  | .metric => threeMat d a b c
  | .momenta => DiracModel4.γ (cvec t.kin.projectorP) * (DiracModel4.γ a * (DiracModel4.γ b * (DiracModel4.γ c *
      DiracModel4.γ (cvec t.kin.projectorP))))

/-- **[P4.h13.reg.c.p.d3]** The flat line of the hard piece: two photon vertices, two lines without `l̸_T`, the K end. -/
noncomputable def hardFlat (t : Term Γ) (pm : PhotonMode) (v4 l1 c l2 v2 : ℂ) (a b e : Fin 4 → ℂ) :
    List (FTerm (Fin 4 → ℂ)) :=
  fmul [(v4, [photonAtom t pm])] (fmul [(l1, [.vec a]), (l1 * 0, [.lT])]
    (fmul (fsmul c (fsmul (-1) [(1, [.vec b]), (-0, [.lT])]))
      (fmul [(l2, [.vec e]), (l2 * 0, [.lT])] (fmul [(v2, [photonAtom t pm])] fone))))

/-- **[P4.h13.reg.c.p.a3]** The matrix of the hard piece. -/
theorem flatMatD_hardFlat (hx : H.extra = true) (t : Term Γ) (pm : PhotonMode) (v4 l1 c l2 v2 : ℂ) (a b e : Fin 4 → ℂ) :
    flatMatD H d (hardFlat t pm v4 l1 c l2 v2 a b e) = -(v4 * l1 * c * l2 * v2) • hardThree t d a b e pm := by
  have key : ∀ (w : List (Atom (Fin 4 → ℂ))) (M : Matrix (Fin 4) (Fin 4) ℂ) (k : ℂ) (ws : Fin 7 → List (Atom (Fin 4 → ℂ))),
      (∀ k, rawMat H d [(k, w)] = some (k • M)) →
      flatMatD H d [(k, w), (0, ws 0), (0, ws 1), (0, ws 2), (0, ws 3), (0, ws 4), (0, ws 5), (0, ws 6)] = k • M := by
    intro w M k ws hw
    have := flatMatD_words_of_ne H hx d [(k, w, M), (0, ws 0, 0), (0, ws 1, 0), (0, ws 2, 0), (0, ws 3, 0), (0, ws 4, 0),
      (0, ws 5, 0), (0, ws 6, 0)] (by
        intro x hx' hne
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx'
        rcases hx' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact hw k
        all_goals exact absurd rfl hne)
    simpa using this
  have hl : ∀ q : Atom (Fin 4 → ℂ), fmul [(v4, [q])] (fmul [(l1, [.vec a]), (l1 * 0, [.lT])]
      (fmul (fsmul c (fsmul (-1) [(1, [.vec b]), (-0, [.lT])]))
      (fmul [(l2, [.vec e]), (l2 * 0, [.lT])] (fmul [(v2, [q])] fone)))) =
      [(-(v4 * l1 * c * l2 * v2), [q, .vec a, .vec b, .vec e, q]), (0, [q, .vec a, .vec b, .lT, q]),
        (0, [q, .vec a, .lT, .vec e, q]), (0, [q, .vec a, .lT, .lT, q]), (0, [q, .lT, .vec b, .vec e, q]),
        (0, [q, .lT, .vec b, .lT, q]), (0, [q, .lT, .lT, .vec e, q]), (0, [q, .lT, .lT, .lT, q])] := by
    intro q
    simp [fmul, fsmul, fone]
    ring
  unfold hardFlat
  rw [hl]
  cases pm
  · exact key _ _ _ ![_, _, _, _, _, _, _] fun k => rawMat_three H k _ a b e
  · exact key _ _ _ ![_, _, _, _, _, _, _] fun k => (rawMat_vecs H k (cvec t.kin.projectorP) a b e).2

/-- **[P4.h13.reg.c.p.a4]** Every label of the hard piece is paired. -/
theorem labelsPaired_hardFlat (t : Term Γ) (pm : PhotonMode) (v4 l1 c l2 v2 : ℂ) (a b e : Fin 4 → ℂ) :
    labelsPaired (hardFlat t pm v4 l1 c l2 v2 a b e) = true := by
  cases pm <;> simp [labelsPaired, hardFlat, fmul, fsmul, fone, photonAtom]

/-- **[P4.h13.reg.c.p.a5]** `n̸ v̸ n̸ = 2 (n v) n̸` for a light-like `n`. -/
theorem gamma_sandwich (n v : Fin 4 → ℂ) (h : DiracModel4.g n n = 0) :
    DiracModel4.γ n * (DiracModel4.γ v * DiracModel4.γ n) = (2 * DiracModel4.g n v) • DiracModel4.γ n := by
  have h2 := slash_sandwich n n v
  rw [h, mul_zero, zero_smul, sub_zero, map_add, map_smul] at h2
  rw [← mul_assoc]
  have h3 : (2 : ℂ) • (DiracModel4.γ n * DiracModel4.γ v * DiracModel4.γ n) =
      (2 : ℂ) • ((2 * DiracModel4.g n v) • DiracModel4.γ n) := by
    rw [two_smul, h2, two_smul]
  exact smul_right_injective _ (two_ne_zero) h3

/-- **[P4.h13.reg.c.p.a6]** The matrix of the target piece `n̸ (S̸ + s l̸_T) n̸`. -/
theorem flatMatD_rungFlat (hx : H.extra = true) (l s c : ℂ) (S : LC) :
    flatMatD H d [(1 / 2 * (l * c), [.vec (cvec ⟨0, 1, 0⟩), .vec (cvec S), .vec (cvec wilsonDir)]),
        (1 / 2 * (l * s * c), [.vec (cvec ⟨0, 1, 0⟩), .lT, .vec (cvec wilsonDir)])] =
      (2 * (S.plus : ℂ) * (l * c)) • ((1 / 2 : ℂ) • DiracModel4.γ (cvec ⟨0, 1, 0⟩)) := by
  have hn : DiracModel4.g (cvec ⟨0, 1, 0⟩) (cvec ⟨0, 1, 0⟩) = 0 := by rw [g_cvec]; simp [LC.dot]
  have hS : DiracModel4.g (cvec ⟨0, 1, 0⟩) (cvec S) = (S.plus : ℂ) := by rw [g_cvec]; simp [LC.dot]
  have hw : (wilsonDir : LC) = ⟨0, 1, 0⟩ := rfl
  have := flatMatD_words_of_ne H hx d [(1 / 2 * (l * c), [.vec (cvec ⟨0, 1, 0⟩), .vec (cvec S), .vec (cvec wilsonDir)],
      (2 * (S.plus : ℂ)) • DiracModel4.γ (cvec ⟨0, 1, 0⟩)),
    (1 / 2 * (l * s * c), [.vec (cvec ⟨0, 1, 0⟩), .lT, .vec (cvec wilsonDir)], 0)] (by
      intro x hx' _
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx'
      rcases hx' with rfl | rfl
      · have h1 := (rawMat_vecs H (d := d) (1 / 2 * (l * c)) 0 (cvec ⟨0, 1, 0⟩) (cvec S) (cvec ⟨0, 1, 0⟩)).1
        rw [gamma_sandwich _ _ hn, hS] at h1
        exact h1
      · exact rawMat_odd H d _ rfl)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, smul_zero, add_zero] at this
  rw [this]
  module

/-- **[P4.h13.reg.c.p.a7] The traces of the hard piece**, for the two orders of `K = (l, q, 0)` and `p' = (0, q, 0)`. -/
theorem trace_hardThree (t : Term Γ) {P : ℝ} (hP : t.kin.projectorP = ⟨P, 0, 0⟩) (d : ℂ) (l q u : ℝ) (pm : PhotonMode) :
    Matrix.trace (hardThree t d (cvec ⟨l, q, 0⟩) (cvec ⟨u, 0, 0⟩) (cvec ⟨0, q, 0⟩) pm * ((1 / 2 : ℂ) • DiracModel4.γ (cvec ⟨1, 0, 0⟩))) =
      (match pm with | .metric => (2 - d) * (4 * q ^ 2 * u) | .momenta => 0) ∧
    Matrix.trace (hardThree t d (cvec ⟨0, q, 0⟩) (cvec ⟨u, 0, 0⟩) (cvec ⟨l, q, 0⟩) pm * ((1 / 2 : ℂ) • DiracModel4.γ (cvec ⟨1, 0, 0⟩))) =
      (match pm with | .metric => (2 - d) * (4 * q ^ 2 * u) | .momenta => 0) := by
  cases pm
  case momenta =>
    simp only [hardThree, hP]
    exact ⟨trace_left_P P _, trace_left_P P _⟩
  have dec : ∀ a b : ℝ, DiracModel4.γ (cvec ⟨a, b, 0⟩) =
      (a : ℂ) • DiracModel4.γ (cvec ⟨1, 0, 0⟩) + (b : ℂ) • DiracModel4.γ (cvec ⟨0, 1, 0⟩) := by
    intro a b
    rw [← map_smul, ← map_smul, ← map_add]
    refine congrArg _ ?_
    funext i
    fin_cases i <;> simp [cvec, LC.toMink] <;> ring
  have g1 : DiracModel4.g (cvec ⟨1, 0, 0⟩) (cvec ⟨1, 0, 0⟩) = 0 := by rw [g_cvec]; simp [LC.dot]
  have g2 : DiracModel4.g (cvec ⟨0, 1, 0⟩) (cvec ⟨0, 1, 0⟩) = 0 := by rw [g_cvec]; simp [LC.dot]
  have g3 : DiracModel4.g (cvec ⟨0, 1, 0⟩) (cvec ⟨1, 0, 0⟩) = 1 := by rw [g_cvec]; simp [LC.dot]
  have g4 : DiracModel4.g (cvec ⟨1, 0, 0⟩) (cvec ⟨0, 1, 0⟩) = 1 := by rw [g_cvec]; simp [LC.dot]
  have s1 := slash_sq_zero g1
  have s2 := slash_sq_zero g2
  have s3 := gamma_sandwich _ (cvec ⟨1, 0, 0⟩) g2
  have s4 := gamma_sandwich _ (cvec ⟨0, 1, 0⟩) g1
  have tr := trace_half (cvec ⟨0, 1, 0⟩) (cvec ⟨1, 0, 0⟩)
  rw [g3] at s3 tr
  rw [g4] at s4
  have main : threeMat d (cvec ⟨l, q, 0⟩) (cvec ⟨u, 0, 0⟩) (cvec ⟨0, q, 0⟩) =
        ((2 - d) * (2 * q ^ 2 * u)) • DiracModel4.γ (cvec ⟨0, 1, 0⟩) ∧
      threeMat d (cvec ⟨0, q, 0⟩) (cvec ⟨u, 0, 0⟩) (cvec ⟨l, q, 0⟩) =
        ((2 - d) * (2 * q ^ 2 * u)) • DiracModel4.γ (cvec ⟨0, 1, 0⟩) := by
    unfold threeMat
    rw [dec l q, dec u 0, dec 0 q]
    have s5 : ∀ X, DiracModel4.γ (cvec ⟨1, 0, 0⟩) * (DiracModel4.γ (cvec ⟨1, 0, 0⟩) * X) = 0 := fun X => by
      rw [← mul_assoc, s1, zero_mul]
    have s6 : ∀ X, DiracModel4.γ (cvec ⟨0, 1, 0⟩) * (DiracModel4.γ (cvec ⟨0, 1, 0⟩) * X) = 0 := fun X => by
      rw [← mul_assoc, s2, zero_mul]
    generalize DiracModel4.γ (cvec ⟨1, 0, 0⟩) = A at *
    generalize DiracModel4.γ (cvec ⟨0, 1, 0⟩) = N at *
    constructor <;>
    simp only [ofReal_zero, zero_smul, add_zero, zero_add, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, s1, s2, s3, s4, s5, s6,
      smul_zero, mul_zero] <;> module
  simp only [hardThree]
  rw [main.1, main.2, smul_mul_assoc, Matrix.trace_smul, tr, smul_eq_mul]
  constructor <;> ring

end Words

/-! ### Pieces of the chain -/

section Pieces

variable {nf : ℕ} {Γ : CutGraph nf}

/-- **[P4.h13.reg.c.p.b1]** The pieces [GE.E24z2] of a chain of five lines cut at `(1, 4)` or `(0, 3)`. -/
theorem pairPieceLines_outer (t : Term Γ) (H : HardSplit Γ) (η : ℝ) (pm : PhotonMode) (h0 h1 h2 h3 h4 : Fin Γ.g.nH)
    (ch : List (Fin Γ.g.nH × (ℂ × GEnd × GEnd))) :
    let V := fun ho => vertexLineD t pm ch (Γ.g.vtx ho) ++ ctVertexLineD t H pm ho
    let L := quarkLineD t H η
    pairPieceLines t H η pm [h0, h1, h2, h3, h4] [(1, 4)] ch =
      [fmul (V h4) (fmul (L h3) (fmul (V h3) (fmul (L h2) (fmul (V h2) fone)))),
       fmul (fmul (L h4) fone) (fmul gPlusLine (fmul (L h1) (fmul (V h1) (fmul (L h0) fone))))] ∧
    pairPieceLines t H η pm [h0, h1, h2, h3, h4] [(0, 3)] ch =
      [fmul (V h3) (fmul (L h2) (fmul (V h2) (fmul (L h1) (fmul (V h1) fone)))),
       fmul (fmul (L h4) (fmul (V h4) (fmul (L h3) fone))) (fmul gPlusLine (fmul (L h0) fone))] := by
  intro V L; exact ⟨rfl, rfl⟩

/-- **[P4.h13.reg.c.p.b2]** A quark–gluon vertex whose gluon end is a slashed vector. -/
theorem vertex_lin (t : Term Γ) (H : HardSplit Γ) (pm : PhotonMode) {ho hg r : Fin Γ.g.nH} {f : Fin nf} (c : ℂ)
    {e1 e2 : GEnd} {ts : List (FTerm (Fin 4 → ℂ))}
    (hk : Γ.g.kind (Γ.g.vtx ho) = .qqg f) (hf : findField Γ (Γ.g.vtx ho) .gluon 0 = some hg)
    (hr : (r == hg || Γ.g.pair r == hg) = true) (he : (if (r == hg) = true then e1 else e2) = .lin ts) :
    vertexLineD t pm [(r, (c, e1, e2))] (Γ.g.vtx ho) ++ ctVertexLineD t H pm ho =
      fsmul (Chain.sideConj (Γ.side (Γ.g.vtx ho)) (I * (4 * Real.pi : ℝ))) ts := by
  simp only [vertexLineD, ctVertexLineD, hk, Model.SM.lineRule, hf, List.find?_cons, hr, he, List.append_nil]
  rfl

/-- **[P4.h13.reg.c.p.b3]** The pre-integrand [GE.E26e] of a term with one gluon term of any form and one projected pair,
from its two pieces. As [P4.h11.c3.f.h32]. -/
theorem preIntegrandPPN_lin (t : Term Γ) (H : HardSplit Γ) (η : ℝ) (d : ℂ)
    {hs : List (Fin Γ.g.nH)} (vT : Fin Γ.g.nV) {cs : List (ℕ × ℕ)} {h0 hk r : Fin Γ.g.nH}
    (hcs : pairCuts hs t.pairProj = some cs) (hh : hs.head? = some h0) (hl : hs.getLast? = some hk)
    (hi : innerGluonReps (Γ := Γ) = [r]) (ht : tgtGluonReps (Γ := Γ) = []) {cg : ℂ} {e1 e2 : GEnd}
    (hg : gluonTermsD t.factorTerm H η r = [(cg, e1, e2)]) (hf : closedFermionLoops (Γ := Γ) = 0)
    {hard : PhotonMode → List (Chain.FTerm (Fin 4 → ℂ))} {rung : List (Chain.FTerm (Fin 4 → ℂ))}
    (hp : ∀ pm, pairPieceLines t.factorTerm H η pm hs cs [(r, (cg, e1, e2))] = [hard pm, rung])
    (h1 : ∀ pm, labelsPaired (hard pm) = true) (h2 : labelsPaired rung = true)
    {A : PhotonMode → Matrix (Fin 4) (Fin 4) ℂ} {B : Matrix (Fin 4) (Fin 4) ℂ}
    (hA : ∀ pm, flatMatD H d (hard pm) = A pm) (hB : flatMatD H d rung = B) :
    preIntegrandPPN t H η d hs vT =
      1 / ((Nat.factorial Γ.g.nV : ℂ) * (Nat.factorial Γ.g.nH : ℂ)) * (1 / (4 * Real.pi : ℂ)) *
        ∑ σ ∈ Finset.univ.filter (fun σ : Assign Γ => tgtSpinOnly σ),
          colorFactorD t.factorTerm σ * targetFactor t σ H.loops vT *
            (((-(photonSplit d t.factorTerm.kin.projectorP t.factorTerm.kin.q t.factorTerm.kin.Q t.factorTerm.kin.i).1) *
                Matrix.trace (A .metric * ((1 / 2 : ℂ) • D4.γ (cvec ⟨1, 0, 0⟩))) +
              (photonSplit d t.factorTerm.kin.projectorP t.factorTerm.kin.q t.factorTerm.kin.Q t.factorTerm.kin.i).2 *
                Matrix.trace (A .momenta * ((1 / 2 : ℂ) • D4.γ (cvec ⟨1, 0, 0⟩)))) * cg *
              B (spin4 (Γ.g.field (Γ.g.pair hk)) (σ (Γ.g.pair hk)).1) (spin4 (Γ.g.field h0) (σ h0).1)) := by
  have htr : ∀ M : Matrix (Fin 4) (Fin 4) ℂ, (∑ u : Fin 4, ∑ v : Fin 4, M u v *
      ((1 / 2 : ℂ) • D4.γ (cvec ⟨1, 0, 0⟩)) v u) =
        Matrix.trace (M * ((1 / 2 : ℂ) • D4.γ (cvec ⟨1, 0, 0⟩))) := fun M => rfl
  unfold preIntegrandPPN
  rw [hcs, hh, hl]
  dsimp only
  rw [hi, ht, hf, pow_zero, mul_one, List.map_cons, List.map_nil, hg]
  refine congrArg _ (Finset.sum_congr rfl fun σ _ => ?_)
  have hsec : (([[(cg, e1, e2)].map fun x => (r, x)] : List (List (Fin Γ.g.nH × _))).sections).map
      (fun ch => ch ++ [].map (tgtGluonEntry fun h => spin4 (Γ.g.field h) (σ h).1)) = [[(r, (cg, e1, e2))]] := by
    simp [List.sections]
  rw [hsec]
  simp only [List.all_cons, List.all_nil, Bool.and_true, hp, h1, h2, ↓reduceIte, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, List.sum_cons, List.sum_nil, pairNestAmpD, List.reverse_cons, List.reverse_nil,
    List.nil_append, hA, hB, htr]
  ring

/-- **[P4.h13.reg.c.p.b4]** The vertex substitution of a region term, applied. -/
theorem pairRegionTerm_vsub_apply (q : PairProj Γ) (A : Finset (Fin Γ.g.nV)) (t : Term Γ) (v : Fin Γ.g.nV) (L : FullLoop Γ)
    (i : Fin Γ.g.loops) : ((pairRegionTerm q A t).vsub v).apply L i =
      if v ∉ A ∧ i ∈ inflowLoops t.route A then LC.collinearProj ((t.vsub v).apply L i) else (t.vsub v).apply L i := by
  change ((if v ∈ A then t.vsub v else (hardSub t.route A).comp (t.vsub v)) : MomSub Γ).apply L i = _
  by_cases hA : v ∈ A
  · rw [ite_eq_left hA, ite_eq_right fun h => h.1 hA]
  · rw [ite_eq_right hA, MomSub.apply_comp, hardSub_apply]
    simp only [hA, not_false_eq_true, true_and]

end Pieces

/-! ### The nested term -/

section Real

variable {nf : ℕ} {f : Fin nf} {p : Fin 12 → Fin 12} {hp : ∀ h, p (p h) = h} {sx sy : Bool}

/-- **[P4.h13.reg.c.p.d4]** The nested term `T_{T} T_{T,x} Γ`, pair projection at `qa`, `qb`, UV entries free. -/
noncomputable abbrev realT01 (K : Kin nf) (R : MomentumRouting (realG f p hp sx sy))
    (l : List (UVSub (realG f p hp sx sy))) (qa qb : Fin 12) : Term (realG f p hp sx sy) :=
  pairRegionTerm (.quark (0 : Fin 12) (1 : Fin 12)) {(0 : Fin 5)}
    (pairRegionTerm (.quark qa qb) {(0 : Fin 5), 3} { Term.base K R with uvSub := l })

/-- **[P4.h13.reg.c.p.c1]** The half-edges at the target and at `x`. -/
theorem vtx_pair (e : Fin 12) : (realG f p hp sx sy).g.vtx e ∈ ({(0 : Fin 5), 3} : Finset (Fin 5)) ↔
    e = 0 ∨ e = 1 ∨ e = 6 ∨ e = 7 ∨ e = 8 := by
  fin_cases e <;> simp

/-- **[P4.h13.reg.c.p.d5]** A half-edge with both ends off the target and off `x`. -/
def OffX (p : Fin 12 → Fin 12) (e : Fin 12) : Prop :=
  ¬ (e = 0 ∨ e = 1 ∨ e = 6 ∨ e = 7 ∨ e = 8) ∧ ¬ (p e = 0 ∨ p e = 1 ∨ p e = 6 ∨ p e = 7 ∨ p e = 8)

namespace LoopRoute

variable {R : MomentumRouting (realG f p hp sx sy)} {hq hg : Fin 12} {k j : Fin (realG f p hp sx sy).g.loops}

/-- **[P4.h13.reg.c.p.c2]** Both loops enter the hard part of `{T, x}`; `c` is the target leg that does not end at `x`. -/
theorem inflow_pair (h : LoopRoute R hq hg k j) (hg8 : hg = 8 ∨ hg = 11) (p8 : p 8 = 11) {c : Fin 12} (hc : c = 0 ∨ c = 1)
    (hc' : ¬ (p c = 0 ∨ p c = 1 ∨ p c = 6 ∨ p c = 7 ∨ p c = 8)) (i : Fin (realG f p hp sx sy).g.loops) :
    i ∈ inflowLoops R {(0 : Fin 5), 3} := by
  rcases h.all i with rfl | rfl
  · refine Finset.mem_filter.2 ⟨Finset.mem_univ _, p c, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, ?_⟩, ?_⟩
    · exact fun hh => hc' ((vtx_pair _).1 hh)
    · change (realG f p hp sx sy).g.vtx (p (p c)) ∈ _
      rw [hp]; exact (vtx_pair _).2 (hc.imp id .inl)
    · have h1 : R.loopCoeff (p c) i = -R.loopCoeff c i := (flow_loop f R i).pair c
      have h2 := h.one i
      rw [h1]
      rcases hc with rfl | rfl <;> rcases h.pk with e | e <;> first | (rw [e]; decide) | (rw [h2, e]; decide)
  · refine Finset.mem_filter.2 ⟨Finset.mem_univ _, (11 : Fin 12), Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, ?_⟩, ?_⟩
    · exact fun hh => absurd ((vtx_pair _).1 hh) (by decide)
    · change (realG f p hp sx sy).g.vtx (p 11) ∈ _
      rw [show p 11 = 8 by rw [← p8, hp]]; exact (vtx_pair _).2 (by decide)
    · have h1 : R.loopCoeff (p 8) i = -R.loopCoeff (8 : Fin 12) i := (flow_loop f R i).pair 8
      rw [p8] at h1
      rcases hg8 with rfl | rfl
      · change R.loopCoeff (11 : Fin 12) i ≠ 0
        rw [h1]; rcases h.gj with e | e <;> rw [e] <;> decide
      · rcases h.gj with e | e
        · exact fun hh => by rw [hh] at e; exact absurd e (by decide)
        · exact fun hh => by rw [hh] at e; exact absurd e (by decide)

/-- **[P4.h13.reg.c.p.c3]** The momentum of a line with one end at `x`: loop `k` is projected. -/
theorem mom_x (h : LoopRoute R hq hg k j) (h0 : p 0 ≠ 0 ∧ p 0 ≠ 1) (K : Kin nf) (l : List (UVSub (realG f p hp sx sy)))
    (qa qb : Fin 12) {e : Fin 12} (he : (e ≠ 0 ∧ e ≠ 1) ∧ p e ≠ 0 ∧ p e ≠ 1) (hx : ¬ OffX p e)
    (L : FullLoop (realG f p hp sx sy)) :
    (realT01 K R l qa qb).propMom e L =
      ⟨R.loopCoeff e k * (L k).plus + R.loopCoeff e j * (L j).plus + R.qCoeff e * K.q.plus,
        R.loopCoeff e j * (L j).minus + R.qCoeff e * K.q.minus, (R.loopCoeff e j : ℝ) • (L j).perp⟩ := by
  refine Eq.trans ?_ (h.mom h0 K l he L)
  have hh : ((realT01 K R l qa qb).lsub e).apply L = ((realT0 K R l).lsub e).apply L := by
    funext i
    refine (pairRegionTerm_lsub_apply _ _ _ _ _ _).trans (Eq.trans ?_ (pairRegionTerm_lsub_apply _ _ _ _ _ _).symm)
    have h3 : ((pairRegionTerm (Γ := realG f p hp sx sy) (.quark qa qb) ({(0 : Fin 5), 3} : Finset (Fin 5)) { Term.base K R with uvSub := l }).lsub e).apply L i =
        (({ Term.base K R with uvSub := l } : Term (realG f p hp sx sy)).lsub e).apply L i := by
      refine (pairRegionTerm_lsub_apply _ _ _ _ _ _).trans (ite_eq_right fun hh => hx ⟨?_, ?_⟩)
      · exact fun h' => hh.1.1 ((vtx_pair _).2 h')
      · exact fun h' => hh.1.2 ((vtx_pair _).2 h')
    rw [h3]
    rfl
  exact congrArg (lineMomentum R K.q e) hh

/-- **[P4.h13.reg.c.p.c4]** The momentum of a line off `x`: both loops are projected. -/
theorem mom_off (h : LoopRoute R hq hg k j) (hg8 : hg = 8 ∨ hg = 11) (p8 : p 8 = 11) {c : Fin 12} (hc : c = 0 ∨ c = 1)
    (hc' : ¬ (p c = 0 ∨ p c = 1 ∨ p c = 6 ∨ p c = 7 ∨ p c = 8)) (K : Kin nf) (l : List (UVSub (realG f p hp sx sy)))
    (qa qb : Fin 12) {e : Fin 12} (he : OffX p e) (L : FullLoop (realG f p hp sx sy)) :
    (realT01 K R l qa qb).propMom e L =
      ⟨R.loopCoeff e k * (L k).plus + R.loopCoeff e j * (L j).plus + R.qCoeff e * K.q.plus, R.qCoeff e * K.q.minus, 0⟩ := by
  have hh : ∀ i, ((realT01 K R l qa qb).lsub e).apply L i = ⟨(L i).plus, 0, 0⟩ := by
    intro i
    have h3 : ((pairRegionTerm (Γ := realG f p hp sx sy) (.quark qa qb) ({(0 : Fin 5), 3} : Finset (Fin 5)) { Term.base K R with uvSub := l }).lsub e).apply L i =
        ⟨(L i).plus, 0, 0⟩ := by
      refine (pairRegionTerm_lsub_apply _ _ _ _ _ _).trans ((ite_eq_left ⟨⟨fun h' => he.1 ((vtx_pair _).1 h'),
        fun h' => he.2 ((vtx_pair _).1 h')⟩, h.inflow_pair hg8 p8 hc hc' i⟩).trans ?_)
      simp only [Term.base, MomSub.id_apply, LC.collinearProj]
    refine (pairRegionTerm_lsub_apply _ _ _ _ _ _).trans ?_
    rw [h3]
    split_ifs <;> rfl
  rw [Term.propMom]
  change lineMomentum R K.q e (((realT01 K R l qa qb).lsub e).apply L) = _
  rw [lineMomentum_two _ _ _ h.ne h.all, hh, hh, Kin.q_perp]
  simp

set_option maxHeartbeats 1600000 in
/-- **[P4.h13.reg.c.p.c5]** The gluon momentum seen by the hard vertex `y`: its plus component. -/
theorem vertexMom_y (h : LoopRoute R hq hg k j) (hg8 : hg = 8 ∨ hg = 11) (p8 : p 8 = 11) {c : Fin 12} (hc : c = 0 ∨ c = 1)
    (hc' : ¬ (p c = 0 ∨ p c = 1 ∨ p c = 6 ∨ p c = 7 ∨ p c = 8)) (hq0 : R.qCoeff hg = 0) (K : Kin nf)
    (l : List (UVSub (realG f p hp sx sy))) (qa qb : Fin 12) (L : FullLoop (realG f p hp sx sy)) :
    (realT01 K R l qa qb).vertexMom (11 : Fin 12) L = ⟨R.loopCoeff (11 : Fin 12) j * (L j).plus, 0, 0⟩ := by
  have hh : ∀ i, ((realT01 K R l qa qb).vsub (4 : Fin 5)).apply L i = ⟨(L i).plus, 0, 0⟩ := by
    intro i
    have h3 : ((pairRegionTerm (Γ := realG f p hp sx sy) (.quark qa qb) ({(0 : Fin 5), 3} : Finset (Fin 5))
        { Term.base K R with uvSub := l }).vsub (4 : Fin 5)).apply L i = ⟨(L i).plus, 0, 0⟩ := by
      refine (pairRegionTerm_vsub_apply _ _ _ _ _ _).trans ((ite_eq_left ⟨(by decide : (4 : Fin 5) ∉ ({(0 : Fin 5), 3} : Finset (Fin 5))),
        h.inflow_pair hg8 p8 hc hc' i⟩).trans ?_)
      simp only [Term.base, MomSub.id_apply, LC.collinearProj]
    refine (pairRegionTerm_vsub_apply _ _ _ _ _ _).trans ?_
    rw [h3]
    split_ifs <;> rfl
  have hk8 : ∀ i, R.loopCoeff (11 : Fin 12) i = -R.loopCoeff (8 : Fin 12) i := fun i => by
    have h1 : R.loopCoeff (p 8) i = -R.loopCoeff (8 : Fin 12) i := (flow_loop f R i).pair 8
    rwa [p8] at h1
  have hq8 : R.qCoeff (11 : Fin 12) = -R.qCoeff (8 : Fin 12) := by
    have h1 : R.qCoeff (p 8) = -R.qCoeff (8 : Fin 12) := (flow_q f R).pair 8
    rwa [p8] at h1
  have e1 : R.loopCoeff (11 : Fin 12) k = 0 := by
    rcases hg8 with rfl | rfl
    · rw [hk8, h.gk, neg_zero]
    · exact h.gk
  have e2 : R.qCoeff (11 : Fin 12) = 0 := by
    rcases hg8 with rfl | rfl
    · rw [hq8, hq0, neg_zero]
    · exact hq0
  change lineMomentum R K.q (11 : Fin 12) (((realT01 K R l qa qb).vsub (4 : Fin 5)).apply L) = _
  rw [lineMomentum_two _ _ _ h.ne h.all, hh, hh, e1, e2, Kin.q_perp]
  simp

/-- **[P4.h13.reg.c.p.c6]** The target legs of the nested term see the full loop momenta. -/
theorem leg_nest (h : LoopRoute R hq hg k j) (K : Kin nf) (l : List (UVSub (realG f p hp sx sy))) (qa qb : Fin 12)
    (L : FullLoop (realG f p hp sx sy)) :
    (realT01 K R l qa qb).vertexMom (0 : Fin 12) L = ⟨R.loopCoeff (0 : Fin 12) k * (L k).plus,
        R.loopCoeff (0 : Fin 12) k * (L k).minus, (R.loopCoeff (0 : Fin 12) k : ℝ) • (L k).perp⟩ ∧
      (realT01 K R l qa qb).vertexMom (1 : Fin 12) L = lcNeg ⟨R.loopCoeff (0 : Fin 12) k * (L k).plus,
        R.loopCoeff (0 : Fin 12) k * (L k).minus, (R.loopCoeff (0 : Fin 12) k : ℝ) • (L k).perp⟩ := by
  have hv : (realT01 K R l qa qb).vsub (0 : Fin 5) = (realT0 K R l).vsub (0 : Fin 5) := by
    simp (config := {decide := true}) [pairRegionTerm, addPair, kGluonsExcept, onShellHard, momProj, Term.base]
  obtain ⟨g0, g1⟩ := h.leg K l L
  exact ⟨(congrArg (fun σ : MomSub (realG f p hp sx sy) => lineMomentum R K.q (0 : Fin 12) (σ.apply L)) hv).trans g0,
    (congrArg (fun σ : MomSub (realG f p hp sx sy) => lineMomentum R K.q (1 : Fin 12) (σ.apply L)) hv).trans g1⟩

set_option maxHeartbeats 1600000 in
/-- **[P4.h13.reg.c.p.c7] The two-cut data of the nested term**, for a hard cut line that carries `k̂ + q̂ − l`. -/
theorem twoCutNest (h : LoopRoute R hq hg k j) (h0 : p 0 ≠ 0 ∧ p 0 ≠ 1) (hg8 : hg = 8 ∨ hg = 11) (p8 : p 8 = 11)
    {c : Fin 12} (hc0 : c = 0 ∨ c = 1) (hc' : ¬ (p c = 0 ∨ p c = 1 ∨ p c = 6 ∨ p c = 7 ∨ p c = 8))
    (hq0 : R.qCoeff hg = 0) (K : Kin nf) (l : List (UVSub (realG f p hp sx sy))) (qa qb : Fin 12)
    (hc : cutReps (Γ := realG f p hp sx sy) = [hq, hg] ∨ cutReps (Γ := realG f p hp sx sy) = [hg, hq]) (hq8 : hq ≠ hg)
    (he : (hq ≠ 0 ∧ hq ≠ 1) ∧ p hq ≠ 0 ∧ p hq ≠ 1) (ho : OffX p hq) (hgx : ¬ OffX p hg)
    (h8 : (hg ≠ 0 ∧ hg ≠ 1) ∧ p hg ≠ 0 ∧ p hg ≠ 1)
    (qk : R.loopCoeff hq k = R.loopCoeff (0 : Fin 12) k) (qj : R.loopCoeff hq j = -R.loopCoeff hg j)
    (qq : R.qCoeff hq = 1 - R.qCoeff hg) :
    TwoCutNest (realT01 K R l qa qb) k j hq hg (R.loopCoeff (0 : Fin 12) k) (-R.loopCoeff hg j) (R.loopCoeff hg j) := by
  have T := h.twoCutReal h0 K l hc hq8 he h8 qk qj qq
  have hm := fun (K : Kin nf) L => h.mom_off hg8 p8 hc0 hc' K l qa qb ho L
  have hm8 := fun (K : Kin nf) L => h.mom_x h0 K l qa qb h8 hgx L
  rw [qk, qj, qq, hq0] at hm
  rw [h.gk, hq0] at hm8
  refine
    { ne := h.ne, all := h.all, nqg := hq8, solve := T.solve, len := T.len, det := T.det, ha := h.pk, hs := h.gj, qk := qk
      gk := h.gk, gj := rfl, gq := hq0, reps := T.reps, hard := T.hard, pq := ?_, pg := ?_, lg := ?_, lq := ?_, mom := ?_ }
  · unfold plusCoeff
    dsimp only
    rw [hm, hm]
    simp [h.ne.symm]
  · unfold plusCoeff
    dsimp only
    rw [hm8, hm8]
    simp [h.ne.symm]
  · intro i
    have hm9 := fun L => h.mom_x h0 (cutTerm (realT01 K R l qa qb) i).kin l qa qb h8 hgx L
    change ltCoeff (realT01 (cutTerm (realT01 K R l qa qb) i).kin R l qa qb) _ _ = _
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
    rw [show (realT01 K R l qa qb).factorTerm.kin = factorKin K from rfl]
    congr 1 <;> push_cast <;> ring

end LoopRoute

end Real

end DISFact.RegionReal
