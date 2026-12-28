import DISFact.Assembly.OrderTwoAntiLadderSum
import DISFact.Assembly.HardKernelRealNestedClass

/-!
# [P4.h13.anti.o] The reversed interference and struck-line graphs: general part

For the graphs `realG` [P4.h13.g] with any pairing: the lines, the target sum and the pre-integrands of `T_{T} Γ` and of a nested term
on the reversed graph, and the trace of a hard line read backwards.
-/

namespace DISFact.RegionReal

open Complex Chain MeasureTheory Filter Topology _root_.DISFact.GE _root_.DISFact.PartonicEval _root_.DISFact.CtGraphs
  _root_.DISFact.OrderTwo _root_.DISFact.HardKernelReal

variable {nf : ℕ}

/-! ### Lines and traces -/

section Lines

variable {Γ : CutGraph nf}

/-- **[P4.h13.anti.o.a1]** An uncut quark line of the reversed graph: the same propagator, the opposite momentum. -/
theorem rline_prop {T : TargetSubgraph nf} (t : Term Γ) (hT : t.kin.T = cjTarget T) (hins : ∀ h, t.ins h = 1)
    (hs : ∀ e, t.lsub (Γ.g.pair e) = t.lsub e) (H : HardSplit Γ) (η : ℝ) (e : Fin Γ.g.nH)
    (hk : (Γ.g.kind (Γ.g.vtx (Γ.g.pair e)) == .target || Γ.g.kind (Γ.g.vtx (Γ.g.pair (Γ.g.pair e))) == .target) = false)
    (hc : Canon.isCut Γ (Γ.g.pair e) = false) (hside : Γ.side (Γ.g.vtx (Γ.g.pair e)) = Γ.side (Γ.g.vtx e)) :
    quarkLineD (revTerm T t).factorTerm (revSplit H) η (Γ.g.pair e) =
      [(propFac t.factorTerm H η e, [.vec (cvec (lcNeg (t.factorTerm.propMom e H.loops)))]),
        (propFac t.factorTerm H η e * -ltCoeff t.factorTerm H.dir e, [.lT])] := by
  obtain ⟨m, l, q, -, -, -⟩ := factor_rev hT
  refine (line_prop (revTerm T t).factorTerm hins (fun _ => rfl) (revSplit H) η (ho := Γ.g.pair e) hk hc).trans ?_
  have e1 : propFac (revTerm T t).factorTerm (revSplit H) η (Γ.g.pair e) = propFac t.factorTerm H η e := by
    unfold propFac
    rw [show sqD (revTerm T t).factorTerm (revSplit H) (Γ.g.pair e) = sqD t.factorTerm H e from
      (q H _).trans (sqD_pair t.factorTerm H e (hs e)), show Γ.rev.side (Γ.rev.g.vtx (Γ.g.pair e)) = Γ.side (Γ.g.vtx e) from hside]
  rw [e1, show (revTerm T t).factorTerm.propMom (Γ.g.pair e) (revSplit H).loops = _ from
    (m _ H.loops).trans (propMom_pair_term t.factorTerm e (hs e) H.loops),
    show ltCoeff (revTerm T t).factorTerm (revSplit H).dir (Γ.g.pair e) = _ from (l H.dir _).trans (ltCoeff_pair_neg t.factorTerm e (hs e) H.dir)]

/-- **[P4.h13.anti.o.a2]** A cut quark line of the reversed graph, read at its right end: the same momentum. -/
theorem rline_cut {T : TargetSubgraph nf} (t : Term Γ) (hT : t.kin.T = cjTarget T) (hins : ∀ h, t.ins h = 1) (H : HardSplit Γ) (η : ℝ)
    (e : Fin Γ.g.nH)
    (hk : (Γ.g.kind (Γ.g.vtx (Γ.g.pair e)) == .target || Γ.g.kind (Γ.g.vtx (Γ.g.pair (Γ.g.pair e))) == .target) = false)
    (hc : Canon.isCut Γ (Γ.g.pair e) = true) (hside : Γ.side (Γ.g.vtx (Γ.g.pair e)) = false) :
    quarkLineD (revTerm T t).factorTerm (revSplit H) η (Γ.g.pair e) =
      [(1, [.vec (cvec (t.factorTerm.propMom e H.loops))]), (1 * ltCoeff t.factorTerm H.dir e, [.lT])] := by
  obtain ⟨m, l, -⟩ := factor_rev hT
  refine (line_cut_right (revTerm T t).factorTerm hins (fun _ => rfl) (revSplit H) η (ho := Γ.g.pair e) hk hc hside).trans ?_
  have hp : Γ.rev.g.pair (Γ.g.pair e) = e := Γ.g.pair_invol e
  rw [hp, show (revTerm T t).factorTerm.propMom e (revSplit H).loops = _ from m _ H.loops,
    show ltCoeff (revTerm T t).factorTerm (revSplit H).dir e = _ from l H.dir _]

/-- **[P4.h13.anti.o.a3]** Charge conjugation does not change the trace with `γ/2`. -/
theorem trace_cj_half (M : Matrix (Fin 4) (Fin 4) ℂ) (v : Fin 4 → ℂ) :
    Matrix.trace (cjM M * ((1 / 2 : ℂ) • DiracModel4.γ v)) = Matrix.trace (M * ((1 / 2 : ℂ) • DiracModel4.γ v)) := by
  rw [mul_smul_comm, mul_smul_comm, Matrix.trace_smul, Matrix.trace_smul, trace_cjM_mul_slash]

/-- **[P4.h13.anti.o.a4] The trace of a hard line read backwards.** The two outer lines carry the opposite momenta, the cut line in the
middle the same one; `M`, `M'` are the matrices of the words of the two lines. -/
theorem trace_hard_rev (t : Term Γ) (u : Term Γ.rev) (H : HardSplit Γ) (hx : H.extra = true) (η : ℝ) (d : ℂ) (pm : PhotonMode)
    (r : Fin Γ.g.nH) (c : ℂ) {h0 h1 h2 h3 h4 k0 k1 k2 k3 k4 : Fin Γ.g.nH} {l1 l2 l3 s1 s2 s3 v1 v2 v3 v4 : ℂ}
    {p1 p2 p3 p1' p3' : Fin 4 → ℂ} {b1 b2 b3 b4 : Atom (Fin 4 → ℂ)}
    (L1 : quarkLineD t H η h1 = [(l1, [.vec p1]), (l1 * s1, [.lT])])
    (L2 : quarkLineD t H η h2 = [(l2, [.vec p2]), (l2 * s2, [.lT])])
    (L3 : quarkLineD t H η h3 = [(l3, [.vec p3]), (l3 * s3, [.lT])])
    (V1 : vertexLineD t pm [(r, (c, .label, .label))] (Γ.g.vtx h1) ++ ctVertexLineD t H pm h1 = [(v1, [b1])])
    (V2 : vertexLineD t pm [(r, (c, .label, .label))] (Γ.g.vtx h2) ++ ctVertexLineD t H pm h2 = [(v2, [b2])])
    (V3 : vertexLineD t pm [(r, (c, .label, .label))] (Γ.g.vtx h3) ++ ctVertexLineD t H pm h3 = [(v3, [b3])])
    (V4 : vertexLineD t pm [(r, (c, .label, .label))] (Γ.g.vtx h4) ++ ctVertexLineD t H pm h4 = [(v4, [b4])])
    (K1 : quarkLineD u (revSplit H) η k1 = [(l3, [.vec p3']), (l3 * -s3, [.lT])])
    (K2 : quarkLineD u (revSplit H) η k2 = [(l2, [.vec p2]), (l2 * s2, [.lT])])
    (K3 : quarkLineD u (revSplit H) η k3 = [(l1, [.vec p1']), (l1 * -s1, [.lT])])
    (W1 : vertexLineD u pm [(r, (c, .label, .label))] (Γ.rev.g.vtx k1) ++ ctVertexLineD u (revSplit H) pm k1 = [(v4, [b4])])
    (W2 : vertexLineD u pm [(r, (c, .label, .label))] (Γ.rev.g.vtx k2) ++ ctVertexLineD u (revSplit H) pm k2 = [(v3, [b3])])
    (W3 : vertexLineD u pm [(r, (c, .label, .label))] (Γ.rev.g.vtx k3) ++ ctVertexLineD u (revSplit H) pm k3 = [(v2, [b2])])
    (W4 : vertexLineD u pm [(r, (c, .label, .label))] (Γ.rev.g.vtx k4) ++ ctVertexLineD u (revSplit H) pm k4 = [(v1, [b1])])
    (M M' : Bool → Bool → Bool → Matrix (Fin 4) (Fin 4) ℂ)
    (hM : ∀ i j k a, a ≠ 0 → (i = true → s3 ≠ 0) → (j = true → s2 ≠ 0) → (k = true → s1 ≠ 0) →
      rawMat H d [(a, [b4, lineAtom p3 i, b3, lineAtom p2 j, b2, lineAtom p1 k, b1])] = some (a • M i j k))
    (hM' : ∀ i j k a, a ≠ 0 → (i = true → s1 ≠ 0) → (j = true → s2 ≠ 0) → (k = true → s3 ≠ 0) →
      rawMat (revSplit H) d [(a, [b1, lineAtom p1' i, b2, lineAtom p2 j, b3, lineAtom p3' k, b4])] = some (a • M' i j k))
    {g : Matrix (Fin 4) (Fin 4) ℂ}
    (rel : ∀ i j k, Matrix.trace (M' k j i * g) = (if xor i k then (-1 : ℂ) else 1) * Matrix.trace (M i j k * g)) :
    Matrix.trace (flatMatD (revSplit H) d (pairHardLineD u (revSplit H) η pm [k0, k1, k2, k3, k4] [(r, (c, .label, .label))]) * g) =
      Matrix.trace (flatMatD H d (pairHardLineD t H η pm [h0, h1, h2, h3, h4] [(r, (c, .label, .label))]) * g) := by
  have e1 := chain5_mat t H hx η d pm r c (h0 := h0) L1 L2 L3 V1 V2 V3 V4 M hM
  have e2 := chain5_mat u (revSplit H) hx η d pm r c (h0 := k0) K1 K2 K3 W1 W2 W3 W4 M' fun i j k a ha hi hj hk =>
    hM' i j k a ha (fun h => neg_ne_zero.1 (hi h)) hj fun h => neg_ne_zero.1 (hk h)
  rw [e1, e2]
  simp only [smul_mul_assoc, add_mul, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]
  rw [rel false false false, rel true false false, rel false true false, rel true true false, rel false false true, rel true false true,
    rel false true true, rel true true true]
  simp only [Bool.xor_false, Bool.not_true, Bool.not_false, Bool.xor_true, ite_true, ite_false,
    Bool.false_eq_true]
  ring

/-- **[P4.h13.anti.o.a5]** The crossed and the nested matrix with the opposite outer momenta, read backwards. -/
theorem word_rev (d : ℂ) (a b e : LC) (v : Fin 4 → ℂ) :
    Matrix.trace (crossMat d 0 (cvec (lcNeg a)) (cvec b) (cvec (lcNeg e)) * ((1 / 2 : ℂ) • DiracModel4.γ v)) =
      Matrix.trace (crossMat d 0 (cvec e) (cvec b) (cvec a) * ((1 / 2 : ℂ) • DiracModel4.γ v)) ∧
    Matrix.trace (nestMat d (cvec (lcNeg a)) (cvec b) (cvec (lcNeg e)) * ((1 / 2 : ℂ) • DiracModel4.γ v)) =
      Matrix.trace (nestMat d (cvec e) (cvec b) (cvec a) * ((1 / 2 : ℂ) • DiracModel4.γ v)) := by
  constructor
  · rw [← trace_cj_half (crossMat d 0 (cvec e) (cvec b) (cvec a)), _root_.DISFact.HardKernelAnti.cjM_crossMat_zero, cvec_lcNeg_eq,
      cvec_lcNeg_eq]
    simp [crossMat, map_neg]
  · rw [← trace_cj_half (nestMat d (cvec e) (cvec b) (cvec a)), _root_.DISFact.HardKernelAnti.cjM_nestMat, cvec_lcNeg_eq, cvec_lcNeg_eq]
    simp [nestMat, map_neg]

/-- **[P4.h13.anti.o.a6]** The words of the momenta photon mode have trace `0` with `γ⁻/2`: `P̸` stands at one end. -/
theorem words_momenta (H : HardSplit Γ) {d : ℂ} (hd : d ≠ 4) (P : ℝ) (a b c : Fin 4 → ℂ) :
    let P' := cvec ⟨P, 0, 0⟩
    let g : Matrix (Fin 4) (Fin 4) ℂ := (1 / 2 : ℂ) • DiracModel4.γ (cvec ⟨1, 0, 0⟩)
    (∃ M, (∀ k, rawMat H d [(k, [.vec P', .vec a, .idx 8, .vec b, .idx 8, .vec c, .vec P'])] = some (k • M)) ∧ Matrix.trace (M * g) = 0) ∧
    (∃ M, (∀ k, rawMat H d [(k, [.vec P', .vec a, .idx 8, .vec b, .vec P', .vec c, .idx 8])] = some (k • M)) ∧ Matrix.trace (M * g) = 0) ∧
    (∃ M, (∀ k, rawMat H d [(k, [.vec P', .vec a, .idx 8, .lT, .vec P', .lT, .idx 8])] = some (k • M)) ∧ Matrix.trace (M * g) = 0) ∧
    (∃ M, (∀ k, rawMat H d [(k, [.idx 8, .vec a, .vec P', .vec b, .idx 8, .vec c, .vec P'])] = some (k • M)) ∧ Matrix.trace (M * g) = 0) ∧
    (∃ M, (∀ k, rawMat H d [(k, [.idx 8, .lT, .vec P', .lT, .idx 8, .vec a, .vec P'])] = some (k • M)) ∧ Matrix.trace (M * g) = 0) :=
  ⟨⟨_, fun k => (rawMat_momenta H (k := k) hd _ a b c).1, trace_left_P P _⟩,
    ⟨_, fun k => (rawMat_momenta H (k := k) hd _ a b c).2.1, trace_left_P P _⟩,
    ⟨_, fun k => (rawMat_momenta H (k := k) hd _ a b c).2.2.1, trace_left_P P _⟩,
    ⟨_, fun k => (rawMat_momenta H (k := k) hd _ a b c).2.2.2.1, trace_right_P P _⟩,
    ⟨_, fun k => (rawMat_momenta H (k := k) hd _ a b c).2.2.2.2, trace_right_P P _⟩⟩

/-- **[P4.h13.anti.o.a7]** The hard piece of a nested term read backwards, with the opposite momentum on one of its two lines. -/
theorem trace_hardThree_rev (t : Term Γ) (u : Term Γ.rev) {P : ℝ} (hP : t.kin.projectorP = ⟨P, 0, 0⟩) (hu : u.kin.projectorP = ⟨P, 0, 0⟩)
    (d : ℂ) (a b e : Fin 4 → ℂ) (pm : PhotonMode) :
    let g : Matrix (Fin 4) (Fin 4) ℂ := (1 / 2 : ℂ) • DiracModel4.γ (cvec ⟨1, 0, 0⟩)
    Matrix.trace (hardThree u d e b (-a) pm * g) = -Matrix.trace (hardThree t d a b e pm * g) ∧
      Matrix.trace (hardThree u d (-e) b a pm * g) = -Matrix.trace (hardThree t d a b e pm * g) := by
  intro g
  cases pm
  · have hsw : ∀ x y z : Fin 4 → ℂ, threeMat d x y z = _root_.DISFact.HardKernelAnti.sw d [x, y, z] := by
      intro x y z
      have h3 := _root_.DISFact.HardKernelAnti.sw_snoc d [x, y] z
      have h2 := _root_.DISFact.HardKernelAnti.sw_snoc d [x] y
      have h1 := _root_.DISFact.HardKernelAnti.sw_snoc d [] x
      simp only [List.nil_append, List.cons_append] at h1 h2 h3
      rw [h3, h2, h1]
      simp only [threeMat, _root_.DISFact.HardKernelAnti.sl, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
        _root_.DISFact.HardKernelAnti.sw_nil, mul_one, smul_mul_assoc, one_mul, sub_mul, mul_assoc]
      module
    have hc : cjM (threeMat d a b e) = threeMat d e b a := by
      rw [hsw, _root_.DISFact.HardKernelAnti.cjM_sw, hsw]
      simp [show (-1 : ℂ) ^ 4 = 1 by norm_num]
    have n1 : threeMat d e b (-a) = -threeMat d e b a := by simp only [threeMat, map_neg, neg_mul, mul_neg]; module
    have n2 : threeMat d (-e) b a = -threeMat d e b a := by simp only [threeMat, map_neg, neg_mul, mul_neg]; module
    change Matrix.trace (threeMat d e b (-a) * g) = -Matrix.trace (threeMat d a b e * g) ∧
      Matrix.trace (threeMat d (-e) b a * g) = -Matrix.trace (threeMat d a b e * g)
    rw [n1, n2, neg_mul, Matrix.trace_neg, ← hc, trace_cj_half]
    exact ⟨rfl, rfl⟩
  · have z : ∀ {Δ : CutGraph nf} (w : Term Δ), w.kin.projectorP = ⟨P, 0, 0⟩ → ∀ x y z, Matrix.trace (hardThree w d x y z .momenta * g) = 0 := by
      intro Δ w hw x y z
      simp only [hardThree, hw]
      exact trace_left_P P _
    rw [z u hu, z u hu, z t hP, neg_zero]
    exact ⟨rfl, rfl⟩

/-- **[P4.h13.anti.o.a8]** A combination of the two photon modes. -/
theorem trace_modes {A B A' B' g : Matrix (Fin 4) (Fin 4) ℂ} (h1 : Matrix.trace (A' * g) = Matrix.trace (A * g))
    (h2 : Matrix.trace (B' * g) = Matrix.trace (B * g)) (x y : ℂ) :
    Matrix.trace ((x • A' + y • B') * g) = Matrix.trace ((x • A + y • B) * g) := by
  simp only [add_mul, smul_mul_assoc, Matrix.trace_add, Matrix.trace_smul, h1, h2]

end Lines

/-! ### The target sum and the pre-integrands -/

section Pre

variable {f : Fin nf} {p : Fin 12 → Fin 12} {hp : ∀ h, p (p h) = h} {sx sy : Bool}

/-- **[P4.h13.anti.o.b1] The target sum of the reversed graph:** `C_F` and the tree density of the conjugate target. As
[P4.h13.anti.l.c3]. -/
theorem sum_target_real_rev (hK : QuarkLineKinds (realG f p hp sx sy))
    (hs0 : (realG f p hp sx sy).side ((realG f p hp sx sy).g.vtx (p 0)) = true)
    (hs1 : (realG f p hp sx sy).side ((realG f p hp sx sy).g.vtx (p 1)) = false)
    (t₀ : Term (realG f p hp sx sy)) (hcol : ∀ F : Fin 4 → Fin 4 → Fin 3 → Fin 3 → ℂ,
      ∑ σ ∈ Finset.univ.filter (fun σ : Assign (realG f p hp sx sy) => tgtSpinOnly σ),
        colorFactorD t₀ σ * F (spin4 (.quark f) (σ (0 : Fin 12)).1) (spin4 (.antiquark f) (σ (1 : Fin 12)).1)
          (col3 (.quark f) (σ (0 : Fin 12)).2) (col3 (.antiquark f) (σ (1 : Fin 12)).2) = 4 / 3 * ∑ s, ∑ r, ∑ i, F s r i i)
    (t t' : Term (realG f p hp sx sy).rev) (hb : t.blobMap = none) (L : FullLoop (realG f p hp sx sy).rev)
    {m : LC} (m0 : t.vertexMom (0 : Fin 12) L = m) (m1 : t.vertexMom (1 : Fin 12) L = lcNeg m) (c : ℂ) :
    ∑ σ ∈ Finset.univ.filter (fun σ : Assign (realG f p hp sx sy).rev => tgtSpinOnly σ),
      colorFactorD t' σ * targetFactor t σ L (0 : Fin 5) *
        (c * ((1 / 2 : ℂ) • D4.γ (cvec ⟨0, 1, 0⟩)) (spin4 (.antiquark f) (σ (0 : Fin 12)).1)
          (spin4 (.quark f) (σ (1 : Fin 12)).1)) = c * (4 / 3 * (cjTarget t.kin.T).treeQuarkDensity f m) := by
  have he : targetFactorEdges t (0 : Fin 5) = [(0 : Fin 12), (1 : Fin 12)] := by
    have hl : hList (realG f p hp sx sy).rev (0 : Fin 5) = [(0 : Fin 12), (1 : Fin 12)] := by
      simp (config := {decide := true}) [hList, List.finRange_succ]
    have a0 : (realG f p hp sx sy).rev.side ((realG f p hp sx sy).rev.g.vtx ((realG f p hp sx sy).rev.g.pair (0 : Fin 12))) =
        true := hs0
    have a1 : (realG f p hp sx sy).rev.side ((realG f p hp sx sy).rev.g.vtx ((realG f p hp sx sy).rev.g.pair (1 : Fin 12))) =
        false := hs1
    unfold targetFactorEdges
    rw [hl]
    simp at a0 a1
    simp [a0, a1]
  have hcr : ∀ F : Fin 4 → Fin 4 → Fin 3 → Fin 3 → ℂ,
      ∑ σ ∈ Finset.univ.filter (fun σ : Assign (realG f p hp sx sy).rev => tgtSpinOnly σ),
        colorFactorD t' σ * F (spin4 (.antiquark f) (σ (0 : Fin 12)).1) (spin4 (.quark f) (σ (1 : Fin 12)).1)
          (col3 (.antiquark f) (σ (0 : Fin 12)).2) (col3 (.quark f) (σ (1 : Fin 12)).2) = 4 / 3 * ∑ s, ∑ r, ∑ i, F s r i i := by
    intro F
    refine Eq.trans ?_ (hcol F)
    refine (Finset.sum_equiv (revAssign (realG f p hp sx sy)) (fun σ => ?_) fun σ _ => ?_).symm
    · have ht : tgtSpinOnly (revAssign (realG f p hp sx sy) σ) ↔ tgtSpinOnly σ :=
        forall_congr' fun h => imp_congr Iff.rfl (Eq.congr_left (dualIdx_labels _ (σ h)).1)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ht.symm
    · rw [colorFactorD_rev hK t₀ t' σ]
      rfl
  have h1 := hcr fun s r i i' => t.kin.T.amp [(.antiquark f, true), (.quark f, false)] ![m, m]
    (Fin.cons s (Fin.cons r finZeroElim)) (Fin.cons i (Fin.cons i' finZeroElim)) *
      (c * ((1 / 2 : ℂ) • D4.γ (cvec ⟨0, 1, 0⟩)) s r)
  have h2 := (sum_handbagAmp_gammaPlus t.kin f m).2
  have h3 : flowDensity false t.kin.T f m = (cjTarget t.kin.T).treeQuarkDensity f m := (congrFun (treeQuarkDensity_cj t.kin.T f) m).symm
  rw [h3] at h2
  have htf : ∀ σ : Assign (realG f p hp sx sy).rev, targetFactor t σ L (0 : Fin 5) =
      t.kin.T.amp [(.antiquark f, true), (.quark f, false)] ![m, m]
        (Fin.cons (spin4 (.antiquark f) (σ (0 : Fin 12)).1) (Fin.cons (spin4 (.quark f) (σ (1 : Fin 12)).1) finZeroElim))
        (Fin.cons (col3 (.antiquark f) (σ (0 : Fin 12)).2) (Fin.cons (col3 (.quark f) (σ (1 : Fin 12)).2) finZeroElim)) := by
    intro σ
    have e1 : lcNeg (t.vertexMom (1 : Fin 12) L) = m := (congrArg lcNeg m1).trans (lcNeg_lcNeg_eq _)
    have aux : ∀ b0 b1 : Bool, b0 = true → b1 = false → t.kin.T.amp [(.antiquark f, b0), (.quark f, b1)] ![m, m]
        (Fin.cons (spin4 (.antiquark f) (σ (0 : Fin 12)).1) (Fin.cons (spin4 (.quark f) (σ (1 : Fin 12)).1) finZeroElim))
        (Fin.cons (col3 (.antiquark f) (σ (0 : Fin 12)).2) (Fin.cons (col3 (.quark f) (σ (1 : Fin 12)).2) finZeroElim)) =
        t.kin.T.amp [(.antiquark f, true), (.quark f, false)] ![m, m]
        (Fin.cons (spin4 (.antiquark f) (σ (0 : Fin 12)).1) (Fin.cons (spin4 (.quark f) (σ (1 : Fin 12)).1) finZeroElim))
        (Fin.cons (col3 (.antiquark f) (σ (0 : Fin 12)).2) (Fin.cons (col3 (.quark f) (σ (1 : Fin 12)).2) finZeroElim)) := by
      rintro _ _ rfl rfl; rfl
    refine Eq.trans ?_ (aux _ _ hs0 hs1)
    rw [targetFactor_eq_on_of_edges he (by simp)]
    unfold targetFactorOn
    simp only [hb, reduceCtorEq, ite_false]
    refine congr (congr (congrArg _ ?_) ?_) ?_
    · funext x
      match x with
      | ⟨0, _⟩ => exact (ite_eq_left hs0).trans m0
      | ⟨1, _⟩ => exact (ite_eq_right fun h => Bool.false_ne_true (hs1.symm.trans h)).trans e1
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
  · have h4 : ∑ x : Fin 3 × Fin 4 × Fin 4, antiHandbagAmp t.kin f m m x *
        ((1 / 2 : ℂ) • D4.γ (cvec ⟨0, 1, 0⟩)) x.2.1 x.2.2 = ∑ s, ∑ r, ∑ i, antiHandbagAmp t.kin f m m (i, s, r) *
          ((1 / 2 : ℂ) • D4.γ (cvec ⟨0, 1, 0⟩)) s r := by
      simp only [Fintype.sum_prod_type]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun s _ => Finset.sum_comm
    rw [← h2, h4, mul_left_comm]
    refine congrArg _ ?_
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun i _ => ?_
    exact mul_left_comm _ _ _

/-- **[P4.h13.anti.o.b2] The pre-integrand of `T_{T} Γ`** on the reversed graph. As [P4.h13.reg.c3.f]. -/
theorem preIntegrandD_real_rev (hK : QuarkLineKinds (realG f p hp sx sy))
    (hs0 : (realG f p hp sx sy).side ((realG f p hp sx sy).g.vtx (p 0)) = true)
    (hs1 : (realG f p hp sx sy).side ((realG f p hp sx sy).g.vtx (p 1)) = false)
    (t₀ : Term (realG f p hp sx sy)) (hcol : ∀ F : Fin 4 → Fin 4 → Fin 3 → Fin 3 → ℂ,
      ∑ σ ∈ Finset.univ.filter (fun σ : Assign (realG f p hp sx sy) => tgtSpinOnly σ),
        colorFactorD t₀ σ * F (spin4 (.quark f) (σ (0 : Fin 12)).1) (spin4 (.antiquark f) (σ (1 : Fin 12)).1)
          (col3 (.quark f) (σ (0 : Fin 12)).2) (col3 (.antiquark f) (σ (1 : Fin 12)).2) = 4 / 3 * ∑ s, ∑ r, ∑ i, F s r i i)
    (t : Term (realG f p hp sx sy).rev) (hpp : t.pairProj = [.quark (0 : Fin 12) (1 : Fin 12)]) (hpdf : t.kin.pdf = none)
    (hb : t.blobMap = none) (hins : ∀ h, t.ins h = 1) (H : HardSplit (realG f p hp sx sy).rev) (η : ℝ) (d : ℂ) {k1 k2 k3 : Fin 12}
    (hG : OneGluonChain (realG f p hp sx sy).rev (0 : Fin 5) (8 : Fin 12) [(1 : Fin 12), k1, k2, k3, p 0])
    (hne : p 0 ≠ p 1 ∧ 0 ≠ p 0 ∧ 0 ≠ p 1 ∧ 1 ≠ p 0 ∧ 1 ≠ p 1) (hcl : closedFermionLoops (Γ := (realG f p hp sx sy).rev) = 0)
    (hgt : gluonTermsD t.factorTerm H η (8 : Fin 12) = [(-1, .label, .label)])
    {m : LC} (m0 : t.vertexMom (0 : Fin 12) H.loops = m) (m1 : t.vertexMom (1 : Fin 12) H.loops = lcNeg m) :
    preIntegrandD t H η d = 1 / ((Nat.factorial 5 : ℂ) * (Nat.factorial 12 : ℂ)) * (1 / (4 * Real.pi : ℂ)) *
      (Matrix.trace (((-(photonSplit d t.factorTerm.kin.projectorP t.factorTerm.kin.q t.factorTerm.kin.Q t.factorTerm.kin.i).1) •
          flatMatD H d (pairHardLineD t.factorTerm H η .metric [(1 : Fin 12), k1, k2, k3, p 0] [((8 : Fin 12), (-1, .label, .label))]) +
        (photonSplit d t.factorTerm.kin.projectorP t.factorTerm.kin.q t.factorTerm.kin.Q t.factorTerm.kin.i).2 •
          flatMatD H d (pairHardLineD t.factorTerm H η .momenta [(1 : Fin 12), k1, k2, k3, p 0] [((8 : Fin 12), (-1, .label, .label))])) *
            ((1 / 2 : ℂ) • D4.γ (cvec ⟨1, 0, 0⟩))) * (4 / 3 * (cjTarget t.kin.T).treeQuarkDensity f m)) := by
  have hT : (List.finRange (realG f p hp sx sy).rev.g.nV).find? (fun v => (realG f p hp sx sy).rev.g.kind v == .target) =
      some (0 : Fin 5) := by simp (config := {decide := true}) [List.finRange_succ]
  have hoc : openChain { t with pairProj := [] } = some [(1 : Fin 12), k1, k2, k3, p 0] := (openChain_eq_base _ rfl).trans (hG.chain _ _ hpdf)
  have hon : pairOnTargets (Γ := (realG f p hp sx sy).rev) [(1 : Fin 12), k1, k2, k3, p 0] [.quark (0 : Fin 12) (1 : Fin 12)] = true := by
    simp [pairOnTargets, hp]
  have hpc : pairChain t = some [(1 : Fin 12), k1, k2, k3, p 0] := by
    simp only [pairChain, hpp, hoc, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, hon, Bool.true_or]
  have hpm : ∀ pm μT, pairHardMatD t.factorTerm H η d pm [(1 : Fin 12), k1, k2, k3, p 0] μT =
      flatMatD H d (pairHardLineD t.factorTerm H η pm [(1 : Fin 12), k1, k2, k3, p 0] [((8 : Fin 12), (-1, .label, .label))]) := by
    intro pm μT
    unfold pairHardMatD
    rw [hG.line.inner, hG.line.tgt]
    simp only [List.map_cons, List.map_nil, hgt, List.sections, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  rw [preIntegrandD_eq_PPD t hpdf (by rw [hpp]; exact List.cons_ne_nil _ _),
    preIntegrandPPD_of_pairOnTargets _ _ _ hpc hT (hpp ▸ hon) H η d]
  unfold preIntegrandPPT
  rw [hpp]
  simp only [List.head?_cons, List.getLast?_cons_cons, List.getLast?_singleton]
  rw [hcl]
  refine congrArg₂ (· * ·) (by rw [pow_zero, mul_one]) ?_
  refine Eq.trans (Finset.sum_congr rfl fun σ _ => ?_) (sum_target_real_rev hK hs0 hs1 t₀ hcol t t.factorTerm hb H.loops m0 m1 _)
  rw [hpm, hpm]
  refine congrArg _ ?_
  have q0 : quarkLineMat t H.loops η ((realG f p hp sx sy).rev.g.pair (0 : Fin 12)) = 1 := by
    unfold quarkLineMat; simp [hins, hp]
  have q1 : quarkLineMat t H.loops η (1 : Fin 12) = 1 := by
    unfold quarkLineMat; simp [hins]
  have hsm := sum_pairSpinFactor_pairFlow_of_antiquark t H.loops η (fun h => spin4 ((realG f p hp sx sy).rev.g.field h) (σ h).1)
    ((-(photonSplit d t.factorTerm.kin.projectorP t.factorTerm.kin.q t.factorTerm.kin.Q t.factorTerm.kin.i).1) •
        flatMatD H d (pairHardLineD t.factorTerm H η .metric [(1 : Fin 12), k1, k2, k3, p 0] [((8 : Fin 12), (-1, .label, .label))]) +
      (photonSplit d t.factorTerm.kin.projectorP t.factorTerm.kin.q t.factorTerm.kin.Q t.factorTerm.kin.i).2 •
        flatMatD H d (pairHardLineD t.factorTerm H η .momenta [(1 : Fin 12), k1, k2, k3, p 0] [((8 : Fin 12), (-1, .label, .label))]))
    (0 : Fin 12) (1 : Fin 12) f rfl hne.1 hne.2.1 hne.2.2.1 hne.2.2.2.1 hne.2.2.2.2
  rw [q0, q1, one_mul, mul_one] at hsm
  exact hsm

/-- **[P4.h13.anti.o.b3] The pre-integrand of a nested term** on the reversed graph, from its two pieces. As [P4.h13.reg.c.q.a3]. -/
theorem preIntegrandD_nest_rev (hK : QuarkLineKinds (realG f p hp sx sy))
    (hs0 : (realG f p hp sx sy).side ((realG f p hp sx sy).g.vtx (p 0)) = true)
    (hs1 : (realG f p hp sx sy).side ((realG f p hp sx sy).g.vtx (p 1)) = false)
    (t₀ : Term (realG f p hp sx sy)) (hcol : ∀ F : Fin 4 → Fin 4 → Fin 3 → Fin 3 → ℂ,
      ∑ σ ∈ Finset.univ.filter (fun σ : Assign (realG f p hp sx sy) => tgtSpinOnly σ),
        colorFactorD t₀ σ * F (spin4 (.quark f) (σ (0 : Fin 12)).1) (spin4 (.antiquark f) (σ (1 : Fin 12)).1)
          (col3 (.quark f) (σ (0 : Fin 12)).2) (col3 (.antiquark f) (σ (1 : Fin 12)).2) = 4 / 3 * ∑ s, ∑ r, ∑ i, F s r i i)
    (t : Term (realG f p hp sx sy).rev) {q : PairProj (realG f p hp sx sy).rev} (hpp : t.pairProj = [q]) (hpdf : t.kin.pdf = none)
    (hb : t.blobMap = none) (H : HardSplit (realG f p hp sx sy).rev) (η : ℝ) (d : ℂ) {k1 k2 k3 : Fin 12}
    (hG : OneGluonChain (realG f p hp sx sy).rev (0 : Fin 5) (8 : Fin 12) [(1 : Fin 12), k1, k2, k3, p 0]) {cs : List (ℕ × ℕ)}
    (hcs : pairCuts (Γ := (realG f p hp sx sy).rev) [(1 : Fin 12), k1, k2, k3, p 0] [q] = some cs)
    (hon : pairOnTargets (Γ := (realG f p hp sx sy).rev) [(1 : Fin 12), k1, k2, k3, p 0] [q] = false)
    (hcl : closedFermionLoops (Γ := (realG f p hp sx sy).rev) = 0)
    {cg : ℂ} {e1 e2 : GEnd} (hgt : gluonTermsD t.factorTerm H η (8 : Fin 12) = [(cg, e1, e2)])
    {hard : PhotonMode → List (FTerm (Fin 4 → ℂ))} {rung : List (FTerm (Fin 4 → ℂ))}
    (hpl : ∀ pm, pairPieceLines (Γ := (realG f p hp sx sy).rev) t.factorTerm H η pm [(1 : Fin 12), k1, k2, k3, p 0] cs
      [((8 : Fin 12), (cg, e1, e2))] = [hard pm, rung])
    (h1 : ∀ pm, labelsPaired (hard pm) = true) (h2 : labelsPaired rung = true)
    {A : PhotonMode → Matrix (Fin 4) (Fin 4) ℂ} {κ : ℂ} (hA : ∀ pm, flatMatD H d (hard pm) = A pm)
    (hB : flatMatD H d rung = κ • ((1 / 2 : ℂ) • DiracModel4.γ (cvec ⟨0, 1, 0⟩)))
    {m : LC} (m0 : t.vertexMom (0 : Fin 12) H.loops = m) (m1 : t.vertexMom (1 : Fin 12) H.loops = lcNeg m) :
    preIntegrandD t H η d = 1 / ((Nat.factorial 5 : ℂ) * (Nat.factorial 12 : ℂ)) * (1 / (4 * Real.pi : ℂ)) *
      (((-(photonSplit d t.factorTerm.kin.projectorP t.factorTerm.kin.q t.factorTerm.kin.Q t.factorTerm.kin.i).1) *
          Matrix.trace (A .metric * ((1 / 2 : ℂ) • DiracModel4.γ (cvec ⟨1, 0, 0⟩))) +
        (photonSplit d t.factorTerm.kin.projectorP t.factorTerm.kin.q t.factorTerm.kin.Q t.factorTerm.kin.i).2 *
          Matrix.trace (A .momenta * ((1 / 2 : ℂ) • DiracModel4.γ (cvec ⟨1, 0, 0⟩)))) * cg * κ *
        (4 / 3 * (cjTarget t.kin.T).treeQuarkDensity f m)) := by
  have hT : (List.finRange (realG f p hp sx sy).rev.g.nV).find? (fun v => (realG f p hp sx sy).rev.g.kind v == .target) =
      some (0 : Fin 5) := by simp (config := {decide := true}) [List.finRange_succ]
  have hoc : openChain { t with pairProj := [] } = some [(1 : Fin 12), k1, k2, k3, p 0] := (openChain_eq_base _ rfl).trans (hG.chain _ _ hpdf)
  have hk1 : ∀ h, (realG f p hp sx sy).rev.g.pair ([(1 : Fin 12), k1, k2, k3, p 0].getLast h) = (0 : Fin 12) := fun _ => hp 0
  rw [preIntegrandD_eq_PPD t hpdf (by simp [hpp]),
    preIntegrandPPD_of_not_pairOnTargets _ _ _ (pairChain_of_pairCuts t _ cs hoc (hpp ▸ hcs)) hT (hpp ▸ hon) H η d,
    preIntegrandPPN_lin t H η d (0 : Fin 5) (hpp ▸ hcs) rfl rfl hG.line.inner hG.line.tgt hgt hcl hpl h1 h2 hA hB]
  refine congrArg _ (Eq.trans (Finset.sum_congr rfl fun σ _ => ?_)
    (sum_target_real_rev hK hs0 hs1 t₀ hcol t t.factorTerm hb H.loops m0 m1 _))
  refine congrArg _ ?_
  rw [hk1]
  rw [Matrix.smul_apply, smul_eq_mul, mul_assoc (_ * cg)]
  rfl

end Pre

end DISFact.RegionReal
