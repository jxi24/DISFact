import DISFact.Assembly.HardKernelRegionRealWord

/-!
# [P4.h13.reg.c2] The hard line of a real-emission region term

A chain of five quark lines, the first and the last on the target, with one cut gluon: each hard line is `v̸ + s l̸_T`,
so the hard line of [GE.E26d] is a sum of eight words. `chain5_mat` gives its matrix from the matrices of the words
[P4.h13.reg.c1].
-/

namespace DISFact.RegionReal

open Complex Chain _root_.DISFact.GE _root_.DISFact.PartonicEval

variable {nf : ℕ} {Γ : CutGraph nf}

/-- **[P4.h13.reg.c2.h1]** A target leg. -/
theorem line_target (t : Term Γ) (hins : ∀ h, t.ins h = 1) (H : HardSplit Γ) (η : ℝ) {ho : Fin Γ.g.nH}
    (hT : (Γ.g.kind (Γ.g.vtx ho) == .target || Γ.g.kind (Γ.g.vtx (Γ.g.pair ho)) == .target) = true) :
    quarkLineD t H η ho = [(1, [])] := by
  simp [quarkLineD, hT, hins, matLine_one, fone, fmul]

/-- **[P4.h13.reg.c2.d1]** The propagator factor of a hard quark line. -/
noncomputable def propFac (t : Term Γ) (H : HardSplit Γ) (η : ℝ) (ho : Fin Γ.g.nH) : ℂ :=
  Chain.sideConj (Γ.side (Γ.g.vtx ho)) I / Model.SM.feynmanDenom (Γ.side (Γ.g.vtx ho)) (sqD t H ho) η

/-- **[P4.h13.reg.c2.h2]** An uncut quark line. -/
theorem line_prop (t : Term Γ) (hins : ∀ h, t.ins h = 1) (hres : ∀ h, t.res h = none) (H : HardSplit Γ) (η : ℝ)
    {ho : Fin Γ.g.nH}
    (hT : (Γ.g.kind (Γ.g.vtx ho) == .target || Γ.g.kind (Γ.g.vtx (Γ.g.pair ho)) == .target) = false)
    (hc : Canon.isCut Γ ho = false) :
    quarkLineD t H η ho = [(propFac t H η ho, [.vec (cvec (t.propMom ho H.loops))]),
      (propFac t H η ho * ltCoeff t H.dir ho, [.lT])] := by
  simp [quarkLineD, hT, hc, hres, hins, matLine_one, fone, fmul, fsmul, momLine, propFac]

/-- **[P4.h13.reg.c2.h3]** A cut quark line, outgoing half-edge left of the cut. -/
theorem line_cut (t : Term Γ) (hins : ∀ h, t.ins h = 1) (hres : ∀ h, t.res h = none) (H : HardSplit Γ) (η : ℝ)
    {ho : Fin Γ.g.nH}
    (hT : (Γ.g.kind (Γ.g.vtx ho) == .target || Γ.g.kind (Γ.g.vtx (Γ.g.pair ho)) == .target) = false)
    (hc : Canon.isCut Γ ho = true) (hs : Γ.side (Γ.g.vtx ho) = true) :
    quarkLineD t H η ho = [(1, [.vec (cvec (t.propMom ho H.loops))]), (1 * ltCoeff t H.dir ho, [.lT])] := by
  simp [quarkLineD, hT, hc, hs, hres, hins, matLine_one, fone, fmul, momLine]

/-- **[P4.h13.reg.c2.d2]** The atom of a current vertex: a label, or `P̸` in the momenta photon mode. -/
noncomputable def photonAtom (t : Term Γ) : PhotonMode → Atom (Fin 4 → ℂ)
  | .metric => .idx Γ.g.nH
  | .momenta => .vec (cvec t.kin.projectorP)

/-- **[P4.h13.reg.c2.h4]** A current vertex. -/
theorem vertex_current (t : Term Γ) (H : HardSplit Γ) (pm : PhotonMode)
    (ch : List (Fin Γ.g.nH × (ℂ × GEnd × GEnd))) {ho : Fin Γ.g.nH} {f : Fin nf}
    (hk : Γ.g.kind (Γ.g.vtx ho) = .current f) :
    vertexLineD t pm ch (Γ.g.vtx ho) ++ ctVertexLineD t H pm ho =
      [(Chain.sideConj (Γ.side (Γ.g.vtx ho)) (I * (t.kin.charge f : ℂ)), [photonAtom t pm])] := by
  cases pm <;> simp [vertexLineD, ctVertexLineD, hk, Model.SM.lineRule, fsmul, photonAtom]

/-- **[P4.h13.reg.c2.h5]** A quark–gluon vertex on the gluon line `r` with the metric numerator. -/
theorem vertex_qqg (t : Term Γ) (H : HardSplit Γ) (pm : PhotonMode) {ho hg r : Fin Γ.g.nH} {f : Fin nf} (c : ℂ)
    (hk : Γ.g.kind (Γ.g.vtx ho) = .qqg f) (hf : findField Γ (Γ.g.vtx ho) .gluon 0 = some hg)
    (hr : (r == hg || Γ.g.pair r == hg) = true) (hn : Γ.g.kind (Γ.g.vtx (Γ.g.pair hg)) ≠ .eikonalG) :
    vertexLineD t pm [(r, (c, .label, .label))] (Γ.g.vtx ho) ++ ctVertexLineD t H pm ho =
      [(Chain.sideConj (Γ.side (Γ.g.vtx ho)) (I * (4 * Real.pi : ℝ)), [.idx (r : ℕ)])] := by
  simp only [vertexLineD, ctVertexLineD, hk, Model.SM.lineRule, hf, List.find?_cons, hr, ite_eq_right hn,
    ite_self, fsmul, List.map_cons, List.map_nil, mul_one, List.append_nil]
  rfl

/-- **[P4.h13.reg.c2.d3]** The atom `v̸` or `l̸_T` of a hard line. -/
def lineAtom (v : Fin 4 → ℂ) (b : Bool) : Atom (Fin 4 → ℂ) := if b then .lT else .vec v

/-- **[P4.h13.reg.c2.a] The matrix of the hard line** [GE.E26d], from the matrices `M` of its words. A word with `l̸_T` on
a line without `l_T` is not needed. -/
theorem chain5_mat (t : Term Γ) (H : HardSplit Γ) (hx : H.extra = true) (η : ℝ) (d : ℂ) (pm : PhotonMode)
    (r : Fin Γ.g.nH) (c : ℂ) {h0 h1 h2 h3 h4 : Fin Γ.g.nH} {l1 l2 l3 s1 s2 s3 v1 v2 v3 v4 : ℂ}
    {p1 p2 p3 : Fin 4 → ℂ} {b1 b2 b3 b4 : Atom (Fin 4 → ℂ)}
    (L1 : quarkLineD t H η h1 = [(l1, [.vec p1]), (l1 * s1, [.lT])])
    (L2 : quarkLineD t H η h2 = [(l2, [.vec p2]), (l2 * s2, [.lT])])
    (L3 : quarkLineD t H η h3 = [(l3, [.vec p3]), (l3 * s3, [.lT])])
    (V1 : vertexLineD t pm [(r, (c, .label, .label))] (Γ.g.vtx h1) ++ ctVertexLineD t H pm h1 = [(v1, [b1])])
    (V2 : vertexLineD t pm [(r, (c, .label, .label))] (Γ.g.vtx h2) ++ ctVertexLineD t H pm h2 = [(v2, [b2])])
    (V3 : vertexLineD t pm [(r, (c, .label, .label))] (Γ.g.vtx h3) ++ ctVertexLineD t H pm h3 = [(v3, [b3])])
    (V4 : vertexLineD t pm [(r, (c, .label, .label))] (Γ.g.vtx h4) ++ ctVertexLineD t H pm h4 = [(v4, [b4])])
    (M : Bool → Bool → Bool → Matrix (Fin 4) (Fin 4) ℂ)
    (hM : ∀ i j k a, a ≠ 0 → (i = true → s3 ≠ 0) → (j = true → s2 ≠ 0) → (k = true → s1 ≠ 0) → rawMat H d [(a, [b4, lineAtom p3 i, b3, lineAtom p2 j, b2, lineAtom p1 k, b1])] =
      some (a • M i j k)) :
    flatMatD H d (pairHardLineD t H η pm [h0, h1, h2, h3, h4] [(r, (c, .label, .label))]) =
      (c * (v4 * l3 * v3 * l2 * v2 * l1 * v1)) • (M false false false + s1 • M false false true +
        s2 • M false true false + (s2 * s1) • M false true true + s3 • M true false false +
        (s3 * s1) • M true false true + (s3 * s2) • M true true false + (s3 * s2 * s1) • M true true true) := by
  set C := c * (v4 * l3 * v3 * l2 * v2 * l1 * v1) with hC
  let W : Bool → Bool → Bool → List (Atom (Fin 4 → ℂ)) := fun i j k =>
    [b4, lineAtom p3 i, b3, lineAtom p2 j, b2, lineAtom p1 k, b1]
  have e : pairHardLineD t H η pm [h0, h1, h2, h3, h4] [(r, (c, .label, .label))] =
      ([(C, W false false false, M false false false), (C * s1, W false false true, M false false true),
        (C * s2, W false true false, M false true false), (C * (s2 * s1), W false true true, M false true true),
        (C * s3, W true false false, M true false false), (C * (s3 * s1), W true false true, M true false true),
        (C * (s3 * s2), W true true false, M true true false),
        (C * (s3 * s2 * s1), W true true true, M true true true)] :
        List (ℂ × List (Atom (Fin 4 → ℂ)) × Matrix (Fin 4) (Fin 4) ℂ)).map fun x => (x.1, x.2.1) := by
    simp only [pairHardLineD, chainElemsD, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, List.drop_succ_cons, List.drop_zero, List.dropLast,
      List.foldr_cons, List.foldr_nil, L1, L2, L3, V1, V2, V3, V4, fmul, fsmul, fone, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one, W, lineAtom, hC, ite_true, Bool.false_eq_true, ite_false,
      List.cons.injEq, Prod.mk.injEq, and_true, true_and]
    and_intros <;> ring
  rw [e, flatMatD_words_of_ne H hx d _ (by
    intro x hx' ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx'
    rcases hx' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> refine hM _ _ _ _ ha ?_ ?_ ?_ <;>
      first
        | exact fun h => absurd h Bool.false_ne_true
        | (rintro - rfl; exact ha (by simp)))]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  module

end DISFact.RegionReal
