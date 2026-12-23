import DISFact.Graphs.PartonicEval

/-!
# The Dirac chain of the partonic quark numerator at `γ* q → q g` (P4.h13)

`quarkDISNumerator` [G.37.E28] at regulated direction `0`:
* `Lead`: a flat line is one word plus words with coefficient `0` (the `l̸_T` words); `flatMatD` sees the first only;
* `lead_chain5`: the word of an open chain with five quark lines, from the words of its lines and vertices;
* `flatMatD_nested`, `flatMatD_crossed_left`, `flatMatD_crossed_right`: the three contracted words in `d` dimensions;
* the traces with the external density `p̸`.
-/

namespace DISFact.PartonicEval

open Complex _root_.DISFact.GE

variable {nf : ℕ} {Γ : CutGraph nf} {V : Type*}

/-! ### One word plus zero words -/

/-- **[P4.h13.a1]** The flat line `ts` is the word `w` with coefficient `a`, followed by words with
coefficient `0`. -/
def Lead (ts : List (Chain.FTerm V)) (a : ℂ) (w : List (Chain.Atom V)) : Prop :=
  ∃ r, ts = (a, w) :: r ∧ ∀ u ∈ r, u.1 = 0

/-- **[P4.h13.a1]** One word. -/
theorem Lead.single (a : ℂ) (w : List (Chain.Atom V)) : Lead [(a, w)] a w :=
  ⟨[], rfl, by simp⟩

/-- **[P4.h13.a1]** Products. -/
theorem Lead.fmul {ts us : List (Chain.FTerm V)} {a b : ℂ} {w v : List (Chain.Atom V)}
    (h : Lead ts a w) (k : Lead us b v) : Lead (GE.fmul ts us) (a * b) (w ++ v) := by
  obtain ⟨r, rfl, hr⟩ := h
  obtain ⟨s, rfl, hs⟩ := k
  refine ⟨s.map (fun u => (a * u.1, w ++ u.2)) ++ GE.fmul r ((b, v) :: s), ?_, ?_⟩
  · simp [GE.fmul]
  · intro u hu
    rcases List.mem_append.1 hu with hu | hu
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hu
      simp [hs x hx]
    · obtain ⟨x, hx, hu⟩ := List.mem_flatMap.1 hu
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hu
      simp [hr x hx]

/-- **[P4.h13.a1]** Scalar multiples. -/
theorem Lead.fsmul {ts : List (Chain.FTerm V)} {a : ℂ} {w : List (Chain.Atom V)} (c : ℂ)
    (h : Lead ts a w) : Lead (GE.fsmul c ts) (c * a) w := by
  obtain ⟨r, rfl, hr⟩ := h
  refine ⟨GE.fsmul c r, by simp [GE.fsmul], fun u hu => ?_⟩
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hu
  simp [hr x hx]

/-- **[P4.h13.a1]** Replacing atoms. -/
theorem Lead.map {ts : List (Chain.FTerm V)} {a : ℂ} {w : List (Chain.Atom V)}
    (g : List (Chain.Atom V) → List (Chain.Atom V)) (h : Lead ts a w) :
    Lead (ts.map fun u => (u.1, g u.2)) a (g w) := by
  obtain ⟨r, rfl, hr⟩ := h
  refine ⟨r.map fun u => (u.1, g u.2), by simp, fun u hu => ?_⟩
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hu
  exact hr x hx

/-- **[P4.h13.a2]** [GE.E24g] sees the word with nonzero coefficient only. -/
theorem Lead.flatMatD {ts : List (Chain.FTerm (Fin 4 → ℂ))} {a : ℂ}
    {w : List (Chain.Atom (Fin 4 → ℂ))} (h : Lead ts a w) (H : HardSplit Γ) (d : ℂ) :
    GE.flatMatD H d ts = GE.flatMatD H d [(a, w)] := by
  obtain ⟨r, rfl, hr⟩ := h
  have hf : r.filter (fun t => decide (t.1 ≠ 0)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro u hu
    simp [hr u hu]
  have : ((a, w) :: r).filter (fun t => decide (t.1 ≠ 0)) =
      [(a, w)].filter (fun t => decide (t.1 ≠ 0)) := by
    rw [List.filter_cons, List.filter_cons, hf, List.filter_nil]
  unfold GE.flatMatD
  simp only [this]

/-! ### Lines and vertices -/

/-- **[P4.h13.a3]** At regulated direction `0` no line carries the regulated momentum. -/
theorem ltCoeff_dir_zero (t : Term Γ) {H : HardSplit Γ} (hH : H.dir = 0) (h : Fin Γ.g.nH) :
    ltCoeff t H.dir h = 0 := by
  simp [ltCoeff, hH]

/-- **[P4.h13.a3]** The slashed momentum of a line. -/
theorem lead_momLine (t : Term Γ) {H : HardSplit Γ} (hH : H.dir = 0) (h : Fin Γ.g.nH) (v : LC) :
    Lead (momLine t H h v) 1 [.vec (cvec v)] :=
  ⟨[(ltCoeff t H.dir h, [.lT])], rfl, by simp [ltCoeff_dir_zero t hH]⟩

/-- **[P4.h13.a3]** Without insertion. -/
theorem matLine_one : matLine 1 = (fone : List (Chain.FTerm (Fin 4 → ℂ))) := by
  simp [matLine]

/-- **[P4.h13.a3]** A target leg has the numerator `1`. -/
theorem lead_target (t : Term Γ) (hins : ∀ h, t.ins h = 1) (H : HardSplit Γ) (η : ℝ)
    {ho : Fin Γ.g.nH} (hT : (Γ.g.kind (Γ.g.vtx ho) == .target ||
      Γ.g.kind (Γ.g.vtx (Γ.g.pair ho)) == .target) = true) :
    Lead (quarkLineD t H η ho) 1 [] := by
  have h := ((Lead.single (V := Fin 4 → ℂ) 1 []).fmul ((Lead.single 1 []).fmul (Lead.single 1 [])))
  simp only [mul_one, List.append_nil] at h
  simpa only [quarkLineD, hT, if_true, hins, matLine_one, fone] using h

/-- **[P4.h13.a3]** A cut quark line, outgoing half-edge left of the cut. -/
theorem lead_cut (t : Term Γ) (hins : ∀ h, t.ins h = 1) (hres : ∀ h, t.res h = none)
    {H : HardSplit Γ} (hH : H.dir = 0) (η : ℝ) {ho : Fin Γ.g.nH}
    (hT : (Γ.g.kind (Γ.g.vtx ho) == .target ||
      Γ.g.kind (Γ.g.vtx (Γ.g.pair ho)) == .target) = false)
    (hc : Canon.isCut Γ ho = true) (hs : Γ.side (Γ.g.vtx ho) = true) :
    Lead (quarkLineD t H η ho) 1 [.vec (cvec (t.propMom ho H.loops))] := by
  have h := ((Lead.single (V := Fin 4 → ℂ) 1 []).fmul
    ((lead_momLine t hH ho (t.propMom ho H.loops)).fmul (Lead.single 1 [])))
  simp only [mul_one, List.append_nil, List.nil_append] at h
  simpa only [quarkLineD, hT, hc, hs, hres, Bool.false_eq_true, if_false, if_true, hins, matLine_one,
    fone] using h

/-- **[P4.h13.a3]** An uncut quark line: the propagator at the physical momentum. -/
theorem lead_prop (t : Term Γ) (hins : ∀ h, t.ins h = 1) (hres : ∀ h, t.res h = none)
    {H : HardSplit Γ} (hH : H.dir = 0) (η : ℝ) {ho : Fin Γ.g.nH}
    (hT : (Γ.g.kind (Γ.g.vtx ho) == .target ||
      Γ.g.kind (Γ.g.vtx (Γ.g.pair ho)) == .target) = false)
    (hc : Canon.isCut Γ ho = false) :
    Lead (quarkLineD t H η ho)
      (Chain.sideConj (Γ.side (Γ.g.vtx ho)) I / Model.SM.feynmanDenom (Γ.side (Γ.g.vtx ho))
        (LC.dot (t.propMom ho H.loops) (t.propMom ho H.loops) : ℝ) η)
      [.vec (cvec (t.propMom ho H.loops))] := by
  have hsq : sqD t H ho = (LC.dot (t.propMom ho H.loops) (t.propMom ho H.loops) : ℝ) := by
    simp [sqD, ltCoeff_dir_zero t hH]
  have h := ((Lead.single (V := Fin 4 → ℂ) 1 []).fmul
    (((lead_momLine t hH ho (t.propMom ho H.loops)).fsmul
      (Chain.sideConj (Γ.side (Γ.g.vtx ho)) I / Model.SM.feynmanDenom (Γ.side (Γ.g.vtx ho))
        (LC.dot (t.propMom ho H.loops) (t.propMom ho H.loops) : ℝ) η)).fmul (Lead.single 1 [])))
  simp only [mul_one, one_mul, List.append_nil, List.nil_append] at h
  simpa only [quarkLineD, hT, hc, hres, Bool.false_eq_true, if_false, hins, matLine_one, fone,
    hsq] using h

/-- **[P4.h13.a4]** A current vertex in the metric mode. -/
theorem lead_current (t : Term Γ) (H : HardSplit Γ)
    (ch : List (Fin Γ.g.nH × (ℂ × GEnd × GEnd))) {ho : Fin Γ.g.nH} {f : Fin nf}
    (hk : Γ.g.kind (Γ.g.vtx ho) = .current f) :
    Lead (vertexLineD t .metric ch (Γ.g.vtx ho) ++ ctVertexLineD t H .metric ho)
      (Chain.sideConj (Γ.side (Γ.g.vtx ho)) (I * (t.kin.charge f : ℂ))) [.idx Γ.g.nH] := by
  refine ⟨[], ?_, by simp⟩
  simp [vertexLineD, ctVertexLineD, hk, Model.SM.lineRule, fsmul]

/-- **[P4.h13.a4]** A quark–gluon vertex whose gluon line has the metric numerator. -/
theorem lead_qqg (t : Term Γ) (H : HardSplit Γ) {ho hg r : Fin Γ.g.nH} {f : Fin nf} (c : ℂ)
    (hk : Γ.g.kind (Γ.g.vtx ho) = .qqg f) (hf : findField Γ (Γ.g.vtx ho) .gluon 0 = some hg)
    (hr : (r == hg || Γ.g.pair r == hg) = true)
    (hn : Γ.g.kind (Γ.g.vtx (Γ.g.pair hg)) ≠ .eikonalG) :
    Lead (vertexLineD t .metric [(r, (c, .label, .label))] (Γ.g.vtx ho) ++
        ctVertexLineD t H .metric ho)
      (Chain.sideConj (Γ.side (Γ.g.vtx ho)) (I * (4 * Real.pi : ℝ))) [.idx (r : ℕ)] := by
  refine ⟨[], ?_, by simp⟩
  simp only [vertexLineD, ctVertexLineD, hk, Model.SM.lineRule, hf, List.find?_cons, hr, if_neg hn,
    ite_self, fsmul, List.map_cons, List.map_nil, mul_one, List.append_nil]
  rfl

/-- **[P4.h13.a5]** The word of an open chain with five quark lines `h₀, …, h₄` whose first and last
lines are target legs. -/
theorem lead_chain5 (t : Term Γ) (H : HardSplit Γ) (η : ℝ) (r : Fin Γ.g.nH) (c : ℂ)
    {h0 h1 h2 h3 h4 : Fin Γ.g.nH} {l1 l2 l3 v1 v2 v3 v4 : ℂ}
    {a1 a2 a3 b1 b2 b3 b4 : Chain.Atom (Fin 4 → ℂ)}
    (L0 : Lead (quarkLineD t H η h0) 1 []) (L1 : Lead (quarkLineD t H η h1) l1 [a1])
    (L2 : Lead (quarkLineD t H η h2) l2 [a2]) (L3 : Lead (quarkLineD t H η h3) l3 [a3])
    (L4 : Lead (quarkLineD t H η h4) 1 [])
    (V1 : Lead (vertexLineD t .metric [(r, (c, .label, .label))] (Γ.g.vtx h1) ++
      ctVertexLineD t H .metric h1) v1 [b1])
    (V2 : Lead (vertexLineD t .metric [(r, (c, .label, .label))] (Γ.g.vtx h2) ++
      ctVertexLineD t H .metric h2) v2 [b2])
    (V3 : Lead (vertexLineD t .metric [(r, (c, .label, .label))] (Γ.g.vtx h3) ++
      ctVertexLineD t H .metric h3) v3 [b3])
    (V4 : Lead (vertexLineD t .metric [(r, (c, .label, .label))] (Γ.g.vtx h4) ++
      ctVertexLineD t H .metric h4) v4 [b4]) :
    Lead (chainLineD t H η .metric [h0, h1, h2, h3, h4] [(r, (c, .label, .label))])
      (c * (v4 * l3 * v3 * l2 * v2 * l1 * v1)) [b4, a3, b3, a2, b2, a1, b1] := by
  have h := (L4.fmul (V4.fmul (L3.fmul (V3.fmul (L2.fmul (V2.fmul (L1.fmul (V1.fmul (L0.fmul
    (Lead.single (V := Fin 4 → ℂ) 1 [])))))))))).fsmul c
  simp only [List.nil_append, List.cons_append, one_mul, mul_one] at h
  have hc : c * (v4 * l3 * v3 * l2 * v2 * l1 * v1) =
      c * (v4 * (l3 * (v3 * (l2 * (v2 * (l1 * v1)))))) := by ring
  rw [hc]
  simpa only [chainLineD, chainElemsD, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.cons_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.foldr_cons,
    List.foldr_nil, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, fone] using h

/-! ### The contracted words -/

open Chain in
/-- **[P4.h13.b1]** Nested contraction `γ^m a̸ γ^n b̸ γ_n c̸ γ_m`. -/
theorem flatMatD_nested (H : HardSplit Γ) (d C : ℂ) (a b c : Fin 4 → ℂ) {m n : ℕ} (hmn : m ≠ n) :
    flatMatD H d [(C, [.idx m, .vec a, .idx n, .vec b, .idx n, .vec c, .idx m])] =
      (C * (2 - d)) • ((2 : ℂ) • (DiracModel4.γ c * (DiracModel4.γ a * DiracModel4.γ b)) -
        (2 : ℂ) • (DiracModel4.γ b * (DiracModel4.γ a * DiracModel4.γ c)) +
        (2 - d) • (DiracModel4.γ a * (DiracModel4.γ b * DiracModel4.γ c))) := by
  have hnm := hmn.symm
  by_cases hC : C = 0 <;> cases hx : H.extra <;>
    simp [flatMatD, hC, hx, hmn, hnm, uncrossSplitEps, uncrossSplit, cdrTermEps, cdrTerm, toWord,
      wsum, Atom.vecOf, ltCount, labelFree, DiracWord.prod, rules_γ, Atom.isLT, LPoly.zeroW,
      List.countP_cons, List.findSome?_cons, elimN, pickLabel, List.filterMap, innermost, Atom.label?, elimTerm,
      splitPair, splitAux, Atom.hasLabel, cpair, cpairRev, mul_assoc]
  all_goals first | module | (trace_state; sorry)

open Chain in
/-- **[P4.h13.b2]** Crossed contraction `γ^m a̸ γ^n b̸ γ_m c̸ γ_n`. -/
theorem flatMatD_crossed (H : HardSplit Γ) (d C : ℂ) (a b c : Fin 4 → ℂ) {m n : ℕ} (hmn : m ≠ n) :
    flatMatD H d [(C, [.idx m, .vec a, .idx n, .vec b, .idx m, .vec c, .idx n])] =
      C • ((2 * (2 - d)) • (DiracModel4.γ b * (DiracModel4.γ a * DiracModel4.γ c)) -
        (2 : ℂ) • ((2 : ℂ) • (DiracModel4.γ c * (DiracModel4.γ a * DiracModel4.γ b)) -
          (2 : ℂ) • (DiracModel4.γ b * (DiracModel4.γ a * DiracModel4.γ c)) +
          (2 - d) • (DiracModel4.γ a * (DiracModel4.γ b * DiracModel4.γ c))) +
        (2 - d) • ((2 : ℂ) • (DiracModel4.γ a * (DiracModel4.γ c * DiracModel4.γ b)) +
          (d - 2) • (DiracModel4.γ a * (DiracModel4.γ b * DiracModel4.γ c)))) := by
  have hnm := hmn.symm
  by_cases hC : C = 0 <;> cases hx : H.extra <;>
    simp [flatMatD, hC, hx, hmn, hnm, uncrossSplitEps, uncrossSplit, cdrTermEps, cdrTerm, toWord,
      wsum, Atom.vecOf, ltCount, labelFree, DiracWord.prod, rules_γ, Atom.isLT, LPoly.zeroW,
      List.countP_cons, List.findSome?_cons, elimN, pickLabel, List.filterMap, innermost, Atom.label?, elimTerm,
      splitPair, splitAux, Atom.hasLabel, cpair, cpairRev, mul_assoc]
  all_goals first | module | (trace_state; sorry)

open Chain in
/-- **[P4.h13.b3]** The rung in the momentum projection, `γ^m a̸ p̸ b̸ p̸ c̸ γ_m`. -/
theorem flatMatD_rung (H : HardSplit Γ) (d C : ℂ) (a p b c : Fin 4 → ℂ) (m : ℕ) :
    flatMatD H d [(C, [.idx m, .vec a, .vec p, .vec b, .vec p, .vec c, .idx m])] =
      C • ((2 : ℂ) • (DiracModel4.γ c * (DiracModel4.γ a * (DiracModel4.γ p * (DiracModel4.γ b *
            DiracModel4.γ p)))) -
        (2 : ℂ) • (DiracModel4.γ p * (DiracModel4.γ a * (DiracModel4.γ p * (DiracModel4.γ b *
            DiracModel4.γ c)))) +
        (2 : ℂ) • (DiracModel4.γ b * (DiracModel4.γ a * (DiracModel4.γ p * (DiracModel4.γ p *
            DiracModel4.γ c)))) -
        (2 : ℂ) • (DiracModel4.γ p * (DiracModel4.γ a * (DiracModel4.γ b * (DiracModel4.γ p *
            DiracModel4.γ c)))) +
        (2 - d) • (DiracModel4.γ a * (DiracModel4.γ p * (DiracModel4.γ b * (DiracModel4.γ p *
            DiracModel4.γ c))))) := by
  by_cases hC : C = 0 <;> cases hx : H.extra <;>
    simp [flatMatD, hC, hx, uncrossSplitEps, uncrossSplit, cdrTermEps, cdrTerm, toWord,
      wsum, Atom.vecOf, ltCount, labelFree, DiracWord.prod, rules_γ, Atom.isLT, LPoly.zeroW,
      List.countP_cons, List.findSome?_cons, elimN, pickLabel, List.filterMap, innermost, Atom.label?, elimTerm,
      splitPair, splitAux, Atom.hasLabel, cpair, cpairRev, mul_assoc]
  all_goals first | module | (trace_state; sorry)

open Chain in
/-- **[P4.h13.b4]** A word between two `p̸`: one contraction inside, `p̸` at the left end. -/
theorem flatMatD_left (H : HardSplit Γ) (d C : ℂ) (p a b q c : Fin 4 → ℂ) (n : ℕ) :
    ∃ X : Matrix (Fin 4) (Fin 4) ℂ,
      flatMatD H d [(C, [.vec p, .vec a, .idx n, .vec b, .vec q, .vec c, .idx n])] =
        DiracModel4.γ p * X := by
  refine ⟨C • (DiracModel4.γ a * ((2 : ℂ) • (DiracModel4.γ c * (DiracModel4.γ b * DiracModel4.γ q)) -
    (2 : ℂ) • (DiracModel4.γ q * (DiracModel4.γ b * DiracModel4.γ c)) +
    (2 - d) • (DiracModel4.γ b * (DiracModel4.γ q * DiracModel4.γ c)))), ?_⟩
  by_cases hC : C = 0 <;> cases hx : H.extra <;>
    simp [flatMatD, hC, hx, uncrossSplitEps, uncrossSplit, cdrTermEps, cdrTerm, toWord,
      wsum, Atom.vecOf, ltCount, labelFree, DiracWord.prod, rules_γ, Atom.isLT, LPoly.zeroW,
      List.countP_cons, List.findSome?_cons, elimN, pickLabel, List.filterMap, innermost, Atom.label?, elimTerm,
      splitPair, splitAux, Atom.hasLabel, cpair, cpairRev, mul_assoc, mul_add, mul_sub]
  all_goals first | module | (trace_state; sorry)

open Chain in
/-- **[P4.h13.b4]** The mirror word, `p̸` at the right end. -/
theorem flatMatD_right (H : HardSplit Γ) (d C : ℂ) (p a b q c : Fin 4 → ℂ) (n : ℕ) :
    ∃ X : Matrix (Fin 4) (Fin 4) ℂ,
      flatMatD H d [(C, [.idx n, .vec c, .vec q, .vec b, .idx n, .vec a, .vec p])] =
        X * DiracModel4.γ p := by
  refine ⟨C • (((2 : ℂ) • (DiracModel4.γ b * (DiracModel4.γ c * DiracModel4.γ q)) -
    (2 : ℂ) • (DiracModel4.γ q * (DiracModel4.γ c * DiracModel4.γ b)) +
    (2 - d) • (DiracModel4.γ c * (DiracModel4.γ q * DiracModel4.γ b))) * DiracModel4.γ a), ?_⟩
  by_cases hC : C = 0 <;> cases hx : H.extra <;>
    simp [flatMatD, hC, hx, uncrossSplitEps, uncrossSplit, cdrTermEps, cdrTerm, toWord,
      wsum, Atom.vecOf, ltCount, labelFree, DiracWord.prod, rules_γ, Atom.isLT, LPoly.zeroW,
      List.countP_cons, List.findSome?_cons, elimN, pickLabel, List.filterMap, innermost, Atom.label?, elimTerm,
      splitPair, splitAux, Atom.hasLabel, cpair, cpairRev, mul_assoc, add_mul, sub_mul]
  all_goals first | module | (trace_state; sorry)

open Chain in
/-- **[P4.h13.b4]** The struck line in the momentum projection, `p̸ a̸ γ^n b̸ γ_n c̸ p̸`. -/
theorem flatMatD_struck (H : HardSplit Γ) (d C : ℂ) (p a b c : Fin 4 → ℂ) (n : ℕ) :
    ∃ X : Matrix (Fin 4) (Fin 4) ℂ,
      flatMatD H d [(C, [.vec p, .vec a, .idx n, .vec b, .idx n, .vec c, .vec p])] =
        DiracModel4.γ p * X := by
  refine ⟨(C * (2 - d)) • (DiracModel4.γ a * (DiracModel4.γ b * (DiracModel4.γ c *
    DiracModel4.γ p))), ?_⟩
  by_cases hC : C = 0 <;> cases hx : H.extra <;>
    simp [flatMatD, hC, hx, uncrossSplitEps, uncrossSplit, cdrTermEps, cdrTerm, toWord,
      wsum, Atom.vecOf, ltCount, labelFree, DiracWord.prod, rules_γ, Atom.isLT, LPoly.zeroW,
      List.countP_cons, List.findSome?_cons, elimN, pickLabel, List.filterMap, innermost, Atom.label?, elimTerm,
      splitPair, splitAux, Atom.hasLabel, cpair, cpairRev, mul_assoc]
  all_goals first | module | (trace_state; sorry)

/-! ### Traces -/

/-- **[P4.h13.c1]** `tr(a̸ b̸ c̸ e̸)`, products to the right. -/
theorem trace4 (a b c e : Fin 4 → ℂ) :
    (DiracModel4.γ a * (DiracModel4.γ b * (DiracModel4.γ c * DiracModel4.γ e))).trace =
      4 * (DiracModel4.g a b * DiracModel4.g c e - DiracModel4.g a c * DiracModel4.g b e +
        DiracModel4.g a e * DiracModel4.g b c) := by
  have h : (DiracModel4.γ a * DiracModel4.γ b * DiracModel4.γ c * DiracModel4.γ e).trace = _ :=
    (DiracModelD.rules 4).tr_four a b c e
  rw [← mul_assoc, ← mul_assoc]
  exact h

/-- **[P4.h13.c1]** `tr(a̸ b̸)`. -/
theorem trace2 (a b : Fin 4 → ℂ) :
    (DiracModel4.γ a * DiracModel4.γ b).trace = 4 * DiracModel4.g a b :=
  (DiracModelD.rules 4).tr_two a b

/-- **[P4.h13.c2]** `p̸ p̸ = 0` for lightlike `p`. -/
theorem slash_sq_zero {p : Fin 4 → ℂ} (hp : DiracModel4.g p p = 0) :
    DiracModel4.γ p * DiracModel4.γ p = 0 := by
  rw [DiracModel4.slash_mul_self, hp, zero_smul]

/-- **[P4.h13.c2]** `p̸ v̸ p̸ = 2 (p·v) p̸` for lightlike `p`. -/
theorem slash_sandwich {p : Fin 4 → ℂ} (hp : DiracModel4.g p p = 0) (v : Fin 4 → ℂ) :
    DiracModel4.γ p * (DiracModel4.γ v * DiracModel4.γ p) =
      (2 * DiracModel4.g p v) • DiracModel4.γ p := by
  have h := DiracModel4.slash_swap p v
  rw [h, mul_sub, mul_smul_comm, mul_one, ← mul_assoc, slash_sq_zero hp, zero_mul, sub_zero]

/-- **[P4.h13.c3]** The trace of the rung in the momentum projection. -/
theorem trace_rung {p r k : Fin 4 → ℂ} (hp : DiracModel4.g p p = 0) (H : HardSplit Γ) (d C : ℂ)
    (m : ℕ) :
    (DiracModel4.γ p * flatMatD H d [(C, [.idx m, .vec r, .vec p, .vec k, .vec p, .vec r,
      .idx m])]).trace =
      C * ((2 - d) * (16 * DiracModel4.g p r ^ 2 * DiracModel4.g p k)) := by
  have pp := slash_sq_zero hp
  have pX : ∀ X : Matrix (Fin 4) (Fin 4) ℂ, DiracModel4.γ p * (DiracModel4.γ p * X) = 0 := by
    intro X; rw [← mul_assoc, pp, zero_mul]
  have ps := slash_sandwich hp
  have psX : ∀ (v : Fin 4 → ℂ) (X : Matrix (Fin 4) (Fin 4) ℂ),
      DiracModel4.γ p * (DiracModel4.γ v * (DiracModel4.γ p * X)) =
        (2 * DiracModel4.g p v) • (DiracModel4.γ p * X) := by
    intro v X; rw [← mul_assoc, ← mul_assoc, mul_assoc (DiracModel4.γ p), ps, smul_mul_assoc]
  have t1 : (DiracModel4.γ p * (DiracModel4.γ r * (DiracModel4.γ r * DiracModel4.γ p))).trace = 0 := by
    rw [Matrix.trace_mul_comm]
    simp only [mul_assoc, pp, mul_zero, Matrix.trace_zero]
  rw [flatMatD_rung]
  simp only [mul_smul_comm, mul_add, mul_sub, pX, ps, psX, mul_zero, smul_zero, sub_zero, add_zero,
    zero_sub, zero_add, Matrix.trace_smul, Matrix.trace_add, Matrix.trace_sub, smul_eq_mul, trace2,
    t1, smul_smul]
  ring

end DISFact.PartonicEval
