import DISFact.Graphs.GraphExprExamples
import DISFact.Graphs.BridgeFour

namespace DISFact.GE

open Chain

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
/-- **[GE.E24g.b58]** The Feynman-gauge hadronic left vertex chain in the momentum
projection at `d = 4`. It gives the three-slash Clifford contraction of the metric
gluon term, multiplied by the two outer slashes and the scalar weight. -/
theorem vertexCorrLeft_matrix (T : TargetSubgraph 1)
    (R : MomentumRouting (vertexCorrLeft (0 : Fin 1)))
    (H : HardSplit (vertexCorrLeft (0 : Fin 1))) (hx : H.extra = true)
    (η : ℝ) (μT : Fin 12 → Fin 4) :
    let t := { Term.base (disKin (⟨1, fun _ => 1, 1⟩ : QCDTheory) 0 T .F2 1 1 1) R with
      uvSub := uvSubsOf R }
    let P := DiracModel4.γ (cvec T.P)
    let K (h : Fin 12) := DiracModel4.γ (cvec (t.propMom h H.loops))
    let s := -Complex.I / Model.SM.feynmanDenom true (sqD t H 10) η
    let c := ((chainLineD t H η .momenta [2, 0, 5, 8, 3] [(10, s, .label, .label)]).headD
      (0, [])).1
    chainMatTD t H η 4 .momenta [2, 0, 5, 8, 3] μT =
      c • (P * K 8 * ((2 : ℂ) • (K 0 * K 5 * P) - (2 : ℂ) • (P * K 5 * K 0) -
        (2 : ℂ) • (K 5 * P * K 0))) := by
  dsimp only
  let t := { Term.base (disKin (⟨1, fun _ => 1, 1⟩ : QCDTheory) 0 T .F2 1 1 1) R with
    uvSub := uvSubsOf R }
  let s := -Complex.I / Model.SM.feynmanDenom true (sqD t H 10) η
  let gl := momLine t H 10 (t.propMom 10 H.loops)
  have ht : tgtGluonReps (Γ := vertexCorrLeft (0 : Fin 1)) = [] := rfl
  have hi : innerGluonReps (Γ := vertexCorrLeft (0 : Fin 1)) = [10] := rfl
  have hg : gluonTermsD t H η 10 = [(s, .label, .label), (0, .lin gl, .lin gl)] := by
    change [(s, GEnd.label, GEnd.label),
      (s * (-(1 - ((1 : ℝ) : ℂ))) / Model.SM.feynmanDenom true (sqD t H 10) η, GEnd.lin gl,
        GEnd.lin gl)] = _
    simp
  have hm (h) : matLine (t.ins h) = fone := by
    change matLine 1 = _
    simp [matLine]
  let p := Atom.vec (cvec T.P)
  let k (h : Fin 12) := Atom.vec (cvec (t.propMom h H.loops))
  let metric := chainLineD t H η .momenta [2, 0, 5, 8, 3] [(10, s, .label, .label)]
  change chainMatTD t H η 4 .momenta [2, 0, 5, 8, 3] μT = (metric.headD (0, [])).1 • _
  have he : chainMatTD t H η 4 .momenta [2, 0, 5, 8, 3] μT = flatMatD H 4 metric := by
    simp only [chainMatTD, ht, hi, hg, List.map_cons, List.map_nil, List.sections,
      List.flatMap_cons, List.flatMap_nil, List.append_nil]
    change flatMatD H 4 (metric ++ _) = _
    have hz : ∀ u ∈ chainLineD t H η .momenta [2, 0, 5, 8, 3]
        [(10, (0, .lin gl, .lin gl))], u.1 = 0 := by
      simp only [chainLineD, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
        mul_one, fsmul, List.mem_map]
      rintro _ ⟨_, _, rfl⟩
      exact zero_mul _
    have hf : (chainLineD t H η .momenta [2, 0, 5, 8, 3]
        [(10, (0, .lin gl, .lin gl))]).filter (fun u => decide (u.1 ≠ 0)) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro u hu
      simp [hz u hu]
    simp only [flatMatD, List.filter_append, hf, List.append_nil]
  rw [he]
  let choice : List (Fin 12 × (ℂ × GEnd × GEnd)) := [(10, s, .label, .label)]
  have qEnd (h : Fin 12) (hh : h = 2 ∨ h = 3) :
      ∃ a, quarkLineD t H η h = [(a, [])] := by
    rcases hh with rfl | rfl <;> simp only [quarkLineD, hm] <;> exact ⟨_, rfl⟩
  have qInner (h : Fin 12) (hh : h = 0 ∨ h = 5 ∨ h = 8) :
      ∃ a b, quarkLineD t H η h = [(a, [k h]), (b, [.lT])] := by
    rcases hh with rfl | rfl | rfl <;> simp only [quarkLineD, hm] <;> exact ⟨_, _, rfl⟩
  obtain ⟨_, hq₂⟩ := qEnd 2 (Or.inl rfl)
  obtain ⟨_, hq₃⟩ := qEnd 3 (Or.inr rfl)
  obtain ⟨_, _, hq₀⟩ := qInner 0 (Or.inl rfl)
  obtain ⟨_, _, hq₅⟩ := qInner 5 (Or.inr (Or.inl rfl))
  obtain ⟨_, _, hq₈⟩ := qInner 8 (Or.inr (Or.inr rfl))
  have vCurrent (v : Fin 5) (hv : v = 1 ∨ v = 2) :
      ∃ a, vertexLineD t .momenta choice v = [(a, [p])] := by
    rcases hv with rfl | rfl <;> exact ⟨_, rfl⟩
  have vGluon (v : Fin 5) (hv : v = 3 ∨ v = 4) :
      ∃ a, vertexLineD t .momenta choice v = [(a, [.idx 10])] := by
    rcases hv with rfl | rfl <;> exact ⟨_, rfl⟩
  obtain ⟨_, hv₁⟩ := vCurrent 1 (Or.inl rfl)
  obtain ⟨_, hv₂⟩ := vCurrent 2 (Or.inr rfl)
  obtain ⟨_, hv₃⟩ := vGluon 3 (Or.inl rfl)
  obtain ⟨_, hv₄⟩ := vGluon 4 (Or.inr rfl)
  have hvct (h : Fin 12) : ctVertexLineD t H .momenta h = [] := by
    fin_cases h <;> rfl
  have hvtx (h : Fin 12) (v : Fin 5) (hv : (vertexCorrLeft (0 : Fin 1)).g.vtx h = v) :
      vertexLineD t .momenta choice ((vertexCorrLeft (0 : Fin 1)).g.vtx h) =
        vertexLineD t .momenta choice v := congrArg _ hv
  let terms (c c₁ c₂ c₃ c₄ c₅ c₆ c₇ : ℂ) : List (FTerm (Fin 4 → ℂ)) :=
    [(c, [p, k 8, .idx 10, k 5, p, k 0, .idx 10]),
     (c₁, [p, k 8, .idx 10, k 5, p, .lT, .idx 10]),
     (c₂, [p, k 8, .idx 10, .lT, p, k 0, .idx 10]),
     (c₃, [p, k 8, .idx 10, .lT, p, .lT, .idx 10]),
     (c₄, [p, .lT, .idx 10, k 5, p, k 0, .idx 10]),
     (c₅, [p, .lT, .idx 10, k 5, p, .lT, .idx 10]),
     (c₆, [p, .lT, .idx 10, .lT, p, k 0, .idx 10]),
     (c₇, [p, .lT, .idx 10, .lT, p, .lT, .idx 10])]
  obtain ⟨c, c₁, c₂, c₃, c₄, c₅, c₆, c₇, hmetric⟩ :
      ∃ c c₁ c₂ c₃ c₄ c₅ c₆ c₇, metric = terms c c₁ c₂ c₃ c₄ c₅ c₆ c₇ := by
    change ∃ c c₁ c₂ c₃ c₄ c₅ c₆ c₇, chainLineD t H η .momenta [2, 0, 5, 8, 3] choice =
      terms c c₁ c₂ c₃ c₄ c₅ c₆ c₇
    simp only [chainLineD, chainElemsD, List.reverse_cons, List.reverse_nil,
      List.nil_append, List.cons_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.foldr_cons, List.foldr_nil, hq₂, hq₃, hq₀, hq₅, hq₈, hvct, hvtx 3 2 rfl, hvtx 8 4 rfl,
      hvtx 5 1 rfl, hvtx 0 3 rfl, hv₁, hv₂, hv₃, hv₄, fmul, fsmul, fone,
      List.map_cons, List.map_nil]
    exact ⟨_, _, _, _, _, _, _, _, rfl⟩
  rw [hmetric]
  have hsuccess : (uncrossSplitEps FourD.nP FourD.nM FourD.e1 FourD.e2 4
      (terms c c₁ c₂ c₃ c₄ c₅ c₆ c₇)).isSome := by
    cbv
  obtain ⟨⟨w₀, w₁⟩, hr⟩ := Option.isSome_iff_exists.1 hsuccess
  rw [flatMatD_four_extra H hx _ hr]
  have hred : elimN 4 7 (c, [p, k 8, .idx 10, k 5, p, k 0, .idx 10]) =
      [(c * 2, [p, k 8, k 0, k 5, p]), (c * -2, [p, k 8, p, k 5, k 0]),
       (c * 2, [p, k 8, k 5, p, k 0]), (c * -(4 : ℂ), [p, k 8, k 5, p, k 0])] := rfl
  simp [terms, p, k, ltCount, Atom.isLT, hred, toWord, eval_wsum, Atom.vecOf, DiracWord.prod,
    rules_γ, Matrix.mul_sub, mul_assoc]
  module

end DISFact.GE
