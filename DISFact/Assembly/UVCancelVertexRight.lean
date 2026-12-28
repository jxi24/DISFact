import DISFact.Assembly.UVCancelVertexLeft
import DISFact.Assembly.UVCancelVertexRightRouting

/-!
# [R.15a.3.p3] The `T₁V`/`T₀T₁V` cancellation on `vertexRightQ a f`: term and chain layer (B62)

Mirror copy (route (R3), B62 "Stretch 14") of the `vertexLeftQ` items [R.15a.3.p3.h5p]–[R.15a.3.p3.h5y]
of `UVCancelVertexLeft.lean` with the line map vertexLeft → vertexRight. On `vertexRight` the chain
is target → `1` → `4` → `2` → `3` → target (half-edges `0, 5, 7, 10, 2`; antiquark graph: the
fermion-flow reverse `1, 3, 11, 8, 6`), `A₁ = {0, 3}` has the ends `0` (left) and `3` (right), and the
extra target projection of `T₀T₁V` sits on the lines `3`–`2` (half-edges `3`, `10`) and `3`–`4`
(`4`, `9`). The cut positions are `(0, 3)` (antiquark graph `(1, 4)`): the slices of the quark graph
are those of the antiquark `vertexLeft` graph and vice versa.
-/

namespace DISFact

open Filter MeasureTheory Set Topology

variable {nf : ℕ} {th : QCDTheory}

/-- **[R.15a.3.p3.h5zz80] Quark attachments on `vertexRightQ a f`** (mirror of [R.15a.3.p3.h5p]):
`A₀ = {0}` has the target ends `0` (line `0`–`1`, left) and `1` (line `0`–`3`, right); `A₁ = {0, 3}`
has `0` (left) and `3` (line `3`–`2`, right). The gluon end `4` of `A₁` is not quark-like. -/
theorem vertexRightQ_quarkAttach (a : Bool) (f : Fin th.nf) :
    quarkAttach (CtGraphs.vertexRightQ a f) {0} true = {0} ∧
      quarkAttach (CtGraphs.vertexRightQ a f) {0} false = {1} ∧
      quarkAttach (CtGraphs.vertexRightQ a f) {0, 3} true = {0} ∧
      quarkAttach (CtGraphs.vertexRightQ a f) {0, 3} false = {3} := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext h <;> fin_cases h <;>
    simp only [quarkAttach, Finset.mem_filter, CutGraph.attachments, Finset.mem_univ, true_and,
      Finset.mem_singleton, Finset.mem_insert] <;>
    cases a <;> simp [CutGraph.isQuarkLike, FieldKind.dual]

/-- **[R.15a.3.p3.h5zz80] The region terms of `{0}` and `{0, 3}` on `vertexRightQ a f`** (mirror of
[R.15a.3.p3.h5q]): single terms with coefficient `1` and pair projections `.quark 0 1` resp.
`.quark 0 3`. -/
theorem vertexRightQ_approxTerm (a : Bool) (f : Fin th.nf) (t : GE.Term (CtGraphs.vertexRightQ a f)) :
    approxTerm {0} t = Finsupp.single
      (addPair (.quark 0 1) (kGluonsExcept {0} ∅ (onShellHard (momProj {0} t)))) 1 ∧
    approxTerm {0, 3} t = Finsupp.single
      (addPair (.quark 0 3) (kGluonsExcept {0, 3} ∅ (onShellHard (momProj {0, 3} t)))) 1 := by
  obtain ⟨h1, h2, h3, h4⟩ := vertexRightQ_quarkAttach a f
  exact ⟨by simp only [approxTerm, h1, h2, Finset.toList_singleton],
    by simp only [approxTerm, h3, h4, Finset.toList_singleton]⟩

/-- **[R.15a.3.p3.h5zz80] The pair projections of `T₁V` and `T₀T₁V`** on `vertexRightQ a f` (mirror
of [R.15a.3.p3.h5r]): `T₁V` carries `.quark 0 3`, `T₀T₁V` keeps `.quark 0 1`. -/
theorem vertexRightQ_pairProj (a : Bool) (f : Fin th.nf)
    {b t₀ t₁ t₂ : GE.Term (CtGraphs.vertexRightQ a f)}
    (hb : b.pairProj = []) (h₀ : t₀ ∈ (approxTerm {0} b).support)
    (h₁ : t₁ ∈ (approxTerm {0, 3} b).support) (h₂ : t₂ ∈ (approxTerm {0, 3} t₀).support) :
    t₁.pairProj = [.quark 0 3] ∧ t₂.pairProj = [.quark 0 1] := by
  have e₀ := (vertexRightQ_approxTerm a f b).1
  have e₁ := (vertexRightQ_approxTerm a f b).2
  have e₂ := (vertexRightQ_approxTerm a f t₀).2
  rw [e₀, Finsupp.support_single_ne_zero _ one_ne_zero, Finset.mem_singleton] at h₀
  rw [e₁, Finsupp.support_single_ne_zero _ one_ne_zero, Finset.mem_singleton] at h₁
  rw [e₂, Finsupp.support_single_ne_zero _ one_ne_zero, Finset.mem_singleton] at h₂
  subst h₀ h₁ h₂
  have h0 : (addPair (.quark 0 1) (kGluonsExcept {0} ∅ (onShellHard (momProj {0} b)))).pairProj = [.quark 0 1] :=
    addPair_of_nil _ hb
  exact ⟨addPair_of_nil _ hb,
    (addPair_of_not_disjoint _ ((overlapsPair_of_single _ h0).trans (by cases a <;> rfl))).trans h0⟩

/-- **[R.15a.3.p3.h5zz80] `T₀T₁V` from `T₁V` on `vertexRightQ a f`** (mirror of [R.15a.3.p3.h5s]):
the two terms differ by the extra target projection `hardSub {0}` at vertex `3` and on the lines
`3`–`2` (half-edges `3`, `10`) and `3`–`4` (`4`, `9`), and by the pair projection. -/
theorem vertexRightQ_nested_term (a : Bool) (f : Fin th.nf)
    {b t₀ t₁ t₂ : GE.Term (CtGraphs.vertexRightQ a f)}
    (hb : b.pairProj = []) (h₀ : t₀ ∈ (approxTerm {0} b).support)
    (h₁ : t₁ ∈ (approxTerm {0, 3} b).support) (h₂ : t₂ ∈ (approxTerm {0, 3} t₀).support) :
    t₂ = { t₁ with
      vsub := fun v => if v = 3 then (hardSub b.route {0}).comp (t₁.vsub v) else t₁.vsub v
      lsub := fun h => if h ∈ ({3, 4, 9, 10} : Finset (Fin (CtGraphs.vertexRightQ a f).g.nH)) then
        (hardSub b.route {0}).comp (t₁.lsub h) else t₁.lsub h
      pairProj := [.quark 0 1] } := by
  have hc := hardSub_comp_hardSub_of_subset b.route {0} {0, 3}
    (by rw [CtGraphs.inflowLoops_vertexRightQ_targetVertex]; exact Finset.subset_univ _)
  have e₀ := (vertexRightQ_approxTerm a f b).1
  have e₁ := (vertexRightQ_approxTerm a f b).2
  have e₂ := (vertexRightQ_approxTerm a f t₀).2
  rw [e₀, Finsupp.support_single_ne_zero _ one_ne_zero, Finset.mem_singleton] at h₀
  rw [e₁, Finsupp.support_single_ne_zero _ one_ne_zero, Finset.mem_singleton] at h₁
  rw [e₂, Finsupp.support_single_ne_zero _ one_ne_zero, Finset.mem_singleton] at h₂
  subst h₀ h₁ h₂
  simp only [addPair, kGluonsExcept, onShellHard, momProj, hb, targetLoop]
  congr 1
  · funext v; fin_cases v <;> simp [← GE.MomSub.comp_assoc, hc]
  · funext h; fin_cases h <;> simp [← GE.MomSub.comp_assoc, hc]
  · funext h; cases a <;> fin_cases h <;> simp [hardAttach, FieldKind.dual]

/-- **[R.15a.3.p3.h5zz81] Unprojected chain of `vertexRightQ a f`** (mirror of [R.15a.3.p3.h5t]):
`0, 5, 7, 10, 2` on `vertexRight` (target → `1` → `4` → `2` → `3` → target) and its fermion-flow
reverse `1, 3, 11, 8, 6` on the antiquark graph. -/
theorem vertexRightQ_openChain (a : Bool) (f : Fin th.nf) (t : GE.Term (CtGraphs.vertexRightQ a f))
    (hp : t.pairProj = []) (hpdf : t.kin.pdf = none) :
    GE.openChain t = some (cond a [1, 3, 11, 8, 6] [0, 5, 7, 10, 2]) := by
  cases a <;>
  simp (config := {decide := true}) [GE.openChain, GE.hList, GE.walkQuark, GE.nextQuark,
    GE.findField, List.finRange_succ, List.find?, List.filter, hp, hpdf, FieldKind.dual]

/-- **[R.15a.3.p3.h5zz81] The two pre-integrands on `vertexRightQ a f`** (mirror of
[R.15a.3.p3.h5u]): `T₁V` (projection `.quark 0 3`, cut positions `(0, 3)` on `vertexRight`, `(1, 4)`
on the reversed chain of the antiquark graph) by the nested form [GE.E26e], `T₀T₁V` (projection
`.quark 0 1` on the target lines) by the target-line form [GE.E26d]. -/
theorem vertexRightQ_preIntegrandD (a : Bool) (f : Fin th.nf)
    {b t₀ t₁ t₂ : GE.Term (CtGraphs.vertexRightQ a f)}
    (hb : b.pairProj = []) (hpdf : b.kin.pdf = none) (h₀ : t₀ ∈ (approxTerm {0} b).support)
    (h₁ : t₁ ∈ (approxTerm {0, 3} b).support) (h₂ : t₂ ∈ (approxTerm {0, 3} t₀).support)
    (H : GE.HardSplit (CtGraphs.vertexRightQ a f)) (η : ℝ) (d : ℂ) :
    GE.preIntegrandD t₁ H η d =
        GE.preIntegrandPPN t₁ H η d (cond a [1, 3, 11, 8, 6] [0, 5, 7, 10, 2]) 0 ∧
      GE.preIntegrandD t₂ H η d =
        GE.preIntegrandPPT t₂ H η d (cond a [1, 3, 11, 8, 6] [0, 5, 7, 10, 2]) 0 := by
  obtain ⟨p1, p2⟩ := vertexRightQ_pairProj a f hb h₀ h₁ h₂
  obtain ⟨-, -, k0, -⟩ := approxTerm_support_fields {0} b t₀ h₀
  obtain ⟨-, -, k1, -⟩ := approxTerm_support_fields {0, 3} b t₁ h₁
  obtain ⟨-, -, k2, -⟩ := approxTerm_support_fields {0, 3} t₀ t₂ h₂
  have hc := vertexRightQ_openChain a f b hb hpdf
  have hc1 : GE.openChain { t₁ with pairProj := [] } =
      some (cond a [1, 3, 11, 8, 6] [0, 5, 7, 10, 2]) :=
    (GE.openChain_congr _ b hb.symm (by simp [k1])).trans hc
  have hc2 : GE.openChain { t₂ with pairProj := [] } =
      some (cond a [1, 3, 11, 8, 6] [0, 5, 7, 10, 2]) :=
    (GE.openChain_congr _ b hb.symm (by simp [k2, k0])).trans hc
  have hT : (List.finRange (CtGraphs.vertexRightQ a f).g.nV).find?
      (fun v => (CtGraphs.vertexRightQ a f).g.kind v == .target) = some 0 := by
    simp (config := {decide := true}) [List.finRange_succ]
  have hcut : GE.pairCuts (Γ := CtGraphs.vertexRightQ a f) (cond a [1, 3, 11, 8, 6] [0, 5, 7, 10, 2])
      [.quark 0 3] = some [cond a (1, 4) (0, 3)] := by
    rw [GE.pairCuts_singleton]
    cases a <;> rfl
  have hpc1 : GE.pairChain t₁ = some (cond a [1, 3, 11, 8, 6] [0, 5, 7, 10, 2]) :=
    GE.pairChain_of_pairCuts _ _ _ hc1 (p1 ▸ hcut)
  have hon2 : GE.pairOnTargets (Γ := CtGraphs.vertexRightQ a f)
      (cond a [1, 3, 11, 8, 6] [0, 5, 7, 10, 2]) [.quark 0 1] = true := by
    cases a <;> rfl
  have hpc2 : GE.pairChain t₂ = some (cond a [1, 3, 11, 8, 6] [0, 5, 7, 10, 2]) := by
    simp only [GE.pairChain, p2, hc2, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
      hon2, Bool.true_or]
  have hoff : GE.pairOnTargets (Γ := CtGraphs.vertexRightQ a f)
      (cond a [1, 3, 11, 8, 6] [0, 5, 7, 10, 2]) t₁.pairProj = false := by
    rw [p1]; cases a <;> rfl
  constructor
  · rw [GE.preIntegrandD_eq_PPD t₁ (by rw [k1, hpdf]) (by simp [p1])]
    exact GE.preIntegrandPPD_of_not_pairOnTargets _ _ _ hpc1 hT hoff H η d
  · rw [GE.preIntegrandD_eq_PPD t₂ (by rw [k2, k0, hpdf]) (by simp [p2])]
    exact GE.preIntegrandPPD_of_pairOnTargets _ _ _ hpc2 hT (p2 ▸ hon2) H η d

/-- **[R.15a.3.p3.h5zz82] Line and vertex momenta of `T₀T₁V` from `T₁V`** on `vertexRightQ a f`
(mirror of [R.15a.3.p3.h5v]): on the half-edges `3`, `10` (line `3`–`2`), `4`, `9` (gluon `3`–`4`)
and at vertex `3` the momenta of `T₀T₁V` are those of `T₁V` after `hardSub {0}`; all others agree. -/
theorem vertexRightQ_nested_moms (a : Bool) (f : Fin th.nf)
    {b t₀ t₁ t₂ : GE.Term (CtGraphs.vertexRightQ a f)}
    (hb : b.pairProj = []) (h₀ : t₀ ∈ (approxTerm {0} b).support)
    (h₁ : t₁ ∈ (approxTerm {0, 3} b).support) (h₂ : t₂ ∈ (approxTerm {0, 3} t₀).support)
    (h : Fin (CtGraphs.vertexRightQ a f).g.nH) (ℓ : GE.FullLoop (CtGraphs.vertexRightQ a f)) :
    t₂.propMom h ℓ = (if h ∈ ({3, 4, 9, 10} : Finset (Fin (CtGraphs.vertexRightQ a f).g.nH)) then
        GE.lineMomentum t₁.route t₁.kin.q h ((hardSub b.route {0}).apply ((t₁.lsub h).apply ℓ))
      else t₁.propMom h ℓ) ∧
    t₂.vertexMom h ℓ = (if (CtGraphs.vertexRightQ a f).g.vtx h = 3 then
        GE.lineMomentum t₁.route t₁.kin.q h
          ((hardSub b.route {0}).apply ((t₁.vsub ((CtGraphs.vertexRightQ a f).g.vtx h)).apply ℓ))
      else t₁.vertexMom h ℓ) := by
  have e := vertexRightQ_nested_term a f hb h₀ h₁ h₂
  constructor
  · rw [e]
    simp only [GE.Term.propMom]
    split_ifs <;> simp [*, GE.MomSub.apply_comp]
  · rw [e]
    simp only [GE.Term.vertexMom]
    split_ifs <;> simp [*, GE.MomSub.apply_comp]

/-- **[R.15a.3.p3.h5zz83] The two pieces of `T₁V`** on the chain of `vertexRightQ a f` (mirror of
[R.15a.3.p3.h5w]): on `vertexRight` (cut `(0, 3)`) the hard piece `E[3..7]` and the outer piece
`E[0..2] γ⁺ E[8..8]`; on the antiquark graph (cut `(1, 4)`) `E[1..5]` and `E[0..0] γ⁺ E[6..8]`
(the slices of [R.15a.3.p3.h5w] with the flavours swapped). -/
theorem vertexRightQ_pairPieceLines (a : Bool) (f : Fin th.nf) (t : GE.Term (CtGraphs.vertexRightQ a f))
    (H : GE.HardSplit (CtGraphs.vertexRightQ a f)) (η : ℝ) (pm : GE.PhotonMode)
    (ch : List (Fin (CtGraphs.vertexRightQ a f).g.nH × (ℂ × GE.GEnd × GE.GEnd))) :
    GE.pairPieceLines t H η pm (cond a [1, 3, 11, 8, 6] [0, 5, 7, 10, 2]) [cond a (1, 4) (0, 3)] ch =
      [(GE.elemSlice (GE.chainElemsD t H η pm (cond a [1, 3, 11, 8, 6] [0, 5, 7, 10, 2]) ch) (cond a 1 3) (cond a 5 7)).foldr GE.fmul GE.fone,
        GE.fmul ((GE.elemSlice (GE.chainElemsD t H η pm (cond a [1, 3, 11, 8, 6] [0, 5, 7, 10, 2]) ch) 0 (cond a 0 2)).foldr
            GE.fmul GE.fone)
          (GE.fmul GE.gPlusLine
            ((GE.elemSlice (GE.chainElemsD t H η pm (cond a [1, 3, 11, 8, 6] [0, 5, 7, 10, 2]) ch) (cond a 6 8) 8).foldr
              GE.fmul GE.fone))] := by
  cases a <;> rfl

/-- **[R.15a.3.p3.h5zz83] The hard line of `T₀T₁V`** on the chain of `vertexRightQ a f` (mirror of
[R.15a.3.p3.h5x]): `E[1..7]` times the choice's coefficients. -/
theorem vertexRightQ_pairHardLineD (a : Bool) (f : Fin th.nf) (t : GE.Term (CtGraphs.vertexRightQ a f))
    (H : GE.HardSplit (CtGraphs.vertexRightQ a f)) (η : ℝ) (pm : GE.PhotonMode)
    (ch : List (Fin (CtGraphs.vertexRightQ a f).g.nH × (ℂ × GE.GEnd × GE.GEnd))) :
    GE.pairHardLineD t H η pm (cond a [1, 3, 11, 8, 6] [0, 5, 7, 10, 2]) ch =
      GE.fsmul (ch.map fun e => e.2.1).prod
        ((GE.elemSlice (GE.chainElemsD t H η pm (cond a [1, 3, 11, 8, 6] [0, 5, 7, 10, 2]) ch) 1 7).foldr GE.fmul GE.fone) := by
  cases a <;> rfl

/-- **[R.15a.3.p3.h5zz84] The common factors of `T₁V` and `T₀T₁V`** on `vertexRightQ a f` (mirror of
[R.15a.3.p3.h5y]): the vertex lines [GE.E23] and the quark lines [GE.E22] of the chain half-edges
other than the line `3`–`2` agree: `0`, `5`, `7`, `2` on `vertexRight`, `1`, `6`, `8`, `11` on the
antiquark graph (lines `0`–`1`, `1`–`4`, `4`–`2`, `3`–`0`). -/
theorem vertexRightQ_common_factors (a : Bool) (f : Fin th.nf)
    {b t₀ t₁ t₂ : GE.Term (CtGraphs.vertexRightQ a f)}
    (hb : b.pairProj = []) (h₀ : t₀ ∈ (approxTerm {0} b).support)
    (h₁ : t₁ ∈ (approxTerm {0, 3} b).support) (h₂ : t₂ ∈ (approxTerm {0, 3} t₀).support)
    (H : GE.HardSplit (CtGraphs.vertexRightQ a f)) (η : ℝ) (hres : ∀ e, t₁.res e = none) :
    (∀ pm ch v, GE.vertexLineD t₂ pm ch v = GE.vertexLineD t₁ pm ch v) ∧
      ∀ ho ∈ (cond a {1, 6, 8, 11} {0, 2, 5, 7} : Finset (Fin (CtGraphs.vertexRightQ a f).g.nH)),
        GE.quarkLineD t₂ H η ho = GE.quarkLineD t₁ H η ho := by
  have e := vertexRightQ_nested_term a f hb h₀ h₁ h₂
  refine ⟨fun pm ch v => by rw [e]; rfl, fun ho hho => ?_⟩
  cases a <;>
  · simp only [Bool.cond_true, Bool.cond_false, Finset.mem_insert, Finset.mem_singleton] at hho
    rcases hho with rfl | rfl | rfl | rfl <;> rw [e] <;> simp only [GE.quarkLineD, hres] <;> rfl

end DISFact
