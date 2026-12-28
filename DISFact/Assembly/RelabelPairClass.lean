import DISFact.Assembly.RelabelPairList
import DISFact.Assembly.RelabelTermEval
import DISFact.Assembly.RelabelVertexFacts
import DISFact.Assembly.UVCancelVertexLeftRemQ
import DISFact.Assembly.UVCancelVertexRightRouting

/-!
# [R.15a.3.p2.v64]–[R.15a.3.p2.v67] The class of region terms on the vertex skeletons (V6)

`PairClass`: the terms of a graph with one gluon line and one open chain that the pre-integrand
transport [R.15a.3.p2.v59x], [R.15a.3.p2.v63] covers. It contains the base term and is stable under
[RG.11.d8] `approxTerm`; so [R.15a.3.p2.v58] gives the structural transport `hterm` of
[R.15a.3.p2.v57] on `vertexLeftQ a f` and `vertexRightQ a f`.
-/

namespace DISFact

open GE CtGraphs

namespace GE

variable {nf : ℕ} {Γ : CutGraph nf} {σV : Equiv.Perm (Fin Γ.g.nV)} {σH : Equiv.Perm (Fin Γ.g.nH)}

/-- **[R.15a.3.p2.v64] The class of terms** of a graph with target `vT` and gluon line `r`: no
residue rule, one substitution on the gluon line, no transverse numerator, no K-mark at `r`, blob
argument and target vertex untouched, and at most one pair projection, a quark one from `Q`. -/
structure PairClass (Q : Fin Γ.g.nH → Fin Γ.g.nH → Prop) (vT : Fin Γ.g.nV) (r : Fin Γ.g.nH)
    (u : Term Γ) : Prop where
  res : ∀ h, u.res h = none
  lsub : u.lsub (Γ.g.pair r) = u.lsub r
  gnum : ∀ h, u.gnum h ≠ .transverse
  mark : u.gnum r ≠ .kGluon
  blob : u.blobMap = none
  vsub : u.vsub vT = MomSub.id Γ
  proj : u.pairProj = [] ∨ ∃ a b, Q a b ∧ u.pairProj = [.quark a b]

/-- **[R.15a.3.p2.v64a]** The base term with any UV subtractions is in the class. -/
theorem PairClass.base (Q : Fin Γ.g.nH → Fin Γ.g.nH → Prop) (vT : Fin Γ.g.nV) (r : Fin Γ.g.nH)
    (k : Kin nf) (R : MomentumRouting Γ) (us : List (UVSub Γ)) :
    PairClass Q vT r { Term.base k R with uvSub := us } where
  res _ := rfl
  lsub := rfl
  gnum _ := by simp [Term.base]
  mark := by simp [Term.base]
  blob := rfl
  vsub := rfl
  proj := .inl rfl

/-- **[R.15a.3.p2.v64b]** The class is stable under the approximation with a quark pair projection
[RG.11.d8] for a collinear set `A` that contains the target and not the `H` end `r`, if `u` has no
pair projection or one that shares a line with the new pair.
Old → new (B137 (A), lead 2026-12-27): added the hypothesis `hov`. Without it the nested term carries
two projections ([RG.11.d7]); see [R.15a.3.p2.v69a] for the class without a condition on them. -/
theorem PairClass.approx {Q : Fin Γ.g.nH → Fin Γ.g.nH → Prop} {vT : Fin Γ.g.nV} {r : Fin Γ.g.nH}
    {u : Term Γ} (h : PairClass Q vT r u) {A : Finset (Fin Γ.g.nV)} (hT : vT ∈ A)
    (hr : r ∉ hardAttach Γ A) {a b : Fin Γ.g.nH} (hQ : Q a b)
    (hov : u.pairProj = [] ∨ overlapsPair (.quark a b) u = true) :
    PairClass Q vT r (addPair (.quark a b) (kGluonsExcept A ∅ (onShellHard (momProj A u)))) where
  res := h.res
  lsub := by
    simp only [addPair, kGluonsExcept, onShellHard, momProj, Γ.g.pair_invol, h.lsub]
    exact if_congr and_comm rfl rfl
  gnum x := by
    simp only [addPair, kGluonsExcept, onShellHard, momProj]
    split_ifs
    · simp
    · exact h.gnum x
  mark := by
    simp only [addPair, kGluonsExcept, onShellHard, momProj, hr, false_and, if_false]
    exact h.mark
  blob := h.blob
  vsub := by
    simp only [addPair, kGluonsExcept, onShellHard, momProj, hT, if_true]
    exact h.vsub
  proj := by
    refine .inr ?_
    rcases hov with h0 | hov
    · exact ⟨a, b, hQ, addPair_of_nil _ h0⟩
    · rcases h.proj with h0 | ⟨a', b', hQ', h0⟩
      · exact ⟨a, b, hQ, addPair_of_nil _ h0⟩
      · exact ⟨a', b', hQ', (addPair_of_not_disjoint _ hov).trans h0⟩

/-- **[R.15a.3.p2.v69] The class of terms** [R.15a.3.p2.v64] without the condition on the pair projections. -/
structure PairListClass (vT : Fin Γ.g.nV) (r : Fin Γ.g.nH) (u : Term Γ) : Prop where
  res : ∀ h, u.res h = none
  lsub : u.lsub (Γ.g.pair r) = u.lsub r
  gnum : ∀ h, u.gnum h ≠ .transverse
  mark : u.gnum r ≠ .kGluon
  blob : u.blobMap = none
  vsub : u.vsub vT = MomSub.id Γ

/-- **[R.15a.3.p2.v69]** The base term with any UV subtractions is in the class. -/
theorem PairListClass.base (vT : Fin Γ.g.nV) (r : Fin Γ.g.nH) (k : Kin nf) (R : MomentumRouting Γ)
    (us : List (UVSub Γ)) : PairListClass vT r { Term.base k R with uvSub := us } where
  res _ := rfl
  lsub := rfl
  gnum _ := by simp [Term.base]
  mark := by simp [Term.base]
  blob := rfl
  vsub := rfl

/-- **[R.15a.3.p2.v69a]** The class is stable under the approximation [RG.11.d8] with any pair projection, for a
collinear set `A` that contains the target and not the `H` end `r`. -/
theorem PairListClass.approx {vT : Fin Γ.g.nV} {r : Fin Γ.g.nH} {u : Term Γ} (h : PairListClass vT r u)
    {A : Finset (Fin Γ.g.nV)} (hT : vT ∈ A) (hr : r ∉ hardAttach Γ A) (p : PairProj Γ) :
    PairListClass vT r (addPair p (kGluonsExcept A ∅ (onShellHard (momProj A u)))) where
  res := h.res
  lsub := by
    simp only [addPair, kGluonsExcept, onShellHard, momProj, Γ.g.pair_invol, h.lsub]
    exact if_congr and_comm rfl rfl
  gnum x := by
    simp only [addPair, kGluonsExcept, onShellHard, momProj]
    split_ifs
    · simp
    · exact h.gnum x
  mark := by
    simp only [addPair, kGluonsExcept, onShellHard, momProj, hr, false_and, if_false]
    exact h.mark
  blob := h.blob
  vsub := by
    simp only [addPair, kGluonsExcept, onShellHard, momProj, hT, if_true]
    exact h.vsub

/-- **[R.15a.3.p2.v64c]** On the relabelled graph, a term of the approximation [RG.11.d8] pulls back
to the approximated pulled-back term, if `A` has one quark attachment on each side. -/
theorem unrelabel_of_mem_approxTerm {A : Finset (Fin Γ.g.nV)} {a b : Fin Γ.g.nH}
    (hL : quarkAttach Γ A true = {a}) (hR : quarkAttach Γ A false = {b})
    {t t' : Term (Γ.relabel σV σH)}
    (ht : t' ∈ (approxTerm (Γ := Γ.relabel σV σH) (A.map σV.toEmbedding) t).support) :
    t'.unrelabel =
      addPair (.quark a b) (kGluonsExcept A ∅ (onShellHard (momProj A t.unrelabel))) := by
  have hL' : quarkAttach (Γ.relabel σV σH) (A.map σV.toEmbedding) true = {σH a} := by
    rw [quarkAttach_relabel, hL, Finset.map_singleton]; rfl
  have hR' : quarkAttach (Γ.relabel σV σH) (A.map σV.toEmbedding) false = {σH b} := by
    rw [quarkAttach_relabel, hR, Finset.map_singleton]; rfl
  rw [approxTerm_eq_quark _ t hL' hR'] at ht
  obtain rfl := Finset.mem_singleton.mp (Finsupp.support_single_subset ht)
  have hk := kGluonsExcept_unrelabel A ∅
    (onShellHard (momProj (Γ := Γ.relabel σV σH) (A.map σV.toEmbedding) t))
  erw [Finset.map_empty] at hk
  exact (addPair_unrelabel _ _).trans (congrArg₂ addPair (PairProj.unrelabel_quark a b)
    (hk.trans (congrArg (kGluonsExcept A ∅) ((onShellHard_unrelabel _).trans
      (congrArg onShellHard (momProj_unrelabel A t))))))

/-- **[R.15a.3.p2.v65a]** A pair projection whose pull-back is `.quark a b`. -/
theorem PairProj.eq_of_unrelabel_quark {p : PairProj (Γ.relabel σV σH)} {a b : Fin Γ.g.nH}
    (h : p.unrelabel = .quark a b) : p = .quark (σH a) (σH b) := by
  cases p with
  | gluon x y => cases h
  | quark x y =>
    injection h with h1 h2
    subst h1 h2
    exact congrArg₂ PairProj.quark (σH.apply_symm_apply x).symm (σH.apply_symm_apply y).symm

/-- **[R.15a.3.p2.v65] `hpre` on the class:** the pre-integrand [GE.E26] of a term whose pull-back
is in [R.15a.3.p2.v64] transports, if the projections of `Q` are in the scope of [GE.E24u]. -/
theorem PairClass.preIntegrandD {Q : Fin Γ.g.nH → Fin Γ.g.nH → Prop} {vT : Fin Γ.g.nV}
    {r : Fin Γ.g.nH} {hs : List (Fin Γ.g.nH)} (hG : OneGluonChain Γ vT r hs)
    (hQ : ∀ a b, Q a b →
      (pairOnTargets hs [.quark a b] || (pairCuts hs [.quark a b]).isSome) = true)
    {t : Term (Γ.relabel σV σH)} (h : PairClass Q vT r t.unrelabel) (hpdf : t.kin.pdf = none)
    (H : HardSplit (Γ.relabel σV σH)) (hx : H.extra = true) (η : ℝ) (d : ℂ) :
    GE.preIntegrandD t H η d = GE.preIntegrandD t.unrelabel H.unrelabel η d := by
  have hf : FlipTerm t r := by
    refine ⟨fun x => ?_, h.lsub, h.gnum, fun hm => h.mark hm.1⟩
    obtain ⟨y, rfl⟩ := σH.surjective x
    exact Option.map_eq_none_iff.mp (h.res y)
  have hb : t.blobMap = none := Option.map_eq_none_iff.mp h.blob
  rcases h.proj with h0 | ⟨a, b, hab, h0⟩
  · exact preIntegrandD_unrelabel_oneGluon t hG hf hpdf (List.map_eq_nil_iff.mp h0) hb h.vsub H hx
      η d
  · obtain ⟨p, hp, hp'⟩ := List.map_eq_singleton_iff.mp h0
    exact preIntegrandD_unrelabel_oneGluon_pair t hG hf hpdf
      (hp.trans (congrArg (fun q => [q]) (PairProj.eq_of_unrelabel_quark hp'))) (hQ a b hab) hb
      h.vsub H hx η d

/-- **[R.15a.3.p2.v69b] `hpre` on the class:** the pre-integrand [GE.E26] of a term whose pull-back is in
[R.15a.3.p2.v69] transports, whatever pair projections it carries ([R.15a.3.p2.v68]). -/
theorem PairListClass.preIntegrandD {vT : Fin Γ.g.nV} {r : Fin Γ.g.nH} {hs : List (Fin Γ.g.nH)}
    (hG : OneGluonChain Γ vT r hs) {t : Term (Γ.relabel σV σH)} (h : PairListClass vT r t.unrelabel)
    (hpdf : t.kin.pdf = none) (H : HardSplit (Γ.relabel σV σH)) (hx : H.extra = true) (η : ℝ) (d : ℂ) :
    GE.preIntegrandD t H η d = GE.preIntegrandD t.unrelabel H.unrelabel η d := by
  have hf : FlipTerm t r := by
    refine ⟨fun x => ?_, h.lsub, h.gnum, fun hm => h.mark hm.1⟩
    obtain ⟨y, rfl⟩ := σH.surjective x
    exact Option.map_eq_none_iff.mp (h.res y)
  have hb : t.blobMap = none := Option.map_eq_none_iff.mp h.blob
  by_cases h0 : t.pairProj = []
  · exact preIntegrandD_unrelabel_oneGluon t hG hf hpdf h0 hb h.vsub H hx η d
  · exact preIntegrandD_unrelabel_oneGluon_list t hG hf hpdf h0 hb h.vsub H hx η d

end GE

/-- **[R.15a.3.p2.v66] `hterm` of [R.15a.3.p2.v57] from finite checks:** the structural transport of
the remainder UV value for a well-formed graph with one cut line and one gluon line on one open
chain, whose regions each contain the target, have one quark attachment per side of the cut, in the
scope of [GE.E24u], and attach no gluon at the `H` end `r`. -/
theorem remainderUVValueDAt_unrelabel_oneGluon (D : DimReg) (th : QCDTheory)
    (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf) (Γ : CutGraph th.nf)
    (hwf : Γ.g.WellFormed) {vT : Fin Γ.g.nV} {r : Fin Γ.g.nH} {hs : List (Fin Γ.g.nH)}
    (hG : OneGluonChain Γ vT r hs)
    (hreg : ∀ R : Region Γ, vT ∈ R.A ∧ r ∉ hardAttach Γ R.A ∧ ∃ a b,
      quarkAttach Γ R.A true = {a} ∧ quarkAttach Γ R.A false = {b} ∧
      (pairOnTargets hs [.quark a b] || (pairCuts hs [.quark a b]).isSome) = true)
    {c : Fin Γ.g.nH} (hc : GE.cutReps (Γ := Γ) = [c]) (hct : GE.hasCt (Γ := Γ) = false)
    (σV : Equiv.Perm (Fin Γ.g.nV)) (σH : Equiv.Perm (Fin Γ.g.nH)) (i : StructFn) (x Q μr : ℝ)
    (R' : GE.MomentumRouting (Γ.relabel σV σH))
    (hins : GE.onShellInsertion (GE.Term.base (GE.disKin th ct T i x Q μr) R'.unrelabel) = false) :
    remainderUVValueDAt D th ct T (Γ.relabel σV σH) i x Q μr R' =
      remainderUVValueDAt D th ct T Γ i x Q μr R'.unrelabel := by
  refine remainderUVValueDAt_unrelabel_of_pre D th ct T Γ hwf σV σH i x Q μr R' hc hct hins
    (fun t => t.kin.pdf = none ∧ PairListClass vT r t.unrelabel)
    ⟨rfl, PairListClass.base vT r _ R'.unrelabel _⟩ ?_ ?_
  · rintro R t ⟨hk, ht⟩ t' ht'
    obtain ⟨R, rfl⟩ := (CutGraph.relabelIso Γ σV σH).regionIso.surjective R
    obtain ⟨hT, hr, a, b, hL, hR, -⟩ := hreg R
    have hu := unrelabel_of_mem_approxTerm (σV := σV) (σH := σH) hL hR (t := t) (t' := t') ht'
    refine ⟨(congrArg GE.Kin.pdf (approxTerm_support_fields _ t t' ht').2.2.1).trans hk, ?_⟩
    rw [hu]
    exact ht.approx hT hr _
  · rintro t ⟨hk, ht⟩ u L lsq η d
    exact ht.preIntegrandD hG hk ⟨Pi.single u 1, L, lsq, true⟩ rfl η d

/-- **[R.15a.3.p2.v66a]** The regions of `vertexLeftQ a f` satisfy the checks of
[R.15a.3.p2.v66]: `{0}` with projection `.quark 0 1` on the target lines, `{0, 3}` with `.quark 2 1`
on the chain. -/
theorem vertexLeftQ_region_checks {th : QCDTheory} (a : Bool) (f : Fin th.nf)
    (R : Region (vertexLeftQ a f)) :
    (0 : Fin 5) ∈ R.A ∧ (4 : Fin 12) ∉ hardAttach (vertexLeftQ a f) R.A ∧
      ∃ x y : Fin 12, quarkAttach (vertexLeftQ a f) R.A true = {x} ∧
        quarkAttach (vertexLeftQ a f) R.A false = {y} ∧
        (pairOnTargets (Γ := vertexLeftQ a f) (cond a [1, 11, 8, 6, 3] [0, 2, 5, 7, 10])
            [.quark x y] ||
          (pairCuts (Γ := vertexLeftQ a f) (cond a [1, 11, 8, 6, 3] [0, 2, 5, 7, 10])
            [.quark x y]).isSome) = true := by
  obtain ⟨h1, h2, h3, h4⟩ := vertexLeftQ_quarkAttach a f
  rcases vertexLeftQ_region_A a f R with h | h <;> rw [h]
  · refine ⟨by simp, by simp [hardAttach], 0, 1, h1, h2, ?_⟩
    cases a <;> rfl
  · refine ⟨by simp, by simp [hardAttach], 2, 1, h3, h4, ?_⟩
    cases a <;> simp (config := {decide := true}) [pairOnTargets, pairCuts, pairPos, pairFlow,
      pairPosAt, pairNested, FieldKind.dual, List.idxOf_cons]

/-- **[R.15a.3.p2.v66b]** The regions of `vertexRightQ a f` satisfy the checks of
[R.15a.3.p2.v66]: `{0}` with `.quark 0 1`, `{0, 3}` with `.quark 0 3`. -/
theorem vertexRightQ_region_checks {th : QCDTheory} (a : Bool) (f : Fin th.nf)
    (R : Region (vertexRightQ a f)) :
    (0 : Fin 5) ∈ R.A ∧ (4 : Fin 12) ∉ hardAttach (vertexRightQ a f) R.A ∧
      ∃ x y : Fin 12, quarkAttach (vertexRightQ a f) R.A true = {x} ∧
        quarkAttach (vertexRightQ a f) R.A false = {y} ∧
        (pairOnTargets (Γ := vertexRightQ a f) (cond a [1, 3, 11, 8, 6] [0, 5, 7, 10, 2])
            [.quark x y] ||
          (pairCuts (Γ := vertexRightQ a f) (cond a [1, 3, 11, 8, 6] [0, 5, 7, 10, 2])
            [.quark x y]).isSome) = true := by
  obtain ⟨h1, h2, h3, h4⟩ := vertexRightQ_quarkAttach a f
  have hA : R.A = ({0} : Finset (Fin 5)) ∨ R.A = ({0, 3} : Finset (Fin 5)) := by
    have hsub : R.A ⊆ ({0, 3} : Finset (Fin 5)) := fun v hv =>
      GE.vertexRightQ_regionUnion_subset a f ((CutGraph.mem_regionUnion v).2 ⟨R, hv⟩)
    have h0 : (0 : Fin 5) ∈ R.A := R.2.target_mem 0 rfl
    have hp : ({0, 3} : Finset (Fin 5)).powerset = {∅, {0}, {3}, {0, 3}} := by decide
    have hS : R.A ∈ ({0, 3} : Finset (Fin 5)).powerset := Finset.mem_powerset.mpr hsub
    rw [hp] at hS
    simp only [Finset.mem_insert, Finset.mem_singleton] at hS
    rcases hS with h | h | h | h
    · rw [h] at h0; simp at h0
    · exact Or.inl h
    · rw [h] at h0; simp at h0
    · exact Or.inr h
  rcases hA with h | h <;> rw [h]
  · refine ⟨by simp, by simp [hardAttach], 0, 1, h1, h2, ?_⟩
    cases a <;> rfl
  · refine ⟨by simp, by simp [hardAttach], 0, 3, h3, h4, ?_⟩
    cases a <;> simp (config := {decide := true}) [pairOnTargets, pairCuts, pairPos, pairFlow,
      pairPosAt, pairNested, FieldKind.dual, List.idxOf_cons]

/-- **[R.15a.3.p2.v67a]** With two loops, the loop coefficients of the lines are not all multiples of
one vector (the coordinate half-edges carry two different unit vectors). -/
theorem GE.MomentumRouting.not_all_multiple {nf : ℕ} {Γ : CutGraph nf} (R : GE.MomentumRouting Γ)
    {j₀ j₁ : Fin Γ.g.loops} (hne : j₀ ≠ j₁) (κ : Fin Γ.g.loops → ℤ)
    (h : ∀ e, ∃ n : ℤ, ∀ j, R.loopCoeff e j = n * κ j) : False := by
  obtain ⟨m, hm⟩ := h (R.coord j₀)
  obtain ⟨n, hn⟩ := h (R.coord j₁)
  have h00 := hm j₀
  have h01 := hm j₁
  have h11 := hn j₁
  rw [R.coord_loop, Pi.single_eq_same] at h00 h11
  rw [R.coord_loop, Pi.single_eq_of_ne hne.symm] at h01
  rcases mul_eq_zero.mp h01.symm with h | h
  · rw [h, zero_mul] at h00; exact one_ne_zero h00
  · rw [h, mul_zero] at h11; exact one_ne_zero h11

section OnShell

variable {nf : ℕ}

/-- **[R.15a.3.p2.v67b]** All line momenta of `vertexLeftQ a f` from two of them, for any routing. -/
theorem vertexLeftQ_loopCoeff_table (a : Bool) (f : Fin nf) (R : GE.MomentumRouting (vertexLeftQ a f))
    (j : Fin (vertexLeftQ a f).g.loops) :
    R.loopCoeff 0 j = R.loopCoeff 7 j ∧
      R.loopCoeff 1 j = -R.loopCoeff 7 j ∧
      R.loopCoeff 2 j = R.loopCoeff 2 j ∧
      R.loopCoeff 3 j = -R.loopCoeff 7 j ∧
      R.loopCoeff 4 j = R.loopCoeff 7 j - R.loopCoeff 2 j ∧
      R.loopCoeff 5 j = R.loopCoeff 2 j ∧
      R.loopCoeff 6 j = -R.loopCoeff 2 j ∧
      R.loopCoeff 7 j = R.loopCoeff 7 j ∧
      R.loopCoeff 8 j = -R.loopCoeff 2 j ∧
      R.loopCoeff 9 j = R.loopCoeff 2 j - R.loopCoeff 7 j ∧
      R.loopCoeff 10 j = R.loopCoeff 7 j ∧
      R.loopCoeff 11 j = -R.loopCoeff 7 j := by
  have e0 := congrFun (R.cons_loop 0) j
  have e1 := congrFun (R.cons_loop 1) j
  have e2 := congrFun (R.cons_loop 2) j
  have e3 := congrFun (R.cons_loop 3) j
  have e4 := congrFun (R.cons_loop 4) j
  have p0 := congrFun (R.pair_loop 0) j
  have p1 := congrFun (R.pair_loop 1) j
  have p2 := congrFun (R.pair_loop 2) j
  have p3 := congrFun (R.pair_loop 3) j
  have p4 := congrFun (R.pair_loop 4) j
  have p5 := congrFun (R.pair_loop 5) j
  have p6 := congrFun (R.pair_loop 6) j
  have p7 := congrFun (R.pair_loop 7) j
  have p8 := congrFun (R.pair_loop 8) j
  have p9 := congrFun (R.pair_loop 9) j
  have p10 := congrFun (R.pair_loop 10) j
  have p11 := congrFun (R.pair_loop 11) j
  simp (config := {decide := true}) [FGraph.halfEdgesAt, Finset.sum_filter, Fin.sum_univ_succ]
    at e0 e1 e2 e3 e4
  simp at p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

/-- **[R.15a.3.p2.v67c]** In no routing is a triangle line of `vertexLeftQ a f` a multiple of the cut line. -/
theorem vertexLeftQ_not_multiple (a : Bool) (f : Fin nf) (R : GE.MomentumRouting (vertexLeftQ a f)) (s : ℤ)
    (hs : ∀ j, R.loopCoeff 2 j = s * R.loopCoeff 7 j) : False := by
  have hA := vertexLeftQ_loopCoeff_table a f R
  refine GE.MomentumRouting.not_all_multiple R (j₀ := ⟨0, by simp [FGraph.loops]⟩)
    (j₁ := ⟨1, by simp [FGraph.loops]⟩) (fun h => absurd (congrArg Fin.val h) (by simp))
    (R.loopCoeff 7) fun h => ?_
  fin_cases h
  · exact ⟨1, fun j => by
      obtain ⟨t0, -, -, -, -, -, -, -, -, -, -, -⟩ := hA j
      refine Eq.trans t0 ?_
      first | exact hs j | (rw [hs j]; ring1) | ring1⟩
  · exact ⟨-1, fun j => by
      obtain ⟨-, t1, -, -, -, -, -, -, -, -, -, -⟩ := hA j
      refine Eq.trans t1 ?_
      first | exact hs j | (rw [hs j]; ring1) | ring1⟩
  · exact ⟨s, fun j => by
      obtain ⟨-, -, t2, -, -, -, -, -, -, -, -, -⟩ := hA j
      refine Eq.trans t2 ?_
      first | exact hs j | (rw [hs j]; ring1) | ring1⟩
  · exact ⟨-1, fun j => by
      obtain ⟨-, -, -, t3, -, -, -, -, -, -, -, -⟩ := hA j
      refine Eq.trans t3 ?_
      first | exact hs j | (rw [hs j]; ring1) | ring1⟩
  · exact ⟨1 - s, fun j => by
      obtain ⟨-, -, -, -, t4, -, -, -, -, -, -, -⟩ := hA j
      refine Eq.trans t4 ?_
      first | exact hs j | (rw [hs j]; ring1) | ring1⟩
  · exact ⟨s, fun j => by
      obtain ⟨-, -, -, -, -, t5, -, -, -, -, -, -⟩ := hA j
      refine Eq.trans t5 ?_
      first | exact hs j | (rw [hs j]; ring1) | ring1⟩
  · exact ⟨-s, fun j => by
      obtain ⟨-, -, -, -, -, -, t6, -, -, -, -, -⟩ := hA j
      refine Eq.trans t6 ?_
      first | exact hs j | (rw [hs j]; ring1) | ring1⟩
  · exact ⟨1, fun j => by
      obtain ⟨-, -, -, -, -, -, -, t7, -, -, -, -⟩ := hA j
      refine Eq.trans t7 ?_
      first | exact hs j | (rw [hs j]; ring1) | ring1⟩
  · exact ⟨-s, fun j => by
      obtain ⟨-, -, -, -, -, -, -, -, t8, -, -, -⟩ := hA j
      refine Eq.trans t8 ?_
      first | exact hs j | (rw [hs j]; ring1) | ring1⟩
  · exact ⟨s - 1, fun j => by
      obtain ⟨-, -, -, -, -, -, -, -, -, t9, -, -⟩ := hA j
      refine Eq.trans t9 ?_
      first | exact hs j | (rw [hs j]; ring1) | ring1⟩
  · exact ⟨1, fun j => by
      obtain ⟨-, -, -, -, -, -, -, -, -, -, t10, -⟩ := hA j
      refine Eq.trans t10 ?_
      first | exact hs j | (rw [hs j]; ring1) | ring1⟩
  · exact ⟨-1, fun j => by
      obtain ⟨-, -, -, -, -, -, -, -, -, -, -, t11⟩ := hA j
      refine Eq.trans t11 ?_
      first | exact hs j | (rw [hs j]; ring1) | ring1⟩

/-- **[R.15a.3.p2.v67] No term of `vertexLeftQ a f` is an on-shell insertion** [GE.E27b], for any routing
(extends [R.15a.3.p3.h5zz79], which is for `GE.routing`). -/
theorem vertexLeftQ_onShellInsertion_any (a : Bool) (f : Fin nf) (t : GE.Term (vertexLeftQ a f)) :
    GE.onShellInsertion t = false := by
  have hA := vertexLeftQ_loopCoeff_table a f t.route
  have hN := vertexLeftQ_not_multiple a f t.route
  rw [Bool.eq_false_iff]
  intro H
  simp only [GE.onShellInsertion, List.any_eq_true, List.mem_finRange, true_and,
    Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true, beq_iff_eq] at H
  obtain ⟨h, hh, h', hh', hs⟩ := H
  have hs' : (∀ j, t.route.loopCoeff h j = t.route.loopCoeff h' j) ∨
      ∀ j, t.route.loopCoeff h j = t.route.loopCoeff ((vertexLeftQ a f).g.pair h') j :=
    hs.imp (fun q j => q.1 j trivial) (fun q j => q.1 j trivial)
  clear hs
  have key : ∃ s ∈ ([1, -1, 0, 2, -2] : List ℤ), ∀ j,
      t.route.loopCoeff 2 j = s * t.route.loopCoeff 7 j := by
    cases a <;> fin_cases h' <;>
      simp (config := {decide := true}) [GE.Canon.isCut, FieldKind.dual] at hh' <;>
      fin_cases h <;> simp (config := {decide := true}) [GE.Canon.isCut, FieldKind.dual] at hh <;>
      simp at hs' <;> rcases hs' with hs' | hs' <;>
      first
      | exact ⟨1, by simp, fun j => by have := hA j; have := hs' j; omega⟩
      | exact ⟨-1, by simp, fun j => by have := hA j; have := hs' j; omega⟩
      | exact ⟨0, by simp, fun j => by have := hA j; have := hs' j; omega⟩
      | exact ⟨2, by simp, fun j => by have := hA j; have := hs' j; omega⟩
  obtain ⟨s, -, hs⟩ := key
  exact hN s hs

/-- **[R.15a.3.p2.v67b]** All line momenta of `vertexRightQ a f` from two of them, for any routing. -/
theorem vertexRightQ_loopCoeff_table (a : Bool) (f : Fin nf) (R : GE.MomentumRouting (vertexRightQ a f))
    (j : Fin (vertexRightQ a f).g.loops) :
    R.loopCoeff 0 j = R.loopCoeff 5 j ∧
      R.loopCoeff 1 j = -R.loopCoeff 5 j ∧
      R.loopCoeff 2 j = R.loopCoeff 5 j ∧
      R.loopCoeff 3 j = R.loopCoeff 3 j ∧
      R.loopCoeff 4 j = -R.loopCoeff 5 j - R.loopCoeff 3 j ∧
      R.loopCoeff 5 j = R.loopCoeff 5 j ∧
      R.loopCoeff 6 j = -R.loopCoeff 5 j ∧
      R.loopCoeff 7 j = -R.loopCoeff 3 j ∧
      R.loopCoeff 8 j = -R.loopCoeff 5 j ∧
      R.loopCoeff 9 j = R.loopCoeff 5 j + R.loopCoeff 3 j ∧
      R.loopCoeff 10 j = -R.loopCoeff 3 j ∧
      R.loopCoeff 11 j = R.loopCoeff 3 j := by
  have e0 := congrFun (R.cons_loop 0) j
  have e1 := congrFun (R.cons_loop 1) j
  have e2 := congrFun (R.cons_loop 2) j
  have e3 := congrFun (R.cons_loop 3) j
  have e4 := congrFun (R.cons_loop 4) j
  have p0 := congrFun (R.pair_loop 0) j
  have p1 := congrFun (R.pair_loop 1) j
  have p2 := congrFun (R.pair_loop 2) j
  have p3 := congrFun (R.pair_loop 3) j
  have p4 := congrFun (R.pair_loop 4) j
  have p5 := congrFun (R.pair_loop 5) j
  have p6 := congrFun (R.pair_loop 6) j
  have p7 := congrFun (R.pair_loop 7) j
  have p8 := congrFun (R.pair_loop 8) j
  have p9 := congrFun (R.pair_loop 9) j
  have p10 := congrFun (R.pair_loop 10) j
  have p11 := congrFun (R.pair_loop 11) j
  simp (config := {decide := true}) [FGraph.halfEdgesAt, Finset.sum_filter, Fin.sum_univ_succ]
    at e0 e1 e2 e3 e4
  simp at p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

/-- **[R.15a.3.p2.v67c]** In no routing is a triangle line of `vertexRightQ a f` a multiple of the cut line. -/
theorem vertexRightQ_not_multiple (a : Bool) (f : Fin nf) (R : GE.MomentumRouting (vertexRightQ a f)) (s : ℤ)
    (hs : ∀ j, R.loopCoeff 3 j = s * R.loopCoeff 5 j) : False := by
  have hA := vertexRightQ_loopCoeff_table a f R
  refine GE.MomentumRouting.not_all_multiple R (j₀ := ⟨0, by simp [FGraph.loops]⟩)
    (j₁ := ⟨1, by simp [FGraph.loops]⟩) (fun h => absurd (congrArg Fin.val h) (by simp))
    (R.loopCoeff 5) fun h => ?_
  fin_cases h
  · exact ⟨1, fun j => by
      obtain ⟨t0, -, -, -, -, -, -, -, -, -, -, -⟩ := hA j
      refine Eq.trans t0 ?_
      first | exact hs j | (rw [hs j]; ring1) | ring1⟩
  · exact ⟨-1, fun j => by
      obtain ⟨-, t1, -, -, -, -, -, -, -, -, -, -⟩ := hA j
      refine Eq.trans t1 ?_
      first | exact hs j | (rw [hs j]; ring1) | ring1⟩
  · exact ⟨1, fun j => by
      obtain ⟨-, -, t2, -, -, -, -, -, -, -, -, -⟩ := hA j
      refine Eq.trans t2 ?_
      first | exact hs j | (rw [hs j]; ring1) | ring1⟩
  · exact ⟨s, fun j => by
      obtain ⟨-, -, -, t3, -, -, -, -, -, -, -, -⟩ := hA j
      refine Eq.trans t3 ?_
      first | exact hs j | (rw [hs j]; ring1) | ring1⟩
  · exact ⟨-1 - s, fun j => by
      obtain ⟨-, -, -, -, t4, -, -, -, -, -, -, -⟩ := hA j
      refine Eq.trans t4 ?_
      first | exact hs j | (rw [hs j]; ring1) | ring1⟩
  · exact ⟨1, fun j => by
      obtain ⟨-, -, -, -, -, t5, -, -, -, -, -, -⟩ := hA j
      refine Eq.trans t5 ?_
      first | exact hs j | (rw [hs j]; ring1) | ring1⟩
  · exact ⟨-1, fun j => by
      obtain ⟨-, -, -, -, -, -, t6, -, -, -, -, -⟩ := hA j
      refine Eq.trans t6 ?_
      first | exact hs j | (rw [hs j]; ring1) | ring1⟩
  · exact ⟨-s, fun j => by
      obtain ⟨-, -, -, -, -, -, -, t7, -, -, -, -⟩ := hA j
      refine Eq.trans t7 ?_
      first | exact hs j | (rw [hs j]; ring1) | ring1⟩
  · exact ⟨-1, fun j => by
      obtain ⟨-, -, -, -, -, -, -, -, t8, -, -, -⟩ := hA j
      refine Eq.trans t8 ?_
      first | exact hs j | (rw [hs j]; ring1) | ring1⟩
  · exact ⟨1 + s, fun j => by
      obtain ⟨-, -, -, -, -, -, -, -, -, t9, -, -⟩ := hA j
      refine Eq.trans t9 ?_
      first | exact hs j | (rw [hs j]; ring1) | ring1⟩
  · exact ⟨-s, fun j => by
      obtain ⟨-, -, -, -, -, -, -, -, -, -, t10, -⟩ := hA j
      refine Eq.trans t10 ?_
      first | exact hs j | (rw [hs j]; ring1) | ring1⟩
  · exact ⟨s, fun j => by
      obtain ⟨-, -, -, -, -, -, -, -, -, -, -, t11⟩ := hA j
      refine Eq.trans t11 ?_
      first | exact hs j | (rw [hs j]; ring1) | ring1⟩

/-- **[R.15a.3.p2.v67] No term of `vertexRightQ a f` is an on-shell insertion** [GE.E27b], for any routing
(extends [R.15a.3.p3.h5zz79], which is for `GE.routing`). -/
theorem vertexRightQ_onShellInsertion_any (a : Bool) (f : Fin nf) (t : GE.Term (vertexRightQ a f)) :
    GE.onShellInsertion t = false := by
  have hA := vertexRightQ_loopCoeff_table a f t.route
  have hN := vertexRightQ_not_multiple a f t.route
  rw [Bool.eq_false_iff]
  intro H
  simp only [GE.onShellInsertion, List.any_eq_true, List.mem_finRange, true_and,
    Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true, beq_iff_eq] at H
  obtain ⟨h, hh, h', hh', hs⟩ := H
  have hs' : (∀ j, t.route.loopCoeff h j = t.route.loopCoeff h' j) ∨
      ∀ j, t.route.loopCoeff h j = t.route.loopCoeff ((vertexRightQ a f).g.pair h') j :=
    hs.imp (fun q j => q.1 j trivial) (fun q j => q.1 j trivial)
  clear hs
  have key : ∃ s ∈ ([1, -1, 0, 2, -2] : List ℤ), ∀ j,
      t.route.loopCoeff 3 j = s * t.route.loopCoeff 5 j := by
    cases a <;> fin_cases h' <;>
      simp (config := {decide := true}) [GE.Canon.isCut, FieldKind.dual] at hh' <;>
      fin_cases h <;> simp (config := {decide := true}) [GE.Canon.isCut, FieldKind.dual] at hh <;>
      simp at hs' <;> rcases hs' with hs' | hs' <;>
      first
      | exact ⟨1, by simp, fun j => by have := hA j; have := hs' j; omega⟩
      | exact ⟨-1, by simp, fun j => by have := hA j; have := hs' j; omega⟩
      | exact ⟨0, by simp, fun j => by have := hA j; have := hs' j; omega⟩
      | exact ⟨2, by simp, fun j => by have := hA j; have := hs' j; omega⟩
      | exact ⟨-2, by simp, fun j => by have := hA j; have := hs' j; omega⟩
  obtain ⟨s, -, hs⟩ := key
  exact hN s hs

end OnShell

/-- **[R.15a.3.p2.v66c] `hterm` of [R.15a.3.p2.v57] on `vertexLeftQ a f`**, for every routing. -/
theorem vertexLeftQ_remainderUVValueDAt_unrelabel (D : DimReg) (th : QCDTheory)
    (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf) (a : Bool) (f : Fin th.nf)
    (σV : Equiv.Perm (Fin (vertexLeftQ a f).g.nV)) (σH : Equiv.Perm (Fin (vertexLeftQ a f).g.nH))
    (i : StructFn) (x Q μr : ℝ) (R' : GE.MomentumRouting ((vertexLeftQ a f).relabel σV σH)) :
    remainderUVValueDAt D th ct T ((vertexLeftQ a f).relabel σV σH) i x Q μr R' =
      remainderUVValueDAt D th ct T (vertexLeftQ a f) i x Q μr R'.unrelabel :=
  remainderUVValueDAt_unrelabel_oneGluon D th ct T _ (vertexLeftQ_isDIS a f).1.wf
    (vertexLeftQ_oneGluonChain a f) (vertexLeftQ_region_checks a f) (vertexLeftQ_cutReps a f)
    (vertexLeftQ_hasCt a f) σV σH i x Q μr R' (vertexLeftQ_onShellInsertion_any a f _)

/-- **[R.15a.3.p2.v66d] `hterm` of [R.15a.3.p2.v57] on `vertexRightQ a f`**, for every routing. -/
theorem vertexRightQ_remainderUVValueDAt_unrelabel (D : DimReg) (th : QCDTheory)
    (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf) (a : Bool) (f : Fin th.nf)
    (σV : Equiv.Perm (Fin (vertexRightQ a f).g.nV)) (σH : Equiv.Perm (Fin (vertexRightQ a f).g.nH))
    (i : StructFn) (x Q μr : ℝ) (R' : GE.MomentumRouting ((vertexRightQ a f).relabel σV σH)) :
    remainderUVValueDAt D th ct T ((vertexRightQ a f).relabel σV σH) i x Q μr R' =
      remainderUVValueDAt D th ct T (vertexRightQ a f) i x Q μr R'.unrelabel :=
  remainderUVValueDAt_unrelabel_oneGluon D th ct T _ (vertexRightQ_isDIS a f).1.wf
    (vertexRightQ_oneGluonChain a f) (vertexRightQ_region_checks a f) (vertexRightQ_cutReps a f)
    (by cases a <;> simp [GE.hasCt, List.finRange_succ, VertexKind.ctOrder]) σV σH i x Q μr R'
    (vertexRightQ_onShellInsertion_any a f _)

end DISFact
