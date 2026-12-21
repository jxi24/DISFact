import DISFact.Assembly.OrderOneClassify
import DISFact.Renorm.Hypotheses

/-! # PDF side of the order-one classification

The order-one bare PDF graph sum for a quark or antiquark regroups into the two labelling
classes of the one-emission Wilson representatives [P4.h8.d2]. -/

namespace DISFact

open Filter Set Topology

variable {th : QCDTheory} {D : DimReg}

/-- **[P4.h8.s2.z] (TODO) Order-one PDF graphs outside the one-emission classes.** An
order-one PDF graph for a quark or antiquark that is no relabelling of a one-emission Wilson
representative [P4.h8.d2] has value `0` for small nonzero `ε`. Remaining work: such a graph is
a target-only insertion (a `qqg` vertex between the target and an operator, its gluon on the
target), whose value vanishes by lightlikeness (B76 note). -/
theorem pdfGraphValue_one_eq_zero_of_not_wilson (ren : MSbarScheme th D) (hren : ren.Valid)
    (T : TargetSubgraph th.nf) (hT : T.CollinearScaling) (x : Ioo (0 : ℝ) 1) (μr : ℝ)
    (f : Fin th.nf) (anti : Bool) {Γ : CutGraph th.nf}
    (hΓ : Γ ∈ pdfGraphs th.nf (orderOneParton f anti) 1)
    (hn : ∀ left, Γ ∉ CtGraphs.labellings (orderOneWilsonGraph f left anti)) :
    ∀ᶠ ε in 𝓝[≠] (0 : ℂ), pdfGraphValue th D ren.ct T (orderOneParton f anti) Γ x μr ε = 0 := by
  sorry

/-- **[P4.h8.s2.m11]** Regrouping a finite sum along pairwise disjoint subfamilies of its index
set, when every index outside the subfamilies contributes `0`. Stated over an abstract index type
so that no concrete `Finset.univ` (e.g. of `Bool`) is unfolded by the kernel. -/
theorem sum_eq_sum_sum_of_disjoint_of_zero {α ι M : Type*} [Fintype ι] [AddCommMonoid M]
    (S : Finset α) (L : ι → Finset α) (g : α → M)
    (hdisj : ∀ i j a, a ∈ L i → a ∈ L j → i = j) (hsub : ∀ i, L i ⊆ S)
    (hz : ∀ a ∈ S, (∀ i, a ∉ L i) → g a = 0) :
    ∑ a ∈ S, g a = ∑ i, ∑ a ∈ L i, g a := by
  classical
  have hd : ((Finset.univ : Finset ι) : Set ι).PairwiseDisjoint L := by
    intro i _ j _ hij
    exact Finset.disjoint_left.2 fun a hi hj => hij (hdisj i j a hi hj)
  rw [← Finset.sum_biUnion hd]
  symm
  refine Finset.sum_subset (Finset.biUnion_subset.2 fun i _ => hsub i) fun a ha hnot => hz a ha ?_
  intro i hi
  exact hnot (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, hi⟩)

/-- **[P4.h8.s2.m10]** For a quark or antiquark, the order-one bare PDF graph sum is the
sum over the two one-emission Wilson labelling classes, for small nonzero `ε`. Regrouped by
[P4.h8.s2.m11] using disjointness [P4.h8.s2.m6], [P4.h8.s2.m7] and [P4.h8.s2.z]. -/
theorem sum_pdfGraphs_one_eq_wilson (ren : MSbarScheme th D) (hren : ren.Valid)
    (T : TargetSubgraph th.nf) (hT : T.CollinearScaling) (x : Ioo (0 : ℝ) 1) (μr : ℝ)
    (f : Fin th.nf) (anti : Bool) :
    ∀ᶠ ε in 𝓝[≠] (0 : ℂ),
      ∑ Γ ∈ pdfGraphs th.nf (orderOneParton f anti) 1,
          pdfGraphValue th D ren.ct T (orderOneParton f anti) Γ x μr ε =
        ∑ left : Bool, ∑ Γ ∈ CtGraphs.labellings (orderOneWilsonGraph f left anti),
          pdfGraphValue th D ren.ct T (orderOneParton f anti) Γ x μr ε := by
  have hz : ∀ᶠ ε in 𝓝[≠] (0 : ℂ), ∀ Γ ∈ pdfGraphs th.nf (orderOneParton f anti) 1,
      (∀ left, Γ ∉ CtGraphs.labellings (orderOneWilsonGraph f left anti)) →
        pdfGraphValue th D ren.ct T (orderOneParton f anti) Γ x μr ε = 0 := by
    rw [Filter.eventually_all_finset]
    intro Γ hΓ
    by_cases hn : ∀ left, Γ ∉ CtGraphs.labellings (orderOneWilsonGraph f left anti)
    · filter_upwards [pdfGraphValue_one_eq_zero_of_not_wilson ren hren T hT x μr f anti hΓ hn]
        with ε hε _ using hε
    · exact Filter.Eventually.of_forall fun _ h => absurd h hn
  filter_upwards [hz] with ε hε
  exact sum_eq_sum_sum_of_disjoint_of_zero (pdfGraphs th.nf (orderOneParton f anti) 1)
    (fun left => CtGraphs.labellings (orderOneWilsonGraph f left anti))
    (fun Γ => pdfGraphValue th D ren.ct T (orderOneParton f anti) Γ x μr ε)
    (fun _ _ _ hi hj => (eq_of_mem_orderOneWilsonLabellings hi hj).symm)
    (fun left => orderOneWilsonLabellings_subset f left anti) hε

end DISFact
