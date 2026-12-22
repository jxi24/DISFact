import DISFact.Assembly.OrderOneClassify
import DISFact.Assembly.OrderOneTargetOnly
import DISFact.Renorm.Hypotheses

/-! # PDF side of the order-one classification

The order-one bare PDF graph sum for a quark or antiquark regroups into the two labelling
classes of the one-emission Wilson representatives [P4.h8.d2]. -/

namespace DISFact

open Filter Set Topology

variable {th : QCDTheory} {D : DimReg}

/-- **[P4.h8.s2.z1]** The target has a single leg, a gluon: the quark line joins the two
operators (directly, or through the `qqg` vertex) and only a gluon attaches to the target. -/
def TargetSingleGluon {nf : ℕ} (Γ : CutGraph nf) : Prop :=
  ∃ h, Γ.g.kind (Γ.g.vtx h) = .target ∧ Γ.g.field h = .gluon ∧
    ∀ h', Γ.g.kind (Γ.g.vtx h') = .target → h' = h

/-- **[P4.h8.s2.z2]** A quark tadpole: a quark-like leg of a `qqg` vertex pairs with a leg of
the same vertex. -/
def HasQuarkTadpole {nf : ℕ} (Γ : CutGraph nf) : Prop :=
  ∃ h, (∃ f, Γ.g.kind (Γ.g.vtx h) = .qqg f) ∧ CutGraph.isQuarkLike (Γ.g.field h) ∧
    Γ.g.vtx (Γ.g.pair h) = Γ.g.vtx h

/-- **[P4.h8.s2.z3] (TODO) Classification of order-one PDF graphs.** An order-one quark or
antiquark PDF graph outside the one-emission Wilson classes [P4.h8.d2] has a target-only `qqg`
insertion [P4.h8.s1.z1], a single gluon target leg [P4.h8.s2.z1], a quark tadpole
[P4.h8.s2.z2], a `ggg` vertex or a ghost vertex. Route: the graph has the target, two operators
and one vertex `X` of `g_s` power one (`qqg`, `ggg`, ghost or `eikonalG`; counterterms have
power `≥ 2`). For `X = eikonalG`, `wilson_paths` forces both operator eikonal legs onto `X`
(a self-loop at `X` is on no Wilson path) and the gluon on the target; then either both parton
legs end at the target (a Wilson labelling, as in [P4.h8.s1.z14]) or they join each other
(single gluon target leg). For `X = qqg` the operator eikonal legs join each other and the gluon
ends at the target; enumerate the quark legs of `X` (target / operator / self-loop). -/
theorem pdfOrderOne_classify {nf : ℕ} (f : Fin nf) (anti : Bool) {Γ : CutGraph nf}
    (hΓ : Γ ∈ pdfGraphs nf (orderOneParton f anti) 1)
    (hn : ∀ left, Γ ∉ CtGraphs.labellings (orderOneWilsonGraph f left anti)) :
    IsTargetOnlyInsertion Γ ∨ TargetSingleGluon Γ ∨ HasQuarkTadpole Γ ∨
      (∃ v, Γ.g.kind v = .ggg) ∨ (∃ v, Γ.g.kind v = .ghost) := by
  sorry

/-- **[P4.h8.s2.z4] (TODO)** An order-one PDF graph with a target-only `qqg` insertion has
value `0` for small nonzero `ε` (lightlikeness of the plus-collinear quark next to the gluon
slash, B76 note; PDF analogue of [P4.h8.s1.z7]). -/
theorem pdfGraphValue_one_eq_zero_of_targetOnly (ren : MSbarScheme th D) (hren : ren.Valid)
    (T : TargetSubgraph th.nf) (hT : T.CollinearScaling) (x : Ioo (0 : ℝ) 1) (μr : ℝ)
    (f : Fin th.nf) (anti : Bool) {Γ : CutGraph th.nf}
    (hΓ : Γ ∈ pdfGraphs th.nf (orderOneParton f anti) 1)
    (hI : IsTargetOnlyInsertion Γ) :
    ∀ᶠ ε in 𝓝[≠] (0 : ℂ), pdfGraphValue th D ren.ct T (orderOneParton f anti) Γ x μr ε = 0 := by
  sorry

/-- **[P4.h8.s2.z5] (TODO)** An order-one PDF graph whose target has a single gluon leg has
value `0` for small nonzero `ε` (the target legs do not match the quark target subgraph;
convention to be checked against [G.21] / Q-G29 before proving). -/
theorem pdfGraphValue_one_eq_zero_of_targetSingleGluon (ren : MSbarScheme th D) (hren : ren.Valid)
    (T : TargetSubgraph th.nf) (hT : T.CollinearScaling) (x : Ioo (0 : ℝ) 1) (μr : ℝ)
    (f : Fin th.nf) (anti : Bool) {Γ : CutGraph th.nf}
    (hΓ : Γ ∈ pdfGraphs th.nf (orderOneParton f anti) 1)
    (hI : TargetSingleGluon Γ) :
    ∀ᶠ ε in 𝓝[≠] (0 : ℂ), pdfGraphValue th D ren.ct T (orderOneParton f anti) Γ x μr ε = 0 := by
  sorry

/-- **[P4.h8.s2.z6] (TODO)** An order-one PDF graph with a quark tadpole has value `0` for
small nonzero `ε` (colour trace `tr t^a = 0`, or the scaleless tadpole integral). -/
theorem pdfGraphValue_one_eq_zero_of_quarkTadpole (ren : MSbarScheme th D) (hren : ren.Valid)
    (T : TargetSubgraph th.nf) (hT : T.CollinearScaling) (x : Ioo (0 : ℝ) 1) (μr : ℝ)
    (f : Fin th.nf) (anti : Bool) {Γ : CutGraph th.nf}
    (hΓ : Γ ∈ pdfGraphs th.nf (orderOneParton f anti) 1)
    (hI : HasQuarkTadpole Γ) :
    ∀ᶠ ε in 𝓝[≠] (0 : ℂ), pdfGraphValue th D ren.ct T (orderOneParton f anti) Γ x μr ε = 0 := by
  sorry

/-- **[P4.h8.s2.z7] (TODO)** An order-one PDF graph with a `ggg` vertex has value `0` for small
nonzero `ε` (gluon tadpole on the target). Do not use `colorFactorD = 0` on `ggg` graphs: that
changes with B85 (A); use the scaleless tadpole or the antisymmetric colour contraction. -/
theorem pdfGraphValue_one_eq_zero_of_ggg (ren : MSbarScheme th D) (hren : ren.Valid)
    (T : TargetSubgraph th.nf) (hT : T.CollinearScaling) (x : Ioo (0 : ℝ) 1) (μr : ℝ)
    (f : Fin th.nf) (anti : Bool) {Γ : CutGraph th.nf}
    (hΓ : Γ ∈ pdfGraphs th.nf (orderOneParton f anti) 1)
    (hI : ∃ v, Γ.g.kind v = .ggg) :
    ∀ᶠ ε in 𝓝[≠] (0 : ℂ), pdfGraphValue th D ren.ct T (orderOneParton f anti) Γ x μr ε = 0 := by
  sorry

/-- **[P4.h8.s2.z8] (TODO)** An order-one PDF graph with a ghost vertex has value `0` for small
nonzero `ε` (ghost tadpole; same caution as [P4.h8.s2.z7]). -/
theorem pdfGraphValue_one_eq_zero_of_ghost (ren : MSbarScheme th D) (hren : ren.Valid)
    (T : TargetSubgraph th.nf) (hT : T.CollinearScaling) (x : Ioo (0 : ℝ) 1) (μr : ℝ)
    (f : Fin th.nf) (anti : Bool) {Γ : CutGraph th.nf}
    (hΓ : Γ ∈ pdfGraphs th.nf (orderOneParton f anti) 1)
    (hI : ∃ v, Γ.g.kind v = .ghost) :
    ∀ᶠ ε in 𝓝[≠] (0 : ℂ), pdfGraphValue th D ren.ct T (orderOneParton f anti) Γ x μr ε = 0 := by
  sorry

/-- **[P4.h8.s2.z] Order-one PDF graphs outside the one-emission classes.** An
order-one PDF graph for a quark or antiquark that is no relabelling of a one-emission Wilson
representative [P4.h8.d2] has value `0` for small nonzero `ε`: by the classification
[P4.h8.s2.z3] and the vanishing lemmas [P4.h8.s2.z4]–[P4.h8.s2.z8]. -/
theorem pdfGraphValue_one_eq_zero_of_not_wilson (ren : MSbarScheme th D) (hren : ren.Valid)
    (T : TargetSubgraph th.nf) (hT : T.CollinearScaling) (x : Ioo (0 : ℝ) 1) (μr : ℝ)
    (f : Fin th.nf) (anti : Bool) {Γ : CutGraph th.nf}
    (hΓ : Γ ∈ pdfGraphs th.nf (orderOneParton f anti) 1)
    (hn : ∀ left, Γ ∉ CtGraphs.labellings (orderOneWilsonGraph f left anti)) :
    ∀ᶠ ε in 𝓝[≠] (0 : ℂ), pdfGraphValue th D ren.ct T (orderOneParton f anti) Γ x μr ε = 0 := by
  rcases pdfOrderOne_classify f anti hΓ hn with h | h | h | h | h
  · exact pdfGraphValue_one_eq_zero_of_targetOnly ren hren T hT x μr f anti hΓ h
  · exact pdfGraphValue_one_eq_zero_of_targetSingleGluon ren hren T hT x μr f anti hΓ h
  · exact pdfGraphValue_one_eq_zero_of_quarkTadpole ren hren T hT x μr f anti hΓ h
  · exact pdfGraphValue_one_eq_zero_of_ggg ren hren T hT x μr f anti hΓ h
  · exact pdfGraphValue_one_eq_zero_of_ghost ren hren T hT x μr f anti hΓ h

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
