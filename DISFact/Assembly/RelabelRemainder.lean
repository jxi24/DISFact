import DISFact.Assembly.CtGraphs
import DISFact.Assembly.CtHandbagRelabelRegion
import DISFact.Assembly.CtHandbagRelabelValue
import DISFact.Regions.Hypotheses

/-!
# [R.15a.3.p2.v34]–[R.15a.3.p2.v47] Relabel invariance of the UV value of a remainder (V6)

Rung V6 of [R.15a.3.p2] (`NOTES/blockers/B62.md`, "V6 route"): the input `hvtx` of
[R.15a.3.p2.v29] `sum_keep_eq_sum_card_vertexClass` for `V = remainderUVValueD … ε`.

Route (general, not per skeleton). The value of a relabelled graph is split in two steps:
* (A) structural transport: with the pulled-back routing `R'.unrelabel`, every term of the remainder
  of `Γ.relabel σV σH` corresponds to a term of the remainder of `Γ` with the same UV value
  ([R.15a.3.p2.v41], TODO; it is [R.15a.3.p2.v37] with `φ` the term transport);
* (B) routing change on `Γ`: from `R'.unrelabel` to the routing `routing Γ` of the values. This is
  not true for every pair of routings (`uvSubsOf` reads the fundamental cycles of the spanning
  tree), so it is a hypothesis `hroute` of [R.15a.3.p2.v42] / [R.15a.3.p2.v43], to be discharged
  per class. `hnone` holds for every well-formed graph without cut Wilson line ([R.15a.3.p2.v46],
  [R.15a.3.p2.v47]). On the vertex skeletons the risk of (B) is settled: every labelling's
  canonical spanning tree contains two lines of the vertex triangle (the first search pass avoids
  the target lines, and the triangle with the cut line spans the non-target vertices), so its chord
  in the triangle has the triangle as fundamental cycle and `uvSubsOf` finds the vertex loop; what
  remains of (B) is the routing change of the integrals (`NOTES/blockers/B62.md`, "V6 route").
The abstract part ([R.15a.3.p2.v34], [R.15a.3.p2.v35]: the subtraction recursion commutes with an
order isomorphism of the regions and an additive map intertwining the approximators) is proved.
-/

namespace DISFact

namespace Subtraction

variable {ι ι' M M' : Type*} [PartialOrder ι] [Fintype ι] [PartialOrder ι'] [Fintype ι']
  [AddCommGroup M] [AddCommGroup M']

open Classical in
/-- **[R.15a.3.p2.v34]** The subtraction terms [P2.d1] transport along an order isomorphism `e` of
the index posets and an additive map `φ` intertwining the approximators. -/
theorem subtractionTerm_map (T : ι → M →+ M) (T' : ι' → M' →+ M') (e : ι ≃o ι') (φ : M →+ M')
    (hT : ∀ R m, T' (e R) (φ m) = φ (T R m)) (Γ : M) (R : ι) :
    subtractionTerm T' (φ Γ) (e R) = φ (subtractionTerm T Γ R) := by
  induction R using WellFoundedLT.induction
  rename_i R ih
  rw [subtractionTerm_eq T' (φ Γ) (e R), subtractionTerm_eq T Γ R, beforeRegion, beforeRegion,
    ← hT]
  congr 1
  have hs : ∑ R' ∈ Finset.univ.filter (· < R), φ (subtractionTerm T Γ R') =
      ∑ R' ∈ Finset.univ.filter (· < e R), subtractionTerm T' (φ Γ) R' :=
    Finset.sum_equiv e.toEquiv (fun R' => by simp)
      (fun R' hR' => (ih R' (by simpa using hR')).symm)
  rw [map_sub, map_sum, hs]

/-- **[R.15a.3.p2.v35]** The remainder [P2.d3] transports along an order isomorphism of the index
posets and an additive map intertwining the approximators. -/
theorem remainder_map (T : ι → M →+ M) (T' : ι' → M' →+ M') (e : ι ≃o ι') (φ : M →+ M')
    (hT : ∀ R m, T' (e R) (φ m) = φ (T R m)) (Γ : M) :
    remainder T' (φ Γ) = φ (remainder T Γ) := by
  rw [remainder, remainder, map_sub, map_sum]
  congr 1
  exact (Fintype.sum_equiv e.toEquiv _ _ fun R => (subtractionTerm_map T T' e φ hT Γ R).symm).symm

/-- **[R.15a.3.p2.v36]** The remainder of `0` is `0`. -/
theorem remainder_zero (T : ι → M →+ M) : remainder T 0 = 0 := by
  have h := remainder_map T T (OrderIso.refl ι) (0 : M →+ M) (fun R m => by simp) 0
  simpa using h

end Subtraction

/-- **[R.15a.3.p2.v37]** Transport of any value of the remainder expression [RG.15.d1] between two
graphs: an order isomorphism of the regions and a linear map of graph expressions that intertwines
the approximators, maps `disExpr` to `disExpr` and preserves the value. -/
theorem value_regionRemainderExpr_eq_of_transport {X : Type*} (th : QCDTheory)
    (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf) {Γ Γ' : CutGraph th.nf} (i : StructFn)
    (x Q μr : ℝ) (φ : GE.GraphExpr Γ →ₗ[ℂ] GE.GraphExpr Γ') (e : Region Γ ≃o Region Γ')
    (hT : ∀ R m, approx T Γ' (e R) x Q (φ m) = φ (approx T Γ R x Q m))
    (hD : φ (GE.disExpr th ct T Γ i x Q μr) = GE.disExpr th ct T Γ' i x Q μr)
    (V : GE.GraphExpr Γ → X) (V' : GE.GraphExpr Γ' → X) (hV : ∀ m, V' (φ m) = V m) :
    V' (regionRemainderExpr th ct T Γ' i x Q μr) = V (regionRemainderExpr th ct T Γ i x Q μr) := by
  have h := Subtraction.remainder_map (fun R' => (approx T Γ R' x Q).toAddMonoidHom)
    (fun R' => (approx T Γ' R' x Q).toAddMonoidHom) e φ.toAddMonoidHom
    (fun R m => by simpa using hT R m) (GE.disExpr th ct T Γ i x Q μr)
  simp only [LinearMap.toAddMonoidHom_coe] at h
  rw [regionRemainderExpr, regionRemainderExpr, ← hD, h, hV]

/-- **[R.15a.3.p2.v38] Dim-reg UV value of the remainder started from a routing** `R`: as
[R.15a.d1] `remainderUVValueD`, with the expression [GE.19] built on `R` instead of `routing Γ`. -/
noncomputable def remainderUVValueDAt (D : DimReg) (th : QCDTheory) (ct : CounterTerms th.nf)
    (T : TargetSubgraph th.nf) (Γ : CutGraph th.nf) (i : StructFn) (x Q μr : ℝ)
    (R : GE.MomentumRouting Γ) : ℂ → ℂ :=
  Finsupp.linearCombination ℂ (termUVValueD (th := th) D)
    (Subtraction.remainder (fun R' => (approx T Γ R' x Q).toAddMonoidHom)
      (Finsupp.single { GE.Term.base (GE.disKin th ct T i x Q μr) R with uvSub := GE.uvSubsOf R }
        1))

/-- **[R.15a.3.p2.v39]** With `routing Γ = some R`, [R.15a.d1] is [R.15a.3.p2.v38] at `R`. -/
theorem remainderUVValueD_eq_at (D : DimReg) (th : QCDTheory) (ct : CounterTerms th.nf)
    (T : TargetSubgraph th.nf) (Γ : CutGraph th.nf) (i : StructFn) (x Q μr : ℝ)
    (R : GE.MomentumRouting Γ) (h : GE.routing Γ = some R) :
    remainderUVValueD D th ct T Γ i x Q μr = remainderUVValueDAt D th ct T Γ i x Q μr R := by
  unfold remainderUVValueD regionRemainderExpr GE.disExpr remainderUVValueDAt
  rw [h]

/-- **[R.15a.3.p2.v40]** A graph without routing has UV value [R.15a.d1] `0`. -/
theorem remainderUVValueD_of_routing_none (D : DimReg) (th : QCDTheory)
    (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf) (Γ : CutGraph th.nf) (i : StructFn)
    (x Q μr : ℝ) (h : GE.routing Γ = none) : remainderUVValueD D th ct T Γ i x Q μr = 0 := by
  unfold remainderUVValueD regionRemainderExpr GE.disExpr
  rw [h]
  simp [Subtraction.remainder_zero]

/-- **[R.15a.3.p2.v41] (TODO, step (A) of V6)** Structural transport: the UV value of the
remainder of a relabelled graph, started from a routing `R'`, is that of the original graph
started from the pulled-back routing `R'.unrelabel` (same loops, regions mapped by `σV`).
Route: [R.15a.3.p2.v37] with `φ = Finsupp.mapDomain` of the term transport along `σV`, `σH`
(routing, substitutions, insertions, pair projections, `uvSub`, residues) and `e` the region map
of [R.15a.3.p2i.r1.h10]; needs `approxTerm`- and `termUVValueD`-equivariance of the transport. -/
theorem remainderUVValueDAt_unrelabel (D : DimReg) (th : QCDTheory) (ct : CounterTerms th.nf)
    (T : TargetSubgraph th.nf) (Γ : CutGraph th.nf) (σV : Equiv.Perm (Fin Γ.g.nV))
    (σH : Equiv.Perm (Fin Γ.g.nH)) (i : StructFn) (x Q μr : ℝ)
    (R' : GE.MomentumRouting (Γ.relabel σV σH)) :
    remainderUVValueDAt D th ct T (Γ.relabel σV σH) i x Q μr R' =
      remainderUVValueDAt D th ct T Γ i x Q μr R'.unrelabel := by
  sorry

/-- **[R.15a.3.p2.v42] (V6)** Relabel invariance of [R.15a.d1], given the routing change (B) on `Γ`
(`hroute`: the value started from the pulled-back routing of the relabelled graph is the value of
`Γ`) and, if the relabelled graph has no routing, that the value of `Γ` vanishes. -/
theorem remainderUVValueD_relabel_of_route (D : DimReg) (th : QCDTheory)
    (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf) (Γ : CutGraph th.nf)
    (σV : Equiv.Perm (Fin Γ.g.nV)) (σH : Equiv.Perm (Fin Γ.g.nH)) (i : StructFn) (x Q μr : ℝ)
    (hroute : ∀ R' : GE.MomentumRouting (Γ.relabel σV σH),
      GE.routing (Γ.relabel σV σH) = some R' →
        remainderUVValueDAt D th ct T Γ i x Q μr R'.unrelabel =
          remainderUVValueD D th ct T Γ i x Q μr)
    (hnone : GE.routing (Γ.relabel σV σH) = none → remainderUVValueD D th ct T Γ i x Q μr = 0) :
    remainderUVValueD D th ct T (Γ.relabel σV σH) i x Q μr =
      remainderUVValueD D th ct T Γ i x Q μr := by
  rcases h : GE.routing (Γ.relabel σV σH) with _ | R'
  · rw [remainderUVValueD_of_routing_none D th ct T _ i x Q μr h, hnone h]
  · rw [remainderUVValueD_eq_at D th ct T _ i x Q μr R' h, remainderUVValueDAt_unrelabel,
      hroute R' h]

open Classical in
/-- **[R.15a.3.p2.v43] (V6, class form)** The input `hvtx` of [R.15a.3.p2.v29] for
`V = remainderUVValueD … ε`, on the labellings of any graph `Γ₀`, given the routing change (B) of
[R.15a.3.p2.v42] for every pair of permutations. -/
theorem remainderUVValueD_labellings (D : DimReg) (th : QCDTheory) (ct : CounterTerms th.nf)
    (T : TargetSubgraph th.nf) (Γ₀ : CutGraph th.nf) (i : StructFn) (x Q μr : ℝ)
    (hroute : ∀ (σV : Equiv.Perm (Fin Γ₀.g.nV)) (σH : Equiv.Perm (Fin Γ₀.g.nH))
      (R' : GE.MomentumRouting (Γ₀.relabel σV σH)), GE.routing (Γ₀.relabel σV σH) = some R' →
      remainderUVValueDAt D th ct T Γ₀ i x Q μr R'.unrelabel =
        remainderUVValueD D th ct T Γ₀ i x Q μr)
    (hnone : ∀ (σV : Equiv.Perm (Fin Γ₀.g.nV)) (σH : Equiv.Perm (Fin Γ₀.g.nH)),
      GE.routing (Γ₀.relabel σV σH) = none → remainderUVValueD D th ct T Γ₀ i x Q μr = 0)
    (ε : ℂ) :
    ∀ Γ ∈ CtGraphs.labellings Γ₀,
      remainderUVValueD D th ct T Γ i x Q μr ε = remainderUVValueD D th ct T Γ₀ i x Q μr ε := by
  intro Γ hΓ
  obtain ⟨σ, -, rfl⟩ := Finset.mem_image.mp hΓ
  rw [remainderUVValueD_relabel_of_route D th ct T Γ₀ σ.1 σ.2 i x Q μr (hroute σ.1 σ.2)
    (hnone σ.1 σ.2)]

/-- **[R.15a.3.p2.v46] (V6)** The hypothesis `hnone` of [R.15a.3.p2.v42]: for a well-formed graph
with a vertex, total `q` source `0` and no cut Wilson line, every labelling has a routing
([R.15a.3.p2i.h46]), so the premise is false. -/
theorem remainderUVValueD_hnone (D : DimReg) (th : QCDTheory) (ct : CounterTerms th.nf)
    (T : TargetSubgraph th.nf) {Γ₀ : CutGraph th.nf} (hwf : Γ₀.g.WellFormed) (hV : 0 < Γ₀.g.nV)
    (hq : ∑ v, GE.qSource Γ₀ v = 0) (hW : GE.Canon.hasCutWilson Γ₀ = false) (i : StructFn)
    (x Q μr : ℝ) (σV : Equiv.Perm (Fin Γ₀.g.nV)) (σH : Equiv.Perm (Fin Γ₀.g.nH))
    (h : GE.routing (Γ₀.relabel σV σH) = none) : remainderUVValueD D th ct T Γ₀ i x Q μr = 0 := by
  obtain ⟨R, hR⟩ := CtGraphs.exists_routing_relabel hwf hV hq hW σV σH
  rw [hR] at h
  exact absurd h (Option.some_ne_none R)

open Classical in
/-- **[R.15a.3.p2.v47] (V6, class form)** [R.15a.3.p2.v43] with `hnone` discharged by
[R.15a.3.p2.v46]: on the labellings of a well-formed graph without cut Wilson line, only the
routing change (B) `hroute` remains. -/
theorem remainderUVValueD_labellings_of_route (D : DimReg) (th : QCDTheory)
    (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf) {Γ₀ : CutGraph th.nf}
    (hwf : Γ₀.g.WellFormed) (hV : 0 < Γ₀.g.nV) (hq : ∑ v, GE.qSource Γ₀ v = 0)
    (hW : GE.Canon.hasCutWilson Γ₀ = false) (i : StructFn) (x Q μr : ℝ)
    (hroute : ∀ (σV : Equiv.Perm (Fin Γ₀.g.nV)) (σH : Equiv.Perm (Fin Γ₀.g.nH))
      (R' : GE.MomentumRouting (Γ₀.relabel σV σH)), GE.routing (Γ₀.relabel σV σH) = some R' →
      remainderUVValueDAt D th ct T Γ₀ i x Q μr R'.unrelabel =
        remainderUVValueD D th ct T Γ₀ i x Q μr)
    (ε : ℂ) :
    ∀ Γ ∈ CtGraphs.labellings Γ₀,
      remainderUVValueD D th ct T Γ i x Q μr ε = remainderUVValueD D th ct T Γ₀ i x Q μr ε :=
  remainderUVValueD_labellings D th ct T Γ₀ i x Q μr hroute
    (fun σV σH h => remainderUVValueD_hnone D th ct T hwf hV hq hW i x Q μr σV σH h) ε

namespace CutGraph.RelabelIso

variable {nf : ℕ} {Γ Γ' : CutGraph nf}

/-- **[R.15a.3.p2.v44]** The inverse of an isomorphism [R.15a.3.p2i.r1.h2]. -/
def symm (e : RelabelIso Γ Γ') : RelabelIso Γ' Γ where
  eV := e.eV.symm
  eH := e.eH.symm
  vtx h := by rw [Equiv.eq_symm_apply, ← e.vtx, Equiv.apply_symm_apply]
  pair h := by rw [Equiv.eq_symm_apply, ← e.pair, Equiv.apply_symm_apply]
  kind v := by rw [← e.kind, Equiv.apply_symm_apply]
  field h := by rw [← e.field, Equiv.apply_symm_apply]
  side v := by rw [← e.side, Equiv.apply_symm_apply]

/-- **[R.15a.3.p2.v45]** An isomorphism maps the regions [RG.6] order-isomorphically
([R.15a.3.p2i.r1.h10]): the `e` of [R.15a.3.p2.v37] for step (A) of V6. -/
def regionIso (e : RelabelIso Γ Γ') : Region Γ ≃o Region Γ' where
  toFun R := ⟨R.1.map e.eV.toEmbedding, e.isRegion_map R.2⟩
  invFun R := ⟨R.1.map e.eV.symm.toEmbedding, e.symm.isRegion_map R.2⟩
  left_inv R := Subtype.ext (by ext v; simp)
  right_inv R := Subtype.ext (by ext v; simp)
  map_rel_iff' {R S} := by
    change S.1.map e.eV.toEmbedding ⊆ R.1.map e.eV.toEmbedding ↔ S.1 ⊆ R.1
    exact Finset.map_subset_map

end CutGraph.RelabelIso

end DISFact
