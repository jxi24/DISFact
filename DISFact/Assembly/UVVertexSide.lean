import DISFact.Assembly.UVVertexInput
import DISFact.Assembly.UVCtCurrentLimit

/-!
# [R.15a.3.p2.v177]–[R.15a.3.p2.v185] `VertexSide` from the per-graph loop input (B62 V11)

[R.15a.3.p2.v178] `GraphInput` is the per-graph hypothesis: for the routing of every labelling, the loop input
[R.15a.3.p2.v171] and the value of its trees. [R.15a.3.p2.v184]: `GraphInput` on the four vertex graphs gives
`VertexSide` [R.15a.3.p2.v138a]. [R.15a.3.p2.v185]: on `vertexLeft` only the tree value is left.
-/

namespace DISFact.CtGraphs

open DISFact.GE DISFact.CatEarsResidue MeasureTheory Filter Topology Set

variable {th : QCDTheory}

/-- **[R.15a.3.p2.v177]** A routing of `Γ` that comes from the routing [GE.7] of some labelling of `Γ`. -/
def LabelRoute {nf : ℕ} {Γ : CutGraph nf} (R : MomentumRouting Γ) : Prop :=
  ∃ (σV : Equiv.Perm (Fin Γ.g.nV)) (σH : Equiv.Perm (Fin Γ.g.nH)) (R' : MomentumRouting (Γ.relabel σV σH)),
    routing (Γ.relabel σV σH) = some R' ∧ R'.unrelabel = R

/-- **[R.15a.3.p2.v178] The per-graph input of V11**, the same for the four vertex graphs: for the routing of every
labelling there are a UV loop, a constant and trees with the loop input [R.15a.3.p2.v171], and `c (∫B − ∫B₀) = w`. -/
def GraphInput (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf) (i : StructFn) (x Q μr : ℝ) {Γ : CutGraph th.nf}
    (A₀ A₁ : Finset (Fin Γ.g.nV)) (p₀ p₁ : PairProj Γ) (w : ℂ) : Prop :=
  ∀ R : MomentumRouting Γ, LabelRoute R →
    ∃ (u : Fin Γ.g.loops) (c : ℂ) (B B₀ : ({k // k ≠ u} → LF.Momentum) → ℂ), uvSubsOf R = [⟨u, .vertex⟩] ∧
      LoopInput (vtxTerms A₀ A₁ p₀ p₁ { Term.base (disKin th ct T i x Q μr) R with uvSub := uvSubsOf R }) u c B B₀ ∧
      c * ((∫ b, B b) - ∫ b, B₀ b) = w

/-- **[R.15a.3.p2.v179] The UV value of every labelling from the input:** exactly `P̃(ε)/ε · w` near `ε = 0`. -/
theorem GraphInput.labellings (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf) {Γ : CutGraph th.nf}
    (hI : Γ.IsDIS) (hV : 0 < Γ.g.nV) (hq : ∑ v, qSource Γ v = 0)
    {R₀ R₁ : Region Γ} (hlt : R₁ < R₀) (hall : ∀ R, R = R₀ ∨ R = R₁) {p₀ p₁ : PairProj Γ}
    (h₀ : ∀ t : Term Γ, approxTerm R₀.A t = Finsupp.single (pairRegionTerm p₀ R₀.A t) 1)
    (h₁ : ∀ t : Term Γ, approxTerm R₁.A t = Finsupp.single (pairRegionTerm p₁ R₁.A t) 1)
    (hg : Γ.g.gPower = 2) (hhas : hasCt (Γ := Γ) = false) (hon : ∀ t : Term Γ, onShellInsertion t = false)
    (i : StructFn) (x Q : ℝ) {μr : ℝ} (hμ : 0 < μr) {w : ℂ}
    (hterm : ∀ (σV : Equiv.Perm (Fin Γ.g.nV)) (σH : Equiv.Perm (Fin Γ.g.nH)) (R' : MomentumRouting (Γ.relabel σV σH)),
      remainderUVValueDAt radialDimReg th ct T (Γ.relabel σV σH) i x Q μr R' =
        remainderUVValueDAt radialDimReg th ct T Γ i x Q μr R'.unrelabel)
    (h : GraphInput ct T i x Q μr R₀.A R₁.A p₀ p₁ w) :
    ∀ Γ' ∈ CtGraphs.labellings Γ, ∀ᶠ ε in 𝓝[≠] (0 : ℂ),
      remainderUVValueD radialDimReg th ct T Γ' i x Q μr ε = poleFactor ε / ε * w := by
  classical
  intro Γ' hΓ
  obtain ⟨σ, -, rfl⟩ := Finset.mem_image.mp hΓ
  obtain ⟨R', hR'⟩ := exists_routing_relabel hI.wf hV hq (Canon.hasCutWilson_eq_false_of_isDIS hI.toIsDISBase) σ.1 σ.2
  obtain ⟨u, c, B, B₀, hu, hL, hw⟩ := h R'.unrelabel ⟨σ.1, σ.2, R', hR', rfl⟩
  have hv := hL.value hμ (fun j => by fin_cases j <;> rfl) (fun j => by fin_cases j <;> rfl)
  filter_upwards [hv] with ε hε
  rw [remainderUVValueD_eq_at radialDimReg th ct T _ i x Q μr R' hR', hterm σ.1 σ.2 R',
    remainderUVValueDAt_eq_four radialDimReg ct T hlt hall h₀ h₁ hg hhas hon i x Q μr R'.unrelabel hu ε, hε, hw]

/-- **[R.15a.3.p2.v180]** The `q` sources of a vertex graph cancel. -/
theorem vertexQ_qSource (a : Bool) (f : Fin th.nf) :
    ∑ v, qSource (vertexLeftQ a f) v = 0 ∧ ∑ v, qSource (vertexRightQ a f) v = 0 := by
  constructor <;>
  · refine (Fin.sum_univ_five _).trans ?_
    simp [qSource, VertexKind.photonFlavor]

/-- **[R.15a.3.p2.v180]** The order of a vertex graph is two. -/
theorem vertexQ_gPower (a : Bool) (f : Fin th.nf) :
    (vertexLeftQ a f).g.gPower = 2 ∧ (vertexRightQ a f).g.gPower = 2 := by
  constructor <;> simp [FGraph.gPower, Fin.sum_univ_five, VertexKind.gPower]

/-- **[R.15a.3.p2.v181] [R.15a.3.p2.v179] on the Left graphs.** -/
theorem vertexLeftQ_labellings_value (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf) (a : Bool) (f : Fin th.nf)
    (i : StructFn) (x Q : ℝ) {μr : ℝ} (hμ : 0 < μr) {w : ℂ}
    (h : GraphInput (Γ := vertexLeftQ a f) ct T i x Q μr {0} {0, 3} (.quark 0 1) (.quark 2 1) w) :
    ∀ Γ' ∈ labellings (vertexLeftQ a f), ∀ᶠ ε in 𝓝[≠] (0 : ℂ),
      remainderUVValueD radialDimReg th ct T Γ' i x Q μr ε = poleFactor ε / ε * w :=
  GraphInput.labellings (R₀ := vertexLeftQR₀ a f) (R₁ := vertexLeftQR₁ a f) ct T (vertexLeftQ_isDIS a f).1
    (Nat.succ_pos 4) (vertexQ_qSource a f).1 (vertexLeftQ_regions a f).1 (vertexLeftQ_regions a f).2
    (fun t => (vertexLeftQ_approxTerm a f t).1) (fun t => (vertexLeftQ_approxTerm a f t).2) (vertexQ_gPower a f).1
    (vertexLeftQ_hasCt a f) (vertexLeftQ_onShellInsertion_any a f) i x Q hμ
    (vertexLeftQ_remainderUVValueDAt_unrelabel radialDimReg th ct T a f · · i x Q μr ·) h

end DISFact.CtGraphs
