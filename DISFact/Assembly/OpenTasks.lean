import DISFact.Regions.Hypotheses

/-!
# Open one-loop tasks: the H5 clause `dimReg` as a theorem ([R.15c])

The H5 clause `ApproximatorBounds.dimReg` (B21 (c2.0); added by decision of the project lead,
2026-12-07, option (a)) asks for dim-reg continuity [R.15a.d4] of the `d`-extended remainder of every
forward graph with `gPower ≤ 2`. At one loop it is expected to be a theorem. The statements below
split it by forward-graph family; [R.15c] assembles them, so once [R.15c.1]–[R.15c.4] are proved the
clause can be dropped from H5 (it then follows from H1 finiteness, H3, H4 and the 4-d integrability
of the remainder).

Families are of forward graphs, not of cuts: the virtual vertex correction, the real emission
`q → q g` and the self-energy insertions on the quark line are cuts of the same quark-initiated
forward graphs, so they form one task ([R.15c.4]).
-/

namespace DISFact

open Filter MeasureTheory Set

variable {th : QCDTheory}

/-- **[R.15c.d1]** A forward graph has a counterterm vertex. -/
def FGraph.HasCtVertex {nf : ℕ} (G : FGraph nf) : Prop :=
  ∃ v, ((G.kind v).ctOrder).isSome

/-- **[R.15c.d2]** A forward graph is gluon-initiated: a gluon half-edge sits at the target blob. -/
def FGraph.GluonInitiated {nf : ℕ} (G : FGraph nf) : Prop :=
  ∃ h, G.kind (G.vtx h) = .target ∧ G.field h = .gluon

/-- **[R.15c.1] (TODO)** The H5 clause `dimReg` for the forward graphs with `gPower = k ≤ 1` (the
handbag at `k = 0`, the `O(g)` target-gluon graphs at `k = 1`): no loop beyond the target loops. -/
theorem dimRegContinuity_lowOrder (ren : MSbarScheme th radialDimReg) (hren : ren.Valid)
    (T : TargetSubgraph th.nf) (hT : T.CollinearScaling) (hfin : ren.FiniteFor T 2)
    (hLR : LeadingRegions.InclusiveDIS ren T) {k : ℕ} (hk : k ≤ 1) (i : StructFn)
    (x : Ioo (0 : ℝ) 1) {μr : ℝ} (hμr : 0 < μr) {G : FGraph th.nf} (hG : G ∈ forwardGraphs th.nf k)
    (hrem : ∀ᶠ Q in atTop, Integrable
      (sumCuts k G fun Γ => regionRemainder th ren.ct T Γ i x Q μr) (fwdMeasure G)) :
    DimRegContinuityAt ren T k i x μr G := by
  sorry

/-- **[R.15c.2] (TODO)** The H5 clause `dimReg` for the one-loop counterterm graphs (`ctCurrent` at
the photon vertex, `ctQuark` on the quark line; [GE.15d] with the Q-H1 rules). -/
theorem dimRegContinuity_counterterm (ren : MSbarScheme th radialDimReg) (hren : ren.Valid)
    (T : TargetSubgraph th.nf) (hT : T.CollinearScaling) (hfin : ren.FiniteFor T 2)
    (hLR : LeadingRegions.InclusiveDIS ren T) (i : StructFn)
    (x : Ioo (0 : ℝ) 1) {μr : ℝ} (hμr : 0 < μr) {G : FGraph th.nf} (hG : G ∈ forwardGraphs th.nf 2)
    (hct : G.HasCtVertex)
    (hrem : ∀ᶠ Q in atTop, Integrable
      (sumCuts 2 G fun Γ => regionRemainder th ren.ct T Γ i x Q μr) (fwdMeasure G)) :
    DimRegContinuityAt ren T 2 i x μr G := by
  sorry

/-- **[R.15c.3] (TODO)** The H5 clause `dimReg` for the gluon-initiated one-loop forward graphs
(`γ* g → q q̄`), without counterterm vertices. -/
theorem dimRegContinuity_gluon (ren : MSbarScheme th radialDimReg) (hren : ren.Valid)
    (T : TargetSubgraph th.nf) (hT : T.CollinearScaling) (hfin : ren.FiniteFor T 2)
    (hLR : LeadingRegions.InclusiveDIS ren T) (i : StructFn)
    (x : Ioo (0 : ℝ) 1) {μr : ℝ} (hμr : 0 < μr) {G : FGraph th.nf} (hG : G ∈ forwardGraphs th.nf 2)
    (hct : ¬ G.HasCtVertex) (hg : G.GluonInitiated)
    (hrem : ∀ᶠ Q in atTop, Integrable
      (sumCuts 2 G fun Γ => regionRemainder th ren.ct T Γ i x Q μr) (fwdMeasure G)) :
    DimRegContinuityAt ren T 2 i x μr G := by
  sorry

/-- **[R.15c.4] (TODO)** The H5 clause `dimReg` for the quark-initiated one-loop forward graphs
without counterterm vertices: their cuts are the virtual vertex correction, the real emission
`q → q g` and the self-energy insertions on the quark line. -/
theorem dimRegContinuity_quark (ren : MSbarScheme th radialDimReg) (hren : ren.Valid)
    (T : TargetSubgraph th.nf) (hT : T.CollinearScaling) (hfin : ren.FiniteFor T 2)
    (hLR : LeadingRegions.InclusiveDIS ren T) (i : StructFn)
    (x : Ioo (0 : ℝ) 1) {μr : ℝ} (hμr : 0 < μr) {G : FGraph th.nf} (hG : G ∈ forwardGraphs th.nf 2)
    (hct : ¬ G.HasCtVertex) (hq : ¬ G.GluonInitiated)
    (hrem : ∀ᶠ Q in atTop, Integrable
      (sumCuts 2 G fun Γ => regionRemainder th ren.ct T Γ i x Q μr) (fwdMeasure G)) :
    DimRegContinuityAt ren T 2 i x μr G := by
  sorry

/-- **[R.15c] The H5 clause `dimReg` at one loop** from the family statements [R.15c.1]–[R.15c.4]:
for a valid scheme with `radialDimReg`, a target obeying H3, H1 finiteness and H4, every forward
graph with `gPower = k ≤ 2` whose summed 4-d remainder is integrable for large `Q` (H5
`integrable`) has dim-reg continuity [R.15a.d4]. -/
theorem dimRegContinuity_oneLoop (ren : MSbarScheme th radialDimReg) (hren : ren.Valid)
    (T : TargetSubgraph th.nf) (hT : T.CollinearScaling) (hfin : ren.FiniteFor T 2)
    (hLR : LeadingRegions.InclusiveDIS ren T) {k : ℕ} (hk : k ≤ 2) (i : StructFn)
    (x : Ioo (0 : ℝ) 1) {μr : ℝ} (hμr : 0 < μr) {G : FGraph th.nf} (hG : G ∈ forwardGraphs th.nf k)
    (hrem : ∀ᶠ Q in atTop, Integrable
      (sumCuts k G fun Γ => regionRemainder th ren.ct T Γ i x Q μr) (fwdMeasure G)) :
    DimRegContinuityAt ren T k i x μr G := by
  rcases Nat.lt_or_ge k 2 with h | h
  · exact dimRegContinuity_lowOrder ren hren T hT hfin hLR (by omega) i x hμr hG hrem
  obtain rfl : k = 2 := by omega
  by_cases hct : G.HasCtVertex
  · exact dimRegContinuity_counterterm ren hren T hT hfin hLR i x hμr hG hct hrem
  by_cases hg : G.GluonInitiated
  · exact dimRegContinuity_gluon ren hren T hT hfin hLR i x hμr hG hct hg hrem
  · exact dimRegContinuity_quark ren hren T hT hfin hLR i x hμr hG hct hg hrem

end DISFact
