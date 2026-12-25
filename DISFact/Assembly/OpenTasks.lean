import DISFact.Assembly.DimRegLowOrder
import DISFact.Graphs.LowOrderTree
import DISFact.Graphs.LowOrderBubble
import DISFact.Assembly.LowOrderChainBridge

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

open Topology in
/-- **[R.15c.1.h63] Bubble terms reduce to the 4-d value:** for a term of a `k ≤ 1` DIS graph
with a [R.15c.1.h44] bubble, without PDF data, counterterm vertices, on-shell insertion or UV
subtraction, the `d`-side of [R.15c.1.h22] is `0` ([R.15c.1.h62], and [R.15a.d1a] has no
`uvSub` entry), so the per-term claim of [R.15c.1.h19] follows from `termEval u = 0` (the
`Tr tᵃ = 0` of the closed quark loop, open). -/
theorem tendsto_term_photonBubble {k : ℕ} (hk : k ≤ 1) {Γ : CutGraph th.nf}
    (hΓ : Γ ∈ disGraphs th.nf k) (hbub : Γ.g.PhotonBubble) {u : GE.Term Γ}
    (hpdf : u.kin.pdf = none) (hpc : u.pdfCt = none) (hhas : GE.hasCt (Γ := Γ) = false)
    (hos : GE.onShellInsertion u = false) (huv : u.uvSub = []) (h4 : GE.termEval u = 0) :
    Integrable (GE.termEval u) ∧
      Tendsto (fun ε => GE.termEvalD radialDimReg u ε - termUVValueD (th := th) radialDimReg u ε)
        (𝓝[≠] 0) (𝓝 (∫ ℓ, GE.termEval u ℓ)) := by
  simp only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hΓ
  obtain ⟨hdis, hg⟩ := hΓ
  have hd : ∀ ε, GE.termEvalD radialDimReg u ε = 0 :=
    GE.termEvalD_radial_eq_zero_of_photonBubble hdis (hg ▸ hk) hbub u hpdf hpc
  have hU : ∀ ε, termUVValueD (th := th) radialDimReg u ε = 0 := by
    intro ε
    simp [termUVValueD, hpdf, hpc, hhas, hos, huv]
  rw [h4]
  refine ⟨integrable_zero _ _ _, ?_⟩
  simp only [hd, hU, sub_zero, Pi.zero_apply, integral_zero]
  exact tendsto_const_nhds

/-- **[R.15c.1] (TODO)** The H5 clause `dimReg` for the forward graphs with `gPower = k ≤ 1` (the
handbag at `k = 0`, the `O(g)` target-gluon graphs at `k = 1`): no loop beyond the target loops.
Reduced by [R.15c.1.h19] (= [R.15c.1.h12] + [R.15c.1.h15]) to per-term integrability and the
per-term `ε → 0` limit of the remainder expressions, and by [R.15c.1.h26] to routed graphs and
terms that are not on-shell insertions (B61, "Term by term"). -/
theorem dimRegContinuity_lowOrder (ren : MSbarScheme th radialDimReg) (hren : ren.Valid)
    (T : TargetSubgraph th.nf) (hT : T.CollinearScaling) (hfin : ren.FiniteFor T 2)
    (hLR : LeadingRegions.InclusiveDIS ren T) {k : ℕ} (hk : k ≤ 1) (i : StructFn)
    (x : Ioo (0 : ℝ) 1) {μr : ℝ} (hμr : 0 < μr) {G : FGraph th.nf} (hG : G ∈ forwardGraphs th.nf k)
    (hrem : ∀ᶠ Q in atTop, Integrable
      (sumCuts k G fun Γ => regionRemainder th ren.ct T Γ i x Q μr) (fwdMeasure G)) :
    DimRegContinuityAt ren T k i x μr G := by
  -- one-graph reduction, term by term [R.15c.1.h19]; what remains is, per term of the remainder
  -- expressions, 4-d integrability and the `ε → 0` limit (B61, "Term by term"; tree terms:
  -- [R.15c.1.h18])
  -- trivial cases (no routing, on-shell insertions, no counterterm vertex): [R.15c.1.h26]
  refine dimRegContinuityAt_of_terms (Eventually.of_forall fun Q s hs u hu => ?_)
  have hΓ : (⟨G, s⟩ : CutGraph th.nf) ∈ disGraphs th.nf k := by
    simp only [cutsOf, Finset.mem_filter, Finset.mem_univ, true_and] at hs
    exact hs
  refine tendsto_term_lowOrder radialDimReg ren.ct T hk hΓ i x Q μr hu ?_
  intro R hR hroute hkin huv hct hhas hos
  have huv0 : GE.uvSubsOf R = [] := uvSubsOf_eq_nil_of_lowOrder hk hΓ R
  have hΓ' := hΓ
  simp only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hΓ'
  obtain ⟨hdis, hg⟩ := hΓ'
  have hlow : G.gPower ≤ 1 := hg ▸ hk
  have hpdf : u.kin.pdf = none := by rw [hkin]; rfl
  by_cases hbub : G.PhotonBubble
  · -- Bubble: `Tr tᵃ = 0` [R.15c.1.h82] and gluon projections on gluon lines [R.15c.1.h84].
    refine tendsto_term_photonBubble hk hΓ hbub hpdf hct hhas hos (huv.trans huv0)
      (GE.termEval_eq_zero_of_preIntegrand u (huv.trans huv0) fun r L η => ?_)
    have hw := regionRemainderExpr_pairGluonWF th ren.ct T _ i x Q μr hR u hu
    refine GE.preIntegrand_eq_zero_of_photonBubble hdis hlow hbub (u.withRes r) hpdf
      (fun hL hR' h => ?_) L η
    obtain ⟨h1, h2⟩ := hw hL hR' h
    have h1' : G.field hL = .gluon := h1
    have h2' : G.field hR' = .gluon := h2
    simp [h1', h2', FieldKind.quarkLike]
  · have htree := GE.hardShape_eq_tree_of_mem_disGraphs hk hΓ hbub R
    have hcoverage :
        (u.pairProj = [] ∧ ∃ hss, GE.openChains u = some hss ∧
          ∀ L η, GE.preIntegrandD u ⟨0, L, 0, true⟩ η 4 = GE.preIntegrand u L η) ∨
          ∃ hs, GE.pairChain u = some hs := by
      rcases regionRemainderExpr_pairProj_lowOrder th ren.ct T hdis hlow i x Q μr hR hu with
        hbase | ⟨r, hl, hr, hp, hL, hR'⟩
      · have hp : u.pairProj = [] := by rw [hbase]; rfl
        obtain ⟨hss, hchains⟩ := GE.openChains_of_lowOrder hdis hlow hbub u hp hpdf
        exact Or.inl ⟨hp, hss, hchains,
          GE.preIntegrandD_four_eq_of_openChains hdis hlow hbub u hpdf hp hchains⟩
      · exact Or.inr (GE.pairChain_of_region_lowOrder hdis hlow hbub r u hpdf hp hL hR')
    -- The pair-projected bridge at d = 4 and the analytic limits of [R.15c.1.h22] remain.
    sorry

/-- **[R.15c.2]** The H5 clause `dimReg` for the one-loop counterterm graphs (`ctCurrent` at
the photon vertex, `ctQuark` on the quark line; [GE.15d] with the Q-H1 rules). Trivial with
[R.15a.d1]: the 4-d remainder integrand ([GE.14]) and the `d`-extended remainder [R.15a.d2a]
of a counterterm graph are both `0` (empty outer space). -/
theorem dimRegContinuity_counterterm (ren : MSbarScheme th radialDimReg) (hren : ren.Valid)
    (T : TargetSubgraph th.nf) (hT : T.CollinearScaling) (hfin : ren.FiniteFor T 2)
    (hLR : LeadingRegions.InclusiveDIS ren T) (i : StructFn)
    (x : Ioo (0 : ℝ) 1) {μr : ℝ} (hμr : 0 < μr) {G : FGraph th.nf} (hG : G ∈ forwardGraphs th.nf 2)
    (hct : G.HasCtVertex)
    (hrem : ∀ᶠ Q in atTop, Integrable
      (sumCuts 2 G fun Γ => regionRemainder th ren.ct T Γ i x Q μr) (fwdMeasure G)) :
    DimRegContinuityAt ren T 2 i x μr G := by
  have hct' : ∀ s : Fin G.nV → Bool, GE.hasCt (Γ := (⟨G, s⟩ : CutGraph th.nf)) = true := by
    intro s
    obtain ⟨v, hv⟩ := hct
    simp only [GE.hasCt, List.any_eq_true, List.mem_finRange, true_and]
    exact ⟨v, hv⟩
  filter_upwards with Q
  refine ⟨Empty, inferInstance, 0, fun _ ω => ω.elim, fun _ ω => ω.elim, fun ω => ω.elim,
    integrable_zero_measure, by simp,
    Filter.Eventually.of_forall fun ε => ⟨aestronglyMeasurable_zero_measure _, by simp⟩,
    Filter.Eventually.of_forall fun ε => ?_, ?_⟩
  · rw [integral_zero_measure]
    exact Finset.sum_eq_zero fun s _ => remainderValueDExt_of_hasCt _ _ _ _ _ _ _ _ _ (hct' s) ε
  · rw [integral_zero_measure]
    have h0 : sumCuts 2 G (fun Γ => regionRemainder th ren.ct T Γ i x Q μr) = 0 := by
      funext ℓ
      refine Finset.sum_eq_zero fun s _ => ?_
      have ht : ∀ t : GE.Term (⟨G, s⟩ : CutGraph th.nf), GE.termEval t = 0 := fun t => by
        funext ℓ
        simp [GE.termEval, hct' s, GE.struckEval_of_hasCt t (hct' s)]
      simp [regionRemainder, GE.eval, Finsupp.linearCombination_apply, ht]
    rw [h0]
    simp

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
