import DISFact.Assembly.FactorizeRemainder
import DISFact.Assembly.UVStruckLabelSide
import DISFact.Assembly.UVVertexRightInput
import DISFact.Assembly.UVVertexTreeValue
import DISFact.Assembly.OrderTwoMatchingLimit
import DISFact.Assembly.WilsonOneAnti
import DISFact.Assembly.WilsonTwoTransG
import DISFact.Assembly.H3TwoGluon

/-!
# Chapter 8 — PDFs and coefficient functions: assembly (P4), second part

After the Ward identity (P1), the sum of the subtraction terms `C_R Γ` over all DIS cut graphs
with `gPower = k` and their regions reorganizes into `∑_{j ≤ k/2} ∑_a C^{(j)}_{i,a} ⊗
f^{(k−2j)}_{a}`, with the target-independent coefficients of [A.1] (powers of `a_s`) and the
MS-bar PDFs of [R.11] (powers of `g_s/(4π)`; decision Q-D6, 2026-12-02). From [R.15a.3.p2] on; the
first part is `FactorizeRemainder.lean`.
-/

namespace DISFact

open Filter Set Topology MeasureTheory Asymptotics

variable {th : QCDTheory} {D : DimReg}

/-- **[R.15a.3.p2] Each vertex `uvSub` cancels its `ctCurrent` graph in the limit**
(B95 (A) and Q-TLEG, project lead 2026-12-22): for the hypotheses of [R.15a] and all large
`Q`, the UV values [R.15a.d1] of the `Keep` graphs [R.15a.3.keep] with `gPower = k` outside the
struck-line class [R.15a.3.struck] sum to a function that tends to a power-suppressed limit `L Q`,
`L = O((m/Q)^p log^N(Q/m))`. At `k = 2` these are the
`ctCurrent` handbags, value `δ₁ (Born − T₀ Born)`, and the vertex graphs, whose `uvSub` has the
value `−δ₁ (Born − T₀ Born) + o(1)` ([G.35s.5a]); the other graphs of the class have neither. The
regrouping of the counterterm graphs is [R.15a.3.p2h], [R.15a.3.p2i], [R.15a.3.p2f.h29]. Paper
check: `NOTES/design-target-legs.md` §3.
Old → new: `∑ = 0` near `ε = 0` over the counterterm graphs alone, by the pairs
`ctCurrent`/`ctQuark` on a target leg → this limit. The `ctQuark` graphs on target legs are no longer
DIS graphs ([R.15a.3.c18]), so the old statement is false (`2δ₁ (Born − T₀ Born)` is left).
Old → new (project lead, 2026-12-23; B62, B100 case 3): limit `0` → power-suppressed `L Q`, and new
hypothesis `ξ = 1` (`th.gaugeParam = 1`), as in [R.15a.3.E]. The poles cancel, but the `ε`-slope of the
photon projector [GE.E23b] in the `ctCurrent` graphs leaves a finite rest of relative size `O(m²/Q²)`
that the subtraction side does not have; for `ξ ≠ 1` a pole is left too (paper argument). A
treatment of the power-suppressed terms themselves is a later extension (project lead). -/
theorem tendsto_sum_vertexClass_remainderUVValueD (hξ : th.gaugeParam = 1)
    (ren : MSbarScheme th radialDimReg)
    (hren : ren.Valid) (T : TargetSubgraph th.nf) (hT : T.CollinearScaling)
    (hfin : ren.FiniteFor T 2) (hW : GraphRemainderSuppressed ren T 0) {k : ℕ} (hk : k ≤ 2)
    (i : StructFn) (x : Ioo (0 : ℝ) 1) {μr : ℝ} (hμr : 0 < μr) :
    ∃ L : ℝ → ℂ, (∃ p > (0 : ℝ), ∃ N : ℕ, L =O[atTop] powerScale T.m p N) ∧
      ∀ᶠ Q in atTop,
      Tendsto (fun ε => ∑ Γ ∈ ((disGraphs th.nf k).filter (fun Γ => Keep Γ)).filter
          (fun Γ => ¬ StruckClass Γ),
          remainderUVValueD radialDimReg th ren.ct T Γ i x Q μr ε) (𝓝[≠] 0) (𝓝 (L Q)) := by
  rcases Nat.lt_or_ge k 2 with hk2 | hk2
  · refine ⟨fun _ => 0, ⟨1, one_pos, 0, isBigO_zero _ _⟩,
      Eventually.of_forall fun Q => tendsto_const_nhds.congr fun ε => ?_⟩
    refine (Finset.sum_eq_zero fun Γ hΓ => ?_).symm
    rw [remainderUVValueD_eq_zero_of_lowOrder radialDimReg ren.ct T (by omega)
      (Finset.mem_filter.mp (Finset.mem_filter.mp hΓ).1).1 i x Q μr]
    rfl
  obtain rfl : k = 2 := le_antisymm hk hk2
  -- `k = 2`: vertex `uvSub` against `ctCurrent` ([R.15a.3.p2.v138]) from the four vertex inputs ([R.15a.3.p2.v269b])
  refine CtGraphs.tendsto_sum_vertexClass_of_vertexSide hξ ren hren T hT hfin hW i x hμr
    (CtGraphs.vertexSide_of_input ren T i x hμr ?_)
  filter_upwards [eventually_ne_atTop 0] with Q hQ f
  exact CtGraphs.vertexInput_all hξ ren.ct T f i x.2.1 x.2.2 hQ μr

/-- **[R.15a.3.p3] The struck-line `uvSub` cancels the cut-line `ctQuark` graphs in the
limit** (B95 (A) and Q-TLEG, project lead 2026-12-22): for the hypotheses of [R.15a] and
all large `Q`, the UV values [R.15a.d1] of the `Keep` graphs with `gPower = k` in the struck-line
class [R.15a.3.struck] sum to a function that tends to a power-suppressed limit `L Q`,
`L = O((m/Q)^p log^N(Q/m))`. At `k = 2` each of the two cut-line
`ctQuark` graphs has the value `−½ δ₂ (Born − T₀ Born)` (B94 item 2 (A)) and the `uvSub` of each
virtual struck-line cut `+½ δ₂ (Born − T₀ Born)` at `ε = 0` up to `o(1)` (B93 (A)); the real cut has
neither. For `ξ ≠ 1` all of these values are `0`, so `L = 0`. Check: last section of B95.
Old → new: the graphs without counterterm vertex (vertex against leg self-energy `uvSub`s) → the
struck-line class. The leg self-energies are no longer DIS graphs; the vertex graphs moved to
[R.15a.3.p2]. The two classes together are the same set of graphs as before.
Old → new (project lead, 2026-12-24; B95): limit `0` → power-suppressed `L Q`. At `ξ = 1` the poles
cancel, but the `ε`-slope of the photon projector [GE.E23b] in the `ctQuark` graphs leaves a finite
rest, `−½` times that of [R.15a.3.p2] (numerics and paper argument). -/
theorem tendsto_sum_struckClass_remainderUVValueD (ren : MSbarScheme th radialDimReg)
    (hren : ren.Valid) (T : TargetSubgraph th.nf) (hT : T.CollinearScaling)
    (hfin : ren.FiniteFor T 2) (hW : GraphRemainderSuppressed ren T 0) {k : ℕ} (hk : k ≤ 2)
    (i : StructFn) (x : Ioo (0 : ℝ) 1) {μr : ℝ} (hμr : 0 < μr) :
    ∃ L : ℝ → ℂ, (∃ p > (0 : ℝ), ∃ N : ℕ, L =O[atTop] powerScale T.m p N) ∧
      ∀ᶠ Q in atTop,
      Tendsto (fun ε => ∑ Γ ∈ ((disGraphs th.nf k).filter (fun Γ => Keep Γ)).filter
          (fun Γ => StruckClass Γ),
          remainderUVValueD radialDimReg th ren.ct T Γ i x Q μr ε) (𝓝[≠] 0) (𝓝 (L Q)) := by
  rcases Nat.lt_or_ge k 2 with hk2 | hk2
  · refine ⟨fun _ => 0, ⟨1, one_pos, 0, isBigO_zero _ _⟩,
      Eventually.of_forall fun Q => tendsto_const_nhds.congr fun ε => ?_⟩
    refine (Finset.sum_eq_zero fun Γ hΓ => ?_).symm
    rw [remainderUVValueD_eq_zero_of_lowOrder radialDimReg ren.ct T (by omega)
      (Finset.mem_filter.mp (Finset.mem_filter.mp hΓ).1).1 i x Q μr]
    rfl
  obtain rfl : k = 2 := le_antisymm hk hk2
  -- `k = 2`: struck-line `uvSub` against cut-line `ctQuark`; `ξ ≠ 1`: [R.15a.3.p3.s157], `ξ = 1`: [R.15a.3.p3.s140]
  exact CtStruck.tendsto_sum_struckClass_two ren hren T hT hfin hW i x hμr fun hξ => struckSide hξ ren T i x hμr

/-- **[R.15a.3] B21 (c2.i)–(c2.iii): the dim-reg values of the UV subtractions vanish in
the sum over graphs.** For the hypotheses of [R.15a] and all large `Q`, the dim-reg values
[R.15a.d1] of the UV subtractions of the remainders, summed over all DIS cut graphs with
`gPower = k` (counterterm graphs included), tend to `0` as `ε → 0`. By the decomposition of
`NOTES/blockers/B21.md` this is `DR[(1 − T_H)(s + Γ_ct)] − DR[(1 − T_H) s_c] → 0`: (c2.i), (c2.ii)
[G.35s.5a] at the real and on-shell kinematics, (c2.iii) `T_H`-invariance of `s_c`.
Restricted to the `Keep` graphs [R.15a.3.keep] by B67 (Codex proposal approved by the project
lead 2026-12-14; old statement: the sum over all DIS cut graphs at `gPower = k`); the other graphs
are [R.15a.3.E].
Old → new (project lead, 2026-12-23): limit `0` → a power-suppressed limit `L Q`, and `ξ = 1`; `L` is
the sum of the limits of [R.15a.3.p2] and [R.15a.3.p3] (2026-12-24). -/
theorem tendsto_sum_remainderUVValueD (hξ : th.gaugeParam = 1)
    (ren : MSbarScheme th radialDimReg)
    (hren : ren.Valid) (T : TargetSubgraph th.nf) (hT : T.CollinearScaling)
    (hfin : ren.FiniteFor T 2) (hW : GraphRemainderSuppressed ren T 0) {k : ℕ} (hk : k ≤ 2)
    (i : StructFn) (x : Ioo (0 : ℝ) 1) {μr : ℝ} (hμr : 0 < μr) :
    ∃ L : ℝ → ℂ, (∃ p > (0 : ℝ), ∃ N : ℕ, L =O[atTop] powerScale T.m p N) ∧
      ∀ᶠ Q in atTop,
      Tendsto (fun ε => ∑ Γ ∈ (disGraphs th.nf k).filter (fun Γ => Keep Γ),
          remainderUVValueD radialDimReg th ren.ct T Γ i x Q μr ε) (𝓝[≠] 0) (𝓝 (L Q)) := by
  obtain ⟨L₃, ⟨p₃, hp₃, N₃, hL₃⟩, h₃⟩ :=
    tendsto_sum_struckClass_remainderUVValueD ren hren T hT hfin hW hk i x hμr
  obtain ⟨L₂, ⟨p₂, hp₂, N₂, hL₂⟩, h₂⟩ :=
    tendsto_sum_vertexClass_remainderUVValueD hξ ren hren T hT hfin hW hk i x hμr
  refine ⟨fun Q => L₃ Q + L₂ Q, isBigO_add_powerScale T.m_pos hp₃ hp₂ hL₃ hL₂, ?_⟩
  filter_upwards [h₃, h₂] with Q h h'
  refine (h.add h').congr fun ε => ?_
  exact Finset.sum_filter_add_sum_filter_not _ _ _

/-- **[R.15a.3.E.h1] The low-order case of [R.15a.3.E]** (B67): at `gPower = k ≤ 1` a DIS cut
graph has no counterterm vertex ([R.15a.3.p2d]) and no [GE.19a] entry ([R.15c.1.h38]), so the UV
value [R.15a.d1] of every graph, in particular of every graph failing [R.15a.3.keep], is `0`
([R.15a.3.p3.h1]) for every `ε`. -/
theorem sum_notKeep_remainderUVValueD_lowOrder (D : DimReg) (ct : CounterTerms th.nf)
    (T : TargetSubgraph th.nf) {k : ℕ} (hk : k ≤ 1) (i : StructFn) (x Q μr : ℝ) (ε : ℂ) :
    ∑ Γ ∈ (disGraphs th.nf k).filter (fun Γ => ¬ Keep Γ),
      remainderUVValueD D th ct T Γ i x Q μr ε = 0 := by
  refine Finset.sum_eq_zero fun Γ hΓ => ?_
  have hm := (Finset.mem_filter.mp hΓ).1
  have hc : GE.hasCt (Γ := Γ) = false := by
    by_contra h
    have := two_le_of_mem_disGraphs_hasCt hm (Bool.not_eq_false _ ▸ h)
    omega
  rw [remainderUVValueD_eq_zero_of_uvSubsOf_nil D ct T i x Q μr hc
    fun R _ => uvSubsOf_eq_nil_of_lowOrder hk hm R]
  rfl

/-- **[R.15a.3.E.h2n] The order-two non-`Keep` UV values tend to a multiple of the
two-flavour cat's-ears tree values** ((A-pw), project lead 2026-12-21, B67, section "E.h2p route";
two-flavour form: lead decision 2026-12-22, B67 "E.h2 S9" fix (a)): for the hypotheses of [R.15a]
there are coefficients `c f g = O(1)` such that, for all large `Q`, the values [R.15a.d1] summed
over the DIS cut graphs with `gPower = 2` failing [R.15a.3.keep] tend to
`Σ_{f,g} c f g Q · V_{fg}(Q)`, `V_{fg}` the `k = 0` two-flavour cat's-ears tree value
[R.15a.3.E.h2v7] at `F1` (`V_{ff}` = [R.15a.3.E.h2v], [R.15a.3.E.h2v8]; ordered pairs: the
skeletons for `(f, g)` and `(g, f)` are disjoint classes, [R.15a.3.E.h2s11]).
**Proof** ([R.15a.3.E.h2n18]): the poles of the N1 graphs and of the `ctCurrent` graphs cancel ([R.15a.3.E.h2n16]),
since every labelling of N1 has its [GE.19a] entry ([R.15a.3.E.h2n17], with the root rule [GE.7a'] of B127 (A)). The
coefficients are `c f g = −C_F · 3!8!` for `F1` and `−C_F · 3!8! · r(Q)` for `F2`, with `r = P·q/(P² + (P·q)²/Q²)`
([R.15a.3.E.h2w82]), `|r| ≤ 2x`; `3!8!` is the number of labellings of a tree graph.
Old → new (B103 (D), project lead 2026-12-23): new hypothesis `ξ = 1` (`th.gaugeParam = 1`), as in
[P5.1]; general `ξ` is deferred (#57). -/
theorem tendsto_sum_notKeep_remainderUVValueD_two_catEars (hξ : th.gaugeParam = 1)
    (ren : MSbarScheme th radialDimReg)
    (hren : ren.Valid) (T : TargetSubgraph th.nf) (hT : T.CollinearScaling)
    (hfin : ren.FiniteFor T 2)
    (i : StructFn) (x : Ioo (0 : ℝ) 1) {μr : ℝ} (hμr : 0 < μr) :
    ∃ c : Fin th.nf → Fin th.nf → ℝ → ℂ, (∀ f g, c f g =O[atTop] (fun _ => (1 : ℝ))) ∧
      ∀ᶠ Q in atTop,
        Tendsto (fun ε => ∑ Γ ∈ (disGraphs th.nf 2).filter (fun Γ => ¬ Keep Γ),
            remainderUVValueD radialDimReg th ren.ct T Γ i x Q μr ε) (𝓝[≠] 0)
          (𝓝 (∑ f, ∑ g, c f g Q * catEarsTreeValueFG th ren.ct T f g .F1 x Q μr)) := by
  exact CtGraphs.exists_coeff_tendsto_sum_notKeep hξ ren hren T hT hfin i x.2.1 x.2.2 hμr

namespace CtGraphs

open DISFact.GE

/-- **[P5.S.h4]** On an order-zero DIS graph with no region the `d`-extended remainder [R.15a.d2] is the
dim-reg value of the graph. The case without a region of [R.15a.3.p2.v130a]. -/
theorem remainderValueDExt_of_isEmpty (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf) {Γ : CutGraph th.nf}
    (hΓ : Γ ∈ disGraphs th.nf 0) (hE : IsEmpty (Region Γ)) (i : StructFn) (x Q μr : ℝ) (ε : ℂ) :
    remainderValueDExt radialDimReg th ct T Γ i x Q μr ε = evalD radialDimReg (disExpr th ct T Γ i x Q μr) ε := by
  rw [remainderValueDExt, remainderUVValueD_eq_zero_of_lowOrder radialDimReg ct T (by norm_num) hΓ, Pi.zero_apply,
    sub_zero]
  have h3 := Subtraction.map_remainder_eq (fun R' => (approx T Γ R' x Q).toAddMonoidHom)
    (disExpr th ct T Γ i x Q μr) (AddMonoidHom.id _)
  rw [Finset.univ_eq_empty, Finset.sum_empty, sub_zero] at h3
  exact congrArg (fun e => evalD radialDimReg e ε) h3

/-- **[P5.S.h5] The dim-reg `F1` value of tree cut 1 of the cat's ears** is `2/(d − 2)` times the integral of
its 4-d integrand, `d = 4 − 2ε`. Parallels [R.15a.3.E.h2z1c], without the counterterm coefficient. -/
theorem evalD_catEarsFGCut1_F1 (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf) (hT : T.CollinearScaling)
    (f g : Fin th.nf) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (Q μr : ℝ) (ε : ℂ) :
    evalD radialDimReg (disExpr th ct T (catEarsFGCut1 f g) .F1 x Q μr) ε = 2 / ((4 - 2 * ε) - 2) *
      ∫ ℓ, disIntegrand th ct T (catEarsFGCut1 f g) .F1 x Q μr ℓ ∂fwdMeasure (catEarsFG f g).g := by
  obtain ⟨⟨R, hR⟩, -⟩ := exists_routing_catEarsFG_cuts f g
  have hadj := tgtAdj_catEarsFGCut1 f g
  have hu := uvSubsOf_eq_nil_of_tgtAdj R hadj.1
  rw [evalD_disExpr_of_tree radialDimReg ct T .F1 x Q μr hR (GE.hardShape_eq_tree_of_target_lines R hadj.1)
    (fun t _ => onShellInsertion_eq_false_of_target t fun h _ => (hadj.1 h).imp_right Or.inl) ε, hu,
    base_with_uvSub_nil]
  have hc : ctCoeff (Term.base (disKin th ct T .F1 x Q μr) R) ε = 1 := by
    simp [ctCoeff, catEarsFGCut1, catEarsFG, Fin.prod_univ_succ, VertexKind.ctOrder]
  have hn : (catEarsFGCut1 f g).g.gPower - 2 * ctOrderSum (Γ := catEarsFGCut1 f g) = 0 := by
    simp [catEarsFGCut1, catEarsFG, FGraph.gPower, ctOrderSum, Fin.sum_univ_three, VertexKind.gPower, VertexKind.ctOrder]
  have hcf : FR.couplingFactor μr ε 0 = 1 := by simp [FR.couplingFactor]
  rw [hc, hn, hcf, one_mul, one_mul]
  let R' := routingTreeToCL f g R
  have h8 := treeValue_catEarsCtCurrentLeftFG_F1' f g (Equiv.refl _) (Equiv.refl _)
      (disKin th ct T .F1 x Q μr) rfl rfl R'
      (pinMeasure (pinPlus (Term.base (disKin th ct T .F1 x Q μr) R'))) ε
  have z1 := treeValue_zero_catEarsCtCurrentLeftFG th ct T hT f g .F1 hx0 hx1 Q μr R'
  have h9 := h8.trans (congrArg _ z1)
  refine Eq.trans ?_ h9
  rw [pinMeasure_of_none _ (pinPlus_dis _ rfl), pinMeasure_of_none _ (pinPlus_dis _ rfl)]
  refine congrArg _ (funext fun η => integral_congr_ae (ae_of_all _ fun ℓ => ?_))
  exact (termEvalDAt_catEarsCtCurrentLeftFG_eq_tree f g (disKin th ct T .F1 x Q μr) rfl R' ℓ η ε).symm

/-- **[P5.S.h6]** The swapped cut of the cat's ears has the dim-reg value of tree cut 1 with the flavours
exchanged ([R.15a.3.E.h2x1]). Parallels [R.15a.3.E.h2s10]. -/
theorem evalD_catEarsFG_cut_swap (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf) (f g : Fin th.nf)
    (i : StructFn) (x Q μr : ℝ) (ε : ℂ) :
    evalD radialDimReg (disExpr th ct T ((catEarsFG g f).relabel catEarsSwapV catEarsSwapH) i x Q μr) ε =
      evalD radialDimReg (disExpr th ct T (catEarsFGCut1 g f) i x Q μr) ε := by
  have hD := catEarsFG_mem_disGraphs g f
  simp only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hD
  exact evalD_disExpr_relabel_of_noCut_two radialDimReg ct T (by simp [FGraph.loops])
    (![0, 2] : Fin 2 → Fin 8) 0 1 (by decide) (cutReps_catEarsFG g f)
    (fun i => by fin_cases i <;> rfl) (fun i => by fin_cases i <;> simp)
    catEarsCombA8 catEarsCombB8 (comb_catEarsFG g f)
    (fun h : Fin 8 => signedUnit_of_two _ (by revert h; decide))
    (fun k R R' η ε => integral_termEvalDAt_eq_noCut_of_comb_two k R R' (cutReps_catEarsFG g f)
      (by simp [FGraph.loops]) (![0, 2] : Fin 2 → Fin 8) (fun i => by fin_cases i <;> rfl) catEarsCombA8 catEarsCombB8
      (comb_catEarsFG g f) η ε
      fun L L' hL => preIntegrandD_base_route k R R' L L' 0 true η _ hL (fun v => by fin_cases v <;> simp))
    hD.1.wf (Nat.zero_lt_succ _) (by simp [qSource, Fin.sum_univ_succ]) rfl
    (fun k R => onShellInsertion_eq_false_of_target _ fun h => by
      fin_cases h <;> simp [Canon.isCut, Fin.forall_fin_succ]) catEarsSwapV catEarsSwapH
    (fun k hk R η ε L => preIntegrandD_catEarsFG_unrelabel g f _ _ k hk R L η _) i x Q μr ε

/-- **[P5.S.h7]** `2/(d − 2) · V → V` as `ε → 0`, `d = 4 − 2ε`. -/
theorem tendsto_two_div_dim_sub_two_mul (V : ℂ) :
    Tendsto (fun ε : ℂ => 2 / ((4 - 2 * ε) - 2) * V) (𝓝[≠] 0) (𝓝 V) := by
  have hd : ContinuousAt (fun ε : ℂ => (4 - 2 * ε) - 2) 0 :=
    (continuousAt_const.sub (continuousAt_const.mul continuousAt_id)).sub continuousAt_const
  have h0 : (4 - 2 * (0 : ℂ)) - 2 ≠ 0 := by norm_num
  have hc : ContinuousAt (fun ε : ℂ => 2 / ((4 - 2 * ε) - 2) * V) 0 :=
    (continuousAt_const.div hd h0).mul continuousAt_const
  have h := hc.tendsto
  have h2 : (2 : ℂ) / ((4 - 2 * 0) - 2) * V = V := by norm_num
  rw [h2] at h
  exact h.mono_left nhdsWithin_le_nhds

/-- **[P5.S.h8] The `F1` cat's-ears tree value is power suppressed**, from [P5.S.d2] at `k = 0`: for every
`ε` the dim-reg remainder summed over the two cuts is `2/(d − 2)` times the tree value. Parallels
[R.15a.3.E.h2v10] `isBigO_catEarsTreeValueFG`. -/
theorem isBigO_catEarsTreeValueFG_of_graph {ren : MSbarScheme th radialDimReg} {T : TargetSubgraph th.nf}
    (hT : T.CollinearScaling)
    (hW : GraphRemainderSuppressed ren T 0) (f g : Fin th.nf)
    (x : Ioo (0 : ℝ) 1) {μr : ℝ} (hμr : 0 < μr) :
    ∃ p > (0 : ℝ), ∃ N : ℕ,
      (fun Q => catEarsTreeValueFG th ren.ct T f g .F1 x Q μr) =O[atTop] powerScale T.m p N := by
  obtain ⟨L, ⟨p, hp, N, hO⟩, hlim⟩ := hW 0 (by norm_num) .F1 x μr hμr _ (catEarsFG_g_mem_forwardGraphs f g)
  refine ⟨p, hp, N, hO.congr' ?_ EventuallyEq.rfl⟩
  filter_upwards [hlim] with Q h1
  refine tendsto_nhds_unique h1 ?_
  have hne : (![true, true, false] : Fin 3 → Bool) ≠ ![true, false, true] := fun h => by
    simpa using congrFun h 1
  have key : ∀ ε : ℂ, ∑ s ∈ cutsOf th.nf 0 (catEarsFG f g).g,
      remainderValueDExt radialDimReg th ren.ct T ⟨(catEarsFG f g).g, s⟩ .F1 x Q μr ε =
      2 / ((4 - 2 * ε) - 2) * catEarsTreeValueFG th ren.ct T f g .F1 x Q μr := by
    intro ε
    have e1 : remainderValueDExt radialDimReg th ren.ct T ⟨(catEarsFG f g).g, ![true, true, false]⟩ .F1 x Q μr ε = _ :=
      (remainderValueDExt_of_isEmpty ren.ct T (catEarsFG_mem_disGraphs f g) (catEarsFG_isEmpty_region_cut f g _)
        .F1 x Q μr ε).trans (evalD_catEarsFGCut1_F1 ren.ct T hT f g x.2.1 x.2.2 Q μr ε)
    have e2 : remainderValueDExt radialDimReg th ren.ct T ⟨(catEarsFG f g).g, ![true, false, true]⟩ .F1 x Q μr ε = _ :=
      (remainderValueDExt_of_isEmpty ren.ct T (catEarsFG_cut_swap_mem_disGraphs f g)
        (catEarsFG_isEmpty_region_cut f g _) .F1 x Q μr ε).trans
        ((congrArg (fun Γ => evalD radialDimReg (disExpr th ren.ct T Γ .F1 x Q μr) ε) (catEarsFG_cut_swap f g)).trans
          ((evalD_catEarsFG_cut_swap ren.ct T f g .F1 x Q μr ε).trans
            (evalD_catEarsFGCut1_F1 ren.ct T hT g f x.2.1 x.2.2 Q μr ε)))
    rw [cutsOf_catEarsFG, Finset.sum_pair hne, e1, e2]
    rw [catEarsTreeValueFG_eq_cut_add_cut th ren.ct T hT f g .F1 x.2.1 x.2.2 Q μr]
    ring
  simp only [key]
  exact tendsto_two_div_dim_sub_two_mul _

end CtGraphs

/-- **[R.15a.3.E.h2] The order-two case of [R.15a.3.E]** ((A-pw), project lead 2026-12-21, B67;
restated from the limit `0`): for the hypotheses of [R.15a] and all large `Q`, the values
[R.15a.d1] summed over the DIS cut graphs with `gPower = 2` failing [R.15a.3.keep] tend to a
power-suppressed limit `L Q` (`−C_F · 3!8! · c_i(Q) Σ_{f,g} V_{fg}^{F1}(Q)`, `c_{F1} = 1`,
`c_{F2} = f2Ratio`; [R.15a.3.E.h2n]); the poles cancel per UV subgraph (h2l). These are the four-leg cat's-ears family
[G.45] with a current vertex loop (ordinary graphs) or a `ctCurrent` insertion (counterterm graphs).
(Q-TLEG, 2026-12-22: the graphs with a target-leg self-energy or `ctQuark` are no longer DIS
graphs.) **Proof:** `L Q := Σ_{f,g} c f g Q · V_{fg}(Q)`
of [R.15a.3.E.h2n], power suppressed by [R.15a.3.E.h2pFG].
Old → new (B103 (D), project lead 2026-12-23): new hypothesis `ξ = 1` (`th.gaugeParam = 1`), as in
[P5.1]; general `ξ` is deferred (#57). -/
theorem tendsto_sum_notKeep_remainderUVValueD_two (hξ : th.gaugeParam = 1)
    (ren : MSbarScheme th radialDimReg)
    (hren : ren.Valid) (T : TargetSubgraph th.nf) (hT : T.CollinearScaling)
    (hfin : ren.FiniteFor T 2) (hW : GraphRemainderSuppressed ren T 0)
    (i : StructFn) (x : Ioo (0 : ℝ) 1) {μr : ℝ} (hμr : 0 < μr) :
    ∃ L : ℝ → ℂ, (∃ p > (0 : ℝ), ∃ N : ℕ, L =O[atTop] powerScale T.m p N) ∧
      ∀ᶠ Q in atTop,
        Tendsto (fun ε => ∑ Γ ∈ (disGraphs th.nf 2).filter (fun Γ => ¬ Keep Γ),
          remainderUVValueD radialDimReg th ren.ct T Γ i x Q μr ε) (𝓝[≠] 0) (𝓝 (L Q)) :=
  let ⟨c, hc, ht⟩ :=
    tendsto_sum_notKeep_remainderUVValueD_two_catEars hξ ren hren T hT hfin i x hμr
  ⟨_, isBigO_sum_catEarsTreeValueFG (th := th) (ct := ren.ct) (T := T) x (μr := μr)
    (fun f g => CtGraphs.isBigO_catEarsTreeValueFG_of_graph hT hW f g x hμr) c hc, ht⟩

/-- **[R.15a.3.E] The UV values of the graphs failing `Keep` tend to a power-suppressed limit**
((A-pw), project lead 2026-12-21, B67; restated from the limit `0` of the Codex proposal approved
2026-12-14, "Full-sum bridge"): for the hypotheses of [R.15a] and all large `Q`, the values
[R.15a.d1] summed over the DIS cut graphs with `gPower = k` and more than one quark-like target leg
on some side (the complement of [R.15a.3.keep]) tend to `L Q` with `L = O((m/Q)^p log^N(Q/m))`.
**Proof:** `L = 0`, the values being `0` for every `ε` at `k ≤ 1` ([R.15a.3.E.h1]); `k = 2` is
[R.15a.3.E.h2]. The bound is carried into [P5.1a] next to [P3].
Old → new (B103 (D), project lead 2026-12-23): new hypothesis `ξ = 1` (`th.gaugeParam = 1`), as in
[P5.1]; general `ξ` is deferred (#57). -/
theorem tendsto_sum_notKeep_remainderUVValueD (hξ : th.gaugeParam = 1)
    (ren : MSbarScheme th radialDimReg)
    (hren : ren.Valid) (T : TargetSubgraph th.nf) (hT : T.CollinearScaling)
    (hfin : ren.FiniteFor T 2) (hW : GraphRemainderSuppressed ren T 0) {k : ℕ} (hk : k ≤ 2)
    (i : StructFn) (x : Ioo (0 : ℝ) 1) {μr : ℝ} (hμr : 0 < μr) :
    ∃ L : ℝ → ℂ, (∃ p > (0 : ℝ), ∃ N : ℕ, L =O[atTop] powerScale T.m p N) ∧
      ∀ᶠ Q in atTop,
        Tendsto (fun ε => ∑ Γ ∈ (disGraphs th.nf k).filter (fun Γ => ¬ Keep Γ),
            remainderUVValueD radialDimReg th ren.ct T Γ i x Q μr ε) (𝓝[≠] 0) (𝓝 (L Q)) := by
  rcases Nat.lt_or_ge k 2 with hk2 | hk2
  · refine ⟨fun _ => 0, ⟨1, one_pos, 0, isBigO_zero _ _⟩,
      Eventually.of_forall fun Q => tendsto_const_nhds.congr fun ε => ?_⟩
    exact (sum_notKeep_remainderUVValueD_lowOrder radialDimReg ren.ct T (by omega) i x Q μr
      ε).symm
  · obtain rfl : k = 2 := le_antisymm hk hk2
    exact tendsto_sum_notKeep_remainderUVValueD_two hξ ren hren T hT hfin hW i x hμr

/-- **[R.15a] B21 condition 2: the dim-reg remainders tend to the 4-d remainders.** For a
target obeying H3, H1 finiteness, H4 and H5, `k ≤ 2` and all large `Q`: the dim-reg values
[P4.d1.d2] of the remainders `Γ − ∑_R C_R Γ`, summed over the DIS cut graphs with `gPower = k`,
tend as `ε → 0` to the integrals of the 4-d remainders [RG.15], summed over the cuts of each
forward graph ([RG.12g], B21 (A), B25 (i)).

This is condition 2 of B21 (decision of the project lead, 2026-12-04, option (b)) in the form
[R.15] needs: the dim-reg values drop the integrand-level UV subtractions `s` (`termEvalD` is `0`
on `uvSub` terms) and use the counterterm graphs instead, while [RG.15] keeps `s` and gives the
counterterm graphs integrand `0` ([G.35]). So it holds iff `DR[r_d] → ∫ r` for the remainder `r`
and `DR[(1 − T_H)(s + Γ_ct)] − DR[(1 − T_H) C_c s] → 0` summed over graphs (`NOTES/blockers/B21.md`,
"Condition 2 as a Lean statement"). The sum over all graphs is needed: a counterterm graph is a
different forward graph from its parent, and the pole of `DR[(1 − T_H)Γ_ct]` cancels only against
its parent's.

**Proof:** `DR[rem] = DR[r_d] + DR[s]` by [R.15a.d2]; (c2.0) [R.15a.2] from the H5 clause `dimReg`
(project lead, 2026-12-07, B21 (c2.0) option (a)) and (c2.i)–(c2.iii) [R.15a.3] (TODO).

**All-orders:** one-loop, like [R.15] (#53).

B67 (Codex proposal approved by the project lead 2026-12-14, "Full-sum bridge"): the summed
source carries `− E ε`, `E` the UV values of the graphs failing [R.15a.3.keep] ([R.15a.3.E]); old
statement: the source without `− E ε`.
Old → new (project lead, 2026-12-23): the limit has the extra power-suppressed term `L Q` of
[R.15a.3], and `ξ = 1`. -/
theorem tendsto_sum_regionRemainderValue (hξ : th.gaugeParam = 1)
    (ren : MSbarScheme th radialDimReg)
    (hren : ren.Valid) (T : TargetSubgraph th.nf) (hT : T.CollinearScaling)
    (hfin : ren.FiniteFor T 2) (hLR : LeadingRegions.InclusiveDIS ren T)
    (hPC : ApproximatorBounds ren T hLR) {k : ℕ} (hk : k ≤ 2)
    (i : StructFn) (x : Ioo (0 : ℝ) 1) {μr : ℝ} (hμr : 0 < μr) :
    ∃ L : ℝ → ℂ, (∃ p > (0 : ℝ), ∃ N : ℕ, L =O[atTop] powerScale T.m p N) ∧
      ∀ᶠ Q in atTop,
      Tendsto (fun ε => ∑ Γ ∈ disGraphs th.nf k, regionRemainderValue ren T Γ i x Q μr ε -
          ∑ Γ ∈ (disGraphs th.nf k).filter (fun Γ => ¬ Keep Γ),
            remainderUVValueD radialDimReg th ren.ct T Γ i x Q μr ε)
        (𝓝[≠] 0)
        (𝓝 ((∑ G ∈ forwardGraphs th.nf k,
          ∫ ℓ, sumCuts k G (fun Γ => regionRemainder th ren.ct T Γ i x Q μr) ℓ
            ∂fwdMeasure G) + L Q)) := by
  obtain ⟨L, hL, hE⟩ := tendsto_sum_remainderUVValueD hξ ren hren T hT hfin
      (fun j hj => graphRemainderSuppressed_of_H4_H5 ren T hLR hPC j (hj.trans (by norm_num))) hk i x hμr
  refine ⟨L, hL, ?_⟩
  filter_upwards [tendsto_sum_remainderValueDExt hPC hk i x hμr, hE] with Q h1 h2
  have := h1.add h2
  refine this.congr fun ε => ?_
  rw [eq_sub_iff_add_eq, add_assoc, Finset.sum_filter_add_sum_filter_not,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun Γ _ => ?_
  simp [remainderValueDExt, regionRemainderValue]

/-- **[R.15] Split of the structure function at one loop.** For a target obeying H3, H1
finiteness, H4 and H5, `k ≤ 2` (decision Q-D6, 2026-12-02) and all large `Q`: the dim-reg
subtraction terms, summed over graphs and regions, converge as `ε → 0` to the structure function
at `g_s` power `k` minus the integrals of the remainders over the light-front loop variables
`(k⁺, k_T)` ([G.31]) against the cut measure `cutMeasure Γ = volume` ([G.31a]; decision Q-D1,
2026-12-02, and `NOTES/design-lightfront.md` §1–§2), with each loop's `k⁻` integral already done
(by residues, [G.35b], or by the cut `δ⁺`, [LF.10]). (The PDF counterterms in the region terms
cancel in the sum over the regions of each graph, and the remainder is an unregulated, `d = 4`
integrand; beyond one loop see `NOTES/blockers.md` B1.)

Restated (decision of the project lead, 2026-12-03, B12; `NOTES/report-agent-M-B12.md` §1.2):
H4 and H5 are hypotheses, `x : Ioo 0 1`, the split holds `∀ᶠ Q in atTop` (H5 gives integrability
of the remainder only for large `Q`; at a `Q` where it is not integrable `∫` is Lebesgue's junk
`0`, [B12.v1]), and the existence of the `ε`-limit is asserted (`Tendsto` instead of
`limUnder`). The UV subtractions of `disIntegrand` [G.35], with their finite compensators,
reproduce the MS-bar counterterms at one loop (option (iii′) of B12, decision of the project lead,
2026-12-04; [G.35s.5]), so no finite-renormalization term appears.

Restated per forward graph (decisions of the project lead, 2026-12-04, B21 condition 1 option (A)
and B25 option (i)): the remainder is integrated summed over the cuts of each forward graph `G`
([RG.12g]) at the loop variables shared by its cuts, against `fwdMeasure G` ([RG.12e]), because
per cut graph it is not integrable (B21).

On-shell hard kinematics (B24 (a); the region-terms agent's mapping (d), accepted by the project
lead on #11, comment 7430891784): the region terms evaluate their hard parts at `k̂⁺`, fixed by
putting the hard cut final state on shell ([RG.11.d13], [GE.E14m]), and the blob at
`(k̂⁺, k⁻_exact, k_T)`. The exact solve at the coordinate `k⁺` covers only `k⁻ > −q⁻` of the blob's
`k⁻` integral. The tail `k⁻ ≤ −q⁻` is power suppressed (H3) and is absorbed into this remainder,
by the same decision.

**Proof** (B21 condition 2, Part B): `F` is the limit of `disSum` (H1 `dis_finite`), the summed
region terms are the DIS sum minus the summed remainders ([P4.d1.3]), and the dim-reg remainders converge by
[R.15a], the only open input.

B67 (Codex proposal approved by the project lead 2026-12-14, "Full-sum bridge"): the summed
source carries `+ E ε`, `E` the UV values of the graphs failing [R.15a.3.keep] ([R.15a.3.E]); old
statement: the source without `+ E ε`.

Old → new (project lead, 2026-12-23): the limit has the extra power-suppressed term `− L Q` of
[R.15a], and `ξ = 1`; [P5.1a] adds it to the bound of [P3].

**All-orders:** one-loop split with a 4-d remainder (#48); restate without `k ≤ 2` once H4/H5 do
(#53). -/
theorem F_eq_remainder_add_regionTerms (hξ : th.gaugeParam = 1)
    (ren : MSbarScheme th radialDimReg)
    (hren : ren.Valid) (T : TargetSubgraph th.nf) (hT : T.CollinearScaling)
    (hfin : ren.FiniteFor T 2) (hLR : LeadingRegions.InclusiveDIS ren T)
    (hPC : ApproximatorBounds ren T hLR) {k : ℕ} (hk : k ≤ 2)
    (i : StructFn) (x : Ioo (0 : ℝ) 1) {μr μf : ℝ} (hμr : 0 < μr) (hμf : 0 < μf) :
    ∃ L : ℝ → ℂ, (∃ p > (0 : ℝ), ∃ N : ℕ, L =O[atTop] powerScale T.m p N) ∧
      ∀ᶠ Q in atTop,
      Tendsto (fun ε => (∑ Γ ∈ disGraphs th.nf k, ∑ R : Region Γ,
          regionTermValue ren T Γ i x Q μr μf R ε) +
          ∑ Γ ∈ (disGraphs th.nf k).filter (fun Γ => ¬ Keep Γ),
            remainderUVValueD radialDimReg th ren.ct T Γ i x Q μr ε) (𝓝[≠] 0)
        (𝓝 (F ren T k i x Q μr -
          (∑ G ∈ forwardGraphs th.nf k,
            ∫ ℓ, sumCuts k G (fun Γ => regionRemainder th ren.ct T Γ i x Q μr) ℓ
              ∂fwdMeasure G) - L Q)) := by
  obtain ⟨L, hL, hE⟩ := tendsto_sum_regionRemainderValue hξ ren hren T hT hfin hLR hPC hk i x hμr
  refine ⟨L, hL, ?_⟩
  filter_upwards [hE,
    eventually_gt_atTop (0 : ℝ)] with Q hrem hQ
  obtain ⟨L, hL⟩ := hfin.dis_finite k hk i x Q μr x.2.1 x.2.2 hQ hμr
  have hF : Tendsto (ren.disSum T k i x Q μr) (𝓝[≠] 0) (𝓝 (F ren T k i x Q μr)) :=
    tendsto_nhds_limUnder ⟨L, hL⟩
  rw [sub_sub]
  refine (hF.sub hrem).congr fun ε => ?_
  rw [← sum_regionTermValue_add_remainderValue ren T hk i x Q μr μf ε]
  ring

/-- **[P4.h8.h2]** A graph below order two carries no PDF counterterm in any region,
since every collinear vertex set has total coupling power below two. -/
theorem regionPdfCt_eq_zero_of_gPower_lt_two (ren : MSbarScheme th D) (T : TargetSubgraph th.nf)
    {Γ : CutGraph th.nf} (hΓ : Γ.g.gPower < 2) (i : StructFn)
    (x Q μr μf : ℝ) (ε : ℂ) (R : Region Γ) : regionPdfCt ren T Γ i x Q μr μf R ε = 0 := by
  classical
  refine regionPdfCt_eq_zero_of_pdfCtMap ren T Γ i x Q μr μf ε (fun S => ?_) R
  apply pdfCtMap_eq_zero_of_order
  unfold collinearOrder
  apply Nat.div_eq_of_lt
  exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    (fun v _ _ => Nat.zero_le (Γ.g.kind v).gPower)).trans_lt hΓ

/-- **[P4.h7.h93]** A Born labelling has one subtraction term, its target projection.
The target has zero collinear order, so the PDF counterterm vanishes. -/
private theorem sum_regionTermValue_of_mem_bornLabellings (ren : MSbarScheme th D)
    (T : TargetSubgraph th.nf) {Γ : CutGraph th.nf} {a : Parton th.nf}
    (hΓ : Γ ∈ bornLabellings a) (i : StructFn) (x Q μr μf : ℝ) (ε : ℂ) :
    (∑ R : Region Γ, regionTermValue ren T Γ i x Q μr μf R ε) =
      GE.evalD D (Finsupp.linearCombination ℂ
        (approxTerm (Finset.univ.filter fun v => Γ.g.kind v = .target))
        (GE.disExpr th ren.ct T Γ i x Q μr)) ε := by
  classical
  have h0 := bornLabellings_subset a hΓ
  obtain ⟨r⟩ := nonempty_region_of_mem_bornLabellings hΓ
  have hall (R : Region Γ) : R = r :=
    Subtype.ext ((born_region_eq_target h0 R).trans (born_region_eq_target h0 r).symm)
  have hp : Γ.g.gPower < 2 := by
    simp only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at h0
    omega
  simp only [regionTermValue, regionPdfCt_eq_zero_of_gPower_lt_two ren T hp, sub_zero]
  rw [CtGraphs.sum_evalD_regionTermExpr, CtGraphs.sum_subtractionTerm_one _ _ r hall,
    LinearMap.toAddMonoidHom_coe, born_region_eq_target h0 r]

/-- **[P4.h7]** The weighted Born convolution equals the order-zero region sum at positive
Bjorken fraction and nonzero hard scale, away from the pole of the Born projector. -/
theorem sum_regionTermValue_born (ren : MSbarScheme th D) (hren : ren.Valid)
    (T : TargetSubgraph th.nf) (hT : T.CollinearScaling) (i : StructFn)
    (x : Ioo (0 : ℝ) 1) {Q : ℝ} (hQ : Q ≠ 0) (μr μf : ℝ) {ε : ℂ}
    (hε : (4 - 2 * ε : ℂ) ≠ 2) :
    (∑ Γ ∈ disGraphs th.nf 0, ∑ R : Region Γ, regionTermValue ren T Γ i x Q μr μf R ε) =
      (i.weight x : ℂ) * ∑ a : Parton th.nf,
        conv (coeff ren 0 i a (μr / Q) (μf / Q)) (pdf ren T 0 a μf μr) x := by
  classical
  let V (Γ : CutGraph th.nf) := ∑ R : Region Γ, regionTermValue ren T Γ i x Q μr μf R ε
  have hsum : ∑ Γ ∈ disGraphs th.nf 0, V Γ = ∑ a : Parton th.nf, ∑ Γ ∈ bornLabellings a, V Γ := by
    rw [← Finset.sum_biUnion]
    · symm
      refine Finset.sum_subset (fun Γ hΓ => ?_) (fun Γ hΓ hout => ?_)
      · obtain ⟨a, -, ha⟩ := Finset.mem_biUnion.mp hΓ
        exact bornLabellings_subset a ha
      · apply Finset.sum_eq_zero
        intro R _
        obtain ⟨f, hf | hf⟩ := born_labellings_of_region hΓ R
        · exact (hout (Finset.mem_biUnion.mpr ⟨.quark f, Finset.mem_univ _, hf⟩)).elim
        · exact (hout (Finset.mem_biUnion.mpr ⟨.antiquark f, Finset.mem_univ _, hf⟩)).elim
    · intro a _ b _ hab
      exact Finset.disjoint_left.mpr fun Γ ha hb => hab (eq_of_mem_bornLabellings ha hb)
  change ∑ Γ ∈ disGraphs th.nf 0, V Γ = _
  rw [hsum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [coeff_tree_eq_delta, conv, Pi.zero_apply, zero_mul, zero_div,
    intervalIntegral.integral_zero, mul_zero, add_zero, sub_zero, sum_disTree_eq_sum_bornLabellings]
  simp only [V]
  cases a with
  | quark f =>
      rw [show bornLabellings (.quark f) = CtGraphs.labellings (handbag f) from rfl,
        (sum_bornHandbagLabellings_delta th f i).1, (pdf_tree_eq_collins ren hren T f μf μr x).1,
        Finset.sum_congr rfl (fun Γ (hΓ : Γ ∈ CtGraphs.labellings (handbag f)) =>
          sum_regionTermValue_of_mem_bornLabellings ren T (a := .quark f) hΓ i x Q μr μf ε),
        sum_evalD_target_bornHandbag_labellings D ren.ct T hT f i μr ε x.2.1 x.2.2 hQ hε,
        mul_assoc]
  | antiquark f =>
      rw [show bornLabellings (.antiquark f) = CtGraphs.labellings (GE.antiHandbagB f) from rfl,
        (sum_bornHandbagLabellings_delta th f i).2, (pdf_tree_eq_collins ren hren T f μf μr x).2,
        Finset.sum_congr rfl (fun Γ (hΓ : Γ ∈ CtGraphs.labellings (GE.antiHandbagB f)) =>
          sum_regionTermValue_of_mem_bornLabellings ren T (a := .antiquark f) hΓ i x Q μr μf ε),
        sum_evalD_target_bornAntiHandbag_labellings D ren.ct T hT f i μr ε x.2.1 x.2.2 hQ hε,
        mul_assoc]
  | gluon => simp [bornLabellings]

/-- **[P4.h7.h94]** The Born case of P4 follows from the exact matching near zero regulator. -/
theorem tendsto_sum_regionTermValue_born (ren : MSbarScheme th D) (hren : ren.Valid)
    (T : TargetSubgraph th.nf) (hT : T.CollinearScaling) (i : StructFn)
    (x : Ioo (0 : ℝ) 1) (μr μf : ℝ) :
    ∀ᶠ Q in atTop,
      Tendsto (fun ε => ∑ Γ ∈ disGraphs th.nf 0, ∑ R : Region Γ,
          regionTermValue ren T Γ i x Q μr μf R ε) (𝓝[≠] 0)
        (𝓝 ((i.weight x : ℂ) * ∑ a : Parton th.nf,
          conv (coeff ren 0 i a (μr / Q) (μf / Q)) (pdf ren T 0 a μf μr) x)) := by
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with Q hQ
  apply Filter.EventuallyEq.tendsto
  filter_upwards [eventually_ne_nhdsWithin (s := ({0} : Set ℂ)ᶜ)
    (show (0 : ℂ) ≠ 1 by norm_num)] with ε hε
  apply sum_regionTermValue_born ren hren T hT i x hQ.ne' μr μf
  intro he
  apply hε
  linear_combination -(1 / 2 : ℂ) * he

/-- **[P4.h8.h16]** Once the order-one region sum has been identified with the
Born pairing with the bare order-one PDF, [P4.h5] gives its regulator limit. -/
theorem tendsto_sum_regionTermValue_one_of_ward (ren : MSbarScheme th D) (hren : ren.Valid)
    (T : TargetSubgraph th.nf) (hT : T.CollinearScaling) {K : ℕ} (hfin : ren.FiniteFor T K)
    (hk : 1 ≤ K) (i : StructFn) (x : Ioo (0 : ℝ) 1) {μr μf : ℝ}
    (hμr : 0 < μr) (hμf : 0 < μf)
    (hward : ∀ᶠ Q in atTop, ∀ᶠ ε in 𝓝[≠] (0 : ℂ),
      (∑ Γ ∈ disGraphs th.nf 1, ∑ R : Region Γ, regionTermValue ren T Γ i x Q μr μf R ε) =
        (i.weight x : ℂ) * ∑ a : Parton th.nf,
          (∑ Γ ∈ disGraphs th.nf 0, (PartonicEval.disTree th a Γ i).delta) *
            ren.pdfBare T 1 a μr ε x) :
    ∀ᶠ Q in atTop,
      Tendsto (fun ε => ∑ Γ ∈ disGraphs th.nf 1, ∑ R : Region Γ,
          regionTermValue ren T Γ i x Q μr μf R ε) (𝓝[≠] 0)
        (𝓝 ((i.weight x : ℂ) * ∑ a : Parton th.nf,
          conv (coeff ren 0 i a (μr / Q) (μf / Q)) (pdf ren T 1 a μf μr) x)) := by
  filter_upwards [hward] with Q hQ
  refine ((tendsto_sum_conv_coeff_tree ren hren T hT hfin hk i x (μr / Q) (μf / Q)
    hμf hμr).const_mul (i.weight x : ℂ)).congr' ?_
  filter_upwards [hQ] with ε hε
  rw [conv_coeff_tree_pdfRenEps_one ren hren T i x μf μr (μr / Q) (μf / Q) ε, hε]

/-- **[P4.h8.s1.z7] Target-only insertions vanish.** An order-one DIS graph with a
target-only insertion [P4.h8.s1.z1] has a vanishing region sum for large `Q` and small nonzero
`ε`: there is no such graph, by [G.20c] ([P4.h8.s1.z18]). Old → new (Q-TLEG, project lead 2026-12-22;
B90 superseded): TODO that looked false → empty class, proved. -/
theorem sum_regionTermValue_one_eq_zero_of_targetOnly (ren : MSbarScheme th D)
    (hren : ren.Valid) (T : TargetSubgraph th.nf) (hT : T.CollinearScaling) (i : StructFn)
    (x : Ioo (0 : ℝ) 1) (μr μf : ℝ) {Γ : CutGraph th.nf} (hΓ : Γ ∈ disGraphs th.nf 1)
    (hins : IsTargetOnlyInsertion Γ) :
    ∀ᶠ Q in atTop, ∀ᶠ ε in 𝓝[≠] (0 : ℂ),
      ∑ R : Region Γ, regionTermValue ren T Γ i x Q μr μf R ε = 0 := by
  simp only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hΓ
  exact absurd hins (not_isTargetOnlyInsertion hΓ.1.wf hΓ.1.no_target_leg)

/-- **[P4.h8.s1.z] Order-one DIS graphs outside the cut-adjacent classes.** An
order-one DIS graph that is no relabelling of a cut-adjacent representative [P4.h8.d1] has a
vanishing region sum for large `Q` and small nonzero `ε`: without a region the sum is empty;
otherwise the graph is a target-only insertion ([P4.h8.s1.z2]), and there is none
([P4.h8.s1.z7]). -/
theorem sum_regionTermValue_one_eq_zero_of_not_adjacent (ren : MSbarScheme th D)
    (hren : ren.Valid) (T : TargetSubgraph th.nf) (hT : T.CollinearScaling) (i : StructFn)
    (x : Ioo (0 : ℝ) 1) (μr μf : ℝ) {Γ : CutGraph th.nf} (hΓ : Γ ∈ disGraphs th.nf 1)
    (hn : ∀ f left anti, Γ ∉ CtGraphs.labellings (orderOneAdjacentGraph f left anti)) :
    ∀ᶠ Q in atTop, ∀ᶠ ε in 𝓝[≠] (0 : ℂ),
      ∑ R : Region Γ, regionTermValue ren T Γ i x Q μr μf R ε = 0 := by
  rcases isEmpty_or_nonempty (Region Γ) with hR | hR
  · exact Filter.Eventually.of_forall fun _ => Filter.Eventually.of_forall fun _ =>
      Fintype.sum_empty _
  · exact sum_regionTermValue_one_eq_zero_of_targetOnly ren hren T hT i x μr μf hΓ
      (isTargetOnlyInsertion_of_not_adjacent hΓ hR.some hn)

/-- **[P4.h8.s1] DIS-side classification at order one.** The order-one region sum is
the sum over the labelling classes of the cut-adjacent representatives [P4.h8.d1], indexed by
flavour, fermion orientation and emission side. The classes lie in `disGraphs nf 1`
([P4.h8.s1.m10]) and are disjoint ([P4.h8.s1.m9]); every other graph contributes `0`
([P4.h8.s1.z]). -/
theorem sum_regionTermValue_one_eq_adjacent (ren : MSbarScheme th D) (hren : ren.Valid)
    (T : TargetSubgraph th.nf) (hT : T.CollinearScaling) (i : StructFn)
    (x : Ioo (0 : ℝ) 1) (μr μf : ℝ) :
    ∀ᶠ Q in atTop, ∀ᶠ ε in 𝓝[≠] (0 : ℂ),
      (∑ Γ ∈ disGraphs th.nf 1, ∑ R : Region Γ, regionTermValue ren T Γ i x Q μr μf R ε) =
        ∑ p : Fin th.nf × Bool, ∑ left : Bool,
          ∑ Γ ∈ CtGraphs.labellings (orderOneAdjacentGraph p.1 left p.2),
            ∑ R : Region Γ, regionTermValue ren T Γ i x Q μr μf R ε := by
  classical
  have hz : ∀ᶠ Q in atTop, ∀ Γ ∈ disGraphs th.nf 1, ∀ᶠ ε in 𝓝[≠] (0 : ℂ),
      (∀ f left anti, Γ ∉ CtGraphs.labellings (orderOneAdjacentGraph f left anti)) →
        ∑ R : Region Γ, regionTermValue ren T Γ i x Q μr μf R ε = 0 := by
    rw [Filter.eventually_all_finset]
    intro Γ hΓ
    by_cases hn : ∀ f left anti, Γ ∉ CtGraphs.labellings (orderOneAdjacentGraph f left anti)
    · filter_upwards [sum_regionTermValue_one_eq_zero_of_not_adjacent ren hren T hT i x μr μf
        hΓ hn] with Q hQ
      filter_upwards [hQ] with ε hε _ using hε
    · exact Filter.Eventually.of_forall fun _ => Filter.Eventually.of_forall fun _ h =>
        absurd h hn
  filter_upwards [hz] with Q hQ
  filter_upwards [(Filter.eventually_all_finset _).2 hQ] with ε hε
  let L : (Fin th.nf × Bool) × Bool → Finset (CutGraph th.nf) := fun q =>
    CtGraphs.labellings (orderOneAdjacentGraph q.1.1 q.2 q.1.2)
  have hdisj : ((Finset.univ : Finset ((Fin th.nf × Bool) × Bool)) : Set _).PairwiseDisjoint L := by
    intro a _ b _ hab
    refine Finset.disjoint_left.2 fun Γ ha hb => hab ?_
    obtain ⟨h1, h2, h3⟩ := eq_of_mem_orderOneAdjacentLabellings ha hb
    exact (Prod.ext (Prod.ext h1.symm h3.symm) h2.symm)
  have hsub : Finset.univ.biUnion L ⊆ disGraphs th.nf 1 :=
    Finset.biUnion_subset.2 fun q _ => orderOneAdjacentLabellings_subset _ _ _
  change _ = ∑ p : Fin th.nf × Bool, ∑ left : Bool, ∑ Γ ∈ L (p, left),
    ∑ R : Region Γ, regionTermValue ren T Γ i x Q μr μf R ε
  rw [← Fintype.sum_prod_type' (f := fun p left => ∑ Γ ∈ L (p, left),
    ∑ R : Region Γ, regionTermValue ren T Γ i x Q μr μf R ε), ← Finset.sum_biUnion hdisj]
  symm
  refine Finset.sum_subset hsub fun Γ hΓ hnot => hε Γ hΓ fun f left anti hmem => hnot ?_
  exact Finset.mem_biUnion.2 ⟨((f, anti), left), Finset.mem_univ _, hmem⟩

/-- **[P4.h8.s2] PDF-side classification at order one.** The Born pairing with the
order-one bare PDF is the sum over the labelling classes of the one-emission Wilson
representatives [P4.h8.d2]. The gluon Born coefficient vanishes (no gluon Born labelling,
[P4.h7.h89]); for a quark or antiquark the order-one PDF graphs regroup by [P4.h8.s2.m10]. -/
theorem sum_born_pdfBare_one_eq_wilson (ren : MSbarScheme th D) (hren : ren.Valid)
    (T : TargetSubgraph th.nf) (hT : T.CollinearScaling) (i : StructFn)
    (x : Ioo (0 : ℝ) 1) (μr : ℝ) :
    ∀ᶠ ε in 𝓝[≠] (0 : ℂ),
      (∑ a : Parton th.nf, (∑ Γ ∈ disGraphs th.nf 0, (PartonicEval.disTree th a Γ i).delta) *
          ren.pdfBare T 1 a μr ε x) =
        ∑ p : Fin th.nf × Bool,
          (∑ Γ ∈ disGraphs th.nf 0, (PartonicEval.disTree th
              (if p.2 then Parton.antiquark p.1 else Parton.quark p.1) Γ i).delta) *
            ∑ left : Bool, ∑ Γ ∈ CtGraphs.labellings (orderOneWilsonGraph p.1 left p.2),
              pdfGraphValue th D ren.ct T
                (if p.2 then Parton.antiquark p.1 else Parton.quark p.1) Γ x μr ε := by
  filter_upwards [eventually_all.2 fun p : Fin th.nf × Bool =>
    sum_pdfGraphs_one_eq_wilson ren hren T hT x μr p.1 p.2] with ε hε
  rw [sum_parton_eq, sum_disTree_eq_sum_bornLabellings th .gluon i]
  simp only [bornLabellings, Finset.sum_empty, zero_mul, zero_add]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [MSbarScheme.pdfBare_of_ne_two ren T (by decide), hε p]

/-- **[P4.h8.s3] Family matching at order one.** For each flavour and fermion
orientation, the cut-adjacent region terms, summed over both emission sides, equal the weight
times the Born coefficient times the one-emission Wilson graphs. The class sums are the number of
labellings times the representatives ([P4.h8.r1], [P4.h8.r2], [P4.h8.m13], [P4.h8.m14]). Rests on the
Ward step of the representatives at a fixed emission side, [P4.h8.m15]. -/
theorem sum_regionTermValue_adjacent_eq_wilson (ren : MSbarScheme th D) (hren : ren.Valid)
    (T : TargetSubgraph th.nf) (hT : T.CollinearScaling) (i : StructFn)
    (x : Ioo (0 : ℝ) 1) (μr μf : ℝ) (f : Fin th.nf) (anti : Bool) :
    ∀ᶠ Q in atTop, ∀ᶠ ε in 𝓝[≠] (0 : ℂ),
      (∑ left : Bool, ∑ Γ ∈ CtGraphs.labellings (orderOneAdjacentGraph f left anti),
          ∑ R : Region Γ, regionTermValue ren T Γ i x Q μr μf R ε) =
        (i.weight x : ℂ) *
          ((∑ Γ ∈ disGraphs th.nf 0, (PartonicEval.disTree th
              (if anti then Parton.antiquark f else Parton.quark f) Γ i).delta) *
            ∑ left : Bool, ∑ Γ ∈ CtGraphs.labellings (orderOneWilsonGraph f left anti),
              pdfGraphValue th D ren.ct T
                (if anti then Parton.antiquark f else Parton.quark f) Γ x μr ε) := by
  classical
  have hεev : ∀ᶠ ε in 𝓝[≠] (0 : ℂ), (4 - 2 * ε : ℂ) ≠ 2 := by
    have hc : ContinuousAt (fun ε : ℂ => (4 - 2 * ε : ℂ)) 0 := by fun_prop
    exact (hc.eventually_ne (by norm_num)).filter_mono nhdsWithin_le_nhds
  filter_upwards [eventually_ne_atTop (0 : ℝ)] with Q hQ
  filter_upwards [hεev] with ε hε
  have hB : (∑ Γ ∈ disGraphs th.nf 0, (PartonicEval.disTree th
      (if anti then Parton.antiquark f else Parton.quark f) Γ i).delta) =
      (th.charge f : ℂ) ^ 2 * (if i = .F1 then 1 / 2 else 1) := by
    rw [sum_disTree_eq_sum_bornLabellings]
    cases anti
    · exact (sum_bornHandbagLabellings_delta th f i).1
    · exact (sum_bornHandbagLabellings_delta th f i).2
  rw [hB, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun left _ => ?_
  have hreg : ∀ Γ ∈ CtGraphs.labellings (orderOneAdjacentGraph f left anti),
      (∑ R : Region Γ, regionTermValue ren T Γ i x Q μr μf R ε) =
        GE.evalD D (Finsupp.linearCombination ℂ (approxTerm ({0} : Finset (Fin 4)))
          (GE.disExpr th ren.ct T (orderOneAdjacentGraph f left anti) i x Q μr)) ε := by
    intro Γ hΓ
    have hp : Γ.g.gPower < 2 := by
      have h := orderOneAdjacentLabellings_subset f left anti hΓ
      simp only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at h
      omega
    simp only [regionTermValue, regionPdfCt_eq_zero_of_gPower_lt_two ren T hp, sub_zero]
    exact OrderOne.sum_regionTerm_adjacent D ren.ct T f left anti hΓ i x.2.1 hQ μr ε
  rw [Finset.sum_congr rfl hreg, Finset.sum_const, card_orderOneAdjacentLabellings, nsmul_eq_mul,
    OrderOne.sum_pdfGraphValue_wilson,
    OrderOne.evalD_adjacent_eq_wilson D ren.ct T hT f left anti i x μr hQ hε]
  ring

/-- **[P4.h8] Labelled order-one Ward matching.** At order one the region sum of the
DIS graphs equals the Born pairing with the bare order-one PDF, `i.weight x · Σ_a Bᵢₐ
pdfBare₁,a(x)`, for large `Q` and small nonzero `ε`. Assembled from the DIS-side
classification [P4.h8.s1], the PDF-side classification [P4.h8.s2] and the family matching
[P4.h8.s3] (the three are TODO; route in NOTES/blockers/P4.md, Resume). -/
theorem sum_regionTermValue_one_ward (ren : MSbarScheme th D) (hren : ren.Valid)
    (T : TargetSubgraph th.nf) (hT : T.CollinearScaling) (i : StructFn)
    (x : Ioo (0 : ℝ) 1) (μr μf : ℝ) :
    ∀ᶠ Q in atTop, ∀ᶠ ε in 𝓝[≠] (0 : ℂ),
      (∑ Γ ∈ disGraphs th.nf 1, ∑ R : Region Γ, regionTermValue ren T Γ i x Q μr μf R ε) =
        (i.weight x : ℂ) * ∑ a : Parton th.nf,
          (∑ Γ ∈ disGraphs th.nf 0, (PartonicEval.disTree th a Γ i).delta) *
            ren.pdfBare T 1 a μr ε x := by
  have h3 : ∀ᶠ Q in atTop, ∀ᶠ ε in 𝓝[≠] (0 : ℂ), ∀ p : Fin th.nf × Bool,
      (∑ left : Bool, ∑ Γ ∈ CtGraphs.labellings (orderOneAdjacentGraph p.1 left p.2),
          ∑ R : Region Γ, regionTermValue ren T Γ i x Q μr μf R ε) =
        (i.weight x : ℂ) *
          ((∑ Γ ∈ disGraphs th.nf 0, (PartonicEval.disTree th
              (if p.2 then Parton.antiquark p.1 else Parton.quark p.1) Γ i).delta) *
            ∑ left : Bool, ∑ Γ ∈ CtGraphs.labellings (orderOneWilsonGraph p.1 left p.2),
              pdfGraphValue th D ren.ct T
                (if p.2 then Parton.antiquark p.1 else Parton.quark p.1) Γ x μr ε) := by
    filter_upwards [eventually_all.2 fun p : Fin th.nf × Bool =>
      sum_regionTermValue_adjacent_eq_wilson ren hren T hT i x μr μf p.1 p.2] with Q hQ
    exact eventually_all.2 hQ
  filter_upwards [sum_regionTermValue_one_eq_adjacent ren hren T hT i x μr μf, h3] with Q h1 h3
  filter_upwards [h1, h3, sum_born_pdfBare_one_eq_wilson ren hren T hT i x μr] with ε h1 h3 h2
  rw [h1, h2, Finset.mul_sum]
  exact Finset.sum_congr rfl fun p _ => h3 p

/-- **[P4] Assembly into `C ⊗ f`.** For every target obeying H3, for all large `Q`, the
sum over graphs with `gPower = k` of the dim-reg subtraction terms (with MS-bar PDF
renormalization at `μf`) tends, as `ε → 0`, to the `(g_s/4π)^k` term of the product of
coefficients (powers of `a_s`) and PDFs (powers of `g_s/(4π)`), decision Q-D6, 2026-12-02,
times the weight `i.weight x` ([G.3a]: `x` for `F2`; decision of the project lead,
2026-12-04, B26).

Old → new (project lead 2026-12-27, #261): new hypotheses `k ≤ 2` and `ξ = 1`
(`th.gaugeParam = 1`; general `ξ` is deferred, #57). Above order two
`coeff` uses the placeholder value 0 of [G.37], [G.38] (#260), so the general statement is probably
false at even `k ≥ 4`.

Proved 2026-12-28: `k = 0` [P4.h7], `k = 1` [P4.h8], `k = 2` [P4.h16] with the class sums of the graphs with one
[P4.h12.a] and two [P4.h12.b] target K gluons; the limit `η → 0` of the latter is [H3.z] from the H3 clause
`gluon_zero`. The gluon channel is `0` in the present evaluator (#288). -/
theorem tendsto_sum_regionTermValue (hξ : th.gaugeParam = 1) (ren : MSbarScheme th radialDimReg)
    (hren : ren.Valid) (T : TargetSubgraph th.nf) (hT : T.CollinearScaling)
    {K : ℕ} (hfin : ren.FiniteFor T K) {k : ℕ} (hk : k ≤ K) (hk2 : k ≤ 2)
    (i : StructFn) (x : Ioo (0 : ℝ) 1) {μr μf : ℝ} (hμr : 0 < μr) (hμf : 0 < μf) :
    ∀ᶠ Q in atTop,
      Tendsto (fun ε => ∑ Γ ∈ disGraphs th.nf k, ∑ R : Region Γ,
          regionTermValue ren T Γ i x Q μr μf R ε) (𝓝[≠] 0)
        (𝓝 ((i.weight x : ℂ) * ∑ j ∈ Finset.range (k / 2 + 1), ∑ a : Parton th.nf,
          conv (coeff ren j i a (μr / Q) (μf / Q)) (pdf ren T (k - 2 * j) a μf μr) x)) := by
  by_cases h0 : k = 0
  · subst k
    simpa using tendsto_sum_regionTermValue_born ren hren T hT i x μr μf
  by_cases h1 : k = 1
  · subst k
    simpa using tendsto_sum_regionTermValue_one_of_ward ren hren T hT hfin hk i x hμr hμf
      (sum_regionTermValue_one_ward ren hren T hT i x μr μf)
  obtain rfl : k = 2 := by omega
  exact tendsto_sum_regionTermValue_two_of_classes hξ ren hren T hT hfin hk i x hμr hμf
    (by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with Q hQ f anti m s _
      exact WilsonOne.regionXClass i ren.ct hξ T hT μr x.2.1 x.2.2 hQ f anti m s)
    (by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with Q hQ f anti c
      exact OrderTwo.regionWClass_of_poleRegular ren.ct T
        (OrderTwo.twoGluonPoleRegular_of_collinearScaling hT) i x.2.1 x.2.2 hQ.ne' μr f anti c)


/-- **[P5.S.1] Matching.** If the summed dim-reg remainder is power suppressed ([P5.S.d1]), then for
`k ≤ 2` the structure function minus `i.weight x · ∑_j ∑_a coeff ⊗ pdf` is
`O((m/Q)^p log^N(Q/m))`. This is the bound of [P5.1a], with H4 and H5 replaced by [P5.S.d1].

This is not the factorization theorem. Given [P4] and H1 finiteness, [P5.S.d1] is equivalent to the
conclusion, so all power counting is in the hypothesis. The theorem isolates what [P4] proves: the
region terms sum to `C ⊗ f`, with `C := coeff ren` independent of the target. The power counting is
[P5.S.2].

**Proof:** before the limit the DIS sum is the sum of the region terms and the remainders
([P4.d1.3]). The first part tends to `C ⊗ f` by [P4], the second to `L Q`.
The order-two case uses [P4.h16]. -/
theorem factorization_of_summedRemainderSuppressed (hξ : th.gaugeParam = 1)
    (ren : MSbarScheme th radialDimReg) (hren : ren.Valid) (T : TargetSubgraph th.nf)
    (hT : T.CollinearScaling) (hfin : ren.FiniteFor T 2) (hS : SummedRemainderSuppressed ren T 2)
    {k : ℕ} (hk : k ≤ 2) (i : StructFn) (x : Ioo (0 : ℝ) 1) {μr μf : ℝ} (hμr : 0 < μr)
    (hμf : 0 < μf) :
    ∃ (p : ℝ) (_ : 0 < p) (N : ℕ),
      (fun Q => F ren T k i x Q μr
          - (i.weight x : ℂ) * ∑ j ∈ Finset.range (k / 2 + 1), ∑ a : Parton th.nf,
              conv (coeff ren j i a (μr / Q) (μf / Q)) (pdf ren T (k - 2 * j) a μf μr) x)
        =O[atTop] (fun Q => (T.m / Q) ^ p * Real.log (Q / T.m) ^ N) := by
  obtain ⟨L, ⟨p, hp, N, hL⟩, hlim⟩ := hS k hk i x μr hμr
  refine ⟨p, hp, N, hL.congr' ?_ (Eventually.of_forall fun Q => rfl)⟩
  filter_upwards [hlim, tendsto_sum_regionTermValue hξ ren hren T hT hfin hk hk i x hμr hμf]
    with Q h1 h2
  have h3 := h2.add h1
  simp only [sum_regionTermValue_add_remainderValue ren T hk i x Q μr μf] at h3
  have hF : F ren T k i x Q μr = _ := h3.limUnder_eq
  rw [hF]; ring

/-- **[P5.S.h11]** Combine the disjoint Keep and non-Keep UV classes using only
the order-zero forward-graph bound. -/
theorem tendsto_sum_disGraphs_remainderUVValueD_of_graph (hξ : th.gaugeParam = 1)
    (ren : MSbarScheme th radialDimReg) (hren : ren.Valid) (T : TargetSubgraph th.nf)
    (hT : T.CollinearScaling) (hfin : ren.FiniteFor T 2) (hW : GraphRemainderSuppressed ren T 0)
    {k : ℕ} (hk : k ≤ 2) (i : StructFn) (x : Ioo (0 : ℝ) 1) {μr : ℝ} (hμr : 0 < μr) :
    ∃ L : ℝ → ℂ, (∃ p > (0 : ℝ), ∃ N : ℕ, L =O[atTop] powerScale T.m p N) ∧
      ∀ᶠ Q in atTop, Tendsto (fun ε => ∑ Γ ∈ disGraphs th.nf k,
        remainderUVValueD radialDimReg th ren.ct T Γ i x Q μr ε) (𝓝[≠] 0) (𝓝 (L Q)) := by
  obtain ⟨L, ⟨p, hp, N, hO⟩, h⟩ :=
    tendsto_sum_remainderUVValueD hξ ren hren T hT hfin hW hk i x hμr
  obtain ⟨L', ⟨p', hp', N', hO'⟩, h'⟩ :=
    tendsto_sum_notKeep_remainderUVValueD hξ ren hren T hT hfin hW hk i x hμr
  refine ⟨_, isBigO_add_powerScale T.m_pos hp hp' hO hO', ?_⟩
  filter_upwards [h, h'] with Q h₁ h₂
  exact (h₁.add h₂).congr fun ε => Finset.sum_filter_add_sum_filter_not _ _ _

/-- **[P5.S.h12] The bound per forward graph gives the bound for the sum over graphs**: [P5.S.d2] gives
[P5.S.d1] through `k = 2`, for a target obeying H3 and H1 finiteness, at `ξ = 1`. The two differ by the UV
values, which [P5.S.h11] bounds. -/
theorem summedRemainderSuppressed_of_graphRemainderSuppressed (hξ : th.gaugeParam = 1)
    (ren : MSbarScheme th radialDimReg) (hren : ren.Valid) (T : TargetSubgraph th.nf)
    (hT : T.CollinearScaling) (hfin : ren.FiniteFor T 2) (hW : GraphRemainderSuppressed ren T 2) :
    SummedRemainderSuppressed ren T 2 := by
  intro k hk i x μr hμr
  choose! L hL hlim using hW k hk i x μr hμr
  obtain ⟨p, hp, N, hO⟩ := isBigO_sum_powerScale T.m_pos (forwardGraphs th.nf k) L hL
  obtain ⟨L₁, ⟨p₁, hp₁, N₁, hO₁⟩, h₁⟩ := tendsto_sum_disGraphs_remainderUVValueD_of_graph hξ ren hren T hT hfin
    (fun j hj => hW j (hj.trans (by norm_num))) hk i x hμr
  refine ⟨_, isBigO_add_powerScale T.m_pos hp hp₁ hO hO₁, ?_⟩
  filter_upwards [(Filter.eventually_all_finset _).2 hlim, h₁] with Q a b
  refine ((tendsto_finsetSum _ a).add b).congr fun ε => ?_
  rw [← sum_disGraphs_eq_sum_forwardGraphs th.nf k
    (fun Γ => remainderValueDExt radialDimReg th ren.ct T Γ i x Q μr ε), ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun Γ _ => by simp [remainderValueDExt, regionRemainderValue]

/-- **[P5.S.2] Power counting.** For a target obeying H3, H1 finiteness, H4 and H5, at `ξ = 1`, the
summed dim-reg remainder is power suppressed through `k = 2` ([P5.S.d1]).

Apply [P5.S.3] per graph, then use [P5.S.h12] for the UV comparison. -/
theorem summedRemainderSuppressed_of_H4_H5 (hξ : th.gaugeParam = 1)
    (ren : MSbarScheme th radialDimReg) (hren : ren.Valid) (T : TargetSubgraph th.nf)
    (hT : T.CollinearScaling) (hfin : ren.FiniteFor T 2) (hLR : LeadingRegions.InclusiveDIS ren T)
    (hPC : ApproximatorBounds ren T hLR) : SummedRemainderSuppressed ren T 2 := by
  exact summedRemainderSuppressed_of_graphRemainderSuppressed hξ ren hren T hT hfin
    (graphRemainderSuppressed_of_H4_H5 ren T hLR hPC)

/-- **[P5.1a] P5.1 for one instance, from [R.15], [P4] and [P3].** For one target obeying H3, H1
finiteness, H4 and H5, one `k ≤ 2`, `i`, `x` and positive scales, the structure function minus
`i.weight x · ∑_j ∑_a coeff ⊗ pdf` ([G.3a], B26) is `O((m/Q)^p log^N(Q/m))`. The two
`ε`-limits ([R.15], restated by
decision of the project lead, 2026-12-03, and [P4]) agree by uniqueness of limits, and [P3]
bounds the remainder; the power-suppressed limit of the graphs failing `Keep` ([R.15a.3.E], (A-pw),
project lead 2026-12-21) is added with [P3.f]. What P5.1 adds: the choice `C := coeff ren` before
the target, and `CoeffFn.Regular`.

**All-orders:** `k ≤ 2` and `FiniteFor T 2` only because H4/H5 and R.15 are one-loop (#53).
Old → new (B103 (D), project lead 2026-12-23): new hypothesis `ξ = 1` (`th.gaugeParam = 1`), passed
from [P5.1] to [R.15a.3.E]; general `ξ` is deferred (#57). -/
theorem oneLoop_bound_of_R15_P4_P3 (hξ : th.gaugeParam = 1)
    (ren : MSbarScheme th radialDimReg)
    (hren : ren.Valid) (T : TargetSubgraph th.nf) (hT : T.CollinearScaling)
    (hfin : ren.FiniteFor T 2) (hLR : LeadingRegions.InclusiveDIS ren T)
    (hPC : ApproximatorBounds ren T hLR) {k : ℕ} (hk : k ≤ 2) (i : StructFn)
    (x : Ioo (0 : ℝ) 1) {μr μf : ℝ} (hμr : 0 < μr) (hμf : 0 < μf) :
    ∃ (p : ℝ) (_ : 0 < p) (N : ℕ),
      (fun Q => F ren T k i x Q μr
          - (i.weight x : ℂ) * ∑ j ∈ Finset.range (k / 2 + 1), ∑ a : Parton th.nf,
              conv (coeff ren j i a (μr / Q) (μf / Q)) (pdf ren T (k - 2 * j) a μf μr) x)
        =O[atTop] (fun Q => (T.m / Q) ^ p * Real.log (Q / T.m) ^ N) := by
  exact factorization_of_summedRemainderSuppressed hξ ren hren T hT hfin
    (summedRemainderSuppressed_of_H4_H5 hξ ren hren T hT hfin hLR hPC) hk i x hμr hμf

end DISFact
