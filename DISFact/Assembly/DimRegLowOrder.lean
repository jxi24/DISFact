import DISFact.Assembly.DimRegTermLimit
import DISFact.Assembly.Factorize
import DISFact.Graphs.LowOrderUV

/-!
# [R.15c.1] at `gPower ≤ 1`: the trivial terms

Helpers for [R.15c.1] `dimRegContinuity_lowOrder` (B61, "Term by term"). The per-term statement
of [R.15c.1.h15] holds for free in three cases: the graph has no routing (its expression is `0`,
[GE.19]), the term is an on-shell insertion (both sides `0`, [GE.14], [GE.15d], [R.15a.d1b]), and
counterterm vertices never occur at `gPower ≤ 1` ([R.15a.3.p2d]). [R.15c.1.h26] collects these, so
what remains for [R.15c.1] is the routed, not on-shell case.
-/

namespace DISFact

open Filter MeasureTheory Set Topology

variable {th : QCDTheory}

/-- **[R.15c.1.h23] No routing, no remainder:** if `routing Γ = none`, the DIS expression
[GE.19] of `Γ` is `0`, and so is its remainder expression [RG.15.d1]. -/
theorem regionRemainderExpr_eq_zero_of_routing_none (ct : CounterTerms th.nf)
    (T : TargetSubgraph th.nf) {Γ : CutGraph th.nf} (i : StructFn) (x Q μr : ℝ)
    (hR : GE.routing Γ = none) : regionRemainderExpr th ct T Γ i x Q μr = 0 := by
  have h0 : GE.disExpr th ct T Γ i x Q μr = 0 := by
    rw [GE.disExpr, hR]
  have hS := Subtraction.remainder_mem (⊥ : AddSubgroup (GE.GraphExpr Γ))
    (fun R' => (approx T Γ R' x Q).toAddMonoidHom)
    (fun R' m hm => by
      rw [AddSubgroup.mem_bot] at hm ⊢
      rw [hm, map_zero])
    (Γ := GE.disExpr th ct T Γ i x Q μr) (by rw [h0]; exact AddSubgroup.zero_mem _)
  exact (AddSubgroup.mem_bot).mp hS

/-- **[R.15c.1.h24] On-shell insertions are trivial:** a DIS term (no PDF counterterm, no PDF,
no counterterm vertex) that is an on-shell insertion [GE.E27b] has 4-d value `0` ([GE.14]) and
`termEvalD = termUVValueD = 0` ([GE.15d], [R.15a.d1b]), so it satisfies the per-term statement
of [R.15c.1.h15]. -/
theorem tendsto_term_of_onShell (D : DimReg) {Γ : CutGraph th.nf} (t : GE.Term Γ)
    (hct : t.pdfCt = none) (hpdf : t.kin.pdf = none) (hhas : GE.hasCt (Γ := Γ) = false)
    (hos : GE.onShellInsertion t = true) :
    Integrable (GE.termEval t) ∧
      Tendsto (fun ε => GE.termEvalD D t ε - termUVValueD (th := th) D t ε) (𝓝[≠] 0)
        (𝓝 (∫ ℓ, GE.termEval t ℓ)) := by
  have e4 : GE.termEval t = 0 := by
    funext ℓ
    simp [GE.termEval, hos]
  have eD : ∀ ε, GE.termEvalD D t ε - termUVValueD (th := th) D t ε = 0 := by
    intro ε
    simp [GE.termEvalD, GE.termEvalDBare, termUVValueD, hct, hpdf, hhas, hos]
  refine ⟨e4 ▸ integrable_zero _ _ _, ?_⟩
  simp only [eD, e4, Pi.zero_apply, integral_zero]
  exact tendsto_const_nhds

/-- **[R.15c.1.h25] No counterterm vertex at `gPower ≤ 1`** ([R.15a.3.p2d]). -/
theorem hasCt_eq_false_of_lowOrder {nf k : ℕ} (hk : k ≤ 1) {Γ : CutGraph nf}
    (hΓ : Γ ∈ disGraphs nf k) : GE.hasCt (Γ := Γ) = false := by
  by_contra h
  have := two_le_of_mem_disGraphs_hasCt hΓ (Bool.not_eq_false _ ▸ h)
  omega

/-- **[R.15c.1.h26] The trivial cases at `gPower ≤ 1`:** for a cut graph in `disGraphs nf k`,
`k ≤ 1`, a term of its remainder expression satisfies the per-term statement of
[R.15c.1.h15] as soon as it does for routed graphs (`routing Γ = some R`) and terms that are not
on-shell insertions. The term then has the routing `R`, the DIS kinematics, `uvSub = uvSubsOf R`
and no PDF counterterm ([R.15c.1.h21]), and the graph has no counterterm vertex
([R.15c.1.h25]). -/
theorem tendsto_term_lowOrder (D : DimReg) (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf)
    {k : ℕ} (hk : k ≤ 1) {Γ : CutGraph th.nf} (hΓ : Γ ∈ disGraphs th.nf k) (i : StructFn)
    (x Q μr : ℝ) {u : GE.Term Γ} (hu : u ∈ (regionRemainderExpr th ct T Γ i x Q μr).support)
    (h : ∀ R, GE.routing Γ = some R → u.route = R → u.kin = GE.disKin th ct T i x Q μr →
      u.uvSub = GE.uvSubsOf R → u.pdfCt = none → GE.hasCt (Γ := Γ) = false →
      GE.onShellInsertion u = false →
      Integrable (GE.termEval u) ∧
        Tendsto (fun ε => GE.termEvalD D u ε - termUVValueD (th := th) D u ε) (𝓝[≠] 0)
          (𝓝 (∫ ℓ, GE.termEval u ℓ))) :
    Integrable (GE.termEval u) ∧
      Tendsto (fun ε => GE.termEvalD D u ε - termUVValueD (th := th) D u ε) (𝓝[≠] 0)
        (𝓝 (∫ ℓ, GE.termEval u ℓ)) := by
  cases hR : GE.routing Γ with
  | none =>
    rw [regionRemainderExpr_eq_zero_of_routing_none ct T i x Q μr hR] at hu
    simp at hu
  | some R =>
    obtain ⟨h1, h2, h3, h4⟩ := regionRemainderExpr_support_fields th ct T Γ i x Q μr hR u hu
    have hhas := hasCt_eq_false_of_lowOrder hk hΓ
    cases hos : GE.onShellInsertion u with
    | true => exact tendsto_term_of_onShell D u h4 (by rw [h2]; rfl) hhas hos
    | false => exact h R hR h1 h2 h3 h4 hhas hos

/-- **[R.15c.1.h27] Coupling-power count:** a DIS cut graph with `gPower = k` has at most `k`
vertices carrying a power of `g_s` ([G.8], [G.25]). At `k = 0` every vertex is the target or a
current; at `k = 1` exactly one vertex is `qqg`, `ggg` or `ghost` (B61, "Scope check"). -/
theorem card_gPower_pos_le {nf k : ℕ} {Γ : CutGraph nf} (hΓ : Γ ∈ disGraphs nf k) :
    (Finset.univ.filter fun v => 0 < (Γ.g.kind v).gPower).card ≤ k := by
  simp only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hΓ
  obtain ⟨-, rfl⟩ := hΓ
  calc (Finset.univ.filter fun v => 0 < (Γ.g.kind v).gPower).card
      = ∑ v ∈ Finset.univ.filter (fun v => 0 < (Γ.g.kind v).gPower), 1 := by simp
    _ ≤ ∑ v ∈ Finset.univ.filter (fun v => 0 < (Γ.g.kind v).gPower), (Γ.g.kind v).gPower :=
        Finset.sum_le_sum fun v hv => (Finset.mem_filter.mp hv).2
    _ ≤ ∑ v, (Γ.g.kind v).gPower :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun _ _ _ => Nat.zero_le _
    _ = Γ.g.gPower := rfl

/-- **[R.15c.1.h34] No quark self-energy at `gPower ≤ 1`:** for a DIS cut graph with `k ≤ 1` and
any routing `R`, no entry of [GE.19a] `uvSubsOf R` is a `.selfEnergy` (it would need two vertices
carrying a power of `g_s`, [R.15c.1.h32], against [R.15c.1.h27]). -/
theorem uvSubsOf_kind_ne_selfEnergy {nf k : ℕ} (hk : k ≤ 1) {Γ : CutGraph nf}
    (hΓ : Γ ∈ disGraphs nf k) (R : GE.MomentumRouting Γ) {e : GE.UVSub Γ}
    (he : e ∈ GE.uvSubsOf R) : e.kind ≠ .selfEnergy := by
  intro hse
  have hcard := card_gPower_pos_le hΓ
  simp only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hΓ
  obtain ⟨hdis, -⟩ := hΓ
  have htgt : ∃ t, Γ.g.kind t = .target := by
    obtain ⟨t, ht⟩ := Finset.card_pos.mp (hdis.one_target ▸ Nat.one_pos)
    exact ⟨t, (Finset.mem_filter.mp ht).2⟩
  have := GE.two_le_card_gPower_of_selfEnergy hdis.wf htgt hdis.no_pdfOp R he hse
  omega

/-- **[R.15c.1.h38] No UV subtraction at `gPower ≤ 1`:** for a DIS cut graph with `k ≤ 1` and any
routing `R`, [GE.19a] `uvSubsOf R` is empty (no quark self-energy, [R.15c.1.h34]; no current
vertex entry, [R.15c.1.h37]). In particular the closed-quark-loop graphs carry no `uvSub` entry:
their loop meets the cut. -/
theorem uvSubsOf_eq_nil_of_lowOrder {nf k : ℕ} (hk : k ≤ 1) {Γ : CutGraph nf}
    (hΓ : Γ ∈ disGraphs nf k) (R : GE.MomentumRouting Γ) : GE.uvSubsOf R = [] := by
  rw [List.eq_nil_iff_forall_not_mem]
  intro e he
  have hse := uvSubsOf_kind_ne_selfEnergy hk hΓ R he
  simp only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hΓ
  obtain ⟨hdis, hg⟩ := hΓ
  have hv := GE.uvSub_kind_ne_vertex hdis (hg ▸ hk) R he
  cases h : e.kind
  · exact hv h
  · exact hse h

end DISFact
