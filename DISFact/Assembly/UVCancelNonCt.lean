import DISFact.Assembly.DimRegTermLimit
import DISFact.Graphs.LowOrderUV

/-!
# [R.15a.3.p3] UV subtractions of the graphs without counterterm vertices

Helpers for [R.15a.3.p3] `tendsto_sum_nonCtGraphs_remainderUVValueD` (`NOTES/blockers/B62.md`).
For a cut graph without counterterm vertices, every term of its remainder expression [RG.15.d1]
carries the graph's `uvSub` entries [GE.19a] and the DIS kinematics, so the UV-subtraction value
[R.15a.d1] is the remainder-weighted sum of the entries' values [R.15a.d1a] times `μ^{ε gPower}`
([R.15a.3.p3.h2]). It is `0` when [GE.19a] gives no entry ([R.15a.3.p3.h1]), in particular at
`gPower ≤ 1` ([R.15c.1.h38], moved here from `DimRegLowOrder.lean` so that `Factorize.lean` can
use it), so the low-order case of [R.15a.3.p3] holds exactly ([R.15a.3.p3.h3]).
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


/-- **[R.15a.3.p3.h1] No `uvSub` entry, no UV-subtraction value:** for a cut graph without
counterterm vertices whose routing (if any) has no [GE.19a] entry, the UV-subtraction value
[R.15a.d1] of its remainder is `0` (every term of the remainder has the DIS kinematics, no PDF
counterterm and the empty `uvSub` list, [R.15a.d1c]). -/
theorem remainderUVValueD_eq_zero_of_uvSubsOf_nil (D : DimReg) (ct : CounterTerms th.nf)
    (T : TargetSubgraph th.nf) {Γ : CutGraph th.nf} (i : StructFn) (x Q μr : ℝ)
    (hhas : GE.hasCt (Γ := Γ) = false)
    (huv : ∀ R, GE.routing Γ = some R → GE.uvSubsOf R = []) :
    remainderUVValueD D th ct T Γ i x Q μr = 0 := by
  cases hR : GE.routing Γ with
  | none =>
    rw [remainderUVValueD, regionRemainderExpr_eq_zero_of_routing_none ct T i x Q μr hR, map_zero]
  | some R =>
    rw [remainderUVValueD, Finsupp.linearCombination_apply, Finsupp.sum]
    refine Finset.sum_eq_zero fun u hu => ?_
    obtain ⟨-, h2, h3, h4⟩ := regionRemainderExpr_support_fields th ct T Γ i x Q μr hR u hu
    have hpdf : u.kin.pdf = none := by rw [h2]; rfl
    rw [termUVValueD_of_uvSub_nil D u (by simp [h4, hpdf, hhas]) (h3.trans (huv R hR)), smul_zero]

/-- **[R.15a.3.p3.h2] Closed form of the UV-subtraction value without counterterm vertices:**
for a routed cut graph without counterterm vertices, the UV-subtraction value [R.15a.d1] of its
remainder is the sum over the terms `u` of the remainder expression [RG.15.d1] of their
coefficient times [R.15a.d1r] on on-shell insertions [GE.E27b] (B93 (A); old: `0`), else `μ^{ε gPower}` [GE.E14s] times the
sum of the values [R.15a.d1a] of the graph's [GE.19a] entries ([R.15a.d1b], [GE.15k]). -/
theorem remainderUVValueD_eq_sum_of_hasCt_false (D : DimReg) (ct : CounterTerms th.nf)
    (T : TargetSubgraph th.nf) {Γ : CutGraph th.nf} (i : StructFn) (x Q μr : ℝ)
    (hhas : GE.hasCt (Γ := Γ) = false) {R : GE.MomentumRouting Γ} (hR : GE.routing Γ = some R)
    (ε : ℂ) :
    remainderUVValueD D th ct T Γ i x Q μr ε =
      ∑ u ∈ (regionRemainderExpr th ct T Γ i x Q μr).support,
        regionRemainderExpr th ct T Γ i x Q μr u *
          (if GE.onShellInsertion u then struckUVValueD D u ε else
            FR.couplingFactor μr ε Γ.g.gPower *
              ((GE.uvSubsOf R).map fun e => uvSubValueD D u e.loop ε).sum) := by
  rw [remainderUVValueD, Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun u hu => ?_
  obtain ⟨-, h2, h3, h4⟩ := regionRemainderExpr_support_fields th ct T Γ i x Q μr hR u hu
  have hpdf : u.kin.pdf = none := by rw [h2]; rfl
  have hμ : u.kin.μ = μr := by rw [h2]; rfl
  rw [Pi.smul_apply, smul_eq_mul]
  congr 1
  simp only [termUVValueD, h4, hpdf, hhas, Option.isSome_none, Bool.or_false, Bool.false_eq_true,
    ite_false]
  rw [GE.ctCoeff_mul_couplingFactor_of_hasCt u hhas ε, hμ, h3]

/-- **[R.15a.3.p3.h3] The low-order case of [R.15a.3.p3]:** at `gPower = k ≤ 1` the
UV-subtraction values [R.15a.d1] of the DIS cut graphs without counterterm vertices are `0`
([R.15c.1.h38], [R.15a.3.p3.h1]), so their sum is `0` for every `ε`. -/
theorem sum_nonCtGraphs_remainderUVValueD_lowOrder (D : DimReg) (ct : CounterTerms th.nf)
    (T : TargetSubgraph th.nf) {k : ℕ} (hk : k ≤ 1) (i : StructFn) (x Q μr : ℝ) (ε : ℂ) :
    ∑ Γ ∈ (disGraphs th.nf k).filter (fun Γ => ¬ GE.hasCt (Γ := Γ) = true),
      remainderUVValueD D th ct T Γ i x Q μr ε = 0 := by
  refine Finset.sum_eq_zero fun Γ hΓ => ?_
  obtain ⟨hm, hc⟩ := Finset.mem_filter.mp hΓ
  rw [remainderUVValueD_eq_zero_of_uvSubsOf_nil D ct T i x Q μr (by simpa using hc)
    fun R _ => uvSubsOf_eq_nil_of_lowOrder hk hm R]
  rfl

end DISFact
