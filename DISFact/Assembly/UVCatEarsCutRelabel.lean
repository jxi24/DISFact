import DISFact.Assembly.UVCatEarsCut
import DISFact.Assembly.CtHandbagRelabelValue
import DISFact.Graphs.LowOrderUV

/-!
# [R.15a.3.E.h2s] Relabel invariance of the counterterm cat's ears, given the pre-integrand transport

Step S3(b)(iii) of the E.h2 h2n plan (`NOTES/blockers/B67.md`, "E.h2 S3"): the outer proof of
[R.15a.3.p2i.h50] (`evalD_disExpr_relabel_of_handbag`) for two-loop graphs whose target legs
`cl 0`, `cl 1` carry `±` one loop each, in two forms: one cut line ([R.15a.3.E.h2o13]) and no cut
line ([R.15a.3.E.h2o17]). Both labellings are trees ([R.15c.1.h39]) without UV subtractions; the
per-graph inputs are the routing independence (`hroute`, [R.15a.3.E.h2r9], [R.15a.3.E.h2q11]) and
the pre-integrand transport `hpre` (open: it needs the four-leg target order of [GE.E11], B67).
-/

namespace DISFact.CtGraphs

open DISFact.GE MeasureTheory

variable {nf : ℕ}

/-- **[R.15a.3.E.h2s1]** A sum over `Fin 2` is the sum of the values at two distinct points. -/
theorem sum_two_of_ne {i0 i1 : Fin 2} (h01 : i0 ≠ i1) (f : Fin 2 → ℤ) :
    ∑ i, f i = f i0 + f i1 := by
  fin_cases i0 <;> fin_cases i1 <;> simp_all [Fin.sum_univ_two, add_comm]

/-- **[R.15a.3.E.h2s2] Tree shape with two loops** ([R.15c.1.h39]): target half-edges `h0`, `h1`
carrying `±` two distinct loops leave no hard direction. -/
theorem hardShape_tree_of_two {Γ : CutGraph nf} (ρ : MomentumRouting Γ) (hL : Γ.g.loops = 2)
    (h0 h1 : Fin Γ.g.nH) (hT0 : Γ.g.kind (Γ.g.vtx h0) = .target)
    (hT1 : Γ.g.kind (Γ.g.vtx h1) = .target) {j0 j1 : Fin Γ.g.loops} (hj : j0 ≠ j1) (s s' : ℤ)
    (hs : s = 1 ∨ s = -1) (hs' : s' = 1 ∨ s' = -1)
    (hc0 : ∀ j, ρ.loopCoeff h0 j = if j = j0 then s else 0)
    (hc1 : ∀ j, ρ.loopCoeff h1 j = if j = j1 then s' else 0) : hardShape ρ = .tree := by
  refine hardShape_eq_tree_of_ker ρ fun v hv => funext fun j => ?_
  have e0 : (s : ℚ) * v j0 = 0 := by rw [← hv h0 hT0]; simp [hc0]
  have e1 : (s' : ℚ) * v j1 = 0 := by rw [← hv h1 hT1]; simp [hc1]
  have n0 : (s : ℚ) ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
  have n1 : (s' : ℚ) ≠ 0 := by rcases hs' with rfl | rfl <;> norm_num
  rcases two_cover hL hj j with rfl | rfl
  · exact (mul_eq_zero.1 e0).resolve_left n0
  · exact (mul_eq_zero.1 e1).resolve_left n1

/-- **[R.15a.3.E.h2s3a]** No UV subtraction [GE.19a] when every loop has a target half-edge
(of either orientation) with nonzero coefficient (per-loop form of [R.15a.3.p2i.h47]). -/
theorem uvSubsOf_eq_nil_of_target_each {Γ : CutGraph nf} (R : MomentumRouting Γ)
    (hC : ∀ u, ∃ h₀, Γ.g.kind (Γ.g.vtx h₀) = .target ∧ Γ.g.pair h₀ ≠ h₀ ∧ R.loopCoeff h₀ u ≠ 0) :
    uvSubsOf R = [] := by
  unfold uvSubsOf
  rw [List.filterMap_eq_nil_iff]
  intro u _
  obtain ⟨h₀, hT, hfix, hne⟩ := hC u
  dsimp only
  split
  · rfl
  rename_i hn
  exfalso
  apply hn
  simp only [Bool.or_eq_true, List.any_eq_true]
  left
  rcases lt_or_gt_of_ne hfix with hlt | hlt
  · refine ⟨Γ.g.pair h₀, ?_, ?_⟩
    · have hp := congrFun (R.pair_loop h₀) u
      simp [List.mem_filter, Γ.g.pair_invol, hlt, hp, hne]
    · simp [Γ.g.pair_invol, hT]
  · refine ⟨h₀, ?_, ?_⟩
    · simp [List.mem_filter, hlt, hne]
    · simp [hT]

/-- **[R.15a.3.E.h2s3]** [R.15a.3.E.h2s3a] for two target half-edges carrying `±` two distinct
loops. -/
theorem uvSubsOf_nil_of_two {Γ : CutGraph nf} (ρ : MomentumRouting Γ) (hL : Γ.g.loops = 2)
    (h0 h1 : Fin Γ.g.nH) (hT0 : Γ.g.kind (Γ.g.vtx h0) = .target)
    (hT1 : Γ.g.kind (Γ.g.vtx h1) = .target) (hf0 : Γ.g.pair h0 ≠ h0) (hf1 : Γ.g.pair h1 ≠ h1)
    {j0 j1 : Fin Γ.g.loops} (hj : j0 ≠ j1) (s s' : ℤ)
    (hs : s = 1 ∨ s = -1) (hs' : s' = 1 ∨ s' = -1)
    (hc0 : ∀ j, ρ.loopCoeff h0 j = if j = j0 then s else 0)
    (hc1 : ∀ j, ρ.loopCoeff h1 j = if j = j1 then s' else 0) : uvSubsOf ρ = [] := by
  refine uvSubsOf_eq_nil_of_target_each ρ fun u => ?_
  rcases two_cover hL hj u with rfl | rfl
  · exact ⟨h0, hT0, hf0, by rw [hc0, if_pos rfl]; omega⟩
  · exact ⟨h1, hT1, hf1, by rw [hc1, if_pos rfl]; omega⟩

/-- **[R.15a.3.E.h2s4]** With solve loops `[j0]` among two loops and a target half-edge on the
other loop, no free loop is virtual. -/
theorem virtFree_base_of_two {Γ : CutGraph nf} (k : Kin nf) (ρ : MomentumRouting Γ)
    (hL : Γ.g.loops = 2) {j0 j1 : Fin Γ.g.loops} (hj : j0 ≠ j1)
    (hsl : solveLoops (Term.base k ρ) = [j0]) (d : Fin Γ.g.nH)
    (hTd : Γ.g.kind (Γ.g.vtx d) = .target) (hd : ρ.loopCoeff d j1 ≠ 0)
    (j : FreeLoop (Term.base k ρ)) : virtFree (Term.base k ρ) j = false := by
  have hj1 : j.1 = j1 := (two_cover hL hj j.1).resolve_left (freeLoopEquivNe _ hsl j).2
  have ht : tgtLoop (Term.base k ρ) j.1 = true := by
    simp only [tgtLoop, List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true,
      beq_iff_eq, bne_iff_ne, ne_eq]
    exact ⟨d, hTd, by rw [hj1]; exact hd⟩
  simp [virtFree, ht]

set_option maxHeartbeats 1000000 in
open Filter Topology in
/-- **[R.15a.3.E.h2s5] Value of a relabelled two-loop graph with one cut line** (outer proof of
[R.15a.3.p2i.h50] with [R.15a.3.E.h2o13]): target legs `cl i0`, `cl i1` carry `±` one loop each
for every routing (signed-unit combination table), the cut line is `σ · cl i0 + const`; given
routing independence `hroute` and the pre-integrand transport `hpre`, a relabelling has the
dim-reg value of the graph. -/
theorem evalD_disExpr_relabel_of_oneCut_two {th : QCDTheory} (D : DimReg)
    (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf) {Γ : CutGraph th.nf}
    (hL : Γ.g.loops = 2) (cl : Fin 2 → Fin Γ.g.nH) (i0 i1 : Fin 2) (h01 : i0 ≠ i1)
    (c : Fin Γ.g.nH) (hc : cutReps (Γ := Γ) = [c]) (hfe : ∀ h, (Γ.g.field h == .eikonal) = false)
    (hT : ∀ i, Γ.g.kind (Γ.g.vtx (cl i)) = .target) (hfix : ∀ i, Γ.g.pair (cl i) ≠ cl i)
    (a : Fin Γ.g.nH → Fin 2 → ℤ) (b : Fin Γ.g.nH → ℤ)
    (hco : ∀ (ρ : MomentumRouting Γ) h,
      (∀ j, ρ.loopCoeff h j = ∑ i, a h i * ρ.loopCoeff (cl i) j) ∧
      ρ.qCoeff h = ∑ i, a h i * ρ.qCoeff (cl i) + b h)
    (ha : ∀ h, ∃ i, ∃ p : ℤ, (p = 1 ∨ p = -1) ∧ ∀ i', a h i' = if i' = i then p else 0)
    (σ : ℤ) (hσ : σ = 1 ∨ σ = -1) (hac : ∀ i, a c i = if i = i0 then σ else 0)
    (hroute : ∀ (k : Kin th.nf) (R R' : MomentumRouting Γ) (η : ℝ) (ε : ℂ),
      ∫ ℓ, termEvalDAt (Term.base k R) false 0 0 ℓ η ε =
        ∫ ℓ, termEvalDAt (Term.base k R') false 0 0 ℓ η ε)
    (hwf : Γ.g.WellFormed) (hV : 0 < Γ.g.nV) (hq : ∑ v, qSource Γ v = 0)
    (hW : Canon.hasCutWilson Γ = false)
    (hOn : ∀ (k : Kin th.nf) (R : MomentumRouting Γ), onShellInsertion (Term.base k R) = false)
    (σV : Equiv.Perm (Fin Γ.g.nV)) (σH : Equiv.Perm (Fin Γ.g.nH))
    (hpre : ∀ k : Kin th.nf, k.pdf = none → ∀ (R : MomentumRouting (Γ.relabel σV σH)) (η : ℝ)
      (ε : ℂ) (L : FullLoop Γ),
      preIntegrandD (Term.base k R) ⟨0, L, 0, true⟩ η (4 - 2 * ε) =
        preIntegrandD (Term.base k R.unrelabel) ⟨0, L, 0, true⟩ η (4 - 2 * ε))
    (i : StructFn) (x Q μ : ℝ) (ε : ℂ) :
    evalD D (disExpr th ct T (Γ.relabel σV σH) i x Q μ) ε =
      evalD D (disExpr th ct T Γ i x Q μ) ε := by
  let k := disKin th ct T i x Q μ
  have hk : k.pdf = none := rfl
  have hsu : ∀ ρ : MomentumRouting Γ, ∃ j0 j1 : Fin Γ.g.loops, j0 ≠ j1 ∧ ∃ s s' : ℤ,
      (s = 1 ∨ s = -1) ∧ (s' = 1 ∨ s' = -1) ∧
      (∀ j, ρ.loopCoeff (cl i0) j = if j = j0 then s else 0) ∧
      (∀ j, ρ.loopCoeff (cl i1) j = if j = j1 then s' else 0) := fun ρ =>
    signed_two ρ hL cl a (fun h => (hco ρ h).1) ha i0 i1 h01
  obtain ⟨R0, hR0⟩ := exists_routing_of_canonical Γ hW (canonicalRouting_isSome Γ hwf hV hq)
  obtain ⟨R, hR⟩ := exists_routing_relabel hwf hV hq hW σV σH
  obtain ⟨j0, j1, hj, s, s', hs, hs', h0, h1⟩ := hsu R.unrelabel
  obtain ⟨u0, u1, hu, t, t', ht, ht', g0, g1⟩ := hsu R0
  have hS0 := hardShape_tree_of_two R0 hL _ _ (hT i0) (hT i1) hu t t' ht ht' g0 g1
  have hS : hardShape R = .tree := (hardShape_unrelabel R).trans
    (hardShape_tree_of_two R.unrelabel hL _ _ (hT i0) (hT i1) hj s s' hs hs' h0 h1)
  have hO : ∀ t : Term (Γ.relabel σV σH), t.route = R → onShellInsertion t = false := by
    intro t ht
    rw [onShellInsertion_eq_base, ht, onShellInsertion_unrelabel]
    exact hOn _ _
  have hO0 : ∀ t : Term Γ, t.route = R0 → onShellInsertion t = false := by
    intro t ht
    rw [onShellInsertion_eq_base, ht]
    exact hOn _ _
  have hu0 := uvSubsOf_nil_of_two R0 hL _ _ (hT i0) (hT i1) (hfix i0) (hfix i1) hu t t' ht ht'
    g0 g1
  have hrT : ∀ i, (Γ.relabel σV σH).g.kind ((Γ.relabel σV σH).g.vtx (σH (cl i))) = .target :=
    fun i => by erw [relabel_vtx, relabel_kind]; exact hT i
  have hrf : ∀ i, (Γ.relabel σV σH).g.pair (σH (cl i)) ≠ σH (cl i) :=
    fun i => by erw [relabel_pair]; exact fun h => hfix i (σH.injective h)
  have hu' : uvSubsOf R = [] := uvSubsOf_nil_of_two R hL (σH (cl i0)) (σH (cl i1)) (hrT i0)
    (hrT i1) (hrf i0) (hrf i1) hj s s' hs hs' h0 h1
  rw [evalD_disExpr_of_tree D ct T i x Q μ hR hS hO ε,
    evalD_disExpr_of_tree D ct T i x Q μ hR0 hS0 hO0 ε, hu', hu0, base_with_uvSub_nil,
    base_with_uvSub_nil, ctCoeff_relabel Γ σV σH (Term.base k R) (Term.base k R0) rfl,
    couplingFactor_relabel]
  refine congrArg₂ (· * ·) rfl (congrArg (limUnder (𝓝[>] (0 : ℝ))) (funext fun η => ?_))
  rw [pinMeasure_of_none _ (pinPlus_dis _ hk), pinMeasure_of_none _ (pinPlus_dis _ hk)]
  refine (integral_congr_ae (ae_of_all _ fun ℓ => ?_)).trans (hroute k R.unrelabel R0 η ε)
  have hcj : ∀ j, R.unrelabel.loopCoeff c j = if j = j0 then σ * s else 0 := by
    intro j
    rw [(hco R.unrelabel c).1 j, sum_two_of_ne h01, hac, hac, if_pos rfl, if_neg h01.symm, h0 j]
    split_ifs <;> ring
  have hsσ : σ * s = 1 ∨ σ * s = -1 := by
    rcases hσ with rfl | rfl <;> rcases hs with rfl | rfl <;> simp
  have hne : R.unrelabel.loopCoeff c j0 ≠ 0 := by
    rw [hcj, if_pos rfl]; rcases hsσ with h | h <;> omega
  have hz : ∀ j, j ≠ j0 → R.unrelabel.loopCoeff c j = 0 := fun j h => (hcj j).trans (if_neg h)
  have heik0 : eikCoord R.unrelabel j0 = false := by simp [eikCoord, hfe]
  have hs1 := solveLoops_eq_of_oneCut' (Term.base k R.unrelabel) c j0 hc hne hz heik0
  have hs2 := solveLoops_eq_of_oneCut' (Term.base k R) (σH c) j0
    (cutReps_relabel_singleton (σV := σV) (σH := σH) hc) hne hz
    ((eikCoord_unrelabel R j0).trans heik0)
  have hd : R.unrelabel.loopCoeff (cl i1) j1 ≠ 0 := by rw [h1, if_pos rfl]; omega
  have ha0 : R.unrelabel.loopCoeff c j0 = 1 ∨ R.unrelabel.loopCoeff c j0 = -1 := by
    rw [hcj, if_pos rfl]; exact hsσ
  exact termEvalDAt_unrelabel_oneCut_free k R c j0 hc ha0 hz
    ((eikCoord_unrelabel R j0).trans heik0)
    (virtFree_base_of_two k R hL hj hs2 (σH (cl i1)) (hrT i1) hd)
    (virtFree_base_of_two k R.unrelabel hL hj hs1 (cl i1) (hT i1) hd) ℓ η ε (hpre k hk R η ε)

set_option maxHeartbeats 1000000 in
open Filter Topology in
/-- **[R.15a.3.E.h2s6] Value of a relabelled two-loop graph without cut lines** (outer proof of
[R.15a.3.p2i.h50] with [R.15a.3.E.h2o17]): as [R.15a.3.E.h2s5] with `cutReps = []`. -/
theorem evalD_disExpr_relabel_of_noCut_two {th : QCDTheory} (D : DimReg)
    (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf) {Γ : CutGraph th.nf}
    (hL : Γ.g.loops = 2) (cl : Fin 2 → Fin Γ.g.nH) (i0 i1 : Fin 2) (h01 : i0 ≠ i1)
    (hc : cutReps (Γ := Γ) = [])
    (hT : ∀ i, Γ.g.kind (Γ.g.vtx (cl i)) = .target) (hfix : ∀ i, Γ.g.pair (cl i) ≠ cl i)
    (a : Fin Γ.g.nH → Fin 2 → ℤ) (b : Fin Γ.g.nH → ℤ)
    (hco : ∀ (ρ : MomentumRouting Γ) h,
      (∀ j, ρ.loopCoeff h j = ∑ i, a h i * ρ.loopCoeff (cl i) j) ∧
      ρ.qCoeff h = ∑ i, a h i * ρ.qCoeff (cl i) + b h)
    (ha : ∀ h, ∃ i, ∃ p : ℤ, (p = 1 ∨ p = -1) ∧ ∀ i', a h i' = if i' = i then p else 0)
    (hroute : ∀ (k : Kin th.nf) (R R' : MomentumRouting Γ) (η : ℝ) (ε : ℂ),
      ∫ ℓ, termEvalDAt (Term.base k R) false 0 0 ℓ η ε =
        ∫ ℓ, termEvalDAt (Term.base k R') false 0 0 ℓ η ε)
    (hwf : Γ.g.WellFormed) (hV : 0 < Γ.g.nV) (hq : ∑ v, qSource Γ v = 0)
    (hW : Canon.hasCutWilson Γ = false)
    (hOn : ∀ (k : Kin th.nf) (R : MomentumRouting Γ), onShellInsertion (Term.base k R) = false)
    (σV : Equiv.Perm (Fin Γ.g.nV)) (σH : Equiv.Perm (Fin Γ.g.nH))
    (hpre : ∀ k : Kin th.nf, k.pdf = none → ∀ (R : MomentumRouting (Γ.relabel σV σH)) (η : ℝ)
      (ε : ℂ) (L : FullLoop Γ),
      preIntegrandD (Term.base k R) ⟨0, L, 0, true⟩ η (4 - 2 * ε) =
        preIntegrandD (Term.base k R.unrelabel) ⟨0, L, 0, true⟩ η (4 - 2 * ε))
    (i : StructFn) (x Q μ : ℝ) (ε : ℂ) :
    evalD D (disExpr th ct T (Γ.relabel σV σH) i x Q μ) ε =
      evalD D (disExpr th ct T Γ i x Q μ) ε := by
  let k := disKin th ct T i x Q μ
  have hk : k.pdf = none := rfl
  have hsu : ∀ ρ : MomentumRouting Γ, ∃ j0 j1 : Fin Γ.g.loops, j0 ≠ j1 ∧ ∃ s s' : ℤ,
      (s = 1 ∨ s = -1) ∧ (s' = 1 ∨ s' = -1) ∧
      (∀ j, ρ.loopCoeff (cl i0) j = if j = j0 then s else 0) ∧
      (∀ j, ρ.loopCoeff (cl i1) j = if j = j1 then s' else 0) := fun ρ =>
    signed_two ρ hL cl a (fun h => (hco ρ h).1) ha i0 i1 h01
  obtain ⟨R0, hR0⟩ := exists_routing_of_canonical Γ hW (canonicalRouting_isSome Γ hwf hV hq)
  obtain ⟨R, hR⟩ := exists_routing_relabel hwf hV hq hW σV σH
  obtain ⟨j0, j1, hj, s, s', hs, hs', h0, h1⟩ := hsu R.unrelabel
  obtain ⟨u0, u1, hu, t, t', ht, ht', g0, g1⟩ := hsu R0
  have hS0 := hardShape_tree_of_two R0 hL _ _ (hT i0) (hT i1) hu t t' ht ht' g0 g1
  have hS : hardShape R = .tree := (hardShape_unrelabel R).trans
    (hardShape_tree_of_two R.unrelabel hL _ _ (hT i0) (hT i1) hj s s' hs hs' h0 h1)
  have hO : ∀ t : Term (Γ.relabel σV σH), t.route = R → onShellInsertion t = false := by
    intro t ht
    rw [onShellInsertion_eq_base, ht, onShellInsertion_unrelabel]
    exact hOn _ _
  have hO0 : ∀ t : Term Γ, t.route = R0 → onShellInsertion t = false := by
    intro t ht
    rw [onShellInsertion_eq_base, ht]
    exact hOn _ _
  have hu0 := uvSubsOf_nil_of_two R0 hL _ _ (hT i0) (hT i1) (hfix i0) (hfix i1) hu t t' ht ht'
    g0 g1
  have hrT : ∀ i, (Γ.relabel σV σH).g.kind ((Γ.relabel σV σH).g.vtx (σH (cl i))) = .target :=
    fun i => by erw [relabel_vtx, relabel_kind]; exact hT i
  have hrf : ∀ i, (Γ.relabel σV σH).g.pair (σH (cl i)) ≠ σH (cl i) :=
    fun i => by erw [relabel_pair]; exact fun h => hfix i (σH.injective h)
  have hu' : uvSubsOf R = [] := uvSubsOf_nil_of_two R hL (σH (cl i0)) (σH (cl i1)) (hrT i0)
    (hrT i1) (hrf i0) (hrf i1) hj s s' hs hs' h0 h1
  rw [evalD_disExpr_of_tree D ct T i x Q μ hR hS hO ε,
    evalD_disExpr_of_tree D ct T i x Q μ hR0 hS0 hO0 ε, hu', hu0, base_with_uvSub_nil,
    base_with_uvSub_nil, ctCoeff_relabel Γ σV σH (Term.base k R) (Term.base k R0) rfl,
    couplingFactor_relabel]
  refine congrArg₂ (· * ·) rfl (congrArg (limUnder (𝓝[>] (0 : ℝ))) (funext fun η => ?_))
  rw [pinMeasure_of_none _ (pinPlus_dis _ hk), pinMeasure_of_none _ (pinPlus_dis _ hk)]
  refine (integral_congr_ae (ae_of_all _ fun ℓ => ?_)).trans (hroute k R.unrelabel R0 η ε)
  have e : ∀ f : Fin 2 → ℤ, ∑ i : Fin Γ.g.loops, f (Fin.cast hL i) = ∑ i, f i := fun f =>
    Fintype.sum_equiv (finCongr hL) _ _ fun i => rfl
  have hC : |(Matrix.of fun i j =>
      (R.unrelabel.loopCoeff (cl (Fin.cast hL i)) j : ℝ)).det| = 1 :=
    abs_det_eq_one_of_comb R.unrelabel (fun i => cl (Fin.cast hL i))
      (fun h i => a h (Fin.cast hL i)) fun h j =>
        ((hco R.unrelabel h).1 j).trans (e fun i => a h i * R.unrelabel.loopCoeff (cl i) j).symm
  exact termEvalDAt_unrelabel_noCut k R hc
    (virtFree_base_eq_false_of_tgt k R (fun i => σH (cl (Fin.cast hL i))) (fun i => hrT _) hC)
    (virtFree_base_eq_false_of_tgt k R.unrelabel (fun i => cl (Fin.cast hL i)) (fun i => hT _) hC)
    ℓ η ε (hpre k hk R η ε)

end DISFact.CtGraphs
