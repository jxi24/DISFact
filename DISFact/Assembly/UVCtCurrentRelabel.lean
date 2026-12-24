import DISFact.Assembly.UVCtCurrentValue
import DISFact.Assembly.AssemblyBornRelabel
import DISFact.Assembly.CtHandbagRelabelValue
import DISFact.Assembly.PartnerIdentityRegroup

/-!
# [R.15a.3.p2.v125] Relabelling of the bare antiquark Born handbag

The forward graph of the order-zero handbag has two DIS cuts, the quark handbag and a relabelled antiquark handbag
(`[R.15a.3.p2.v126]`). H4/H5 bound their sum, so the value of the second cut is needed. The projected value is
[P4.h7.h75]; here the bare value, by the argument of [R.15a.3.p2i.h44], [R.15a.3.p2i.h50].
-/

namespace DISFact.CtGraphs

open DISFact.GE MeasureTheory Filter Topology
open private openChain_born_relabel closedFermionLoops_born_relabel colorFactorD_born_relabel
  from DISFact.Assembly.AssemblyBornRelabel

variable {nf : ℕ}

set_option maxHeartbeats 1000000 in
/-- **[R.15a.3.p2.v125a]** Pre-integrand of a labelled bare Born handbag (as [R.15a.3.p2i.h44]). -/
theorem preIntegrandD_bareBorn_relabel (f : Fin nf) {Γ : CutGraph nf}
    (hΓ : Γ = handbag f ∨ Γ = antiHandbagB f)
    {σV : Equiv.Perm (Fin Γ.g.nV)} {σH : Equiv.Perm (Fin Γ.g.nH)}
    (k : Kin nf) (hk : k.pdf = none) (R : MomentumRouting (Γ.relabel σV σH))
    (H : HardSplit (Γ.relabel σV σH)) (η : ℝ) (d : ℂ) :
    preIntegrandD (Term.base k R) H η d =
      preIntegrandD (Term.base k R.unrelabel) ⟨H.dir, H.loops, H.lsq, H.extra⟩ η d := by
  have hn : 0 < Γ.g.nV := by
    rcases hΓ with rfl | rfl <;> simp
  let vT : Fin Γ.g.nV := ⟨0, hn⟩
  have ht : ∀ v, Γ.g.kind v = .target ↔ v = vT := by
    dsimp only [vT]
    rcases hΓ with rfl | rfl <;>
      intro v <;> fin_cases v <;> simp (config := {decide := true})
  have hT : ∃ a c, (hList Γ vT).Perm [a, c] ∧ Γ.side (Γ.g.vtx (Γ.g.pair a)) = true ∧
      Γ.side (Γ.g.vtx (Γ.g.pair c)) = false := by
    dsimp only [vT]
    rcases hΓ with rfl | rfl <;>
      exact ⟨_, _, .refl _, by simp (config := {decide := true}), by simp (config := {decide := true})⟩
  obtain ⟨a, c, hp, ha, hc⟩ := hT
  have hg : ∀ h, Γ.g.field h ≠ .gluon := by
    rcases hΓ with rfl | rfl <;>
      intro h <;> fin_cases h <;> simp (config := {decide := true}) [FieldKind.dual]
  obtain ⟨hs, h1, h2⟩ := openChain_born_relabel f hΓ (σV := σV) k hk R
  obtain ⟨hz1, hz2⟩ := closedFermionLoops_born_relabel f hΓ σV σH
  have hf1 := findTarget_relabel (σV := σV) (σH := σH) ht
  have hf2 : ((List.finRange Γ.g.nV).find? fun v => Γ.g.kind v == .target) = some vT :=
    find?_eq_some_of_unique (List.mem_finRange _) (by simp [(ht vT).2 rfl])
      (fun v _ hv => (ht v).1 (by simpa using hv))
  unfold preIntegrandD
  have hp1 : (Term.base k R).kin.pdf.isSome = false := by simp [Term.base, hk]
  have hp2 : (Term.base k R.unrelabel).kin.pdf.isSome = false := by simp [Term.base, hk]
  simp only [hp1, hp2, Bool.false_eq_true, ↓reduceIte]
  rw [h1, h2, hf1, hf2]
  dsimp only
  erw [List.head?_map, List.getLast?_map]
  cases hs.head? with
  | none => rfl
  | some h0 =>
  cases hs.getLast? with
  | none => rfl
  | some hk' =>
  rw [hz1, hz2]
  split
  rotate_left
  · rename_i hne
    exact (hne _ _ rfl rfl).elim
  rename_i h0' hk'' e1 e2
  obtain rfl : σH h0 = h0' := Option.some.inj e1
  obtain rfl : σH hk' = hk'' := Option.some.inj e2
  rw [sum_assign_unrelabel]
  refine congrArg₂ (· * ·) rfl (Finset.sum_congr rfl fun σ _ => ?_)
  simp only [Term.factorTerm_base]
  rw [colorFactorD_born_relabel f hΓ σV σH (Term.base k R.unrelabel) (Term.base k R) rfl σ,
    targetFactor_unrelabel_two k R σ H.loops vT hp ha hc]
  refine congrArg₂ (· * ·) rfl ?_
  beta_reduce
  have hM := fun pm => chainMatTD_base_unrelabel_of_noGluon (σV := σV) k R H η d pm hs
    (fun h => spin4 ((Γ.relabel σV σH).g.field h) (σ (σH.symm h)).1)
    (fun h => spin4 (Γ.g.field h) (σ h).1) hg
  have key : ∀ (A₁ A₂ B₁ B₂ : Matrix (Fin 4) (Fin 4) ℂ) (i j i' j' : Fin 4) (c₁ c₂ : ℂ),
      A₁ = B₁ → A₂ = B₂ → i = i' → j = j' →
        ((-c₁) • A₁ + c₂ • A₂) i j = ((-c₁) • B₁ + c₂ • B₂) i' j' := by
    rintro _ _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl
    rfl
  exact key _ _ _ _ _ _ _ _ _ _ (hM .metric) (hM .momenta)
    (by simp only [CutGraph.relabel]; repeat erw [Equiv.symm_apply_apply])
    (by simp only [CutGraph.relabel]; repeat erw [Equiv.symm_apply_apply])

/-- **[R.15a.3.p2.v125b]** No term on any routing of the antiquark Born handbag is an on-shell insertion [GE.E27b]. -/
theorem onShellInsertion_antiHandbagB (f : Fin nf) (k : Kin nf) (R : MomentumRouting (antiHandbagB f)) :
    onShellInsertion (Term.base k R) = false := by
  rw [Bool.eq_false_iff]
  intro H
  simp only [onShellInsertion, List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true] at H
  obtain ⟨h, H⟩ := H
  fin_cases h <;> simp [Canon.isCut] at H

set_option maxHeartbeats 1000000 in
/-- **[R.15a.3.p2.v125] The bare antiquark Born handbag has the same dim-reg value on every labelling**
(as [R.15a.3.p2i.h50]). -/
theorem evalD_disExpr_antiHandbagB_relabel {th : QCDTheory} (D : DimReg) (ct : CounterTerms th.nf)
    (T : TargetSubgraph th.nf) (f : Fin th.nf)
    (σV : Equiv.Perm (Fin (antiHandbagB f).g.nV)) (σH : Equiv.Perm (Fin (antiHandbagB f).g.nH))
    (i : StructFn) (x Q μ : ℝ) (ε : ℂ) :
    evalD D (disExpr th ct T ((antiHandbagB f).relabel σV σH) i x Q μ) ε =
      evalD D (disExpr th ct T (antiHandbagB f) i x Q μ) ε := by
  let k := disKin th ct T i x Q μ
  have hk : k.pdf = none := rfl
  have hD : antiHandbagB f ∈ disGraphs th.nf 0 := BornCheck.antiHandbag_mem_disGraphs f
  simp only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hD
  have hwf : (antiHandbagB f).g.WellFormed := hD.1.wf
  have hV : 0 < (antiHandbagB f).g.nV := Nat.zero_lt_succ _
  have hq : ∑ v, qSource (antiHandbagB f) v = 0 := by simp [qSource, Fin.sum_univ_succ]
  have hW : Canon.hasCutWilson (antiHandbagB f) = false := rfl
  have hL : (antiHandbagB f).g.loops = 1 := by simp [FGraph.loops]
  let j0 : Fin (antiHandbagB f).g.loops := ⟨0, by omega⟩
  have hj0 : ∀ j, j = j0 := fun j => loop_eq_of_loops_one hL j j0
  have hc := cutReps_bornAntiHandbag f
  have ha : ∀ (R : MomentumRouting (antiHandbagB f)) j, R.loopCoeff 2 j = 1 ∨ R.loopCoeff 2 j = -1 :=
    fun R j => by
      have := loopCoeff_eq_pm_one R j 0 (loopCoeff_pm_bornAntiHandbag f R j)
      rwa [(coeff_bornAntiHandbag f R).2.2.1 j] at this
  have heik := fun R j => eikCoord_bornAntiHandbag f R j
  have hne : ∀ (R : MomentumRouting (antiHandbagB f)) j, R.loopCoeff 0 j ≠ 0 := fun R j => by
    rw [(coeff_bornAntiHandbag f R).2.2.1 j]
    rcases ha R j with h | h <;> simp [h]
  have hT : (antiHandbagB f).g.kind ((antiHandbagB f).g.vtx 0) = .target := rfl
  have hfix : (antiHandbagB f).g.pair 0 ≠ 0 := by simp (config := {decide := true})
  obtain ⟨R0, hR0⟩ := exists_routing_of_canonical (antiHandbagB f) hW
    (canonicalRouting_isSome (antiHandbagB f) hwf hV hq)
  obtain ⟨R, hR⟩ := exists_routing_relabel hwf hV hq hW σV σH
  have hS0 := hardShape_eq_tree_of R0 hL 0 hT (hne R0)
  have hS : hardShape R = .tree :=
    (hardShape_unrelabel R).trans (hardShape_eq_tree_of R.unrelabel hL 0 hT (hne R.unrelabel))
  have hO : ∀ t : Term ((antiHandbagB f).relabel σV σH), t.route = R → onShellInsertion t = false := by
    intro t ht
    rw [onShellInsertion_eq_base, ht, onShellInsertion_unrelabel]
    exact onShellInsertion_antiHandbagB f _ _
  have hO0 : ∀ t : Term (antiHandbagB f), t.route = R0 → onShellInsertion t = false := by
    intro t ht
    rw [onShellInsertion_eq_base, ht]
    exact onShellInsertion_antiHandbagB f _ _
  have hu0 := uvSubsOf_eq_nil_of_target' R0 0 hT hfix (hne R0)
  have hu : uvSubsOf R = [] := uvSubsOf_eq_nil_of_target' R (σH 0)
    (by erw [relabel_vtx, relabel_kind]; exact hT)
    (by erw [relabel_pair]; exact fun h => hfix (σH.injective h)) (hne R.unrelabel)
  rw [evalD_disExpr_of_tree D ct T i x Q μ hR hS hO ε,
    evalD_disExpr_of_tree D ct T i x Q μ hR0 hS0 hO0 ε, hu, hu0, base_with_uvSub_nil,
    base_with_uvSub_nil, ctCoeff_relabel (antiHandbagB f) σV σH (Term.base k R) (Term.base k R0) rfl,
    couplingFactor_relabel]
  refine congrArg₂ (· * ·) rfl (congrArg (limUnder (𝓝[>] (0 : ℝ))) (funext fun η => ?_))
  rw [pinMeasure_of_none _ (pinPlus_dis _ hk), pinMeasure_of_none _ (pinPlus_dis _ hk)]
  refine (integral_congr_ae (ae_of_all _ fun ℓ => termEvalDAt_unrelabel_oneCut k R 2 j0 hj0 hc
    (ha R.unrelabel j0) ((eikCoord_unrelabel R j0).trans (heik R.unrelabel j0)) ℓ η ε fun L =>
      preIntegrandD_bareBorn_relabel f (Or.inr rfl) k hk R ⟨0, L, 0, true⟩ η (4 - 2 * ε))).trans ?_
  exact (integral_termEvalDAt_antiHandbagB_eq f k hk R.unrelabel η ε).trans
    (integral_termEvalDAt_antiHandbagB_eq f k hk R0 η ε).symm

/-- **[R.15a.3.p2.v126a]** The two vertex and half-edge permutations of [R.15a.3.p2.v126]. -/
def swapV : Equiv.Perm (Fin 3) := Equiv.swap 1 2

/-- **[R.15a.3.p2.v126b]** Half-edge permutation `0↔1, 3↔4, 2↔5`. -/
def swapH : Equiv.Perm (Fin 6) := (Equiv.swap 0 1).trans ((Equiv.swap 3 4).trans (Equiv.swap 2 5))

/-- **[R.15a.3.p2.v126c]** The Born handbag with the cut through its target lines `![t, f, t]` is a labelling of the
antiquark handbag. -/
theorem handbag_swapCut_eq (f : Fin nf) :
    (⟨(handbag f).g, ![true, false, true]⟩ : CutGraph nf) = (antiHandbagB f).relabel swapV swapH := by
  have hv : (![0, 0, 1, 1, 2, 2] : Fin 6 → Fin 3) =
      fun e => swapV ((![0, 0, 1, 1, 2, 2] : Fin 6 → Fin 3) (swapH.symm e)) := by decide
  have hp : (![3, 4, 5, 0, 1, 2] : Fin 6 → Fin 6) =
      fun e => swapH ((![3, 4, 5, 0, 1, 2] : Fin 6 → Fin 6) (swapH.symm e)) := by decide
  have hs : (![true, false, true] : Fin 3 → Bool) =
      fun v => (![true, true, false] : Fin 3 → Bool) (swapV.symm v) := by decide
  have hk : (![.target, .current f, .current f] : Fin 3 → VertexKind nf) =
      fun v => (![.target, .current f, .current f] : Fin 3 → VertexKind nf) (swapV.symm v) := by
    funext v; fin_cases v <;> rfl
  have hf : (![.quark f, .antiquark f, .quark f, .antiquark f, .quark f, .antiquark f] : Fin 6 → FieldKind nf) =
      fun e => ((![.quark f, .antiquark f, .quark f, .antiquark f, .quark f, .antiquark f] :
        Fin 6 → FieldKind nf) (swapH.symm e)).dual := by
    funext e; fin_cases e <;> rfl
  simp only [handbag, antiHandbagB, CutGraph.relabel, CutGraph.mk.injEq, FGraph.mk.injEq, heq_eq_eq, true_and]
  exact ⟨⟨hv, hk, hp, hf⟩, hs⟩

/-- **[R.15a.3.p2.v126] The DIS cuts of the Born handbag**: the quark handbag and the swapped cut
[R.15a.3.p2.v126c] (as [R.15a.3.E.h2x3]). -/
theorem cutsOf_handbag (f : Fin nf) :
    cutsOf nf 0 (handbag f).g = {![true, true, false], ![true, false, true]} := by
  ext s
  simp only [cutsOf, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton]
  constructor
  · intro hs
    simp only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hs
    obtain ⟨hD, -⟩ := hs
    have h0 : s 0 = true := hD.target_side 0 rfl
    obtain ⟨f₁, f₂, v, w, hvw, hv, hw, hsv, hsw, -⟩ := hD.currents
    have hs' : s = ![s 0, s 1, s 2] := by funext i; fin_cases i <;> rfl
    rw [hs']
    fin_cases v <;> fin_cases w <;> simp at hv hw hvw hsv hsw <;> simp [h0, hsv, hsw]
  · rintro (rfl | rfl)
    · exact handbag_mem_disGraphs f
    · rw [handbag_swapCut_eq]
      have h : antiHandbagB f ∈ disGraphs nf 0 := BornCheck.antiHandbag_mem_disGraphs f
      simp only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at h ⊢
      exact ⟨h.1.relabel _ _, (_root_.DISFact.CutGraph.gPower_relabel _ _ _).trans h.2⟩

end DISFact.CtGraphs
