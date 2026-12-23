import DISFact.Assembly.UVCatEarsTreeCuts
import DISFact.Assembly.LowOrderChainBridge
import DISFact.Assembly.DimRegTreeLimit
import DISFact.Assembly.UVCatEarsTreeVariables

/-!
# [R.15a.3.E.h2x5]–[R.15a.3.E.h2x6] The two-flavour cat's-ears tree cuts in the dim-reg pipeline (S9 T2, B67)

On both DIS cuts of `(catEarsFG f g).g` ([R.15a.3.E.h2x3]): no UV subgraph is detected (every line
ends on the target), and the `d = 4` pre-integrand [GE.E26] of a base term is the four-dimensional one
[GE.E13] ([R.15c.1.h265]), i.e. the hypothesis `hb` of the `d = 4` bridge [R.15c.1.h85].
-/

namespace DISFact.CtGraphs

open DISFact.GE Filter Topology

variable {nf : ℕ}

/-- **[R.15a.3.E.h2x5] No UV subgraph in the two-flavour cat's ears:** for every cut and routing,
[GE.19a] detects nothing (every line has an end on the target). -/
theorem uvSubsOf_catEarsFG (f g : Fin nf) (s : Fin 3 → Bool)
    (R : MomentumRouting (⟨(catEarsFG f g).g, s⟩ : CutGraph nf)) : uvSubsOf R = [] := by
  have hat : ∀ h : Fin (⟨(catEarsFG f g).g, s⟩ : CutGraph nf).g.nH,
      ((catEarsFG f g).g.kind ((catEarsFG f g).g.vtx h) == .target ||
        (catEarsFG f g).g.kind ((catEarsFG f g).g.vtx ((catEarsFG f g).g.pair h)) == .target) =
          true := by
    intro h; fin_cases h <;> rfl
  unfold uvSubsOf
  rw [List.filterMap_eq_nil_iff]
  intro u _
  dsimp only
  generalize List.filter _ (List.finRange _) = L
  cases L with
  | nil => simp
  | cons a L => simp [hat a]

/-- **[R.15a.3.E.h2x6] `hb` for the two-flavour cat's-ears tree cuts** ([R.15c.1.h265]): on both DIS
cuts the `d = 4` pre-integrand of a base term (no PDF) is the four-dimensional pre-integrand. -/
theorem preIntegrandD_four_catEarsFG (f g : Fin nf) (s : Fin 3 → Bool)
    (hs : s = ![true, true, false] ∨ s = ![true, false, true]) (k : Kin nf) (hk : k.pdf = none)
    (R : MomentumRouting (⟨(catEarsFG f g).g, s⟩ : CutGraph nf))
    (L : FullLoop (⟨(catEarsFG f g).g, s⟩ : CutGraph nf)) (η : ℝ) :
    preIntegrandD (Term.base k R) ⟨0, L, 0, true⟩ η 4 = preIntegrand (Term.base k R) L η := by
  have hmem : (⟨(catEarsFG f g).g, s⟩ : CutGraph nf) ∈ disGraphs nf 0 := by
    rcases hs with rfl | rfl
    · exact catEarsFG_mem_disGraphs f g
    · exact catEarsFG_cut_swap_mem_disGraphs f g
  simp only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hmem
  have e1 : ∀ f' : Fin nf, (FieldKind.antiquark f' == (FieldKind.gluon : FieldKind nf)) = false :=
    fun _ => rfl
  have e2 : ∀ f' : Fin nf, (FieldKind.quark f' == (FieldKind.gluon : FieldKind nf)) = false :=
    fun _ => rfl
  have e4 : ∀ f', (VertexKind.current f' == (VertexKind.target : VertexKind nf)) = false :=
    fun _ => rfl
  obtain ⟨hss, hoc⟩ : ∃ hss, openChains (Term.base k R) = some hss := by
    refine Option.isSome_iff_exists.mp ?_
    rcases hs with rfl | rfl <;>
    simp (config := {decide := true}) [openChains, Term.base, hList, walkQuark, nextQuark,
      findField, innerGluonReps, gluonReps, List.finRange_succ, List.filter, hk, e1, e2, e4]
  refine preIntegrandD_four_eq_of_openChains hmem.1 
    (by simp [FGraph.gPower, Fin.sum_univ_three, VertexKind.gPower]) ?_ _ hk rfl hoc L η
  rintro ⟨a, b, hab, hv, hph, hp, hnt⟩
  fin_cases a <;> fin_cases b <;> simp_all

/-- **[R.15a.3.E.h2x7g] The tree cuts at `ε = 0` in the variables `(ℓ⁺, ℓ_T)`:** [GE.E29] at `ε = 0`
without hard factor is [GE.E15p] ([R.15a.3.E.h2x6], [R.15c.1.h85]). -/
theorem termEvalDAt_catEarsFG_eq_termEvalPlusAt (f g : Fin nf) (s : Fin 3 → Bool)
    (hs : s = ![true, true, false] ∨ s = ![true, false, true]) (k : Kin nf) (hk : k.pdf = none)
    (R : MomentumRouting (⟨(catEarsFG f g).g, s⟩ : CutGraph nf))
    (ℓ : LoopMomenta (⟨(catEarsFG f g).g, s⟩ : CutGraph nf)) (η : ℝ) :
    termEvalDAt (Term.base k R) false 0 0 ℓ η 0 = termEvalPlusAt (Term.base k R) ℓ η :=
  termEvalDAt_zero_eq_termEvalPlusAt _
    (fun L η => preIntegrandD_four_catEarsFG f g s hs k hk R L η) ℓ η

/-- **[R.15a.3.E.h2x7] The tree cut integrand:** on both DIS cuts of the two-flavour cat's ears with
routing `R`, the integrand [G.35] at `ℓ = (ℓ⁻, ℓ_T)` is the `η → 0⁺` limit of [GE.E15]
([R.15a.3.E.h2x5]; no counterterm vertex, no on-shell insertion since every line ends on the target).
Old → new (B99 (A), 4-d side): right side [GE.E29] at `ε = 0`, which is now [GE.E15p]
([R.15a.3.E.h2x7g]) → [GE.E15]; the integrals of the two agree by [R.15a.3.E.h2x7e]. -/
theorem disIntegrand_catEarsFG_eq (th : QCDTheory) (ct : CounterTerms th.nf)
    (T : TargetSubgraph th.nf) (f g : Fin th.nf) (s : Fin 3 → Bool)
    (hs : s = ![true, true, false] ∨ s = ![true, false, true]) (i : StructFn) (x Q μr : ℝ)
    (R : MomentumRouting (⟨(catEarsFG f g).g, s⟩ : CutGraph th.nf))
    (hR : routing (⟨(catEarsFG f g).g, s⟩ : CutGraph th.nf) = some R)
    (ℓ : LoopMomenta (⟨(catEarsFG f g).g, s⟩ : CutGraph th.nf)) :
    disIntegrand th ct T ⟨(catEarsFG f g).g, s⟩ i x Q μr ℓ =
      limUnder (𝓝[>] (0 : ℝ)) (fun η : ℝ =>
        termEvalAt (Term.base (disKin th ct T i x Q μr) R) ℓ η) := by
  have hct : hasCt (Γ := (⟨(catEarsFG f g).g, s⟩ : CutGraph th.nf)) = false := by
    rw [hasCt, List.any_eq_false]; intro v _; fin_cases v <;> simp [VertexKind.ctOrder]
  have hos : onShellInsertion (Term.base (disKin th ct T i x Q μr) R) = false := by
    rw [onShellInsertion, List.any_eq_false]; intro h _; fin_cases h <;> simp
  have hpdf : (disKin th ct T i x Q μr).pdf = none := rfl
  simp only [disIntegrand, disExpr, hR, eval_single, one_smul, uvSubsOf_catEarsFG]
  change termEval (Term.base (disKin th ct T i x Q μr) R) ℓ = _
  simp only [termEval, Term.base, hpdf, hct, Option.isSome_none, Bool.false_or, Bool.or_false,
    List.map_nil, List.sum_nil, sub_zero]
  exact ite_eq_right fun hh => absurd (hos.symm.trans hh) Bool.false_ne_true

/-- **[R.15a.3.E.h2x8a] Tree cut 1** of the two-flavour cat's ears ([R.15a.3.E.h2x3]): left vertices
`0, 1` on the left of the cut. -/
abbrev catEarsFGCut1 (f g : Fin nf) : CutGraph nf := ⟨(catEarsFG f g).g, ![true, true, false]⟩

end DISFact.CtGraphs
