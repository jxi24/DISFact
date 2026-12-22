import DISFact.Assembly.UVCatEarsTreeCuts
import DISFact.Assembly.LowOrderChainBridge

/-!
# [R.15a.3.E.h2x5]–[R.15a.3.E.h2x6] The two-flavour cat's-ears tree cuts in the dim-reg pipeline (S9 T2, B67)

On both DIS cuts of `(catEarsFG f g).g` ([R.15a.3.E.h2x3]): no UV subgraph is detected (every line
ends on the target), and the `d = 4` pre-integrand [GE.E26] of a base term is the four-dimensional one
[GE.E13] ([R.15c.1.h265]), i.e. the hypothesis `hb` of the `d = 4` bridge [R.15c.1.h85].
-/

namespace DISFact.CtGraphs

open DISFact.GE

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


end DISFact.CtGraphs
