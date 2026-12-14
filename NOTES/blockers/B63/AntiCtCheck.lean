import DISFact.Assembly.CtGraphs
import DISFact.Graphs.BornCheck
namespace DISFact
open _root_.DISFact.GE
variable {nf : ℕ}

abbrev antiCtCurrentLeft (f : Fin nf) : CutGraph nf :=
  ⟨{ (CtGraphs.ctCurrentLeft f).g with field := fun h => ((CtGraphs.ctCurrentLeft f).g.field h).dual },
    (CtGraphs.ctCurrentLeft f).side⟩

example (f : Fin nf) : antiCtCurrentLeft f ∈ disGraphs nf 2 := by
  simp only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  have h := (by simpa only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] using
    CtGraphs.ctCurrentLeft_mem_disGraphs f : (CtGraphs.ctCurrentLeft f).IsDIS ∧ _)
  refine ⟨{ h.1 with wf := ?_, cut_ok := ?_ }, h.2⟩
  · exact {
      no_external := by intro i; fin_cases i <;> simp
      dual := by intro i; fin_cases i <;> rfl
      no_target_selfloop := h.1.wf.no_target_selfloop
      signature := by
        intro v sig hsig
        fin_cases v <;> cases hsig
        all_goals
          apply Or.inl
          change ({.antiquark f, .quark f} : Multiset (FieldKind nf)) = _
          exact Multiset.cons_swap _ _ _
      ct_pos := h.1.wf.ct_pos
      connected := h.1.wf.connected }
  · intro i _
    fin_cases i <;> trivial

example (f : Fin nf) : hasCt (Γ := antiCtCurrentLeft f) = true := by
  simp [hasCt, List.finRange_succ, VertexKind.ctOrder]

example (f : Fin nf) (k : Kin nf) (hk : k.pdf = none) (S : MomentumRouting (antiCtCurrentLeft f)) :
    openChain (Term.base k S) = some [1, 5, 3] := by
  simp (config := {decide := true}) [openChain, Term.base, hList, walkQuark, nextQuark, findField,
    List.finRange_succ, List.find?, List.filter, hk, cutReps, Canon.isCut, FieldKind.dual]

def PAnti (f : Fin nf) (Γ : CutGraph nf) : Prop :=
  ∀ h : Fin Γ.g.nH, (Γ.g.kind (Γ.g.vtx h)).ctOrder.isSome = true →
    Γ.g.kind (Γ.g.vtx (Γ.g.pair h)) = .target → Γ.side (Γ.g.vtx h) = true →
    Γ.g.field h = .antiquark f

example (f : Fin nf) (Γ : CutGraph nf) (hΓ : Γ ∈ CtGraphs.labellings (CtGraphs.ctCurrentLeft f) ∨
    Γ ∈ CtGraphs.labellings (CtGraphs.ctCurrentRight f) ∨
    Γ ∈ CtGraphs.labellings (CtGraphs.ctQuarkLeft f) ∨
    Γ ∈ CtGraphs.labellings (CtGraphs.ctQuarkRight f)) : Γ ≠ antiCtCurrentLeft f := by
  have hA : ¬ PAnti f (antiCtCurrentLeft f) := fun hP => by
    have := hP (3 : Fin 6) (by simp [VertexKind.ctOrder]) (by simp) (by simp)
    simp [FieldKind.dual] at this
  simp only [CtGraphs.labellings, Finset.mem_image, Finset.mem_univ, true_and] at hΓ
  rcases hΓ with ⟨⟨σV, σH⟩, rfl⟩ | ⟨⟨σV, σH⟩, rfl⟩ | ⟨⟨σV, σH⟩, rfl⟩ | ⟨⟨σV, σH⟩, rfl⟩
  · intro h; apply hA; rw [← h]
    intro e he ht hs
    simp only [CutGraph.relabel, Equiv.symm_apply_apply] at he ht hs ⊢
    generalize σH.symm e = e' at he ht hs ⊢
    fin_cases e' <;> simp_all [VertexKind.ctOrder]
  · intro h; apply hA; rw [← h]
    intro e he ht hs
    simp only [CutGraph.relabel, Equiv.symm_apply_apply] at he ht hs ⊢
    generalize σH.symm e = e' at he ht hs ⊢
    fin_cases e' <;> simp_all [VertexKind.ctOrder]
  · intro h; have := congrArg (fun Γ : CutGraph nf => Γ.g.nV) h; simp [CutGraph.relabel] at this
  · intro h; have := congrArg (fun Γ : CutGraph nf => Γ.g.nV) h; simp [CutGraph.relabel] at this
end DISFact
