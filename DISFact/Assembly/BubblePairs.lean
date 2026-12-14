import DISFact.Assembly.DimRegTermLimit
import DISFact.Graphs.LowOrderBubbleColor

/-!
# Gluon pair projections of the remainder terms ([R.15c.1], B61)

The collinear approximation [RG.11.d8] projects gluon pairs only on gluon attachments, so every
gluon pair projection of a term of the remainder expression [R.15c.1.h21] sits on gluon lines.
This is the hypothesis of [R.15c.1.h82] on the pair projections.
-/

namespace DISFact

open Filter MeasureTheory Set Topology

variable {nf : ℕ}

/-- **[R.15c.1.h83]** Gluon pair projections on gluon half-edges (a property of a term). -/
def PairGluonWF {Γ : CutGraph nf} (u : GE.Term Γ) : Prop :=
  ∀ hL hR, GE.PairProj.gluon hL hR ∈ u.pairProj →
    Γ.g.field hL = .gluon ∧ Γ.g.field hR = .gluon

/-- **[R.15c.1.h83] The approximation keeps gluon pair projections on gluon lines:** the gluon
pair it adds joins two gluon attachments [RG.11.d14]. -/
theorem approxTerm_pairGluonWF {Γ : CutGraph nf} (A : Finset (Fin Γ.g.nV)) (t : GE.Term Γ)
    (ht : PairGluonWF t) : ∀ u ∈ (approxTerm A t).support, PairGluonWF u := by
  classical
  have hg : ∀ s g, g ∈ physGluonAttach Γ A s → Γ.g.field g = .gluon := by
    intro s g hgm
    simp only [physGluonAttach, gluonAttach, Finset.mem_filter] at hgm
    exact hgm.1.2
  have hmem : approxTerm A t ∈ Finsupp.supported ℂ ℂ {u | PairGluonWF u} := by
    unfold approxTerm
    split
    · refine Finsupp.single_mem_supported ℂ _ fun hL hR h => ?_
      rcases mem_addPair_pairProj h with h | h
      · exact absurd h (by simp)
      · exact ht hL hR h
    · split_ifs
      · exact Submodule.sum_mem _ fun gl hgl => Submodule.sum_mem _ fun gr hgr =>
          Finsupp.single_mem_supported ℂ _ fun hL hR h => by
            rcases mem_addPair_pairProj h with h | h
            · simp only [GE.PairProj.gluon.injEq] at h
              obtain ⟨rfl, rfl⟩ := h
              exact ⟨hg _ _ hgl, hg _ _ hgr⟩
            · exact ht hL hR h
      · exact Finsupp.single_mem_supported ℂ _ (by
          simpa [PairGluonWF, kGluonsExcept, momProj, onShellHard] using ht)
    · exact Finsupp.single_mem_supported ℂ _ (by
        simpa [PairGluonWF, kGluonsExcept, momProj, onShellHard] using ht)
  intro u hu
  exact (Finsupp.mem_supported ℂ _).mp hmem hu

/-- **[R.15c.1.h84] Remainder terms keep gluon pair projections on gluon lines** ([R.15c.1.h20]
with [R.15c.1.h83]; the graph term has no pair projection). -/
theorem regionRemainderExpr_pairGluonWF (th : QCDTheory) (ct : CounterTerms th.nf)
    (T : TargetSubgraph th.nf) (Γ : CutGraph th.nf) (i : StructFn) (x Q μr : ℝ)
    {R : GE.MomentumRouting Γ} (hR : GE.routing Γ = some R) :
    ∀ u ∈ (regionRemainderExpr th ct T Γ i x Q μr).support, PairGluonWF u := by
  set S : AddSubgroup (GE.GraphExpr Γ) :=
    (Finsupp.supported ℂ ℂ {u : GE.Term Γ | PairGluonWF u}).toAddSubgroup
  have hT : ∀ R' : Region Γ, ∀ m ∈ S, (approx T Γ R' x Q).toAddMonoidHom m ∈ S := by
    intro R' m hm
    have hm' : m ∈ Finsupp.supported ℂ ℂ {u : GE.Term Γ | PairGluonWF u} := hm
    change approx T Γ R' x Q m ∈ Finsupp.supported ℂ ℂ _
    rw [approx, Finsupp.linearCombination_apply]
    refine Submodule.sum_mem _ fun u hu => Submodule.smul_mem _ _ ?_
    have huP : PairGluonWF u := (Finsupp.mem_supported ℂ m).mp hm' hu
    exact (Finsupp.mem_supported ℂ _).2 fun v hv => approxTerm_pairGluonWF R'.A u huP v hv
  have hΓ : GE.disExpr th ct T Γ i x Q μr ∈ S := by
    change _ ∈ Finsupp.supported ℂ ℂ _
    rw [GE.disExpr, hR]
    exact Finsupp.single_mem_supported ℂ _ (by simp [PairGluonWF, GE.Term.base])
  have hmem : regionRemainderExpr th ct T Γ i x Q μr ∈
      Finsupp.supported ℂ ℂ {u : GE.Term Γ | PairGluonWF u} :=
    Subtraction.remainder_mem S _ hT hΓ
  exact fun u hu => (Finsupp.mem_supported ℂ _).mp hmem hu

end DISFact
