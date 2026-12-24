import DISFact.Assembly.DimRegTermLimit

/-!
# [R.15a.3.p3] Terms of the region remainder (B62, step 6 of the assembly)

Every term in the support of the region remainder [RG.15.d1] of a DIS cut graph is reached from the
term of [GE.19] (`Term.base` with the UV subtraction list set) by a chain of approximator steps
[RG.11.1]: the form in which the nested-term hypotheses `t₀ ∈ approxTerm A₀ b`, `t₁ ∈ approxTerm A₁ b`,
`t₂ ∈ approxTerm A₁ t₀` of [R.15a.3.p3.h5k] are read off for the remainder's terms.
-/

namespace DISFact

variable {nf : ℕ}

/-- **[R.15a.3.p3.h5zz27] Terms reachable by approximator steps** from a term `b`: `b` itself, and
every term in the support of `approxTerm A t` [RG.11.1] for a reachable `t` and any vertex set `A`. -/
inductive GE.ApproxReach {Γ : CutGraph nf} (b : GE.Term Γ) : GE.Term Γ → Prop
  /-- **[R.15a.3.p3.h5zz27]** `b` is reachable. -/
  | base : GE.ApproxReach b b
  /-- **[R.15a.3.p3.h5zz27]** One approximator step. -/
  | step {t t' : GE.Term Γ} (A : Finset (Fin Γ.g.nV)) : GE.ApproxReach b t →
      t' ∈ (approxTerm A t).support → GE.ApproxReach b t'

/-- **[R.15a.3.p3.h5zz27] The terms of the region remainder** [RG.15.d1]: every term in its support
is reached by approximator steps (via `Subtraction.remainder_mem`) from the term
`{Term.base (disKin …) R with uvSub := uvSubsOf R}` of [GE.19], `R` the routing of the graph. -/
theorem regionRemainderExpr_support_reach (th : QCDTheory) (ct : CounterTerms th.nf)
    (T : TargetSubgraph th.nf) (Γ : CutGraph th.nf) (i : StructFn) (x Q μr : ℝ) {t : GE.Term Γ}
    (ht : t ∈ (regionRemainderExpr th ct T Γ i x Q μr).support) :
    ∃ R, GE.routing Γ = some R ∧
      GE.ApproxReach { GE.Term.base (GE.disKin th ct T i x Q μr) R with uvSub := GE.uvSubsOf R } t := by
  classical
  let S : Set (GE.Term Γ) := {t | ∃ R, GE.routing Γ = some R ∧
      GE.ApproxReach { GE.Term.base (GE.disKin th ct T i x Q μr) R with uvSub := GE.uvSubsOf R } t}
  let N := (Finsupp.supported ℂ ℂ S).toAddSubgroup
  have hT : ∀ (R' : Region Γ), ∀ e ∈ N, (approx T Γ R' x Q).toAddMonoidHom e ∈ N := by
    intro R' e he
    rw [Submodule.mem_toAddSubgroup, Finsupp.mem_supported] at he
    rw [Submodule.mem_toAddSubgroup]
    change approx T Γ R' x Q e ∈ _
    rw [approx, Finsupp.linearCombination_apply, Finsupp.sum]
    refine Submodule.sum_mem _ fun s hs => Submodule.smul_mem _ _ ?_
    rw [Finsupp.mem_supported]
    intro t' ht'
    obtain ⟨R, hR, hreach⟩ := he hs
    exact ⟨R, hR, GE.ApproxReach.step R'.A hreach ht'⟩
  have hΓ : GE.disExpr th ct T Γ i x Q μr ∈ N := by
    rw [Submodule.mem_toAddSubgroup]
    unfold GE.disExpr
    split
    · rename_i R hR
      exact Finsupp.single_mem_supported ℂ 1 ⟨R, hR, GE.ApproxReach.base⟩
    · exact Submodule.zero_mem _
  have hm := Subtraction.remainder_mem N _ hT hΓ
  rw [Submodule.mem_toAddSubgroup, Finsupp.mem_supported] at hm
  exact hm ht

end DISFact
