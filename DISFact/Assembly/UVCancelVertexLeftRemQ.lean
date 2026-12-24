import DISFact.Assembly.UVCancelVertexLeftRem

/-!
# [R.15a.3.p3] The `vertexLeftQ a f` remainder after the in-graph pairing

Route (Q): [R.15a.3.p3.h5zz79] over `vertexLeftQ a f` (both flavours). The pair
`−T_{0,3} b + T_{0}(T_{0,3} b)` cancels ([R.15a.3.p3.h5zz77] `vertexLeftQ_chain_uvSubValueD_T1_uvSubs`,
`Re ε < 1`), leaving `b − T_{0} b`.
-/

namespace DISFact

open Filter Topology CtGraphs

variable {th : QCDTheory}

/-- **[R.15a.3.p3.h5zz79]** `vertexLeftQ a f` has no counterterm vertex. -/
theorem vertexLeftQ_hasCt (a : Bool) (f : Fin th.nf) : GE.hasCt (Γ := vertexLeftQ a f) = false := by
  cases a <;> simp [GE.hasCt, List.finRange_succ, VertexKind.ctOrder]

/-- **[R.15a.3.p3.h5zz78]** `vertexLeft_base_chainHyps` over `vertexLeftQ a f`. -/
theorem vertexLeftQ_base_chainHyps (a : Bool) (f : Fin th.nf) (k : GE.Kin th.nf)
    (R : GE.MomentumRouting (vertexLeftQ a f)) (hpdf : k.pdf = none) :
    (∀ h, (GE.Term.base k R).lsub h = GE.MomSub.id _) ∧
      (∀ v, (GE.Term.base k R).vsub v = GE.MomSub.id _) ∧ (∀ h, (GE.Term.base k R).ins h = 1) ∧
      (GE.Term.base k R).pairProj = [] ∧ (GE.Term.base k R).kin.pdf = none ∧
      (GE.Term.base k R).gnum 4 ≠ .kGluon :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, rfl, hpdf, by simp [GE.Term.base]⟩

/-- **[R.15a.3.p2.v89] The four region terms of `vertexLeftQ a f`:** the UV value [R.15a.d1] of the
remainder is `b − T_{0} b − (T_{0,3} b − T_{0} (T_{0,3} b))`, each with its value [R.15a.d1b]. Replaces
[R.15a.3.p3.h5zz79], where the bracket was `0` in the old variables `(l⁺, l_T)`
([R.15a.3.p2.v88e]); in `(l⁻, l_T)` (B99 (A)) it has to be evaluated. -/
theorem vertexLeftQ_remainderUVValueD_eq_four (D : DimReg) (ct : CounterTerms th.nf)
    (T : TargetSubgraph th.nf) (a : Bool) (f : Fin th.nf) (i : StructFn) (x Q μr : ℝ)
    {R : GE.MomentumRouting (vertexLeftQ a f)} (hR : GE.routing (vertexLeftQ a f) = some R)
    {b t₁ : GE.Term (vertexLeftQ a f)}
    (hb : b = { GE.Term.base (GE.disKin th ct T i x Q μr) R with uvSub := GE.uvSubsOf R })
    (ht₁ : t₁ = addPair (.quark 2 1) (kGluonsExcept {0, 3} ∅ (onShellHard (momProj {0, 3} b))))
    (ε : ℂ) :
    remainderUVValueD D th ct T (vertexLeftQ a f) i x Q μr ε =
      termUVValueD D b ε -
        termUVValueD D (addPair (.quark 0 1) (kGluonsExcept {0} ∅ (onShellHard (momProj {0} b)))) ε -
        (termUVValueD D t₁ ε -
          termUVValueD D (addPair (.quark 0 1) (kGluonsExcept {0} ∅ (onShellHard (momProj {0} t₁))))
            ε) := by
  have e₁ : approxTerm {0, 3} b = Finsupp.single t₁ 1 := by
    rw [ht₁]; exact (vertexLeftQ_approxTerm a f b).2
  have hrem := vertexLeftQ_regionRemainderExpr_eq_terms ct T a f i x Q μr hR hb
  rw [e₁, (vertexLeftQ_approxTerm a f b).1, Finsupp.linearCombination_single, one_smul,
    (vertexLeftQ_approxTerm a f t₁).1] at hrem
  rw [remainderUVValueD, hrem]
  simp only [map_add, map_sub, Finsupp.linearCombination_single, one_smul, Pi.add_apply,
    Pi.sub_apply]
  ring

end DISFact
