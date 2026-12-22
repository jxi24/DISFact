import DISFact.Assembly.UVCancelVertexLeftRem
import DISFact.Assembly.UVCancelVertexLeftChainPtQ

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

set_option linter.constructorNameAsVariable false in
/-- **[R.15a.3.p3.h5zz79]** `vertexLeft_remainderUVValueD_eq` over `vertexLeftQ a f`: for `Re ε < 1`
the UV-subtraction value of the remainder is the value of `b` minus that of the term of `T_{0} b`. -/
theorem vertexLeftQ_remainderUVValueD_eq (D : DimReg) (ct : CounterTerms th.nf)
    (T : TargetSubgraph th.nf) (a : Bool) (f : Fin th.nf) (i : StructFn) (x Q μr : ℝ)
    {R : GE.MomentumRouting (vertexLeftQ a f)} (hR : GE.routing (vertexLeftQ a f) = some R)
    {b : GE.Term (vertexLeftQ a f)}
    (hb : b = { GE.Term.base (GE.disKin th ct T i x Q μr) R with uvSub := GE.uvSubsOf R })
    (ε : ℂ) (hε : ε.re < 1) :
    remainderUVValueD D th ct T (vertexLeftQ a f) i x Q μr ε =
      termUVValueD D b ε -
        termUVValueD D (addPair (.quark 0 1) (kGluonsExcept {0} ∅ (onShellHard (momProj {0} b))))
          ε := by
  set t₁ := addPair (.quark 2 1) (kGluonsExcept {0, 3} ∅ (onShellHard (momProj {0, 3} b)))
    with ht₁
  set t₂ := addPair (.quark 0 1) (kGluonsExcept {0} ∅ (onShellHard (momProj {0} t₁))) with ht₂
  have e₁ : approxTerm {0, 3} b = Finsupp.single t₁ 1 := (vertexLeftQ_approxTerm a f b).2
  have e₀ := (vertexLeftQ_approxTerm a f b).1
  have e₂ : approxTerm {0} t₁ = Finsupp.single t₂ 1 := (vertexLeftQ_approxTerm a f t₁).1
  have ht₁u : t₁.uvSub = b.uvSub := by rw [ht₁]; rfl
  have ht₁r : t₁.route = b.route := by rw [ht₁]; rfl
  have hk₁ : t₁.kin = b.kin := by rw [ht₁]; rfl
  have hpc₁' : t₁.pdfCt = b.pdfCt := by rw [ht₁]; rfl
  clear_value t₁ t₂
  have h₁ : t₁ ∈ (approxTerm {0, 3} b).support := by
    rw [e₁, Finsupp.support_single _ one_ne_zero, Finset.mem_singleton]
  have h₂ : t₂ ∈ (approxTerm {0} t₁).support := by
    rw [e₂, Finsupp.support_single _ one_ne_zero, Finset.mem_singleton]
  have hRb : GE.routing (CtGraphs.vertexLeftQ a f) = some b.route := by rw [hR, hb]; rfl
  have hos₁ := vertexLeftQ_onShellInsertion_false a f t₁ (by rw [ht₁r]; exact hRb)
  obtain ⟨hl, hvb, hinsb, hpp, hpdf, hgn⟩ :=
    vertexLeftQ_base_chainHyps a f (GE.disKin th ct T i x Q μr) R rfl
  have hl' : ∀ h, b.lsub h = GE.MomSub.id _ := by subst hb; exact hl
  have hvb' : ∀ v, b.vsub v = GE.MomSub.id _ := by subst hb; exact hvb
  have hinsb' : ∀ h, b.ins h = 1 := by subst hb; exact hinsb
  have hresb' : ∀ e, b.res e = none := fun _ => by subst hb; rfl
  have hpp' : b.pairProj = [] := by subst hb; exact hpp
  have hpdf' : b.kin.pdf = none := by subst hb; exact hpdf
  have hgn' : b.gnum 4 ≠ .kGluon := by subst hb; exact hgn
  -- the pair `t₁`, `t₂` has the same value [R.15a.d1b]
  have hpair : termUVValueD D t₁ ε = termUVValueD D t₂ ε := by
    have hterm := vertexLeftQ_chain_term a f hpp' h₁ h₂
    obtain ⟨-, -, -, hk, hr, -, -, hu⟩ := vertexLeftQ_chain_fields a f hpp' h₁ h₂
    have hpc : t₂.pdfCt = t₁.pdfCt := by rw [hterm]
    have hos : GE.onShellInsertion t₂ = GE.onShellInsertion t₁ := by
      unfold GE.onShellInsertion; rw [hr]
    have hct : GE.ctCoeff t₂ ε = GE.ctCoeff t₁ ε := by unfold GE.ctCoeff; rw [hk]
    have hsub : ∀ e ∈ t₁.uvSub, uvSubValueD D t₁ e.loop ε = uvSubValueD D t₂ e.loop ε := by
      intro e he
      rw [ht₁u, hb] at he
      exact vertexLeftQ_chain_uvSubValueD_T1_uvSubs D a f hRb hl' hvb' hinsb' hresb' hpp' hpdf' hgn'
        h₁ h₁ h₂ (by rw [hb]; exact he) ε hε
    have hpc₁ : t₁.pdfCt = none := by rw [hpc₁', hb]; rfl
    have hct₀ := vertexLeftQ_hasCt a f
    simp only [termUVValueD, hpc, hpc₁, hk, hk₁, hpdf', hct₀, hos, hos₁, hct, hu, Option.isSome_none,
      Bool.or_false, Bool.false_eq_true, ite_false]
    rw [List.map_congr_left hsub]
  have hrem := vertexLeftQ_regionRemainderExpr_eq_terms ct T a f i x Q μr hR hb
  rw [e₁, e₀, Finsupp.linearCombination_single, one_smul, e₂] at hrem
  rw [remainderUVValueD, hrem]
  simp only [map_add, map_sub, Finsupp.linearCombination_single, one_smul, Pi.add_apply,
    Pi.sub_apply]
  rw [hpair]
  ring

/-- **[R.15a.3.p3.h5zz79]** `vertexLeft_remainderUVValueD_eventuallyEq` over `vertexLeftQ a f`: the
pairing on a punctured neighbourhood of `0`. -/
theorem vertexLeftQ_remainderUVValueD_eventuallyEq (D : DimReg) (ct : CounterTerms th.nf)
    (T : TargetSubgraph th.nf) (a : Bool) (f : Fin th.nf) (i : StructFn) (x Q μr : ℝ)
    {R : GE.MomentumRouting (vertexLeftQ a f)} (hR : GE.routing (vertexLeftQ a f) = some R)
    {b : GE.Term (vertexLeftQ a f)}
    (hb : b = { GE.Term.base (GE.disKin th ct T i x Q μr) R with uvSub := GE.uvSubsOf R }) :
    ∀ᶠ ε in 𝓝[≠] (0 : ℂ), remainderUVValueD D th ct T (vertexLeftQ a f) i x Q μr ε =
      termUVValueD D b ε -
        termUVValueD D (addPair (.quark 0 1) (kGluonsExcept {0} ∅ (onShellHard (momProj {0} b))))
          ε := by
  have hre : ∀ᶠ ε in 𝓝 (0 : ℂ), ε.re < 1 :=
    (isOpen_lt Complex.continuous_re continuous_const).mem_nhds (by simp)
  exact (eventually_nhdsWithin_of_eventually_nhds hre).mono fun ε hε =>
    vertexLeftQ_remainderUVValueD_eq D ct T a f i x Q μr hR hb ε hε

end DISFact
