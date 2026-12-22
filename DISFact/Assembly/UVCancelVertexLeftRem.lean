import DISFact.Assembly.UVCancelVertexLeftChainPt
import DISFact.Assembly.UVCancelNonCt

/-!
# [R.15a.3.p3] The `vertexLeft` remainder after the in-graph pairing

The UV-subtraction value [R.15a.d1] of the `vertexLeft` remainder
`b − T_{0,3} b − T_{0} b + T_{0}(T_{0,3} b)` ([R.15a.3.p3.h5zz59]) loses the pair
`−T_{0,3} b + T_{0}(T_{0,3} b)` ([R.15a.3.p3.h5zz77], `Re ε < 1`, lead decision (A) 2026-12-22):
what remains is `b − T_{0} b`, the part that cancels against the partner graphs (B62, B65 pairing).
The `p3` limit `ε → 0` only needs this on a punctured neighbourhood of `0`.
-/

namespace DISFact

open Filter Topology CtGraphs

variable {th : QCDTheory}

/-- **[R.15a.3.p3.h5zz79]** `vertexLeft` has no counterterm vertex. -/
theorem vertexLeft_hasCt (f : Fin th.nf) : GE.hasCt (Γ := vertexLeft f) = false := by
  simp [GE.hasCt, List.finRange_succ, VertexKind.ctOrder]

/-- **[R.15a.3.p3.h5zz79]** The term of `T_{0,3} t` keeps the kinematics of `t`. -/
theorem vertexLeft_T1_kin (f : Fin th.nf) (t : GE.Term (vertexLeft f)) :
    (addPair (.quark 2 1) (kGluonsExcept {0, 3} ∅ (onShellHard (momProj {0, 3} t)))).kin = t.kin :=
  rfl

/-- **[R.15a.3.p3.h5zz79]** The term of `T_{0,3} t` keeps the PDF counterterm datum of `t`. -/
theorem vertexLeft_T1_pdfCt (f : Fin th.nf) (t : GE.Term (vertexLeft f)) :
    (addPair (.quark 2 1) (kGluonsExcept {0, 3} ∅ (onShellHard (momProj {0, 3} t)))).pdfCt =
      t.pdfCt :=
  rfl

set_option linter.constructorNameAsVariable false in
/-- **[R.15a.3.p3.h5zz79] The `vertexLeft` remainder value after the in-graph pairing:** with `b` the
term of [GE.19] (`routing = some R`) and `s` the term of `T_{0} b`, for `Re ε < 1` the
UV-subtraction value [R.15a.d1] of the remainder of `vertexLeft` is the value [R.15a.d1b] of `b`
minus that of `s`: the terms `−T_{0,3} b` and `+T_{0}(T_{0,3} b)` cancel ([R.15a.3.p3.h5zz77]). -/
theorem vertexLeft_remainderUVValueD_eq (D : DimReg) (ct : CounterTerms th.nf)
    (T : TargetSubgraph th.nf) (f : Fin th.nf) (i : StructFn) (x Q μr : ℝ)
    {R : GE.MomentumRouting (vertexLeft f)} (hR : GE.routing (vertexLeft f) = some R)
    {b : GE.Term (vertexLeft f)}
    (hb : b = { GE.Term.base (GE.disKin th ct T i x Q μr) R with uvSub := GE.uvSubsOf R })
    (ε : ℂ) (hε : ε.re < 1) :
    remainderUVValueD D th ct T (vertexLeft f) i x Q μr ε =
      termUVValueD D b ε -
        termUVValueD D (addPair (.quark 0 1) (kGluonsExcept {0} ∅ (onShellHard (momProj {0} b))))
          ε := by
  set t₁ := addPair (.quark 2 1) (kGluonsExcept {0, 3} ∅ (onShellHard (momProj {0, 3} b)))
    with ht₁
  set t₂ := addPair (.quark 0 1) (kGluonsExcept {0} ∅ (onShellHard (momProj {0} t₁))) with ht₂
  have e₁ : approxTerm {0, 3} b = Finsupp.single t₁ 1 := (vertexLeft_approxTerm f b).2
  have e₀ := (vertexLeft_approxTerm f b).1
  have e₂ : approxTerm {0} t₁ = Finsupp.single t₂ 1 := (vertexLeft_approxTerm f t₁).1
  have ht₁u : t₁.uvSub = b.uvSub := by rw [ht₁]; rfl
  clear_value t₁ t₂
  have h₁ : t₁ ∈ (approxTerm {0, 3} b).support := by
    rw [e₁, Finsupp.support_single _ one_ne_zero, Finset.mem_singleton]
  have h₂ : t₂ ∈ (approxTerm {0} t₁).support := by
    rw [e₂, Finsupp.support_single _ one_ne_zero, Finset.mem_singleton]
  have hRb : GE.routing (CtGraphs.vertexLeft f) = some b.route := by rw [hR, hb]; rfl
  obtain ⟨hl, hvb, hinsb, hpp, hpdf, hgn⟩ :=
    vertexLeft_base_chainHyps f (GE.disKin th ct T i x Q μr) R rfl
  have hl' : ∀ h, b.lsub h = GE.MomSub.id _ := by subst hb; exact hl
  have hvb' : ∀ v, b.vsub v = GE.MomSub.id _ := by subst hb; exact hvb
  have hinsb' : ∀ h, b.ins h = 1 := by subst hb; exact hinsb
  have hresb' : ∀ e, b.res e = none := fun _ => by subst hb; rfl
  have hpp' : b.pairProj = [] := by subst hb; exact hpp
  have hpdf' : b.kin.pdf = none := by subst hb; exact hpdf
  have hgn' : b.gnum 4 ≠ .kGluon := by subst hb; exact hgn
  -- the pair `t₁`, `t₂` has the same value [R.15a.d1b]
  have hpair : termUVValueD D t₁ ε = termUVValueD D t₂ ε := by
    have hterm := vertexLeft_chain_term f hpp' h₁ h₂
    obtain ⟨-, -, -, hk, hr, -, -, hu⟩ := vertexLeft_chain_fields f hpp' h₁ h₂
    have hpc : t₂.pdfCt = t₁.pdfCt := by rw [hterm]
    have hos : GE.onShellInsertion t₂ = GE.onShellInsertion t₁ := by
      unfold GE.onShellInsertion; rw [hr]
    have hct : GE.ctCoeff t₂ ε = GE.ctCoeff t₁ ε := by unfold GE.ctCoeff; rw [hk]
    have hsub : ∀ e ∈ t₁.uvSub, uvSubValueD D t₁ e.loop ε = uvSubValueD D t₂ e.loop ε := by
      intro e he
      rw [ht₁u, hb] at he
      exact vertexLeft_chain_uvSubValueD_T1_uvSubs D f hRb hl' hvb' hinsb' hresb' hpp' hpdf' hgn'
        h₁ h₁ h₂ (by rw [hb]; exact he) ε hε
    have hk₁ : t₁.kin = b.kin := by rw [ht₁]; exact vertexLeft_T1_kin f b
    have hpc₁ : t₁.pdfCt = none := by rw [ht₁, vertexLeft_T1_pdfCt f b, hb]; rfl
    have hct₀ := vertexLeft_hasCt f
    simp only [termUVValueD, hpc, hpc₁, hk, hk₁, hpdf', hct₀, hos, hct, hu, Option.isSome_none,
      Bool.or_false, Bool.false_eq_true, ite_false]
    rw [List.map_congr_left hsub]
  have hrem := vertexLeft_regionRemainderExpr_eq_terms ct T f i x Q μr hR hb
  rw [e₁, e₀, Finsupp.linearCombination_single, one_smul, e₂] at hrem
  rw [remainderUVValueD, hrem]
  simp only [map_add, map_sub, Finsupp.linearCombination_single, one_smul, Pi.add_apply,
    Pi.sub_apply]
  rw [hpair]
  ring

/-- **[R.15a.3.p3.h5zz79]** The pairing of [R.15a.3.p3.h5zz79] on a punctured neighbourhood of `0`
(`{Re ε < 1}` is open and contains `0`), the form used in the `ε → 0` limit of [R.15a.3.p3]. -/
theorem vertexLeft_remainderUVValueD_eventuallyEq (D : DimReg) (ct : CounterTerms th.nf)
    (T : TargetSubgraph th.nf) (f : Fin th.nf) (i : StructFn) (x Q μr : ℝ)
    {R : GE.MomentumRouting (vertexLeft f)} (hR : GE.routing (vertexLeft f) = some R)
    {b : GE.Term (vertexLeft f)}
    (hb : b = { GE.Term.base (GE.disKin th ct T i x Q μr) R with uvSub := GE.uvSubsOf R }) :
    ∀ᶠ ε in 𝓝[≠] (0 : ℂ), remainderUVValueD D th ct T (vertexLeft f) i x Q μr ε =
      termUVValueD D b ε -
        termUVValueD D (addPair (.quark 0 1) (kGluonsExcept {0} ∅ (onShellHard (momProj {0} b))))
          ε := by
  have hre : ∀ᶠ ε in 𝓝 (0 : ℂ), ε.re < 1 :=
    (isOpen_lt Complex.continuous_re continuous_const).mem_nhds (by simp)
  exact (eventually_nhdsWithin_of_eventually_nhds hre).mono fun ε hε =>
    vertexLeft_remainderUVValueD_eq D ct T f i x Q μr hR hb ε hε

end DISFact
