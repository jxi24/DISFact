import DISFact.Assembly.DimRegOneGraph
import DISFact.Graphs.CounterTermValues
import DISFact.Assembly.RemainderPieces

/-!
# [R.15c.1] helpers: the `ε → 0` limit term by term

[R.15c.1.h12] reduces [R.15c.1] to the `ε → 0` limit of the `d`-extended remainders [R.15a.d2],
summed over the cuts of a forward graph. Here that limit is reduced further, to one statement per
term of the remainder expressions (`NOTES/blockers/B61.md`, "Term by term"):

* [R.15c.1.h14] the double limit `η → 0⁺` (inside the dim-reg value) then `ε → 0`, by dominated
  convergence twice, for an abstract family `g ℓ η ε`;
* [R.15c.1.h15] the summed limit from per-term integrability and per-term limits. Per-term
  integrability is what the `d`-side needs anyway (its values are Bochner integrals term by term),
  so the integrability of the summed remainder (H5 `integrable`, the hypothesis `hrem` of
  [R.15c.1]) is not used;
* [R.15c.1.h16]–[R.15c.1.h18] the value of a tree term without UV subtractions on both sides, and
  its limit from the hypotheses of [R.15c.1.h14] on `termEvalDAt` with `termEvalAt`;
* [R.15c.1.h20]–[R.15c.1.h22] every term of a remainder expression keeps the routing, kinematic
  data, UV subtractions and PDF-counterterm data of the graph term, so [R.15c.1.h18] applies to all
  of them for a tree graph without UV subgraphs and counterterm vertices.
-/

namespace DISFact

open Filter MeasureTheory Set Topology

variable {th : QCDTheory}

/-- **[R.15c.1.h14] Double limit under the integral.** Let `g ℓ η ε` be dominated by one integrable
`B`, uniformly for small `η > 0` and small `ε ≠ 0`, with pointwise limits `G ℓ ε` as `η → 0⁺` and
`g0 ℓ` of those as `ε → 0`. Then `g0` is integrable and `ε ↦ lim_{η → 0⁺} ∫ g · η ε` tends to
`∫ g0` as `ε → 0`. -/
theorem tendsto_limUnder_integral_of_dominated {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {g : X → ℝ → ℂ → ℂ} {G : X → ℂ → ℂ} {g0 : X → ℂ} {B : X → ℝ} (hB : Integrable B μ)
    (hmeas : ∀ᶠ ε in 𝓝[≠] (0 : ℂ), ∀ᶠ η in 𝓝[>] (0 : ℝ),
      AEStronglyMeasurable (fun ℓ => g ℓ η ε) μ)
    (hbound : ∀ᶠ ε in 𝓝[≠] (0 : ℂ), ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ ℓ, ‖g ℓ η ε‖ ≤ B ℓ)
    (hη : ∀ᶠ ε in 𝓝[≠] (0 : ℂ), ∀ᵐ ℓ ∂μ,
      Tendsto (fun η => g ℓ η ε) (𝓝[>] 0) (𝓝 (G ℓ ε)))
    (hε : ∀ᵐ ℓ ∂μ, Tendsto (G ℓ) (𝓝[≠] 0) (𝓝 (g0 ℓ))) :
    Integrable g0 μ ∧ Tendsto (fun ε => limUnder (𝓝[>] (0 : ℝ)) fun η => ∫ ℓ, g ℓ η ε ∂μ)
      (𝓝[≠] 0) (𝓝 (∫ ℓ, g0 ℓ ∂μ)) := by
  classical
  -- at each small `ε ≠ 0`: the `η`-limit is `∫ G · ε`, which is measurable and bounded by `B`
  have hstep : ∀ᶠ ε in 𝓝[≠] (0 : ℂ),
      (limUnder (𝓝[>] (0 : ℝ)) fun η => ∫ ℓ, g ℓ η ε ∂μ) = ∫ ℓ, G ℓ ε ∂μ ∧
        AEStronglyMeasurable (fun ℓ => G ℓ ε) μ ∧ ∀ᵐ ℓ ∂μ, ‖G ℓ ε‖ ≤ B ℓ := by
    filter_upwards [hmeas, hbound, hη] with ε hm hb hl
    have hT : Tendsto (fun η => ∫ ℓ, g ℓ η ε ∂μ) (𝓝[>] 0) (𝓝 (∫ ℓ, G ℓ ε ∂μ)) :=
      tendsto_integral_filter_of_dominated_convergence B hm
        (hb.mono fun η h => ae_of_all _ h) hB hl
    refine ⟨hT.limUnder_eq, ?_, ?_⟩
    · let f' : ℝ → X → ℂ := fun η =>
        if AEStronglyMeasurable (fun ℓ => g ℓ η ε) μ then fun ℓ => g ℓ η ε else 0
      refine aestronglyMeasurable_of_tendsto_ae (𝓝[>] (0 : ℝ)) (f := f') (fun η => ?_) ?_
      · simp only [f']
        split_ifs with h
        · exact h
        · exact aestronglyMeasurable_zero
      · filter_upwards [hl] with ℓ hℓ
        refine hℓ.congr' (hm.mono fun η h => ?_)
        simp only [f', h, ↓reduceIte]
    · filter_upwards [hl] with ℓ hℓ
      exact le_of_tendsto hℓ.norm (hb.mono fun η h => h ℓ)
  have hGT : Tendsto (fun ε => ∫ ℓ, G ℓ ε ∂μ) (𝓝[≠] 0) (𝓝 (∫ ℓ, g0 ℓ ∂μ)) :=
    tendsto_integral_filter_of_dominated_convergence B (hstep.mono fun _ h => h.2.1)
      (hstep.mono fun _ h => h.2.2) hB hε
  refine ⟨?_, hGT.congr' (hstep.mono fun _ h => h.1.symm)⟩
  -- integrability of `g0`, along a sequence `ε_n → 0`, `ε_n ≠ 0`
  obtain ⟨u, hu⟩ := (𝓝[≠] (0 : ℂ)).exists_seq_tendsto
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hu.eventually hstep)
  have hu' : Tendsto (fun n => u (n + N)) atTop (𝓝[≠] 0) := hu.comp (tendsto_add_atTop_nat N)
  have hlim : ∀ᵐ ℓ ∂μ, Tendsto (fun n => G ℓ (u (n + N))) atTop (𝓝 (g0 ℓ)) := by
    filter_upwards [hε] with ℓ h
    exact h.comp hu'
  have hbd : ∀ᵐ ℓ ∂μ, ∀ n, ‖G ℓ (u (n + N))‖ ≤ B ℓ :=
    ae_all_iff.2 fun n => (hN (n + N) (Nat.le_add_left N n)).2.2
  refine Integrable.mono' hB
    (aestronglyMeasurable_of_tendsto_ae atTop (f := fun n ℓ => G ℓ (u (n + N)))
      (fun n => (hN (n + N) (Nat.le_add_left N n)).2.1) hlim) ?_
  filter_upwards [hlim, hbd] with ℓ h1 h2
  exact le_of_tendsto' h1.norm h2

/-- **[R.15c.1.h15] Term by term:** if every term `t` of the remainder expression
[RG.15.d1] of every cut of `G` has an integrable 4-d value [GE.14] whose integral is the `ε → 0`
limit of its `d`-extended value `termEvalD − termUVValueD` ([GE.15], [R.15a.d1b]), the summed
limit of [R.15c.1.h12] holds. No integrability of the summed remainder is needed. -/
theorem tendsto_sum_cuts_of_terms {D : DimReg} {ct : CounterTerms th.nf}
    {T : TargetSubgraph th.nf} {k : ℕ} {i : StructFn} {x Q μr : ℝ} {G : FGraph th.nf}
    (hterm : ∀ s ∈ cutsOf th.nf k G,
      ∀ t ∈ (regionRemainderExpr th ct T ⟨G, s⟩ i x Q μr).support,
        Integrable (GE.termEval t) (fwdMeasure G) ∧
          Tendsto (fun ε => GE.termEvalD D t ε - termUVValueD (th := th) D t ε) (𝓝[≠] 0)
            (𝓝 (∫ ℓ, GE.termEval t ℓ ∂fwdMeasure G))) :
    Tendsto (fun ε => ∑ s ∈ cutsOf th.nf k G, remainderValueDExt D th ct T ⟨G, s⟩ i x Q μr ε)
      (𝓝[≠] 0)
      (𝓝 (∫ ℓ, sumCuts k G (fun Γ => regionRemainder th ct T Γ i x Q μr) ℓ ∂fwdMeasure G)) := by
  refine tendsto_sum_cuts_of_forall fun s hs => ?_
  set e := regionRemainderExpr th ct T ⟨G, s⟩ i x Q μr with he
  have hrem : (fun ℓ : FwdLoop G => regionRemainder th ct T ⟨G, s⟩ i x Q μr ℓ) =
      fun ℓ => ∑ t ∈ e.support, e t * GE.termEval t ℓ := by
    funext ℓ
    simp only [regionRemainder, GE.eval, Finsupp.linearCombination_apply, Finsupp.sum,
      ← he, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have hval : ∀ ε, remainderValueDExt D th ct T ⟨G, s⟩ i x Q μr ε =
      ∑ t ∈ e.support, e t * (GE.termEvalD D t ε - termUVValueD (th := th) D t ε) := by
    intro ε
    simp only [remainderValueDExt, remainderUVValueD, GE.evalD, Finsupp.linearCombination_apply,
      Finsupp.sum, ← he, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_sub,
      Finset.sum_sub_distrib]
  have hint : ∀ t ∈ e.support,
      Integrable (fun ℓ : FwdLoop G => e t * GE.termEval t ℓ) (fwdMeasure G) :=
    fun t ht => (hterm s hs t ht).1.const_mul _
  refine ⟨hrem ▸ integrable_finsetSum _ hint, ?_⟩
  rw [hrem, integral_finsetSum _ hint]
  simp only [hval]
  refine tendsto_finsetSum _ fun t ht => ?_
  rw [integral_const_mul]
  exact (hterm s hs t ht).2.const_mul _

/-- **[R.15c.1.h19] One-graph reduction, term by term:** [R.15c.1.h12] with [R.15c.1.h15]. If,
for all large `Q`, every term of the remainder expression of every cut of `G` has an integrable 4-d
value whose integral is the `ε → 0` limit of its `d`-extended value, then `G` has dim-reg
continuity [R.15a.d4]. -/
theorem dimRegContinuityAt_of_terms {D : DimReg} {ren : MSbarScheme th D}
    {T : TargetSubgraph th.nf} {k : ℕ} {i : StructFn} {x : Ioo (0 : ℝ) 1} {μr : ℝ}
    {G : FGraph th.nf}
    (h : ∀ᶠ Q in atTop, ∀ s ∈ cutsOf th.nf k G,
      ∀ t ∈ (regionRemainderExpr th ren.ct T ⟨G, s⟩ i x Q μr).support,
        Integrable (GE.termEval t) (fwdMeasure G) ∧
          Tendsto (fun ε => GE.termEvalD D t ε - termUVValueD (th := th) D t ε) (𝓝[≠] 0)
            (𝓝 (∫ ℓ, GE.termEval t ℓ ∂fwdMeasure G))) :
    DimRegContinuityAt ren T k i x μr G :=
  dimRegContinuityAt_of_tendsto (h.mono fun _ hQ => tendsto_sum_cuts_of_terms hQ)

/-- **[R.15c.1.h16] The `d`-extended value of a tree term** without UV subtractions: for a DIS
term (no PDF, no PDF counterterm, no counterterm vertex, not an on-shell insertion) with empty
`uvSub` and tree hard shape [GE.E27f], `termEvalD − termUVValueD` is the bare-coupling factor
`μ^{ε · gPower}` times the `η → 0⁺` limit of the Lebesgue integral of [GE.E29] ([GE.15d]). -/
theorem termEvalD_sub_termUVValueD_of_tree (D : DimReg) {Γ : CutGraph th.nf} (t : GE.Term Γ)
    (hct : t.pdfCt = none) (hpdf : t.kin.pdf = none) (hhas : GE.hasCt (Γ := Γ) = false)
    (hos : GE.onShellInsertion t = false) (huv : t.uvSub = [])
    (htree : GE.hardShape t.route = .tree) (ε : ℂ) :
    GE.termEvalD D t ε - termUVValueD (th := th) D t ε =
      FR.couplingFactor t.kin.μ ε Γ.g.gPower *
        limUnder (𝓝[>] (0 : ℝ)) fun η => ∫ ℓ, GE.termEvalDAt t false 0 0 ℓ η ε := by
  rw [termUVValueD_of_uvSub_nil D t (by simp [hct, hpdf, hhas]) huv,
    GE.termEvalD_of_pdfCt_none D t hct]
  simp only [Pi.zero_apply, sub_zero, GE.termEvalDBare, hct, hos, htree, Option.isSome_none,
    Bool.or_false, Bool.false_eq_true, ↓reduceIte, GE.ctCoeff_mul_couplingFactor_of_hasCt t hhas]
  rw [GE.pinMeasure_of_none _ (GE.pinPlus_dis t hpdf)]

/-- **[R.15c.1.h17] The 4-d value of a tree term** without UV subtractions ([GE.14]): the
pointwise `η → 0⁺` limit of [GE.E15]. -/
theorem termEval_of_uvSub_nil {Γ : CutGraph th.nf} (t : GE.Term Γ) (hct : t.pdfCt = none)
    (hpdf : t.kin.pdf = none) (hhas : GE.hasCt (Γ := Γ) = false)
    (hos : GE.onShellInsertion t = false) (huv : t.uvSub = []) (ℓ : LoopMomenta Γ) :
    GE.termEval t ℓ = limUnder (𝓝[>] (0 : ℝ)) fun η => GE.termEvalAt t ℓ η := by
  simp [GE.termEval, hct, hpdf, hhas, hos, huv]

/-- **[R.15c.1.h18a] One tree term, general limit integrand:** [R.15c.1.h18] with any function `g` in
place of the 4-d integrand: the dim-reg side tends to `∫ g` (split off for B99 (A), where the
`ε = 0` value [GE.E15p] and the 4-d value [GE.E15] are in different variables). -/
theorem tendsto_term_of_tree_integrand (D : DimReg) {Γ : CutGraph th.nf} (t : GE.Term Γ)
    (hct : t.pdfCt = none) (hpdf : t.kin.pdf = none) (hhas : GE.hasCt (Γ := Γ) = false)
    (hos : GE.onShellInsertion t = false) (huv : t.uvSub = [])
    (htree : GE.hardShape t.route = .tree) (hμ : t.kin.μ ≠ 0)
    {G : LoopMomenta Γ → ℂ → ℂ} {B : LoopMomenta Γ → ℝ} (hB : Integrable B)
    (hmeas : ∀ᶠ ε in 𝓝[≠] (0 : ℂ), ∀ᶠ η in 𝓝[>] (0 : ℝ),
      AEStronglyMeasurable (fun ℓ => GE.termEvalDAt t false 0 0 ℓ η ε))
    (hbound : ∀ᶠ ε in 𝓝[≠] (0 : ℂ), ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ ℓ,
      ‖GE.termEvalDAt t false 0 0 ℓ η ε‖ ≤ B ℓ)
    (hη : ∀ᶠ ε in 𝓝[≠] (0 : ℂ), ∀ᵐ ℓ,
      Tendsto (fun η => GE.termEvalDAt t false 0 0 ℓ η ε) (𝓝[>] 0) (𝓝 (G ℓ ε)))
    {g : LoopMomenta Γ → ℂ} (hε : ∀ᵐ ℓ, Tendsto (G ℓ) (𝓝[≠] 0) (𝓝 (g ℓ))) :
    Integrable g ∧
      Tendsto (fun ε => GE.termEvalD D t ε - termUVValueD (th := th) D t ε) (𝓝[≠] 0)
        (𝓝 (∫ ℓ, g ℓ)) := by
  obtain ⟨hint, hlim⟩ := tendsto_limUnder_integral_of_dominated hB hmeas hbound hη hε
  refine ⟨hint, ?_⟩
  have hcf : Tendsto (fun ε => FR.couplingFactor t.kin.μ ε Γ.g.gPower) (𝓝[≠] 0) (𝓝 1) := by
    have hc : ContinuousAt (fun ε : ℂ => (t.kin.μ : ℂ) ^ ((Γ.g.gPower : ℂ) * ε)) 0 :=
      (continuousAt_const_cpow (Complex.ofReal_ne_zero.2 hμ)).comp
        (continuous_const.mul continuous_id).continuousAt
    have := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
    simpa [FR.couplingFactor] using this
  simp only [termEvalD_sub_termUVValueD_of_tree D t hct hpdf hhas hos huv htree]
  simpa using hcf.mul hlim

/-- **[R.15c.1.h18] One tree term, from the hypotheses of [R.15c.1.h14]:** if the integrand
[GE.E29] `termEvalDAt t false 0 0 ℓ η ε` is dominated uniformly for small `η > 0` and small
`ε ≠ 0`, has pointwise limits `G ℓ ε` as `η → 0⁺`, and these tend to the 4-d integrand
`lim_{η → 0⁺} termEvalAt t ℓ η` ([GE.E15]) as `ε → 0`, then the term satisfies the hypothesis of
[R.15c.1.h15] (renormalization scale `μ ≠ 0`). -/
theorem tendsto_term_of_tree (D : DimReg) {Γ : CutGraph th.nf} (t : GE.Term Γ)
    (hct : t.pdfCt = none) (hpdf : t.kin.pdf = none) (hhas : GE.hasCt (Γ := Γ) = false)
    (hos : GE.onShellInsertion t = false) (huv : t.uvSub = [])
    (htree : GE.hardShape t.route = .tree) (hμ : t.kin.μ ≠ 0)
    {G : LoopMomenta Γ → ℂ → ℂ} {B : LoopMomenta Γ → ℝ} (hB : Integrable B)
    (hmeas : ∀ᶠ ε in 𝓝[≠] (0 : ℂ), ∀ᶠ η in 𝓝[>] (0 : ℝ),
      AEStronglyMeasurable (fun ℓ => GE.termEvalDAt t false 0 0 ℓ η ε))
    (hbound : ∀ᶠ ε in 𝓝[≠] (0 : ℂ), ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ ℓ,
      ‖GE.termEvalDAt t false 0 0 ℓ η ε‖ ≤ B ℓ)
    (hη : ∀ᶠ ε in 𝓝[≠] (0 : ℂ), ∀ᵐ ℓ,
      Tendsto (fun η => GE.termEvalDAt t false 0 0 ℓ η ε) (𝓝[>] 0) (𝓝 (G ℓ ε)))
    (hε : ∀ᵐ ℓ, Tendsto (G ℓ) (𝓝[≠] 0)
      (𝓝 (limUnder (𝓝[>] (0 : ℝ)) fun η => GE.termEvalAt t ℓ η))) :
    Integrable (GE.termEval t) ∧
      Tendsto (fun ε => GE.termEvalD D t ε - termUVValueD (th := th) D t ε) (𝓝[≠] 0)
        (𝓝 (∫ ℓ, GE.termEval t ℓ)) := by
  have e4 : GE.termEval t = fun ℓ => limUnder (𝓝[>] (0 : ℝ)) fun η => GE.termEvalAt t ℓ η :=
    funext (termEval_of_uvSub_nil t hct hpdf hhas hos huv)
  rw [e4]
  exact tendsto_term_of_tree_integrand D t hct hpdf hhas hos huv htree hμ hB hmeas hbound hη hε

/-- **[R.15c.1.h20] The remainder stays in an invariant subgroup:** if `Γ` lies in an additive
subgroup `S` that every `T R` maps into itself, so do all subtraction terms [P2.d1] and the
remainder [P2.d3]. -/
theorem Subtraction.remainder_mem {ι M : Type*} [PartialOrder ι] [Fintype ι] [AddCommGroup M]
    (S : AddSubgroup M) (T : ι → M →+ M) (hT : ∀ R, ∀ m ∈ S, T R m ∈ S) {Γ : M} (hΓ : Γ ∈ S) :
    Subtraction.remainder T Γ ∈ S := by
  classical
  have key : ∀ R, Subtraction.subtractionTerm T Γ R ∈ S := by
    intro R
    refine (wellFounded_lt (α := ι)).induction
      (C := fun R => Subtraction.subtractionTerm T Γ R ∈ S) R
      fun R ih => ?_
    rw [Subtraction.subtractionTerm_eq, Subtraction.beforeRegion]
    exact hT R _ (S.sub_mem hΓ (S.sum_mem fun R' hR' => ih R' (Finset.mem_filter.mp hR').2))
  exact S.sub_mem hΓ (S.sum_mem fun R _ => key R)

/-- **[R.15c.1.h21] Fields of the remainder terms:** every term of the remainder expression
[RG.15.d1] of a routed cut graph has the routing `R`, the kinematic data [GE.18], the UV
subtractions [GE.19a] and the (empty) PDF-counterterm data of the graph term [GE.19] (by
[RG.11.d13c] for each approximation). So [R.15c.1.h16]–[R.15c.1.h18] apply to the region terms
as soon as they apply to the graph term. -/
theorem regionRemainderExpr_support_fields (th : QCDTheory) (ct : CounterTerms th.nf)
    (T : TargetSubgraph th.nf) (Γ : CutGraph th.nf) (i : StructFn) (x Q μr : ℝ)
    {R : GE.MomentumRouting Γ} (hR : GE.routing Γ = some R) :
    ∀ u ∈ (regionRemainderExpr th ct T Γ i x Q μr).support, u.route = R ∧
      u.kin = GE.disKin th ct T i x Q μr ∧ u.uvSub = GE.uvSubsOf R ∧ u.pdfCt = none := by
  set P : Set (GE.Term Γ) := {u | u.route = R ∧ u.kin = GE.disKin th ct T i x Q μr ∧
    u.uvSub = GE.uvSubsOf R ∧ u.pdfCt = none} with hP
  set S : AddSubgroup (GE.GraphExpr Γ) := (Finsupp.supported ℂ ℂ P).toAddSubgroup
  have hT : ∀ R' : Region Γ, ∀ m ∈ S, (approx T Γ R' x Q).toAddMonoidHom m ∈ S := by
    intro R' m hm
    have hm' : m ∈ Finsupp.supported ℂ ℂ P := hm
    change approx T Γ R' x Q m ∈ Finsupp.supported ℂ ℂ P
    rw [approx, Finsupp.linearCombination_apply]
    refine Submodule.sum_mem _ fun u hu => Submodule.smul_mem _ _ ?_
    have huP : u ∈ P := (Finsupp.mem_supported ℂ m).mp hm' hu
    refine (Finsupp.mem_supported ℂ _).2 fun v hv => ?_
    obtain ⟨h1, -, h3, h4, h5⟩ := approxTerm_support_fields R'.A u v hv
    exact ⟨h1.trans huP.1, h3.trans huP.2.1, h4.trans huP.2.2.1, h5.trans huP.2.2.2⟩
  have hΓ : GE.disExpr th ct T Γ i x Q μr ∈ S := by
    change _ ∈ Finsupp.supported ℂ ℂ P
    rw [GE.disExpr, hR]
    exact Finsupp.single_mem_supported ℂ _ (by simp [hP, GE.Term.base])
  have hmem : regionRemainderExpr th ct T Γ i x Q μr ∈ Finsupp.supported ℂ ℂ P :=
    Subtraction.remainder_mem S _ hT hΓ
  exact fun u hu => (Finsupp.mem_supported ℂ _).mp hmem hu

/-- **[R.15c.1.h22] Remainder terms of a tree graph:** for a routed cut graph without counterterm
vertices, without one-loop UV subgraphs ([GE.19a] `uvSubsOf R = []`) and with tree hard shape, and
`μr ≠ 0`, every term `u` of the remainder expression that is not an on-shell insertion satisfies
the per-term statement of [R.15c.1.h15] under the hypotheses (a)–(d) of [R.15c.1.h18] on its
integrand [GE.E29]. -/
theorem tendsto_term_of_remainder_tree (D : DimReg) (ct : CounterTerms th.nf)
    (T : TargetSubgraph th.nf) {Γ : CutGraph th.nf} (i : StructFn) (x Q μr : ℝ)
    {R : GE.MomentumRouting Γ} (hR : GE.routing Γ = some R) (hhas : GE.hasCt (Γ := Γ) = false)
    (huv : GE.uvSubsOf R = []) (htree : GE.hardShape R = .tree) (hμ : μr ≠ 0)
    {u : GE.Term Γ} (hu : u ∈ (regionRemainderExpr th ct T Γ i x Q μr).support)
    (hos : GE.onShellInsertion u = false)
    {G : LoopMomenta Γ → ℂ → ℂ} {B : LoopMomenta Γ → ℝ} (hB : Integrable B)
    (hmeas : ∀ᶠ ε in 𝓝[≠] (0 : ℂ), ∀ᶠ η in 𝓝[>] (0 : ℝ),
      AEStronglyMeasurable (fun ℓ => GE.termEvalDAt u false 0 0 ℓ η ε))
    (hbound : ∀ᶠ ε in 𝓝[≠] (0 : ℂ), ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ ℓ,
      ‖GE.termEvalDAt u false 0 0 ℓ η ε‖ ≤ B ℓ)
    (hη : ∀ᶠ ε in 𝓝[≠] (0 : ℂ), ∀ᵐ ℓ,
      Tendsto (fun η => GE.termEvalDAt u false 0 0 ℓ η ε) (𝓝[>] 0) (𝓝 (G ℓ ε)))
    (hε : ∀ᵐ ℓ, Tendsto (G ℓ) (𝓝[≠] 0)
      (𝓝 (limUnder (𝓝[>] (0 : ℝ)) fun η => GE.termEvalAt u ℓ η))) :
    Integrable (GE.termEval u) ∧
      Tendsto (fun ε => GE.termEvalD D u ε - termUVValueD (th := th) D u ε) (𝓝[≠] 0)
        (𝓝 (∫ ℓ, GE.termEval u ℓ)) := by
  obtain ⟨h1, h2, h3, h4⟩ := regionRemainderExpr_support_fields th ct T Γ i x Q μr hR u hu
  exact tendsto_term_of_tree D u h4 (by rw [h2]; rfl) hhas hos (h3.trans huv) (h1 ▸ htree)
    (by rw [h2]; exact hμ) hB hmeas hbound hη hε

/-- **[R.15c.1.h22a] Remainder terms of a tree graph, general limit integrand** ([R.15c.1.h22] with
any function `g` in place of the 4-d integrand, as in [R.15c.1.h18a]): for a routed cut graph without counterterm
vertices, without one-loop UV subgraphs ([GE.19a] `uvSubsOf R = []`) and with tree hard shape, and
`μr ≠ 0`, every term `u` of the remainder expression that is not an on-shell insertion satisfies
the per-term statement of [R.15c.1.h15] under the hypotheses (a)–(d) of [R.15c.1.h18] on its
integrand [GE.E29]. -/
theorem tendsto_term_of_remainder_tree_integrand (D : DimReg) (ct : CounterTerms th.nf)
    (T : TargetSubgraph th.nf) {Γ : CutGraph th.nf} (i : StructFn) (x Q μr : ℝ)
    {R : GE.MomentumRouting Γ} (hR : GE.routing Γ = some R) (hhas : GE.hasCt (Γ := Γ) = false)
    (huv : GE.uvSubsOf R = []) (htree : GE.hardShape R = .tree) (hμ : μr ≠ 0)
    {u : GE.Term Γ} (hu : u ∈ (regionRemainderExpr th ct T Γ i x Q μr).support)
    (hos : GE.onShellInsertion u = false)
    {G : LoopMomenta Γ → ℂ → ℂ} {B : LoopMomenta Γ → ℝ} (hB : Integrable B)
    (hmeas : ∀ᶠ ε in 𝓝[≠] (0 : ℂ), ∀ᶠ η in 𝓝[>] (0 : ℝ),
      AEStronglyMeasurable (fun ℓ => GE.termEvalDAt u false 0 0 ℓ η ε))
    (hbound : ∀ᶠ ε in 𝓝[≠] (0 : ℂ), ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ ℓ,
      ‖GE.termEvalDAt u false 0 0 ℓ η ε‖ ≤ B ℓ)
    (hη : ∀ᶠ ε in 𝓝[≠] (0 : ℂ), ∀ᵐ ℓ,
      Tendsto (fun η => GE.termEvalDAt u false 0 0 ℓ η ε) (𝓝[>] 0) (𝓝 (G ℓ ε)))
    {g : LoopMomenta Γ → ℂ} (hε : ∀ᵐ ℓ, Tendsto (G ℓ) (𝓝[≠] 0) (𝓝 (g ℓ))) :
    Integrable g ∧
      Tendsto (fun ε => GE.termEvalD D u ε - termUVValueD (th := th) D u ε) (𝓝[≠] 0)
        (𝓝 (∫ ℓ, g ℓ)) := by
  obtain ⟨h1, h2, h3, h4⟩ := regionRemainderExpr_support_fields th ct T Γ i x Q μr hR u hu
  exact tendsto_term_of_tree_integrand D u h4 (by rw [h2]; rfl) hhas hos (h3.trans huv) (h1 ▸ htree)
    (by rw [h2]; exact hμ) hB hmeas hbound hη hε

end DISFact
