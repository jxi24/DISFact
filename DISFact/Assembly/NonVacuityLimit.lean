import DISFact.DimReg.LimitCont
import DISFact.DimReg.RadialProduct
import DISFact.Assembly.MatchingSplit

/-!
# Chapter 8: the limit `ε → 0` of a cut sum of continued terms ([P5.V.1], task V)

`NOTES/plan-nonvacuity.md`, section 6. The terms of a graph remainder are defined by analytic
continuation in `ε` (`DR.limCont` [P0.d41]), and each one can have poles at `ε = 0`. Integral
representations exist only for `Re ε < 0`, where the infrared integrals converge. If there the terms add
up to `∫ F ε`, with one family `F` that is holomorphic in `ε` on a full ball around `0` and dominated by one
integrable function, then the sum of the terms equals `∫ F ε` on both sides of `ε = 0`, and it tends to
`∫ F 0`. No single term needs a bound, a limit or an integral representation near `ε = 0`.

* [P5.V.1.V2]: one meromorphic function; [P5.V.1.V3]: a finite sum; [P5.V.1.V4]: with an integrand per term;
* [P5.V.1.V5]: terms given by `DR.limCont` with a meromorphic factor;
* [P5.V.1.V6]: the value [GE.15] of a graph term with one hard loop, from its `η → 0⁺` limit for `Re ε < 0`;
* [P5.V.1.V7], [P5.V.1.V8]: the cut sum of `remainderValueDExt` [R.15a.d2] for one forward graph, at one `Q` and in the
  form of [P5.S.d2].
-/

namespace DISFact

open Filter MeasureTheory Set Topology

namespace DR

/-- **[P5.V.1.V1]** The left half plane accumulates at `0`. -/
theorem neBot_nhdsWithin_re_neg : (𝓝[{z : ℂ | z.re < 0}] (0 : ℂ)).NeBot := by
  rw [← mem_closure_iff_nhdsWithin_neBot, Complex.closure_setOfPred_re_lt]
  simp

/-- **[P5.V.1.V1a]** The left half plane does not contain `0`. -/
theorem nhdsWithin_re_neg_le : 𝓝[{z : ℂ | z.re < 0}] (0 : ℂ) ≤ 𝓝[≠] 0 :=
  nhdsWithin_mono _ fun z hz h => by rw [mem_singleton_iff.1 h] at hz; simp at hz

/-- **[P5.V.1.V0] Dominated holomorphic family:** `F ε` is holomorphic in `ε` on the ball of radius `r` around
`0`, almost everywhere in the integration variable, and bounded there by one integrable function `B`. -/
structure DominatedHolo {X : Type*} [MeasurableSpace X] (μ : Measure X) (F : ℂ → X → ℂ) (B : X → ℝ) (r : ℝ) :
    Prop where
  pos : 0 < r
  bound_integrable : Integrable B μ
  meas : ∀ ε ∈ Metric.ball (0 : ℂ) r, AEStronglyMeasurable (F ε) μ
  holo : ∀ᵐ y ∂μ, DifferentiableOn ℂ (fun ε => F ε y) (Metric.ball 0 r)
  bound : ∀ᵐ y ∂μ, ∀ ε ∈ Metric.ball (0 : ℂ) r, ‖F ε y‖ ≤ B y

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {F : ℂ → X → ℂ} {B : X → ℝ} {r : ℝ}

/-- **[P5.V.1.V0a]** Each member of a dominated holomorphic family is integrable. -/
theorem DominatedHolo.integrable (h : DominatedHolo μ F B r) {ε : ℂ} (hε : ε ∈ Metric.ball (0 : ℂ) r) :
    Integrable (F ε) μ :=
  h.bound_integrable.mono' (h.meas ε hε) (h.bound.mono fun _ hy => hy ε hε)

/-- **[P5.V.1.V0b]** Its integral is analytic at `0`. -/
theorem DominatedHolo.analyticAt (h : DominatedHolo μ F B r) : AnalyticAt ℂ (fun ε => ∫ y, F ε y ∂μ) 0 := by
  refine DifferentiableOn.analyticAt (s := Metric.ball 0 r) (fun z hz => ?_) (Metric.ball_mem_nhds 0 h.pos)
  have hz' : 0 < r - ‖z‖ := sub_pos.2 (mem_ball_zero_iff.1 hz)
  have hs : Metric.ball z (r - ‖z‖) ⊆ Metric.ball 0 r :=
    Metric.ball_subset_ball' (by rw [dist_zero_right]; linarith)
  exact (differentiableAt_integral_of_holo hz' h.bound_integrable (fun w hw => h.meas w (hs hw))
    (h.holo.mono fun _ hy => hy.mono hs) (h.bound.mono fun _ hy w hw => hy w (hs hw))).differentiableWithinAt

/-- **[P5.V.1.V2] One meromorphic function.** If `W` is meromorphic at `0` and equals `∫ F ε` for `Re ε < 0` near
`0`, with a dominated holomorphic family `F`, then `W ε = ∫ F ε` for all small `ε ≠ 0`, and `W ε → ∫ F 0`. -/
theorem tendsto_of_eq_integral_re_neg {W : ℂ → ℂ} (hW : MeromorphicAt W 0) (hF : DominatedHolo μ F B r)
    (h : ∀ᶠ ε in 𝓝[{z : ℂ | z.re < 0}] 0, W ε = ∫ y, F ε y ∂μ) :
    (W =ᶠ[𝓝[≠] 0] fun ε => ∫ y, F ε y ∂μ) ∧ Tendsto W (𝓝[≠] 0) (𝓝 (∫ y, F 0 y ∂μ)) := by
  have ha := hF.analyticAt
  have hd : MeromorphicAt (fun ε => W ε - ∫ y, F ε y ∂μ) 0 := hW.sub ha.meromorphicAt
  have he : W =ᶠ[𝓝[≠] 0] fun ε => ∫ y, F ε y ∂μ := by
    rcases hd.eventually_eq_zero_or_eventually_ne_zero with h0 | h0
    · exact h0.mono fun ε h => sub_eq_zero.1 h
    · have := neBot_nhdsWithin_re_neg
      obtain ⟨ε, h1, h2⟩ := (h.and (h0.filter_mono nhdsWithin_re_neg_le)).exists
      exact absurd (sub_eq_zero.2 h1) h2
  exact ⟨he, (ha.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' he.symm⟩

/-- **[P5.V.1.V3] Finite sum of continued terms.** Near `ε = 0` each value `V i` is a function `G i` that is
meromorphic at `0` (poles are allowed). For `Re ε < 0` the `G i` add up to `∫ F ε`, with a dominated holomorphic family
`F`. Then `∑ V i ε → ∫ F 0`. -/
theorem tendsto_sum_of_continued {ι : Type*} (s : Finset ι) {V G : ι → ℂ → ℂ}
    (hG : ∀ i ∈ s, MeromorphicAt (G i) 0) (hV : ∀ i ∈ s, V i =ᶠ[𝓝[≠] 0] G i) (hF : DominatedHolo μ F B r)
    (h : ∀ᶠ ε in 𝓝[{z : ℂ | z.re < 0}] 0, ∑ i ∈ s, G i ε = ∫ y, F ε y ∂μ) :
    Tendsto (fun ε => ∑ i ∈ s, V i ε) (𝓝[≠] 0) (𝓝 (∫ y, F 0 y ∂μ)) := by
  have hm : MeromorphicAt (fun ε => ∑ i ∈ s, G i ε) 0 := MeromorphicAt.fun_sum hG
  refine (tendsto_of_eq_integral_re_neg hm hF h).2.congr' ?_
  filter_upwards [(eventually_all_finset s).2 hV] with ε hε
  exact (Finset.sum_congr rfl hε).symm

/-- **[P5.V.1.V4] The same with an integrand per term:** for `Re ε < 0` each `G i ε` is the integral of an integrable
`g i ε`, and these integrands add up to `F ε` almost everywhere. -/
theorem tendsto_sum_of_continued_integrands {ι : Type*} (s : Finset ι) {V G : ι → ℂ → ℂ} {g : ι → ℂ → X → ℂ}
    (hG : ∀ i ∈ s, MeromorphicAt (G i) 0) (hV : ∀ i ∈ s, V i =ᶠ[𝓝[≠] 0] G i) (hF : DominatedHolo μ F B r)
    (hg : ∀ᶠ ε in 𝓝[{z : ℂ | z.re < 0}] 0, ∀ i ∈ s, Integrable (g i ε) μ ∧ G i ε = ∫ y, g i ε y ∂μ)
    (h : ∀ᶠ ε in 𝓝[{z : ℂ | z.re < 0}] 0, ∀ᵐ y ∂μ, ∑ i ∈ s, g i ε y = F ε y) :
    Tendsto (fun ε => ∑ i ∈ s, V i ε) (𝓝[≠] 0) (𝓝 (∫ y, F 0 y ∂μ)) := by
  refine tendsto_sum_of_continued s hG hV hF ?_
  filter_upwards [hg, h] with ε h1 h2
  rw [Finset.sum_congr rfl fun i hi => (h1 i hi).2, ← integral_finsetSum s fun i hi => (h1 i hi).1]
  exact integral_congr_ae h2

/-- **[P5.V.1.V5] A factor times a continued limit:** `a · limCont v` is `a · J` near `ε = 0`, and this is meromorphic, if `a`
and `J` are meromorphic at `0` and `v η ε → J ε` as `η → 0⁺` for `Re ε < 0`. -/
theorem mul_limCont_eventuallyEq {a J : ℂ → ℂ} {v : ℝ → ℂ → ℂ} (ha : MeromorphicAt a 0) (hJ : MeromorphicAt J 0)
    (hv : ∀ᶠ z in 𝓝[{z : ℂ | z.re < 0}] 0, Tendsto (fun η => v η z) (𝓝[>] (0 : ℝ)) (𝓝 (J z))) :
    MeromorphicAt (fun ε => a ε * J ε) 0 ∧ (fun ε => a ε * limCont v ε) =ᶠ[𝓝[≠] 0] fun ε => a ε * J ε :=
  ⟨ha.mul hJ, (limCont_eventuallyEq hJ hv).mono fun ε h => by simp only [h]⟩

end DR

variable {th : QCDTheory}

/-- **[P5.V.1.V6] A graph term with one hard loop:** let `J` be meromorphic at `0` and equal to the `η → 0⁺` limit of the
integrals in [GE.15d] for `Re ε < 0`. Then the value [GE.15] of the term is `ct · μ^{nε} · J` near `ε = 0`, and this is
meromorphic. It gives the hypotheses `hK` and `hval` of [P5.V.1.V7] for such a term. -/
theorem termEvalD_eventuallyEq_of_one (D : DimReg) {Γ : CutGraph th.nf} (t : GE.Term Γ) (hp : t.pdfCt = none)
    (hs : GE.onShellInsertion t = false) {j : Fin Γ.g.loops} {c : Fin Γ.g.loops → ℤ}
    (hh : GE.hardShape t.route = .one j c) (hμ : 0 < t.kin.μ) (hct : MeromorphicAt (GE.ctCoeff t) 0)
    {J : ℂ → ℂ} (hJ : MeromorphicAt J 0)
    (hv : ∀ᶠ ε in 𝓝[{z : ℂ | z.re < 0}] 0, Tendsto (fun η : ℝ => ∫ b : {k // k ≠ j} → LF.Momentum,
      GE.hardValueOne D t j c b η ε ∂GE.pinMeasure fun k : {k // k ≠ j} => GE.pinPlus t k.1)
        (𝓝[>] (0 : ℝ)) (𝓝 (J ε))) :
    let a := fun ε => GE.ctCoeff t ε * FR.couplingFactor t.kin.μ ε (Γ.g.gPower - 2 * GE.ctOrderSum (Γ := Γ))
    MeromorphicAt (fun ε => a ε * J ε) 0 ∧ GE.termEvalD D t =ᶠ[𝓝[≠] 0] fun ε => a ε * J ε := by
  intro a
  have hc : AnalyticAt ℂ (fun ε => FR.couplingFactor t.kin.μ ε (Γ.g.gPower - 2 * GE.ctOrderSum (Γ := Γ))) 0 := by
    unfold FR.couplingFactor
    exact analyticAt_const.cpow (analyticAt_const.mul analyticAt_id) (Complex.ofReal_mem_slitPlane.2 hμ)
  have h := DR.mul_limCont_eventuallyEq (a := a) (hct.mul hc.meromorphicAt) hJ hv
  refine ⟨h.1, EventuallyEq.trans (Eventually.of_forall fun ε => ?_) h.2⟩
  rw [GE.termEvalD_of_pdfCt_none D t hp]
  simp only [GE.termEvalDBare, hp, hs, hh, Option.isSome_none, Bool.or_self, Bool.false_eq_true, ite_false, a]

/-- **[P5.V.1.V7] The cut sum of the `d`-extended remainder of one forward graph has a limit** (at one `Q`). For each cut
`s` let `S s` be a finite set of terms of the remainder expression that contains all terms with a value different from
0. On `S s` the value of a term, minus its UV subtraction, is a function `K s t` near `ε = 0` that is meromorphic at `0`.
For `Re ε < 0` the sum of all of them, with their coefficients, is `∫ F ε`, with one dominated holomorphic family `F`.
Then the cut sum tends to `∫ F 0`. The real and virtual cuts are added before any bound is asked for. -/
theorem tendsto_cutSum_remainderValueDExt (D : DimReg) (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf) (k : ℕ)
    (i : StructFn) (x Q μr : ℝ) (G : FGraph th.nf) {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {F : ℂ → X → ℂ} {B : X → ℝ} {r : ℝ}
    (S : (s : Fin G.nV → Bool) → Finset (GE.Term (⟨G, s⟩ : CutGraph th.nf)))
    (K : (s : Fin G.nV → Bool) → GE.Term (⟨G, s⟩ : CutGraph th.nf) → ℂ → ℂ)
    (hS : ∀ s ∈ cutsOf th.nf k G, ∀ t ∈ (regionRemainderExpr th ct T ⟨G, s⟩ i x Q μr).support, t ∉ S s →
      ∀ᶠ ε in 𝓝[≠] (0 : ℂ), GE.termEvalD D t ε - termUVValueD (th := th) D t ε = 0)
    (hK : ∀ s ∈ cutsOf th.nf k G, ∀ t ∈ S s, MeromorphicAt (K s t) 0)
    (hval : ∀ s ∈ cutsOf th.nf k G, ∀ t ∈ S s,
      (fun ε => GE.termEvalD D t ε - termUVValueD (th := th) D t ε) =ᶠ[𝓝[≠] 0] K s t)
    (hF : DR.DominatedHolo μ F B r)
    (h : ∀ᶠ ε in 𝓝[{z : ℂ | z.re < 0}] 0, ∑ s ∈ cutsOf th.nf k G, ∑ t ∈ S s,
      regionRemainderExpr th ct T ⟨G, s⟩ i x Q μr t * K s t ε = ∫ y, F ε y ∂μ) :
    Tendsto (fun ε => ∑ s ∈ cutsOf th.nf k G, remainderValueDExt D th ct T ⟨G, s⟩ i x Q μr ε) (𝓝[≠] 0)
      (𝓝 (∫ y, F 0 y ∂μ)) := by
  classical
  refine DR.tendsto_sum_of_continued (cutsOf th.nf k G)
    (G := fun s ε => ∑ t ∈ S s, regionRemainderExpr th ct T ⟨G, s⟩ i x Q μr t * K s t ε)
    (fun s hs => MeromorphicAt.fun_sum fun t ht => (MeromorphicAt.const _ _).mul (hK s hs t ht)) (fun s hs => ?_) hF h
  filter_upwards [(eventually_all_finset _).2 fun t ht => eventually_imp_distrib_left.2 (hS s hs t ht),
    (eventually_all_finset _).2 (hval s hs)] with ε h0 h1
  set e := regionRemainderExpr th ct T ⟨G, s⟩ i x Q μr with he
  have e1 : remainderValueDExt D th ct T ⟨G, s⟩ i x Q μr ε =
      ∑ t ∈ e.support, e t * (GE.termEvalD D t ε - termUVValueD (th := th) D t ε) := by
    simp only [remainderValueDExt, remainderUVValueD, GE.evalD, Finsupp.linearCombination_apply, Finsupp.sum, ← he,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib]
  rw [e1, Finset.sum_subset (Finset.subset_union_left (s₂ := S s)) fun t _ ht => by
    rw [Finsupp.notMem_support_iff.1 ht, zero_mul]]
  rw [← Finset.sum_subset (Finset.subset_union_right (s₁ := e.support)) fun t ht hn => by
    rw [h0 t ((Finset.mem_union.1 ht).resolve_right hn) hn, mul_zero]]
  exact Finset.sum_congr rfl fun t ht => by rw [← h1 t ht]

/-- **[P5.V.1.V8] The clause of [P5.S.d2] for one forward graph** from [P5.V.1.V7]: if for all large `Q` the cut sum has the data of
[P5.V.1.V7] with a family `F Q`, and `∫ F Q 0` is power suppressed, then `G` satisfies the condition in
`GraphRemainderSuppressed`. All estimates in `Q` are made at `ε = 0`. -/
theorem graphClause_of_continued (D : DimReg) (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf) (k : ℕ)
    (i : StructFn) (x μr : ℝ) (G : FGraph th.nf) {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {F : ℝ → ℂ → X → ℂ}
    (S : ℝ → (s : Fin G.nV → Bool) → Finset (GE.Term (⟨G, s⟩ : CutGraph th.nf)))
    (K : ℝ → (s : Fin G.nV → Bool) → GE.Term (⟨G, s⟩ : CutGraph th.nf) → ℂ → ℂ)
    (h : ∀ᶠ Q in atTop,
      (∀ s ∈ cutsOf th.nf k G, ∀ t ∈ (regionRemainderExpr th ct T ⟨G, s⟩ i x Q μr).support, t ∉ S Q s →
        ∀ᶠ ε in 𝓝[≠] (0 : ℂ), GE.termEvalD D t ε - termUVValueD (th := th) D t ε = 0) ∧
      (∀ s ∈ cutsOf th.nf k G, ∀ t ∈ S Q s, MeromorphicAt (K Q s t) 0 ∧
        (fun ε => GE.termEvalD D t ε - termUVValueD (th := th) D t ε) =ᶠ[𝓝[≠] 0] K Q s t) ∧
      (∃ B r, DR.DominatedHolo μ (F Q) B r) ∧
      ∀ᶠ ε in 𝓝[{z : ℂ | z.re < 0}] 0, ∑ s ∈ cutsOf th.nf k G, ∑ t ∈ S Q s,
        regionRemainderExpr th ct T ⟨G, s⟩ i x Q μr t * K Q s t ε = ∫ y, F Q ε y ∂μ)
    (hO : ∃ p > (0 : ℝ), ∃ N : ℕ, (fun Q => ∫ y, F Q 0 y ∂μ) =O[atTop] powerScale T.m p N) :
    ∃ L : ℝ → ℂ, (∃ p > (0 : ℝ), ∃ N : ℕ, L =O[atTop] powerScale T.m p N) ∧
      ∀ᶠ Q in atTop, Tendsto (fun ε => ∑ s ∈ cutsOf th.nf k G,
        remainderValueDExt D th ct T ⟨G, s⟩ i x Q μr ε) (𝓝[≠] 0) (𝓝 (L Q)) := by
  refine ⟨_, hO, h.mono fun Q ⟨h1, h2, ⟨B, r, h3⟩, h4⟩ => ?_⟩
  exact tendsto_cutSum_remainderValueDExt D ct T k i x Q μr G (S Q) (K Q) h1 (fun s hs t ht => (h2 s hs t ht).1)
    (fun s hs t ht => (h2 s hs t ht).2) h3 h4

end DISFact
