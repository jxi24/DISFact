import DISFact.Assembly.UVCancelTwo
import DISFact.Assembly.UVSkeleton

/-!
# [R.15a.3.p3] The `T₁V`/`T₀T₁V` cancellation lemma: reductions (B62)

The approved cancellation lemma (B62, lead ruling 2026-12-15) says that the UV coefficients
`u⁰–u²` of the [GE.E30a] inputs of `T₁V = approxTerm {0,3} V` and `T₀T₁V = approxTerm {0,3}
(approxTerm {0} V)` agree. This file reduces it: [R.15a.3.p3.h5h], [R.15a.3.p3.h5k] (equal UV
subtraction values from the UV-coefficient hypothesis almost everywhere), [R.15a.3.p3.h5j],
[R.15a.3.p3.h5l] (the two terms agree outside `A₁ = {0,3}`). The concrete UV-coefficient
hypothesis on `vertexLeft` is still open (B62).
-/

namespace DISFact

open Filter MeasureTheory Set Topology

variable {nf : ℕ} {th : QCDTheory}

/-- **[R.15a.3.p3.h5f] Composition of momentum substitutions is associative** ([RG.11.d1]). -/
theorem GE.MomSub.comp_assoc {Γ : CutGraph nf} (σ τ κ : GE.MomSub Γ) :
    (σ.comp τ).comp κ = σ.comp (τ.comp κ) := by
  funext j k
  simp only [GE.MomSub.comp, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  congr 1 <;> exact Finset.sum_comm

/-- **[R.15a.3.p3.h5g] Nested hard-part substitutions:** if the inflow loops [RG.11.d3] of `A₀`
are inflow loops of `A₁`, then `hardSub A₁ ∘ hardSub A₀ = hardSub A₁` [RG.11.d4] (the collinear
projection is idempotent). -/
theorem hardSub_comp_hardSub_of_subset {Γ : CutGraph nf} (ρ : GE.MomentumRouting Γ)
    (A₀ A₁ : Finset (Fin Γ.g.nV)) (h : inflowLoops ρ A₀ ⊆ inflowLoops ρ A₁) :
    (hardSub ρ A₁).comp (hardSub ρ A₀) = hardSub ρ A₁ := by
  funext j k
  simp only [GE.MomSub.comp, hardSub]
  simp only [apply_ite GE.CompScale.plus, apply_ite GE.CompScale.minus,
    apply_ite GE.CompScale.perp, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  by_cases hjk : j = k
  · subst hjk
    by_cases h1 : j ∈ inflowLoops ρ A₁
    · by_cases h0 : j ∈ inflowLoops ρ A₀ <;> simp [h1, h0, GE.CompScale.collinear]
    · have h0 : j ∉ inflowLoops ρ A₀ := fun h0 => h1 (h h0)
      simp [h1, h0]
  · simp [hjk]

/-- **[R.15a.3.p3.h5h] Congruence of one UV subtraction value by UV coefficients, almost
everywhere:** [R.15a.3.p3.h5e] with the UV-coefficient hypothesis only for almost every pinned
`b` [GE.E31a] and almost every `l⁺` (the points `ℓ = withHard u b l⁺ 0` that [R.15a.d1a] integrates
over). At the measure-zero `l⁺` where a hard denominator vanishes at `η = 0` for every `l_T²`, the
`i0 → 0⁺` limit of [GE.E30a] need not exist (B62, "Cancellation lemma in Lean"). -/
theorem uvSubValueD_congr_of_tendsto_ae (D : DimReg) {Γ : CutGraph th.nf} {t t' : GE.Term Γ}
    (u : Fin Γ.g.loops) (hμ : t.kin.μ = t'.kin.μ) (hpin : ∀ k, GE.pinPlus t k = GE.pinPlus t' k)
    (hbar : ∀ᵐ b ∂(GE.pinMeasure fun k : {k // k ≠ u} => GE.pinPlus t k.1), ∀ᵐ lp : ℝ,
      ∃ L A : ℂ → ℂ,
        (∀ ε, Tendsto (GE.uvBarInput t u (GE.withHard u b lp 0) ε) atTop (𝓝 (L ε))) ∧
        (∀ ε, Tendsto (fun s : ℝ => (s : ℂ) * (GE.uvBarInput t u (GE.withHard u b lp 0) ε s - L ε))
          atTop (𝓝 (A ε))) ∧
        ∀ ε, Tendsto (fun s : ℝ => (s : ℂ) * (GE.uvBarInput t u (GE.withHard u b lp 0) ε s -
          GE.uvBarInput t' u (GE.withHard u b lp 0) ε s)) atTop (𝓝 0))
    (ε : ℂ) :
    uvSubValueD D t u ε = uvSubValueD D t' u ε := by
  have hpin' : (fun k : {k // k ≠ u} => GE.pinPlus t k.1) =
      fun k : {k // k ≠ u} => GE.pinPlus t' k.1 := funext fun k => hpin k.1
  simp only [uvSubValueD]
  rw [← hμ, ← hpin']
  refine congrArg (fun z => (2 * Real.pi : ℂ) ^ (2 * ε) * z) (integral_congr_ae ?_)
  filter_upwards [hbar] with b hb
  refine integral_congr_ae ?_
  filter_upwards [hb] with lp hlp
  obtain ⟨L, A, h1, h2, h3⟩ := hlp
  have key : ∀ μ ε s, uvSubtraction (GE.uvBarInput t u (GE.withHard u b lp 0)) μ ε s =
      uvSubtraction (GE.uvBarInput t' u (GE.withHard u b lp 0)) μ ε s :=
    fun μ ε s => uvSubtraction_congr_of_tendsto h1 h2 h3 μ ε s
  simp only [key]

/-- **[R.15a.3.p3.h5i] Substitutions kept by the approximation:** every term of [RG.11.d8]
`approxTerm A t` has the vertex and line substitutions of the momentum projection [RG.11.d5]
`momProj A t`. -/
theorem approxTerm_support_subs {Γ : CutGraph nf} (A : Finset (Fin Γ.g.nV)) (t : GE.Term Γ) :
    ∀ u ∈ (approxTerm A t).support, u.vsub = (momProj A t).vsub ∧ u.lsub = (momProj A t).lsub := by
  set P : Set (GE.Term Γ) := {u | u.vsub = (momProj A t).vsub ∧ u.lsub = (momProj A t).lsub}
    with hP
  have hmem : approxTerm A t ∈ Finsupp.supported ℂ ℂ P := by
    unfold approxTerm
    split
    · exact Finsupp.single_mem_supported ℂ _ (by simp [hP, addPair, kGluonsExcept, onShellHard])
    · split_ifs
      · exact Submodule.sum_mem _ fun _ _ => Submodule.sum_mem _ fun _ _ =>
          Finsupp.single_mem_supported ℂ _ (by simp [hP, addPair, kGluonsExcept, onShellHard])
      · exact Finsupp.single_mem_supported ℂ _ (by simp [hP, kGluonsExcept, onShellHard])
    · exact Finsupp.single_mem_supported ℂ _ (by simp [hP, kGluonsExcept, onShellHard])
  intro u hu
  exact (Finsupp.mem_supported ℂ _).mp hmem hu

/-- **[R.15a.3.p3.h5j] Nested approximation away from `A₁`** (B62, cancellation lemma, step 1):
for `A₀ ⊆ A₁` with nested inflow loops, a term `t₂` of `approxTerm A₁ t₀` (`t₀` a term of
`approxTerm A₀ b`) and a term `t₁` of `approxTerm A₁ b` have the same substitution at every vertex
outside `A₁` and on every line with both ends outside `A₁`. They can differ only at `A₁ \ A₀`, on
the lines with an end in `A₁`, and in the pair projection ([RG.11.d7]). -/
theorem approxTerm_nested_subs {Γ : CutGraph nf} {A₀ A₁ : Finset (Fin Γ.g.nV)}
    {b t₀ t₁ t₂ : GE.Term Γ} (hA : A₀ ⊆ A₁)
    (hI : inflowLoops b.route A₀ ⊆ inflowLoops b.route A₁)
    (h₀ : t₀ ∈ (approxTerm A₀ b).support) (h₁ : t₁ ∈ (approxTerm A₁ b).support)
    (h₂ : t₂ ∈ (approxTerm A₁ t₀).support) :
    (∀ v ∉ A₁, t₂.vsub v = t₁.vsub v) ∧
      ∀ h, Γ.g.vtx h ∉ A₁ → Γ.g.vtx (Γ.g.pair h) ∉ A₁ → t₂.lsub h = t₁.lsub h := by
  obtain ⟨v0, l0⟩ := approxTerm_support_subs A₀ b t₀ h₀
  obtain ⟨v1, l1⟩ := approxTerm_support_subs A₁ b t₁ h₁
  obtain ⟨v2, l2⟩ := approxTerm_support_subs A₁ t₀ t₂ h₂
  have r0 := (approxTerm_support_fields A₀ b t₀ h₀).1
  have hc : (hardSub b.route A₁).comp (hardSub b.route A₀) = hardSub b.route A₁ :=
    hardSub_comp_hardSub_of_subset _ _ _ hI
  refine ⟨fun v hv => ?_, fun h h1 h2 => ?_⟩
  · have hv0 : v ∉ A₀ := fun h => hv (hA h)
    rw [v2, v1, congrFun (show (momProj A₁ t₀).vsub = _ from rfl) v]
    simp only [momProj, hv, hv0, if_false, r0, v0]
    rw [← GE.MomSub.comp_assoc, hc]
  · have h1a : Γ.g.vtx h ∉ A₀ := fun hm => h1 (hA hm)
    have h2a : Γ.g.vtx (Γ.g.pair h) ∉ A₀ := fun hm => h2 (hA hm)
    rw [l2, l1]
    simp only [momProj, h1, h2, h1a, h2a, not_false_eq_true, and_self, if_true, r0, l0]
    rw [← GE.MomSub.comp_assoc, hc]

/-- **[R.15a.3.p3.h5k] The `T₁`/`T₀T₁` UV subtraction values agree by UV coefficients:** for
`t₁ ∈ approxTerm A₁ b` and `t₂ ∈ approxTerm A₁ t₀`, `t₀ ∈ approxTerm A₀ b`, the scale and pinned plus
components agree ([RG.11.d13c]), so [R.15a.3.p3.h5h] needs only the UV-coefficient hypothesis:
the cancellation lemma (B62, lead ruling 2026-12-15) in the form cited at the h5b uses. -/
theorem uvSubValueD_nested_congr_of_tendsto_ae (D : DimReg) {Γ : CutGraph th.nf}
    {A₀ A₁ : Finset (Fin Γ.g.nV)} {b t₀ t₁ t₂ : GE.Term Γ}
    (h₀ : t₀ ∈ (approxTerm A₀ b).support) (h₁ : t₁ ∈ (approxTerm A₁ b).support)
    (h₂ : t₂ ∈ (approxTerm A₁ t₀).support) (u : Fin Γ.g.loops)
    (hbar : ∀ᵐ b ∂(GE.pinMeasure fun k : {k // k ≠ u} => GE.pinPlus t₁ k.1), ∀ᵐ lp : ℝ,
      ∃ L A : ℂ → ℂ,
        (∀ ε, Tendsto (GE.uvBarInput t₁ u (GE.withHard u b lp 0) ε) atTop (𝓝 (L ε))) ∧
        (∀ ε, Tendsto (fun s : ℝ => (s : ℂ) * (GE.uvBarInput t₁ u (GE.withHard u b lp 0) ε s - L ε))
          atTop (𝓝 (A ε))) ∧
        ∀ ε, Tendsto (fun s : ℝ => (s : ℂ) * (GE.uvBarInput t₁ u (GE.withHard u b lp 0) ε s -
          GE.uvBarInput t₂ u (GE.withHard u b lp 0) ε s)) atTop (𝓝 0))
    (ε : ℂ) :
    uvSubValueD D t₁ u ε = uvSubValueD D t₂ u ε := by
  obtain ⟨r0, -, k0, -⟩ := approxTerm_support_fields A₀ b t₀ h₀
  obtain ⟨r1, -, k1, -⟩ := approxTerm_support_fields A₁ b t₁ h₁
  obtain ⟨r2, -, k2, -⟩ := approxTerm_support_fields A₁ t₀ t₂ h₂
  refine uvSubValueD_congr_of_tendsto_ae D u (by rw [k1, k2, k0]) (fun k => ?_) hbar ε
  simp only [GE.pinPlus, k1, k2, k0, r1, r2, r0]

/-- **[R.15a.3.p3.h5l] `T₁V` and `T₀T₁V` away from `{0, 3}`** on [R.15a.3.p3.h4r] `vertexLeft`:
[R.15a.3.p3.h5j] with `A₀ = {0}`, `A₁ = {0, 3}` ([R.15a.3.p3.h4z10]: all loops flow into `A₁`). The
two terms differ only at vertex `3`, on the lines `3`–`1`, `3`–`4`, `0`–`3`, `0`–`2`, and in the pair
projection (B62). -/
theorem vertexLeft_nested_subs (f : Fin th.nf) {b t₀ t₁ t₂ : GE.Term (CtGraphs.vertexLeft f)}
    (h₀ : t₀ ∈ (approxTerm {0} b).support) (h₁ : t₁ ∈ (approxTerm {0, 3} b).support)
    (h₂ : t₂ ∈ (approxTerm {0, 3} t₀).support) :
    (∀ v ∉ ({0, 3} : Finset (Fin 5)), t₂.vsub v = t₁.vsub v) ∧
      ∀ h, (CtGraphs.vertexLeft f).g.vtx h ∉ ({0, 3} : Finset (Fin 5)) →
        (CtGraphs.vertexLeft f).g.vtx ((CtGraphs.vertexLeft f).g.pair h) ∉ ({0, 3} : Finset (Fin 5)) →
        t₂.lsub h = t₁.lsub h :=
  approxTerm_nested_subs (Finset.singleton_subset_iff.mpr (by simp))
    (by rw [CtGraphs.inflowLoops_vertexLeft_targetVertex]; exact Finset.subset_univ _) h₀ h₁ h₂

end DISFact
