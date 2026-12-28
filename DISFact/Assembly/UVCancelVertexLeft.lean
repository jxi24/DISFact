import DISFact.Assembly.UVCancelTwo
import DISFact.Assembly.UVSkeleton
import DISFact.Assembly.UVSkeletonQ
import DISFact.Graphs.PairChainNest
import DISFact.Graphs.RegionMatPoly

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
`i0 → 0⁺` limit of [GE.E30a] need not exist (B62, "Cancellation lemma in Lean"). The limits are asked
only for `Re ε < 1`, the range of the [GE.E30a] continuation (decided by lead, B62 "After #194" (A)). -/
theorem uvSubValueD_congr_of_tendsto_ae (D : DimReg) {Γ : CutGraph th.nf} {t t' : GE.Term Γ}
    (u : Fin Γ.g.loops) (hμ : t.kin.μ = t'.kin.μ) (hpin : ∀ k, GE.pinPlus t k = GE.pinPlus t' k)
    (hbar : ∀ᵐ b ∂(GE.pinMeasure fun k : {k // k ≠ u} => GE.pinPlus t k.1), ∀ᵐ lp : ℝ,
      ∃ L A : ℂ → ℂ,
        (∀ ε : ℂ, ε.re < 1 → Tendsto (GE.uvBarInput t u (GE.withHard u b lp 0) ε) atTop (𝓝 (L ε))) ∧
        (∀ ε : ℂ, ε.re < 1 → Tendsto (fun s : ℝ => (s : ℂ) * (GE.uvBarInput t u (GE.withHard u b lp 0) ε s - L ε))
          atTop (𝓝 (A ε))) ∧
        ∀ ε : ℂ, ε.re < 1 → Tendsto (fun s : ℝ => (s : ℂ) * (GE.uvBarInput t u (GE.withHard u b lp 0) ε s -
          GE.uvBarInput t' u (GE.withHard u b lp 0) ε s)) atTop (𝓝 0))
    (ε : ℂ) (hε : ε.re < 1) :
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
  have key : ∀ μ s, uvSubtraction (GE.uvBarInput t u (GE.withHard u b lp 0)) μ ε s =
      uvSubtraction (GE.uvBarInput t' u (GE.withHard u b lp 0)) μ ε s :=
    fun μ s => uvSubtraction_congr_of_tendsto_re_lt_one h1 h2 h3 μ hε s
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
the cancellation lemma (B62, lead ruling 2026-12-15) in the form cited at the h5b uses. `hbar` and the
conclusion are for `Re ε < 1` (decided by lead: (A), B62 "After #194"). -/
theorem uvSubValueD_nested_congr_of_tendsto_ae (D : DimReg) {Γ : CutGraph th.nf}
    {A₀ A₁ : Finset (Fin Γ.g.nV)} {b t₀ t₁ t₂ : GE.Term Γ}
    (h₀ : t₀ ∈ (approxTerm A₀ b).support) (h₁ : t₁ ∈ (approxTerm A₁ b).support)
    (h₂ : t₂ ∈ (approxTerm A₁ t₀).support) (u : Fin Γ.g.loops)
    (hbar : ∀ᵐ b ∂(GE.pinMeasure fun k : {k // k ≠ u} => GE.pinPlus t₁ k.1), ∀ᵐ lp : ℝ,
      ∃ L A : ℂ → ℂ,
        (∀ ε : ℂ, ε.re < 1 → Tendsto (GE.uvBarInput t₁ u (GE.withHard u b lp 0) ε) atTop (𝓝 (L ε))) ∧
        (∀ ε : ℂ, ε.re < 1 → Tendsto (fun s : ℝ => (s : ℂ) * (GE.uvBarInput t₁ u (GE.withHard u b lp 0) ε s - L ε))
          atTop (𝓝 (A ε))) ∧
        ∀ ε : ℂ, ε.re < 1 → Tendsto (fun s : ℝ => (s : ℂ) * (GE.uvBarInput t₁ u (GE.withHard u b lp 0) ε s -
          GE.uvBarInput t₂ u (GE.withHard u b lp 0) ε s)) atTop (𝓝 0))
    (ε : ℂ) (hε : ε.re < 1) :
    uvSubValueD D t₁ u ε = uvSubValueD D t₂ u ε := by
  obtain ⟨r0, -, k0, -⟩ := approxTerm_support_fields A₀ b t₀ h₀
  obtain ⟨r1, -, k1, -⟩ := approxTerm_support_fields A₁ b t₁ h₁
  obtain ⟨r2, -, k2, -⟩ := approxTerm_support_fields A₁ t₀ t₂ h₂
  refine uvSubValueD_congr_of_tendsto_ae D u (by rw [k1, k2, k0]) (fun k => ?_) hbar ε hε
  simp only [GE.pinPlus, k1, k2, k0, r1, r2, r0]

/-- **[R.15a.3.p3.h5l] `T₁V` and `T₀T₁V` away from `{0, 3}`** on [R.15a.3.p3.h4r] `vertexLeftQ a f`:
[R.15a.3.p3.h5j] with `A₀ = {0}`, `A₁ = {0, 3}` ([R.15a.3.p3.h4z10]: all loops flow into `A₁`). The
two terms differ only at vertex `3`, on the lines `3`–`1`, `3`–`4`, and in the pair projection
(B62; the lines `0`–`3`, `0`–`2` keep their momenta in both terms, [R.15a.3.p3.h5s]). -/
theorem vertexLeftQ_nested_subs (a : Bool) (f : Fin th.nf)
    {b t₀ t₁ t₂ : GE.Term (CtGraphs.vertexLeftQ a f)}
    (h₀ : t₀ ∈ (approxTerm {0} b).support) (h₁ : t₁ ∈ (approxTerm {0, 3} b).support)
    (h₂ : t₂ ∈ (approxTerm {0, 3} t₀).support) :
    (∀ v ∉ ({0, 3} : Finset (Fin 5)), t₂.vsub v = t₁.vsub v) ∧
      ∀ h, (CtGraphs.vertexLeftQ a f).g.vtx h ∉ ({0, 3} : Finset (Fin 5)) →
        (CtGraphs.vertexLeftQ a f).g.vtx ((CtGraphs.vertexLeftQ a f).g.pair h) ∉ ({0, 3} : Finset (Fin 5)) →
        t₂.lsub h = t₁.lsub h :=
  approxTerm_nested_subs (Finset.singleton_subset_iff.mpr (by simp))
    (by rw [CtGraphs.inflowLoops_vertexLeftQ_targetVertex]; exact Finset.subset_univ _) h₀ h₁ h₂

/-- **[R.15a.3.p3.h5l]** [R.15a.3.p3.h5l] at `a = false` (wrapper until the consumers use
`vertexLeftQ`). -/
theorem vertexLeft_nested_subs (f : Fin th.nf) {b t₀ t₁ t₂ : GE.Term (CtGraphs.vertexLeft f)}
    (h₀ : t₀ ∈ (approxTerm {0} b).support) (h₁ : t₁ ∈ (approxTerm {0, 3} b).support)
    (h₂ : t₂ ∈ (approxTerm {0, 3} t₀).support) :
    (∀ v ∉ ({0, 3} : Finset (Fin 5)), t₂.vsub v = t₁.vsub v) ∧
      ∀ h, (CtGraphs.vertexLeft f).g.vtx h ∉ ({0, 3} : Finset (Fin 5)) →
        (CtGraphs.vertexLeft f).g.vtx ((CtGraphs.vertexLeft f).g.pair h) ∉ ({0, 3} : Finset (Fin 5)) →
        t₂.lsub h = t₁.lsub h :=
  vertexLeftQ_nested_subs false f h₀ h₁ h₂

/-! ### The frame of [GE.E30a] (cancellation lemma, factor level) -/

section Frame

variable {Γ : CutGraph nf} {t₁ t₂ : GE.Term Γ}

/-- **[R.15a.3.p3.h5m1] The cut-line data of [GE.E14]** (propagator momentum, plus and transverse
coefficients, on-shell target) agree for two terms with the same kinematics and routing and the same
`lsub` on the cut lines [GE.E14f]. -/
theorem cutLine_data_congr (hk : t₂.kin = t₁.kin) (hr : t₂.route = t₁.route)
    (hl : ∀ h ∈ GE.cutReps (Γ := Γ), t₂.lsub h = t₁.lsub h) (i : Fin (GE.cutReps (Γ := Γ)).length) :
    (∀ L, t₂.propMom ((GE.cutReps (Γ := Γ)).get i) L = t₁.propMom ((GE.cutReps (Γ := Γ)).get i) L) ∧
    (∀ k, GE.plusCoeff t₂ k ((GE.cutReps (Γ := Γ)).get i) =
      GE.plusCoeff t₁ k ((GE.cutReps (Γ := Γ)).get i)) ∧
    (∀ dir, GE.ltCoeff t₂ dir ((GE.cutReps (Γ := Γ)).get i) =
      GE.ltCoeff t₁ dir ((GE.cutReps (Γ := Γ)).get i)) ∧
    ∀ dir lsq L, GE.cutTarget t₂ dir lsq L ((GE.cutReps (Γ := Γ)).get i) =
      GE.cutTarget t₁ dir lsq L ((GE.cutReps (Γ := Γ)).get i) := by
  have hP : ∀ L, t₂.propMom ((GE.cutReps (Γ := Γ)).get i) L =
      t₁.propMom ((GE.cutReps (Γ := Γ)).get i) L := fun L => by
    simp only [GE.Term.propMom, hk, hr, hl _ (List.get_mem _ _)]
  have hLT : ∀ dir, GE.ltCoeff t₂ dir ((GE.cutReps (Γ := Γ)).get i) =
      GE.ltCoeff t₁ dir ((GE.cutReps (Γ := Γ)).get i) := fun dir => by
    simp only [GE.ltCoeff, hP]
  refine ⟨hP, fun k => by simp only [GE.plusCoeff, hP], hLT, fun dir lsq L => ?_⟩
  simp only [GE.cutTarget, hLT, hk, hr]

/-- **[R.15a.3.p3.h5m1b]** The photon momentum read by a cut line [GE.E14u] agrees for two terms with the same
kinematics, hard cut line and `leadingPower` (B126 (B)). -/
theorem cutTerm_kin_congr (hk : t₂.kin = t₁.kin) (hlp : t₂.leadingPower = t₁.leadingPower)
    (hO : GE.hardCutOf t₂ = GE.hardCutOf t₁) (i : Fin (GE.cutReps (Γ := Γ)).length) :
    (GE.cutTerm t₂ i).kin = (GE.cutTerm t₁ i).kin := by
  have hF : t₂.factorTerm.kin = t₁.factorTerm.kin := by simp only [GE.Term.factorTerm, hk, hlp]
  simp only [GE.cutTerm, hO, hk, hF]

/-- **[R.15a.3.p3.h5m2] Solve loops, hard cut line and cut Jacobian** ([GE.E14g], [GE.E14n],
[GE.E14a]) agree under the hypotheses of [R.15a.3.p3.h5m1] and equal `hardPlus`. Old → new (B126 (B), project lead
2026-12-23): hypothesis `hlp` added, since [GE.E14a] reads the factor photon on the cut lines off the hard one [GE.E14u]. -/
theorem cutFrame_congr (hk : t₂.kin = t₁.kin) (hr : t₂.route = t₁.route)
    (hp : t₂.hardPlus = t₁.hardPlus) (hl : ∀ h ∈ GE.cutReps (Γ := Γ), t₂.lsub h = t₁.lsub h)
    (hlp : t₂.leadingPower = t₁.leadingPower) :
    GE.solveLoops t₂ = GE.solveLoops t₁ ∧ GE.cutMat t₂ = GE.cutMat t₁ ∧
      GE.hardCut t₂ = GE.hardCut t₁ ∧ GE.cutJac t₂ = GE.cutJac t₁ := by
  have hC : GE.coordLoop t₂ = GE.coordLoop t₁ := by
    funext h; simp only [GE.coordLoop, hr]
  have hSt : GE.solveStep t₂ = GE.solveStep t₁ := by
    funext a b h; simp only [GE.solveStep, hC, hr]
  have hG : GE.solveLoopsGreedy t₂ = GE.solveLoopsGreedy t₁ := by
    simp only [GE.solveLoopsGreedy, hC, hSt]
  have hMt : GE.solveMat t₂ = GE.solveMat t₁ := by
    funext l a b; simp only [GE.solveMat, hr]
  have hCa : GE.solveCands t₂ = GE.solveCands t₁ := by
    simp only [GE.solveCands, hr]
  have hS : GE.solveLoops t₂ = GE.solveLoops t₁ := by
    rw [GE.solveLoops, GE.solveLoops, hG, hMt, hCa]
  have hM : GE.cutMat t₂ = GE.cutMat t₁ := by
    funext a b; simp only [GE.cutMat, hS, hr]
  have hH : GE.hardCut t₂ = GE.hardCut t₁ := by
    funext k
    simp only [GE.hardCut, fun i => (cutLine_data_congr hk hr hl i).2.1 k, hr]
  refine ⟨hS, hM, hH, ?_⟩
  funext L
  have hO : GE.hardCutOf t₂ = GE.hardCutOf t₁ := by simp only [GE.hardCutOf, hH, hp]
  simp only [GE.cutJac, hO, hM, hr, cutTerm_kin_congr hk hlp hO]

/-- **[R.15a.3.p3.h5m4]** The cut data in `(ℓ⁻, ℓ_T)` ([GE.E15m2], [GE.E15m5]) agree under the
hypotheses of [R.15a.3.p3.h5m2] (B99 (A), 4-d side; `hlp` added for B126 (B)). -/
theorem cutFrameMinus_congr (hk : t₂.kin = t₁.kin) (hr : t₂.route = t₁.route)
    (hp : t₂.hardPlus = t₁.hardPlus) (hl : ∀ h ∈ GE.cutReps (Γ := Γ), t₂.lsub h = t₁.lsub h)
    (hlp : t₂.leadingPower = t₁.leadingPower) :
    (∀ (i : Fin (GE.cutReps (Γ := Γ)).length) dir lsq L,
      GE.cutTargetPlus t₂ dir lsq L ((GE.cutReps (Γ := Γ)).get i) =
        GE.cutTargetPlus t₁ dir lsq L ((GE.cutReps (Γ := Γ)).get i)) ∧
      GE.hardCutOf t₂ = GE.hardCutOf t₁ ∧ GE.cutJacMinus t₂ = GE.cutJacMinus t₁ := by
  obtain ⟨-, hM, hH, -⟩ := cutFrame_congr hk hr hp hl hlp
  have hO : GE.hardCutOf t₂ = GE.hardCutOf t₁ := by simp only [GE.hardCutOf, hH, hp]
  refine ⟨fun i dir lsq L => ?_, hO, ?_⟩
  · simp only [GE.cutTargetPlus, fun d => (cutLine_data_congr hk hr hl i).2.2.1 d, hr, hk]
  · funext L
    simp only [GE.cutJacMinus, hO, hM, hr, cutTerm_kin_congr hk hlp hO]
    rfl

/-- **[R.15a.3.p3.h5m3] Transport of [LF.27a] along equal free-loop predicates:** the virtual-loop
value over `{j // c₂ j = false}` of a function read through the identification with
`{j // c₁ j = false}` is the value over the latter, when `c₂ = c₁` and the damping sets agree. -/
theorem minusValue_subtype_congr {n : ℕ} {c₁ c₂ : Fin n → Bool} (hc : ∀ j, c₂ j = c₁ j)
    (S₁ : {j // c₁ j = false} → Bool) (S₂ : {j // c₂ j = false} → Bool)
    (hS : ∀ j : {j // c₂ j = false}, S₂ j = S₁ ⟨j.1, (hc j.1).symm.trans j.2⟩)
    (G : ({j // c₁ j = false} → ℝ) → ℂ) :
    LF.minusValue S₂ (fun m => G fun j => m ⟨j.1, (hc j.1).trans j.2⟩) = LF.minusValue S₁ G := by
  obtain rfl : c₂ = c₁ := funext hc
  obtain rfl : S₂ = S₁ := funext hS
  rfl

/-- **[R.15a.3.p3.h5m] The frame of [GE.E30a] reads the line substitutions only on the cut
lines:** for two terms with the same kinematics, routing and `hardPlus`, and the same `lsub` on the
cut lines [GE.E14f], the free loops, the cut Jacobian [GE.E15m5] and the on-shell hard kinematics
[GE.E15m6] agree ([R.15a.3.p3.h5m1]–[R.15a.3.p3.h5m3]), so `uvBarPoint t₂` [GE.E30b] (hence every shell of
[GE.E30a]) is `t₁`'s frame around `t₂`'s pre-integrand [GE.E26]. Old → new (B99 (A), 4-d side): the frame of [GE.E14a], [GE.E14m] → that of
[GE.E15m5], [GE.E15m6], as in [GE.E30b]. -/
theorem uvBarPoint_eq_frame (hk : t₂.kin = t₁.kin) (hr : t₂.route = t₁.route)
    (hp : t₂.hardPlus = t₁.hardPlus) (hl : ∀ h ∈ GE.cutReps (Γ := Γ), t₂.lsub h = t₁.lsub h)
    (hlp : t₂.leadingPower = t₁.leadingPower)
    (u : Fin Γ.g.loops) (ℓ : LoopMomenta Γ) (ε : ℂ) (lsq : ℝ) (v : EuclideanSpace ℝ (Fin 2))
    (η : ℝ) :
    GE.uvBarPoint t₂ u ℓ ε lsq v η =
      ((2 * Real.pi : ℂ) ^ (4 * Γ.g.loops))⁻¹ *
        (GE.cutJacMinus t₁ (Function.update ℓ u ((ℓ u).1, v)) : ℂ) *
        LF.minusValue (GE.virtFree t₁) fun m : GE.FreeLoop t₁ → ℝ =>
          ((GE.hardMapMinus t₁ (Pi.single u 1) lsq (Function.update ℓ u ((ℓ u).1, v)) m).2 : ℂ) *
            GE.preIntegrandD t₂ ⟨Pi.single u 1,
              (GE.hardMapMinus t₁ (Pi.single u 1) lsq (Function.update ℓ u ((ℓ u).1, v)) m).1, lsq,
              true⟩ η (4 - 2 * ε) := by
  obtain ⟨hS, hMat, hH, -⟩ := cutFrame_congr hk hr hp hl hlp
  obtain ⟨-, hO, hJ⟩ := cutFrameMinus_congr hk hr hp hl hlp
  have hU := cutTerm_kin_congr hk hlp hO
  have hT : ∀ (i : Fin (GE.cutReps (Γ := Γ)).length) dir lsq L,
      GE.cutTargetPlus (GE.cutTerm t₂ i) dir lsq L ((GE.cutReps (Γ := Γ)).get i) =
        GE.cutTargetPlus (GE.cutTerm t₁ i) dir lsq L ((GE.cutReps (Γ := Γ)).get i) := fun i =>
    (cutFrameMinus_congr (t₁ := GE.cutTerm t₁ i) (t₂ := GE.cutTerm t₂ i) (hU i) hr hp hl hlp).1 i
  have hD := cutLine_data_congr hk hr hl
  have hHC : GE.hardCutOf t₂ = GE.hardCutOf t₁ := by unfold GE.hardCutOf; rw [hH, hp]
  have hFL : ∀ j, GE.cutLoop t₂ j = GE.cutLoop t₁ j := fun j => by simp only [GE.cutLoop, hS]
  have hFP : ∀ (ℓ : LoopMomenta Γ) (m : GE.FreeLoop t₂ → ℝ), GE.freePartMinus t₂ ℓ m =
      GE.freePartMinus t₁ ℓ (fun j => m ⟨j.1, (hFL j.1).trans j.2⟩) := by
    intro ℓ m; funext j; simp only [GE.freePartMinus, hFL]
  have hCS : ∀ dir lsq (ℓ : LoopMomenta Γ) (m : GE.FreeLoop t₂ → ℝ), GE.cutSolvePlus t₂ dir lsq ℓ m =
      GE.cutSolvePlus t₁ dir lsq ℓ (fun j => m ⟨j.1, (hFL j.1).trans j.2⟩) := by
    intro dir lsq ℓ m
    simp only [GE.cutSolvePlus, hFP, hMat, hT, hO, hr, hU]
  have hA : ∀ dir lsq (ℓ : LoopMomenta Γ) (m : GE.FreeLoop t₂ → ℝ), GE.assembleMinusD t₂ dir lsq ℓ m =
      GE.assembleMinusD t₁ dir lsq ℓ (fun j => m ⟨j.1, (hFL j.1).trans j.2⟩) := by
    intro dir lsq ℓ m; funext j; simp only [GE.assembleMinusD, hFL, hS, hCS]
  have hFT : ∀ (i : Fin (GE.cutReps (Γ := Γ)).length) (L : GE.FullLoop Γ),
      t₂.factorTerm.propMom ((GE.cutReps (Γ := Γ)).get i) L =
        t₁.factorTerm.propMom ((GE.cutReps (Γ := Γ)).get i) L := by
    intro i L
    simp only [GE.Term.factorTerm, GE.Term.propMom, hk, hlp, hr, hl _ (List.get_mem _ _)]
  have hM : ∀ dir lsq (ℓ : LoopMomenta Γ) (m : GE.FreeLoop t₂ → ℝ), GE.hardMapMinus t₂ dir lsq ℓ m =
      GE.hardMapMinus t₁ dir lsq ℓ (fun j => m ⟨j.1, (hFL j.1).trans j.2⟩) := by
    intro dir lsq ℓ m
    simp only [GE.hardMapMinus, hA, hp, hH, fun i => (hD i).1, fun i => (hD i).2.1,
      fun i => (hD i).2.2.1, hFL, hS, hr, hFT]
  simp only [GE.uvBarPoint, hJ, hM]
  congr 1
  exact minusValue_subtype_congr hFL _ _ (fun j => by simp only [GE.virtFree, GE.tgtLoop, hr])
    (fun m => ((GE.hardMapMinus t₁ (Pi.single u 1) lsq (Function.update ℓ u ((ℓ u).1, v)) m).2 : ℂ) *
      GE.preIntegrandD t₂ ⟨Pi.single u 1,
        (GE.hardMapMinus t₁ (Pi.single u 1) lsq (Function.update ℓ u ((ℓ u).1, v)) m).1, lsq,
        true⟩ η (4 - 2 * ε))

end Frame

/-- **[R.15a.3.p3.h5n] The cut line of `vertexLeft`** is `4`–`2`: both ends of every cut line
[GE.E14f] of [R.15a.3.p3.h4r] lie outside `{0, 3}`. -/
theorem vertexLeft_cutReps_outside (f : Fin th.nf) :
    ∀ h ∈ GE.cutReps (Γ := CtGraphs.vertexLeft f),
      (CtGraphs.vertexLeft f).g.vtx h ∉ ({0, 3} : Finset (Fin 5)) ∧
        (CtGraphs.vertexLeft f).g.vtx ((CtGraphs.vertexLeft f).g.pair h) ∉
          ({0, 3} : Finset (Fin 5)) := by
  intro h hh
  simp only [GE.cutReps, List.mem_filter, List.mem_finRange, true_and] at hh
  fin_cases h <;> simp_all [GE.Canon.isCut] <;> decide

/-- **[R.15a.3.p3.h5o] `T₁V` and `T₀T₁V` share the frame of [GE.E30a]:** for the terms of
[R.15a.3.p3.h5k] on `vertexLeft` (`A₀ = {0}`, `A₁ = {0, 3}`), `uvBarPoint t₂` [GE.E30b] is `t₁`'s frame
(cut Jacobian, free loops, on-shell hard kinematics) around `t₂`'s pre-integrand
([R.15a.3.p3.h5m], [R.15a.3.p3.h5l], [R.15a.3.p3.h5n]). The concrete hypothesis of
[R.15a.3.p3.h5k] is therefore a statement about `preIntegrandD t₁ − preIntegrandD t₂` at common
momenta. -/
theorem vertexLeft_uvBarPoint_frame (f : Fin th.nf) {b t₀ t₁ t₂ : GE.Term (CtGraphs.vertexLeft f)}
    (h₀ : t₀ ∈ (approxTerm {0} b).support) (h₁ : t₁ ∈ (approxTerm {0, 3} b).support)
    (h₂ : t₂ ∈ (approxTerm {0, 3} t₀).support) (u : Fin (CtGraphs.vertexLeft f).g.loops)
    (ℓ : LoopMomenta (CtGraphs.vertexLeft f)) (ε : ℂ) (lsq : ℝ) (v : EuclideanSpace ℝ (Fin 2))
    (η : ℝ) :
    GE.uvBarPoint t₂ u ℓ ε lsq v η =
      ((2 * Real.pi : ℂ) ^ (4 * (CtGraphs.vertexLeft f).g.loops))⁻¹ *
        (GE.cutJacMinus t₁ (Function.update ℓ u ((ℓ u).1, v)) : ℂ) *
        LF.minusValue (GE.virtFree t₁) fun m : GE.FreeLoop t₁ → ℝ =>
          ((GE.hardMapMinus t₁ (Pi.single u 1) lsq (Function.update ℓ u ((ℓ u).1, v)) m).2 : ℂ) *
            GE.preIntegrandD t₂ ⟨Pi.single u 1,
              (GE.hardMapMinus t₁ (Pi.single u 1) lsq (Function.update ℓ u ((ℓ u).1, v)) m).1, lsq,
              true⟩ η (4 - 2 * ε) := by
  obtain ⟨r0, -, k0, -⟩ := approxTerm_support_fields {0} b t₀ h₀
  obtain ⟨r1, p1, k1, -⟩ := approxTerm_support_fields {0, 3} b t₁ h₁
  obtain ⟨r2, p2, k2, -⟩ := approxTerm_support_fields {0, 3} t₀ t₂ h₂
  have hsub := vertexLeft_nested_subs f h₀ h₁ h₂
  refine uvBarPoint_eq_frame (by rw [k2, k1, k0]) (by rw [r2, r1, r0]) ?_
    (fun h hh => hsub.2 h (vertexLeft_cutReps_outside f h hh).1
      (vertexLeft_cutReps_outside f h hh).2)
    (by rw [approxTerm_support_leadingPower {0, 3} t₀ t₂ h₂,
      approxTerm_support_leadingPower {0, 3} b t₁ h₁]) u ℓ ε lsq v η
  rw [p2, p1]
  exact targetLoop_congr_route r0

/-! ### The two region terms on `vertexLeft` explicitly -/

/-- **[R.15a.3.p3.h5p] Quark attachments on `vertexLeftQ a f`** ([RG.11.d9], both flavours,
route (Q)): `A₀ = {0}` has the target ends `0` (line `0`–`3`, left) and `1` (line `0`–`2`, right);
`A₁ = {0, 3}` has `2` (line `3`–`1`, left) and `1` (right). The gluon end `4` of `A₁` is not
quark-like. -/
theorem vertexLeftQ_quarkAttach (a : Bool) (f : Fin th.nf) :
    quarkAttach (CtGraphs.vertexLeftQ a f) {0} true = {0} ∧
      quarkAttach (CtGraphs.vertexLeftQ a f) {0} false = {1} ∧
      quarkAttach (CtGraphs.vertexLeftQ a f) {0, 3} true = {2} ∧
      quarkAttach (CtGraphs.vertexLeftQ a f) {0, 3} false = {1} := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext h <;> fin_cases h <;>
    simp only [quarkAttach, Finset.mem_filter, CutGraph.attachments, Finset.mem_univ, true_and,
      Finset.mem_singleton, Finset.mem_insert] <;>
    cases a <;> simp [CutGraph.isQuarkLike, FieldKind.dual]

/-- **[R.15a.3.p3.h5p]** [R.15a.3.p3.h5p] at `a = false` (wrapper until the consumers use
`vertexLeftQ`). -/
theorem vertexLeft_quarkAttach (f : Fin th.nf) :
    quarkAttach (CtGraphs.vertexLeft f) {0} true = {0} ∧
      quarkAttach (CtGraphs.vertexLeft f) {0} false = {1} ∧
      quarkAttach (CtGraphs.vertexLeft f) {0, 3} true = {2} ∧
      quarkAttach (CtGraphs.vertexLeft f) {0, 3} false = {1} :=
  vertexLeftQ_quarkAttach false f

/-- **[R.15a.3.p3.h5q] The region terms of `{0}` and `{0, 3}` on `vertexLeftQ a f`** (both flavours) are single terms
with coefficient `1` and the quark pair projections `.quark 0 1` resp. `.quark 2 1`
([RG.11.d8]). So the `Finsupp` coefficients of `T₁V` and `T₀T₁V` in `C_{0,3}` are `+1` and `−1`. -/
theorem vertexLeftQ_approxTerm (a : Bool) (f : Fin th.nf) (t : GE.Term (CtGraphs.vertexLeftQ a f)) :
    approxTerm {0} t = Finsupp.single
      (addPair (.quark 0 1) (kGluonsExcept {0} ∅ (onShellHard (momProj {0} t)))) 1 ∧
    approxTerm {0, 3} t = Finsupp.single
      (addPair (.quark 2 1) (kGluonsExcept {0, 3} ∅ (onShellHard (momProj {0, 3} t)))) 1 := by
  obtain ⟨h1, h2, h3, h4⟩ := vertexLeftQ_quarkAttach a f
  exact ⟨by simp only [approxTerm, h1, h2, Finset.toList_singleton],
    by simp only [approxTerm, h3, h4, Finset.toList_singleton]⟩

/-- **[R.15a.3.p3.h5q]** [R.15a.3.p3.h5q] at `a = false` (wrapper until the consumers use
`vertexLeftQ`). -/
theorem vertexLeft_approxTerm (f : Fin th.nf) (t : GE.Term (CtGraphs.vertexLeft f)) :
    approxTerm {0} t = Finsupp.single
      (addPair (.quark 0 1) (kGluonsExcept {0} ∅ (onShellHard (momProj {0} t)))) 1 ∧
    approxTerm {0, 3} t = Finsupp.single
      (addPair (.quark 2 1) (kGluonsExcept {0, 3} ∅ (onShellHard (momProj {0, 3} t)))) 1 :=
  vertexLeftQ_approxTerm false f t

/-- **[R.15a.3.p3.h5r] The pair projections of `T₁V` and `T₀T₁V`** on `vertexLeftQ a f` (base term
without projection): `T₁V` carries `.quark 2 1` (at `A₁`'s ends), `T₀T₁V` keeps `.quark 0 1` (at the
target's ends, [RG.11.d7]). This is the pair-projection difference of [R.15a.3.p3.h5l]. -/
theorem vertexLeftQ_pairProj (a : Bool) (f : Fin th.nf)
    {b t₀ t₁ t₂ : GE.Term (CtGraphs.vertexLeftQ a f)}
    (hb : b.pairProj = []) (h₀ : t₀ ∈ (approxTerm {0} b).support)
    (h₁ : t₁ ∈ (approxTerm {0, 3} b).support) (h₂ : t₂ ∈ (approxTerm {0, 3} t₀).support) :
    t₁.pairProj = [.quark 2 1] ∧ t₂.pairProj = [.quark 0 1] := by
  have e₀ := (vertexLeftQ_approxTerm a f b).1
  have e₁ := (vertexLeftQ_approxTerm a f b).2
  have e₂ := (vertexLeftQ_approxTerm a f t₀).2
  rw [e₀, Finsupp.support_single_ne_zero _ one_ne_zero, Finset.mem_singleton] at h₀
  rw [e₁, Finsupp.support_single_ne_zero _ one_ne_zero, Finset.mem_singleton] at h₁
  rw [e₂, Finsupp.support_single_ne_zero _ one_ne_zero, Finset.mem_singleton] at h₂
  subst h₀ h₁ h₂
  have h0 : (addPair (.quark 0 1) (kGluonsExcept {0} ∅ (onShellHard (momProj {0} b)))).pairProj = [.quark 0 1] :=
    addPair_of_nil _ hb
  exact ⟨addPair_of_nil _ hb,
    (addPair_of_not_disjoint _ ((overlapsPair_of_single _ h0).trans (by cases a <;> rfl))).trans h0⟩

/-- **[R.15a.3.p3.h5r]** [R.15a.3.p3.h5r] at `a = false` (wrapper until the consumers use
`vertexLeftQ`). -/
theorem vertexLeft_pairProj (f : Fin th.nf) {b t₀ t₁ t₂ : GE.Term (CtGraphs.vertexLeft f)}
    (hb : b.pairProj = []) (h₀ : t₀ ∈ (approxTerm {0} b).support)
    (h₁ : t₁ ∈ (approxTerm {0, 3} b).support) (h₂ : t₂ ∈ (approxTerm {0, 3} t₀).support) :
    t₁.pairProj = [.quark 2 1] ∧ t₂.pairProj = [.quark 0 1] :=
  vertexLeftQ_pairProj false f hb h₀ h₁ h₂

/-- **[R.15a.3.p3.h5s] `T₀T₁V` from `T₁V` on `vertexLeftQ a f`** (base term without projection): the
two terms differ exactly by the extra target projection `hardSub {0}` at vertex `3` and on the lines
`3`–`1` (half-edges `2`, `6`) and `3`–`4` (`4`, `9`), and by the pair projection (`.quark 0 1` for
`.quark 2 1`, [R.15a.3.p3.h5r]). All other fields agree; in particular the lines `0`–`3`, `0`–`2`
keep their momenta in both terms. -/
theorem vertexLeftQ_nested_term (a : Bool) (f : Fin th.nf)
    {b t₀ t₁ t₂ : GE.Term (CtGraphs.vertexLeftQ a f)}
    (hb : b.pairProj = []) (h₀ : t₀ ∈ (approxTerm {0} b).support)
    (h₁ : t₁ ∈ (approxTerm {0, 3} b).support) (h₂ : t₂ ∈ (approxTerm {0, 3} t₀).support) :
    t₂ = { t₁ with
      vsub := fun v => if v = 3 then (hardSub b.route {0}).comp (t₁.vsub v) else t₁.vsub v
      lsub := fun h => if h ∈ ({2, 4, 6, 9} : Finset (Fin (CtGraphs.vertexLeftQ a f).g.nH)) then
        (hardSub b.route {0}).comp (t₁.lsub h) else t₁.lsub h
      pairProj := [.quark 0 1] } := by
  have hc := hardSub_comp_hardSub_of_subset b.route {0} {0, 3}
    (by rw [CtGraphs.inflowLoops_vertexLeftQ_targetVertex]; exact Finset.subset_univ _)
  have e₀ := (vertexLeftQ_approxTerm a f b).1
  have e₁ := (vertexLeftQ_approxTerm a f b).2
  have e₂ := (vertexLeftQ_approxTerm a f t₀).2
  rw [e₀, Finsupp.support_single_ne_zero _ one_ne_zero, Finset.mem_singleton] at h₀
  rw [e₁, Finsupp.support_single_ne_zero _ one_ne_zero, Finset.mem_singleton] at h₁
  rw [e₂, Finsupp.support_single_ne_zero _ one_ne_zero, Finset.mem_singleton] at h₂
  subst h₀ h₁ h₂
  simp only [addPair, kGluonsExcept, onShellHard, momProj, hb, targetLoop]
  congr 1
  · funext v; fin_cases v <;> simp [← GE.MomSub.comp_assoc, hc]
  · funext h; fin_cases h <;> simp [← GE.MomSub.comp_assoc, hc]
  · funext h; cases a <;> fin_cases h <;> simp [hardAttach, FieldKind.dual]

/-- **[R.15a.3.p3.h5s]** [R.15a.3.p3.h5s] at `a = false` (wrapper until the consumers use
`vertexLeftQ`). -/
theorem vertexLeft_nested_term (f : Fin th.nf) {b t₀ t₁ t₂ : GE.Term (CtGraphs.vertexLeft f)}
    (hb : b.pairProj = []) (h₀ : t₀ ∈ (approxTerm {0} b).support)
    (h₁ : t₁ ∈ (approxTerm {0, 3} b).support) (h₂ : t₂ ∈ (approxTerm {0, 3} t₀).support) :
    t₂ = { t₁ with
      vsub := fun v => if v = 3 then (hardSub b.route {0}).comp (t₁.vsub v) else t₁.vsub v
      lsub := fun h => if h ∈ ({2, 4, 6, 9} : Finset (Fin 12)) then
        (hardSub b.route {0}).comp (t₁.lsub h) else t₁.lsub h
      pairProj := [.quark 0 1] } :=
  vertexLeftQ_nested_term false f hb h₀ h₁ h₂

/-! ### The pre-integrands of the two terms (factor level) -/

/-- **[R.15a.3.p3.h5t] Unprojected chain of `vertexLeftQ a f`** ([GE.E24]): for a DIS term without
pair projection, the quark chain is `0, 2, 5, 7, 10` on `vertexLeft` (target → `3` → `1` → `4` → `2` →
target) and its fermion-flow reverse `1, 11, 8, 6, 3` (`pair` of the reversed list) on the antiquark
graph, where the chain starts at the `.quark` half-edge `1` of the target vertex. -/
theorem vertexLeftQ_openChain (a : Bool) (f : Fin th.nf) (t : GE.Term (CtGraphs.vertexLeftQ a f))
    (hp : t.pairProj = []) (hpdf : t.kin.pdf = none) :
    GE.openChain t = some (cond a [1, 11, 8, 6, 3] [0, 2, 5, 7, 10]) := by
  cases a <;>
  simp (config := {decide := true}) [GE.openChain, GE.hList, GE.walkQuark, GE.nextQuark,
    GE.findField, List.finRange_succ, List.find?, List.filter, hp, hpdf, FieldKind.dual]

/-- **[R.15a.3.p3.h5t]** [R.15a.3.p3.h5t] at `a = false` (wrapper until the consumers use
`vertexLeftQ`). -/
theorem vertexLeft_openChain (f : Fin th.nf) (t : GE.Term (CtGraphs.vertexLeft f))
    (hp : t.pairProj = []) (hpdf : t.kin.pdf = none) :
    GE.openChain t = some [0, 2, 5, 7, 10] :=
  vertexLeftQ_openChain false f t hp hpdf

/-- **[R.15a.3.p3.h5u] The two pre-integrands on `vertexLeftQ a f`** ([GE.E26c]): `T₁V`
(projection `.quark 2 1` on the chain lines `3`–`1`, `2`–target; cut positions `(1, 4)` on
`vertexLeft`, `(0, 3)` on the reversed chain of the antiquark graph) is evaluated by the nested form
[GE.E26e], `T₀T₁V` (projection `.quark 0 1` on the target lines) by the target-line form [GE.E26d],
both on the chain of [R.15a.3.p3.h5t] with target vertex `0`. -/
theorem vertexLeftQ_preIntegrandD (a : Bool) (f : Fin th.nf)
    {b t₀ t₁ t₂ : GE.Term (CtGraphs.vertexLeftQ a f)}
    (hb : b.pairProj = []) (hpdf : b.kin.pdf = none) (h₀ : t₀ ∈ (approxTerm {0} b).support)
    (h₁ : t₁ ∈ (approxTerm {0, 3} b).support) (h₂ : t₂ ∈ (approxTerm {0, 3} t₀).support)
    (H : GE.HardSplit (CtGraphs.vertexLeftQ a f)) (η : ℝ) (d : ℂ) :
    GE.preIntegrandD t₁ H η d =
        GE.preIntegrandPPN t₁ H η d (cond a [1, 11, 8, 6, 3] [0, 2, 5, 7, 10]) 0 ∧
      GE.preIntegrandD t₂ H η d =
        GE.preIntegrandPPT t₂ H η d (cond a [1, 11, 8, 6, 3] [0, 2, 5, 7, 10]) 0 := by
  obtain ⟨p1, p2⟩ := vertexLeftQ_pairProj a f hb h₀ h₁ h₂
  obtain ⟨-, -, k0, -⟩ := approxTerm_support_fields {0} b t₀ h₀
  obtain ⟨-, -, k1, -⟩ := approxTerm_support_fields {0, 3} b t₁ h₁
  obtain ⟨-, -, k2, -⟩ := approxTerm_support_fields {0, 3} t₀ t₂ h₂
  have hc := vertexLeftQ_openChain a f b hb hpdf
  have hc1 : GE.openChain { t₁ with pairProj := [] } =
      some (cond a [1, 11, 8, 6, 3] [0, 2, 5, 7, 10]) :=
    (GE.openChain_congr _ b hb.symm (by simp [k1])).trans hc
  have hc2 : GE.openChain { t₂ with pairProj := [] } =
      some (cond a [1, 11, 8, 6, 3] [0, 2, 5, 7, 10]) :=
    (GE.openChain_congr _ b hb.symm (by simp [k2, k0])).trans hc
  have hT : (List.finRange (CtGraphs.vertexLeftQ a f).g.nV).find?
      (fun v => (CtGraphs.vertexLeftQ a f).g.kind v == .target) = some 0 := by
    simp (config := {decide := true}) [List.finRange_succ]
  have hcut : GE.pairCuts (Γ := CtGraphs.vertexLeftQ a f) (cond a [1, 11, 8, 6, 3] [0, 2, 5, 7, 10])
      [.quark 2 1] = some [cond a (0, 3) (1, 4)] := by
    rw [GE.pairCuts_singleton]
    cases a <;> rfl
  have hpc1 : GE.pairChain t₁ = some (cond a [1, 11, 8, 6, 3] [0, 2, 5, 7, 10]) :=
    GE.pairChain_of_pairCuts _ _ _ hc1 (p1 ▸ hcut)
  have hon2 : GE.pairOnTargets (Γ := CtGraphs.vertexLeftQ a f)
      (cond a [1, 11, 8, 6, 3] [0, 2, 5, 7, 10]) [.quark 0 1] = true := by
    cases a <;> rfl
  have hpc2 : GE.pairChain t₂ = some (cond a [1, 11, 8, 6, 3] [0, 2, 5, 7, 10]) := by
    simp only [GE.pairChain, p2, hc2, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
      hon2, Bool.true_or]
  have hoff : GE.pairOnTargets (Γ := CtGraphs.vertexLeftQ a f)
      (cond a [1, 11, 8, 6, 3] [0, 2, 5, 7, 10]) t₁.pairProj = false := by
    rw [p1]; cases a <;> rfl
  constructor
  · rw [GE.preIntegrandD_eq_PPD t₁ (by rw [k1, hpdf]) (by simp [p1])]
    exact GE.preIntegrandPPD_of_not_pairOnTargets _ _ _ hpc1 hT hoff H η d
  · rw [GE.preIntegrandD_eq_PPD t₂ (by rw [k2, k0, hpdf]) (by simp [p2])]
    exact GE.preIntegrandPPD_of_pairOnTargets _ _ _ hpc2 hT (p2 ▸ hon2) H η d

/-- **[R.15a.3.p3.h5u]** [R.15a.3.p3.h5u] at `a = false` (wrapper until the consumers use
`vertexLeftQ`). -/
theorem vertexLeft_preIntegrandD (f : Fin th.nf) {b t₀ t₁ t₂ : GE.Term (CtGraphs.vertexLeft f)}
    (hb : b.pairProj = []) (hpdf : b.kin.pdf = none) (h₀ : t₀ ∈ (approxTerm {0} b).support)
    (h₁ : t₁ ∈ (approxTerm {0, 3} b).support) (h₂ : t₂ ∈ (approxTerm {0, 3} t₀).support)
    (H : GE.HardSplit (CtGraphs.vertexLeft f)) (η : ℝ) (d : ℂ) :
    GE.preIntegrandD t₁ H η d = GE.preIntegrandPPN t₁ H η d [0, 2, 5, 7, 10] 0 ∧
      GE.preIntegrandD t₂ H η d = GE.preIntegrandPPT t₂ H η d [0, 2, 5, 7, 10] 0 :=
  vertexLeftQ_preIntegrandD false f hb hpdf h₀ h₁ h₂ H η d

/-- **[R.15a.3.p3.h5v] Line and vertex momenta of `T₀T₁V` from `T₁V`** on `vertexLeftQ a f` (base term
without projection, [R.15a.3.p3.h5s]): on the half-edges `2`, `6` (line `3`–`1`), `4`, `9` (gluon
`3`–`4`) and at vertex `3` the momenta of `T₀T₁V` are those of `T₁V` after the extra target
projection `hardSub {0}` (`k → k̂`); all other momenta agree. -/
theorem vertexLeftQ_nested_moms (a : Bool) (f : Fin th.nf)
    {b t₀ t₁ t₂ : GE.Term (CtGraphs.vertexLeftQ a f)}
    (hb : b.pairProj = []) (h₀ : t₀ ∈ (approxTerm {0} b).support)
    (h₁ : t₁ ∈ (approxTerm {0, 3} b).support) (h₂ : t₂ ∈ (approxTerm {0, 3} t₀).support)
    (h : Fin (CtGraphs.vertexLeftQ a f).g.nH) (ℓ : GE.FullLoop (CtGraphs.vertexLeftQ a f)) :
    t₂.propMom h ℓ = (if h ∈ ({2, 4, 6, 9} : Finset (Fin (CtGraphs.vertexLeftQ a f).g.nH)) then
        GE.lineMomentum t₁.route t₁.kin.q h ((hardSub b.route {0}).apply ((t₁.lsub h).apply ℓ))
      else t₁.propMom h ℓ) ∧
    t₂.vertexMom h ℓ = (if (CtGraphs.vertexLeftQ a f).g.vtx h = 3 then
        GE.lineMomentum t₁.route t₁.kin.q h
          ((hardSub b.route {0}).apply ((t₁.vsub ((CtGraphs.vertexLeftQ a f).g.vtx h)).apply ℓ))
      else t₁.vertexMom h ℓ) := by
  have e := vertexLeftQ_nested_term a f hb h₀ h₁ h₂
  constructor
  · rw [e]
    simp only [GE.Term.propMom]
    split_ifs <;> simp [*, GE.MomSub.apply_comp]
  · rw [e]
    simp only [GE.Term.vertexMom]
    split_ifs <;> simp [*, GE.MomSub.apply_comp]

/-- **[R.15a.3.p3.h5v]** [R.15a.3.p3.h5v] at `a = false` (wrapper until the consumers use
`vertexLeftQ`). -/
theorem vertexLeft_nested_moms (f : Fin th.nf) {b t₀ t₁ t₂ : GE.Term (CtGraphs.vertexLeft f)}
    (hb : b.pairProj = []) (h₀ : t₀ ∈ (approxTerm {0} b).support)
    (h₁ : t₁ ∈ (approxTerm {0, 3} b).support) (h₂ : t₂ ∈ (approxTerm {0, 3} t₀).support)
    (h : Fin 12) (ℓ : GE.FullLoop (CtGraphs.vertexLeft f)) :
    t₂.propMom h ℓ = (if h ∈ ({2, 4, 6, 9} : Finset (Fin 12)) then
        GE.lineMomentum t₁.route t₁.kin.q h ((hardSub b.route {0}).apply ((t₁.lsub h).apply ℓ))
      else t₁.propMom h ℓ) ∧
    t₂.vertexMom h ℓ = (if (CtGraphs.vertexLeft f).g.vtx h = 3 then
        GE.lineMomentum t₁.route t₁.kin.q h
          ((hardSub b.route {0}).apply ((t₁.vsub ((CtGraphs.vertexLeft f).g.vtx h)).apply ℓ))
      else t₁.vertexMom h ℓ) :=
  vertexLeftQ_nested_moms false f hb h₀ h₁ h₂ h ℓ

/-- **[R.15a.3.p3.h5w] The two pieces of `T₁V`** ([GE.E24z2]) on the chain of `vertexLeftQ a f`
([R.15a.3.p3.h5t]) with the cut of [R.15a.3.p3.h5u]: the hard piece `E[1..5]` and the outer piece
`E[0..0] γ⁺ E[6..8]` on `vertexLeft` (cut `(1, 4)`); on the reversed chain of the antiquark graph
(cut `(0, 3)`) the hard piece `E[3..7]` and the outer piece `E[0..2] γ⁺ E[8..8]`. -/
theorem vertexLeftQ_pairPieceLines (a : Bool) (f : Fin th.nf) (t : GE.Term (CtGraphs.vertexLeftQ a f))
    (H : GE.HardSplit (CtGraphs.vertexLeftQ a f)) (η : ℝ) (pm : GE.PhotonMode)
    (ch : List (Fin (CtGraphs.vertexLeftQ a f).g.nH × (ℂ × GE.GEnd × GE.GEnd))) :
    GE.pairPieceLines t H η pm (cond a [1, 11, 8, 6, 3] [0, 2, 5, 7, 10]) [cond a (0, 3) (1, 4)] ch =
      [(GE.elemSlice (GE.chainElemsD t H η pm (cond a [1, 11, 8, 6, 3] [0, 2, 5, 7, 10]) ch) (cond a 3 1) (cond a 7 5)).foldr GE.fmul GE.fone,
        GE.fmul ((GE.elemSlice (GE.chainElemsD t H η pm (cond a [1, 11, 8, 6, 3] [0, 2, 5, 7, 10]) ch) 0 (cond a 2 0)).foldr
            GE.fmul GE.fone)
          (GE.fmul GE.gPlusLine
            ((GE.elemSlice (GE.chainElemsD t H η pm (cond a [1, 11, 8, 6, 3] [0, 2, 5, 7, 10]) ch) (cond a 8 6) 8).foldr
              GE.fmul GE.fone))] := by
  cases a <;> rfl

/-- **[R.15a.3.p3.h5x] The hard line of `T₀T₁V`** ([GE.E24w]) on the chain of `vertexLeftQ a f`:
`E[1..7]` times the choice's coefficients (on `vertexLeft`: `V(2) L(7) V(4) L(5) V(1) L(2) V(3)`;
the factors `E` of [R.15a.3.p3.h5w]). Against [R.15a.3.p3.h5w], `T₀T₁V` carries `L(2) V(3)`
(antiquark graph: `V(3) L(6)`) in the hard trace and `T₁V` in the collinear piece. -/
theorem vertexLeftQ_pairHardLineD (a : Bool) (f : Fin th.nf) (t : GE.Term (CtGraphs.vertexLeftQ a f))
    (H : GE.HardSplit (CtGraphs.vertexLeftQ a f)) (η : ℝ) (pm : GE.PhotonMode)
    (ch : List (Fin (CtGraphs.vertexLeftQ a f).g.nH × (ℂ × GE.GEnd × GE.GEnd))) :
    GE.pairHardLineD t H η pm (cond a [1, 11, 8, 6, 3] [0, 2, 5, 7, 10]) ch =
      GE.fsmul (ch.map fun e => e.2.1).prod
        ((GE.elemSlice (GE.chainElemsD t H η pm (cond a [1, 11, 8, 6, 3] [0, 2, 5, 7, 10]) ch) 1 7).foldr GE.fmul GE.fone) := by
  cases a <;> rfl

/-- **[R.15a.3.p3.h5y] The common factors of `T₁V` and `T₀T₁V`** on `vertexLeftQ a f` (base term
without projection, [R.15a.3.p3.h5s]): the vertex lines [GE.E23] (they read only the kinematics
and the gluon choice) and the quark lines [GE.E22] of the chain half-edges other than the line
`3`–`1` agree: `0`, `5`, `7`, `10` on `vertexLeft`, `1`, `3`, `8`, `11` on the antiquark graph
(lines `0`–`3`, `1`–`4`, `4`–`2`, `2`–`0`). Only the line `3`–`1` and the gluon terms of the line
`3`–`4` see `k̂` in `T₀T₁V` ([R.15a.3.p3.h5v]). Old → new after #211: hypothesis `hres` (no residue
rule on `t₁`, the `.num` branch of [GE.E22]). -/
theorem vertexLeftQ_common_factors (a : Bool) (f : Fin th.nf)
    {b t₀ t₁ t₂ : GE.Term (CtGraphs.vertexLeftQ a f)}
    (hb : b.pairProj = []) (h₀ : t₀ ∈ (approxTerm {0} b).support)
    (h₁ : t₁ ∈ (approxTerm {0, 3} b).support) (h₂ : t₂ ∈ (approxTerm {0, 3} t₀).support)
    (H : GE.HardSplit (CtGraphs.vertexLeftQ a f)) (η : ℝ) (hres : ∀ e, t₁.res e = none) :
    (∀ pm ch v, GE.vertexLineD t₂ pm ch v = GE.vertexLineD t₁ pm ch v) ∧
      ∀ ho ∈ (cond a {1, 3, 8, 11} {0, 5, 7, 10} : Finset (Fin (CtGraphs.vertexLeftQ a f).g.nH)),
        GE.quarkLineD t₂ H η ho = GE.quarkLineD t₁ H η ho := by
  have e := vertexLeftQ_nested_term a f hb h₀ h₁ h₂
  refine ⟨fun pm ch v => by rw [e]; rfl, fun ho hho => ?_⟩
  cases a <;>
  · simp only [Bool.cond_true, Bool.cond_false, Finset.mem_insert, Finset.mem_singleton] at hho
    rcases hho with rfl | rfl | rfl | rfl <;> rw [e] <;> simp only [GE.quarkLineD, hres] <;> rfl

/-- **[R.15a.3.p3.h5w]** [R.15a.3.p3.h5w] at `a = false` (wrapper until the consumers use
`vertexLeftQ`). -/
theorem vertexLeft_pairPieceLines (f : Fin th.nf) (t : GE.Term (CtGraphs.vertexLeft f))
    (H : GE.HardSplit (CtGraphs.vertexLeft f)) (η : ℝ) (pm : GE.PhotonMode)
    (ch : List (Fin 12 × (ℂ × GE.GEnd × GE.GEnd))) :
    GE.pairPieceLines t H η pm [0, 2, 5, 7, 10] [(1, 4)] ch =
      [(GE.elemSlice (GE.chainElemsD t H η pm [0, 2, 5, 7, 10] ch) 1 5).foldr GE.fmul GE.fone,
        GE.fmul ((GE.elemSlice (GE.chainElemsD t H η pm [0, 2, 5, 7, 10] ch) 0 0).foldr
            GE.fmul GE.fone)
          (GE.fmul GE.gPlusLine
            ((GE.elemSlice (GE.chainElemsD t H η pm [0, 2, 5, 7, 10] ch) 6 8).foldr
              GE.fmul GE.fone))] :=
  vertexLeftQ_pairPieceLines false f t H η pm ch

/-- **[R.15a.3.p3.h5x]** [R.15a.3.p3.h5x] at `a = false` (wrapper until the consumers use
`vertexLeftQ`). -/
theorem vertexLeft_pairHardLineD (f : Fin th.nf) (t : GE.Term (CtGraphs.vertexLeft f))
    (H : GE.HardSplit (CtGraphs.vertexLeft f)) (η : ℝ) (pm : GE.PhotonMode)
    (ch : List (Fin 12 × (ℂ × GE.GEnd × GE.GEnd))) :
    GE.pairHardLineD t H η pm [0, 2, 5, 7, 10] ch =
      GE.fsmul (ch.map fun e => e.2.1).prod
        ((GE.elemSlice (GE.chainElemsD t H η pm [0, 2, 5, 7, 10] ch) 1 7).foldr GE.fmul GE.fone) :=
  vertexLeftQ_pairHardLineD false f t H η pm ch

/-- **[R.15a.3.p3.h5y]** [R.15a.3.p3.h5y] at `a = false` (wrapper until the consumers use
`vertexLeftQ`). -/
theorem vertexLeft_common_factors (f : Fin th.nf) {b t₀ t₁ t₂ : GE.Term (CtGraphs.vertexLeft f)}
    (hb : b.pairProj = []) (h₀ : t₀ ∈ (approxTerm {0} b).support)
    (h₁ : t₁ ∈ (approxTerm {0, 3} b).support) (h₂ : t₂ ∈ (approxTerm {0, 3} t₀).support)
    (H : GE.HardSplit (CtGraphs.vertexLeft f)) (η : ℝ) (hres : ∀ e, t₁.res e = none) :
    (∀ pm ch v, GE.vertexLineD t₂ pm ch v = GE.vertexLineD t₁ pm ch v) ∧
      ∀ ho ∈ ({0, 5, 7, 10} : Finset (Fin 12)),
        GE.quarkLineD t₂ H η ho = GE.quarkLineD t₁ H η ho :=
  vertexLeftQ_common_factors (hres := hres) false f hb h₀ h₁ h₂ H η

end DISFact
