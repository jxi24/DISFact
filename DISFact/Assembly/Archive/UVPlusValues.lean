import DISFact.Assembly.UVCancelVertexLeftChain
import DISFact.Assembly.UVCancelVertexLeftKHAvg

/-!
# [R.15a.3.p2.v88] The UV-subtraction values before B99 (A-4d), in `(l⁺, l_T)`

Archived 2026-12-23: B99 (A) moved [GE.E30b] to `(l⁻, l_T)`. The `T₁V`/`T₀T₁V` cancellation
[R.15a.3.p3.h5zz79] was proved for the old values and is not expected to hold for the new ones
(`design-region-variables.md` §2). The old definitions are kept here, with suffix `Plus`, so that the
archived files `UVCancelVertexLeft*.lean` still compile. Nothing outside `Archive/` uses them.
-/

namespace DISFact

open Filter MeasureTheory Set Topology CtGraphs

variable {nf : ℕ} {th : QCDTheory}

namespace GE

/-- **[R.15a.3.p2.v88]** The pointwise input [GE.E30b] before B99 (A): in `(ℓ⁺, ℓ_T)`, with [GE.E14a], [GE.E14m]. -/
noncomputable def uvBarPointPlus {Γ : CutGraph nf} (t : Term Γ) (u : Fin Γ.g.loops)
    (ℓ : LoopMomenta Γ) (ε : ℂ) (lsq : ℝ) (v : EuclideanSpace ℝ (Fin 2)) (η : ℝ) : ℂ :=
  let ℓv : LoopMomenta Γ := Function.update ℓ u ((ℓ u).1, v)
  ((2 * Real.pi : ℂ) ^ (4 * Γ.g.loops))⁻¹ *
    (cutJac t ℓv : ℂ) *
    LF.minusValue (virtFree t) fun m : FreeLoop t → ℝ =>
      ((hardMap t (Pi.single u 1) lsq ℓv m).2 : ℂ) *
        preIntegrandD t ⟨Pi.single u 1, (hardMap t (Pi.single u 1) lsq ℓv m).1, lsq, true⟩ η
          (4 - 2 * ε)

/-- **[R.15a.3.p2.v88a]** The shell average [GE.E30c] of [R.15a.3.p2.v88]. -/
noncomputable def uvBarShellPlus {Γ : CutGraph nf} (t : Term Γ) (u : Fin Γ.g.loops)
    (ℓ : LoopMomenta Γ) (ε : ℂ) (tt η σ : ℝ) : ℂ :=
  (2 * Real.pi : ℂ)⁻¹ * ∫ φ in (0 : ℝ)..(2 * Real.pi),
    uvBarPointPlus t u ℓ ε (-(tt * σ)) (Real.sqrt (tt * (1 - σ)) • !₂[Real.cos φ, Real.sin φ]) η

/-- **[R.15a.3.p2.v88b]** The compensator input [GE.E30a] before B99 (A), from [R.15a.3.p2.v88a]. -/
noncomputable def uvBarInputPlus {Γ : CutGraph nf} (t : Term Γ) (u : Fin Γ.g.loops)
    (ℓ : LoopMomenta Γ) : ℂ → ℝ → ℂ := fun ε tt =>
  limUnder (𝓝[>] (0 : ℝ)) fun η : ℝ =>
    uvBarShellPlus t u ℓ ε tt η 0 -
      ε * ∫ σ in (0 : ℝ)..1,
        (σ : ℂ) ^ (-1 - ε) * (uvBarShellPlus t u ℓ ε tt η σ - uvBarShellPlus t u ℓ ε tt η 0)

/-- **[R.15a.3.p3.A6.1] KH.c for the compensator input** [GE.E30a]: the abstract step
`limUnder_shell_isBigO` with `S` the shell average [GE.E30c]. -/
theorem uvBarInputPlus_isBigO_of_shell {nf : ℕ} {Γ : CutGraph nf} (t : Term Γ) (u : Fin Γ.g.loops)
    (ℓ : LoopMomenta Γ) {ε : ℂ} (hε : ε.re < 1) {S₀ : ℝ → ℝ → ℂ} {g' : ℝ → ℝ → ℂ} {g : ℝ → ℂ}
    (C : ℝ)
    (hmeas : ∀ᶠ tt in atTop, ∀ᶠ η in 𝓝[>] (0 : ℝ),
      AEStronglyMeasurable (uvBarShellPlus t u ℓ ε tt η) (volume.restrict (Ioc (0 : ℝ) 1)))
    (hlim : ∀ᶠ tt in atTop, ∀ σ ∈ Icc (0 : ℝ) 1,
      Tendsto (fun η => uvBarShellPlus t u ℓ ε tt η σ) (𝓝[>] 0) (𝓝 (S₀ tt σ)))
    (hg : ∀ᶠ tt in atTop, Tendsto (g' tt) (𝓝[>] 0) (𝓝 (g tt)))
    (h0 : ∀ᶠ tt in atTop, ∀ᶠ η in 𝓝[>] (0 : ℝ),
      ‖uvBarShellPlus t u ℓ ε tt η 0 - g' tt η‖ ≤ C / tt ^ 2)
    (h1 : ∀ᶠ tt in atTop, ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ σ ∈ Ioc (0 : ℝ) 1,
      ‖uvBarShellPlus t u ℓ ε tt η σ - uvBarShellPlus t u ℓ ε tt η 0‖ ≤ C / tt ^ 2 * σ) :
    Asymptotics.IsBigO atTop (fun tt : ℝ => uvBarInputPlus t u ℓ ε tt - g tt)
      fun tt : ℝ => (tt ^ 2)⁻¹ :=
  limUnder_shell_isBigO (S := fun tt η σ => uvBarShellPlus t u ℓ ε tt η σ) hε C hmeas hlim hg h0 h1

end GE

/-- **[R.15a.3.p2.v88c]** The value [R.15a.d1a] of one UV subtraction, from [R.15a.3.p2.v88b]. -/
noncomputable def uvSubValuePlusD (D : DimReg) {Γ : CutGraph th.nf} (t : GE.Term Γ)
    (u : Fin Γ.g.loops) (ε : ℂ) : ℂ :=
  (2 * Real.pi : ℂ) ^ (2 * ε) *
    ∫ b : {k // k ≠ u} → LF.Momentum, ∫ lp : ℝ,
      D.integral (FR.transverseDim ε) 0 (fun _ ρ =>
        uvSubtraction (GE.uvBarInputPlus t u (GE.withHard u b lp 0)) t.kin.μ ε (ρ ^ 2))
      ∂MeasureTheory.volume ∂GE.pinMeasure fun k : {k // k ≠ u} => GE.pinPlus t k.1

open Classical in
/-- **[R.15a.3.p2.v88d]** The UV value [R.15a.d1b] of one term, from [R.15a.3.p2.v88c]. -/
noncomputable def termUVValuePlusD (D : DimReg) {Γ : CutGraph th.nf} (t : GE.Term Γ) : ℂ → ℂ :=
  fun ε =>
    if t.pdfCt.isSome || t.kin.pdf.isSome || GE.hasCt (Γ := Γ) then GE.termEvalD D t ε
    else if GE.onShellInsertion t then struckUVValueD D t ε
    else GE.ctCoeff t ε * FR.couplingFactor t.kin.μ ε (Γ.g.gPower - 2 * GE.ctOrderSum (Γ := Γ)) *
      (t.uvSub.map fun u => uvSubValuePlusD D t u.loop ε).sum

/-- **[R.15a.3.p2.v88e]** The remainder UV value [R.15a.d1], from [R.15a.3.p2.v88d]. -/
noncomputable def remainderUVValuePlusD (D : DimReg) (th : QCDTheory) (ct : CounterTerms th.nf)
    (T : TargetSubgraph th.nf) (Γ : CutGraph th.nf) (i : StructFn) (x Q μr : ℝ) : ℂ → ℂ :=
  Finsupp.linearCombination ℂ (termUVValuePlusD (th := th) D) (regionRemainderExpr th ct T Γ i x Q μr)

/-- **[R.15a.3.p3.h5h] Congruence of one UV subtraction value by UV coefficients, almost
everywhere:** [R.15a.3.p3.h5e] with the UV-coefficient hypothesis only for almost every pinned
`b` [GE.E31a] and almost every `l⁺` (the points `ℓ = withHard u b l⁺ 0` that [R.15a.d1a] integrates
over). At the measure-zero `l⁺` where a hard denominator vanishes at `η = 0` for every `l_T²`, the
`i0 → 0⁺` limit of [GE.E30a] need not exist (B62, "Cancellation lemma in Lean"). The limits are asked
only for `Re ε < 1`, the range of the [GE.E30a] continuation (decided by lead, B62 "After #194" (A)). -/
theorem uvSubValuePlusD_congr_of_tendsto_ae (D : DimReg) {Γ : CutGraph th.nf} {t t' : GE.Term Γ}
    (u : Fin Γ.g.loops) (hμ : t.kin.μ = t'.kin.μ) (hpin : ∀ k, GE.pinPlus t k = GE.pinPlus t' k)
    (hbar : ∀ᵐ b ∂(GE.pinMeasure fun k : {k // k ≠ u} => GE.pinPlus t k.1), ∀ᵐ lp : ℝ,
      ∃ L A : ℂ → ℂ,
        (∀ ε : ℂ, ε.re < 1 → Tendsto (GE.uvBarInputPlus t u (GE.withHard u b lp 0) ε) atTop (𝓝 (L ε))) ∧
        (∀ ε : ℂ, ε.re < 1 → Tendsto (fun s : ℝ => (s : ℂ) * (GE.uvBarInputPlus t u (GE.withHard u b lp 0) ε s - L ε))
          atTop (𝓝 (A ε))) ∧
        ∀ ε : ℂ, ε.re < 1 → Tendsto (fun s : ℝ => (s : ℂ) * (GE.uvBarInputPlus t u (GE.withHard u b lp 0) ε s -
          GE.uvBarInputPlus t' u (GE.withHard u b lp 0) ε s)) atTop (𝓝 0))
    (ε : ℂ) (hε : ε.re < 1) :
    uvSubValuePlusD D t u ε = uvSubValuePlusD D t' u ε := by
  have hpin' : (fun k : {k // k ≠ u} => GE.pinPlus t k.1) =
      fun k : {k // k ≠ u} => GE.pinPlus t' k.1 := funext fun k => hpin k.1
  simp only [uvSubValuePlusD]
  rw [← hμ, ← hpin']
  refine congrArg (fun z => (2 * Real.pi : ℂ) ^ (2 * ε) * z) (integral_congr_ae ?_)
  filter_upwards [hbar] with b hb
  refine integral_congr_ae ?_
  filter_upwards [hb] with lp hlp
  obtain ⟨L, A, h1, h2, h3⟩ := hlp
  have key : ∀ μ s, uvSubtraction (GE.uvBarInputPlus t u (GE.withHard u b lp 0)) μ ε s =
      uvSubtraction (GE.uvBarInputPlus t' u (GE.withHard u b lp 0)) μ ε s :=
    fun μ s => uvSubtraction_congr_of_tendsto_re_lt_one h1 h2 h3 μ hε s
  simp only [key]

/-- **[R.15a.3.p3.h5k] The `T₁`/`T₀T₁` UV subtraction values agree by UV coefficients:** for
`t₁ ∈ approxTerm A₁ b` and `t₂ ∈ approxTerm A₁ t₀`, `t₀ ∈ approxTerm A₀ b`, the scale and pinned plus
components agree ([RG.11.d13c]), so [R.15a.3.p3.h5h] needs only the UV-coefficient hypothesis:
the cancellation lemma (B62, lead ruling 2026-12-15) in the form cited at the h5b uses. `hbar` and the
conclusion are for `Re ε < 1` (decided by lead: (A), B62 "After #194"). -/
theorem uvSubValuePlusD_nested_congr_of_tendsto_ae (D : DimReg) {Γ : CutGraph th.nf}
    {A₀ A₁ : Finset (Fin Γ.g.nV)} {b t₀ t₁ t₂ : GE.Term Γ}
    (h₀ : t₀ ∈ (approxTerm A₀ b).support) (h₁ : t₁ ∈ (approxTerm A₁ b).support)
    (h₂ : t₂ ∈ (approxTerm A₁ t₀).support) (u : Fin Γ.g.loops)
    (hbar : ∀ᵐ b ∂(GE.pinMeasure fun k : {k // k ≠ u} => GE.pinPlus t₁ k.1), ∀ᵐ lp : ℝ,
      ∃ L A : ℂ → ℂ,
        (∀ ε : ℂ, ε.re < 1 → Tendsto (GE.uvBarInputPlus t₁ u (GE.withHard u b lp 0) ε) atTop (𝓝 (L ε))) ∧
        (∀ ε : ℂ, ε.re < 1 → Tendsto (fun s : ℝ => (s : ℂ) * (GE.uvBarInputPlus t₁ u (GE.withHard u b lp 0) ε s - L ε))
          atTop (𝓝 (A ε))) ∧
        ∀ ε : ℂ, ε.re < 1 → Tendsto (fun s : ℝ => (s : ℂ) * (GE.uvBarInputPlus t₁ u (GE.withHard u b lp 0) ε s -
          GE.uvBarInputPlus t₂ u (GE.withHard u b lp 0) ε s)) atTop (𝓝 0))
    (ε : ℂ) (hε : ε.re < 1) :
    uvSubValuePlusD D t₁ u ε = uvSubValuePlusD D t₂ u ε := by
  obtain ⟨r0, -, k0, -⟩ := approxTerm_support_fields A₀ b t₀ h₀
  obtain ⟨r1, -, k1, -⟩ := approxTerm_support_fields A₁ b t₁ h₁
  obtain ⟨r2, -, k2, -⟩ := approxTerm_support_fields A₁ t₀ t₂ h₂
  refine uvSubValuePlusD_congr_of_tendsto_ae D u (by rw [k1, k2, k0]) (fun k => ?_) hbar ε hε
  simp only [GE.pinPlus, k1, k2, k0, r1, r2, r0]

section Frame

variable {Γ : CutGraph nf} {t₁ t₂ : GE.Term Γ}

/-- **[R.15a.3.p3.h5m] The frame of [GE.E30a] reads the line substitutions only on the cut
lines:** for two terms with the same kinematics, routing and `hardPlus`, and the same `lsub` on the
cut lines [GE.E14f], the free loops, the cut Jacobian [GE.E14a] and the on-shell hard kinematics
[GE.E14m] agree ([R.15a.3.p3.h5m1]–[R.15a.3.p3.h5m3]), so the pointwise input [GE.E30b] of `t₂` is `t₁`'s frame around
`t₂`'s pre-integrand [GE.E26]. -/
theorem uvBarPointPlus_eq_frame (hk : t₂.kin = t₁.kin) (hr : t₂.route = t₁.route)
    (hp : t₂.hardPlus = t₁.hardPlus) (hl : ∀ h ∈ GE.cutReps (Γ := Γ), t₂.lsub h = t₁.lsub h)
    (hlp : t₂.leadingPower = t₁.leadingPower)
    (u : Fin Γ.g.loops) (ℓ : LoopMomenta Γ) (ε : ℂ) (lsq : ℝ) (v : EuclideanSpace ℝ (Fin 2))
    (η : ℝ) :
    GE.uvBarPointPlus t₂ u ℓ ε lsq v η =
      ((2 * Real.pi : ℂ) ^ (4 * Γ.g.loops))⁻¹ *
        (GE.cutJac t₁ (Function.update ℓ u ((ℓ u).1, v)) : ℂ) *
        LF.minusValue (GE.virtFree t₁) fun m : GE.FreeLoop t₁ → ℝ =>
          ((GE.hardMap t₁ (Pi.single u 1) lsq (Function.update ℓ u ((ℓ u).1, v)) m).2 : ℂ) *
            GE.preIntegrandD t₂ ⟨Pi.single u 1,
              (GE.hardMap t₁ (Pi.single u 1) lsq (Function.update ℓ u ((ℓ u).1, v)) m).1, lsq,
              true⟩ η (4 - 2 * ε) := by
  obtain ⟨hS, hMat, hH, hJ⟩ := cutFrame_congr hk hr hp hl
  have hD := cutLine_data_congr hk hr hl
  have hFL : ∀ j, GE.cutLoop t₂ j = GE.cutLoop t₁ j := fun j => by simp only [GE.cutLoop, hS]
  have hFP : ∀ (ℓ : LoopMomenta Γ) (m : GE.FreeLoop t₂ → ℝ), GE.freePart t₂ ℓ m =
      GE.freePart t₁ ℓ (fun j => m ⟨j.1, (hFL j.1).trans j.2⟩) := by
    intro ℓ m; funext j; simp only [GE.freePart, hFL]
  have hCS : ∀ dir lsq (ℓ : LoopMomenta Γ) (m : GE.FreeLoop t₂ → ℝ), GE.cutSolve t₂ dir lsq ℓ m =
      GE.cutSolve t₁ dir lsq ℓ (fun j => m ⟨j.1, (hFL j.1).trans j.2⟩) := by
    intro dir lsq ℓ m
    simp only [GE.cutSolve, hFP, hMat, fun i => (hD i).2.2.2, hr, hk]
  have hA : ∀ dir lsq (ℓ : LoopMomenta Γ) (m : GE.FreeLoop t₂ → ℝ), GE.assembleD t₂ dir lsq ℓ m =
      GE.assembleD t₁ dir lsq ℓ (fun j => m ⟨j.1, (hFL j.1).trans j.2⟩) := by
    intro dir lsq ℓ m; funext j; simp only [GE.assembleD, hFL, hS, hCS]
  have hFT : ∀ (i : Fin (GE.cutReps (Γ := Γ)).length) (L : GE.FullLoop Γ),
      t₂.factorTerm.propMom ((GE.cutReps (Γ := Γ)).get i) L =
        t₁.factorTerm.propMom ((GE.cutReps (Γ := Γ)).get i) L := by
    intro i L
    simp only [GE.Term.factorTerm, GE.Term.propMom, hk, hlp, hr, hl _ (List.get_mem _ _)]
  have hCSl : GE.cutSlope t₂ = GE.cutSlope t₁ := by
    funext dir lsq L k; simp only [GE.cutSlope, hMat, fun i => (hD i).2.2.2, hr, hk]
  have hM : ∀ dir lsq (ℓ : LoopMomenta Γ) (m : GE.FreeLoop t₂ → ℝ), GE.hardMap t₂ dir lsq ℓ m =
      GE.hardMap t₁ dir lsq ℓ (fun j => m ⟨j.1, (hFL j.1).trans j.2⟩) := by
    intro dir lsq ℓ m
    simp only [GE.hardMap, hA, hp, hH, fun i => (hD i).1, fun i => (hD i).2.1,
      fun i => (hD i).2.2.1, hFL, hS, hCSl, hr, hFT]
  simp only [GE.uvBarPointPlus, hJ, hM]
  congr 1
  exact minusValue_subtype_congr hFL _ _ (fun j => by simp only [GE.virtFree, GE.tgtLoop, hr])
    (fun m => ((GE.hardMap t₁ (Pi.single u 1) lsq (Function.update ℓ u ((ℓ u).1, v)) m).2 : ℂ) *
      GE.preIntegrandD t₂ ⟨Pi.single u 1,
        (GE.hardMap t₁ (Pi.single u 1) lsq (Function.update ℓ u ((ℓ u).1, v)) m).1, lsq,
        true⟩ η (4 - 2 * ε))

end Frame

/-- **[R.15a.3.p3.h5o] `T₁V` and `T₀T₁V` share the frame of [GE.E30a]:** for the terms of
[R.15a.3.p3.h5k] on `vertexLeft` (`A₀ = {0}`, `A₁ = {0, 3}`), the pointwise input [GE.E30b] of `t₂` is `t₁`'s frame
(cut Jacobian, free loops, on-shell hard kinematics) around `t₂`'s pre-integrand
([R.15a.3.p3.h5m], [R.15a.3.p3.h5l], [R.15a.3.p3.h5n]). The concrete hypothesis of
[R.15a.3.p3.h5k] is therefore a statement about `preIntegrandD t₁ − preIntegrandD t₂` at common
momenta. -/
theorem vertexLeft_uvBarPointPlus_frame (f : Fin th.nf) {b t₀ t₁ t₂ : GE.Term (CtGraphs.vertexLeft f)}
    (h₀ : t₀ ∈ (approxTerm {0} b).support) (h₁ : t₁ ∈ (approxTerm {0, 3} b).support)
    (h₂ : t₂ ∈ (approxTerm {0, 3} t₀).support) (u : Fin (CtGraphs.vertexLeft f).g.loops)
    (ℓ : LoopMomenta (CtGraphs.vertexLeft f)) (ε : ℂ) (lsq : ℝ) (v : EuclideanSpace ℝ (Fin 2))
    (η : ℝ) :
    GE.uvBarPointPlus t₂ u ℓ ε lsq v η =
      ((2 * Real.pi : ℂ) ^ (4 * (CtGraphs.vertexLeft f).g.loops))⁻¹ *
        (GE.cutJac t₁ (Function.update ℓ u ((ℓ u).1, v)) : ℂ) *
        LF.minusValue (GE.virtFree t₁) fun m : GE.FreeLoop t₁ → ℝ =>
          ((GE.hardMap t₁ (Pi.single u 1) lsq (Function.update ℓ u ((ℓ u).1, v)) m).2 : ℂ) *
            GE.preIntegrandD t₂ ⟨Pi.single u 1,
              (GE.hardMap t₁ (Pi.single u 1) lsq (Function.update ℓ u ((ℓ u).1, v)) m).1, lsq,
              true⟩ η (4 - 2 * ε) := by
  obtain ⟨r0, -, k0, -⟩ := approxTerm_support_fields {0} b t₀ h₀
  obtain ⟨r1, p1, k1, -⟩ := approxTerm_support_fields {0, 3} b t₁ h₁
  obtain ⟨r2, p2, k2, -⟩ := approxTerm_support_fields {0, 3} t₀ t₂ h₂
  have hsub := vertexLeft_nested_subs f h₀ h₁ h₂
  refine uvBarPointPlus_eq_frame (by rw [k2, k1, k0]) (by rw [r2, r1, r0]) ?_
    (fun h hh => hsub.2 h (vertexLeft_cutReps_outside f h hh).1
      (vertexLeft_cutReps_outside f h hh).2)
    (by rw [approxTerm_support_leadingPower {0, 3} t₀ t₂ h₂,
      approxTerm_support_leadingPower {0, 3} b t₁ h₁]) u ℓ ε lsq v η
  rw [p2, p1]
  exact targetLoop_congr_route r0

/-- **[R.15a.3.p3.h5zz60] h5k on the chain of the `vertexLeft` remainder:** for `t₀ ∈ T_{0,3} b`,
`t₁ ∈ T_{0} b`, `t₂ ∈ T_{0} t₀` (the terms `−T_{0} b` and `+T_{0} T_{0,3} b` of
[R.15a.3.p3.h5zz59]) the UV subtraction values agree, with `hbar` the only analytic input
([R.15a.3.p3.h5k] at `A₀ = {0, 3}`, `A₁ = {0}`). -/
theorem vertexLeftQ_chain_uvSubValuePlusD (D : DimReg) (a : Bool) (f : Fin th.nf)
    {b t₀ t₁ t₂ : GE.Term (vertexLeftQ a f)}
    (h₀ : t₀ ∈ (approxTerm {0, 3} b).support) (h₁ : t₁ ∈ (approxTerm {0} b).support)
    (h₂ : t₂ ∈ (approxTerm {0} t₀).support) (u : Fin (vertexLeftQ a f).g.loops)
    (hbar : ∀ᵐ b ∂(GE.pinMeasure fun k : {k // k ≠ u} => GE.pinPlus t₁ k.1), ∀ᵐ lp : ℝ,
      ∃ L A : ℂ → ℂ,
        (∀ ε : ℂ, ε.re < 1 → Tendsto (GE.uvBarInputPlus t₁ u (GE.withHard u b lp 0) ε) atTop (𝓝 (L ε))) ∧
        (∀ ε : ℂ, ε.re < 1 → Tendsto (fun s : ℝ => (s : ℂ) * (GE.uvBarInputPlus t₁ u (GE.withHard u b lp 0) ε s - L ε))
          atTop (𝓝 (A ε))) ∧
        ∀ ε : ℂ, ε.re < 1 → Tendsto (fun s : ℝ => (s : ℂ) * (GE.uvBarInputPlus t₁ u (GE.withHard u b lp 0) ε s -
          GE.uvBarInputPlus t₂ u (GE.withHard u b lp 0) ε s)) atTop (𝓝 0))
    (ε : ℂ) (hε : ε.re < 1) :
    uvSubValuePlusD D t₁ u ε = uvSubValuePlusD D t₂ u ε :=
  uvSubValuePlusD_nested_congr_of_tendsto_ae D h₀ h₁ h₂ u hbar ε hε

/-- **[R.15a.3.p3.h5zz60]** Wrapper (until the consumers use
`vertexLeftQ`): `vertexLeftQ_chain_uvSubValuePlusD` at `a = false`. -/
theorem vertexLeft_chain_uvSubValuePlusD (D : DimReg) (f : Fin th.nf)
    {b t₀ t₁ t₂ : GE.Term (vertexLeft f)}
    (h₀ : t₀ ∈ (approxTerm {0, 3} b).support) (h₁ : t₁ ∈ (approxTerm {0} b).support)
    (h₂ : t₂ ∈ (approxTerm {0} t₀).support) (u : Fin (vertexLeft f).g.loops)
    (hbar : ∀ᵐ b ∂(GE.pinMeasure fun k : {k // k ≠ u} => GE.pinPlus t₁ k.1), ∀ᵐ lp : ℝ,
      ∃ L A : ℂ → ℂ,
        (∀ ε : ℂ, ε.re < 1 → Tendsto (GE.uvBarInputPlus t₁ u (GE.withHard u b lp 0) ε) atTop (𝓝 (L ε))) ∧
        (∀ ε : ℂ, ε.re < 1 → Tendsto (fun s : ℝ => (s : ℂ) * (GE.uvBarInputPlus t₁ u (GE.withHard u b lp 0) ε s - L ε))
          atTop (𝓝 (A ε))) ∧
        ∀ ε : ℂ, ε.re < 1 → Tendsto (fun s : ℝ => (s : ℂ) * (GE.uvBarInputPlus t₁ u (GE.withHard u b lp 0) ε s -
          GE.uvBarInputPlus t₂ u (GE.withHard u b lp 0) ε s)) atTop (𝓝 0))
    (ε : ℂ) (hε : ε.re < 1) :
    uvSubValuePlusD D t₁ u ε = uvSubValuePlusD D t₂ u ε :=
  vertexLeftQ_chain_uvSubValuePlusD D false f h₀ h₁ h₂ u hbar ε hε

/-- **[R.15a.3.p3.h5zz61] The `T₁V`/`T₀T₁V` pair of the `vertexLeft` remainder by UV coefficients:**
for `t₁, t₀ ∈ T_{0,3} b` and `t₂ ∈ T_{0} t₀` (the terms `−T_{0,3} b` and `+T_{0}(T_{0,3} b)` of
[R.15a.3.p3.h5zz59], operator order as in the remainder) the scale and pinned plus components agree,
so [R.15a.3.p3.h5h] needs only `hbar` for this pair. (The existing h5k instances on `vertexLeft` use
`t₂ ∈ T_{0,3}(T_{0} b)`, a term that is not in the remainder; B62, "Step 5".) -/
theorem vertexLeftQ_chain_uvSubValuePlusD_T1 (D : DimReg) (a : Bool) (f : Fin th.nf)
    {b t₀ t₁ t₂ : GE.Term (vertexLeftQ a f)}
    (h₀ : t₀ ∈ (approxTerm {0, 3} b).support) (h₁ : t₁ ∈ (approxTerm {0, 3} b).support)
    (h₂ : t₂ ∈ (approxTerm {0} t₀).support) (u : Fin (vertexLeftQ a f).g.loops)
    (hbar : ∀ᵐ b ∂(GE.pinMeasure fun k : {k // k ≠ u} => GE.pinPlus t₁ k.1), ∀ᵐ lp : ℝ,
      ∃ L A : ℂ → ℂ,
        (∀ ε : ℂ, ε.re < 1 → Tendsto (GE.uvBarInputPlus t₁ u (GE.withHard u b lp 0) ε) atTop (𝓝 (L ε))) ∧
        (∀ ε : ℂ, ε.re < 1 → Tendsto (fun s : ℝ => (s : ℂ) * (GE.uvBarInputPlus t₁ u (GE.withHard u b lp 0) ε s - L ε))
          atTop (𝓝 (A ε))) ∧
        ∀ ε : ℂ, ε.re < 1 → Tendsto (fun s : ℝ => (s : ℂ) * (GE.uvBarInputPlus t₁ u (GE.withHard u b lp 0) ε s -
          GE.uvBarInputPlus t₂ u (GE.withHard u b lp 0) ε s)) atTop (𝓝 0))
    (ε : ℂ) (hε : ε.re < 1) :
    uvSubValuePlusD D t₁ u ε = uvSubValuePlusD D t₂ u ε := by
  obtain ⟨r0, -, k0, -⟩ := approxTerm_support_fields {0, 3} b t₀ h₀
  obtain ⟨r1, -, k1, -⟩ := approxTerm_support_fields {0, 3} b t₁ h₁
  obtain ⟨r2, -, k2, -⟩ := approxTerm_support_fields {0} t₀ t₂ h₂
  refine uvSubValuePlusD_congr_of_tendsto_ae D u (by rw [k1, k2, k0]) (fun k => ?_) hbar ε hε
  simp only [GE.pinPlus, k1, k2, k0, r1, r2, r0]

/-- **[R.15a.3.p3.h5zz61]** Wrapper (until the consumers use
`vertexLeftQ`): `vertexLeftQ_chain_uvSubValuePlusD_T1` at `a = false`. -/
theorem vertexLeft_chain_uvSubValuePlusD_T1 (D : DimReg) (f : Fin th.nf)
    {b t₀ t₁ t₂ : GE.Term (vertexLeft f)}
    (h₀ : t₀ ∈ (approxTerm {0, 3} b).support) (h₁ : t₁ ∈ (approxTerm {0, 3} b).support)
    (h₂ : t₂ ∈ (approxTerm {0} t₀).support) (u : Fin (vertexLeft f).g.loops)
    (hbar : ∀ᵐ b ∂(GE.pinMeasure fun k : {k // k ≠ u} => GE.pinPlus t₁ k.1), ∀ᵐ lp : ℝ,
      ∃ L A : ℂ → ℂ,
        (∀ ε : ℂ, ε.re < 1 → Tendsto (GE.uvBarInputPlus t₁ u (GE.withHard u b lp 0) ε) atTop (𝓝 (L ε))) ∧
        (∀ ε : ℂ, ε.re < 1 → Tendsto (fun s : ℝ => (s : ℂ) * (GE.uvBarInputPlus t₁ u (GE.withHard u b lp 0) ε s - L ε))
          atTop (𝓝 (A ε))) ∧
        ∀ ε : ℂ, ε.re < 1 → Tendsto (fun s : ℝ => (s : ℂ) * (GE.uvBarInputPlus t₁ u (GE.withHard u b lp 0) ε s -
          GE.uvBarInputPlus t₂ u (GE.withHard u b lp 0) ε s)) atTop (𝓝 0))
    (ε : ℂ) (hε : ε.re < 1) :
    uvSubValuePlusD D t₁ u ε = uvSubValuePlusD D t₂ u ε :=
  vertexLeftQ_chain_uvSubValuePlusD_T1 D false f h₀ h₁ h₂ u hbar ε hε


end DISFact
