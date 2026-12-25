import DISFact.Regions.Hypotheses
import DISFact.Graphs.LowOrderBubble

/-!
# Vanishing values from vanishing pre-integrands ([P5.V.d2]; B93 (A), B94-2)

Moved from `WitnessTadpole.lean` and extended to the on-shell insertions of the struck line.
-/

namespace DISFact

open Filter MeasureTheory Set Topology

namespace GE

variable {nf : ℕ} {Γ : CutGraph nf}

/-- **[P5.V.d2]** The limit of the zero function. -/
theorem limUnder_zero_fun {α : Type*} (F : Filter α) [F.NeBot] :
    limUnder F (fun _ => (0 : ℂ)) = 0 :=
  tendsto_const_nhds.limUnder_eq

/-- **[P5.V.d2]** The compensator input [GE.E30a] vanishes with the `d`-dimensional
pre-integrand. -/
theorem uvBarInput_eq_zero_of_preIntegrandD (t : Term Γ)
    (h0 : ∀ H η d, preIntegrandD t H η d = 0) (u : Fin Γ.g.loops) (ℓ : LoopMomenta Γ) :
    uvBarInput t u ℓ = fun _ _ => 0 := by
  funext ε tt
  simp only [uvBarInput, uvBarShell, uvBarPoint, h0, mul_zero, LF.minusValue_zero,
    intervalIntegral.integral_zero, sub_zero]
  exact limUnder_zero_fun _

/-- **[P5.V.d2]** The ray input [GE.E30] vanishes with the four-dimensional pre-integrand. -/
theorem uvRayInput_eq_zero_of_preIntegrand (t : Term Γ)
    (h0 : ∀ L η, preIntegrand t L η = 0) (u : Fin Γ.g.loops) (ℓ : LoopMomenta Γ) :
    uvRayInput t u ℓ = fun _ => 0 := by
  funext v
  simp only [uvRayInput, termEvalAt, h0, mul_zero, LF.minusValue_zero]
  exact limUnder_zero_fun _

/-- **[P5.V.d2]** The UV-subtracted 4-d value of a term with vanishing pre-integrands is `0`
(each subtraction [G.35s.d9] of the zero integrand is `0`). -/
theorem subtracted_eq_zero_of_preIntegrand (t : Term Γ)
    (h0 : ∀ L η, preIntegrand t L η = 0) (h0D : ∀ H η d, preIntegrandD t H η d = 0)
    (ℓ : LoopMomenta Γ) :
    limUnder (𝓝[>] (0 : ℝ)) (fun η : ℝ => termEvalAt t ℓ η) -
      (t.uvSub.map fun u => uvSubtractionRay (uvRayInput t u.loop ℓ) (uvBarInput t u.loop ℓ)
        t.kin.μ (ℓ u.loop).2).sum = 0 := by
  have hR := uvRayInput_eq_zero_of_preIntegrand t h0
  have hB := uvBarInput_eq_zero_of_preIntegrandD t h0D
  have hA : limUnder (𝓝[>] (0 : ℝ)) (fun η : ℝ => termEvalAt t ℓ η) = 0 := by
    simp only [termEvalAt, h0, mul_zero, LF.minusValue_zero]
    exact limUnder_zero_fun _
  have hS : ∀ u : UVSub Γ, uvSubtractionRay (uvRayInput t u.loop ℓ) (uvBarInput t u.loop ℓ)
      t.kin.μ (ℓ u.loop).2 = 0 := fun u => by
    have hl : limUnder Filter.atTop (fun _ : ℝ => (0 : ℂ)) = 0 := limUnder_zero_fun _
    simp [hR, hB, uvSubtractionRay, rayLead, rayLin, rayLog, uvCompensator, uvLogCoeff,
      uvLead, hl]
  simp [hA, hS]

/-- **[P5.V.d2]** A term whose pre-integrands vanish in four and in `d` dimensions has [GE.14]
value `0`, whatever its `uvSub` entries. The hypotheses are for every choice of residue rules
[GE.12r], for the on-shell insertions [GE.14r] (B93 (A); old: for `t` only). -/
theorem termEval_eq_zero_of_preIntegrand_of_preIntegrandD (t : Term Γ)
    (h0 : ∀ r L η, preIntegrand (t.withRes r) L η = 0)
    (h0D : t.kin.pdf = none → ∀ r H η d, preIntegrandD (t.withRes r) H η d = 0) :
    termEval t = 0 := by
  funext ℓ
  simp only [termEval, Pi.zero_apply]
  split_ifs with h
  · exact congrFun (struckEval_eq_zero_of_inner t fun hp r ℓ =>
      subtracted_eq_zero_of_preIntegrand _ (h0 r) (h0D hp r) ℓ) ℓ
  · simp only [Bool.or_eq_true, Option.isSome_iff_ne_none, not_or, ne_eq, not_not] at h
    exact subtracted_eq_zero_of_preIntegrand t (h0 t.res) (h0D h.1.1.2 t.res) ℓ

end GE

variable {th : QCDTheory}

/-- **[P5.V.d2]** The dim-reg value [R.15a.d1a] of a UV subtraction of a term with vanishing
`d`-dimensional pre-integrand is `0` (radial functional). -/
theorem uvSubValueD_radial_eq_zero_of_preIntegrandD {Γ : CutGraph th.nf} (t : GE.Term Γ)
    (h0 : ∀ H η d, GE.preIntegrandD t H η d = 0) (u : Fin Γ.g.loops) (ε : ℂ) :
    uvSubValueD radialDimReg t u ε = 0 := by
  have hl : limUnder Filter.atTop (fun _ : ℝ => (0 : ℂ)) = 0 := GE.limUnder_zero_fun _
  have hS : ∀ μ ε' (x : ℝ), uvSubtraction (fun _ _ => (0 : ℂ)) μ ε' x = 0 := fun μ ε' x => by
    simp [uvSubtraction, uvCompensator, uvLogCoeff, uvLead, hl]
  have hI : ∀ s, radialDimReg.integral s 0 (fun _ _ => (0 : ℂ)) = 0 := fun s =>
    congrFun (DR.splitDR_zero_fun 0) s
  simp only [uvSubValueD, GE.uvBarInput_eq_zero_of_preIntegrandD t h0, hS, hI,
    MeasureTheory.integral_zero, mul_zero]

/-- **[P5.V.d2]** The UV-subtraction value [R.15a.d1b] of a DIS term without counterterm whose
`d`-dimensional pre-integrand vanishes for every choice of residue rules is `0`. -/
theorem termUVValueD_radial_eq_zero_of_preIntegrandD {Γ : CutGraph th.nf} (t : GE.Term Γ)
    (hc : (t.pdfCt.isSome || t.kin.pdf.isSome || GE.hasCt (Γ := Γ)) = false)
    (h0 : ∀ r H η d, GE.preIntegrandD (t.withRes r) H η d = 0) (ε : ℂ) :
    termUVValueD (th := th) radialDimReg t ε = 0 := by
  have hu : ∀ r u, uvSubValueD radialDimReg (t.withRes r) u ε = 0 := fun r u =>
    uvSubValueD_radial_eq_zero_of_preIntegrandD _ (h0 r) u ε
  have hu0 : ∀ u, uvSubValueD radialDimReg t u ε = 0 := hu t.res
  simp only [termUVValueD, hc, Bool.false_eq_true, if_false]
  split_ifs
  · unfold struckUVValueD
    split_ifs
    · rfl
    · split
      · rfl
      · rename_i t' ht'
        obtain ⟨r, rfl⟩ := GE.struckSE_eq_withRes ht'
        simp [hu]
  · simp [hu0]

end DISFact
