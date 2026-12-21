import DISFact.Assembly.WitnessQuarkClassify
import DISFact.Graphs.OpenTasks

/-!
# Order-two witness graphs: three-gluon and ghost tadpoles, counterterm graphs [P5.V.d2]

Step (a') of the order-two quark case of the witness `dimReg` clause (B77 (C), B61 Resume).

* The `d`-dimensional colour factor [GE.E25] is `0` on every graph with a three-gluon vertex
  (as for ghost vertices, [GE.CZ2.h1]): `lineRule` has no entry for `.ggg`. So the pre-integrand
  [GE.E26] of a DIS term of such a graph is `0`, and with the radial functional so is its bare
  dim-reg value ([R.15c.1.h60]).
* A supported term of a graph with a `ggg` or ghost vertex and no `uvSub` entries has
  `termEvalD − termUVValueD = 0`; with a vanishing four-dimensional pre-integrand its [GE.14]
  value is `0` as well, and the witness clause holds for the graph.
* Counterterm graphs: `termUVValueD = termEvalD` and `termEval = 0` by definition, so every
  counterterm forward graph satisfies the witness clause.
-/

namespace DISFact

open Filter MeasureTheory Set Topology

namespace GE

variable {nf : ℕ} {Γ : CutGraph nf}

/-- **[P5.V.d2]** The colour factor [GE.E25] of an index assignment vanishes when the graph has
a three-gluon vertex: `lineRule` [N.R2] has no entry for `.ggg` (as [GE.CZ2.h1] for ghosts). -/
theorem colorFactorD_eq_zero_of_ggg (t : Term Γ) (v : Fin Γ.g.nV)
    (hv : Γ.g.kind v = .ggg) (σ : Assign Γ) : colorFactorD t σ = 0 := by
  unfold colorFactorD
  refine mul_eq_zero_of_left (Finset.prod_eq_zero (Finset.mem_univ v) ?_) _
  have hp : isPdfOp v = false := by simp [isPdfOp, hv]
  simp [hv, hp, Model.SM.slotKinds, Model.SM.lineRule]

/-- **[P5.V.d2]** A term whose graph has a three-gluon vertex is outside the chain scope
[GE.E24]. -/
theorem openChain_eq_none_of_ggg (t : Term Γ) (v : Fin Γ.g.nV)
    (hv : Γ.g.kind v = .ggg) : openChain t = none := by
  unfold openChain
  split
  · rfl
  · split
    · rfl
    · rw [ite_eq_right_iff]
      intro h
      exfalso
      have hall := (Bool.and_eq_true _ _ ▸ h).2
      rw [List.all_eq_true] at hall
      have := hall v (List.mem_finRange v)
      simp [hv] at this

/-- **[P5.V.d2]** A term whose graph has a three-gluon vertex is outside the scope of
[GE.E24n]. -/
theorem openChains_eq_none_of_ggg (t : Term Γ) (v : Fin Γ.g.nV)
    (hv : Γ.g.kind v = .ggg) : openChains t = none := by
  unfold openChains
  split
  · rfl
  · rw [ite_eq_right_iff]
    intro h
    exfalso
    have hall := (Bool.and_eq_true _ _ ▸ h).2
    rw [List.all_eq_true] at hall
    have := hall v (List.mem_finRange v)
    simp [hv] at this

/-- **[P5.V.d2]** A term whose graph has a three-gluon vertex is outside the scope of
[GE.E24u]. -/
theorem pairChain_eq_none_of_ggg (t : Term Γ) (v : Fin Γ.g.nV)
    (hv : Γ.g.kind v = .ggg) : pairChain t = none := by
  have hc : openChain { t with pairProj := [] } = none := openChain_eq_none_of_ggg _ v hv
  unfold pairChain
  split
  · rfl
  · rw [hc]

/-- **[P5.V.d2]** The `d`-dimensional pre-integrand [GE.E26] of a DIS term whose graph has a
three-gluon or ghost vertex is `0`. -/
theorem preIntegrandD_eq_zero_of_gluonic (t : Term Γ) (hpdf : t.kin.pdf = none)
    (v : Fin Γ.g.nV) (hv : Γ.g.kind v = .ggg ∨ Γ.g.kind v = .ghost)
    (H : HardSplit Γ) (η : ℝ) (d : ℂ) : preIntegrandD t H η d = 0 := by
  rcases hv with hv | hv
  · rw [preIntegrandD_eq_preIntegrandMCD t hpdf (openChain_eq_none_of_ggg t v hv)]
    simp [preIntegrandMCD, openChains_eq_none_of_ggg t v hv,
      preIntegrandPPD_of_pairChain_none t (pairChain_eq_none_of_ggg t v hv)]
  · rw [preIntegrandD_eq_preIntegrandMCD t hpdf (openChain_eq_none_of_ghost t v hv)]
    exact preIntegrandMCD_eq_zero_of_ghost t v hv H η d

end GE

variable {th : QCDTheory}

/-- **[P5.V.d2]** A term of a graph with a three-gluon or ghost vertex and without `uvSub`
entries has vanishing UV-subtracted dim-reg value `termEvalD − termUVValueD` (radial functional).
PDF, PDF-counterterm and counterterm-graph terms give `0` by the definition of [R.15a.d1b]. -/
theorem termEvalD_sub_termUVValueD_eq_zero_of_gluonic {Γ : CutGraph th.nf} (t : GE.Term Γ)
    (v : Fin Γ.g.nV) (hv : Γ.g.kind v = .ggg ∨ Γ.g.kind v = .ghost) (huv : t.uvSub = [])
    (ε : ℂ) :
    GE.termEvalD radialDimReg t ε - termUVValueD (th := th) radialDimReg t ε = 0 := by
  by_cases h1 : (t.pdfCt.isSome || t.kin.pdf.isSome || GE.hasCt (Γ := Γ)) = true
  · simp only [termUVValueD, h1, if_true, sub_self]
  · have h1' : (t.pdfCt.isSome || t.kin.pdf.isSome || GE.hasCt (Γ := Γ)) = false := by
      simpa using h1
    simp only [Bool.or_eq_false_iff, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none]
      at h1'
    obtain ⟨⟨hpc, hpdf⟩, hct⟩ := h1'
    have hU : termUVValueD (th := th) radialDimReg t ε = 0 := by
      simp [termUVValueD, hpc, hpdf, hct, huv]
    rw [hU, sub_zero, GE.termEvalD_of_pdfCt_none _ _ hpc]
    exact GE.termEvalDBare_radial_eq_zero t
      (fun H η d => GE.preIntegrandD_eq_zero_of_gluonic t hpdf v hv H η d) ε

/-- **[P5.V.d2]** The witness clause for one forward graph when every supported term of every
cut has vanishing UV-subtracted dim-reg value and vanishing four-dimensional value. -/
theorem dimRegContinuity_spacelikeWitness_of_terms_zero
    (ren : MSbarScheme th radialDimReg) (f : Fin th.nf) (k : ℕ)
    (i : StructFn) (x : Ioo (0 : ℝ) 1) (μr : ℝ) (G : FGraph th.nf)
    (h0 : ∀ (s : Fin G.nV → Bool) (Q : ℝ),
      ∀ t ∈ spacelikeWitnessSupportedTerms f
        (regionRemainderExpr th ren.ct (spacelikeQuarkTarget th.nf f) ⟨G, s⟩ i x Q μr),
        (∀ ε, GE.termEvalD radialDimReg t ε - termUVValueD (th := th) radialDimReg t ε = 0) ∧
          GE.termEval t = 0) :
    DimRegContinuityAt ren (spacelikeQuarkTarget th.nf f) k i x μr G := by
  apply dimRegContinuity_spacelikeWitness_of_supported_sum ren f k i x μr G
  refine Eventually.of_forall fun Q => ?_
  have hd : ∀ ε : ℂ, ∑ s ∈ cutsOf th.nf k G, ∑ t ∈ spacelikeWitnessSupportedTerms f
      (regionRemainderExpr th ren.ct (spacelikeQuarkTarget th.nf f) ⟨G, s⟩ i x Q μr),
      regionRemainderExpr th ren.ct (spacelikeQuarkTarget th.nf f) ⟨G, s⟩ i x Q μr t *
        (GE.termEvalD radialDimReg t ε - termUVValueD (th := th) radialDimReg t ε) = 0 :=
    fun ε => Finset.sum_eq_zero fun s _ => Finset.sum_eq_zero fun t ht => by
      rw [(h0 s Q t ht).1 ε, mul_zero]
  have h4 : ∀ ℓ : FwdLoop G, ∑ s ∈ cutsOf th.nf k G, ∑ t ∈ spacelikeWitnessSupportedTerms f
      (regionRemainderExpr th ren.ct (spacelikeQuarkTarget th.nf f) ⟨G, s⟩ i x Q μr),
      regionRemainderExpr th ren.ct (spacelikeQuarkTarget th.nf f) ⟨G, s⟩ i x Q μr t *
        GE.termEval t ℓ = 0 :=
    fun ℓ => Finset.sum_eq_zero fun s _ => Finset.sum_eq_zero fun t ht => by
      rw [(h0 s Q t ht).2, Pi.zero_apply, mul_zero]
  simp only [hd, h4, integral_zero]
  exact tendsto_const_nhds

/-- **[P5.V.d2]** Counterterm forward graphs satisfy the witness clause: on a graph with a
counterterm vertex `termUVValueD = termEvalD` ([R.15a.d1b]) and `termEval = 0` ([GE.14]). -/
theorem dimRegContinuity_spacelikeWitness_of_hasCt
    (ren : MSbarScheme th radialDimReg) (f : Fin th.nf) (k : ℕ)
    (i : StructFn) (x : Ioo (0 : ℝ) 1) (μr : ℝ) (G : FGraph th.nf)
    (v : Fin G.nV) (hv : (G.kind v).ctOrder.isSome) :
    DimRegContinuityAt ren (spacelikeQuarkTarget th.nf f) k i x μr G := by
  refine dimRegContinuity_spacelikeWitness_of_terms_zero ren f k i x μr G
    fun s Q t _ => ?_
  have hct : GE.hasCt (Γ := (⟨G, s⟩ : CutGraph th.nf)) = true :=
    List.any_eq_true.mpr ⟨v, List.mem_finRange v, hv⟩
  refine ⟨fun ε => by simp [termUVValueD, hct], funext fun ℓ => by simp [GE.termEval, hct]⟩

/-- **[P5.V.d2]** The witness clause for a forward graph with a three-gluon or ghost vertex
(order two with a quark target: the tadpoles of step (a')), given that its supported terms carry
no `uvSub` entries and have vanishing four-dimensional pre-integrand (for a tadpole the colour
sum `f^{abb} = 0`; both open, listed in the Resume of `B61-r15c1.md`). -/
theorem dimRegContinuity_spacelikeWitness_of_gluonic
    (ren : MSbarScheme th radialDimReg) (f : Fin th.nf) (k : ℕ)
    (i : StructFn) (x : Ioo (0 : ℝ) 1) (μr : ℝ) (G : FGraph th.nf)
    (v : Fin G.nV) (hv : G.kind v = .ggg ∨ G.kind v = .ghost)
    (huv : ∀ (s : Fin G.nV → Bool) (Q : ℝ),
      ∀ t ∈ spacelikeWitnessSupportedTerms f
        (regionRemainderExpr th ren.ct (spacelikeQuarkTarget th.nf f) ⟨G, s⟩ i x Q μr),
        t.uvSub = [])
    (h4 : ∀ (s : Fin G.nV → Bool) (Q : ℝ),
      ∀ t ∈ spacelikeWitnessSupportedTerms f
        (regionRemainderExpr th ren.ct (spacelikeQuarkTarget th.nf f) ⟨G, s⟩ i x Q μr),
        ∀ L η, GE.preIntegrand t L η = 0) :
    DimRegContinuityAt ren (spacelikeQuarkTarget th.nf f) k i x μr G :=
  dimRegContinuity_spacelikeWitness_of_terms_zero ren f k i x μr G fun s Q t ht =>
    ⟨termEvalD_sub_termUVValueD_eq_zero_of_gluonic t v hv (huv s Q t ht),
      GE.termEval_eq_zero_of_preIntegrand t (huv s Q t ht) (h4 s Q t ht)⟩

end DISFact
