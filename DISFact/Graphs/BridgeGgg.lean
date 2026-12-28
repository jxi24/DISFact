import DISFact.Assembly.LowOrderChainBridge

/-!
# The `d = 4` bridge for target-fed three-gluon chains (B85 (A))

The `d`-dimensional pre-integrand `GE.preIntegrandGD` [GE.E26g] at `d = 4` against the
four-dimensional [GE.E13], in the form of [R.15c.1.h138]–[R.15c.1.h178]:
* [GE.15.g4]: colour × spin split of [GE.E13] with three-gluon vertices, and the reduction of the
  bridge to a Dirac identity (whole scope of [GE.E24g1]);
* [GE.15.g5]: the three-gluon Lorentz part contracted with the inner gluon line is the same on both
  sides, for every `ξ` (B89 (A));
* [GE.15.g6]: the Dirac identity for one target-fed three-gluon vertex.
-/

namespace DISFact

variable {nf : ℕ} {Γ : CutGraph nf}

namespace GE

open Finset

/-! ### Colour split -/

/-- **[GE.15.g4] Lorentz part of a three-gluon vertex, four-dimensional side:** `GC_10 · VVV1` of
[GE.E9] at the spin labels of `σ`; old → new: with the factor `−1` of [N.R3] right of the cut
(B148 (A), project lead 2026-12-27). -/
noncomputable def gggLorentz4 (t : Term Γ) (σ : Assign Γ) (ℓ : FullLoop Γ) (v : Fin Γ.g.nV) : ℂ :=
  let he : ℕ → Option (Fin Γ.g.nH) := slotHE Γ v [.gluon, .gluon, .gluon]
  (if Γ.side v then 1 else -1 : ℂ) * Model.SM.GC_10 (4 * Real.pi) 1 * Model.SM.VVV1 DiracModel4.g
    (fun i : Fin 3 => match he (i : ℕ) with
      | some h => Chain.basisSlot (spinOf σ h)
      | none => 0)
    (fun i : Fin 3 => match he (i : ℕ) with
      | some h => cvec (t.vertexMom h ℓ)
      | none => 0)

/-- **[GE.15.g4] Dirac/Lorentz part of a vertex factor, three-gluon vertices included:**
[R.15c.1.h137] off the `ggg` vertices. -/
noncomputable def vertexDiracG (t : Term Γ) (σ : Assign Γ) (ℓ : FullLoop Γ) (ρL ρR : Fin 4)
    (v : Fin Γ.g.nV) : ℂ :=
  if Γ.g.kind v = .ggg then gggLorentz4 t σ ℓ v else vertexDirac t σ ℓ ρL ρR v

/-- **[GE.15.g4]** Vertex factors [GE.E9] split into Dirac/Lorentz and colour parts, three-gluon
vertices included ([R.15c.1.h141] for the other kinds). -/
theorem vertexFactor_eq_mulG (t : Term Γ) (σ : Assign Γ) (ℓ : FullLoop Γ) (ρL ρR : Fin 4)
    (v : Fin Γ.g.nV) (hk : Γ.g.kind v ≠ .gggg ∧ Γ.g.kind v ≠ .ghost) :
    vertexFactor t σ ℓ ρL ρR v = vertexDiracG t σ ℓ ρL ρR v * vertexColor t σ v := by
  by_cases hv : Γ.g.kind v = .ggg
  · simp only [vertexFactor, vertexDiracG, vertexColor, hv, isPdfOp, Model.SM.slotKinds,
      Model.SM.lineRule, Model.SM.bosonRule_ggg, Model.SM.bosonColor, gggLorentz4, spinOf,
      reduceCtorEq, ite_false, ite_true, Option.getD_some, Bool.false_eq_true]
    rw [mul_assoc (if Γ.side v then (1 : ℂ) else -1), mul_assoc (if Γ.side v then (1 : ℂ) else -1)]
    exact congrArg ((if Γ.side v then (1 : ℂ) else -1) * ·) (mul_right_comm _ _ _)
  · rw [vertexDiracG, if_neg hv]
    exact vertexFactor_eq_mul t σ ℓ ρL ρR v ⟨hv, hk.1, hk.2⟩

/-- **[GE.15.g4]** The Dirac/Lorentz body [R.15c.1.h142] with three-gluon vertices. -/
noncomputable def diracBodyG (t : Term Γ) (σ : Assign Γ) (ℓ : FullLoop Γ) (η : ℝ)
    (ρL ρR : Fin 4) : ℂ :=
  (∏ v, vertexDiracG t σ ℓ ρL ρR v) *
    ∏ h ∈ Finset.univ.filter (fun h : Fin Γ.g.nH => h < Γ.g.pair h), lineFactor t σ ℓ η h

/-- **[GE.15.g4]** The Dirac sum [R.15c.1.h142] with three-gluon vertices. -/
noncomputable def diracSumG (t : Term Γ) (σ : Assign Γ) (ℓ : FullLoop Γ) (η : ℝ) : ℂ :=
  ∑ ρL : Fin 4, ∑ ρR : Fin 4, photonWeight 4 t.kin.projectorP t.kin.q t.kin.Q t.kin.i ρL ρR *
    ∑ σ' ∈ Finset.univ.filter (fun σ' : Assign Γ => tgtProj σ' = σ), diracBodyG t σ' ℓ η ρL ρR

/-- **[GE.15.g4] Colour × spin split of [GE.E13] with three-gluon vertices:** as [R.15c.1.h142]
`preIntegrand_eq_colorSplit`, only the `gggg` and ghost vertices excluded. -/
theorem preIntegrand_eq_colorSplitG (t : Term Γ) (hpdf : t.kin.pdf = none)
    (hpp : t.pairProj = [])
    (hk : ∀ v, Γ.g.kind v ≠ .gggg ∧ Γ.g.kind v ≠ .ghost) {vT : Fin Γ.g.nV}
    (hvT : (List.finRange Γ.g.nV).find? (fun v => Γ.g.kind v == .target) = some vT)
    (ℓ : FullLoop Γ) (η : ℝ) :
    preIntegrand t ℓ η =
      1 / ((Nat.factorial Γ.g.nV : ℂ) * (Nat.factorial Γ.g.nH : ℂ)) * (1 / (4 * Real.pi : ℂ)) *
        (-1 : ℂ) ^ closedFermionLoops (Γ := Γ) *
        ∑ σ ∈ Finset.univ.filter (fun σ : Assign Γ => tgtSpinOnly σ),
          colorFactorD t.factorTerm σ * targetFactor t σ ℓ vT * diracSumG t.factorTerm σ ℓ η := by
  unfold preIntegrand
  have hpdf' : t.factorTerm.kin.pdf = none := hpdf
  have hpp' : t.factorTerm.pairProj = [] := hpp
  generalize t.factorTerm = t' at hpdf' hpp' ⊢
  have hT : Γ.g.kind vT = .target := by simpa using List.find?_some hvT
  have hfilt : Finset.univ.filter (fun h : Fin Γ.g.nH => h < Γ.g.pair h ∧ h ∉ pairEdges t') =
      Finset.univ.filter (fun h : Fin Γ.g.nH => h < Γ.g.pair h) := by
    simp [pairEdges, hpp']
  have hbody : ∀ ρL ρR σ, (∏ v, vertexFactor t' σ ℓ ρL ρR v) *
      (∏ h ∈ Finset.univ.filter (fun h : Fin Γ.g.nH => h < Γ.g.pair h), lineFactor t' σ ℓ η h) *
      targetFactor t σ ℓ vT =
      colorFactorD t' (tgtProj σ) * targetFactor t (tgtProj σ) ℓ vT * diracBodyG t' σ ℓ η ρL ρR := by
    intro ρL ρR σ
    rw [colorFactorD_tgtProj, targetFactor_tgtProj t σ ℓ hT, colorFactorD_eq_vertexLine, diracBodyG,
      Finset.prod_congr rfl (fun v _ => vertexFactor_eq_mulG t' σ ℓ ρL ρR v (hk v)),
      Finset.prod_mul_distrib]
    conv_lhs => rw [← Finset.prod_congr rfl (fun h _ => lineFactor_mul_lineColor t' σ ℓ η h),
      Finset.prod_mul_distrib]
    ring
  have hfib : ∀ ρL ρR, ∑ σ : Assign Γ, (∏ v, vertexFactor t' σ ℓ ρL ρR v) *
      (∏ h ∈ Finset.univ.filter (fun h : Fin Γ.g.nH => h < Γ.g.pair h), lineFactor t' σ ℓ η h) *
      targetFactor t σ ℓ vT =
      ∑ τ ∈ Finset.univ.filter (fun σ : Assign Γ => tgtSpinOnly σ),
        colorFactorD t' τ * targetFactor t τ ℓ vT *
          ∑ σ ∈ Finset.univ.filter (fun σ : Assign Γ => tgtProj σ = τ),
            diracBodyG t' σ ℓ η ρL ρR := by
    intro ρL ρR
    rw [Finset.sum_congr rfl (fun σ _ => hbody ρL ρR σ),
      ← Finset.sum_fiberwise_of_maps_to (s := Finset.univ)
        (t := Finset.univ.filter (fun σ : Assign Γ => tgtSpinOnly σ)) (g := tgtProj)
        (fun σ _ => by simpa using tgtSpinOnly_tgtProj σ)]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ hσ => ?_
    rw [(Finset.mem_filter.1 hσ).2]
  simp only [hpdf', hvT, hpp', List.map_nil, List.prod_nil, mul_one, hfilt]
  congr 1
  simp only [hfib, diracSumG, Finset.mul_sum]
  conv_lhs => enter [2, ρL]; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl fun ρL _ =>
    Finset.sum_congr rfl fun ρR _ => Finset.sum_congr rfl fun σ _ => ?_
  ring

/-- **[GE.15.g4]** In the scope of [GE.E24g1]: not a PDF term, no pair projections, no `gggg` or
ghost vertex; the chain is the quark walk from a target half-edge. -/
theorem openChainG_spec {t : Term Γ} {hs : List (Fin Γ.g.nH)} (hoc : openChainG t = some hs) :
    t.kin.pdf = none ∧ t.pairProj = [] ∧
      (∀ v, Γ.g.kind v ≠ .gggg ∧ Γ.g.kind v ≠ .ghost) ∧
      ∃ h0, hs = h0 :: walkQuark Γ.g.nH h0 := by
  unfold openChainG at hoc
  split at hoc
  · exact absurd hoc (by simp)
  split at hoc
  · exact absurd hoc (by simp)
  rename_i h0 _
  dsimp only at hoc
  split_ifs at hoc with hc
  simp only [Bool.and_eq_true] at hc
  refine ⟨Option.isNone_iff_eq_none.1 hc.1.1.1.2, List.isEmpty_iff.1 hc.1.1.1.1.2, fun v => ?_,
    h0, (Option.some.inj hoc).symm⟩
  have hv := List.all_eq_true.1 hc.2 v (List.mem_finRange v)
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hv
  rcases hv with (h | ⟨_, h⟩) | h
  · simp [h]
  · refine ⟨?_, ?_⟩ <;> intro he <;> simp [he] at h
  · refine ⟨?_, ?_⟩ <;> intro he <;> simp [gggTargetFed, he] at h

/-- **[GE.15.g4] The `d = 4` bridge of [GE.E26g] from the Dirac identity** (whole scope of
[GE.E24g1]): the form of [R.15c.1.h143] with `openChainG` and `chainMatGD` [GE.E24g3]. -/
theorem preIntegrandGD_four_eq_of_dirac (t : Term Γ)
    {hs : List (Fin Γ.g.nH)} (hoc : openChainG t = some hs) {vT : Fin Γ.g.nV}
    (hvT : (List.finRange Γ.g.nV).find? (fun v => Γ.g.kind v == .target) = some vT)
    {h0 hk : Fin Γ.g.nH} (hh0 : hs.head? = some h0) (hhk : hs.getLast? = some hk)
    (L : FullLoop Γ) (η : ℝ)
    (hD : ∀ σ : Assign Γ, tgtSpinOnly σ → colorFactorD t.factorTerm σ ≠ 0 →
      diracSumG t.factorTerm σ L η =
        ((-(photonSplit 4 t.factorTerm.kin.projectorP t.factorTerm.kin.q t.factorTerm.kin.Q t.factorTerm.kin.i).1) •
            chainMatGD t.factorTerm ⟨0, L, 0, true⟩ η 4 .metric hs (spinOf σ) +
          (photonSplit 4 t.factorTerm.kin.projectorP t.factorTerm.kin.q t.factorTerm.kin.Q t.factorTerm.kin.i).2 •
            chainMatGD t.factorTerm ⟨0, L, 0, true⟩ η 4 .momenta hs (spinOf σ))
          (spinOf σ (Γ.g.pair hk)) (spinOf σ h0)) :
    preIntegrandGD t ⟨0, L, 0, true⟩ η 4 = preIntegrand t L η := by
  obtain ⟨hpdf, hpp, hkind, -⟩ := openChainG_spec hoc
  rw [preIntegrand_eq_colorSplitG t hpdf hpp hkind hvT L η]
  unfold preIntegrandGD
  simp only [hoc, hvT, hh0, hhk]
  refine congrArg _ (Finset.sum_congr rfl fun σ hσ => ?_)
  by_cases hc : colorFactorD t.factorTerm σ = 0
  · simp only [hc, zero_mul]
  · rw [hD σ (Finset.mem_filter.1 hσ).2 hc]
    rfl

end GE

end DISFact
