import DISFact.Assembly.UVCancelCatEarsCtValue

/-!
# [R.15a.3.E.h2t] Projector form of the cat's-ears counterterm tree values (B67, h2n step S8)

If the chain matrices [GE.E24q] of a several-chain DIS term do not depend on `d` (tree chains: no
contracted Lorentz pair, photon index summed over four dimensions), its `d`-dimensional pre-integrand
[GE.E26b] is `−a(d) M + b(d) N` with `(a, b)` the projector split [GE.E23b] and `M`, `N` independent
of `d` ([R.15a.3.E.h2t2]). For `F1` this is `2/(d − 2)` times the `d = 4` value ([R.15a.3.E.h2t4]),
and the `η → 0⁺` tree value of [GE.E29] scales by `(1 − ε)⁻¹` once the `ε = 0` limits exist
([R.15a.3.E.h2t6]).
-/

namespace DISFact

open GE Filter Topology

namespace CtGraphs

variable {nf : ℕ} {Γ : CutGraph nf}

/-- **[R.15a.3.E.h2t1] Metric and momenta parts of the several-chain amplitude at `d = 4`**: the
two chain values of [GE.E24t] that multiply `−a` and `b`, with the chain matrices at `d = 4`. -/
noncomputable def chainParts4 (t : Term Γ) (H : HardSplit Γ) (η : ℝ)
    (hss : List (List (Fin Γ.g.nH))) (σ : Assign Γ) : ℂ × ℂ :=
  let μT : Fin Γ.g.nH → Fin 4 := fun h => spin4 (Γ.g.field h) (σ h).1
  let prodE : PhotonMode → Option (Fin 4) → ℂ := fun pm ρ =>
    (hss.map fun hs => chainEntryD (chainMatMD t H η 4 pm hs μT ρ) σ hs).prod
  ((if hss.any fun hs => decide (2 ≤ photonCount (Γ := Γ) hs) then prodE .metric none
    else ∑ ρ : Fin 4, DiracModel4.η ρ * prodE .metric (some ρ)), prodE .momenta none)

/-- **[R.15a.3.E.h2t1]** With `d`-independent chain matrices, [GE.E24t] is `−a(d)·M_σ + b(d)·N_σ`
with `(M_σ, N_σ)` = [R.15a.3.E.h2t1] `chainParts4`. -/
theorem multiChainAmpD_eq_chainParts4 (t : Term Γ) (H : HardSplit Γ) (η : ℝ) (d : ℂ)
    (hss : List (List (Fin Γ.g.nH))) (σ : Assign Γ)
    (hd : ∀ pm hs μT ρ, (pm = .momenta ∨ ρ ≠ none ∨
        hss.any (fun hs => decide (2 ≤ photonCount (Γ := Γ) hs)) = true) →
      chainMatMD t H η d pm hs μT ρ = chainMatMD t H η 4 pm hs μT ρ) :
    multiChainAmpD t H η d hss σ =
      -(photonSplit d t.kin.projectorP t.kin.q t.kin.Q t.kin.i).1 * (chainParts4 t H η hss σ).1 +
        (photonSplit d t.kin.projectorP t.kin.q t.kin.Q t.kin.i).2 * (chainParts4 t H η hss σ).2 := by
  have hm : ∀ hs μT, chainMatMD t H η d .momenta hs μT none =
      chainMatMD t H η 4 .momenta hs μT none := fun hs μT => hd _ hs μT none (.inl rfl)
  have hr : ∀ hs μT r, chainMatMD t H η d .metric hs μT (some r) =
      chainMatMD t H η 4 .metric hs μT (some r) := fun hs μT r =>
    hd _ hs μT _ (.inr (.inl (by simp)))
  simp only [multiChainAmpD, chainParts4, hm, hr]
  split_ifs with h
  · simp only [hd _ _ _ none (.inr (.inr h))]
  · rfl

/-- **[R.15a.3.E.h2t2]** Distributing a weighted sum of `−a M_σ + b N_σ`. -/
theorem sum_mul_split_aux {ι : Type*} (S : Finset ι) (c a b : ℂ) (X M N : ι → ℂ) :
    c * ∑ σ ∈ S, X σ * (-a * M σ + b * N σ) =
      -a * (c * ∑ σ ∈ S, X σ * M σ) + b * (c * ∑ σ ∈ S, X σ * N σ) := by
  rw [Finset.sum_congr rfl fun σ _ =>
      (show X σ * (-a * M σ + b * N σ) = -a * (X σ * M σ) + b * (X σ * N σ) by ring),
    Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  ring

/-- **[R.15a.3.E.h2t2] Projector form of the several-chain pre-integrand** (B67, h2n S8): if the
chain matrices of the factor term do not depend on `d`, then [GE.E26b] is `−a(d) M + b(d) N` with
`M`, `N` independent of `d` (the form h2n10/h2n11 take as input). -/
theorem preIntegrandMCD_split (t : Term Γ) (H : HardSplit Γ) (η : ℝ)
    (hss : List (List (Fin Γ.g.nH))) (vT : Fin Γ.g.nV) (hch : openChains t = some hss)
    (hT : (List.finRange Γ.g.nV).find? (fun v => Γ.g.kind v == .target) = some vT) :
    ∃ M N : ℂ, ∀ d : ℂ, (∀ pm hs μT ρ, (pm = .momenta ∨ ρ ≠ none ∨
        hss.any (fun hs => decide (2 ≤ photonCount (Γ := Γ) hs)) = true) →
        chainMatMD t.factorTerm H η d pm hs μT ρ = chainMatMD t.factorTerm H η 4 pm hs μT ρ) →
      preIntegrandMCD t H η d =
        -(photonSplit d t.factorTerm.kin.projectorP t.factorTerm.kin.q t.factorTerm.kin.Q
            t.factorTerm.kin.i).1 * M +
          (photonSplit d t.factorTerm.kin.projectorP t.factorTerm.kin.q t.factorTerm.kin.Q
            t.factorTerm.kin.i).2 * N := by
  refine ⟨1 / ((Nat.factorial Γ.g.nV : ℂ) * (Nat.factorial Γ.g.nH : ℂ)) *
      (1 / (4 * Real.pi : ℂ)) * (-1 : ℂ) ^ closedFermionLoops (Γ := Γ) *
      ∑ σ ∈ Finset.univ.filter (fun σ : Assign Γ => tgtSpinOnly σ),
        colorFactorD t.factorTerm σ * targetFactor t σ H.loops vT *
          (chainParts4 t.factorTerm H η hss σ).1,
    1 / ((Nat.factorial Γ.g.nV : ℂ) * (Nat.factorial Γ.g.nH : ℂ)) *
      (1 / (4 * Real.pi : ℂ)) * (-1 : ℂ) ^ closedFermionLoops (Γ := Γ) *
      ∑ σ ∈ Finset.univ.filter (fun σ : Assign Γ => tgtSpinOnly σ),
        colorFactorD t.factorTerm σ * targetFactor t σ H.loops vT *
          (chainParts4 t.factorTerm H η hss σ).2, fun d hd => ?_⟩
  have e : preIntegrandMCD t H η d =
      1 / ((Nat.factorial Γ.g.nV : ℂ) * (Nat.factorial Γ.g.nH : ℂ)) *
        (1 / (4 * Real.pi : ℂ)) * (-1 : ℂ) ^ closedFermionLoops (Γ := Γ) *
        ∑ σ ∈ Finset.univ.filter (fun σ : Assign Γ => tgtSpinOnly σ),
          colorFactorD t.factorTerm σ * targetFactor t σ H.loops vT *
            multiChainAmpD t.factorTerm H η d hss σ := by
    unfold preIntegrandMCD
    rw [hch, hT]
  rw [e, Finset.sum_congr rfl fun σ _ => by
    rw [multiChainAmpD_eq_chainParts4 t.factorTerm H η d hss σ hd]]
  exact sum_mul_split_aux _ _ _ _ _ _ _

/-- **[R.15a.3.E.h2t3]** A DIS term without PDF and without a single open chain [GE.E24] has the
several-chain pre-integrand [GE.E26b]. -/
theorem preIntegrandD_eq_MCD (t : Term Γ) (H : HardSplit Γ) (η : ℝ) (d : ℂ)
    (hpdf : t.kin.pdf = none) (hoc : openChain t = none) :
    preIntegrandD t H η d = preIntegrandMCD t H η d := by
  simp [preIntegrandD, hpdf, hoc]

/-- **[R.15a.3.E.h2t4] `F1`: the pre-integrand scales as `2/(d − 2)`** (B67, h2n S8, the
pre-integrand form of [R.15a.3.E.h2i11]): under the hypotheses of [R.15a.3.E.h2t2] at `d`, for
`i = F1` the pre-integrand at `d` is `2/(d − 2)` times its value at `d = 4`. -/
theorem preIntegrandD_F1_eq_smul (t : Term Γ) (H : HardSplit Γ) (η : ℝ) (d : ℂ)
    (hss : List (List (Fin Γ.g.nH))) (vT : Fin Γ.g.nV)
    (hpdf : t.kin.pdf = none) (hoc : openChain t = none) (hch : openChains t = some hss)
    (hT : (List.finRange Γ.g.nV).find? (fun v => Γ.g.kind v == .target) = some vT)
    (hi : t.factorTerm.kin.i = .F1)
    (hd : ∀ pm hs μT ρ, (pm = .momenta ∨ ρ ≠ none ∨
        hss.any (fun hs => decide (2 ≤ photonCount (Γ := Γ) hs)) = true) →
        chainMatMD t.factorTerm H η d pm hs μT ρ = chainMatMD t.factorTerm H η 4 pm hs μT ρ) :
    preIntegrandD t H η d = 2 / (d - 2) * preIntegrandD t H η 4 := by
  obtain ⟨M, N, h⟩ := preIntegrandMCD_split t H η hss vT hch hT
  rw [preIntegrandD_eq_MCD t H η d hpdf hoc, preIntegrandD_eq_MCD t H η 4 hpdf hoc, h d hd,
    h 4 fun _ _ _ _ _ => rfl, hi, photonSplit_F1_eq_smul d]
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

/-- **[R.15a.3.E.h2t5]** `limUnder` commutes with a constant factor when the limit exists. -/
theorem limUnder_const_mul_of_tendsto {α : Type*} {F : Filter α} [F.NeBot] {g : α → ℂ} {L : ℂ}
    (c : ℂ) (h : Tendsto g F (𝓝 L)) :
    limUnder F (fun a => c * g a) = c * limUnder F g := by
  rw [h.limUnder_eq, (h.const_mul c).limUnder_eq]

/-- **[R.15a.3.E.h2t5]** [LF.27a] commutes with a constant factor when its `ε → 0⁺` limit
exists. -/
theorem minusValue_const_mul_of_tendsto {ι : Type*} [Fintype ι] (S : ι → Bool)
    (F : (ι → ℝ) → ℂ) (c : ℂ) {L : ℂ}
    (h : Tendsto (fun ε => ∫ m, LF.lfDamp S ε m * F m) (𝓝[>] (0 : ℝ)) (𝓝 L)) :
    LF.minusValue S (fun m => c * F m) = c * LF.minusValue S F := by
  unfold LF.minusValue
  rw [← limUnder_const_mul_of_tendsto c h]
  congr 1
  funext ε
  rw [← MeasureTheory.integral_const_mul]
  congr 1
  funext m
  ring

/-- **[R.15a.3.E.h2t6] The tree value scales with the pre-integrand** (B67, h2n S8, the lift of
[R.15a.3.E.h2t4] through [GE.E29]): if at every hard split the pre-integrand at `d = 4 − 2ε` is
`c` times its value at `d = 4`, and the `ε = 0` limits exist (the `l⁻` limit at every `ℓ, η` and the
`η → 0⁺` limit of the loop integral), then the `η → 0⁺` tree value at `ε` is `c` times the one at
`ε = 0`. -/
theorem limUnder_termEvalDAt_eq_mul (t : Term Γ) (dir : Fin Γ.g.loops → ℤ)
    (lsq : ℝ) (μ : MeasureTheory.Measure (LoopMomenta Γ)) (ε c : ℂ)
    (hpre : ∀ H η, preIntegrandD t H η (4 - 2 * ε) = c * preIntegrandD t H η 4)
    (hex : ∀ ℓ η, ∃ L, Tendsto (fun e => ∫ m, LF.lfDamp (virtFree t) e m *
        (((hardMap t dir lsq ℓ m).2 : ℂ) *
          preIntegrandD t ⟨dir, (hardMap t dir lsq ℓ m).1, lsq, true⟩ η 4))
        (𝓝[>] (0 : ℝ)) (𝓝 L))
    (hex0 : ∃ L, Tendsto (fun η : ℝ => ∫ ℓ, termEvalDAt t false dir lsq ℓ η 0 ∂μ)
        (𝓝[>] (0 : ℝ)) (𝓝 L)) :
    limUnder (𝓝[>] (0 : ℝ)) (fun η : ℝ => ∫ ℓ, termEvalDAt t false dir lsq ℓ η ε ∂μ) =
      c * limUnder (𝓝[>] (0 : ℝ)) (fun η : ℝ => ∫ ℓ, termEvalDAt t false dir lsq ℓ η 0 ∂μ) := by
  have hpt : ∀ ℓ η, termEvalDAt t false dir lsq ℓ η ε = c * termEvalDAt t false dir lsq ℓ η 0 := by
    intro ℓ η
    obtain ⟨L, hL⟩ := hex ℓ η
    have hm := minusValue_const_mul_of_tendsto (virtFree t) (fun m =>
      ((hardMap t dir lsq ℓ m).2 : ℂ) *
        preIntegrandD t ⟨dir, (hardMap t dir lsq ℓ m).1, lsq, true⟩ η 4) c hL
    simp only [termEvalDAt, hpre, mul_zero, sub_zero, Bool.false_eq_true, ↓reduceIte]
    rw [show (fun m : FreeLoop t → ℝ => ((hardMap t dir lsq ℓ m).2 : ℂ) *
        (c * preIntegrandD t ⟨dir, (hardMap t dir lsq ℓ m).1, lsq, true⟩ η 4)) =
        fun m => c * (((hardMap t dir lsq ℓ m).2 : ℂ) *
          preIntegrandD t ⟨dir, (hardMap t dir lsq ℓ m).1, lsq, true⟩ η 4) from
      funext fun m => by ring, hm]
    ring
  obtain ⟨L, hL⟩ := hex0
  simp only [hpt, MeasureTheory.integral_const_mul]
  exact limUnder_const_mul_of_tendsto c hL

end CtGraphs

end DISFact
