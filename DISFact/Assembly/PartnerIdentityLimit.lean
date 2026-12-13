import DISFact.Assembly.PartnerIdentityMomenta

/-!
# The `η → 0⁺` limit of the counterterm handbags ([R.15a.3.p2j], B61 step 3)

The per-side `η → 0⁺` limit of the partner identity [R.15a.3.p2j.h80]/[h81], and the assembly of
the first two conjuncts of [R.15a.3.p2j] from it, given the integrability of the `ctCurrent` value,
the measurability of `k²` and `k² ≠ 0` almost everywhere (`k` the target-leg momentum).
-/

namespace DISFact

variable {nf : ℕ}

namespace CtGraphs

open DISFact.GE MeasureTheory Filter Topology

/-- **[R.15a.3.p2j.h86]** The ratio [R.15a.3.p2j.h52] with the sign of its `iη` made explicit. -/
theorem selfRatio_eq (b : Bool) (v : LC) (η : ℝ) :
    selfRatio b v η = ((LC.dot v v : ℝ) : ℂ) /
      (((LC.dot v v : ℝ) : ℂ) + ((Chain.i0Sign b * η : ℝ) : ℂ) * Complex.I) := rfl

/-- **[R.15a.3.p2j.h87] The `η → 0⁺` limit of a partner-identity integral** (abstract form of
[R.15a.3.p2j.h80]/[h81] with [R.15a.3.p2j.h85]): for an `η`-independent integrable `F` and a
vector `V` whose square is measurable and nonzero almost everywhere,
`c ∫ −selfRatio(V) · F → −c ∫ F`. -/
theorem tendsto_const_mul_integral_neg_selfRatio {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (c : ℂ) (b : Bool) (V : α → LC) (F : α → ℝ → ℂ) (hF : ∀ a η, F a η = F a 0)
    (hi : Integrable (fun a => F a 0) μ) (hg : Measurable fun a => LC.dot (V a) (V a))
    (h0 : ∀ᵐ a ∂μ, LC.dot (V a) (V a) ≠ 0) :
    Tendsto (fun η : ℝ => c * ∫ a, -selfRatio b (V a) η * F a η ∂μ) (𝓝[>] 0)
      (𝓝 (c * -∫ a, F a 0 ∂μ)) := by
  have key := tendsto_integral_mul_div_add_sI (f := fun a => F a 0)
    (g := fun a => LC.dot (V a) (V a)) (Chain.i0Sign b) hi hg h0
  refine (key.neg.const_mul c).congr' (Eventually.of_forall fun η => ?_)
  have e : ∀ a, -selfRatio b (V a) η * F a η = -(F a 0 * (((LC.dot (V a) (V a) : ℝ) : ℂ) /
      (((LC.dot (V a) (V a) : ℝ) : ℂ) + ((Chain.i0Sign b * η : ℝ) : ℂ) * Complex.I))) := by
    intro a
    rw [hF a η, selfRatio_eq]
    ring
  show c * -(∫ a, F a 0 * (((LC.dot (V a) (V a) : ℝ) : ℂ) /
      (((LC.dot (V a) (V a) : ℝ) : ℂ) + ((Chain.i0Sign b * η : ℝ) : ℂ) * Complex.I)) ∂μ) =
    c * ∫ a, -selfRatio b (V a) η * F a η ∂μ
  rw [← integral_neg]
  exact congrArg (fun z => c * z) (integral_congr_ae (ae_of_all _ fun a => (e a).symm))

/-- **[R.15a.3.p2j.h88]** The value [GE.E29] of the left `ctCurrent` handbag does not depend on
`η` ([R.15a.3.p2j.h84] with [R.15a.3.p2j.h48]). -/
theorem termEvalDAt_ctCurrentLeft_eta (f : Fin nf) (k : Kin nf) (hk : k.pdf = none)
    (R : MomentumRouting (ctCurrentLeft f)) (ℓ : LoopMomenta (ctCurrentLeft f)) (η : ℝ) (ε : ℂ) :
    termEvalDAt (Term.base k R) false 0 0 ℓ η ε = termEvalDAt (Term.base k R) false 0 0 ℓ 0 ε :=
  termEvalDAt_eta_indep _ 0 (fun H hH η η' d => by
    rw [preIntegrandD_ctCurrentLeft f k hk R H hH η d, preIntegrandD_ctCurrentLeft f k hk R H hH η' d])
    false 0 ℓ η 0 ε

/-- **[R.15a.3.p2j.h89]** The value [GE.E29] of the right `ctCurrent` handbag does not depend on
`η` ([R.15a.3.p2j.h84] with [R.15a.3.p2j.h49]). -/
theorem termEvalDAt_ctCurrentRight_eta (f : Fin nf) (k : Kin nf) (hk : k.pdf = none)
    (R : MomentumRouting (ctCurrentRight f)) (ℓ : LoopMomenta (ctCurrentRight f)) (η : ℝ)
    (ε : ℂ) :
    termEvalDAt (Term.base k R) false 0 0 ℓ η ε = termEvalDAt (Term.base k R) false 0 0 ℓ 0 ε :=
  termEvalDAt_eta_indep _ 0 (fun H hH η η' d => by
    rw [preIntegrandD_ctCurrentRight f k hk R H hH η d,
      preIntegrandD_ctCurrentRight f k hk R H hH η' d])
    false 0 ℓ η 0 ε

/-- **[R.15a.3.p2j.h90] The per-side `η → 0⁺` limit, left side** ([R.15a.3.p2j.h80],
[R.15a.3.p2j.h87]): the loop integral of the `ctQuark` handbag tends to `−(3!6!)/(4!8!)` times
that of its `ctCurrent` partner, given the integrability of the latter and that `k²` is
measurable and almost everywhere nonzero. -/
theorem tendsto_integral_ctQuarkLeft (f : Fin nf) (k : Kin nf) (hk : k.pdf = none)
    (R : MomentumRouting (ctQuarkLeft f)) (R' : MomentumRouting (ctCurrentLeft f)) (ε : ℂ)
    (hi : Integrable (fun ℓ' => termEvalDAt (Term.base k R') false 0 0 ℓ' 0 ε)
      (pinMeasure (pinPlus (Term.base k R'))))
    (hg : Measurable fun ℓ' : LoopMomenta (ctCurrentLeft f) =>
      LC.dot (legMom k.q (lfMom R' k.q 2 ℓ')) (legMom k.q (lfMom R' k.q 2 ℓ')))
    (h0 : ∀ᵐ ℓ' ∂pinMeasure (pinPlus (Term.base k R')),
      LC.dot (legMom k.q (lfMom R' k.q 2 ℓ')) (legMom k.q (lfMom R' k.q 2 ℓ')) ≠ 0) :
    Tendsto (fun η : ℝ => ∫ ℓ, termEvalDAt (Term.base k R) false 0 0 ℓ η ε
        ∂pinMeasure (pinPlus (Term.base k R))) (𝓝[>] 0)
      (𝓝 ((Nat.factorial 3 * Nat.factorial 6 : ℂ) / (Nat.factorial 4 * Nat.factorial 8) *
        -∫ ℓ', termEvalDAt (Term.base k R') false 0 0 ℓ' 0 ε
          ∂pinMeasure (pinPlus (Term.base k R')))) := by
  have L := tendsto_const_mul_integral_neg_selfRatio
    ((Nat.factorial 3 * Nat.factorial 6 : ℂ) / (Nat.factorial 4 * Nat.factorial 8)) true
    (fun ℓ' => legMom k.q (lfMom R' k.q 2 ℓ'))
    (fun ℓ' η => termEvalDAt (Term.base k R') false 0 0 ℓ' η ε)
    (fun ℓ' η => termEvalDAt_ctCurrentLeft_eta f k hk R' ℓ' η ε) hi hg h0
  exact L.congr' (Eventually.of_forall fun η =>
    (integral_termEvalDAt_ctQuarkLeft f k hk R R' η ε).symm)

/-- **[R.15a.3.p2j.h91] The per-side `η → 0⁺` limit, right side** (as [R.15a.3.p2j.h90], from
[R.15a.3.p2j.h81]). -/
theorem tendsto_integral_ctQuarkRight (f : Fin nf) (k : Kin nf) (hk : k.pdf = none)
    (R : MomentumRouting (ctQuarkRight f)) (R' : MomentumRouting (ctCurrentRight f)) (ε : ℂ)
    (hi : Integrable (fun ℓ' => termEvalDAt (Term.base k R') false 0 0 ℓ' 0 ε)
      (pinMeasure (pinPlus (Term.base k R'))))
    (hg : Measurable fun ℓ' : LoopMomenta (ctCurrentRight f) =>
      LC.dot (legMom k.q (lfMom R' k.q 2 ℓ')) (legMom k.q (lfMom R' k.q 2 ℓ')))
    (h0 : ∀ᵐ ℓ' ∂pinMeasure (pinPlus (Term.base k R')),
      LC.dot (legMom k.q (lfMom R' k.q 2 ℓ')) (legMom k.q (lfMom R' k.q 2 ℓ')) ≠ 0) :
    Tendsto (fun η : ℝ => ∫ ℓ, termEvalDAt (Term.base k R) false 0 0 ℓ η ε
        ∂pinMeasure (pinPlus (Term.base k R))) (𝓝[>] 0)
      (𝓝 ((Nat.factorial 3 * Nat.factorial 6 : ℂ) / (Nat.factorial 4 * Nat.factorial 8) *
        -∫ ℓ', termEvalDAt (Term.base k R') false 0 0 ℓ' 0 ε
          ∂pinMeasure (pinPlus (Term.base k R')))) := by
  have L := tendsto_const_mul_integral_neg_selfRatio
    ((Nat.factorial 3 * Nat.factorial 6 : ℂ) / (Nat.factorial 4 * Nat.factorial 8)) false
    (fun ℓ' => legMom k.q (lfMom R' k.q 2 ℓ'))
    (fun ℓ' η => termEvalDAt (Term.base k R') false 0 0 ℓ' η ε)
    (fun ℓ' η => termEvalDAt_ctCurrentRight_eta f k hk R' ℓ' η ε) hi hg h0
  exact L.congr' (Eventually.of_forall fun η =>
    (integral_termEvalDAt_ctQuarkRight f k hk R R' η ε).symm)

end CtGraphs

end DISFact
