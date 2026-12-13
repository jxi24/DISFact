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
  change c * -(∫ a, F a 0 * (((LC.dot (V a) (V a) : ℝ) : ℂ) /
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
    rw [preIntegrandD_ctCurrentLeft f k hk R H hH η d,
      preIntegrandD_ctCurrentLeft f k hk R H hH η' d])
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

/-- **[R.15a.3.p2j.h92] No UV subtraction on a loop through the target** ([GE.19a]): if a
half-edge `h₀` at the target (with `h₀ < pair h₀`) has nonzero coefficient on every loop, then
[GE.19a] `uvSubsOf R` is empty. -/
theorem uvSubsOf_eq_nil_of_target {Γ : CutGraph nf} (R : MomentumRouting Γ) (h₀ : Fin Γ.g.nH)
    (hT : Γ.g.kind (Γ.g.vtx h₀) = .target) (hlt : h₀ < Γ.g.pair h₀)
    (hC : ∀ j, R.loopCoeff h₀ j ≠ 0) : uvSubsOf R = [] := by
  unfold uvSubsOf
  rw [List.filterMap_eq_nil_iff]
  intro u _
  dsimp only
  split
  · rfl
  · rename_i hn
    exfalso
    apply hn
    simp only [Bool.or_eq_true, List.any_eq_true]
    left
    refine ⟨h₀, ?_, ?_⟩
    · simp [List.mem_filter, hlt, hC u]
    · simp [hT]

/-- **[R.15a.3.p2j.h93]** A base term with an empty `uvSub` list is the base term. -/
theorem base_with_uvSub_nil {Γ : CutGraph nf} (k : Kin nf) (R : MomentumRouting Γ) :
    ({ Term.base k R with uvSub := [] } : Term Γ) = Term.base k R := rfl

/-- **[R.15a.3.p2j.h94] The partner identity, left side, given the analytic inputs** (B61
step 3): with `δ₁ = δ₂` at `ε` ([H2.w]), the integrability of the `ctCurrent` value [GE.E29]
at `η = 0` and `k²` measurable and almost everywhere nonzero (for every routing), the summed values
of the left `ctCurrent` labelling class and of its `ctQuark` partner cancel. -/
theorem partner_sum_left_of {th : QCDTheory} (D : DimReg) (ct : CounterTerms th.nf)
    (T : TargetSubgraph th.nf) (f : Fin th.nf) (i : StructFn) (x Q μ : ℝ) (ε : ℂ)
    (hw : ct (.ctCurrent f 1) ε = ct (.ctQuark f 1) ε)
    (hi : ∀ R' : MomentumRouting (ctCurrentLeft f),
      Integrable (fun ℓ' => termEvalDAt (Term.base (disKin th ct T i x Q μ) R') false 0 0 ℓ' 0 ε)
        (pinMeasure (pinPlus (Term.base (disKin th ct T i x Q μ) R'))))
    (hg : ∀ R' : MomentumRouting (ctCurrentLeft f), Measurable fun ℓ' =>
      LC.dot (legMom (disKin th ct T i x Q μ).q (lfMom R' (disKin th ct T i x Q μ).q 2 ℓ'))
        (legMom (disKin th ct T i x Q μ).q (lfMom R' (disKin th ct T i x Q μ).q 2 ℓ')))
    (h0 : ∀ R' : MomentumRouting (ctCurrentLeft f),
      ∀ᵐ ℓ' ∂pinMeasure (pinPlus (Term.base (disKin th ct T i x Q μ) R')),
      LC.dot (legMom (disKin th ct T i x Q μ).q (lfMom R' (disKin th ct T i x Q μ).q 2 ℓ'))
        (legMom (disKin th ct T i x Q μ).q (lfMom R' (disKin th ct T i x Q μ).q 2 ℓ')) ≠ 0) :
    ((labellings (ctCurrentLeft f)).card : ℂ) *
        evalD D (disExpr th ct T (ctCurrentLeft f) i x Q μ) ε +
      ((labellings (ctQuarkLeft f)).card : ℂ) *
        evalD D (disExpr th ct T (ctQuarkLeft f) i x Q μ) ε = 0 := by
  set k := disKin th ct T i x Q μ with hkdef
  have hk : k.pdf = none := rfl
  obtain ⟨R', hR', hS', hO'⟩ := routing_ctCurrentLeft f
  obtain ⟨R, hR, hS, hO⟩ := routing_ctQuarkLeft f
  have hu' : uvSubsOf R' = [] := uvSubsOf_eq_nil_of_target R' 0 rfl (by simp [Fin.lt_def])
    (fun j => loopCoeff_ne_zero_of_pm R' j 0 (loopCoeff_pm_ctCurrentLeft f R' j))
  have hu : uvSubsOf R = [] := uvSubsOf_eq_nil_of_target R 0 rfl (by simp [Fin.lt_def])
    (fun j => loopCoeff_ne_zero_of_pm R j 0 (loopCoeff_pm_ctQuarkLeft f R j))
  rw [evalD_disExpr_of_tree D ct T i x Q μ hR' hS' hO' ε,
    evalD_disExpr_of_tree D ct T i x Q μ hR hS hO ε, hu, hu', base_with_uvSub_nil,
    base_with_uvSub_nil]
  set C := ∫ ℓ', termEvalDAt (Term.base k R') false 0 0 ℓ' 0 ε
    ∂pinMeasure (pinPlus (Term.base k R')) with hCdef
  have hC : limUnder (𝓝[>] (0 : ℝ))
      (fun η : ℝ => ∫ ℓ', termEvalDAt (Term.base k R') false 0 0 ℓ' η ε
      ∂pinMeasure (pinPlus (Term.base k R'))) = C := by
    refine Tendsto.limUnder_eq (tendsto_const_nhds.congr' (Eventually.of_forall fun η => ?_))
    exact integral_congr_ae (ae_of_all _ fun ℓ' =>
      (termEvalDAt_ctCurrentLeft_eta f k hk R' ℓ' η ε).symm)
  have hQ := (tendsto_integral_ctQuarkLeft f k hk R R' ε (hi R') (hg R') (h0 R')).limUnder_eq
  rw [hC, hQ, (ctCoeff_ctHandbags f ε).1, (ctCoeff_ctHandbags f ε).2.2.1]
  have hw' : (Term.base k R').kin.ct (.ctCurrent f 1) ε = (Term.base k R).kin.ct (.ctQuark f 1) ε :=
    hw
  have hcf : (ctCurrentLeft f).g.gPower - 2 * ctOrderSum (Γ := ctCurrentLeft f) =
      (ctQuarkLeft f).g.gPower - 2 * ctOrderSum (Γ := ctQuarkLeft f) := by
    simp [FGraph.gPower, ctOrderSum, Fin.sum_univ_succ, VertexKind.gPower, VertexKind.ctOrder]
  have c1 : (labellings (ctCurrentLeft f)).card = Nat.factorial 3 * Nat.factorial 6 :=
    card_labellings_rep f 0
  have c2 : (labellings (ctQuarkLeft f)).card = Nat.factorial 4 * Nat.factorial 8 :=
    card_labellings_rep f 2
  rw [hw', hcf, c1, c2]
  have h1 : (Nat.factorial 4 * Nat.factorial 8 : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.mul_pos (Nat.factorial_pos 4) (Nat.factorial_pos 8)).ne'
  push_cast
  field_simp
  ring

/-- **[R.15a.3.p2j.h95] The partner identity, right side, given the analytic inputs** (as
[R.15a.3.p2j.h94]): under the same inputs, the summed values of the right `ctCurrent`
labelling class and of its `ctQuark` partner cancel. -/
theorem partner_sum_right_of {th : QCDTheory} (D : DimReg) (ct : CounterTerms th.nf)
    (T : TargetSubgraph th.nf) (f : Fin th.nf) (i : StructFn) (x Q μ : ℝ) (ε : ℂ)
    (hw : ct (.ctCurrent f 1) ε = ct (.ctQuark f 1) ε)
    (hi : ∀ R' : MomentumRouting (ctCurrentRight f),
      Integrable (fun ℓ' => termEvalDAt (Term.base (disKin th ct T i x Q μ) R') false 0 0 ℓ' 0 ε)
        (pinMeasure (pinPlus (Term.base (disKin th ct T i x Q μ) R'))))
    (hg : ∀ R' : MomentumRouting (ctCurrentRight f), Measurable fun ℓ' =>
      LC.dot (legMom (disKin th ct T i x Q μ).q (lfMom R' (disKin th ct T i x Q μ).q 2 ℓ'))
        (legMom (disKin th ct T i x Q μ).q (lfMom R' (disKin th ct T i x Q μ).q 2 ℓ')))
    (h0 : ∀ R' : MomentumRouting (ctCurrentRight f),
      ∀ᵐ ℓ' ∂pinMeasure (pinPlus (Term.base (disKin th ct T i x Q μ) R')),
      LC.dot (legMom (disKin th ct T i x Q μ).q (lfMom R' (disKin th ct T i x Q μ).q 2 ℓ'))
        (legMom (disKin th ct T i x Q μ).q (lfMom R' (disKin th ct T i x Q μ).q 2 ℓ')) ≠ 0) :
    ((labellings (ctCurrentRight f)).card : ℂ) *
        evalD D (disExpr th ct T (ctCurrentRight f) i x Q μ) ε +
      ((labellings (ctQuarkRight f)).card : ℂ) *
        evalD D (disExpr th ct T (ctQuarkRight f) i x Q μ) ε = 0 := by
  set k := disKin th ct T i x Q μ with hkdef
  have hk : k.pdf = none := rfl
  obtain ⟨R', hR', hS', hO'⟩ := routing_ctCurrentRight f
  obtain ⟨R, hR, hS, hO⟩ := routing_ctQuarkRight f
  have hu' : uvSubsOf R' = [] := uvSubsOf_eq_nil_of_target R' 0 rfl (by simp [Fin.lt_def])
    (fun j => loopCoeff_ne_zero_of_pm R' j 0 (loopCoeff_pm_ctCurrentRight f R' j))
  have hu : uvSubsOf R = [] := uvSubsOf_eq_nil_of_target R 0 rfl (by simp [Fin.lt_def])
    (fun j => loopCoeff_ne_zero_of_pm R j 0 (loopCoeff_pm_ctQuarkRight f R j))
  rw [evalD_disExpr_of_tree D ct T i x Q μ hR' hS' hO' ε,
    evalD_disExpr_of_tree D ct T i x Q μ hR hS hO ε, hu, hu', base_with_uvSub_nil,
    base_with_uvSub_nil]
  set C := ∫ ℓ', termEvalDAt (Term.base k R') false 0 0 ℓ' 0 ε
    ∂pinMeasure (pinPlus (Term.base k R')) with hCdef
  have hC : limUnder (𝓝[>] (0 : ℝ))
      (fun η : ℝ => ∫ ℓ', termEvalDAt (Term.base k R') false 0 0 ℓ' η ε
      ∂pinMeasure (pinPlus (Term.base k R'))) = C := by
    refine Tendsto.limUnder_eq (tendsto_const_nhds.congr' (Eventually.of_forall fun η => ?_))
    exact integral_congr_ae (ae_of_all _ fun ℓ' =>
      (termEvalDAt_ctCurrentRight_eta f k hk R' ℓ' η ε).symm)
  have hQ := (tendsto_integral_ctQuarkRight f k hk R R' ε (hi R') (hg R') (h0 R')).limUnder_eq
  rw [hC, hQ, (ctCoeff_ctHandbags f ε).2.1, (ctCoeff_ctHandbags f ε).2.2.2]
  have hw' : (Term.base k R').kin.ct (.ctCurrent f 1) ε = (Term.base k R).kin.ct (.ctQuark f 1) ε :=
    hw
  have hcf : (ctCurrentRight f).g.gPower - 2 * ctOrderSum (Γ := ctCurrentRight f) =
      (ctQuarkRight f).g.gPower - 2 * ctOrderSum (Γ := ctQuarkRight f) := by
    simp [FGraph.gPower, ctOrderSum, Fin.sum_univ_succ, VertexKind.gPower, VertexKind.ctOrder]
  have c1 : (labellings (ctCurrentRight f)).card = Nat.factorial 3 * Nat.factorial 6 :=
    card_labellings_rep f 1
  have c2 : (labellings (ctQuarkRight f)).card = Nat.factorial 4 * Nat.factorial 8 :=
    card_labellings_rep f 3
  rw [hw', hcf, c1, c2]
  have h1 : (Nat.factorial 4 * Nat.factorial 8 : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.mul_pos (Nat.factorial_pos 4) (Nat.factorial_pos 8)).ne'
  push_cast
  field_simp
  ring

end CtGraphs

end DISFact
