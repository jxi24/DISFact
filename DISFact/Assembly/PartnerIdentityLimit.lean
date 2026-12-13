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

/-- **[R.15a.3.p2j.h96]** The square of the target-leg momentum [R.15a.3.p2j.h77] is a
measurable function of the light-front variables of the cut line. -/
theorem measurable_legMom_sq (q : LC) :
    Measurable fun p : LF.Momentum => LC.dot (legMom q p) (legMom q p) := by
  simp only [LC.dot, legMom, lcAdd, lcZsmul, LF.onShell, LF.onShellMinus]
  fun_prop

/-- **[R.15a.3.p2j.h97]** With one loop, `k²` is a measurable function of the loop variables. -/
theorem measurable_legMom_sq_lfMom {Γ : CutGraph nf} (R : MomentumRouting Γ) (q : LC)
    (h : Fin Γ.g.nH) (j0 : Fin Γ.g.loops) (hj : ∀ j, j = j0) :
    Measurable fun ℓ : LoopMomenta Γ =>
      LC.dot (legMom q (lfMom R q h ℓ)) (legMom q (lfMom R q h ℓ)) := by
  have e : (fun ℓ : LoopMomenta Γ => lfMom R q h ℓ) = fun ℓ =>
      (R.loopCoeff h j0 : ℝ) • ℓ j0 + (R.qCoeff h : ℝ) • (q.plus, q.perp) :=
    funext (lfMom_eq R q h j0 hj)
  have hm : Measurable fun ℓ : LoopMomenta Γ => lfMom R q h ℓ := by
    rw [e]
    fun_prop
  exact (measurable_legMom_sq q).comp hm

/-- **[R.15a.3.p2j.h98]** A measurable function on `ℝ × E` whose zero set meets every line
`{(x, y) : x ∈ ℝ}` in a finite set is nonzero almost everywhere (Fubini). -/
theorem ae_ne_zero_of_finite_slices {E : Type*} [MeasureSpace E]
    [MeasureTheory.SFinite (volume : Measure E)] (G : ℝ × E → ℝ) (hG : Measurable G)
    (hfin : ∀ y, {x | G (x, y) = 0}.Finite) : ∀ᵐ z ∂(volume : Measure (ℝ × E)), G z ≠ 0 := by
  have hms : MeasurableSet {z : ℝ × E | G z ≠ 0} :=
    ((measurableSet_singleton (0 : ℝ)).preimage hG).compl
  rw [Measure.volume_eq_prod, Measure.ae_prod_iff_ae_ae hms,
    Measure.ae_ae_comm (p := fun x y => G (x, y) ≠ 0) hms]
  refine Eventually.of_forall fun y => ?_
  rw [ae_iff]
  simpa only [ne_eq, not_not] using (hfin y).measure_zero volume

/-- **[R.15a.3.p2j.h99]** On a line of fixed transverse momentum, `k² = 0` has finitely many
solutions in the plus component (`q_T = 0`, `q⁻ ≠ 0`): away from `p⁺ = 0`,
`p⁺ k² = −2q⁻ p⁺² + 2q⁺q⁻ p⁺ − q⁺ p_T²` is a nonzero quadratic. -/
theorem finite_legMom_sq_eq_zero (q : LC) (hq : q.perp = 0) (hm : q.minus ≠ 0) (s b : ℝ)
    (hs : s ≠ 0) (pT : EuclideanSpace ℝ (Fin 2)) :
    {x : ℝ | LC.dot (legMom q (s * x + b, pT)) (legMom q (s * x + b, pT)) = 0}.Finite := by
  set A : ℝ := -2 * q.minus
  set B : ℝ := 2 * q.plus * q.minus
  set C0 : ℝ := -q.plus * ‖pT‖ ^ 2
  set P : Polynomial ℝ := Polynomial.C A * Polynomial.X ^ 2 + Polynomial.C B * Polynomial.X +
    Polynomial.C C0 with hP
  have hev : ∀ t, P.eval t = A * t ^ 2 + B * t + C0 := by
    intro t
    simp [hP]
  have hP0 : P ≠ 0 := by
    intro h0
    have e0 := hev 0
    have e1 := hev 1
    have e2 := hev (-1)
    rw [h0, Polynomial.eval_zero] at e0 e1 e2
    have : A = 0 := by linarith
    exact hm (by simp only [A] at this; linarith)
  have hZ : ({0} ∪ {t | P.IsRoot t} : Set ℝ).Finite :=
    (Set.finite_singleton 0).union (Polynomial.finite_setOfPred_isRoot hP0)
  have hinj : Function.Injective fun x : ℝ => s * x + b := by
    intro x y hxy
    have : s * x = s * y := by simpa using hxy
    exact mul_left_cancel₀ hs this
  refine (hZ.preimage hinj.injOn).subset fun x hx => ?_
  simp only [Set.mem_ofPred_eq] at hx
  simp only [Set.mem_preimage, Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq,
    Polynomial.IsRoot.def]
  by_cases hp : s * x + b = 0
  · exact Or.inl hp
  · right
    rw [hev]
    have key : (s * x + b) * LC.dot (legMom q (s * x + b, pT)) (legMom q (s * x + b, pT)) =
        A * (s * x + b) ^ 2 + B * (s * x + b) + C0 := by
      simp only [LC.dot, legMom, lcAdd, lcZsmul, LF.onShell, LF.onShellMinus, hq, smul_zero,
        add_zero, real_inner_self_eq_norm_sq, A, B, C0]
      field_simp
      push_cast
      ring
    rw [← key, hx, mul_zero]

/-- **[R.15a.3.p2j.h100]** With one loop, `k² ≠ 0` almost everywhere in the loop variables
(`q_T = 0`, `q⁻ ≠ 0`; [R.15a.3.p2j.h98], [R.15a.3.p2j.h99]). -/
theorem ae_legMom_sq_ne_zero {Γ : CutGraph nf} (R : MomentumRouting Γ) (q : LC)
    (hq : q.perp = 0) (hm : q.minus ≠ 0) (h : Fin Γ.g.nH) (j0 : Fin Γ.g.loops)
    (hj : ∀ j, j = j0) (hc : R.loopCoeff h j0 ≠ 0) :
    ∀ᵐ ℓ ∂(volume : Measure (LoopMomenta Γ)),
      LC.dot (legMom q (lfMom R q h ℓ)) (legMom q (lfMom R q h ℓ)) ≠ 0 := by
  set G : LF.Momentum → ℝ := fun z =>
    LC.dot (legMom q ((R.loopCoeff h j0 : ℝ) • z + (R.qCoeff h : ℝ) • (q.plus, q.perp)))
      (legMom q ((R.loopCoeff h j0 : ℝ) • z + (R.qCoeff h : ℝ) • (q.plus, q.perp))) with hG
  have hGm : Measurable G := (measurable_legMom_sq q).comp (by fun_prop)
  have hGae : ∀ᵐ z ∂(volume : Measure LF.Momentum), G z ≠ 0 := by
    refine ae_ne_zero_of_finite_slices G hGm fun y => ?_
    have hc' : ((R.loopCoeff h j0 : ℤ) : ℝ) ≠ 0 := by exact_mod_cast hc
    convert finite_legMom_sq_eq_zero q hq hm (R.loopCoeff h j0 : ℝ) ((R.qCoeff h : ℝ) * q.plus)
      hc' ((R.loopCoeff h j0 : ℝ) • y + (R.qCoeff h : ℝ) • q.perp) using 3
  rw [ae_iff] at hGae ⊢
  have e : {ℓ : LoopMomenta Γ | ¬ LC.dot (legMom q (lfMom R q h ℓ)) (legMom q (lfMom R q h ℓ)) ≠ 0}
      = (fun ℓ : LoopMomenta Γ => ℓ j0) ⁻¹' {z | ¬ G z ≠ 0} := by
    ext ℓ
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, hG, lfMom_eq R q h j0 hj ℓ]
  rw [e, volume_pi]
  exact Measure.pi_eval_preimage_null _ hGae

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

/-- **[R.15a.3.p2j.h101] The partner identity, left side, given integrability** ([R.15a.3.p2j.h94]
with [R.15a.3.p2j.h97], [R.15a.3.p2j.h100]): with `δ₁ = δ₂` at `ε` ([H2.w]), `q⁻ ≠ 0` and the
integrability of the `ctCurrent` value [GE.E29] at `η = 0`, the summed values of the left
`ctCurrent` labelling class and of its `ctQuark` partner cancel. -/
theorem partner_sum_left_of_integrable {th : QCDTheory} (D : DimReg) (ct : CounterTerms th.nf)
    (T : TargetSubgraph th.nf) (f : Fin th.nf) (i : StructFn) (x Q μ : ℝ) (ε : ℂ)
    (hw : ct (.ctCurrent f 1) ε = ct (.ctQuark f 1) ε)
    (hm : (disKin th ct T i x Q μ).q.minus ≠ 0)
    (hi : ∀ R' : MomentumRouting (ctCurrentLeft f),
      Integrable (fun ℓ' => termEvalDAt (Term.base (disKin th ct T i x Q μ) R') false 0 0 ℓ' 0 ε)
        (pinMeasure (pinPlus (Term.base (disKin th ct T i x Q μ) R')))) :
    ((labellings (ctCurrentLeft f)).card : ℂ) *
        evalD D (disExpr th ct T (ctCurrentLeft f) i x Q μ) ε +
      ((labellings (ctQuarkLeft f)).card : ℂ) *
        evalD D (disExpr th ct T (ctQuarkLeft f) i x Q μ) ε = 0 := by
  have hj := loop_eq_of_loops_one (Γ := ctCurrentLeft f) (by simp [FGraph.loops])
  set j0 : Fin (ctCurrentLeft f).g.loops := ⟨0, by simp [FGraph.loops]⟩
  have hc : ∀ R' : MomentumRouting (ctCurrentLeft f), R'.loopCoeff 2 j0 ≠ 0 := by
    intro R'
    have hnz := loopCoeff_ne_zero_of_pm R' j0 0 (loopCoeff_pm_ctCurrentLeft f R' j0)
    rcases loopCoeff_pm_ctCurrentLeft f R' j0 2 with e | e <;> rw [e]
    · exact hnz
    · exact neg_ne_zero.mpr hnz
  refine partner_sum_left_of D ct T f i x Q μ ε hw hi
    (fun R' => measurable_legMom_sq_lfMom R' _ 2 j0 (hj · j0)) (fun R' => ?_)
  rw [pinMeasure_of_none _ (pinPlus_dis _ rfl)]
  exact ae_legMom_sq_ne_zero R' _ rfl hm 2 j0 (hj · j0) (hc R')

/-- **[R.15a.3.p2j.h102] The partner identity, right side, given integrability** ([R.15a.3.p2j.h95]
with [R.15a.3.p2j.h97], [R.15a.3.p2j.h100]): with `δ₁ = δ₂` at `ε` ([H2.w]), `q⁻ ≠ 0` and the
integrability of the `ctCurrent` value [GE.E29] at `η = 0`, the summed values of the right
`ctCurrent` labelling class and of its `ctQuark` partner cancel. -/
theorem partner_sum_right_of_integrable {th : QCDTheory} (D : DimReg) (ct : CounterTerms th.nf)
    (T : TargetSubgraph th.nf) (f : Fin th.nf) (i : StructFn) (x Q μ : ℝ) (ε : ℂ)
    (hw : ct (.ctCurrent f 1) ε = ct (.ctQuark f 1) ε)
    (hm : (disKin th ct T i x Q μ).q.minus ≠ 0)
    (hi : ∀ R' : MomentumRouting (ctCurrentRight f),
      Integrable (fun ℓ' => termEvalDAt (Term.base (disKin th ct T i x Q μ) R') false 0 0 ℓ' 0 ε)
        (pinMeasure (pinPlus (Term.base (disKin th ct T i x Q μ) R')))) :
    ((labellings (ctCurrentRight f)).card : ℂ) *
        evalD D (disExpr th ct T (ctCurrentRight f) i x Q μ) ε +
      ((labellings (ctQuarkRight f)).card : ℂ) *
        evalD D (disExpr th ct T (ctQuarkRight f) i x Q μ) ε = 0 := by
  have hj := loop_eq_of_loops_one (Γ := ctCurrentRight f) (by simp [FGraph.loops])
  set j0 : Fin (ctCurrentRight f).g.loops := ⟨0, by simp [FGraph.loops]⟩
  have hc : ∀ R' : MomentumRouting (ctCurrentRight f), R'.loopCoeff 2 j0 ≠ 0 := by
    intro R'
    have hnz := loopCoeff_ne_zero_of_pm R' j0 0 (loopCoeff_pm_ctCurrentRight f R' j0)
    rcases loopCoeff_pm_ctCurrentRight f R' j0 2 with e | e <;> rw [e]
    · exact hnz
    · exact neg_ne_zero.mpr hnz
  refine partner_sum_right_of D ct T f i x Q μ ε hw hi
    (fun R' => measurable_legMom_sq_lfMom R' _ 2 j0 (hj · j0)) (fun R' => ?_)
  rw [pinMeasure_of_none _ (pinPlus_dis _ rfl)]
  exact ae_legMom_sq_ne_zero R' _ rfl hm 2 j0 (hj · j0) (hc R')

/-- **[R.15a.3.p2j.h103]** In the DIS frame [GE.3a], `q⁻ = Q²/(2x_N P⁺) ≠ 0` for `x > 0`,
`Q ≠ 0`. -/
theorem disKin_q_minus_ne_zero {th : QCDTheory} (ct : CounterTerms th.nf)
    (T : TargetSubgraph th.nf) (i : StructFn) {x Q : ℝ} (μ : ℝ) (hx : 0 < x) (hQ : Q ≠ 0) :
    (disKin th ct T i x Q μ).q.minus ≠ 0 := by
  have hxN : 0 < xNachtmann T.m x Q := by
    unfold xNachtmann
    positivity
  change Q ^ 2 / (2 * xNachtmann T.m x Q * T.Pplus) ≠ 0
  exact div_ne_zero (pow_ne_zero 2 hQ) (by have := T.Pplus_pos; positivity)

/-- **[R.15a.3.p2j.h104] The first two conjuncts of [R.15a.3.p2j] from the integrability of the
`ctCurrent` values** ([R.15a.3.p2j.h101], [R.15a.3.p2j.h102], [R.15a.3.p2j.h103]): given the
Ward identity near `ε = 0` ([H2.w]) and, for all large `Q` and `ε` near `0`, the integrability of
the `ctCurrent` values [GE.E29] at `η = 0` on both sides, the partners cancel on both sides. -/
theorem partner_sum_eventually_of_integrable {th : QCDTheory} (D : DimReg)
    (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf) (f : Fin th.nf) (i : StructFn)
    {x : ℝ} (μ : ℝ) (hx : 0 < x)
    (hw : ∀ᶠ ε in 𝓝[≠] (0 : ℂ), ct (.ctCurrent f 1) ε = ct (.ctQuark f 1) ε)
    (hI : ∀ᶠ Q in atTop, ∀ᶠ ε in 𝓝[≠] (0 : ℂ),
      (∀ R' : MomentumRouting (ctCurrentLeft f), Integrable
          (fun ℓ' => termEvalDAt (Term.base (disKin th ct T i x Q μ) R') false 0 0 ℓ' 0 ε)
          (pinMeasure (pinPlus (Term.base (disKin th ct T i x Q μ) R')))) ∧
      (∀ R' : MomentumRouting (ctCurrentRight f), Integrable
          (fun ℓ' => termEvalDAt (Term.base (disKin th ct T i x Q μ) R') false 0 0 ℓ' 0 ε)
          (pinMeasure (pinPlus (Term.base (disKin th ct T i x Q μ) R'))))) :
    ∀ᶠ Q in atTop, ∀ᶠ ε in 𝓝[≠] (0 : ℂ),
      ((labellings (ctCurrentLeft f)).card * evalD D (disExpr th ct T (ctCurrentLeft f) i x Q μ) ε +
        (labellings (ctQuarkLeft f)).card * evalD D (disExpr th ct T (ctQuarkLeft f) i x Q μ) ε
          = 0) ∧
      ((labellings (ctCurrentRight f)).card *
          evalD D (disExpr th ct T (ctCurrentRight f) i x Q μ) ε +
        (labellings (ctQuarkRight f)).card * evalD D (disExpr th ct T (ctQuarkRight f) i x Q μ) ε
          = 0) := by
  filter_upwards [hI, eventually_gt_atTop 0] with Q hQ hQ0
  filter_upwards [hQ, hw] with ε hε hwε
  have hm := disKin_q_minus_ne_zero ct T i μ hx hQ0.ne'
  exact ⟨partner_sum_left_of_integrable D ct T f i x Q μ ε hwε hm hε.1,
    partner_sum_right_of_integrable D ct T f i x Q μ ε hwε hm hε.2⟩

end CtGraphs

end DISFact
