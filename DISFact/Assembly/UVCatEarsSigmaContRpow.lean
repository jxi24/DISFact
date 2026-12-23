import DISFact.Assembly.UVCatEarsSplitR2Relabel

/-!
# [R.15a.3.E.h2y14] The `σ`-continuation interface with a Hölder domination `C σ^β` (B103 (C)/(D))

H3 gives the target amplitude only a Hölder exponent `α`, so at `ξ = 1` the `N1` shell average is
expected to satisfy `‖G(σ) − G(0)‖ ≤ C σ^β` with some `β ∈ (0, 1]`, not `C σ`. These are the
versions of h2y5, h2y10, h2y11, h2y11a, h2y12 with `C σ^β`, `Re ε < β`, and of h2y8c, h2y13ai with
`‖ε‖ < β`. The old lemmas are the case `β = 1`.
-/

namespace DISFact.CatEarsSigmaCont

open Complex Filter Topology

/-- **[R.15a.3.E.h2y14]** `‖w‖ ≤ C σ^β` gives `‖σ^{−1−ε} w‖ ≤ C σ^{β−1−Re ε}` for `σ > 0`. -/
theorem norm_cpow_mul_le_of_le_rpow {σ β C : ℝ} {ε w : ℂ} (hσ : 0 < σ) (hw : ‖w‖ ≤ C * σ ^ β) :
    ‖(σ : ℂ) ^ (-1 - ε) * w‖ ≤ C * σ ^ (β - 1 - ε.re) := by
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hσ]
  have h : σ ^ (β - 1 - ε.re) = σ ^ (-1 - ε).re * σ ^ β := by
    rw [← Real.rpow_add hσ]
    congr 1
    simp only [Complex.sub_re, Complex.neg_re, Complex.one_re]
    ring
  rw [h]
  calc _ ≤ σ ^ (-1 - ε).re * (C * σ ^ β) :=
        mul_le_mul_of_nonneg_left hw (Real.rpow_nonneg hσ.le _)
    _ = _ := by ring

/-- **[R.15a.3.E.h2y14a] [R.15a.3.E.h2y5] with a weaker exponent:** the domination
`‖G_i(σ) − G_i(0)‖ ≤ C σ^β` with `Re ε < β` suffices (bound `C σ^{β−1−Re ε}`; B103). -/
theorem tendsto_sigmaCont_rpow {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] (G : ι → ℝ → ℂ)
    (G₀ : ℝ → ℂ) {ε : ℂ} {β : ℝ} (hε : ε.re < β) (C : ℝ)
    (hmeas : ∀ᶠ i in l, MeasureTheory.AEStronglyMeasurable
      (fun σ : ℝ => (σ : ℂ) ^ (-1 - ε) * (G i σ - G i 0))
      (MeasureTheory.volume.restrict (Set.uIoc 0 1)))
    (hbd : ∀ᶠ i in l, ∀ σ ∈ Set.Ioc (0 : ℝ) 1, ‖G i σ - G i 0‖ ≤ C * σ ^ β)
    (hlim : ∀ σ ∈ Set.Ioc (0 : ℝ) 1, Tendsto (fun i => G i σ - G i 0) l (𝓝 (G₀ σ - G₀ 0)))
    (h0 : Tendsto (fun i => G i 0) l (𝓝 (G₀ 0))) :
    Tendsto (fun i => sigmaCont (G i) ε) l (𝓝 (sigmaCont G₀ ε)) := by
  unfold sigmaCont
  refine h0.sub (tendsto_const_nhds.mul ?_)
  have hre : -1 < β - 1 - ε.re := by linarith
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun σ => C * σ ^ (β - 1 - ε.re)) hmeas ?_
    ((intervalIntegral.intervalIntegrable_rpow' hre).const_mul C) ?_
  · filter_upwards [hbd] with i hi
    refine Filter.Eventually.of_forall fun σ hσ => ?_
    rw [Set.uIoc_of_le zero_le_one] at hσ
    exact norm_cpow_mul_le_of_le_rpow hσ.1 (hi σ hσ)
  · refine Filter.Eventually.of_forall fun σ hσ => ?_
    rw [Set.uIoc_of_le zero_le_one] at hσ
    exact tendsto_const_nhds.mul (hlim σ hσ)

/-- **[R.15a.3.E.h2y14b] [R.15a.3.E.h2y10] with a weaker exponent** (`C σ^β`, `Re ε < β`; the form
that H3's Hölder clause can give at `ξ = 1`, B103). -/
theorem uvBarInput_eq_sigmaCont_rpow {nf : ℕ} {Γ : CutGraph nf} (t : GE.Term Γ)
    (u : Fin Γ.g.loops) (ℓ : LoopMomenta Γ) {ε : ℂ} {β : ℝ} (hε : ε.re < β) (tt : ℝ) (Gbar : ℝ → ℂ)
    (C : ℝ)
    (hmeas : ∀ᶠ η in 𝓝[>] (0 : ℝ), MeasureTheory.AEStronglyMeasurable
      (fun σ : ℝ => (σ : ℂ) ^ (-1 - ε) *
        (GE.uvBarShell t u ℓ ε tt η σ - GE.uvBarShell t u ℓ ε tt η 0))
      (MeasureTheory.volume.restrict (Set.uIoc 0 1)))
    (hbd : ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ σ ∈ Set.Ioc (0 : ℝ) 1,
      ‖GE.uvBarShell t u ℓ ε tt η σ - GE.uvBarShell t u ℓ ε tt η 0‖ ≤ C * σ ^ β)
    (hlim : ∀ σ ∈ Set.Ioc (0 : ℝ) 1, Tendsto
      (fun η => GE.uvBarShell t u ℓ ε tt η σ - GE.uvBarShell t u ℓ ε tt η 0) (𝓝[>] (0 : ℝ))
      (𝓝 (Gbar σ - Gbar 0)))
    (h0 : Tendsto (fun η => GE.uvBarShell t u ℓ ε tt η 0) (𝓝[>] (0 : ℝ)) (𝓝 (Gbar 0))) :
    GE.uvBarInput t u ℓ ε tt = sigmaCont Gbar ε := by
  rw [uvBarInput_eq_limUnder_sigmaCont]
  exact (tendsto_sigmaCont_rpow (fun η σ => GE.uvBarShell t u ℓ ε tt η σ) Gbar hε C hmeas hbd hlim
    h0).limUnder_eq

/-- **[R.15a.3.E.h2y14c] [R.15a.3.E.h2y11a] with a weaker exponent.** -/
theorem intervalIntegrable_of_bound_rpow (G : ℝ → ℂ) {ε : ℂ} {β : ℝ} (hε : ε.re < β) (C : ℝ)
    (hmeas : MeasureTheory.AEStronglyMeasurable (fun σ : ℝ => (σ : ℂ) ^ (-1 - ε) * (G σ - G 0))
      (MeasureTheory.volume.restrict (Set.uIoc 0 1)))
    (hbd : ∀ σ ∈ Set.Ioc (0 : ℝ) 1, ‖G σ - G 0‖ ≤ C * σ ^ β) :
    IntervalIntegrable (fun σ : ℝ => (σ : ℂ) ^ (-1 - ε) * (G σ - G 0)) MeasureTheory.volume 0 1 := by
  have hre : -1 < β - 1 - ε.re := by linarith
  rw [intervalIntegrable_iff]
  refine MeasureTheory.Integrable.mono' (intervalIntegrable_iff.mp
    ((intervalIntegral.intervalIntegrable_rpow' hre).const_mul C)) hmeas ?_
  refine (MeasureTheory.ae_restrict_iff' measurableSet_uIoc).mpr
    (Filter.Eventually.of_forall fun σ hσ => ?_)
  rw [Set.uIoc_of_le zero_le_one] at hσ
  exact norm_cpow_mul_le_of_le_rpow hσ.1 (hbd σ hσ)

/-- **[R.15a.3.E.h2y14d] [R.15a.3.E.h2y11] with a weaker exponent** (`C σ^β`, `Re ε < β`). -/
theorem uvLogCoeff_uvBarInput_eq_sigmaCont_rpow {nf : ℕ} {Γ : CutGraph nf} (t : GE.Term Γ)
    (u : Fin Γ.g.loops) (ℓ : LoopMomenta Γ) {ε : ℂ} {β : ℝ} (hε : ε.re < β) (Gbar : ℝ → ℝ → ℂ)
    (G₀ A : ℝ → ℂ) (C : ℝ)
    (hη : ∀ᶠ tt in atTop, GE.uvBarInput t u ℓ ε tt = sigmaCont (Gbar tt) ε)
    (hmeas : ∀ᶠ tt in atTop, MeasureTheory.AEStronglyMeasurable
      (fun σ : ℝ => (σ : ℂ) ^ (-1 - ε) * (Gbar tt σ - Gbar tt 0))
      (MeasureTheory.volume.restrict (Set.uIoc 0 1)))
    (hbd : ∀ᶠ tt in atTop, ∀ σ ∈ Set.Ioc (0 : ℝ) 1, ‖Gbar tt σ - Gbar tt 0‖ ≤ C * σ ^ β)
    (hlim : ∀ σ ∈ Set.Ioc (0 : ℝ) 1,
      Tendsto (fun tt => Gbar tt σ - Gbar tt 0) atTop (𝓝 (G₀ σ - G₀ 0)))
    (h0 : Tendsto (fun tt => Gbar tt 0) atTop (𝓝 (G₀ 0)))
    (hint₀ : IntervalIntegrable (fun σ : ℝ => (σ : ℂ) ^ (-1 - ε) * (G₀ σ - G₀ 0))
      MeasureTheory.volume 0 1)
    (hmeas' : ∀ᶠ tt : ℝ in atTop, MeasureTheory.AEStronglyMeasurable
      (fun σ : ℝ => (σ : ℂ) ^ (-1 - ε) *
        ((tt : ℂ) * (Gbar tt σ - G₀ σ) - (tt : ℂ) * (Gbar tt 0 - G₀ 0)))
      (MeasureTheory.volume.restrict (Set.uIoc 0 1)))
    (hbd' : ∀ᶠ tt : ℝ in atTop, ∀ σ ∈ Set.Ioc (0 : ℝ) 1,
      ‖(tt : ℂ) * (Gbar tt σ - G₀ σ) - (tt : ℂ) * (Gbar tt 0 - G₀ 0)‖ ≤ C * σ ^ β)
    (hlim' : ∀ σ ∈ Set.Ioc (0 : ℝ) 1, Tendsto
      (fun tt : ℝ => (tt : ℂ) * (Gbar tt σ - G₀ σ) - (tt : ℂ) * (Gbar tt 0 - G₀ 0)) atTop
      (𝓝 (A σ - A 0)))
    (h0' : Tendsto (fun tt : ℝ => (tt : ℂ) * (Gbar tt 0 - G₀ 0)) atTop (𝓝 (A 0))) :
    uvLogCoeff (GE.uvBarInput t u ℓ ε) = sigmaCont A ε := by
  have hL1 : Tendsto (fun tt => sigmaCont (Gbar tt) ε) atTop (𝓝 (sigmaCont G₀ ε)) :=
    tendsto_sigmaCont_rpow Gbar G₀ hε C hmeas hbd hlim h0
  have hF : Tendsto (GE.uvBarInput t u ℓ ε) atTop (𝓝 (sigmaCont G₀ ε)) :=
    hL1.congr' (hη.mono fun _ h => h.symm)
  have hL : uvLead (GE.uvBarInput t u ℓ ε) = sigmaCont G₀ ε := hF.limUnder_eq
  have hL2 : Tendsto (fun tt : ℝ => sigmaCont (fun σ => (tt : ℂ) * (Gbar tt σ - G₀ σ)) ε) atTop
      (𝓝 (sigmaCont A ε)) :=
    tendsto_sigmaCont_rpow (fun (tt : ℝ) σ => (tt : ℂ) * (Gbar tt σ - G₀ σ)) A hε C hmeas' hbd' hlim' h0'
  unfold uvLogCoeff
  rw [hL]
  refine (hL2.congr' ?_).limUnder_eq
  filter_upwards [hη, hmeas, hbd] with tt h1 h2 h3
  rw [h1]
  exact (mul_sub_sigmaCont _ _ _ _ (intervalIntegrable_of_bound_rpow _ hε C h2 h3) hint₀).symm

/-- **[R.15a.3.E.h2y14e] [R.15a.3.E.h2y12] with a weaker exponent:** the `σ`-differences of `G₀`, `A`
and `tt² R_tt` are bounded by `C σ^β`, `Re ε < β` (N1c-tt interface at `ξ = 1`, B103). -/
theorem uvLogCoeff_uvBarInput_eq_sigmaCont_of_expansion_rpow {nf : ℕ} {Γ : CutGraph nf}
    (t : GE.Term Γ) (u : Fin Γ.g.loops) (ℓ : LoopMomenta Γ) {ε : ℂ} {β : ℝ} (hε : ε.re < β)
    (Gbar : ℝ → ℝ → ℂ) (G₀ A : ℝ → ℂ) (C : ℝ)
    (hη : ∀ᶠ tt in atTop, GE.uvBarInput t u ℓ ε tt = sigmaCont (Gbar tt) ε)
    (hmeas : ∀ᶠ tt in atTop, MeasureTheory.AEStronglyMeasurable
      (fun σ : ℝ => (σ : ℂ) ^ (-1 - ε) * (Gbar tt σ - Gbar tt 0))
      (MeasureTheory.volume.restrict (Set.uIoc 0 1)))
    (hmeas₀ : MeasureTheory.AEStronglyMeasurable
      (fun σ : ℝ => (σ : ℂ) ^ (-1 - ε) * (G₀ σ - G₀ 0))
      (MeasureTheory.volume.restrict (Set.uIoc 0 1)))
    (hG₀ : ∀ σ ∈ Set.Ioc (0 : ℝ) 1, ‖G₀ σ - G₀ 0‖ ≤ C * σ ^ β)
    (hA : ∀ σ ∈ Set.Ioc (0 : ℝ) 1, ‖A σ - A 0‖ ≤ C * σ ^ β)
    (hR : ∀ᶠ tt : ℝ in atTop, ∀ σ ∈ Set.Ioc (0 : ℝ) 1,
      ‖(Gbar tt σ - G₀ σ - A σ / tt) - (Gbar tt 0 - G₀ 0 - A 0 / tt)‖ ≤ C * σ ^ β / tt ^ 2)
    (hR0 : ∀ᶠ tt : ℝ in atTop, ‖Gbar tt 0 - G₀ 0 - A 0 / tt‖ ≤ C / tt ^ 2) :
    uvLogCoeff (GE.uvBarInput t u ℓ ε) = sigmaCont A ε := by
  have hC : 0 ≤ C := by
    have h := (norm_nonneg _).trans (hA 1 ⟨one_pos, le_rfl⟩)
    rw [Real.one_rpow] at h
    linarith
  have hge := eventually_ge_atTop (1 : ℝ)
  have hdiv2 : ∀ K x : ℝ, 0 ≤ K → 1 ≤ x → K / x ^ 2 ≤ K / x := fun K x hK hx =>
    div_le_div_of_nonneg_left hK (by linarith) (by nlinarith)
  have hdiv1 : ∀ K x : ℝ, 0 ≤ K → 1 ≤ x → K / x ≤ K := fun K x hK hx => div_le_self hK hx
  have hmulrem : ∀ (w : ℂ) (K x : ℝ), 1 ≤ x → ‖w‖ ≤ K / x ^ 2 → ‖(x : ℂ) * w‖ ≤ K / x :=
    fun w K x hx hw => by
      have hx0 : (0 : ℝ) < x := by linarith
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hx0.le]
      calc x * ‖w‖ ≤ x * (K / x ^ 2) := mul_le_mul_of_nonneg_left hw hx0.le
        _ = K / x := by field_simp
  refine uvLogCoeff_uvBarInput_eq_sigmaCont_rpow t u ℓ hε Gbar G₀ A (3 * C) hη hmeas ?_ ?_ ?_
    (intervalIntegrable_of_bound_rpow G₀ hε C hmeas₀ hG₀) ?_ ?_ ?_ ?_
  · filter_upwards [hR, hge] with tt h1 htt σ hσ
    have htt0 : (0 : ℝ) < tt := by linarith
    have hσ0 : 0 ≤ C * σ ^ β := mul_nonneg hC (Real.rpow_nonneg hσ.1.le _)
    have hdec : Gbar tt σ - Gbar tt 0 = (G₀ σ - G₀ 0) + (A σ - A 0) / (tt : ℂ) +
        ((Gbar tt σ - G₀ σ - A σ / tt) - (Gbar tt 0 - G₀ 0 - A 0 / tt)) := by ring
    rw [hdec]
    have hn := norm_add_le ((G₀ σ - G₀ 0) + (A σ - A 0) / (tt : ℂ))
      ((Gbar tt σ - G₀ σ - A σ / tt) - (Gbar tt 0 - G₀ 0 - A 0 / tt))
    have hn2 := norm_add_le (G₀ σ - G₀ 0) ((A σ - A 0) / (tt : ℂ))
    rw [norm_div_ofReal_of_pos _ htt0] at hn2
    have h2 := div_le_div_of_nonneg_right (hA σ hσ) htt0.le
    have h3 := hdiv1 _ tt hσ0 htt
    have h4 := hdiv2 _ tt hσ0 htt
    have h5 := hG₀ σ hσ
    have h6 := h1 σ hσ
    linarith
  · intro σ hσ
    have h1 : Tendsto (fun tt : ℝ => (A σ - A 0) / (tt : ℂ)) atTop (𝓝 0) :=
      tendsto_zero_of_norm_le_div ‖A σ - A 0‖ (by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with tt htt
        rw [norm_div_ofReal_of_pos _ htt])
    have h2 : Tendsto (fun tt : ℝ =>
        (Gbar tt σ - G₀ σ - A σ / tt) - (Gbar tt 0 - G₀ 0 - A 0 / tt)) atTop (𝓝 0) :=
      tendsto_zero_of_norm_le_div (C * σ ^ β) (by
        filter_upwards [hR, hge] with tt h htt
        exact (h σ hσ).trans (hdiv2 _ _ (mul_nonneg hC (Real.rpow_nonneg hσ.1.le _)) htt))
    have h3 := ((tendsto_const_nhds (x := G₀ σ - G₀ 0)).add h1).add h2
    rw [add_zero, add_zero] at h3
    refine h3.congr' (Eventually.of_forall fun tt => ?_)
    dsimp only
    ring
  · have h1 : Tendsto (fun tt : ℝ => A 0 / (tt : ℂ)) atTop (𝓝 0) :=
      tendsto_zero_of_norm_le_div ‖A 0‖ (by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with tt htt
        rw [norm_div_ofReal_of_pos _ htt])
    have h2 : Tendsto (fun tt : ℝ => Gbar tt 0 - G₀ 0 - A 0 / tt) atTop (𝓝 0) :=
      tendsto_zero_of_norm_le_div C (by
        filter_upwards [hR0, hge] with tt h htt
        exact h.trans (hdiv2 _ _ hC htt))
    have h3 := ((tendsto_const_nhds (x := G₀ 0)).add h1).add h2
    rw [add_zero, add_zero] at h3
    refine h3.congr' (Eventually.of_forall fun tt => ?_)
    dsimp only
    ring
  · filter_upwards [hmeas] with tt h
    refine ((h.const_mul (tt : ℂ)).sub (hmeas₀.const_mul (tt : ℂ))).congr
      (Eventually.of_forall fun σ => ?_)
    simp only [Pi.sub_apply]
    ring
  · filter_upwards [hR, hge] with tt h1 htt σ hσ
    have htt0 : (tt : ℂ) ≠ 0 := by
      have : (0 : ℝ) < tt := by linarith
      exact_mod_cast this.ne'
    rw [mul_sub_eq_add_mul_rem _ _ _ _ (A σ) (A 0) _ htt0]
    have hσ0 : 0 ≤ C * σ ^ β := mul_nonneg hC (Real.rpow_nonneg hσ.1.le _)
    have h2 := hmulrem _ _ tt htt (h1 σ hσ)
    have h3 := hdiv1 _ tt hσ0 htt
    have h4 := hA σ hσ
    have h5 := norm_add_le (A σ - A 0) ((tt : ℂ) *
      ((Gbar tt σ - G₀ σ - A σ / tt) - (Gbar tt 0 - G₀ 0 - A 0 / tt)))
    linarith
  · intro σ hσ
    have h2 : Tendsto (fun tt : ℝ => (tt : ℂ) *
        ((Gbar tt σ - G₀ σ - A σ / tt) - (Gbar tt 0 - G₀ 0 - A 0 / tt))) atTop (𝓝 0) :=
      tendsto_zero_of_norm_le_div (C * σ ^ β) (by
        filter_upwards [hR, hge] with tt h htt
        exact hmulrem _ _ tt htt (h σ hσ))
    have h3 := (tendsto_const_nhds (x := A σ - A 0)).add h2
    rw [add_zero] at h3
    refine h3.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with tt htt
    exact (mul_sub_eq_add_mul_rem _ _ _ _ (A σ) (A 0) _ (by exact_mod_cast htt.ne')).symm
  · have h2 : Tendsto (fun tt : ℝ => (tt : ℂ) * (Gbar tt 0 - G₀ 0 - A 0 / tt)) atTop (𝓝 0) :=
      tendsto_zero_of_norm_le_div C (by
        filter_upwards [hR0, hge] with tt h htt
        exact hmulrem _ _ tt htt h)
    have h3 := (tendsto_const_nhds (x := A 0)).add h2
    rw [add_zero] at h3
    refine h3.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with tt htt
    have htt0 : (tt : ℂ) ≠ 0 := by exact_mod_cast htt.ne'
    have h : (tt : ℂ) * (A 0 / tt) = A 0 := mul_div_cancel₀ _ htt0
    linear_combination -h

/-- **[R.15a.3.E.h2y14f] [R.15a.3.E.h2y8c] on a smaller disc:** the hypothesis `hA` is needed only for
`‖ε‖ < β`, for one `β ∈ (0, 1]` (for h2y14b/h2y14e, where `β` comes from H3's Hölder exponent). -/
theorem uvSubValueD_coupling_sub_poleFactor_of_poly_sep_lt {th : QCDTheory} {Γ : CutGraph th.nf}
    (t : GE.Term Γ) (u : Fin Γ.g.loops) (hμ : 0 < t.kin.μ) {n m : ℕ} {β : ℝ} (hβ : 0 < β) (hβ1 : β ≤ 1)
    (g : Fin (m + 1) → ℂ → ℂ)
    (hg : ∀ k, DifferentiableAt ℂ (g k) 0)
    (a : Fin (n + 1) → Fin (m + 1) → ({k // k ≠ u} → LF.Momentum) × ℝ → ℂ)
    (ha : ∀ j k, MeasureTheory.Integrable (a j k)
      ((GE.pinMeasure fun k : {k // k ≠ u} => GE.pinPlus t k.1).prod MeasureTheory.volume))
    (hA : ∀ᵐ z ∂((GE.pinMeasure fun k : {k // k ≠ u} => GE.pinPlus t k.1).prod
      MeasureTheory.volume), ∀ ε : ℂ, ‖ε‖ < β →
        uvLogCoeff (GE.uvBarInput t u (GE.withHard u z.1 z.2 0) ε) =
          sigmaCont (fun σ => ∑ j, (∑ k, g k ε * a j k z) * (σ : ℂ) ^ (j : ℕ)) ε) :
    Tendsto (fun ε => FR.couplingSqFactor t.kin.μ ε * uvSubValueD radialDimReg t u ε -
        CatEarsResidue.poleFactor ε / ε *
          ∫ z, uvLogCoeff (GE.uvBarInput t u (GE.withHard u z.1 z.2 0) 0)
            ∂((GE.pinMeasure fun k : {k // k ≠ u} => GE.pinPlus t k.1).prod MeasureTheory.volume))
      (𝓝[≠] 0) (𝓝 0) := by
  let e := (finProdFinEquiv (m := n + 1) (n := m + 1)).symm
  refine CatEarsResidue.uvSubValueD_coupling_sub_poleFactor t u hμ
    (fun i ε => sepFactor ((e i).1 : ℕ) ε * g (e i).2 ε) (fun i => a (e i).1 (e i).2)
    (fun i => (differentiableAt_sepFactor _).mul (hg _))
    (fun i => ha _ _) hβ ?_
  filter_upwards [hA] with z hz ε hε
  rw [hz ε hε,
    sigmaCont_poly_eq_sum_sepFactor (fun j => ∑ k, g k ε * a j k z)
      ((Complex.re_le_norm ε).trans_lt (hε.trans_le hβ1))]
  rw [← e.symm.sum_comp, Fintype.sum_prod_type]
  simp only [Equiv.apply_symm_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  ring

/-- **[R.15a.3.E.h2y14g] [R.15a.3.E.h2y13ai] on a smaller disc** (`‖ε‖ < β`, `β ∈ (0, 1]`). -/
theorem uvSubValueD_coupling_sub_poleFactor_of_split_lt {th : QCDTheory} {Γ : CutGraph th.nf}
    (t : GE.Term Γ) (u : Fin Γ.g.loops) (hμ : 0 < t.kin.μ) {n m : ℕ}
    {β : ℝ} (hβ : 0 < β) (hβ1 : β ≤ 1) (J : Fin (m + 1) → Bool × ℕ)
    (a : Fin (n + 1) → Fin (m + 1) → ({k // k ≠ u} → LF.Momentum) × ℝ → ℂ)
    (ha : ∀ j k, MeasureTheory.Integrable (a j k)
      ((GE.pinMeasure fun k : {k // k ≠ u} => GE.pinPlus t k.1).prod MeasureTheory.volume))
    (hA : ∀ᵐ z ∂((GE.pinMeasure fun k : {k // k ≠ u} => GE.pinPlus t k.1).prod
      MeasureTheory.volume), ∀ ε : ℂ, ‖ε‖ < β →
        uvLogCoeff (GE.uvBarInput t u (GE.withHard u z.1 z.2 0) ε) =
          sigmaCont (fun σ => ∑ j, (∑ k, GE.splitCoeff t (J k) ε * a j k z) *
            (σ : ℂ) ^ (j : ℕ)) ε) :
    Tendsto (fun ε => FR.couplingSqFactor t.kin.μ ε * uvSubValueD radialDimReg t u ε -
        CatEarsResidue.poleFactor ε / ε *
          ∫ z, uvLogCoeff (GE.uvBarInput t u (GE.withHard u z.1 z.2 0) 0)
            ∂((GE.pinMeasure fun k : {k // k ≠ u} => GE.pinPlus t k.1).prod MeasureTheory.volume))
      (𝓝[≠] 0) (𝓝 0) := by
  refine uvSubValueD_coupling_sub_poleFactor_of_poly_sep_lt t u hμ hβ hβ1 (fun k => GE.splitCoeff t (J k))
    (fun k => ?_) a ha hA
  have h : GE.splitCoeffR2 t ((J k).1, false, (J k).2) = GE.splitCoeff t (J k) := by
    funext ε; simp [GE.splitCoeffR2]
  exact h ▸ GE.differentiableAt_splitCoeffR2_false t (J k).1 (J k).2

end DISFact.CatEarsSigmaCont
