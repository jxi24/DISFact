import DISFact.Assembly.UVCancelCatEarsResidue

/-!
# [R.15a.3.E.h2y] The `σ`-continuation of the split angle average (B67, "E.h2 S5/S6 at N1")

[GE.E30a] `uvBarInput` continues the uniform `S^{d−3}` average of the shell average `G(σ)`
[GE.E30c] to `Re ε < 1` as `𝒞_ε[G] = G 0 − ε ∫₀¹ σ^{−1−ε} (G σ − G 0) dσ`. This file proves the
abstract rungs of the N1 ladder (B67):
* [R.15a.3.E.h2y1] `𝒞_ε` of a polynomial `Σ_{k≤n} g_k σ^k` is `g₀ − ε Σ_{k<n} g_{k+1}/(k+1−ε)` (N1a);
* [R.15a.3.E.h2y4] the resulting `ε`-dependence has the separable form of [R.15a.3.p3.h5c] (N1d);
* [R.15a.3.E.h2y5]–[R.15a.3.E.h2y7] limits (`η → 0⁺`, `uvLead`, `uvLogCoeff`) pass through `𝒞_ε`
  under a domination `‖G(σ) − G(0)‖ ≤ Cσ` (N1b);
* [R.15a.3.E.h2y8] S5 at N1 reduced to N1c (polynomial `σ`-dependence of the log coefficient) and N1e.
* [R.15a.3.E.h2y8b], [R.15a.3.E.h2y8c] the same with `ε`-dependent coefficients (`d`-dim numerators);
* [R.15a.3.E.h2y11] `uvLogCoeff ∘ lim_η ∘ 𝒞_ε` assembled from h2y10 (per `tt`) and h2y5 (in `tt`).
* [R.15a.3.E.h2y12] the same from an expansion `Ḡ_tt = G₀ + A/tt + O(σ/tt²)` (N1c-tt interface).
-/

namespace DISFact

open Complex Filter Topology

namespace CatEarsSigmaCont

/-- **[R.15a.3.E.h2y0] `σ`-continuation** `𝒞_ε[G] = G 0 − ε ∫₀¹ σ^{−1−ε} (G σ − G 0) dσ` of the
`S^{d−3}` average used by [GE.E30a] (the bracket under its `η`-limit, with `G` the shell average). -/
noncomputable def sigmaCont (G : ℝ → ℂ) (ε : ℂ) : ℂ :=
  G 0 - ε * ∫ σ in (0 : ℝ)..1, (σ : ℂ) ^ (-1 - ε) * (G σ - G 0)

/-- **[R.15a.3.E.h2y0a]** On `σ ≠ 0`, `σ^{−1−ε} σ^{k+1} = σ^{k−ε}`. -/
theorem cpow_mul_pow_succ {σ : ℝ} (hσ : σ ≠ 0) (ε : ℂ) (k : ℕ) :
    (σ : ℂ) ^ (-1 - ε) * (σ : ℂ) ^ (k + 1) = (σ : ℂ) ^ ((k : ℂ) - ε) := by
  have h0 : (σ : ℂ) ≠ 0 := by exact_mod_cast hσ
  rw [← Complex.cpow_natCast, ← Complex.cpow_add _ _ h0]
  congr 1
  push_cast
  ring

/-- **[R.15a.3.E.h2y0b]** `σ ↦ σ^{−1−ε} σ^{k+1}` is integrable on `[0, 1]` for `Re ε < 1`. -/
theorem intervalIntegrable_monomial {ε : ℂ} (hε : ε.re < 1) (k : ℕ) :
    IntervalIntegrable (fun σ : ℝ => (σ : ℂ) ^ (-1 - ε) * (σ : ℂ) ^ (k + 1))
      MeasureTheory.volume 0 1 := by
  have hre : -1 < ((k : ℂ) - ε).re := by
    simp only [Complex.sub_re, Complex.natCast_re]
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    linarith
  refine IntervalIntegrable.congr ?_ (intervalIntegral.intervalIntegrable_cpow' (a := 0) (b := 1) hre)
  intro σ hσ
  have hpos : 0 < σ := by
    rw [Set.uIoc_of_le zero_le_one] at hσ
    exact hσ.1
  exact (cpow_mul_pow_succ hpos.ne' ε k).symm

/-- **[R.15a.3.E.h2y0c]** `∫₀¹ σ^{−1−ε} σ^{k+1} dσ = 1/(k+1−ε)` for `Re ε < 1`. -/
theorem integral_monomial {ε : ℂ} (hε : ε.re < 1) (k : ℕ) :
    ∫ σ in (0 : ℝ)..1, (σ : ℂ) ^ (-1 - ε) * (σ : ℂ) ^ (k + 1) = 1 / ((k : ℂ) + 1 - ε) := by
  have hre : -1 < ((k : ℂ) - ε).re := by
    simp only [Complex.sub_re, Complex.natCast_re]
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    linarith
  have hne : (k : ℂ) - ε + 1 ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp only [Complex.add_re, Complex.one_re, Complex.zero_re] at this
    linarith
  have hcongr : ∫ σ in (0 : ℝ)..1, (σ : ℂ) ^ (-1 - ε) * (σ : ℂ) ^ (k + 1) =
      ∫ σ in (0 : ℝ)..1, (σ : ℂ) ^ ((k : ℂ) - ε) := by
    refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun σ hσ => ?_)
    have hpos : 0 < σ := by
      rw [Set.uIoc_of_le zero_le_one] at hσ
      exact hσ.1
    exact cpow_mul_pow_succ hpos.ne' ε k
  rw [hcongr, integral_cpow (Or.inl hre)]
  push_cast
  rw [Complex.one_cpow, Complex.zero_cpow hne]
  have : (k : ℂ) - ε + 1 = (k : ℂ) + 1 - ε := by ring
  rw [this]
  ring

/-- **[R.15a.3.E.h2y1] `𝒞_ε` of a polynomial in `σ`** (N1a): for `Re ε < 1`,
`𝒞_ε[Σ_{k≤n} g_k σ^k] = g₀ − ε Σ_{k<n} g_{k+1}/(k+1−ε)`. -/
theorem sigmaCont_poly (g : ℕ → ℂ) (n : ℕ) {ε : ℂ} (hε : ε.re < 1) :
    sigmaCont (fun σ => ∑ k ∈ Finset.range (n + 1), g k * (σ : ℂ) ^ k) ε =
      g 0 - ε * ∑ k ∈ Finset.range n, g (k + 1) / ((k : ℂ) + 1 - ε) := by
  have hsplit : ∀ σ : ℝ, ∑ k ∈ Finset.range (n + 1), g k * (σ : ℂ) ^ k =
      (∑ k ∈ Finset.range n, g (k + 1) * (σ : ℂ) ^ (k + 1)) + g 0 := by
    intro σ
    rw [Finset.sum_range_succ']
    simp
  have h0 : ∑ k ∈ Finset.range (n + 1), g k * ((0 : ℝ) : ℂ) ^ k = g 0 := by
    rw [hsplit]
    simp
  unfold sigmaCont
  simp only [h0]
  congr 2
  have hint : ∀ σ : ℝ, (σ : ℂ) ^ (-1 - ε) *
      (∑ k ∈ Finset.range (n + 1), g k * (σ : ℂ) ^ k - g 0) =
      ∑ k ∈ Finset.range n, g (k + 1) * ((σ : ℂ) ^ (-1 - ε) * (σ : ℂ) ^ (k + 1)) := by
    intro σ
    rw [hsplit, add_sub_cancel_right, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  simp only [hint]
  rw [intervalIntegral.integral_finsetSum
    (fun k _ => (intervalIntegrable_monomial hε k).const_mul (g (k + 1)))]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [intervalIntegral.integral_const_mul, integral_monomial hε k]
  ring

/-- **[R.15a.3.E.h2y2] Separable `ε`-factors of N1a:** `f 0 = 1`, `f (k+1) = −ε/(k+1−ε)`. -/
noncomputable def sepFactor (k : ℕ) (ε : ℂ) : ℂ :=
  if k = 0 then 1 else -ε / ((k : ℂ) - ε)

/-- **[R.15a.3.E.h2y2a]** `f (k+1) = −ε/(k+1−ε)` ([R.15a.3.E.h2y2]). -/
theorem sepFactor_succ (k : ℕ) (ε : ℂ) : sepFactor (k + 1) ε = -ε / ((k : ℂ) + 1 - ε) := by
  simp only [sepFactor, Nat.add_one_ne_zero, if_false]
  push_cast
  ring

/-- **[R.15a.3.E.h2y3]** Each [R.15a.3.E.h2y2] factor is complex differentiable at `0`. -/
theorem differentiableAt_sepFactor (k : ℕ) : DifferentiableAt ℂ (sepFactor k) 0 := by
  rcases k with _ | k
  · have h : sepFactor 0 = fun _ => (1 : ℂ) := funext fun ε => if_pos rfl
    rw [h]
    exact differentiableAt_const _
  · have h : sepFactor (k + 1) = fun ε => -ε / ((k : ℂ) + 1 - ε) :=
      funext fun ε => sepFactor_succ k ε
    have hne : (k : ℂ) + 1 - 0 ≠ 0 := by
      rw [sub_zero]
      exact_mod_cast Nat.succ_ne_zero k
    rw [h]
    have h1 : DifferentiableAt ℂ (fun ε : ℂ => -ε) 0 := (hasDerivAt_id' (0 : ℂ)).neg.differentiableAt
    have h2 : DifferentiableAt ℂ (fun ε : ℂ => (k : ℂ) + 1 - ε) 0 :=
      ((hasDerivAt_id' (0 : ℂ)).const_sub ((k : ℂ) + 1)).differentiableAt
    exact h1.div h2 hne

/-- **[R.15a.3.E.h2y4] N1d: separable form of `𝒞_ε` of a polynomial** ([R.15a.3.p3.h5c]'s `hA`
shape): for `Re ε < 1`, `𝒞_ε[Σ_{k≤n} c_k σ^k] = Σ_{j ≤ n} f_j(ε) c_j` with `f` = [R.15a.3.E.h2y2]. -/
theorem sigmaCont_poly_eq_sum_sepFactor {n : ℕ} (c : Fin (n + 1) → ℂ) {ε : ℂ} (hε : ε.re < 1) :
    sigmaCont (fun σ => ∑ j, c j * (σ : ℂ) ^ (j : ℕ)) ε = ∑ j : Fin (n + 1), sepFactor (j : ℕ) ε * c j := by
  set g : ℕ → ℂ := fun k => if hk : k < n + 1 then c ⟨k, hk⟩ else 0 with hg
  have h := sigmaCont_poly g n hε
  have hl : (fun σ : ℝ => ∑ j : Fin (n + 1), c j * (σ : ℂ) ^ (j : ℕ)) =
      fun σ : ℝ => ∑ k ∈ Finset.range (n + 1), g k * (σ : ℂ) ^ k := by
    funext σ
    rw [Finset.sum_range (fun k => g k * ((σ : ℝ) : ℂ) ^ k)]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [hg]
    simp only [x.isLt, dite_true]
  have e0 : g 0 = sepFactor 0 ε * c 0 := by
    rw [hg]
    simp only [Nat.zero_lt_succ, dite_true, sepFactor, ite_true, one_mul]
    rfl
  have e1 : ε * ∑ k ∈ Finset.range n, g (k + 1) / ((k : ℂ) + 1 - ε) =
      -∑ i : Fin n, sepFactor ((i.succ : Fin (n + 1)) : ℕ) ε * c i.succ := by
    rw [Finset.sum_range (fun k => g (k + 1) / ((k : ℂ) + 1 - ε)), Finset.mul_sum,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hk : (i : ℕ) + 1 < n + 1 := by omega
    have hgi : g ((i : ℕ) + 1) = c i.succ := by
      rw [hg]
      simp only [hk, dite_true]
      rfl
    rw [hgi, Fin.val_succ, sepFactor_succ]
    ring
  rw [hl, h, Fin.sum_univ_succ, e0, e1]
  simp only [Fin.val_zero]
  ring

/-- **[R.15a.3.E.h2y5] N1b, limits through `𝒞_ε`:** if `G_i(σ) − G_i(0) → G₀(σ) − G₀(0)` on `(0, 1]`,
`G_i(0) → G₀(0)`, and `‖G_i(σ) − G_i(0)‖ ≤ C σ` eventually, then `𝒞_ε[G_i] → 𝒞_ε[G₀]` (`Re ε < 1`;
dominated convergence with the bound `C σ^{−Re ε}`). Used for `η → 0⁺` and for the large-`tt` limits. -/
theorem tendsto_sigmaCont {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] (G : ι → ℝ → ℂ)
    (G₀ : ℝ → ℂ) {ε : ℂ} (hε : ε.re < 1) (C : ℝ)
    (hmeas : ∀ᶠ i in l, MeasureTheory.AEStronglyMeasurable
      (fun σ : ℝ => (σ : ℂ) ^ (-1 - ε) * (G i σ - G i 0))
      (MeasureTheory.volume.restrict (Set.uIoc 0 1)))
    (hbd : ∀ᶠ i in l, ∀ σ ∈ Set.Ioc (0 : ℝ) 1, ‖G i σ - G i 0‖ ≤ C * σ)
    (hlim : ∀ σ ∈ Set.Ioc (0 : ℝ) 1, Tendsto (fun i => G i σ - G i 0) l (𝓝 (G₀ σ - G₀ 0)))
    (h0 : Tendsto (fun i => G i 0) l (𝓝 (G₀ 0))) :
    Tendsto (fun i => sigmaCont (G i) ε) l (𝓝 (sigmaCont G₀ ε)) := by
  unfold sigmaCont
  refine h0.sub (tendsto_const_nhds.mul ?_)
  have hre : -1 < -ε.re := by linarith
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun σ => C * σ ^ (-ε.re)) hmeas ?_
    ((intervalIntegral.intervalIntegrable_rpow' hre).const_mul C) ?_
  · filter_upwards [hbd] with i hi
    refine Filter.Eventually.of_forall fun σ hσ => ?_
    rw [Set.uIoc_of_le zero_le_one] at hσ
    have hpos : 0 < σ := hσ.1
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hpos]
    have hpow : σ ^ (-1 - ε).re = σ ^ (-ε.re) / σ := by
      rw [← Real.rpow_sub_one hpos.ne']
      congr 1
      simp only [Complex.sub_re, Complex.neg_re, Complex.one_re]
      ring
    rw [hpow]
    calc σ ^ (-ε.re) / σ * ‖G i σ - G i 0‖ ≤ σ ^ (-ε.re) / σ * (C * σ) :=
          mul_le_mul_of_nonneg_left (hi σ hσ) (div_nonneg (Real.rpow_nonneg hpos.le _) hpos.le)
      _ = C * σ ^ (-ε.re) := by field_simp
  · refine Filter.Eventually.of_forall fun σ hσ => ?_
    rw [Set.uIoc_of_le zero_le_one] at hσ
    exact tendsto_const_nhds.mul (hlim σ hσ)

/-- **[R.15a.3.E.h2y6] Linearity of `𝒞_ε`:** `a (𝒞_ε[G] − 𝒞_ε[G']) = 𝒞_ε[a (G − G')]` when both
integrands are interval integrable on `[0, 1]`. -/
theorem mul_sub_sigmaCont (G G' : ℝ → ℂ) (a ε : ℂ)
    (hG : IntervalIntegrable (fun σ : ℝ => (σ : ℂ) ^ (-1 - ε) * (G σ - G 0)) MeasureTheory.volume 0 1)
    (hG' : IntervalIntegrable (fun σ : ℝ => (σ : ℂ) ^ (-1 - ε) * (G' σ - G' 0))
      MeasureTheory.volume 0 1) :
    a * (sigmaCont G ε - sigmaCont G' ε) = sigmaCont (fun σ => a * (G σ - G' σ)) ε := by
  unfold sigmaCont
  have hfun : (fun σ : ℝ => (σ : ℂ) ^ (-1 - ε) * (a * (G σ - G' σ) - a * (G 0 - G' 0))) =
      fun σ : ℝ => a * ((σ : ℂ) ^ (-1 - ε) * (G σ - G 0) - (σ : ℂ) ^ (-1 - ε) * (G' σ - G' 0)) := by
    funext σ
    ring
  rw [hfun, intervalIntegral.integral_const_mul, intervalIntegral.integral_sub hG hG']
  ring

/-- **[R.15a.3.E.h2y7] N1b, `uvLogCoeff` through `𝒞_ε`:** if `𝒞_ε[G_tt] → 𝒞_ε[G₀]` and
`𝒞_ε[tt (G_tt − G₀)] → 𝒞_ε[A]` as `tt → ∞` (both from [R.15a.3.E.h2y5]), with integrable
integrands, then `uvLogCoeff (tt ↦ 𝒞_ε[G_tt]) = 𝒞_ε[A]` (and `uvLead = 𝒞_ε[G₀]`). -/
theorem uvLogCoeff_sigmaCont (G : ℝ → ℝ → ℂ) (G₀ A : ℝ → ℂ) (ε : ℂ)
    (hint : ∀ tt, IntervalIntegrable (fun σ : ℝ => (σ : ℂ) ^ (-1 - ε) * (G tt σ - G tt 0))
      MeasureTheory.volume 0 1)
    (hint₀ : IntervalIntegrable (fun σ : ℝ => (σ : ℂ) ^ (-1 - ε) * (G₀ σ - G₀ 0))
      MeasureTheory.volume 0 1)
    (hlead : Tendsto (fun tt => sigmaCont (G tt) ε) atTop (𝓝 (sigmaCont G₀ ε)))
    (hlog : Tendsto (fun tt : ℝ => sigmaCont (fun σ => (tt : ℂ) * (G tt σ - G₀ σ)) ε) atTop
      (𝓝 (sigmaCont A ε))) :
    uvLead (fun tt => sigmaCont (G tt) ε) = sigmaCont G₀ ε ∧
      uvLogCoeff (fun tt => sigmaCont (G tt) ε) = sigmaCont A ε := by
  have hL : uvLead (fun tt => sigmaCont (G tt) ε) = sigmaCont G₀ ε := hlead.limUnder_eq
  refine ⟨hL, ?_⟩
  unfold uvLogCoeff
  rw [hL]
  have hfun : (fun tt : ℝ => (tt : ℂ) * (sigmaCont (G tt) ε - sigmaCont G₀ ε)) =
      fun tt : ℝ => sigmaCont (fun σ => (tt : ℂ) * (G tt σ - G₀ σ)) ε :=
    funext fun tt => mul_sub_sigmaCont _ _ _ _ (hint tt) hint₀
  rw [hfun]
  exact hlog.limUnder_eq

/-- **[R.15a.3.E.h2y9]** [GE.E30a] is the `η → 0⁺` limit of `𝒞_ε` of the shell average [GE.E30c]. -/
theorem uvBarInput_eq_limUnder_sigmaCont {nf : ℕ} {Γ : CutGraph nf} (t : GE.Term Γ)
    (u : Fin Γ.g.loops) (ℓ : LoopMomenta Γ) (ε : ℂ) (tt : ℝ) :
    GE.uvBarInput t u ℓ ε tt =
      limUnder (𝓝[>] (0 : ℝ)) fun η => sigmaCont (fun σ => GE.uvBarShell t u ℓ ε tt η σ) ε := rfl

/-- **[R.15a.3.E.h2y10] N1b for `η → 0⁺`:** under the hypotheses of [R.15a.3.E.h2y5] for the shell
averages `G_η(σ)` and a limit `Ḡ(σ)`, [GE.E30a] is `𝒞_ε[Ḡ]`. -/
theorem uvBarInput_eq_sigmaCont {nf : ℕ} {Γ : CutGraph nf} (t : GE.Term Γ)
    (u : Fin Γ.g.loops) (ℓ : LoopMomenta Γ) {ε : ℂ} (hε : ε.re < 1) (tt : ℝ) (Gbar : ℝ → ℂ)
    (C : ℝ)
    (hmeas : ∀ᶠ η in 𝓝[>] (0 : ℝ), MeasureTheory.AEStronglyMeasurable
      (fun σ : ℝ => (σ : ℂ) ^ (-1 - ε) *
        (GE.uvBarShell t u ℓ ε tt η σ - GE.uvBarShell t u ℓ ε tt η 0))
      (MeasureTheory.volume.restrict (Set.uIoc 0 1)))
    (hbd : ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ σ ∈ Set.Ioc (0 : ℝ) 1,
      ‖GE.uvBarShell t u ℓ ε tt η σ - GE.uvBarShell t u ℓ ε tt η 0‖ ≤ C * σ)
    (hlim : ∀ σ ∈ Set.Ioc (0 : ℝ) 1, Tendsto
      (fun η => GE.uvBarShell t u ℓ ε tt η σ - GE.uvBarShell t u ℓ ε tt η 0) (𝓝[>] (0 : ℝ))
      (𝓝 (Gbar σ - Gbar 0)))
    (h0 : Tendsto (fun η => GE.uvBarShell t u ℓ ε tt η 0) (𝓝[>] (0 : ℝ)) (𝓝 (Gbar 0))) :
    GE.uvBarInput t u ℓ ε tt = sigmaCont Gbar ε := by
  rw [uvBarInput_eq_limUnder_sigmaCont]
  exact (tendsto_sigmaCont (fun η σ => GE.uvBarShell t u ℓ ε tt η σ) Gbar hε C hmeas hbd hlim
    h0).limUnder_eq

/-- **[R.15a.3.E.h2y8] S5 interface at N1** ([R.15a.3.E.h2k1] with N1d): if, for almost every outer
point `z`, the UV coefficient of the [GE.E30a] input is `𝒞_ε` of a polynomial `Σ_{j≤n} a_j(z) σ^j`
(N1b + N1c) for `‖ε‖ < 1`, with each `a_j` integrable (N1e), then `μ^{2ε}` times the dim-reg value
of the UV entry is `P̃(ε)/ε · ∫A₀ + o(1)`. -/
theorem uvSubValueD_coupling_sub_poleFactor_of_poly {th : QCDTheory} {Γ : CutGraph th.nf}
    (t : GE.Term Γ) (u : Fin Γ.g.loops) (hμ : 0 < t.kin.μ) {n : ℕ}
    (a : Fin (n + 1) → ({k // k ≠ u} → LF.Momentum) × ℝ → ℂ)
    (ha : ∀ j, MeasureTheory.Integrable (a j)
      ((GE.pinMeasure fun k : {k // k ≠ u} => GE.pinPlus t k.1).prod MeasureTheory.volume))
    (hA : ∀ᵐ z ∂((GE.pinMeasure fun k : {k // k ≠ u} => GE.pinPlus t k.1).prod
      MeasureTheory.volume), ∀ ε : ℂ, ‖ε‖ < 1 →
        uvLogCoeff (GE.uvBarInput t u (GE.withHard u z.1 z.2 0) ε) =
          sigmaCont (fun σ => ∑ j, a j z * (σ : ℂ) ^ (j : ℕ)) ε) :
    Tendsto (fun ε => FR.couplingSqFactor t.kin.μ ε * uvSubValueD radialDimReg t u ε -
        CatEarsResidue.poleFactor ε / ε *
          ∫ z, uvLogCoeff (GE.uvBarInput t u (GE.withHard u z.1 z.2 0) 0)
            ∂((GE.pinMeasure fun k : {k // k ≠ u} => GE.pinPlus t k.1).prod MeasureTheory.volume))
      (𝓝[≠] 0) (𝓝 0) := by
  refine CatEarsResidue.uvSubValueD_coupling_sub_poleFactor t u hμ
    (fun j : Fin (n + 1) => sepFactor (j : ℕ)) a (fun j => differentiableAt_sepFactor _) ha
    one_pos ?_
  filter_upwards [hA] with z hz ε hε
  rw [hz ε hε]
  exact sigmaCont_poly_eq_sum_sepFactor (fun j => a j z) ((Complex.re_le_norm ε).trans_lt hε)

/-- **[R.15a.3.E.h2y11a]** Integrability of the `𝒞_ε` integrand from the domination
`‖G σ − G 0‖ ≤ C σ` on `(0, 1]` (`Re ε < 1`; bound `C σ^{−Re ε}`). -/
theorem intervalIntegrable_of_bound (G : ℝ → ℂ) {ε : ℂ} (hε : ε.re < 1) (C : ℝ)
    (hmeas : MeasureTheory.AEStronglyMeasurable (fun σ : ℝ => (σ : ℂ) ^ (-1 - ε) * (G σ - G 0))
      (MeasureTheory.volume.restrict (Set.uIoc 0 1)))
    (hbd : ∀ σ ∈ Set.Ioc (0 : ℝ) 1, ‖G σ - G 0‖ ≤ C * σ) :
    IntervalIntegrable (fun σ : ℝ => (σ : ℂ) ^ (-1 - ε) * (G σ - G 0)) MeasureTheory.volume 0 1 := by
  have hre : -1 < -ε.re := by linarith
  rw [intervalIntegrable_iff]
  have hg : MeasureTheory.IntegrableOn (fun σ : ℝ => C * σ ^ (-ε.re)) (Set.uIoc 0 1) :=
    (intervalIntegrable_iff.mp ((intervalIntegral.intervalIntegrable_rpow' hre).const_mul C))
  refine MeasureTheory.Integrable.mono' hg hmeas ?_
  refine (MeasureTheory.ae_restrict_iff' measurableSet_uIoc).mpr
    (Filter.Eventually.of_forall fun σ hσ => ?_)
  rw [Set.uIoc_of_le zero_le_one] at hσ
  have hpos : 0 < σ := hσ.1
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hpos]
  have hpow : σ ^ (-1 - ε).re = σ ^ (-ε.re) / σ := by
    rw [← Real.rpow_sub_one hpos.ne']
    congr 1
    simp only [Complex.sub_re, Complex.neg_re, Complex.one_re]
    ring
  rw [hpow]
  calc σ ^ (-ε.re) / σ * ‖G σ - G 0‖ ≤ σ ^ (-ε.re) / σ * (C * σ) :=
        mul_le_mul_of_nonneg_left (hbd σ hσ) (div_nonneg (Real.rpow_nonneg hpos.le _) hpos.le)
    _ = C * σ ^ (-ε.re) := by field_simp

/-- **[R.15a.3.E.h2y11] N1b assembled (`uvLogCoeff ∘ lim_η ∘ 𝒞_ε`):** if, for large `tt`, [GE.E30a]
is `𝒞_ε[Ḡ_tt]` (from [R.15a.3.E.h2y10] per `tt`), `Ḡ_tt → G₀` and `tt (Ḡ_tt − G₀) → A` with the
dominations of [R.15a.3.E.h2y5] (uniform in `σ`, eventually in `tt`), then
`uvLogCoeff ([GE.E30a]) = 𝒞_ε[A]`. -/
theorem uvLogCoeff_uvBarInput_eq_sigmaCont {nf : ℕ} {Γ : CutGraph nf} (t : GE.Term Γ)
    (u : Fin Γ.g.loops) (ℓ : LoopMomenta Γ) {ε : ℂ} (hε : ε.re < 1) (Gbar : ℝ → ℝ → ℂ)
    (G₀ A : ℝ → ℂ) (C : ℝ)
    (hη : ∀ᶠ tt in atTop, GE.uvBarInput t u ℓ ε tt = sigmaCont (Gbar tt) ε)
    (hmeas : ∀ᶠ tt in atTop, MeasureTheory.AEStronglyMeasurable
      (fun σ : ℝ => (σ : ℂ) ^ (-1 - ε) * (Gbar tt σ - Gbar tt 0))
      (MeasureTheory.volume.restrict (Set.uIoc 0 1)))
    (hbd : ∀ᶠ tt in atTop, ∀ σ ∈ Set.Ioc (0 : ℝ) 1, ‖Gbar tt σ - Gbar tt 0‖ ≤ C * σ)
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
      ‖(tt : ℂ) * (Gbar tt σ - G₀ σ) - (tt : ℂ) * (Gbar tt 0 - G₀ 0)‖ ≤ C * σ)
    (hlim' : ∀ σ ∈ Set.Ioc (0 : ℝ) 1, Tendsto
      (fun tt : ℝ => (tt : ℂ) * (Gbar tt σ - G₀ σ) - (tt : ℂ) * (Gbar tt 0 - G₀ 0)) atTop
      (𝓝 (A σ - A 0)))
    (h0' : Tendsto (fun tt : ℝ => (tt : ℂ) * (Gbar tt 0 - G₀ 0)) atTop (𝓝 (A 0))) :
    uvLogCoeff (GE.uvBarInput t u ℓ ε) = sigmaCont A ε := by
  have hL1 : Tendsto (fun tt => sigmaCont (Gbar tt) ε) atTop (𝓝 (sigmaCont G₀ ε)) :=
    tendsto_sigmaCont Gbar G₀ hε C hmeas hbd hlim h0
  have hF : Tendsto (GE.uvBarInput t u ℓ ε) atTop (𝓝 (sigmaCont G₀ ε)) :=
    hL1.congr' (hη.mono fun _ h => h.symm)
  have hL : uvLead (GE.uvBarInput t u ℓ ε) = sigmaCont G₀ ε := hF.limUnder_eq
  have hL2 : Tendsto (fun tt : ℝ => sigmaCont (fun σ => (tt : ℂ) * (Gbar tt σ - G₀ σ)) ε) atTop
      (𝓝 (sigmaCont A ε)) :=
    tendsto_sigmaCont (fun (tt : ℝ) σ => (tt : ℂ) * (Gbar tt σ - G₀ σ)) A hε C hmeas' hbd' hlim' h0'
  unfold uvLogCoeff
  rw [hL]
  refine (hL2.congr' ?_).limUnder_eq
  filter_upwards [hη, hmeas, hbd] with tt h1 h2 h3
  rw [h1]
  exact (mul_sub_sigmaCont _ _ _ _ (intervalIntegrable_of_bound _ hε C h2 h3) hint₀).symm

/-- **[R.15a.3.E.h2y12a]** `‖c / x‖ = ‖c‖ / x` for real `x > 0`. -/
theorem norm_div_ofReal_of_pos (c : ℂ) {x : ℝ} (hx : 0 < x) : ‖c / (x : ℂ)‖ = ‖c‖ / x := by
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hx.le]

/-- **[R.15a.3.E.h2y12b]** `‖f x‖ ≤ K / x` eventually gives `f → 0` at `∞`. -/
theorem tendsto_zero_of_norm_le_div {f : ℝ → ℂ} (K : ℝ) (h : ∀ᶠ x in atTop, ‖f x‖ ≤ K / x) :
    Tendsto f atTop (𝓝 0) :=
  squeeze_zero_norm' h (tendsto_const_nhds.div_atTop tendsto_id)

/-- **[R.15a.3.E.h2y12c]** `x (a − b) − x (c − d) = (e − f) + x ((a − b − e/x) − (c − d − f/x))`. -/
theorem mul_sub_eq_add_mul_rem (a b c d e f x : ℂ) (hx : x ≠ 0) :
    x * (a - b) - x * (c - d) = (e - f) + x * ((a - b - e / x) - (c - d - f / x)) := by
  have h1 : x * (e / x) = e := mul_div_cancel₀ e hx
  have h2 : x * (f / x) = f := mul_div_cancel₀ f hx
  linear_combination h1 - h2

/-- **[R.15a.3.E.h2y12] N1c-tt interface (expansion with remainder):** if for large `tt` [GE.E30a]
is `𝒞_ε[Ḡ_tt]` and `Ḡ_tt = G₀ + A/tt + R_tt` with `‖G₀ σ − G₀ 0‖, ‖A σ − A 0‖ ≤ C σ`,
`‖R_tt σ − R_tt 0‖ ≤ C σ/tt²` and `‖R_tt 0‖ ≤ C/tt²`, then `uvLogCoeff ([GE.E30a]) = 𝒞_ε[A]`
([R.15a.3.E.h2y11] with constant `3C`). -/
theorem uvLogCoeff_uvBarInput_eq_sigmaCont_of_expansion {nf : ℕ} {Γ : CutGraph nf}
    (t : GE.Term Γ) (u : Fin Γ.g.loops) (ℓ : LoopMomenta Γ) {ε : ℂ} (hε : ε.re < 1)
    (Gbar : ℝ → ℝ → ℂ) (G₀ A : ℝ → ℂ) (C : ℝ)
    (hη : ∀ᶠ tt in atTop, GE.uvBarInput t u ℓ ε tt = sigmaCont (Gbar tt) ε)
    (hmeas : ∀ᶠ tt in atTop, MeasureTheory.AEStronglyMeasurable
      (fun σ : ℝ => (σ : ℂ) ^ (-1 - ε) * (Gbar tt σ - Gbar tt 0))
      (MeasureTheory.volume.restrict (Set.uIoc 0 1)))
    (hmeas₀ : MeasureTheory.AEStronglyMeasurable
      (fun σ : ℝ => (σ : ℂ) ^ (-1 - ε) * (G₀ σ - G₀ 0))
      (MeasureTheory.volume.restrict (Set.uIoc 0 1)))
    (hG₀ : ∀ σ ∈ Set.Ioc (0 : ℝ) 1, ‖G₀ σ - G₀ 0‖ ≤ C * σ)
    (hA : ∀ σ ∈ Set.Ioc (0 : ℝ) 1, ‖A σ - A 0‖ ≤ C * σ)
    (hR : ∀ᶠ tt : ℝ in atTop, ∀ σ ∈ Set.Ioc (0 : ℝ) 1,
      ‖(Gbar tt σ - G₀ σ - A σ / tt) - (Gbar tt 0 - G₀ 0 - A 0 / tt)‖ ≤ C * σ / tt ^ 2)
    (hR0 : ∀ᶠ tt : ℝ in atTop, ‖Gbar tt 0 - G₀ 0 - A 0 / tt‖ ≤ C / tt ^ 2) :
    uvLogCoeff (GE.uvBarInput t u ℓ ε) = sigmaCont A ε := by
  have hC : 0 ≤ C := by
    have h := (norm_nonneg _).trans (hA 1 ⟨one_pos, le_rfl⟩)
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
        _ = K / x := by field_simp <;> ring
  refine uvLogCoeff_uvBarInput_eq_sigmaCont t u ℓ hε Gbar G₀ A (3 * C) hη hmeas ?_ ?_ ?_
    (intervalIntegrable_of_bound G₀ hε C hmeas₀ hG₀) ?_ ?_ ?_ ?_
  · filter_upwards [hR, hge] with tt h1 htt σ hσ
    have htt0 : (0 : ℝ) < tt := by linarith
    have hσ0 : 0 ≤ C * σ := mul_nonneg hC hσ.1.le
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
      tendsto_zero_of_norm_le_div (C * σ) (by
        filter_upwards [hR, hge] with tt h htt
        exact (h σ hσ).trans (hdiv2 _ _ (mul_nonneg hC hσ.1.le) htt))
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
    have hσ0 : 0 ≤ C * σ := mul_nonneg hC hσ.1.le
    have h2 := hmulrem _ _ tt htt (h1 σ hσ)
    have h3 := hdiv1 _ tt hσ0 htt
    have h4 := hA σ hσ
    have h5 := norm_add_le (A σ - A 0) ((tt : ℂ) *
      ((Gbar tt σ - G₀ σ - A σ / tt) - (Gbar tt 0 - G₀ 0 - A 0 / tt)))
    linarith
  · intro σ hσ
    have h2 : Tendsto (fun tt : ℝ => (tt : ℂ) *
        ((Gbar tt σ - G₀ σ - A σ / tt) - (Gbar tt 0 - G₀ 0 - A 0 / tt))) atTop (𝓝 0) :=
      tendsto_zero_of_norm_le_div (C * σ) (by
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

/-- **[R.15a.3.E.h2y8c] S5 interface at N1 with general `ε`-dependent coefficients** (the
`d = 4 − 2ε` numerators make the `σ`-polynomial's coefficients functions of `ε`): as
[R.15a.3.E.h2y8], with `uvLogCoeff ([GE.E30a]) = 𝒞_ε[Σ_{j≤n} (Σ_{k≤m} g_k(ε) a_{jk}(z)) σ^j]`, each
`g_k` complex differentiable at `0`; separable factors `sepFactor j · g_k`, reindexed by
`finProdFinEquiv`. -/
theorem uvSubValueD_coupling_sub_poleFactor_of_poly_sep {th : QCDTheory} {Γ : CutGraph th.nf}
    (t : GE.Term Γ) (u : Fin Γ.g.loops) (hμ : 0 < t.kin.μ) {n m : ℕ} (g : Fin (m + 1) → ℂ → ℂ)
    (hg : ∀ k, DifferentiableAt ℂ (g k) 0)
    (a : Fin (n + 1) → Fin (m + 1) → ({k // k ≠ u} → LF.Momentum) × ℝ → ℂ)
    (ha : ∀ j k, MeasureTheory.Integrable (a j k)
      ((GE.pinMeasure fun k : {k // k ≠ u} => GE.pinPlus t k.1).prod MeasureTheory.volume))
    (hA : ∀ᵐ z ∂((GE.pinMeasure fun k : {k // k ≠ u} => GE.pinPlus t k.1).prod
      MeasureTheory.volume), ∀ ε : ℂ, ‖ε‖ < 1 →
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
    (fun i => ha _ _) one_pos ?_
  filter_upwards [hA] with z hz ε hε
  rw [hz ε hε,
    sigmaCont_poly_eq_sum_sepFactor (fun j => ∑ k, g k ε * a j k z)
      ((Complex.re_le_norm ε).trans_lt hε)]
  rw [← e.symm.sum_comp, Fintype.sum_prod_type]
  simp only [Equiv.apply_symm_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  ring

/-- **[R.15a.3.E.h2y8b] S5 interface at N1 with coefficients polynomial in `ε`:**
[R.15a.3.E.h2y8c] with `g_k(ε) = ε^k`. -/
theorem uvSubValueD_coupling_sub_poleFactor_of_poly_eps {th : QCDTheory} {Γ : CutGraph th.nf}
    (t : GE.Term Γ) (u : Fin Γ.g.loops) (hμ : 0 < t.kin.μ) {n m : ℕ}
    (a : Fin (n + 1) → Fin (m + 1) → ({k // k ≠ u} → LF.Momentum) × ℝ → ℂ)
    (ha : ∀ j k, MeasureTheory.Integrable (a j k)
      ((GE.pinMeasure fun k : {k // k ≠ u} => GE.pinPlus t k.1).prod MeasureTheory.volume))
    (hA : ∀ᵐ z ∂((GE.pinMeasure fun k : {k // k ≠ u} => GE.pinPlus t k.1).prod
      MeasureTheory.volume), ∀ ε : ℂ, ‖ε‖ < 1 →
        uvLogCoeff (GE.uvBarInput t u (GE.withHard u z.1 z.2 0) ε) =
          sigmaCont (fun σ => ∑ j, (∑ k : Fin (m + 1), ε ^ k.val * a j k z) *
            (σ : ℂ) ^ (j : ℕ)) ε) :
    Tendsto (fun ε => FR.couplingSqFactor t.kin.μ ε * uvSubValueD radialDimReg t u ε -
        CatEarsResidue.poleFactor ε / ε *
          ∫ z, uvLogCoeff (GE.uvBarInput t u (GE.withHard u z.1 z.2 0) 0)
            ∂((GE.pinMeasure fun k : {k // k ≠ u} => GE.pinPlus t k.1).prod MeasureTheory.volume))
      (𝓝[≠] 0) (𝓝 0) :=
  uvSubValueD_coupling_sub_poleFactor_of_poly_sep t u hμ (fun k ε => ε ^ k.val)
    (fun _ => differentiableAt_pow _) a ha hA

end CatEarsSigmaCont

end DISFact
