import DISFact.DimReg.LebesgueProof

/-!
# P0a.4: tail regularity (uniform expansions at `ρ → ∞`)

Lemma ladder: `NOTES/blockers/B98.md`. For the tail part `uvPart … 1` of the ball piece
([P0a.4.12]), an integrand needs a large-`ρ` expansion `f(v, ρ) = ∑ aᵢ(v) ρ^{αᵢ} + O(ρ^{−N})` on
`ρ ≥ 1` with `v`-independent exponents and bounds uniform in `v ∈ A` ([P0a.4.13] `TailExp`,
[P0a.4.13a] `TailRegular`). This class is a submodule-like class ([P0a.4.13b–c]); for it the tail
part `∫_A sphereArea(s − r) · T(v, s − r)` of any representative `T` of the continued UV piece is
integrable for every `s` and meromorphic on `ℂ` ([P0a.4.15]). Generators: the Gaussian
([P0a.4.16]) and propagator products ([P0a.4.17], [P0a.4.18]: per factor a Taylor expansion of
`(1 + u)^{−b}` at `0` with `u = w(v)/(cρ)²` ([P0a.4.26]), products by [P0a.4.23–24], the range
`[1, ρ₁]` by compactness [P0a.4.25]); span closure ([P0a.4.19], [P0a.4.20]).
-/

namespace DISFact

open Complex MeasureTheory Set Filter Topology DR

namespace DR

/-- **[P0a.4.13] Uniform tail expansion of order `N` on `A`:** finitely many measurable,
uniformly bounded coefficients `aᵢ` and `v`-independent exponents `αᵢ` with
`‖f(v, ρ) − ∑ aᵢ(v) ρ^{αᵢ}‖ ≤ C ρ^{−N}` for all `v ∈ A`, `ρ ≥ 1`. -/
structure TailExp (r : ℕ) (f : DRIntegrand r) (A : Set (EuclideanSpace ℝ (Fin r))) (N : ℝ) where
  /-- number of terms -/
  n : ℕ
  /-- coefficients -/
  a : Fin n → EuclideanSpace ℝ (Fin r) → ℂ
  /-- exponents -/
  α : Fin n → ℂ
  /-- the coefficients are measurable -/
  meas : ∀ i, Measurable (a i)
  /-- coefficient bound -/
  M : ℝ
  /-- the coefficients are bounded on `A` -/
  bdd : ∀ i, ∀ v ∈ A, ‖a i v‖ ≤ M
  /-- remainder constant -/
  C : ℝ
  /-- the remainder bound, uniform on `A × [1, ∞)` -/
  bound : ∀ v ∈ A, ∀ ρ : ℝ, 1 ≤ ρ → ‖f v ρ - ∑ i, a i v * (ρ : ℂ) ^ α i‖ ≤ C * ρ ^ (-N)

/-- **[P0a.4.13a] Tail regular on `A`:** uniform tail expansions of every order. -/
def TailRegular (r : ℕ) (f : DRIntegrand r) (A : Set (EuclideanSpace ℝ (Fin r))) : Prop :=
  ∀ N : ℝ, Nonempty (TailExp r f A N)

variable {r : ℕ}

/-- **[P0a.4.13b]** The zero integrand is tail regular. -/
theorem tailRegular_zero (A : Set (EuclideanSpace ℝ (Fin r))) : TailRegular r 0 A := fun _ =>
  ⟨{ n := 0, a := Fin.elim0, α := Fin.elim0, meas := fun i => i.elim0, M := 0,
     bdd := fun i => i.elim0, C := 0, bound := fun v _ ρ _ => by simp }⟩

/-- **[P0a.4.13c]** Tail regularity is closed under `f, g ↦ c f + g`. -/
theorem TailRegular.add_smul {f g : DRIntegrand r} {A : Set (EuclideanSpace ℝ (Fin r))}
    (hf : TailRegular r f A) (hg : TailRegular r g A) (c : ℂ) : TailRegular r (c • f + g) A := by
  intro N
  obtain ⟨ef⟩ := hf N
  obtain ⟨eg⟩ := hg N
  refine ⟨{ n := ef.n + eg.n
            a := Fin.append (fun i v => c * ef.a i v) eg.a
            α := Fin.append ef.α eg.α
            meas := fun i => ?_
            M := max (‖c‖ * ef.M) eg.M
            bdd := fun i v hv => ?_
            C := ‖c‖ * ef.C + eg.C
            bound := fun v hv ρ hρ => ?_ }⟩
  · refine Fin.addCases (fun i => ?_) (fun j => ?_) i
    · simpa only [Fin.append_left] using (ef.meas i).const_mul c
    · simpa only [Fin.append_right] using eg.meas j
  · refine Fin.addCases (fun i => ?_) (fun j => ?_) i
    · simp only [Fin.append_left, norm_mul]
      exact (mul_le_mul_of_nonneg_left (ef.bdd i v hv) (norm_nonneg c)).trans (le_max_left _ _)
    · simp only [Fin.append_right]
      exact (eg.bdd j v hv).trans (le_max_right _ _)
  · rw [Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have e : c * f v ρ + g v ρ - (∑ i, c * ef.a i v * (ρ : ℂ) ^ ef.α i +
        ∑ j, eg.a j v * (ρ : ℂ) ^ eg.α j) =
        c * (f v ρ - ∑ i, ef.a i v * (ρ : ℂ) ^ ef.α i) +
          (g v ρ - ∑ j, eg.a j v * (ρ : ℂ) ^ eg.α j) := by
      rw [mul_sub, Finset.mul_sum]
      simp only [mul_assoc]
      ring
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, add_mul, mul_assoc]
    exact add_le_add (mul_le_mul_of_nonneg_left (ef.bound v hv ρ hρ) (norm_nonneg c))
      (eg.bound v hv ρ hρ)

/-- **[P0a.4.13d]** A power sum of a list of functions of the index. -/
theorem powerSum_ofFn {n : ℕ} (g : Fin n → ℂ × ℂ) (ρ : ℝ) :
    powerSum (List.ofFn g) ρ = ∑ i, (g i).1 * (ρ : ℂ) ^ (g i).2 := by
  simp only [powerSum, List.map_ofFn, List.sum_ofFn, Function.comp_def]

/-- **[P0a.4.13e]** The closed-form integral of such a power sum at `ρ₀ = 1`. -/
theorem powerSumIntegral_ofFn_one {n : ℕ} (g : Fin n → ℂ × ℂ) (x : ℂ) :
    powerSumIntegral (List.ofFn g) 1 x = ∑ i, (g i).1 / (x + (g i).2) := by
  simp only [powerSumIntegral, List.map_ofFn, List.sum_ofFn, Function.comp_def, ofReal_one,
    one_cpow, mul_one]

/-- **[P0a.4.14] Tail part of one order.** For a uniform tail expansion of order `N` on a
measurable `A` of finite volume, and any `T` agreeing at `v ∈ A` with the continued UV piece
`uvPart E 1 x` for every expansion `E` of `f v` of order `> Re x`: there is `J` holomorphic on
`Re x < N` with `∫_A T(v, x) = J x − ∑ (∫_A aᵢ)/(x + αᵢ)` (integrable) for `Re x < N`. -/
theorem tailExp_integral {f : DRIntegrand r} {A : Set (EuclideanSpace ℝ (Fin r))}
    (hA : MeasurableSet A) (hAf : volume A ≠ ⊤)
    (hmeas : Measurable fun x : EuclideanSpace ℝ (Fin r) × ℝ => f x.1 x.2) {N : ℝ}
    (e : TailExp r f A N) (T : EuclideanSpace ℝ (Fin r) → ℂ → ℂ)
    (hT : ∀ v ∈ A, ∀ (E : UVExpansion (f v)) (x : ℂ), x.re < E.order → T v x = uvPart E 1 x) :
    ∃ J : ℂ → ℂ, DifferentiableOn ℂ J {x | x.re < N} ∧
      ∀ x : ℂ, x.re < N → IntegrableOn (fun v => T v x) A ∧
        ∫ v in A, T v x = J x - ∑ i, (∫ v in A, e.a i v) / (x + e.α i) := by
  haveI : IsFiniteMeasure (volume.restrict A) := isFiniteMeasure_restrict.mpr hAf
  set μ := (volume.restrict A).prod (volume.restrict (Ioi (1 : ℝ)))
  have hμ : μ = volume.restrict (A ×ˢ Ioi 1) := by
    show (volume.restrict A).prod (volume.restrict (Ioi (1 : ℝ))) = _
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
  have hmem : ∀ᵐ z ∂μ, z.1 ∈ A ∧ 1 < z.2 := by
    rw [hμ]
    exact (ae_restrict_mem (hA.prod measurableSet_Ioi)).mono fun z hz => hz
  set F : ℂ → EuclideanSpace ℝ (Fin r) × ℝ → ℂ := fun x z =>
    (z.2 : ℂ) ^ (x - 1) * (f z.1 z.2 - ∑ i, e.a i z.1 * (z.2 : ℂ) ^ e.α i) with hF
  have hFm : ∀ x, AEStronglyMeasurable (F x) μ := fun x =>
    (((Complex.measurable_ofReal.comp measurable_snd).pow_const _).mul
      (hmeas.sub (Finset.measurable_sum _ fun i _ => ((e.meas i).comp measurable_fst).mul
        ((Complex.measurable_ofReal.comp measurable_snd).pow_const _)))).aestronglyMeasurable
  have hnorm : ∀ x : ℂ, ∀ z : EuclideanSpace ℝ (Fin r) × ℝ, z.1 ∈ A → 1 < z.2 →
      ‖F x z‖ ≤ |e.C| * z.2 ^ (x.re - 1 - N) := by
    intro x z hz1 hz2
    have hz0 : 0 < z.2 := one_pos.trans hz2
    simp only [hF, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hz0, Complex.sub_re,
      Complex.one_re]
    calc z.2 ^ (x.re - 1) * ‖f z.1 z.2 - ∑ i, e.a i z.1 * (z.2 : ℂ) ^ e.α i‖
        ≤ z.2 ^ (x.re - 1) * (|e.C| * z.2 ^ (-N)) :=
          mul_le_mul_of_nonneg_left ((e.bound z.1 hz1 z.2 hz2.le).trans
            (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.rpow_nonneg hz0.le _)))
            (Real.rpow_nonneg hz0.le _)
      _ = |e.C| * z.2 ^ (x.re - 1 - N) := by
          rw [sub_eq_add_neg (x.re - 1) N, Real.rpow_add hz0]
          ring
  have hbint : ∀ q : ℝ, q < -1 →
      Integrable (fun z : EuclideanSpace ℝ (Fin r) × ℝ => |e.C| * z.2 ^ q) μ := fun q hq =>
    Integrable.mul_prod (integrable_const |e.C|) (integrableOn_Ioi_rpow_of_lt hq one_pos)
  have hFint : ∀ x : ℂ, x.re < N → Integrable (F x) μ := fun x hx =>
    (hbint _ (by linarith)).mono' (hFm x) (hmem.mono fun z hz => hnorm x z hz.1 hz.2)
  refine ⟨fun x => ∫ z, F x z ∂μ, ?_, fun x hx => ?_⟩
  · have hV : IsOpen {x : ℂ | x.re < N} := isOpen_lt Complex.continuous_re continuous_const
    intro x₀ hx₀
    have hx₀' : x₀.re < N := hx₀
    set R := (N - x₀.re) / 2 with hR
    have hR0 : 0 < R := by rw [hR]; linarith
    refine (differentiableAt_integral_of_holo hR0 (hbint (x₀.re + R - 1 - N) (by linarith))
      (fun w _ => hFm w) ?_ ?_).differentiableWithinAt
    · filter_upwards [hmem] with z hz
      have hz0 : (z.2 : ℂ) ≠ 0 := by exact_mod_cast (one_pos.trans hz.2).ne'
      intro w _
      exact (((differentiableAt_id.sub_const _).const_cpow (Or.inl hz0)).mul_const
        _).differentiableWithinAt
    · filter_upwards [hmem] with z hz
      intro w hw
      have hwre : w.re ≤ x₀.re + R := by
        have h1 := Complex.abs_re_le_norm (w - x₀)
        rw [Metric.mem_ball, dist_eq_norm] at hw
        rw [Complex.sub_re] at h1
        linarith [le_abs_self (w.re - x₀.re)]
      refine (hnorm w z hz.1 hz.2).trans (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _))
      exact Real.rpow_le_rpow_of_exponent_le hz.2.le (by linarith)
  · -- the continued UV piece at `v ∈ A`
    have hTv : ∀ v ∈ A, T v x = (∫ ρ in Ioi (1 : ℝ), F x (v, ρ)) -
        ∑ i, e.a i v / (x + e.α i) := by
      intro v hv
      let E : UVExpansion (f v) :=
        { terms := List.ofFn fun i => (e.a i v, e.α i)
          order := N
          bound := by
            refine Asymptotics.IsBigO.of_bound |e.C| ?_
            filter_upwards [eventually_ge_atTop (1 : ℝ)] with ρ hρ
            rw [powerSum_ofFn, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg
              (zero_le_one.trans hρ) _)]
            exact (e.bound v hv ρ hρ).trans (mul_le_mul_of_nonneg_right (le_abs_self _)
              (Real.rpow_nonneg (zero_le_one.trans hρ) _)) }
      rw [hT v hv E x hx, uvPart, powerSumIntegral_ofFn_one]
      simp only [E, powerSum_ofFn, hF]
    have hI : Integrable (fun v => ∫ ρ in Ioi (1 : ℝ), F x (v, ρ)) (volume.restrict A) :=
      (hFint x hx).integral_prod_left
    have ha : ∀ i, Integrable (fun v => e.a i v / (x + e.α i)) (volume.restrict A) := fun i =>
      (Integrable.of_bound (e.meas i).aestronglyMeasurable e.M
        ((ae_restrict_mem hA).mono fun v hv => e.bdd i v hv)).div_const _
    have hS : Integrable (fun v => ∑ i, e.a i v / (x + e.α i)) (volume.restrict A) :=
      integrable_finsetSum _ fun i _ => ha i
    have hcongr : ∫ v in A, T v x =
        ∫ v in A, ((∫ ρ in Ioi (1 : ℝ), F x (v, ρ)) - ∑ i, e.a i v / (x + e.α i)) :=
      setIntegral_congr_fun hA hTv
    refine ⟨(hI.sub hS).congr ?_, ?_⟩
    · filter_upwards [ae_restrict_mem hA] with v hv
      exact (hTv v hv).symm
    · rw [hcongr, integral_sub hI hS, integral_finsetSum _ fun i _ => ha i,
        ← integral_prod _ (hFint x hx)]
      simp only [integral_div]
      rfl

/-- **[P0a.4.15] Tail parts of tail-regular integrands are meromorphic on `ℂ`.** For `f` tail
regular on a measurable `A` of finite volume and `T` as in [P0a.4.14], the tail part
`v ↦ sphereArea(s − r) · T(v, s − r)` is integrable on `A` for every `s`, and its integral is
meromorphic on `ℂ`. -/
theorem tailPiece_of_tailRegular {f : DRIntegrand r} {A : Set (EuclideanSpace ℝ (Fin r))}
    (hA : MeasurableSet A) (hAf : volume A ≠ ⊤)
    (hmeas : Measurable fun x : EuclideanSpace ℝ (Fin r) × ℝ => f x.1 x.2)
    (hreg : TailRegular r f A) (T : EuclideanSpace ℝ (Fin r) → ℂ → ℂ)
    (hT : ∀ v ∈ A, ∀ (E : UVExpansion (f v)) (x : ℂ), x.re < E.order → T v x = uvPart E 1 x) :
    MeromorphicOn (fun s => ∫ v in A, sphereArea (s - r) * T v (s - r)) univ ∧
      ∀ s, IntegrableOn (fun v => sphereArea (s - r) * T v (s - r)) A := by
  refine ⟨fun z _ => ?_, fun s => ?_⟩
  · obtain ⟨e⟩ := hreg ((z - r).re + 1)
    obtain ⟨J, hJ, hJeq⟩ := tailExp_integral hA hAf hmeas e T hT
    set U : Set ℂ := {s | (s - r).re < (z - r).re + 1}
    have hU : IsOpen U :=
      isOpen_lt (Complex.continuous_re.comp (continuous_id.sub continuous_const))
        continuous_const
    have hzU : z ∈ U := show (z - r).re < (z - r).re + 1 by linarith
    have hV : IsOpen {x : ℂ | x.re < (z - r).re + 1} :=
      isOpen_lt Complex.continuous_re continuous_const
    have hJa : AnalyticAt ℂ J (z - r) :=
      hJ.analyticAt (hV.mem_nhds (show (z - r).re < (z - r).re + 1 by linarith))
    have hM : MeromorphicAt (fun s => sphereArea (s - r) *
        (J (s - r) - ∑ i, (∫ v in A, e.a i v) / (s - r + e.α i))) z := by
      have hsub : AnalyticAt ℂ (fun s : ℂ => s - r) z := analyticAt_id.sub analyticAt_const
      refine ((analyticAt_sphereArea _).comp hsub).meromorphicAt.mul
        ((hJa.comp_of_eq hsub rfl).meromorphicAt.sub ?_)
      refine MeromorphicAt.fun_sum
        (G := fun i (s : ℂ) => (∫ v in A, e.a i v) / (s - r + e.α i)) fun i _ => ?_
      have hd : MeromorphicAt ((fun _ : ℂ => ∫ v in A, e.a i v) / fun s : ℂ => s - r + e.α i) z :=
        (MeromorphicAt.const (∫ v in A, e.a i v) z).div
          (hsub.add (analyticAt_const (v := e.α i))).meromorphicAt
      exact hd
    refine hM.congr ((eventually_of_mem (hU.mem_nhds hzU) fun s hs => ?_).filter_mono
      nhdsWithin_le_nhds)
    show sphereArea (s - r) * (J (s - r) - ∑ i, (∫ v in A, e.a i v) / (s - r + e.α i)) =
      ∫ v in A, sphereArea (s - r) * T v (s - r)
    rw [integral_const_mul, (hJeq (s - r) hs).2]
  · obtain ⟨e⟩ := hreg ((s - r).re + 1)
    obtain ⟨J, -, hJeq⟩ := tailExp_integral hA hAf hmeas e T hT
    exact (hJeq (s - r) (by linarith)).1.const_mul _

/-- **[P0a.4.16] Rescaled, translated Gaussians are tail regular** on every set (no terms: the
Gaussian decays faster than every power, uniformly in `v`). -/
theorem tailRegular_gaussian {c : ℝ} (hc : 0 < c) (p : EuclideanSpace ℝ (Fin r))
    (A : Set (EuclideanSpace ℝ (Fin r))) :
    TailRegular r (translate (rescale (gaussian r) c) p) A := by
  intro N
  set k := ⌈N⌉₊
  refine ⟨{ n := 0, a := Fin.elim0, α := Fin.elim0, meas := fun i => i.elim0, M := 0,
            bdd := fun i => i.elim0, C := k.factorial / (c ^ 2) ^ k,
            bound := fun v _ ρ hρ => ?_ }⟩
  have hρ0 : 0 < ρ := zero_lt_one.trans_le hρ
  have hc2 : 0 < c ^ 2 := by positivity
  simp only [Finset.univ_eq_empty, Finset.sum_empty, sub_zero, translate, rescale, gaussian,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have h1 : Real.exp (-(‖c • (v + p)‖ ^ 2 + (c * ρ) ^ 2)) ≤ Real.exp (-(c ^ 2 * ρ)) := by
    refine Real.exp_le_exp.mpr ?_
    have : c ^ 2 * ρ ≤ (c * ρ) ^ 2 := by
      nlinarith [mul_nonneg (mul_nonneg hc2.le hρ0.le) (sub_nonneg.mpr hρ)]
    nlinarith [sq_nonneg ‖c • (v + p)‖]
  have hx : 0 < c ^ 2 * ρ := by positivity
  have h3 : 0 < (c ^ 2 * ρ) ^ k / k.factorial := by positivity
  have h2 : Real.exp (-(c ^ 2 * ρ)) ≤ k.factorial / (c ^ 2) ^ k * ρ ^ (-(k : ℝ)) := by
    calc Real.exp (-(c ^ 2 * ρ)) = 1 / Real.exp (c ^ 2 * ρ) := by rw [Real.exp_neg, one_div]
      _ ≤ 1 / ((c ^ 2 * ρ) ^ k / k.factorial) :=
          one_div_le_one_div_of_le h3 (Real.pow_div_factorial_le_exp (x := c ^ 2 * ρ) (hx := hx.le) (n := k))
      _ = k.factorial / (c ^ 2) ^ k * ρ ^ (-(k : ℝ)) := by
          rw [Real.rpow_neg hρ0.le, Real.rpow_natCast, mul_pow]
          field_simp
  have h4 : ρ ^ (-(k : ℝ)) ≤ ρ ^ (-N) :=
    Real.rpow_le_rpow_of_exponent_le hρ (neg_le_neg (Nat.le_ceil N))
  refine (h1.trans h2).trans ?_
  exact mul_le_mul_of_nonneg_left h4 (by positivity)

/-- **[P0a.4.21] Tail expansions give polynomial bounds.** -/
theorem TailExp.polyBound {f : DRIntegrand r} {A : Set (EuclideanSpace ℝ (Fin r))} {N : ℝ}
    (e : TailExp r f A N) : ∃ G γ : ℝ, 0 ≤ G ∧ (∀ i, (e.α i).re ≤ γ) ∧
      (∀ v ∈ A, ∀ ρ : ℝ, 1 ≤ ρ → ‖∑ i, e.a i v * (ρ : ℂ) ^ e.α i‖ ≤ e.n * |e.M| * ρ ^ γ) ∧
      ∀ v ∈ A, ∀ ρ : ℝ, 1 ≤ ρ → ‖f v ρ‖ ≤ G * ρ ^ γ := by
  set γ : ℝ := ∑ i, |(e.α i).re| + |N|
  have hαγ : ∀ i, (e.α i).re ≤ γ := fun i => by
    have h1 := Finset.single_le_sum (f := fun j => |(e.α j).re|) (fun j _ => abs_nonneg _)
      (Finset.mem_univ i)
    have := le_abs_self (e.α i).re
    have := abs_nonneg N
    linarith
  have hS : ∀ v ∈ A, ∀ ρ : ℝ, 1 ≤ ρ → ‖∑ i, e.a i v * (ρ : ℂ) ^ e.α i‖ ≤ e.n * |e.M| * ρ ^ γ := by
    intro v hv ρ hρ
    have hρ0 : 0 < ρ := zero_lt_one.trans_le hρ
    refine (norm_sum_le _ _).trans ?_
    have : ∀ i, ‖e.a i v * (ρ : ℂ) ^ e.α i‖ ≤ |e.M| * ρ ^ γ := fun i => by
      rw [norm_mul, norm_cpow_eq_rpow_re_of_pos hρ0]
      exact mul_le_mul ((e.bdd i v hv).trans (le_abs_self _))
        (Real.rpow_le_rpow_of_exponent_le hρ (hαγ i)) (by positivity) (abs_nonneg _)
    refine (Finset.sum_le_sum fun i _ => this i).trans ?_
    simp [mul_assoc]
  refine ⟨e.n * |e.M| + |e.C|, γ, by positivity, hαγ, hS, fun v hv ρ hρ => ?_⟩
  have hNγ : -N ≤ γ := by
    have := neg_le_abs N
    have : 0 ≤ ∑ i, |(e.α i).re| := Finset.sum_nonneg fun i _ => abs_nonneg _
    linarith
  have h1 : ‖f v ρ‖ ≤ ‖∑ i, e.a i v * (ρ : ℂ) ^ e.α i‖ + ‖f v ρ - ∑ i, e.a i v * (ρ : ℂ) ^ e.α i‖ :=
    norm_le_insert' _ _
  have h2 := e.bound v hv ρ hρ
  have h3 : e.C * ρ ^ (-N) ≤ |e.C| * ρ ^ γ :=
    mul_le_mul (le_abs_self _) (Real.rpow_le_rpow_of_exponent_le hρ hNγ)
      (by positivity) (abs_nonneg _)
  have := hS v hv ρ hρ
  nlinarith

/-- **[P0a.4.22] The constant `1` is tail regular.** -/
theorem tailRegular_one (A : Set (EuclideanSpace ℝ (Fin r))) :
    TailRegular r (fun _ _ => 1) A := fun _ =>
  ⟨{ n := 1, a := fun _ _ => 1, α := fun _ => 0, meas := fun _ => measurable_const, M := 1,
     bdd := fun _ _ _ => by simp, C := 0, bound := fun v _ ρ _ => by simp }⟩

/-- **[P0a.4.23] Tail regularity is closed under products.** -/
theorem TailRegular.mul {f g : DRIntegrand r} {A : Set (EuclideanSpace ℝ (Fin r))}
    (hf : TailRegular r f A) (hg : TailRegular r g A) :
    TailRegular r (fun v ρ => f v ρ * g v ρ) A := by
  intro N
  obtain ⟨eg0⟩ := hg 0
  obtain ⟨Gg, γg, hGg, -, -, hgb⟩ := eg0.polyBound
  obtain ⟨e₁⟩ := hf (N + γg)
  obtain ⟨-, γ₁, -, -, hS₁, -⟩ := e₁.polyBound
  obtain ⟨e₂⟩ := hg (N + γ₁)
  let σ := (finProdFinEquiv (m := e₁.n) (n := e₂.n)).symm
  refine ⟨{ n := e₁.n * e₂.n, a := fun k v => e₁.a (σ k).1 v * e₂.a (σ k).2 v,
            α := fun k => e₁.α (σ k).1 + e₂.α (σ k).2,
            meas := fun k => (e₁.meas _).mul (e₂.meas _), M := |e₁.M| * |e₂.M|,
            bdd := fun k v hv => ?_, C := |e₁.C| * Gg + e₁.n * |e₁.M| * |e₂.C|,
            bound := fun v hv ρ hρ => ?_ }⟩
  · rw [norm_mul]
    exact mul_le_mul ((e₁.bdd _ v hv).trans (le_abs_self _)) ((e₂.bdd _ v hv).trans (le_abs_self _))
      (norm_nonneg _) (abs_nonneg _)
  have hρ0 : 0 < ρ := zero_lt_one.trans_le hρ
  have hρ0' : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ0.ne'
  set S₁ := ∑ i, e₁.a i v * (ρ : ℂ) ^ e₁.α i
  set S₂ := ∑ j, e₂.a j v * (ρ : ℂ) ^ e₂.α j
  have hsum : ∑ k : Fin (e₁.n * e₂.n), e₁.a (σ k).1 v * e₂.a (σ k).2 v *
      (ρ : ℂ) ^ (e₁.α (σ k).1 + e₂.α (σ k).2) = S₁ * S₂ := by
    rw [← Equiv.sum_comp σ.symm, Fintype.sum_prod_type, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [Equiv.apply_symm_apply, cpow_add _ _ hρ0']
    ring
  rw [hsum]
  have hdec : f v ρ * g v ρ - S₁ * S₂ = (f v ρ - S₁) * g v ρ + S₁ * (g v ρ - S₂) := by ring
  rw [hdec]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul]
  have b1 := e₁.bound v hv ρ hρ
  have b2 := e₂.bound v hv ρ hρ
  have b3 := hgb v hv ρ hρ
  have b4 := hS₁ v hv ρ hρ
  have e1 : ρ ^ (-(N + γg)) * ρ ^ γg = ρ ^ (-N) := by
    rw [← Real.rpow_add hρ0]; ring_nf
  have e2 : ρ ^ γ₁ * ρ ^ (-(N + γ₁)) = ρ ^ (-N) := by
    rw [← Real.rpow_add hρ0]; ring_nf
  have t1 : ‖f v ρ - S₁‖ * ‖g v ρ‖ ≤ |e₁.C| * Gg * ρ ^ (-N) := by
    calc ‖f v ρ - S₁‖ * ‖g v ρ‖ ≤ (|e₁.C| * ρ ^ (-(N + γg))) * (Gg * ρ ^ γg) :=
          mul_le_mul (b1.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))) b3
            (norm_nonneg _) (by positivity)
      _ = |e₁.C| * Gg * ρ ^ (-N) := by rw [← e1]; ring
  have t2 : ‖S₁‖ * ‖g v ρ - S₂‖ ≤ e₁.n * |e₁.M| * |e₂.C| * ρ ^ (-N) := by
    calc ‖S₁‖ * ‖g v ρ - S₂‖ ≤ (e₁.n * |e₁.M| * ρ ^ γ₁) * (|e₂.C| * ρ ^ (-(N + γ₁))) :=
          mul_le_mul b4 (b2.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)))
            (norm_nonneg _) (by positivity)
      _ = e₁.n * |e₁.M| * |e₂.C| * ρ ^ (-N) := by rw [← e2]; ring
  linarith

/-- **[P0a.4.24] Finite products of tail-regular integrands are tail regular.** -/
theorem tailRegular_list_prod {ι : Type*} (F : ι → DRIntegrand r)
    {A : Set (EuclideanSpace ℝ (Fin r))} (l : List ι) (hl : ∀ t ∈ l, TailRegular r (F t) A) :
    TailRegular r (fun v ρ => (l.map fun t => F t v ρ).prod) A := by
  induction l with
  | nil => simpa using tailRegular_one A
  | cons t l ih =>
    simp only [List.map_cons, List.prod_cons]
    exact (hl t (by simp)).mul (ih fun t' ht' => hl t' (by simp [ht']))

/-- **[P0a.4.25] Tail expansions on balls from an expansion at large `ρ`.** Continuous coefficients
and an integrand continuous on `closedBall 0 R × [1, ∞)`: a bound `C ρ^{−N}` for `ρ ≥ ρ₁` extends to
all `ρ ≥ 1` by compactness of `closedBall 0 R × [1, ρ₁]`. -/
theorem tailExp_of_eventually {R N : ℝ} {f : DRIntegrand r} {n : ℕ}
    (a : Fin n → EuclideanSpace ℝ (Fin r) → ℂ) (α : Fin n → ℂ) (ha : ∀ i, Continuous (a i))
    (hf : ContinuousOn (fun q : EuclideanSpace ℝ (Fin r) × ℝ => f q.1 q.2)
      (Metric.closedBall 0 R ×ˢ Ici 1)) (ρ₁ C : ℝ)
    (hb : ∀ v ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin r)) R, ∀ ρ : ℝ, ρ₁ ≤ ρ →
      ‖f v ρ - ∑ i, a i v * (ρ : ℂ) ^ α i‖ ≤ C * ρ ^ (-N)) :
    Nonempty (TailExp r f (Metric.ball 0 R) N) := by
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin r)) R).exists_bound_of_continuousOn
    (f := fun v => ∑ i, ‖a i v‖) (continuous_finsetSum _ fun i _ => (ha i).norm).continuousOn
  set ρ₂ := max 1 ρ₁
  have hD : ContinuousOn (fun q : EuclideanSpace ℝ (Fin r) × ℝ =>
      f q.1 q.2 - ∑ i, a i q.1 * (q.2 : ℂ) ^ α i) (Metric.closedBall 0 R ×ˢ Icc 1 ρ₂) := by
    refine (hf.mono (prod_mono subset_rfl Icc_subset_Ici_self)).sub
      (continuousOn_finsetSum _ fun i _ => ((ha i).comp continuous_fst).continuousOn.mul ?_)
    refine ContinuousOn.cpow (continuous_ofReal.comp continuous_snd).continuousOn
      continuousOn_const fun q hq => ?_
    exact ofReal_mem_slitPlane.2 (zero_lt_one.trans_le hq.2.1)
  obtain ⟨B, hB⟩ := ((isCompact_closedBall _ R).prod isCompact_Icc).exists_bound_of_continuousOn hD
  refine ⟨{ n := n, a := a, α := α, meas := fun i => (ha i).measurable, M := M,
            bdd := fun i v hv => ?_, C := max C 0 + |B| * ρ₂ ^ |N|,
            bound := fun v hv ρ hρ => ?_ }⟩
  · have h1 := hM v (Metric.ball_subset_closedBall hv)
    have h2 := Finset.single_le_sum (f := fun j => ‖a j v‖) (fun j _ => norm_nonneg _)
      (Finset.mem_univ i)
    exact h2.trans ((le_abs_self _).trans (by simpa using h1))
  have hρ0 : 0 < ρ := zero_lt_one.trans_le hρ
  have hpos : 0 ≤ max C 0 * ρ ^ (-N) := by positivity
  rcases le_or_gt ρ ρ₂ with h | h
  · have h1 := hB (v, ρ) ⟨Metric.ball_subset_closedBall hv, hρ, h⟩
    have h2 : 1 ≤ ρ₂ ^ |N| * ρ ^ (-N) := by
      calc (1 : ℝ) = ρ ^ |N| * ρ ^ (-|N|) := by rw [← Real.rpow_add hρ0]; simp
        _ ≤ ρ₂ ^ |N| * ρ ^ (-N) :=
          mul_le_mul (Real.rpow_le_rpow hρ0.le h (abs_nonneg _))
            (Real.rpow_le_rpow_of_exponent_le hρ (neg_le_neg (le_abs_self _))) (by positivity)
            (by positivity)
    have h3 : |B| ≤ |B| * (ρ₂ ^ |N| * ρ ^ (-N)) := le_mul_of_one_le_right (abs_nonneg _) h2
    have h4 := le_abs_self B
    simp only at h1
    nlinarith
  · have h1 := hb v hv ρ ((le_max_right _ _).trans h.le)
    have h2 : C * ρ ^ (-N) ≤ max C 0 * ρ ^ (-N) :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    have h3 : 0 ≤ |B| * ρ₂ ^ |N| * ρ ^ (-N) := by positivity
    nlinarith

/-- **[P0a.4.26] One rescaled, translated complex-mass propagator power is tail regular on
balls.** With `x = cρ` and `w(v) = |c(v + p) + q|² + μ`, the factor is `x^{−2b} (1 + w/x²)^{−b}`;
the Taylor expansion of `u ↦ (1 + u)^{−b}` at `0` to order `K` gives the expansion for
`x² > |w|/ε`, uniformly on the ball, and [P0a.4.25] the rest. -/
theorem tailRegular_propagatorC_factor (q : EuclideanSpace ℝ (Fin r)) {μ : ℂ}
    (hμ : μ ∈ complexMassDomain) (b : ℂ) {c : ℝ} (hc : 0 < c) (p : EuclideanSpace ℝ (Fin r))
    (R : ℝ) :
    TailRegular r (fun v ρ => propagatorIntegrandC r q μ b (c • (v + p)) (c * ρ))
      (Metric.ball 0 R) := by
  intro N
  set w : EuclideanSpace ℝ (Fin r) → ℂ := fun v => ((‖c • (v + p) + q‖ ^ 2 : ℝ) : ℂ) + μ with hw_def
  have hw : Continuous w := by fun_prop
  obtain ⟨W, hW⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin r)) R).exists_bound_of_continuousOn
    hw.continuousOn
  have han : AnalyticAt ℂ (fun u : ℂ => (1 + u) ^ (-b)) 0 :=
    (analyticAt_const.add analyticAt_id).cpow analyticAt_const (by simp)
  obtain ⟨P, hP⟩ := han
  set K := ⌈N - 2 * b.re⌉₊
  obtain ⟨C₀, hC₀, hO⟩ := (hP.isBigO_sub_partialSum_pow K).exists_pos
  obtain ⟨ε, hε, hε'⟩ := Metric.eventually_nhds_iff.1 hO.bound
  set ε₁ := min ε (1 / 2)
  have hε₁ : 0 < ε₁ := lt_min hε (by norm_num)
  refine tailExp_of_eventually (n := K)
    (fun (k : Fin K) v => P.coeff k * w v ^ (k : ℕ) * (c : ℂ) ^ (-2 * b - 2 * ((k : ℕ) : ℂ)))
    (fun (k : Fin K) => -2 * b - 2 * ((k : ℕ) : ℂ)) (fun k => by fun_prop) ?_
    (max 1 ((|W| / ε₁ + 1) / c ^ 2)) (c ^ (-2 * b.re) * C₀ * (|W| / c ^ 2) ^ K) ?_
  · have hbase : Continuous (fun q' : EuclideanSpace ℝ (Fin r) × ℝ =>
        ((‖c • (q'.1 + p) + q‖ ^ 2 + (c * q'.2) ^ 2 : ℝ) : ℂ) + μ) := by fun_prop
    refine ContinuousOn.cpow (g := fun _ => -b) hbase.continuousOn continuousOn_const ?_
    rintro ⟨v, ρ⟩ ⟨-, hρ⟩
    simp only [mem_Ici] at hρ
    rcases hμ with h | ⟨-, h1⟩
    · refine mem_slitPlane_iff.2 (Or.inr ?_)
      rw [add_im, ofReal_im, zero_add]
      exact h.ne
    · refine mem_slitPlane_iff.2 (Or.inl ?_)
      have : 0 < (c * ρ) ^ 2 := by have := zero_lt_one.trans_le hρ; positivity
      simp only [add_re, ofReal_re]
      positivity
  intro v hv ρ hρ
  have hρ1 : 1 ≤ ρ := (le_max_left _ _).trans hρ
  have hρ0 : 0 < ρ := zero_lt_one.trans_le hρ1
  set x := c * ρ with hx_def
  have hx : 0 < x := mul_pos hc hρ0
  have hx' : (x : ℂ) ≠ 0 := ofReal_ne_zero.2 hx.ne'
  have hwv : ‖w v‖ ≤ W := hW v (Metric.ball_subset_closedBall hv)
  set u := w v / ((x : ℂ) ^ 2) with hu_def
  have hux : ‖u‖ ≤ |W| / x ^ 2 := by
    rw [hu_def, norm_div, norm_pow, norm_real, Real.norm_eq_abs, abs_of_pos hx]
    exact div_le_div_of_nonneg_right (hwv.trans (le_abs_self _)) (by positivity)
  have hWx : |W| / x ^ 2 < ε₁ := by
    have h1 : (|W| / ε₁ + 1) / c ^ 2 ≤ ρ := (le_max_right _ _).trans hρ
    have h2 : |W| / ε₁ + 1 ≤ c ^ 2 * ρ := by
      rw [div_le_iff₀ (by positivity)] at h1; linarith
    have h3 : c ^ 2 * ρ ≤ x ^ 2 := by
      rw [hx_def, mul_pow]
      exact mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
    rw [div_lt_iff₀ (by positivity)]
    have : |W| = ε₁ * (|W| / ε₁) := by field_simp
    nlinarith
  have hu1 : ‖u‖ < ε₁ := hux.trans_lt hWx
  have hune : 1 + u ≠ 0 := by
    intro h0
    have : u = -1 := by linear_combination h0
    have h2 : ε₁ ≤ 1 / 2 := min_le_right _ _
    rw [this, norm_neg, norm_one] at hu1
    linarith
  have hkey : propagatorIntegrandC r q μ b (c • (v + p)) (c * ρ) = (x : ℂ) ^ (-2 * b) * (1 + u) ^ (-b) := by
    have hbase : ((‖c • (v + p) + q‖ ^ 2 + (c * ρ) ^ 2 : ℝ) : ℂ) + μ = ((x ^ 2 : ℝ) : ℂ) * (1 + u) := by
      have hc0 : (c : ℂ) ≠ 0 := ofReal_ne_zero.2 hc.ne'
      have hρ0' : (ρ : ℂ) ≠ 0 := ofReal_ne_zero.2 hρ0.ne'
      rw [hu_def]; simp only [hw_def, hx_def]; push_cast; field_simp; ring
    simp only [propagatorIntegrandC]
    rw [hbase, ofReal_mul_cpow_of_pos (by positivity), ← Real.rpow_two,
      ← cpow_mul_ofReal_nonneg hx.le]
    congr 2
    push_cast; ring
  have hps : P.partialSum K u = ∑ k : Fin K, u ^ (k : ℕ) * P.coeff k := by
    simp only [FormalMultilinearSeries.partialSum, FormalMultilinearSeries.apply_eq_pow_smul_coeff,
      smul_eq_mul]
    exact Finset.sum_range (fun k => u ^ k * P.coeff k)
  have hsum : ∑ k : Fin K, P.coeff k * w v ^ (k : ℕ) * (c : ℂ) ^ (-2 * b - 2 * ((k : ℕ) : ℂ)) *
      (ρ : ℂ) ^ (-2 * b - 2 * ((k : ℕ) : ℂ)) = (x : ℂ) ^ (-2 * b) * P.partialSum K u := by
    rw [hps, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have h1 : (c : ℂ) ^ (-2 * b - 2 * ((k : ℕ) : ℂ)) * (ρ : ℂ) ^ (-2 * b - 2 * ((k : ℕ) : ℂ)) =
        (x : ℂ) ^ (-2 * b) / (x : ℂ) ^ (2 * (k : ℕ)) := by
      rw [hx_def, ofReal_mul, ← mul_cpow_ofReal_nonneg hc.le hρ0.le, ← ofReal_mul, cpow_sub _ _ hx',
        ← cpow_natCast]
      push_cast; ring_nf
      simp only [hx_def, ofReal_mul]
    rw [mul_assoc, h1, hu_def, div_pow, ← pow_mul]
    field_simp
  have hE := hε' (y := u) (by simpa using hu1.trans_le (min_le_left _ _))
  simp only [zero_add, norm_pow, norm_norm] at hE
  rw [hkey, hsum, ← mul_sub, norm_mul, norm_cpow_eq_rpow_re_of_pos hx]
  have hre : (-2 * b).re = -2 * b.re := by simp
  rw [hre]
  have hxr : x ^ (-2 * b.re) = c ^ (-2 * b.re) * ρ ^ (-2 * b.re) := Real.mul_rpow hc.le hρ0.le
  have hu' : ‖u‖ ^ K ≤ (|W| / c ^ 2) ^ K * ρ ^ (-(2 * K : ℝ)) := by
    have h1 : |W| / x ^ 2 = |W| / c ^ 2 * (ρ ^ 2)⁻¹ := by rw [hx_def]; field_simp
    have h2 : ρ ^ (-(2 * K : ℝ)) = ((ρ ^ 2)⁻¹) ^ K := by
      rw [Real.rpow_neg hρ0.le, show (2 * K : ℝ) = ((2 * K : ℕ) : ℝ) by push_cast; ring,
        Real.rpow_natCast, pow_mul, inv_pow]
    rw [h2, ← mul_pow, ← h1]
    exact pow_le_pow_left₀ (norm_nonneg _) hux K
  have hexp : ρ ^ (-2 * b.re) * ρ ^ (-(2 * K : ℝ)) ≤ ρ ^ (-N) := by
    rw [← Real.rpow_add hρ0]
    refine Real.rpow_le_rpow_of_exponent_le hρ1 ?_
    have := Nat.le_ceil (N - 2 * b.re)
    have : (0 : ℝ) ≤ K := Nat.cast_nonneg _
    linarith
  calc x ^ (-2 * b.re) * ‖(1 + u) ^ (-b) - P.partialSum K u‖
      ≤ (c ^ (-2 * b.re) * ρ ^ (-2 * b.re)) * (C₀ * ((|W| / c ^ 2) ^ K * ρ ^ (-(2 * K : ℝ)))) := by
        rw [← hxr]
        exact mul_le_mul_of_nonneg_left (hE.trans (mul_le_mul_of_nonneg_left hu' hC₀.le))
          (by positivity)
    _ = c ^ (-2 * b.re) * C₀ * (|W| / c ^ 2) ^ K * (ρ ^ (-2 * b.re) * ρ ^ (-(2 * K : ℝ))) := by ring
    _ ≤ c ^ (-2 * b.re) * C₀ * (|W| / c ^ 2) ^ K * ρ ^ (-N) :=
        mul_le_mul_of_nonneg_left hexp (by positivity)

/-- **[P0a.4.18] Complex-mass propagator products are tail regular on balls.** As
[P0a.4.17]; masses in `complexMassDomain` keep `c²(v + p)² + c²ρ² + μ` off `(−∞, 0]` for `ρ ≥ 1`. -/
theorem tailRegular_propagatorProductC (l : List (EuclideanSpace ℝ (Fin r) × ℂ × ℂ))
    (hl : ∀ t ∈ l, t.2.1 ∈ complexMassDomain) {c : ℝ} (hc : 0 < c)
    (p : EuclideanSpace ℝ (Fin r)) (R : ℝ) :
    TailRegular r (translate (rescale (propagatorProductC r l) c) p) (Metric.ball 0 R) := by
  have h : translate (rescale (propagatorProductC r l) c) p = fun v ρ =>
      (l.map fun t => propagatorIntegrandC r t.1 t.2.1 t.2.2 (c • (v + p)) (c * ρ)).prod := by
    funext v ρ; simp only [translate, rescale, propagatorProductC]
  rw [h]
  exact tailRegular_list_prod (A := Metric.ball 0 R)
    (fun (t : EuclideanSpace ℝ (Fin r) × ℂ × ℂ) v ρ =>
      propagatorIntegrandC r t.1 t.2.1 t.2.2 (c • (v + p)) (c * ρ)) l
    fun t ht => tailRegular_propagatorC_factor t.1 (hl t ht) t.2.2 hc p R

/-- **[P0a.4.17] Real-mass propagator products are tail regular on balls.** Binomial
expansion of `(c²(v + p)² + c²ρ² + M²)^{−b}` in `ρ^{−2}` for `ρ ≥ 1`, uniform for `|v| < R`
(the base is `≥ c² > 0` there). -/
theorem tailRegular_propagatorProduct (l : List (EuclideanSpace ℝ (Fin r) × ℝ × ℂ)) {c : ℝ}
    (hc : 0 < c) (p : EuclideanSpace ℝ (Fin r)) (R : ℝ) :
    TailRegular r (translate (rescale (propagatorProduct r l) c) p) (Metric.ball 0 R) := by
  rw [← propagatorProductC_ofReal_sq]
  refine tailRegular_propagatorProductC _ (fun t ht => ?_) hc p R
  obtain ⟨t', -, rfl⟩ := List.mem_map.1 ht
  exact ofReal_sq_mem_complexMassDomain _

/-- **[P0a.4.19] Generators are tail regular on balls.** -/
theorem tailRegular_of_mem_wilsonGen {f : DRIntegrand r} (hf : f ∈ wilsonGen r) (R : ℝ) :
    TailRegular r f (Metric.ball 0 R) := by
  obtain ⟨c, p, hc, hg⟩ := hf
  rcases hg with rfl | ⟨l, ⟨-, rfl⟩ | ⟨l', hl', rfl⟩⟩
  · exact tailRegular_gaussian hc p _
  · exact tailRegular_propagatorProduct l hc p R
  · exact tailRegular_propagatorProductC l' hl' hc p R

/-- **[P0a.4.20] Admissible integrands are tail regular on balls** (span induction). -/
theorem tailRegular_of_mem_admissible {f : DRIntegrand r} (hf : f ∈ radialDimReg.admissible r)
    (R : ℝ) : TailRegular r f (Metric.ball 0 R) := by
  rw [radialDimReg_admissible_eq] at hf
  induction hf using Submodule.span_induction with
  | mem g hg => exact tailRegular_of_mem_wilsonGen hg R
  | zero => exact tailRegular_zero _
  | add g h _ _ hg hh => simpa using hg.add_smul hh 1
  | smul a g _ hg => simpa using hg.add_smul (tailRegular_zero _) a

end DR

end DISFact
