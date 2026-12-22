import DISFact.DimReg.LebesgueProof

/-!
# P0a.4: tail regularity (uniform expansions at `ρ → ∞`)

Lemma ladder: `NOTES/blockers/B98.md`. For the tail part `uvPart … 1` of the ball piece
([P0a.4.12]), an integrand needs a large-`ρ` expansion `f(v, ρ) = ∑ aᵢ(v) ρ^{αᵢ} + O(ρ^{−N})` on
`ρ ≥ 1` with `v`-independent exponents and bounds uniform in `v ∈ A` ([P0a.4.13] `TailExp`,
[P0a.4.13a] `TailRegular`). This class is a submodule-like class ([P0a.4.13b–c]); for it the tail
part `∫_A sphereArea(s − r) · T(v, s − r)` of any representative `T` of the continued UV piece is
integrable for every `s` and meromorphic on `ℂ` ([P0a.4.15]). Generators: the Gaussian
([P0a.4.16]); propagator products are TODO ([P0a.4.17], [P0a.4.18]); span closure
([P0a.4.19], [P0a.4.20]).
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

/-- **[P0a.4.17] (TODO) Real-mass propagator products are tail regular on balls.** Binomial
expansion of `(c²(v + p)² + c²ρ² + M²)^{−b}` in `ρ^{−2}` for `ρ ≥ 1`, uniform for `|v| < R`
(the base is `≥ c² > 0` there). -/
theorem tailRegular_propagatorProduct (l : List (EuclideanSpace ℝ (Fin r) × ℝ × ℂ)) {c : ℝ}
    (hc : 0 < c) (p : EuclideanSpace ℝ (Fin r)) (R : ℝ) :
    TailRegular r (translate (rescale (propagatorProduct r l) c) p) (Metric.ball 0 R) := by
  sorry

/-- **[P0a.4.18] (TODO) Complex-mass propagator products are tail regular on balls.** As
[P0a.4.17]; masses in `complexMassDomain` keep `c²(v + p)² + c²ρ² + μ` off `(−∞, 0]` for `ρ ≥ 1`. -/
theorem tailRegular_propagatorProductC (l : List (EuclideanSpace ℝ (Fin r) × ℂ × ℂ))
    (hl : ∀ t ∈ l, t.2.1 ∈ complexMassDomain) {c : ℝ} (hc : 0 < c)
    (p : EuclideanSpace ℝ (Fin r)) (R : ℝ) :
    TailRegular r (translate (rescale (propagatorProductC r l) c) p) (Metric.ball 0 R) := by
  sorry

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
