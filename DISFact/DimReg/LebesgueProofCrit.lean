import DISFact.DimReg.LebesgueProofDecay
import DISFact.DimReg.LebesgueProofMargin

/-!
# P0a.4, step B3: no critical terms at infinity

If the lift `x ↦ f x.1 ‖x.2‖` of an integrand with a homogeneous expansion at infinity
([P0a.4.43]) is integrable on `ℝʳ × ℝᵐ`, all terms of degree `Re d ≥ −(r + m)` vanish: along almost
every ray by the one-dimensional margin ([P0a.4.61a]), hence almost everywhere ([P0a.4.61b]), hence
on the ball of holomorphy ([P0a.4.61c]). So the integrand decays with some order `a > r + m`
([P0a.4.61]). See `NOTES/blockers/B98.md`, "Shorter route", step B3.
-/

namespace DISFact

open Complex MeasureTheory Set Filter Topology
open scoped ENNReal

namespace DR

variable {r : ℕ}

/-- **[P0a.4.61a] Critical terms vanish along an integrable ray.** If `g = ∑ h_d + O(n^{−(D+1)})`
and `t^{D−1} g (t v) (t² u)` is integrable on `(0, ∞)`, then `h_d v u = 0` for `Re d ≥ −D`. -/
theorem infHom_eq_zero_of_ray {D : ℕ} (hD : 1 ≤ D) {g : EuclideanSpace ℝ (Fin r) → ℂ → ℂ}
    {s : Finset ℂ} {h : ℂ → EuclideanSpace ℝ (Fin r) → ℂ → ℂ} (hh : ∀ d, h d ∈ InfHom r d)
    {R C : ℝ} (hR : 1 ≤ R) (hC : 0 ≤ C)
    (hb : ∀ v u, (v, u) ∈ infDomain r → R ≤ infSize v u →
      ‖g v u - ∑ d ∈ s, h d v u‖ ≤ C * infSize v u ^ (-((D : ℝ) + 1)))
    {v : EuclideanSpace ℝ (Fin r)} {u : ℂ} (hx : (v, u) ∈ infDomain r) (h1 : 1 ≤ infSize v u)
    (hint : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (D - 1) * g (t • v) ((t : ℂ) ^ 2 * u)) (Ioi 0)) :
    ∀ d ∈ s, -(D : ℝ) ≤ d.re → h d v u = 0 := by
  have hψ : IntegrableOn (fun w : ℝ => (Real.exp w : ℂ) ^ D *
      g (Real.exp w • v) ((Real.exp w : ℂ) ^ 2 * u)) (Ioi (Real.log R)) := by
    have him : Real.exp '' Ioi (Real.log R) ⊆ Ioi 0 := by
      rintro _ ⟨w, -, rfl⟩; exact Real.exp_pos w
    have h2 := (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
      (fun w _ => (Real.hasDerivAt_exp w).hasDerivWithinAt) Real.exp_injective.injOn _).1
      (hint.mono_set him)
    refine h2.congr_fun (fun w _ => ?_) measurableSet_Ioi
    simp only [abs_of_pos (Real.exp_pos w), real_smul]
    rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel hD]
  have key := coeff_eq_zero_of_integrableOn_expPoly s (fun d => h d v u) (fun d => -(d + D))
    (fun a _ b _ hab => by simpa using hab) (κ := 1) (C := C) one_pos hψ fun w hw => ?_
  · intro d hd hre
    exact key d hd (by simp only [neg_re, add_re, natCast_re]; linarith)
  have ht : 0 < Real.exp w := Real.exp_pos w
  have hRt : R ≤ Real.exp w := by
    rw [← Real.exp_log (by linarith : 0 < R)]; exact Real.exp_le_exp.2 (le_of_lt hw)
  have hsz : Real.exp w ≤ infSize (Real.exp w • v) ((Real.exp w : ℂ) ^ 2 * u) := by
    rw [infSize_smul ht]; nlinarith
  have hB := hb _ _ (smul_mem_infDomain ht hx) (hRt.trans hsz)
  have hsum : ∑ d ∈ s, h d v u * exp (-(-(d + D) * w)) = (Real.exp w : ℂ) ^ D *
      ∑ d ∈ s, h d (Real.exp w • v) ((Real.exp w : ℂ) ^ 2 * u) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [(hh d).1 v u hx _ ht, cpow_def_of_ne_zero (ofReal_ne_zero.2 ht.ne'),
      ← ofReal_log ht.le, Real.log_exp, ofReal_exp, ← Complex.exp_nat_mul, ← mul_assoc,
      ← Complex.exp_add, mul_comm]
    congr 2; ring
  rw [hsum, ← mul_sub, norm_mul, norm_pow, norm_real, Real.norm_of_nonneg ht.le]
  calc _ ≤ Real.exp w ^ D * (C * Real.exp w ^ (-((D : ℝ) + 1))) := by
        refine mul_le_mul_of_nonneg_left (hB.trans (mul_le_mul_of_nonneg_left ?_ hC)) (by positivity)
        exact Real.rpow_le_rpow_of_nonpos ht hsz (by linarith [(Nat.cast_nonneg D : (0 : ℝ) ≤ D)])
    _ = C * Real.exp (-1 * w) := by
        rw [← Real.exp_mul, ← Real.exp_nat_mul, mul_left_comm, ← Real.exp_add]
        congr 2; ring

/-- **[P0a.4.61b] Critical terms vanish almost everywhere on `ℝʳ × ℝᵐ`** when the lift is
integrable (polar coordinates [P0a.4.31] and [P0a.4.61a]). -/
theorem infHom_ae_eq_zero {m : ℕ} (hm : 1 ≤ m) {f : DRIntegrand r}
    (hmeas : Measurable fun x : EuclideanSpace ℝ (Fin r) × ℝ => f x.1 x.2)
    (hint : Integrable fun x : EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin m) => f x.1 ‖x.2‖)
    {g : EuclideanSpace ℝ (Fin r) → ℂ → ℂ} (hg : ∀ v (ρ : ℝ), 0 ≤ ρ → f v ρ = g v ((ρ : ℂ) ^ 2))
    {s : Finset ℂ} {h : ℂ → EuclideanSpace ℝ (Fin r) → ℂ → ℂ} (hh : ∀ d, h d ∈ InfHom r d)
    {R C : ℝ} (hR : 1 ≤ R) (hC : 0 ≤ C)
    (hb : ∀ v u, (v, u) ∈ infDomain r → R ≤ infSize v u →
      ‖g v u - ∑ d ∈ s, h d v u‖ ≤ C * infSize v u ^ (-(((r + m : ℕ) : ℝ) + 1)))
    {d : ℂ} (hd : d ∈ s) (hre : -((r + m : ℕ) : ℝ) ≤ d.re) :
    ∀ᵐ x : EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin m), h d x.1 ((‖x.2‖ : ℂ) ^ 2) = 0 := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have hrank : Module.finrank ℝ (EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin m)) = r + m := by
    simp
  have hlift : Measurable fun x : EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin m) =>
      (x.1, ‖x.2‖) := measurable_fst.prodMk measurable_snd.norm
  have hF := hmeas.comp hlift
  have hH := (hh d).2.2.2.comp hlift
  have hscale : ∀ (x : EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin m)) (t : ℝ), 0 < t →
      ((‖(t • x).2‖ : ℝ) : ℂ) ^ 2 = (t : ℂ) ^ 2 * (‖x.2‖ : ℂ) ^ 2 := fun x t ht => by
    rw [Prod.smul_snd, norm_smul, Real.norm_of_nonneg ht.le, ofReal_mul, mul_pow]
  -- points of the unit sphere are in the domain and have size at least one
  have hsph : ∀ ω : Metric.sphere
      (0 : EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin m)) 1,
      (ω.1.1, (‖ω.1.2‖ : ℂ) ^ 2) ∈ infDomain r ∧ 1 ≤ infSize ω.1.1 ((‖ω.1.2‖ : ℂ) ^ 2) := by
    intro ω
    have hn : max ‖ω.1.1‖ ‖ω.1.2‖ = 1 := by
      rw [← Prod.norm_def]; exact mem_sphere_zero_iff_norm.1 ω.2
    have h1 : 1 ≤ infSize ω.1.1 ((‖ω.1.2‖ : ℂ) ^ 2) := by
      refine Real.le_sqrt_of_sq_le ?_
      rw [norm_pow, norm_real, norm_norm]
      rcases max_choice ‖ω.1.1‖ ‖ω.1.2‖ with h | h <;> rw [h] at hn <;> rw [hn] <;>
        nlinarith [sq_nonneg ‖ω.1.1‖, sq_nonneg ‖ω.1.2‖]
    refine ⟨⟨fun h0 => ?_, Or.inl ?_⟩, h1⟩
    · have e1 : ω.1.1 = 0 := congrArg Prod.fst h0
      have e2 : (‖ω.1.2‖ : ℂ) ^ 2 = 0 := congrArg Prod.snd h0
      rw [e1, e2] at h1
      norm_num [infSize] at h1
    · simp only [← ofReal_pow, ofReal_re, ofReal_im]
      exact ⟨by positivity, trivial⟩
  have hsmul : ContinuousSMul ℝ (EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin m)) :=
    Prod.continuousSMul
  have hhaar : (volume : Measure (EuclideanSpace ℝ (Fin r) ×
      EuclideanSpace ℝ (Fin m))).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure volume volume
  have hpolar := lintegral_eq_lintegral_toSphere (volume :
    Measure (EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin m))) hF.eNorm
  have hfin := hint.2
  rw [HasFiniteIntegral] at hfin
  have hinner : Measurable fun ω : Metric.sphere
      (0 : EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin m)) 1 => ∫⁻ t in Ioi (0 : ℝ),
      ENNReal.ofReal (t ^ (Module.finrank ℝ
        (EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin m)) - 1)) *
        ‖f (t • ω.1).1 ‖(t • ω.1).2‖‖ₑ := by
    refine Measurable.lintegral_prod_right' (f := fun p : Metric.sphere
      (0 : EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin m)) 1 × ℝ => ENNReal.ofReal
      (p.2 ^ (Module.finrank ℝ (EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin m)) - 1)) *
        ‖f (p.2 • p.1.1).1 ‖(p.2 • p.1.1).2‖‖ₑ) ?_
    exact (measurable_snd.pow_const _).ennreal_ofReal.mul
      (hF.comp (continuous_snd.smul (continuous_subtype_val.comp continuous_fst)).measurable).eNorm
  have hae := ae_lt_top hinner (hpolar ▸ hfin).ne
  have hzero := lintegral_eq_lintegral_toSphere (volume :
    Measure (EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin m))) hH.eNorm
  have h0 : ∫⁻ x : EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin m),
      ‖h d x.1 ((‖x.2‖ : ℂ) ^ 2)‖ₑ = 0 := by
    refine hzero.trans ((lintegral_congr_ae ?_).trans lintegral_zero)
    filter_upwards [hae] with ω hω
    have hray : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (r + m - 1) *
        g (t • ω.1.1) ((t : ℂ) ^ 2 * (‖ω.1.2‖ : ℂ) ^ 2)) (Ioi 0) := by
      have hI : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (r + m - 1) *
          f (t • ω.1).1 ‖(t • ω.1).2‖) (Ioi 0) := by
        refine ⟨((measurable_ofReal.pow_const _).mul
          (hF.comp (continuous_id.smul continuous_const).measurable)).aestronglyMeasurable, ?_⟩
        rw [HasFiniteIntegral]
        refine lt_of_eq_of_lt (setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_) hω
        have ht' : (0 : ℝ) < t := ht
        simp only [eNorm_mul, hrank]
        rw [← ofReal_norm ((t : ℂ) ^ (r + m - 1)), norm_pow, norm_real,
          Real.norm_of_nonneg ht'.le]
      refine hI.congr_fun (fun t ht => ?_) measurableSet_Ioi
      simp only [hg _ _ (norm_nonneg _), hscale ω.1 t ht, Prod.smul_fst]
    have hz := infHom_eq_zero_of_ray (by omega) hh hR hC hb (hsph ω).1 (hsph ω).2 hray d hd hre
    refine (setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_).trans lintegral_zero
    simp only [Function.comp_apply, hscale ω.1 t ht, Prod.smul_fst]
    rw [(hh d).1 _ _ (hsph ω).1 t ht, hz]
    simp
  filter_upwards [(lintegral_eq_zero_iff hH.eNorm).1 h0] with x hx
  simpa using hx

/-- **[P0a.4.61c] Identity theorem step.** A homogeneous term with `h v (‖k‖²) = 0` for a dense set
of `k ∈ ℝᵐ`, `m ≥ 1`, vanishes on the ball `‖u‖ < ‖v‖² / 4`. -/
theorem infHom_eq_zero_on_ball {m : ℕ} (hm : 1 ≤ m) {d : ℂ}
    {h : EuclideanSpace ℝ (Fin r) → ℂ → ℂ} (hh : h ∈ InfHom r d) {v : EuclideanSpace ℝ (Fin r)}
    (hv : Dense {k : EuclideanSpace ℝ (Fin m) | h v ((‖k‖ : ℂ) ^ 2) = 0}) :
    ∀ u ∈ Metric.ball (0 : ℂ) (‖v‖ ^ 2 / 4), h v u = 0 := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  intro u hu
  have hpos : 0 < ‖v‖ ^ 2 / 4 := Metric.pos_of_mem_ball hu
  have hv0 : v ≠ 0 := by rintro rfl; simp at hpos
  have han := (hh.2.2.1 v hv0).analyticOnNhd Metric.isOpen_ball
  refine han.eqOn_zero_of_preconnected_of_frequently_eq_zero
    (convex_ball _ _).isPreconnected (Metric.mem_ball_self hpos) ?_ hu
  have hcont : Tendsto (fun k : EuclideanSpace ℝ (Fin m) => (‖k‖ : ℂ) ^ 2) (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Continuous fun k : EuclideanSpace ℝ (Fin m) => (‖k‖ : ℂ) ^ 2 := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with k hk
      simpa using hk
  refine hcont.frequently ?_
  have hd := hv.sdiff_singleton (0 : EuclideanSpace ℝ (Fin m))
  have := mem_closure_iff_frequently.1 (hd 0)
  rw [frequently_nhdsWithin_iff]
  exact this.mono fun k hk => ⟨hk.1, hk.2⟩

/-- **[P0a.4.61d] The gap above the critical degree:** finitely many degrees leave some
`a ∈ (D, D + 1]` with `Re d ≤ −a` for every `d` with `Re d < −D`. -/
theorem exists_gap (s : Finset ℂ) (D : ℝ) :
    ∃ a, D < a ∧ a ≤ D + 1 ∧ ∀ d ∈ s, d.re < -D → d.re ≤ -a := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨D + 1, by linarith, le_rfl, by simp⟩
  | insert e s _ ih =>
    obtain ⟨a, h1, h2, h3⟩ := ih
    by_cases he : e.re < -D
    · refine ⟨min a (-e.re), lt_min h1 (by linarith), (min_le_left _ _).trans h2,
        fun d hd hlt => ?_⟩
      rcases Finset.mem_insert.1 hd with rfl | hd
      · linarith [min_le_right a (-d.re)]
      · linarith [min_le_left a (-e.re), h3 d hd hlt]
    · refine ⟨a, h1, h2, fun d hd hlt => ?_⟩
      rcases Finset.mem_insert.1 hd with rfl | hd
      · exact absurd hlt he
      · exact h3 d hd hlt

/-- **[P0a.4.61] Integrable lift implies decay beyond the critical order (step B3).** An integrand
with a homogeneous expansion at infinity, continuous radial profiles and integrable lift to
`ℝʳ × ℝᵐ`, `m ≥ 1`, decays with some order `a > r + m` in the sense of [P0a.4.60]. -/
theorem exists_infDecay {r m : ℕ} (hm : 1 ≤ m) {f : DRIntegrand r} (hf : InfRegular r f)
    (hmeas : Measurable fun x : EuclideanSpace ℝ (Fin r) × ℝ => f x.1 x.2)
    (hadm : ∀ v, Nonempty (RadialAdmissible (f v)))
    (hint : Integrable fun x : EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin m) =>
      f x.1 ‖x.2‖) :
    ∃ a : ℝ, ((r + m : ℕ) : ℝ) < a ∧ InfDecay r f a := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  obtain ⟨g, hg, ⟨R₁, hR₁⟩, hexp⟩ := hf
  obtain ⟨S, hS, R, C, hR, hC, hb⟩ := hexp (((r + m : ℕ) : ℝ) + 1)
  obtain ⟨s, h, hh, hSs⟩ := infPoly_exists_sum hS
  simp only [hSs] at hb
  obtain ⟨a, ha, haN, hgap⟩ := exists_gap s ((r + m : ℕ) : ℝ)
  have ha0 : 0 ≤ a := (Nat.cast_nonneg _).trans ha.le
  choose K hK using fun d => (hh d).2.1
  -- the bound wherever the critical terms vanish
  have hbound : ∀ v u, (v, u) ∈ infDomain r → R ≤ infSize v u →
      (∀ d ∈ s, -((r + m : ℕ) : ℝ) ≤ d.re → h d v u = 0) →
      ‖g v u‖ ≤ (C + ∑ d ∈ s, |K d|) * infSize v u ^ (-a) := by
    intro v u hx hn hcrit
    have hn1 := hR.trans hn
    have hle : ∀ b : ℝ, b ≤ -a → infSize v u ^ b ≤ infSize v u ^ (-a) := fun b hb' =>
      Real.rpow_le_rpow_of_exponent_le hn1 hb'
    have hp : 0 ≤ infSize v u ^ (-a) := Real.rpow_nonneg (by linarith) _
    rw [add_mul, Finset.sum_mul]
    calc ‖g v u‖ = ‖(g v u - ∑ d ∈ s, h d v u) + ∑ d ∈ s, h d v u‖ := by rw [sub_add_cancel]
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add ((hb v u hx hn).trans
        (mul_le_mul_of_nonneg_left (hle _ (by linarith)) hC)) (norm_sum_le_of_le _ fun d hd => ?_))
    by_cases hre : -((r + m : ℕ) : ℝ) ≤ d.re
    · rw [hcrit d hd hre, norm_zero]; positivity
    · refine (hK d v u hx).trans (mul_le_mul (le_abs_self _) (hle _ (hgap d hd (not_le.1 hre)))
        (Real.rpow_nonneg (by linarith) _) (abs_nonneg _))
  have hcritae : ∀ᵐ v : EuclideanSpace ℝ (Fin r), ∀ᵐ k : EuclideanSpace ℝ (Fin m),
      ∀ d ∈ s, -((r + m : ℕ) : ℝ) ≤ d.re → h d v ((‖k‖ : ℂ) ^ 2) = 0 := by
    refine Measure.ae_ae_of_ae_prod (p := fun x : EuclideanSpace ℝ (Fin r) ×
      EuclideanSpace ℝ (Fin m) => ∀ d ∈ s, -((r + m : ℕ) : ℝ) ≤ d.re →
        h d x.1 ((‖x.2‖ : ℂ) ^ 2) = 0) ?_
    refine (Finset.eventually_all s).2 fun d hd => ?_
    by_cases hre : -((r + m : ℕ) : ℝ) ≤ d.re
    · filter_upwards [infHom_ae_eq_zero hm hmeas hint hg hh hR hC hb hd hre] with x hx _ using hx
    · exact Eventually.of_forall fun x h' => absurd h' hre
  have hC' : 0 ≤ C + ∑ d ∈ s, |K d| := add_nonneg hC (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  refine ⟨a, ha, g, hg, max R R₁, C + ∑ d ∈ s, |K d|, hR.trans (le_max_left _ _), hC', ?_⟩
  filter_upwards [hcritae] with v hv hRv
  have hRv' : R ≤ ‖v‖ := (le_max_left _ _).trans hRv
  have hv0 : 0 < ‖v‖ := by linarith
  have hdense := Measure.dense_of_ae hv
  refine ⟨hR₁ v ((le_max_right _ _).trans hRv), fun u hu => ?_, fun ρ hρ => ?_⟩
  · have hx : (v, u) ∈ infDomain r := mem_infDomain_of_norm_lt (by simpa using hu)
    refine (hbound v u hx (hRv'.trans (norm_le_infSize v u)) fun d hd hre => ?_).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hv0 (norm_le_infSize v u)
        (by linarith)) hC')
    exact infHom_eq_zero_on_ball hm (hh d) (hdense.mono fun k hk => by
      rw [mem_ofPred_eq] at hk ⊢; exact hk d hd hre) u hu
  · obtain ⟨k₀, hk₀⟩ := exists_norm_eq (EuclideanSpace ℝ (Fin m)) hρ.le
    by_contra hlt
    rw [not_le, ← hk₀] at hlt
    have hk₀' : 0 < ‖k₀‖ := hk₀ ▸ hρ
    have hc1 : ContinuousAt (fun k : EuclideanSpace ℝ (Fin m) => ‖f v ‖k‖‖) k₀ :=
      (((hadm v).some.cont.continuousAt (Ioi_mem_nhds hk₀')).comp
        (f := fun k : EuclideanSpace ℝ (Fin m) => ‖k‖) continuous_norm.continuousAt).norm
    have hsz : ∀ k : EuclideanSpace ℝ (Fin m), 0 < infSize v ((‖k‖ : ℂ) ^ 2) := fun k =>
      hv0.trans_le (norm_le_infSize v _)
    have hc2 : ContinuousAt (fun k : EuclideanSpace ℝ (Fin m) =>
        (C + ∑ d ∈ s, |K d|) * infSize v ((‖k‖ : ℂ) ^ 2) ^ (-a)) k₀ := by
      refine continuousAt_const.mul (ContinuousAt.rpow_const ?_ (Or.inl (hsz k₀).ne'))
      unfold infSize; fun_prop
    obtain ⟨k, hk1, hk2⟩ := hdense.inter_nhds_nonempty (hc2.eventually_lt hc1 hlt)
    have hx : (v, (‖k‖ : ℂ) ^ 2) ∈ infDomain r := by
      refine ⟨fun h0 => hv0.ne' (by rw [show v = 0 from congrArg Prod.fst h0, norm_zero]),
        Or.inl ?_⟩
      simp only [← ofReal_pow, ofReal_re, ofReal_im]
      exact ⟨by positivity, trivial⟩
    have := hbound v _ hx (hRv'.trans (norm_le_infSize v _)) hk1
    rw [← hg v _ (norm_nonneg k)] at this
    exact absurd hk2 (not_lt.2 this)

end DR

end DISFact
