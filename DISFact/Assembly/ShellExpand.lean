import Mathlib

/-!
# [R.15a.3.E.h2y29] Expansions in `1/√t` with odd coefficients of odd order

A function of `δ = 1/√t` and of parameters `p` in a compact set has an expansion up to `O(δ⁴)`, uniform
in `p`; the coefficients of odd order change sign under a map `σ` of the parameters (the reflection
`φ ↦ φ + π` of the angle). Such functions are closed under sums, products and inverses. The angle
average then has an expansion `G₀ + A/t + O(1/t²)`. No graph is imported.
-/

namespace DISFact.LF

open Filter Topology Asymptotics MeasureTheory Set

variable {X : Type*} [TopologicalSpace X]

/-- **[R.15a.3.E.h2y29a]** `δ → 0⁺`, uniformly on `K`. -/
def unifF (K : Set X) : Filter (ℝ × X) := 𝓝[>] (0 : ℝ) ×ˢ 𝓟 K

/-- **[R.15a.3.E.h2y29a]** A continuous function is bounded for small `δ`, uniformly on a compact set. -/
theorem isBigO_one_unifF {K : Set X} (hK : IsCompact K) {R : ℝ × X → ℝ} (hR : Continuous R) :
    R =O[unifF K] fun _ => (1 : ℝ) := by
  obtain ⟨C, hC⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod hK).exists_bound_of_continuousOn
    hR.continuousOn
  refine IsBigO.of_bound C ?_
  have h1 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ ∈ Icc (0 : ℝ) 1 := by
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with δ h using ⟨h.1.le, h.2.le⟩
  filter_upwards [h1.prod_inl (𝓟 K), (eventually_principal.2 fun x hx => hx : ∀ᶠ x in 𝓟 K, x ∈ K).prod_inr
    (𝓝[>] (0 : ℝ))] with x hx hx'
  simpa using hC x ⟨hx, hx'⟩

omit [TopologicalSpace X] in
/-- **[R.15a.3.E.h2y29a]** -/
theorem tendsto_fst_unifF (K : Set X) : Tendsto (fun x : ℝ × X => x.1) (unifF K) (𝓝 0) :=
  (tendsto_fst (f := 𝓝[>] (0 : ℝ)) (g := 𝓟 K)).mono_right nhdsWithin_le_nhds

/-- **[R.15a.3.E.h2y29b] The expansion** `f = a₀ + a₁δ + a₂δ² + a₃δ³ + O(δ⁴)`, uniform on `K`, with continuous
coefficients, even under `σ` for even order and odd for odd order. -/
def ParityExp (σ : X → X) (K : Set X) (f : ℝ → X → ℝ) (a₀ a₁ a₂ : X → ℝ) : Prop :=
  ∃ a₃ : X → ℝ, (Continuous a₀ ∧ Continuous a₁ ∧ Continuous a₂ ∧ Continuous a₃) ∧
    (∀ p, a₀ (σ p) = a₀ p ∧ a₁ (σ p) = -a₁ p ∧ a₂ (σ p) = a₂ p ∧ a₃ (σ p) = -a₃ p) ∧
    (fun x : ℝ × X => f x.1 x.2 - (a₀ x.2 + a₁ x.2 * x.1 + a₂ x.2 * x.1 ^ 2 + a₃ x.2 * x.1 ^ 3))
      =O[unifF K] fun x => x.1 ^ 4

variable {σ : X → X} {K : Set X} {f g : ℝ → X → ℝ} {a₀ a₁ a₂ b₀ b₁ b₂ : X → ℝ}

/-- **[R.15a.3.E.h2y29b]** A polynomial of degree `≤ 2` in `δ`. -/
theorem ParityExp.quadratic (h0 : Continuous a₀) (h1 : Continuous a₁) (h2 : Continuous a₂)
    (hp : ∀ p, a₀ (σ p) = a₀ p ∧ a₁ (σ p) = -a₁ p ∧ a₂ (σ p) = a₂ p)
    (hf : ∀ δ p, f δ p = a₀ p + a₁ p * δ + a₂ p * δ ^ 2) : ParityExp σ K f a₀ a₁ a₂ := by
  refine ⟨fun _ => 0, ⟨h0, h1, h2, continuous_const⟩, fun p => ⟨(hp p).1, (hp p).2.1, (hp p).2.2, by simp⟩, ?_⟩
  refine (isBigO_zero _ _).congr_left fun x => ?_
  rw [hf]; ring

/-- **[R.15a.3.E.h2y29b]** Boundedness of an expandable function. -/
theorem ParityExp.isBigO_one (hK : IsCompact K) (h : ParityExp σ K f a₀ a₁ a₂) :
    (fun x : ℝ × X => f x.1 x.2) =O[unifF K] fun _ => (1 : ℝ) := by
  obtain ⟨a₃, ⟨h0, h1, h2, h3⟩, -, h⟩ := h
  have hx4 := isBigO_one_unifF hK (R := fun x => x.1 ^ 4) (by fun_prop)
  have hA := isBigO_one_unifF hK
    (R := fun x => a₀ x.2 + a₁ x.2 * x.1 + a₂ x.2 * x.1 ^ 2 + a₃ x.2 * x.1 ^ 3) (by fun_prop)
  exact ((h.trans hx4).add hA).congr_left fun x => by ring

/-- **[R.15a.3.E.h2y29c]** Products. -/
theorem ParityExp.mul (hK : IsCompact K) (hf : ParityExp σ K f a₀ a₁ a₂) (hg : ParityExp σ K g b₀ b₁ b₂) :
    ParityExp σ K (fun δ p => f δ p * g δ p) (fun p => a₀ p * b₀ p) (fun p => a₀ p * b₁ p + a₁ p * b₀ p)
      (fun p => a₀ p * b₂ p + a₁ p * b₁ p + a₂ p * b₀ p) := by
  have hg1 := hg.isBigO_one hK
  obtain ⟨a₃, ⟨h0, h1, h2, h3⟩, hp, hf⟩ := hf
  obtain ⟨b₃, ⟨k0, k1, k2, k3⟩, hq, hg⟩ := hg
  refine ⟨fun p => a₀ p * b₃ p + a₁ p * b₂ p + a₂ p * b₁ p + a₃ p * b₀ p,
    ⟨by fun_prop, by fun_prop, by fun_prop, by fun_prop⟩, fun p => ?_, ?_⟩
  · obtain ⟨e0, e1, e2, e3⟩ := hp p
    obtain ⟨f0, f1, f2, f3⟩ := hq p
    simp only [e0, e1, e2, e3, f0, f1, f2, f3]
    exact ⟨trivial, by ring, by ring, by ring⟩
  · have hA := isBigO_one_unifF hK
      (R := fun x => a₀ x.2 + a₁ x.2 * x.1 + a₂ x.2 * x.1 ^ 2 + a₃ x.2 * x.1 ^ 3) (by fun_prop)
    have hR := isBigO_one_unifF hK (R := fun x => (a₁ x.2 * b₃ x.2 + a₂ x.2 * b₂ x.2 + a₃ x.2 * b₁ x.2) +
      (a₂ x.2 * b₃ x.2 + a₃ x.2 * b₂ x.2) * x.1 + a₃ x.2 * b₃ x.2 * x.1 ^ 2) (by fun_prop)
    have e1 := hf.mul hg1
    have e2 := hA.mul hg
    have e3 := hR.mul (isBigO_refl (fun x : ℝ × X => x.1 ^ 4) (unifF K))
    simp only [one_mul, mul_one] at e1 e2 e3
    exact ((e1.add e2).add e3).congr_left fun x => by ring

/-- **[R.15a.3.E.h2y29d]** The inverse, if the leading coefficient is a nonzero constant. -/
theorem ParityExp.inv (hK : IsCompact K) {d : ℝ} (hd : d ≠ 0) (hf : ParityExp σ K f (fun _ => d) a₁ a₂) :
    ParityExp σ K (fun δ p => (f δ p)⁻¹) (fun _ => d⁻¹) (fun p => -a₁ p / d ^ 2)
      (fun p => a₁ p ^ 2 / d ^ 3 - a₂ p / d ^ 2) := by
  obtain ⟨a₃, ⟨-, h1, h2, h3⟩, hp, hf⟩ := hf
  have hx4 := isBigO_one_unifF hK (R := fun x => x.1 ^ 3) (by fun_prop)
  have hlim : Tendsto (fun x : ℝ × X => f x.1 x.2) (unifF K) (𝓝 d) := by
    have hA := isBigO_one_unifF hK (R := fun x => a₁ x.2 + a₂ x.2 * x.1 + a₃ x.2 * x.1 ^ 2) (by fun_prop)
    have hxx := isBigO_refl (fun x : ℝ × X => x.1) (unifF K)
    have e1 : (fun x : ℝ × X => x.1 ^ 4) =O[unifF K] fun x => x.1 := by
      have := hx4.mul hxx
      simp only [one_mul] at this
      exact this.congr_left fun x => by ring
    have e2 := hA.mul hxx
    simp only [one_mul] at e2
    have e3 : (fun x : ℝ × X => f x.1 x.2 - d) =O[unifF K] fun x => x.1 :=
      ((hf.trans e1).add e2).congr_left fun x => by ring
    have := (e3.trans_tendsto (tendsto_fst_unifF K)).add_const d
    simpa using this
  have hinv := (hlim.inv₀ hd).isBigO_one ℝ
  have hne := hlim.eventually_ne hd
  refine ⟨fun p => -(a₃ p * d⁻¹ + a₂ p * (-a₁ p / d ^ 2) + a₁ p * (a₁ p ^ 2 / d ^ 3 - a₂ p / d ^ 2)) / d,
    ⟨by fun_prop, by fun_prop, by fun_prop, by fun_prop⟩, fun p => ?_, ?_⟩
  · obtain ⟨-, e1, e2, e3⟩ := hp p
    simp only [e1, e2, e3]
    exact ⟨trivial, by ring, by ring, by ring⟩
  · set b₁ : X → ℝ := fun p => -a₁ p / d ^ 2 with hb1
    set b₂ : X → ℝ := fun p => a₁ p ^ 2 / d ^ 3 - a₂ p / d ^ 2 with hb2
    set b₃ : X → ℝ := fun p => -(a₃ p * d⁻¹ + a₂ p * b₁ p + a₁ p * b₂ p) / d with hb3
    have k1 : Continuous b₁ := by fun_prop
    have k2 : Continuous b₂ := by fun_prop
    have k3 : Continuous b₃ := by fun_prop
    have hB := isBigO_one_unifF hK
      (R := fun x => d⁻¹ + b₁ x.2 * x.1 + b₂ x.2 * x.1 ^ 2 + b₃ x.2 * x.1 ^ 3) (by fun_prop)
    have hR := isBigO_one_unifF hK (R := fun x => (a₁ x.2 * b₃ x.2 + a₂ x.2 * b₂ x.2 + a₃ x.2 * b₁ x.2) +
      (a₂ x.2 * b₃ x.2 + a₃ x.2 * b₂ x.2) * x.1 + a₃ x.2 * b₃ x.2 * x.1 ^ 2) (by fun_prop)
    have e1 := hf.mul hB
    have e2 := hR.mul (isBigO_refl (fun x : ℝ × X => x.1 ^ 4) (unifF K))
    simp only [one_mul, mul_one] at e1 e2
    have e3 := ((e1.add e2).neg_left).mul hinv
    simp only [mul_one] at e3
    refine e3.congr' ?_ EventuallyEq.rfl
    filter_upwards [hne] with x hx
    have c1 : d * b₁ x.2 + a₁ x.2 * d⁻¹ = 0 := by simp only [hb1]; field_simp; ring
    have c2 : d * b₂ x.2 + a₁ x.2 * b₁ x.2 + a₂ x.2 * d⁻¹ = 0 := by
      simp only [hb1, hb2]; field_simp; ring
    have c3 : d * b₃ x.2 + a₁ x.2 * b₂ x.2 + a₂ x.2 * b₁ x.2 + a₃ x.2 * d⁻¹ = 0 := by
      simp only [hb3]; field_simp; ring
    have c0 : d * d⁻¹ = 1 := mul_inv_cancel₀ hd
    have hfi : f x.1 x.2 * (f x.1 x.2)⁻¹ = 1 := mul_inv_cancel₀ hx
    set F := f x.1 x.2
    set G := F⁻¹
    linear_combination -(d⁻¹ + b₁ x.2 * x.1 + b₂ x.2 * x.1 ^ 2 + b₃ x.2 * x.1 ^ 3) * hfi +
      G * c0 + G * x.1 * c1 + G * x.1 ^ 2 * c2 + G * x.1 ^ 3 * c3

/-! ### The angle average -/

/-- **[R.15a.3.E.h2y29e]** The parameters: the angle and the plus components `r`, `|rₙ| ≤ R`. -/
def rBox {ι : Type*} (R : ℝ) : Set (ι → ℝ) := {r | ∀ n, |r n| ≤ R}

/-- **[R.15a.3.E.h2y29e]** -/
theorem isCompact_rBox {ι : Type*} (R : ℝ) : IsCompact (rBox (ι := ι) R) := by
  have : rBox (ι := ι) R = Set.pi univ fun _ => Icc (-R) R := by
    ext r
    exact ⟨fun h n _ => abs_le.1 (h n), fun h n => abs_le.2 (h n trivial)⟩
  rw [this]
  exact isCompact_univ_pi fun _ => isCompact_Icc

/-- **[R.15a.3.E.h2y29e]** The reflection of the angle. -/
noncomputable def angleRefl {Y : Type*} (p : ℝ × Y) : ℝ × Y := (p.1 + Real.pi, p.2)

/-- **[R.15a.3.E.h2y29e]** An odd function averages to zero. -/
theorem integral_eq_zero_of_antiperiodic {h : ℝ → ℝ} (hc : Continuous h)
    (ho : ∀ φ, h (φ + Real.pi) = -h φ) : ∫ φ in (0 : ℝ)..(2 * Real.pi), h φ = 0 := by
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := Real.pi)
    (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]
  have h2 := intervalIntegral.integral_comp_add_right (a := 0) (b := Real.pi) h Real.pi
  rw [zero_add, ← two_mul] at h2
  rw [← h2]
  simp [ho]

/-- **[R.15a.3.E.h2y29f] The average of an expansion:** the odd orders drop out and the average is
`g + A(r)/t + O(1/t²)`, uniformly for `|rₙ| ≤ R`; the function is bounded there. -/
theorem ParityExp.average {ι : Type*} {R : ℝ} {f : ℝ → ℝ × (ι → ℝ) → ℝ} {a₀ a₁ a₂ : ℝ × (ι → ℝ) → ℝ}
    (h : ParityExp angleRefl (Icc 0 (2 * Real.pi) ×ˢ rBox R) f a₀ a₁ a₂)
    (hm : ∀ δ r, Measurable fun φ => f δ (φ, r)) {g : ℝ} {A : (ι → ℝ) → ℝ} (h0 : ∀ p, a₀ p = g)
    (h2 : ∀ r, (2 * Real.pi)⁻¹ * ∫ φ in (0 : ℝ)..(2 * Real.pi), a₂ (φ, r) = A r) :
    ∃ C T : ℝ, 0 ≤ C ∧ 1 ≤ T ∧ ∀ tt, T ≤ tt → ∀ r ∈ rBox R,
      (∀ φ ∈ Icc 0 (2 * Real.pi), |f (Real.sqrt tt)⁻¹ (φ, r)| ≤ C) ∧
      |(2 * Real.pi)⁻¹ * (∫ φ in (0 : ℝ)..(2 * Real.pi), f (Real.sqrt tt)⁻¹ (φ, r)) - g - A r / tt| ≤
        C / tt ^ 2 := by
  have hb := h.isBigO_one (isCompact_Icc.prod (isCompact_rBox R))
  obtain ⟨a₃, ⟨c0, c1, c2, c3⟩, hp, h⟩ := h
  obtain ⟨C₁, hC₁⟩ := hb.bound
  obtain ⟨C₂, hC₂⟩ := h.bound
  have hs : Tendsto (fun tt : ℝ => (Real.sqrt tt)⁻¹) atTop (𝓝[>] 0) :=
    tendsto_inv_atTop_nhdsGT_zero.comp Real.tendsto_sqrt_atTop
  obtain ⟨U, hU, V, hV, hUV⟩ := Filter.mem_prod_iff.1 (hC₁.and hC₂)
  obtain ⟨T, hT⟩ := eventually_atTop.1 (hs.eventually hU)
  have hpi := Real.pi_pos
  refine ⟨max C₁ C₂ ⊔ 0, max T 1, le_max_right _ _, le_max_right _ _, fun tt htt r hr => ?_⟩
  have ht1 : 1 ≤ tt := (le_max_right _ _).trans htt
  have hsq : (Real.sqrt tt)⁻¹ ^ 2 = 1 / tt := by rw [inv_pow, Real.sq_sqrt (by linarith), one_div]
  have hq : (Real.sqrt tt)⁻¹ ^ 4 = 1 / tt ^ 2 := by
    rw [show 4 = 2 * 2 from rfl, pow_mul, hsq, div_pow, one_pow]
  have key : ∀ φ ∈ Icc 0 (2 * Real.pi), _ := fun φ hφ =>
    hUV (Set.mk_mem_prod (hT tt ((le_max_left _ _).trans htt)) (hV (Set.mk_mem_prod hφ hr)))
  simp only [mem_ofPred_eq, norm_one, mul_one, Real.norm_eq_abs] at key
  set δ := (Real.sqrt tt)⁻¹
  have hfb : ∀ φ ∈ Icc 0 (2 * Real.pi), |f δ (φ, r)| ≤ C₁ := fun φ hφ => (key φ hφ).1
  refine ⟨fun φ hφ => (hfb φ hφ).trans ((le_max_left _ _).trans (le_max_left _ _)), ?_⟩
  have hfi : IntervalIntegrable (fun φ => f δ (φ, r)) volume 0 (2 * Real.pi) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity)]
    refine Measure.integrableOn_of_bounded (M := C₁)
      (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top) (hm δ r).aestronglyMeasurable ?_
    exact (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun φ hφ => hfb φ (Ioc_subset_Icc_self hφ))
  have cc : ∀ {a : ℝ × (ι → ℝ) → ℝ}, Continuous a → Continuous fun φ : ℝ => a (φ, r) :=
    fun ha => ha.comp (by fun_prop)
  have ii : ∀ {a : ℝ × (ι → ℝ) → ℝ}, Continuous a →
      IntervalIntegrable (fun φ : ℝ => a (φ, r)) volume 0 (2 * Real.pi) := fun ha =>
    (cc ha).intervalIntegrable _ _
  have z1 := integral_eq_zero_of_antiperiodic (cc c1) fun φ => (hp (φ, r)).2.1
  have z3 := integral_eq_zero_of_antiperiodic (cc c3) fun φ => (hp (φ, r)).2.2.2
  have hP : ∫ φ in (0 : ℝ)..(2 * Real.pi), (a₀ (φ, r) + a₁ (φ, r) * δ + a₂ (φ, r) * δ ^ 2 +
      a₃ (φ, r) * δ ^ 3) = 2 * Real.pi * g + (∫ φ in (0 : ℝ)..(2 * Real.pi), a₂ (φ, r)) * δ ^ 2 := by
    rw [intervalIntegral.integral_add (((ii c0).add ((ii c1).mul_const _)).add ((ii c2).mul_const _))
      ((ii c3).mul_const _), intervalIntegral.integral_add ((ii c0).add ((ii c1).mul_const _))
      ((ii c2).mul_const _), intervalIntegral.integral_add (ii c0) ((ii c1).mul_const _),
      intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const,
      intervalIntegral.integral_mul_const, z1, z3]
    simp [h0]
  have hPi : IntervalIntegrable (fun φ => a₀ (φ, r) + a₁ (φ, r) * δ + a₂ (φ, r) * δ ^ 2 +
      a₃ (φ, r) * δ ^ 3) volume 0 (2 * Real.pi) :=
    (((ii c0).add ((ii c1).mul_const _)).add ((ii c2).mul_const _)).add ((ii c3).mul_const _)
  have hd := intervalIntegral.integral_sub hfi hPi
  have hn := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 2 * Real.pi)
    (C := C₂ * |δ ^ 4|) (f := fun φ => f δ (φ, r) - (a₀ (φ, r) + a₁ (φ, r) * δ + a₂ (φ, r) * δ ^ 2 +
      a₃ (φ, r) * δ ^ 3)) fun φ hφ => by
        rw [uIoc_of_le (by positivity)] at hφ
        exact (key φ (Ioc_subset_Icc_self hφ)).2
  rw [hd, hP, sub_zero, abs_of_pos (by positivity : 0 < 2 * Real.pi), Real.norm_eq_abs] at hn
  rw [← h2 r]
  have e : (2 * Real.pi)⁻¹ * (∫ φ in (0 : ℝ)..(2 * Real.pi), f δ (φ, r)) - g -
      (2 * Real.pi)⁻¹ * (∫ φ in (0 : ℝ)..(2 * Real.pi), a₂ (φ, r)) / tt =
      (2 * Real.pi)⁻¹ * ((∫ φ in (0 : ℝ)..(2 * Real.pi), f δ (φ, r)) -
        (2 * Real.pi * g + (∫ φ in (0 : ℝ)..(2 * Real.pi), a₂ (φ, r)) * δ ^ 2)) := by
    rw [hsq]; field_simp; ring
  rw [e, abs_mul, abs_of_pos (by positivity : 0 < (2 * Real.pi)⁻¹)]
  calc _ ≤ (2 * Real.pi)⁻¹ * (C₂ * |δ ^ 4| * (2 * Real.pi)) := by gcongr
    _ = C₂ * (1 / tt ^ 2) := by rw [hq, abs_of_nonneg (by positivity)]; field_simp
    _ ≤ (max C₁ C₂ ⊔ 0) * (1 / tt ^ 2) := by
        gcongr; exact (le_max_right _ _).trans (le_max_left _ _)
    _ = _ := by ring

/-- **[R.15a.3.E.h2y29f]** The average of `c + ω·Q·ω` over the unit circle. -/
theorem average_quadratic (c p q s : ℝ) : (2 * Real.pi)⁻¹ * ∫ φ in (0 : ℝ)..(2 * Real.pi),
    (c + p * Real.cos φ ^ 2 + q * (Real.sin φ * Real.cos φ) + s * Real.sin φ ^ 2) = c + (p + s) / 2 := by
  have i : ∀ {h : ℝ → ℝ}, Continuous h → IntervalIntegrable h volume 0 (2 * Real.pi) :=
    fun h => h.intervalIntegrable _ _
  rw [intervalIntegral.integral_add (i (by fun_prop)) (i (by fun_prop)),
    intervalIntegral.integral_add (i (by fun_prop)) (i (by fun_prop)),
    intervalIntegral.integral_add (i (by fun_prop)) (i (by fun_prop)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_cos_sq, integral_sin_sq, integral_sin_mul_cos₁]
  simp
  have := Real.pi_ne_zero
  field_simp
  ring

end DISFact.LF
