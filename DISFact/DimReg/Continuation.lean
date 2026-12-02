import DISFact.DimReg.Radial

/-!
# Chapter 2 — Dimensional regularization: continuation by splitting at `ρ₀` (P0)

Blueprint step 3. The radial integral `∫₀^∞ r^{s−1} f(r) dr` is split at `r = ρ₀`. The IR piece
`∫₀^{ρ₀}` converges for `Re s` large and the UV piece `∫_{ρ₀}^∞` for `Re s` small. Each is continued
meromorphically by subtracting finitely many terms of an asymptotic power expansion of `f`
(at `0` and at `∞`), whose integrals are done in closed form:
`∫₀^{ρ₀} r^{s+α−1} dr = ρ₀^{s+α}/(s+α)` and `∫_{ρ₀}^∞ r^{s+α−1} dr = −ρ₀^{s+α}/(s+α)`.
The result does not depend on `ρ₀` or on the expansions used, and scaleless integrals vanish.

Values exactly at a pole `s + α = 0` are Lean's junk values (division by zero) and carry no
meaning.
-/

namespace DISFact.DR

open Complex MeasureTheory Set Filter Topology Asymptotics

/-- **[P0.d4] Finite power sum** `∑ c r^α` from a list of `(c, α)` pairs. -/
noncomputable def powerSum (L : List (ℂ × ℂ)) (r : ℝ) : ℂ :=
  (L.map fun t => t.1 * (r : ℂ) ^ t.2).sum

/-- **[P0.d5] Closed-form IR integral of a power sum:** `∑ c ρ₀^{s+α}/(s+α)`
(`= ∫₀^{ρ₀} r^{s−1} ∑ c r^α dr` where that converges). -/
noncomputable def powerSumIntegral (L : List (ℂ × ℂ)) (ρ₀ : ℝ) (s : ℂ) : ℂ :=
  (L.map fun t => t.1 * (ρ₀ : ℂ) ^ (s + t.2) / (s + t.2)).sum

/-- **[P0.d6] IR (small-`r`) asymptotic expansion** of `f` to order `order`:
`f(r) − ∑ c r^α = O(r^order)` as `r → 0⁺`. -/
structure IRExpansion (f : ℝ → ℂ) where
  /-- the terms `(c, α)` -/
  terms : List (ℂ × ℂ)
  /-- the order of the remainder -/
  order : ℝ
  /-- the remainder bound -/
  bound : (fun r => f r - powerSum terms r) =O[𝓝[>] 0] fun r => r ^ order

/-- **[P0.d7] UV (large-`r`) asymptotic expansion** of `f` to order `order`:
`f(r) − ∑ c r^α = O(r^{−order})` as `r → ∞`. -/
structure UVExpansion (f : ℝ → ℂ) where
  /-- the terms `(c, α)` -/
  terms : List (ℂ × ℂ)
  /-- the order of the remainder -/
  order : ℝ
  /-- the remainder bound -/
  bound : (fun r => f r - powerSum terms r) =O[atTop] fun r => r ^ (-order)

/-- **[P0.d8] Radially admissible integrand:** continuous on `(0, ∞)` with IR and UV power
expansions of every order. -/
structure RadialAdmissible (f : ℝ → ℂ) where
  /-- continuity away from the origin -/
  cont : ContinuousOn f (Ioi 0)
  /-- IR expansions -/
  ir : ℕ → IRExpansion f
  /-- `ir N` has order at least `N` -/
  ir_order : ∀ N : ℕ, (N : ℝ) ≤ (ir N).order
  /-- UV expansions -/
  uv : ℕ → UVExpansion f
  /-- `uv N` has order at least `N` -/
  uv_order : ∀ N : ℕ, (N : ℝ) ≤ (uv N).order

/-- **[P0.d9] Continued IR piece**
`∫₀^{ρ₀} r^{s−1}(f − ∑ c r^α) dr + ∑ c ρ₀^{s+α}/(s+α)`; valid for `Re s > −order`. -/
noncomputable def irPart {f : ℝ → ℂ} (E : IRExpansion f) (ρ₀ : ℝ) (s : ℂ) : ℂ :=
  (∫ r in (0 : ℝ)..ρ₀, (r : ℂ) ^ (s - 1) * (f r - powerSum E.terms r)) +
    powerSumIntegral E.terms ρ₀ s

/-- **[P0.d10] Continued UV piece**
`∫_{ρ₀}^∞ r^{s−1}(f − ∑ c r^α) dr − ∑ c ρ₀^{s+α}/(s+α)`; valid for `Re s < order`. -/
noncomputable def uvPart {f : ℝ → ℂ} (E : UVExpansion f) (ρ₀ : ℝ) (s : ℂ) : ℂ :=
  (∫ r in Ioi ρ₀, (r : ℂ) ^ (s - 1) * (f r - powerSum E.terms r)) -
    powerSumIntegral E.terms ρ₀ s

/-- **[P0.d11]** Expansion order used at `s`: large enough that both remainders are integrable. -/
noncomputable def cutoffOrder (s : ℂ) : ℕ := ⌈|s.re|⌉₊ + 1

/-- **[P0] Radial continuation** (the blueprint's split-at-`λ` definition, with `λ = ρ₀`):
the continued value of `∫₀^∞ r^{s−1} f(r) dr`. -/
noncomputable def radialDR {f : ℝ → ℂ} (A : RadialAdmissible f) (ρ₀ : ℝ) (s : ℂ) : ℂ :=
  irPart (A.ir (cutoffOrder s)) ρ₀ s + uvPart (A.uv (cutoffOrder s)) ρ₀ s

/-- **[P0.d12]** The exponents appearing in the expansions of `A`. -/
def RadialAdmissible.exponents {f : ℝ → ℂ} (A : RadialAdmissible f) : Set ℂ :=
  {α | ∃ N : ℕ, ∃ t ∈ (A.ir N).terms ++ (A.uv N).terms, t.2 = α}

/-- **[P0.d13]** Candidate poles of the continuation: `s` with `s + α = 0` for an exponent `α`. -/
def RadialAdmissible.poles {f : ℝ → ℂ} (A : RadialAdmissible f) : Set ℂ :=
  {s | ∃ α ∈ A.exponents, s + α = 0}

/-! ### Integrability of the remainders (auxiliary to P0.3–P0.7) -/

/-- **[P0.d4a]** `powerSum` of a cons. -/
@[simp] theorem powerSum_cons (t : ℂ × ℂ) (L : List (ℂ × ℂ)) (r : ℝ) :
    powerSum (t :: L) r = t.1 * (r : ℂ) ^ t.2 + powerSum L r := by
  simp [powerSum]

/-- **[P0.d4b]** `powerSum` of the empty list. -/
@[simp] theorem powerSum_nil (r : ℝ) : powerSum [] r = 0 := by simp [powerSum]

/-- **[P0.d5a]** `powerSumIntegral` of a cons. -/
@[simp] theorem powerSumIntegral_cons (t : ℂ × ℂ) (L : List (ℂ × ℂ)) (ρ : ℝ) (s : ℂ) :
    powerSumIntegral (t :: L) ρ s =
      t.1 * (ρ : ℂ) ^ (s + t.2) / (s + t.2) + powerSumIntegral L ρ s := by
  simp [powerSumIntegral]

/-- **[P0.d5b]** `powerSumIntegral` of the empty list. -/
@[simp] theorem powerSumIntegral_nil (ρ : ℝ) (s : ℂ) : powerSumIntegral [] ρ s = 0 := by
  simp [powerSumIntegral]

/-- **[P0.c1]** A power sum is continuous on `(0, ∞)`. -/
theorem continuousOn_powerSum (L : List (ℂ × ℂ)) : ContinuousOn (powerSum L) (Ioi 0) := by
  induction L with
  | nil =>
    rw [show powerSum [] = fun _ => 0 from funext powerSum_nil]
    exact continuousOn_const
  | cons t L ih =>
    rw [show powerSum (t :: L) = fun r : ℝ => t.1 * (r : ℂ) ^ t.2 + powerSum L r from
      funext (powerSum_cons t L)]
    refine ContinuousOn.add (continuousOn_const.mul fun r hr => ?_) ih
    exact (continuousAt_ofReal_cpow_const r t.2 (Or.inr (ne_of_gt hr))).continuousWithinAt

/-- **[P0.c2]** The weighted remainder `r^{s−1}(f − ∑ c r^α)` is continuous on `(0, ∞)`. -/
theorem continuousOn_remainder {f : ℝ → ℂ} (hf : ContinuousOn f (Ioi 0)) (L : List (ℂ × ℂ))
    (s : ℂ) : ContinuousOn (fun r : ℝ => (r : ℂ) ^ (s - 1) * (f r - powerSum L r)) (Ioi 0) := by
  refine ContinuousOn.mul (fun r hr => ?_) (hf.sub (continuousOn_powerSum L))
  exact (continuousAt_ofReal_cpow_const r _ (Or.inr (ne_of_gt hr))).continuousWithinAt

/-- **[P0.c3]** `r^a · c = O(r^{Re a})` along any filter containing `(0, ∞)`. -/
theorem cpow_mul_const_isBigO {l : Filter ℝ} (hl : Ioi (0 : ℝ) ∈ l) (a c : ℂ) :
    (fun r : ℝ => (r : ℂ) ^ a * c) =O[l] fun r : ℝ => r ^ a.re := by
  refine IsBigO.of_bound ‖c‖ ?_
  filter_upwards [hl] with r hr
  rw [norm_mul, norm_cpow_eq_rpow_re_of_pos hr, Real.norm_of_nonneg (Real.rpow_nonneg hr.le _)]
  ring_nf; rfl

/-- **[P0.c4]** The IR remainder is integrable at `0⁺` when `Re s + order > 0`. -/
theorem integrableAtFilter_ir {f : ℝ → ℂ} (hf : ContinuousOn f (Ioi 0)) (E : IRExpansion f)
    {s : ℂ} (hs : 0 < s.re + E.order) :
    IntegrableAtFilter (fun r : ℝ => (r : ℂ) ^ (s - 1) * (f r - powerSum E.terms r))
      (𝓝[>] 0) := by
  have hpos : Ioi (0 : ℝ) ∈ 𝓝[>] (0 : ℝ) := self_mem_nhdsWithin
  have h := (cpow_mul_const_isBigO hpos (s - 1) 1).mul E.bound
  simp only [mul_one] at h
  have h' : (fun r : ℝ => (r : ℂ) ^ (s - 1) * (f r - powerSum E.terms r)) =O[𝓝[>] 0]
      fun r : ℝ => r ^ (s.re - 1 + E.order) := by
    refine h.congr' (Eventually.of_forall fun _ => rfl) ?_
    filter_upwards [hpos] with r hr
    rw [Real.rpow_add hr]; simp
  refine h'.integrableAtFilter ⟨Ioi 0, hpos,
    (continuousOn_remainder hf _ s).aestronglyMeasurable measurableSet_Ioi⟩
    ⟨Ioo 0 1, Ioo_mem_nhdsGT one_pos,
      (intervalIntegral.integrableOn_Ioo_rpow_iff one_pos).mpr (by linarith)⟩

/-- **[P0.c5]** The UV remainder is integrable at `∞` when `Re s < order`. -/
theorem integrableAtFilter_uv {f : ℝ → ℂ} (hf : ContinuousOn f (Ioi 0)) (E : UVExpansion f)
    {s : ℂ} (hs : s.re < E.order) :
    IntegrableAtFilter (fun r : ℝ => (r : ℂ) ^ (s - 1) * (f r - powerSum E.terms r)) atTop := by
  have hpos : Ioi (0 : ℝ) ∈ (atTop : Filter ℝ) := Ioi_mem_atTop 0
  have h := (cpow_mul_const_isBigO hpos (s - 1) 1).mul E.bound
  simp only [mul_one] at h
  have h' : (fun r : ℝ => (r : ℂ) ^ (s - 1) * (f r - powerSum E.terms r)) =O[atTop]
      fun r : ℝ => r ^ (s.re - 1 - E.order) := by
    refine h.congr' (Eventually.of_forall fun _ => rfl) ?_
    filter_upwards [hpos] with r hr
    rw [sub_eq_add_neg (s.re - 1), Real.rpow_add hr]; simp
  refine h'.integrableAtFilter ⟨Ioi 0, hpos,
    (continuousOn_remainder hf _ s).aestronglyMeasurable measurableSet_Ioi⟩
    ⟨Ioi 1, Ioi_mem_atTop 1, (integrableOn_Ioi_rpow_iff one_pos).mpr (by linarith)⟩

/-- **[P0.c6]** The IR remainder is interval integrable on `[0, ρ]`. -/
theorem intervalIntegrable_ir {f : ℝ → ℂ} (hf : ContinuousOn f (Ioi 0)) (E : IRExpansion f)
    {s : ℂ} (hs : 0 < s.re + E.order) {ρ : ℝ} (hρ : 0 < ρ) :
    IntervalIntegrable (fun r : ℝ => (r : ℂ) ^ (s - 1) * (f r - powerSum E.terms r))
      volume 0 ρ := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hρ.le]
  obtain ⟨t, ht, hint⟩ := integrableAtFilter_ir hf E hs
  obtain ⟨u, hu, hut⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp ht
  set m := min u ρ with hm
  have hm0 : 0 < m := lt_min hu hρ
  have h1 : IntegrableOn _ (Ioo 0 m) := hint.mono_set
    ((Ioo_subset_Ioo_right (min_le_left u ρ)).trans hut)
  have h2 : IntegrableOn (fun r : ℝ => (r : ℂ) ^ (s - 1) * (f r - powerSum E.terms r))
      (Icc (m / 2) ρ) :=
    ((continuousOn_remainder hf _ s).mono fun x hx =>
      (show (0 : ℝ) < x from by have := hx.1; linarith)).integrableOn_compact'
      isCompact_Icc measurableSet_Icc
  refine (h1.union h2).mono_set fun x hx => ?_
  by_cases hx' : x < m
  · exact Or.inl ⟨hx.1, hx'⟩
  · exact Or.inr ⟨by linarith [not_lt.mp hx'], hx.2.le⟩

/-- **[P0.c7]** The UV remainder is integrable on `(ρ, ∞)`. -/
theorem integrableOn_uv {f : ℝ → ℂ} (hf : ContinuousOn f (Ioi 0)) (E : UVExpansion f)
    {s : ℂ} (hs : s.re < E.order) {ρ : ℝ} (hρ : 0 < ρ) :
    IntegrableOn (fun r : ℝ => (r : ℂ) ^ (s - 1) * (f r - powerSum E.terms r)) (Ioi ρ) := by
  have hc := continuousOn_remainder hf E.terms s
  rw [integrableOn_Ioi_iff_integrableAtFilter_atTop_nhdsWithin]
  refine ⟨integrableAtFilter_uv hf E hs, ?_, hc.locallyIntegrableOn measurableSet_Ioi |>.mono_set
    (Ioi_subset_Ioi hρ.le)⟩
  exact (hc.integrableAt_nhdsWithin measurableSet_Ioi (show ρ ∈ Ioi (0 : ℝ) from hρ)).filter_mono
    (nhdsWithin_mono _ (Ioi_subset_Ioi hρ.le))

/-- **[P0.c8]** Integral of a power sum against `r^{s−1}` on `[ρ₁, ρ₀] ⊂ (0, ∞)`. -/
theorem integral_powerSum (L : List (ℂ × ℂ)) {ρ₀ ρ₁ : ℝ} (h₀ : 0 < ρ₀) (h₁ : 0 < ρ₁) {s : ℂ}
    (hs : ∀ t ∈ L, s + t.2 ≠ 0) :
    ∫ r in ρ₁..ρ₀, (r : ℂ) ^ (s - 1) * powerSum L r =
      powerSumIntegral L ρ₀ s - powerSumIntegral L ρ₁ s := by
  have hnz : (0 : ℝ) ∉ uIcc ρ₁ ρ₀ := by
    rw [mem_uIcc]; push Not; constructor <;> intro h <;> linarith
  have hpos : ∀ r ∈ uIcc ρ₁ ρ₀, 0 < r := fun r hr => by
    rcases mem_uIcc.mp hr with h | h <;> linarith [h.1]
  have hcont : ∀ L' : List (ℂ × ℂ), IntervalIntegrable
      (fun r : ℝ => (r : ℂ) ^ (s - 1) * powerSum L' r) volume ρ₁ ρ₀ := fun L' =>
    (ContinuousOn.mul (fun r hr => (continuousAt_ofReal_cpow_const r _
      (Or.inr (hpos r hr).ne')).continuousWithinAt)
      ((continuousOn_powerSum L').mono fun r hr => hpos r hr)).intervalIntegrable
  induction L with
  | nil => simp
  | cons t L ih =>
    have ht := hs t (by simp)
    have hL : ∀ t ∈ L, s + t.2 ≠ 0 := fun t' ht' => hs t' (by simp [ht'])
    have hterm : IntervalIntegrable (fun r : ℝ => (r : ℂ) ^ (s - 1) * (t.1 * (r : ℂ) ^ t.2))
        volume ρ₁ ρ₀ := by simpa using hcont [t]
    have e : ∫ r in ρ₁..ρ₀, (r : ℂ) ^ (s - 1) * (t.1 * (r : ℂ) ^ t.2) =
        t.1 * (((ρ₀ : ℂ) ^ (s + t.2) - (ρ₁ : ℂ) ^ (s + t.2)) / (s + t.2)) := by
      rw [intervalIntegral.integral_congr (g := fun r : ℝ => t.1 * (r : ℂ) ^ (s + t.2 - 1))
        fun r hr => ?_]
      · rw [intervalIntegral.integral_const_mul, integral_cpow (Or.inr ⟨?_, hnz⟩)]
        · ring_nf
        · intro h; apply ht; linear_combination h
      · have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast (hpos r hr).ne'
        simp only
        rw [show s + t.2 - 1 = (s - 1) + t.2 by ring, cpow_add _ _ hr0]; ring
    simp only [powerSum_cons, mul_add, powerSumIntegral_cons]
    rw [intervalIntegral.integral_add hterm (hcont L), e, ih hL]
    ring

/-! ### Uniqueness of power asymptotics (auxiliary to P0.3, P0.5–P0.7) -/

/-- **[P0.u1]** If `c r^β = O(r^m)` at `0⁺` with `Re β < m`, then `c = 0`. -/
theorem cpow_isBigO_nhdsGT_zero {β c : ℂ} {m : ℝ} (hβ : β.re < m)
    (h : (fun r : ℝ => c * (r : ℂ) ^ β) =O[𝓝[>] 0] fun r : ℝ => r ^ m) : c = 0 := by
  by_contra hc
  obtain ⟨C, hC⟩ := h.bound
  have hδ : 0 < m - β.re := by linarith
  have ht : Tendsto (fun r : ℝ => C * r ^ (m - β.re)) (𝓝[>] 0) (𝓝 0) := by
    have := ((Real.continuousAt_rpow_const 0 (m - β.re) (Or.inr hδ.le)).tendsto).const_mul C
    rw [Real.zero_rpow hδ.ne', mul_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hc' : 0 < ‖c‖ := norm_pos_iff.mpr hc
  obtain ⟨r, hr1, hr2, hr3⟩ :=
    (hC.and ((ht.eventually (gt_mem_nhds hc')).and self_mem_nhdsWithin)).exists
  have hr : (0 : ℝ) < r := hr3
  rw [norm_mul, norm_cpow_eq_rpow_re_of_pos hr, Real.norm_of_nonneg (Real.rpow_nonneg hr.le _)]
    at hr1
  have hpow : r ^ m = r ^ β.re * r ^ (m - β.re) := by
    rw [← Real.rpow_add hr]; ring_nf
  have hpos : 0 < r ^ β.re := Real.rpow_pos_of_pos hr _
  rw [hpow] at hr1
  have e : C * (r ^ β.re * r ^ (m - β.re)) = (C * r ^ (m - β.re)) * r ^ β.re := by ring
  rw [e] at hr1
  have := le_of_mul_le_mul_right hr1 hpos
  linarith

/-- **[P0.u2]** Scaling of a complex power: `(λ r)^β = λ^β r^β` for `λ, r ≥ 0`. -/
theorem ofReal_mul_cpow {l r : ℝ} (hl : 0 ≤ l) (hr : 0 ≤ r) (β : ℂ) :
    ((l * r : ℝ) : ℂ) ^ β = (l : ℂ) ^ β * (r : ℂ) ^ β := by
  rw [ofReal_mul, mul_cpow_ofReal_nonneg hl hr]

/-- **[P0.u3]** For finitely many exponents `β ≠ β₁` there is `λ ∈ (0, 1)` separating `λ^β` from
`λ^{β₁}`. -/
theorem exists_separating_scale (S : Finset ℂ) (β₁ : ℂ) (hS : β₁ ∉ S) :
    ∃ l : ℝ, 0 < l ∧ ∀ β ∈ S, (l : ℂ) ^ β ≠ (l : ℂ) ^ β₁ := by
  set D : ℝ := 1 + ∑ β ∈ S, ‖β - β₁‖ with hD
  have hD1 : 1 ≤ D := by
    have : 0 ≤ ∑ β ∈ S, ‖β - β₁‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
    linarith
  set t : ℝ := 1 / D with ht
  have ht0 : 0 < t := by positivity
  refine ⟨Real.exp (-t), Real.exp_pos _, fun β hβ heq => ?_⟩
  have hlog : ∀ γ : ℂ, ((Real.exp (-t) : ℝ) : ℂ) ^ γ = Complex.exp (-t * γ) := by
    intro γ
    rw [cpow_def_of_ne_zero (by exact_mod_cast (Real.exp_pos _).ne'), ← ofReal_log
      (Real.exp_pos _).le, Real.log_exp]
    push_cast; ring_nf
  rw [hlog, hlog, Complex.exp_eq_exp_iff_exists_int] at heq
  obtain ⟨n, hn⟩ := heq
  have hβne : β ≠ β₁ := fun h => hS (h ▸ hβ)
  have hle : ‖β - β₁‖ ≤ D - 1 := by
    have := Finset.single_le_sum (f := fun β => ‖β - β₁‖) (fun _ _ => norm_nonneg _) hβ
    linarith
  -- `t (β₁ − β) = 2π i n`
  have hkey : (t : ℂ) * (β₁ - β) = n * (2 * Real.pi * I) := by linear_combination hn
  have hnorm : t * ‖β - β₁‖ = |(n : ℝ)| * (2 * Real.pi) := by
    have := congrArg norm hkey
    rw [norm_mul, norm_mul, norm_mul, norm_real, Real.norm_of_nonneg ht0.le, norm_sub_rev,
      norm_intCast, norm_I, mul_one, norm_mul, norm_real, Real.norm_of_nonneg Real.pi_pos.le]
      at this
    simpa [mul_assoc] using this
  have hsmall : t * ‖β - β₁‖ < 1 := by
    rw [ht, one_div, inv_mul_lt_iff₀ (by linarith)]
    linarith
  have hn0 : n = 0 := by
    by_contra hn0
    have : (1 : ℝ) ≤ |(n : ℝ)| := by
      rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hn0
    nlinarith [Real.pi_gt_three]
  rw [hn0] at hkey
  simp only [Int.cast_zero, zero_mul, mul_eq_zero, ofReal_eq_zero, ht0.ne', false_or,
    sub_eq_zero] at hkey
  exact hβne hkey.symm

/-- **[P0.u4] Uniqueness of power asymptotics at `0⁺`.** If `∑_{β∈S} c_β r^β = O(r^m)` with
distinct exponents of real part `< m`, all coefficients vanish. -/
theorem cpowSum_isBigO_nhdsGT_zero (S : Finset ℂ) {m : ℝ} (hS : ∀ β ∈ S, β.re < m) (c : ℂ → ℂ)
    (h : (fun r : ℝ => ∑ β ∈ S, c β * (r : ℂ) ^ β) =O[𝓝[>] 0] fun r : ℝ => r ^ m) :
    ∀ β ∈ S, c β = 0 := by
  induction S using Finset.induction_on generalizing c with
  | empty => simp
  | insert β₁ S hβ₁ ih =>
    have hS' : ∀ β ∈ S, β.re < m := fun β hβ => hS β (Finset.mem_insert_of_mem hβ)
    obtain ⟨l, hl, hsep⟩ := exists_separating_scale S β₁ hβ₁
    set Q := fun r : ℝ => ∑ β ∈ insert β₁ S, c β * (r : ℂ) ^ β with hQ
    have hpos : Ioi (0 : ℝ) ∈ 𝓝[>] (0 : ℝ) := self_mem_nhdsWithin
    -- `Q(l r) = O(r^m)`
    have htend : Tendsto (fun r : ℝ => l * r) (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have := ((continuous_const_mul l).tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
        simpa using this
      · filter_upwards [hpos] with r hr using mul_pos hl hr
    have hQl : (fun r : ℝ => Q (l * r)) =O[𝓝[>] 0] fun r : ℝ => r ^ m := by
      refine (h.comp_tendsto htend).trans ?_
      refine IsBigO.of_bound (l ^ m) ?_
      filter_upwards [hpos] with r hr
      simp only [Function.comp]
      rw [Real.mul_rpow hl.le hr.le, norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg hl.le _)]
    have hdiff := hQl.sub (h.const_mul_left ((l : ℂ) ^ β₁))
    have hS0 := ih hS' (fun β => c β * ((l : ℂ) ^ β - (l : ℂ) ^ β₁)) (hdiff.congr' ?_
      (Eventually.of_forall fun _ => rfl))
    · have hc : ∀ β ∈ S, c β = 0 := fun β hβ =>
        (mul_eq_zero.mp (hS0 β hβ)).resolve_right (sub_ne_zero.mpr (hsep β hβ))
      have hone : (fun r : ℝ => c β₁ * (r : ℂ) ^ β₁) =O[𝓝[>] 0] fun r : ℝ => r ^ m := by
        refine h.congr' (Eventually.of_forall fun r => ?_) (Eventually.of_forall fun _ => rfl)
        simp only [hQ]
        rw [Finset.sum_insert hβ₁, Finset.sum_eq_zero (fun β hβ => by rw [hc β hβ, zero_mul]),
          add_zero]
      have h₁ := cpow_isBigO_nhdsGT_zero (hS β₁ (Finset.mem_insert_self _ _)) hone
      intro β hβ
      rcases Finset.mem_insert.mp hβ with rfl | hβ
      · exact h₁
      · exact hc β hβ
    · filter_upwards [hpos] with r hr
      simp only [hQ, Finset.sum_insert hβ₁, ofReal_mul_cpow hl.le hr.le]
      have e : ∑ β ∈ S, c β * ((l : ℂ) ^ β - (l : ℂ) ^ β₁) * (r : ℂ) ^ β =
          ∑ β ∈ S, c β * ((l : ℂ) ^ β * (r : ℂ) ^ β) -
            (l : ℂ) ^ β₁ * ∑ β ∈ S, c β * (r : ℂ) ^ β := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun _ _ => by ring
      rw [e]; ring

/-- **[P0.u5] Uniqueness of power sums, abstract form.** Let `P` be a property of functions on
`(0, ∞)` closed under differences, scalar multiples, rescaling `r ↦ l r` (`l > 0`) and
change off `(0, ∞)`, such that no non-zero single power `a r^γ` (`γ ∈ S`) has it. Then a power sum
over `S` with property `P` has all coefficients zero. -/
theorem cpowSum_unique (P : (ℝ → ℂ) → Prop)
    (hsub : ∀ f g, P f → P g → P (f - g)) (hsmul : ∀ (a : ℂ) f, P f → P (fun r => a * f r))
    (hscale : ∀ l : ℝ, 0 < l → ∀ f, P f → P (fun r => f (l * r)))
    (hcongr : ∀ f g, P f → EqOn f g (Ioi 0) → P g)
    (S : Finset ℂ) (hbase : ∀ γ ∈ S, ∀ a : ℂ, P (fun r : ℝ => a * (r : ℂ) ^ γ) → a = 0)
    (c : ℂ → ℂ) (h : P fun r : ℝ => ∑ γ ∈ S, c γ * (r : ℂ) ^ γ) : ∀ γ ∈ S, c γ = 0 := by
  induction S using Finset.induction_on generalizing c with
  | empty => simp
  | insert γ₁ S hγ₁ ih =>
    have hbase' : ∀ γ ∈ S, ∀ a : ℂ, P (fun r : ℝ => a * (r : ℂ) ^ γ) → a = 0 :=
      fun γ hγ => hbase γ (Finset.mem_insert_of_mem hγ)
    obtain ⟨l, hl, hsep⟩ := exists_separating_scale S γ₁ hγ₁
    have hdiff := hsub _ _ (hscale l hl _ h) (hsmul ((l : ℂ) ^ γ₁) _ h)
    have hS := ih hbase' (fun γ => c γ * ((l : ℂ) ^ γ - (l : ℂ) ^ γ₁)) (hcongr _ _ hdiff
      fun r (hr : 0 < r) => by
        simp only [Pi.sub_apply, Finset.sum_insert hγ₁, ofReal_mul_cpow hl.le hr.le]
        have e : ∑ γ ∈ S, c γ * ((l : ℂ) ^ γ - (l : ℂ) ^ γ₁) * (r : ℂ) ^ γ =
            ∑ γ ∈ S, c γ * ((l : ℂ) ^ γ * (r : ℂ) ^ γ) -
              (l : ℂ) ^ γ₁ * ∑ γ ∈ S, c γ * (r : ℂ) ^ γ := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun _ _ => by ring
        rw [e]; ring)
    have hc : ∀ γ ∈ S, c γ = 0 := fun γ hγ =>
      (mul_eq_zero.mp (hS γ hγ)).resolve_right (sub_ne_zero.mpr (hsep γ hγ))
    have h₁ := hbase γ₁ (Finset.mem_insert_self _ _) (c γ₁) (hcongr _ _ h fun r _ => by
      rw [Finset.sum_insert hγ₁, Finset.sum_eq_zero (fun γ hγ => by rw [hc γ hγ, zero_mul]),
        add_zero])
    intro γ hγ
    rcases Finset.mem_insert.mp hγ with rfl | hγ
    · exact h₁
    · exact hc γ hγ

/-- **[P0.u6]** Power sums `∑ c_γ r^γ` with `Re γ ≤ −1` that are integrable near `0⁺` vanish. -/
theorem cpowSum_integrable_zero (S : Finset ℂ) (hS : ∀ γ ∈ S, γ.re ≤ -1) (c : ℂ → ℂ) {ε : ℝ}
    (hε : 0 < ε)
    (h : IntervalIntegrable (fun r : ℝ => ∑ γ ∈ S, c γ * (r : ℂ) ^ γ) volume 0 ε) :
    ∀ γ ∈ S, c γ = 0 := by
  refine cpowSum_unique (fun g => ∃ ε > 0, IntervalIntegrable g volume 0 ε) ?_ ?_ ?_ ?_ S ?_ c
    ⟨ε, hε, h⟩
  · rintro f g ⟨ε₁, h₁, hf⟩ ⟨ε₂, h₂, hg⟩
    refine ⟨min ε₁ ε₂, lt_min h₁ h₂, ?_⟩
    have s1 : uIcc 0 (min ε₁ ε₂) ⊆ uIcc 0 ε₁ := by
      rw [uIcc_of_le (le_min h₁.le h₂.le), uIcc_of_le h₁.le]
      exact Icc_subset_Icc le_rfl (min_le_left _ _)
    have s2 : uIcc 0 (min ε₁ ε₂) ⊆ uIcc 0 ε₂ := by
      rw [uIcc_of_le (le_min h₁.le h₂.le), uIcc_of_le h₂.le]
      exact Icc_subset_Icc le_rfl (min_le_right _ _)
    exact (hf.mono_set s1).sub (hg.mono_set s2)
  · rintro a f ⟨ε₁, h₁, hf⟩
    exact ⟨ε₁, h₁, hf.const_mul a⟩
  · rintro l hl f ⟨ε₁, h₁, hf⟩
    refine ⟨ε₁ / l, div_pos h₁ hl, ?_⟩
    have := hf.comp_mul_left (c := l)
    simpa using this
  · rintro f g ⟨ε₁, h₁, hf⟩ hfg
    refine ⟨ε₁, h₁, ?_⟩
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le h₁.le] at hf ⊢
    exact hf.congr_fun (fun r hr => hfg hr.1) measurableSet_Ioo
  · rintro γ hγ a ⟨ε₁, h₁, ha⟩
    by_contra hne
    have h' : IntervalIntegrable (fun r : ℝ => (r : ℂ) ^ γ) volume 0 ε₁ := by
      have := ha.const_mul a⁻¹
      refine this.congr fun r _ => ?_
      simp [← mul_assoc, inv_mul_cancel₀ hne]
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le h₁.le] at h'
    have hn : IntegrableOn (fun r : ℝ => ‖(r : ℂ) ^ γ‖) (Ioo 0 ε₁) := h'.norm
    have : IntegrableOn (fun r : ℝ => r ^ γ.re) (Ioo 0 ε₁) :=
      hn.congr_fun (fun r hr => norm_cpow_eq_rpow_re_of_pos hr.1 γ) measurableSet_Ioo
    have := (intervalIntegral.integrableOn_Ioo_rpow_iff h₁).mp this
    linarith [hS γ hγ]

/-- **[P0.u7]** Power sums `∑ c_γ r^γ` with `Re γ ≥ −1` that are integrable near `∞` vanish. -/
theorem cpowSum_integrable_atTop_zero (S : Finset ℂ) (hS : ∀ γ ∈ S, -1 ≤ γ.re) (c : ℂ → ℂ)
    {R : ℝ} (hR : 0 < R)
    (h : IntegrableOn (fun r : ℝ => ∑ γ ∈ S, c γ * (r : ℂ) ^ γ) (Ioi R)) :
    ∀ γ ∈ S, c γ = 0 := by
  refine cpowSum_unique (fun g => ∃ R > 0, IntegrableOn g (Ioi R)) ?_ ?_ ?_ ?_ S ?_ c
    ⟨R, hR, h⟩
  · rintro f g ⟨R₁, h₁, hf⟩ ⟨R₂, h₂, hg⟩
    refine ⟨max R₁ R₂, lt_max_of_lt_left h₁, ?_⟩
    exact (hf.mono_set (Ioi_subset_Ioi (le_max_left _ _))).sub
      (hg.mono_set (Ioi_subset_Ioi (le_max_right _ _)))
  · rintro a f ⟨R₁, h₁, hf⟩
    exact ⟨R₁, h₁, hf.const_mul a⟩
  · rintro l hl f ⟨R₁, h₁, hf⟩
    refine ⟨R₁ / l, div_pos h₁ hl, ?_⟩
    rw [integrableOn_Ioi_comp_mul_left_iff f _ hl, mul_div_cancel₀ _ hl.ne']
    exact hf
  · rintro f g ⟨R₁, h₁, hf⟩ hfg
    exact ⟨R₁, h₁, hf.congr_fun (fun r (hr : R₁ < r) => hfg (h₁.trans hr)) measurableSet_Ioi⟩
  · rintro γ hγ a ⟨R₁, h₁, ha⟩
    by_contra hne
    have h' : IntegrableOn (fun r : ℝ => (r : ℂ) ^ γ) (Ioi R₁) := by
      have : IntegrableOn (fun x : ℝ => a⁻¹ * (a * (x : ℂ) ^ γ)) (Ioi R₁) := ha.const_mul a⁻¹
      refine this.congr_fun (fun r _ => ?_) measurableSet_Ioi
      simp only [← mul_assoc, inv_mul_cancel₀ hne, one_mul]
    have := (integrableOn_Ioi_cpow_iff h₁).mp h'
    linarith [hS γ hγ]

/-! ### Grouping a power sum by exponent -/

/-- **[P0.g1]** Total coefficient of the exponent `β` in a list of terms. -/
noncomputable def coefOf (L : List (ℂ × ℂ)) (β : ℂ) : ℂ :=
  open Classical in (L.map fun t => if t.2 = β then t.1 else 0).sum

/-- **[P0.g2]** Grouping a sum `∑ c φ(α)` by exponents, over any finset containing them. -/
theorem sum_map_eq_sum_coefOf (L : List (ℂ × ℂ)) (T : Finset ℂ) (hT : ∀ t ∈ L, t.2 ∈ T)
    (φ : ℂ → ℂ) : (L.map fun t => t.1 * φ t.2).sum = ∑ β ∈ T, coefOf L β * φ β := by
  classical
  induction L with
  | nil => simp [coefOf]
  | cons t L ih =>
    have hL : ∀ t ∈ L, t.2 ∈ T := fun t' ht' => hT t' (by simp [ht'])
    have ht : t.2 ∈ T := hT t (by simp)
    have hc : ∀ β, coefOf (t :: L) β = (if t.2 = β then t.1 else 0) + coefOf L β := by
      intro β; simp [coefOf]
    simp only [List.map_cons, List.sum_cons, hc, add_mul, Finset.sum_add_distrib, ih hL]
    congr 1
    simp only [ite_mul, zero_mul]
    rw [Finset.sum_ite_eq]; simp [ht]

/-- **[P0.g3]** A power sum, grouped. -/
theorem powerSum_eq_sum_coefOf (L : List (ℂ × ℂ)) (r : ℝ) :
    powerSum L r = ∑ β ∈ (L.map Prod.snd).toFinset, coefOf L β * (r : ℂ) ^ β :=
  sum_map_eq_sum_coefOf L _ (fun t ht => by simpa using ⟨t.1, ht⟩) _

/-- **[P0.g4]** A power-sum integral, grouped. -/
theorem powerSumIntegral_eq_sum_coefOf (L : List (ℂ × ℂ)) (ρ : ℝ) (s : ℂ) :
    powerSumIntegral L ρ s = ∑ β ∈ (L.map Prod.snd).toFinset,
      coefOf L β * ((ρ : ℂ) ^ (s + β) / (s + β)) := by
  rw [← sum_map_eq_sum_coefOf L _ (fun t ht => by simpa using ⟨t.1, ht⟩)]
  simp only [powerSumIntegral, mul_div_assoc]

/-- **[P0.g5]** `∫₀^ρ r^{s−1} c r^β dr = c ρ^{s+β}/(s+β)` for `Re(s + β) > 0`. -/
theorem integral_cpow_term {s β : ℂ} (h : 0 < (s + β).re) {ρ : ℝ} (_hρ : 0 < ρ) (c : ℂ) :
    ∫ r in (0 : ℝ)..ρ, c * (r : ℂ) ^ (s + β - 1) = c * ((ρ : ℂ) ^ (s + β) / (s + β)) := by
  have hne : s + β ≠ 0 := fun h0 => by rw [h0] at h; simp at h
  rw [intervalIntegral.integral_const_mul, 
    integral_cpow (Or.inl (by simp only [add_re] at h; simp; linarith))]
  simp only [sub_add_cancel, ofReal_zero, zero_cpow hne, sub_zero]

/-- **[P0.g6]** Terms with `Re β ≥ m` are `O(r^m)` at `0⁺`. -/
theorem cpow_isBigO_of_le {β : ℂ} {m : ℝ} (hβ : m ≤ β.re) (c : ℂ) :
    (fun r : ℝ => c * (r : ℂ) ^ β) =O[𝓝[>] 0] fun r : ℝ => r ^ m := by
  refine IsBigO.of_bound ‖c‖ ?_
  have h1 : Ioo (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT one_pos
  filter_upwards [h1] with r hr
  rw [norm_mul, norm_cpow_eq_rpow_re_of_pos hr.1, Real.norm_of_nonneg (Real.rpow_nonneg hr.1.le _)]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge hr.1 hr.2.le hβ) (norm_nonneg _)

/-- **[P0.g7]** If a power sum is `O(r^m)` at `0⁺`, the total coefficient of every exponent with
real part `< m` vanishes. -/
theorem coefOf_eq_zero_of_isBigO (L : List (ℂ × ℂ)) {m : ℝ}
    (h : powerSum L =O[𝓝[>] 0] fun r : ℝ => r ^ m) {β : ℂ}
    (hβ : β ∈ (L.map Prod.snd).toFinset) (hβm : β.re < m) : coefOf L β = 0 := by
  set T := (L.map Prod.snd).toFinset
  have hsplit : ∀ r : ℝ, powerSum L r =
      (∑ β ∈ T.filter (fun β => β.re < m), coefOf L β * (r : ℂ) ^ β) +
        ∑ β ∈ T.filter (fun β => ¬ β.re < m), coefOf L β * (r : ℂ) ^ β := fun r => by
    rw [Finset.sum_filter_add_sum_filter_not, powerSum_eq_sum_coefOf]
  have hrest : (fun r : ℝ => ∑ β ∈ T.filter (fun β => ¬ β.re < m), coefOf L β * (r : ℂ) ^ β)
      =O[𝓝[>] 0] fun r : ℝ => r ^ m :=
    IsBigO.fun_sum (A := fun γ (r : ℝ) => coefOf L γ * (r : ℂ) ^ γ)
      fun γ hγ => cpow_isBigO_of_le (not_lt.mp (Finset.mem_filter.mp hγ).2) _
  have hmain : (fun r : ℝ => ∑ β ∈ T.filter (fun β => β.re < m), coefOf L β * (r : ℂ) ^ β)
      =O[𝓝[>] 0] fun r : ℝ => r ^ m := by
    refine (h.sub hrest).congr' (Eventually.of_forall fun r => ?_)
      (Eventually.of_forall fun _ => rfl)
    change powerSum L r - _ = _
    rw [hsplit r]; ring
  exact cpowSum_isBigO_nhdsGT_zero _ (fun γ hγ => (Finset.mem_filter.mp hγ).2) _ hmain β
    (Finset.mem_filter.mpr ⟨hβ, hβm⟩)

/-- **[P0.g8a]** `r^{s−1} ∑ c r^α` grouped as `∑_β c_β r^{s+β−1}` on `(0, ∞)`. -/
theorem cpow_mul_powerSum_eq (L : List (ℂ × ℂ)) (s : ℂ) {r : ℝ} (hr : 0 < r) :
    (r : ℂ) ^ (s - 1) * powerSum L r =
      ∑ β ∈ (L.map Prod.snd).toFinset, coefOf L β * (r : ℂ) ^ (s + β - 1) := by
  have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  simp only [powerSum_eq_sum_coefOf, Finset.mul_sum]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [show s + β - 1 = (s - 1) + β by ring, cpow_add _ _ hr0]; ring

/-- **[P0.g8b]** IR integral of a power sum whose exponents with `Re(s+β) ≤ 0` carry zero total
coefficient: `∫₀^ρ r^{s−1} ∑ c r^α dr = ∑ c ρ^{s+α}/(s+α)`. -/
theorem integral_powerSum_ir_of_coef (L : List (ℂ × ℂ)) {s : ℂ}
    (hzero : ∀ β ∈ (L.map Prod.snd).toFinset, (s + β).re ≤ 0 → coefOf L β = 0) {ρ : ℝ}
    (hρ : 0 < ρ) :
    ∫ r in (0 : ℝ)..ρ, (r : ℂ) ^ (s - 1) * powerSum L r = powerSumIntegral L ρ s := by
  set T := (L.map Prod.snd).toFinset
  have hcongr : ∫ r in (0 : ℝ)..ρ, (r : ℂ) ^ (s - 1) * powerSum L r =
      ∫ r in (0 : ℝ)..ρ, ∑ β ∈ T, coefOf L β * (r : ℂ) ^ (s + β - 1) := by
    rw [intervalIntegral.integral_of_le hρ.le, intervalIntegral.integral_of_le hρ.le]
    exact setIntegral_congr_fun measurableSet_Ioc fun r hr => cpow_mul_powerSum_eq L s hr.1
  rw [hcongr, intervalIntegral.integral_finsetSum, powerSumIntegral_eq_sum_coefOf]
  · refine Finset.sum_congr rfl fun β hβ => ?_
    by_cases hβm : (s + β).re ≤ 0
    · simp [hzero β hβ hβm]
    · exact integral_cpow_term (not_le.mp hβm) hρ _
  · intro β hβ
    by_cases hβm : (s + β).re ≤ 0
    · simp [hzero β hβ hβm]
    · exact (intervalIntegral.intervalIntegrable_cpow'
        (by have := not_le.mp hβm; simp only [add_re] at this; simp; linarith)).const_mul _

/-- **[P0.g8] IR integral of a small power sum.** If `∑ c r^α = O(r^m)` at `0⁺` and
`Re s + m > 0`, then `∫₀^ρ r^{s−1} ∑ c r^α dr = ∑ c ρ^{s+α}/(s+α)`. -/
theorem integral_powerSum_ir (L : List (ℂ × ℂ)) {m : ℝ}
    (h : powerSum L =O[𝓝[>] 0] fun r : ℝ => r ^ m) {s : ℂ} (hs : 0 < s.re + m) {ρ : ℝ}
    (hρ : 0 < ρ) :
    ∫ r in (0 : ℝ)..ρ, (r : ℂ) ^ (s - 1) * powerSum L r = powerSumIntegral L ρ s :=
  integral_powerSum_ir_of_coef L (fun β hβ hβm => coefOf_eq_zero_of_isBigO L h hβ
    (by simp only [add_re] at hβm; linarith)) hρ

/-- **[P0.g8c]** If `r^{s−1} ∑ c r^α` is integrable on `(0, ρ)`, every exponent with
`Re(s+β) ≤ 0` carries zero total coefficient. -/
theorem coefOf_eq_zero_of_integrable (L : List (ℂ × ℂ)) {s : ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    (h : IntervalIntegrable (fun r : ℝ => (r : ℂ) ^ (s - 1) * powerSum L r) volume 0 ρ) :
    ∀ β ∈ (L.map Prod.snd).toFinset, (s + β).re ≤ 0 → coefOf L β = 0 := by
  set T := (L.map Prod.snd).toFinset
  set B := T.filter fun β => (s + β).re ≤ 0
  set G := T.filter fun β => ¬ (s + β).re ≤ 0
  have hG : IntervalIntegrable (fun r : ℝ => ∑ β ∈ G, coefOf L β * (r : ℂ) ^ (s + β - 1))
      volume 0 ρ := by
    have hs := IntervalIntegrable.sum (μ := volume) (a := 0) (b := ρ) G
      (f := fun β (r : ℝ) => coefOf L β * (r : ℂ) ^ (s + β - 1)) fun β hβ => ?_
    · convert hs using 1; ext r; simp [Finset.sum_apply]
    have := not_le.mp (Finset.mem_filter.mp hβ).2
    exact (intervalIntegral.intervalIntegrable_cpow'
      (by simp only [add_re] at this; simp; linarith)).const_mul _
  have hB : IntervalIntegrable (fun r : ℝ => ∑ β ∈ B, coefOf L β * (r : ℂ) ^ (s + β - 1))
      volume 0 ρ := by
    refine (h.sub hG).congr fun r hr => ?_
    have hr0 : 0 < r := by
      rw [uIoc_of_le hρ.le] at hr; exact hr.1
    simp only [Pi.sub_apply, cpow_mul_powerSum_eq L s hr0]
    rw [← Finset.sum_filter_add_sum_filter_not T (fun β => (s + β).re ≤ 0)]
    ring
  -- reindex by `γ = s + β − 1`
  have hinj : Set.InjOn (fun β : ℂ => s + β - 1) B := fun x _ y _ hxy => by
    simpa using hxy
  have hB' : IntervalIntegrable (fun r : ℝ => ∑ γ ∈ B.image (fun β => s + β - 1),
      coefOf L (γ - s + 1) * (r : ℂ) ^ γ) volume 0 ρ := by
    refine hB.congr fun r _ => ?_
    rw [Finset.sum_image hinj]
    exact Finset.sum_congr rfl fun β _ => by ring_nf
  have hz := cpowSum_integrable_zero _ (fun γ hγ => by
    obtain ⟨β, hβ, rfl⟩ := Finset.mem_image.mp hγ
    have := (Finset.mem_filter.mp hβ).2
    simp only [add_re] at this; simp; linarith) _ hρ hB'
  intro β hβ hβm
  have := hz (s + β - 1) (Finset.mem_image.mpr ⟨β, Finset.mem_filter.mpr ⟨hβ, hβm⟩, rfl⟩)
  rwa [show s + β - 1 - s + 1 = β by ring] at this

/-- **[P0.g9]** Negating all exponents. -/
def negExp (L : List (ℂ × ℂ)) : List (ℂ × ℂ) := L.map fun t => (t.1, -t.2)

/-- **[P0.g10]** Coefficients after negating exponents. -/
theorem coefOf_negExp (L : List (ℂ × ℂ)) (β : ℂ) : coefOf (negExp L) (-β) = coefOf L β := by
  simp [coefOf, negExp, Function.comp_def]

/-- **[P0.g11]** `∑ c u^{−α} = ∑ c (1/u)^α` for `u > 0`. -/
theorem powerSum_negExp (L : List (ℂ × ℂ)) {u : ℝ} (hu : 0 < u) :
    powerSum (negExp L) u = powerSum L u⁻¹ := by
  simp only [powerSum, negExp, List.map_map, Function.comp_def]
  congr 1
  refine List.map_congr_left fun t _ => ?_
  rw [ofReal_inv, inv_cpow_ofReal_nonneg hu.le, cpow_neg]

/-- **[P0.g12]** If a power sum is `O(r^{−m})` at `∞`, the total coefficient of every exponent
with real part `> −m` vanishes. -/
theorem coefOf_eq_zero_of_isBigO_atTop (L : List (ℂ × ℂ)) {m : ℝ}
    (h : powerSum L =O[atTop] fun r : ℝ => r ^ (-m)) {β : ℂ}
    (hβ : β ∈ (L.map Prod.snd).toFinset) (hβm : -m < β.re) : coefOf L β = 0 := by
  have hpos : Ioi (0 : ℝ) ∈ 𝓝[>] (0 : ℝ) := self_mem_nhdsWithin
  have h' : powerSum (negExp L) =O[𝓝[>] 0] fun u : ℝ => u ^ m := by
    refine (h.comp_tendsto tendsto_inv_nhdsGT_zero).congr' ?_ ?_
    · filter_upwards [hpos] with u hu
      exact (powerSum_negExp L hu).symm
    · filter_upwards [hpos] with u (hu : 0 < u)
      simp only [Function.comp]
      rw [Real.inv_rpow hu.le, Real.rpow_neg hu.le, inv_inv]
  rw [← coefOf_negExp]
  refine coefOf_eq_zero_of_isBigO _ h' ?_ (by simp; linarith)
  simp only [negExp, List.map_map, Function.comp_def, List.mem_toFinset, List.mem_map] at hβ ⊢
  obtain ⟨t, ht, rfl⟩ := hβ
  exact ⟨t, ht, rfl⟩

/-- **[P0.g13]** `∫_ρ^∞ c r^{s+β−1} dr = −c ρ^{s+β}/(s+β)` for `Re(s + β) < 0`. -/
theorem integral_Ioi_cpow_term {s β : ℂ} (h : (s + β).re < 0) {ρ : ℝ} (hρ : 0 < ρ) (c : ℂ) :
    ∫ r in Ioi ρ, c * (r : ℂ) ^ (s + β - 1) = -(c * ((ρ : ℂ) ^ (s + β) / (s + β))) := by
  rw [integral_const_mul, integral_Ioi_cpow_of_lt (by simp only [add_re] at h; simp; linarith) hρ]
  simp only [sub_add_cancel]
  ring

/-- **[P0.g14a]** UV integral of a power sum whose exponents with `Re(s+β) ≥ 0` carry zero
total coefficient: `∫_ρ^∞ r^{s−1} ∑ c r^α dr = −∑ c ρ^{s+α}/(s+α)`. -/
theorem integral_powerSum_uv_of_coef (L : List (ℂ × ℂ)) {s : ℂ}
    (hzero : ∀ β ∈ (L.map Prod.snd).toFinset, 0 ≤ (s + β).re → coefOf L β = 0) {ρ : ℝ}
    (hρ : 0 < ρ) :
    ∫ r in Ioi ρ, (r : ℂ) ^ (s - 1) * powerSum L r = -powerSumIntegral L ρ s := by
  set T := (L.map Prod.snd).toFinset
  have hcongr : ∫ r in Ioi ρ, (r : ℂ) ^ (s - 1) * powerSum L r =
      ∫ r in Ioi ρ, ∑ β ∈ T, coefOf L β * (r : ℂ) ^ (s + β - 1) :=
    setIntegral_congr_fun measurableSet_Ioi fun r (hr : ρ < r) =>
      cpow_mul_powerSum_eq L s (hρ.trans hr)
  rw [hcongr, integral_finsetSum, powerSumIntegral_eq_sum_coefOf, ← Finset.sum_neg_distrib]
  · refine Finset.sum_congr rfl fun β hβ => ?_
    by_cases hβm : 0 ≤ (s + β).re
    · simp [hzero β hβ hβm]
    · exact integral_Ioi_cpow_term (not_le.mp hβm) hρ _
  · intro β hβ
    by_cases hβm : 0 ≤ (s + β).re
    · simp [hzero β hβ hβm]
    · exact (integrableOn_Ioi_cpow_of_lt
        (by have := not_le.mp hβm; simp only [add_re] at this; simp; linarith) hρ).const_mul _

/-- **[P0.g14] UV integral of a small power sum.** If `∑ c r^α = O(r^{−m})` at `∞` and
`Re s < m`, then `∫_ρ^∞ r^{s−1} ∑ c r^α dr = −∑ c ρ^{s+α}/(s+α)`. -/
theorem integral_powerSum_uv (L : List (ℂ × ℂ)) {m : ℝ}
    (h : powerSum L =O[atTop] fun r : ℝ => r ^ (-m)) {s : ℂ} (hs : s.re < m) {ρ : ℝ}
    (hρ : 0 < ρ) :
    ∫ r in Ioi ρ, (r : ℂ) ^ (s - 1) * powerSum L r = -powerSumIntegral L ρ s :=
  integral_powerSum_uv_of_coef L (fun β hβ hβm => coefOf_eq_zero_of_isBigO_atTop L h hβ
    (by simp only [add_re] at hβm; linarith)) hρ

/-- **[P0.g14b]** If `r^{s−1} ∑ c r^α` is integrable on `(ρ, ∞)`, every exponent with
`Re(s+β) ≥ 0` carries zero total coefficient. -/
theorem coefOf_eq_zero_of_integrableOn_Ioi (L : List (ℂ × ℂ)) {s : ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    (h : IntegrableOn (fun r : ℝ => (r : ℂ) ^ (s - 1) * powerSum L r) (Ioi ρ)) :
    ∀ β ∈ (L.map Prod.snd).toFinset, 0 ≤ (s + β).re → coefOf L β = 0 := by
  set T := (L.map Prod.snd).toFinset
  set B := T.filter fun β => 0 ≤ (s + β).re
  set G := T.filter fun β => ¬ 0 ≤ (s + β).re
  have hG : IntegrableOn (fun r : ℝ => ∑ β ∈ G, coefOf L β * (r : ℂ) ^ (s + β - 1))
      (Ioi ρ) := by
    refine integrable_finsetSum G fun β hβ => ?_
    have := not_le.mp (Finset.mem_filter.mp hβ).2
    exact (integrableOn_Ioi_cpow_of_lt
      (by simp only [add_re] at this; simp; linarith) hρ).const_mul _
  have hB : IntegrableOn (fun r : ℝ => ∑ β ∈ B, coefOf L β * (r : ℂ) ^ (s + β - 1))
      (Ioi ρ) := by
    refine (h.sub hG).congr_fun (fun r (hr : ρ < r) => ?_) measurableSet_Ioi
    simp only [Pi.sub_apply, cpow_mul_powerSum_eq L s (hρ.trans hr)]
    rw [← Finset.sum_filter_add_sum_filter_not T (fun β => 0 ≤ (s + β).re)]
    ring
  have hinj : Set.InjOn (fun β : ℂ => s + β - 1) B := fun x _ y _ hxy => by
    simpa using hxy
  have hB' : IntegrableOn (fun r : ℝ => ∑ γ ∈ B.image (fun β => s + β - 1),
      coefOf L (γ - s + 1) * (r : ℂ) ^ γ) (Ioi ρ) := by
    refine hB.congr_fun (fun r _ => ?_) measurableSet_Ioi
    simp only
    rw [Finset.sum_image hinj]
    exact Finset.sum_congr rfl fun β _ => by ring_nf
  have hz := cpowSum_integrable_atTop_zero _ (fun γ hγ => by
    obtain ⟨β, hβ, rfl⟩ := Finset.mem_image.mp hγ
    have := (Finset.mem_filter.mp hβ).2
    simp only [add_re] at this; simp; linarith) _ hρ hB'
  intro β hβ hβm
  have := hz (s + β - 1) (Finset.mem_image.mpr ⟨β, Finset.mem_filter.mpr ⟨hβ, hβm⟩, rfl⟩)
  rwa [show s + β - 1 - s + 1 = β by ring] at this

/-- **[P0.g15]** Difference of two power sums as one list. -/
def diffTerms (L L' : List (ℂ × ℂ)) : List (ℂ × ℂ) := L ++ L'.map fun t => (-t.1, t.2)

/-- **[P0.g15a]** Sum of a negated map. -/
theorem list_sum_map_neg {α : Type*} (L : List α) (g : α → ℂ) :
    (L.map fun x => -g x).sum = -(L.map g).sum := by
  induction L with
  | nil => simp
  | cons a L ih => simp [ih]; ring

/-- **[P0.g16]** `powerSum` of a difference. -/
theorem powerSum_diffTerms (L L' : List (ℂ × ℂ)) (r : ℝ) :
    powerSum (diffTerms L L') r = powerSum L r - powerSum L' r := by
  simp only [powerSum, diffTerms, List.map_append, List.sum_append, List.map_map,
    Function.comp_def, neg_mul, list_sum_map_neg]
  ring

/-- **[P0.g17]** `powerSumIntegral` of a difference. -/
theorem powerSumIntegral_diffTerms (L L' : List (ℂ × ℂ)) (ρ : ℝ) (s : ℂ) :
    powerSumIntegral (diffTerms L L') ρ s = powerSumIntegral L ρ s - powerSumIntegral L' ρ s := by
  simp only [powerSumIntegral, diffTerms, List.map_append, List.sum_append, List.map_map,
    Function.comp_def, neg_mul, neg_div, list_sum_map_neg]
  ring

/-- **[P0.g18]** `r^a = O(r^b)` at `0⁺` for `b ≤ a`. -/
theorem rpow_isBigO_nhdsGT_of_le {a b : ℝ} (hab : b ≤ a) :
    (fun r : ℝ => r ^ a) =O[𝓝[>] 0] fun r : ℝ => r ^ b := by
  refine IsBigO.of_bound 1 ?_
  filter_upwards [Ioo_mem_nhdsGT one_pos] with r hr
  rw [one_mul, Real.norm_of_nonneg (Real.rpow_nonneg hr.1.le _),
    Real.norm_of_nonneg (Real.rpow_nonneg hr.1.le _)]
  exact Real.rpow_le_rpow_of_exponent_ge hr.1 hr.2.le hab

/-- **[P0.g19]** `r^{−a} = O(r^{−b})` at `∞` for `b ≤ a`. -/
theorem rpow_neg_isBigO_atTop_of_le {a b : ℝ} (hab : b ≤ a) :
    (fun r : ℝ => r ^ (-a)) =O[atTop] fun r : ℝ => r ^ (-b) := by
  refine IsBigO.of_bound 1 ?_
  filter_upwards [Ioi_mem_atTop 1] with r (hr : 1 < r)
  rw [one_mul, Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _),
    Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _)]
  exact Real.rpow_le_rpow_of_exponent_le hr.le (by linarith)

/-- **[P0.d11a]** The cut-off order exceeds `|Re s|`. -/
theorem abs_re_lt_cutoffOrder (s : ℂ) : |s.re| < cutoffOrder s := by
  have := Nat.le_ceil |s.re|
  simp only [cutoffOrder, Nat.cast_add, Nat.cast_one]
  linarith

/-- **[P0.3] Agreement with the convergent integral.** Where `r^{s−1} f` is integrable on
`(0, ∞)`, the continuation equals the Lebesgue integral. -/
theorem radialDR_eq_radialIntegral {f : ℝ → ℂ} (A : RadialAdmissible f) {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀)
    {s : ℂ} (hint : IntegrableOn (fun r : ℝ => (r : ℂ) ^ (s - 1) * f r) (Ioi 0)) :
    radialDR A ρ₀ s = radialIntegral s f := by
  have hN := abs_re_lt_cutoffOrder s
  have hE : 0 < s.re + (A.ir (cutoffOrder s)).order := by
    have := A.ir_order (cutoffOrder s); have := neg_abs_le s.re; linarith
  have hF : s.re < (A.uv (cutoffOrder s)).order := by
    have := A.uv_order (cutoffOrder s); have := le_abs_self s.re; linarith
  set E := A.ir (cutoffOrder s)
  set F := A.uv (cutoffOrder s)
  have hi0 : IntervalIntegrable (fun r : ℝ => (r : ℂ) ^ (s - 1) * f r) volume 0 ρ₀ :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hρ₀.le).mpr
      (hint.mono_set Ioc_subset_Ioi_self)
  have hiρ : IntegrableOn (fun r : ℝ => (r : ℂ) ^ (s - 1) * f r) (Ioi ρ₀) :=
    hint.mono_set (Ioi_subset_Ioi hρ₀.le)
  -- IR piece
  have hremE := intervalIntegrable_ir A.cont E hE hρ₀
  have hPE : IntervalIntegrable (fun r : ℝ => (r : ℂ) ^ (s - 1) * powerSum E.terms r)
      volume 0 ρ₀ := by
    convert hi0.sub hremE using 1; funext r; ring
  have hIR : irPart E ρ₀ s = ∫ r in (0 : ℝ)..ρ₀, (r : ℂ) ^ (s - 1) * f r := by
    simp only [irPart]
    rw [← integral_powerSum_ir_of_coef E.terms
      (coefOf_eq_zero_of_integrable E.terms hρ₀ hPE) hρ₀,
      ← intervalIntegral.integral_add hremE hPE]
    congr 1; funext r; ring
  -- UV piece
  have hremF := integrableOn_uv A.cont F hF hρ₀
  have hPF : IntegrableOn (fun r : ℝ => (r : ℂ) ^ (s - 1) * powerSum F.terms r) (Ioi ρ₀) := by
    convert hiρ.sub hremF using 1; funext r; simp only [Pi.sub_apply]; ring
  have hUV : uvPart F ρ₀ s = ∫ r in Ioi ρ₀, (r : ℂ) ^ (s - 1) * f r := by
    simp only [uvPart]
    rw [sub_eq_add_neg, ← integral_powerSum_uv_of_coef F.terms
      (coefOf_eq_zero_of_integrableOn_Ioi F.terms hρ₀ hPF) hρ₀,
      ← integral_add hremF hPF]
    congr 1; funext r; ring
  rw [radialDR, hIR, hUV, radialIntegral,
    intervalIntegral.integral_interval_add_Ioi hint hiρ]

/-- **[P0.4a]** Orders of the expansions used at `s` are large enough. -/
theorem RadialAdmissible.order_bounds {f : ℝ → ℂ} (A : RadialAdmissible f) (s : ℂ) :
    0 < s.re + (A.ir (cutoffOrder s)).order ∧ s.re < (A.uv (cutoffOrder s)).order := by
  have hN := abs_re_lt_cutoffOrder s
  have h1 := A.ir_order (cutoffOrder s)
  have h2 := A.uv_order (cutoffOrder s)
  have h3 := neg_abs_le s.re
  have h4 := le_abs_self s.re
  constructor <;> linarith

/-- **[P0.4b]** Off the poles, no exponent of the expansions at order `N` hits `s`. -/
theorem RadialAdmissible.ne_of_not_mem_poles {f : ℝ → ℂ} (A : RadialAdmissible f) {s : ℂ}
    (hs : s ∉ A.poles) (N : ℕ) :
    (∀ t ∈ (A.ir N).terms, s + t.2 ≠ 0) ∧ (∀ t ∈ (A.uv N).terms, s + t.2 ≠ 0) :=
  ⟨fun t ht h => hs ⟨t.2, ⟨N, t, List.mem_append_left _ ht, rfl⟩, h⟩,
   fun t ht h => hs ⟨t.2, ⟨N, t, List.mem_append_right _ ht, rfl⟩, h⟩⟩

/-- **[P0.4c]** A weighted remainder is interval integrable between two positive points. -/
theorem intervalIntegrable_remainder {f : ℝ → ℂ} (hf : ContinuousOn f (Ioi 0))
    (L : List (ℂ × ℂ)) (s : ℂ) {ρ₀ ρ₁ : ℝ} (h₀ : 0 < ρ₀) (h₁ : 0 < ρ₁) :
    IntervalIntegrable (fun r : ℝ => (r : ℂ) ^ (s - 1) * (f r - powerSum L r)) volume ρ₁ ρ₀ :=
  ((continuousOn_remainder hf L s).mono fun r hr => by
    rcases mem_uIcc.mp hr with h | h <;> exact lt_of_lt_of_le (by assumption) h.1
    ).intervalIntegrable

/-- **[P0.4d]** `r^{s−1} ∑ c r^α` is interval integrable between two positive points. -/
theorem intervalIntegrable_powerSum (L : List (ℂ × ℂ)) (s : ℂ) {ρ₀ ρ₁ : ℝ} (h₀ : 0 < ρ₀)
    (h₁ : 0 < ρ₁) :
    IntervalIntegrable (fun r : ℝ => (r : ℂ) ^ (s - 1) * powerSum L r) volume ρ₁ ρ₀ := by
  have hpos : ∀ r ∈ uIcc ρ₁ ρ₀, 0 < r := fun r hr => by
    rcases mem_uIcc.mp hr with h | h <;> linarith [h.1]
  exact (ContinuousOn.mul (fun r hr => (continuousAt_ofReal_cpow_const r _
    (Or.inr (hpos r hr).ne')).continuousWithinAt)
    ((continuousOn_powerSum L).mono fun r hr => hpos r hr)).intervalIntegrable

/-- **[P0.4] Independence of the split point.** -/
theorem radialDR_indep_split {f : ℝ → ℂ} (A : RadialAdmissible f) {ρ₀ ρ₁ : ℝ} (h₀ : 0 < ρ₀)
    (h₁ : 0 < ρ₁) {s : ℂ} (hs : s ∉ A.poles) : radialDR A ρ₀ s = radialDR A ρ₁ s := by
  set N := cutoffOrder s
  obtain ⟨hE, hF⟩ := A.order_bounds s
  obtain ⟨hsE, hsF⟩ := A.ne_of_not_mem_poles hs N
  set E := A.ir N
  set F := A.uv N
  have hIR : irPart E ρ₀ s - irPart E ρ₁ s =
      (∫ r in ρ₁..ρ₀, (r : ℂ) ^ (s - 1) * (f r - powerSum E.terms r)) +
        (powerSumIntegral E.terms ρ₀ s - powerSumIntegral E.terms ρ₁ s) := by
    simp only [irPart]
    rw [← intervalIntegral.integral_interval_sub_left (intervalIntegrable_ir A.cont E hE h₀)
      (intervalIntegrable_ir A.cont E hE h₁)]
    ring
  have hUV : uvPart F ρ₀ s - uvPart F ρ₁ s =
      -(∫ r in ρ₁..ρ₀, (r : ℂ) ^ (s - 1) * (f r - powerSum F.terms r)) -
        (powerSumIntegral F.terms ρ₀ s - powerSumIntegral F.terms ρ₁ s) := by
    simp only [uvPart]
    rw [intervalIntegral.integral_symm, neg_neg,
      ← intervalIntegral.integral_Ioi_sub_Ioi' (integrableOn_uv A.cont F hF h₀)
        (integrableOn_uv A.cont F hF h₁)]
    ring
  have hdiff : (∫ r in ρ₁..ρ₀, (r : ℂ) ^ (s - 1) * (f r - powerSum E.terms r)) -
      (∫ r in ρ₁..ρ₀, (r : ℂ) ^ (s - 1) * (f r - powerSum F.terms r)) =
      (powerSumIntegral F.terms ρ₀ s - powerSumIntegral F.terms ρ₁ s) -
        (powerSumIntegral E.terms ρ₀ s - powerSumIntegral E.terms ρ₁ s) := by
    rw [← intervalIntegral.integral_sub (intervalIntegrable_remainder A.cont _ s h₀ h₁)
      (intervalIntegrable_remainder A.cont _ s h₀ h₁),
      ← integral_powerSum F.terms h₀ h₁ hsF, ← integral_powerSum E.terms h₀ h₁ hsE,
      ← intervalIntegral.integral_sub]
    · congr 1; funext r; ring
    · exact intervalIntegrable_powerSum F.terms s h₀ h₁
    · exact intervalIntegrable_powerSum E.terms s h₀ h₁
  have : radialDR A ρ₀ s - radialDR A ρ₁ s = 0 := by
    simp only [radialDR]
    linear_combination hIR + hUV + hdiff
  exact sub_eq_zero.mp this

/-- **[P0.5a]** The continued IR piece does not depend on the IR expansion used. -/
theorem irPart_indep {f : ℝ → ℂ} (hf : ContinuousOn f (Ioi 0)) (E E' : IRExpansion f) {s : ℂ}
    (hE : 0 < s.re + E.order) (hE' : 0 < s.re + E'.order) {ρ : ℝ} (hρ : 0 < ρ) :
    irPart E ρ s = irPart E' ρ s := by
  set m := min E.order E'.order
  have hm : 0 < s.re + m := by
    rcases min_choice E.order E'.order with h | h <;> simp only [m, h] <;> assumption
  have hD : powerSum (diffTerms E'.terms E.terms) =O[𝓝[>] 0] fun r : ℝ => r ^ m := by
    have h1 := E.bound.trans (rpow_isBigO_nhdsGT_of_le (min_le_left E.order E'.order))
    have h2 := E'.bound.trans (rpow_isBigO_nhdsGT_of_le (min_le_right E.order E'.order))
    refine (h1.sub h2).congr' (Eventually.of_forall fun r => ?_) (Eventually.of_forall
      fun _ => rfl)
    simp only [powerSum_diffTerms]; ring
  have hint := integral_powerSum_ir _ hD hm hρ
  rw [powerSumIntegral_diffTerms] at hint
  have hsub : (∫ r in (0 : ℝ)..ρ, (r : ℂ) ^ (s - 1) * (f r - powerSum E.terms r)) -
      (∫ r in (0 : ℝ)..ρ, (r : ℂ) ^ (s - 1) * (f r - powerSum E'.terms r)) =
      ∫ r in (0 : ℝ)..ρ, (r : ℂ) ^ (s - 1) * powerSum (diffTerms E'.terms E.terms) r := by
    rw [← intervalIntegral.integral_sub (intervalIntegrable_ir hf E hE hρ)
      (intervalIntegrable_ir hf E' hE' hρ)]
    congr 1; funext r; rw [powerSum_diffTerms]; ring
  simp only [irPart]
  linear_combination hsub + hint

/-- **[P0.5b]** The continued UV piece does not depend on the UV expansion used. -/
theorem uvPart_indep {f : ℝ → ℂ} (hf : ContinuousOn f (Ioi 0)) (E E' : UVExpansion f) {s : ℂ}
    (hE : s.re < E.order) (hE' : s.re < E'.order) {ρ : ℝ} (hρ : 0 < ρ) :
    uvPart E ρ s = uvPart E' ρ s := by
  set m := min E.order E'.order
  have hm : s.re < m := lt_min hE hE'
  have hD : powerSum (diffTerms E'.terms E.terms) =O[atTop] fun r : ℝ => r ^ (-m) := by
    have h1 := E.bound.trans (rpow_neg_isBigO_atTop_of_le (min_le_left E.order E'.order))
    have h2 := E'.bound.trans (rpow_neg_isBigO_atTop_of_le (min_le_right E.order E'.order))
    refine (h1.sub h2).congr' (Eventually.of_forall fun r => ?_) (Eventually.of_forall
      fun _ => rfl)
    simp only [powerSum_diffTerms]; ring
  have hint := integral_powerSum_uv _ hD hm hρ
  rw [powerSumIntegral_diffTerms] at hint
  have hsub : (∫ r in Ioi ρ, (r : ℂ) ^ (s - 1) * (f r - powerSum E.terms r)) -
      (∫ r in Ioi ρ, (r : ℂ) ^ (s - 1) * (f r - powerSum E'.terms r)) =
      ∫ r in Ioi ρ, (r : ℂ) ^ (s - 1) * powerSum (diffTerms E'.terms E.terms) r := by
    rw [← integral_sub (integrableOn_uv hf E hE hρ) (integrableOn_uv hf E' hE' hρ)]
    congr 1; funext r; rw [powerSum_diffTerms]; ring
  simp only [uvPart]
  linear_combination hsub + hint

/-- **[P0.5] Independence of the expansions.** (The pole hypotheses are not needed.) -/
theorem radialDR_indep_expansion {f : ℝ → ℂ} (A A' : RadialAdmissible f) {ρ₀ : ℝ}
    (h₀ : 0 < ρ₀) {s : ℂ} (hs : s ∉ A.poles) (hs' : s ∉ A'.poles) :
    radialDR A ρ₀ s = radialDR A' ρ₀ s := by
  obtain ⟨hE, hF⟩ := A.order_bounds s
  obtain ⟨hE', hF'⟩ := A'.order_bounds s
  simp only [radialDR]
  rw [irPart_indep A.cont _ _ hE hE' h₀, uvPart_indep A.cont _ _ hF hF' h₀]

/-- **[P0.5c]** Independence of the expansions with no condition on `s` (the pole hypotheses of
P0.5 are not needed). -/
theorem radialDR_indep_expansion' {f : ℝ → ℂ} (A A' : RadialAdmissible f) {ρ₀ : ℝ}
    (h₀ : 0 < ρ₀) (s : ℂ) : radialDR A ρ₀ s = radialDR A' ρ₀ s := by
  obtain ⟨hE, hF⟩ := A.order_bounds s
  obtain ⟨hE', hF'⟩ := A'.order_bounds s
  simp only [radialDR]
  rw [irPart_indep A.cont _ _ hE hE' h₀, uvPart_indep A.cont _ _ hF hF' h₀]

/-- **[P0.5d]** Transport of admissibility data along equality on `(0, ∞)`. -/
def RadialAdmissible.congr {f g : ℝ → ℂ} (A : RadialAdmissible f) (h : EqOn f g (Ioi 0)) :
    RadialAdmissible g where
  cont := A.cont.congr fun _ hr => (h hr).symm
  ir N := ⟨(A.ir N).terms, (A.ir N).order, (A.ir N).bound.congr'
    (by filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r); rw [h hr]) EventuallyEq.rfl⟩
  ir_order N := A.ir_order N
  uv N := ⟨(A.uv N).terms, (A.uv N).order, (A.uv N).bound.congr'
    (by filter_upwards [eventually_gt_atTop 0] with r hr; rw [h hr]) EventuallyEq.rfl⟩
  uv_order N := A.uv_order N

/-- **[P0.5e]** Transported data give the same continuation. -/
theorem radialDR_congr {f g : ℝ → ℂ} (A : RadialAdmissible f) (h : EqOn f g (Ioi 0)) {ρ₀ : ℝ}
    (h₀ : 0 < ρ₀) (s : ℂ) : radialDR (A.congr h) ρ₀ s = radialDR A ρ₀ s := by
  simp only [radialDR, irPart, uvPart, RadialAdmissible.congr]
  set L := (A.ir (cutoffOrder s)).terms
  set L' := (A.uv (cutoffOrder s)).terms
  have e1 : ∫ r in (0 : ℝ)..ρ₀, (r : ℂ) ^ (s - 1) * (g r - powerSum L r) =
      ∫ r in (0 : ℝ)..ρ₀, (r : ℂ) ^ (s - 1) * (f r - powerSum L r) := by
    rw [intervalIntegral.integral_of_le h₀.le, intervalIntegral.integral_of_le h₀.le]
    exact setIntegral_congr_fun measurableSet_Ioc fun r hr => by
      rw [h hr.1]
  have e2 : ∫ r in Ioi ρ₀, (r : ℂ) ^ (s - 1) * (g r - powerSum L' r) =
      ∫ r in Ioi ρ₀, (r : ℂ) ^ (s - 1) * (f r - powerSum L' r) :=
    setIntegral_congr_fun measurableSet_Ioi fun r (hr : ρ₀ < r) => by
      rw [h (h₀.trans hr)]
  rw [e1, e2]

/-- **[P0.5f]** The continuation depends only on `f` on `(0, ∞)`, whatever the data. -/
theorem radialDR_eq_of_eqOn {f g : ℝ → ℂ} (A : RadialAdmissible f) (B : RadialAdmissible g)
    (h : EqOn f g (Ioi 0)) {ρ₀ : ℝ} (h₀ : 0 < ρ₀) (s : ℂ) :
    radialDR A ρ₀ s = radialDR B ρ₀ s := by
  rw [← radialDR_congr A h h₀, radialDR_indep_expansion' _ B h₀]

/-- **[P0.5g]** Rescaling the coefficients of a power sum. -/
@[simp] theorem powerSum_scale (c : ℂ) (L : List (ℂ × ℂ)) (r : ℝ) :
    powerSum (L.map fun t => (c * t.1, t.2)) r = c * powerSum L r := by
  induction L with
  | nil => simp
  | cons t L ih => simp only [List.map_cons, powerSum_cons, ih]; ring

/-- **[P0.5h]** `powerSum` of an append. -/
@[simp] theorem powerSum_append (L L' : List (ℂ × ℂ)) (r : ℝ) :
    powerSum (L ++ L') r = powerSum L r + powerSum L' r := by
  simp [powerSum]

/-- **[P0.5i]** Rescaling the coefficients of a closed-form power-sum integral. -/
@[simp] theorem powerSumIntegral_scale (c : ℂ) (L : List (ℂ × ℂ)) (ρ : ℝ) (s : ℂ) :
    powerSumIntegral (L.map fun t => (c * t.1, t.2)) ρ s = c * powerSumIntegral L ρ s := by
  induction L with
  | nil => simp
  | cons t L ih => simp only [List.map_cons, powerSumIntegral_cons, ih]; ring

/-- **[P0.5j]** `powerSumIntegral` of an append. -/
@[simp] theorem powerSumIntegral_append (L L' : List (ℂ × ℂ)) (ρ : ℝ) (s : ℂ) :
    powerSumIntegral (L ++ L') ρ s = powerSumIntegral L ρ s + powerSumIntegral L' ρ s := by
  simp [powerSumIntegral]

/-- **[P0.5k]** Admissibility data for `f + c g` from data for `f` and `g` (expansions
concatenated, orders the minimum). -/
def RadialAdmissible.addSmul {f g : ℝ → ℂ} (A : RadialAdmissible f) (B : RadialAdmissible g)
    (c : ℂ) : RadialAdmissible (fun r => f r + c * g r) where
  cont := A.cont.add (continuousOn_const.mul B.cont)
  ir N := ⟨(A.ir N).terms ++ (B.ir N).terms.map (fun t => (c * t.1, t.2)),
    min (A.ir N).order (B.ir N).order, by
      have h1 := (A.ir N).bound.trans (rpow_isBigO_nhdsGT_of_le (min_le_left _ (B.ir N).order))
      have h2 := ((B.ir N).bound.const_mul_left c).trans
        (rpow_isBigO_nhdsGT_of_le (min_le_right (A.ir N).order _))
      refine (h1.add h2).congr' (Eventually.of_forall fun r => ?_) EventuallyEq.rfl
      simp only [powerSum_append, powerSum_scale]; ring⟩
  ir_order N := le_min (A.ir_order N) (B.ir_order N)
  uv N := ⟨(A.uv N).terms ++ (B.uv N).terms.map (fun t => (c * t.1, t.2)),
    min (A.uv N).order (B.uv N).order, by
      have h1 := (A.uv N).bound.trans (rpow_neg_isBigO_atTop_of_le (min_le_left _ (B.uv N).order))
      have h2 := ((B.uv N).bound.const_mul_left c).trans
        (rpow_neg_isBigO_atTop_of_le (min_le_right (A.uv N).order _))
      refine (h1.add h2).congr' (Eventually.of_forall fun r => ?_) EventuallyEq.rfl
      simp only [powerSum_append, powerSum_scale]; ring⟩
  uv_order N := le_min (A.uv_order N) (B.uv_order N)

/-- **[P0.5l] Linearity of the continuation** in the form `f + c g`. -/
theorem radialDR_addSmul {f g : ℝ → ℂ} (A : RadialAdmissible f) (B : RadialAdmissible g)
    (c : ℂ) {ρ₀ : ℝ} (h₀ : 0 < ρ₀) (s : ℂ) :
    radialDR (A.addSmul B c) ρ₀ s = radialDR A ρ₀ s + c * radialDR B ρ₀ s := by
  obtain ⟨hEA, hFA⟩ := A.order_bounds s
  obtain ⟨hEB, hFB⟩ := B.order_bounds s
  set N := cutoffOrder s
  have iA := intervalIntegrable_ir A.cont (A.ir N) hEA h₀
  have iB := intervalIntegrable_ir B.cont (B.ir N) hEB h₀
  have uA := integrableOn_uv A.cont (A.uv N) hFA h₀
  have uB := integrableOn_uv B.cont (B.uv N) hFB h₀
  have e1 : ∫ r in (0 : ℝ)..ρ₀, (r : ℂ) ^ (s - 1) * ((f r + c * g r) -
      powerSum ((A.ir N).terms ++ (B.ir N).terms.map (fun t => (c * t.1, t.2))) r) =
      (∫ r in (0 : ℝ)..ρ₀, (r : ℂ) ^ (s - 1) * (f r - powerSum (A.ir N).terms r)) +
        c * ∫ r in (0 : ℝ)..ρ₀, (r : ℂ) ^ (s - 1) * (g r - powerSum (B.ir N).terms r) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add iA (iB.const_mul c)]
    congr 1; funext r; simp only [powerSum_append, powerSum_scale]; ring
  have e2 : ∫ r in Ioi ρ₀, (r : ℂ) ^ (s - 1) * ((f r + c * g r) -
      powerSum ((A.uv N).terms ++ (B.uv N).terms.map (fun t => (c * t.1, t.2))) r) =
      (∫ r in Ioi ρ₀, (r : ℂ) ^ (s - 1) * (f r - powerSum (A.uv N).terms r)) +
        c * ∫ r in Ioi ρ₀, (r : ℂ) ^ (s - 1) * (g r - powerSum (B.uv N).terms r) := by
    rw [← integral_const_mul, ← integral_add uA (uB.const_mul c)]
    congr 1; funext r; simp only [powerSum_append, powerSum_scale]; ring
  simp only [radialDR, irPart, uvPart, RadialAdmissible.addSmul]
  rw [e1, e2, powerSumIntegral_append, powerSumIntegral_scale, powerSumIntegral_append,
    powerSumIntegral_scale]
  ring

/-- **[P0.6a]** A function continuous on `(0, ∞)`, cut off by an indicator, is locally
integrable on `(0, ∞)`. -/
theorem locallyIntegrableOn_indicator {g : ℝ → ℂ} (hg : ContinuousOn g (Ioi 0)) {t : Set ℝ}
    (ht : MeasurableSet t) : LocallyIntegrableOn (t.indicator g) (Ioi 0) := by
  have hloc : LocallyIntegrableOn g (Ioi 0) := hg.locallyIntegrableOn measurableSet_Ioi
  intro x hx
  obtain ⟨u, hu, hi⟩ := hloc x hx
  exact ⟨u, hu, hi.indicator ht⟩

/-- **[P0.6b]** The IR remainder integral is analytic in `s` on `Re s > −order`. -/
theorem analyticAt_irIntegral {f : ℝ → ℂ} (hf : ContinuousOn f (Ioi 0)) (E : IRExpansion f)
    {ρ : ℝ} (hρ : 0 < ρ) {s : ℂ} (hs : 0 < s.re + E.order) :
    AnalyticAt ℂ (fun s : ℂ => ∫ r in (0 : ℝ)..ρ, (r : ℂ) ^ (s - 1) * (f r - powerSum E.terms r))
      s := by
  set h : ℝ → ℂ := fun r => f r - powerSum E.terms r
  set g := (Ioc 0 ρ).indicator h
  have heq : (fun s : ℂ => ∫ r in (0 : ℝ)..ρ, (r : ℂ) ^ (s - 1) * h r) = mellin g := by
    funext s
    rw [mellin, intervalIntegral.integral_of_le hρ.le]
    have hi : ∀ t : ℝ, (t : ℂ) ^ (s - 1) • g t =
        (Ioc 0 ρ).indicator (fun t : ℝ => (t : ℂ) ^ (s - 1) * h t) t := fun t => by
      by_cases ht : t ∈ Ioc 0 ρ <;> simp [g, ht]
    simp_rw [hi]
    rw [setIntegral_indicator measurableSet_Ioc, inter_eq_right.mpr Ioc_subset_Ioi_self]
  have hloc : LocallyIntegrableOn g (Ioi 0) :=
    locallyIntegrableOn_indicator (hf.sub (continuousOn_powerSum _)) measurableSet_Ioc
  have hbot : g =O[𝓝[>] 0] fun r : ℝ => r ^ (-(-E.order)) := by
    rw [neg_neg]
    have hev : g =ᶠ[𝓝[>] 0] h := by
      filter_upwards [Ioo_mem_nhdsGT hρ] with r hr
      exact indicator_of_mem (show r ∈ Ioc 0 ρ from ⟨hr.1, hr.2.le⟩) _
    exact E.bound.congr' hev.symm EventuallyEq.rfl
  rw [heq]
  have hU : IsOpen {s : ℂ | 0 < s.re + E.order} :=
    isOpen_lt continuous_const (continuous_re.add continuous_const)
  refine DifferentiableOn.analyticAt (s := {s : ℂ | 0 < s.re + E.order}) (fun z hz => ?_)
    (hU.mem_nhds hs)
  have hz' : -E.order < z.re := by simp only [mem_setOf_eq] at hz; linarith
  refine (mellin_differentiableAt_of_isBigO_rpow (a := z.re + 1) (b := -E.order) hloc ?_
    (by linarith) ?_ hz').differentiableWithinAt
  · have hev : g =ᶠ[atTop] fun _ => (0 : ℂ) := by
      filter_upwards [eventually_gt_atTop ρ] with r hr
      exact indicator_of_notMem (fun (hm : r ∈ Ioc 0 ρ) => absurd hm.2 (not_le.mpr hr)) _
    exact (isBigO_zero _ _).congr' hev.symm EventuallyEq.rfl
  · exact hbot

/-- **[P0.6c]** The UV remainder integral is analytic in `s` on `Re s < order`. -/
theorem analyticAt_uvIntegral {f : ℝ → ℂ} (hf : ContinuousOn f (Ioi 0)) (E : UVExpansion f)
    {ρ : ℝ} (hρ : 0 < ρ) {s : ℂ} (hs : s.re < E.order) :
    AnalyticAt ℂ (fun s : ℂ => ∫ r in Ioi ρ, (r : ℂ) ^ (s - 1) * (f r - powerSum E.terms r))
      s := by
  set h : ℝ → ℂ := fun r => f r - powerSum E.terms r
  set g := (Ioi ρ).indicator h
  have heq : (fun s : ℂ => ∫ r in Ioi ρ, (r : ℂ) ^ (s - 1) * h r) = mellin g := by
    funext s
    rw [mellin]
    have hi : ∀ t : ℝ, (t : ℂ) ^ (s - 1) • g t =
        (Ioi ρ).indicator (fun t : ℝ => (t : ℂ) ^ (s - 1) * h t) t := fun t => by
      by_cases ht : t ∈ Ioi ρ <;> simp [g, ht]
    simp_rw [hi]
    rw [setIntegral_indicator measurableSet_Ioi, Ioi_inter_Ioi, max_eq_right hρ.le]
  have hloc : LocallyIntegrableOn g (Ioi 0) :=
    locallyIntegrableOn_indicator (hf.sub (continuousOn_powerSum _)) measurableSet_Ioi
  have htop : g =O[atTop] fun r : ℝ => r ^ (-E.order) := by
    have hev : g =ᶠ[atTop] h := by
      filter_upwards [eventually_gt_atTop ρ] with r hr
      exact indicator_of_mem (show r ∈ Ioi ρ from hr) _
    exact E.bound.congr' hev.symm EventuallyEq.rfl
  rw [heq]
  have hU : IsOpen {s : ℂ | s.re < E.order} := isOpen_lt continuous_re continuous_const
  refine DifferentiableOn.analyticAt (s := {s : ℂ | s.re < E.order}) (fun z hz => ?_)
    (hU.mem_nhds hs)
  refine (mellin_differentiableAt_of_isBigO_rpow (a := E.order) (b := z.re - 1) hloc htop hz
    ?_ (by linarith)).differentiableWithinAt
  have hev : g =ᶠ[𝓝[>] 0] fun _ => (0 : ℂ) := by
    filter_upwards [Ioo_mem_nhdsGT hρ] with r hr
    exact indicator_of_notMem (fun (hm : r ∈ Ioi ρ) => absurd hm (not_lt.mpr hr.2.le)) _
  exact (isBigO_zero _ _).congr' hev.symm EventuallyEq.rfl

/-- **[P0.6d0]** One closed-form term, as a quotient of two functions of `s`. -/
theorem powerSumIntegral_cons_fun (t : ℂ × ℂ) (L : List (ℂ × ℂ)) (ρ : ℝ) :
    powerSumIntegral (t :: L) ρ =
      (fun s : ℂ => t.1 * (ρ : ℂ) ^ (s + t.2)) / (fun s : ℂ => s + t.2) +
        powerSumIntegral L ρ := by
  funext s
  simp only [Pi.add_apply, Pi.div_apply]
  exact powerSumIntegral_cons t L ρ s

/-- **[P0.6d1]** The numerator `s ↦ c ρ^{s+α}` is entire. -/
theorem analyticAt_cpow_term (c α : ℂ) {ρ : ℝ} (hρ : 0 < ρ) (s : ℂ) :
    AnalyticAt ℂ (fun s : ℂ => c * (ρ : ℂ) ^ (s + α)) s := by
  have h1 : AnalyticAt ℂ (fun s : ℂ => s + α) s := analyticAt_id.add analyticAt_const
  have h2 : AnalyticAt ℂ (fun s : ℂ => (ρ : ℂ) ^ (s + α)) s :=
    (analyticAt_const (v := (ρ : ℂ))).cpow h1 (ofReal_mem_slitPlane.mpr hρ)
  exact analyticAt_const.mul h2

/-- **[P0.6d2]** The empty closed-form sum is zero. -/
theorem powerSumIntegral_nil_fun (ρ : ℝ) : powerSumIntegral [] ρ = fun _ => 0 := by
  funext s; simp [powerSumIntegral]

/-- **[P0.6d]** The closed-form power-sum integral is analytic at every `s` with `s + α ≠ 0`
for all its exponents `α`. -/
theorem analyticAt_powerSumIntegral (L : List (ℂ × ℂ)) {ρ : ℝ} (hρ : 0 < ρ) {s : ℂ}
    (hs : ∀ t ∈ L, s + t.2 ≠ 0) : AnalyticAt ℂ (powerSumIntegral L ρ) s := by
  induction L with
  | nil => rw [powerSumIntegral_nil_fun]; exact analyticAt_const
  | cons t L ih =>
    rw [powerSumIntegral_cons_fun]
    have hd : AnalyticAt ℂ (fun s : ℂ => s + t.2) s := analyticAt_id.add analyticAt_const
    exact ((analyticAt_cpow_term t.1 t.2 hρ s).div hd (hs t List.mem_cons_self)).add
      (ih fun u hu => hs u (List.mem_cons_of_mem _ hu))

/-- **[P0.6e]** The closed-form power-sum integral is meromorphic on `ℂ`. -/
theorem meromorphicAt_powerSumIntegral (L : List (ℂ × ℂ)) {ρ : ℝ} (hρ : 0 < ρ) (s : ℂ) :
    MeromorphicAt (powerSumIntegral L ρ) s := by
  induction L with
  | nil => rw [powerSumIntegral_nil_fun]; exact MeromorphicAt.const 0 s
  | cons t L ih =>
    rw [powerSumIntegral_cons_fun]
    have hd : AnalyticAt ℂ (fun s : ℂ => s + t.2) s := analyticAt_id.add analyticAt_const
    exact ((analyticAt_cpow_term t.1 t.2 hρ s).meromorphicAt.div hd.meromorphicAt).add ih

/-- **[P0.6f]** Near any `s₀`, the continuation agrees with the one built from fixed expansions
`A.ir N`, `A.uv N`, where `N = cutoffOrder s₀ + 1`. -/
theorem radialDR_eventuallyEq {f : ℝ → ℂ} (A : RadialAdmissible f) {ρ₀ : ℝ} (h₀ : 0 < ρ₀)
    (s₀ : ℂ) :
    ∀ᶠ s in 𝓝 s₀, radialDR A ρ₀ s =
      irPart (A.ir (cutoffOrder s₀ + 1)) ρ₀ s + uvPart (A.uv (cutoffOrder s₀ + 1)) ρ₀ s := by
  set N := cutoffOrder s₀ + 1
  have hN := abs_re_lt_cutoffOrder s₀
  have hball : ∀ᶠ s in 𝓝 s₀, |s.re| < (N : ℝ) := by
    have hc : Continuous fun s : ℂ => |s.re| := continuous_abs.comp continuous_re
    have : |s₀.re| < (N : ℝ) := by simp only [N, Nat.cast_add, Nat.cast_one]; linarith
    exact hc.continuousAt.eventually (gt_mem_nhds this)
  filter_upwards [hball] with s hs
  obtain ⟨hE, hF⟩ := A.order_bounds s
  have h1 := A.ir_order N
  have h2 := A.uv_order N
  have h3 := neg_abs_le s.re
  have h4 := le_abs_self s.re
  simp only [radialDR]
  rw [irPart_indep A.cont _ (A.ir N) hE (by linarith) h₀,
    uvPart_indep A.cont _ (A.uv N) hF (by linarith) h₀]

/-- **[P0.6] Analyticity off the poles.** -/
theorem analyticAt_radialDR {f : ℝ → ℂ} (A : RadialAdmissible f) {ρ₀ : ℝ} (h₀ : 0 < ρ₀)
    {s : ℂ} (hs : s ∉ closure A.poles) : AnalyticAt ℂ (radialDR A ρ₀) s := by
  set N := cutoffOrder s + 1
  have hN := abs_re_lt_cutoffOrder s
  have hNr : |s.re| < (N : ℝ) := by simp only [N, Nat.cast_add, Nat.cast_one]; linarith
  have h1 := A.ir_order N
  have h2 := A.uv_order N
  have h3 := neg_abs_le s.re
  have h4 := le_abs_self s.re
  obtain ⟨hpi, hpu⟩ := A.ne_of_not_mem_poles (fun h => hs (subset_closure h)) N
  refine AnalyticAt.congr ?_ (Filter.EventuallyEq.symm (radialDR_eventuallyEq A h₀ s))
  refine AnalyticAt.add ?_ ?_
  · exact (analyticAt_irIntegral A.cont (A.ir N) h₀ (by linarith)).add
      (analyticAt_powerSumIntegral _ h₀ hpi)
  · exact (analyticAt_uvIntegral A.cont (A.uv N) h₀ (by linarith)).sub
      (analyticAt_powerSumIntegral _ h₀ hpu)

/-- **[P0.7] Meromorphy.** The continuation is meromorphic on all of `ℂ`. -/
theorem meromorphicOn_radialDR {f : ℝ → ℂ} (A : RadialAdmissible f) {ρ₀ : ℝ} (h₀ : 0 < ρ₀) :
    MeromorphicOn (radialDR A ρ₀) univ := by
  intro s _
  set N := cutoffOrder s + 1
  have hN := abs_re_lt_cutoffOrder s
  have hNr : |s.re| < (N : ℝ) := by simp only [N, Nat.cast_add, Nat.cast_one]; linarith
  have h1 := A.ir_order N
  have h2 := A.uv_order N
  have h3 := neg_abs_le s.re
  have h4 := le_abs_self s.re
  have hir : MeromorphicAt (irPart (A.ir N) ρ₀) s :=
    (analyticAt_irIntegral A.cont (A.ir N) h₀ (by linarith)).meromorphicAt.fun_add
      (meromorphicAt_powerSumIntegral _ h₀ s)
  have huv : MeromorphicAt (uvPart (A.uv N) ρ₀) s :=
    (analyticAt_uvIntegral A.cont (A.uv N) h₀ (by linarith)).meromorphicAt.fun_sub
      (meromorphicAt_powerSumIntegral _ h₀ s)
  exact (hir.fun_add huv).congr
    (Filter.EventuallyEq.filter_mono
      (Filter.EventuallyEq.symm (radialDR_eventuallyEq A h₀ s)) nhdsWithin_le_nhds)

/-! ### Scaleless integrals (P0c) -/

/-- **[P0c.1]** The IR remainder of a pure power vanishes. -/
theorem scaleless_ir_bound (α : ℂ) (N : ℕ) :
    (fun r : ℝ => (r : ℂ) ^ α - powerSum [(1, α)] r) =O[𝓝[>] 0] fun r : ℝ => r ^ (N : ℝ) := by
  simp only [powerSum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, one_mul,
    add_zero, sub_self]
  exact isBigO_zero _ _

/-- **[P0c.2]** The UV remainder of a pure power vanishes. -/
theorem scaleless_uv_bound (α : ℂ) (N : ℕ) :
    (fun r : ℝ => (r : ℂ) ^ α - powerSum [(1, α)] r) =O[atTop] fun r : ℝ => r ^ (-(N : ℝ)) := by
  simp only [powerSum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, one_mul,
    add_zero, sub_self]
  exact isBigO_zero _ _

/-- **[P0c.3]** A pure power `r^α` is continuous on `(0, ∞)`. -/
theorem continuousOn_rpow_complex (α : ℂ) :
    ContinuousOn (fun r : ℝ => (r : ℂ) ^ α) (Ioi 0) := fun r hr =>
  (continuousAt_ofReal_cpow_const r α (Or.inr (ne_of_gt hr))).continuousWithinAt

/-- **[P0c.d1] Admissibility data of the scaleless integrand `r^α`:** one-term expansions
`r^α` at both ends. -/
noncomputable def scalelessAdmissible (α : ℂ) : RadialAdmissible (fun r : ℝ => (r : ℂ) ^ α) where
  cont := continuousOn_rpow_complex α
  ir N := ⟨[(1, α)], N, scaleless_ir_bound α N⟩
  ir_order _ := le_rfl
  uv N := ⟨[(1, α)], N, scaleless_uv_bound α N⟩
  uv_order _ := le_rfl

/-- **[P0c] Scaleless integrals vanish:** the continuation of `∫₀^∞ r^{s−1} r^α dr` is `0`
for every `s` and every split point. -/
theorem radialDR_scaleless (α : ℂ) (ρ₀ : ℝ) (s : ℂ) :
    radialDR (scalelessAdmissible α) ρ₀ s = 0 := by
  simp [radialDR, irPart, uvPart, scalelessAdmissible, powerSum, powerSumIntegral]

/-! ### The propagator class `r^a (r² + M²)^{−b}` -/

/-- **[P0.d14] Generalized binomial coefficient** `(a choose k) = a(a−1)⋯(a−k+1)/k!`. -/
noncomputable def binomC (a : ℂ) (k : ℕ) : ℂ :=
  (∏ j ∈ Finset.range k, (a - j)) / k.factorial

/-- **[P0.d15]** IR expansion terms of `r^a (r² + M²)^{−b}`:
`∑_{k<K} (−b choose k) M^{−2b−2k} r^{a+2k}`. -/
noncomputable def propagatorIRTerms (a b : ℂ) (M : ℝ) (K : ℕ) : List (ℂ × ℂ) :=
  (List.range K).map fun k => (binomC (-b) k * (M : ℂ) ^ (-2 * b - 2 * k), a + 2 * k)

/-- **[P0.d16]** UV expansion terms of `r^a (r² + M²)^{−b}`:
`∑_{k<K} (−b choose k) M^{2k} r^{a−2b−2k}`. -/
noncomputable def propagatorUVTerms (a b : ℂ) (M : ℝ) (K : ℕ) : List (ℂ × ℂ) :=
  (List.range K).map fun k => (binomC (-b) k * (M : ℂ) ^ (2 * k), a - 2 * b - 2 * k)

/-- **[P0.d17]** Number of IR terms used for an order-`N` expansion. -/
noncomputable def propagatorIRCount (a : ℂ) (N : ℕ) : ℕ := N + ⌈|a.re|⌉₊

/-- **[P0.d18]** Number of UV terms used for an order-`N` expansion. -/
noncomputable def propagatorUVCount (a b : ℂ) (N : ℕ) : ℕ := N + ⌈|2 * b.re - a.re|⌉₊

/-- The integrand `r^a (r² + M²)^{−b}`. -/
noncomputable def propagatorRadial (a b : ℂ) (M : ℝ) (r : ℝ) : ℂ :=
  (r : ℂ) ^ a * ((r : ℂ) ^ 2 + (M : ℂ) ^ 2) ^ (-b)

/-- **[P0.8a]** `binomC` is Mathlib's `Ring.choose`. -/
theorem binomC_eq_choose (a : ℂ) (k : ℕ) : binomC a k = Ring.choose a k := by
  rw [Ring.choose_eq_smul, binomC, smul_eq_mul, ← Polynomial.aeval_eq_smeval,
    Polynomial.aeval_def, ← Polynomial.eval_map, descPochhammer_map,
    descPochhammer_eval_eq_prod_range]
  simp [div_eq_inv_mul]

/-- **[P0.8b] Binomial remainder** `(1+x)^{−b} − ∑_{k<K} (−b choose k) xᵏ = O(|x|^K)` at `x → 0`. -/
theorem binom_remainder (b : ℂ) (K : ℕ) :
    (fun x : ℂ => (1 + x) ^ (-b) - ∑ k ∈ Finset.range K, binomC (-b) k * x ^ k)
      =O[𝓝 0] fun x => ‖x‖ ^ K := by
  have h := (one_add_cpow_hasFPowerSeriesAt_zero (a := -b)).isBigO_sub_partialSum_pow K
  simpa [FormalMultilinearSeries.partialSum, binomialSeries,
    FormalMultilinearSeries.ofScalars_apply_eq, binomC_eq_choose, mul_comm] using h

/-- **[P0.8c]** A power sum over `List.range` is a `Finset.range` sum. -/
theorem powerSum_range (K : ℕ) (φ : ℕ → ℂ × ℂ) (r : ℝ) :
    powerSum ((List.range K).map φ) r =
      ∑ k ∈ Finset.range K, (φ k).1 * (r : ℂ) ^ (φ k).2 := by
  induction K with
  | zero => simp [powerSum]
  | succ K ih =>
    rw [Finset.sum_range_succ, ← ih]
    simp [powerSum, List.range_succ]

/-- **[P0.8d]** `((x² : ℝ) : ℂ)^w = x^{2w}` for `x ≥ 0`. -/
theorem sq_cpow_ofReal {x : ℝ} (hx : 0 ≤ x) (w : ℂ) :
    ((x : ℂ) ^ 2) ^ w = (x : ℂ) ^ (2 * w) := by
  have := cpow_mul_ofReal_nonneg hx 2 w
  rw [Real.rpow_two] at this
  push_cast at this
  exact this.symm

/-- **[P0.8e]** IR pointwise factorization of the propagator remainder. -/
theorem propagator_ir_pointwise (a b : ℂ) {M : ℝ} (hM : 0 < M) (K : ℕ) {r : ℝ} (hr : 0 < r) :
    propagatorRadial a b M r - powerSum (propagatorIRTerms a b M K) r =
      (r : ℂ) ^ a * (M : ℂ) ^ (-2 * b) *
        ((1 + (r : ℂ) ^ 2 / (M : ℂ) ^ 2) ^ (-b) -
          ∑ k ∈ Finset.range K, binomC (-b) k * ((r : ℂ) ^ 2 / (M : ℂ) ^ 2) ^ k) := by
  have hMc : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  have hrc : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  rw [propagatorIRTerms, powerSum_range, propagatorRadial, mul_sub, Finset.mul_sum]
  refine congrArg₂ (· - ·) ?_ ?_
  · have e : (r : ℂ) ^ 2 + (M : ℂ) ^ 2 = ((M ^ 2 : ℝ) : ℂ) * ((1 + r ^ 2 / M ^ 2 : ℝ) : ℂ) := by
      push_cast; field_simp; ring
    rw [e, mul_cpow_ofReal_nonneg (by positivity) (by positivity), ofReal_pow,
      sq_cpow_ofReal hM.le]
    push_cast; ring_nf
  · refine Finset.sum_congr rfl fun k _ => ?_
    simp only
    rw [show -2 * b - 2 * (k : ℂ) = -2 * b + ((-(2 * k : ℕ) : ℤ) : ℂ) by push_cast; ring,
      cpow_add _ _ hMc, cpow_intCast,
      show a + 2 * (k : ℂ) = a + ((2 * k : ℕ) : ℂ) by push_cast; ring,
      cpow_add _ _ hrc, cpow_natCast, zpow_neg, zpow_natCast, div_pow, ← pow_mul, ← pow_mul]
    field_simp

/-- **[P0.8] IR remainder bound** of the propagator integrand with `K` terms. -/
theorem propagator_ir_bound (a b : ℂ) {M : ℝ} (hM : 0 < M) (K : ℕ) :
    (fun r => propagatorRadial a b M r - powerSum (propagatorIRTerms a b M K) r)
      =O[𝓝[>] 0] fun r : ℝ => r ^ (a.re + 2 * K) := by
  have hpos : Ioi (0 : ℝ) ∈ 𝓝[>] (0 : ℝ) := self_mem_nhdsWithin
  have hx : Tendsto (fun r : ℝ => (r : ℂ) ^ 2 / (M : ℂ) ^ 2) (𝓝[>] 0) (𝓝 0) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds
    have : Continuous (fun r : ℝ => (r : ℂ) ^ 2 / (M : ℂ) ^ 2) := by fun_prop
    simpa using this.tendsto 0
  have h1 := (binom_remainder b K).comp_tendsto hx
  have h1' : (fun r : ℝ => ‖(r : ℂ) ^ 2 / (M : ℂ) ^ 2‖ ^ K) =O[𝓝[>] 0]
      fun r : ℝ => r ^ ((2 * K : ℕ) : ℝ) := by
    refine IsBigO.of_bound ((M ^ 2)⁻¹ ^ K) ?_
    filter_upwards [hpos] with r (hr : 0 < r)
    have e : ‖(r : ℂ) ^ 2 / (M : ℂ) ^ 2‖ = r ^ 2 / M ^ 2 := by
      rw [norm_div, norm_pow, norm_pow, norm_real, norm_real, Real.norm_of_nonneg hr.le,
        Real.norm_of_nonneg hM.le]
    have hr2 : (0 : ℝ) ≤ r ^ (2 * K) := pow_nonneg hr.le _
    rw [norm_pow, norm_norm, e, Real.rpow_natCast, Real.norm_of_nonneg hr2]
    apply le_of_eq
    rw [div_pow, ← pow_mul, div_eq_mul_inv, mul_comm, inv_pow]
  have h := (cpow_mul_const_isBigO hpos a ((M : ℂ) ^ (-2 * b))).mul (h1.trans h1')
  refine (h.congr' ?_ ?_)
  · filter_upwards [hpos] with r hr
    exact (propagator_ir_pointwise a b hM K hr).symm
  · filter_upwards [hpos] with r hr
    rw [← Real.rpow_add hr]; push_cast; ring_nf

/-- **[P0.9a]** UV pointwise factorization of the propagator remainder. -/
theorem propagator_uv_pointwise (a b : ℂ) {M : ℝ} (hM : 0 < M) (K : ℕ) {r : ℝ} (hr : 0 < r) :
    propagatorRadial a b M r - powerSum (propagatorUVTerms a b M K) r =
      (r : ℂ) ^ (a - 2 * b) *
        ((1 + (((M ^ 2 / r ^ 2 : ℝ)) : ℂ)) ^ (-b) -
          ∑ k ∈ Finset.range K, binomC (-b) k * (((M ^ 2 / r ^ 2 : ℝ)) : ℂ) ^ k) := by
  have hrc : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  rw [propagatorUVTerms, powerSum_range, propagatorRadial, mul_sub, Finset.mul_sum]
  refine congrArg₂ (· - ·) ?_ ?_
  · have e : (r : ℂ) ^ 2 + (M : ℂ) ^ 2 = ((r ^ 2 : ℝ) : ℂ) * ((1 + M ^ 2 / r ^ 2 : ℝ) : ℂ) := by
      push_cast; field_simp
    rw [e, mul_cpow_ofReal_nonneg (by positivity) (by positivity), ofReal_pow,
      sq_cpow_ofReal hr.le, ← mul_assoc, ← cpow_add _ _ hrc]
    push_cast; ring_nf
  · refine Finset.sum_congr rfl fun k _ => ?_
    simp only
    have er : (r : ℂ) ^ (a - 2 * b - 2 * (k : ℂ)) = (r : ℂ) ^ (a - 2 * b) / (r : ℂ) ^ (2 * k) := by
      rw [show a - 2 * b - 2 * (k : ℂ) = (a - 2 * b) - ((2 * k : ℕ) : ℂ) by push_cast; ring,
        cpow_sub _ _ hrc, cpow_natCast]
    rw [er]
    push_cast
    rw [div_pow, ← pow_mul, ← pow_mul]
    field_simp

/-- **[P0.9] UV remainder bound** of the propagator integrand with `K` terms. -/
theorem propagator_uv_bound (a b : ℂ) {M : ℝ} (hM : 0 < M) (K : ℕ) :
    (fun r => propagatorRadial a b M r - powerSum (propagatorUVTerms a b M K) r)
      =O[atTop] fun r : ℝ => r ^ (-(2 * b.re - a.re + 2 * K)) := by
  have hpos : Ioi (0 : ℝ) ∈ (atTop : Filter ℝ) := Ioi_mem_atTop 0
  have hx : Tendsto (fun r : ℝ => (((M ^ 2 / r ^ 2 : ℝ)) : ℂ)) atTop (𝓝 0) := by
    have : Tendsto (fun r : ℝ => M ^ 2 / r ^ 2) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_pow_atTop two_ne_zero)
    have h := (continuous_ofReal.tendsto 0).comp this
    rw [ofReal_zero] at h
    exact h
  have h1 := (binom_remainder b K).comp_tendsto hx
  have h1' : (fun r : ℝ => ‖(((M ^ 2 / r ^ 2 : ℝ)) : ℂ)‖ ^ K) =O[atTop]
      fun r : ℝ => r ^ (-((2 * K : ℕ) : ℝ)) := by
    refine IsBigO.of_bound ((M ^ 2) ^ K) ?_
    filter_upwards [hpos] with r (hr : 0 < r)
    have h1 : (0 : ℝ) ≤ M ^ 2 / r ^ 2 := by positivity
    have h2 : (0 : ℝ) ≤ (r ^ (2 * K))⁻¹ := by positivity
    rw [norm_pow, norm_norm, Real.rpow_neg hr.le, Real.rpow_natCast, norm_real,
      Real.norm_of_nonneg h1, Real.norm_of_nonneg h2]
    apply le_of_eq
    rw [div_pow, ← pow_mul, ← pow_mul, div_eq_mul_inv]
  have h := (cpow_mul_const_isBigO hpos (a - 2 * b) 1).mul (h1.trans h1')
  refine (h.congr' ?_ ?_)
  · filter_upwards [hpos] with r hr
    rw [mul_one]
    exact (propagator_uv_pointwise a b hM K hr).symm
  · filter_upwards [hpos] with r hr
    rw [← Real.rpow_add hr]; push_cast; simp only [sub_re, mul_re]; norm_num; ring_nf

/-- **[P0.10]** The propagator integrand is continuous on `(0, ∞)`. -/
theorem continuousOn_propagatorRadial (a b : ℂ) {M : ℝ} (hM : 0 < M) :
    ContinuousOn (propagatorRadial a b M) (Ioi 0) := by
  intro r hr
  have hr' : (0 : ℝ) < r := hr
  apply ContinuousAt.continuousWithinAt
  apply (continuousAt_ofReal_cpow_const r a (Or.inr hr'.ne')).mul
  apply ContinuousAt.cpow (by fun_prop) continuousAt_const
  have e : (r : ℂ) ^ 2 + (M : ℂ) ^ 2 = ((r ^ 2 + M ^ 2 : ℝ) : ℂ) := by push_cast; ring
  rw [e]
  exact ofReal_mem_slitPlane.mpr (by positivity)

/-- **[P0.11]** The IR term count reaches order `N`. -/
theorem propagatorIRCount_order (a : ℂ) (N : ℕ) :
    (N : ℝ) ≤ a.re + 2 * (propagatorIRCount a N : ℝ) := by
  have h := Nat.le_ceil |a.re|
  have h2 := neg_abs_le a.re
  simp only [propagatorIRCount, Nat.cast_add]
  linarith

/-- **[P0.12]** The UV term count reaches order `N`. -/
theorem propagatorUVCount_order (a b : ℂ) (N : ℕ) :
    (N : ℝ) ≤ 2 * b.re - a.re + 2 * (propagatorUVCount a b N : ℝ) := by
  have h := Nat.le_ceil |2 * b.re - a.re|
  have h2 := neg_abs_le (2 * b.re - a.re)
  simp only [propagatorUVCount, Nat.cast_add]
  linarith

/-- **[P0.d19] Admissibility data of `r^a (r² + M²)^{−b}`** (binomial expansions at `0` and `∞`). -/
noncomputable def propagatorAdmissible (a b : ℂ) {M : ℝ} (hM : 0 < M) :
    RadialAdmissible (propagatorRadial a b M) where
  cont := continuousOn_propagatorRadial a b hM
  ir N := ⟨propagatorIRTerms a b M (propagatorIRCount a N), _,
    propagator_ir_bound a b hM (propagatorIRCount a N)⟩
  ir_order N := propagatorIRCount_order a N
  uv N := ⟨propagatorUVTerms a b M (propagatorUVCount a b N), _,
    propagator_uv_bound a b hM (propagatorUVCount a b N)⟩
  uv_order N := propagatorUVCount_order a b N

/-- **[P0.13a]** The pole set of the propagator closed form in `s`: `Γ((s+a)/2) = 0` or
`Γ(b − (s+a)/2) = 0` (Lean's `Γ` vanishes exactly at its poles). -/
def propagatorPoles (a b : ℂ) : Set ℂ :=
  {s | Gamma ((s + a) / 2) = 0 ∨ Gamma (b - (s + a) / 2) = 0}

/-- **[P0.13b]** The pole set is closed. -/
theorem isClosed_propagatorPoles (a b : ℂ) : IsClosed (propagatorPoles a b) := by
  have hc : Continuous fun s : ℂ => (Gamma s)⁻¹ := differentiable_one_div_Gamma.continuous
  have e : propagatorPoles a b = {s | (Gamma ((s + a) / 2))⁻¹ = 0} ∪
      {s | (Gamma (b - (s + a) / 2))⁻¹ = 0} := by
    ext s; simp [propagatorPoles]
  rw [e]
  exact (isClosed_eq (hc.comp (by fun_prop)) continuous_const).union
    (isClosed_eq (hc.comp (by fun_prop)) continuous_const)

/-- **[P0.13c]** The pole set is countable. -/
theorem countable_propagatorPoles (a b : ℂ) : (propagatorPoles a b).Countable := by
  refine ((countable_range fun n : ℕ => -2 * (n : ℂ) - a).union
    (countable_range fun n : ℕ => 2 * b + 2 * (n : ℂ) - a)).mono ?_
  intro s hs
  rcases hs with h | h
  · obtain ⟨n, hn⟩ := (Complex.Gamma_eq_zero_iff _).mp h
    exact Or.inl ⟨n, by linear_combination -2 * hn⟩
  · obtain ⟨n, hn⟩ := (Complex.Gamma_eq_zero_iff _).mp h
    exact Or.inr ⟨n, by linear_combination 2 * hn⟩

/-- **[P0.13d]** The candidate poles of the propagator's continuation lie in the pole set. -/
theorem poles_propagatorAdmissible_subset (a b : ℂ) {M : ℝ} (hM : 0 < M) :
    (propagatorAdmissible a b hM).poles ⊆ propagatorPoles a b := by
  rintro s ⟨α, ⟨N, t, ht, rfl⟩, hs⟩
  simp only [propagatorAdmissible, propagatorIRTerms, propagatorUVTerms, List.mem_append,
    List.mem_map, List.mem_range] at ht
  rcases ht with ⟨k, _, rfl⟩ | ⟨k, _, rfl⟩
  · left
    rw [Complex.Gamma_eq_zero_iff]
    exact ⟨k, by simp only at hs; linear_combination hs / 2⟩
  · right
    rw [Complex.Gamma_eq_zero_iff]
    exact ⟨k, by simp only at hs; linear_combination -hs / 2⟩

/-- **[P0.13e]** `s ↦ Γ(g s)` is analytic where `Γ(g s) ≠ 0`, for analytic `g`. -/
theorem analyticAt_Gamma_comp {g : ℂ → ℂ} {s : ℂ} (hg : AnalyticAt ℂ g s)
    (h : Gamma (g s) ≠ 0) : AnalyticAt ℂ (fun z => Gamma (g z)) s := by
  have hi : AnalyticAt ℂ (fun z => (Gamma (g z))⁻¹) s :=
    (differentiable_one_div_Gamma.analyticAt (g s)).comp hg
  have := hi.inv (inv_ne_zero h)
  have e : (fun z => (Gamma (g z))⁻¹)⁻¹ = fun z => Gamma (g z) := by funext z; simp
  rwa [e] at this

/-- **[P0.13f]** The closed form is analytic in `s` off the pole set. -/
theorem analyticAt_propagatorClosedForm (a b : ℂ) {M : ℝ} (hM : 0 < M) {s : ℂ}
    (hs : s ∉ propagatorPoles a b) :
    AnalyticAt ℂ (fun s => propagatorClosedForm (s + a) b M) s := by
  simp only [propagatorPoles, mem_setOf_eq, not_or] at hs
  have h1 : AnalyticAt ℂ (fun z : ℂ => (M : ℂ) ^ (z + a - 2 * b)) s :=
    analyticAt_const.cpow (by fun_prop) (ofReal_mem_slitPlane.mpr hM)
  have h2 : AnalyticAt ℂ (fun z : ℂ => Gamma ((z + a) / 2)) s :=
    analyticAt_Gamma_comp (by fun_prop) hs.1
  have h3 : AnalyticAt ℂ (fun z : ℂ => Gamma (b - (z + a) / 2)) s :=
    analyticAt_Gamma_comp (by fun_prop) hs.2
  exact ((h1.mul h2).mul h3).div_const

/-- **[P0.13g] P0.13 for `Re b > 0`**, by the identity theorem from the convergence strip
`0 < Re(s+a) < 2 Re b`, where P0.3 and P0.2 give the closed form. -/
theorem radialDR_propagator_of_re_pos (a b : ℂ) {M : ℝ} (hM : 0 < M) {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀)
    (hb : 0 < b.re) {s : ℂ} (hs : s ∉ propagatorPoles a b) :
    radialDR (propagatorAdmissible a b hM) ρ₀ s = propagatorClosedForm (s + a) b M := by
  set A := propagatorAdmissible a b hM
  set P := propagatorPoles a b
  have hcl : closure A.poles ⊆ P :=
    closure_minimal (poles_propagatorAdmissible_subset a b hM) (isClosed_propagatorPoles a b)
  have hF : AnalyticOnNhd ℂ (radialDR A ρ₀) Pᶜ := fun z hz =>
    analyticAt_radialDR A hρ₀ (fun h => hz (hcl h))
  have hG : AnalyticOnNhd ℂ (fun s => propagatorClosedForm (s + a) b M) Pᶜ := fun z hz =>
    analyticAt_propagatorClosedForm a b hM hz
  have hU : IsPreconnected Pᶜ :=
    ((countable_propagatorPoles a b).isConnected_compl_of_one_lt_rank
      (by simp)).isPreconnected
  -- a base point in the convergence strip
  set z₀ : ℂ := (b.re : ℂ) - a
  have hz₀a : z₀ + a = (b.re : ℂ) := by simp [z₀]
  have hz₀ : z₀ ∈ Pᶜ := by
    simp only [P, propagatorPoles, mem_compl_iff, mem_setOf_eq, not_or, hz₀a]
    constructor
    · intro h
      obtain ⟨n, hn⟩ := (Complex.Gamma_eq_zero_iff _).mp h
      have := congrArg Complex.re hn
      simp at this
      have : (0 : ℝ) ≤ n := n.cast_nonneg
      linarith
    · intro h
      obtain ⟨n, hn⟩ := (Complex.Gamma_eq_zero_iff _).mp h
      have := congrArg Complex.re hn
      simp at this
      have : (0 : ℝ) ≤ n := n.cast_nonneg
      linarith
  have hstrip : {z : ℂ | 0 < (z + a).re ∧ (z + a).re < 2 * b.re} ∈ 𝓝 z₀ := by
    refine IsOpen.mem_nhds ?_ ?_
    · have hc : Continuous fun z : ℂ => (z + a).re :=
        continuous_re.comp (continuous_id.add continuous_const)
      rw [setOf_and]; exact (isOpen_lt continuous_const hc).inter (isOpen_lt hc continuous_const)
    · simp only [mem_setOf_eq, hz₀a, ofReal_re]
      constructor <;> linarith
  have heq : radialDR A ρ₀ =ᶠ[𝓝 z₀] fun s => propagatorClosedForm (s + a) b M := by
    filter_upwards [hstrip] with z hz
    rw [radialDR_eq_radialIntegral A hρ₀ (integrableOn_propagator hM hz.1 hz.2)]
    exact radialIntegral_propagator hM hz.1 hz.2
  exact hF.eqOn_of_preconnected_of_eventuallyEq hG hU hz₀ heq hs

/-- **[P0.13h]** The propagator recursion `(r²+M²)^{−b} = r²(r²+M²)^{−b−1} + M²(r²+M²)^{−b−1}`
on `(0, ∞)`. -/
theorem propagatorRadial_recursion (a b : ℂ) {M : ℝ} (hM : 0 < M) {r : ℝ} (hr : 0 < r) :
    propagatorRadial a b M r =
      propagatorRadial (a + 2) (b + 1) M r + (M : ℂ) ^ 2 * propagatorRadial a (b + 1) M r := by
  simp only [propagatorRadial]
  have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hX : (r : ℂ) ^ 2 + (M : ℂ) ^ 2 ≠ 0 := by
    have : (0 : ℝ) < r ^ 2 + M ^ 2 := by positivity
    exact_mod_cast this.ne'
  have e1 : (r : ℂ) ^ (a + 2) = (r : ℂ) ^ a * (r : ℂ) ^ 2 := by
    rw [cpow_add _ _ hr0, cpow_two]
  have e2 : ((r : ℂ) ^ 2 + (M : ℂ) ^ 2) ^ (-b) =
      ((r : ℂ) ^ 2 + (M : ℂ) ^ 2) ^ (-(b + 1)) * ((r : ℂ) ^ 2 + (M : ℂ) ^ 2) := by
    rw [show -b = -(b + 1) + 1 by ring, cpow_add _ _ hX, cpow_one]
  rw [e1, e2]; ring

/-- **[P0.13i]** The closed form obeys the same recursion, off its poles. -/
theorem propagatorClosedForm_recursion (z b : ℂ) {M : ℝ} (hM : 0 < M)
    (h₁ : Gamma (z / 2) ≠ 0) (h₂ : Gamma (b - z / 2) ≠ 0) :
    propagatorClosedForm z b M = propagatorClosedForm (z + 2) (b + 1) M +
      (M : ℂ) ^ 2 * propagatorClosedForm z (b + 1) M := by
  have hz : z / 2 ≠ 0 := fun h => h₁ (by rw [h, Gamma_zero])
  have hbz : b - z / 2 ≠ 0 := fun h => h₂ (by rw [h, Gamma_zero])
  have hM0 : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  simp only [propagatorClosedForm]
  have g1 : Gamma ((z + 2) / 2) = z / 2 * Gamma (z / 2) := by
    rw [show (z + 2) / 2 = z / 2 + 1 by ring, Gamma_add_one _ hz]
  have g2 : Gamma (b + 1 - (z + 2) / 2) = Gamma (b - z / 2) := by
    congr 1; ring
  have g3 : Gamma (b + 1 - z / 2) = (b - z / 2) * Gamma (b - z / 2) := by
    rw [show b + 1 - z / 2 = (b - z / 2) + 1 by ring, Gamma_add_one _ hbz]
  have m1 : (M : ℂ) ^ (z + 2 - 2 * (b + 1)) = (M : ℂ) ^ (z - 2 * b) := by
    congr 1; ring
  have m2 : (M : ℂ) ^ 2 * (M : ℂ) ^ (z - 2 * (b + 1)) = (M : ℂ) ^ (z - 2 * b) := by
    rw [← cpow_two, ← cpow_add _ _ hM0]; congr 1; ring
  rw [g1, g2, g3, m1]
  set K := (M : ℂ) ^ (z - 2 * b)
  rcases eq_or_ne b 0 with rfl | hb
  · simp only [zero_add, Gamma_one, Gamma_zero, mul_zero, div_zero]
    rw [show (M : ℂ) ^ 2 * ((M : ℂ) ^ (z - 2 * 1) * Gamma (z / 2) * ((0 - z / 2) *
      Gamma (0 - z / 2)) / (2 * 1)) = ((M : ℂ) ^ 2 * (M : ℂ) ^ (z - 2 * (0 + 1))) *
      Gamma (z / 2) * ((0 - z / 2) * Gamma (0 - z / 2)) / (2 * 1) by ring_nf, m2]
    simp only [K, mul_zero, sub_zero]
    ring
  · rw [Gamma_add_one _ hb]
    rw [show (M : ℂ) ^ 2 * ((M : ℂ) ^ (z - 2 * (b + 1)) * Gamma (z / 2) * ((b - z / 2) *
      Gamma (b - z / 2)) / (2 * (b * Gamma b))) = ((M : ℂ) ^ 2 * (M : ℂ) ^ (z - 2 * (b + 1))) *
      Gamma (z / 2) * ((b - z / 2) * Gamma (b - z / 2)) / (2 * (b * Gamma b)) by ring, m2]
    have : K * Gamma (z / 2) * Gamma (b - z / 2) / (2 * Gamma b) =
        K * Gamma (z / 2) * Gamma (b - z / 2) / (2 * Gamma b) * (b * b⁻¹) := by
      rw [mul_inv_cancel₀ hb, mul_one]
    rw [this]
    ring

/-- **[P0.13j]** The recursion for the continuation (any `s`). -/
theorem radialDR_propagator_recursion (a b : ℂ) {M : ℝ} (hM : 0 < M) {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀)
    (s : ℂ) :
    radialDR (propagatorAdmissible a b hM) ρ₀ s =
      radialDR (propagatorAdmissible (a + 2) (b + 1) hM) ρ₀ s +
        (M : ℂ) ^ 2 * radialDR (propagatorAdmissible a (b + 1) hM) ρ₀ s := by
  rw [← radialDR_addSmul _ _ _ hρ₀]
  exact radialDR_eq_of_eqOn _ _ (fun r hr => propagatorRadial_recursion a b hM hr) hρ₀ s

/-- **[P0.13k]** P0.13 by induction on how far `Re b` is from positive. -/
theorem radialDR_propagator_aux {M : ℝ} (hM : 0 < M) {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀) (k : ℕ) :
    ∀ (a b s : ℂ), 0 < b.re + k → s ∉ propagatorPoles a b →
      radialDR (propagatorAdmissible a b hM) ρ₀ s = propagatorClosedForm (s + a) b M := by
  induction k with
  | zero =>
    intro a b s hb hs
    exact radialDR_propagator_of_re_pos a b hM hρ₀ (by simpa using hb) hs
  | succ k ih =>
    intro a b s hb hs
    have hs' := hs
    simp only [propagatorPoles, mem_setOf_eq, not_or] at hs'
    obtain ⟨h₁, h₂⟩ := hs'
    have hb' : 0 < (b + 1).re + k := by simp only [add_re, one_re]; push_cast at hb; linarith
    have p1 : s ∉ propagatorPoles (a + 2) (b + 1) := by
      simp only [propagatorPoles, mem_setOf_eq, not_or]
      constructor
      · intro h
        obtain ⟨n, hn⟩ := (Complex.Gamma_eq_zero_iff _).mp h
        exact h₁ ((Complex.Gamma_eq_zero_iff _).mpr ⟨n + 1, by push_cast; linear_combination hn⟩)
      · rw [show b + 1 - (s + (a + 2)) / 2 = b - (s + a) / 2 by ring]; exact h₂
    have p2 : s ∉ propagatorPoles a (b + 1) := by
      simp only [propagatorPoles, mem_setOf_eq, not_or]
      refine ⟨h₁, fun h => ?_⟩
      obtain ⟨n, hn⟩ := (Complex.Gamma_eq_zero_iff _).mp h
      exact h₂ ((Complex.Gamma_eq_zero_iff _).mpr ⟨n + 1, by push_cast; linear_combination hn⟩)
    rw [radialDR_propagator_recursion a b hM hρ₀ s, ih _ _ _ hb' p1, ih _ _ _ hb' p2,
      propagatorClosedForm_recursion (s + a) b hM h₁ h₂, show s + (a + 2) = s + a + 2 by ring]

/-- **[P0.13] The continuation of the propagator class is the closed form.** For `M > 0`,
any split point `ρ₀ > 0`, and `s` away from the poles of `Γ((s+a)/2)` and `Γ(b − (s+a)/2)`.
For `Re b > 0` by the identity theorem (P0.13g); otherwise by the recursion in `b` (P0.13k). -/
theorem radialDR_propagator (a b : ℂ) {M : ℝ} (hM : 0 < M) {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀) {s : ℂ}
    (hs₁ : ∀ n : ℕ, (s + a) / 2 ≠ -n) (hs₂ : ∀ n : ℕ, b - (s + a) / 2 ≠ -n) :
    radialDR (propagatorAdmissible a b hM) ρ₀ s = propagatorClosedForm (s + a) b M := by
  have hs : s ∉ propagatorPoles a b := by
    simp only [propagatorPoles, mem_setOf_eq, not_or, Complex.Gamma_eq_zero_iff, not_exists]
    exact ⟨hs₁, hs₂⟩
  refine radialDR_propagator_aux hM hρ₀ (⌈-b.re⌉₊ + 1) a b s ?_ hs
  have := Nat.le_ceil (-b.re)
  push_cast
  linarith

end DISFact.DR
