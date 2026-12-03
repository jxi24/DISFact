import DISFact.DimReg.ComplexMass
import DISFact.DimReg.FeynmanGeneral

/-!
# Chapter 2 — Dimensional regularization: propagator products at `r = 0` (P0.FP)

Phase-C master integrals (Agent J2, tasks 2–5; `NOTES/design-dimreg-dis-class.md` §0). After the
`l⁻` residue every phase-C one-loop transverse integrand is `(l_T²)^k ∏ᵢ (l_T² + μᵢ)^{−bᵢ}` centred
at the origin with real `μᵢ ≥ 0`.

* [P0.FP.m11] Products of radially admissible integrands are admissible (expansions multiply).
* [P0.FP.2r] In the convergence strip the radial integral equals the Feynman-parameter form
  (Fubini on `(0, ∞) × Δ_n`).
* [P0.FP.3] Off a discrete set of `s`, all `μᵢ > 0`, with a numerator `ρ^a`: identity theorem.
* [P0.FP.4] Numerators `(l²)^k` (a shift of `s`); [P0.FP.4b], [P0.FP.4c] for `k = 1, 2`.
* [P0.FP.5] Massless lines (`μ = 0`) are powers of `l²` at `r = 0`, i.e. numerators with a complex
  exponent, so Feynman parameters are needed only for the massive lines; [P0.FP.5b] is the case
  `μ₁ = 0, μ₂ > 0`.
* [P0.FP.6] The two-point bubble with `μ₀, μ₁ > 0`; [P0.FP.6d] both massless (scaleless).

Not covered: complex masses (E1) in products, and `r ≥ 1` (phase T).
-/

namespace DISFact.DR

open Complex MeasureTheory Set Filter Topology Asymptotics

/-! ### Products of radially admissible integrands -/

/-- **[P0.FP.m1] Terms of a product of power sums:** `(c c', α + α')` for all pairs. -/
def mulTerms (L L' : List (ℂ × ℂ)) : List (ℂ × ℂ) :=
  L.flatMap fun t => L'.map fun t' => (t.1 * t'.1, t.2 + t'.2)

/-- **[P0.FP.m2]** A product of power sums is the power sum of `mulTerms` (for `r > 0`). -/
theorem powerSum_mulTerms (L L' : List (ℂ × ℂ)) {r : ℝ} (hr : 0 < r) :
    powerSum (mulTerms L L') r = powerSum L r * powerSum L' r := by
  have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  induction L with
  | nil => simp [mulTerms, powerSum]
  | cons t L ih =>
    have e : mulTerms (t :: L) L' = L'.map (fun t' => (t.1 * t'.1, t.2 + t'.2)) ++
        mulTerms L L' := by simp [mulTerms]
    rw [e, powerSum_append, ih, powerSum_cons, add_mul]
    congr 1
    simp only [powerSum, List.map_map]
    rw [← List.sum_map_mul_left]
    congr 1
    refine List.map_congr_left fun t' _ => ?_
    simp only [Function.comp_apply, cpow_add _ _ hr0]
    ring

/-- **[P0.FP.m3]** `r^a = O(r^b)` at `∞` for `a ≤ b`. -/
theorem rpow_isBigO_atTop_of_le {a b : ℝ} (hab : a ≤ b) :
    (fun r : ℝ => r ^ a) =O[atTop] fun r : ℝ => r ^ b := by
  refine IsBigO.of_bound 1 ?_
  filter_upwards [Ioi_mem_atTop 1] with r (hr : 1 < r)
  rw [one_mul, Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _),
    Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _)]
  exact Real.rpow_le_rpow_of_exponent_le hr.le hab

/-- **[P0.FP.m4]** A power sum is `O(r^m)` at `0⁺` for some `m ≤ 0`. -/
theorem powerSum_isBigO_nhdsGT (L : List (ℂ × ℂ)) :
    ∃ m : ℝ, m ≤ 0 ∧ powerSum L =O[𝓝[>] 0] fun r : ℝ => r ^ m := by
  induction L with
  | nil =>
    refine ⟨0, le_rfl, ?_⟩
    have e : powerSum [] = fun _ => (0 : ℂ) := by funext r; simp [powerSum]
    rw [e]; exact isBigO_zero _ _
  | cons t L ih =>
    obtain ⟨m, hm, h⟩ := ih
    refine ⟨min m t.2.re, (min_le_left _ _).trans hm, ?_⟩
    have e : powerSum (t :: L) = fun r : ℝ => t.1 * (r : ℂ) ^ t.2 + powerSum L r := by
      funext r; simp
    rw [e]
    exact (cpow_isBigO_of_le (min_le_right _ _) t.1).add
      (h.trans (rpow_isBigO_nhdsGT_of_le (min_le_left _ _)))

/-- **[P0.FP.m5]** A power sum is `O(r^M)` at `∞` for some `M ≥ 0`. -/
theorem powerSum_isBigO_atTop (L : List (ℂ × ℂ)) :
    ∃ M : ℝ, 0 ≤ M ∧ powerSum L =O[atTop] fun r : ℝ => r ^ M := by
  induction L with
  | nil =>
    refine ⟨0, le_rfl, ?_⟩
    have e : powerSum [] = fun _ => (0 : ℂ) := by funext r; simp [powerSum]
    rw [e]; exact isBigO_zero _ _
  | cons t L ih =>
    obtain ⟨M, hM, h⟩ := ih
    refine ⟨max M t.2.re, hM.trans (le_max_left _ _), ?_⟩
    have e : powerSum (t :: L) = fun r : ℝ => (r : ℂ) ^ t.2 * t.1 + powerSum L r := by
      funext r; simp [mul_comm]
    rw [e]
    exact ((cpow_mul_const_isBigO (Ioi_mem_atTop 0) t.2 t.1).trans
      (rpow_isBigO_atTop_of_le (le_max_right _ _))).add
      (h.trans (rpow_isBigO_atTop_of_le (le_max_left _ _)))

/-- **[P0.FP.m6]** An admissible integrand is `O(r^m)` at `0⁺` for some `m ≤ 0`. -/
theorem RadialAdmissible.exists_isBigO_nhdsGT {f : ℝ → ℂ} (A : RadialAdmissible f) :
    ∃ m : ℝ, m ≤ 0 ∧ f =O[𝓝[>] 0] fun r : ℝ => r ^ m := by
  obtain ⟨m, hm, h⟩ := powerSum_isBigO_nhdsGT (A.ir 0).terms
  have ho : (0 : ℝ) ≤ (A.ir 0).order := by exact_mod_cast A.ir_order 0
  refine ⟨m, hm, ?_⟩
  have e : f = fun r => (f r - powerSum (A.ir 0).terms r) + powerSum (A.ir 0).terms r := by
    funext r; ring
  rw [e]
  exact ((A.ir 0).bound.trans (rpow_isBigO_nhdsGT_of_le (by linarith))).add h

/-- **[P0.FP.m7]** An admissible integrand is `O(r^M)` at `∞` for some `M ≥ 0`. -/
theorem RadialAdmissible.exists_isBigO_atTop {f : ℝ → ℂ} (A : RadialAdmissible f) :
    ∃ M : ℝ, 0 ≤ M ∧ f =O[atTop] fun r : ℝ => r ^ M := by
  obtain ⟨M, hM, h⟩ := powerSum_isBigO_atTop (A.uv 0).terms
  have ho : (0 : ℝ) ≤ (A.uv 0).order := by exact_mod_cast A.uv_order 0
  refine ⟨M, hM, ?_⟩
  have e : f = fun r => (f r - powerSum (A.uv 0).terms r) + powerSum (A.uv 0).terms r := by
    funext r; ring
  rw [e]
  exact ((A.uv 0).bound.trans (rpow_isBigO_atTop_of_le (by linarith))).add h

/-- **[P0.FP.m8]** Remainder of a product of expansions:
`fg − PQ = f (g − Q) + (f − P) g − (f − P)(g − Q)`, bounded term by term. -/
theorem mul_remainder_isBigO {l : Filter ℝ} (hl : Ioi (0 : ℝ) ∈ l) {f g P Q : ℝ → ℂ}
    {a b c d e : ℝ} (hf : f =O[l] fun r => r ^ a) (hg : g =O[l] fun r => r ^ b)
    (hP : (fun r => f r - P r) =O[l] fun r => r ^ c)
    (hQ : (fun r => g r - Q r) =O[l] fun r => r ^ d)
    (h1 : (fun r : ℝ => r ^ (a + d)) =O[l] fun r => r ^ e)
    (h2 : (fun r : ℝ => r ^ (c + b)) =O[l] fun r => r ^ e)
    (h3 : (fun r : ℝ => r ^ (c + d)) =O[l] fun r => r ^ e) :
    (fun r => f r * g r - P r * Q r) =O[l] fun r => r ^ e := by
  have hadd : ∀ x y : ℝ, (fun r : ℝ => r ^ x * r ^ y) =ᶠ[l] fun r => r ^ (x + y) := by
    intro x y
    filter_upwards [hl] with r (hr : 0 < r)
    rw [Real.rpow_add hr]
  have e1 := ((hf.mul hQ).congr' EventuallyEq.rfl (hadd a d)).trans h1
  have e2 := ((hP.mul hg).congr' EventuallyEq.rfl (hadd c b)).trans h2
  have e3 := ((hP.mul hQ).congr' EventuallyEq.rfl (hadd c d)).trans h3
  have e : (fun r => f r * g r - P r * Q r) =
      (fun r => f r * (g r - Q r)) + (fun r => (f r - P r) * g r) -
        fun r => (f r - P r) * (g r - Q r) := by
    funext r; simp only [Pi.add_apply, Pi.sub_apply]; ring
  rw [e]
  exact (e1.add e2).sub e3

/-- **[P0.FP.m9] IR expansion of a product** of order `N`, from expansions of the factors of
orders `N − m_g` and `N − m_f` (`m_f, m_g ≤ 0` the growth exponents at `0⁺`). -/
noncomputable def RadialAdmissible.mulIR {f g : ℝ → ℂ} (A : RadialAdmissible f)
    (B : RadialAdmissible g) (N : ℕ) : IRExpansion fun r => f r * g r where
  terms := mulTerms (A.ir (N + ⌈-B.exists_isBigO_nhdsGT.choose⌉₊)).terms
    (B.ir (N + ⌈-A.exists_isBigO_nhdsGT.choose⌉₊)).terms
  order := N
  bound := by
    set mf := A.exists_isBigO_nhdsGT.choose
    set mg := B.exists_isBigO_nhdsGT.choose
    have hf := A.exists_isBigO_nhdsGT.choose_spec
    have hg := B.exists_isBigO_nhdsGT.choose_spec
    set E := A.ir (N + ⌈-mg⌉₊)
    set F := B.ir (N + ⌈-mf⌉₊)
    have hE : ((N + ⌈-mg⌉₊ : ℕ) : ℝ) ≤ E.order := A.ir_order _
    have hF : ((N + ⌈-mf⌉₊ : ℕ) : ℝ) ≤ F.order := B.ir_order _
    push_cast at hE hF
    have c1 := Nat.le_ceil (-mf)
    have c2 := Nat.le_ceil (-mg)
    have c3 : (0 : ℝ) ≤ ⌈-mf⌉₊ := Nat.cast_nonneg _
    have c4 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
    have hl : Ioi (0 : ℝ) ∈ 𝓝[>] (0 : ℝ) := self_mem_nhdsWithin
    have key := mul_remainder_isBigO hl hf.2 hg.2 E.bound F.bound (e := N)
      (rpow_isBigO_nhdsGT_of_le (by linarith)) (rpow_isBigO_nhdsGT_of_le (by linarith))
      (rpow_isBigO_nhdsGT_of_le (by linarith))
    refine key.congr' ?_ EventuallyEq.rfl
    filter_upwards [hl] with r (hr : 0 < r)
    rw [powerSum_mulTerms _ _ hr]

/-- **[P0.FP.m10] UV expansion of a product** of order `N`, from expansions of the factors of
orders `N + M_g` and `N + M_f` (`M_f, M_g ≥ 0` the growth exponents at `∞`). -/
noncomputable def RadialAdmissible.mulUV {f g : ℝ → ℂ} (A : RadialAdmissible f)
    (B : RadialAdmissible g) (N : ℕ) : UVExpansion fun r => f r * g r where
  terms := mulTerms (A.uv (N + ⌈B.exists_isBigO_atTop.choose⌉₊)).terms
    (B.uv (N + ⌈A.exists_isBigO_atTop.choose⌉₊)).terms
  order := N
  bound := by
    set mf := A.exists_isBigO_atTop.choose
    set mg := B.exists_isBigO_atTop.choose
    have hf := A.exists_isBigO_atTop.choose_spec
    have hg := B.exists_isBigO_atTop.choose_spec
    set E := A.uv (N + ⌈mg⌉₊)
    set F := B.uv (N + ⌈mf⌉₊)
    have hE : ((N + ⌈mg⌉₊ : ℕ) : ℝ) ≤ E.order := A.uv_order _
    have hF : ((N + ⌈mf⌉₊ : ℕ) : ℝ) ≤ F.order := B.uv_order _
    push_cast at hE hF
    have c1 := Nat.le_ceil mf
    have c2 := Nat.le_ceil mg
    have c3 : (0 : ℝ) ≤ ⌈mf⌉₊ := Nat.cast_nonneg _
    have c4 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
    have hl : Ioi (0 : ℝ) ∈ (atTop : Filter ℝ) := Ioi_mem_atTop 0
    have key := mul_remainder_isBigO hl hf.2 hg.2 E.bound F.bound (e := -N)
      (rpow_isBigO_atTop_of_le (by linarith)) (rpow_isBigO_atTop_of_le (by linarith))
      (rpow_isBigO_atTop_of_le (by linarith))
    refine key.congr' ?_ EventuallyEq.rfl
    filter_upwards [hl] with r (hr : 0 < r)
    rw [powerSum_mulTerms _ _ hr]

/-- **[P0.FP.m11] Products of radially admissible integrands are radially admissible.** -/
noncomputable def RadialAdmissible.mul {f g : ℝ → ℂ} (A : RadialAdmissible f)
    (B : RadialAdmissible g) : RadialAdmissible fun r => f r * g r where
  cont := A.cont.mul B.cont
  ir := A.mulIR B
  ir_order _ := le_rfl
  uv := A.mulUV B
  uv_order _ := le_rfl

/-! ### The convergent radial integral of a product, by Feynman parameters -/

/-- **[P0.FP.d8] Radial integrand of a propagator product at `r = 0`** with a numerator power:
`ρ^a ∏ᵢ (ρ² + μᵢ)^{−bᵢ}`. -/
noncomputable def radialProduct {n : ℕ} (a : ℂ) (μ : Fin (n + 1) → ℝ) (b : Fin (n + 1) → ℂ)
    (ρ : ℝ) : ℂ :=
  (ρ : ℂ) ^ a * ∏ i, ((ρ ^ 2 + μ i : ℝ) : ℂ) ^ (-b i)

/-- **[P0.FP.d9] Feynman-parameter mass** `Σ xᵢ μᵢ`. -/
def feynMass {n : ℕ} (μ : Fin (n + 1) → ℝ) (x : Fin (n + 1) → ℝ) : ℝ := ∑ i, x i * μ i

/-- **[P0.FP.d10] Feynman-parameter integral of a product at `r = 0`:**
`∫_{Δ_n} ∏ xᵢ^{bᵢ−1} (Σ xᵢ μᵢ)^{z/2 − Σb}`, with `z = s + a`. -/
noncomputable def feynMassIntegral {n : ℕ} (z : ℂ) (μ : Fin (n + 1) → ℝ)
    (b : Fin (n + 1) → ℂ) : ℂ :=
  ∫ x, feynWeight b x * ((feynMass μ x : ℝ) : ℂ) ^ (z / 2 - ∑ i, b i) ∂simplexMeasure n

/-- **[P0.FP.r1]** The Feynman weight is integrable on the simplex for `Re bᵢ > 0`. -/
theorem integrable_feynWeight {n : ℕ} {b : Fin (n + 1) → ℂ} (hb : ∀ i, 0 < (b i).re) :
    Integrable (feynWeight b) (simplexMeasure n) := by
  refine (integrable_feynIntegrand (A := fun _ => 1) (fun _ => one_pos) hb).congr ?_
  filter_upwards [ae_simplexMeasure n] with x hx
  simp [feynIntegrand, hx.2]

/-- **[P0.FP.r2]** On the simplex, `Σ xᵢ μᵢ ≥ min μ`. -/
theorem le_feynMass {n : ℕ} {μ : Fin (n + 1) → ℝ} {m : ℝ} (hm : ∀ i, m ≤ μ i)
    {x : Fin (n + 1) → ℝ} (hx : (∀ i, 0 < x i) ∧ ∑ i, x i = 1) : m ≤ feynMass μ x := by
  calc m = ∑ i, x i * m := by rw [← Finset.sum_mul, hx.2, one_mul]
    _ ≤ feynMass μ x := Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (hm i) (hx.1 i).le

/-- **[P0.FP.r3]** The radial integrand of a product, Feynman-parametrized, for `ρ > 0`. -/
theorem radialProduct_feynman {n : ℕ} (a : ℂ) {μ : Fin (n + 1) → ℝ} {b : Fin (n + 1) → ℂ}
    (hμ : ∀ i, 0 < μ i) (hb : ∀ i, 0 < (b i).re) (s : ℂ) {ρ : ℝ} (hρ : 0 < ρ) :
    (ρ : ℂ) ^ (s - 1) * radialProduct a μ b ρ =
      Gamma (∑ i, b i) / (∏ i, Gamma (b i)) * ∫ x, (ρ : ℂ) ^ (s + a - 1) *
        (feynWeight b x * ((ρ : ℂ) ^ 2 + (feynMass μ x : ℂ)) ^ (-(∑ i, b i)))
        ∂simplexMeasure n := by
  have hρ0 : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
  have hF := feynman_simplex n (A := fun i => ρ ^ 2 + μ i) (fun i => by
    have := hμ i; positivity) hb
  rw [radialProduct, ← mul_assoc, ← cpow_add _ _ hρ0, hF, integral_const_mul,
    show s - 1 + a = s + a - 1 by ring, mul_left_comm]
  congr 2
  refine integral_congr_ae ?_
  filter_upwards [ae_simplexMeasure n] with x hx
  simp only [feynIntegrand, feynMass]
  congr 2
  have e : ∑ i, x i * (ρ ^ 2 + μ i) = ρ ^ 2 * ∑ i, x i + ∑ i, x i * μ i := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [e, hx.2]
  push_cast
  ring

/-- **[P0.FP.r4]** The Feynman-parametrized radial integrand is integrable on
`(0, ∞) × Δ_n` in the strip `0 < Re z < 2 Re Σb`. -/
theorem integrable_radialFeynman {n : ℕ} {μ : Fin (n + 1) → ℝ} {b : Fin (n + 1) → ℂ}
    (hμ : ∀ i, 0 < μ i) (hb : ∀ i, 0 < (b i).re) {z : ℂ} (h₁ : 0 < z.re)
    (h₂ : z.re < 2 * (∑ i, b i).re) :
    Integrable (fun p : ℝ × (Fin (n + 1) → ℝ) => (p.1 : ℂ) ^ (z - 1) *
      (feynWeight b p.2 * ((p.1 : ℂ) ^ 2 + (feynMass μ p.2 : ℂ)) ^ (-(∑ i, b i))))
      ((volume.restrict (Ioi (0 : ℝ))).prod (simplexMeasure n)) := by
  set B := ∑ i, b i
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_min_image Finset.univ μ ⟨0, Finset.mem_univ _⟩
  set k := min (μ i₀) 1
  have hk : 0 < k := lt_min (hμ i₀) one_pos
  have hBre : 0 ≤ B.re := by
    simp only [B, re_sum]; exact Finset.sum_nonneg fun i _ => (hb i).le
  have hmaj := ((integrableOn_radial_majorant h₁ h₂).const_mul (k ^ (-B.re))).mul_prod
    (integrable_feynWeight hb).norm
  refine hmaj.mono' ?_ ?_
  · refine Measurable.aestronglyMeasurable ?_
    unfold feynWeight feynMass
    fun_prop
  · have h1 : ∀ᵐ p ∂(volume.restrict (Ioi (0 : ℝ))).prod (simplexMeasure n), p.1 ∈ Ioi 0 :=
      QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst
        (ae_restrict_mem measurableSet_Ioi)
    have h2 : ∀ᵐ p ∂(volume.restrict (Ioi (0 : ℝ))).prod (simplexMeasure n),
        (∀ i, 0 < p.2 i) ∧ ∑ i, p.2 i = 1 :=
      QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd (ae_simplexMeasure n)
    filter_upwards [h1, h2] with p (hp1 : 0 < p.1) hp2
    have hΔ : k ≤ feynMass μ p.2 :=
      le_feynMass (fun i => (min_le_left _ _).trans (hi₀ i (Finset.mem_univ _))) hp2
    have hpos : 0 < p.1 ^ 2 + feynMass μ p.2 := by nlinarith [sq_nonneg p.1]
    have hle : k * (p.1 ^ 2 + 1) ≤ p.1 ^ 2 + feynMass μ p.2 := by
      have := min_le_right (μ i₀) 1
      nlinarith [sq_nonneg p.1]
    rw [show (p.1 : ℂ) ^ 2 + (feynMass μ p.2 : ℂ) = ((p.1 ^ 2 + feynMass μ p.2 : ℝ) : ℂ) by
      push_cast; ring, norm_mul, norm_mul, norm_cpow_eq_rpow_re_of_pos hp1,
      norm_cpow_eq_rpow_re_of_pos hpos, neg_re]
    have h3 : (p.1 ^ 2 + feynMass μ p.2) ^ (-B.re) ≤ (k * (p.1 ^ 2 + 1)) ^ (-B.re) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hle (by linarith)
    rw [Real.mul_rpow hk.le (by positivity)] at h3
    simp only [sub_re, one_re]
    have : 0 ≤ p.1 ^ (z.re - 1) := Real.rpow_nonneg hp1.le _
    calc p.1 ^ (z.re - 1) * (‖feynWeight b p.2‖ * (p.1 ^ 2 + feynMass μ p.2) ^ (-B.re))
        ≤ p.1 ^ (z.re - 1) * (‖feynWeight b p.2‖ *
            (k ^ (-B.re) * (p.1 ^ 2 + 1) ^ (-B.re))) := by gcongr
      _ = _ := by ring

/-- **[P0.FP.2r] Convergent radial integral of a propagator product at `r = 0`.** For `μᵢ > 0`,
`Re bᵢ > 0` and `0 < Re(s + a) < 2 Re Σb`:
`∫₀^∞ ρ^{s−1} ρ^a ∏ᵢ (ρ² + μᵢ)^{−bᵢ} dρ
  = Γ((s+a)/2) Γ(Σb − (s+a)/2) / (2 ∏Γ(bᵢ)) · ∫_{Δ_n} ∏ xᵢ^{bᵢ−1} (Σ xᵢμᵢ)^{(s+a)/2 − Σb}`.
(Feynman parameters [P0.FP.1a], then Fubini on `(0, ∞) × Δ_n`.) -/
theorem radialIntegral_radialProduct {n : ℕ} (a : ℂ) {μ : Fin (n + 1) → ℝ}
    {b : Fin (n + 1) → ℂ} (hμ : ∀ i, 0 < μ i) (hb : ∀ i, 0 < (b i).re) {s : ℂ}
    (h₁ : 0 < (s + a).re) (h₂ : (s + a).re < 2 * (∑ i, b i).re) :
    radialIntegral s (radialProduct a μ b) =
      Gamma ((s + a) / 2) * Gamma ((∑ i, b i) - (s + a) / 2) / (2 * ∏ i, Gamma (b i)) *
        feynMassIntegral (s + a) μ b := by
  set B := ∑ i, b i
  set z := s + a
  have hΓB : Gamma B ≠ 0 := Gamma_ne_zero_of_re_pos (by
    simp only [B, re_sum]; exact Finset.sum_pos (fun i _ => hb i) Finset.univ_nonempty)
  have hΓP : ∏ i, Gamma (b i) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => Gamma_ne_zero_of_re_pos (hb i)
  have hint := integrable_radialFeynman hμ hb h₁ h₂
  rw [radialIntegral, setIntegral_congr_fun measurableSet_Ioi
    (fun ρ (hρ : 0 < ρ) => radialProduct_feynman a hμ hb s hρ), integral_const_mul,
    integral_integral_swap hint]
  have hin : ∀ᵐ x ∂simplexMeasure n, ∫ ρ in Ioi (0 : ℝ), (ρ : ℂ) ^ (z - 1) *
      (feynWeight b x * ((ρ : ℂ) ^ 2 + (feynMass μ x : ℂ)) ^ (-B)) =
      Gamma (z / 2) * Gamma (B - z / 2) / (2 * Gamma B) *
        (feynWeight b x * ((feynMass μ x : ℝ) : ℂ) ^ (z / 2 - B)) := by
    filter_upwards [ae_simplexMeasure n] with x hx
    have hΔ : 0 < feynMass μ x :=
      Finset.sum_pos (fun i _ => mul_pos (hx.1 i) (hμ i)) Finset.univ_nonempty
    have hsl : ((feynMass μ x : ℝ) : ℂ) ∈ slitPlane := ofReal_mem_slitPlane.mpr hΔ
    simp_rw [mul_left_comm _ (feynWeight b x)]
    rw [integral_const_mul, radialIntegralC_eq hsl h₁ h₂, propagatorClosedFormC]
    ring
  rw [integral_congr_ae hin, integral_const_mul, feynMassIntegral]
  field_simp
  simp only [B]
  ring

/-! ### Continuation in `s` -/

/-- **[P0.FP.c1]** Admissibility data for a finite product of admissible factors. -/
theorem nonempty_radialAdmissible_prod {ι : Type*} (S : Finset ι) (h : ι → ℝ → ℂ)
    (hh : ∀ i ∈ S, Nonempty (RadialAdmissible (h i))) :
    Nonempty (RadialAdmissible fun ρ => ∏ i ∈ S, h i ρ) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨(scalelessAdmissible 0).congr fun ρ _ => ?_⟩
    simp
  | insert j S hj ih =>
    obtain ⟨Aj⟩ := hh j (Finset.mem_insert_self _ _)
    obtain ⟨AS⟩ := ih fun i hi => hh i (Finset.mem_insert_of_mem hi)
    refine ⟨(Aj.mul AS).congr fun ρ _ => ?_⟩
    simp [Finset.prod_insert hj]

/-- **[P0.FP.c2]** Admissibility of a single factor `(ρ² + μ)^{−b}`, `μ > 0`. -/
theorem nonempty_radialAdmissible_factor {μ : ℝ} (hμ : 0 < μ) (b : ℂ) :
    Nonempty (RadialAdmissible fun ρ : ℝ => ((ρ ^ 2 + μ : ℝ) : ℂ) ^ (-b)) := by
  have heq := pow_propagator_eqOn hμ b 0
  simp only [pow_zero, one_mul, Nat.cast_zero, mul_zero] at heq
  exact ⟨(propagatorAdmissible 0 b (Real.sqrt_pos.mpr hμ)).congr fun ρ hρ => (heq hρ).symm⟩

/-- **[P0.FP.c3] Admissibility of the product integrand** `ρ^a ∏ᵢ (ρ² + μᵢ)^{−bᵢ}`, `μᵢ > 0`. -/
theorem nonempty_radialAdmissible_radialProduct {n : ℕ} (a : ℂ) {μ : Fin (n + 1) → ℝ}
    (hμ : ∀ i, 0 < μ i) (b : Fin (n + 1) → ℂ) :
    Nonempty (RadialAdmissible (radialProduct a μ b)) := by
  obtain ⟨P⟩ := nonempty_radialAdmissible_prod Finset.univ
    (fun i ρ => ((ρ ^ 2 + μ i : ℝ) : ℂ) ^ (-b i))
    (fun i _ => nonempty_radialAdmissible_factor (hμ i) (b i))
  exact ⟨(scalelessAdmissible a).mul P⟩

/-- **[P0.FP.c4]** In the strip `0 < Re(s + a) < 2 Re Σb`, `ρ^{s−1} ρ^a ∏ (ρ² + μᵢ)^{−bᵢ}` is
integrable on `(0, ∞)`. -/
theorem integrableOn_radialProduct {n : ℕ} (a : ℂ) {μ : Fin (n + 1) → ℝ}
    {b : Fin (n + 1) → ℂ} (hμ : ∀ i, 0 < μ i) (hb : ∀ i, 0 < (b i).re) {s : ℂ}
    (h₁ : 0 < (s + a).re) (h₂ : (s + a).re < 2 * (∑ i, b i).re) :
    IntegrableOn (fun ρ : ℝ => (ρ : ℂ) ^ (s - 1) * radialProduct a μ b ρ) (Ioi 0) := by
  obtain ⟨A⟩ := nonempty_radialAdmissible_radialProduct a hμ b
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_min_image Finset.univ μ ⟨0, Finset.mem_univ _⟩
  set k := min (μ i₀) 1
  have hk : 0 < k := lt_min (hμ i₀) one_pos
  have hcont : ContinuousOn (fun ρ : ℝ => (ρ : ℂ) ^ (s - 1) * radialProduct a μ b ρ) (Ioi 0) :=
    (continuousOn_rpow_complex (s - 1)).mul A.cont
  refine Integrable.mono' ((integrableOn_radial_majorant h₁ h₂).const_mul
    (k ^ (-(∑ i, b i).re))) (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with ρ (hρ : 0 < ρ)
  have hρ0 : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
  rw [radialProduct, ← mul_assoc, ← cpow_add _ _ hρ0, norm_mul, norm_cpow_eq_rpow_re_of_pos hρ,
    norm_prod]
  have hfac : ∀ i, ‖((ρ ^ 2 + μ i : ℝ) : ℂ) ^ (-b i)‖ ≤ k ^ (-(b i).re) *
      (ρ ^ 2 + 1) ^ (-(b i).re) := by
    intro i
    have hpos : 0 < ρ ^ 2 + μ i := by have := hμ i; positivity
    rw [norm_cpow_eq_rpow_re_of_pos hpos, neg_re, ← Real.mul_rpow hk.le (by positivity)]
    refine Real.rpow_le_rpow_of_nonpos (by positivity) ?_ (by linarith [hb i])
    have := min_le_right (μ i₀) 1
    have := (min_le_left (μ i₀) 1).trans (hi₀ i (Finset.mem_univ _))
    nlinarith [sq_nonneg ρ]
  have hprod : ∏ i, ‖((ρ ^ 2 + μ i : ℝ) : ℂ) ^ (-b i)‖ ≤
      k ^ (-(∑ i, b i).re) * (ρ ^ 2 + 1) ^ (-(∑ i, b i).re) := by
    calc ∏ i, ‖((ρ ^ 2 + μ i : ℝ) : ℂ) ^ (-b i)‖
        ≤ ∏ i, (k ^ (-(b i).re) * (ρ ^ 2 + 1) ^ (-(b i).re)) :=
          Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) fun i _ => hfac i
      _ = _ := by
        rw [Finset.prod_mul_distrib, re_sum, ← Finset.sum_neg_distrib,
          Real.rpow_sum_of_pos hk, Real.rpow_sum_of_pos (by positivity)]
  have hre : (s - 1 + a).re = (s + a).re - 1 := by simp; ring
  rw [hre]
  calc ρ ^ ((s + a).re - 1) * ∏ i, ‖((ρ ^ 2 + μ i : ℝ) : ℂ) ^ (-b i)‖
      ≤ ρ ^ ((s + a).re - 1) * (k ^ (-(∑ i, b i).re) * (ρ ^ 2 + 1) ^ (-(∑ i, b i).re)) :=
        mul_le_mul_of_nonneg_left hprod (Real.rpow_nonneg hρ.le _)
    _ = _ := by ring

/-- **[P0.FP.c5] Identity theorem.** Two functions meromorphic on `ℂ` that agree on a nonempty
open set agree off a discrete set. -/
theorem eventuallyEq_codiscrete_of_eqOn {F G : ℂ → ℂ} (hF : MeromorphicOn F univ)
    (hG : MeromorphicOn G univ) {U : Set ℂ} (hU : IsOpen U) (hne : U.Nonempty)
    (hFG : EqOn F G U) : F =ᶠ[codiscrete ℂ] G := by
  obtain ⟨x₀, hx₀⟩ := hne
  have hh : MeromorphicOn (F - G) univ := hF.sub hG
  have htop : meromorphicOrderAt (F - G) x₀ = ⊤ := by
    rw [meromorphicOrderAt_eq_top_iff]
    filter_upwards [nhdsWithin_le_nhds (hU.mem_nhds hx₀)] with z hz
    simp [hFG hz]
  have hall : ∀ y, ∀ᶠ z in 𝓝[≠] y, F z = G z := fun y => by
    have := hh.meromorphicOrderAt_eq_top_of_isPreconnected isPreconnected_univ (mem_univ x₀)
      (mem_univ y) htop
    rw [meromorphicOrderAt_eq_top_iff] at this
    filter_upwards [this] with z hz
    simpa [sub_eq_zero] using hz
  exact mem_codiscrete_iff_forall_mem_nhdsNE.mpr hall

/-- **[P0.FP.h1] Holomorphy of a parametric integral over a general measure** (the argument of
[P0.E2.h1], with `μ`-a.e. hypotheses). If `z ↦ F z x` is holomorphic on `B(z₀, R)` for a.e. `x`,
with a bound uniform on the ball by an integrable function, the integral is complex
differentiable at `z₀`. -/
theorem differentiableAt_integral_of_holo {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {F : ℂ → α → ℂ} {z₀ : ℂ} {R : ℝ} (hR : 0 < R) {bound : α → ℝ} (hb : Integrable bound μ)
    (hmeas : ∀ z ∈ Metric.ball z₀ R, AEStronglyMeasurable (F z) μ)
    (hdiff : ∀ᵐ x ∂μ, DifferentiableOn ℂ (fun z => F z x) (Metric.ball z₀ R))
    (hbd : ∀ᵐ x ∂μ, ∀ z ∈ Metric.ball z₀ R, ‖F z x‖ ≤ bound x) :
    DifferentiableAt ℂ (fun z => ∫ x, F z x ∂μ) z₀ := by
  set r := R / 4 with hr
  have hr0 : 0 < r := by positivity
  set F' : ℂ → α → ℂ := fun z x => deriv (fun w => F w x) z
  have hball : ∀ z ∈ Metric.ball z₀ (R / 2), Metric.closedBall z r ⊆ Metric.ball z₀ R := by
    intro z hz w hw
    rw [Metric.mem_ball] at hz ⊢
    rw [Metric.mem_closedBall] at hw
    calc dist w z₀ ≤ dist w z + dist z z₀ := dist_triangle _ _ _
      _ < R := by linarith
  have hderiv : ∀ᵐ x ∂μ, ∀ z ∈ Metric.ball z₀ (R / 2),
      HasDerivAt (fun w => F w x) (F' z x) z := by
    filter_upwards [hdiff] with x hx z hz
    exact (hx.differentiableAt (Metric.isOpen_ball.mem_nhds
      (hball z hz (Metric.mem_closedBall_self hr0.le)))).hasDerivAt
  have hF'bd : ∀ᵐ x ∂μ, ∀ z ∈ Metric.ball z₀ (R / 2), ‖F' z x‖ ≤ bound x / r := by
    filter_upwards [hdiff, hbd] with x hx hxb z hz
    apply Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr0
    · refine DifferentiableOn.diffContOnCl ?_
      rw [closure_ball z hr0.ne']
      exact hx.mono (hball z hz)
    · intro w hw
      exact hxb w (hball z hz (Metric.sphere_subset_closedBall hw))
  have hz₀ : z₀ ∈ Metric.ball z₀ (R / 2) := Metric.mem_ball_self (by positivity)
  have hF'meas : AEStronglyMeasurable (F' z₀) μ := by
    set δ : ℕ → ℂ := fun n => ((r / n : ℝ) : ℂ)
    have hδR : ∀ n, z₀ + δ n ∈ Metric.ball z₀ R := fun n => by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
      simp only [δ, norm_real, Real.norm_eq_abs]
      rcases Nat.eq_zero_or_pos n with h | h
      · simp [h, hR]
      · rw [abs_of_nonneg (by positivity), div_lt_iff₀ (by exact_mod_cast h)]
        have : (1 : ℝ) ≤ n := by exact_mod_cast h
        nlinarith
    have hδlim : Tendsto δ atTop (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have := (continuous_ofReal.tendsto 0).comp (tendsto_const_div_atTop_nhds_zero_nat r)
        simpa [δ, Function.comp_def] using this
      · filter_upwards [eventually_gt_atTop 0] with n hn
        simp only [δ, mem_compl_iff, mem_singleton_iff, ofReal_eq_zero]
        exact (div_pos hr0 (by exact_mod_cast hn)).ne'
    refine aestronglyMeasurable_of_tendsto_ae atTop
      (f := fun n x => (δ n)⁻¹ • (F (z₀ + δ n) x - F z₀ x)) (fun n => ?_) ?_
    · exact ((hmeas _ (hδR n)).sub (hmeas z₀ (Metric.mem_ball_self hR))).const_smul
        ((δ n)⁻¹ : ℂ)
    · filter_upwards [hderiv] with x hx
      exact (hx z₀ hz₀).tendsto_slope_zero.comp hδlim
  have hF_int : Integrable (F z₀) μ :=
    hb.mono' (hmeas z₀ (Metric.mem_ball_self hR)) (by
      filter_upwards [hbd] with x hx
      exact hx z₀ (Metric.mem_ball_self hR))
  obtain ⟨-, h⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ)
    (F := F) (F' := F') (x₀ := z₀) (bound := fun x => bound x / r)
    (Metric.ball_mem_nhds z₀ (by positivity : 0 < R / 2))
    (Filter.eventually_of_mem (Metric.ball_mem_nhds z₀ hR) hmeas) hF_int hF'meas
    hF'bd (hb.div_const r) hderiv
  exact h.differentiableAt

/-- **[P0.FP.h2]** For `Δ ∈ [m, M]`, `m > 0`, and `t ∈ [t₁, t₂]`:
`Δ^t ≤ m^{t₁} + m^{t₂} + M^{t₁} + M^{t₂}`. -/
theorem rpow_le_of_mem_Icc {m M Δ t t₁ t₂ : ℝ} (hm : 0 < m) (hΔ : Δ ∈ Icc m M)
    (ht : t ∈ Icc t₁ t₂) : Δ ^ t ≤ m ^ t₁ + m ^ t₂ + M ^ t₁ + M ^ t₂ := by
  obtain ⟨h1, h2⟩ := hΔ
  have hM : 0 < M := hm.trans_le (h1.trans h2)
  have pm1 := Real.rpow_nonneg hm.le t₁
  have pm2 := Real.rpow_nonneg hm.le t₂
  have pM1 := Real.rpow_nonneg hM.le t₁
  have pM2 := Real.rpow_nonneg hM.le t₂
  have key : ∀ c : ℝ, 0 < c → c ^ t ≤ c ^ t₁ + c ^ t₂ := by
    intro c hc
    rcases le_or_gt 1 c with hc1 | hc1
    · have := Real.rpow_le_rpow_of_exponent_le hc1 ht.2
      linarith [Real.rpow_nonneg hc.le t₁]
    · have := Real.rpow_le_rpow_of_exponent_ge hc hc1.le ht.1
      linarith [Real.rpow_nonneg hc.le t₂]
  rcases le_or_gt 0 t with h0 | h0
  · have := Real.rpow_le_rpow (hm.le.trans h1) h2 h0
    linarith [key M hM]
  · have := Real.rpow_le_rpow_of_nonpos hm h1 h0.le
    linarith [key m hm]

/-- **[P0.FP.h3] The Feynman-parameter integral is entire in `z`** (all `μᵢ > 0`, `Re bᵢ > 0`). -/
theorem differentiable_feynMassIntegral {n : ℕ} {μ : Fin (n + 1) → ℝ} {b : Fin (n + 1) → ℂ}
    (hμ : ∀ i, 0 < μ i) (hb : ∀ i, 0 < (b i).re) :
    Differentiable ℂ fun z => feynMassIntegral z μ b := by
  intro z₀
  set B := ∑ i, b i
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_min_image Finset.univ μ ⟨0, Finset.mem_univ _⟩
  obtain ⟨i₁, -, hi₁⟩ := Finset.exists_max_image Finset.univ μ ⟨0, Finset.mem_univ _⟩
  set m := μ i₀
  set M := μ i₁
  have hm : 0 < m := hμ i₀
  set t₁ := (z₀ / 2 - B).re - 1
  set t₂ := (z₀ / 2 - B).re + 1
  set C := m ^ t₁ + m ^ t₂ + M ^ t₁ + M ^ t₂
  have hΔ : ∀ᵐ x ∂simplexMeasure n, feynMass μ x ∈ Icc m M := by
    filter_upwards [ae_simplexMeasure n] with x hx
    refine ⟨le_feynMass (fun i => hi₀ i (Finset.mem_univ _)) hx, ?_⟩
    calc feynMass μ x ≤ ∑ i, x i * M := Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_left (hi₁ i (Finset.mem_univ _)) (hx.1 i).le
      _ = M := by rw [← Finset.sum_mul, hx.2, one_mul]
  refine differentiableAt_integral_of_holo (R := 1) one_pos
    (bound := fun x => ‖feynWeight b x‖ * C) ((integrable_feynWeight hb).norm.mul_const C)
    (fun z _ => by
      refine Measurable.aestronglyMeasurable ?_
      unfold feynWeight feynMass
      fun_prop) ?_ ?_
  · filter_upwards [hΔ] with x hx
    have hpos : 0 < feynMass μ x := hm.trans_le hx.1
    intro z _
    refine (DifferentiableAt.mul (differentiableAt_const _) ?_).differentiableWithinAt
    exact ((differentiableAt_id.div_const 2).sub (differentiableAt_const _)).const_cpow
      (Or.inl (by exact_mod_cast hpos.ne'))
  · filter_upwards [hΔ] with x hx z hz
    have hpos : 0 < feynMass μ x := hm.trans_le hx.1
    rw [norm_mul, norm_cpow_eq_rpow_re_of_pos hpos]
    refine mul_le_mul_of_nonneg_left (rpow_le_of_mem_Icc hm hx ?_) (norm_nonneg _)
    have hd : ‖z - z₀‖ < 1 := by rwa [Metric.mem_ball, dist_eq_norm] at hz
    have hre : |(z / 2 - B).re - (z₀ / 2 - B).re| ≤ ‖z - z₀‖ / 2 := by
      have : (z / 2 - B).re - (z₀ / 2 - B).re = ((z - z₀) / 2).re := by simp; ring
      rw [this]
      calc |((z - z₀) / 2).re| ≤ ‖(z - z₀) / 2‖ := abs_re_le_norm _
        _ = ‖z - z₀‖ / 2 := by rw [norm_div]; simp
    constructor <;> [skip; skip] <;>
      · have := abs_le.mp hre
        simp only [t₁, t₂]
        linarith [this.1, this.2]

/-- **[P0.FP.h4]** The closed-form right side of [P0.FP.3] is meromorphic in `s`. -/
theorem meromorphicOn_productClosedForm {n : ℕ} (a : ℂ) {μ : Fin (n + 1) → ℝ}
    {b : Fin (n + 1) → ℂ} (hμ : ∀ i, 0 < μ i) (hb : ∀ i, 0 < (b i).re) :
    MeromorphicOn (fun s => (Real.pi : ℂ) ^ (s / 2) * Gamma ((s + a) / 2) / Gamma (s / 2) *
      Gamma ((∑ i, b i) - (s + a) / 2) / (∏ i, Gamma (b i)) *
        feynMassIntegral (s + a) μ b) univ := by
  intro s _
  have hpi : AnalyticAt ℂ (fun s : ℂ => (Real.pi : ℂ) ^ (s / 2)) s :=
    analyticAt_const.cpow (by fun_prop) (ofReal_mem_slitPlane.mpr Real.pi_pos)
  have hinv : AnalyticAt ℂ (fun s : ℂ => (Gamma (s / 2))⁻¹) s :=
    (differentiable_one_div_Gamma.comp (f := fun s : ℂ => s / 2) (by fun_prop)).analyticAt s
  have hF : AnalyticAt ℂ (fun s => feynMassIntegral (s + a) μ b) s :=
    ((differentiable_feynMassIntegral hμ hb).comp (f := fun s : ℂ => s + a)
      (by fun_prop)).analyticAt s
  have hG1 : MeromorphicAt (fun s : ℂ => Gamma ((s + a) / 2)) s :=
    (Meromorphic.Gamma _).comp_analyticAt (by fun_prop)
  have hG2 : MeromorphicAt (fun s : ℂ => Gamma ((∑ i, b i) - (s + a) / 2)) s :=
    (Meromorphic.Gamma _).comp_analyticAt (by fun_prop)
  have e : (fun s => (Real.pi : ℂ) ^ (s / 2) * Gamma ((s + a) / 2) / Gamma (s / 2) *
      Gamma ((∑ i, b i) - (s + a) / 2) / (∏ i, Gamma (b i)) * feynMassIntegral (s + a) μ b) =
      fun s => (Real.pi : ℂ) ^ (s / 2) * Gamma ((s + a) / 2) * (Gamma (s / 2))⁻¹ *
        Gamma ((∑ i, b i) - (s + a) / 2) * (∏ i, Gamma (b i))⁻¹ *
          feynMassIntegral (s + a) μ b := by
    funext s; simp only [div_eq_mul_inv]
  rw [e]
  exact ((((hpi.meromorphicAt.mul hG1).mul hinv.meromorphicAt).mul hG2).mul
    (MeromorphicAt.const _ s)).mul hF.meromorphicAt

/-- **[P0.FP.3] Propagator products at `r = 0`, all masses positive** (task 2, with a numerator
power `ρ^a`). For `μᵢ > 0` and `Re bᵢ > 0`, off a discrete set of `s`:
`∫ dˢl (l²)^{a/2} ∏ᵢ (l² + μᵢ)^{−bᵢ}
  = π^{s/2} Γ((s+a)/2)/Γ(s/2) · Γ(Σb − (s+a)/2)/∏Γ(bᵢ)
    · ∫_{Δ_n} ∏ xᵢ^{bᵢ−1} (Σ xᵢμᵢ)^{(s+a)/2 − Σb}`.
For `a = 0` this is `π^{s/2} Γ(Σb − s/2)/∏Γ(bᵢ) · ∫_{Δ_n} …`. Proof: equality in the
convergence strip `0 < Re(s + a) < 2 Re Σb` ([P0.FP.2r], [P0.3]), then the identity theorem; both
sides are meromorphic ([P0.7], [P0.FP.h4]). -/
theorem radialDimReg_radialProduct {n : ℕ} (a : ℂ) {μ : Fin (n + 1) → ℝ}
    {b : Fin (n + 1) → ℂ} (hμ : ∀ i, 0 < μ i) (hb : ∀ i, 0 < (b i).re) :
    (fun s => radialDimReg.integral s 0 (fun _ ρ => radialProduct a μ b ρ)) =ᶠ[codiscrete ℂ]
      fun s => (Real.pi : ℂ) ^ (s / 2) * Gamma ((s + a) / 2) / Gamma (s / 2) *
        Gamma ((∑ i, b i) - (s + a) / 2) / (∏ i, Gamma (b i)) *
          feynMassIntegral (s + a) μ b := by
  obtain ⟨A⟩ := nonempty_radialAdmissible_radialProduct a hμ b
  set B := ∑ i, b i
  have hBre : 0 < B.re := by
    simp only [B, re_sum]; exact Finset.sum_pos (fun i _ => hb i) Finset.univ_nonempty
  set U := {s : ℂ | 0 < (s + a).re ∧ (s + a).re < 2 * B.re}
  have hc : Continuous fun s : ℂ => (s + a).re := continuous_re.comp (continuous_id.add
    continuous_const)
  have hU : IsOpen U := by
    rw [show U = {s : ℂ | 0 < (s + a).re} ∩ {s : ℂ | (s + a).re < 2 * B.re} from rfl]
    exact (isOpen_lt continuous_const hc).inter (isOpen_lt hc continuous_const)
  have hne : U.Nonempty := by
    refine ⟨(B.re : ℂ) - a, ?_, ?_⟩ <;>
      rw [show ((B.re : ℂ) - a + a).re = B.re by simp] <;> linarith
  have hF : MeromorphicOn (fun s => sphereArea s * radialDR A 1 s) univ := fun s _ =>
    (analyticAt_sphereArea s).meromorphicAt.mul (meromorphicOn_radialDR A one_pos s trivial)
  have hEq : EqOn (fun s => sphereArea s * radialDR A 1 s)
      (fun s => (Real.pi : ℂ) ^ (s / 2) * Gamma ((s + a) / 2) / Gamma (s / 2) *
        Gamma (B - (s + a) / 2) / (∏ i, Gamma (b i)) * feynMassIntegral (s + a) μ b) U := by
    intro s ⟨h₁, h₂⟩
    simp only
    rw [radialDR_eq_radialIntegral A one_pos (integrableOn_radialProduct a hμ hb h₁ h₂),
      radialIntegral_radialProduct a hμ hb h₁ h₂, sphereArea]
    ring
  filter_upwards [radialDimReg_zero (fun _ ρ => radialProduct a μ b ρ),
    eventuallyEq_codiscrete_of_eqOn hF (meromorphicOn_productClosedForm a hμ hb) hU hne hEq]
    with s h1 h2
  rw [h1, radialDRAny_eq A]
  exact h2

/-- **[P0.FP.3a] Task 2 in terms of `propagatorProduct`.** For real masses `Mᵢ > 0`, the `r = 0`
propagator product `∏ᵢ (l² + Mᵢ²)^{−bᵢ}` ([H1.d5]) has, off a discrete set of `s`, the regulated
value `π^{s/2} Γ(Σb − s/2)/∏Γ(bᵢ) · ∫_{Δ_n} ∏ xᵢ^{bᵢ−1} (Σ xᵢ Mᵢ²)^{s/2 − Σb}`. -/
theorem radialDimReg_propagatorProduct_zero {n : ℕ} {M : Fin (n + 1) → ℝ}
    {b : Fin (n + 1) → ℂ} (hM : ∀ i, 0 < M i) (hb : ∀ i, 0 < (b i).re) :
    (fun s => radialDimReg.integral s 0
        (propagatorProduct 0 (List.ofFn fun i => (0, M i, b i)))) =ᶠ[codiscrete ℂ]
      fun s => (Real.pi : ℂ) ^ (s / 2) * Gamma ((∑ i, b i) - s / 2) / (∏ i, Gamma (b i)) *
        feynMassIntegral s (fun i => M i ^ 2) b := by
  have hcongr : EqOn (propagatorProduct 0 (List.ofFn fun i => (0, M i, b i)) 0)
      ((fun _ ρ => radialProduct 0 (fun i => M i ^ 2) b ρ :
        DRIntegrand 0) 0) (Ioi 0) := by
    intro ρ _
    simp only [propagatorProduct, radialProduct, List.map_ofFn, List.prod_ofFn,
      Function.comp_def, cpow_zero, one_mul]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp [propagatorIntegrand]
  filter_upwards [radialDimReg_zero_congr
      (f := propagatorProduct 0 (List.ofFn fun i => (0, M i, b i)))
      (g := fun _ ρ => radialProduct 0 (fun i => M i ^ 2) b ρ) hcongr,
    radialDimReg_radialProduct 0 (μ := fun i => M i ^ 2) (fun i => by have := hM i; positivity)
      hb, gamma_ne_zero_codiscrete 0] with s h1 h2 h3
  rw [h1, h2]
  simp only [add_zero]
  have := h3.1
  field_simp

/-! ### Numerators, massless lines and the two-point bubble (tasks 3–5) -/

/-- **[P0.FP.4] Numerators `(l²)^k` at `r = 0`** (task 4). For `μᵢ > 0`, `Re bᵢ > 0`, `k : ℕ`,
off a discrete set of `s`:
`∫ dˢl (l²)^k ∏ᵢ (l² + μᵢ)^{−bᵢ} = π^{s/2} Γ(s/2 + k)/Γ(s/2) · Γ(Σb − s/2 − k)/∏Γ(bᵢ)
  · ∫_{Δ_n} ∏ xᵢ^{bᵢ−1} (Σ xᵢμᵢ)^{s/2 + k − Σb}`.
The numerator only shifts `s` in the radial integral (`ρ^{s−1} ρ^{2k} = ρ^{s+2k−1}`), which is
[P0.FP.3] with `a = 2k`. -/
theorem radialDimReg_numerator {n : ℕ} (k : ℕ) {μ : Fin (n + 1) → ℝ} {b : Fin (n + 1) → ℂ}
    (hμ : ∀ i, 0 < μ i) (hb : ∀ i, 0 < (b i).re) :
    (fun s => radialDimReg.integral s 0
        (fun _ ρ => ((ρ ^ 2 : ℝ) : ℂ) ^ k * ∏ i, ((ρ ^ 2 + μ i : ℝ) : ℂ) ^ (-b i)))
      =ᶠ[codiscrete ℂ] fun s => (Real.pi : ℂ) ^ (s / 2) * Gamma (s / 2 + k) / Gamma (s / 2) *
        Gamma ((∑ i, b i) - s / 2 - k) / (∏ i, Gamma (b i)) *
          feynMassIntegral (s + 2 * k) μ b := by
  have hcongr : EqOn ((fun _ ρ => ((ρ ^ 2 : ℝ) : ℂ) ^ k * ∏ i, ((ρ ^ 2 + μ i : ℝ) : ℂ) ^ (-b i) :
      DRIntegrand 0) 0) ((fun _ ρ => radialProduct (2 * k) μ b ρ : DRIntegrand 0) 0)
      (Ioi 0) := by
    intro ρ (hρ : 0 < ρ)
    simp only [radialProduct]
    rw [← sq_cpow_ofReal hρ.le, cpow_natCast, ofReal_pow]
  filter_upwards [radialDimReg_zero_congr
      (f := fun _ ρ => ((ρ ^ 2 : ℝ) : ℂ) ^ k * ∏ i, ((ρ ^ 2 + μ i : ℝ) : ℂ) ^ (-b i))
      (g := fun _ ρ => radialProduct (2 * k) μ b ρ) hcongr,
      radialDimReg_radialProduct (2 * k) hμ hb]
    with s h1 h2
  rw [h1, h2, show (s + 2 * k) / 2 = s / 2 + k by ring,
    show (∑ i, b i) - (s / 2 + k) = (∑ i, b i) - s / 2 - k by ring]

/-- **[P0.FP.4a]** `Γ(z + 1)/Γ(z) = z` wherever `Γ(z) ≠ 0`. -/
theorem Gamma_add_one_div {z : ℂ} (h : Gamma z ≠ 0) : Gamma (z + 1) / Gamma z = z := by
  have hz : z ≠ 0 := fun hz => h (by rw [hz, Gamma_zero])
  rw [Gamma_add_one z hz, mul_div_assoc, div_self h, mul_one]

/-- **[P0.FP.4b] One power of `l²`** (Peskin–Schroeder (A.45) pattern): off a discrete set,
`∫ dˢl l² ∏ᵢ (l² + μᵢ)^{−bᵢ} = π^{s/2} (s/2) Γ(Σb − s/2 − 1)/∏Γ(bᵢ) · ∫_{Δ_n} … ^{s/2 + 1 − Σb}`. -/
theorem radialDimReg_numerator_one {n : ℕ} {μ : Fin (n + 1) → ℝ} {b : Fin (n + 1) → ℂ}
    (hμ : ∀ i, 0 < μ i) (hb : ∀ i, 0 < (b i).re) :
    (fun s => radialDimReg.integral s 0
        (fun _ ρ => ((ρ ^ 2 : ℝ) : ℂ) * ∏ i, ((ρ ^ 2 + μ i : ℝ) : ℂ) ^ (-b i)))
      =ᶠ[codiscrete ℂ] fun s => (Real.pi : ℂ) ^ (s / 2) * (s / 2) *
        Gamma ((∑ i, b i) - s / 2 - 1) / (∏ i, Gamma (b i)) *
          feynMassIntegral (s + 2) μ b := by
  filter_upwards [radialDimReg_numerator 1 hμ hb, gamma_ne_zero_codiscrete 0] with s h1 h3
  simp only [pow_one, Nat.cast_one, mul_one] at h1
  rw [h1, mul_div_assoc ((Real.pi : ℂ) ^ (s / 2)), Gamma_add_one_div h3.1]

/-- **[P0.FP.4c] Two powers of `l²`** (Peskin–Schroeder (A.47) pattern): off a discrete set,
`∫ dˢl (l²)² ∏ᵢ (l² + μᵢ)^{−bᵢ}
  = π^{s/2} (s/2)(s/2 + 1) Γ(Σb − s/2 − 2)/∏Γ(bᵢ) · ∫_{Δ_n} … ^{s/2 + 2 − Σb}`. -/
theorem radialDimReg_numerator_two {n : ℕ} {μ : Fin (n + 1) → ℝ} {b : Fin (n + 1) → ℂ}
    (hμ : ∀ i, 0 < μ i) (hb : ∀ i, 0 < (b i).re) :
    (fun s => radialDimReg.integral s 0
        (fun _ ρ => ((ρ ^ 2 : ℝ) : ℂ) ^ 2 * ∏ i, ((ρ ^ 2 + μ i : ℝ) : ℂ) ^ (-b i)))
      =ᶠ[codiscrete ℂ] fun s => (Real.pi : ℂ) ^ (s / 2) * (s / 2 * (s / 2 + 1)) *
        Gamma ((∑ i, b i) - s / 2 - 2) / (∏ i, Gamma (b i)) *
          feynMassIntegral (s + 2 * 2) μ b := by
  filter_upwards [radialDimReg_numerator 2 hμ hb, gamma_ne_zero_codiscrete 0] with s h1 h3
  have hs0 : s / 2 ≠ 0 := fun h => h3.1 (by rw [h]; exact Gamma_zero)
  have hs1 : s / 2 + 1 ≠ 0 := fun h => h3.1 (by
    rw [show s / 2 = -1 by linear_combination h]
    exact (Gamma_eq_zero_iff _).mpr ⟨1, by simp⟩)
  rw [h1, show s / 2 + ((2 : ℕ) : ℂ) = (s / 2 + 1) + 1 by push_cast; ring,
    Gamma_add_one _ hs1, Gamma_add_one _ hs0, show ((2 : ℕ) : ℂ) = 2 by norm_num]
  have := h3.1
  field_simp

/-- **[P0.FP.5] Massless lines** (task 3, the collinear pinch). At `r = 0` a massless line is a
power of `l²`, so massless lines combine into the numerator `(l²)^{−c}` and Feynman parameters are
needed only for the massive lines. For `c ∈ ℂ`, `μᵢ > 0`, `Re bᵢ > 0`, off a discrete set of `s`:
`∫ dˢl (l²)^{−c} ∏ᵢ (l² + μᵢ)^{−bᵢ}
  = π^{s/2} Γ(s/2 − c)/Γ(s/2) · Γ(c + Σb − s/2)/∏Γ(bᵢ)
    · ∫_{Δ_n} ∏ xᵢ^{bᵢ−1} (Σ xᵢμᵢ)^{s/2 − c − Σb}`.
The parameter integral is over the massive lines only, where `Σ xᵢμᵢ ≥ min μ > 0`, so it is entire
in `s`: no continuation in the Feynman parameters (and no `endpointDR`) is needed. The collinear
pole sits in `Γ(s/2 − c)`. This is equivalent to the full-simplex form with `μ = 0` on the massless
lines wherever the latter converges (for one massless line, [P0.FP.5c]). -/
theorem radialDimReg_massless {n : ℕ} (c : ℂ) {μ : Fin (n + 1) → ℝ} {b : Fin (n + 1) → ℂ}
    (hμ : ∀ i, 0 < μ i) (hb : ∀ i, 0 < (b i).re) :
    (fun s => radialDimReg.integral s 0
        (fun _ ρ => ((ρ ^ 2 : ℝ) : ℂ) ^ (-c) * ∏ i, ((ρ ^ 2 + μ i : ℝ) : ℂ) ^ (-b i)))
      =ᶠ[codiscrete ℂ] fun s => (Real.pi : ℂ) ^ (s / 2) * Gamma (s / 2 - c) / Gamma (s / 2) *
        Gamma (c + (∑ i, b i) - s / 2) / (∏ i, Gamma (b i)) *
          feynMassIntegral (s - 2 * c) μ b := by
  have hcongr : EqOn ((fun _ ρ => ((ρ ^ 2 : ℝ) : ℂ) ^ (-c) *
      ∏ i, ((ρ ^ 2 + μ i : ℝ) : ℂ) ^ (-b i) : DRIntegrand 0) 0)
      ((fun _ ρ => radialProduct (-2 * c) μ b ρ : DRIntegrand 0) 0) (Ioi 0) := by
    intro ρ (hρ : 0 < ρ)
    simp only [radialProduct]
    rw [ofReal_pow, sq_cpow_ofReal hρ.le, show 2 * -c = -2 * c by ring]
  filter_upwards [radialDimReg_zero_congr
      (f := fun _ ρ => ((ρ ^ 2 : ℝ) : ℂ) ^ (-c) * ∏ i, ((ρ ^ 2 + μ i : ℝ) : ℂ) ^ (-b i))
      (g := fun _ ρ => radialProduct (-2 * c) μ b ρ) hcongr,
      radialDimReg_radialProduct (-2 * c) hμ hb]
    with s h1 h2
  rw [h1, h2, show s + -2 * c = s - 2 * c by ring, show (s - 2 * c) / 2 = s / 2 - c by ring,
    show (∑ i, b i) - (s / 2 - c) = c + (∑ i, b i) - s / 2 by ring]

/-- **[P0.FP.5a]** With one massive line the Feynman-parameter integral is a pure power:
`∫_{Δ₀} … = μ₀^{z/2 − b₀}`. -/
theorem feynMassIntegral_zero (z : ℂ) (μ : Fin 1 → ℝ) (b : Fin 1 → ℂ) :
    feynMassIntegral z μ b = ((μ 0 : ℝ) : ℂ) ^ (z / 2 - b 0) := by
  simp [feynMassIntegral, simplexMeasure, feynWeight, feynMass]

/-- **[P0.FP.5b] Two propagators, one massless** (`μ₁ = 0`, `μ₂ = μ > 0`; task 3, worked case).
Off a discrete set of `s`:
`∫ dˢl (l²)^{−c} (l² + μ)^{−b} = π^{s/2} Γ(s/2 − c) Γ(c + b − s/2)/(Γ(s/2) Γ(b)) · μ^{s/2 − c − b}`.
-/
theorem radialDimReg_massless_massive (c b : ℂ) {μ : ℝ} (hμ : 0 < μ) (hb : 0 < b.re) :
    (fun s => radialDimReg.integral s 0
        (fun _ ρ => ((ρ ^ 2 : ℝ) : ℂ) ^ (-c) * ((ρ ^ 2 + μ : ℝ) : ℂ) ^ (-b)))
      =ᶠ[codiscrete ℂ] fun s => (Real.pi : ℂ) ^ (s / 2) * Gamma (s / 2 - c) *
        Gamma (c + b - s / 2) / (Gamma (s / 2) * Gamma b) * (μ : ℂ) ^ (s / 2 - c - b) := by
  filter_upwards [radialDimReg_massless c (μ := fun _ : Fin 1 => μ) (b := fun _ => b)
    (fun _ => hμ) (fun _ => hb)] with s h
  simp only [Finset.prod_const, Finset.sum_const, Finset.card_univ, Fintype.card_fin, zero_add,
    pow_one, one_smul] at h
  rw [h, feynMassIntegral_zero, show (s - 2 * c) / 2 - b = s / 2 - c - b by ring]
  ring

/-- **[P0.FP.5c]** Agreement with the full-simplex form for one massless line: where it
converges (`Re(s/2 − c) > 0`, `Re c, Re b > 0`), the two-line Feynman integral with `μ₁ = 0`,
`∫₀¹ x^{c−1}(1 − x)^{b−1}((1 − x)μ)^{s/2 − c − b} dx`, equals `B(c, s/2 − c) μ^{s/2−c−b}`, so
`Γ(c + b − s/2)/(Γ(c)Γ(b)) · ∫₀¹ …` reproduces [P0.FP.5b]. -/
theorem feynman_massless_line {c b w : ℂ} (hc : 0 < c.re) (hw : 0 < (w - c).re) {μ : ℝ}
    (hμ : 0 < μ) :
    ∫ x in Ioo (0 : ℝ) 1, (x : ℂ) ^ (c - 1) * ((1 - x : ℝ) : ℂ) ^ (b - 1) *
        (((1 - x) * μ : ℝ) : ℂ) ^ (w - c - b) =
      Gamma c * Gamma (w - c) / Gamma w * (μ : ℂ) ^ (w - c - b) := by
  have hpt : ∀ x ∈ Ioo (0 : ℝ) 1, (x : ℂ) ^ (c - 1) * ((1 - x : ℝ) : ℂ) ^ (b - 1) *
      (((1 - x) * μ : ℝ) : ℂ) ^ (w - c - b) =
      (μ : ℂ) ^ (w - c - b) * ((x : ℂ) ^ (c - 1) * (1 - (x : ℂ)) ^ (w - c - 1)) := by
    intro x ⟨h0, h1⟩
    have h1x : 0 < 1 - x := by linarith
    have hne : ((1 - x : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h1x.ne'
    rw [ofReal_mul, mul_cpow_ofReal_nonneg h1x.le hμ.le,
      show (1 - (x : ℂ)) = ((1 - x : ℝ) : ℂ) by push_cast; ring,
      show w - c - 1 = (b - 1) + (w - c - b) by ring, cpow_add _ _ hne]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioo hpt, integral_const_mul,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    ← betaIntegral, betaIntegral_eq_Gamma_mul_div _ _ hc hw, show c + (w - c) = w by ring]
  ring

/-- **[P0.FP.6a]** For `μᵢ > 0`, the Feynman-parameter mass lies in `[min μ, max μ]` a.e. on the
simplex. -/
theorem ae_feynMass_mem_Icc {n : ℕ} {μ : Fin (n + 1) → ℝ} (hμ : ∀ i, 0 < μ i) :
    ∃ m M : ℝ, 0 < m ∧ ∀ᵐ x ∂simplexMeasure n, feynMass μ x ∈ Icc m M := by
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_min_image Finset.univ μ ⟨0, Finset.mem_univ _⟩
  obtain ⟨i₁, -, hi₁⟩ := Finset.exists_max_image Finset.univ μ ⟨0, Finset.mem_univ _⟩
  refine ⟨μ i₀, μ i₁, hμ i₀, ?_⟩
  filter_upwards [ae_simplexMeasure n] with x hx
  refine ⟨le_feynMass (fun i => hi₀ i (Finset.mem_univ _)) hx, ?_⟩
  calc feynMass μ x ≤ ∑ i, x i * μ i₁ := Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (hi₁ i (Finset.mem_univ _)) (hx.1 i).le
    _ = μ i₁ := by rw [← Finset.sum_mul, hx.2, one_mul]

/-- **[P0.FP.6b]** The integrand of [P0.FP.d10] is integrable on the simplex (`μᵢ > 0`,
`Re bᵢ > 0`, any `z`). -/
theorem integrable_feynMassIntegrand {n : ℕ} {μ : Fin (n + 1) → ℝ} {b : Fin (n + 1) → ℂ}
    (hμ : ∀ i, 0 < μ i) (hb : ∀ i, 0 < (b i).re) (z : ℂ) :
    Integrable (fun x => feynWeight b x * ((feynMass μ x : ℝ) : ℂ) ^ (z / 2 - ∑ i, b i))
      (simplexMeasure n) := by
  obtain ⟨m, M, hm, hΔ⟩ := ae_feynMass_mem_Icc hμ
  set t := (z / 2 - ∑ i, b i).re
  refine ((integrable_feynWeight hb).norm.mul_const (m ^ t + m ^ t + M ^ t + M ^ t)).mono'
    (by
      refine Measurable.aestronglyMeasurable ?_
      unfold feynWeight feynMass
      fun_prop) ?_
  filter_upwards [hΔ] with x hx
  rw [norm_mul, norm_cpow_eq_rpow_re_of_pos (hm.trans_le hx.1)]
  exact mul_le_mul_of_nonneg_left (rpow_le_of_mem_Icc hm hx ⟨le_rfl, le_rfl⟩) (norm_nonneg _)

/-- **[P0.FP.6c]** With two massive lines the Feynman-parameter integral is one-dimensional:
`∫_{Δ₁} … = ∫₀¹ t^{b₀−1}(1 − t)^{b₁−1}(t μ₀ + (1 − t) μ₁)^{z/2 − b₀ − b₁} dt`. -/
theorem feynMassIntegral_one (z : ℂ) {μ : Fin 2 → ℝ} {b : Fin 2 → ℂ} (hμ : ∀ i, 0 < μ i)
    (hb : ∀ i, 0 < (b i).re) :
    feynMassIntegral z μ b = ∫ t in Ioo (0 : ℝ) 1, (t : ℂ) ^ (b 0 - 1) *
      ((1 - t : ℝ) : ℂ) ^ (b 1 - 1) *
        ((t * μ 0 + (1 - t) * μ 1 : ℝ) : ℂ) ^ (z / 2 - b 0 - b 1) := by
  rw [feynMassIntegral, integral_simplexMeasure_succ 0 (integrable_feynMassIntegrand hμ hb z)]
  refine setIntegral_congr_fun measurableSet_Ioo fun t _ => ?_
  simp only [simplexMeasure]
  rw [integral_dirac]
  simp only [feynWeight, feynMass, Fin.prod_univ_succ, Fin.prod_univ_zero, Fin.sum_univ_succ,
    Fin.sum_univ_zero]
  have e0 : simplexSplit 0 (fun _ => (1 : ℝ)) t 0 = t := by
    simpa using simplexSplit_last_castSucc 0 (fun _ => (1 : ℝ)) t
  have e1 : simplexSplit 0 (fun _ => (1 : ℝ)) t (Fin.succ 0) = 1 - t := by
    simpa using simplexSplit_last 0 (fun _ => (1 : ℝ)) t
  rw [e0, e1]
  simp only [Fin.succ_zero_eq_one, ofReal_one, one_mul, mul_one, add_zero,
    show z / 2 - (b 0 + b 1) = z / 2 - b 0 - b 1 by ring]

/-- **[P0.FP.6] The two-point bubble at `r = 0`, two massive lines** (task 5). For `μ₀, μ₁ > 0`
and `Re b₀, Re b₁ > 0`, off a discrete set of `s`:
`∫ dˢl (l² + μ₀)^{−b₀} (l² + μ₁)^{−b₁}
  = π^{s/2} Γ(b₀ + b₁ − s/2)/(Γ(b₀)Γ(b₁))
    · ∫₀¹ t^{b₀−1}(1 − t)^{b₁−1}(t μ₀ + (1 − t) μ₁)^{s/2−b₀−b₁} dt`.
With one massless line see [P0.FP.5b]; with both massless the integral is scaleless and vanishes
([P0.FP.6d]). -/
theorem radialDimReg_bubble (b₀ b₁ : ℂ) {μ₀ μ₁ : ℝ} (hμ₀ : 0 < μ₀) (hμ₁ : 0 < μ₁)
    (hb₀ : 0 < b₀.re) (hb₁ : 0 < b₁.re) :
    (fun s => radialDimReg.integral s 0
        (fun _ ρ => ((ρ ^ 2 + μ₀ : ℝ) : ℂ) ^ (-b₀) * ((ρ ^ 2 + μ₁ : ℝ) : ℂ) ^ (-b₁)))
      =ᶠ[codiscrete ℂ] fun s => (Real.pi : ℂ) ^ (s / 2) * Gamma (b₀ + b₁ - s / 2) /
        (Gamma b₀ * Gamma b₁) * ∫ t in Ioo (0 : ℝ) 1, (t : ℂ) ^ (b₀ - 1) *
          ((1 - t : ℝ) : ℂ) ^ (b₁ - 1) * ((t * μ₀ + (1 - t) * μ₁ : ℝ) : ℂ) ^ (s / 2 - b₀ - b₁) := by
  set μ : Fin 2 → ℝ := ![μ₀, μ₁]
  set b : Fin 2 → ℂ := ![b₀, b₁]
  have hμ : ∀ i, 0 < μ i := fun i => by fin_cases i <;> simp [μ, hμ₀, hμ₁]
  have hb : ∀ i, 0 < (b i).re := fun i => by fin_cases i <;> simp [b, hb₀, hb₁]
  have hcongr : EqOn ((fun _ ρ => ((ρ ^ 2 + μ₀ : ℝ) : ℂ) ^ (-b₀) *
      ((ρ ^ 2 + μ₁ : ℝ) : ℂ) ^ (-b₁) : DRIntegrand 0) 0)
      ((fun _ ρ => radialProduct 0 μ b ρ : DRIntegrand 0) 0) (Ioi 0) := by
    intro ρ _
    simp [radialProduct, Fin.prod_univ_two, μ, b]
  filter_upwards [radialDimReg_zero_congr
      (f := fun _ ρ => ((ρ ^ 2 + μ₀ : ℝ) : ℂ) ^ (-b₀) * ((ρ ^ 2 + μ₁ : ℝ) : ℂ) ^ (-b₁))
      (g := fun _ ρ => radialProduct 0 μ b ρ) hcongr,
      radialDimReg_radialProduct 0 hμ hb, gamma_ne_zero_codiscrete 0] with s h1 h2 h3
  rw [h1, h2, feynMassIntegral_one _ hμ hb]
  simp only [μ, b]
  simp only [add_zero, Fin.prod_univ_succ, Fin.sum_univ_succ, Fin.prod_univ_zero,
    Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ, mul_one]
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
  generalize (∫ t in Ioo (0 : ℝ) 1, (t : ℂ) ^ (b₀ - 1) * ((1 - t : ℝ) : ℂ) ^ (b₁ - 1) *
    ((t * μ₀ + (1 - t) * μ₁ : ℝ) : ℂ) ^ (s / 2 - b₀ - b₁)) = I
  have := h3.1
  field_simp

/-- **[P0.FP.6d] Both lines massless: scaleless.** Off a discrete set of `s`,
`∫ dˢl (l²)^{−b₀} (l²)^{−b₁} = 0`. -/
theorem radialDimReg_bubble_massless (b₀ b₁ : ℂ) :
    (fun s => radialDimReg.integral s 0
        (fun _ ρ => ((ρ ^ 2 : ℝ) : ℂ) ^ (-b₀) * ((ρ ^ 2 : ℝ) : ℂ) ^ (-b₁)))
      =ᶠ[codiscrete ℂ] fun _ => 0 := by
  have hcongr : EqOn ((fun _ ρ => ((ρ ^ 2 : ℝ) : ℂ) ^ (-b₀) * ((ρ ^ 2 : ℝ) : ℂ) ^ (-b₁) :
      DRIntegrand 0) 0) (propagatorIntegrand 0 0 0 (b₀ + b₁) 0) (Ioi 0) := by
    intro ρ (hρ : 0 < ρ)
    have hne : ((ρ ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (pow_pos hρ 2).ne'
    simp only [propagatorIntegrand, add_zero, norm_zero]
    rw [show (0 : ℝ) ^ 2 + ρ ^ 2 + 0 ^ 2 = ρ ^ 2 by ring, ← cpow_add _ _ hne]
    ring_nf
  filter_upwards [radialDimReg_zero_congr
      (f := fun _ ρ => ((ρ ^ 2 : ℝ) : ℂ) ^ (-b₀) * ((ρ ^ 2 : ℝ) : ℂ) ^ (-b₁))
      (g := propagatorIntegrand 0 0 0 (b₀ + b₁)) hcongr, masslessTadpole (b₀ + b₁)]
    with s h1 h2
  rw [h1, h2]

end DISFact.DR
