import DISFact.DimReg.LebesgueProofTail

/-!
# P0a.4: homogeneous expansions at infinity

Lemma ladder: `NOTES/blockers/B98.md`, "Shorter route", steps B1 and B2. An integrand is a function
`g v u` of `v` and `u = ρ²`. On the domain [P0a.4.40] (`u ≥ 0` real, or complex with
`‖u‖ < ‖v‖² / 4`) with size `n = √(‖v‖² + ‖u‖)` ([P0a.4.40a]), the class `InfRegular` ([P0a.4.43])
asks for `g = S + O(n^{−N})` for every `N`, with `S` a finite sum of homogeneous terms
([P0a.4.41], [P0a.4.42]). The terms of one degree form a submodule, so terms of equal degree are
merged automatically ([P0a.4.42a]). The class is closed under linear combinations ([P0a.4.46]) and
products ([P0a.4.47]), and contains every admissible integrand ([P0a.4.55]).
-/

namespace DISFact

open Complex MeasureTheory Set Filter Topology DR

namespace DR

/-- **[P0a.4.40] Domain of the expansion at infinity:** `(v, u) ≠ 0` with `u ≥ 0` real or
`‖u‖ < ‖v‖² / 4`. -/
def infDomain (r : ℕ) : Set (EuclideanSpace ℝ (Fin r) × ℂ) :=
  {x | x ≠ 0 ∧ ((0 ≤ x.2.re ∧ x.2.im = 0) ∨ ‖x.2‖ < ‖x.1‖ ^ 2 / 4)}

/-- **[P0a.4.40a] Size** `√(‖v‖² + ‖u‖)`, of degree one under `(v, u) ↦ (t v, t² u)`. -/
noncomputable def infSize {r : ℕ} (v : EuclideanSpace ℝ (Fin r)) (u : ℂ) : ℝ :=
  √(‖v‖ ^ 2 + ‖u‖)

variable {r : ℕ}

/-- **[P0a.4.40b]** The square of the size. -/
theorem infSize_sq (v : EuclideanSpace ℝ (Fin r)) (u : ℂ) : infSize v u ^ 2 = ‖v‖ ^ 2 + ‖u‖ :=
  Real.sq_sqrt (by positivity)

/-- **[P0a.4.40c]** `‖v‖` is at most the size. -/
theorem norm_le_infSize (v : EuclideanSpace ℝ (Fin r)) (u : ℂ) : ‖v‖ ≤ infSize v u :=
  Real.le_sqrt_of_sq_le (by linarith [norm_nonneg u])

/-- **[P0a.4.40d]** The size is positive on the domain. -/
theorem infSize_pos {v : EuclideanSpace ℝ (Fin r)} {u : ℂ} (h : (v, u) ∈ infDomain r) :
    0 < infSize v u := by
  refine Real.sqrt_pos.2 ?_
  by_contra h0
  have h1 : ‖v‖ ^ 2 = 0 := le_antisymm (by linarith [norm_nonneg u]) (by positivity)
  have h2 : ‖u‖ = 0 := le_antisymm (by linarith [sq_nonneg ‖v‖]) (norm_nonneg u)
  exact h.1 (Prod.ext (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h1)) (norm_eq_zero.1 h2))

/-- **[P0a.4.40e]** The size has degree one. -/
theorem infSize_smul {t : ℝ} (ht : 0 < t) (v : EuclideanSpace ℝ (Fin r)) (u : ℂ) :
    infSize (t • v) ((t : ℂ) ^ 2 * u) = t * infSize v u := by
  have : ‖t • v‖ ^ 2 + ‖(t : ℂ) ^ 2 * u‖ = t ^ 2 * (‖v‖ ^ 2 + ‖u‖) := by
    rw [norm_smul, norm_mul, norm_pow, norm_real, Real.norm_of_nonneg ht.le]; ring
  rw [infSize, this, Real.sqrt_mul (by positivity), Real.sqrt_sq ht.le, infSize]

/-- **[P0a.4.40f]** The domain is invariant under `(v, u) ↦ (t v, t² u)`, `t > 0`. -/
theorem smul_mem_infDomain {t : ℝ} (ht : 0 < t) {v : EuclideanSpace ℝ (Fin r)} {u : ℂ}
    (h : (v, u) ∈ infDomain r) : (t • v, (t : ℂ) ^ 2 * u) ∈ infDomain r := by
  refine ⟨fun h0 => h.1 ?_, ?_⟩
  · have ht' : (t : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (ofReal_ne_zero.2 ht.ne')
    have h1 : t • v = 0 := congrArg Prod.fst h0
    have h2 : (t : ℂ) ^ 2 * u = 0 := congrArg Prod.snd h0
    exact Prod.ext ((smul_eq_zero.1 h1).resolve_left ht.ne') ((mul_eq_zero.1 h2).resolve_left ht')
  · rcases h.2 with ⟨h1, h2⟩ | h1
    · left
      simp only at h1 h2 ⊢
      rw [← ofReal_pow, re_ofReal_mul, im_ofReal_mul, h2]
      exact ⟨by positivity, mul_zero _⟩
    · right
      simp only at h1 ⊢
      rw [norm_mul, norm_pow, norm_real, norm_smul, Real.norm_of_nonneg ht.le]
      have : 0 < t ^ 2 := by positivity
      nlinarith

/-- **[P0a.4.40g]** Points with complex `u`, `‖u‖ < ‖v‖² / 4`, are in the domain. -/
theorem mem_infDomain_of_norm_lt {v : EuclideanSpace ℝ (Fin r)} {u : ℂ} (h : ‖u‖ < ‖v‖ ^ 2 / 4) :
    (v, u) ∈ infDomain r := by
  refine ⟨fun h0 => ?_, Or.inr h⟩
  have h1 : v = 0 := congrArg Prod.fst h0
  rw [h1] at h
  simp only [norm_zero] at h
  linarith [norm_nonneg u]

/-- **[P0a.4.40h]** `Re(‖v‖² + u) ≥ n² / 2` on the domain. -/
theorem infSize_sq_le_re {v : EuclideanSpace ℝ (Fin r)} {u : ℂ} (h : (v, u) ∈ infDomain r) :
    infSize v u ^ 2 / 2 ≤ (((‖v‖ ^ 2 : ℝ) : ℂ) + u).re := by
  rw [infSize_sq, add_re, ofReal_re]
  rcases h.2 with ⟨h1, h2⟩ | h1
  · simp only at h1 h2
    have : ‖u‖ = u.re := by
      rw [← Complex.re_add_im u, h2]; simp [abs_of_nonneg h1]
    nlinarith [sq_nonneg ‖v‖]
  · simp only at h1
    have := (abs_le.1 (abs_re_le_norm u)).1
    nlinarith [norm_nonneg u]

/-- **[P0a.4.41] Homogeneous terms of degree `d ∈ ℂ`** (a submodule): on the domain
`h (t v) (t² u) = t^d h v u` and `‖h v u‖ ≤ C n^{Re d}`; `h v` is holomorphic on `‖u‖ < ‖v‖² / 4`
for `v ≠ 0`; `(v, ρ) ↦ h v (ρ²)` is measurable. -/
def InfHom (r : ℕ) (d : ℂ) : Submodule ℂ (EuclideanSpace ℝ (Fin r) → ℂ → ℂ) where
  carrier := {h |
    (∀ v u, (v, u) ∈ infDomain r → ∀ t : ℝ, 0 < t →
      h (t • v) ((t : ℂ) ^ 2 * u) = (t : ℂ) ^ d * h v u) ∧
    (∃ C : ℝ, ∀ v u, (v, u) ∈ infDomain r → ‖h v u‖ ≤ C * infSize v u ^ d.re) ∧
    (∀ v, v ≠ 0 → DifferentiableOn ℂ (h v) (Metric.ball 0 (‖v‖ ^ 2 / 4))) ∧
    Measurable fun x : EuclideanSpace ℝ (Fin r) × ℝ => h x.1 ((x.2 : ℂ) ^ 2)}
  zero_mem' := ⟨fun v u _ t _ => by simp, ⟨0, fun v u _ => by simp⟩,
    fun v _ => differentiableOn_const 0, measurable_const⟩
  add_mem' := by
    rintro h k ⟨h1, ⟨C, h2⟩, h3, h4⟩ ⟨k1, ⟨C', k2⟩, k3, k4⟩
    refine ⟨fun v u hx t ht => ?_, ⟨C + C', fun v u hx => ?_⟩, fun v hv => (h3 v hv).add (k3 v hv),
      h4.add k4⟩
    · simp only [Pi.add_apply, h1 v u hx t ht, k1 v u hx t ht, mul_add]
    · rw [add_mul]; exact (norm_add_le _ _).trans (add_le_add (h2 v u hx) (k2 v u hx))
  smul_mem' := by
    rintro c h ⟨h1, ⟨C, h2⟩, h3, h4⟩
    refine ⟨fun v u hx t ht => ?_, ⟨‖c‖ * C, fun v u hx => ?_⟩, fun v hv => (h3 v hv).const_smul c,
      h4.const_smul c⟩
    · simp only [Pi.smul_apply, smul_eq_mul, h1 v u hx t ht]; ring
    · simp only [Pi.smul_apply, smul_eq_mul, norm_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left (h2 v u hx) (norm_nonneg c)

/-- **[P0a.4.41a]** Degrees add under products. -/
theorem infHom_mul {d e : ℂ} {h k : EuclideanSpace ℝ (Fin r) → ℂ → ℂ} (hh : h ∈ InfHom r d)
    (hk : k ∈ InfHom r e) : h * k ∈ InfHom r (d + e) := by
  obtain ⟨h1, ⟨C, h2⟩, h3, h4⟩ := hh
  obtain ⟨k1, ⟨C', k2⟩, k3, k4⟩ := hk
  refine ⟨fun v u hx t ht => ?_, ⟨C * C', fun v u hx => ?_⟩, fun v hv => (h3 v hv).mul (k3 v hv),
    h4.mul k4⟩
  · simp only [Pi.mul_apply, h1 v u hx t ht, k1 v u hx t ht, cpow_add _ _ (ofReal_ne_zero.2 ht.ne')]
    ring
  · simp only [Pi.mul_apply, norm_mul, add_re, Real.rpow_add (infSize_pos hx)]
    calc _ ≤ (C * infSize v u ^ d.re) * (C' * infSize v u ^ e.re) :=
          mul_le_mul (h2 v u hx) (k2 v u hx) (norm_nonneg _) ((norm_nonneg _).trans (h2 v u hx))
      _ = _ := by ring

/-- **[P0a.4.41b]** Constants have degree zero. -/
theorem infHom_one : (1 : EuclideanSpace ℝ (Fin r) → ℂ → ℂ) ∈ InfHom r 0 :=
  ⟨fun v u _ t _ => by simp, ⟨1, fun v u _ => by simp⟩, fun v _ => differentiableOn_const 1,
    measurable_const⟩

/-- **[P0a.4.42] Finite sums of homogeneous terms.** -/
def InfPoly (r : ℕ) : Submodule ℂ (EuclideanSpace ℝ (Fin r) → ℂ → ℂ) := ⨆ d, InfHom r d

/-- **[P0a.4.42a] Merged form:** a finite sum of homogeneous terms has one term `h d` per degree. -/
theorem infPoly_exists_sum {S : EuclideanSpace ℝ (Fin r) → ℂ → ℂ} (hS : S ∈ InfPoly r) :
    ∃ (s : Finset ℂ) (h : ℂ → EuclideanSpace ℝ (Fin r) → ℂ → ℂ), (∀ d, h d ∈ InfHom r d) ∧
      ∀ v u, S v u = ∑ d ∈ s, h d v u := by
  obtain ⟨h, hh, rfl⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).1 hS
  exact ⟨h.support, h, hh, fun v u => by simp [Finsupp.sum, Finset.sum_apply]⟩

/-- **[P0a.4.42b]** A homogeneous term is a finite sum of such. -/
theorem infPoly_of_infHom {d : ℂ} {h : EuclideanSpace ℝ (Fin r) → ℂ → ℂ} (hh : h ∈ InfHom r d) :
    h ∈ InfPoly r := Submodule.mem_iSup_of_mem d hh

/-- **[P0a.4.42c]** Finite sums of homogeneous terms are closed under products. -/
theorem infPoly_mul {S T : EuclideanSpace ℝ (Fin r) → ℂ → ℂ} (hS : S ∈ InfPoly r)
    (hT : T ∈ InfPoly r) : S * T ∈ InfPoly r := by
  refine Submodule.iSup_induction (InfHom r) (motive := fun S => S * T ∈ InfPoly r) hS
    (fun d h hh => ?_) (by simp) (fun a b ha hb => by rw [add_mul]; exact add_mem ha hb)
  exact Submodule.iSup_induction (InfHom r) (motive := fun T => h * T ∈ InfPoly r) hT
    (fun e k hk => infPoly_of_infHom (infHom_mul hh hk)) (by simp)
    (fun a b ha hb => by rw [mul_add]; exact add_mem ha hb)

/-- **[P0a.4.42d]** … and under powers. -/
theorem infPoly_pow {S : EuclideanSpace ℝ (Fin r) → ℂ → ℂ} (hS : S ∈ InfPoly r) (k : ℕ) :
    S ^ k ∈ InfPoly r := by
  induction k with
  | zero => simpa using infPoly_of_infHom (infHom_one (r := r))
  | succ k ih => rw [pow_succ]; exact infPoly_mul ih hS

/-- **[P0a.4.42e]** Polynomial bound on the domain for `n ≥ 1`. -/
theorem infPoly_bound {S : EuclideanSpace ℝ (Fin r) → ℂ → ℂ} (hS : S ∈ InfPoly r) :
    ∃ C γ : ℝ, 0 ≤ C ∧ ∀ v u, (v, u) ∈ infDomain r → 1 ≤ infSize v u →
      ‖S v u‖ ≤ C * infSize v u ^ γ := by
  refine Submodule.iSup_induction (InfHom r) (motive := fun S => ∃ C γ : ℝ, 0 ≤ C ∧ ∀ v u,
    (v, u) ∈ infDomain r → 1 ≤ infSize v u → ‖S v u‖ ≤ C * infSize v u ^ γ) hS ?_ ?_ ?_
  · rintro d h ⟨-, ⟨C, hC⟩, -, -⟩
    refine ⟨|C|, d.re, abs_nonneg C, fun v u hx _ => (hC v u hx).trans ?_⟩
    exact mul_le_mul_of_nonneg_right (le_abs_self C) (Real.rpow_nonneg (infSize_pos hx).le _)
  · exact ⟨0, 0, le_rfl, fun v u _ _ => by simp⟩
  · rintro S T ⟨C, γ, hC, h⟩ ⟨C', γ', hC', h'⟩
    refine ⟨C + C', max γ γ', add_nonneg hC hC', fun v u hx h1 => ?_⟩
    rw [add_mul]
    exact (norm_add_le _ _).trans (add_le_add
      ((h v u hx h1).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le h1 (le_max_left _ _)) hC))
      ((h' v u hx h1).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le h1 (le_max_right _ _)) hC')))

/-- **[P0a.4.43] Integrands with a homogeneous expansion at infinity.** `f v ρ = g v (ρ²)` with one
`g` for all orders; `g v` is holomorphic on `‖u‖ < ‖v‖² / 4` for large `‖v‖`; for every `N` there is
a finite sum `S` of homogeneous terms with `‖g v u − S v u‖ ≤ C n^{−N}` on the domain, `n ≥ R`. -/
def InfRegular (r : ℕ) (f : DRIntegrand r) : Prop :=
  ∃ g : EuclideanSpace ℝ (Fin r) → ℂ → ℂ,
    (∀ v (ρ : ℝ), 0 ≤ ρ → f v ρ = g v ((ρ : ℂ) ^ 2)) ∧
    (∃ R : ℝ, ∀ v, R ≤ ‖v‖ → DifferentiableOn ℂ (g v) (Metric.ball 0 (‖v‖ ^ 2 / 4))) ∧
    ∀ N : ℝ, ∃ S ∈ InfPoly r, ∃ R C : ℝ, 1 ≤ R ∧ 0 ≤ C ∧
      ∀ v u, (v, u) ∈ infDomain r → R ≤ infSize v u →
        ‖g v u - S v u‖ ≤ C * infSize v u ^ (-N)

/-- **[P0a.4.44]** The zero integrand is in the class. -/
theorem infRegular_zero : InfRegular r 0 :=
  ⟨0, fun _ _ _ => rfl, ⟨0, fun _ _ => differentiableOn_const 0⟩, fun _ =>
    ⟨0, zero_mem _, 1, 0, le_rfl, le_rfl, fun v u _ _ => by simp⟩⟩

/-- **[P0a.4.45]** The constant integrand `1` is in the class. -/
theorem infRegular_one : InfRegular r fun _ _ => 1 :=
  ⟨1, fun _ _ _ => rfl, ⟨0, fun _ _ => differentiableOn_const 1⟩, fun _ =>
    ⟨1, infPoly_of_infHom infHom_one, 1, 0, le_rfl, le_rfl, fun v u _ _ => by simp⟩⟩

/-- **[P0a.4.46] The class is closed under `f, g ↦ c f + g`.** -/
theorem InfRegular.add_smul {f₁ f₂ : DRIntegrand r} (h₁ : InfRegular r f₁) (h₂ : InfRegular r f₂)
    (c : ℂ) : InfRegular r (c • f₁ + f₂) := by
  obtain ⟨g₁, e₁, ⟨R₁, d₁⟩, x₁⟩ := h₁
  obtain ⟨g₂, e₂, ⟨R₂, d₂⟩, x₂⟩ := h₂
  refine ⟨c • g₁ + g₂, fun v ρ hρ => ?_, ⟨max R₁ R₂, fun v hv => ?_⟩, fun N => ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, e₁ v ρ hρ, e₂ v ρ hρ]
  · exact ((d₁ v ((le_max_left _ _).trans hv)).const_smul c).add
      (d₂ v ((le_max_right _ _).trans hv))
  obtain ⟨S₁, hS₁, R₁, C₁, hR₁, hC₁, b₁⟩ := x₁ N
  obtain ⟨S₂, hS₂, R₂, C₂, hR₂, hC₂, b₂⟩ := x₂ N
  refine ⟨c • S₁ + S₂, add_mem (Submodule.smul_mem _ c hS₁) hS₂, max R₁ R₂, ‖c‖ * C₁ + C₂,
    hR₁.trans (le_max_left _ _), by positivity, fun v u hx hn => ?_⟩
  have h1 := b₁ v u hx ((le_max_left _ _).trans hn)
  have h2 := b₂ v u hx ((le_max_right _ _).trans hn)
  have : (c • g₁ + g₂) v u - (c • S₁ + S₂) v u = c * (g₁ v u - S₁ v u) + (g₂ v u - S₂ v u) := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [this, add_mul, mul_assoc]
  refine (norm_add_le _ _).trans (add_le_add ?_ h2)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left h1 (norm_nonneg c)

/-- **[P0a.4.47] The class is closed under products.** -/
theorem InfRegular.mul {f₁ f₂ : DRIntegrand r} (h₁ : InfRegular r f₁) (h₂ : InfRegular r f₂) :
    InfRegular r fun v ρ => f₁ v ρ * f₂ v ρ := by
  obtain ⟨g₁, e₁, ⟨R₁, d₁⟩, x₁⟩ := h₁
  obtain ⟨g₂, e₂, ⟨R₂, d₂⟩, x₂⟩ := h₂
  refine ⟨g₁ * g₂, fun v ρ hρ => ?_, ⟨max R₁ R₂, fun v hv => ?_⟩, fun N => ?_⟩
  · simp only [Pi.mul_apply, e₁ v ρ hρ, e₂ v ρ hρ]
  · exact (d₁ v ((le_max_left _ _).trans hv)).mul (d₂ v ((le_max_right _ _).trans hv))
  obtain ⟨T, hT, R₀, C₀, hR₀, hC₀, b₀⟩ := x₂ 0
  obtain ⟨B, β, hB, bT⟩ := infPoly_bound hT
  obtain ⟨S₁, hS₁, R₁, C₁, hR₁, hC₁, b₁⟩ := x₁ (N + max β 0)
  obtain ⟨A, α, hA, bS⟩ := infPoly_bound hS₁
  obtain ⟨S₂, hS₂, R₂, C₂, hR₂, hC₂, b₂⟩ := x₂ (N + α)
  refine ⟨S₁ * S₂, infPoly_mul hS₁ hS₂, max R₀ (max R₁ R₂), C₁ * (C₀ + B) + A * C₂,
    hR₀.trans (le_max_left _ _), by positivity, fun v u hx hn => ?_⟩
  have hn0 := (le_max_left _ _).trans hn
  have hn1 := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
  have hn2 := (le_max_right _ _).trans ((le_max_right _ _).trans hn)
  have h1 : 1 ≤ infSize v u := hR₀.trans hn0
  set n := infSize v u
  have hn : 0 < n := infSize_pos hx
  have hg₂ : ‖g₂ v u‖ ≤ (C₀ + B) * n ^ max β 0 := by
    have hb0 := b₀ v u hx hn0
    have hbT := bT v u hx h1
    calc ‖g₂ v u‖ = ‖(g₂ v u - T v u) + T v u‖ := by rw [sub_add_cancel]
      _ ≤ C₀ * n ^ (-0 : ℝ) + B * n ^ β := (norm_add_le _ _).trans (add_le_add hb0 hbT)
      _ ≤ C₀ * n ^ max β 0 + B * n ^ max β 0 := by
          have i1 := Real.rpow_le_rpow_of_exponent_le h1 (show (-0 : ℝ) ≤ max β 0 by simp)
          have i2 := Real.rpow_le_rpow_of_exponent_le h1 (le_max_left β 0)
          exact add_le_add (mul_le_mul_of_nonneg_left i1 hC₀) (mul_le_mul_of_nonneg_left i2 hB)
      _ = _ := by ring
  have hs : (g₁ * g₂) v u - (S₁ * S₂) v u =
      (g₁ v u - S₁ v u) * g₂ v u + S₁ v u * (g₂ v u - S₂ v u) := by
    simp only [Pi.mul_apply]; ring
  have p1 : n ^ (-(N + max β 0)) * n ^ max β 0 = n ^ (-N) := by
    rw [← Real.rpow_add hn]; congr 1; ring
  have p2 : n ^ α * n ^ (-(N + α)) = n ^ (-N) := by rw [← Real.rpow_add hn]; congr 1; ring
  rw [hs]
  calc _ ≤ (C₁ * n ^ (-(N + max β 0))) * ((C₀ + B) * n ^ max β 0) +
        (A * n ^ α) * (C₂ * n ^ (-(N + α))) := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, norm_mul]
        exact add_le_add
          (mul_le_mul (b₁ v u hx hn1) hg₂ (norm_nonneg _) (by positivity))
          (mul_le_mul (bS v u hx h1) (b₂ v u hx hn2) (norm_nonneg _) (by positivity))
    _ = C₁ * (C₀ + B) * (n ^ (-(N + max β 0)) * n ^ max β 0) +
        A * C₂ * (n ^ α * n ^ (-(N + α))) := by ring
    _ = _ := by rw [p1, p2]; ring

/-- **[P0a.4.48] The class is closed under finite products.** -/
theorem infRegular_list_prod {ι : Type*} (F : ι → DRIntegrand r) (l : List ι)
    (hl : ∀ t ∈ l, InfRegular r (F t)) :
    InfRegular r (fun v ρ => (l.map fun t => F t v ρ).prod) := by
  induction l with
  | nil => simpa using infRegular_one
  | cons t l ih =>
    simp only [List.map_cons, List.prod_cons]
    exact (hl t (by simp)).mul (ih fun t' ht' => hl t' (by simp [ht']))

end DR

end DISFact
