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

/-- **[P0.3] (TODO) Agreement with the convergent integral.** Where `r^{s−1} f` is integrable on
`(0, ∞)`, the continuation equals the Lebesgue integral. -/
theorem radialDR_eq_radialIntegral {f : ℝ → ℂ} (A : RadialAdmissible f) {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀)
    {s : ℂ} (hint : IntegrableOn (fun r : ℝ => (r : ℂ) ^ (s - 1) * f r) (Ioi 0)) :
    radialDR A ρ₀ s = radialIntegral s f := by sorry

/-- **[P0.4] (TODO) Independence of the split point.** -/
theorem radialDR_indep_split {f : ℝ → ℂ} (A : RadialAdmissible f) {ρ₀ ρ₁ : ℝ} (h₀ : 0 < ρ₀)
    (h₁ : 0 < ρ₁) {s : ℂ} (hs : s ∉ A.poles) : radialDR A ρ₀ s = radialDR A ρ₁ s := by sorry

/-- **[P0.5] (TODO) Independence of the expansions.** -/
theorem radialDR_indep_expansion {f : ℝ → ℂ} (A A' : RadialAdmissible f) {ρ₀ : ℝ}
    (h₀ : 0 < ρ₀) {s : ℂ} (hs : s ∉ A.poles) (hs' : s ∉ A'.poles) :
    radialDR A ρ₀ s = radialDR A' ρ₀ s := by sorry

/-- **[P0.6] (TODO) Analyticity off the poles.** -/
theorem analyticAt_radialDR {f : ℝ → ℂ} (A : RadialAdmissible f) {ρ₀ : ℝ} (h₀ : 0 < ρ₀)
    {s : ℂ} (hs : s ∉ closure A.poles) : AnalyticAt ℂ (radialDR A ρ₀) s := by sorry

/-- **[P0.7] (TODO) Meromorphy.** The continuation is meromorphic on all of `ℂ`. -/
theorem meromorphicOn_radialDR {f : ℝ → ℂ} (A : RadialAdmissible f) {ρ₀ : ℝ} (h₀ : 0 < ρ₀) :
    MeromorphicOn (radialDR A ρ₀) univ := by sorry

/-! ### Scaleless integrals (P0c) -/

/-- **[P0c.1] (TODO)** The IR remainder of a pure power vanishes. -/
theorem scaleless_ir_bound (α : ℂ) (N : ℕ) :
    (fun r : ℝ => (r : ℂ) ^ α - powerSum [(1, α)] r) =O[𝓝[>] 0] fun r : ℝ => r ^ (N : ℝ) := by
  sorry

/-- **[P0c.2] (TODO)** The UV remainder of a pure power vanishes. -/
theorem scaleless_uv_bound (α : ℂ) (N : ℕ) :
    (fun r : ℝ => (r : ℂ) ^ α - powerSum [(1, α)] r) =O[atTop] fun r : ℝ => r ^ (-(N : ℝ)) := by
  sorry

/-- **[P0c.3] (TODO)** A pure power `r^α` is continuous on `(0, ∞)`. -/
theorem continuousOn_rpow_complex (α : ℂ) :
    ContinuousOn (fun r : ℝ => (r : ℂ) ^ α) (Ioi 0) := by sorry

/-- **[P0c.d1] Admissibility data of the scaleless integrand `r^α`:** one-term expansions
`r^α` at both ends. -/
noncomputable def scalelessAdmissible (α : ℂ) : RadialAdmissible (fun r : ℝ => (r : ℂ) ^ α) where
  cont := continuousOn_rpow_complex α
  ir N := ⟨[(1, α)], N, scaleless_ir_bound α N⟩
  ir_order _ := le_rfl
  uv N := ⟨[(1, α)], N, scaleless_uv_bound α N⟩
  uv_order _ := le_rfl

/-- **[P0c] (TODO) Scaleless integrals vanish:** the continuation of `∫₀^∞ r^{s−1} r^α dr` is `0`
for every `s` and every split point. -/
theorem radialDR_scaleless (α : ℂ) (ρ₀ : ℝ) (s : ℂ) :
    radialDR (scalelessAdmissible α) ρ₀ s = 0 := by sorry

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

/-- **[P0.8] (TODO)** IR remainder bound of the propagator integrand with `K` terms. -/
theorem propagator_ir_bound (a b : ℂ) {M : ℝ} (hM : 0 < M) (K : ℕ) :
    (fun r => propagatorRadial a b M r - powerSum (propagatorIRTerms a b M K) r)
      =O[𝓝[>] 0] fun r : ℝ => r ^ (a.re + 2 * K) := by sorry

/-- **[P0.9] (TODO)** UV remainder bound of the propagator integrand with `K` terms. -/
theorem propagator_uv_bound (a b : ℂ) {M : ℝ} (hM : 0 < M) (K : ℕ) :
    (fun r => propagatorRadial a b M r - powerSum (propagatorUVTerms a b M K) r)
      =O[atTop] fun r : ℝ => r ^ (-(2 * b.re - a.re + 2 * K)) := by sorry

/-- **[P0.10] (TODO)** The propagator integrand is continuous on `(0, ∞)`. -/
theorem continuousOn_propagatorRadial (a b : ℂ) {M : ℝ} (hM : 0 < M) :
    ContinuousOn (propagatorRadial a b M) (Ioi 0) := by sorry

/-- **[P0.11] (TODO)** The IR term count reaches order `N`. -/
theorem propagatorIRCount_order (a : ℂ) (N : ℕ) :
    (N : ℝ) ≤ a.re + 2 * (propagatorIRCount a N : ℝ) := by sorry

/-- **[P0.12] (TODO)** The UV term count reaches order `N`. -/
theorem propagatorUVCount_order (a b : ℂ) (N : ℕ) :
    (N : ℝ) ≤ 2 * b.re - a.re + 2 * (propagatorUVCount a b N : ℝ) := by sorry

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

/-- **[P0.13] (TODO) The continuation of the propagator class is the closed form.** For `M > 0`,
any split point `ρ₀ > 0`, and `s` away from the poles of `Γ((s+a)/2)` and `Γ(b − (s+a)/2)`. -/
theorem radialDR_propagator (a b : ℂ) {M : ℝ} (hM : 0 < M) {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀) {s : ℂ}
    (hs₁ : ∀ n : ℕ, (s + a) / 2 ≠ -n) (hs₂ : ∀ n : ℕ, b - (s + a) / 2 ≠ -n) :
    radialDR (propagatorAdmissible a b hM) ρ₀ s = propagatorClosedForm (s + a) b M := by sorry

end DISFact.DR
