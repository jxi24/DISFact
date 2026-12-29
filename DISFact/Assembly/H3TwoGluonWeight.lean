import DISFact.Regions.SpacelikeWitness

/-!
# [H3.x1–x9] Integrable majorant of the weights of H3 for two target gluons

The nine variables are the minus and transverse components of the total momentum `K` and of the gluons `g₁`, `g₂`. The weights
of `gluon_zero` (leg weights, weight of `K`, weight of the gluon minus momenta) are bounded, uniformly in the plus momenta,
by a sum of two products of integrable functions, the second one after a shear (B165, "Minus integrals").
-/

namespace DISFact

namespace OrderTwo

open MeasureTheory

/-- **[H3.x1]** Minus and transverse components of one momentum. -/
abbrev LegVar : Type := ℝ × EuclideanSpace ℝ (Fin 2)

/-- **[H3.x2]** One factor of the majorant: `(1 + c|v⁻|)^{−σ} (1 + |v_T|/m)^{−3}`. -/
noncomputable def legPhi (c m σ : ℝ) (v : LegVar) : ℝ :=
  (1 + c * |v.1|) ^ (-σ) * (1 + ‖v.2‖ / m) ^ (-3 : ℝ)

/-- **[H3.x2b]** [H3.x2] is nonnegative. -/
theorem legPhi_nonneg {c m : ℝ} (hc : 0 ≤ c) (hm : 0 < m) (σ : ℝ) (v : LegVar) : 0 ≤ legPhi c m σ v := by
  unfold legPhi; positivity

/-- **[H3.x2a]** [H3.x2] is integrable for `σ > 1`. -/
theorem integrable_legPhi {c m σ : ℝ} (hc : 0 < c) (hm : 0 < m) (hσ : 1 < σ) :
    Integrable (legPhi c m σ) (volume : Measure LegVar) := by
  have h1 : Integrable (fun x : ℝ => (1 + c * |x|) ^ (-σ)) := by
    have h := (integrable_one_add_norm (E := ℝ) (μ := volume) (r := σ) (by simpa using hσ)).comp_mul_left' hc.ne'
    refine h.congr (ae_of_all _ fun x => ?_)
    simp [abs_mul, abs_of_pos hc]
  have h2 : Integrable (fun x : EuclideanSpace ℝ (Fin 2) => (1 + ‖x‖ / m) ^ (-3 : ℝ)) := by
    have h := (integrable_one_add_norm (E := EuclideanSpace ℝ (Fin 2)) (μ := volume) (r := 3)
      (by simp; norm_num)).comp_smul (inv_ne_zero hm.ne')
    refine h.congr (ae_of_all _ fun x => ?_)
    simp only [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hm]
    rw [inv_mul_eq_div]
  exact h1.mul_prod h2

/-- **[H3.x3]** The majorant: `φ(K) φ(g₁) φ(g₂) + φ(K) φ(g₁ + g₂) φ(g₁)`. -/
noncomputable def twoMaj (c m σ : ℝ) (y : LegVar × LegVar × LegVar) : ℝ :=
  legPhi c m σ y.1 * (legPhi c m σ y.2.1 * legPhi c m σ y.2.2) +
    legPhi c m σ y.1 * (legPhi c m σ y.2.1 * legPhi c m σ (y.2.1 + y.2.2))

/-- **[H3.x3b]** [H3.x3] is nonnegative. -/
theorem twoMaj_nonneg {c m : ℝ} (hc : 0 ≤ c) (hm : 0 < m) (σ : ℝ) (y : LegVar × LegVar × LegVar) : 0 ≤ twoMaj c m σ y := by
  have h := legPhi_nonneg hc hm σ
  exact add_nonneg (mul_nonneg (h _) (mul_nonneg (h _) (h _))) (mul_nonneg (h _) (mul_nonneg (h _) (h _)))

/-- **[H3.x3a]** [H3.x3] is integrable. -/
theorem integrable_twoMaj {c m σ : ℝ} (hc : 0 < c) (hm : 0 < m) (hσ : 1 < σ) :
    Integrable (twoMaj c m σ) (volume : Measure (LegVar × LegVar × LegVar)) := by
  have h := integrable_legPhi hc hm hσ
  haveI : (volume : Measure LegVar).IsAddLeftInvariant :=
    inferInstanceAs (((volume : Measure ℝ).prod (volume : Measure (EuclideanSpace ℝ (Fin 2)))).IsAddLeftInvariant)
  have h2 : Integrable (fun z : LegVar × LegVar => legPhi c m σ z.1 * legPhi c m σ (z.1 + z.2))
      ((volume : Measure LegVar).prod volume) :=
    (measurePreserving_prod_add (volume : Measure LegVar) (volume : Measure LegVar)).integrable_comp_of_integrable
      (h.mul_prod h)
  exact (h.mul_prod (h.mul_prod h)).add (h.mul_prod h2)

/-- **[H3.x4]** The leg variable `1 + (|k²| + k_T²)/m²` of [H3.d1]. -/
noncomputable def legZ (m : ℝ) (k : LC) : ℝ := 1 + (|LC.dot k k| + ‖k.perp‖ ^ 2) / m ^ 2

/-- **[H3.x4c]** The leg variable is at least one. -/
theorem one_le_legZ (m : ℝ) (k : LC) : 1 ≤ legZ m k := le_add_of_nonneg_right (by positivity)

/-- **[H3.x4a]** The leg variable bounds the transverse momentum. -/
theorem tau_le_legZ {m : ℝ} (hm : 0 < m) (k : LC) : 1 + ‖k.perp‖ / m ≤ 2 * legZ m k := by
  have h1 : (‖k.perp‖ / m) ^ 2 ≤ (|LC.dot k k| + ‖k.perp‖ ^ 2) / m ^ 2 := by
    rw [div_pow]
    exact div_le_div_of_nonneg_right (le_add_of_nonneg_left (abs_nonneg _)) (by positivity)
  unfold legZ
  nlinarith [sq_nonneg (‖k.perp‖ / m - 1)]

/-- **[H3.x4b]** The leg variable bounds the minus momentum if the plus momentum is at least `B`. -/
theorem omega_le_legZ {m B : ℝ} (hm : 0 < m) {k : LC} (hk : B ≤ |k.plus|) :
    1 + 2 * B / m ^ 2 * |k.minus| ≤ legZ m k := by
  have h1 : LC.dot k k = 2 * (k.plus * k.minus) - ‖k.perp‖ ^ 2 := by
    rw [LC.dot, real_inner_self_eq_norm_sq]; ring
  have h2 : 2 * (|k.plus| * |k.minus|) ≤ |LC.dot k k| + ‖k.perp‖ ^ 2 := by
    rw [← abs_mul]
    have h3 : 2 * (k.plus * k.minus) = LC.dot k k + ‖k.perp‖ ^ 2 := by rw [h1]; ring
    have h4 : 2 * |k.plus * k.minus| = |LC.dot k k + ‖k.perp‖ ^ 2| := by
      rw [← h3, abs_mul (2 : ℝ), abs_of_pos (two_pos : (0 : ℝ) < 2)]
    rw [h4]
    exact (abs_add_le _ _).trans_eq (by rw [abs_of_nonneg (sq_nonneg ‖k.perp‖)])
  have h5 : 2 * B / m ^ 2 * |k.minus| ≤ (|LC.dot k k| + ‖k.perp‖ ^ 2) / m ^ 2 := by
    rw [div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right (le_trans ?_ h2) (by positivity)
    have := mul_le_mul_of_nonneg_right hk (abs_nonneg k.minus)
    linarith
  exact add_le_add_right h5 1

/-- **[H3.x5]** A leg weight and a weight `Ω` of the minus momentum give one factor of the majorant. -/
theorem weak_le_legPhi {c m σ z Ω : ℝ} (hc : 0 ≤ c) (hm : 0 < m) (hσ : 0 ≤ σ) {v : LegVar} (hz : 1 ≤ z)
    (hτ : 1 + ‖v.2‖ / m ≤ 4 * z) (hω : 1 + c * |v.1| ≤ Ω) :
    z ^ (-3 : ℝ) * Ω ^ (-σ) ≤ 64 * legPhi c m σ v := by
  have hω0 : 0 < 1 + c * |v.1| := by positivity
  have hτ0 : 0 < 1 + ‖v.2‖ / m := by positivity
  have h1 : Ω ^ (-σ) ≤ (1 + c * |v.1|) ^ (-σ) := Real.rpow_le_rpow_of_nonpos hω0 hω (by linarith)
  have h2 : z ^ (-3 : ℝ) ≤ 64 * (1 + ‖v.2‖ / m) ^ (-3 : ℝ) := by
    have h3 : (4 * z) ^ (-3 : ℝ) ≤ (1 + ‖v.2‖ / m) ^ (-3 : ℝ) := Real.rpow_le_rpow_of_nonpos hτ0 hτ (by norm_num)
    have h4 : (4 * z) ^ (-3 : ℝ) = 64⁻¹ * z ^ (-3 : ℝ) := by
      rw [Real.mul_rpow (by norm_num) (by linarith)]
      congr 1
      rw [Real.rpow_neg (by norm_num)]
      norm_num
    rw [h4] at h3
    linarith
  calc _ ≤ 64 * (1 + ‖v.2‖ / m) ^ (-3 : ℝ) * (1 + c * |v.1|) ^ (-σ) :=
        mul_le_mul h2 h1 (Real.rpow_nonneg (hω0.le.trans hω) _) (by positivity)
    _ = _ := by rw [legPhi]; ring

/-- **[H3.x6]** A leg variable that bounds both components gives one factor of the majorant. -/
theorem strong_le_legPhi {c m σ z : ℝ} (hc : 0 ≤ c) (hm : 0 < m) (hσ : 0 ≤ σ) (hσ2 : σ ≤ 2) {v : LegVar} (hz : 1 ≤ z)
    (hτ : 1 + ‖v.2‖ / m ≤ 4 * z) (hω : 1 + c * |v.1| ≤ z) : z ^ (-5 : ℝ) ≤ 64 * legPhi c m σ v := by
  refine le_trans ?_ (weak_le_legPhi hc hm hσ hz hτ hω)
  rw [← Real.rpow_add (by linarith)]
  exact Real.rpow_le_rpow_of_exponent_le hz (by linarith)

/-- **[H3.x7]** Two leg variables bound the difference of the two momenta. -/
theorem pair_le_legPhi {c m σ z z' : ℝ} (hc : 0 ≤ c) (hm : 0 < m) (hσ : 0 ≤ σ) (hσ2 : σ ≤ 2) {u v : LegVar} (hz : 1 ≤ z)
    (hz' : 1 ≤ z') (hτ : 1 + ‖u.2‖ / m ≤ 2 * z) (hτ' : 1 + ‖v.2‖ / m ≤ 2 * z') (hω : 1 + c * |u.1| ≤ z)
    (hω' : 1 + c * |v.1| ≤ z') : z ^ (-5 : ℝ) * z' ^ (-5 : ℝ) ≤ 64 * legPhi c m σ (u - v) := by
  rw [← Real.mul_rpow (by linarith) (by linarith)]
  refine strong_le_legPhi hc hm hσ hσ2 (one_le_mul_of_one_le_of_one_le hz hz') ?_ ?_
  · have h1 : ‖(u - v).2‖ / m ≤ ‖u.2‖ / m + ‖v.2‖ / m := by
      rw [← add_div]; exact div_le_div_of_nonneg_right (norm_sub_le _ _) hm.le
    have h2 : 0 ≤ ‖u.2‖ / m * (‖v.2‖ / m) := by positivity
    have h3 := mul_le_mul hτ hτ' (by positivity) (by linarith)
    nlinarith
  · have h1 : c * |(u - v).1| ≤ c * |u.1| + c * |v.1| := by
      rw [← mul_add]; exact mul_le_mul_of_nonneg_left (abs_sub _ _) hc
    have h2 : 0 ≤ c * |u.1| * (c * |v.1|) := by positivity
    have h3 := mul_le_mul hω hω' (by positivity) (by linarith)
    nlinarith

/-- **[H3.x8]** Powers of a leg variable `z ≥ 1`. -/
theorem legPow {z : ℝ} (hz : 1 ≤ z) : 0 ≤ z ^ (-30 : ℝ) ∧ z ^ (-30 : ℝ) ≤ z ^ (-5 : ℝ) ∧ z ^ (-5 : ℝ) ≤ z ^ (-3 : ℝ) ∧
    z ^ (-3 : ℝ) ≤ 1 ∧ z ^ (-15 : ℝ) = z ^ (-5 : ℝ) * z ^ (-5 : ℝ) * z ^ (-5 : ℝ) := by
  have h0 : 0 < z := by linarith
  refine ⟨by positivity, Real.rpow_le_rpow_of_exponent_le hz (by norm_num),
    Real.rpow_le_rpow_of_exponent_le hz (by norm_num), Real.rpow_le_one_of_one_le_of_nonpos hz (by norm_num), ?_⟩
  rw [← Real.rpow_add h0, ← Real.rpow_add h0]
  norm_num

/-- **[H3.x9a] Two gluons on one side:** the weights are at most the majorant if one of the quark leg `K − g₁ − g₂` and the gluon
legs has a bounded minus momentum. -/
theorem weights_le_twoMaj_same {c m σ : ℝ} (hc : 0 ≤ c) (hm : 0 < m) (hσ : 0 ≤ σ) (hσ2 : σ ≤ 2) {K g₁ g₂ : LegVar}
    {Z z₀ z₁ z₂ z₃ Ω : ℝ} (hZ : 1 ≤ Z) (h₀ : 1 ≤ z₀) (h₁ : 1 ≤ z₁) (h₂ : 1 ≤ z₂) (h₃ : 1 ≤ z₃)
    (τK : 1 + ‖K.2‖ / m ≤ 2 * Z) (τ₀ : 1 + ‖(K - g₁ - g₂).2‖ / m ≤ 2 * z₀) (τ₁ : 1 + ‖g₁.2‖ / m ≤ 2 * z₁)
    (τ₂ : 1 + ‖g₂.2‖ / m ≤ 2 * z₂) (ωK : 1 + c * |K.1| ≤ Z) (o₁ : 1 + c * |g₁.1| ≤ Ω) (o₂ : 1 + c * |g₂.1| ≤ Ω)
    (hr : 1 + c * |(K - g₁ - g₂).1| ≤ z₀ ∨ 1 + c * |g₁.1| ≤ z₁ ∨ 1 + c * |g₂.1| ≤ z₂) :
    z₀ ^ (-30 : ℝ) * z₁ ^ (-30 : ℝ) * z₂ ^ (-30 : ℝ) * z₃ ^ (-30 : ℝ) * (Z ^ (-15 : ℝ) * Ω ^ (-σ)) ≤
      64 ^ 3 * twoMaj c m σ (K, g₁, g₂) := by
  obtain ⟨a0, a1, a2, a3, a4⟩ := legPow hZ
  obtain ⟨b0, b1, b2, b3, -⟩ := legPow h₀
  obtain ⟨c0, c1, c2, c3, -⟩ := legPow h₁
  obtain ⟨d0, d1, d2, d3, -⟩ := legPow h₂
  obtain ⟨e0, e1, e2, e3, -⟩ := legPow h₃
  have hφ := legPhi_nonneg hc hm σ
  have hΩ : 0 ≤ Ω ^ (-σ) := Real.rpow_nonneg (le_trans (by positivity) o₁) _
  have pK := strong_le_legPhi hc hm hσ hσ2 hZ (by linarith) ωK
  have w₁ := weak_le_legPhi hc hm hσ h₁ (by linarith) o₁
  have w₂ := weak_le_legPhi hc hm hσ h₂ (by linarith) o₂
  have T1 : 0 ≤ legPhi c m σ K * (legPhi c m σ g₁ * legPhi c m σ g₂) := mul_nonneg (hφ _) (mul_nonneg (hφ _) (hφ _))
  have T2 : 0 ≤ legPhi c m σ K * (legPhi c m σ g₁ * legPhi c m σ (g₁ + g₂)) :=
    mul_nonneg (hφ _) (mul_nonneg (hφ _) (hφ _))
  have q0 := a0.trans a1
  have q1 := b0.trans b1
  have q2 := c0.trans c1
  have q3 := d0.trans d1
  have a5 := a2.trans a3
  have b5 := b1.trans (b2.trans b3)
  have c5 := c1.trans (c2.trans c3)
  have d5 := d1.trans (d2.trans d3)
  have e5 := e1.trans (e2.trans e3)
  have c6 := c1.trans c2
  have d6 := d1.trans d2
  have q4 := q2.trans c2
  have q5 := q3.trans d2
  rw [a4]
  simp only [twoMaj]
  have key : ∀ {x y X Y : ℝ}, 0 ≤ x → 0 ≤ y → x ≤ 64 * X → y ≤ 64 * Y →
      Z ^ (-5 : ℝ) * (x * y) ≤ 64 ^ 3 * (legPhi c m σ K * (X * Y)) := by
    intro x y X Y hx hy hX hY
    calc _ ≤ 64 * legPhi c m σ K * (64 * X * (64 * Y)) :=
          mul_le_mul pK (mul_le_mul hX hY hy (hx.trans hX)) (mul_nonneg hx hy) (mul_nonneg (by norm_num) (hφ _))
      _ = _ := by ring
  rcases hr with h | h | h
  · have p := pair_le_legPhi hc hm hσ hσ2 hZ h₀ τK τ₀ ωK h
    rw [show K - (K - g₁ - g₂) = g₁ + g₂ by abel] at p
    have k := key (mul_nonneg q4 hΩ) (mul_nonneg q0 q1) w₁ p
    refine le_trans ?_ (k.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left T1) (by norm_num)))
    calc _ ≤ z₀ ^ (-5 : ℝ) * z₁ ^ (-3 : ℝ) * 1 * 1 * (Z ^ (-5 : ℝ) * Z ^ (-5 : ℝ) * 1 * Ω ^ (-σ)) := by gcongr
      _ = _ := by ring
  · have p := strong_le_legPhi hc hm hσ hσ2 h₁ (by linarith) h
    have k := key q2 (mul_nonneg q5 hΩ) p w₂
    refine le_trans ?_ (k.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right T2) (by norm_num)))
    calc _ ≤ 1 * z₁ ^ (-5 : ℝ) * z₂ ^ (-3 : ℝ) * 1 * (Z ^ (-5 : ℝ) * 1 * 1 * Ω ^ (-σ)) := by gcongr
      _ = _ := by ring
  · have p := strong_le_legPhi hc hm hσ hσ2 h₂ (by linarith) h
    have k := key (mul_nonneg q4 hΩ) q3 w₁ p
    refine le_trans ?_ (k.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right T2) (by norm_num)))
    calc _ ≤ 1 * z₁ ^ (-3 : ℝ) * z₂ ^ (-5 : ℝ) * 1 * (Z ^ (-5 : ℝ) * 1 * 1 * Ω ^ (-σ)) := by gcongr
      _ = _ := by ring

/-- **[H3.x9b] One gluon on each side:** on each side the quark leg `K − gᵢ` or the gluon leg has a bounded minus momentum. -/
theorem weights_le_twoMaj_each {c m σ : ℝ} (hc : 0 ≤ c) (hm : 0 < m) (hσ : 0 ≤ σ) (hσ2 : σ ≤ 2) {K g₁ g₂ : LegVar}
    {Z z₀ z₁ z₂ z₃ Ω : ℝ} (hZ : 1 ≤ Z) (h₀ : 1 ≤ z₀) (h₁ : 1 ≤ z₁) (h₂ : 1 ≤ z₂) (h₃ : 1 ≤ z₃) (hΩ : 1 ≤ Ω)
    (τK : 1 + ‖K.2‖ / m ≤ 2 * Z) (τ₀ : 1 + ‖(K - g₁).2‖ / m ≤ 2 * z₀) (τ₁ : 1 + ‖g₁.2‖ / m ≤ 2 * z₁)
    (τ₂ : 1 + ‖(K - g₂).2‖ / m ≤ 2 * z₂) (τ₃ : 1 + ‖g₂.2‖ / m ≤ 2 * z₃) (ωK : 1 + c * |K.1| ≤ Z)
    (hr₁ : 1 + c * |(K - g₁).1| ≤ z₀ ∨ 1 + c * |g₁.1| ≤ z₁) (hr₂ : 1 + c * |(K - g₂).1| ≤ z₂ ∨ 1 + c * |g₂.1| ≤ z₃) :
    z₀ ^ (-30 : ℝ) * z₁ ^ (-30 : ℝ) * z₂ ^ (-30 : ℝ) * z₃ ^ (-30 : ℝ) * (Z ^ (-15 : ℝ) * Ω ^ (-σ)) ≤
      64 ^ 3 * twoMaj c m σ (K, g₁, g₂) := by
  obtain ⟨a0, a1, a2, a3, a4⟩ := legPow hZ
  have hφ := legPhi_nonneg hc hm σ
  have hΩ1 : Ω ^ (-σ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hΩ (by linarith)
  have hΩ0 : 0 ≤ Ω ^ (-σ) := Real.rpow_nonneg (by linarith) _
  have pK := strong_le_legPhi hc hm hσ hσ2 hZ (by linarith) ωK
  have a5 := a2.trans a3
  have q0 := a0.trans a1
  have one : ∀ {z z' : ℝ} {g : LegVar}, 1 ≤ z → 1 ≤ z' → 1 + ‖(K - g).2‖ / m ≤ 2 * z → 1 + ‖g.2‖ / m ≤ 2 * z' →
      (1 + c * |(K - g).1| ≤ z ∨ 1 + c * |g.1| ≤ z') →
      z ^ (-30 : ℝ) * z' ^ (-30 : ℝ) * Z ^ (-5 : ℝ) ≤ 64 * legPhi c m σ g := by
    intro z z' g hz hz' t t' hr
    obtain ⟨b0, b1, b2, b3, -⟩ := legPow hz
    obtain ⟨c0, c1, c2, c3, -⟩ := legPow hz'
    have b5 := b1.trans (b2.trans b3)
    have c5 := c1.trans (c2.trans c3)
    have q1 := b0.trans b1
    have q2 := c0.trans c1
    rcases hr with h | h
    · have p := pair_le_legPhi hc hm hσ hσ2 hZ hz τK t ωK h
      rw [show K - (K - g) = g by abel] at p
      refine le_trans ?_ p
      calc _ ≤ z ^ (-5 : ℝ) * 1 * Z ^ (-5 : ℝ) := by gcongr
        _ = _ := by ring
    · refine le_trans ?_ (strong_le_legPhi hc hm hσ hσ2 hz' (by linarith) h)
      calc _ ≤ 1 * z' ^ (-5 : ℝ) * 1 := by gcongr
        _ = _ := by ring
  have p₁ := one h₀ h₁ τ₀ τ₁ hr₁
  have p₂ := one h₂ h₃ τ₂ τ₃ hr₂
  have n₁ : 0 ≤ z₀ ^ (-30 : ℝ) * z₁ ^ (-30 : ℝ) * Z ^ (-5 : ℝ) := mul_nonneg (mul_nonneg (legPow h₀).1 (legPow h₁).1) q0
  have n₂ : 0 ≤ z₂ ^ (-30 : ℝ) * z₃ ^ (-30 : ℝ) * Z ^ (-5 : ℝ) := mul_nonneg (mul_nonneg (legPow h₂).1 (legPow h₃).1) q0
  have T2 : 0 ≤ legPhi c m σ K * (legPhi c m σ g₁ * legPhi c m σ (g₁ + g₂)) :=
    mul_nonneg (hφ _) (mul_nonneg (hφ _) (hφ _))
  rw [a4]
  simp only [twoMaj]
  calc _ = Z ^ (-5 : ℝ) * ((z₀ ^ (-30 : ℝ) * z₁ ^ (-30 : ℝ) * Z ^ (-5 : ℝ)) *
        (z₂ ^ (-30 : ℝ) * z₃ ^ (-30 : ℝ) * Z ^ (-5 : ℝ))) * Ω ^ (-σ) := by ring
    _ ≤ Z ^ (-5 : ℝ) * ((z₀ ^ (-30 : ℝ) * z₁ ^ (-30 : ℝ) * Z ^ (-5 : ℝ)) *
        (z₂ ^ (-30 : ℝ) * z₃ ^ (-30 : ℝ) * Z ^ (-5 : ℝ))) := mul_le_of_le_one_right (mul_nonneg q0 (mul_nonneg n₁ n₂)) hΩ1
    _ ≤ 64 * legPhi c m σ K * (64 * legPhi c m σ g₁ * (64 * legPhi c m σ g₂)) :=
        mul_le_mul pK (mul_le_mul p₁ p₂ n₂ (n₁.trans p₁)) (mul_nonneg n₁ n₂) (mul_nonneg (by norm_num) (hφ _))
    _ = 64 ^ 3 * (legPhi c m σ K * (legPhi c m σ g₁ * legPhi c m σ g₂)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right T2) (by norm_num)

end OrderTwo

end DISFact
