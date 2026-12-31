import DISFact.Assembly.NonVacuityVertexRealLim
import DISFact.DimReg.WilsonScaling
import DISFact.Regions.RegularTarget

/-!
# [P5.G.a] The rest of the vertex real cut for a general target density

`realRest_holo` [P5.V.1.X7.8n] uses a density that is quadratic at `k⁻ = 0` (`QuadDens`). Here the density satisfies only what
H3 and the regularity conditions of #387 give for a quark pair: Hölder continuity in `k⁻` with a constant of power growth at
`k⁺ → 1`, boundedness, and support `k² ≤ 0`.

The Hölder bound and the support give `|G| ≤ C (1-k⁺)^{-M} |k²|^α`. Interpolation with the boundedness gives
`|G| ≤ K (1-k⁺)^{-1/4} |k²|^β` with `β = α/(4(M+1))`. The virtuality of the struck line obeys `|S| ≥ x |k²|`. So the amplitude is
at most `(1-k⁺)^{-1/4} |k²|^{β-1}`, which is integrable over `k_T`. No integral over `y` is needed.
-/

namespace DISFact.NonVac

open Complex Filter Set Topology MeasureTheory _root_.DISFact.DR

/-- **[P5.G.a.d1] Density of a general target** in units `P⁺ = m = 1`: one spin and colour component of the quark-pair amplitude
as a function of `k⁺`, `k⁻`, `k_T`. The support is `k² < 0` and not `k⁻ < 0`, because H3 `spacelike` gives only the first.
Nothing is assumed about the rate of vanishing at `k² = 0`. -/
structure GenDens (G : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → ℂ) (α M : ℝ) : Prop where
  exp_pos : 0 < α
  exp_le : α ≤ 1
  growth : 0 ≤ M
  meas : Measurable fun q : ℝ × ℝ × EuclideanSpace ℝ (Fin 2) => G q.1 q.2.1 q.2.2
  /-- zero for `k⁺ ≥ 1` -/
  edge : ∀ kp u v, 1 ≤ kp → G kp u v = 0
  /-- zero for `k² = 2k⁺k⁻ - k_T² ≥ 0` -/
  space : ∀ kp u v, 0 < kp → ‖v‖ ^ 2 ≤ 2 * kp * u → G kp u v = 0
  /-- Hölder continuity in `k⁻` with power growth of the constant at `k⁺ → 1` -/
  holder : ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, ∀ kp u u' v, δ ≤ kp → kp < 1 →
    ‖G kp u v - G kp u' v‖ ≤ C * (1 - kp) ^ (-M) * |u - u'| ^ α
  /-- the two decay bounds of H3 for two legs with the same momentum -/
  decay : ∃ η N₀ : ℝ, 1 / 2 < η ∧ η ≤ 1 ∧ 3 / 2 < N₀ ∧
    (∀ δ : ℝ, 0 < δ → ∀ N : ℝ, ∃ C : ℝ, ∀ kp u v, 0 < kp → kp ≤ 1 - δ →
      (kp ^ (1 - η)) ^ 2 * ‖G kp u v‖ ≤ C * ((1 + (|2 * kp * u - ‖v‖ ^ 2| + ‖v‖ ^ 2)) ^ (-N)) ^ 2) ∧
    ∃ C : ℝ, ∀ kp u v, 0 < kp →
      (kp ^ (1 - η)) ^ 2 * ‖G kp u v‖ ≤ C * ((1 + (|2 * kp * u - ‖v‖ ^ 2| + ‖v‖ ^ 2)) ^ (-N₀)) ^ 2
  /-- power expansions from the right in `k⁻` -/
  expand : ∀ kp v, 0 < kp → kp < 1 → ∀ u, RightExpandable (fun u => G kp u v) u

/-- **[P5.G.a.d2]** The exponent left after interpolation. -/
noncomputable def genExp (α M : ℝ) : ℝ := α / (4 * (M + 1))

/-- **[P5.G.a.d3]** The spacelike virtuality `-k²` of the target leg. -/
noncomputable def genV (x qm : ℝ) (p : LF.Momentum) (σ : ℝ) : ℝ := ‖p.2‖ ^ 2 - 2 * p.1 * polU x qm p σ

/-- **[P5.G.a.d4]** The integrable singularity at `k² = 0`. -/
noncomputable def genPow (b V : ℝ) : ℝ := if 0 < V then V ^ (b / 2 - 1) else 0

variable {G : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → ℂ} {α M x qm : ℝ} {n : ℝ × ℝ × ℝ × ℝ × ℝ → ℂ}

/-! ### The density -/

/-- **[P5.G.a.1]** Interpolation between two bounds. -/
theorem le_interp {z a b t : ℝ} (hz : 0 ≤ z) (ha : z ≤ a) (hb : z ≤ b) (h0 : 0 ≤ t) (h1 : t ≤ 1) : z ≤ a ^ (1 - t) * b ^ t := by
  calc z = z ^ (1 - t) * z ^ t := by
        rw [← Real.rpow_add_of_nonneg hz (by linarith) h0, sub_add_cancel, Real.rpow_one]
    _ ≤ _ := mul_le_mul (Real.rpow_le_rpow hz ha (by linarith)) (Real.rpow_le_rpow hz hb h0) (by positivity)
        (Real.rpow_nonneg (hz.trans ha) _)

/-- **[P5.G.a.2]** The remaining exponent is positive and at most `1/4`. -/
theorem genExp_mem (hG : GenDens G α M) : 0 < genExp α M ∧ genExp α M ≤ 1 / 4 := by
  have h0 := hG.exp_pos
  have h1 := hG.exp_le
  have h2 := hG.growth
  unfold genExp
  refine ⟨by positivity, ?_⟩
  rw [div_le_iff₀ (by positivity)]; linarith

/-- **[P5.G.a.3]** On `k⁺ ≥ x` the density is bounded. -/
theorem GenDens.bdd (hG : GenDens G α M) (hx : 0 < x) : ∃ D, 0 ≤ D ∧ ∀ kp u v, x ≤ kp → ‖G kp u v‖ ≤ D := by
  obtain ⟨η, N₀, -, h1, h2, -, C, hC⟩ := hG.decay
  refine ⟨|C| / (x ^ (1 - η)) ^ 2, by positivity, fun kp u v hk => ?_⟩
  have hk0 := hx.trans_le hk
  have h3 : x ^ (1 - η) ≤ kp ^ (1 - η) := Real.rpow_le_rpow hx.le hk (by linarith)
  have h4 : 0 < x ^ (1 - η) := Real.rpow_pos_of_pos hx _
  rw [le_div_iff₀ (by positivity)]
  have h5 : (1 + (|2 * kp * u - ‖v‖ ^ 2| + ‖v‖ ^ 2)) ^ (-N₀) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith [abs_nonneg (2 * kp * u - ‖v‖ ^ 2), sq_nonneg ‖v‖]) (by linarith)
  have h6 : 0 ≤ (1 + (|2 * kp * u - ‖v‖ ^ 2| + ‖v‖ ^ 2)) ^ (-N₀) := by positivity
  calc _ ≤ (kp ^ (1 - η)) ^ 2 * ‖G kp u v‖ := by
        rw [mul_comm]; gcongr
    _ ≤ C * ((1 + (|2 * kp * u - ‖v‖ ^ 2| + ‖v‖ ^ 2)) ^ (-N₀)) ^ 2 := hC kp u v hk0
    _ ≤ |C| * 1 := mul_le_mul (le_abs_self C) (pow_le_one₀ h6 h5) (by positivity) (abs_nonneg _)
    _ = _ := mul_one _

/-- **[P5.G.a.4] Hölder bound with an integrable weight** at `k⁺ → 1`, for the smaller exponent [P5.G.a.d2]. -/
theorem GenDens.weighted (hG : GenDens G α M) (hx : 0 < x) : ∃ K, 0 ≤ K ∧ ∀ kp u u' v, x ≤ kp → kp < 1 →
    ‖G kp u v - G kp u' v‖ ≤ K * (1 - kp) ^ (-(1 / 4) : ℝ) * |u - u'| ^ genExp α M := by
  obtain ⟨D, hD, bD⟩ := hG.bdd hx
  obtain ⟨H, hH⟩ := hG.holder x hx
  have h0 := hG.exp_pos
  have h2 := hG.growth
  obtain ⟨t, ht⟩ : ∃ t, t = 1 / (4 * (M + 1)) := ⟨_, rfl⟩
  have t0 : 0 < t := by rw [ht]; positivity
  have t1 : t ≤ 1 := by rw [ht, div_le_iff₀ (by positivity)]; linarith
  have t2 : M * t ≤ 1 / 4 := by rw [ht, mul_one_div, div_le_iff₀ (by positivity)]; linarith
  have t3 : genExp α M = α * t := by rw [ht]; unfold genExp; ring
  refine ⟨(2 * D) ^ (1 - t) * |H| ^ t, by positivity, fun kp u u' v hk h1 => ?_⟩
  have w0 : 0 < 1 - kp := by linarith
  have b1 : ‖G kp u v - G kp u' v‖ ≤ 2 * D := (norm_sub_le _ _).trans (by linarith [bD kp u v hk, bD kp u' v hk])
  have b2 : ‖G kp u v - G kp u' v‖ ≤ |H| * (1 - kp) ^ (-M) * |u - u'| ^ α := by
    refine (hH kp u u' v hk h1).trans ?_
    gcongr; exact le_abs_self H
  refine (le_interp (norm_nonneg _) b1 b2 t0.le t1).trans ?_
  rw [Real.mul_rpow (x := |H| * (1 - kp) ^ (-M)) (by positivity) (by positivity),
    Real.mul_rpow (x := |H|) (by positivity) (by positivity), ← Real.rpow_mul w0.le,
    ← Real.rpow_mul (abs_nonneg _), ← t3]
  have h3 : (1 - kp) ^ (-M * t) ≤ (1 - kp) ^ (-(1 / 4) : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge w0 (by linarith) (by linarith)
  calc _ = (2 * D) ^ (1 - t) * |H| ^ t * (1 - kp) ^ (-M * t) * |u - u'| ^ genExp α M := by ring
    _ ≤ _ := by gcongr

/-- **[P5.G.a.5] The density vanishes like a power of `|k²|`.** -/
theorem dens_vanish {K b : ℝ} (hG : GenDens G α M) (hx : 0 < x) (hb : 0 < b) (hK0 : 0 ≤ K)
    (hK : ∀ kp u u' v, x ≤ kp → kp < 1 → ‖G kp u v - G kp u' v‖ ≤ K * (1 - kp) ^ (-(1 / 4) : ℝ) * |u - u'| ^ b)
    {kp u : ℝ} {v : EuclideanSpace ℝ (Fin 2)} (hk : x ≤ kp) (h1 : kp < 1) (hV : 0 < ‖v‖ ^ 2 - 2 * kp * u) :
    ‖G kp u v‖ ≤ K * (1 - kp) ^ (-(1 / 4) : ℝ) * ((‖v‖ ^ 2 - 2 * kp * u) / (2 * x)) ^ b := by
  have hk0 := hx.trans_le hk
  have h := hK kp u (‖v‖ ^ 2 / (2 * kp)) v hk h1
  rw [hG.space kp (‖v‖ ^ 2 / (2 * kp)) v hk0 (le_of_eq (by field_simp)), sub_zero] at h
  have w0 : 0 < 1 - kp := by linarith
  refine h.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) ?_ hb.le) (by positivity))
  have e : u - ‖v‖ ^ 2 / (2 * kp) = -((‖v‖ ^ 2 - 2 * kp * u) / (2 * kp)) := by field_simp; ring
  rw [e, abs_neg, abs_of_pos (by positivity)]
  gcongr

/-! ### Kinematics -/

/-- **[P5.G.a.6]** `-k²` in terms of `σ` and `k_T²`. -/
theorem genV_eq {p : LF.Momentum} (hX : 0 < p.1 - x) (σ : ℝ) :
    genV x qm p σ = 2 * p.1 * (qm - σ) - x / (p.1 - x) * ‖p.2‖ ^ 2 := by
  unfold genV polU; field_simp; ring

/-- **[P5.G.a.7]** `-k²` falls linearly in `σ`. -/
theorem genV_sub {p : LF.Momentum} (hX : 0 < p.1 - x) (σ : ℝ) : genV x qm p σ = genV x qm p 0 - 2 * p.1 * σ := by
  rw [genV_eq hX, genV_eq hX]; ring

/-- **[P5.G.a.8]** On `k² < 0`: `-k² ≤ 2q⁻`, and the point lies in the physical region [P5.V.1.X7.d8] of `q⁻/x`. -/
theorem genV_region (hx : 0 < x) (hq : 0 < qm) {p : LF.Momentum} (hX : 0 < p.1 - x) (h1 : p.1 < 1) {σ : ℝ} (hσ : 0 ≤ σ)
    (hV : 0 < genV x qm p σ) : genV x qm p σ ≤ 2 * qm ∧ polU x (qm / x) p σ < 0 := by
  have hk : 0 < p.1 := by linarith
  have e := genV_eq (qm := qm) hX σ
  constructor
  · rw [e]
    have h2 : 0 ≤ x / (p.1 - x) * ‖p.2‖ ^ 2 := by positivity
    nlinarith [mul_nonneg hk.le hσ, mul_pos (sub_pos.2 h1) hq]
  · have h3 : 0 < (p.1 - x) * genV x qm p σ := mul_pos hX hV
    have h4 : (p.1 - x) * genV x qm p σ = 2 * p.1 * (qm - σ) * (p.1 - x) - x * ‖p.2‖ ^ 2 := by rw [e]; field_simp
    unfold polU
    rw [sub_neg, div_lt_div_iff₀ (by linarith) hx]
    have h5 : 0 ≤ (p.1 - x) * ((p.1 - x) * σ) := by positivity
    have h6 : 0 < (1 - p.1) * ((p.1 - x) * qm) := mul_pos (sub_pos.2 h1) (mul_pos hX hq)
    nlinarith

/-- **[P5.G.a.9] The struck line is at least as far off shell as `x` times the target leg:** `|S| ≥ x |k²|`. This is the usual
relation `-S = z |k²| + l_T²/(1-z)` with `z ≥ x`. -/
theorem genS_bound (hx : 0 < x) {p : LF.Momentum} (hX : 0 < p.1 - x) (h1 : p.1 < 1) {y σ : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1)
    (hσ : 0 ≤ σ) (θ : ℝ) (hV : 0 < genV x qm p σ) : x * genV x qm p σ ≤ |realS x qm (polPt x p y σ θ)| := by
  have hk : 0 < p.1 := by linarith
  obtain ⟨X, hXd⟩ : ∃ X, X = p.1 - x := ⟨_, rfl⟩
  have hkx : p.1 = x + X := by rw [hXd]; ring
  obtain ⟨g, hg⟩ : ∃ g, g = Real.sqrt (2 * (p.1 - x) * σ) := ⟨_, rfl⟩
  have hg2 : g ^ 2 = 2 * X * σ := by rw [hg, Real.sq_sqrt (by positivity), hXd]
  obtain ⟨a, ha⟩ : ∃ a, a = Real.sqrt y := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = Real.sqrt (1 - y) := ⟨_, rfl⟩
  have ha2 : a ^ 2 = y := by rw [ha]; exact Real.sq_sqrt hy.1.le
  have hb2 : b ^ 2 = 1 - y := by rw [hb]; exact Real.sq_sqrt (sub_pos.2 hy.2).le
  have hr : Real.sqrt (y * (1 - y)) = a * b := by rw [ha, hb]; exact Real.sqrt_mul hy.1.le _
  have hX0 : 0 < X := by rwa [hXd]
  have e := genV_eq (qm := qm) hX σ
  rw [← hXd] at e
  have eV : X * genV x qm p σ = 2 * (x + X) * (qm - σ) * X - x * ‖p.2‖ ^ 2 := by rw [e, hkx]; field_simp
  have eS : X * -realS x qm (polPt x p y σ θ) = 2 * (x + b ^ 2 * X) * qm * X -
      x * (b ^ 2 * ‖p.2‖ ^ 2 - 2 * (a * b) * ‖p.2‖ * (g * Real.cos θ) + a ^ 2 * g ^ 2) := by
    unfold realS lkS polPt genPt lcm'
    simp only
    rw [hr, ← hg, ← hXd, hg2, hb2, ha2]
    field_simp; ring
  have hab : a ^ 2 + b ^ 2 = 1 := by rw [ha2, hb2]; ring
  have key : (x + X) * (X * -realS x qm (polPt x p y σ θ)) - (x + b ^ 2 * X) * (X * genV x qm p σ) =
      (x * a * ‖p.2‖ + (x + X) * b * (g * Real.cos θ)) ^ 2 + (x + X) ^ 2 * b ^ 2 * (g ^ 2 * (1 - Real.cos θ ^ 2)) := by
    rw [eS, eV]
    have h2 : a ^ 2 = 1 - b ^ 2 := by linarith
    have h3 : X * σ = g ^ 2 / 2 := by rw [hg2]; ring
    linear_combination (x * (x + X) * (-g ^ 2) - x ^ 2 * ‖p.2‖ ^ 2) * h2 + 2 * (x + b ^ 2 * X) * (x + X) * h3
  have hc : 0 ≤ 1 - Real.cos θ ^ 2 := by linarith [Real.cos_sq_le_one θ]
  have h4 : (x + b ^ 2 * X) * (X * genV x qm p σ) ≤ (x + X) * (X * -realS x qm (polPt x p y σ θ)) := by
    have : 0 ≤ (x + X) ^ 2 * b ^ 2 * (g ^ 2 * (1 - Real.cos θ ^ 2)) := by positivity
    nlinarith [sq_nonneg (x * a * ‖p.2‖ + (x + X) * b * (g * Real.cos θ))]
  have h5 : x * (x + X) * (X * genV x qm p σ) ≤ (x + b ^ 2 * X) * (X * genV x qm p σ) := by
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have : 0 ≤ b ^ 2 * X := by positivity
    nlinarith
  have h6 : (x + X) * X * (x * genV x qm p σ) ≤ (x + X) * X * -realS x qm (polPt x p y σ θ) := by linarith
  exact (le_of_mul_le_mul_left h6 (by positivity)).trans (neg_le_abs _)

/-- **[P5.G.a.10]** Difference of two inverses, interpolated. -/
theorem inv_sub_interp {S S₀ V c t : ℝ} (hV : 0 < V) (h : V ≤ |S|) (h0 : V ≤ |S₀|) (hc : |S - S₀| ≤ c) (t0 : 0 ≤ t) (t1 : t ≤ 1) :
    |S⁻¹ - S₀⁻¹| ≤ 2 * c ^ t * V ^ (-1 - t) := by
  have hS : S ≠ 0 := abs_pos.1 (hV.trans_le h)
  have hS0 : S₀ ≠ 0 := abs_pos.1 (hV.trans_le h0)
  have c0 : 0 ≤ c := (abs_nonneg _).trans hc
  have b1 : |S⁻¹ - S₀⁻¹| ≤ 2 * V⁻¹ := by
    refine (abs_sub _ _).trans ?_
    rw [abs_inv, abs_inv]
    linarith [inv_anti₀ hV h, inv_anti₀ hV h0]
  have b2 : |S⁻¹ - S₀⁻¹| ≤ c * (V⁻¹ * V⁻¹) := by
    rw [inv_sub_inv hS hS0, abs_div, abs_mul, abs_sub_comm, div_eq_mul_inv, mul_inv]
    exact mul_le_mul hc (mul_le_mul (inv_anti₀ hV h) (inv_anti₀ hV h0) (by positivity) (by positivity)) (by positivity) c0
  refine (le_interp (abs_nonneg _) b1 b2 t0 t1).trans ?_
  rw [Real.mul_rpow (by norm_num) (by positivity), Real.mul_rpow c0 (by positivity), Real.mul_rpow (by positivity) (by positivity)]
  have e : V⁻¹ ^ (1 - t) * (V⁻¹ ^ t * V⁻¹ ^ t) = V ^ (-1 - t) := by
    rw [← Real.rpow_add (by positivity), ← Real.rpow_add (by positivity), Real.inv_rpow hV.le, ← Real.rpow_neg hV.le]
    congr 1; ring
  have h2 : (2 : ℝ) ^ (1 - t) ≤ 2 := by
    calc (2 : ℝ) ^ (1 - t) ≤ 2 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = 2 := Real.rpow_one 2
  calc _ = 2 ^ (1 - t) * (c ^ t * (V⁻¹ ^ (1 - t) * (V⁻¹ ^ t * V⁻¹ ^ t))) := by ring
    _ ≤ 2 * (c ^ t * (V⁻¹ ^ (1 - t) * (V⁻¹ ^ t * V⁻¹ ^ t))) := by gcongr
    _ = _ := by rw [e]; ring

/-! ### The amplitude -/

/-- **[P5.G.a.11]** Two exponents of `V`. -/
theorem genPow_mul {b V c : ℝ} (hb : 0 < b) (hV : 0 < V) (h : V ≤ c) :
    V ^ b * V⁻¹ ≤ c ^ (b / 2) * genPow b V ∧ V ^ (b / 2) * V⁻¹ = genPow b V ∧ V ^ b * V ^ (-1 - b / 2) = genPow b V := by
  unfold genPow
  rw [ite_eq_left hV]
  refine ⟨?_, ?_, ?_⟩
  · have e : V ^ b * V⁻¹ = V ^ (b / 2) * V ^ (b / 2 - 1) := by
      rw [← Real.rpow_neg_one V, ← Real.rpow_add hV, ← Real.rpow_add hV]; congr 1; ring
    rw [e]; gcongr
  · rw [← Real.rpow_neg_one V, ← Real.rpow_add hV]; congr 1
  · rw [← Real.rpow_add hV]; congr 1; ring

/-- **[P5.G.a.12]** The singular power is not negative. -/
theorem genPow_nonneg (b V : ℝ) : 0 ≤ genPow b V := by
  unfold genPow; split_ifs with h
  · positivity
  · exact le_rfl

/-- **[P5.G.a.13]** Outside `k² < 0` the amplitude vanishes. -/
theorem polA_zero_gen (hG : GenDens G α M) (hx : 0 < x) {p : LF.Momentum} (hX : 0 < p.1 - x) {σ : ℝ}
    (h : ¬ (p.1 < 1 ∧ 0 < genV x qm p σ)) (y θ : ℝ) : polA G n x qm p y σ θ = 0 := by
  have h0 : G p.1 (polU x qm p σ) p.2 = 0 := by
    by_cases h1 : p.1 < 1
    · refine hG.space _ _ _ (by linarith) ?_
      have := not_lt.1 fun h2 => h ⟨h1, h2⟩
      unfold genV at this; linarith
    · exact hG.edge _ _ _ (not_lt.1 h1)
  unfold polA; rw [h0, zero_mul]

/-- **[P5.G.a.14] The amplitude at `s = 0`** is at most `(1-k⁺)^{-1/4} |k²|^{β/2-1}`. -/
theorem polA_bound_gen (hG : GenDens G α M) (hx : 0 < x) (hq : 0 < qm) (hn : Continuous n) :
    ∃ C, 0 ≤ C ∧ ∀ (p : LF.Momentum) (y σ θ : ℝ), 0 < p.1 - x → p.1 < 1 → y ∈ Ioo (0 : ℝ) 1 → 0 ≤ σ →
      ‖polA G n x qm p y σ θ‖ ≤ C * ((1 - p.1) ^ (-(1 / 4) : ℝ) * genPow (genExp α M) (genV x qm p σ)) := by
  obtain ⟨K, hK, bK⟩ := hG.weighted hx
  obtain ⟨Cn, hCn, bn⟩ := genBox_bound hn (qm / x)
  have b0 := (genExp_mem hG).1
  set b := genExp α M
  refine ⟨K * (1 / (2 * x)) ^ b * (x⁻¹ * Cn) * (2 * qm) ^ (b / 2), by positivity, fun p y σ θ hX h1 hy hσ => ?_⟩
  have w0 : 0 < 1 - p.1 := by linarith
  by_cases hV : 0 < genV x qm p σ
  swap
  · rw [polA_zero_gen hG hx hX (fun h => hV h.2), norm_zero]
    have := genPow_nonneg b (genV x qm p σ); positivity
  obtain ⟨v1, v2⟩ := genV_region hx hq hX h1 hσ hV
  have hS := genS_bound (qm := qm) hx hX h1 hy hσ θ hV
  have hm := (polPt_mem hx (div_pos hq hx) hX h1 hy hσ θ v2).1
  have hg := dens_vanish hG hx b0 hK bK (kp := p.1) (u := polU x qm p σ) (v := p.2) (by linarith) h1 hV
  obtain ⟨e1, -, -⟩ := genPow_mul b0 hV v1
  change ‖G p.1 (polU x qm p σ) p.2‖ ≤ K * _ * (genV x qm p σ / (2 * x)) ^ b at hg
  set V := genV x qm p σ
  rw [div_eq_mul_one_div V, Real.mul_rpow hV.le (by positivity)] at hg
  unfold polA
  rw [norm_mul, norm_mul, norm_inv, norm_real, Real.norm_eq_abs]
  calc _ ≤ K * (1 - p.1) ^ (-(1 / 4) : ℝ) * (V ^ b * (1 / (2 * x)) ^ b) * ((x * V)⁻¹ * Cn) :=
        mul_le_mul hg (mul_le_mul (inv_anti₀ (by positivity) hS) (bn _ hm) (norm_nonneg _) (by positivity)) (by positivity)
          (by positivity)
    _ = K * (1 / (2 * x)) ^ b * (x⁻¹ * Cn) * (1 - p.1) ^ (-(1 / 4) : ℝ) * (V ^ b * V⁻¹) := by rw [mul_inv]; ring
    _ ≤ K * (1 / (2 * x)) ^ b * (x⁻¹ * Cn) * (1 - p.1) ^ (-(1 / 4) : ℝ) * ((2 * qm) ^ (b / 2) * genPow b V) := by gcongr
    _ = _ := by ring

set_option maxHeartbeats 800000 in
/-- **[P5.G.a.15] The subtraction bound without `QuadDens`** (analogue of `polA_sub` [P5.V.1.X7.7]): the amplitude differs from its
value at `s = 0` by `σ^{β/4}` times the integrable singularities at `k² = 0`. The constant does not depend on `p`, `y`, `θ`. -/
theorem polA_sub_gen (hG : GenDens G α M) (hx : 0 < x) (hq : 0 < qm) (hn : ContDiff ℝ (↑(⊤ : ℕ∞)) n) :
    ∃ C, 0 ≤ C ∧ ∀ (p : LF.Momentum) (y σ θ : ℝ), 0 < p.1 - x → p.1 < 1 → y ∈ Ioo (0 : ℝ) 1 → 0 ≤ σ → σ ≤ qm →
      ‖polA G n x qm p y σ θ - polA G n x qm p y 0 θ‖ ≤ C * (σ ^ (genExp α M / 4) * ((1 - p.1) ^ (-(1 / 4) : ℝ) *
        (genPow (genExp α M) (genV x qm p σ) + genPow (genExp α M) (genV x qm p 0)))) := by
  obtain ⟨K, hK, bK⟩ := hG.weighted hx
  have hqx : 0 < qm / x := div_pos hq hx
  obtain ⟨Cn, hCn, bn⟩ := genBox_bound hn.continuous (qm / x)
  obtain ⟨Ln, hLn, ln⟩ := genBox_lip hn (qm / x)
  obtain ⟨Ls, hLs, ls⟩ := genBox_lip (contDiff_realS (x := x) (qm := qm)) (qm / x)
  obtain ⟨b0, b1⟩ := genExp_mem hG
  set b := genExp α M
  set e₀ := 3 * Real.sqrt (qm / x) with he₀
  have he0 : 0 ≤ e₀ := by positivity
  set C₁ := K * (1 / (2 * x)) ^ (b / 2) * (x⁻¹ * Cn) * qm ^ (b / 4) with hC₁
  set C₂ := K * (1 / (2 * x)) ^ b * (x⁻¹ * (Ln * e₀) * qm ^ (1 / 2 - b / 4) * (2 * qm) ^ (b / 2) +
    Cn * (2 * (Ls * e₀) ^ (b / 2) * x ^ (-1 - b / 2))) with hC₂
  have c1 : 0 ≤ C₁ := by positivity
  have c2 : 0 ≤ C₂ := by positivity
  refine ⟨C₁ + C₂, by positivity, fun p y σ θ hX h1 hy hσ hσq => ?_⟩
  have hk : 0 < p.1 := by linarith
  have w0 : 0 < 1 - p.1 := by linarith
  have g1 := genPow_nonneg b (genV x qm p σ)
  have g2 := genPow_nonneg b (genV x qm p 0)
  have hsub := genV_sub (qm := qm) hX σ
  have hkσ : 0 ≤ 2 * p.1 * σ := by positivity
  by_cases h0 : 0 < genV x qm p 0
  swap
  · rw [polA_zero_gen hG hx hX (fun h => h0 h.2), polA_zero_gen hG hx hX (fun h => h0 (by linarith [h.2])), sub_zero, norm_zero]
    positivity
  obtain ⟨v1, v2⟩ := genV_region hx hq hX h1 le_rfl h0
  have hS0 := genS_bound (qm := qm) hx hX h1 hy le_rfl θ h0
  have m0 := (polPt_mem hx hqx hX h1 hy le_rfl θ v2).1
  have hx2 : genV x qm p 0 / (2 * p.1) ≤ genV x qm p 0 * (1 / (2 * x)) := by
    rw [div_eq_mul_one_div]; gcongr; linarith
  -- the difference of the densities
  have hd : ‖G p.1 (polU x qm p σ) p.2 - G p.1 (polU x qm p 0) p.2‖ ≤ K * (1 - p.1) ^ (-(1 / 4) : ℝ) *
      (σ ^ (b / 2) * (genV x qm p 0 * (1 / (2 * x))) ^ (b / 2)) := by
    by_cases hV : 0 < genV x qm p σ
    · have h2 := bK p.1 (polU x qm p σ) (polU x qm p 0) p.2 (by linarith) h1
      rw [polU_eq hX σ, add_sub_cancel_left, abs_of_nonneg hσ] at h2
      rw [polU_eq hX σ]
      refine h2.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      have h3 : σ ≤ genV x qm p 0 * (1 / (2 * x)) := by
        refine le_trans ?_ hx2
        rw [le_div_iff₀ (by positivity)]; linarith
      calc σ ^ b = σ ^ (b / 2) * σ ^ (b / 2) := by rw [← Real.rpow_add_of_nonneg hσ (by positivity) (by positivity)]; congr 1; ring
        _ ≤ _ := by gcongr
    · have e : G p.1 (polU x qm p σ) p.2 = 0 := hG.space _ _ _ hk (by unfold genV at hV; linarith)
      have h2 := bK p.1 (‖p.2‖ ^ 2 / (2 * p.1)) (polU x qm p 0) p.2 (by linarith) h1
      rw [hG.space p.1 (‖p.2‖ ^ 2 / (2 * p.1)) p.2 hk (le_of_eq (by field_simp))] at h2
      rw [e]
      refine h2.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      have e2 : |‖p.2‖ ^ 2 / (2 * p.1) - polU x qm p 0| = genV x qm p 0 / (2 * p.1) := by
        rw [← abs_of_pos (div_pos h0 (by positivity : 0 < 2 * p.1))]; congr 1; unfold genV; field_simp
      rw [e2]
      have h3 : genV x qm p 0 / (2 * p.1) ≤ σ := by rw [div_le_iff₀ (by positivity)]; linarith [not_lt.1 hV]
      have h4 : 0 < genV x qm p 0 / (2 * p.1) := by positivity
      calc _ = (genV x qm p 0 / (2 * p.1)) ^ (b / 2) * (genV x qm p 0 / (2 * p.1)) ^ (b / 2) := by
            rw [← Real.rpow_add h4]; congr 1; ring
        _ ≤ _ := by gcongr
  obtain ⟨-, f2, -⟩ := genPow_mul b0 h0 v1
  -- the first term
  have T1 : ‖(G p.1 (polU x qm p σ) p.2 - G p.1 (polU x qm p 0) p.2) *
      ((realS x qm (polPt x p y 0 θ) : ℂ)⁻¹ * n (polPt x p y 0 θ))‖ ≤
      C₁ * (σ ^ (b / 4) * ((1 - p.1) ^ (-(1 / 4) : ℝ) * genPow b (genV x qm p 0))) := by
    rw [norm_mul, norm_mul, norm_inv, norm_real, Real.norm_eq_abs]
    rw [Real.mul_rpow h0.le (by positivity)] at hd
    have s1 : σ ^ (b / 2) ≤ σ ^ (b / 4) * qm ^ (b / 4) := by
      calc σ ^ (b / 2) = σ ^ (b / 4) * σ ^ (b / 4) := by
            rw [← Real.rpow_add_of_nonneg hσ (by positivity) (by positivity)]; congr 1; ring
        _ ≤ _ := by gcongr
    calc _ ≤ K * (1 - p.1) ^ (-(1 / 4) : ℝ) * (σ ^ (b / 2) * (genV x qm p 0 ^ (b / 2) * (1 / (2 * x)) ^ (b / 2))) *
          ((x * genV x qm p 0)⁻¹ * Cn) :=
          mul_le_mul hd (mul_le_mul (inv_anti₀ (by positivity) hS0) (bn _ m0) (norm_nonneg _) (by positivity)) (by positivity)
            (by positivity)
      _ = K * (1 / (2 * x)) ^ (b / 2) * (x⁻¹ * Cn) * (1 - p.1) ^ (-(1 / 4) : ℝ) * σ ^ (b / 2) *
          (genV x qm p 0 ^ (b / 2) * (genV x qm p 0)⁻¹) := by rw [mul_inv]; ring
      _ ≤ K * (1 / (2 * x)) ^ (b / 2) * (x⁻¹ * Cn) * (1 - p.1) ^ (-(1 / 4) : ℝ) * (σ ^ (b / 4) * qm ^ (b / 4)) *
          genPow b (genV x qm p 0) := by rw [f2]; gcongr
      _ = _ := by rw [hC₁]; ring
  by_cases hV : 0 < genV x qm p σ
  swap
  · have e : polA G n x qm p y σ θ - polA G n x qm p y 0 θ = (G p.1 (polU x qm p σ) p.2 - G p.1 (polU x qm p 0) p.2) *
        ((realS x qm (polPt x p y 0 θ) : ℂ)⁻¹ * n (polPt x p y 0 θ)) := by
      rw [polA_zero_gen hG hx hX (fun h => hV h.2), hG.space _ (polU x qm p σ) _ hk (by unfold genV at hV; linarith)]
      unfold polA; ring
    rw [e]
    refine T1.trans ?_
    gcongr <;> linarith
  obtain ⟨u1, u2⟩ := genV_region hx hq hX h1 hσ hV
  have hS := genS_bound (qm := qm) hx hX h1 hy hσ θ hV
  have mσ := (polPt_mem hx hqx hX h1 hy hσ θ u2).1
  have hdist := polPt_dist hqx hX h1 hx hy hσ θ u2
  rw [← he₀] at hdist
  have hg := dens_vanish hG hx b0 hK bK (kp := p.1) (u := polU x qm p σ) (v := p.2) (by linarith) h1 hV
  change ‖G p.1 (polU x qm p σ) p.2‖ ≤ K * _ * (genV x qm p σ / (2 * x)) ^ b at hg
  rw [div_eq_mul_one_div (genV x qm p σ), Real.mul_rpow hV.le (by positivity)] at hg
  obtain ⟨f1, -, f3⟩ := genPow_mul b0 hV u1
  have hS0' : x * genV x qm p σ ≤ |realS x qm (polPt x p y 0 θ)| := le_trans (by gcongr; linarith) hS0
  have hSd : |realS x qm (polPt x p y σ θ) - realS x qm (polPt x p y 0 θ)| ≤ Ls * e₀ * Real.sqrt σ := by
    have := (ls _ mσ _ m0).trans (mul_le_mul_of_nonneg_left hdist hLs)
    rw [Real.norm_eq_abs] at this; linarith
  have hnd : ‖n (polPt x p y σ θ) - n (polPt x p y 0 θ)‖ ≤ Ln * e₀ * Real.sqrt σ := by
    have := (ln _ mσ _ m0).trans (mul_le_mul_of_nonneg_left hdist hLn); linarith
  have hinv := inv_sub_interp (t := b / 2) (by positivity) hS hS0' hSd (by positivity) (by linarith)
  have hsq : Real.sqrt σ ^ (b / 2) = σ ^ (b / 4) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hσ]; congr 1; ring
  have hsq2 : Real.sqrt σ ≤ σ ^ (b / 4) * qm ^ (1 / 2 - b / 4) := by
    calc Real.sqrt σ = σ ^ (b / 4) * σ ^ (1 / 2 - b / 4) := by
          rw [← Real.rpow_add_of_nonneg hσ (by positivity) (by linarith), Real.sqrt_eq_rpow]; congr 1; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hσ hσq (by linarith)) (by positivity)
  rw [Real.mul_rpow (by positivity) (by positivity), hsq, Real.mul_rpow hx.le hV.le] at hinv
  have T2 : ‖G p.1 (polU x qm p σ) p.2 * ((realS x qm (polPt x p y σ θ) : ℂ)⁻¹ * (n (polPt x p y σ θ) - n (polPt x p y 0 θ)) +
      n (polPt x p y 0 θ) * (((realS x qm (polPt x p y σ θ))⁻¹ - (realS x qm (polPt x p y 0 θ))⁻¹ : ℝ) : ℂ))‖ ≤
      C₂ * (σ ^ (b / 4) * ((1 - p.1) ^ (-(1 / 4) : ℝ) * genPow b (genV x qm p σ))) := by
    set V := genV x qm p σ with hVd
    have t1 : ‖(realS x qm (polPt x p y σ θ) : ℂ)⁻¹ * (n (polPt x p y σ θ) - n (polPt x p y 0 θ)) +
        n (polPt x p y 0 θ) * (((realS x qm (polPt x p y σ θ))⁻¹ - (realS x qm (polPt x p y 0 θ))⁻¹ : ℝ) : ℂ)‖ ≤
        (x * V)⁻¹ * (Ln * e₀ * (σ ^ (b / 4) * qm ^ (1 / 2 - b / 4))) +
        Cn * (2 * ((Ls * e₀) ^ (b / 2) * σ ^ (b / 4)) * (x ^ (-1 - b / 2) * V ^ (-1 - b / 2))) := by
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_mul, norm_inv, norm_real, Real.norm_eq_abs]
        exact mul_le_mul (inv_anti₀ (by positivity) hS) (hnd.trans (by gcongr)) (norm_nonneg _) (by positivity)
      · rw [norm_mul, norm_real, Real.norm_eq_abs]
        exact mul_le_mul (bn _ m0) hinv (abs_nonneg _) hCn
    rw [norm_mul]
    calc _ ≤ K * (1 - p.1) ^ (-(1 / 4) : ℝ) * (V ^ b * (1 / (2 * x)) ^ b) * _ :=
          mul_le_mul hg t1 (norm_nonneg _) (by positivity)
      _ = K * (1 - p.1) ^ (-(1 / 4) : ℝ) * (1 / (2 * x)) ^ b * σ ^ (b / 4) *
          (x⁻¹ * (Ln * e₀) * qm ^ (1 / 2 - b / 4) * (V ^ b * V⁻¹) +
            Cn * (2 * (Ls * e₀) ^ (b / 2) * x ^ (-1 - b / 2)) * (V ^ b * V ^ (-1 - b / 2))) := by rw [mul_inv]; ring
      _ ≤ K * (1 - p.1) ^ (-(1 / 4) : ℝ) * (1 / (2 * x)) ^ b * σ ^ (b / 4) *
          (x⁻¹ * (Ln * e₀) * qm ^ (1 / 2 - b / 4) * ((2 * qm) ^ (b / 2) * genPow b V) +
            Cn * (2 * (Ls * e₀) ^ (b / 2) * x ^ (-1 - b / 2)) * genPow b V) := by rw [f3]; gcongr
      _ = _ := by rw [hC₂]; ring
  have e : polA G n x qm p y σ θ - polA G n x qm p y 0 θ = (G p.1 (polU x qm p σ) p.2 - G p.1 (polU x qm p 0) p.2) *
      ((realS x qm (polPt x p y 0 θ) : ℂ)⁻¹ * n (polPt x p y 0 θ)) + G p.1 (polU x qm p σ) p.2 *
      ((realS x qm (polPt x p y σ θ) : ℂ)⁻¹ * (n (polPt x p y σ θ) - n (polPt x p y 0 θ)) +
      n (polPt x p y 0 θ) * (((realS x qm (polPt x p y σ θ))⁻¹ - (realS x qm (polPt x p y 0 θ))⁻¹ : ℝ) : ℂ)) := by
    unfold polA; push_cast; ring
  rw [e]
  refine (norm_add_le _ _).trans ((add_le_add T1 T2).trans ?_)
  have w1 : 0 ≤ σ ^ (b / 4) * (1 - p.1) ^ (-(1 / 4) : ℝ) := by positivity
  have r1 := mul_nonneg (mul_nonneg c1 w1) g1
  have r2 := mul_nonneg (mul_nonneg c2 w1) g2
  nlinarith

/-! ### The integral over the target leg -/

/-- **[P5.G.a.16]** The radial integral of the singularity in the transverse plane. -/
theorem lintegral_radial {A κ b : ℝ} (hκ : 0 < κ) (hb : 0 < b) :
    ∫⁻ v : EuclideanSpace ℝ (Fin 2), ENNReal.ofReal (genPow b (A - κ * ‖v‖ ^ 2)) ≤
      ENNReal.ofReal (2 * Real.pi / (κ * b) * |A| ^ (b / 2)) := by
  rcases le_or_gt A 0 with hA | hA
  · have e : ∀ v : EuclideanSpace ℝ (Fin 2), ENNReal.ofReal (genPow b (A - κ * ‖v‖ ^ 2)) = 0 := fun v => by
      unfold genPow
      rw [ite_eq_right (by have : 0 ≤ κ * ‖v‖ ^ 2 := by positivity
                           linarith), ENNReal.ofReal_zero]
    simp [e]
  obtain ⟨R, hR⟩ : ∃ R, R = Real.sqrt (A / κ) := ⟨_, rfl⟩
  have hR0 : 0 < R := by rw [hR]; positivity
  have hR2 : κ * R ^ 2 = A := by rw [hR, Real.sq_sqrt (by positivity)]; field_simp
  have pos : ∀ r ∈ Ioo 0 R, 0 < A - κ * r ^ 2 := fun r hr => by
    have : r ^ 2 < R ^ 2 := pow_lt_pow_left₀ hr.2 hr.1.le two_ne_zero
    nlinarith
  set g : ℝ → ℝ := fun r => -((A - κ * r ^ 2) ^ (b / 2)) / (κ * b) with hg
  set g' : ℝ → ℝ := fun r => r * (A - κ * r ^ 2) ^ (b / 2 - 1) with hg'
  have hc : ContinuousOn g (Icc 0 R) := by
    refine Continuous.continuousOn ?_
    exact ((Continuous.rpow_const (by fun_prop) fun _ => .inr (by positivity)).neg).div_const _
  have hd : ∀ r ∈ Ioo 0 R, HasDerivAt g (g' r) r := fun r hr => by
    have h1 : HasDerivAt (fun r : ℝ => A - κ * r ^ 2) (-(κ * (2 * r))) r := by
      simpa using ((hasDerivAt_pow 2 r).const_mul κ).const_sub A
    have h2 := ((h1.rpow_const (p := b / 2) (.inl (pos r hr).ne')).neg).div_const (κ * b)
    refine h2.congr_deriv ?_
    simp only [hg']; field_simp
  have hp : ∀ r ∈ Ioo 0 R, 0 ≤ g' r := fun r hr => mul_nonneg hr.1.le (Real.rpow_nonneg (pos r hr).le _)
  have hint := intervalIntegral.integrableOn_deriv_of_nonneg hc hd hp
  have hval : ∫ r in Ioo 0 R, g' r = A ^ (b / 2) / (κ * b) := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hR0.le,
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hR0.le hc hd
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hR0.le).2 hint)]
    simp only [hg]
    rw [hR2, sub_self, Real.zero_rpow (by positivity)]; simp; ring
  have he : ∀ r ∈ Ioi (0 : ℝ), r ^ (2 - 1) • genPow b (A - κ * r ^ 2) = (Ioo 0 R).indicator g' r := fun r hr => by
    unfold genPow
    by_cases h : r < R
    · rw [indicator_of_mem (show r ∈ Ioo 0 R from ⟨hr, h⟩), ite_eq_left (pos r ⟨hr, h⟩)]; simp [hg']
    · rw [indicator_of_notMem (show r ∉ Ioo 0 R from fun h' => h h'.2), ite_eq_right, smul_zero]
      have : R ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ hR0.le (not_lt.1 h) 2
      nlinarith
  have hI : Integrable fun v : EuclideanSpace ℝ (Fin 2) => genPow b (A - κ * ‖v‖ ^ 2) := by
    refine (integrable_fun_norm_addHaar volume (f := fun r => genPow b (A - κ * r ^ 2))).2 ?_
    rw [finrank_euclideanSpace_fin, integrableOn_congr_fun he measurableSet_Ioi]
    exact ((integrable_indicator_iff measurableSet_Ioo).2 (hint.mono_set Ioo_subset_Ioc_self)).integrableOn
  rw [← ofReal_integral_eq_lintegral_ofReal hI (Eventually.of_forall fun v => genPow_nonneg _ _),
    integral_fun_norm_addHaar volume (fun r => genPow b (A - κ * r ^ 2)), finrank_euclideanSpace_fin,
    setIntegral_congr_fun measurableSet_Ioi he, setIntegral_indicator measurableSet_Ioo,
    inter_eq_self_of_subset_right Ioo_subset_Ioi_self, hval, Measure.real, EuclideanSpace.volume_ball_fin_two, abs_of_pos hA]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  simp [Real.pi_pos.le]
  ring

/-- **[P5.G.a.d5]** The bound in the target leg at fixed `σ`. -/
noncomputable def genJ (x qm b σ : ℝ) (p : LF.Momentum) : ℝ :=
  if 0 < p.1 - x ∧ p.1 < 1 then (p.1 - x) ^ (-(9 / 8) : ℝ) * ((1 - p.1) ^ (-(1 / 4) : ℝ) * genPow b (genV x qm p σ)) else 0

/-- **[P5.G.a.17]** The bound is not negative and measurable. -/
theorem genJ_reg (x qm b : ℝ) : (∀ σ p, 0 ≤ genJ x qm b σ p) ∧ Measurable fun q : LF.Momentum × ℝ => genJ x qm b q.2 q.1 := by
  constructor
  · intro σ p
    unfold genJ; split_ifs with h
    · have h1 := h.1
      have h2 : 0 < 1 - p.1 := by linarith [h.2]
      have := genPow_nonneg b (genV x qm p σ); positivity
    · exact le_rfl
  · have hV : Measurable fun q : LF.Momentum × ℝ => genV x qm q.1 q.2 := by unfold genV polU; fun_prop
    have hP : Measurable fun q : LF.Momentum × ℝ => genPow b (genV x qm q.1 q.2) := by
      unfold genPow
      exact Measurable.ite (measurableSet_lt measurable_const hV) (hV.pow_const _) measurable_const
    unfold genJ
    have a1 : Measurable fun q : LF.Momentum × ℝ => (q.1.1 - x) ^ (-(9 / 8) : ℝ) := by fun_prop
    have a2 : Measurable fun q : LF.Momentum × ℝ => (1 - q.1.1) ^ (-(1 / 4) : ℝ) := by fun_prop
    have a3 : MeasurableSet {q : LF.Momentum × ℝ | 0 < q.1.1 - x} := measurableSet_lt measurable_const (by fun_prop)
    have a4 : MeasurableSet {q : LF.Momentum × ℝ | q.1.1 < 1} := measurableSet_lt (by fun_prop) measurable_const
    exact Measurable.ite (a3.inter a4) (a1.mul (a2.mul hP)) measurable_const

/-- **[P5.G.a.18] The integral over the target leg is bounded uniformly in `σ`.** The `k_T` integral of `|k²|^{β/2-1}` gives a
factor `X`, which makes `X^{-9/8}` integrable. -/
theorem lintegral_genJ {b : ℝ} (hx : 0 < x) (hq : 0 < qm) (hb : 0 < b) : ∃ C : ℝ, ∀ σ, 0 ≤ σ → σ ≤ qm →
    ∫⁻ p : LF.Momentum, ENNReal.ofReal (genJ x qm b σ p) ≤ ENNReal.ofReal C := by
  set c := 2 * Real.pi / (x * b) * (2 * qm) ^ (b / 2) with hc
  have c0 : 0 ≤ c := by have := Real.pi_pos; positivity
  set h : ℝ → ℝ := (Ioo x 1).indicator fun kp => c * ((kp - x) ^ (-(1 / 4) : ℝ) + (1 - kp) ^ (-(1 / 2) : ℝ)) with hh
  have h0 : ∀ kp, 0 ≤ h kp := fun kp => indicator_nonneg (fun kp hk => by
    have h1 := sub_pos.2 hk.1
    have h2 := sub_pos.2 hk.2
    positivity) _
  have hI : Integrable h := by
    refine (integrable_indicator_iff measurableSet_Ioo).2 ?_
    rcases le_or_gt 1 x with h1 | h1
    · rw [Ioo_eq_empty (not_lt.2 h1)]; exact integrableOn_empty
    have i1 : IntervalIntegrable (fun kp : ℝ => (kp - x) ^ (-(1 / 4) : ℝ)) volume x 1 := by
      have := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1 - x) (r := -(1 / 4)) (by norm_num)).comp_sub_right x
      simpa using this
    have i2 : IntervalIntegrable (fun kp : ℝ => (1 - kp) ^ (-(1 / 2) : ℝ)) volume x 1 := by
      have := (intervalIntegral.intervalIntegrable_rpow' (a := 1 - x) (b := 0) (r := -(1 / 2)) (by norm_num)).comp_sub_left 1
      simpa using this
    exact ((intervalIntegrable_iff_integrableOn_Ioo_of_le h1.le).1 (i1.add i2)).const_mul c
  refine ⟨∫ kp, h kp, fun σ h1 h2 => ?_⟩
  have hJ : Measurable fun p : LF.Momentum => ENNReal.ofReal (genJ x qm b σ p) :=
    ((genJ_reg x qm b).2.comp (f := fun p : LF.Momentum => (p, σ)) (by fun_prop)).ennreal_ofReal
  rw [ofReal_integral_eq_lintegral_ofReal hI (Eventually.of_forall h0), Measure.volume_eq_prod, lintegral_prod _ hJ.aemeasurable]
  refine lintegral_mono fun kp => ?_
  by_cases hk : 0 < kp - x ∧ kp < 1
  swap
  · have : ∀ v : EuclideanSpace ℝ (Fin 2), genJ x qm b σ (kp, v) = 0 := fun v => by unfold genJ; exact ite_eq_right hk
    simp [this]
  obtain ⟨hX, hk1⟩ := hk
  have w0 : 0 < 1 - kp := by linarith
  have e : ∀ v : EuclideanSpace ℝ (Fin 2), ENNReal.ofReal (genJ x qm b σ (kp, v)) =
      ENNReal.ofReal ((kp - x) ^ (-(9 / 8) : ℝ) * (1 - kp) ^ (-(1 / 4) : ℝ)) *
        ENNReal.ofReal (genPow b (2 * kp * (qm - σ) - x / (kp - x) * ‖v‖ ^ 2)) := fun v => by
    rw [← ENNReal.ofReal_mul (by positivity)]
    unfold genJ
    rw [ite_eq_left ⟨hX, hk1⟩, genV_eq (p := (kp, v)) hX, mul_assoc ((kp - x) ^ (-(9 / 8) : ℝ))]
  simp only [e]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (mul_le_mul_right (lintegral_radial (div_pos hx hX) hb) _).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [hh, indicator_of_mem (show kp ∈ Ioo x 1 from ⟨sub_pos.1 hX, hk1⟩)]
  have hA : |2 * kp * (qm - σ)| ≤ 2 * qm := by
    rw [abs_of_nonneg (mul_nonneg (by linarith) (sub_nonneg.2 h2))]
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ kp) h1]
  have hA' : |2 * kp * (qm - σ)| ^ (b / 2) ≤ (2 * qm) ^ (b / 2) := Real.rpow_le_rpow (abs_nonneg _) hA (by positivity)
  have eX : (kp - x) ^ (-(9 / 8) : ℝ) * (kp - x) = (kp - x) ^ (-(1 / 8) : ℝ) := by
    rw [← Real.rpow_add_one hX.ne']; norm_num
  have eY : (kp - x) ^ (-(1 / 4) : ℝ) = ((kp - x) ^ (-(1 / 8) : ℝ)) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hX.le]; norm_num
  have eW : (1 - kp) ^ (-(1 / 2) : ℝ) = ((1 - kp) ^ (-(1 / 4) : ℝ)) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul w0.le]; norm_num
  have hpi := Real.pi_pos
  calc _ ≤ (kp - x) ^ (-(9 / 8) : ℝ) * (1 - kp) ^ (-(1 / 4) : ℝ) * (2 * Real.pi / (x / (kp - x) * b) * (2 * qm) ^ (b / 2)) := by
        gcongr
    _ = c * (((kp - x) ^ (-(9 / 8) : ℝ) * (kp - x)) * (1 - kp) ^ (-(1 / 4) : ℝ)) := by rw [hc]; field_simp
    _ ≤ _ := by
        rw [eX, eY, eW]
        refine mul_le_mul_of_nonneg_left ?_ c0
        nlinarith [sq_nonneg ((kp - x) ^ (-(1 / 8) : ℝ) - (1 - kp) ^ (-(1 / 4) : ℝ)), sq_nonneg ((kp - x) ^ (-(1 / 8) : ℝ)),
          sq_nonneg ((1 - kp) ^ (-(1 / 4) : ℝ))]

/-- **[P5.G.a.19]** Integrability from a uniform bound on the slices. -/
theorem integrable_slice {Y Z : Type*} [MeasurableSpace Y] [MeasurableSpace Z] {μ : Measure Y} {ν : Measure Z} [SFinite μ]
    [SFinite ν] {F : Y × Z → ℝ} {g : Z → ℝ} {C : ℝ} (hF : Measurable F) (h0 : ∀ q, 0 ≤ F q) (hg : Integrable g ν)
    (h : ∀ z, g z ≠ 0 → ∫⁻ p, ENNReal.ofReal (F (p, z)) ∂μ ≤ ENNReal.ofReal C) :
    Integrable (fun q : Y × Z => F q * g q.2) (μ.prod ν) := by
  have hm : AEStronglyMeasurable (fun q : Y × Z => F q * g q.2) (μ.prod ν) :=
    hF.aestronglyMeasurable.mul hg.1.comp_snd
  refine ⟨hm, ?_⟩
  rw [HasFiniteIntegral, lintegral_prod_symm _ hm.eNorm]
  refine lt_of_le_of_lt (lintegral_mono (g := fun z => ENNReal.ofReal C * ‖g z‖ₑ) fun z => ?_) ?_
  · simp only [eNorm_mul]
    rw [lintegral_mul_const' _ _ eNorm_ne_top]
    by_cases hz : g z = 0
    · simp [hz]
    · refine mul_le_mul_left (le_trans (le_of_eq (lintegral_congr fun p => ?_)) (h z hz)) _
      exact Real.eNorm_of_nonneg (h0 _)
  · rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hg.2

/-! ### Analyticity -/

/-- **[P5.G.a.20]** Measurability of the amplitude in all variables. -/
theorem measurable_polA_gen (hG : GenDens G α M) (hn : Continuous n) :
    Measurable fun v : LF.Momentum × (ℝ × (ℝ × ℝ)) => polA G n x qm v.1 v.2.1 v.2.2.1 v.2.2.2 := by
  have m1 : Measurable fun v : LF.Momentum × (ℝ × (ℝ × ℝ)) => G v.1.1 (polU x qm v.1 v.2.2.1) v.1.2 := by
    unfold polU
    exact hG.meas.comp (f := fun v : LF.Momentum × (ℝ × (ℝ × ℝ)) => (v.1.1, (2 * (v.1.1 - x) * v.2.2.1 + ‖v.1.2‖ ^ 2) /
      (2 * (v.1.1 - x)) - qm, v.1.2)) (by fun_prop)
  have m2 : Measurable fun v : LF.Momentum × (ℝ × (ℝ × ℝ)) => polPt x v.1 v.2.1 v.2.2.1 v.2.2.2 := by
    unfold polPt genPt lcm'; fun_prop
  refine m1.mul (Measurable.mul (Measurable.inv ?_) (hn.measurable.comp m2))
  exact measurable_ofReal.comp ((contDiff_realS (x := x) (qm := qm)).continuous.measurable.comp m2)

/-- **[P5.G.a.21]** The weight in `k⁺` below its bound. -/
theorem polX_bound_gen {ε : ℂ} (hε : |ε.re| ≤ 1 / 8) {p : LF.Momentum} (hX : 0 < p.1 - x) (h1 : p.1 < 1) (hx : 0 < x) :
    ‖polX x ε p‖ ≤ (p.1 - x) ^ (-(9 / 8) : ℝ) := by
  obtain ⟨e1, e2⟩ := abs_le.1 hε
  unfold polX
  rw [ite_eq_left hX, norm_cpow_eq_rpow_re_of_pos (by positivity)]
  have e : (-ε - 1).re = -ε.re - 1 := by simp
  rw [e]
  calc (2 * (p.1 - x)) ^ (-ε.re - 1) ≤ (p.1 - x) ^ (-ε.re - 1) :=
        Real.rpow_le_rpow_of_nonpos hX (by linarith) (by linarith)
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge hX (by linarith) (by linarith)

/-- **[P5.G.a.22]** The weight in `σ` times a small power, below an integrable bound. -/
theorem polS_bound_gen {r : ℝ} (hr : r ≤ 1 / 8) (hq : 0 < qm) {ε : ℂ} (hε : |ε.re| ≤ r) (σ : ℝ) :
    ‖polS qm ε σ‖ * σ ^ (2 * r) ≤ (Ioo (0 : ℝ) qm).indicator (fun σ => (1 + qm) * σ ^ (r - 1)) σ := by
  obtain ⟨e1, e2⟩ := abs_le.1 hε
  unfold polS
  by_cases h : σ ∈ Ioo (0 : ℝ) qm
  swap
  · rw [indicator_of_notMem h, indicator_of_notMem h, norm_zero, zero_mul]
  rw [indicator_of_mem h, indicator_of_mem h, norm_cpow_eq_rpow_re_of_pos h.1, ← Real.rpow_add h.1]
  have e : (-ε - 1).re + 2 * r = (r - ε.re) + (r - 1) := by simp; ring
  rw [e, Real.rpow_add h.1]
  refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg h.1.le _)
  rcases le_total σ 1 with h1 | h1
  · exact (Real.rpow_le_one h.1.le h1 (by linarith)).trans (by linarith)
  · refine (Real.rpow_le_rpow_of_exponent_le h1 (by linarith : r - ε.re ≤ 1)).trans ?_
    rw [Real.rpow_one]; linarith [h.2]

/-- **[P5.G.a.d7]** The bound in `σ`. -/
noncomputable def genS (qm b : ℝ) : ℝ → ℝ := (Ioo (0 : ℝ) qm).indicator fun σ => (1 + qm) * σ ^ (b / 8 - 1)

/-- **[P5.G.a.d8]** The bound in `y`, `σ`, `θ`. -/
noncomputable def genZ (qm b : ℝ) (z : ℝ × (ℝ × ℝ)) : ℝ := ladBy z.1 * (genS qm b z.2.1 * ladBy (z.2.2 / Real.pi))

/-- **[P5.G.a.d9]** The bound of the rest in all variables. -/
noncomputable def genB (x qm b : ℝ) (v : LF.Momentum × (ℝ × (ℝ × ℝ))) : ℝ :=
  genJ x qm b v.2.2.1 v.1 * genZ qm b v.2 + genJ x qm b 0 v.1 * genZ qm b v.2

/-- **[P5.G.a.23a]** The bound is integrable. -/
theorem integrable_genB {b : ℝ} (hx : 0 < x) (hq : 0 < qm) (hb : 0 < b) : Integrable (genB x qm b) polMu := by
  obtain ⟨C', hC'⟩ := lintegral_genJ hx hq hb
  obtain ⟨j0, jm⟩ := genJ_reg x qm b
  have hgI : Integrable (genZ qm b) ((volume.restrict (Ioo (0 : ℝ) 1)).prod ((volume.restrict (Ioi (0 : ℝ))).prod
      (volume.restrict (Ioo (0 : ℝ) Real.pi)))) := by
    have h1 : Integrable (genS qm b) (volume.restrict (Ioi (0 : ℝ))) := integrable_sigma hq _ (by linarith)
    exact integrable_ladBy.mul_prod (h1.mul_prod sin_pow_bound.1)
  have hgz : ∀ z, genZ qm b z ≠ 0 → z.2.1 ∈ Ioo (0 : ℝ) qm := fun z hz => by
    by_contra h
    exact hz (by unfold genZ genS; rw [indicator_of_notMem h, zero_mul, mul_zero])
  have m1 : Measurable fun q : LF.Momentum × (ℝ × (ℝ × ℝ)) => genJ x qm b q.2.2.1 q.1 :=
    jm.comp (f := fun q : LF.Momentum × (ℝ × (ℝ × ℝ)) => (q.1, q.2.2.1)) (by fun_prop)
  have m2 : Measurable fun q : LF.Momentum × (ℝ × (ℝ × ℝ)) => genJ x qm b 0 q.1 :=
    jm.comp (f := fun q : LF.Momentum × (ℝ × (ℝ × ℝ)) => (q.1, (0 : ℝ))) (by fun_prop)
  have I1 : Integrable (fun q : LF.Momentum × (ℝ × (ℝ × ℝ)) => genJ x qm b q.2.2.1 q.1 * genZ qm b q.2) polMu :=
    integrable_slice (F := fun q : LF.Momentum × (ℝ × (ℝ × ℝ)) => genJ x qm b q.2.2.1 q.1) (g := genZ qm b) (C := C') m1
      (fun q => j0 q.2.2.1 q.1) hgI fun z hz => hC' z.2.1 (hgz z hz).1.le (hgz z hz).2.le
  have I2 : Integrable (fun q : LF.Momentum × (ℝ × (ℝ × ℝ)) => genJ x qm b 0 q.1 * genZ qm b q.2) polMu :=
    integrable_slice (F := fun q : LF.Momentum × (ℝ × (ℝ × ℝ)) => genJ x qm b 0 q.1) (g := genZ qm b) (C := C') m2
      (fun q => j0 0 q.1) hgI fun z _ => hC' 0 le_rfl hq.le
  exact I1.add I2

/-- **[P5.G.a.23b]** The pointwise bound of the rest. -/
theorem realRest_le (hG : GenDens G α M) (hx : 0 < x) (hq : 0 < qm) (hn : ContDiff ℝ (↑(⊤ : ℕ∞)) n) :
    ∃ C, ∀ v : LF.Momentum × (ℝ × (ℝ × ℝ)), v.2.1 ∈ Ioo (0 : ℝ) 1 → 0 < v.2.2.1 → v.2.2.2 ∈ Ioo (0 : ℝ) Real.pi →
      ∀ ε : ℂ, |ε.re| ≤ genExp α M / 8 → ‖polW x qm ε v * (polA G n x qm v.1 v.2.1 v.2.2.1 v.2.2.2 -
        polA G n x qm v.1 v.2.1 0 0)‖ ≤ C * genB x qm (genExp α M) v := by
  obtain ⟨C, hC, hb⟩ := polA_sub_gen hG hx hq hn
  obtain ⟨b0, b1⟩ := genExp_mem hG
  have j0 := (genJ_reg x qm (genExp α M)).1
  refine ⟨C, ?_⟩
  rintro ⟨p, y, σ, θ⟩ hy hσ hθ ε hε'
  simp only at hy hσ hθ ⊢
  generalize genExp α M = b at *
  have hε2 : |ε.re| ≤ 1 / 8 := hε'.trans (by linarith)
  have hθ' : θ / Real.pi ∈ Ioo (0 : ℝ) 1 := ⟨div_pos hθ.1 Real.pi_pos, (div_lt_one Real.pi_pos).2 hθ.2⟩
  have c4 : ‖polS qm ε σ‖ * σ ^ (b / 4) ≤ genS qm b σ := by
    have := polS_bound_gen (r := b / 8) (by linarith) hq hε' σ
    rwa [show 2 * (b / 8) = b / 4 by ring] at this
  have s0 : 0 ≤ genS qm b σ := le_trans (by positivity) c4
  have y0 := ladBy_nonneg hy
  have t0 := ladBy_nonneg hθ'
  have g0 : 0 ≤ genZ qm b (y, σ, θ) := mul_nonneg y0 (mul_nonneg s0 t0)
  have h0 : 0 ≤ C * genB x qm b (p, y, σ, θ) :=
    mul_nonneg hC (add_nonneg (mul_nonneg (j0 _ _) g0) (mul_nonneg (j0 _ _) g0))
  by_cases hX : 0 < p.1 - x
  swap
  · unfold polW polX; rw [ite_eq_right hX, zero_mul, zero_mul, norm_zero]; exact h0
  by_cases h1 : p.1 < 1
  swap
  · rw [polA_zero_gen hG hx hX (fun h => h1 h.1), polA_zero_gen hG hx hX (fun h => h1 h.1), sub_zero, mul_zero, norm_zero]
    exact h0
  by_cases hq' : σ ∈ Ioo (0 : ℝ) qm
  swap
  · unfold polW polS; rw [indicator_of_notMem hq', zero_mul, mul_zero, mul_zero, zero_mul, norm_zero]; exact h0
  have hA := hb p y σ θ hX h1 hy hσ.le hq'.2.le
  rw [polA_zero_theta] at hA
  have w0 : 0 < 1 - p.1 := by linarith
  have p1 := genPow_nonneg b (genV x qm p σ)
  have p2 := genPow_nonneg b (genV x qm p 0)
  have c1 := polX_bound_gen hε2 hX h1 hx
  have c2 := norm_ypow_le (hε2.trans (by norm_num)) hy
  have c3 := sin_pow_bound.2 ε hε2 _ hθ
  have eB : genB x qm b (p, y, σ, θ) = ((p.1 - x) ^ (-(9 / 8) : ℝ) * ((1 - p.1) ^ (-(1 / 4) : ℝ) *
      (genPow b (genV x qm p σ) + genPow b (genV x qm p 0)))) * (ladBy y * (genS qm b σ * ladBy (θ / Real.pi))) := by
    unfold genB genJ genZ
    rw [ite_eq_left ⟨hX, h1⟩, ite_eq_left ⟨hX, h1⟩]; ring
  rw [eB]
  unfold polW
  rw [norm_mul, norm_mul, norm_mul, norm_mul]
  have P0 : 0 ≤ (1 - p.1) ^ (-(1 / 4) : ℝ) * (genPow b (genV x qm p σ) + genPow b (genV x qm p 0)) := by positivity
  generalize (1 - p.1) ^ (-(1 / 4) : ℝ) * (genPow b (genV x qm p σ) + genPow b (genV x qm p 0)) = P at *
  generalize ‖polA G n x qm p y σ θ - polA G n x qm p y 0 0‖ = A at *
  simp only at c2 c3 ⊢
  have hY := norm_nonneg (((y * (1 - y) : ℝ) : ℂ) ^ (-ε))
  have hΘ := norm_nonneg (((Real.sin θ : ℝ) : ℂ) ^ (-2 * ε))
  generalize ‖((y * (1 - y) : ℝ) : ℂ) ^ (-ε)‖ = Y at *
  generalize ‖((Real.sin θ : ℝ) : ℂ) ^ (-2 * ε)‖ = Θ at *
  have hS := norm_nonneg (polS qm ε σ)
  have hXn := norm_nonneg (polX x ε p)
  generalize ‖polS qm ε σ‖ = S at *
  generalize ‖polX x ε p‖ = Z at *
  have hX9 : 0 ≤ (p.1 - x) ^ (-(9 / 8) : ℝ) := by positivity
  calc Z * (Y * (S * Θ)) * A ≤ Z * (Y * (S * Θ)) * (C * (σ ^ (b / 4) * P)) := mul_le_mul_of_nonneg_left hA (by positivity)
    _ = C * ((Z * P) * (Y * ((S * σ ^ (b / 4)) * Θ))) := by ring
    _ ≤ _ := by gcongr

/-- **[P5.G.a.23] The rest of the vertex real cut is analytic at `ε = 0` for a general target density** (analogue of
`realRest_holo` [P5.V.1.X7.8n] without `StruckDens` and `QuadDens`). The radius `α/(32(M+1))` depends only on the Hölder data of the
target, not on `x` or `q⁻`. -/
theorem realRest_holo_gen (hG : GenDens G α M) (hx : 0 < x) (hq : 0 < qm) (hn : ContDiff ℝ (↑(⊤ : ℕ∞)) n) :
    ∃ B, DominatedHolo polMu (fun ε v => polW x qm ε v * (polA G n x qm v.1 v.2.1 v.2.2.1 v.2.2.2 -
      polA G n x qm v.1 v.2.1 0 0)) B (genExp α M / 8) := by
  obtain ⟨C, hb⟩ := realRest_le hG hx hq hn
  have b0 := (genExp_mem hG).1
  have m1 := measurable_polA_gen (x := x) (qm := qm) hG hn.continuous
  refine ⟨fun v => C * genB x qm (genExp α M) v, by positivity, (integrable_genB hx hq b0).const_mul C, fun ε _ => ?_, ?_, ?_⟩
  · refine Measurable.aestronglyMeasurable ((measurable_polW ε).2.2.mul (m1.sub ?_))
    exact m1.comp (f := fun v : LF.Momentum × (ℝ × (ℝ × ℝ)) => (v.1, (v.2.1, ((0 : ℝ), (0 : ℝ))))) (by fun_prop)
  · filter_upwards [polMu_ae] with v hv
    have h2 : ((Real.sin v.2.2.2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sin_pos_of_mem_Ioo hv.2.2).ne'
    unfold polW
    exact (((polX_diff v.1).mul ((ypow_diff hv.1).mul ((polS_diff v.2.2.1).mul
      (((differentiable_const (-2 : ℂ)).mul differentiable_id).const_cpow (.inl h2))))).mul_const _).differentiableOn
  · filter_upwards [polMu_ae] with v hv ε hε
    exact hb v hv.1 hv.2.1 hv.2.2 ε ((abs_re_le_norm ε).trans (mem_ball_zero_iff.1 hε).le)

/-- **[P5.G.a.24] The coefficient of the jet pole is analytic at `ε = 0`** for a general target density (analogue of
`realRes_holo` [P5.V.1.X7.8m]). -/
theorem realRes_holo_gen (hG : GenDens G α M) (hx : 0 < x) (hq : 0 < qm) (hn : Continuous n) :
    ∃ B, DominatedHolo ((volume : Measure LF.Momentum).prod (volume.restrict (Ioo (0 : ℝ) 1))) (fun ε q => polX x ε q.1 *
      (((q.2 * (1 - q.2) : ℝ) : ℂ) ^ (-ε) * polA G n x qm q.1 q.2 0 0)) B (1 / 8) := by
  obtain ⟨C, hC, hb⟩ := polA_bound_gen hG hx hq hn
  obtain ⟨b0, b1⟩ := genExp_mem hG
  set b := genExp α M
  obtain ⟨C', hC'⟩ := lintegral_genJ hx hq b0
  obtain ⟨j0, jm⟩ := genJ_reg x qm b
  have hae : ∀ᵐ q : LF.Momentum × ℝ ∂((volume : Measure LF.Momentum).prod (volume.restrict (Ioo (0 : ℝ) 1))), q.2 ∈ Ioo (0 : ℝ) 1 :=
    Measure.quasiMeasurePreserving_snd.ae (p := fun y : ℝ => y ∈ Ioo (0 : ℝ) 1) (ae_restrict_mem measurableSet_Ioo)
  have I2 := integrable_slice (μ := (volume : Measure LF.Momentum)) (F := fun q : LF.Momentum × ℝ => genJ x qm b 0 q.1) (C := C')
    (jm.comp (f := fun q : LF.Momentum × ℝ => (q.1, (0 : ℝ))) (by fun_prop)) (fun q => j0 _ _) integrable_ladBy
    fun z _ => hC' _ le_rfl hq.le
  refine ⟨fun q => C * (genJ x qm b 0 q.1 * ladBy q.2), by norm_num, I2.const_mul C, fun ε _ => ?_, ?_, ?_⟩
  · refine Measurable.aestronglyMeasurable (((measurable_polW (qm := qm) ε).1.comp measurable_fst).mul (Measurable.mul (by fun_prop) ?_))
    exact (measurable_polA_gen (x := x) (qm := qm) hG hn).comp (f := fun q : LF.Momentum × ℝ => (q.1, (q.2, ((0 : ℝ), (0 : ℝ)))))
      (by fun_prop)
  · filter_upwards [hae] with q hy
    exact ((polX_diff q.1).mul ((ypow_diff hy).mul_const _)).differentiableOn
  · filter_upwards [hae] with q hy ε hε
    have hε' : |ε.re| ≤ 1 / 8 := (abs_re_le_norm ε).trans (mem_ball_zero_iff.1 hε).le
    have y0 := ladBy_nonneg hy
    have h0 : 0 ≤ C * (genJ x qm b 0 q.1 * ladBy q.2) := mul_nonneg hC (mul_nonneg (j0 _ _) y0)
    by_cases hX : 0 < q.1.1 - x
    swap
    · unfold polX; rw [ite_eq_right hX, zero_mul, norm_zero]; exact h0
    by_cases h1 : q.1.1 < 1
    swap
    · rw [polA_zero_gen hG hx hX (fun h => h1 h.1), mul_zero, mul_zero, norm_zero]; exact h0
    have w0 : 0 < 1 - q.1.1 := by linarith
    have p2 := genPow_nonneg b (genV x qm q.1 0)
    rw [norm_mul, norm_mul]
    calc _ ≤ (q.1.1 - x) ^ (-(9 / 8) : ℝ) * (ladBy q.2 * (C * ((1 - q.1.1) ^ (-(1 / 4) : ℝ) * genPow b (genV x qm q.1 0)))) :=
          mul_le_mul (polX_bound_gen hε' hX h1 hx) (mul_le_mul (norm_ypow_le (hε'.trans (by norm_num)) hy)
            (hb q.1 q.2 0 0 hX h1 hy le_rfl) (norm_nonneg _) y0) (by positivity) (by positivity)
      _ = _ := by unfold genJ; rw [ite_eq_left ⟨hX, h1⟩]; ring

/-- **[P5.G.a.25]** The rest of the real cut is analytic at `ε = 0`. -/
theorem analyticAt_realRest_gen (hG : GenDens G α M) (hx : 0 < x) (hq : 0 < qm) (hn : ContDiff ℝ (↑(⊤ : ℕ∞)) n) :
    AnalyticAt ℂ (realRest G n x qm) 0 := (realRest_holo_gen hG hx hq hn).choose_spec.analyticAt

/-! ### The density of a target with H3 and the regularity conditions -/

section Target

variable {nf : ℕ} (T : TargetSubgraph nf) (f : Fin nf) (a : Bool)
  (s : (j : Fin (TargetSubgraph.pairLegsOf f a).length) → ((TargetSubgraph.pairLegsOf f a).get j).1.spinIdx)
  (c : (j : Fin (TargetSubgraph.pairLegsOf f a).length) → ((TargetSubgraph.pairLegsOf f a).get j).1.colorIdx)

/-- **[P5.G.a.d6]** One component of the pair amplitude in units `P⁺ = m = 1`. -/
noncomputable def pairDens (kp u : ℝ) (v : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  T.pairSlice f a (kp * T.Pplus, T.m • v) s c (u * T.m ^ 2 / T.Pplus)

/-- **[P5.G.a.26]** Both sides of the cut have exactly one leg of the pair. -/
theorem pairLegs_sum {E : Type*} [AddCommMonoid E] (e : E) (t : Bool) :
    ∑ j with ((TargetSubgraph.pairLegsOf f a).get j).2 = t, (fun _ => e) j = e := by
  rw [Finset.sum_filter]
  refine (Fin.sum_univ_two _).trans ?_
  cases t <;> simp [TargetSubgraph.pairLegsOf]

/-- **[P5.G.a.27]** Measurability follows from the joint Hölder continuity of H3 inside the support. -/
theorem measurable_pairDens (hT : T.CollinearScaling) (hE : T.EdgeRegular) :
    Measurable fun q : ℝ × ℝ × EuclideanSpace ℝ (Fin 2) => pairDens T f a s c q.1 q.2.1 q.2.2 := by
  have hP := T.Pplus_pos
  have hm := T.m_pos
  set F := fun q : ℝ × ℝ × EuclideanSpace ℝ (Fin 2) => pairDens T f a s c q.1 q.2.1 q.2.2 with hF
  set S : Set (ℝ × ℝ × EuclideanSpace ℝ (Fin 2)) := {q | 0 < q.1 ∧ q.1 < 1} with hS
  have hSo : IsOpen S := by
    have h1 : IsOpen {q : ℝ × ℝ × EuclideanSpace ℝ (Fin 2) | 0 < q.1} := isOpen_lt continuous_const continuous_fst
    have h2 : IsOpen {q : ℝ × ℝ × EuclideanSpace ℝ (Fin 2) | q.1 < 1} := isOpen_lt continuous_fst continuous_const
    exact h1.inter h2
  have hz : ∀ q, q ∉ S → F q = 0 := fun q hq => by
    by_contra hne
    obtain ⟨h1, h2⟩ := hT.support _ _ _ _ hne
    rw [pairLegs_sum f a (q.1 * T.Pplus) true, mul_div_cancel_right₀ _ hP.ne'] at h1 h2
    rcases h2.lt_or_eq with h3 | h3
    · exact hq ⟨h1, h3⟩
    · exact hne (hE.edge f a s c (q.1 * T.Pplus, T.m • q.2.2) (by simp [h3]) _)
  have hc : ContinuousOn F S := by
    intro q₀ h₀
    refine ContinuousAt.continuousWithinAt ?_
    obtain ⟨β, b0, -, H⟩ := hT.holder
    obtain ⟨δ, hδ⟩ : ∃ δ, δ = min q₀.1 (1 - q₀.1) / 2 := ⟨_, rfl⟩
    have m0 : 0 < min q₀.1 (1 - q₀.1) := lt_min h₀.1 (sub_pos.2 h₀.2)
    have d0 : 0 < δ := by rw [hδ]; positivity
    have d1 : δ < q₀.1 := by rw [hδ]; linarith [min_le_left q₀.1 (1 - q₀.1)]
    have d2 : q₀.1 < 1 - δ := by rw [hδ]; linarith [min_le_right q₀.1 (1 - q₀.1)]
    obtain ⟨C, hC⟩ := H (TargetSubgraph.pairLegsOf f a) s c δ d0 0
    have hin : ∀ q : ℝ × ℝ × EuclideanSpace ℝ (Fin 2), δ ≤ q.1 → q.1 ≤ 1 - δ → T.InteriorConserving δ
        (TargetSubgraph.pairLegsOf f a) fun _ => ⟨q.1 * T.Pplus, q.2.1 * T.m ^ 2 / T.Pplus, T.m • q.2.2⟩ := fun q h1 h2 => by
      have hq : 0 < q.1 := d0.trans_le h1
      refine ⟨?_, ?_, fun j => ?_, ?_, ?_, ?_⟩
      · rw [pairLegs_sum f a (q.1 * T.Pplus) true, mul_div_cancel_right₀ _ hP.ne']; exact h1
      · rw [pairLegs_sum f a (q.1 * T.Pplus) true, mul_div_cancel_right₀ _ hP.ne']; exact h2
      · simp only
        rw [abs_of_pos (by positivity)]
        exact ⟨by gcongr, by gcongr⟩
      · exact (pairLegs_sum f a (q.1 * T.Pplus) true).trans (pairLegs_sum f a (q.1 * T.Pplus) false).symm
      · exact (pairLegs_sum f a (q.2.1 * T.m ^ 2 / T.Pplus) true).trans (pairLegs_sum f a (q.2.1 * T.m ^ 2 / T.Pplus) false).symm
      · exact (pairLegs_sum f a (T.m • q.2.2) true).trans (pairLegs_sum f a (T.m • q.2.2) false).symm
    set D : ℝ × ℝ × EuclideanSpace ℝ (Fin 2) → ℝ := fun q => T.collinearDist (legs := TargetSubgraph.pairLegsOf f a)
      (fun _ => ⟨q.1 * T.Pplus, q.2.1 * T.m ^ 2 / T.Pplus, T.m • q.2.2⟩)
      (fun _ => ⟨q₀.1 * T.Pplus, q₀.2.1 * T.m ^ 2 / T.Pplus, T.m • q₀.2.2⟩) with hD
    have hDc : Continuous D := by
      simp only [hD, TargetSubgraph.collinearDist]
      fun_prop
    have hD0 : D q₀ = 0 := by simp [hD, TargetSubgraph.collinearDist]
    have hlim : Tendsto (fun q => C * D q ^ β * (1 + 1)) (𝓝 q₀) (𝓝 0) := by
      have h1 : Continuous fun q => C * D q ^ β * (1 + 1) :=
        (continuous_const.mul (hDc.rpow_const fun _ => .inr b0.le)).mul continuous_const
      have h2 := h1.tendsto q₀
      rwa [hD0, Real.zero_rpow b0.ne', mul_zero, zero_mul] at h2
    rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun q => norm_nonneg _) ?_ hlim
    filter_upwards [(isOpen_Ioo.preimage continuous_fst).mem_nhds (show q₀ ∈ Prod.fst ⁻¹' Ioo δ (1 - δ) from ⟨d1, d2⟩)] with q hq
    have h := hC _ _ (hin q hq.1.le hq.2.le) (hin q₀ d1.le d2.le)
    have hw : ∀ ks : Fin (TargetSubgraph.pairLegsOf f a).length → LC, T.decayWeight 0 ks = 1 := fun ks => by
      simp [TargetSubgraph.decayWeight]
    rw [hw, hw] at h
    exact h
  classical
  have e : F = S.piecewise F fun _ => 0 := by
    funext q
    by_cases hq : q ∈ S
    · rw [piecewise_eq_of_mem _ _ _ hq]
    · rw [piecewise_eq_of_notMem _ _ _ hq, hz q hq]
  rw [e]
  exact hc.measurable_piecewise continuousOn_const hSo.measurableSet

/-- **[P5.G.a.28] H3 with `EdgeRegular` and `MinusExpandable` implies the density interface** [P5.G.a.d1], for every flavour, for
quarks and antiquarks, and for every spin and colour component. -/
theorem genDens_of_target (hT : T.CollinearScaling) (hE : T.EdgeRegular) (hM : T.MinusExpandable) :
    ∃ α M, GenDens (pairDens T f a s c) α M := by
  have hP := T.Pplus_pos
  have hm := T.m_pos
  obtain ⟨α, M, a0, a1, M0, hH⟩ := hE.holder
  have hedge : ∀ kp u v, 1 ≤ kp → pairDens T f a s c kp u v = 0 := fun kp u v hk => by
    by_contra hne
    obtain ⟨-, h2⟩ := hT.support _ _ _ _ hne
    rw [pairLegs_sum f a (kp * T.Pplus) true, mul_div_cancel_right₀ _ hP.ne'] at h2
    exact hne (hE.edge f a s c (kp * T.Pplus, T.m • v) (by simp [le_antisymm h2 hk]) _)
  have hhol : ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, ∀ kp u u' v, δ ≤ kp → kp < 1 →
      ‖pairDens T f a s c kp u v - pairDens T f a s c kp u' v‖ ≤ C * (1 - kp) ^ (-M) * |u - u'| ^ α := fun δ hδ => by
    obtain ⟨C, hC⟩ := hH f a s c δ hδ
    refine ⟨C, fun kp u u' v h1 h2 => ?_⟩
    have h := hC (kp * T.Pplus, T.m • v) (u * T.m ^ 2 / T.Pplus) (u' * T.m ^ 2 / T.Pplus) (by simp only; gcongr)
      (by simp only; nlinarith)
    have e1 : kp * T.Pplus / T.Pplus = kp := mul_div_cancel_right₀ _ hP.ne'
    have e2 : |u * T.m ^ 2 / T.Pplus - u' * T.m ^ 2 / T.Pplus| * T.Pplus / T.m ^ 2 = |u - u'| := by
      rw [show u * T.m ^ 2 / T.Pplus - u' * T.m ^ 2 / T.Pplus = (u - u') * (T.m ^ 2 / T.Pplus) by ring, abs_mul,
        abs_of_pos (by positivity : 0 < T.m ^ 2 / T.Pplus)]
      field_simp
    simp only [e1, e2] at h
    exact h
  have hdot : ∀ (kp u : ℝ) (v : EuclideanSpace ℝ (Fin 2)), LC.dot ⟨kp * T.Pplus, u * T.m ^ 2 / T.Pplus, T.m • v⟩
      ⟨kp * T.Pplus, u * T.m ^ 2 / T.Pplus, T.m • v⟩ = T.m ^ 2 * (2 * kp * u - ‖v‖ ^ 2) := fun kp u v => by
    simp only [LC.dot, real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs, abs_of_pos hm]
    field_simp; ring
  have hsp : ∀ kp u v, ‖v‖ ^ 2 < 2 * kp * u → pairDens T f a s c kp u v = 0 := fun kp u v h => by
    by_contra hne
    have h2 := hT.spacelike _ _ _ _ hne
    rw [pairLegs_sum f a (kp * T.Pplus) true, pairLegs_sum f a (u * T.m ^ 2 / T.Pplus) true, pairLegs_sum f a (T.m • v) true,
      hdot] at h2
    have : 0 < T.m ^ 2 * (2 * kp * u - ‖v‖ ^ 2) := mul_pos (by positivity) (by linarith)
    linarith
  have hlen : (TargetSubgraph.pairLegsOf f a).length = 2 := rfl
  have hw : ∀ (N kp u : ℝ) (v : EuclideanSpace ℝ (Fin 2)), T.decayWeight N (legs := TargetSubgraph.pairLegsOf f a)
      (fun _ => ⟨kp * T.Pplus, u * T.m ^ 2 / T.Pplus, T.m • v⟩) = ((1 + (|2 * kp * u - ‖v‖ ^ 2| + ‖v‖ ^ 2)) ^ (-N)) ^ 2 :=
    fun N kp u v => by
      unfold TargetSubgraph.decayWeight
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, hlen, hdot]
      congr 3
      rw [abs_mul, abs_of_pos (by positivity : 0 < T.m ^ 2)]
      simp only [norm_smul, Real.norm_eq_abs, abs_of_pos hm]
      field_simp
  have hpr : ∀ η kp : ℝ, 0 < kp → ∏ _j : Fin (TargetSubgraph.pairLegsOf f a).length, |kp * T.Pplus / T.Pplus| ^ (1 - η) =
      (kp ^ (1 - η)) ^ 2 := fun η kp hk => by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, hlen, mul_div_cancel_right₀ _ hP.ne', abs_of_pos hk]
  refine ⟨α, M, a0, a1, M0, measurable_pairDens T f a s c hT hE, hedge, fun kp u v hk h => ?_, hhol, ?_, ?_⟩
  · rcases le_or_gt 1 kp with h1 | h1
    · exact hedge kp u v h1
    obtain ⟨C, hC⟩ := hhol kp hk
    have hlim : Tendsto (fun t : ℝ => C * (1 - kp) ^ (-M) * |t| ^ α) (𝓝[>] 0) (𝓝 0) := by
      have h2 : Continuous fun t : ℝ => C * (1 - kp) ^ (-M) * |t| ^ α :=
        continuous_const.mul (continuous_abs.rpow_const fun _ => .inr a0.le)
      have h3 := h2.tendsto 0
      rw [abs_zero, Real.zero_rpow a0.ne', mul_zero] at h3
      exact h3.mono_left nhdsWithin_le_nhds
    refine norm_le_zero_iff.1 (ge_of_tendsto hlim ?_)
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    have h4 := hC kp u (u + t) v le_rfl h1
    rwa [hsp kp (u + t) v (by nlinarith [mul_pos hk ht]), sub_zero, sub_add_cancel_left, abs_neg] at h4
  · obtain ⟨η, N₀, e1, e2, e3, H⟩ := hT.decay
    obtain ⟨H1, C₀, H2⟩ := H (TargetSubgraph.pairLegsOf f a) s c
    refine ⟨η, N₀, e1, e2, e3, fun δ hδ N => ?_, C₀, fun kp u v hk => ?_⟩
    · obtain ⟨C, hC⟩ := H1 δ hδ N
      refine ⟨C, fun kp u v hk h1 => ?_⟩
      have h := hC (fun _ => ⟨kp * T.Pplus, u * T.m ^ 2 / T.Pplus, T.m • v⟩)
        (by rw [pairLegs_sum f a (kp * T.Pplus) true, mul_div_cancel_right₀ _ hP.ne']; exact h1)
      rw [hw, hpr η kp hk] at h
      exact h
    · have h := H2 (fun _ => ⟨kp * T.Pplus, u * T.m ^ 2 / T.Pplus, T.m • v⟩)
      rw [hw, hpr η kp hk] at h
      exact h
  · intro kp v h0 h1 u N
    obtain ⟨E, hEo⟩ := hM f a s c (kp * T.Pplus, T.m • v) (by simp only; positivity) (by simp only; nlinarith)
      (u * T.m ^ 2 / T.Pplus) N
    have hc : 0 < T.m ^ 2 / T.Pplus := by positivity
    have e : (fun h => pairDens T f a s c kp (u + h) v) = fun h => T.pairSlice f a (kp * T.Pplus, T.m • v) s c
        (u * T.m ^ 2 / T.Pplus + T.m ^ 2 / T.Pplus * h) := by
      funext h; unfold pairDens; congr 1; ring
    rw [e]
    exact ⟨E.scale hc, hEo⟩

/-- **[P5.G.a.29] For a target with H3 and the regularity conditions** the rest of the vertex real cut of each component of the pair
amplitude is dominated and holomorphic on one ball, whose radius does not depend on `x` or `q⁻`. -/
theorem realRest_holo_target (hT : T.CollinearScaling) (hE : T.EdgeRegular) (hM : T.MinusExpandable) :
    ∃ r : ℝ, 0 < r ∧ ∀ (x qm : ℝ) (n : ℝ × ℝ × ℝ × ℝ × ℝ → ℂ), 0 < x → 0 < qm → ContDiff ℝ (↑(⊤ : ℕ∞)) n →
      ∃ B, DominatedHolo polMu (fun ε v => polW x qm ε v * (polA (pairDens T f a s c) n x qm v.1 v.2.1 v.2.2.1 v.2.2.2 -
        polA (pairDens T f a s c) n x qm v.1 v.2.1 0 0)) B r := by
  obtain ⟨α, M, hG⟩ := genDens_of_target T f a s c hT hE hM
  exact ⟨genExp α M / 8, by have := (genExp_mem hG).1; positivity, fun x qm n hx hq hn => realRest_holo_gen hG hx hq hn⟩

end Target

end DISFact.NonVac
