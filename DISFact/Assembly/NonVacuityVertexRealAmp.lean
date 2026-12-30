import DISFact.Assembly.NonVacuityVertexRealKernel

/-!
# [P5.V.1.X7.7] The amplitude of the real cut near `s = 0`

`polA`: density times numerator over `S²`, as a function of `p = (k⁺, k_T)`, `y`, `σ = s/(2X)`, `θ`. It is bounded, vanishes for
`k⁻ ≥ 0`, and differs from its value at `σ = 0` by `O(√σ)`, uniformly in the other variables. So the jet pole at `s = 0` can be
subtracted. Input: the density of the witness is quadratic in `k⁻` at `k⁻ = 0`, and `|S²| ≥ 2x|k⁻|`.
-/

namespace DISFact.NonVac

open Complex Filter Set Topology MeasureTheory

/-- **[P5.V.1.X7.d18]** A density that vanishes quadratically at `k⁻ = 0`, with the matching Lipschitz bound. -/
def QuadDens (G : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → ℂ) (L : ℝ) : Prop :=
  ∀ kp u u' v, u ≤ 0 → u' ≤ 0 → ‖G kp u v - G kp u' v‖ ≤ L * ((|u| + |u'|) * |u - u'|)

/-- **[P5.V.1.X7.7a]** The density of the witness has this property. -/
theorem quadDens_edge (nf : ℕ) (f : Fin nf) : QuadDens (edgeDens nf f) 18 := by
  intro kp u u' v hu hu'
  obtain ⟨c, hc⟩ : ∃ c, c = (if 0 < kp ∧ kp ≤ 1 then 6 * (1 - kp) ^ 2 else 0) * Real.exp (-2 * ‖v‖ ^ 2) := ⟨_, rfl⟩
  have e0 : Real.exp (-2 * ‖v‖ ^ 2) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg ‖v‖])
  have c0 : 0 ≤ c ∧ c ≤ 6 := by
    rw [hc]
    split_ifs with h
    · have h1 : (1 - kp) ^ 2 ≤ 1 := by nlinarith [h.1, h.2]
      have h2 : 0 ≤ 6 * (1 - kp) ^ 2 := by positivity
      exact ⟨by positivity, by nlinarith [Real.exp_pos (-2 * ‖v‖ ^ 2)]⟩
    · simp
  have key : |edgeProf u - edgeProf u'| ≤ 3 * ((|u| + |u'|) * |u - u'|) := by
    have l1 := abs_spacelikeCutoff_sub_le u u'
    have l2 : |Real.exp (-2 * |u|) - Real.exp (-2 * |u'|)| ≤ 2 * |u - u'| := by
      have := abs_exp_neg_sub_le (a := 2 * |u|) (b := 2 * |u'|) (by positivity) (by positivity)
      rw [← mul_sub, abs_mul, abs_two] at this
      rw [neg_mul, neg_mul]
      exact this.trans (mul_le_mul_of_nonneg_left (abs_abs_sub_abs_le u u') zero_le_two)
    have h0 : ∀ u, 0 ≤ spacelikeCutoff u := fun u => by unfold spacelikeCutoff; exact le_min zero_le_one (le_max_left _ _)
    have h1 : ∀ u, spacelikeCutoff u ≤ 1 := fun u => min_le_left _ _
    have h2 : ∀ u ≤ 0, spacelikeCutoff u ≤ |u| := fun u hu => by
      unfold spacelikeCutoff
      exact (min_le_right _ _).trans (max_le (abs_nonneg _) (by rw [abs_of_nonpos hu]))
    have e1 : Real.exp (-2 * |u|) ≤ 1 := Real.exp_le_one_iff.2 (by linarith [abs_nonneg u])
    have e : edgeProf u - edgeProf u' = (spacelikeCutoff u - spacelikeCutoff u') * ((spacelikeCutoff u + spacelikeCutoff u') *
        Real.exp (-2 * |u|)) + spacelikeCutoff u' ^ 2 * (Real.exp (-2 * |u|) - Real.exp (-2 * |u'|)) := by unfold edgeProf; ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul (spacelikeCutoff u - spacelikeCutoff u'), abs_mul (spacelikeCutoff u' ^ 2)]
    have b1 : |(spacelikeCutoff u + spacelikeCutoff u') * Real.exp (-2 * |u|)| ≤ |u| + |u'| := by
      rw [abs_of_nonneg (mul_nonneg (add_nonneg (h0 u) (h0 u')) (Real.exp_pos _).le)]
      nlinarith [h0 u, h0 u', h2 u hu, h2 u' hu', Real.exp_pos (-2 * |u|)]
    have b2 : |spacelikeCutoff u' ^ 2| ≤ |u'| := by
      rw [abs_of_nonneg (by positivity)]
      nlinarith [h0 u', h1 u', h2 u' hu']
    have c1 := mul_le_mul l1 b1 (abs_nonneg _) (abs_nonneg _)
    have c2 := mul_le_mul b2 l2 (abs_nonneg _) (abs_nonneg _)
    nlinarith [mul_nonneg (abs_nonneg u) (abs_nonneg (u - u'))]
  rw [edgeDens_eq, edgeDens_eq, ← hc, ← ofReal_sub, norm_real, Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_nonneg c0.1]
  have h3 : 0 ≤ (|u| + |u'|) * |u - u'| := by positivity
  nlinarith [abs_nonneg (edgeProf u - edgeProf u')]

/-- **[P5.V.1.X7.d19]** The arguments of the kernel in the variables `p`, `y`, `σ`, `θ`: `s = 2Xσ`, `w = √s cos θ`. -/
noncomputable def polPt (x : ℝ) (p : LF.Momentum) (y σ θ : ℝ) : ℝ × ℝ × ℝ × ℝ × ℝ :=
  genPt x p y (2 * (p.1 - x) * σ) (Real.sqrt (2 * (p.1 - x) * σ) * Real.cos θ)

/-- **[P5.V.1.X7.d20]** The minus component `k⁻` of the target leg. -/
noncomputable def polU (x qm : ℝ) (p : LF.Momentum) (σ : ℝ) : ℝ := (2 * (p.1 - x) * σ + ‖p.2‖ ^ 2) / (2 * (p.1 - x)) - qm

/-- **[P5.V.1.X7.d21] The amplitude:** density times numerator over the spacelike virtuality. -/
noncomputable def polA (G : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → ℂ) (n : ℝ × ℝ × ℝ × ℝ × ℝ → ℂ) (x qm : ℝ) (p : LF.Momentum)
    (y σ θ : ℝ) : ℂ :=
  G p.1 (polU x qm p σ) p.2 * ((realS x qm (polPt x p y σ θ) : ℂ)⁻¹ * n (polPt x p y σ θ))

variable {G : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → ℂ} {M L L' x qm : ℝ} {n : ℝ × ℝ × ℝ × ℝ × ℝ → ℂ}

/-- **[P5.V.1.X7.7b]** `k⁻` grows linearly in `σ`. -/
theorem polU_eq {p : LF.Momentum} (hX : 0 < p.1 - x) (σ : ℝ) : polU x qm p σ = polU x qm p 0 + σ := by
  unfold polU; field_simp; ring

/-- **[P5.V.1.X7.7c]** The physical region in terms of `k⁻`. -/
theorem genSupp_iff {p : LF.Momentum} (hX : 0 < p.1 - x) (h1 : p.1 < 1) (σ : ℝ) :
    GenSupp x qm p (2 * (p.1 - x) * σ) ↔ polU x qm p σ < 0 := by
  unfold GenSupp polU
  rw [sub_neg, div_lt_iff₀ (by linarith)]
  constructor
  · rintro ⟨-, h⟩; linarith
  · intro h; exact ⟨h1, by linarith⟩

/-- **[P5.V.1.X7.7d]** On the physical region the arguments lie in the box and `|S²| ≥ 2x|k⁻| > 0`. -/
theorem polPt_mem (hx : 0 < x) (hq : 0 < qm) {p : LF.Momentum} (hX : 0 < p.1 - x) (h1 : p.1 < 1) {y σ : ℝ}
    (hy : y ∈ Ioo (0 : ℝ) 1) (hσ : 0 ≤ σ) (θ : ℝ) (hu : polU x qm p σ < 0) : polPt x p y σ θ ∈ genBox qm ∧
      2 * x * |polU x qm p σ| ≤ |realS x qm (polPt x p y σ θ)| ∧ realS x qm (polPt x p y σ θ) ≠ 0 := by
  have hs : 0 ≤ 2 * (p.1 - x) * σ := by positivity
  have hw : (Real.sqrt (2 * (p.1 - x) * σ) * Real.cos θ) ^ 2 ≤ 2 * (p.1 - x) * σ := by
    rw [mul_pow, Real.sq_sqrt hs]
    nlinarith [Real.cos_sq_le_one θ]
  have hm := genPt_mem hx hq hX hy hs hw ((genSupp_iff hX h1 σ).2 hu)
  obtain ⟨-, c2⟩ := lcm'_mem (m := ‖p.2‖) hX hy.1.le hy.2.le hw
  obtain ⟨s1, -, -⟩ := lkS_bound (u := polU x qm p σ) hx hq hm.1.1 (c2.trans_eq (by unfold polU; ring)) hu
  exact ⟨hm, s1, abs_pos.1 (lt_of_lt_of_le (mul_pos (by positivity) (abs_pos.2 hu.ne)) s1)⟩

/-- **[P5.V.1.X7.7e]** Outside the physical region the density vanishes. -/
theorem polG_zero (hG : StruckDens G M L) {p : LF.Momentum} {σ : ℝ} (h : ¬ (p.1 < 1 ∧ polU x qm p σ < 0)) :
    G p.1 (polU x qm p σ) p.2 = 0 := by
  by_cases h1 : p.1 < 1
  · exact hG.minus _ _ _ (not_lt.1 fun h2 => h ⟨h1, h2⟩)
  · exact hG.edge _ _ _ (not_lt.1 h1)

/-- **[P5.V.1.X7.7f] Density over `S²` times a bounded numerator is bounded**, also with the regulated propagator. -/
theorem polA_bound (hG : StruckDens G M L) (hL : 0 ≤ L) (hx : 0 < x) (hq : 0 < qm) (hn : Continuous n) :
    ∃ C, 0 ≤ C ∧ ∀ (p : LF.Momentum) (y σ θ η : ℝ), 0 < p.1 - x → y ∈ Ioo (0 : ℝ) 1 → 0 ≤ σ →
      ‖G p.1 (polU x qm p σ) p.2 * (((realS x qm (polPt x p y σ θ) : ℂ) + η * I)⁻¹ * n (polPt x p y σ θ))‖ ≤ C := by
  obtain ⟨C, hC, hb⟩ := genBox_bound hn qm
  refine ⟨L / (2 * x) * C, by positivity, fun p y σ θ η hX hy hσ => ?_⟩
  by_cases h : p.1 < 1 ∧ polU x qm p σ < 0
  swap
  · rw [polG_zero hG h, zero_mul, norm_zero]; positivity
  obtain ⟨m1, m2, m3⟩ := polPt_mem hx hq hX h.1 hy hσ θ h.2
  have hu := abs_pos.2 h.2.ne
  have hg : ‖G p.1 (polU x qm p σ) p.2‖ ≤ L * |polU x qm p σ| := by
    have := hG.lip p.1 (polU x qm p σ) 0 p.2
    rwa [hG.minus p.1 0 p.2 le_rfl, sub_zero, sub_zero] at this
  rw [norm_mul, norm_mul, ← mul_assoc]
  refine mul_le_mul ?_ (hb _ m1) (norm_nonneg _) (by positivity)
  calc _ ≤ (L * |polU x qm p σ|) * (2 * x * |polU x qm p σ|)⁻¹ :=
        mul_le_mul hg ((reg_inv_bound _ η m3).1.trans (inv_anti₀ (by positivity) m2)) (norm_nonneg _) (by positivity)
    _ = L / (2 * x) := by field_simp

/-- **[P5.V.1.X7.7g]** The arguments of the kernel move by `O(√σ)`. -/
theorem polPt_dist (hq : 0 < qm) {p : LF.Momentum} (hX : 0 < p.1 - x) (h1 : p.1 < 1) (hx : 0 < x) {y σ : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1)
    (hσ : 0 ≤ σ) (θ : ℝ) (hu : polU x qm p σ < 0) :
    ‖polPt x p y σ θ - polPt x p y 0 θ‖ ≤ 3 * Real.sqrt qm * Real.sqrt σ := by
  obtain ⟨X, hXd⟩ : ∃ X, X = p.1 - x := ⟨_, rfl⟩
  have hX0 : 0 < X := by rwa [hXd]
  have hX1 : X ≤ 1 := by rw [hXd]; linarith
  have hu' : 2 * X * σ + ‖p.2‖ ^ 2 < 2 * X * qm := by
    have := ((genSupp_iff hX h1 σ).2 hu).2; rw [← hXd] at this; linarith
  have hσq : σ ≤ qm := by
    by_contra h
    have : 2 * X * qm ≤ 2 * X * σ := mul_le_mul_of_nonneg_left (not_le.1 h).le (by positivity)
    nlinarith [sq_nonneg ‖p.2‖]
  set a := Real.sqrt qm with ha
  set b := Real.sqrt σ with hb
  have a0 : 0 ≤ a := Real.sqrt_nonneg _
  have b0 : 0 ≤ b := Real.sqrt_nonneg _
  have ha2 : a ^ 2 = qm := Real.sq_sqrt hq.le
  have hb2 : b ^ 2 = σ := Real.sq_sqrt hσ
  have hba : b ≤ a := Real.sqrt_le_sqrt hσq
  have hσab : σ ≤ a * b := by nlinarith
  have hs0 : Real.sqrt (2 * X * σ) = Real.sqrt (2 * X) * b := Real.sqrt_mul (by positivity) _
  set g := Real.sqrt (2 * X) with hg
  have g0 : 0 < g := Real.sqrt_pos.2 (by positivity)
  have hg2 : g ^ 2 = 2 * X := Real.sq_sqrt (by positivity)
  have hm : ‖p.2‖ ≤ g * a := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, hg2, ha2]
    nlinarith [mul_nonneg hX0.le hσ]
  have hy1 : Real.sqrt (y * (1 - y)) ≤ 1 := Real.sqrt_le_one.2 (by nlinarith [hy.1, hy.2])
  have d2 : |lcm' X ‖p.2‖ y (2 * X * σ) (g * b * Real.cos θ) - lcm' X ‖p.2‖ y 0 0| ≤ 3 * a * b := by
    have e : lcm' X ‖p.2‖ y (2 * X * σ) (g * b * Real.cos θ) - lcm' X ‖p.2‖ y 0 0 =
        y * σ - 2 * (Real.sqrt (y * (1 - y)) * (‖p.2‖ / g) * b * Real.cos θ) := by
      have : X = g ^ 2 / 2 := by rw [hg2]; ring
      unfold lcm'
      rw [this]; field_simp; ring
    have h2 : ‖p.2‖ / g ≤ a := by rw [div_le_iff₀ g0]; linarith
    have h3 : |Real.sqrt (y * (1 - y)) * (‖p.2‖ / g) * b * Real.cos θ| ≤ 1 * a * b * 1 := by
      rw [abs_mul, abs_of_nonneg (by positivity)]
      gcongr
      exact Real.abs_cos_le_one θ
    have h4 : |y * σ| ≤ a * b := by
      rw [abs_of_nonneg (mul_nonneg hy.1.le hσ)]
      nlinarith [hy.1, hy.2]
    rw [e]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul 2, abs_two]; linarith
  have d4 : (2 * X * σ + ‖p.2‖ ^ 2) / (2 * X) - (0 + ‖p.2‖ ^ 2) / (2 * X) = σ := by field_simp; ring
  have hab : 0 ≤ a * b := by positivity
  unfold polPt genPt
  rw [mul_zero, Real.sqrt_zero, zero_mul, ← hXd, hs0]
  simp only [Prod.mk_sub_mk, sub_self, d4, sub_zero, Prod.norm_mk, norm_zero, Real.norm_eq_abs]
  refine max_le (by positivity) (max_le d2 (max_le (by positivity) (max_le ?_ ?_)))
  · rw [abs_of_nonneg hσ]; linarith
  · rw [abs_of_nonneg (by positivity)]; nlinarith

/-- **[P5.V.1.X7.7h]** A smooth function is Lipschitz on the box. -/
theorem genBox_lip {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : ℝ × ℝ × ℝ × ℝ × ℝ → E}
    (hg : ContDiff ℝ (↑(⊤ : ℕ∞)) g) (qm : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ q ∈ genBox qm, ∀ q' ∈ genBox qm, ‖g q - g q'‖ ≤ C * ‖q - q'‖ := by
  have hc : IsCompact (genBox qm) := isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)))
  have hv : Convex ℝ (genBox qm) :=
    (convex_Icc _ _).prod ((convex_Icc _ _).prod ((convex_Icc _ _).prod ((convex_Icc _ _).prod (convex_Icc _ _))))
  obtain ⟨K, hK⟩ := (hg.contDiffOn (s := genBox qm)).exists_lipschitzOnWith (by simp) hv hc
  exact ⟨K, K.2, fun q hq q' hq' => by simpa [dist_eq_norm] using hK.dist_le_mul q hq q' hq'⟩

/-- **[P5.V.1.X7.7] The subtraction bound:** the amplitude differs from its value at `s = 0` by `O(√σ)`, and both vanish for
`σ ≥ q⁻`. The constant does not depend on `p`, `y`, `θ`. -/
theorem polA_sub (hG : StruckDens G M L) (hG' : QuadDens G L') (hL' : 0 ≤ L') (hx : 0 < x) (hq : 0 < qm)
    (hn : ContDiff ℝ (↑(⊤ : ℕ∞)) n) :
    ∃ C, 0 ≤ C ∧ ∀ (p : LF.Momentum) (y σ θ : ℝ), 0 < p.1 - x → y ∈ Ioo (0 : ℝ) 1 → 0 ≤ σ → σ ≤ qm →
      ‖polA G n x qm p y σ θ - polA G n x qm p y 0 θ‖ ≤ C * Real.sqrt σ := by
  obtain ⟨Cn, hCn, bn⟩ := genBox_bound hn.continuous qm
  obtain ⟨Cs, hCs, bs⟩ := genBox_bound (contDiff_realS (x := x) (qm := qm)).continuous qm
  obtain ⟨Ln, hLn, ln⟩ := genBox_lip hn qm
  obtain ⟨Ls, hLs, ls⟩ := genBox_lip (contDiff_realS (x := x) (qm := qm)) qm
  set a := Real.sqrt qm with ha
  set C₁ := 2 * L' * (Cn / (2 * x)) * a with hC₁
  set C₂ := L' / (4 * x ^ 2) * ((Ln * Cs + Cn * Ls) * (3 * a)) with hC₂
  have a0 : 0 ≤ a := Real.sqrt_nonneg _
  have c1 : 0 ≤ C₁ := by positivity
  have c2 : 0 ≤ C₂ := by positivity
  refine ⟨C₁ + C₂, by positivity, fun p y σ θ hX hy hσ hσq => ?_⟩
  obtain ⟨b, hb⟩ : ∃ b, b = Real.sqrt σ := ⟨_, rfl⟩
  have b0 : 0 ≤ b := by rw [hb]; exact Real.sqrt_nonneg _
  have hσab : σ ≤ a * b := by
    have h1 : b ^ 2 = σ := by rw [hb]; exact Real.sq_sqrt hσ
    have h2 : b ≤ a := by rw [hb]; exact Real.sqrt_le_sqrt hσq
    nlinarith
  rw [← hb]
  set u₀ := polU x qm p 0 with hu₀
  have hu : polU x qm p σ = u₀ + σ := polU_eq hX σ
  by_cases h0 : p.1 < 1 ∧ u₀ < 0
  swap
  · have h0' : ¬ (p.1 < 1 ∧ polU x qm p σ < 0) := fun h => h0 ⟨h.1, by linarith [h.2]⟩
    unfold polA
    rw [polG_zero hG h0, polG_zero hG h0', zero_mul, zero_mul, sub_zero, norm_zero]
    positivity
  obtain ⟨m1, m2, m3⟩ := polPt_mem hx hq hX h0.1 hy le_rfl θ h0.2
  rw [← hu₀] at m2
  set q₀ := polPt x p y 0 θ with hq₀
  have hu0 : 0 < |u₀| := abs_pos.2 h0.2.ne
  set S₀ := realS x qm q₀ with hS₀
  have hS0 : 0 < |S₀| := abs_pos.2 m3
  -- the value at `σ = 0` with one factor of the density
  have key : ∀ g : ℂ, ‖g‖ ≤ 2 * L' * (|u₀| * σ) → ‖g * ((S₀ : ℂ)⁻¹ * n q₀)‖ ≤ C₁ * b := fun g hg => by
    rw [norm_mul, norm_mul, norm_inv, norm_real, Real.norm_eq_abs]
    calc _ ≤ 2 * L' * (|u₀| * σ) * ((2 * x * |u₀|)⁻¹ * Cn) :=
          mul_le_mul hg (mul_le_mul (inv_anti₀ (by positivity) m2) (bn _ m1) (norm_nonneg _) (by positivity)) (by positivity)
            (by positivity)
      _ = 2 * L' * (Cn / (2 * x)) * σ := by field_simp
      _ ≤ 2 * L' * (Cn / (2 * x)) * (a * b) := mul_le_mul_of_nonneg_left hσab (by positivity)
      _ = C₁ * b := by rw [hC₁]; ring
  by_cases h : polU x qm p σ < 0
  swap
  · have h' : ¬ (p.1 < 1 ∧ polU x qm p σ < 0) := fun h2 => h h2.2
    have e : polA G n x qm p y σ θ = 0 := by unfold polA; rw [polG_zero hG h', zero_mul]
    have hσu : |u₀| ≤ σ := by rw [abs_of_neg h0.2]; linarith [not_lt.1 h]
    have hg : ‖G p.1 u₀ p.2‖ ≤ 2 * L' * (|u₀| * σ) := by
      have h3 := hG' p.1 u₀ 0 p.2 h0.2.le le_rfl
      rw [hG.minus p.1 0 p.2 le_rfl, sub_zero, sub_zero, abs_zero, add_zero] at h3
      refine h3.trans ?_
      have : |u₀| * |u₀| ≤ |u₀| * σ := mul_le_mul_of_nonneg_left hσu hu0.le
      nlinarith [mul_nonneg hL' (mul_nonneg hu0.le hσ), mul_le_mul_of_nonneg_left this hL']
    rw [e, zero_sub, norm_neg]
    refine (key _ hg).trans ?_
    nlinarith [mul_nonneg c2 b0]
  obtain ⟨n1, n2, n3⟩ := polPt_mem hx hq hX h0.1 hy hσ θ h
  have hd := polPt_dist hq hX h0.1 hx hy hσ θ h
  rw [← hb, ← ha, ← hq₀] at hd
  unfold polA
  rw [← hq₀, ← hu₀, ← hS₀]
  set u := polU x qm p σ with hud
  set q := polPt x p y σ θ with hqd
  set S := realS x qm q with hS
  have huu : |u| ≤ |u₀| := by rw [abs_of_neg h, abs_of_neg h0.2]; linarith
  have hup : 0 < |u| := abs_pos.2 h.ne
  have hSp : 0 < |S| := abs_pos.2 n3
  have hg1 : ‖G p.1 u p.2 - G p.1 u₀ p.2‖ ≤ 2 * L' * (|u₀| * σ) := by
    refine (hG' p.1 u u₀ p.2 h.le h0.2.le).trans ?_
    rw [show u - u₀ = σ by rw [hu]; ring, abs_of_nonneg hσ]
    have : (|u| + |u₀|) * σ ≤ 2 * |u₀| * σ := mul_le_mul_of_nonneg_right (by linarith) hσ
    nlinarith [mul_le_mul_of_nonneg_left this hL']
  have hg2 : ‖G p.1 u p.2‖ ≤ L' * (|u| * |u₀|) := by
    have h3 := hG' p.1 u 0 p.2 h.le le_rfl
    rw [hG.minus p.1 0 p.2 le_rfl, sub_zero, sub_zero, abs_zero, add_zero] at h3
    exact h3.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left huu hup.le) hL')
  have hSc : (S : ℂ) ≠ 0 := by exact_mod_cast n3
  have hS0c : (S₀ : ℂ) ≠ 0 := by exact_mod_cast m3
  have hdiff : ‖n q * S₀ - n q₀ * S‖ ≤ (Ln * Cs + Cn * Ls) * (3 * a) * b := by
    have e : n q * S₀ - n q₀ * S = (n q - n q₀) * S₀ - n q₀ * ((S - S₀ : ℝ) : ℂ) := by push_cast; ring
    rw [e]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_real, norm_real]
    have t1 := mul_le_mul ((ln q n1 q₀ m1).trans (mul_le_mul_of_nonneg_left hd hLn)) (bs _ m1) (norm_nonneg _) (by positivity)
    have t2 := mul_le_mul (bn _ m1) ((ls q n1 q₀ m1).trans (mul_le_mul_of_nonneg_left hd hLs)) (norm_nonneg _) hCn
    refine (add_le_add t1 t2).trans (le_of_eq (by ring))
  have e : G p.1 u p.2 * ((S : ℂ)⁻¹ * n q) - G p.1 u₀ p.2 * ((S₀ : ℂ)⁻¹ * n q₀) =
      (G p.1 u p.2 - G p.1 u₀ p.2) * ((S₀ : ℂ)⁻¹ * n q₀) + G p.1 u p.2 * ((S : ℂ)⁻¹ * (S₀ : ℂ)⁻¹ * (n q * S₀ - n q₀ * S)) := by
    field_simp; ring
  rw [e, add_mul]
  refine (norm_add_le _ _).trans (add_le_add (key _ hg1) ?_)
  rw [norm_mul, norm_mul, norm_mul, norm_inv, norm_inv, norm_real, norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
  calc _ ≤ L' * (|u| * |u₀|) * ((2 * x * |u|)⁻¹ * (2 * x * |u₀|)⁻¹ * ((Ln * Cs + Cn * Ls) * (3 * a) * b)) := by
        refine mul_le_mul hg2 (mul_le_mul (mul_le_mul (inv_anti₀ (by positivity) n2) (inv_anti₀ (by positivity) m2) (by positivity)
          (by positivity)) hdiff (norm_nonneg _) (by positivity)) (by positivity) (by positivity)
    _ = C₂ * b := by rw [hC₂]; field_simp; ring

end DISFact.NonVac
