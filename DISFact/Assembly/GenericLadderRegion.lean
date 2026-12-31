import DISFact.Assembly.GenericLadder

/-!
# [P5.G.b.4] Numerators for one Dirac component, and the gluon-in-PDF region

For a target `Φ = ρ τ̸/2` [P5.G.b.1.d3]: the numerators of the exact cut on shell, the weights of the PDF ladder, and the
transverse integral of the PDF ladder for the components without tree density (`τ⁺ = 0`), at `d = 4`.
-/

namespace DISFact.NonVac

open Complex Filter Set Topology MeasureTheory _root_.DISFact.GE _root_.DISFact.PartonicEval
  _root_.DISFact.CtGraphs _root_.DISFact.OrderTwo _root_.DISFact.HardKernelReal _root_.DISFact.RegionReal

variable {nf : ℕ} {f : Fin nf}

/-! ### The exact cut -/

/-- **[P5.G.b.1.d6]** The numerator of the metric photon mode for `Φ = τ̸/2`. For `τ = (1,0,0)` it is [P5.V.1.L2.d2]. -/
noncomputable def ladN1v (X D : ℝ) (r k τ : LC) : ℝ := 2 * D * LC.dot r τ - X * LC.dot k τ

/-- **[P5.G.b.1.d7]** The numerator of the momentum photon mode for `Φ = τ̸/2`. For `τ = (1,0,0)` it is [P5.V.1.L2.d3]. -/
noncomputable def ladN2v (X D : ℝ) (P r k τ : LC) : ℝ :=
  2 * (2 * LC.dot P k * LC.dot P r - LC.dot P P * D) * LC.dot r τ - X * (2 * LC.dot P k * LC.dot P τ - LC.dot P P * LC.dot k τ)

/-- **[P5.G.b.1.e1]** The vector components of the hard line along `τ`. -/
theorem ladV_dot (X D : ℝ) (P r k τ : LC) (c : ℂ) :
    dirDot (c • ((1 / 2 : ℂ) • DiracModel4.γ (cvec τ))) (ladV1 X D r k) = c * (ladN1v X D r k τ : ℂ) ∧
      dirDot (c • ((1 / 2 : ℂ) • DiracModel4.γ (cvec τ))) (ladV2 X D P r k) = c * (ladN2v X D P r k τ : ℂ) := by
  constructor
  · rw [dirDot_vector]
    simp only [ladV1, ladN1v, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, g_cvec, smul_eq_mul]
    push_cast; ring
  · rw [dirDot_vector]
    simp only [ladV2, ladN2v, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, g_cvec, smul_eq_mul]
    push_cast; ring

/-- **[P5.G.b.1.e] The pre-integrand of the exact ladder cut for a target `Φ = ρ τ̸/2`**, any vector `τ(k)`. This is
[P5.V.1.L2.b] with the numerators [P5.G.b.1.d6] and [P5.G.b.1.d7]. -/
theorem ladder_pre_vector {R : MomentumRouting (ladderG f)} {k j : Fin (ladderG f).g.loops}
    (h : LoopRoute R (2 : Fin 12) (8 : Fin 12) k j) (K : Kin nf) (hpdf : K.pdf = none) {rh : LC → ℂ} {τ : LC → LC}
    (hT : VectorTarget K.T f rh τ) (l : List (UVSub (ladderG f))) (L : FullLoop (ladderG f)) (ρ η : ℝ) {ε : ℂ} (hε : ε ≠ 0)
    {r c : LC} {X D : ℝ} (hr : lineMomentum R K.q (6 : Fin 12) L = r) (hc : lineMomentum R K.q (2 : Fin 12) L = c)
    (hX : X = LC.dot r r - ρ ^ 2) (hD : D = LC.dot r c - ρ ^ 2) {m : LC}
    (hm : m = ⟨R.loopCoeff (0 : Fin 12) k * (L k).plus, R.loopCoeff (0 : Fin 12) k * (L k).minus,
      (R.loopCoeff (0 : Fin 12) k : ℝ) • (L k).perp⟩) :
    preIntegrandD (exactT K R l) ⟨Pi.single j 1, L, -ρ ^ 2, true⟩ η (4 - 2 * ε) =
      struckC (K.charge f) ε / ((X ^ 2 + η ^ 2 : ℝ) : ℂ) *
        ((photonSplit (4 - 2 * ε) K.projectorP K.q K.Q K.i).1 * (1 - ε) * (ladN1v X D r c (τ m) : ℂ) +
          (photonSplit (4 - 2 * ε) K.projectorP K.q K.Q K.i).2 / 2 * (ladN2v X D K.projectorP r c (τ m) : ℂ)) * rh m := by
  rw [ladder_pre_gen h K hpdf l L ρ η hε hr hc hX hD hm, hT m, (ladV_dot X D K.projectorP r c (τ m) (rh m)).1,
    (ladV_dot X D K.projectorP r c (τ m) (rh m)).2]
  ring

/-- **[P5.G.b.1.e2] The metric numerator on shell**, `c² = 0`, `r = c - q`: `-q² (r·τ) - r² (q·τ)`. -/
theorem ladN1v_onShell (c q τ : LC) (hc : LC.dot c c = 0) :
    ladN1v (LC.dot ⟨c.plus - q.plus, c.minus - q.minus, c.perp - q.perp⟩ ⟨c.plus - q.plus, c.minus - q.minus, c.perp - q.perp⟩)
        (LC.dot ⟨c.plus - q.plus, c.minus - q.minus, c.perp - q.perp⟩ c)
        ⟨c.plus - q.plus, c.minus - q.minus, c.perp - q.perp⟩ c τ =
      -LC.dot q q * LC.dot ⟨c.plus - q.plus, c.minus - q.minus, c.perp - q.perp⟩ τ -
        LC.dot ⟨c.plus - q.plus, c.minus - q.minus, c.perp - q.perp⟩ ⟨c.plus - q.plus, c.minus - q.minus, c.perp - q.perp⟩ *
          LC.dot q τ := by
  unfold ladN1v
  simp only [LC.dot, inner_sub_left, inner_sub_right, real_inner_comm q.perp c.perp] at hc ⊢
  linear_combination ((c.plus - q.plus) * τ.minus + (c.minus - q.minus) * τ.plus -
    (inner ℝ c.perp τ.perp - inner ℝ q.perp τ.perp)) * hc

/-- **[P5.G.b.1.e3]** The transverse component, `q = (-x, q⁻, 0)`: the numerator is `-Q² c_T·e` with `Q² = 2xq⁻`. -/
theorem ladN1v_perp (x qm : ℝ) (c : LC) (e : EuclideanSpace ℝ (Fin 2)) (hc : LC.dot c c = 0) :
    ladN1v (LC.dot ⟨c.plus + x, c.minus - qm, c.perp⟩ ⟨c.plus + x, c.minus - qm, c.perp⟩)
      (LC.dot ⟨c.plus + x, c.minus - qm, c.perp⟩ c) ⟨c.plus + x, c.minus - qm, c.perp⟩ c ⟨0, 0, e⟩ =
        -(2 * x * qm * inner ℝ c.perp e) := by
  have h := ladN1v_onShell c ⟨-x, qm, 0⟩ ⟨0, 0, e⟩ hc
  simp only [sub_neg_eq_add, sub_zero] at h
  rw [h]
  simp only [LC.dot, inner_zero_left, inner_zero_right]
  ring

/-- **[P5.G.b.1.e4]** The `γ⁺` component: `Q² r⁺ + x r²`, with `r⁺ = c⁺ + x`. -/
theorem ladN1v_plus (x qm : ℝ) (c : LC) (hc : LC.dot c c = 0) :
    ladN1v (LC.dot ⟨c.plus + x, c.minus - qm, c.perp⟩ ⟨c.plus + x, c.minus - qm, c.perp⟩)
      (LC.dot ⟨c.plus + x, c.minus - qm, c.perp⟩ c) ⟨c.plus + x, c.minus - qm, c.perp⟩ c ⟨0, 1, 0⟩ =
        2 * x * qm * (c.plus + x) + x * LC.dot ⟨c.plus + x, c.minus - qm, c.perp⟩ ⟨c.plus + x, c.minus - qm, c.perp⟩ := by
  have h := ladN1v_onShell c ⟨-x, qm, 0⟩ ⟨0, 1, 0⟩ hc
  simp only [sub_neg_eq_add, sub_zero] at h
  rw [h]
  simp only [LC.dot, inner_zero_left, inner_zero_right]
  ring

/-- **[P5.G.b.1.e5]** The transverse component of the momentum photon mode, `P` without transverse part:
`-(4 P·c P·r - Q² P²) c_T·e`. -/
theorem ladN2v_perp (x qm Pp Pm : ℝ) (c : LC) (e : EuclideanSpace ℝ (Fin 2)) (hc : LC.dot c c = 0) :
    ladN2v (LC.dot ⟨c.plus + x, c.minus - qm, c.perp⟩ ⟨c.plus + x, c.minus - qm, c.perp⟩)
      (LC.dot ⟨c.plus + x, c.minus - qm, c.perp⟩ c) ⟨Pp, Pm, 0⟩ ⟨c.plus + x, c.minus - qm, c.perp⟩ c ⟨0, 0, e⟩ =
        -((4 * (Pp * c.minus + Pm * c.plus) * (Pp * (c.minus - qm) + Pm * (c.plus + x)) - 2 * x * qm * (2 * Pp * Pm)) *
          inner ℝ c.perp e) := by
  unfold ladN2v
  simp only [LC.dot, inner_zero_left, inner_zero_right] at hc ⊢
  linear_combination (2 * Pp * Pm * inner ℝ c.perp e) * hc

/-! ### The PDF ladder -/

/-- **[P5.G.b.4.a1]** The weight of the PDF ladder for a vector matrix and every target amplitude. -/
theorem ladWt_vector (T : TargetSubgraph nf) (f : Fin nf) (u : Term (pdfLit f false)) (κ c : ℂ) (v : Fin 4 → ℂ) (p : ℝ)
    (y : LF.Momentum) : ladWt T u κ (c • DiracModel4.γ v) p y = 8 / 3 * κ * c * dirDot (pairMat T f ⟨p, y.1, y.2⟩) v := by
  rw [NonVacuityPdf.ladWt_sum]
  unfold dirDot
  simp only [pairMat, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
    Finset.mul_sum, Finset.sum_div]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun i _ => by ring

/-- **[P5.G.b.4.a] The weights of the PDF ladder for `Φ = ρ τ̸/2`**: constant term `2X² τ⁻`, quadratic term `τ⁺`, linear terms
`-2X τ_T`. -/
theorem ladWt_vectorTarget {T : TargetSubgraph nf} {rh : LC → ℂ} {τ : LC → LC} (hT : VectorTarget T f rh τ)
    (u : Term (pdfLit f false)) (κ : ℂ) (p : ℝ) (y : LF.Momentum) :
    (∀ X : ℝ, ladWt T u κ (ladM0 X) p y = 8 / 3 * κ * rh ⟨p, y.1, y.2⟩ * (2 * X ^ 2 * (τ ⟨p, y.1, y.2⟩).minus : ℝ)) ∧
      ladWt T u κ ladM2 p y = 8 / 3 * κ * rh ⟨p, y.1, y.2⟩ * ((τ ⟨p, y.1, y.2⟩).plus : ℂ) ∧
      ∀ (X : ℝ) (j : Fin 2), ladWt T u κ (ladM1 X j) p y =
        8 / 3 * κ * rh ⟨p, y.1, y.2⟩ * (-(2 * X * (τ ⟨p, y.1, y.2⟩).perp j) : ℝ) := by
  refine ⟨fun X => ?_, ?_, fun X j => ?_⟩
  · unfold ladM0
    rw [ladWt_vector, hT, dirDot_vector, g_cvec]
    simp only [LC.dot, inner_zero_left]
    push_cast; ring
  · have h := ladWt_vector T f u κ 1 (cvec ⟨0, 1, 0⟩) p y
    rw [one_smul] at h
    unfold ladM2
    rw [h, hT, dirDot_vector, g_cvec]
    simp only [LC.dot, inner_zero_left]
    push_cast; ring
  · unfold ladM1
    rw [ladWt_vector, hT, dirDot_vector, g_cvec]
    simp only [LC.dot, EuclideanSpace.inner_single_left]
    simp
    ring

/-- **[P5.G.b.4.h1]** `∫ d²w / (w² + M)² = π/M`, with integrability. -/
theorem integral_bubble {M : ℝ} (hM : 0 < M) :
    Integrable (fun w : EuclideanSpace ℝ (Fin 2) => ((‖w‖ ^ 2 + M) ^ 2)⁻¹) ∧
      ∫ w : EuclideanSpace ℝ (Fin 2), ((‖w‖ ^ 2 + M) ^ 2)⁻¹ = Real.pi / M := by
  have hd : ∀ x ∈ Ici (0 : ℝ), HasDerivAt (fun y : ℝ => -(2 * (y ^ 2 + M))⁻¹) (x * ((x ^ 2 + M) ^ 2)⁻¹) x := by
    intro x _
    have h0 : 2 * (x ^ 2 + M) ≠ 0 := by positivity
    have h := (((hasDerivAt_pow 2 x).add_const M).const_mul 2).inv h0
    refine h.neg.congr_deriv ?_
    push_cast
    field_simp
  have ht : Tendsto (fun y : ℝ => -(2 * (y ^ 2 + M))⁻¹) atTop (𝓝 0) := by
    rw [← neg_zero]
    refine (tendsto_inv_atTop_zero.comp ?_).neg
    exact (tendsto_atTop_add_const_right _ _ (tendsto_pow_atTop two_ne_zero)).const_mul_atTop two_pos
  have hpos : ∀ x ∈ Ioi (0 : ℝ), 0 ≤ x * ((x ^ 2 + M) ^ 2)⁻¹ := fun x hx => by
    have : 0 < x := hx
    positivity
  have hv := integral_Ioi_of_hasDerivAt_of_nonneg' hd hpos ht
  have hi := integrableOn_Ioi_deriv_of_nonneg' hd hpos ht
  constructor
  · refine (integrable_fun_norm_addHaar volume (f := fun r : ℝ => ((r ^ 2 + M) ^ 2)⁻¹)).2 ?_
    simpa using hi
  · have h := integral_fun_norm_addHaar (volume : Measure (EuclideanSpace ℝ (Fin 2))) fun r : ℝ => ((r ^ 2 + M) ^ 2)⁻¹
    refine h.trans ?_
    simp only [finrank_euclideanSpace_fin, Nat.add_one_sub_one, pow_one, smul_eq_mul, hv, Measure.real,
      EuclideanSpace.volume_ball_fin_two]
    simp
    field_simp
    exact ENNReal.toReal_ofReal Real.pi_pos.le

/-- **[P5.G.b.4.b] The gluon-in-PDF region without the quadratic weight**, `d = 4`, `i0 = 0`: with `z = X/p` and
`|k²| = k_T² - 2pm` the transverse integral of the PDF ladder is `(π/(p-X)) (1-z)² (B₀ + z k_T·B₁) π/(z(1-z)|k²|)`. For
`Φ` along `γ⁺` or transverse there is no divergence, so this is the whole region term. -/
theorem integral_ladKer_finite {X p m : ℝ} (hX : 0 < X) (hp : X < p) (kT : EuclideanSpace ℝ (Fin 2))
    (hE : 0 < ‖kT‖ ^ 2 - 2 * p * m) (B₀ : ℝ → LF.Momentum → ℂ) (B₁ : Fin 2 → ℝ → LF.Momentum → ℂ) :
    ∫ v : EuclideanSpace ℝ (Fin 2), ladKer X 0 B₀ (fun _ _ => 0) B₁ p m kT v 0 =
      ((Real.pi / (p - X) * (1 - X / p) ^ 2 : ℝ) : ℂ) * (B₀ p (m, kT) + ∑ j, ((X / p * kT j : ℝ) : ℂ) * B₁ j p (m, kT)) *
        ((Real.pi / (X / p * (1 - X / p) * (‖kT‖ ^ 2 - 2 * p * m)) : ℝ) : ℂ) := by
  have hp0 : 0 < p := hX.trans hp
  have hz : 0 < X / p := div_pos hX hp0
  have hz1 : 0 < 1 - X / p := by rw [sub_pos, div_lt_one hp0]; exact hp
  obtain ⟨M, hMd⟩ : ∃ M, M = X / p * (1 - X / p) * (‖kT‖ ^ 2 - 2 * p * m) := ⟨_, rfl⟩
  have hM : 0 < M := by rw [hMd]; positivity
  have hcut : LF.cutFactor (p - X) = Real.pi / (p - X) := ite_eq_left (sub_pos.2 hp)
  obtain ⟨i0, h0⟩ := integral_bubble hM
  -- the terms linear in `w`
  have hodd : ∀ j : Fin 2, Integrable (fun w : EuclideanSpace ℝ (Fin 2) => w j * ((‖w‖ ^ 2 + M) ^ 2)⁻¹) ∧
      ∫ w : EuclideanSpace ℝ (Fin 2), w j * ((‖w‖ ^ 2 + M) ^ 2)⁻¹ = 0 := by
    intro j
    constructor
    · have hr : (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ) < 3 := by simp; norm_num
      have h := (integrable_rpow_neg_one_add_norm_sq (μ := (volume : Measure (EuclideanSpace ℝ (Fin 2)))) hr).const_mul
        ((min 1 M) ^ 2)⁻¹
      refine h.mono' (by fun_prop) (Eventually.of_forall fun w => ?_)
      have m0 : 0 < min 1 M := lt_min one_pos hM
      have a1 : min 1 M * (1 + ‖w‖ ^ 2) ≤ ‖w‖ ^ 2 + M := by
        have := min_le_right 1 M
        have := mul_le_mul_of_nonneg_right (min_le_left 1 M) (sq_nonneg ‖w‖)
        linarith
      have a2 : |w j| ≤ (1 + ‖w‖ ^ 2) ^ (1 / 2 : ℝ) := by
        rw [← Real.sqrt_eq_rpow]
        refine (PiLp.norm_apply_le w j).trans (Real.le_sqrt_of_sq_le (by linarith))
      have b0 : 0 < 1 + ‖w‖ ^ 2 := by positivity
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < ((‖w‖ ^ 2 + M) ^ 2)⁻¹)]
      calc |w j| * ((‖w‖ ^ 2 + M) ^ 2)⁻¹ ≤ (1 + ‖w‖ ^ 2) ^ (1 / 2 : ℝ) * ((min 1 M * (1 + ‖w‖ ^ 2)) ^ 2)⁻¹ := by gcongr
        _ = ((min 1 M) ^ 2)⁻¹ * ((1 + ‖w‖ ^ 2) ^ (1 / 2 : ℝ) * (1 + ‖w‖ ^ 2) ^ (-2 : ℝ)) := by
            rw [mul_pow, mul_inv, Real.rpow_neg b0.le, Real.rpow_two]; ring
        _ = _ := by rw [← Real.rpow_add b0]; norm_num
    · have h := integral_neg_eq_self (fun w : EuclideanSpace ℝ (Fin 2) => w j * ((‖w‖ ^ 2 + M) ^ 2)⁻¹) volume
      simp only [norm_neg, PiLp.neg_apply, neg_mul, integral_neg] at h
      linarith
  set b := B₀ p (m, kT) + ∑ j, ((X / p * kT j : ℝ) : ℂ) * B₁ j p (m, kT) with hb
  have hker : ∀ w : EuclideanSpace ℝ (Fin 2), ladKer X 0 B₀ (fun _ _ => 0) B₁ p m kT (w + (X / p) • kT) 0 =
      ((Real.pi / (p - X) * (1 - X / p) ^ 2 : ℝ) : ℂ) * (b * ((((‖w‖ ^ 2 + M) ^ 2)⁻¹ : ℝ) : ℂ) +
        ∑ j, B₁ j p (m, kT) * ((w j * ((‖w‖ ^ 2 + M) ^ 2)⁻¹ : ℝ) : ℂ)) := by
    intro w
    have hS := ladVirt_eq hX hp m kT (w + (X / p) • kT) 0
    rw [add_sub_cancel_right] at hS
    have hS' : ladVirt X p m kT (w + (X / p) • kT) 0 = -(‖w‖ ^ 2 + M) / (1 - X / p) := by
      rw [eq_div_iff hz1.ne', hS, hMd]; field_simp; ring
    have hN : ‖w‖ ^ 2 + M ≠ 0 := by positivity
    have hNc : ((‖w‖ ^ 2 + M : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hN
    have hzc : ((1 - X / p : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hz1.ne'
    unfold ladKer
    rw [hcut, hS', hb]
    simp only [ofReal_zero, mul_zero, add_zero, sub_zero, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Fin.sum_univ_two]
    generalize ‖w‖ ^ 2 + M = N at *
    generalize 1 - X / p = y at *
    push_cast
    field_simp
    ring
  rw [← integral_add_right_eq_self _ ((X / p) • kT)]
  simp only [hker]
  have j0 : Integrable (fun w : EuclideanSpace ℝ (Fin 2) => b * ((((‖w‖ ^ 2 + M) ^ 2)⁻¹ : ℝ) : ℂ)) := i0.ofReal.const_mul b
  have j1 : ∀ j ∈ (Finset.univ : Finset (Fin 2)), Integrable (fun w : EuclideanSpace ℝ (Fin 2) =>
      B₁ j p (m, kT) * ((w j * ((‖w‖ ^ 2 + M) ^ 2)⁻¹ : ℝ) : ℂ)) := fun j _ => (hodd j).1.ofReal.const_mul _
  rw [integral_const_mul, integral_add j0 (integrable_finsetSum _ j1), integral_finsetSum _ j1]
  simp only [integral_const_mul, integral_complex_ofReal, h0, (hodd _).2, ofReal_zero, mul_zero, Finset.sum_const_zero, add_zero]
  rw [← hMd]
  ring

/-- **[P5.G.b.4] The gluon-in-PDF region for a target without tree density** (`τ⁺ = 0`): `Φ = ρ τ̸/2` with `τ` along `γ⁺` and
transverse. Up to the factor `π² (8/3) κ ρ` the PDF ladder at `d = 4` is `2X τ⁻/|k²| - 2X k_T·τ_T/(p|k²|)`. These are the terms
that [P5.G.b.3.c] and [P5.G.b.3.b] subtract. -/
theorem integral_ladK_vector {T : TargetSubgraph nf} {rh : LC → ℂ} {τ : LC → LC} (hT : VectorTarget T f rh τ)
    (u : Term (pdfLit f false)) (κ : ℂ) {X p m : ℝ} (hX : 0 < X) (hp : X < p) (kT : EuclideanSpace ℝ (Fin 2))
    (hE : 0 < ‖kT‖ ^ 2 - 2 * p * m) (h0 : (τ ⟨p, m, kT⟩).plus = 0) :
    ∫ v : EuclideanSpace ℝ (Fin 2), ladK T u κ X 0 p m kT v 0 = (Real.pi ^ 2 * (8 / 3) * κ * rh ⟨p, m, kT⟩ : ℂ) *
      ((2 * X * (τ ⟨p, m, kT⟩).minus / (‖kT‖ ^ 2 - 2 * p * m) -
        2 * X * inner ℝ kT (τ ⟨p, m, kT⟩).perp / (p * (‖kT‖ ^ 2 - 2 * p * m)) : ℝ) : ℂ) := by
  obtain ⟨w0, w2, w1⟩ := ladWt_vectorTarget hT u κ p (m, kT)
  have e : ∀ v, ladK T u κ X 0 p m kT v 0 = ladKer X 0 (ladWt T u κ (ladM0 X)) (fun _ _ => 0) (fun j => ladWt T u κ (ladM1 X j))
      p m kT v 0 := fun v => by
    unfold ladK ladKer
    rw [w2]
    simp only [h0, ofReal_zero, mul_zero]
  simp only [e]
  rw [integral_ladKer_finite hX hp kT hE, w0 X]
  simp only [w1 X, Fin.sum_univ_two]
  have hp0 : 0 < p := hX.trans hp
  have hin : inner ℝ kT (τ ⟨p, m, kT⟩).perp = kT 0 * (τ ⟨p, m, kT⟩).perp 0 + kT 1 * (τ ⟨p, m, kT⟩).perp 1 := by
    simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]
  have hc1 : ((p - X : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (sub_pos.2 hp).ne'
  have hc2 : ((‖kT‖ ^ 2 - 2 * p * m : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hE.ne'
  have hc3 : (p : ℂ) ≠ 0 := by exact_mod_cast hp0.ne'
  have hc4 : (X : ℂ) ≠ 0 := by exact_mod_cast hX.ne'
  have hz : (1 - X / p : ℝ) = (p - X) / p := by field_simp
  rw [hin, hz]
  generalize ‖kT‖ ^ 2 - 2 * p * m = E at *
  generalize p - X = y at *
  push_cast
  field_simp
  ring

end DISFact.NonVac
