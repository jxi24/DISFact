import DISFact.Assembly.GenericVertexRealQReg
import DISFact.Assembly.NonVacuityVertexBoundRealAmp

/-!
# [P5.G.r.9] Growth of the exact real vertex cut for a general density

`EpsSmall` also needs a power bound in `Q` for `|ε| ≤ r`, on both sides of `Re ε = 0`. The bounds of [P5.G.a] have constants that depend on `q⁻` in an
unspecified way. Here the same estimates are done with explicit constants ([P5.G.r.9.2] to [P5.G.r.9.6]), which are polynomial in `q⁻` ([P5.G.r.9.8]).
-/

namespace DISFact.NonVac

open Complex Filter Set Topology MeasureTheory

variable {G : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → ℂ} {α M x qm : ℝ} {n : ℝ × ℝ × ℝ × ℝ × ℝ → ℂ}

/-- **[P5.G.r.9.1]** The numerators and the virtuality are polynomially bounded on the box of size `L`, with `q⁻ = x₀ L`. -/
theorem polB_scaled (Pp Pm x₀ : ℝ) : (PolB fun x q => realS x (x₀ * q)) ∧ ∀ i, PolB fun x q => realN Pp Pm x (x₀ * q) i := by
  obtain ⟨c, x, q', a, b, X, K, s⟩ := polB_basic
  have q := (c x₀).mul q'
  have two : ∀ {f}, PolB f → PolB fun x q a => f x q a / 2 := fun {f} hf => by
    have e : (fun x q a => f x q a * 2⁻¹) = fun x q a => f x q a / 2 := by funext x q a; ring
    exact e ▸ hf.mul (c 2⁻¹)
  have D : PolB fun x q a => lkD x (x₀ * q) a.1 a.2.1 := (x.mul b).sub (q.mul a)
  have KP := (X.mul (c Pm)).add (K.mul (c Pp))
  have ks := ((two s).sub (X.mul q)).add (x.mul K)
  have Ps := ((c Pp).mul (b.sub q)).add ((c Pm).mul (a.add x))
  have Pr := ((c Pp).mul b).add ((c Pm).mul a)
  refine ⟨(c (-2)).mul ((x.mul (q.sub b)).add (a.mul q)), fun i => ?_⟩
  fin_cases i
  · exact ((two s).mul (b.sub q)).add (D.mul K)
  · exact ks.mul b
  · exact (D.mul ((KP.mul (c Pm)).sub (two ((c (2 * Pp * Pm)).mul K)))).add ((K.mul Ps).mul Pr)
  · exact ((KP.mul Ps).mul b).add ((ks.mul (c Pm)).mul Pr)
  · exact ((KP.mul Pr).mul (b.sub q)).add (((two s).mul (c Pm)).mul Ps)
  · exact (c (2 * Pp * Pm)).mul ((ks.mul b).sub ((two s).mul (b.sub q)))

set_option maxHeartbeats 800000 in
/-- **[P5.G.r.9.2]** The bound [P5.G.a.14] with its constant. -/
theorem polA_bound_c (hG : GenDens G α M) (hx : 0 < x) (hq : 0 < qm) {K Cn : ℝ} (hK : 0 ≤ K)
    (bK : ∀ kp u u' v, x ≤ kp → kp < 1 →
    ‖G kp u v - G kp u' v‖ ≤ K * (1 - kp) ^ (-(1 / 4) : ℝ) * |u - u'| ^ genExp α M)
    (hCn : 0 ≤ Cn) (bn : ∀ z ∈ genBox (qm / x), ‖n z‖ ≤ Cn) (p : LF.Momentum) (y σ θ : ℝ) (hX : 0 < p.1 - x) (h1 : p.1 < 1) (hy : y ∈ Ioo (0 : ℝ) 1) (hσ : 0 ≤ σ) :
    ‖polA G n x qm p y σ θ‖ ≤ K * (1 / (2 * x)) ^ (genExp α M) * (x⁻¹ * Cn) * (2 * qm) ^ (genExp α M / 2) *
      ((1 - p.1) ^ (-(1 / 4) : ℝ) * genPow (genExp α M) (genV x qm p σ)) := by
  have b0 := (genExp_mem hG).1
  set b := genExp α M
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

set_option maxHeartbeats 1600000 in
/-- **[P5.G.r.9.3]** The subtraction bound [P5.G.a.15] with its constant. -/
theorem polA_sub_c (hG : GenDens G α M) (hx : 0 < x) (hq : 0 < qm) {K Cn Ln Ls e₀ C₁ C₂ : ℝ} (hK : 0 ≤ K)
    (bK : ∀ kp u u' v, x ≤ kp → kp < 1 →
    ‖G kp u v - G kp u' v‖ ≤ K * (1 - kp) ^ (-(1 / 4) : ℝ) * |u - u'| ^ genExp α M)
    (hCn : 0 ≤ Cn) (bn : ∀ z ∈ genBox (qm / x), ‖n z‖ ≤ Cn)
    (hLn : 0 ≤ Ln) (ln : ∀ z ∈ genBox (qm / x), ∀ z' ∈ genBox (qm / x), ‖n z - n z'‖ ≤ Ln * ‖z - z'‖)
    (hLs : 0 ≤ Ls) (ls : ∀ z ∈ genBox (qm / x), ∀ z' ∈ genBox (qm / x), ‖realS x qm z - realS x qm z'‖ ≤ Ls * ‖z - z'‖)
    (he₀ : e₀ = 3 * Real.sqrt (qm / x))
    (hC₁ : C₁ = K * (1 / (2 * x)) ^ (genExp α M / 2) * (x⁻¹ * Cn) * qm ^ (genExp α M / 4))
    (hC₂ : C₂ = K * (1 / (2 * x)) ^ (genExp α M) * (x⁻¹ * (Ln * e₀) * qm ^ (1 / 2 - genExp α M / 4) * (2 * qm) ^ (genExp α M / 2) +
      Cn * (2 * (Ls * e₀) ^ (genExp α M / 2) * x ^ (-1 - genExp α M / 2)))) :
    ∀ (p : LF.Momentum) (y σ θ : ℝ), 0 < p.1 - x → p.1 < 1 → y ∈ Ioo (0 : ℝ) 1 → 0 ≤ σ → σ ≤ qm →
      ‖polA G n x qm p y σ θ - polA G n x qm p y 0 θ‖ ≤ (C₁ + C₂) * (σ ^ (genExp α M / 4) * ((1 - p.1) ^ (-(1 / 4) : ℝ) *
        (genPow (genExp α M) (genV x qm p σ) + genPow (genExp α M) (genV x qm p 0)))) := by
  have hqx : 0 < qm / x := div_pos hq hx
  obtain ⟨b0, b1⟩ := genExp_mem hG
  set b := genExp α M
  have he0 : 0 ≤ e₀ := by rw [he₀]; positivity
  have c1 : 0 ≤ C₁ := by rw [hC₁]; positivity
  have c2 : 0 ≤ C₂ := by rw [hC₂]; positivity
  intro p y σ θ hX h1 hy hσ hσq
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

/-- **[P5.G.r.9.4]** The integral over the target leg [P5.G.a.18] with its constant. -/
theorem lintegral_genJ_c {b : ℝ} (hx : 0 < x) (hq : 0 < qm) (hb : 0 < b) : ∀ σ, 0 ≤ σ → σ ≤ qm →
    ∫⁻ p : LF.Momentum, ENNReal.ofReal (genJ x qm b σ p) ≤ ENNReal.ofReal (4 * (2 * Real.pi / (x * b) * (2 * qm) ^ (b / 2))) := by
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
  have hI4 : ∫ kp, h kp ≤ 4 * c := by
    rw [hh, integral_indicator measurableSet_Ioo]
    rcases le_or_gt 1 x with h1 | h1
    · rw [Ioo_eq_empty (not_lt.2 h1), setIntegral_empty]; positivity
    have i1 : IntervalIntegrable (fun kp : ℝ => (kp - x) ^ (-(1 / 4) : ℝ)) volume x 1 := by
      have := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1 - x) (r := -(1 / 4)) (by norm_num)).comp_sub_right x
      simpa using this
    have i2 : IntervalIntegrable (fun kp : ℝ => (1 - kp) ^ (-(1 / 2) : ℝ)) volume x 1 := by
      have := (intervalIntegral.intervalIntegrable_rpow' (a := 1 - x) (b := 0) (r := -(1 / 2)) (by norm_num)).comp_sub_left 1
      simpa using this
    have u0 : 0 ≤ 1 - x := by linarith
    have j1 : ∫ kp in x..1, (kp - x) ^ (-(1 / 4) : ℝ) ≤ 2 := by
      rw [intervalIntegral.integral_comp_sub_right (fun k : ℝ => k ^ (-(1 / 4) : ℝ)) x, integral_rpow (.inl (by norm_num)), sub_self,
        Real.zero_rpow (by norm_num), sub_zero, div_le_iff₀ (by norm_num)]
      have := Real.rpow_le_one u0 (by linarith) (by norm_num : (0 : ℝ) ≤ -(1 / 4) + 1)
      linarith
    have j2 : ∫ kp in x..1, (1 - kp) ^ (-(1 / 2) : ℝ) ≤ 2 := by
      rw [intervalIntegral.integral_comp_sub_left (fun k : ℝ => k ^ (-(1 / 2) : ℝ)) 1, integral_rpow (.inl (by norm_num)), sub_self,
        Real.zero_rpow (by norm_num), sub_zero, div_le_iff₀ (by norm_num)]
      have := Real.rpow_le_one u0 (by linarith) (by norm_num : (0 : ℝ) ≤ -(1 / 2) + 1)
      linarith
    rw [integral_const_mul, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le h1.le, intervalIntegral.integral_add i1 i2]
    nlinarith
  intro σ h1 h2
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal hI4)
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

/-- **[P5.G.r.9.5]** The pointwise bound of the rest [P5.G.a.23b] with its constant. -/
theorem realRest_le_c (hG : GenDens G α M) (hx : 0 < x) (hq : 0 < qm) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ (p : LF.Momentum) (y σ θ : ℝ), 0 < p.1 - x → p.1 < 1 → y ∈ Ioo (0 : ℝ) 1 → 0 ≤ σ → σ ≤ qm →
      ‖polA G n x qm p y σ θ - polA G n x qm p y 0 θ‖ ≤ C * (σ ^ (genExp α M / 4) * ((1 - p.1) ^ (-(1 / 4) : ℝ) *
        (genPow (genExp α M) (genV x qm p σ) + genPow (genExp α M) (genV x qm p 0))))) :
    ∀ v : LF.Momentum × (ℝ × (ℝ × ℝ)), v.2.1 ∈ Ioo (0 : ℝ) 1 → 0 < v.2.2.1 → v.2.2.2 ∈ Ioo (0 : ℝ) Real.pi →
      ∀ ε : ℂ, |ε.re| ≤ genExp α M / 8 → ‖polW x qm ε v * (polA G n x qm v.1 v.2.1 v.2.2.1 v.2.2.2 -
        polA G n x qm v.1 v.2.1 0 0)‖ ≤ C * genB x qm (genExp α M) v := by
  obtain ⟨b0, b1⟩ := genExp_mem hG
  have j0 := (genJ_reg x qm (genExp α M)).1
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

/-- **[P5.G.r.9.6]** The pointwise bound of the residue integral with its constant. -/
theorem realRes_le_c (hG : GenDens G α M) (hx : 0 < x) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ (p : LF.Momentum) (y σ θ : ℝ), 0 < p.1 - x → p.1 < 1 → y ∈ Ioo (0 : ℝ) 1 → 0 ≤ σ →
      ‖polA G n x qm p y σ θ‖ ≤ C * ((1 - p.1) ^ (-(1 / 4) : ℝ) * genPow (genExp α M) (genV x qm p σ))) (q : LF.Momentum × ℝ)
    (hy : q.2 ∈ Ioo (0 : ℝ) 1) {ε : ℂ} (hε' : |ε.re| ≤ 1 / 8) :
    ‖polX x ε q.1 * (((q.2 * (1 - q.2) : ℝ) : ℂ) ^ (-ε) * polA G n x qm q.1 q.2 0 0)‖ ≤ C * (genJ x qm (genExp α M) 0 q.1 * ladBy q.2) := by
  have j0 := (genJ_reg x qm (genExp α M)).1
  set b := genExp α M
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

set_option maxHeartbeats 1600000 in
/-- **[P5.G.r.9.7]** Both integrals in terms of the constants of the two pointwise bounds. -/
theorem real_int_c (hG : GenDens G α M) (hx : 0 < x) (hq : 1 ≤ qm) {C C' : ℝ} (hC : 0 ≤ C) (hC' : 0 ≤ C')
    (hb : ∀ (p : LF.Momentum) (y σ θ : ℝ), 0 < p.1 - x → p.1 < 1 → y ∈ Ioo (0 : ℝ) 1 → 0 ≤ σ →
      ‖polA G n x qm p y σ θ‖ ≤ C * ((1 - p.1) ^ (-(1 / 4) : ℝ) * genPow (genExp α M) (genV x qm p σ)))
    (hb' : ∀ (p : LF.Momentum) (y σ θ : ℝ), 0 < p.1 - x → p.1 < 1 → y ∈ Ioo (0 : ℝ) 1 → 0 ≤ σ → σ ≤ qm →
      ‖polA G n x qm p y σ θ - polA G n x qm p y 0 θ‖ ≤ C' * (σ ^ (genExp α M / 4) * ((1 - p.1) ^ (-(1 / 4) : ℝ) *
        (genPow (genExp α M) (genV x qm p σ) + genPow (genExp α M) (genV x qm p 0)))))
    {ε : ℂ} (hε : ‖ε‖ ≤ genExp α M / 8) {J Y T : ℝ} (hJ : J = 4 * (2 * Real.pi / (x * genExp α M) * (2 * qm) ^ (genExp α M / 2)))
    (hY : Y = ∫ y in Ioo (0 : ℝ) 1, ladBy y) (hT : T = ∫ θ in Ioo (0 : ℝ) Real.pi, ladBy (θ / Real.pi)) :
    ‖realRes G n x qm ε‖ ≤ C * (J * Y) ∧ ‖realRest G n x qm ε‖ ≤ C' * (2 * J * (Y * (2 * qm ^ 2 * (8 / genExp α M) * T))) := by
  have q0 : 0 < qm := by linarith
  have hpi := Real.pi_pos
  obtain ⟨b0, b1⟩ := genExp_mem hG
  have hr : |ε.re| ≤ genExp α M / 8 := (abs_re_le_norm ε).trans hε
  have hJ' := lintegral_genJ_c hx q0 b0
  rw [← hJ] at hJ'
  have hres := fun q hy => realRes_le_c hG hx hC hb q hy (ε := ε) (hr.trans (by linarith))
  have hrest := fun v h1 h2 h3 => realRest_le_c hG hx q0 hC' hb' v h1 h2 h3 ε hr
  have iB := integrable_genB hx q0 b0
  obtain ⟨j0, jm⟩ := genJ_reg x qm (genExp α M)
  obtain ⟨b, hbe⟩ : ∃ b, b = genExp α M := ⟨_, rfl⟩
  simp only [← hbe] at *
  have J0 : 0 ≤ J := by rw [hJ]; positivity
  have Y0 : 0 ≤ Y := hY ▸ setIntegral_nonneg measurableSet_Ioo fun y hy => ladBy_nonneg hy
  have hθ : ∀ θ ∈ Ioo (0 : ℝ) Real.pi, θ / Real.pi ∈ Ioo (0 : ℝ) 1 := fun θ hθ => ⟨div_pos hθ.1 hpi, (div_lt_one hpi).2 hθ.2⟩
  have T0 : 0 ≤ T := hT ▸ setIntegral_nonneg measurableSet_Ioo fun θ h => ladBy_nonneg (hθ θ h)
  have mJ : ∀ σ, Measurable (genJ x qm b σ) := fun σ => jm.comp (f := fun p : LF.Momentum => (p, σ)) (by fun_prop)
  have iJ : ∀ σ, 0 ≤ σ → σ ≤ qm → Integrable (genJ x qm b σ) ∧ ∫ p, genJ x qm b σ p ≤ J := fun σ h1 h2 => by
    have h := hJ' σ h1 h2
    refine ⟨⟨(mJ σ).aestronglyMeasurable, ?_⟩, ?_⟩
    · rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall (j0 σ))]; exact h.trans_lt ENNReal.ofReal_lt_top
    · rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall (j0 σ)) (mJ σ).aestronglyMeasurable]
      exact ENNReal.toReal_le_of_le_ofReal J0 h
  constructor
  · have hae : ∀ᵐ z : LF.Momentum × ℝ ∂((volume : Measure LF.Momentum).prod (volume.restrict (Ioo (0 : ℝ) 1))), z.2 ∈ Ioo (0 : ℝ) 1 :=
      Measure.quasiMeasurePreserving_snd.ae (p := fun y : ℝ => y ∈ Ioo (0 : ℝ) 1) (ae_restrict_mem measurableSet_Ioo)
    obtain ⟨k1, k2⟩ := iJ 0 le_rfl q0.le
    unfold realRes
    refine (norm_integral_le_of_norm_le ((k1.mul_prod integrable_ladBy).const_mul C) (hae.mono fun z hz => hres z hz)).trans ?_
    rw [integral_const_mul, integral_prod_mul (genJ x qm b 0) (fun y : ℝ => ladBy y), ← hY]
    gcongr
  · -- the integral of the weight in `y`, `σ`, `θ`
    have iS : IntegrableOn (fun σ : ℝ => σ ^ (b / 8 - 1)) (Ioo 0 qm) := (intervalIntegral.integrableOn_Ioo_rpow_iff q0).2 (by linarith)
    have iS' : Integrable (genS qm b) (volume.restrict (Ioi (0 : ℝ))) := integrable_sigma q0 _ (by linarith)
    have eS : ∫ σ in Ioi (0 : ℝ), genS qm b σ ≤ 2 * qm ^ 2 * (8 / b) := by
      have h0 : ∫ σ in Ioo (0 : ℝ) qm, σ ^ (b / 8 - 1) = qm ^ (b / 8) / (b / 8) := by
        rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le q0.le, integral_rpow (.inl (by linarith)), sub_add_cancel,
          Real.zero_rpow (by positivity), sub_zero]
      have h1 : ∫ σ in Ioi (0 : ℝ), genS qm b σ = (1 + qm) * (qm ^ (b / 8) / (b / 8)) := by
        unfold genS
        rw [setIntegral_indicator measurableSet_Ioo, inter_eq_self_of_subset_right Ioo_subset_Ioi_self, integral_const_mul, h0]
      have h2 : qm ^ (b / 8) ≤ qm := (Real.rpow_le_rpow_of_exponent_le hq (by linarith : b / 8 ≤ 1)).trans_eq (Real.rpow_one _)
      rw [h1]
      calc _ ≤ (qm + qm) * (qm / (b / 8)) := by gcongr
        _ = _ := by field_simp; ring
    have S0 : ∀ σ, 0 ≤ genS qm b σ := fun σ => indicator_nonneg (fun σ hσ => by have := hσ.1; positivity) _
    obtain ⟨ν, hν⟩ : ∃ ν : Measure (ℝ × (ℝ × ℝ)), ν = (volume.restrict (Ioo (0 : ℝ) 1)).prod ((volume.restrict (Ioi (0 : ℝ))).prod
      (volume.restrict (Ioo (0 : ℝ) Real.pi))) := ⟨_, rfl⟩
    have hmu : polMu = (volume : Measure LF.Momentum).prod ν := by rw [hν]; rfl
    haveI : SFinite ν := by rw [hν]; infer_instance
    have iZ : Integrable (genZ qm b) ν := by rw [hν]; exact integrable_ladBy.mul_prod (iS'.mul_prod sin_pow_bound.1)
    have eZ : ∫ z, genZ qm b z ∂ν ≤ Y * (2 * qm ^ 2 * (8 / b) * T) := by
      unfold genZ
      rw [hν, integral_prod_mul (fun y : ℝ => ladBy y) (fun w : ℝ × ℝ => genS qm b w.1 * ladBy (w.2 / Real.pi)),
        integral_prod_mul (genS qm b) (fun θ : ℝ => ladBy (θ / Real.pi)), ← hY, ← hT]
      gcongr
    unfold realRest
    refine (norm_integral_le_of_norm_le (iB.const_mul C') (polMu_ae.mono fun v hv => hrest v hv.1 hv.2.1 hv.2.2)).trans ?_
    rw [integral_const_mul]
    refine mul_le_mul_of_nonneg_left ?_ hC'
    rw [hmu] at iB ⊢
    rw [integral_prod_symm _ iB]
    have hz0 : ∀ᵐ z ∂ν, 0 ≤ genZ qm b z := by
      have h1 : ∀ᵐ z ∂ν, z.1 ∈ Ioo (0 : ℝ) 1 := by
        rw [hν]; exact Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)
      have h2 : ∀ᵐ z ∂ν, z.2.2 ∈ Ioo (0 : ℝ) Real.pi := by
        rw [hν]
        exact Measure.quasiMeasurePreserving_snd.ae (p := fun w : ℝ × ℝ => w.2 ∈ Ioo (0 : ℝ) Real.pi)
          (Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioo))
      filter_upwards [h1, h2] with z a1 a2
      exact mul_nonneg (ladBy_nonneg a1) (mul_nonneg (S0 _) (ladBy_nonneg (hθ _ a2)))
    calc _ ≤ ∫ z, 2 * J * genZ qm b z ∂ν := by
          refine integral_mono_ae iB.integral_prod_right (iZ.const_mul _) (hz0.mono fun z hz => ?_)
          beta_reduce
          unfold genB
          dsimp only
          by_cases hσ : z.2.1 ∈ Ioo (0 : ℝ) qm
          swap
          · have : genZ qm b z = 0 := by unfold genZ genS; rw [indicator_of_notMem hσ, zero_mul, mul_zero]
            simp [this]
          obtain ⟨k1, k2⟩ := iJ z.2.1 hσ.1.le hσ.2.le
          obtain ⟨k3, k4⟩ := iJ 0 le_rfl q0.le
          rw [integral_add (k1.mul_const _) (k3.mul_const _), integral_mul_const, integral_mul_const]
          nlinarith
      _ = 2 * J * ∫ z, genZ qm b z ∂ν := integral_const_mul _ _
      _ ≤ _ := by gcongr

/-- **[P5.G.r.9.h1]** A power with exponent in `[0, 1]` is at most any number `≥ 1` above the base. -/
theorem rpow_le_big {t R p : ℝ} (ht : 0 ≤ t) (h : t ≤ R) (hR : 1 ≤ R) (p0 : 0 ≤ p) (p1 : p ≤ 1) : t ^ p ≤ R :=
  (Real.rpow_le_rpow ht h p0).trans ((Real.rpow_le_rpow_of_exponent_le hR p1).trans_eq (Real.rpow_one _))

set_option maxHeartbeats 3200000 in
/-- **[P5.G.r.9.8] Both integrals of the real cut grow at most like a power of `q⁻` for a general density**, uniformly for `|ε| ≤ β/8`, `x ≥ x₀` and
bounded photon weights. -/
theorem realInt_grow_gen (hG : GenDens G α M) {x₀ : ℝ} (hx₀ : 0 < x₀) (A₀ : ℝ) : ∃ C : ℝ, ∃ k : ℕ, 0 ≤ C ∧
    ∀ (x q : ℝ) (A B ε : ℂ), x₀ ≤ x → x ≤ 1 → 1 ≤ q → ‖A‖ ≤ A₀ → ‖B‖ ≤ A₀ → ‖ε‖ ≤ genExp α M / 8 →
      ‖realRes G (realNum 1 (1 / 2) x q A B ε) x q ε‖ ≤ C * q ^ k ∧ ‖realRest G (realNum 1 (1 / 2) x q A B ε) x q ε‖ ≤ C * q ^ k := by
  obtain ⟨K, hK, bK⟩ := hG.weighted hx₀
  obtain ⟨b0, b1⟩ := genExp_mem hG
  obtain ⟨⟨S, a, hS, h1⟩, h⟩ := polB_scaled 1 (1 / 2) x₀
  choose N k hN h2 using h
  have hpi := Real.pi_pos
  obtain ⟨Y, hY⟩ : ∃ Y, Y = ∫ y in Ioo (0 : ℝ) 1, ladBy y := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T, T = ∫ θ in Ioo (0 : ℝ) Real.pi, ladBy (θ / Real.pi) := ⟨_, rfl⟩
  have Y0 : 0 ≤ Y := hY ▸ setIntegral_nonneg measurableSet_Ioo fun y hy => ladBy_nonneg hy
  have T0 : 0 ≤ T := hT ▸ setIntegral_nonneg measurableSet_Ioo fun θ hθ =>
    ladBy_nonneg ⟨div_pos hθ.1 Real.pi_pos, (div_lt_one Real.pi_pos).2 hθ.2⟩
  obtain ⟨R, hR⟩ : ∃ R, R = 1 + 1 / x₀ := ⟨_, rfl⟩
  have xi : 0 < 1 / x₀ := by positivity
  have R1 : 1 ≤ R := by linarith
  obtain ⟨m, hm⟩ : ∃ m, m = a + ∑ i, k i := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, D = 1 + S * R ^ m + ∑ i, 4 * |A₀| * N i * R ^ m := ⟨_, rfl⟩
  have D1 : 1 ≤ D := by
    have : 0 ≤ ∑ i, 4 * |A₀| * N i * R ^ m := Finset.sum_nonneg fun i _ => by have := hN i; positivity
    have : 0 ≤ S * R ^ m := by positivity
    linarith
  obtain ⟨b, hb⟩ : ∃ b, b = genExp α M := ⟨_, rfl⟩
  obtain ⟨C₀, hC₀⟩ : ∃ C₀, C₀ = 8 * Real.pi / b * R * 2 := ⟨_, rfl⟩
  have C00 : 0 ≤ C₀ := by rw [hC₀, hb]; positivity
  refine ⟨K * R ^ 2 * D * 2 * (C₀ * Y) + 15 * K * R ^ 4 * D ^ 2 * (2 * C₀ * (Y * (2 * (8 / b) * T))), 2 * m + 6, by rw [hb]; positivity,
    fun x q A B ε hx hx1 hq hA hB hε => ?_⟩
  have x0 : 0 < x := hx₀.trans_le hx
  have q0 : 0 < q := by linarith
  have A0 : 0 ≤ A₀ := (norm_nonneg _).trans hA
  have xR : x⁻¹ ≤ R := by have := inv_anti₀ hx₀ hx; rw [hR, one_div]; linarith
  have xR2 : 1 / (2 * x) ≤ R := by
    have : 1 / (2 * x) = x⁻¹ / 2 := by field_simp
    rw [this]; have := inv_pos.2 x0; linarith
  obtain ⟨L, hL⟩ : ∃ L, L = q / x₀ := ⟨_, rfl⟩
  have eL : x₀ * L = q := by rw [hL]; field_simp
  have L1 : 1 ≤ L := by rw [hL, le_div_iff₀ hx₀]; linarith
  have LR : L ≤ R * q := by rw [hL, hR]; have : q / x₀ = 1 / x₀ * q := by ring
                            rw [this]; nlinarith
  have hmem : x ∈ Icc (0 : ℝ) 1 := ⟨x0.le, hx1⟩
  have hbox : genBox (q / x) ⊆ genBox L := by
    have h : q / x ≤ L := by rw [hL]; gcongr
    unfold genBox
    exact prod_mono subset_rfl (prod_mono (Icc_subset_Icc_right h) (prod_mono subset_rfl (prod_mono (Icc_subset_Icc_right h) (Icc_subset_Icc_right (by linarith)))))
  -- one constant for the numerator, its slope and the slope of the virtuality
  obtain ⟨W, hW⟩ : ∃ W, W = D * q ^ m := ⟨_, rfl⟩
  have qm1 : 1 ≤ q ^ m := one_le_pow₀ hq
  have W1 : 1 ≤ W := by rw [hW]; exact one_le_mul_of_one_le_of_one_le D1 qm1
  have pL : ∀ j ≤ m, L ^ j ≤ R ^ m * q ^ m := fun j hj =>
    (pow_le_pow_right₀ L1 hj).trans ((pow_le_pow_left₀ (by linarith) LR m).trans_eq (mul_pow _ _ _))
  have hki : ∀ i, k i ≤ m := fun i => by
    have := Finset.single_le_sum (f := k) (fun i _ => Nat.zero_le _) (Finset.mem_univ i); omega
  have sN0 : ∀ i, 0 ≤ 4 * |A₀| * N i * R ^ m := fun i => by have := hN i; positivity
  have WS : S * L ^ a ≤ W := by
    have h1 := mul_le_mul_of_nonneg_left (pL a (by omega)) hS
    have h2 : 0 ≤ ∑ i, 4 * |A₀| * N i * R ^ m := Finset.sum_nonneg fun i _ => sN0 i
    calc _ ≤ S * R ^ m * q ^ m := by rw [mul_assoc]; exact h1
      _ ≤ _ := by rw [hW]; exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hε1 : ‖ε‖ ≤ 1 / 4 := by linarith
  have hcf : ∀ i, ‖realCoef A B ε i‖ ≤ 4 * |A₀| := fun i => by
    have n1 : ‖(1 - ε : ℂ)‖ ≤ 5 / 4 := (norm_sub_le _ _).trans (by rw [norm_one]; linarith)
    have n2 : ‖(2 + ε : ℂ)‖ ≤ 9 / 4 := (norm_add_le _ _).trans (by rw [Complex.norm_ofNat]; linarith)
    have n3 : ‖((1 + ε) / 2 : ℂ)‖ ≤ 5 / 8 := by
      rw [norm_div, Complex.norm_ofNat, div_le_iff₀ (by norm_num)]
      exact (norm_add_le _ _).trans (by rw [norm_one]; linarith)
    have key : ∀ Z u v : ℂ, ‖Z‖ ≤ A₀ → ‖u‖ ≤ 5 / 4 → ‖v‖ ≤ 9 / 4 → ‖Z * u * v‖ ≤ 4 * A₀ := fun Z u v h1 h2 h3 => by
      rw [norm_mul, norm_mul]
      calc _ ≤ A₀ * (5 / 4) * (9 / 4) := by gcongr
        _ ≤ _ := by linarith
    rw [abs_of_nonneg A0]
    fin_cases i
    · exact key A (1 - ε) ε hA n1 (by linarith)
    · simpa [realCoef] using key A (1 - ε) (2 + ε) hA n1 n2
    · simpa [realCoef] using key B (1 - ε) 1 hB n1 (by norm_num)
    · simpa [realCoef] using key B 1 ε hB (by norm_num) (by linarith)
    · simpa [realCoef] using key B 1 1 hB (by norm_num) (by norm_num)
    · simpa [realCoef] using key B 1 ((1 + ε) / 2) hB (by norm_num) (by linarith)
  have WN : ∑ i, 4 * |A₀| * (N i * L ^ k i) ≤ W := by
    calc _ ≤ ∑ i, 4 * |A₀| * N i * R ^ m * q ^ m := Finset.sum_le_sum fun i _ => by
          have h1 := mul_le_mul_of_nonneg_left (pL (k i) (hki i)) (hN i)
          have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 4 * |A₀| by positivity)
          linarith
      _ = (∑ i, 4 * |A₀| * N i * R ^ m) * q ^ m := by rw [Finset.sum_mul]
      _ ≤ _ := by rw [hW]; exact mul_le_mul_of_nonneg_right (by have : 0 ≤ S * R ^ m := by positivity
                                                                linarith) (by positivity)
  have bn : ∀ z ∈ genBox (q / x), ‖realNum 1 (1 / 2) x q A B ε z‖ ≤ W := fun z hz => by
    refine le_trans ?_ WN
    unfold realNum
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    have := (h2 i x hmem L L1 z (hbox hz)).1
    beta_reduce at this
    rw [eL] at this
    rw [norm_mul, norm_real, Real.norm_eq_abs]
    exact mul_le_mul (hcf i) this (abs_nonneg _) (by positivity)
  have ln : ∀ z ∈ genBox (q / x), ∀ z' ∈ genBox (q / x), ‖realNum 1 (1 / 2) x q A B ε z - realNum 1 (1 / 2) x q A B ε z'‖ ≤ W * ‖z - z'‖ := fun z hz z' hz' => by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right WN (norm_nonneg _))
    unfold realNum
    rw [← Finset.sum_sub_distrib, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    have := (h2 i x hmem L L1 z (hbox hz)).2 z' (hbox hz')
    beta_reduce at this
    rw [eL] at this
    rw [← mul_sub, ← ofReal_sub, norm_mul, norm_real, Real.norm_eq_abs, mul_assoc]
    exact mul_le_mul (hcf i) this (abs_nonneg _) (by positivity)
  have ls : ∀ z ∈ genBox (q / x), ∀ z' ∈ genBox (q / x), ‖realS x q z - realS x q z'‖ ≤ W * ‖z - z'‖ := fun z hz z' hz' => by
    have := (h1 x hmem L L1 z (hbox hz)).2 z' (hbox hz')
    beta_reduce at this
    rw [eL] at this
    rw [Real.norm_eq_abs]
    exact this.trans (mul_le_mul_of_nonneg_right WS (norm_nonneg _))
  have W0 : 0 ≤ W := by linarith
  have bK' := fun kp u u' v (h : x ≤ kp) => bK kp u u' v (hx.trans h)
  obtain ⟨e₀, he₀⟩ : ∃ e₀, e₀ = 3 * Real.sqrt (q / x) := ⟨_, rfl⟩
  have hbd := polA_bound_c hG x0 q0 hK bK' W0 bn
  have hsb := polA_sub_c hG x0 q0 hK bK' W0 bn W0 ln W0 ls he₀ rfl rfl
  obtain ⟨J, hJ⟩ : ∃ J, J = 4 * (2 * Real.pi / (x * genExp α M) * (2 * q) ^ (genExp α M / 2)) := ⟨_, rfl⟩
  have E0 : 0 ≤ e₀ := by rw [he₀]; positivity
  obtain ⟨r1, r2⟩ := real_int_c hG x0 hq (by positivity) (by positivity) hbd hsb hε hJ hY hT
  rw [← hb] at b0 b1 hJ r1 r2
  -- sizes
  have xi0 : 0 < x⁻¹ := inv_pos.2 x0
  have R0 : 0 ≤ R := by linarith
  have eE : e₀ ≤ 3 * R * q := by
    have h1 : 1 ≤ q / x := by rw [le_div_iff₀ x0]; linarith
    have h2 : Real.sqrt (q / x) ≤ q / x := Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
    have h3 : q / x ≤ R * q := by rw [div_eq_mul_inv, mul_comm]; gcongr
    rw [he₀]; linarith
  have f1 : (1 / (2 * x)) ^ b ≤ R := rpow_le_big (by positivity) xR2 R1 b0.le (by linarith)
  have f2 : (1 / (2 * x)) ^ (b / 2) ≤ R := rpow_le_big (by positivity) xR2 R1 (by linarith) (by linarith)
  have f3 : (2 * q) ^ (b / 2) ≤ 2 * q := rpow_le_big (by positivity) le_rfl (by linarith) (by linarith) (by linarith)
  have f4 : q ^ (b / 4) ≤ q := rpow_le_big q0.le le_rfl hq (by linarith) (by linarith)
  have f5 : q ^ (1 / 2 - b / 4) ≤ q := rpow_le_big q0.le le_rfl hq (by linarith) (by linarith)
  have f6 : (W * e₀) ^ (b / 2) ≤ 4 * W * R * q := by
    have g1 : 1 ≤ W * R * q := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le W1 R1) hq
    have g2 : W * e₀ ≤ W * (3 * R * q) := by gcongr
    exact rpow_le_big (by positivity) (g2.trans (by linarith)) (by linarith) (by linarith) (by linarith)
  have f7 : x ^ (-1 - b / 2) ≤ R ^ 2 := by
    rw [show (-1 - b / 2 : ℝ) = -(1 + b / 2) by ring, Real.rpow_neg x0.le, ← Real.inv_rpow x0.le, Real.rpow_add xi0, Real.rpow_one, pow_two]
    exact mul_le_mul xR (rpow_le_big xi0.le xR R1 (by linarith) (by linarith)) (by positivity) R0
  have hJ0 : 0 ≤ J := by rw [hJ]; positivity
  have hJC : J ≤ C₀ * q := by
    have : J = 8 * Real.pi / b * x⁻¹ * (2 * q) ^ (b / 2) := by rw [hJ]; field_simp; ring
    rw [this, hC₀]
    calc _ ≤ 8 * Real.pi / b * R * (2 * q) := by gcongr
      _ = _ := by ring
  obtain ⟨C1, hC1⟩ : ∃ C1, C1 = K * (1 / (2 * x)) ^ b * (x⁻¹ * W) * (2 * q) ^ (b / 2) := ⟨_, rfl⟩
  obtain ⟨C2, hC2⟩ : ∃ C2, C2 = K * (1 / (2 * x)) ^ (b / 2) * (x⁻¹ * W) * q ^ (b / 4) + K * (1 / (2 * x)) ^ b *
    (x⁻¹ * (W * e₀) * q ^ (1 / 2 - b / 4) * (2 * q) ^ (b / 2) + W * (2 * (W * e₀) ^ (b / 2) * x ^ (-1 - b / 2))) := ⟨_, rfl⟩
  rw [← hC1] at r1
  rw [← hC2] at r2
  have s1 : C1 ≤ K * R ^ 2 * W * 2 * q := by
    rw [hC1]
    calc _ ≤ K * R * (R * W) * (2 * q) := by gcongr
      _ = _ := by ring
  have q3 : q ≤ q ^ 3 := le_self_pow₀ hq (by norm_num)
  have s2 : C2 ≤ 15 * K * R ^ 4 * W ^ 2 * q ^ 3 := by
    have t1 : C2 ≤ K * R * (R * W) * q + K * R * (R * (W * (3 * R * q)) * q * (2 * q) + W * (2 * (4 * W * R * q) * R ^ 2)) := by
      rw [hC2]; gcongr
    refine t1.trans ?_
    have w2 : W ≤ W ^ 2 := le_self_pow₀ W1 (by norm_num)
    have r24 : R ^ 2 ≤ R ^ 4 := pow_le_pow_right₀ R1 (by norm_num)
    have r34 : R ^ 3 ≤ R ^ 4 := pow_le_pow_right₀ R1 (by norm_num)
    calc _ = K * (R ^ 2 * W * q) + 6 * K * (R ^ 3 * W * q ^ 3) + 8 * K * (R ^ 4 * W ^ 2 * q) := by ring
      _ ≤ K * (R ^ 4 * W ^ 2 * q ^ 3) + 6 * K * (R ^ 4 * W ^ 2 * q ^ 3) + 8 * K * (R ^ 4 * W ^ 2 * q ^ 3) := by gcongr
      _ = _ := by ring
  have b8 : 0 ≤ 8 / b := by positivity
  have F1 : C1 * (J * Y) ≤ K * R ^ 2 * D * 2 * (C₀ * Y) * q ^ (2 * m + 6) := by
    calc _ ≤ K * R ^ 2 * W * 2 * q * (C₀ * q * Y) := by gcongr
      _ = K * R ^ 2 * D * 2 * (C₀ * Y) * q ^ (m + 2) := by rw [hW]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hq (by omega)) (by positivity)
  have F2 : C2 * (2 * J * (Y * (2 * q ^ 2 * (8 / b) * T))) ≤ 15 * K * R ^ 4 * D ^ 2 * (2 * C₀ * (Y * (2 * (8 / b) * T))) * q ^ (2 * m + 6) := by
    calc _ ≤ 15 * K * R ^ 4 * W ^ 2 * q ^ 3 * (2 * (C₀ * q) * (Y * (2 * q ^ 2 * (8 / b) * T))) := by gcongr
      _ = _ := by rw [hW]; ring
  have p1 : 0 ≤ K * R ^ 2 * D * 2 * (C₀ * Y) * q ^ (2 * m + 6) := by positivity
  have p2 : 0 ≤ 15 * K * R ^ 4 * D ^ 2 * (2 * C₀ * (Y * (2 * (8 / b) * T))) * q ^ (2 * m + 6) := by positivity
  rw [add_mul]
  exact ⟨r1.trans (F1.trans (by linarith)), r2.trans (F2.trans (by linarith))⟩

end DISFact.NonVac
