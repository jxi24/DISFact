import DISFact.Assembly.NonVacuityLadderForm
import DISFact.Assembly.NonVacuityLadderKernel

/-!
# [P5.V.1.L7] The hard loop of the exact ladder cut at `η > 0`, `Re ε < 0`

At fixed target leg `p = (k⁺, k_T)` and `y = l⁺/X` the transverse integral is `[P5.V.1.Ball3]`. After rescaling `w` and `r` by
`√(y(1-y))` the final-state energy is `s = w² + r²`, and the density does not depend on `y`.
-/

namespace DISFact.NonVac

open Complex Filter Set Topology MeasureTheory _root_.DISFact.GE _root_.DISFact.DR _root_.DISFact.CtGraphs

/-- **[P5.V.1.L7.d1]** Density times kernel in the variables `p = (k⁺, k_T)`, `y`, `r`, `w`. -/
noncomputable def ladH (G : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → ℂ) (α β : ℂ) (Pp Pm x qm η : ℝ) (p : LF.Momentum) (y r w : ℝ) : ℂ :=
  G p.1 ((w ^ 2 + r ^ 2 + ‖p.2‖ ^ 2) / (2 * (p.1 - x)) - qm) p.2 *
    lker α β Pp Pm x qm η ((1 - y) * (p.1 - x)) (lcm' (p.1 - x) ‖p.2‖ y (w ^ 2 + r ^ 2) w)

/-- **[P5.V.1.L7.d2]** The integral over `r` and `w` at fixed `p` and `y`. -/
noncomputable def ladIn (G : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → ℂ) (α β : ℂ) (Pp Pm x qm η : ℝ) (ε : ℂ) (p : LF.Momentum) (y : ℝ) : ℂ :=
  ∫ r in Ioi (0 : ℝ), (r : ℂ) ^ (-2 * ε) * ∫ w : ℝ, ladH G α β Pp Pm x qm η p y r w

/-- **[P5.V.1.L7.d3]** The constant of the exact ladder cut. -/
noncomputable def ladNorm (e : ℝ) (ε : ℂ) : ℂ :=
  RegionReal.loopNorm ε * struckC e ε * Real.pi ^ 2 * sphereArea (1 - 2 * ε)

/-- **[P5.V.1.L7.a1]** Rescaling of both radii. -/
theorem integral_scale {l : ℝ} (hl : 0 < l) (c : ℂ) (H : ℝ → ℝ → ℂ) (m : ℝ) :
    ∫ r in Ioi (0 : ℝ), (r : ℂ) ^ c * halfPhi H m r =
      ((l ^ 2 : ℝ) : ℂ) * (l : ℂ) ^ c * ∫ r in Ioi (0 : ℝ), (r : ℂ) ^ c * ∫ w : ℝ, H (l ^ 2 * (w ^ 2 + r ^ 2)) (m * (l * w)) := by
  have hlc : (l : ℂ) ≠ 0 := by exact_mod_cast hl.ne'
  have h1 := integral_comp_mul_left_Ioi (fun r : ℝ => (r : ℂ) ^ c * halfPhi H m r) 0 hl
  rw [mul_zero] at h1
  have h2 : ∀ r : ℝ, 0 < r → ((l * r : ℝ) : ℂ) ^ c * halfPhi H m (l * r) =
      (l : ℂ) ^ c * l * ((r : ℂ) ^ c * ∫ w : ℝ, H (l ^ 2 * (w ^ 2 + r ^ 2)) (m * (l * w))) := by
    intro r hr
    have h3 := Measure.integral_comp_mul_left (fun w : ℝ => H (w ^ 2 + (l * r) ^ 2) (m * w)) l
    have h4 : ∫ w : ℝ, H (l ^ 2 * (w ^ 2 + r ^ 2)) (m * (l * w)) = (l : ℂ)⁻¹ * halfPhi H m (l * r) := by
      unfold halfPhi
      rw [abs_of_pos (inv_pos.2 hl), real_smul] at h3
      push_cast at h3
      rw [← h3]
      refine integral_congr_ae (Eventually.of_forall fun w => ?_)
      dsimp only
      congr 1; ring
    rw [h4, ofReal_mul, mul_cpow_ofReal_nonneg hl.le hr.le]
    field_simp
  have h5 := setIntegral_congr_fun (μ := volume) measurableSet_Ioi fun r (hr : r ∈ Ioi (0 : ℝ)) => h2 r hr
  rw [h5, integral_const_mul, real_smul] at h1
  push_cast at h1 ⊢
  rw [eq_inv_mul_iff_mul_eq₀ hlc] at h1
  rw [← h1]; ring

variable {nf : ℕ} {Γ : CutGraph nf}

/-- **[P5.V.1.L7.a2]** The pre-integrand [P5.V.1.L5.d2] with both cut lines on shell. -/
theorem ladPre_eq (K : Kin nf) (f : Fin nf) {Pp Pm x qm : ℝ} (hP : K.projectorP = ⟨Pp, Pm, 0⟩) (ε : ℂ) (η ρ : ℝ) {X lp W : ℝ}
    (h1 : 0 < X - lp) (kT u : EuclideanSpace ℝ (Fin 2)) :
    ladPre K f ε η ρ ⟨X - -x, W + (‖kT - u‖ ^ 2 + ρ ^ 2) / (2 * (X - lp)) - qm, kT⟩
        ⟨X - lp, (‖kT - u‖ ^ 2 + ρ ^ 2) / (2 * (X - lp)), kT - u⟩ ⟨lp, W, u⟩ =
      struckC (K.charge f) ε * (K.T.treeQuarkDensity f ⟨X - -x, W + (‖kT - u‖ ^ 2 + ρ ^ 2) / (2 * (X - lp)) - qm, kT⟩ *
        lker ((photonSplit (4 - 2 * ε) K.projectorP K.q K.Q K.i).1 * (1 - ε))
          ((photonSplit (4 - 2 * ε) K.projectorP K.q K.Q K.i).2 / 2) Pp Pm x qm η (X - lp)
          ((‖kT - u‖ ^ 2 + ρ ^ 2) / (2 * (X - lp)))) := by
  obtain ⟨V, hV⟩ : ∃ V, V = (‖kT - u‖ ^ 2 + ρ ^ 2) / (2 * (X - lp)) := ⟨_, rfl⟩
  have hV' : ‖kT - u‖ ^ 2 = 2 * (X - lp) * V - ρ ^ 2 := by rw [hV]; field_simp; ring
  unfold ladPre
  dsimp only
  rw [← hV]
  have e1 : LC.dot ⟨X - -x - lp, W + V - qm - W, kT - u⟩ ⟨X - -x - lp, W + V - qm - W, kT - u⟩ - ρ ^ 2 =
      lkS x qm (X - lp) V := by
    simp only [LC.dot, real_inner_self_eq_norm_sq, lkS]
    rw [hV']; ring
  have e2 : LC.dot ⟨X - -x - lp, W + V - qm - W, kT - u⟩ ⟨X - lp, V, kT - u⟩ - ρ ^ 2 = lkD x qm (X - lp) V := by
    simp only [LC.dot, real_inner_self_eq_norm_sq, lkD]
    rw [hV']; ring
  have e3 : ladN1 (lkS x qm (X - lp) V) (lkD x qm (X - lp) V) ⟨X - -x - lp, W + V - qm - W, kT - u⟩ ⟨X - lp, V, kT - u⟩ =
      lkN1 x qm (X - lp) V := by
    unfold ladN1 lkN1; ring
  have e4 : ladN2 (lkS x qm (X - lp) V) (lkD x qm (X - lp) V) ⟨Pp, Pm, 0⟩ ⟨X - -x - lp, W + V - qm - W, kT - u⟩
      ⟨X - lp, V, kT - u⟩ = lkN2 Pp Pm x qm (X - lp) V := by
    unfold ladN2 lkN2
    simp only [LC.dot, inner_zero_left, inner_zero_right, sub_zero]; ring
  rw [e1, e2, e3, hP, e4, lker]
  push_cast
  ring

set_option maxHeartbeats 1600000 in
/-- **[P5.V.1.L7.a] The transverse integral of the exact ladder cut** at `η > 0`, `Re ε < 0`, `0 < l⁺ < X`, `y = l⁺/X`. -/
theorem ladder_hardPlus {t : Term Γ} {k j : Fin Γ.g.loops} {hq hg : Fin Γ.g.nH} {a s : ℤ} {K : Kin nf} {f : Fin nf}
    {Pp Pm x qm : ℝ} (F : CutForm t k j hq hg a s (-x) qm (ladPre K f)) (hT : K.T = edgeQuarkTarget nf f)
    (hP : K.projectorP = ⟨Pp, Pm, 0⟩) (z : {i // i ≠ j} → LF.Momentum) {η : ℝ} (hη : 0 < η) {ε : ℂ} (hε : ε.re < 0)
    {X lp l0 : ℝ} (hX : X = a * (z ⟨k, F.ne⟩).1 + -x) (hl : lp = s * l0 + t.route.qCoeff hg * -x) (h0 : 0 < lp) (h1 : lp < X) :
    hardPlusIntegrand radialDimReg t j (Pi.single j 1) z η ε l0 =
      ladNorm (K.charge f) ε / (X : ℂ) ^ 2 * (((lp / X * (1 - lp / X) : ℝ) : ℂ) ^ (-ε) *
        ladIn (edgeDens nf f) ((photonSplit (4 - 2 * ε) K.projectorP K.q K.Q K.i).1 * (1 - ε))
          ((photonSplit (4 - 2 * ε) K.projectorP K.q K.Q K.i).2 / 2) Pp Pm x qm η ε ((a : ℝ) • z ⟨k, F.ne⟩) (lp / X)) := by
  have hε0 : ε ≠ 0 := fun e => by simp [e] at hε
  have hX0 : 0 < X := h0.trans h1
  have hXl : 0 < X - lp := sub_pos.2 h1
  have hss : (s : ℝ) * s = 1 := by rcases F.hs with h | h <;> rw [h] <;> norm_num
  obtain ⟨y, hy⟩ : ∃ y, y = lp / X := ⟨_, rfl⟩
  have hlp : lp = y * X := by rw [hy]; field_simp
  have y0 : 0 < y := by rw [hy]; positivity
  have y1 : 0 < 1 - y := by rw [hy, one_sub_div hX0.ne']; positivity
  set kT := (a : ℝ) • (z ⟨k, F.ne⟩).2 with hkT
  set m := ‖kT‖ with hm
  set α := (photonSplit (4 - 2 * ε) K.projectorP K.q K.Q K.i).1 * (1 - ε) with hα
  set β := (photonSplit (4 - 2 * ε) K.projectorP K.q K.Q K.i).2 / 2 with hβ
  -- constants
  obtain ⟨c₁, hc₁⟩ : ∃ c₁ : ℂ, ∀ u, edgeDens nf f (X + x) u kT = c₁ * (edgeProf u : ℂ) := by
    refine ⟨(((if 0 < X + x ∧ X + x ≤ 1 then 6 * (1 - (X + x)) ^ 2 else 0) * Real.exp (-2 * ‖kT‖ ^ 2) : ℝ) : ℂ), fun u => ?_⟩
    rw [edgeDens_eq]; push_cast; ring
  set C₀ : ℂ := RegionReal.loopNorm ε * ((Real.pi ^ 2 / ((X - lp) * lp) : ℝ) : ℂ) * struckC (K.charge f) ε with hC₀
  set v₀ := (s * y : ℝ) • kT with hv₀
  set p := (s : ℝ) • kT with hp
  have hpm : ‖p‖ = m := by
    rw [hp, norm_smul, Real.norm_eq_abs, show |(s : ℝ)| = 1 by rcases F.hs with h | h <;> rw [h] <;> norm_num, one_mul]
  set A := (2 * (y * (1 - y) * X))⁻¹ with hA
  have hA0 : 0 < A := by positivity
  set b := m ^ 2 / (2 * X) - qm with hb
  let Ker : ℝ × ℝ → ℂ := fun q => lker α β Pp Pm x qm η (X - lp) (((1 - y) * m ^ 2 - 2 * q.2 + q.1 / (1 - y)) / (2 * X))
  let H : ℝ → ℝ → ℂ := fun T w => C₀ * c₁ * (edgeProf (A * T + b) : ℂ) * Ker (T, w)
  have hKer : ContDiff ℝ (↑(⊤ : ℕ∞)) Ker := (contDiff_lker hη (X - lp)).comp (by fun_prop)
  obtain ⟨⟨B, M, hB⟩, hadm, hΦ⟩ := edge_ball hA0 (C₀ * c₁) hKer (H := H) (fun _ _ => rfl) v₀ p
  have hint : (fun v ρ => hardIntegrand t j (Pi.single j 1) z η ε l0 v ρ) = planeInt v₀ p H := by
    funext v ρ
    rw [F.hardIntegrand_eq z hη hε0 hX hl h0 h1, ← hkT, ladPre_eq K f hP ε η ρ hXl]
    have n1 : ‖(s : ℝ) • v‖ ^ 2 = ‖v‖ ^ 2 := by rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, sq (s : ℝ), hss, one_mul]
    have n2 : ‖kT - (s : ℝ) • v‖ ^ 2 = m ^ 2 - 2 * (s * inner ℝ v kT) + ‖v‖ ^ 2 := by
      rw [norm_sub_sq_real, n1, real_inner_smul_right, real_inner_comm]
    have n3 : ‖v - v₀‖ ^ 2 = ‖v‖ ^ 2 - 2 * (y * (s * inner ℝ v kT)) + y ^ 2 * m ^ 2 := by
      rw [hv₀, norm_sub_sq_real, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
      linear_combination y ^ 2 * m ^ 2 * hss
    have n4 : inner ℝ (v - v₀) p = s * inner ℝ v kT - y * m ^ 2 := by
      rw [hv₀, hp, real_inner_smul_right, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
      linear_combination -(y * m ^ 2) * hss
    have e1 : (‖kT - (s : ℝ) • v‖ ^ 2 + ρ ^ 2) / (2 * (X - lp)) =
        ((1 - y) * m ^ 2 - 2 * inner ℝ (v - v₀) p + (‖v - v₀‖ ^ 2 + ρ ^ 2) / (1 - y)) / (2 * X) := by
      rw [n2, n3, n4, hlp, show X - y * X = (1 - y) * X by ring]
      have := y1.ne'
      field_simp
      ring
    have e2 : (‖(s : ℝ) • v‖ ^ 2 + ρ ^ 2) / (2 * lp) + (‖kT - (s : ℝ) • v‖ ^ 2 + ρ ^ 2) / (2 * (X - lp)) - qm =
        A * (‖v - v₀‖ ^ 2 + ρ ^ 2) + b := by
      rw [n1, n2, n3, hlp, show X - y * X = (1 - y) * X by ring, hA, hb]
      have := y1.ne'
      field_simp
      ring
    have hd : K.T.treeQuarkDensity f ⟨X - -x, A * (‖v - v₀‖ ^ 2 + ρ ^ 2) + b, kT⟩ =
        c₁ * (edgeProf (A * (‖v - v₀‖ ^ 2 + ρ ^ 2) + b) : ℂ) := by
      rw [hT, sub_neg_eq_add]; exact hc₁ _
    rw [e2, hd, e1]
    simp only [planeInt, H, Ker, hC₀]
    ring
  have hs2 : 2 < (2 - 2 * ε : ℂ).re := by simp; linarith
  unfold hardPlusIntegrand
  rw [hint]
  refine (splitDR_planeInt hB hadm hΦ hs2).trans ?_
  have hl2 : 0 < y * (1 - y) := mul_pos y0 y1
  set l := Real.sqrt (y * (1 - y)) with hld
  have hl0 : 0 < l := Real.sqrt_pos.2 hl2
  have hlsq : l ^ 2 = y * (1 - y) := Real.sq_sqrt hl2.le
  rw [hpm, show (2 - 2 * ε - 1 - 1 : ℂ) = -2 * ε by ring, integral_scale hl0]
  have hfin : ∀ r w : ℝ, H (l ^ 2 * (w ^ 2 + r ^ 2)) (m * (l * w)) =
      C₀ * ladH (edgeDens nf f) α β Pp Pm x qm η ((a : ℝ) • z ⟨k, F.ne⟩) y r w := by
    intro r w
    have p1 : ((a : ℝ) • z ⟨k, F.ne⟩).1 = X + x := by rw [hX]; simp
    have p2 : ((a : ℝ) • z ⟨k, F.ne⟩).2 = kT := rfl
    simp only [H, Ker, ladH, p1, p2]
    rw [show X + x - x = X by ring, hc₁, ← hm, hlsq]
    have e1 : A * (y * (1 - y) * (w ^ 2 + r ^ 2)) + b = (w ^ 2 + r ^ 2 + m ^ 2) / (2 * X) - qm := by
      rw [hA, hb]; have := y1.ne'; field_simp; ring
    have e2 : ((1 - y) * m ^ 2 - 2 * (m * (l * w)) + y * (1 - y) * (w ^ 2 + r ^ 2) / (1 - y)) / (2 * X) =
        lcm' X m y (w ^ 2 + r ^ 2) w := by
      unfold lcm'; rw [← hld]; have := y1.ne'; field_simp
    rw [e1, e2, show X - lp = (1 - y) * X by rw [hlp]; ring]
    ring
  simp only [hfin, integral_const_mul]
  have hpull : ∀ r : ℝ, (r : ℂ) ^ (-2 * ε) * (C₀ * ∫ w : ℝ, ladH (edgeDens nf f) α β Pp Pm x qm η ((a : ℝ) • z ⟨k, F.ne⟩) y r w) =
      C₀ * ((r : ℂ) ^ (-2 * ε) * ∫ w : ℝ, ladH (edgeDens nf f) α β Pp Pm x qm η ((a : ℝ) • z ⟨k, F.ne⟩) y r w) := fun r => by ring
  simp only [hpull, integral_const_mul]
  have hpow : (l : ℂ) ^ (-2 * ε) = ((y * (1 - y) : ℝ) : ℂ) ^ (-ε) := by
    rw [← hlsq, sq, ofReal_mul, mul_cpow_ofReal_nonneg hl0.le hl0.le, ← cpow_add _ _ (by exact_mod_cast hl0.ne')]
    congr 1; ring
  rw [hpow, hlsq, ← hy, ladIn, ladNorm, hC₀, show (2 - 2 * ε - 1 : ℂ) = 1 - 2 * ε by ring,
    show (X - lp) * lp = y * (1 - y) * X ^ 2 by rw [hlp]; ring]
  have hXc : (X : ℂ) ≠ 0 := by exact_mod_cast hX0.ne'
  have hyc : ((y * (1 - y) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hl2.ne'
  have hr : ((Real.pi ^ 2 / (y * (1 - y) * X ^ 2) : ℝ) : ℂ) * ((y * (1 - y) : ℝ) : ℂ) = Real.pi ^ 2 / (X : ℂ) ^ 2 := by
    rw [← ofReal_mul, show Real.pi ^ 2 / (y * (1 - y) * X ^ 2) * (y * (1 - y)) = Real.pi ^ 2 / X ^ 2 by
      have := y1.ne'; field_simp]
    push_cast; rfl
  linear_combination sphereArea (1 - 2 * ε) * RegionReal.loopNorm ε * struckC (K.charge f) ε *
    ((y * (1 - y) : ℝ) : ℂ) ^ (-ε) * (∫ r in Ioi (0 : ℝ), (r : ℂ) ^ (-2 * ε) *
      ∫ w : ℝ, ladH (edgeDens nf f) α β Pp Pm x qm η ((a : ℝ) • z ⟨k, F.ne⟩) y r w) * hr

end DISFact.NonVac
