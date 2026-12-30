import DISFact.Assembly.NonVacuityLadderHard

/-!
# [P5.V.1.X7.4] The transverse integral of a two-cut term with a general smooth kernel

As [P5.V.1.L7.a] for the ladder, with any smooth kernel in the five invariants `c⁺`, `c⁻`, `X = K⁺`, `K⁻`, `s = K²` of the final
state. The real vertex cut needs `s`, because the struck line `K` is uncut on the right of the cut.
-/

namespace DISFact.NonVac

open Complex Filter Set Topology MeasureTheory _root_.DISFact.GE _root_.DISFact.DR _root_.DISFact.CtGraphs

/-- **[P5.V.1.X7.d3]** The arguments of the kernel: `c⁺`, `c⁻`, `X`, `K⁻`, `s`, at `p = (k⁺, k_T)`, `y = l⁺/X`; `w` is the
component of the rescaled relative transverse momentum along `k_T`. -/
noncomputable def genPt (x : ℝ) (p : LF.Momentum) (y s w : ℝ) : ℝ × ℝ × ℝ × ℝ × ℝ :=
  ((1 - y) * (p.1 - x), lcm' (p.1 - x) ‖p.2‖ y s w, p.1 - x, (s + ‖p.2‖ ^ 2) / (2 * (p.1 - x)), s)

/-- **[P5.V.1.X7.d4]** Density times kernel in the variables `p = (k⁺, k_T)`, `y`, `r`, `w`. -/
noncomputable def genH (G : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → ℂ) (Ker : ℝ × ℝ × ℝ × ℝ × ℝ → ℂ) (x qm : ℝ) (p : LF.Momentum)
    (y r w : ℝ) : ℂ :=
  G p.1 ((w ^ 2 + r ^ 2 + ‖p.2‖ ^ 2) / (2 * (p.1 - x)) - qm) p.2 * Ker (genPt x p y (w ^ 2 + r ^ 2) w)

/-- **[P5.V.1.X7.d5]** The integral over `r` and `w` at fixed `p` and `y`. -/
noncomputable def genIn (G : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → ℂ) (Ker : ℝ × ℝ × ℝ × ℝ × ℝ → ℂ) (x qm : ℝ) (ε : ℂ)
    (p : LF.Momentum) (y : ℝ) : ℂ :=
  ∫ r in Ioi (0 : ℝ), (r : ℂ) ^ (-2 * ε) * ∫ w : ℝ, genH G Ker x qm p y r w

/-- **[P5.V.1.X7.d6]** The constant of a two-cut term whose pre-integrand has the constant `cst`. -/
noncomputable def genNorm (cst ε : ℂ) : ℂ := RegionReal.loopNorm ε * cst * Real.pi ^ 2 * sphereArea (1 - 2 * ε)

variable {nf : ℕ} {Γ : CutGraph nf}

/-- **[P5.V.1.X7.d7]** The pre-integrand with both cut lines on shell is a constant times the density times the kernel. -/
def OnShellPre (Pre : ℂ → ℝ → ℝ → LC → LC → LC → ℂ) (dens : LC → ℂ) (Ker : ℝ × ℝ × ℝ × ℝ × ℝ → ℂ) (x qm : ℝ) (cst ε : ℂ)
    (η : ℝ) : Prop :=
  ∀ (ρ X lp W : ℝ) (kT u : EuclideanSpace ℝ (Fin 2)), 0 < lp → 0 < X - lp → W = (‖u‖ ^ 2 + ρ ^ 2) / (2 * lp) →
    Pre ε η ρ ⟨X - -x, W + (‖kT - u‖ ^ 2 + ρ ^ 2) / (2 * (X - lp)) - qm, kT⟩
        ⟨X - lp, (‖kT - u‖ ^ 2 + ρ ^ 2) / (2 * (X - lp)), kT - u⟩ ⟨lp, W, u⟩ =
      cst * (dens ⟨X - -x, W + (‖kT - u‖ ^ 2 + ρ ^ 2) / (2 * (X - lp)) - qm, kT⟩ *
        Ker (X - lp, (‖kT - u‖ ^ 2 + ρ ^ 2) / (2 * (X - lp)), X, W + (‖kT - u‖ ^ 2 + ρ ^ 2) / (2 * (X - lp)),
          2 * X * (W + (‖kT - u‖ ^ 2 + ρ ^ 2) / (2 * (X - lp))) - ‖kT‖ ^ 2))

set_option maxHeartbeats 1600000 in
/-- **[P5.V.1.X7.4a] The transverse integral of a two-cut term** at `η > 0`, `Re ε < 0`, `0 < l⁺ < X`, `y = l⁺/X`, for a smooth
kernel and the density of the witness. -/
theorem gen_hardPlus {t : Term Γ} {k j : Fin Γ.g.loops} {hq hg : Fin Γ.g.nH} {a s : ℤ} {f : Fin nf}
    {x qm : ℝ} {Pre : ℂ → ℝ → ℝ → LC → LC → LC → ℂ} (F : CutForm t k j hq hg a s (-x) qm Pre) {T' : TargetSubgraph nf}
    (hT : T' = edgeQuarkTarget nf f) {Ker : ℝ × ℝ × ℝ × ℝ × ℝ → ℂ} (hK : ContDiff ℝ (↑(⊤ : ℕ∞)) Ker) {cst : ℂ}
    (z : {i // i ≠ j} → LF.Momentum) {η : ℝ} (hη : 0 < η) {ε : ℂ} (hε : ε.re < 0)
    (hPre : OnShellPre Pre (T'.treeQuarkDensity f) Ker x qm cst ε η)
    {X lp l0 : ℝ} (hX : X = a * (z ⟨k, F.ne⟩).1 + -x) (hl : lp = s * l0 + t.route.qCoeff hg * -x) (h0 : 0 < lp) (h1 : lp < X) :
    hardPlusIntegrand radialDimReg t j (Pi.single j 1) z η ε l0 =
      genNorm cst ε / (X : ℂ) ^ 2 * (((lp / X * (1 - lp / X) : ℝ) : ℂ) ^ (-ε) *
        genIn (edgeDens nf f) Ker x qm ε ((a : ℝ) • z ⟨k, F.ne⟩) (lp / X)) := by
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
  -- constants
  obtain ⟨c₁, hc₁⟩ : ∃ c₁ : ℂ, ∀ u, edgeDens nf f (X + x) u kT = c₁ * (edgeProf u : ℂ) := by
    refine ⟨(((if 0 < X + x ∧ X + x ≤ 1 then 6 * (1 - (X + x)) ^ 2 else 0) * Real.exp (-2 * ‖kT‖ ^ 2) : ℝ) : ℂ), fun u => ?_⟩
    rw [edgeDens_eq]; push_cast; ring
  set C₀ : ℂ := RegionReal.loopNorm ε * ((Real.pi ^ 2 / ((X - lp) * lp) : ℝ) : ℂ) * cst with hC₀
  set v₀ := (s * y : ℝ) • kT with hv₀
  set p := (s : ℝ) • kT with hp
  have hpm : ‖p‖ = m := by
    rw [hp, norm_smul, Real.norm_eq_abs, show |(s : ℝ)| = 1 by rcases F.hs with h | h <;> rw [h] <;> norm_num, one_mul]
  set A := (2 * (y * (1 - y) * X))⁻¹ with hA
  have hA0 : 0 < A := by positivity
  set b := m ^ 2 / (2 * X) - qm with hb
  let Kr : ℝ × ℝ → ℂ := fun q => Ker (X - lp, ((1 - y) * m ^ 2 - 2 * q.2 + q.1 / (1 - y)) / (2 * X), X, A * q.1 + b + qm,
    q.1 / (y * (1 - y)))
  let H : ℝ → ℝ → ℂ := fun T w => C₀ * c₁ * (edgeProf (A * T + b) : ℂ) * Kr (T, w)
  have hKer : ContDiff ℝ (↑(⊤ : ℕ∞)) Kr := hK.comp (contDiff_const.prodMk (ContDiff.prodMk (by fun_prop)
    (contDiff_const.prodMk (ContDiff.prodMk (by fun_prop) (by fun_prop)))))
  obtain ⟨⟨B, M, hB⟩, hadm, hΦ⟩ := edge_ball hA0 (C₀ * c₁) hKer (H := H) (fun _ _ => rfl) v₀ p
  have hint : (fun v ρ => hardIntegrand t j (Pi.single j 1) z η ε l0 v ρ) = planeInt v₀ p H := by
    funext v ρ
    rw [F.hardIntegrand_eq z hη hε0 hX hl h0 h1, ← hkT, hPre ρ X lp _ kT ((s : ℝ) • v) h0 hXl rfl]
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
    have hd : T'.treeQuarkDensity f ⟨X - -x, A * (‖v - v₀‖ ^ 2 + ρ ^ 2) + b, kT⟩ =
        c₁ * (edgeProf (A * (‖v - v₀‖ ^ 2 + ρ ^ 2) + b) : ℂ) := by
      rw [hT, sub_neg_eq_add]; exact hc₁ _
    have e3 : (‖(s : ℝ) • v‖ ^ 2 + ρ ^ 2) / (2 * lp) + (‖kT - (s : ℝ) • v‖ ^ 2 + ρ ^ 2) / (2 * (X - lp)) =
        A * (‖v - v₀‖ ^ 2 + ρ ^ 2) + b + qm := by rw [← e2]; ring
    have e4 : 2 * X * (A * (‖v - v₀‖ ^ 2 + ρ ^ 2) + b + qm) - m ^ 2 = (‖v - v₀‖ ^ 2 + ρ ^ 2) / (y * (1 - y)) := by
      rw [hA, hb]
      have := y1.ne'
      field_simp
      ring
    rw [e2, hd, e3, e4, e1]
    simp only [planeInt, H, Kr, hC₀]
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
      C₀ * genH (edgeDens nf f) Ker x qm ((a : ℝ) • z ⟨k, F.ne⟩) y r w := by
    intro r w
    have p1 : ((a : ℝ) • z ⟨k, F.ne⟩).1 = X + x := by rw [hX]; simp
    have p2 : ((a : ℝ) • z ⟨k, F.ne⟩).2 = kT := rfl
    simp only [H, Kr, genH, genPt, p1, p2]
    rw [show X + x - x = X by ring, hc₁, ← hm, hlsq]
    have e1 : A * (y * (1 - y) * (w ^ 2 + r ^ 2)) + b = (w ^ 2 + r ^ 2 + m ^ 2) / (2 * X) - qm := by
      rw [hA, hb]; have := y1.ne'; field_simp; ring
    have e2 : ((1 - y) * m ^ 2 - 2 * (m * (l * w)) + y * (1 - y) * (w ^ 2 + r ^ 2) / (1 - y)) / (2 * X) =
        lcm' X m y (w ^ 2 + r ^ 2) w := by
      unfold lcm'; rw [← hld]; have := y1.ne'; field_simp
    have e3 : y * (1 - y) * (w ^ 2 + r ^ 2) / (y * (1 - y)) = w ^ 2 + r ^ 2 := by have := y1.ne'; field_simp
    rw [e1, e2, e3, sub_add_cancel, show X - lp = (1 - y) * X by rw [hlp]; ring]
    ring
  simp only [hfin, integral_const_mul]
  have hpull : ∀ r : ℝ, (r : ℂ) ^ (-2 * ε) * (C₀ * ∫ w : ℝ, genH (edgeDens nf f) Ker x qm ((a : ℝ) • z ⟨k, F.ne⟩) y r w) =
      C₀ * ((r : ℂ) ^ (-2 * ε) * ∫ w : ℝ, genH (edgeDens nf f) Ker x qm ((a : ℝ) • z ⟨k, F.ne⟩) y r w) := fun r => by ring
  simp only [hpull, integral_const_mul]
  have hpow : (l : ℂ) ^ (-2 * ε) = ((y * (1 - y) : ℝ) : ℂ) ^ (-ε) := by
    rw [← hlsq, sq, ofReal_mul, mul_cpow_ofReal_nonneg hl0.le hl0.le, ← cpow_add _ _ (by exact_mod_cast hl0.ne')]
    congr 1; ring
  rw [hpow, hlsq, ← hy, genIn, genNorm, hC₀, show (2 - 2 * ε - 1 : ℂ) = 1 - 2 * ε by ring,
    show (X - lp) * lp = y * (1 - y) * X ^ 2 by rw [hlp]; ring]
  have hXc : (X : ℂ) ≠ 0 := by exact_mod_cast hX0.ne'
  have hyc : ((y * (1 - y) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hl2.ne'
  have hr : ((Real.pi ^ 2 / (y * (1 - y) * X ^ 2) : ℝ) : ℂ) * ((y * (1 - y) : ℝ) : ℂ) = Real.pi ^ 2 / (X : ℂ) ^ 2 := by
    rw [← ofReal_mul, show Real.pi ^ 2 / (y * (1 - y) * X ^ 2) * (y * (1 - y)) = Real.pi ^ 2 / X ^ 2 by
      have := y1.ne'; field_simp]
    push_cast; rfl
  linear_combination sphereArea (1 - 2 * ε) * RegionReal.loopNorm ε * cst *
    ((y * (1 - y) : ℝ) : ℂ) ^ (-ε) * (∫ r in Ioi (0 : ℝ), (r : ℂ) ^ (-2 * ε) *
      ∫ w : ℝ, genH (edgeDens nf f) Ker x qm ((a : ℝ) • z ⟨k, F.ne⟩) y r w) * hr

end DISFact.NonVac
