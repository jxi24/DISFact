import DISFact.Assembly.NonVacuityVertexVirtAlg

/-!
# [P5.V.1.X6] The transverse integral of the exact virtual vertex cut in the two regions of `l⁺`
-/

namespace DISFact.NonVac

open Complex Filter Set Topology MeasureTheory _root_.DISFact.GE _root_.DISFact.DR _root_.DISFact.RegionReal

/-- **[P5.V.1.X6.d10]** The transverse value of one region, with weight `r` for two denominators and `σ = r/h` for one. -/
noncomputable def virtReg (A B ε : ℂ) (Pp Pm p km Kp Km T lp h s₀ s₁ e₁ b₁ e₂ b₂ c₁ c₂ Δ₁ Δ₂ r σ η : ℝ) : ℂ :=
  r * (Gamma (1 + ε) * virtTau (fun t => virtQ A B ε Pp Pm p km Kp Km T lp h s₀ s₁ e₁ b₁ t + η * I * virtFS A B ε Pp Pm Kp Km)
      c₁ c₂ Δ₁ Δ₂ T η (-1 - ε) +
    Gamma ε * (T / 2 * virtQ2 A B ε Pp Pm p km Kp Km T lp h s₀ s₁ e₁ b₁ * virtTau (fun _ => 1) c₁ c₂ Δ₁ Δ₂ T η (-ε))) +
  Gamma ε * (σ * virtW A B ε Pp Pm p km Kp Km T lp h s₀ s₁ e₁ b₁ e₂ b₂ ((c₂ * T : ℝ) : ℂ) * ((Δ₂ : ℂ) - η * I) ^ (-ε))

/-- **[P5.V.1.X6.3a]** The transverse integral of the numerator over the two denominators, if they are linear in `M`. -/
theorem hasDR_region {nf : ℕ} (K : Kin nf) (hP : K.projectorP.perp = 0) {ε : ℂ} (hε : ε ≠ 0) (hε1 : ‖ε‖ < 1 / 2)
    (p km Kp Km lp h s₀ s₁ e₁ b₁ e₂ b₂ c₁ c₂ Δ₁ Δ₂ r σ : ℝ) {η : ℝ} (hη : 0 < η) (kT : EuclideanSpace ℝ (Fin 2)) {s : ℤ}
    (hs : s = 1 ∨ s = -1) (hh : h ≠ 0) (hr : r = σ * h) (M : EuclideanSpace ℝ (Fin 2) → ℝ → ℂ)
    (hS : ∀ w ρ, ((‖w‖ ^ 2 + ρ ^ 2 : ℝ) : ℂ) = h * M w ρ + s₀ + s₁ * (inner ℝ kT w : ℝ) + η * I)
    (h1 : ∀ w ρ, virtDn (c₁ • kT) w ρ Δ₁ η = h * (M w ρ - (e₁ * (inner ℝ kT w : ℝ) + b₁)))
    (h2 : ∀ w ρ, virtDn (c₂ • kT) w ρ Δ₂ η = h * (M w ρ - (e₂ * (inner ℝ kT w : ℝ) + b₂))) :
    HasDR ε (fun v ρ => (r : ℂ) * (virtNumC K ε ρ ⟨p, km, kT⟩ ⟨Kp, Km, kT⟩ lp ((s : ℝ) • v) (M ((s : ℝ) • v) ρ) /
        (virtDn (c₁ • kT) ((s : ℝ) • v) ρ Δ₁ η * virtDn (c₂ • kT) ((s : ℝ) • v) ρ Δ₂ η)))
      ((Real.pi : ℂ) ^ (-ε) * Real.pi * virtReg (photonSplit (4 - 2 * ε) K.projectorP K.q K.Q K.i).1
        (photonSplit (4 - 2 * ε) K.projectorP K.q K.Q K.i).2 ε K.projectorP.plus K.projectorP.minus p km Kp Km (‖kT‖ ^ 2) lp
          h s₀ s₁ e₁ b₁ e₂ b₂ c₁ c₂ Δ₁ Δ₂ r σ η) := by
  set A := (photonSplit (4 - 2 * ε) K.projectorP K.q K.Q K.i).1
  set B := (photonSplit (4 - 2 * ε) K.projectorP K.q K.Q K.i).2
  set Pp := K.projectorP.plus
  set Pm := K.projectorP.minus
  set T := ‖kT‖ ^ 2 with hT
  have hss : (s : ℝ) * s = 1 := by rcases hs with e | e <;> rw [e] <;> norm_num
  have hns : ‖(s : ℝ) • kT‖ ^ 2 = T := by rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, pow_two (s : ℝ), hss, one_mul]
  have hin : ∀ v, (inner ℝ ((s : ℝ) • kT) v : ℝ) = inner ℝ kT ((s : ℝ) • v) := fun v => by
    rw [real_inner_smul_left, real_inner_smul_right]
  have hD : ∀ (c Δ : ℝ) v ρ, virtDn (c • ((s : ℝ) • kT)) v ρ Δ η = virtDn (c • kT) ((s : ℝ) • v) ρ Δ η := fun c Δ v ρ => by
    have e : (s : ℝ) • v - c • kT = (s : ℝ) • (v - c • ((s : ℝ) • kT)) := by
      rw [smul_sub, smul_comm (s : ℝ) c, smul_smul (s : ℝ) (s : ℝ), hss, one_smul]
    unfold virtDn
    rw [e, norm_smul (s : ℝ), mul_pow, Real.norm_eq_abs, sq_abs, pow_two (s : ℝ), hss, one_mul]
  have hhc : (h : ℂ) ≠ 0 := ofReal_ne_zero.2 hh
  have nD : ∀ (c : EuclideanSpace ℝ (Fin 2)) (Δ : ℝ) w ρ, virtDn c w ρ Δ η ≠ 0 := fun c Δ w ρ e => by
    have := congrArg im e
    simp [virtDn, -ofReal_add, -ofReal_pow] at this
    exact hη.ne' this
  set Q := virtQ A B ε Pp Pm p km Kp Km T lp h s₀ s₁ e₁ b₁ with hQ
  set W := virtW A B ε Pp Pm p km Kp Km T lp h s₀ s₁ e₁ b₁ e₂ b₂ with hW
  set Q2 := virtQ2 A B ε Pp Pm p km Kp Km T lp h s₀ s₁ e₁ b₁ with hQ2
  set FS := virtFS A B ε Pp Pm Kp Km
  have hp : ∀ t, Q t = Q 0 + (Q 1 - Q (-1)) / 2 * t + Q2 * t ^ 2 ∧ W t = W 0 + (W 1 - W 0) * t := fun t =>
    virtQ_poly A B ε Pp Pm p km Kp Km T lp h s₀ s₁ e₁ b₁ e₂ b₂ t
  have H := (hasDR_quad (Q 0 + η * I * FS) ((Q 1 - Q (-1)) / 2) Q2 (W 0 / h) ((W 1 - W 0) / h) (virtF2 A B ε Pp Pm Kp Km / h ^ 2)
    c₁ c₂ Δ₁ Δ₂ hη ((s : ℝ) • kT) hε hε1).lin (hasDR_const ε 0) r 0
  convert H using 1
  · funext v ρ
    rw [virtNumC_eq_virtF K hP, virtF_div A B ε Pp Pm p km Kp Km T lp h s₀ s₁ e₁ b₁ e₂ b₂ η hh (hS _ _) (h1 _ _) (h2 _ _)
      (nD _ _ _ _) (nD _ _ _ _), hD, hD, hin, ← hQ, ← hW, (hp _).1, (hp _).2]
    ring
  · rw [hns]
    have e1 : (fun t : ℝ => Q 0 + η * I * FS + (Q 1 - Q (-1)) / 2 * t + Q2 * t ^ 2) = fun t : ℝ => Q t + η * I * FS := by
      funext t
      rw [(hp t).1]; ring
    have e2 : (σ : ℂ) * W ((c₂ * T : ℝ) : ℂ) = r * (W 0 / h + (W 1 - W 0) / h * ((c₂ * T : ℝ) : ℂ)) := by
      rw [(hp _).2, hr]; push_cast; field_simp
    rw [e1]
    unfold virtReg
    rw [e2]
    ring

/-- **[P5.V.1.X6.d11]** The value of the region `0 < l⁺ < K⁺` (gluon pole), without the common factor. `T = k_T²`. -/
noncomputable def virtL (A B ε : ℂ) (Pp Pm X qm p T lp η : ℝ) : ℂ :=
  virtReg A B ε Pp Pm p (T / (2 * (p - X)) - qm) (p - X) (T / (2 * (p - X))) T lp (2 * lp) 0 0
    (1 / p) (-(lp / p * T + (1 - lp / p) * (T - 2 * p * (T / (2 * (p - X)) - qm))) / (2 * p))
    (1 / (p - X)) (-(lp / (p - X) * T) / (2 * (p - X))) (lp / p) (lp / (p - X))
    (lp / p * (1 - lp / p) * (T - 2 * p * (T / (2 * (p - X)) - qm))) 0 (lp / (2 * p * (p - X))) (1 / (4 * p * (p - X))) η

/-- **[P5.V.1.X6.d12]** The value of the region `K⁺ < l⁺ < k⁺` (quark pole), without the common factor. -/
noncomputable def virtH (A B ε : ℂ) (Pp Pm X qm p T lp η : ℝ) : ℂ :=
  virtReg A B ε Pp Pm p (T / (2 * (p - X)) - qm) (p - X) (T / (2 * (p - X))) T lp (-(2 * (p - lp)))
    (2 * (p - lp) * (T / (2 * (p - X)) - qm) - T) 2
    (1 / p) (-(lp / p * T + (1 - lp / p) * (T - 2 * p * (T / (2 * (p - X)) - qm))) / (2 * p))
    0 (T / (2 * (p - X)) - qm + (1 - (p - lp) / X) * qm) (lp / p) 1
    (lp / p * (1 - lp / p) * (T - 2 * p * (T / (2 * (p - X)) - qm))) ((p - lp) / X * (1 - (p - lp) / X) * (2 * X * qm))
    ((p - lp) / (2 * p * X)) (-(1 / (4 * p * X))) η

variable {nf : ℕ} {Γ : CutGraph nf} {t : Term Γ} {k j : Fin Γ.g.loops} {hc hg : Fin Γ.g.nH} {a s : ℤ} {K : Kin nf} {C : ℂ}
  {dens : LC → ℂ}

/-- **[P5.V.1.X6.d13]** The common factor of the hard loop. -/
noncomputable def virtCom (C ε : ℂ) (D : ℂ) (Kp : ℝ) : ℂ :=
  loopNorm ε * LF.cutFactor Kp * (2 * Real.pi * C * D) * ((Real.pi : ℂ) ^ (-ε) * Real.pi)

/-- **[P5.V.1.X6.3] The `l⁺` integrand of the hard loop in the two regions,** at every `η > 0` and `0 < |ε| < 1/2`. -/
theorem VirtForm.hardPlus_eq (F : VirtForm t k j hc hg a s K C dens) (hP : K.projectorP.perp = 0)
    (z : {i // i ≠ j} → LF.Momentum) {η : ℝ}
    (hη : 0 < η) {ε : ℂ} (hε : ε ≠ 0) (hε1 : ‖ε‖ < 1 / 2) (l₀ : ℝ) {p X lp : ℝ}
    {kT : EuclideanSpace ℝ (Fin 2)} (hpp : a * (z ⟨k, F.one.ne⟩).1 = p) (hkT : (a : ℝ) • (z ⟨k, F.one.ne⟩).2 = kT)
    (hX : K.q.plus = -X) (hX0 : 0 < X) (hK0 : 0 < p - X) (hlp : s * l₀ + t.route.qCoeff hg * K.q.plus = lp) :
    let A := (photonSplit (4 - 2 * ε) K.projectorP K.q K.Q K.i).1
    let B := (photonSplit (4 - 2 * ε) K.projectorP K.q K.Q K.i).2
    let D := dens ⟨p, ‖kT‖ ^ 2 / (2 * (p - X)) - K.q.minus, kT⟩
    (0 < lp → lp < p - X → hardPlusIntegrand radialDimReg t j (Pi.single j 1) z η ε l₀ = virtCom C ε D (p - X) *
        virtL A B ε K.projectorP.plus K.projectorP.minus X K.q.minus p (‖kT‖ ^ 2) lp η) ∧
      (p - X < lp → lp < p → hardPlusIntegrand radialDimReg t j (Pi.single j 1) z η ε l₀ = virtCom C ε D (p - X) *
        virtH A B ε K.projectorP.plus K.projectorP.minus X K.q.minus p (‖kT‖ ^ 2) lp η) := by
  intro A B D
  have hp0 : 0 < p := by linarith
  have hI : ∀ x : ℂ, I * x * (2 * Real.pi * I) = -(2 * Real.pi * x) := fun x => by linear_combination 2 * Real.pi * x * I_sq
  constructor
  · intro h0 h1
    unfold hardPlusIntegrand
    have H := hasDR_region K hP hε hε1 p (‖kT‖ ^ 2 / (2 * (p - X)) - K.q.minus) (p - X) (‖kT‖ ^ 2 / (2 * (p - X))) lp (2 * lp) 0 0
      (1 / p) (-(lp / p * ‖kT‖ ^ 2 + (1 - lp / p) * (‖kT‖ ^ 2 - 2 * p * (‖kT‖ ^ 2 / (2 * (p - X)) - K.q.minus))) / (2 * p))
      (1 / (p - X)) (-(lp / (p - X) * ‖kT‖ ^ 2) / (2 * (p - X))) (lp / p) (lp / (p - X))
      (lp / p * (1 - lp / p) * (‖kT‖ ^ 2 - 2 * p * (‖kT‖ ^ 2 / (2 * (p - X)) - K.q.minus))) 0 (lp / (2 * p * (p - X)))
      (1 / (4 * p * (p - X))) hη kT F.hs (by positivity) (by field_simp; ring)
      (fun w ρ => ((‖w‖ ^ 2 + ρ ^ 2 : ℝ) - η * I) / (2 * lp))
      (fun w ρ => by
        have : (lp : ℂ) ≠ 0 := ofReal_ne_zero.2 h0.ne'
        push_cast; field_simp; ring)
      (fun w ρ => by
        have h2 : (lp : ℂ) ≠ 0 := ofReal_ne_zero.2 h0.ne'
        have h3 : (p : ℂ) ≠ 0 := ofReal_ne_zero.2 hp0.ne'
        have h4 : (p : ℂ) - X ≠ 0 := by rw [← ofReal_sub]; exact ofReal_ne_zero.2 hK0.ne'
        unfold virtDn
        rw [norm_sub_smul_sq, real_inner_comm]
        push_cast; field_simp; ring)
      (fun w ρ => by
        have h2 : (lp : ℂ) ≠ 0 := ofReal_ne_zero.2 h0.ne'
        have h4 : (p : ℂ) - X ≠ 0 := by rw [← ofReal_sub]; exact ofReal_ne_zero.2 hK0.ne'
        unfold virtDn
        rw [norm_sub_smul_sq, real_inner_comm]
        push_cast; field_simp; ring)
    have H2 := (H.lin (hasDR_const ε 1) (loopNorm ε * LF.cutFactor (p - X) * (2 * Real.pi * C * D))
      (loopNorm ε * LF.cutFactor (p - X) * (I * C * D) * (2 * Real.pi * I) *
        ((∏ i, (2 * (virtX p (p - X) lp i : ℂ)))⁻¹ * (if s = 1 then virtA2 K ε ⟨p - X, ‖kT‖ ^ 2 / (2 * (p - X)), kT⟩ else 0)))).2.2
    refine Eq.trans (congrArg _ ?_) (H2.trans ?_)
    · funext v ρ
      have h := F.hardIntegrand_low z hη hε l₀ v ρ hpp hkT hX hX0 hlp h0 h1
      refine h.trans ?_
      simp only [LF.onShellMinus, virtKappa]
      change _ * (I * C * D) * _ * _ = _
      linear_combination (loopNorm ε * LF.cutFactor (p - X) * -(((lp / (2 * p * (p - X)) : ℝ) : ℂ) *
            (virtNumC K ε ρ ⟨p, ‖kT‖ ^ 2 / (2 * (p - X)) - K.q.minus, kT⟩ ⟨p - X, ‖kT‖ ^ 2 / (2 * (p - X)), kT⟩ lp ((s : ℝ) • v)
                (((‖(s : ℝ) • v‖ ^ 2 + ρ ^ 2 : ℝ) - η * I) / (2 * lp)) /
              (virtDn ((lp / p) • kT) ((s : ℝ) • v) ρ (lp / p * (1 - lp / p) *
                (‖kT‖ ^ 2 - 2 * p * (‖kT‖ ^ 2 / (2 * (p - X)) - K.q.minus))) η *
                virtDn ((lp / (p - X)) • kT) ((s : ℝ) • v) ρ 0 η)))) * hI (C * D)
    · unfold virtCom virtL
      ring
  · intro h0 h1
    unfold hardPlusIntegrand
    have hl : 0 < p - lp := sub_pos.2 h1
    have hlc : (p : ℂ) - lp ≠ 0 := by rw [← ofReal_sub]; exact ofReal_ne_zero.2 hl.ne'
    have hXc : (X : ℂ) ≠ 0 := ofReal_ne_zero.2 hX0.ne'
    have h3 : (p : ℂ) ≠ 0 := ofReal_ne_zero.2 hp0.ne'
    have hsq : ∀ w : EuclideanSpace ℝ (Fin 2), ‖kT - w‖ ^ 2 = ‖kT‖ ^ 2 - 2 * inner ℝ kT w + ‖w‖ ^ 2 := fun w => norm_sub_sq_real _ _
    have H := hasDR_region K hP hε hε1 p (‖kT‖ ^ 2 / (2 * (p - X)) - K.q.minus) (p - X) (‖kT‖ ^ 2 / (2 * (p - X))) lp (-(2 * (p - lp)))
      (2 * (p - lp) * (‖kT‖ ^ 2 / (2 * (p - X)) - K.q.minus) - ‖kT‖ ^ 2) 2
      (1 / p) (-(lp / p * ‖kT‖ ^ 2 + (1 - lp / p) * (‖kT‖ ^ 2 - 2 * p * (‖kT‖ ^ 2 / (2 * (p - X)) - K.q.minus))) / (2 * p))
      0 (‖kT‖ ^ 2 / (2 * (p - X)) - K.q.minus + (1 - (p - lp) / X) * K.q.minus) (lp / p) 1
      (lp / p * (1 - lp / p) * (‖kT‖ ^ 2 - 2 * p * (‖kT‖ ^ 2 / (2 * (p - X)) - K.q.minus)))
      ((p - lp) / X * (1 - (p - lp) / X) * (2 * X * K.q.minus)) ((p - lp) / (2 * p * X)) (-(1 / (4 * p * X)))
      hη kT F.hs (neg_ne_zero.2 (by positivity)) (by field_simp; ring)
      (fun w ρ => (‖kT‖ ^ 2 / (2 * (p - X)) - K.q.minus : ℝ) - ((‖kT - w‖ ^ 2 + ρ ^ 2 : ℝ) - η * I) / (2 * (p - lp : ℝ)))
      (fun w ρ => by
        rw [hsq]
        generalize ‖kT‖ ^ 2 / (2 * (p - X)) - K.q.minus = km
        push_cast; field_simp; ring)
      (fun w ρ => by
        unfold virtDn
        rw [norm_sub_smul_sq, real_inner_comm, hsq]
        generalize ‖kT‖ ^ 2 / (2 * (p - X)) - K.q.minus = km
        push_cast; field_simp; ring)
      (fun w ρ => by
        unfold virtDn
        rw [norm_sub_smul_sq, real_inner_comm, hsq]
        generalize ‖kT‖ ^ 2 / (2 * (p - X)) - K.q.minus = km
        push_cast; field_simp; ring)
    have H2 := (H.lin (hasDR_const ε 1) (loopNorm ε * LF.cutFactor (p - X) * (2 * Real.pi * C * D))
      (loopNorm ε * LF.cutFactor (p - X) * (I * C * D) * (2 * Real.pi * I) *
        (-((∏ i, (2 * (virtX p (p - X) lp i : ℂ)))⁻¹ * (if s = 1 then 0 else virtA2 K ε ⟨p - X, ‖kT‖ ^ 2 / (2 * (p - X)), kT⟩))))).2.2
    refine Eq.trans (congrArg _ ?_) (H2.trans ?_)
    · funext v ρ
      have h := F.hardIntegrand_high z hη hε l₀ v ρ hpp hkT hX hK0 hlp h0 h1
      refine h.trans ?_
      simp only [LF.onShellMinus, virtKappa]
      change _ * (I * C * D) * _ * _ = _
      linear_combination (loopNorm ε * LF.cutFactor (p - X) * -((((p - lp) / (2 * p * X) : ℝ) : ℂ) *
            (virtNumC K ε ρ ⟨p, ‖kT‖ ^ 2 / (2 * (p - X)) - K.q.minus, kT⟩ ⟨p - X, ‖kT‖ ^ 2 / (2 * (p - X)), kT⟩ lp ((s : ℝ) • v)
                ((‖kT‖ ^ 2 / (2 * (p - X)) - K.q.minus : ℝ) - ((‖kT - (s : ℝ) • v‖ ^ 2 + ρ ^ 2 : ℝ) - η * I) / (2 * (p - lp : ℝ))) /
              (virtDn ((lp / p) • kT) ((s : ℝ) • v) ρ (lp / p * (1 - lp / p) *
                (‖kT‖ ^ 2 - 2 * p * (‖kT‖ ^ 2 / (2 * (p - X)) - K.q.minus))) η *
                virtDn ((1 : ℝ) • kT) ((s : ℝ) • v) ρ ((p - lp) / X * (1 - (p - lp) / X) * (2 * X * K.q.minus)) η)))) * hI (C * D)
    · unfold virtCom virtH
      ring

end DISFact.NonVac
