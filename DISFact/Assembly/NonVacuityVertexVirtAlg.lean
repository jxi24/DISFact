import DISFact.Assembly.NonVacuityVertexVirtQuad

/-!
# [P5.V.1.X6] Reduction of the numerator of the exact virtual vertex cut

At the pole both denominators are linear in `l⁻ = M`: `D₁ = h (M - m₁)`, `D₂ = h (M - m₂)`. Division with remainder leaves the
numerator on the triple cut over `D₁ D₂`, a linear numerator over `D₂`, and a constant.
-/

namespace DISFact.NonVac

open Complex Filter Set Topology MeasureTheory _root_.DISFact.GE _root_.DISFact.DR

/-- **[P5.V.1.X6.d3]** The numerator as a polynomial in `t = ⟨k_T, l_T⟩`, `S = l_T² + ρ²`, `M = l⁻`. `A`, `B`: photon projection. -/
noncomputable def virtF (A B ε : ℂ) (Pp Pm p km Kp Km T lp : ℝ) (t S M : ℂ) : ℂ :=
  let rm : ℂ := km - M
  let sm : ℂ := Km - M
  let rs : ℂ := (p - lp) * sm + rm * (Kp - lp) - (T - 2 * t + S)
  let Kr : ℂ := Kp * rm + Km * (p - lp) - (T - t)
  let Ks : ℂ := Kp * sm + Km * (Kp - lp) - (T - t)
  let KP : ℂ := Kp * Pm + Km * Pp
  let Pr : ℂ := Pp * rm + Pm * (p - lp)
  let Ps : ℂ := Pp * sm + Pm * (Kp - lp)
  A * (1 - ε) * (ε * (Ks * rm + rs * Km) - (2 + ε) * (Kr * sm)) -
    B * ((1 - ε) * (rs * (KP * Pm - Pp * Pm * Km) + Km * Pr * Ps) + ε * (KP * Pr * sm + Kr * Pm * Ps) -
      (KP * Ps * rm + Ks * Pm * Pr) - (1 + ε) * (Pp * Pm) * (Kr * sm - Ks * rm))

/-- **[P5.V.1.X6.d4]** The coefficient of `M²`. -/
noncomputable def virtF2 (A B ε : ℂ) (Pp Pm Kp Km : ℝ) : ℂ :=
  A * (1 - ε) * (-2 * Kp) - B * ((1 - ε) * (Km * Pp ^ 2 - (Kp * Pm + Km * Pp) * Pp - Kp * Pm * Pp))

/-- **[P5.V.1.X6.d5]** The coefficient of `S`. -/
noncomputable def virtFS (A B ε : ℂ) (Pp Pm Kp Km : ℝ) : ℂ :=
  -(A * (1 - ε) * (ε * Km)) + B * ((1 - ε) * ((Kp * Pm + Km * Pp) * Pm - Pp * Pm * Km))

/-- **[P5.V.1.X6.2a]** The numerator [P5.V.1.X5.d17] in these variables. -/
theorem virtNumC_eq_virtF {nf : ℕ} (K : Kin nf) (hP : K.projectorP.perp = 0) (ε : ℂ) (ρ p km Kp Km lp : ℝ)
    (kT w : EuclideanSpace ℝ (Fin 2)) (M : ℂ) :
    virtNumC K ε ρ ⟨p, km, kT⟩ ⟨Kp, Km, kT⟩ lp w M =
      virtF (photonSplit (4 - 2 * ε) K.projectorP K.q K.Q K.i).1 (photonSplit (4 - 2 * ε) K.projectorP K.q K.Q K.i).2 ε
        K.projectorP.plus K.projectorP.minus p km Kp Km (‖kT‖ ^ 2) lp (inner ℝ kT w : ℝ) (‖w‖ ^ 2 + ρ ^ 2 : ℝ) M := by
  simp only [virtNumC, virtA1, virtNumL, virtNum, virtN1, virtN2, virtA2, lcSub, LC.dot, virtF, hP, inner_zero_right, inner_zero_left,
    inner_sub_right, inner_sub_left, real_inner_self_eq_norm_sq, real_inner_comm kT w]
  push_cast
  ring

/-- **[P5.V.1.X6.d6]** The numerator with `S = h M + s₀ + s₁ t`, the value of `S` at the pole. -/
noncomputable def virtG (A B ε : ℂ) (Pp Pm p km Kp Km T lp h s₀ s₁ : ℝ) (t M : ℂ) : ℂ :=
  virtF A B ε Pp Pm p km Kp Km T lp t (h * M + s₀ + s₁ * t) M

/-- **[P5.V.1.X6.d7]** The numerator on the triple cut `M = e₁ t + b₁`. -/
noncomputable def virtQ (A B ε : ℂ) (Pp Pm p km Kp Km T lp h s₀ s₁ e₁ b₁ : ℝ) (t : ℂ) : ℂ :=
  virtG A B ε Pp Pm p km Kp Km T lp h s₀ s₁ t (e₁ * t + b₁)

/-- **[P5.V.1.X6.d8]** The numerator over the second denominator. -/
noncomputable def virtW (A B ε : ℂ) (Pp Pm p km Kp Km T lp h s₀ s₁ e₁ b₁ e₂ b₂ : ℝ) (t : ℂ) : ℂ :=
  virtG A B ε Pp Pm p km Kp Km T lp h s₀ s₁ t 1 - virtG A B ε Pp Pm p km Kp Km T lp h s₀ s₁ t 0 - virtF2 A B ε Pp Pm Kp Km +
    virtF2 A B ε Pp Pm Kp Km * ((e₁ * t + b₁) + (e₂ * t + b₂))

/-- **[P5.V.1.X6.d9]** The coefficient of `t²` on the triple cut. -/
noncomputable def virtQ2 (A B ε : ℂ) (Pp Pm p km Kp Km T lp h s₀ s₁ e₁ b₁ : ℝ) : ℂ :=
  (virtQ A B ε Pp Pm p km Kp Km T lp h s₀ s₁ e₁ b₁ 1 + virtQ A B ε Pp Pm p km Kp Km T lp h s₀ s₁ e₁ b₁ (-1)) / 2 -
    virtQ A B ε Pp Pm p km Kp Km T lp h s₀ s₁ e₁ b₁ 0

/-- **[P5.V.1.X6.h9]** The triple cut is quadratic in `t`, the second numerator linear. -/
theorem virtQ_poly (A B ε : ℂ) (Pp Pm p km Kp Km T lp h s₀ s₁ e₁ b₁ e₂ b₂ : ℝ) (t : ℂ) :
    virtQ A B ε Pp Pm p km Kp Km T lp h s₀ s₁ e₁ b₁ t = virtQ A B ε Pp Pm p km Kp Km T lp h s₀ s₁ e₁ b₁ 0 +
        (virtQ A B ε Pp Pm p km Kp Km T lp h s₀ s₁ e₁ b₁ 1 - virtQ A B ε Pp Pm p km Kp Km T lp h s₀ s₁ e₁ b₁ (-1)) / 2 * t +
        virtQ2 A B ε Pp Pm p km Kp Km T lp h s₀ s₁ e₁ b₁ * t ^ 2 ∧
      virtW A B ε Pp Pm p km Kp Km T lp h s₀ s₁ e₁ b₁ e₂ b₂ t = virtW A B ε Pp Pm p km Kp Km T lp h s₀ s₁ e₁ b₁ e₂ b₂ 0 +
        (virtW A B ε Pp Pm p km Kp Km T lp h s₀ s₁ e₁ b₁ e₂ b₂ 1 - virtW A B ε Pp Pm p km Kp Km T lp h s₀ s₁ e₁ b₁ e₂ b₂ 0) * t := by
  constructor
  · simp only [virtQ, virtQ2, virtG, virtF]; ring
  · simp only [virtW, virtG, virtF, virtF2]; ring

/-- **[P5.V.1.X6.2b] Division with remainder.** -/
theorem virtF_div (A B ε : ℂ) (Pp Pm p km Kp Km T lp h s₀ s₁ e₁ b₁ e₂ b₂ η : ℝ) (hh : h ≠ 0) {t S M D₁ D₂ : ℂ}
    (hS : S = h * M + s₀ + s₁ * t + η * I) (h1 : D₁ = h * (M - (e₁ * t + b₁))) (h2 : D₂ = h * (M - (e₂ * t + b₂)))
    (n1 : D₁ ≠ 0) (n2 : D₂ ≠ 0) :
    virtF A B ε Pp Pm p km Kp Km T lp t S M / (D₁ * D₂) =
      (virtQ A B ε Pp Pm p km Kp Km T lp h s₀ s₁ e₁ b₁ t + η * I * virtFS A B ε Pp Pm Kp Km) / (D₁ * D₂) +
        virtW A B ε Pp Pm p km Kp Km T lp h s₀ s₁ e₁ b₁ e₂ b₂ t / h / D₂ + virtF2 A B ε Pp Pm Kp Km / h ^ 2 := by
  have hc : (h : ℂ) ≠ 0 := ofReal_ne_zero.2 hh
  have key : virtF A B ε Pp Pm p km Kp Km T lp t S M =
      virtQ A B ε Pp Pm p km Kp Km T lp h s₀ s₁ e₁ b₁ t + η * I * virtFS A B ε Pp Pm Kp Km +
        (M - (e₁ * t + b₁)) * virtW A B ε Pp Pm p km Kp Km T lp h s₀ s₁ e₁ b₁ e₂ b₂ t +
        virtF2 A B ε Pp Pm Kp Km * ((M - (e₁ * t + b₁)) * (M - (e₂ * t + b₂))) := by
    rw [hS]
    simp only [virtQ, virtW, virtG, virtF, virtF2, virtFS]
    ring
  rw [key]
  have e1 : M - (e₁ * t + b₁) = D₁ / h := by rw [h1]; field_simp
  have e2 : M - (e₂ * t + b₂) = D₂ / h := by rw [h2]; field_simp
  rw [e1, e2]
  field_simp
  try ring

end DISFact.NonVac
