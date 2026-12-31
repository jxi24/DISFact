import DISFact.Assembly.NonVacuityVertexVirtLines

/-!
# [P5.V.1.X6] The hard loop of the exact virtual vertex cut on a fixed domain

`l⁺ = K⁺ y` for `l⁺ < K⁺` and `l⁺ = k⁺ - X y` for `l⁺ > K⁺`, `0 < y < 1`. The brackets factorize:
`Δ = τ · (l⁺/k⁺) · virtBL` in the first region and `Δ = virtX1 · y · virtBH` in the second one. Only the first factor `τ` gives a pole.
-/

namespace DISFact.NonVac

open Complex Filter Set Topology MeasureTheory _root_.DISFact.GE _root_.DISFact.DR _root_.DISFact.RegionReal

/-- **[P5.V.1.X6.d16]** Numerator on the triple cut in the first region; `i = 1/k⁺`, `Km = K⁻`, `t` the transverse product. -/
noncomputable def virtNL (A B : ℂ) (Pp Pm X qm : ℝ) (ε : ℂ) (p i Km T y : ℝ) (t : ℂ) : ℂ :=
  virtQ A B ε Pp Pm p (Km - qm) (p - X) Km T ((p - X) * y) (2 * ((p - X) * y)) 0 0 i
    (-((p - X) * y * i * T + (1 - (p - X) * y * i) * (T - 2 * p * (Km - qm))) * i / 2) t

/-- **[P5.V.1.X6.d17]** Its coefficient of `t²`. -/
noncomputable def virtNL2 (A B : ℂ) (Pp Pm X qm : ℝ) (ε : ℂ) (p i Km T y : ℝ) : ℂ :=
  virtQ2 A B ε Pp Pm p (Km - qm) (p - X) Km T ((p - X) * y) (2 * ((p - X) * y)) 0 0 i
    (-((p - X) * y * i * T + (1 - (p - X) * y * i) * (T - 2 * p * (Km - qm))) * i / 2)

/-- **[P5.V.1.X6.d18]** Numerator of the massless tadpole of the first region. -/
noncomputable def virtWL (A B : ℂ) (Pp Pm X qm : ℝ) (ε : ℂ) (p i Km T y : ℝ) : ℂ :=
  virtW A B ε Pp Pm p (Km - qm) (p - X) Km T ((p - X) * y) (2 * ((p - X) * y)) 0 0 i
    (-((p - X) * y * i * T + (1 - (p - X) * y * i) * (T - 2 * p * (Km - qm))) * i / 2) 0 (y * Km) ((y * T : ℝ) : ℂ)

/-- **[P5.V.1.X6.d19]** Numerator on the triple cut in the second region. -/
noncomputable def virtNH (A B : ℂ) (Pp Pm X qm : ℝ) (ε : ℂ) (p i Km T y : ℝ) (t : ℂ) : ℂ :=
  virtQ A B ε Pp Pm p (Km - qm) (p - X) Km T (p - X * y) (-(2 * (X * y))) (2 * (X * y) * (Km - qm) - T) 2 i
    (-((1 - X * y * i) * T + X * y * i * (T - 2 * p * (Km - qm))) * i / 2) t

/-- **[P5.V.1.X6.d20]** Its coefficient of `t²`. -/
noncomputable def virtNH2 (A B : ℂ) (Pp Pm X qm : ℝ) (ε : ℂ) (p i Km T y : ℝ) : ℂ :=
  virtQ2 A B ε Pp Pm p (Km - qm) (p - X) Km T (p - X * y) (-(2 * (X * y))) (2 * (X * y) * (Km - qm) - T) 2 i
    (-((1 - X * y * i) * T + X * y * i * (T - 2 * p * (Km - qm))) * i / 2)

/-- **[P5.V.1.X6.d21]** Numerator of the tadpole of the second region. -/
noncomputable def virtWH (A B : ℂ) (Pp Pm X qm : ℝ) (ε : ℂ) (p i Km T y : ℝ) : ℂ :=
  virtW A B ε Pp Pm p (Km - qm) (p - X) Km T (p - X * y) (-(2 * (X * y))) (2 * (X * y) * (Km - qm) - T) 2 i
    (-((1 - X * y * i) * T + X * y * i * (T - 2 * p * (Km - qm))) * i / 2) 0 (Km - qm + (1 - y) * qm) ((T : ℝ) : ℂ)

/-- **[P5.V.1.X6.d22]** The bracket of the first region without `τ l⁺/k⁺`; `u = l⁺/k⁺`. -/
def virtBL (κ Q2 u y τ : ℝ) : ℝ := (1 - τ * u - (1 - τ) * y) * κ + (1 - τ) * y * Q2

/-- **[P5.V.1.X6.d23]** The bracket of the second region without `x₁ y`; `w = X/k⁺`. -/
def virtBH (κ Q2 w τ : ℝ) : ℝ := τ * w * κ + (1 - τ) * Q2

/-- **[P5.V.1.X6.d24]** The Feynman parameter `x₁` in the second region. -/
def virtX1 (w y τ : ℝ) : ℝ := 1 - τ * (w * y) - (1 - τ) * y

/-- **[P5.V.1.X6.5a] The first region on the unit interval.** -/
theorem virtL_unit (A B ε : ℂ) (Pp Pm : ℝ) {X qm p : ℝ} (hX : 0 < X) (hK : 0 < p - X) (T y η : ℝ) :
    virtL A B ε Pp Pm X qm p T ((p - X) * y) η =
      ((y * p⁻¹ / 2 : ℝ) : ℂ) * (Gamma (1 + ε) * (∫ τ in Ioo (0 : ℝ) 1,
          (virtNL A B Pp Pm X qm ε p p⁻¹ (T / (2 * (p - X))) T y (((τ * ((p - X) * y * p⁻¹) + (1 - τ) * y) * T : ℝ) : ℂ) +
            η * I * virtFS A B ε Pp Pm (p - X) (T / (2 * (p - X)))) *
          (((τ * ((p - X) * y * p⁻¹) * virtBL (T - 2 * p * (T / (2 * (p - X)) - qm)) (2 * X * qm) ((p - X) * y * p⁻¹) y τ : ℝ) : ℂ) -
            η * I) ^ (-1 - ε)) +
        Gamma ε * (T / 2 * virtNL2 A B Pp Pm X qm ε p p⁻¹ (T / (2 * (p - X))) T y * ∫ τ in Ioo (0 : ℝ) 1, 1 *
          (((τ * ((p - X) * y * p⁻¹) * virtBL (T - 2 * p * (T / (2 * (p - X)) - qm)) (2 * X * qm) ((p - X) * y * p⁻¹) y τ : ℝ) : ℂ) -
            η * I) ^ (-ε))) +
      Gamma ε * (((p⁻¹ / (4 * (p - X)) : ℝ) : ℂ) * virtWL A B Pp Pm X qm ε p p⁻¹ (T / (2 * (p - X))) T y * (-(η * I)) ^ (-ε)) := by
  have hp : 0 < p := by linarith
  have hp' := hp.ne'
  have hK' := hK.ne'
  have e1 : (p - X) * y / p = (p - X) * y * p⁻¹ := by ring
  have e2 : (p - X) * y / (p - X) = y := by field_simp
  have e3 : 1 / p = p⁻¹ := one_div p
  have e4 : (p - X) * y / (2 * p * (p - X)) = y * p⁻¹ / 2 := by field_simp
  have e5 : 1 / (4 * p * (p - X)) = p⁻¹ / (4 * (p - X)) := by field_simp
  have e6 : ∀ Z : ℝ, Z / (2 * p) = Z * p⁻¹ / 2 := fun Z => by field_simp
  have hB : ∀ τ : ℝ, τ * ((p - X) * y * p⁻¹ * (1 - (p - X) * y * p⁻¹) * (T - 2 * p * (T / (2 * (p - X)) - qm))) + (1 - τ) * 0 +
      τ * (1 - τ) * ((p - X) * y * p⁻¹ - y) ^ 2 * T =
      τ * ((p - X) * y * p⁻¹) * virtBL (T - 2 * p * (T / (2 * (p - X)) - qm)) (2 * X * qm) ((p - X) * y * p⁻¹) y τ := fun τ => by
    unfold virtBL; field_simp; ring
  have hW : virtW A B ε Pp Pm p (T / (2 * (p - X)) - qm) (p - X) (T / (2 * (p - X))) T ((p - X) * y) (2 * ((p - X) * y)) 0 0 p⁻¹
      (-((p - X) * y * p⁻¹ * T + (1 - (p - X) * y * p⁻¹) * (T - 2 * p * (T / (2 * (p - X)) - qm))) * p⁻¹ / 2)
      (1 / (p - X)) (-(y * T) / (2 * (p - X))) ((y * T : ℝ) : ℂ) =
      virtWL A B Pp Pm X qm ε p p⁻¹ (T / (2 * (p - X))) T y := by
    have h : ((1 / (p - X) : ℝ) : ℂ) * ((y * T : ℝ) : ℂ) + ((-(y * T) / (2 * (p - X)) : ℝ) : ℂ) =
        ((0 : ℝ) : ℂ) * ((y * T : ℝ) : ℂ) + ((y * (T / (2 * (p - X))) : ℝ) : ℂ) := by
      rw [← ofReal_mul, ← ofReal_mul, ← ofReal_add, ← ofReal_add]
      congr 1; field_simp; ring
    unfold virtWL virtW
    rw [h]
  unfold virtL virtReg
  simp only [e1, e2, e3, e4, e5, e6, hW]
  unfold virtTau
  simp only [hB, ofReal_zero, zero_sub]
  unfold virtNL virtNL2
  push_cast
  ring

/-- **[P5.V.1.X6.5b] The second region on the unit interval.** -/
theorem virtH_unit (A B ε : ℂ) (Pp Pm : ℝ) {X qm p : ℝ} (hX : 0 < X) (hK : 0 < p - X) (T y η : ℝ) :
    virtH A B ε Pp Pm X qm p T (p - X * y) η =
      ((y * p⁻¹ / 2 : ℝ) : ℂ) * (Gamma (1 + ε) * (∫ τ in Ioo (0 : ℝ) 1,
          (virtNH A B Pp Pm X qm ε p p⁻¹ (T / (2 * (p - X))) T y (((τ * (1 - X * y * p⁻¹) + (1 - τ) * 1) * T : ℝ) : ℂ) +
            η * I * virtFS A B ε Pp Pm (p - X) (T / (2 * (p - X)))) *
          (((virtX1 (X * p⁻¹) y τ * y * virtBH (T - 2 * p * (T / (2 * (p - X)) - qm)) (2 * X * qm) (X * p⁻¹) τ : ℝ) : ℂ) -
            η * I) ^ (-1 - ε)) +
        Gamma ε * (T / 2 * virtNH2 A B Pp Pm X qm ε p p⁻¹ (T / (2 * (p - X))) T y * ∫ τ in Ioo (0 : ℝ) 1, 1 *
          (((virtX1 (X * p⁻¹) y τ * y * virtBH (T - 2 * p * (T / (2 * (p - X)) - qm)) (2 * X * qm) (X * p⁻¹) τ : ℝ) : ℂ) -
            η * I) ^ (-ε))) -
      Gamma ε * (((p⁻¹ / (4 * X) : ℝ) : ℂ) * virtWH A B Pp Pm X qm ε p p⁻¹ (T / (2 * (p - X))) T y *
        (((y * (1 - y) * (2 * X * qm) : ℝ) : ℂ) - η * I) ^ (-ε)) := by
  have hp : 0 < p := by linarith
  have hp' := hp.ne'
  have hX' := hX.ne'
  have e0 : p - (p - X * y) = X * y := by ring
  have e1 : (p - X * y) / p = 1 - X * y * p⁻¹ := by field_simp
  have e2 : X * y / X = y := by field_simp
  have e3 : 1 / p = p⁻¹ := one_div p
  have e4 : X * y / (2 * p * X) = y * p⁻¹ / 2 := by field_simp
  have e5 : -(1 / (4 * p * X)) = -(p⁻¹ / (4 * X)) := by field_simp
  have e6 : ∀ Z : ℝ, Z / (2 * p) = Z * p⁻¹ / 2 := fun Z => by field_simp
  have e7 : 1 - (1 - X * y * p⁻¹) = X * y * p⁻¹ := by ring
  generalize hkm : T / (2 * (p - X)) = Km
  have hB : ∀ τ : ℝ, 0 < p - X → Km = T / (2 * (p - X)) → τ * ((1 - X * y * p⁻¹) * (X * y * p⁻¹) * (T - 2 * p * (Km - qm))) +
      (1 - τ) * (y * (1 - y) * (2 * X * qm)) + τ * (1 - τ) * ((1 - X * y * p⁻¹) - 1) ^ 2 * T =
      virtX1 (X * p⁻¹) y τ * y * virtBH (T - 2 * p * (Km - qm)) (2 * X * qm) (X * p⁻¹) τ := fun τ h1 h2 => by
    have h3 : T = 2 * (p - X) * Km := by rw [h2]; field_simp
    unfold virtX1 virtBH; rw [h3]; field_simp; ring
  have hB' := fun τ => hB τ hK hkm.symm
  unfold virtH virtReg
  simp only [e0, hkm, e1, e2, e3, e4, e5, e6, e7]
  unfold virtTau
  simp only [hB', one_mul]
  unfold virtNH virtNH2 virtWH
  push_cast
  ring

/-- **[P5.V.1.X6.d25] The integrand** of the exact virtual cut over `(k⁺, k_T, y, τ)`, without `2π² C loopNorm π^{1-ε}`. -/
noncomputable def virtFam (G : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → ℂ) (A B : ℂ) (Pp Pm X qm : ℝ) (ε : ℂ) (η : ℝ)
    (m : LF.Momentum) (y τ : ℝ) : ℂ :=
  let p := m.1
  let T := ‖m.2‖ ^ 2
  let Km := T / (2 * (p - X))
  let κ := T - 2 * p * (Km - qm)
  let ΔL : ℝ := τ * ((p - X) * y * p⁻¹) * virtBL κ (2 * X * qm) ((p - X) * y * p⁻¹) y τ
  let ΔH : ℝ := virtX1 (X * p⁻¹) y τ * y * virtBH κ (2 * X * qm) (X * p⁻¹) τ
  if 0 < p - X then G p (Km - qm) m.2 * (
    ((y * p⁻¹ / 2 : ℝ) : ℂ) * (Gamma (1 + ε) * ((virtNL A B Pp Pm X qm ε p p⁻¹ Km T y (((τ * ((p - X) * y * p⁻¹) + (1 - τ) * y) * T : ℝ) : ℂ) +
        η * I * virtFS A B ε Pp Pm (p - X) Km) * ((ΔL : ℂ) - η * I) ^ (-1 - ε)) +
      Gamma ε * (T / 2 * virtNL2 A B Pp Pm X qm ε p p⁻¹ Km T y * (1 * ((ΔL : ℂ) - η * I) ^ (-ε)))) +
    Gamma ε * (((p⁻¹ / (4 * (p - X)) : ℝ) : ℂ) * virtWL A B Pp Pm X qm ε p p⁻¹ Km T y * (-(η * I)) ^ (-ε)) +
    ((X / (p - X) : ℝ) : ℂ) * (((y * p⁻¹ / 2 : ℝ) : ℂ) * (Gamma (1 + ε) *
        ((virtNH A B Pp Pm X qm ε p p⁻¹ Km T y (((τ * (1 - X * y * p⁻¹) + (1 - τ) * 1) * T : ℝ) : ℂ) +
          η * I * virtFS A B ε Pp Pm (p - X) Km) * ((ΔH : ℂ) - η * I) ^ (-1 - ε)) +
        Gamma ε * (T / 2 * virtNH2 A B Pp Pm X qm ε p p⁻¹ Km T y * (1 * ((ΔH : ℂ) - η * I) ^ (-ε)))) -
      Gamma ε * (((p⁻¹ / (4 * X) : ℝ) : ℂ) * virtWH A B Pp Pm X qm ε p p⁻¹ Km T y *
        (((y * (1 - y) * (2 * X * qm) : ℝ) : ℂ) - η * I) ^ (-ε)))) else 0

/-- **[P5.V.1.X6.h14]** Linearity of the `τ` integral. -/
theorem integral_tau_four {f g u v : ℝ → ℂ} (hf : IntegrableOn f (Ioo 0 1)) (hg : IntegrableOn g (Ioo 0 1)) (hu : IntegrableOn u (Ioo 0 1))
    (hv : IntegrableOn v (Ioo 0 1)) (D a b c d e k l r o : ℂ) :
    ∫ τ in Ioo (0 : ℝ) 1, D * (a * (b * f τ + c * g τ) + d + e * (k * (l * u τ + r * v τ) - o)) =
      D * (a * (b * (∫ τ in Ioo (0 : ℝ) 1, f τ) + c * ∫ τ in Ioo (0 : ℝ) 1, g τ) + d +
        e * (k * (l * (∫ τ in Ioo (0 : ℝ) 1, u τ) + r * ∫ τ in Ioo (0 : ℝ) 1, v τ) - o)) := by
  have hc : ∀ z : ℂ, IntegrableOn (fun _ : ℝ => z) (Ioo (0 : ℝ) 1) := fun z => integrableOn_const (by simp)
  have h1 := (hf.const_mul (D * a * b)).add (hg.const_mul (D * a * c))
  have h2 := (hu.const_mul (D * e * k * l)).add (hv.const_mul (D * e * k * r))
  have h3 := hc (D * (d - e * o))
  have e1 := integral_add (h1.add h2) h3
  have e2 := integral_add h1 h2
  have e3 := integral_add (hf.const_mul (D * a * b)) (hg.const_mul (D * a * c))
  have e4 := integral_add (hu.const_mul (D * e * k * l)) (hv.const_mul (D * e * k * r))
  simp only [Pi.add_apply] at e1 e2 e3 e4
  rw [e2, e3, e4, integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul, setIntegral_const] at e1
  refine Eq.trans (integral_congr_ae (.of_forall fun τ => ?_)) (e1.trans ?_)
  · dsimp only; ring
  · simp; ring

/-- **[P5.V.1.X6.5c]** The hard loop at fixed `(k⁺, k_T)` is the integral of [P5.V.1.X6.d25] over `(y, τ)`. -/
theorem virtHard_eq_fam (G : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → ℂ) (A B ε : ℂ) (Pp Pm : ℝ) {X qm : ℝ} (hX : 0 < X)
    {η : ℝ} (hη : 0 < η) (m : LF.Momentum) :
    ∫ y in Ioo (0 : ℝ) 1, ∫ τ in Ioo (0 : ℝ) 1, virtFam G A B Pp Pm X qm ε η m y τ =
      if 0 < m.1 - X then G m.1 (‖m.2‖ ^ 2 / (2 * (m.1 - X)) - qm) m.2 *
        ((((m.1 - X)⁻¹ : ℝ) : ℂ) * virtHard A B ε Pp Pm X qm m.1 (‖m.2‖ ^ 2) η) else 0 := by
  split_ifs with hK
  swap
  · simp [virtFam, hK]
  obtain ⟨p, v⟩ := m
  dsimp only at hK ⊢
  set T := ‖v‖ ^ 2 with hT
  obtain ⟨cL, cH⟩ := continuous_virtL_virtH A B ε Pp Pm X qm p T hη
  have hs : ∀ Δ : ℝ, ((Δ : ℂ) - η * I) ∈ slitPlane := fun Δ => Or.inr (by rw [sub_im, ofReal_im]; simp [hη.ne'])
  have hint : ∀ {g : ℝ → ℂ} {Δ : ℝ → ℝ} (w : ℂ), Continuous g → Continuous Δ →
      IntegrableOn (fun τ => g τ * ((Δ τ : ℂ) - η * I) ^ w) (Ioo 0 1) := fun {g Δ} w hg hΔ =>
    ((hg.mul (Continuous.cpow (by fun_prop) continuous_const fun τ => hs _)).continuousOn.integrableOn_Icc (a := 0) (b := 1)).mono_set
      Ioo_subset_Icc_self
  have hin : ∀ y : ℝ, ∫ τ in Ioo (0 : ℝ) 1, virtFam G A B Pp Pm X qm ε η (p, v) y τ =
      G p (T / (2 * (p - X)) - qm) v * (virtL A B ε Pp Pm X qm p T ((p - X) * y) η +
        ((X / (p - X) : ℝ) : ℂ) * virtH A B ε Pp Pm X qm p T (p - X * y) η) := fun y => by
    rw [virtL_unit A B ε Pp Pm hX hK, virtH_unit A B ε Pp Pm hX hK]
    unfold virtFam
    simp only [hK, ite_true, ← hT]
    refine Eq.trans ?_ (Eq.trans (integral_tau_four
      (hint (-1 - ε) (g := fun τ => virtNL A B Pp Pm X qm ε p p⁻¹ (T / (2 * (p - X))) T y
          (((τ * ((p - X) * y * p⁻¹) + (1 - τ) * y) * T : ℝ) : ℂ) + η * I * virtFS A B ε Pp Pm (p - X) (T / (2 * (p - X))))
        (Δ := fun τ => τ * ((p - X) * y * p⁻¹) * virtBL (T - 2 * p * (T / (2 * (p - X)) - qm)) (2 * X * qm) ((p - X) * y * p⁻¹) y τ)
        (by unfold virtNL; fun_prop) (by unfold virtBL; fun_prop))
      (hint (-ε) (g := fun _ => 1)
        (Δ := fun τ => τ * ((p - X) * y * p⁻¹) * virtBL (T - 2 * p * (T / (2 * (p - X)) - qm)) (2 * X * qm) ((p - X) * y * p⁻¹) y τ)
        (by fun_prop) (by unfold virtBL; fun_prop))
      (hint (-1 - ε) (g := fun τ => virtNH A B Pp Pm X qm ε p p⁻¹ (T / (2 * (p - X))) T y
          (((τ * (1 - X * y * p⁻¹) + (1 - τ) * 1) * T : ℝ) : ℂ) + η * I * virtFS A B ε Pp Pm (p - X) (T / (2 * (p - X))))
        (Δ := fun τ => virtX1 (X * p⁻¹) y τ * y * virtBH (T - 2 * p * (T / (2 * (p - X)) - qm)) (2 * X * qm) (X * p⁻¹) τ)
        (by unfold virtNH; fun_prop) (by unfold virtX1 virtBH; fun_prop))
      (hint (-ε) (g := fun _ => 1)
        (Δ := fun τ => virtX1 (X * p⁻¹) y τ * y * virtBH (T - 2 * p * (T / (2 * (p - X)) - qm)) (2 * X * qm) (X * p⁻¹) τ)
        (by fun_prop) (by unfold virtX1 virtBH; fun_prop))
      (G p (T / (2 * (p - X)) - qm) v) ((y * p⁻¹ / 2 : ℝ) : ℂ) (Gamma (1 + ε))
      (Gamma ε * (T / 2 * virtNL2 A B Pp Pm X qm ε p p⁻¹ (T / (2 * (p - X))) T y))
      (Gamma ε * (((p⁻¹ / (4 * (p - X)) : ℝ) : ℂ) * virtWL A B Pp Pm X qm ε p p⁻¹ (T / (2 * (p - X))) T y * (-(η * I)) ^ (-ε)))
      ((X / (p - X) : ℝ) : ℂ) ((y * p⁻¹ / 2 : ℝ) : ℂ) (Gamma (1 + ε))
      (Gamma ε * (T / 2 * virtNH2 A B Pp Pm X qm ε p p⁻¹ (T / (2 * (p - X))) T y))
      (Gamma ε * (((p⁻¹ / (4 * X) : ℝ) : ℂ) * virtWH A B Pp Pm X qm ε p p⁻¹ (T / (2 * (p - X))) T y *
        (((y * (1 - y) * (2 * X * qm) : ℝ) : ℂ) - η * I) ^ (-ε)))) ?_)
    · refine integral_congr_ae (.of_forall fun τ => ?_)
      dsimp only
      ring
    · ring
  simp only [hin]
  rw [integral_const_mul]
  congr 1
  have hiL : IntegrableOn (fun y : ℝ => virtL A B ε Pp Pm X qm p T ((p - X) * y) η) (Ioo 0 1) :=
    ((cL.comp (by fun_prop : Continuous fun y : ℝ => (p - X) * y)).continuousOn.integrableOn_Icc (a := 0) (b := 1)).mono_set
      Ioo_subset_Icc_self
  have hiH : IntegrableOn (fun y : ℝ => virtH A B ε Pp Pm X qm p T (p - X * y) η) (Ioo 0 1) :=
    ((cH.comp (by fun_prop : Continuous fun y : ℝ => p - X * y)).continuousOn.integrableOn_Icc (a := 0) (b := 1)).mono_set
      Ioo_subset_Icc_self
  rw [integral_add hiL (hiH.const_mul _), integral_const_mul, ← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one, ← intervalIntegral.integral_of_le zero_le_one]
  have a1 := intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := 1) (fun l => virtL A B ε Pp Pm X qm p T l η) (p - X)
  have a2 := intervalIntegral.smul_integral_comp_sub_mul (a := 0) (b := 1) (fun l => virtH A B ε Pp Pm X qm p T l η) X p
  simp only [mul_zero, mul_one, sub_zero, Complex.real_smul] at a1 a2
  have hKc : (p : ℂ) - X ≠ 0 := by rw [← ofReal_sub]; exact ofReal_ne_zero.2 hK.ne'
  unfold virtHard
  rw [← a1, ← a2]
  push_cast
  field_simp

end DISFact.NonVac
