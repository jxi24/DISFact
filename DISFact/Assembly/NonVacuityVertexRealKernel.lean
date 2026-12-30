import DISFact.Assembly.NonVacuityVertexRealForm
import DISFact.Assembly.NonVacuityVertexRealDom

/-!
# [P5.V.1.X7.6] The kernel of the exact real vertex cut

With both cut lines on shell the pre-integrand depends on `q = (c⁺, c⁻, X, K⁻, s)` only. The numerator is a sum of six real
polynomials with coefficients that depend on `ε`; the two denominators are `S² + iη`, `S² = r²` spacelike, and `s - iη`.
-/

namespace DISFact.NonVac

open Complex Filter Set Topology MeasureTheory _root_.DISFact.GE

/-- **[P5.V.1.X7.d13]** The six numerators, `P = (Pp, Pm)`, `x = -q⁺`, `qm = q⁻`. The first two are the metric photon mode. -/
noncomputable def realN (Pp Pm x qm : ℝ) : Fin 6 → ℝ × ℝ × ℝ × ℝ × ℝ → ℝ
  | 0 => fun q => q.2.2.2.2 / 2 * (q.2.1 - qm) + lkD x qm q.1 q.2.1 * q.2.2.2.1
  | 1 => fun q => (q.2.2.2.2 / 2 - q.2.2.1 * qm + x * q.2.2.2.1) * q.2.1
  | 2 => fun q => lkD x qm q.1 q.2.1 * ((q.2.2.1 * Pm + q.2.2.2.1 * Pp) * Pm - 2 * Pp * Pm * q.2.2.2.1 / 2) +
      q.2.2.2.1 * (Pp * (q.2.1 - qm) + Pm * (q.1 + x)) * (Pp * q.2.1 + Pm * q.1)
  | 3 => fun q => (q.2.2.1 * Pm + q.2.2.2.1 * Pp) * (Pp * (q.2.1 - qm) + Pm * (q.1 + x)) * q.2.1 +
      (q.2.2.2.2 / 2 - q.2.2.1 * qm + x * q.2.2.2.1) * Pm * (Pp * q.2.1 + Pm * q.1)
  | 4 => fun q => (q.2.2.1 * Pm + q.2.2.2.1 * Pp) * (Pp * q.2.1 + Pm * q.1) * (q.2.1 - qm) +
      q.2.2.2.2 / 2 * Pm * (Pp * (q.2.1 - qm) + Pm * (q.1 + x))
  | 5 => fun q => 2 * Pp * Pm * ((q.2.2.2.2 / 2 - q.2.2.1 * qm + x * q.2.2.2.1) * q.2.1 - q.2.2.2.2 / 2 * (q.2.1 - qm))

/-- **[P5.V.1.X7.d14]** Their coefficients, from the weights `A`, `B` of the two photon modes. -/
noncomputable def realCoef (A B ε : ℂ) : Fin 6 → ℂ :=
  ![A * (1 - ε) * ε, -(A * (1 - ε) * (2 + ε)), -(B * (1 - ε)), -(B * ε), B, B * ((1 + ε) / 2)]

/-- **[P5.V.1.X7.d15]** The numerator of the real cut. -/
noncomputable def realNum (Pp Pm x qm : ℝ) (A B ε : ℂ) (q : ℝ × ℝ × ℝ × ℝ × ℝ) : ℂ :=
  ∑ i, realCoef A B ε i * (realN Pp Pm x qm i q : ℂ)

/-- **[P5.V.1.X7.d16]** The virtuality `S²` as a function of the arguments of the kernel. -/
noncomputable def realS (x qm : ℝ) (q : ℝ × ℝ × ℝ × ℝ × ℝ) : ℝ := lkS x qm q.1 q.2.1

/-- **[P5.V.1.X7.d17]** The kernel at `i0 = η` for a numerator `n`. -/
noncomputable def realKer (x qm η : ℝ) (n : ℝ × ℝ × ℝ × ℝ × ℝ → ℂ) (q : ℝ × ℝ × ℝ × ℝ × ℝ) : ℂ :=
  ((realS x qm q : ℂ) + η * I)⁻¹ * ((q.2.2.2.2 : ℂ) - η * I)⁻¹ * n q

variable {Pp Pm x qm η : ℝ}

/-- **[P5.V.1.X7.6a]** The numerators are smooth. -/
theorem contDiff_realN (i : Fin 6) : ContDiff ℝ (↑(⊤ : ℕ∞)) (realN Pp Pm x qm i) := by
  match i with
  | 0 => simp only [realN, lkD]; fun_prop
  | 1 => simp only [realN]; fun_prop
  | 2 => simp only [realN, lkD]; fun_prop
  | 3 => simp only [realN]; fun_prop
  | 4 => simp only [realN]; fun_prop
  | 5 => simp only [realN]; fun_prop

/-- **[P5.V.1.X7.6b]** The full numerator is smooth. -/
theorem contDiff_realNum (A B ε : ℂ) : ContDiff ℝ (↑(⊤ : ℕ∞)) (realNum Pp Pm x qm A B ε) := by
  unfold realNum
  exact ContDiff.sum fun i _ => contDiff_const.mul (ofRealCLM.contDiff.comp (contDiff_realN i))

/-- **[P5.V.1.X7.6g]** The virtuality is smooth. -/
theorem contDiff_realS : ContDiff ℝ (↑(⊤ : ℕ∞)) (realS x qm) := by
  unfold realS lkS; fun_prop

/-- **[P5.V.1.X7.6c]** A real number plus `iη` does not vanish. -/
theorem add_I_ne (hη : η ≠ 0) (S : ℝ) : (S : ℂ) + η * I ≠ 0 ∧ (S : ℂ) - η * I ≠ 0 := by
  constructor <;> intro h <;> exact hη (by simpa using congrArg im h)

/-- **[P5.V.1.X7.6d]** The kernel is smooth for `η > 0`. -/
theorem contDiff_realKer (hη : 0 < η) {n : ℝ × ℝ × ℝ × ℝ × ℝ → ℂ} (hn : ContDiff ℝ (↑(⊤ : ℕ∞)) n) :
    ContDiff ℝ (↑(⊤ : ℕ∞)) (realKer x qm η n) := by
  have h1 : ContDiff ℝ (↑(⊤ : ℕ∞)) fun q : ℝ × ℝ × ℝ × ℝ × ℝ => (realS x qm q : ℂ) + η * I :=
    (ofRealCLM.contDiff.comp contDiff_realS).add contDiff_const
  have h2 : ContDiff ℝ (↑(⊤ : ℕ∞)) fun q : ℝ × ℝ × ℝ × ℝ × ℝ => (q.2.2.2.2 : ℂ) - η * I :=
    (ofRealCLM.contDiff.comp (by fun_prop)).sub contDiff_const
  exact ((h1.inv fun q => (add_I_ne hη.ne' _).1).mul (h2.inv fun q => (add_I_ne hη.ne' _).2)).mul hn

/-- **[P5.V.1.X7.6e]** Bounds of the regulated propagators, uniform in `η`. -/
theorem reg_inv_bound (S η : ℝ) (hS : S ≠ 0) : ‖((S : ℂ) + η * I)⁻¹‖ ≤ |S|⁻¹ ∧ ‖((S : ℂ) - η * I)⁻¹‖ ≤ |S|⁻¹ := by
  have h : ∀ z : ℂ, z.re = S → ‖z⁻¹‖ ≤ |S|⁻¹ := fun z hz => by
    rw [norm_inv]
    exact inv_anti₀ (abs_pos.2 hS) (hz ▸ abs_re_le_norm z)
  exact ⟨h _ (by simp), h _ (by simp)⟩

/-- **[P5.V.1.X7.6f]** The regulated propagators at `η → 0`. -/
theorem tendsto_reg_inv {S : ℝ} (hS : S ≠ 0) :
    Tendsto (fun η : ℝ => ((S : ℂ) + η * I)⁻¹) (𝓝[>] 0) (𝓝 ((S : ℂ)⁻¹)) ∧
      Tendsto (fun η : ℝ => ((S : ℂ) - η * I)⁻¹) (𝓝[>] 0) (𝓝 ((S : ℂ)⁻¹)) := by
  have hS' : (S : ℂ) ≠ 0 := by exact_mod_cast hS
  have h1 : ContinuousAt (fun η : ℝ => ((S : ℂ) + η * I)⁻¹) 0 := ContinuousAt.inv₀ (by fun_prop) (by simpa using hS')
  have h2 : ContinuousAt (fun η : ℝ => ((S : ℂ) - η * I)⁻¹) 0 := ContinuousAt.inv₀ (by fun_prop) (by simpa using hS')
  constructor
  · simpa using h1.tendsto.mono_left nhdsWithin_le_nhds
  · simpa using h2.tendsto.mono_left nhdsWithin_le_nhds

variable {nf : ℕ}

set_option maxHeartbeats 1600000 in
/-- **[P5.V.1.X7.6] The pre-integrand [P5.V.1.X7.d2] with both cut lines on shell** is `virtC` times the density times the kernel. -/
theorem realPre_onShell (K : Kin nf) (f : Fin nf) (hP : K.projectorP = ⟨Pp, Pm, 0⟩) (ε : ℂ) (η : ℝ) :
    OnShellPre (realPre K f) (K.T.treeQuarkDensity f) (realKer x qm η (realNum Pp Pm x qm
      (photonSplit (4 - 2 * ε) K.projectorP K.q K.Q K.i).1 (photonSplit (4 - 2 * ε) K.projectorP K.q K.Q K.i).2 ε))
      x qm (virtC (K.charge f)) ε η := by
  intro ρ X lp W kT u h0 h1 hW
  obtain ⟨V, hV⟩ : ∃ V, V = (‖kT - u‖ ^ 2 + ρ ^ 2) / (2 * (X - lp)) := ⟨_, rfl⟩
  have hV' : ‖kT - u‖ ^ 2 = 2 * (X - lp) * V - ρ ^ 2 := by rw [hV]; field_simp; ring
  have hW' : ‖u‖ ^ 2 = 2 * lp * W - ρ ^ 2 := by rw [hW]; field_simp; ring
  obtain ⟨A, hA⟩ : ∃ A, A = (photonSplit (4 - 2 * ε) K.projectorP K.q K.Q K.i).1 := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = (photonSplit (4 - 2 * ε) K.projectorP K.q K.Q K.i).2 := ⟨_, rfl⟩
  have hi : inner ℝ kT u = (‖kT‖ ^ 2 + ‖u‖ ^ 2 - ‖kT - u‖ ^ 2) / 2 := by rw [norm_sub_sq_real]; ring
  have hi' : inner ℝ u kT = (‖kT‖ ^ 2 + ‖u‖ ^ 2 - ‖kT - u‖ ^ 2) / 2 := by rw [real_inner_comm, hi]
  unfold realPre
  dsimp only
  rw [← hV]
  set r : LC := ⟨X - -x - lp, W + V - qm - W, kT - u⟩ with hr
  set c : LC := ⟨X - lp, V, kT - u⟩ with hc
  have hK' : (⟨X - lp + lp, V + W, kT - u + u⟩ : LC) = ⟨X, W + V, kT⟩ := by
    rw [LC.mk.injEq]; exact ⟨by ring, by ring, by abel⟩
  rw [hK']
  set K' : LC := ⟨X, W + V, kT⟩ with hKd
  obtain ⟨s, hs⟩ : ∃ s, s = 2 * X * (W + V) - ‖kT‖ ^ 2 := ⟨_, rfl⟩
  have e1 : LC.dot r r - ρ ^ 2 = lkS x qm (X - lp) V := by
    simp only [hr, LC.dot, real_inner_self_eq_norm_sq, lkS]; rw [hV']; ring
  have e2 : LC.dot r c - ρ ^ 2 = lkD x qm (X - lp) V := by
    simp only [hr, hc, LC.dot, real_inner_self_eq_norm_sq, lkD]; rw [hV']; ring
  have e3 : LC.dot K' K' = s := by
    simp only [hKd, LC.dot, real_inner_self_eq_norm_sq]; rw [hs]; ring
  have e4 : LC.dot c K' = s / 2 := by
    simp only [hc, hKd, LC.dot, inner_sub_left, real_inner_self_eq_norm_sq]; rw [hi', hV', hW', hs]; ring
  have e4' : LC.dot K' c = s / 2 := by
    simp only [hc, hKd, LC.dot, inner_sub_right, real_inner_self_eq_norm_sq]; rw [hi, hV', hW', hs]; ring
  have e5 : LC.dot K' r = s / 2 - X * qm + x * (W + V) := by
    simp only [hr, hKd, LC.dot, inner_sub_right, real_inner_self_eq_norm_sq]; rw [hi, hV', hW', hs]; ring
  have e6 : LC.dot K' ⟨Pp, Pm, 0⟩ = X * Pm + (W + V) * Pp := by simp only [hKd, LC.dot, inner_zero_right, sub_zero]
  have e7 : LC.dot (⟨Pp, Pm, 0⟩ : LC) r = Pp * (V - qm) + Pm * (X - lp + x) := by
    simp only [hr, LC.dot, inner_zero_left, sub_zero]; ring
  have e8 : LC.dot (⟨Pp, Pm, 0⟩ : LC) c = Pp * V + Pm * (X - lp) := by simp only [hc, LC.dot, inner_zero_left, sub_zero]
  have e9 : LC.dot (⟨Pp, Pm, 0⟩ : LC) ⟨Pp, Pm, 0⟩ = 2 * Pp * Pm := by simp only [LC.dot, inner_zero_left, sub_zero]; ring
  have f1 : ∀ p : ℝ, Model.SM.feynmanDenom true (p : ℂ) η = p + η * I := fun p => by
    simp [Model.SM.feynmanDenom, Chain.i0Sign]
  have f2 : ∀ p : ℝ, Model.SM.feynmanDenom false (p : ℂ) η = p - η * I := fun p => by
    simp [Model.SM.feynmanDenom, Chain.i0Sign, sub_eq_add_neg]
  have m1 : r.minus = V - qm := by rw [hr]; ring
  have m2 : c.minus = V := rfl
  have m3 : K'.minus = W + V := rfl
  have hnum : virtNum K ε (LC.dot r c - ρ ^ 2) K' r c = realNum Pp Pm x qm A B ε (X - lp, V, X, W + V, s) := by
    unfold virtNum virtN1 virtN2 realNum
    rw [← hA, ← hB, hP, e2, e4, e4', e5, e6, e7, e8, e9, m1, m2, m3, Fin.sum_univ_six]
    simp only [realCoef, realN, Matrix.cons_val]
    push_cast
    ring
  rw [hnum, e1, e3, ← hA, ← hB, ← hs, realDen, f1, f2, realKer, realS]
  dsimp only
  rw [div_eq_mul_inv, mul_inv]
  ring

end DISFact.NonVac
