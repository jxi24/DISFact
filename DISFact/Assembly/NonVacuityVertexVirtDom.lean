import DISFact.Assembly.NonVacuityVertexVirtBound
import DISFact.Assembly.NonVacuityStruckReal

/-!
# [P5.V.1.X6] The exact virtual vertex cut: one dominated family in `η` and the limit `η → 0⁺`
-/

namespace DISFact.NonVac

open Complex Filter Set Topology MeasureTheory _root_.DISFact.HardKernelReal

set_option maxHeartbeats 1600000

section Num

variable (A B : ℂ) (Pp Pm X qm : ℝ)

/-- **[P5.V.1.X6.h24]** Joint continuity of the numerators in `(ε, k⁺, 1/k⁺, K⁻, k_T², y, t)`. -/
theorem cont_nums :
    (Continuous fun v : ℂ × ℝ × ℝ × ℝ × ℝ × ℝ × ℂ => virtNL A B Pp Pm X qm v.1 v.2.1 v.2.2.1 v.2.2.2.1 v.2.2.2.2.1 v.2.2.2.2.2.1 v.2.2.2.2.2.2) ∧
    (Continuous fun v : ℂ × ℝ × ℝ × ℝ × ℝ × ℝ × ℂ => virtNL2 A B Pp Pm X qm v.1 v.2.1 v.2.2.1 v.2.2.2.1 v.2.2.2.2.1 v.2.2.2.2.2.1) ∧
    (Continuous fun v : ℂ × ℝ × ℝ × ℝ × ℝ × ℝ × ℂ => virtWL A B Pp Pm X qm v.1 v.2.1 v.2.2.1 v.2.2.2.1 v.2.2.2.2.1 v.2.2.2.2.2.1) ∧
    (Continuous fun v : ℂ × ℝ × ℝ × ℝ × ℝ × ℝ × ℂ => virtNH A B Pp Pm X qm v.1 v.2.1 v.2.2.1 v.2.2.2.1 v.2.2.2.2.1 v.2.2.2.2.2.1 v.2.2.2.2.2.2) ∧
    (Continuous fun v : ℂ × ℝ × ℝ × ℝ × ℝ × ℝ × ℂ => virtNH2 A B Pp Pm X qm v.1 v.2.1 v.2.2.1 v.2.2.2.1 v.2.2.2.2.1 v.2.2.2.2.2.1) ∧
    (Continuous fun v : ℂ × ℝ × ℝ × ℝ × ℝ × ℝ × ℂ => virtWH A B Pp Pm X qm v.1 v.2.1 v.2.2.1 v.2.2.2.1 v.2.2.2.2.1 v.2.2.2.2.2.1) ∧
    Continuous fun v : ℂ × ℝ × ℝ × ℝ × ℝ × ℝ × ℂ => virtFS A B v.1 Pp Pm (v.2.1 - X) v.2.2.2.1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold virtNL; apply continuous_virtQ <;> fun_prop
  · unfold virtNL2; apply continuous_virtQ2 <;> fun_prop
  · unfold virtWL; apply continuous_virtW <;> fun_prop
  · unfold virtNH; apply continuous_virtQ <;> fun_prop
  · unfold virtNH2; apply continuous_virtQ2 <;> fun_prop
  · unfold virtWH; apply continuous_virtW <;> fun_prop
  · apply continuous_virtFS <;> fun_prop

/-- **[P5.V.1.X6.h25]** The numerator of the first region is Lipschitz in `t`. -/
theorem virtNL_sub (ε : ℂ) (p i Km T y : ℝ) (t t' : ℂ) :
    virtNL A B Pp Pm X qm ε p i Km T y t - virtNL A B Pp Pm X qm ε p i Km T y t' = (t - t') *
      ((virtNL A B Pp Pm X qm ε p i Km T y 1 - virtNL A B Pp Pm X qm ε p i Km T y (-1)) / 2 +
        virtNL2 A B Pp Pm X qm ε p i Km T y * (t + t')) := by
  have h := fun t => (virtQ_poly A B ε Pp Pm p (Km - qm) (p - X) Km T ((p - X) * y) (2 * ((p - X) * y)) 0 0 i
    (-((p - X) * y * i * T + (1 - (p - X) * y * i) * (T - 2 * p * (Km - qm))) * i / 2) 0 0 t).1
  have h1 := h t
  have h2 := h t'
  simp only [virtNL, virtNL2]
  rw [h1, h2]; ring

omit A B Pp Pm in
/-- **[P5.V.1.X6.h26a]** A continuous function of these variables is bounded on the support. -/
theorem bound_of_cont {f : ℂ × ℝ × ℝ × ℝ × ℝ × ℝ × ℂ → ℂ} (hf : Continuous f) : ∃ N : ℝ, 0 ≤ N ∧ ∀ ε : ℂ, ‖ε‖ ≤ 1 → ∀ {p T : ℝ},
    VirtSupp X qm p T → ∀ y ∈ Icc (0 : ℝ) 1, ∀ z : ℂ, ‖z‖ ≤ 2 * qm + 1 → ‖f (ε, p, p⁻¹, T / (2 * (p - X)), T, y, z)‖ ≤ N := by
  have hS : IsCompact (Metric.closedBall (0 : ℂ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ Icc 0 X⁻¹ ×ˢ Icc 0 qm ×ˢ Icc 0 (2 * qm) ×ˢ Icc (0 : ℝ) 1 ×ˢ
      Metric.closedBall (0 : ℂ) (2 * qm + 1)) :=
    (isCompact_closedBall _ _).prod (isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod
    (isCompact_Icc.prod (isCompact_closedBall _ _))))))
  obtain ⟨N, hN⟩ := hS.exists_bound_of_continuousOn hf.continuousOn
  refine ⟨max N 0, le_max_right _ _, fun ε hε p T h y hy z hz => (hN _ ?_).trans (le_max_left _ _)⟩
  obtain ⟨hp, hX1, hi, hi', hs, hK, ha, hκ, hκ', hT⟩ := h.facts
  exact ⟨by simpa using hε, ⟨hp.le, h.p1.le⟩, ⟨by linarith, hi'.le⟩, ⟨hK, by linarith⟩, ⟨h.T0, hT⟩, hy, by simpa using hz⟩

/-- **[P5.V.1.X6.h26] All numerators are bounded on the support,** uniformly for `|ε| ≤ 1`. -/
theorem exists_numBound : ∃ N : ℝ, 0 ≤ N ∧ ∀ ε : ℂ, ‖ε‖ ≤ 1 → ∀ {p T : ℝ}, VirtSupp X qm p T → ∀ y ∈ Icc (0 : ℝ) 1, ∀ t : ℝ,
    |t| ≤ 2 * qm →
    ‖virtNL A B Pp Pm X qm ε p p⁻¹ (T / (2 * (p - X))) T y t‖ ≤ N ∧
    ‖virtNL2 A B Pp Pm X qm ε p p⁻¹ (T / (2 * (p - X))) T y‖ ≤ N ∧
    ‖virtWL A B Pp Pm X qm ε p p⁻¹ (T / (2 * (p - X))) T y‖ ≤ N ∧
    ‖virtNH A B Pp Pm X qm ε p p⁻¹ (T / (2 * (p - X))) T y t‖ ≤ N ∧
    ‖virtNH2 A B Pp Pm X qm ε p p⁻¹ (T / (2 * (p - X))) T y‖ ≤ N ∧
    ‖virtWH A B Pp Pm X qm ε p p⁻¹ (T / (2 * (p - X))) T y‖ ≤ N ∧
    ‖virtFS A B ε Pp Pm (p - X) (T / (2 * (p - X)))‖ ≤ N ∧
    ‖(virtNL A B Pp Pm X qm ε p p⁻¹ (T / (2 * (p - X))) T y 1 - virtNL A B Pp Pm X qm ε p p⁻¹ (T / (2 * (p - X))) T y (-1)) / 2‖ ≤ N := by
  obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := cont_nums A B Pp Pm X qm
  obtain ⟨N1, p1, h1⟩ := bound_of_cont X qm c1
  obtain ⟨N2, p2, h2⟩ := bound_of_cont X qm c2
  obtain ⟨N3, p3, h3⟩ := bound_of_cont X qm c3
  obtain ⟨N4, p4, h4⟩ := bound_of_cont X qm c4
  obtain ⟨N5, p5, h5⟩ := bound_of_cont X qm c5
  obtain ⟨N6, p6, h6⟩ := bound_of_cont X qm c6
  obtain ⟨N7, p7, h7⟩ := bound_of_cont X qm c7
  refine ⟨N1 + N2 + N3 + N4 + N5 + N6 + N7, by positivity, fun ε hε p T h y hy t ht => ?_⟩
  have hq := h.q0
  have hz1 : ‖(t : ℂ)‖ ≤ 2 * qm + 1 := by rw [norm_real, Real.norm_eq_abs]; linarith
  have hz2 : ‖(1 : ℂ)‖ ≤ 2 * qm + 1 := by rw [norm_one]; linarith
  have hz3 : ‖(-1 : ℂ)‖ ≤ 2 * qm + 1 := by rw [norm_neg, norm_one]; linarith
  refine ⟨(h1 ε hε h y hy t hz1).trans (by linarith), (h2 ε hε h y hy t hz1).trans (by linarith), (h3 ε hε h y hy t hz1).trans (by linarith),
    (h4 ε hε h y hy t hz1).trans (by linarith), (h5 ε hε h y hy t hz1).trans (by linarith), (h6 ε hε h y hy t hz1).trans (by linarith),
    (h7 ε hε h y hy t hz1).trans (by linarith), ?_⟩
  have a1 := h1 ε hε h y hy 1 hz2
  have a2 := h1 ε hε h y hy (-1) hz3
  have key : ∀ a b : ℂ, ‖a‖ ≤ N1 → ‖b‖ ≤ N1 → ‖(a - b) / 2‖ ≤ N1 := fun a b ha hb => by
    rw [norm_div, show ‖(2 : ℂ)‖ = 2 by simp, div_le_iff₀ two_pos]
    have := norm_sub_le a b
    linarith
  exact (key _ _ a1 a2).trans (by linarith)

end Num

/-- **[P5.V.1.X6.h27]** Both powers of a bracket, at `0 ≤ η ≤ 1` and `|ε| ≤ 1/8`, below one real power. -/
theorem norm_cpow_eta {Δ D η : ℝ} (hΔ : 0 < Δ) (hD : Δ ≤ D) (h0 : 0 ≤ η) (h1 : η ≤ 1) {ε : ℂ} (hε : ‖ε‖ ≤ 1 / 8) :
    ‖((Δ : ℂ) - η * I) ^ (-1 - ε)‖ ≤ Real.exp Real.pi * Δ ^ (-(1 + ε.re)) ∧
      ‖((Δ : ℂ) - η * I) ^ (-ε)‖ ≤ (D + 1) * (Real.exp Real.pi * Δ ^ (-(1 + ε.re))) := by
  have hr := (abs_le.1 (Complex.abs_re_le_norm ε))
  have hi := Complex.abs_im_le_norm ε
  have a : ‖((Δ : ℂ) - η * I) ^ (-1 - ε)‖ ≤ Real.exp Real.pi * Δ ^ (-(1 + ε.re)) := by
    refine (norm_cpow_sub_eta_le hΔ η (s := -1 - ε) (by simp; linarith)).trans ?_
    have e : (-1 - ε).re = -(1 + ε.re) := by simp; ring
    rw [e]
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (Real.rpow_nonneg hΔ.le _)
    have : |(-1 - ε).im| ≤ 1 := by simp; linarith
    nlinarith [Real.pi_pos]
  refine ⟨a, ?_⟩
  have hne : (Δ : ℂ) - η * I ≠ 0 := fun h => hΔ.ne' (by simpa using congrArg re h)
  rw [show -ε = 1 + (-1 - ε) by ring, cpow_add _ _ hne, cpow_one, norm_mul]
  refine mul_le_mul ?_ a (norm_nonneg _) (by linarith)
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, norm_I, mul_one, norm_real, norm_real, Real.norm_of_nonneg hΔ.le, Real.norm_of_nonneg h0]
  linarith

/-- **[P5.V.1.X6.d29]** The measure over `(k⁺, k_T)`, `y`, `τ`. -/
noncomputable def virtMu3 : Measure (LF.Momentum × (ℝ × ℝ)) :=
  volume.prod ((volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioo (0 : ℝ) 1)))

instance : SFinite virtMu3 := by unfold virtMu3; infer_instance

/-- **[P5.V.1.X6.d30]** The weight. -/
noncomputable def virtWt (X qm β : ℝ) (q : LF.Momentum × (ℝ × ℝ)) : ℝ :=
  outDom X qm (13 / 8) q.1 * (virtOm β q.2.1 * virtOm β q.2.2)

/-- **[P5.V.1.X6.h28]** The weight is integrable; `y`, `τ` are in the unit interval almost everywhere. -/
theorem virtWt_facts {X qm β : ℝ} (hq : 0 < qm) (hβ : β < 1) :
    Integrable (virtWt X qm β) virtMu3 ∧ ∀ᵐ q ∂virtMu3, q.2.1 ∈ Ioo (0 : ℝ) 1 ∧ q.2.2 ∈ Ioo (0 : ℝ) 1 := by
  constructor
  · exact (integrable_outDom hq (by norm_num)).mul_prod ((integrable_virtOm hβ).mul_prod (integrable_virtOm hβ))
  · have h1 : ∀ᵐ r ∂((volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioo (0 : ℝ) 1))), r ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 := by
      rw [Measure.prod_restrict]
      exact ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)
    exact (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure LF.Momentum))).ae h1

variable {G : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → ℂ} {M L X qm : ℝ}

/-- **[P5.V.1.X6.h29]** The density on and off the support. -/
theorem dens_supp (hG : StruckDens G M L) (hX : 0 < X) (hq : 0 < qm) (m : LF.Momentum) :
    (VirtSupp X qm m.1 (‖m.2‖ ^ 2) ∧ outDom X qm (13 / 8) m = (m.1 - X) ^ (-(13 / 8) : ℝ) ∧
      ‖G m.1 (‖m.2‖ ^ 2 / (2 * (m.1 - X)) - qm) m.2‖ ≤ L * (qm - ‖m.2‖ ^ 2 / (2 * (m.1 - X)))) ∨
    ((0 < m.1 - X → G m.1 (‖m.2‖ ^ 2 / (2 * (m.1 - X)) - qm) m.2 = 0) ∧ outDom X qm (13 / 8) m = 0) := by
  by_cases h : (0 < m.1 - X ∧ m.1 < 1) ∧ ‖m.2‖ ^ 2 < 2 * (m.1 - X) * qm
  · left
    have hs : VirtSupp X qm m.1 (‖m.2‖ ^ 2) := ⟨hX, hq, h.1.1, h.1.2, by positivity, h.2⟩
    refine ⟨hs, by simp [outDom, h], ?_⟩
    have ha := hs.facts.2.2.2.2.2.2.1
    have hl := hG.lip m.1 (‖m.2‖ ^ 2 / (2 * (m.1 - X)) - qm) 0 m.2
    rw [hG.minus m.1 0 m.2 le_rfl, sub_zero, sub_zero, abs_of_neg (by linarith)] at hl
    linarith
  · right
    refine ⟨fun hK => ?_, by unfold outDom; exact ite_eq_right h⟩
    by_cases hp : m.1 < 1
    · refine hG.minus _ _ _ ?_
      have : ¬ ‖m.2‖ ^ 2 < 2 * (m.1 - X) * qm := fun h' => h ⟨⟨hK, hp⟩, h'⟩
      rw [sub_nonneg, le_div_iff₀ (by linarith)]
      linarith [not_lt.1 this]
    · exact hG.edge _ _ _ (not_lt.1 hp)

end DISFact.NonVac
