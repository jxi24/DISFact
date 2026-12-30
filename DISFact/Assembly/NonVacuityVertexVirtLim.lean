import DISFact.Assembly.NonVacuityVertexVirtEta

/-!
# [P5.V.1.X6] The limit `η → 0⁺` of the exact virtual vertex cut: dominated convergence
-/

namespace DISFact.NonVac

open Complex Filter Set Topology MeasureTheory _root_.DISFact.HardKernelReal

set_option maxHeartbeats 1600000

variable {G : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → ℂ} {M L X qm : ℝ}

/-- **[P5.V.1.X6.h35a]** A continuous function of the variables of [P5.V.1.X6.h24] is measurable in `(k⁺, k_T, y, τ)`. -/
theorem meas_comp (X : ℝ) (ε : ℂ) {f : ℂ × ℝ × ℝ × ℝ × ℝ × ℝ × ℂ → ℂ} (hf : Continuous f) {t : LF.Momentum × (ℝ × ℝ) → ℂ}
    (ht : Measurable t) : Measurable fun q : LF.Momentum × (ℝ × ℝ) =>
      f (ε, q.1.1, q.1.1⁻¹, ‖q.1.2‖ ^ 2 / (2 * (q.1.1 - X)), ‖q.1.2‖ ^ 2, q.2.1, t q) := by
  have hp : Measurable fun q : LF.Momentum × (ℝ × ℝ) => q.1.1 := by fun_prop
  have hT : Measurable fun q : LF.Momentum × (ℝ × ℝ) => ‖q.1.2‖ ^ 2 := by fun_prop
  have hd : Measurable fun q : LF.Momentum × (ℝ × ℝ) => 2 * (q.1.1 - X) := by fun_prop
  have hy : Measurable fun q : LF.Momentum × (ℝ × ℝ) => q.2.1 := by fun_prop
  exact hf.measurable.comp (measurable_const.prodMk (hp.prodMk (hp.inv.prodMk ((hT.div hd).prodMk (hT.prodMk (hy.prodMk ht))))))

/-- **[P5.V.1.X6.h35b]** The brackets are measurable. -/
theorem meas_brackets {α : Type*} [MeasurableSpace α] {κ u y τ : α → ℝ} (h1 : Measurable κ) (h2 : Measurable u) (h3 : Measurable y)
    (h4 : Measurable τ) (Q2 : ℝ) :
    (Measurable fun q => virtBL (κ q) Q2 (u q) (y q) (τ q)) ∧ (Measurable fun q => virtBL (κ q) Q2 (u q) (y q) 0) ∧
      Measurable fun q => virtX1 (u q) (y q) (τ q) * y q * virtBH (κ q) Q2 (u q) (τ q) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold virtBL; fun_prop
  · unfold virtBL; fun_prop
  · unfold virtX1 virtBH; fun_prop

/-- **[P5.V.1.X6.h35c]** The virtuality is measurable. -/
theorem meas_kap (X qm : ℝ) :
    Measurable fun q : LF.Momentum × (ℝ × ℝ) => ‖q.1.2‖ ^ 2 - 2 * q.1.1 * (‖q.1.2‖ ^ 2 / (2 * (q.1.1 - X)) - qm) := by
  have hp : Measurable fun q : LF.Momentum × (ℝ × ℝ) => q.1.1 := by fun_prop
  have hT : Measurable fun q : LF.Momentum × (ℝ × ℝ) => ‖q.1.2‖ ^ 2 := by fun_prop
  have hd : Measurable fun q : LF.Momentum × (ℝ × ℝ) => 2 * (q.1.1 - X) := by fun_prop
  exact hT.sub ((hp.const_mul 2).mul ((hT.div hd).sub_const qm))

/-- **[P5.V.1.X6.h35]** The numerators, the brackets and the density are measurable in `(k⁺, k_T, y, τ)`. -/
theorem measurable_parts (hG : StruckDens G M L) (A B : ℂ) (Pp Pm X qm : ℝ) (ε : ℂ) :
    (Measurable fun q : LF.Momentum × (ℝ × ℝ) => G q.1.1 (‖q.1.2‖ ^ 2 / (2 * (q.1.1 - X)) - qm) q.1.2) ∧
    (∀ t : LF.Momentum × (ℝ × ℝ) → ℂ, Measurable t →
      (Measurable fun q : LF.Momentum × (ℝ × ℝ) => virtNL A B Pp Pm X qm ε q.1.1 q.1.1⁻¹ (‖q.1.2‖ ^ 2 / (2 * (q.1.1 - X))) (‖q.1.2‖ ^ 2) q.2.1 (t q)) ∧
      Measurable fun q : LF.Momentum × (ℝ × ℝ) => virtNH A B Pp Pm X qm ε q.1.1 q.1.1⁻¹ (‖q.1.2‖ ^ 2 / (2 * (q.1.1 - X))) (‖q.1.2‖ ^ 2) q.2.1 (t q)) ∧
    (Measurable fun q : LF.Momentum × (ℝ × ℝ) => virtNL2 A B Pp Pm X qm ε q.1.1 q.1.1⁻¹ (‖q.1.2‖ ^ 2 / (2 * (q.1.1 - X))) (‖q.1.2‖ ^ 2) q.2.1) ∧
    (Measurable fun q : LF.Momentum × (ℝ × ℝ) => virtWL A B Pp Pm X qm ε q.1.1 q.1.1⁻¹ (‖q.1.2‖ ^ 2 / (2 * (q.1.1 - X))) (‖q.1.2‖ ^ 2) q.2.1) ∧
    (Measurable fun q : LF.Momentum × (ℝ × ℝ) => virtNH2 A B Pp Pm X qm ε q.1.1 q.1.1⁻¹ (‖q.1.2‖ ^ 2 / (2 * (q.1.1 - X))) (‖q.1.2‖ ^ 2) q.2.1) ∧
    (Measurable fun q : LF.Momentum × (ℝ × ℝ) => virtWH A B Pp Pm X qm ε q.1.1 q.1.1⁻¹ (‖q.1.2‖ ^ 2 / (2 * (q.1.1 - X))) (‖q.1.2‖ ^ 2) q.2.1) ∧
    (Measurable fun q : LF.Momentum × (ℝ × ℝ) => virtFS A B ε Pp Pm (q.1.1 - X) (‖q.1.2‖ ^ 2 / (2 * (q.1.1 - X)))) ∧
    (Measurable fun q : LF.Momentum × (ℝ × ℝ) => q.2.2 * ((q.1.1 - X) * q.2.1 * q.1.1⁻¹) *
      virtBL (‖q.1.2‖ ^ 2 - 2 * q.1.1 * (‖q.1.2‖ ^ 2 / (2 * (q.1.1 - X)) - qm)) (2 * X * qm) ((q.1.1 - X) * q.2.1 * q.1.1⁻¹) q.2.1 q.2.2) ∧
    Measurable fun q : LF.Momentum × (ℝ × ℝ) => virtX1 (X * q.1.1⁻¹) q.2.1 q.2.2 * q.2.1 *
      virtBH (‖q.1.2‖ ^ 2 - 2 * q.1.1 * (‖q.1.2‖ ^ 2 / (2 * (q.1.1 - X)) - qm)) (2 * X * qm) (X * q.1.1⁻¹) q.2.2 := by
  have hp : Measurable fun q : LF.Momentum × (ℝ × ℝ) => q.1.1 := by fun_prop
  have hT : Measurable fun q : LF.Momentum × (ℝ × ℝ) => ‖q.1.2‖ ^ 2 := by fun_prop
  have hd : Measurable fun q : LF.Momentum × (ℝ × ℝ) => 2 * (q.1.1 - X) := by fun_prop
  have hv : Measurable fun q : LF.Momentum × (ℝ × ℝ) => q.1.2 := by fun_prop
  have hu : Measurable fun q : LF.Momentum × (ℝ × ℝ) => q.2.2 * ((q.1.1 - X) * q.2.1 * q.1.1⁻¹) := by fun_prop
  obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := cont_nums A B Pp Pm X qm
  have hy : Measurable fun q : LF.Momentum × (ℝ × ℝ) => q.2.1 := by fun_prop
  have hτ : Measurable fun q : LF.Momentum × (ℝ × ℝ) => q.2.2 := by fun_prop
  have hu' : Measurable fun q : LF.Momentum × (ℝ × ℝ) => (q.1.1 - X) * q.2.1 * q.1.1⁻¹ := by fun_prop
  have m1 := (meas_brackets (meas_kap X qm) hu' hy hτ (2 * X * qm)).1
  have m3 := (meas_brackets (meas_kap X qm) (hp.inv.const_mul X) hy hτ (2 * X * qm)).2.2
  have z : Measurable fun _ : LF.Momentum × (ℝ × ℝ) => (0 : ℂ) := measurable_const
  exact ⟨hG.meas.comp (hp.prodMk (((hT.div hd).sub_const qm).prodMk hv)), fun t ht => ⟨meas_comp X ε c1 ht, meas_comp X ε c4 ht⟩,
    meas_comp X ε c2 z, meas_comp X ε c3 z, meas_comp X ε c5 z, meas_comp X ε c6 z, meas_comp X ε c7 z, hu.mul m1, m3⟩

/-- **[P5.V.1.X6.h36]** The integrand is measurable. -/
theorem measurable_virtFam (hG : StruckDens G M L) (A B : ℂ) (Pp Pm X qm : ℝ) (ε : ℂ) (η : ℝ) :
    Measurable fun q : LF.Momentum × (ℝ × ℝ) => virtFam G A B Pp Pm X qm ε η q.1 q.2.1 q.2.2 := by
  obtain ⟨mg, mN, m2, m3, m5, m6, m7, dL, dH⟩ := measurable_parts hG A B Pp Pm X qm ε
  have n1 := (mN (fun q => (((q.2.2 * ((q.1.1 - X) * q.2.1 * q.1.1⁻¹) + (1 - q.2.2) * q.2.1) * ‖q.1.2‖ ^ 2 : ℝ) : ℂ)) (by fun_prop)).1
  have n4 := (mN (fun q => (((q.2.2 * (1 - X * q.2.1 * q.1.1⁻¹) + (1 - q.2.2) * 1) * ‖q.1.2‖ ^ 2 : ℝ) : ℂ)) (by fun_prop)).2
  have pw : ∀ {Δ : LF.Momentum × (ℝ × ℝ) → ℝ} (w : ℂ), Measurable Δ → Measurable fun q => ((Δ q : ℂ) - η * I) ^ w := fun {Δ} w h =>
    ((measurable_ofReal.comp h).sub_const _).pow_const w
  have hset : MeasurableSet {q : LF.Momentum × (ℝ × ℝ) | 0 < q.1.1 - X} := measurableSet_lt measurable_const (by fun_prop)
  have a1 : Measurable fun q : LF.Momentum × (ℝ × ℝ) => ((q.2.1 * q.1.1⁻¹ / 2 : ℝ) : ℂ) := by fun_prop
  have t2 : Measurable fun q : LF.Momentum × (ℝ × ℝ) => ((‖q.1.2‖ ^ 2 : ℝ) : ℂ) / 2 := by fun_prop
  have b1 : Measurable fun q : LF.Momentum × (ℝ × ℝ) => ((q.1.1⁻¹ / (4 * (q.1.1 - X)) : ℝ) : ℂ) := by fun_prop
  have c1 : Measurable fun q : LF.Momentum × (ℝ × ℝ) => ((X / (q.1.1 - X) : ℝ) : ℂ) := by fun_prop
  have d1 : Measurable fun q : LF.Momentum × (ℝ × ℝ) => ((q.1.1⁻¹ / (4 * X) : ℝ) : ℂ) := by fun_prop
  have dT : Measurable fun q : LF.Momentum × (ℝ × ℝ) => q.2.1 * (1 - q.2.1) * (2 * X * qm) := by fun_prop
  have mF := m7.const_mul ((η : ℂ) * I)
  refine Measurable.ite hset (mg.mul ?_) measurable_const
  exact ((a1.mul ((((n1.add mF).mul (pw (-1 - ε) dL)).const_mul _).add (((t2.mul m2).mul ((pw (-ε) dL).const_mul 1)).const_mul _))).add
    (((b1.mul m3).mul_const _).const_mul _)).add (c1.mul ((a1.mul ((((n4.add mF).mul (pw (-1 - ε) dH)).const_mul _).add
      (((t2.mul m5).mul ((pw (-ε) dH).const_mul 1)).const_mul _))).sub (((d1.mul m6).mul (pw (-ε) dT)).const_mul _)))

/-- **[P5.V.1.X6.h37]** The pointwise limit `η → 0⁺`. -/
theorem tendsto_virtFam (hG : StruckDens G M L) (hX : 0 < X) (hq : 0 < qm) (A B : ℂ) (Pp Pm : ℝ) {ε : ℂ} (hre : ε.re < 0)
    {q : LF.Momentum × (ℝ × ℝ)} (hy : q.2.1 ∈ Ioo (0 : ℝ) 1) (hτ : q.2.2 ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun η : ℝ => virtFam G A B Pp Pm X qm ε η q.1 q.2.1 q.2.2) (𝓝[>] 0) (𝓝 (virtFam G A B Pp Pm X qm ε 0 q.1 q.2.1 q.2.2)) := by
  obtain ⟨m, y, τ⟩ := q
  dsimp only at hy hτ ⊢
  unfold virtFam
  dsimp only
  split_ifs with hK
  swap
  · exact tendsto_const_nhds
  rcases dens_supp hG hX hq m with ⟨h, -, -⟩ | ⟨hd, -⟩
  swap
  · simp only [hd hK, zero_mul]; exact tendsto_const_nhds
  obtain ⟨bL, bH, bT⟩ := h.brackets hy hτ
  have hη : Tendsto (fun η : ℝ => η) (𝓝[>] (0 : ℝ)) (𝓝 0) := nhdsWithin_le_nhds
  have hηc : Tendsto (fun η : ℝ => (η : ℂ) * I) (𝓝[>] (0 : ℝ)) (𝓝 (((0 : ℝ) : ℂ) * I)) :=
    ((continuous_ofReal.tendsto 0).comp hη).mul_const I
  have pw : ∀ {Δ : ℝ} (w : ℂ), 0 < Δ → Tendsto (fun η : ℝ => ((Δ : ℂ) - η * I) ^ w) (𝓝[>] (0 : ℝ))
      (𝓝 (((Δ : ℂ) - ((0 : ℝ) : ℂ) * I) ^ w)) := fun {Δ} w hΔ =>
    (tendsto_const_nhds.sub hηc).cpow tendsto_const_nhds (by simpa using hΔ)
  have pz : Tendsto (fun η : ℝ => (-((η : ℂ) * I)) ^ (-ε)) (𝓝[>] (0 : ℝ)) (𝓝 ((-(((0 : ℝ) : ℂ) * I)) ^ (-ε))) := by
    have hc : ContinuousAt (fun z : ℂ => z ^ (-ε)) (-(((0 : ℝ) : ℂ) * I)) :=
      continuousAt_cpow_const_of_re_pos (Or.inl (by simp)) (by simpa using hre)
    exact hc.tendsto.comp hηc.neg
  have c := fun z : ℂ => tendsto_const_nhds (x := z) (f := 𝓝[>] (0 : ℝ))
  have mF := hηc.mul (c (virtFS A B ε Pp Pm (m.1 - X) (‖m.2‖ ^ 2 / (2 * (m.1 - X)))))
  exact (c _).mul ((((c _).mul (((c _).mul (((c _).add mF).mul (pw (-1 - ε) bL.1))).add ((c _).mul ((c _).mul ((c 1).mul (pw (-ε) bL.1)))))).add
    ((c _).mul ((c _).mul pz))).add ((c _).mul (((c _).mul (((c _).mul (((c _).add mF).mul (pw (-1 - ε) bH.1))).add
      ((c _).mul ((c _).mul ((c 1).mul (pw (-ε) bH.1)))))).sub ((c _).mul ((c _).mul (pw (-ε) bT.1))))))

/-- **[P5.V.1.X6.6] The limit `η → 0⁺` of the outer integral** of the exact virtual cut for `-1/8 ≤ Re ε < 0`: the integral of
[P5.V.1.X6.d25] at `η = 0`, which converges absolutely. -/
theorem tendsto_virtOuter (hG : StruckDens G M L) (hL : 0 ≤ L) (hX : 0 < X) (hq : 0 < qm) (A B : ℂ) (Pp Pm : ℝ) {ε : ℂ}
    (hε : ‖ε‖ ≤ 1 / 8) (hre : ε.re < 0) :
    Tendsto (fun η : ℝ => ∫ m : LF.Momentum, if 0 < m.1 - X then G m.1 (‖m.2‖ ^ 2 / (2 * (m.1 - X)) - qm) m.2 *
        ((((m.1 - X)⁻¹ : ℝ) : ℂ) * virtHard A B ε Pp Pm X qm m.1 (‖m.2‖ ^ 2) η) else 0) (𝓝[>] 0)
      (𝓝 (∫ q, virtFam G A B Pp Pm X qm ε 0 q.1 q.2.1 q.2.2 ∂virtMu3)) ∧
    ∀ η ∈ Icc (0 : ℝ) 1, Integrable (fun q : LF.Momentum × (ℝ × ℝ) => virtFam G A B Pp Pm X qm ε η q.1 q.2.1 q.2.2) virtMu3 := by
  obtain ⟨C, β, hβ, hb⟩ := virtFam_bound hG hL hX hq A B Pp Pm hε hre
  obtain ⟨hw, hae⟩ := virtWt_facts (X := X) hq hβ
  have hms := fun η => (measurable_virtFam hG A B Pp Pm X qm ε η).aestronglyMeasurable (μ := virtMu3)
  have hint : ∀ η ∈ Icc (0 : ℝ) 1,
      Integrable (fun q : LF.Momentum × (ℝ × ℝ) => virtFam G A B Pp Pm X qm ε η q.1 q.2.1 q.2.2) virtMu3 := fun η hη =>
    (hw.const_mul C).mono' (hms η) (hae.mono fun q hq' => hb η hη q hq'.1 hq'.2)
  refine ⟨?_, hint⟩
  have hlim := tendsto_integral_filter_of_dominated_convergence (μ := virtMu3) (l := 𝓝[>] (0 : ℝ))
    (F := fun η q => virtFam G A B Pp Pm X qm ε η q.1 q.2.1 q.2.2) (f := fun q => virtFam G A B Pp Pm X qm ε 0 q.1 q.2.1 q.2.2)
    (fun q => C * virtWt X qm β q) (Eventually.of_forall hms)
    (by
      filter_upwards [Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with η hη
      exact hae.mono fun q hq' => hb η ⟨hη.1.le, hη.2⟩ q hq'.1 hq'.2)
    (hw.const_mul C) (hae.mono fun q hq' => tendsto_virtFam hG hX hq A B Pp Pm hre hq'.1 hq'.2)
  refine hlim.congr' ?_
  filter_upwards [Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with η hη
  have hi := hint η ⟨hη.1.le, hη.2⟩
  unfold virtMu3 at hi ⊢
  rw [integral_prod _ hi]
  refine integral_congr_ae (hi.prod_right_ae.mono fun m hm => ?_)
  dsimp only
  rw [integral_prod _ hm, ← virtHard_eq_fam G A B ε Pp Pm hX hη.1 m]

end DISFact.NonVac
