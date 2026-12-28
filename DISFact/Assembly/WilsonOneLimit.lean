import DISFact.Assembly.HardKernelRealTopLimit

/-!
# [P4.h12.a1] Comparison of continued limits

Two families whose difference tends to `0` for `η → 0⁺` at `Re ε < 0` have the same continued limit [P0.d41], without
knowing that either limit exists. [P4.h13.reg.c.u.f] is the case in which both limits exist.
-/

namespace DISFact.WilsonOne

open Filter Topology _root_.DISFact.DR

/-- **[P4.h12.a1.a]** One direction of [P4.h12.a1]: a continuation for `w` is one for `v`. -/
theorem isLimCont_of_tendsto_sub {v w : ℝ → ℂ → ℂ} {r : ℝ} (h : ∀ z ∈ Metric.ball (0 : ℂ) r, z.re < 0 →
      Tendsto (fun η => v η z - w η z) (𝓝[>] 0) (𝓝 0)) {G : ℂ → ℂ} {s : ℝ} (hG : IsLimCont w G s) :
    IsLimCont v G (min r s) ∧ IsLimCont w G (min r s) := by
  have h1 : Metric.ball (0 : ℂ) (min r s) ⊆ Metric.ball 0 s := Metric.ball_subset_ball (min_le_right _ _)
  have h2 : Metric.ball (0 : ℂ) (min r s) ⊆ Metric.ball 0 r := Metric.ball_subset_ball (min_le_left _ _)
  have hm : MeromorphicNFOn G (Metric.ball 0 (min r s)) := fun z hz => hG.1 (h1 hz)
  refine ⟨⟨hm, fun z hz hre => ?_⟩, hm, fun z hz hre => hG.2 z (h1 hz) hre⟩
  have := (h z (h2 hz) hre).add (hG.2 z (h1 hz) hre)
  simpa using this

/-- **[P4.h12.a1] Comparison of continued limits:** if `v − w → 0` as `η → 0⁺` at every `Re ε < 0` of a ball, the continued
limits agree in the ball. -/
theorem limCont_eq_of_tendsto_sub {v w : ℝ → ℂ → ℂ} {r : ℝ} (h : ∀ z ∈ Metric.ball (0 : ℂ) r, z.re < 0 →
      Tendsto (fun η => v η z - w η z) (𝓝[>] 0) (𝓝 0)) {ε : ℂ} (hε : ‖ε‖ < r) : limCont v ε = limCont w ε := by
  have h' : ∀ z ∈ Metric.ball (0 : ℂ) r, z.re < 0 → Tendsto (fun η => w η z - v η z) (𝓝[>] 0) (𝓝 0) := fun z hz hre => by
    simpa using (h z hz hre).neg
  by_cases hw : ∃ q : (ℂ → ℂ) × ℝ, ‖ε‖ < q.2 ∧ IsLimCont w q.1 q.2
  · obtain ⟨q, hq, hG⟩ := hw
    obtain ⟨g1, g2⟩ := isLimCont_of_tendsto_sub h hG
    rw [limCont_eq g1 (lt_min hε hq), limCont_eq g2 (lt_min hε hq)]
  · have hv : ¬ ∃ q : (ℂ → ℂ) × ℝ, ‖ε‖ < q.2 ∧ IsLimCont v q.1 q.2 := fun ⟨q, hq, hG⟩ =>
      hw ⟨(q.1, min r q.2), lt_min hε hq, (isLimCont_of_tendsto_sub h' hG).1⟩
    unfold limCont
    rw [dif_neg hv, dif_neg hw]

/-- **[P4.h12.a1.c]** The same with a constant factor, which may be `0`. -/
theorem limCont_eq_mul_of_tendsto_sub {v w : ℝ → ℂ → ℂ} {C : ℂ} {r : ℝ} (h : ∀ z ∈ Metric.ball (0 : ℂ) r, z.re < 0 →
      Tendsto (fun η => v η z - C * w η z) (𝓝[>] 0) (𝓝 0)) {ε : ℂ} (hε : ‖ε‖ < r) : limCont v ε = C * limCont w ε :=
  (limCont_eq_of_tendsto_sub (w := fun η z => C * w η z) h hε).trans
    (OrderTwo.limCont_const_mul (r := r) (fun _ _ _ => .of_forall fun _ => rfl) (mem_ball_zero_iff.2 hε))

end DISFact.WilsonOne
