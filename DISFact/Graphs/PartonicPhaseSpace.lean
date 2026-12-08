import DISFact.Graphs.PartonicEval
import DISFact.DimReg.EndpointBetaGen

/-! # Two-body phase space under exchange of the cut lines -/

namespace DISFact.PartonicEval

open Set Complex Filter Topology Asymptotics _root_.DISFact.GE

/-- **[G.37.R14.check.ps1]** Reflection interchanges the two endpoint expansions and
preserves the continued integral. -/
theorem endpointRegAny_reflect (g : ℝ → ℂ) (L : ℝ) :
    DR.endpointRegAny (fun y => g (L - y)) L = DR.endpointRegAny g L := by
  let reflect {f : ℝ → ℂ} (D : DR.EndpointData f L) :
      DR.EndpointData (fun y => f (L - y)) L :=
    { L_pos := D.L_pos
      cont := DR.continuousOn_reflect D.cont
      lo := D.hi
      lo_order := D.hi_order
      hi := ⟨D.lo.terms, D.lo.order, by simpa only [sub_sub_cancel] using D.lo.bound⟩
      hi_order := D.lo_order }
  by_cases h : Nonempty (DR.EndpointData g L)
  · obtain ⟨D⟩ := h
    let Dr := reflect D
    rw [DR.endpointRegAny_eq Dr, DR.endpointRegAny_eq D]
    simp [Dr, reflect, DR.endpointReg, DR.irPart, sub_sub_cancel,
      show L - L / 2 = L / 2 by ring, add_comm]
  · have hr : ¬ Nonempty (DR.EndpointData (fun y => g (L - y)) L) := by
      rintro ⟨D⟩
      apply h
      exact ⟨by simpa only [sub_sub_cancel] using reflect D⟩
    simp only [DR.endpointRegAny, dite_eq_right h, dite_eq_right hr]

/-- **[G.37.R14.check.ps2]** Choosing the other cut replaces the plus fraction by
`1 - y`. The squared radius is symmetric, so the phase-space integral is unchanged. -/
theorem twoParticleCut_reflect (Q z : ℝ) (F : ℂ → ℝ → ℝ → ℂ) (ε : ℂ) :
    twoParticleCut Q z (fun e y ρ => F e (1 - y) ρ) ε = twoParticleCut Q z F ε := by
  unfold twoParticleCut
  split_ifs
  · congr 1
    change DR.endpointRegAny _ _ = DR.endpointRegAny _ _
    rw [← endpointRegAny_reflect (fun y =>
      DR.sphereIntegral (FR.transverseDim ε) (Q ^ 2 * (1 - z) / z * (y * (1 - y)))
        (F ε y)) 1]
    congr 1
    funext y
    rw [show (1 - y) * (1 - (1 - y)) = y * (1 - y) by ring]
  · rfl

/-- **[G.37.G9.check.ps3]** Pointwise matching on the open phase space suffices after
the continued sphere integral. -/
theorem twoParticleCut_congr (Q z : ℝ) (F G : ℂ → ℝ → ℝ → ℂ) (ε : ℂ)
    (h : ∀ y ∈ Ioo (0 : ℝ) 1, F ε y (Real.sqrt (Q ^ 2 * (1 - z) / z * (y * (1 - y)))) =
      G ε y (Real.sqrt (Q ^ 2 * (1 - z) / z * (y * (1 - y))))) :
    twoParticleCut Q z F ε = twoParticleCut Q z G ε := by
  unfold twoParticleCut
  split_ifs
  · congr 1
    apply DR.endpointRegAny_congr
    intro y hy
    simp only [DR.sphereIntegral, h y hy]
  · rfl

/-- **[G.37.R14.check.ps6]** A vanishing numerator has zero regulated two-body
phase space, including the endpoint continuation. -/
theorem twoParticleCut_zero (Q z : ℝ) (ε : ℂ) :
    twoParticleCut Q z (fun _ _ _ => 0) ε = 0 := by
  let E : DR.IRExpansion (0 : ℝ → ℂ) :=
    ⟨[], 0, by simpa [DR.powerSum] using
      (show (fun _ : ℝ => (0 : ℂ)) =O[𝓝[>] (0 : ℝ)] (fun r : ℝ => r ^ (0 : ℝ)) from
        isBigO_zero _ _)⟩
  let D : DR.EndpointData (0 : ℝ → ℂ) 1 :=
    ⟨by norm_num, continuous_const.continuousOn, E, by change (-1 : ℝ) < 0; norm_num,
      E, by change (-1 : ℝ) < 0; norm_num⟩
  unfold twoParticleCut
  split_ifs
  · simp only [DR.sphereIntegral, mul_zero, DR.endpointDR]
    change (2 * (Real.pi : ℂ) ^ 2) * DR.endpointRegAny (0 : ℝ → ℂ) 1 = 0
    rw [DR.endpointRegAny_eq D]
    simp [D, E, DR.endpointReg, DR.irPart, DR.powerSum, DR.powerSumIntegral]
  · rfl

/-- **[G.37.R14.check.ps7]** An open-chain candidate without a chain has zero
two-body value for a quark target. -/
theorem disTwoBody_quark_of_openChain_none {nf : ℕ} {Γ : CutGraph nf}
    (t : Term Γ) (f : Fin nf) (hL hR h : Fin Γ.g.nH) (L : FullLoop Γ)
    (c : Fin Γ.g.loops → ℤ) (z : ℝ) (ε : ℂ) (hn : openChain t = none) :
    disTwoBody t (.quark f) hL hR h L c z ε = 0 := by
  simp [disTwoBody, quarkDISNumerator, hn, twoParticleCut_zero]

/-- **[G.37.G9.check.ps7]** A gluon-target candidate without the requisite
fermion cycle has zero two-body value. -/
theorem disTwoBody_gluon_of_fusionCycle_none {nf : ℕ} {Γ : CutGraph nf}
    (t : Term Γ) (hL hR h : Fin Γ.g.nH) (L : FullLoop Γ)
    (c : Fin Γ.g.loops → ℤ) (z : ℝ) (ε : ℂ) (hn : fusionCycle Γ = none) :
    disTwoBody t .gluon hL hR h L c z ε = 0 := by
  simp [disTwoBody, fusionPreIntegrand, hn, twoParticleCut_zero]

/-- **[G.37.R14.check.ps4]** In the massless frame, the two cut plus momenta sum to
`1 - z` and their solved minus momenta sum to the photon minus momentum. -/
theorem twoParticleCut_components {z y : ℝ} (Q : ℝ)
    (hz : z ∈ Ioo (0 : ℝ) 1) (hy : y ∈ Ioo (0 : ℝ) 1) :
    let a := Q ^ 2 * (1 - z) / z * (y * (1 - y))
    y * (1 - z) + (1 - y) * (1 - z) = 1 - z ∧
      a / (2 * (y * (1 - z))) + a / (2 * ((1 - y) * (1 - z))) = Q ^ 2 / (2 * z) := by
  dsimp only
  refine ⟨by ring, ?_⟩
  have hz' : 1 - z ≠ 0 := sub_ne_zero.mpr hz.2.ne'
  have hy' : 1 - y ≠ 0 := sub_ne_zero.mpr hy.2.ne'
  field_simp [hz.1.ne', hz', hy.1.ne', hy']
  ring

/-- **[G.37.R14.check.ps5]** The two coefficients in the shared photon projector
reduce to the massless weights used in [G.37.R8] and [G.37.G7]. -/
theorem photonSplit_F2_massless (d : ℂ) {Q z : ℝ} (hQ : Q ≠ 0) (hz : z ≠ 0)
    (hd : d ≠ 2) :
    photonSplit d (momentum 1) (photonMom 1 0 z Q) Q .F2 =
      (2 * (z : ℂ) / (d - 2), (d - 1) * (8 * (z : ℂ) ^ 3 / (Q : ℂ) ^ 2) / (d - 2)) := by
  have hx : xNachtmann 0 z Q = z := by norm_num [xNachtmann]
  have hQc : (Q : ℂ) ≠ 0 := by exact_mod_cast hQ
  have hzc : (z : ℂ) ≠ 0 := by exact_mod_cast hz
  have hdc : d - 2 ≠ 0 := sub_ne_zero.mpr hd
  simp only [photonSplit, momentum, photonMom, hx, LC.dot, inner_zero_left, mul_zero, zero_mul,
    add_zero, sub_zero, mul_one, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_pow,
    Complex.ofReal_ofNat, Complex.ofReal_zero, Complex.ofReal_one, Prod.mk.injEq]
  constructor <;> field_simp [hQc, hzc, hdc] <;> ring

end DISFact.PartonicEval
