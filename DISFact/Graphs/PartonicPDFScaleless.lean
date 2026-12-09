import DISFact.Graphs.PartonicValues
import DISFact.DimReg.EndpointBetaGen

namespace DISFact.PartonicEval

open _root_.DISFact.GE Filter Topology MeasureTheory

variable {nf : ℕ} {Γ : CutGraph nf}

/-- **[G.38.E12]** The square of a line in the PDF radial scaling. The pinned
plus component stays fixed, the minus component scales quadratically, and
the transverse component scales linearly. -/
theorem pdfLineSquare_scale (p m σ ρ : ℝ) :
    let k : LC := ⟨p, m * ρ ^ 2, EuclideanSpace.single 0 (σ * ρ)⟩
    LC.dot k k = (2 * p * m - σ ^ 2) * ρ ^ 2 := by
  simp [LC.dot, mul_pow]
  ring

/-- **[G.38.E15]** At a collinear pinned point, a base-term propagator has
fixed plus momentum along a radial ray. Its minus and transverse components
are determined by the hard routing slope. -/
theorem pdfPropMom_radial (t : Term Γ) (L : FullLoop Γ) (c : Fin Γ.g.loops → ℤ)
    (h : Fin Γ.g.nH) (lp lm ρ : ℝ) (hl : t.lsub h = MomSub.id Γ)
    (hq : t.kin.q.minus = 0 ∧ t.kin.q.perp = 0)
    (hL : ∀ j, (L j).minus = 0 ∧ (L j).perp = 0) :
    let σ : ℝ := ∑ j, (t.route.loopCoeff h j : ℝ) * (c j : ℝ)
    t.propMom h (hardPoint L c lp lm ρ).loops =
      ⟨(t.propMom h L).plus + σ * lp, σ * lm, EuclideanSpace.single 0 (σ * ρ)⟩ := by
  dsimp only
  simp only [Term.propMom, hl, MomSub.id_apply, hardPoint, lineMomentum, lcAdd, zlin, lcZsmul]
  congr 1
  · simp_rw [mul_add, ← mul_assoc, Finset.sum_add_distrib, ← Finset.sum_mul]
    ring
  · simp_rw [(hL _).1, hq.1, zero_add, mul_zero, add_zero, ← mul_assoc, ← Finset.sum_mul]
  · have hs (a : ℝ) : EuclideanSpace.single (0 : Fin 2) a =
        a • EuclideanSpace.single 0 (1 : ℝ) := by
      ext i
      simp only [PiLp.smul_apply, PiLp.single_apply, smul_eq_mul]
      split <;> simp_all
    simp_rw [(hL _).2, hq.2, zero_add, smul_zero, add_zero, hs ρ,
      hs ((∑ j, (t.route.loopCoeff h j : ℝ) * (c j : ℝ)) * ρ), smul_smul,
      ← mul_assoc, ← Finset.sum_smul, ← Finset.sum_mul]

/-- **[G.38.E16]** The fixed external-state momenta have zero minus and
transverse components when the carrier has no photon momentum in those
components. -/
theorem pdfExternalPoint_collinear (R : MomentumRouting Γ) (q : LC)
    (hq : q.minus = 0 ∧ q.perp = 0) (hL hR : Fin Γ.g.nH) (L : FullLoop Γ)
    (hpoint : externalPoint R q = some (hL, hR, L)) :
    ∀ j, (L j).minus = 0 ∧ (L j).perp = 0 := by
  simp only [externalPoint, Bind.bind, Option.bind_eq_some_iff, Pure.pure, Option.some.injEq,
    Prod.mk.injEq] at hpoint
  obtain ⟨_, _, _, _, k, _, _, _, rfl⟩ := hpoint
  intro j
  simp only [pinExternal]
  by_cases hj : j = k
  · subst j
    simp [Function.update_self, lineMomentum, lcAdd, zlin, lcZsmul, hq.1, hq.2, momentum]
  · simp [Function.update_of_ne hj]

/-- **[G.38.E20]** With collinear external data, the uncut denominator's
invariant on a PDF radial ray is its unit-radius value times `ρ²`. This
applies to the real cut after the on-shell substitution and to the virtual
integrand after the change of minus variable. -/
theorem pdfSqD_scale (t : Term Γ) (L : FullLoop Γ) (c : Fin Γ.g.loops → ℤ)
    (h : Fin Γ.g.nH) (lp m ρ : ℝ) (hl : t.lsub h = MomSub.id Γ)
    (hq : t.kin.q.minus = 0 ∧ t.kin.q.perp = 0)
    (hL : ∀ j, (L j).minus = 0 ∧ (L j).perp = 0) :
    sqD t (hardPoint L c lp (ρ ^ 2 * m) ρ) h =
      (ρ : ℂ) ^ 2 * sqD t (hardPoint L c lp m 1) h := by
  unfold sqD
  simp only [show ∀ lm r, (hardPoint L c lp lm r).lsq = 0 from fun _ _ => rfl,
    Complex.ofReal_zero, mul_zero, add_zero]
  rw [pdfPropMom_radial t L c h lp _ ρ hl hq hL, pdfPropMom_radial t L c h lp m 1 hl hq hL]
  let σ : ℝ := ∑ j, (t.route.loopCoeff h j : ℝ) * (c j : ℝ)
  let p : ℝ := (t.propMom h L).plus + σ * lp
  change (LC.dot ⟨p, σ * (ρ ^ 2 * m), EuclideanSpace.single 0 (σ * ρ)⟩
      ⟨p, σ * (ρ ^ 2 * m), EuclideanSpace.single 0 (σ * ρ)⟩ : ℂ) =
    (ρ : ℂ) ^ 2 * (LC.dot ⟨p, σ * m, EuclideanSpace.single 0 (σ * 1)⟩
      ⟨p, σ * m, EuclideanSpace.single 0 (σ * 1)⟩ : ℂ)
  rw [show σ * (ρ ^ 2 * m) = (σ * m) * ρ ^ 2 by ring]
  rw [pdfLineSquare_scale p (σ * m) σ ρ]
  have hunit := pdfLineSquare_scale p (σ * m) σ 1
  simp only [one_pow, mul_one] at hunit
  rw [mul_one, hunit]
  push_cast
  ring

/-- **[G.38.E13]** A finite boundary limit at unit radius transfers to a
boundary limit at any positive radius when the finite-regulator profiles
obey the radial scaling law. -/
theorem pdfRadialLimit_eq_power (F : ℝ → ℝ → ℂ) (C : ℂ) (k : ℤ)
    (hlim : Tendsto (F 1) (𝓝[>] 0) (𝓝 C))
    (hscale : ∀ ρ > 0, ∀ᶠ η in 𝓝[>] (0 : ℝ),
      F ρ η = (ρ : ℂ) ^ k * F 1 ((ρ ^ 2)⁻¹ * η)) :
    Set.EqOn (fun ρ => limUnder (𝓝[>] 0) (F ρ))
      (fun ρ => C * (ρ : ℂ) ^ (k : ℂ)) (Set.Ioi 0) := by
  intro ρ hρ
  change 0 < ρ at hρ
  have hη : Tendsto (fun η : ℝ => (ρ ^ 2)⁻¹ * η) (𝓝[>] 0) (𝓝[>] 0) := by
    rw [Filter.tendsto_iff_comap, comap_mulLeft_nhdsGT_zero (by positivity : 0 < (ρ ^ 2)⁻¹)]
  have h := (hlim.comp hη).const_mul ((ρ : ℂ) ^ k)
  have h' := h.congr' ((hscale ρ hρ).mono fun _ he => he.symm)
  dsimp only
  rw [h'.limUnder_eq, Complex.cpow_intCast, mul_comm]

/-- **[G.38.E14]** Rescale the virtual minus integral at finite regulator.
The substitution `l⁻ = ρ² u` contributes two powers of the radius, so
an integrand of degree `−4` gives a reduced integral of degree `−2`. -/
theorem pdfVirtualMinus_scale (F : ℝ → ℝ → ℝ → ℂ)
    (hscale : ∀ ρ > 0, ∀ lm η,
      F ρ ((ρ ^ 2) * lm) η = (ρ : ℂ) ^ (-4 : ℤ) * F 1 lm ((ρ ^ 2)⁻¹ * η))
    (ρ η : ℝ) (hρ : 0 < ρ) :
    (∫ lm : ℝ, F ρ lm η) = (ρ : ℂ) ^ (-2 : ℤ) *
      ∫ lm : ℝ, F 1 lm ((ρ ^ 2)⁻¹ * η) := by
  have hsub := Measure.integral_comp_mul_left (fun lm : ℝ => F ρ lm η) (ρ ^ 2)
  simp_rw [hscale ρ hρ, integral_const_mul, abs_of_nonneg (by positivity : 0 ≤ (ρ ^ 2)⁻¹),
    Complex.real_smul] at hsub
  have hρC : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
  have hρ2 : ((ρ : ℂ) ^ 2) ≠ 0 := pow_ne_zero _ hρC
  have hρ4 : ((ρ : ℂ) ^ 4) ≠ 0 := pow_ne_zero _ hρC
  push_cast at hsub
  simp only [zpow_neg] at hsub ⊢
  apply (mul_right_inj' (inv_ne_zero hρ2)).mp
  rw [← hsub]
  field_simp

/-- **[G.38.E17]** The real-cut measurement and its Jacobians preserve
scalelessness once the reduced numerator is a single radial power. -/
theorem pdfReal_eq_zero_of_radial (t : Term Γ) (L : FullLoop Γ)
    (c : Fin Γ.g.loops → ℤ) (w h : Fin Γ.g.nH)
    (num : HardSplit Γ → ℝ → ℂ → ℂ) (z : ℝ) (ε : ℂ)
    (hpower :
      let slope := fun e : Fin Γ.g.nH => ((∑ j, t.route.loopCoeff e j * c j : ℤ) : ℝ)
      let lp := (z - (t.propMom w L).plus) / slope w
      let p0 := t.propMom h L
      let pp := p0.plus + slope h * lp
      0 < pp → slope w ≠ 0 → slope h ≠ 0 →
      ∃ C α : ℂ, Set.EqOn (fun ρ : ℝ =>
        let lm := ((slope h * ρ) ^ 2 / (2 * pp) - p0.minus) / slope h
        limUnder (𝓝[>] (0 : ℝ)) fun η : ℝ => num (hardPoint L c lp lm ρ) η (4 - 2 * ε))
        (fun ρ : ℝ => C * (ρ : ℂ) ^ α) (Set.Ioi 0)) :
    pdfReal radialDimReg t L c w h num z ε = 0 := by
  unfold pdfReal
  dsimp only at hpower ⊢
  split_ifs with hcut
  · obtain ⟨C, α, hρ⟩ := hpower hcut.1 hcut.2.1 hcut.2.2
    rw [radialPDF_scaleless _ C α _ hρ, mul_zero]
  · rfl

/-- **[G.38.E18]** Endpoint continuation of a profile vanishing throughout
the open integration interval is zero. -/
private theorem pdfEndpoint_eq_zero {p : ℂ → ℝ → ℂ} {L : ℝ} {ε : ℂ}
    (h : Set.EqOn (p ε) (fun _ => 0) (Set.Ioo 0 L)) (hL : 0 < L) :
    DR.endpointDR p L ε = 0 := by
  rw [DR.endpointDR, DR.endpointRegAny_congr h]
  unfold DR.endpointRegAny
  split
  · rw [DR.endpointReg_eq_integral _ ⟨half_pos hL, by linarith⟩ (by simp),
      intervalIntegral.integral_zero]
  · rfl

/-- **[G.38.E19]** Vanishing reduced radial profiles give a zero virtual loop.
Only plus momenta inside the integration intervals are needed. The hypothesis
is on the limit taken after the finite-regulator minus integral. -/
theorem virtualLoop_eq_zero_of_radial (t : Term Γ) (L : FullLoop Γ)
    (c : Fin Γ.g.loops → ℤ) (num : HardSplit Γ → ℝ → ℂ → ℂ) (ε : ℂ)
    (hpower :
      let slope := fun h => (∑ j, t.route.loopCoeff h j * c j : ℤ)
      let lines := (List.finRange Γ.g.nH).filter fun h => slope h != 0
      let bps := (lines.map fun h =>
        -(t.propMom h L).plus / (slope h : ℝ)).dedup.insertionSort (· ≤ ·)
      ∀ B ∈ bps.zip bps.tail, ∀ lp ∈ Set.Ioo B.1 B.2,
        ∃ C α : ℂ, Set.EqOn (fun ρ : ℝ =>
          limUnder (𝓝[>] (0 : ℝ)) fun η : ℝ =>
            ∫ lm : ℝ, num (hardPoint L c lp lm ρ) η (4 - 2 * ε))
          (fun ρ : ℝ => C * (ρ : ℂ) ^ α) (Set.Ioi 0)) :
    virtualLoop radialDimReg t L c num ε = 0 := by
  unfold virtualLoop
  dsimp only at hpower ⊢
  apply mul_eq_zero.mpr
  right
  apply List.sum_eq_zero
  intro a ha
  obtain ⟨B, hB, rfl⟩ := List.mem_map.mp ha
  by_cases hBlt : B.1 < B.2
  · apply pdfEndpoint_eq_zero ?_ (sub_pos.mpr hBlt)
    intro x hx
    obtain ⟨hx0, hx1⟩ := hx
    obtain ⟨C, α, hρ⟩ := hpower B hB (B.1 + x) ⟨by linarith, by linarith⟩
    exact radialPDF_scaleless _ C α _ hρ
  · unfold DR.endpointDR DR.endpointRegAny
    rw [dite_eq_right]
    rintro ⟨D⟩
    linarith [D.L_pos]

/-- **[G.38.E24]** A vanishing real profile gives the zero coefficient in
the endpoint-plus representation used for an external fermion. -/
private theorem pdfRealPlusCoeff_eq_zero (p : ℂ → ℝ → ℂ) (ε : ℂ)
    (hp : ∀ e z, p e z = 0) : (⟨DR.endpointDR p 1 ε, p ε, 0⟩ : CoeffFn) = 0 := by
  have hfun : p ε = 0 := funext (hp ε)
  have hδ := pdfEndpoint_eq_zero (p := p) (ε := ε) (fun z _ => hp ε z) one_pos
  rw [hδ, hfun]
  rfl

/-- **[G.38.E21]** Each order-two fermion-PDF graph vanishes in radial
dimensional regularization. The virtual and real contracted-numerator
reductions are TODO (B59). -/
theorem fermionPDFOneLoop_scaleless (th : QCDTheory) (ct : CounterTerms th.nf)
    (a b : Parton th.nf) (Γ : CutGraph th.nf) (μ : ℝ) (ε : ℂ) (horder : Γ.g.gPower = 2) :
    fermionPDFOneLoop th radialDimReg ct a b Γ μ ε = 0 := by
  classical
  unfold fermionPDFOneLoop
  split <;> try rfl
  split <;> try rfl
  dsimp only
  split <;> try rfl
  split <;> try rfl
  split <;> try rfl
  · split <;> try rfl
    change CoeffFn.mk _ 0 0 = CoeffFn.mk 0 0 0
    congr 1
    apply mul_eq_zero.mpr
    right
    apply virtualLoop_eq_zero_of_radial
    sorry
  · cases a
    case' quark | antiquark =>
      apply pdfRealPlusCoeff_eq_zero
      intro e z
    case' gluon =>
      change CoeffFn.mk 0 0 _ = CoeffFn.mk 0 0 0
      congr 1
      funext z
    all_goals
      split <;> try rfl
      apply pdfReal_eq_zero_of_radial
      sorry

/-- **[G.38.E22]** The order-two linear gluon operator on a fermion target
vanishes in radial dimensional regularization. The field-strength tensor
contraction is TODO (B59). -/
theorem linearGluonPDF_scaleless (th : QCDTheory) (ct : CounterTerms th.nf)
    (a : Parton th.nf) (Γ : CutGraph th.nf) (μ : ℝ) (ε : ℂ) (horder : Γ.g.gPower = 2) :
    linearGluonPDF th radialDimReg ct a Γ μ ε = 0 := by
  classical
  unfold linearGluonPDF
  split <;> try rfl
  split <;> try rfl
  dsimp only
  split <;> try rfl
  split <;> try rfl
  change CoeffFn.mk 0 0 _ = CoeffFn.mk 0 0 0
  congr 1
  funext z
  split <;> try rfl
  apply pdfReal_eq_zero_of_radial
  sorry

/-- **[G.38.E23]** Dispatch the per-graph results through [G.38] for
the order-two channels covered by the review. This depends on the B59 TODOs.
The gluon-on-gluon branch is tracked in B44. -/
theorem partonicPDFValue_scaleless (th : QCDTheory) (ct : CounterTerms th.nf)
    (a b : Parton th.nf) (Γ : CutGraph th.nf) (μ : ℝ) (ε : ℂ) (horder : Γ.g.gPower = 2)
    (hchannel : a ≠ .gluon ∨ b ≠ .gluon) :
    partonicPDFValue th radialDimReg ct a b Γ μ ε = 0 := by
  simp only [partonicPDFValue, horder, show (2 : ℕ) ≠ 0 by decide, ite_false, ite_true]
  cases b with
  | quark f => exact fermionPDFOneLoop_scaleless th ct a (.quark f) Γ μ ε horder
  | antiquark f => exact fermionPDFOneLoop_scaleless th ct a (.antiquark f) Γ μ ε horder
  | gluon =>
    cases a with
    | quark f => exact linearGluonPDF_scaleless th ct (.quark f) Γ μ ε horder
    | antiquark f => exact linearGluonPDF_scaleless th ct (.antiquark f) Γ μ ε horder
    | gluon => simp at hchannel

end DISFact.PartonicEval
