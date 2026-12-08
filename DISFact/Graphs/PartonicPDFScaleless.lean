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

/-- **[G.38.E25]** The evaluator's boundary limit of a function without a
limit is a single junk value, the same for every such function and filter. -/
theorem limUnder_eq_of_not_tendsto {F G : ℝ → ℂ} {l l' : Filter ℝ}
    (hF : ¬∃ x, Tendsto F l (𝓝 x)) (hG : ¬∃ x, Tendsto G l' (𝓝 x)) :
    limUnder l F = limUnder l' G := by
  unfold limUnder lim
  congr 1
  funext x
  exact propext ⟨fun h => (hF ⟨x, h⟩).elim, fun h => (hG ⟨x, h⟩).elim⟩

/-- **[G.38.E26]** A regulated profile that differs by a vanishing amount from
a family obeying the radial scaling law has a single-power boundary limit.
When the limit does not exist, the profile is the constant junk value
[G.38.E25], again a single power. -/
theorem pdfRadialLimit_single_power (G F : ℝ → ℝ → ℂ) (k : ℤ)
    (hscale : ∀ ρ > 0, ∀ᶠ η in 𝓝[>] (0 : ℝ),
      F ρ η = (ρ : ℂ) ^ k * F 1 ((ρ ^ 2)⁻¹ * η))
    (hclose : ∀ ρ > 0, Tendsto (fun η => G ρ η - F ρ η) (𝓝[>] 0) (𝓝 0)) :
    ∃ C α : ℂ, Set.EqOn (fun ρ => limUnder (𝓝[>] (0 : ℝ)) (G ρ))
      (fun ρ => C * (ρ : ℂ) ^ α) (Set.Ioi 0) := by
  by_cases hex : ∃ C, Tendsto (F 1) (𝓝[>] 0) (𝓝 C)
  · obtain ⟨C, hC⟩ := hex
    refine ⟨C, k, fun ρ hρ => ?_⟩
    change 0 < ρ at hρ
    have hη : Tendsto (fun η : ℝ => (ρ ^ 2)⁻¹ * η) (𝓝[>] 0) (𝓝[>] 0) := by
      rw [Filter.tendsto_iff_comap, comap_mulLeft_nhdsGT_zero (by positivity : 0 < (ρ ^ 2)⁻¹)]
    have hF : Tendsto (F ρ) (𝓝[>] 0) (𝓝 ((ρ : ℂ) ^ k * C)) :=
      ((hC.comp hη).const_mul ((ρ : ℂ) ^ k)).congr' ((hscale ρ hρ).mono fun _ he => he.symm)
    have hG : Tendsto (G ρ) (𝓝[>] 0) (𝓝 ((ρ : ℂ) ^ k * C)) := by
      simpa using (hclose ρ hρ).add hF
    dsimp only
    rw [hG.limUnder_eq, Complex.cpow_intCast, mul_comm]
  · refine ⟨limUnder (𝓝[>] (0 : ℝ)) (G 1), 0, fun ρ hρ => ?_⟩
    change 0 < ρ at hρ
    have hnot : ∀ r > (0 : ℝ), ¬∃ x, Tendsto (G r) (𝓝[>] 0) (𝓝 x) := by
      rintro r hr ⟨x, hx⟩
      apply hex
      have hF : Tendsto (F r) (𝓝[>] 0) (𝓝 x) := by
        simpa using hx.sub (hclose r hr)
      have hη : Tendsto (fun η : ℝ => r ^ 2 * η) (𝓝[>] 0) (𝓝[>] 0) := by
        rw [Filter.tendsto_iff_comap, comap_mulLeft_nhdsGT_zero (by positivity : 0 < r ^ 2)]
      have hr' : ((r : ℂ) ^ k) ≠ 0 := zpow_ne_zero _ (by exact_mod_cast hr.ne')
      refine ⟨((r : ℂ) ^ k)⁻¹ * x, ((hF.comp hη).const_mul ((r : ℂ) ^ k)⁻¹).congr' ?_⟩
      filter_upwards [hη.eventually (hscale r hr)] with η he
      simp only [Function.comp_apply] at he ⊢
      rw [he, inv_mul_cancel_left₀ hr', inv_mul_cancel_left₀ (by positivity : r ^ 2 ≠ 0)]
    simp only [Complex.cpow_zero, mul_one]
    exact limUnder_eq_of_not_tendsto (hnot ρ hρ) (hnot 1 one_pos)

/-- **[G.38.E27]** Radial scaling of a PDF numerator on the ray
`l⁻ = ρ² m` at fixed `l⁺ = lp`: a finite-regulator family with the
radial scaling law of degree `k` that the numerator approaches as the
regulator vanishes. The regulator of the comparison family is free, so
Wilson denominators with fixed `n·k` may be compared after their limit. -/
def PDFNumScaling (num : HardSplit Γ → ℝ → ℂ → ℂ) (L : FullLoop Γ)
    (c : Fin Γ.g.loops → ℤ) (lp m : ℝ) (d : ℂ) : Prop :=
  ∃ (F : ℝ → ℝ → ℂ) (k : ℤ),
    (∀ ρ > 0, ∀ᶠ η in 𝓝[>] (0 : ℝ), F ρ η = (ρ : ℂ) ^ k * F 1 ((ρ ^ 2)⁻¹ * η)) ∧
    ∀ ρ > 0, Tendsto (fun η => num (hardPoint L c lp (ρ ^ 2 * m) ρ) η d - F ρ η)
      (𝓝[>] 0) (𝓝 0)

/-- **[G.38.E28]** Virtual analogue of [G.38.E27]: a finite-regulator
integrand family with the degree `−4` law of [G.38.E14] whose minus
integral the numerator's minus integral approaches. -/
def PDFVirtualScaling (num : HardSplit Γ → ℝ → ℂ → ℂ) (L : FullLoop Γ)
    (c : Fin Γ.g.loops → ℤ) (lp : ℝ) (d : ℂ) : Prop :=
  ∃ F : ℝ → ℝ → ℝ → ℂ,
    (∀ ρ > 0, ∀ lm η,
      F ρ ((ρ ^ 2) * lm) η = (ρ : ℂ) ^ (-4 : ℤ) * F 1 lm ((ρ ^ 2)⁻¹ * η)) ∧
    ∀ ρ > 0, Tendsto (fun η => (∫ lm : ℝ, num (hardPoint L c lp lm ρ) η d) -
      ∫ lm : ℝ, F ρ lm η) (𝓝[>] 0) (𝓝 0)

/-- **[G.38.E29]** A virtual numerator with [G.38.E28] has a single-power
reduced profile, the form needed by [G.38.E19]. -/
theorem pdfVirtual_single_power (num : HardSplit Γ → ℝ → ℂ → ℂ) (L : FullLoop Γ)
    (c : Fin Γ.g.loops → ℤ) (lp : ℝ) (d : ℂ) (hs : PDFVirtualScaling num L c lp d) :
    ∃ C α : ℂ, Set.EqOn (fun ρ : ℝ =>
      limUnder (𝓝[>] (0 : ℝ)) fun η : ℝ => ∫ lm : ℝ, num (hardPoint L c lp lm ρ) η d)
      (fun ρ : ℝ => C * (ρ : ℂ) ^ α) (Set.Ioi 0) := by
  obtain ⟨F, hF, hclose⟩ := hs
  refine pdfRadialLimit_single_power _ (fun ρ η => ∫ lm : ℝ, F ρ lm η) (-2) ?_ hclose
  intro ρ hρ
  exact Eventually.of_forall fun η => pdfVirtualMinus_scale F hF ρ η hρ

/-- **[G.38.E30]** A real numerator with [G.38.E27] on the on-shell ray has
a single-power reduced profile, the form needed by [G.38.E17]. The cut
line's minus momentum at the pinned point vanishes. -/
theorem pdfReal_single_power (num : HardSplit Γ → ℝ → ℂ → ℂ) (L : FullLoop Γ)
    (c : Fin Γ.g.loops → ℤ) (lp s pp p0m : ℝ) (d : ℂ) (hs0 : s ≠ 0) (hp0 : p0m = 0)
    (hscale : PDFNumScaling num L c lp (s / (2 * pp)) d) :
    ∃ C α : ℂ, Set.EqOn (fun ρ : ℝ =>
      let lm := ((s * ρ) ^ 2 / (2 * pp) - p0m) / s
      limUnder (𝓝[>] (0 : ℝ)) fun η : ℝ => num (hardPoint L c lp lm ρ) η d)
      (fun ρ : ℝ => C * (ρ : ℂ) ^ α) (Set.Ioi 0) := by
  obtain ⟨F, k, hF, hclose⟩ := hscale
  have hlm : ∀ ρ : ℝ, ((s * ρ) ^ 2 / (2 * pp) - p0m) / s = ρ ^ 2 * (s / (2 * pp)) := by
    intro ρ
    rw [hp0, sub_zero, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]
    linear_combination (ρ ^ 2 * s * (2 * pp)⁻¹) * mul_inv_cancel₀ hs0
  simp only [hlm]
  exact pdfRadialLimit_single_power _ F k hF hclose

/-- **[G.38.E31]** With collinear external data and no momentum substitution,
a line momentum at the pinned point has zero minus component. -/
theorem pdfPropMom_minus_zero (t : Term Γ) (L : FullLoop Γ) (h : Fin Γ.g.nH)
    (hl : t.lsub h = MomSub.id Γ) (hq : t.kin.q.minus = 0 ∧ t.kin.q.perp = 0)
    (hL : ∀ j, (L j).minus = 0 ∧ (L j).perp = 0) :
    (t.propMom h L).minus = 0 := by
  have h0 := congrArg LC.minus (pdfPropMom_radial t L 0 h 0 0 0 hl hq hL)
  have hp : (hardPoint L 0 0 0 0).loops = L := by
    funext j
    simp [hardPoint, lcAdd, lcZsmul]
  simpa [hp] using h0

/-- **[G.38.E32]** A PDF term built from `Term.base` with zero Bjorken `x`
has photon momentum with zero minus and transverse components. -/
theorem pdfBase_q_collinear (k : Kin nf) (R : MomentumRouting Γ) (hx : k.x = 0) :
    (Term.base k R).kin.q.minus = 0 ∧ (Term.base k R).kin.q.perp = 0 := by
  simp [Term.base, Kin.q, photonMom, xNachtmann, hx]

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
    intro slope lines bps B _ lp _
    apply pdfVirtual_single_power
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
      intro slope lp p0 pp _ _ hh
      apply pdfReal_single_power _ _ _ _ _ _ _ _ hh
      case hp0 =>
        exact pdfPropMom_minus_zero _ _ _ rfl (pdfBase_q_collinear _ _ rfl)
          (pdfExternalPoint_collinear _ _ (pdfBase_q_collinear _ _ rfl) _ _ _ (by assumption))
      case hscale => sorry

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
  intro slope lp p0 pp _ _ hh
  apply pdfReal_single_power _ _ _ _ _ _ _ _ hh
  case hp0 =>
    exact pdfPropMom_minus_zero _ _ _ rfl (pdfBase_q_collinear _ _ rfl)
      (pdfExternalPoint_collinear _ _ (pdfBase_q_collinear _ _ rfl) _ _ _ (by assumption))
  case hscale => sorry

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
