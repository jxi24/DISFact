import DISFact.Graphs.PartonicValues
import DISFact.Graphs.BoostScaling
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

/-- **[G.38.E62]** The line momentum on the PDF ray has fixed plus component
and transforms by a degree-one boost. Its unit-radius value cannot be the
Wilson direction, including when the routing slope is zero. -/
theorem pdfPropMom_boost {ρ : ℝ} (hρ : ρ ≠ 0) (t : Term Γ) (L : FullLoop Γ)
    (c : Fin Γ.g.loops → ℤ) (h : Fin Γ.g.nH) (lp m : ℝ) (hl : t.lsub h = MomSub.id Γ)
    (hq : t.kin.q.minus = 0 ∧ t.kin.q.perp = 0)
    (hL : ∀ j, (L j).minus = 0 ∧ (L j).perp = 0) :
    let k₁ := t.propMom h (hardPoint L c lp m 1).loops
    let kρ := t.propMom h (hardPoint L c lp (ρ ^ 2 * m) ρ).loops
    cvec kρ = (ρ : ℂ) • Chain.boostV (ρ : ℂ) (cvec k₁) ∧
      cvec k₁ ≠ cvec wilsonDir ∧ kρ.plus = k₁.plus := by
  dsimp only
  rw [pdfPropMom_radial t L c h lp _ ρ hl hq hL, pdfPropMom_radial t L c h lp m 1 hl hq hL]
  let σ : ℝ := ∑ j, (t.route.loopCoeff h j : ℝ) * (c j : ℝ)
  let p : ℝ := (t.propMom h L).plus + σ * lp
  change cvec ⟨p, σ * (ρ ^ 2 * m), EuclideanSpace.single 0 (σ * ρ)⟩ =
      (ρ : ℂ) • Chain.boostV (ρ : ℂ) (cvec ⟨p, σ * m, EuclideanSpace.single 0 (σ * 1)⟩) ∧
    cvec ⟨p, σ * m, EuclideanSpace.single 0 (σ * 1)⟩ ≠ cvec wilsonDir ∧ p = p
  simp only [mul_one, and_true]
  refine ⟨?_, cvec_ne_wilsonDir _ ?_⟩
  · simpa only [mul_one] using cvec_ray_scale hρ p m σ
  · by_cases hσ : σ = 0
    · left
      simp [hσ]
    · right
      simpa using hσ

/-- **[G.38.E63]** At fixed nonzero plus momentum the Wilson denominator is
nonzero at regulator zero, so the eikonal propagator is continuous there. -/
theorem eikonalProp_continuousAt_zero (left : Bool) {p : ℝ} (hp : p ≠ 0) :
    ContinuousAt (Model.SM.eikonalProp left p) 0 := by
  have hc : (p : ℂ) ≠ 0 := by exact_mod_cast hp
  unfold Model.SM.eikonalProp
  have hden : Continuous (fun η : ℝ =>
      (p : ℂ) + ((Chain.i0Sign left * η : ℝ) : ℂ) * Complex.I) :=
    continuous_const.add
      ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).mul continuous_const)
  exact continuousAt_const.div₀ hden.continuousAt (by simpa using hc)

/-- **[G.38.E63]** At fixed plus momenta, a finite product of uncut Wilson
propagators is continuous in the regulator at zero when every denominator
has nonzero plus momentum. -/
theorem eikLinesD_continuousAt_zero (t : Term Γ) (H : HardSplit Γ)
    (hn : ∀ h : Fin Γ.g.nH, h < Γ.g.pair h → Γ.g.field h = .eikonal →
      Canon.isCut Γ h = false →
      (t.propMom (if eikNear h then h else Γ.g.pair h) H.loops).plus ≠ 0) :
    ContinuousAt (eikLinesD t H) 0 := by
  unfold eikLinesD
  apply tendsto_finsetProd
  intro h hh
  obtain ⟨hlt, hf⟩ := (Finset.mem_filter.mp hh).2
  by_cases hc : Canon.isCut Γ h = true
  · simp [hc]
  · have hfalse : Canon.isCut Γ h = false := by simpa using hc
    simp only [hfalse, Bool.false_eq_true, ite_false, dot_wilsonDir]
    exact eikonalProp_continuousAt_zero _ (hn h hlt (by simpa using hf) hfalse)

/-- **[G.38.E63]** The zero-regulator Wilson product is nonzero when all
uncut Wilson lines carry nonzero plus momentum. -/
theorem eikLinesD_zero_ne_zero (t : Term Γ) (H : HardSplit Γ)
    (hn : ∀ h : Fin Γ.g.nH, h < Γ.g.pair h → Γ.g.field h = .eikonal →
      Canon.isCut Γ h = false →
      (t.propMom (if eikNear h then h else Γ.g.pair h) H.loops).plus ≠ 0) :
    eikLinesD t H 0 ≠ 0 := by
  unfold eikLinesD
  apply Finset.prod_ne_zero_iff.mpr
  intro h hh
  obtain ⟨hlt, hf⟩ := (Finset.mem_filter.mp hh).2
  by_cases hc : Canon.isCut Γ h = true
  · simp [hc]
  · have hfalse : Canon.isCut Γ h = false := by simpa using hc
    have hp := hn h hlt (by simpa using hf) hfalse
    simp only [hfalse, Bool.false_eq_true, ite_false, dot_wilsonDir, Model.SM.eikonalProp,
      mul_zero, Complex.ofReal_zero, zero_mul, add_zero]
    have hc : Chain.sideConj (Γ.side (Γ.g.vtx h)) Complex.I ≠ 0 := by
      cases Γ.side (Γ.g.vtx h) <;> simp [Chain.sideConj, Complex.I_ne_zero]
    exact div_ne_zero hc (by exact_mod_cast hp)

/-- **[G.38.E63]** The Wilson-line product is constant along each ray at
fixed regulator because it depends only on plus momenta. -/
theorem eikLinesD_ray (t : Term Γ) (L : FullLoop Γ) (c : Fin Γ.g.loops → ℤ)
    (lp m ρ η : ℝ) (hl : ∀ h, t.lsub h = MomSub.id Γ)
    (hq : t.kin.q.minus = 0 ∧ t.kin.q.perp = 0)
    (hL : ∀ j, (L j).minus = 0 ∧ (L j).perp = 0) :
    eikLinesD t (hardPoint L c lp m ρ) η =
      eikLinesD t (hardPoint L c lp 0 1) η := by
  have hplus (h : Fin Γ.g.nH) :
      (t.propMom h (hardPoint L c lp m ρ).loops).plus =
        (t.propMom h (hardPoint L c lp 0 1).loops).plus := by
    rw [pdfPropMom_radial t L c h lp m ρ (hl h) hq hL,
      pdfPropMom_radial t L c h lp 0 1 (hl h) hq hL]
  simp only [eikLinesD, dot_wilsonDir, hplus]

/-- **[G.38.E66]** The colour factor [GE.E25] depends only on the colour
coordinates of the index assignment. -/
private theorem colorFactorD_congr_color (t : Term Γ) (σ τ : Assign Γ)
    (h : ∀ e, (σ e).2 = (τ e).2) : colorFactorD t σ = colorFactorD t τ := by
  simp only [colorFactorD, h]

/-- **[G.38.E66]** Transpose two spin labels where the species carries a
four-component spin index. -/
private def spinSwap (i j : Fin 4) : (f : FieldKind nf) → Equiv.Perm f.spinIdx
  | .quark _ | .antiquark _ | .gluon => Equiv.swap i j
  | .ghost | .antighost | .eikonal => Equiv.refl _

/-- **[G.38.E66]** The spin coordinate of a quark, antiquark or gluon
transforms by the corresponding permutation in `Fin 4`. -/
private theorem spin4_spinSwap (i j : Fin 4) (f : FieldKind nf) (x : f.spinIdx)
    (hf : f = .gluon ∨ ∃ q, f = .quark q ∨ f = .antiquark q) :
    spin4 f (spinSwap i j f x) = Equiv.swap i j (spin4 f x) := by
  rcases hf with rfl | ⟨q, rfl | rfl⟩ <;> rfl

/-- **[G.38.E66]** The two distinct target spin indices in [G.37.E27] are
unrestricted. Reindexing each fibre gives a common colour weight and a
single trace with the external slash. -/
theorem quarkContraction_eq_const_mul_trace (t : Term Γ) (h₀ hT : Fin Γ.g.nH)
    (hne : h₀ ≠ hT) (ht₀ : Γ.g.kind (Γ.g.vtx h₀) = .target)
    (htT : Γ.g.kind (Γ.g.vtx hT) = .target)
    (hf₀ : ∃ q, Γ.g.field h₀ = .quark q ∨ Γ.g.field h₀ = .antiquark q)
    (hfT : ∃ q, Γ.g.field hT = .quark q ∨ Γ.g.field hT = .antiquark q) :
    ∃ C : ℂ, ∀ M, quarkContraction t h₀ hT M =
      C * (M * DiracModel4.slashM (cvec (momentum 1))).trace := by
  classical
  let S := Finset.univ.filter (fun σ : Assign Γ => tgtSpinOnly σ)
  let idx (σ : Assign Γ) :=
    (spin4 (Γ.g.field hT) (σ hT).1, spin4 (Γ.g.field h₀) (σ h₀).1)
  let weight (σ : Assign Γ) : ℂ :=
    if col3 (Γ.g.field h₀) (σ h₀).2 = col3 (Γ.g.field hT) (σ hT).2 then
      colorFactorD t σ / 6 else 0
  let fiber (p : Fin 4 × Fin 4) := S.filter (fun σ => idx σ = p)
  have hweight (p : Fin 4 × Fin 4) : ∑ σ ∈ fiber p, weight σ =
      ∑ σ ∈ fiber (0, 0), weight σ := by
    let sw (h : Fin Γ.g.nH) : Equiv.Perm ((Γ.g.field h).spinIdx) :=
      if h = h₀ then spinSwap p.2 0 (Γ.g.field h)
      else if h = hT then spinSwap p.1 0 (Γ.g.field h)
      else Equiv.refl _
    let equiv : Equiv.Perm (Assign Γ) :=
      Equiv.piCongrRight (fun h => (sw h).prodCongr (Equiv.refl (evColor (Γ.g.field h))))
    have hp (σ : Assign Γ) (h : Fin Γ.g.nH) :
        equiv σ h = (sw h (σ h).1, (σ h).2) := rfl
    refine Finset.sum_equiv equiv ?_ ?_
    · intro σ
      have ht : tgtSpinOnly (equiv σ) ↔ tgtSpinOnly σ := by
        unfold tgtSpinOnly
        apply forall_congr'
        intro h
        apply imp_congr_right
        intro hh
        have h0 : h ≠ h₀ := fun he => hh (he.symm ▸ ht₀)
        have hT' : h ≠ hT := fun he => hh (he.symm ▸ htT)
        simp [hp, sw, h0, hT']
      have hi : idx (equiv σ) =
          (Equiv.swap p.1 0 (idx σ).1, Equiv.swap p.2 0 (idx σ).2) := by
        simp [idx, hp, sw, hne.symm, spin4_spinSwap _ _ _ _ (Or.inr hf₀),
          spin4_spinSwap _ _ _ _ (Or.inr hfT)]
      simp only [fiber, S, Finset.mem_filter, Finset.mem_univ, true_and, ht, hi, Prod.mk.injEq]
      rw [Equiv.swap_apply_eq_iff, Equiv.swap_apply_eq_iff,
        Equiv.swap_apply_right, Equiv.swap_apply_right, ← Prod.ext_iff]
    · intro σ _
      have hc (h : Fin Γ.g.nH) : (equiv σ h).2 = (σ h).2 := by rw [hp]
      simp only [weight, hc, colorFactorD_congr_color t _ _ hc]
  refine ⟨∑ σ ∈ fiber (0, 0), weight σ, fun M => ?_⟩
  let slash := DiracModel4.slashM (cvec (momentum 1))
  let term (p : Fin 4 × Fin 4) := M p.1 p.2 * slash p.2 p.1
  have hsum : quarkContraction t h₀ hT M = ∑ σ ∈ S, weight σ * term (idx σ) := by
    unfold quarkContraction
    apply Finset.sum_congr rfl
    intro σ _
    simp only [term, idx, weight, slash, quarkDensity]
    split <;> ring
  rw [hsum]
  calc
    _ = ∑ p : Fin 4 × Fin 4, ∑ σ ∈ fiber p, weight σ * term (idx σ) :=
      (Finset.sum_fiberwise_of_maps_to (fun σ (_ : σ ∈ S) => Finset.mem_univ (idx σ)) _).symm
    _ = ∑ p : Fin 4 × Fin 4, (∑ σ ∈ fiber (0, 0), weight σ) * term p := by
      apply Finset.sum_congr rfl
      intro p _
      rw [← hweight p, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro σ hσ
      rw [(Finset.mem_filter.mp hσ).2]
    _ = _ := by
      rw [← Finset.mul_sum, Fintype.sum_prod_type]
      simp [term, Matrix.trace, Matrix.mul_apply, slash]

/-- **[G.38.E67]** The external fermion contraction is invariant under
spinor conjugation with a compensating power from the external slash. -/
theorem quarkContraction_ray {ρ : ℝ} (hρ : ρ ≠ 0) (t : Term Γ) (h₀ hT : Fin Γ.g.nH)
    (hne : h₀ ≠ hT) (ht₀ : Γ.g.kind (Γ.g.vtx h₀) = .target)
    (htT : Γ.g.kind (Γ.g.vtx hT) = .target)
    (hf₀ : ∃ q, Γ.g.field h₀ = .quark q ∨ Γ.g.field h₀ = .antiquark q)
    (hfT : ∃ q, Γ.g.field hT = .quark q ∨ Γ.g.field hT = .antiquark q)
    (k : ℤ) (M : Matrix (Fin 4) (Fin 4) ℂ) :
    quarkContraction t h₀ hT ((ρ : ℂ) ^ k •
      (Chain.spinB (ρ : ℂ) * M * Chain.spinBinv (ρ : ℂ))) =
      (ρ : ℂ) ^ (k + 1) * quarkContraction t h₀ hT M := by
  obtain ⟨C, hC⟩ := quarkContraction_eq_const_mul_trace t h₀ hT hne ht₀ htT hf₀ hfT
  have htrace := trace_spinBoost_mul_plus hρ k M 1
  change ((ρ : ℂ) ^ k • (Chain.spinB (ρ : ℂ) * M * Chain.spinBinv (ρ : ℂ)) *
      DiracModel4.slashM (cvec (momentum 1))).trace = (ρ : ℂ) ^ (k + 1) *
      (M * DiracModel4.slashM (cvec (momentum 1))).trace at htrace
  rw [hC, hC, htrace, mul_left_comm]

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

/-- **[G.38.E68]** A radius-independent regulator factor with a nonzero
boundary value preserves the single-power conclusion. In the divergent
case its inverse transfers any putative limit back to the homogeneous
family. This applies after factoring the Wilson product out of the
virtual minus integral. -/
theorem pdfRadialLimit_single_power_mul (F : ℝ → ℝ → ℂ) (W : ℝ → ℂ) (k : ℤ)
    {w : ℂ} (hW : Tendsto W (𝓝[>] 0) (𝓝 w)) (hw : w ≠ 0)
    (hscale : ∀ ρ > 0, ∀ᶠ η in 𝓝[>] (0 : ℝ),
      F ρ η = (ρ : ℂ) ^ k * F 1 ((ρ ^ 2)⁻¹ * η)) :
    ∃ C α : ℂ, Set.EqOn (fun ρ => limUnder (𝓝[>] (0 : ℝ)) (fun η => W η * F ρ η))
      (fun ρ => C * (ρ : ℂ) ^ α) (Set.Ioi 0) := by
  by_cases hF : ∃ C, Tendsto (F 1) (𝓝[>] 0) (𝓝 C)
  · obtain ⟨C, hC⟩ := hF
    refine ⟨w * C, k, fun ρ hρ => ?_⟩
    change 0 < ρ at hρ
    have hη : Tendsto (fun η : ℝ => (ρ ^ 2)⁻¹ * η) (𝓝[>] 0) (𝓝[>] 0) := by
      rw [Filter.tendsto_iff_comap, comap_mulLeft_nhdsGT_zero (by positivity : 0 < (ρ ^ 2)⁻¹)]
    have hρlim : Tendsto (F ρ) (𝓝[>] 0) (𝓝 ((ρ : ℂ) ^ k * C)) :=
      ((hC.comp hη).const_mul ((ρ : ℂ) ^ k)).congr' ((hscale ρ hρ).mono fun _ he => he.symm)
    dsimp only
    rw [(hW.mul hρlim).limUnder_eq, Complex.cpow_intCast]
    ring
  · have hnot (ρ : ℝ) (hρ : 0 < ρ) : ¬∃ C,
        Tendsto (fun η => W η * F ρ η) (𝓝[>] 0) (𝓝 C) := by
      rintro ⟨C, hC⟩
      apply hF
      have hρlim : Tendsto (F ρ) (𝓝[>] 0) (𝓝 (w⁻¹ * C)) := by
        apply ((hW.inv₀ hw).mul hC).congr'
        filter_upwards [hW.eventually_ne hw] with η hη
        exact inv_mul_cancel_left₀ hη _
      have hη : Tendsto (fun η : ℝ => ρ ^ 2 * η) (𝓝[>] 0) (𝓝[>] 0) := by
        rw [Filter.tendsto_iff_comap, comap_mulLeft_nhdsGT_zero (by positivity : 0 < ρ ^ 2)]
      have hρ' : ((ρ : ℂ) ^ k) ≠ 0 := zpow_ne_zero _ (by exact_mod_cast hρ.ne')
      refine ⟨((ρ : ℂ) ^ k)⁻¹ * (w⁻¹ * C),
        ((hρlim.comp hη).const_mul ((ρ : ℂ) ^ k)⁻¹).congr' ?_⟩
      filter_upwards [hη.eventually (hscale ρ hρ)] with η he
      simp only [Function.comp_apply] at he ⊢
      rw [he, inv_mul_cancel_left₀ hρ', inv_mul_cancel_left₀ (by positivity : ρ ^ 2 ≠ 0)]
    refine ⟨limUnder (𝓝[>] (0 : ℝ)) (fun η => W η * F 1 η), 0, fun ρ hρ => ?_⟩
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

/-- **[G.38.E64]** To construct the real comparison family, rescale the
unit-radius numerator. Exact scaling of the non-Wilson factors and a finite
boundary limit of their product allow the Wilson regulators to be compared
using continuity at zero. -/
theorem pdfNumScaling_of_regulator_split (num : HardSplit Γ → ℝ → ℂ → ℂ) (L : FullLoop Γ)
    (c : Fin Γ.g.loops → ℤ) (lp m : ℝ) (d : ℂ) (k : ℤ) (W core : ℝ → ℂ)
    (hunit : ∀ η, num (hardPoint L c lp m 1) η d = W η * core η)
    (hnum : ∀ ρ > 0, ∀ η,
      num (hardPoint L c lp (ρ ^ 2 * m) ρ) η d =
        W η * ((ρ : ℂ) ^ k * core ((ρ ^ 2)⁻¹ * η)))
    (hW : ContinuousAt W 0) {C : ℂ} (hcore : Tendsto core (𝓝[>] 0) (𝓝 C)) :
    PDFNumScaling num L c lp m d := by
  refine ⟨fun ρ η => (ρ : ℂ) ^ k * num (hardPoint L c lp m 1) ((ρ ^ 2)⁻¹ * η) d, k, ?_, ?_⟩
  · intro ρ _
    exact Eventually.of_forall fun _ => by simp
  · intro ρ hρ
    have hη : Tendsto (fun η : ℝ => (ρ ^ 2)⁻¹ * η) (𝓝[>] 0) (𝓝[>] 0) := by
      rw [Filter.tendsto_iff_comap, comap_mulLeft_nhdsGT_zero (by positivity : 0 < (ρ ^ 2)⁻¹)]
    have hW' : Tendsto W (𝓝[>] 0) (𝓝 (W 0)) := hW.mono_left nhdsWithin_le_nhds
    have hdiff := hW'.sub (hW'.comp hη)
    have hprod := hdiff.mul ((hcore.comp hη).const_mul ((ρ : ℂ) ^ k))
    simpa only [Function.comp_apply, sub_self, zero_mul] using hprod.congr (fun η => by
      dsimp only [Function.comp_apply]
      rw [hnum ρ hρ, hunit]
      ring)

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

/-- **[G.38.E69]** The virtual radial profile is a single power when the
Wilson factor is independent of radius and minus momentum and has a
nonzero boundary value. The rest of the integrand has the exact degree
`−4` law, so its integrated degree is `−2`. -/
theorem pdfVirtual_single_power_of_regulator_split (num : HardSplit Γ → ℝ → ℂ → ℂ)
    (L : FullLoop Γ) (c : Fin Γ.g.loops → ℤ) (lp : ℝ) (d : ℂ)
    (W : ℝ → ℂ) (F : ℝ → ℝ → ℝ → ℂ)
    (hnum : ∀ ρ lm η, num (hardPoint L c lp lm ρ) η d = W η * F ρ lm η)
    (hW : ContinuousAt W 0) (hw : W 0 ≠ 0)
    (hscale : ∀ ρ > 0, ∀ lm η,
      F ρ ((ρ ^ 2) * lm) η = (ρ : ℂ) ^ (-4 : ℤ) * F 1 lm ((ρ ^ 2)⁻¹ * η)) :
    ∃ C α : ℂ, Set.EqOn (fun ρ : ℝ =>
      limUnder (𝓝[>] (0 : ℝ)) fun η : ℝ => ∫ lm : ℝ, num (hardPoint L c lp lm ρ) η d)
      (fun ρ : ℝ => C * (ρ : ℂ) ^ α) (Set.Ioi 0) := by
  simp_rw [hnum, integral_const_mul]
  refine pdfRadialLimit_single_power_mul (fun ρ η => ∫ lm : ℝ, F ρ lm η) W (-2)
    (hW.mono_left nhdsWithin_le_nhds) hw ?_
  intro ρ hρ
  exact Eventually.of_forall fun η => pdfVirtualMinus_scale F hscale ρ η hρ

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
