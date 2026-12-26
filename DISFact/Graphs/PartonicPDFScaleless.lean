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
      eikPropagatorPlus t H h ≠ 0) :
    ContinuousAt (eikLinesD t H) 0 := by
  unfold eikLinesD
  apply tendsto_finsetProd
  intro h hh
  obtain ⟨hlt, hf⟩ := (Finset.mem_filter.mp hh).2
  by_cases hc : Canon.isCut Γ h = true
  · simp [hc]
  · have hfalse : Canon.isCut Γ h = false := by simpa using hc
    simp only [hfalse, Bool.false_eq_true, ite_false]
    exact eikonalProp_continuousAt_zero _ (hn h hlt (by simpa using hf) hfalse)

/-- **[G.38.E63]** The zero-regulator Wilson product is nonzero when all
uncut Wilson lines carry nonzero plus momentum. -/
theorem eikLinesD_zero_ne_zero (t : Term Γ) (H : HardSplit Γ)
    (hn : ∀ h : Fin Γ.g.nH, h < Γ.g.pair h → Γ.g.field h = .eikonal →
      Canon.isCut Γ h = false →
      eikPropagatorPlus t H h ≠ 0) :
    eikLinesD t H 0 ≠ 0 := by
  unfold eikLinesD
  apply Finset.prod_ne_zero_iff.mpr
  intro h hh
  obtain ⟨hlt, hf⟩ := (Finset.mem_filter.mp hh).2
  by_cases hc : Canon.isCut Γ h = true
  · simp [hc]
  · have hfalse : Canon.isCut Γ h = false := by simpa using hc
    have hp := hn h hlt (by simpa using hf) hfalse
    simp only [hfalse, Bool.false_eq_true, ite_false, Model.SM.eikonalProp,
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
  simp only [eikLinesD, eikPropagatorPlus, eikPlusAt, hplus]

/-- **[G.38.E72]** On the ray each Wilson denominator with zero plus
momentum is exactly linear in the regulator. Extract those inverse
powers, leaving a factor with a finite, nonzero value at zero. -/
private theorem eikLinesD_factor_regulator (t : Term Γ) (H : HardSplit Γ) :
    ∃ (n : ℕ) (W : ℝ → ℂ), ContinuousAt W 0 ∧ W 0 ≠ 0 ∧
      ∀ η, eikLinesD t H η = W η * ((η : ℂ)⁻¹ ^ n) := by
  classical
  let S := Finset.univ.filter (fun h : Fin Γ.g.nH =>
    h < Γ.g.pair h ∧ (Γ.g.field h == .eikonal) = true)
  let p := eikPropagatorPlus t H
  let side := fun h : Fin Γ.g.nH => Γ.side (Γ.g.vtx h)
  let singular := fun h : Fin Γ.g.nH => Canon.isCut Γ h = false ∧ p h = 0
  let factor := fun (h : Fin Γ.g.nH) (η : ℝ) =>
    if Canon.isCut Γ h then 1 else Model.SM.eikonalProp (side h) (p h)
      (if singular h then 1 else η)
  refine ⟨(S.filter singular).card, fun η => ∏ h ∈ S, factor h η, ?_, ?_, ?_⟩
  · apply tendsto_finsetProd
    intro h _
    by_cases hc : Canon.isCut Γ h = true
    · simp [factor, hc]
    · have hc' : Canon.isCut Γ h = false := by simpa using hc
      by_cases hp : p h = 0
      · simp [factor, hc', singular, hp]
      · simpa [factor, hc', singular, hp] using (eikonalProp_continuousAt_zero (side h) hp).tendsto
  · apply Finset.prod_ne_zero_iff.mpr
    intro h _
    by_cases hc : Canon.isCut Γ h = true
    · simp [factor, hc]
    · have hc' : Canon.isCut Γ h = false := by simpa using hc
      by_cases hp : p h = 0 <;> cases hs : side h <;>
        simp [factor, hc', singular, hp, hs, Model.SM.eikonalProp, Chain.sideConj,
          Chain.i0Sign, Complex.I_ne_zero]
  · intro η
    have hf (h : Fin Γ.g.nH) :
        (if Canon.isCut Γ h then 1 else Model.SM.eikonalProp (side h) (p h) η) =
          factor h η * (if singular h then (η : ℂ)⁻¹ else 1) := by
      by_cases hc : Canon.isCut Γ h = true
      · simp [factor, hc, singular]
      · have hc' : Canon.isCut Γ h = false := by simpa using hc
        by_cases hp : p h = 0
        · cases hs : side h <;>
            simp [factor, hc', singular, hp, hs, Model.SM.eikonalProp, Chain.i0Sign,
              div_eq_mul_inv, mul_comm] <;> rw [← mul_assoc, Complex.I_mul_I] <;> simp
        · simp [factor, hc', singular, hp]
    change (∏ h ∈ S, if Canon.isCut Γ h then 1 else
      Model.SM.eikonalProp (side h) (p h) η) = _
    simp_rw [hf, Finset.prod_mul_distrib, ← Finset.prod_filter, Finset.prod_const]

/-- **[G.38.E73]** Multiplying by an inverse regulator power decreases
the radial degree by twice that power when the regulator scales as `ρ²`. -/
private theorem pdfRegulatorPow_scale {ρ : ℝ} (hρ : ρ ≠ 0) (η : ℝ) (n : ℕ) :
    (η : ℂ)⁻¹ ^ n = (ρ : ℂ) ^ (-2 * (n : ℤ)) *
      (((((ρ ^ 2)⁻¹ * η : ℝ) : ℂ))⁻¹ ^ n) := by
  have hρC : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ
  push_cast
  rw [zpow_mul, zpow_natCast, show (-2 : ℤ) = -(2 : ℤ) by rfl, zpow_neg, zpow_two]
  simp only [mul_inv, inv_inv, ← pow_two]
  have h2 : (ρ : ℂ) ^ 2 ≠ 0 := pow_ne_zero _ hρC
  calc
    _ = (((ρ : ℂ) ^ 2)⁻¹ * (ρ : ℂ) ^ 2) ^ n * (η : ℂ)⁻¹ ^ n := by simp [h2]
    _ = _ := by rw [mul_pow]; ring

/-- **[G.38.E66]** The colour factor [GE.E25] depends only on the colour
coordinates of the index assignment. -/
private theorem colorFactorD_congr_color (t : Term Γ) (σ τ : Assign Γ)
    (h : ∀ e, (σ e).2 = (τ e).2) : colorFactorD t σ = colorFactorD t τ := by
  simp only [colorFactorD, eikonalVertexColor, h]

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

/-- **[G.38.E74]** A fixed Wilson product preserves the homogeneous
boundary profile of the core, with a degree shift for its inverse
regulator powers. -/
private theorem pdfRadialLimit_single_power_eikonal (t : Term Γ) (H : HardSplit Γ)
    (F : ℝ → ℝ → ℂ) (k : ℤ)
    (hscale : ∀ ρ > 0, ∀ᶠ η in 𝓝[>] (0 : ℝ),
      F ρ η = (ρ : ℂ) ^ k * F 1 ((ρ ^ 2)⁻¹ * η)) :
    ∃ C α : ℂ, Set.EqOn (fun ρ => limUnder (𝓝[>] (0 : ℝ))
      (fun η => eikLinesD t H η * F ρ η))
      (fun ρ => C * (ρ : ℂ) ^ α) (Set.Ioi 0) := by
  obtain ⟨n, W, hW, hw, heq⟩ := eikLinesD_factor_regulator t H
  simp_rw [heq, mul_assoc]
  refine pdfRadialLimit_single_power_mul (fun ρ η => (η : ℂ)⁻¹ ^ n * F ρ η)
    W (-2 * (n : ℤ) + k) (hW.mono_left nhdsWithin_le_nhds) hw ?_
  intro ρ hρ
  have hρC : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
  filter_upwards [hscale ρ hρ] with η hη
  nth_rw 1 [pdfRegulatorPow_scale hρ.ne' η n]
  rw [hη, zpow_add₀ hρC]
  ring

/-- **[G.38.E75]** The minus-momentum substitution adds two powers to
the degree of any homogeneous core. -/
private theorem pdfVirtualMinus_scale_degree (F : ℝ → ℝ → ℝ → ℂ) (k : ℤ)
    (hscale : ∀ ρ > 0, ∀ lm η,
      F ρ ((ρ ^ 2) * lm) η = (ρ : ℂ) ^ k * F 1 lm ((ρ ^ 2)⁻¹ * η))
    (ρ η : ℝ) (hρ : 0 < ρ) :
    (∫ lm : ℝ, F ρ lm η) = (ρ : ℂ) ^ (k + 2) *
      ∫ lm : ℝ, F 1 lm ((ρ ^ 2)⁻¹ * η) := by
  have hsub := Measure.integral_comp_mul_left (fun lm : ℝ => F ρ lm η) (ρ ^ 2)
  simp_rw [hscale ρ hρ, integral_const_mul, abs_of_nonneg (by positivity : 0 ≤ (ρ ^ 2)⁻¹),
    Complex.real_smul] at hsub
  have hρC : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
  have hρ2 : ((ρ : ℂ) ^ 2) ≠ 0 := pow_ne_zero _ hρC
  push_cast at hsub
  rw [zpow_add₀ hρC, zpow_ofNat]
  apply (mul_right_inj' (inv_ne_zero hρ2)).mp
  rw [← hsub]
  field_simp

/-- **[G.38.E75]** An exactly scaling core times the fixed Wilson product
has a single-power boundary profile after the minus integral. -/
private theorem pdfVirtual_single_power_of_eikonal
    (num : HardSplit Γ → ℝ → ℂ → ℂ) (t : Term Γ) (H : HardSplit Γ)
    (L : FullLoop Γ) (c : Fin Γ.g.loops → ℤ) (lp : ℝ) (d : ℂ)
    (F : ℝ → ℝ → ℝ → ℂ) (k : ℤ)
    (hnum : ∀ ρ lm η, num (hardPoint L c lp lm ρ) η d = eikLinesD t H η * F ρ lm η)
    (hscale : ∀ ρ > 0, ∀ lm η,
      F ρ ((ρ ^ 2) * lm) η = (ρ : ℂ) ^ k * F 1 lm ((ρ ^ 2)⁻¹ * η)) :
    ∃ C α : ℂ, Set.EqOn (fun ρ : ℝ =>
      limUnder (𝓝[>] (0 : ℝ)) fun η : ℝ => ∫ lm : ℝ, num (hardPoint L c lp lm ρ) η d)
      (fun ρ : ℝ => C * (ρ : ℂ) ^ α) (Set.Ioi 0) := by
  simp_rw [hnum, integral_const_mul]
  refine pdfRadialLimit_single_power_eikonal t H (fun ρ η => ∫ lm : ℝ, F ρ lm η) (k + 2) ?_
  intro ρ hρ
  exact Eventually.of_forall fun η => pdfVirtualMinus_scale_degree F k hscale ρ η hρ

/-- **[G.38.E74]** The on-shell radius substitution and exact scaling of
the core give a single-power real profile with the Wilson product. -/
private theorem pdfReal_single_power_of_eikonal
    (num : HardSplit Γ → ℝ → ℂ → ℂ) (t : Term Γ) (H : HardSplit Γ)
    (L : FullLoop Γ) (c : Fin Γ.g.loops → ℤ) (lp s pp p0m : ℝ) (d : ℂ)
    (hs0 : s ≠ 0) (hp0 : p0m = 0) (F : ℝ → ℝ → ℂ) (k : ℤ)
    (hnum : ∀ ρ η, num (hardPoint L c lp (ρ ^ 2 * (s / (2 * pp))) ρ) η d =
      eikLinesD t H η * F ρ η)
    (hscale : ∀ ρ > 0, ∀ᶠ η in 𝓝[>] (0 : ℝ),
      F ρ η = (ρ : ℂ) ^ k * F 1 ((ρ ^ 2)⁻¹ * η)) :
    ∃ C α : ℂ, Set.EqOn (fun ρ : ℝ =>
      let lm := ((s * ρ) ^ 2 / (2 * pp) - p0m) / s
      limUnder (𝓝[>] (0 : ℝ)) fun η : ℝ => num (hardPoint L c lp lm ρ) η d)
      (fun ρ : ℝ => C * (ρ : ℂ) ^ α) (Set.Ioi 0) := by
  have hlm : ∀ ρ : ℝ, ((s * ρ) ^ 2 / (2 * pp) - p0m) / s = ρ ^ 2 * (s / (2 * pp)) := by
    intro ρ
    rw [hp0, sub_zero, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]
    linear_combination (ρ ^ 2 * s * (2 * pp)⁻¹) * mul_inv_cancel₀ hs0
  simp only [hlm, hnum]
  exact pdfRadialLimit_single_power_eikonal t H F k hscale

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

/-- **[G.38.E76]** The lone gluon contributes the same total degree to
each PDF line summand when its endpoints are the factor vertices. -/
private theorem pdfLineD_single_gluon_ray {ρ : ℝ} (hρ : ρ ≠ 0)
    (t : Term Γ) (H₁ Hρ : HardSplit Γ) (η₁ ηρ : ℝ)
    (hs₁ hs₂ : List (Fin Γ.g.nH)) (s : ℂ) (h : Fin Γ.g.nH)
    (a b : ℂ × GEnd × GEnd) (hray : GTermRayEnds (ρ : ℂ) (gluonDeg h) a b)
    (hq : ∀ e ∈ hs₁ ++ hs₂, quarkLineD t Hρ ηρ e = (quarkLineD t H₁ η₁ e).map
      (Chain.rayTerm rayW (quarkDeg e) (ρ : ℂ) id))
    (hkind : ∀ e ∈ hs₁.tail ++ hs₂.tail, ∃ f, Γ.g.kind (Γ.g.vtx e) = .qqg f)
    (hh : h ≠ Γ.g.pair h)
    (hslots : ∀ e ∈ [h, Γ.g.pair h], findField Γ (Γ.g.vtx e) .gluon 0 = some e)
    (hvertices :
      (((hs₂.tail ++ hs₁.tail).map Γ.g.vtx) ++
        (List.finRange Γ.g.nV).filter (fun v => Γ.g.kind v == .eikonalG)).Perm
        [Γ.g.vtx h, Γ.g.vtx (Γ.g.pair h)]) :
    pdfLineD t Hρ ηρ hs₁ hs₂ s [(h, b)] =
      (pdfLineD t H₁ η₁ hs₁ hs₂ s [(h, a)]).map
        (Chain.rayTerm rayW
          ((hs₂.map quarkDeg).sum - 1 + (hs₁.map quarkDeg).sum + gluonDeg h -
            (if Γ.g.kind (Γ.g.vtx h) == .eikonalG then 1 else 0) -
            (if Γ.g.kind (Γ.g.vtx (Γ.g.pair h)) == .eikonalG then 1 else 0)) (ρ : ℂ) id) := by
  classical
  obtain ⟨j, k₁, k₂, hj, hab, ha, hb, hray⟩ := hray
  let es := (List.finRange Γ.g.nV).filter (fun v => Γ.g.kind v == .eikonalG)
  let isEik := fun v => Γ.g.kind v == VertexKind.eikonalG
  let degree := fun v =>
    if v = Γ.g.vtx h then
      endDeg a.2.1 k₁ (isEik v) (isEik (Γ.g.vtx (Γ.g.pair h)))
    else endDeg a.2.2 k₂ (isEik v) (isEik (Γ.g.vtx h))
  have hvne : Γ.g.vtx h ≠ Γ.g.vtx (Γ.g.pair h) := by
    intro he
    have hs := hslots h (by simp)
    rw [he, hslots _ (by simp)] at hs
    exact hh (Option.some.inj hs).symm
  have hedge (e : Fin Γ.g.nH) (he : e ∈ [h, Γ.g.pair h]) :
      degree (Γ.g.vtx e) =
        endDeg (if h == e then a.2.1 else a.2.2) (if h == e then k₁ else k₂)
          (isEik (Γ.g.vtx e)) (isEik (Γ.g.vtx (Γ.g.pair e))) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · simp [degree]
    · simp [degree, hvne.symm, hh, Γ.g.pair_invol]
  have hfind (e : Fin Γ.g.nH) (he : e ∈ [h, Γ.g.pair h]) (x : ℂ × GEnd × GEnd) :
      ([(h, x)] : List (Fin Γ.g.nH × (ℂ × GEnd × GEnd))).find?
        (fun y => y.1 == e || Γ.g.pair y.1 == e) = some (h, x) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl <;> simp
  have hend (v : Fin Γ.g.nV) (hv : v ∈ (hs₂.tail ++ hs₁.tail).map Γ.g.vtx ++ es) :
      ∃ e ∈ [h, Γ.g.pair h], Γ.g.vtx e = v := by
    have hm := hvertices.mem_iff.mp hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · exact ⟨h, by simp, rfl⟩
    · exact ⟨Γ.g.pair h, by simp, rfl⟩
  have hv (e : Fin Γ.g.nH) (he : e ∈ hs₁.tail ++ hs₂.tail) :
      vertexLineD t .metric [(h, b)] (Γ.g.vtx e) =
        (vertexLineD t .metric [(h, a)] (Γ.g.vtx e)).map
          (Chain.rayTerm rayW (degree (Γ.g.vtx e)) (ρ : ℂ) id) := by
    have hmem : e ∈ hs₂.tail ++ hs₁.tail := by simpa [List.mem_append, or_comm] using he
    obtain ⟨g, hg, hgv⟩ := hend (Γ.g.vtx e)
      (List.mem_append_left _ (List.mem_map.mpr ⟨e, hmem, rfl⟩))
    obtain ⟨f, hf⟩ := hkind e he
    rw [← hgv, hedge g hg]
    have hsame : isEik (Γ.g.vtx g) = false := by simp [isEik, hgv, hf]
    rw [hsame]
    exact vertexLineD_ray hρ t .metric _ _ _ (by intro f'; simp [hgv, hf])
      g h (hslots g hg) a b k₁ k₂ _ (hfind g hg a) (hfind g hg b) hray
  have he (v : Fin Γ.g.nV) (hv : v ∈ es) :
      eikVertexD [(h, b)] v = (ρ : ℂ) ^ degree v * eikVertexD [(h, a)] v := by
    obtain ⟨g, hg, hgv⟩ := hend v (List.mem_append_right _ hv)
    have heik : isEik (Γ.g.vtx g) = true := by
      rw [hgv]
      simpa [es, isEik] using hv
    rw [← hgv, hedge g hg, heik]
    exact eikVertexD_ray (by exact_mod_cast hρ) _ _ _ g h (hslots g hg)
      a b k₁ k₂ _ (hfind g hg a) (hfind g hg b) hray
  have hρC : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ
  have hprod (vs : List (Fin Γ.g.nV)) (hvs : ∀ v ∈ vs, v ∈ es) :
      (vs.map (eikVertexD [(h, b)])).prod =
        (ρ : ℂ) ^ (vs.map degree).sum * (vs.map (eikVertexD [(h, a)])).prod := by
    induction vs with
    | nil => simp
    | cons v vs ih =>
      simp only [List.map_cons, List.prod_cons, List.sum_cons]
      rw [he v (hvs v (by simp)), ih (fun w hw => hvs w (List.mem_cons_of_mem _ hw)),
        zpow_add₀ hρC]
      ring
  have hc :
      ([(h, b)].map fun e => e.2.1).prod * (es.map (eikVertexD [(h, b)])).prod =
        (ρ : ℂ) ^ (j + (es.map degree).sum) *
          (([(h, a)].map fun e => e.2.1).prod * (es.map (eikVertexD [(h, a)])).prod) := by
    have hcoeff : b.1 = (ρ : ℂ) ^ j * a.1 := congrArg Prod.fst hray
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    rw [hcoeff, hprod es (fun _ hx => hx), zpow_add₀ hρC]
    ring
  rw [pdfLineD_ray hρ t H₁ Hρ η₁ ηρ hs₁ hs₂ s _ _ degree _ hq hv hkind hc]
  have hcount := sum_endDeg_single_gluon h j k₁ k₂ a.2.1 a.2.2 _ degree hvertices
    hj hab ha hb (by simp [degree, isEik]) (by simp [degree, isEik, hvne.symm])
  simp only [List.map_append, List.map_map, List.sum_append] at hcount
  change j + ((hs₂.tail.map fun e => degree (Γ.g.vtx e)).sum +
    (hs₁.tail.map fun e => degree (Γ.g.vtx e)).sum + (es.map degree).sum) = _ at hcount
  congr 2
  unfold chainElemsDeg
  omega

/-- **[G.38.E78]** When both ends of the lone gluon are sewn into the PDF
line, the contracted matrix has a degree independent of the gluon term. -/
private theorem pdfMatD_single_gluon_ray {ρ : ℝ} (hρ : ρ ≠ 0)
    (t : Term Γ) (L : FullLoop Γ) (c : Fin Γ.g.loops → ℤ) (lp m η : ℝ)
    (d : ℂ) (hs₁ hs₂ : List (Fin Γ.g.nH)) (s : ℂ) (h : Fin Γ.g.nH)
    (hgluon : gluonReps (Γ := Γ) = [h])
    (hkind : ∀ e ∈ hs₁.tail ++ hs₂.tail, ∃ f, Γ.g.kind (Γ.g.vtx e) = .qqg f)
    (hh : h ≠ Γ.g.pair h)
    (hslots : ∀ e ∈ [h, Γ.g.pair h], findField Γ (Γ.g.vtx e) .gluon 0 = some e)
    (hvertices :
      (((hs₂.tail ++ hs₁.tail).map Γ.g.vtx) ++
        (List.finRange Γ.g.nV).filter (fun v => Γ.g.kind v == .eikonalG)).Perm
        [Γ.g.vtx h, Γ.g.vtx (Γ.g.pair h)])
    (hl : ∀ e, t.lsub e = MomSub.id Γ) (hins : ∀ e, t.ins e = 1)
    (hq : t.kin.q.minus = 0 ∧ t.kin.q.perp = 0)
    (hL : ∀ j, (L j).minus = 0 ∧ (L j).perp = 0)
    (hres : ∀ e, t.res e = none := by exact fun _ => rfl)
    (hvs : ∀ e, t.vsub e = MomSub.id Γ := by exact fun _ => rfl) :
    let M := pdfMatD t (hardPoint L c lp m 1) ((ρ ^ 2)⁻¹ * η) d hs₁ hs₂ s
    let k : ℤ := (hs₂.map quarkDeg).sum - 1 + (hs₁.map quarkDeg).sum + gluonDeg h -
      (if Γ.g.kind (Γ.g.vtx h) == .eikonalG then 1 else 0) -
      (if Γ.g.kind (Γ.g.vtx (Γ.g.pair h)) == .eikonalG then 1 else 0)
    pdfMatD t (hardPoint L c lp (ρ ^ 2 * m) ρ) η d hs₁ hs₂ s =
      (ρ : ℂ) ^ k • (Chain.spinB (ρ : ℂ) * M * Chain.spinBinv (ρ : ℂ)) := by
  let H₁ := hardPoint L c lp m 1
  let Hρ := hardPoint L c lp (ρ ^ 2 * m) ρ
  have hm := fun e => pdfPropMom_boost hρ t L c e lp m (hl e) hq hL
  have hsq := fun e => pdfSqD_scale t L c e lp m ρ (hl e) hq hL
  have hquark := fun e => quarkLineD_ray hρ t H₁ Hρ rfl rfl η e hins
    (fun e => (hm e).1) (fun e => (hm e).2.1) (hsq e) (hres e)
  have hgl := gluonTermsD_ray_ends_vtx hρ t H₁ Hρ rfl rfl η h
    (hm h).1 (hm h).2.1 (hm h).2.2 (hsq h) (fun _ => (hvs _).trans (hl _).symm)
    (fun _ => (hvs _).trans (hl _).symm)
  dsimp only
  apply pdfMatD_ray (by exact_mod_cast hρ) t H₁ Hρ rfl rfl rfl
  rw [hgluon]
  simp only [List.map_cons, List.map_nil, List.sections,
    List.flatMap_singleton, List.map_map]
  rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
  exact hgl.imp fun _ _ hab => pdfLineD_single_gluon_ray hρ t H₁ Hρ _ η hs₁ hs₂ s h _ _ hab
      (fun e _ => hquark e) hkind hh hslots hvertices

/-- **[G.38.E77]** A finished walk follows `nextQuark` through its final
half-edge and then stops. -/
private theorem walkQuark_isChain (n : ℕ) (h k : Fin Γ.g.nH)
    (hk : (h :: walkQuark n h).getLast? = some k) (hstop : nextQuark k = none) :
    (some h :: (walkQuark n h).map some ++ [none]).IsChain
      (fun a b => Option.bind a (nextQuark (Γ := Γ)) = b) := by
  induction n generalizing h with
  | zero =>
    simp [walkQuark] at hk
    subst k
    simpa [walkQuark] using hstop
  | succ n ih =>
    cases hnext : nextQuark h with
    | none => simp [walkQuark, hnext]
    | some r =>
      simp only [walkQuark, hnext, List.getLast?_cons_cons] at hk
      simpa [walkQuark, hnext, List.isChain_cons_cons] using ih r hk

/-- **[G.38.E77]** Determinism makes the suffix through the stopping point
unique for any starting half-edge. -/
private theorem quarkWalk_suffix_unique (h : Fin Γ.g.nH) :
    ∀ (xs ys : List (Fin Γ.g.nH)),
      (some h :: xs.map some ++ [none]).IsChain (fun a b =>
        Option.bind a (nextQuark (Γ := Γ)) = b) →
      (some h :: ys.map some ++ [none]).IsChain (fun a b =>
        Option.bind a (nextQuark (Γ := Γ)) = b) → xs = ys := by
  intro xs
  induction xs generalizing h with
  | nil =>
    intro ys hx hy
    cases ys with
    | nil => rfl
    | cons y ys =>
      simp [List.isChain_cons_cons] at hx hy
      simp [hx] at hy
  | cons x xs ih =>
    intro ys hx hy
    cases ys with
    | nil =>
      simp [List.isChain_cons_cons] at hx hy
      simp [hy] at hx
    | cons y ys =>
      simp only [List.map_cons, List.cons_append, List.isChain_cons_cons] at hx hy
      have hxy : x = y := Option.some.inj (hx.1.symm.trans hy.1)
      subst y
      congr 1
      exact ih x ys hx.2 hy.2

/-- **[G.38.E77]** A walk that stops cannot revisit a half-edge. -/
private theorem quarkWalk_nodup_of_isChain (xs : List (Fin Γ.g.nH))
    (hc : (xs.map some ++ [none]).IsChain (fun a b => Option.bind a (nextQuark (Γ := Γ)) = b)) :
    xs.Nodup := by
  induction xs with
  | nil => simp
  | cons h xs ih =>
    have hc' : (some h :: xs.map some ++ [none]).IsChain
        (fun a b => Option.bind a (nextQuark (Γ := Γ)) = b) := hc
    refine List.nodup_cons.mpr ⟨?_, ih (List.IsChain.tail hc')⟩
    intro hm
    obtain ⟨l, r, hr⟩ := List.append_of_mem hm
    have hright : (some h :: r.map some ++ [none]).IsChain
        (fun a b => Option.bind a (nextQuark (Γ := Γ)) = b) := by
      have hc'' : (some h :: l.map some ++ (some h :: r.map some ++ [none])).IsChain
          (fun a b => Option.bind a (nextQuark (Γ := Γ)) = b) := by
        simpa [hr, List.map_append, List.append_assoc] using hc'
      exact hc''.right_of_append
    have he := quarkWalk_suffix_unique h xs r hc' hright
    have hlen := congrArg List.length (he ▸ hr)
    simp at hlen
    omega

/-- **[G.38.E77]** Finished walks that end on different half-edges share
no half-edge. -/
private theorem quarkWalk_disjoint_of_last_ne (xs ys : List (Fin Γ.g.nH))
    (hx : (xs.map some ++ [none]).IsChain (fun a b => Option.bind a (nextQuark (Γ := Γ)) = b))
    (hy : (ys.map some ++ [none]).IsChain (fun a b => Option.bind a (nextQuark (Γ := Γ)) = b))
    (hne : xs.getLast? ≠ ys.getLast?) : xs.Disjoint ys := by
  intro h hxs hys
  obtain ⟨l₁, r₁, e₁⟩ := List.append_of_mem hxs
  obtain ⟨l₂, r₂, e₂⟩ := List.append_of_mem hys
  have hright (l r : List (Fin Γ.g.nH))
      (hc : ((l ++ h :: r).map some ++ [none]).IsChain
        (fun a b => Option.bind a (nextQuark (Γ := Γ)) = b)) :
      (some h :: r.map some ++ [none]).IsChain (fun a b =>
        Option.bind a (nextQuark (Γ := Γ)) = b) := by
    simp only [List.map_append, List.append_assoc, List.map_cons] at hc
    exact hc.right_of_append
  have he := quarkWalk_suffix_unique h r₁ r₂ (hright l₁ r₁ (e₁ ▸ hx)) (hright l₂ r₂ (e₂ ▸ hy))
  apply hne
  rw [e₁, e₂, he, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
    List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]

/-- **[G.38.E79]** A field slot selected from a vertex belongs to that
vertex and carries the requested species. -/
private theorem findField_spec (v : Fin Γ.g.nV) (f : FieldKind nf)
    (h : Fin Γ.g.nH) (hh : findField Γ v f 0 = some h) :
    Γ.g.vtx h = v ∧ Γ.g.field h = f := by
  unfold findField at hh
  have hm := List.mem_of_getElem? hh
  simpa [hList, and_comm] using hm

/-- **[G.38.E79]** At a well-formed quark-gluon or Wilson emission vertex
the signature includes a gluon slot. -/
private theorem emission_gluon_exists (wf : Γ.g.WellFormed) (v : Fin Γ.g.nV)
    (hv : (∃ f, Γ.g.kind v = .qqg f) ∨ Γ.g.kind v = .eikonalG) :
    ∃ h, Γ.g.vtx h = v ∧ Γ.g.field h = .gluon := by
  have hg : FieldKind.gluon ∈ ((Γ.g.halfEdgesAt v).val.map Γ.g.field) := by
    rcases hv with ⟨f, hf⟩ | he
    · have hs : (Γ.g.kind v).signature =
          some ({.quark f, .antiquark f, .gluon} : Multiset (FieldKind nf)) := by
        rw [hf]
        rfl
      rcases wf.signature v _ hs with h | ⟨b, hb, _⟩
      · simp [h]
      · rw [hf] at hb
        cases hb
    · have hs : (Γ.g.kind v).signature =
          some ({.eikonal, .eikonal, .gluon} : Multiset (FieldKind nf)) := by
        rw [he]
        rfl
      rcases wf.signature v _ hs with h | ⟨b, hb, _⟩
      · simp [h]
      · rw [he] at hb
        cases hb
  obtain ⟨h, hv, hg⟩ := Multiset.mem_map.mp hg
  exact ⟨h, (Finset.mem_filter.mp (Finset.mem_val.mp hv)).2, hg⟩

/-- **[G.38.E79]** Every gluon slot is one of the paired ends of the
sole gluon representative. -/
private theorem gluon_slot_of_singleton (wf : Γ.g.WellFormed) (h e : Fin Γ.g.nH)
    (hs : gluonReps (Γ := Γ) = [h]) (he : Γ.g.field e = .gluon) :
    e ∈ [h, Γ.g.pair h] := by
  by_cases hel : e < Γ.g.pair e
  · have hm : e ∈ gluonReps (Γ := Γ) := by simp [gluonReps, hel, he]
    rw [hs] at hm
    have heq : e = h := by simpa using hm
    simp [heq]
  · have hep : Γ.g.pair e < e := lt_of_le_of_ne (le_of_not_gt hel) (wf.no_external e)
    have hg : Γ.g.field (Γ.g.pair e) = .gluon := by rw [wf.dual, he]; rfl
    have hm : Γ.g.pair e ∈ gluonReps (Γ := Γ) := by
      simp [gluonReps, Γ.g.pair_invol, hep, hg]
    rw [hs] at hm
    have heq : Γ.g.pair e = h := by simpa using hm
    have he' := congrArg Γ.g.pair heq
    simp [← he', Γ.g.pair_invol]

/-- **[G.38.E79]** Once the two walks visit the quark-gluon vertices
without repetitions, their interior vertices and the eikonal list
enumerate the gluon's two endpoints. -/
private theorem pdfFactorVertices_perm (wf : Γ.g.WellFormed) (h : Fin Γ.g.nH)
    (hs : gluonReps (Γ := Γ) = [h])
    (vs : List (Fin Γ.g.nV)) (hn : vs.Nodup)
    (hvs : ∀ v, v ∈ vs ↔ (∃ f, Γ.g.kind v = .qqg f) ∨ Γ.g.kind v = .eikonalG)
    (hends : ∀ e, Γ.g.field e = .gluon →
      (∃ f, Γ.g.kind (Γ.g.vtx e) = .qqg f) ∨ Γ.g.kind (Γ.g.vtx e) = .eikonalG) :
    vs.Perm [Γ.g.vtx h, Γ.g.vtx (Γ.g.pair h)] := by
  have hm : h ∈ gluonReps (Γ := Γ) := hs ▸ by simp
  have hh : h < Γ.g.pair h ∧ Γ.g.field h = .gluon := by simpa [gluonReps] using hm
  have ht : Γ.g.field (Γ.g.pair h) = .gluon := by rw [wf.dual, hh.2]; rfl
  have hne : Γ.g.vtx h ≠ Γ.g.vtx (Γ.g.pair h) := by
    intro he
    have hk := findField_gluon_of_emission wf h hh.2 (hends h hh.2)
    rw [he, findField_gluon_of_emission wf _ ht (hends _ ht)] at hk
    exact hh.1.ne (Option.some.inj hk).symm
  apply List.perm_ext_iff_of_nodup hn (by simp [hne]) |>.mpr
  intro v
  constructor
  · intro hv
    obtain ⟨e, he, hf⟩ := emission_gluon_exists wf v ((hvs v).mp hv)
    exact List.mem_map.mpr ⟨e, gluon_slot_of_singleton wf h e hs hf, he⟩
  · intro hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl
    · exact (hvs _).mpr (hends h hh.2)
    · exact (hvs _).mpr (hends _ ht)

/-- **[G.38.E80]** A successful step connects matching-flavour quark
half-edges at a vertex outside the target. -/
private theorem nextQuark_spec (h k : Fin Γ.g.nH) (hk : nextQuark h = some k) :
    Γ.g.kind (Γ.g.vtx (Γ.g.pair h)) ≠ .target ∧
      Γ.g.vtx k = Γ.g.vtx (Γ.g.pair h) ∧
      ∃ f, Γ.g.field h = .quark f ∧ Γ.g.field k = .quark f := by
  by_cases hnt : Γ.g.kind (Γ.g.vtx (Γ.g.pair h)) = .target
  · simp [nextQuark, hnt] at hk
  · cases hf : Γ.g.field h <;> simp [nextQuark, hnt, hf] at hk
    obtain ⟨hv, hk'⟩ := findField_spec _ _ _ hk
    exact ⟨hnt, hv, _, rfl, hk'⟩

/-- **[G.38.E80]** A step cannot continue through a PDF operator. Its
signature contains only one partonic half-edge. -/
private theorem nextQuark_eq_none_of_pdfOp (wf : Γ.g.WellFormed) (h : Fin Γ.g.nH)
    (b : Parton nf) (hop : Γ.g.kind (Γ.g.vtx (Γ.g.pair h)) = .pdfOp b) :
    nextQuark h = none := by
  cases hn : nextQuark h with
  | none => rfl
  | some k =>
    exfalso
    obtain ⟨_, hv, f, hh, hk⟩ := nextQuark_spec h k hn
    let v := Γ.g.vtx (Γ.g.pair h)
    have hdual : Γ.g.field (Γ.g.pair h) = .antiquark f := by rw [wf.dual, hh]; rfl
    have hm (e : Fin Γ.g.nH) (he : Γ.g.vtx e = v) :
        Γ.g.field e ∈ ((Γ.g.halfEdgesAt v).val.map Γ.g.field) :=
      Multiset.mem_map.mpr ⟨e, by simpa [FGraph.halfEdgesAt] using he, rfl⟩
    have ha := hm (Γ.g.pair h) rfl
    have hq := hm k hv
    rw [hdual] at ha
    rw [hk] at hq
    have hsig : (Γ.g.kind v).signature = some {b.toField, .eikonal} := by
      rw [hop]
      cases b <;> rfl
    rcases wf.signature v _ hsig with hs | ⟨a, ha', hs⟩
    · rw [hs] at ha hq
      cases b <;> simp_all [Parton.toField]
    · rw [hop] at ha'
      cases ha'
      rw [hs] at ha hq
      cases b <;> simp_all [Parton.toField, FieldKind.dual]

/-- **[G.38.E80]** The tail of a quark walk contains only the destinations
of successful steps, with a quark field at each destination. -/
private theorem walkQuark_tail_spec (n : ℕ) (h k : Fin Γ.g.nH)
    (hk : k ∈ walkQuark n h) :
    (∃ f, Γ.g.field k = .quark f) ∧ Γ.g.kind (Γ.g.vtx k) ≠ .target ∧
      ∃ p, nextQuark p = some k := by
  induction n generalizing h with
  | zero => simp [walkQuark] at hk
  | succ n ih =>
    cases he : nextQuark h with
    | none => simp [walkQuark, he] at hk
    | some r =>
      simp only [walkQuark, he, List.mem_cons] at hk
      rcases hk with rfl | hk
      · obtain ⟨hnt, hv, f, _, hf⟩ := nextQuark_spec h k he
        exact ⟨⟨f, hf⟩, hv ▸ hnt, h, he⟩
      · exact ih r hk

/-- **[G.38.E82]** The successful PDF chain records its two walks with the
expected target and operator endpoints. -/
private theorem pdfChain_walk_data (t : Term Γ) (h₀ : Fin Γ.g.nH)
    (hs ks : List (Fin Γ.g.nH)) (s : ℂ) (k : Fin Γ.g.nH)
    (hc : pdfChain t = some (h₀ :: hs, ks, s)) (hk : ks.getLast? = some k) :
    ∃ (g₀ k₁ : Fin Γ.g.nH) (b : Parton nf),
      hs = walkQuark Γ.g.nH h₀ ∧ ks = g₀ :: walkQuark Γ.g.nH g₀ ∧
      (h₀ :: hs).getLast? = some k₁ ∧
      Γ.g.kind (Γ.g.vtx (Γ.g.pair k₁)) = .pdfOp b ∧
      Γ.g.kind (Γ.g.vtx (Γ.g.pair k)) = .target ∧
      Γ.g.kind (Γ.g.vtx h₀) = .target ∧
      (∃ f, Γ.g.field h₀ = .quark f) ∧ (∃ f, Γ.g.field g₀ = .quark f) := by
  unfold pdfChain at hc
  split at hc <;> try contradiction
  rename_i b z vT hpdf htarget
  dsimp only at hc
  split at hc <;> try contradiction
  rename_i sg h₀' hsign hstart
  split at hc <;> try contradiction
  rename_i v₂ hv₂
  split at hc <;> try contradiction
  rename_i g₀ hg₀
  split at hc <;> try contradiction
  rename_i hguard
  simp only [Option.some.injEq, Prod.mk.injEq, List.cons.injEq] at hc
  obtain ⟨⟨rfl, rfl⟩, rfl, rfl⟩ := hc
  have hvertex : Γ.g.kind vT = .target := by
    simpa using List.find?_some htarget
  have h₀'v : Γ.g.vtx h₀' = vT := by
    simpa [hList] using List.mem_of_find?_eq_some hstart
  have hq (v : Fin Γ.g.nV) (e : Fin Γ.g.nH)
      (hfind : (hList Γ v).find? (fun h => match Γ.g.field h with
        | .quark _ => true | _ => false) = some e) : ∃ f, Γ.g.field e = .quark f := by
    have hf := List.find?_some hfind
    cases he : Γ.g.field e <;> simp [he] at hf ⊢
  let k₁ := (h₀' :: walkQuark Γ.g.nH h₀').getLast (by simp)
  have hk₁ : (h₀' :: walkQuark Γ.g.nH h₀').getLast? = some k₁ :=
    List.getLast?_eq_some_getLast (by simp)
  refine ⟨g₀, k₁, b, rfl, rfl, hk₁, ?_, ?_, h₀'v ▸ hvertex, hq _ _ hstart, hq _ _ hg₀⟩
  · simp only [hk₁, Option.getD_some, Bool.and_eq_true, beq_iff_eq] at hguard
    tauto
  · simp only [hk, Option.getD_some, Bool.and_eq_true, beq_iff_eq] at hguard
    tauto

/-- **[G.38.E83]** Gluon half-edges of a successful fermion chain with
fermion external legs belong to emission vertices. -/
private theorem pdfChain_gluon_emission (t : Term Γ) (hs ks : List (Fin Γ.g.nH)) (s : ℂ)
    (hc : pdfChain t = some (hs, ks, s)) {a b : Parton nf} (ha : a ≠ .gluon) (hb : b ≠ .gluon)
    (hpdf : Γ.IsPDF b) (hlegs : partonicTreeLegs Γ a)
    (h : Fin Γ.g.nH) (hf : Γ.g.field h = .gluon) :
    (∃ f, Γ.g.kind (Γ.g.vtx h) = .qqg f) ∨ Γ.g.kind (Γ.g.vtx h) = .eikonalG := by
  rcases pdfChain_vertices t hs ks s hc (Γ.g.vtx h) with ht | ho | he | ⟨f, hqqg, _⟩
  · exfalso
    unfold partonicTreeLegs at hlegs
    have hm : (Γ.g.field h, Γ.side (Γ.g.vtx (Γ.g.pair h))) ∈
        ((↑(((List.finRange Γ.g.nH).filter fun k => Γ.g.kind (Γ.g.vtx k) == .target).map
          fun k => (Γ.g.field k, Γ.side (Γ.g.vtx (Γ.g.pair k))))) : Multiset _) := by
      rw [Multiset.mem_coe]
      exact List.mem_map.mpr ⟨h, by simp [ht], rfl⟩
    rw [hlegs, hf] at hm
    cases a <;> simp_all [Parton.toField, FieldKind.dual]
  · exfalso
    have ht : Γ.g.kind (Γ.g.vtx h) = .pdfOp b := by
      obtain ⟨v, w, _, hv, hw, _, _, hops⟩ := hpdf.ops
      cases hk : Γ.g.kind (Γ.g.vtx h) <;> simp [isPdfOp, hk] at ho
      rename_i b'
      rcases hops _ b' hk with hh | hh
      · rw [hh] at hk
        exact hk.symm.trans hv
      · rw [hh] at hk
        exact hk.symm.trans hw
    have hh := hpdf.op_orient h ht (by simp [hf])
    rw [hf] at hh
    cases b with
    | gluon => exact hb rfl
    | quark f => cases hc : Γ.side (Γ.g.vtx h) <;> simp [hc, Parton.toField, FieldKind.dual] at hh
    | antiquark f => cases hc : Γ.side (Γ.g.vtx h) <;> simp [hc, Parton.toField, FieldKind.dual] at hh
  · exact Or.inr he
  · exact Or.inl ⟨f, hqqg⟩

/-- **[G.38.E83]** An outgoing quark at a quark-gluon vertex is the
unique quark half-edge there. -/
private theorem qqg_quark_slot_eq (wf : Γ.g.WellFormed) (h k : Fin Γ.g.nH) (f : Fin nf)
    (hv : Γ.g.vtx h = Γ.g.vtx k) (hk : Γ.g.kind (Γ.g.vtx h) = .qqg f)
    (hhf : ∃ g, Γ.g.field h = .quark g) (hkf : ∃ g, Γ.g.field k = .quark g) : h = k := by
  let v := Γ.g.vtx h
  let p := fun e : Fin Γ.g.nH => match Γ.g.field e with | .quark _ => true | _ => false
  let es := (hList Γ v).filter p
  have hsig : (Γ.g.kind v).signature = some ({.quark f, .antiquark f, .gluon} :
      Multiset (FieldKind nf)) := by rw [hk]; rfl
  have hs : (Γ.g.halfEdgesAt v).val.map Γ.g.field = {.quark f, .antiquark f, .gluon} := by
    rcases wf.signature v _ hsig with hs | ⟨b, hb, _⟩
    · exact hs
    · rw [hk] at hb
      cases hb
  have hlen : es.length = 1 := by
    let isQ := fun x : FieldKind nf => match x with | .quark _ => true | _ => false
    have he : es.length = (((Γ.g.halfEdgesAt v).val.map Γ.g.field).filter (fun x => isQ x = true)).card := by
      rw [Multiset.filter_map, Multiset.card_map, FGraph.halfEdgesAt, Fin.univ_def]
      simp [es, hList, p, isQ]
    rw [he, hs]
    simp [isQ]
  obtain ⟨e, he⟩ := List.length_eq_one_iff.mp hlen
  obtain ⟨f₁, hf₁⟩ := hhf
  obtain ⟨f₂, hf₂⟩ := hkf
  have hm₁ : h ∈ es := by simp [es, p, hList, v, hf₁]
  have hm₂ : k ∈ es := by simp [es, p, hList, v, hf₂, hv]
  rw [he] at hm₁ hm₂
  simpa using (List.mem_singleton.mp hm₁).trans (List.mem_singleton.mp hm₂).symm

/-- **[G.38.E83]** Every interior half-edge of the PDF chain is an
outgoing quark at a quark-gluon vertex. -/
private theorem pdfChain_tail_emission (t : Term Γ) (hs ks : List (Fin Γ.g.nH)) (s : ℂ)
    (wf : Γ.g.WellFormed) (hc : pdfChain t = some (hs, ks, s))
    (hwalk : ∀ k ∈ hs.tail ++ ks.tail, (∃ f, Γ.g.field k = .quark f) ∧
      Γ.g.kind (Γ.g.vtx k) ≠ .target ∧ ∃ p, nextQuark p = some k)
    (k : Fin Γ.g.nH) (hk : k ∈ hs.tail ++ ks.tail) :
    ∃ f, Γ.g.kind (Γ.g.vtx k) = .qqg f := by
  obtain ⟨⟨f, hf⟩, hnt, p, hp⟩ := hwalk k hk
  obtain ⟨_, hv, _, _, _⟩ := nextQuark_spec p k hp
  rcases pdfChain_vertices t hs ks s hc (Γ.g.vtx k) with ht | ho | he | ⟨g, hg, _⟩
  · exact (hnt ht).elim
  · exfalso
    cases hh : Γ.g.kind (Γ.g.vtx k) <;> simp [isPdfOp, hh] at ho
    rw [nextQuark_eq_none_of_pdfOp wf p _ (hv ▸ hh)] at hp
    contradiction
  · exfalso
    have hs : (Γ.g.kind (Γ.g.vtx k)).signature =
        some ({.eikonal, .eikonal, .gluon} : Multiset (FieldKind nf)) := by rw [he]; rfl
    have hm : FieldKind.quark f ∈
        ((Γ.g.halfEdgesAt (Γ.g.vtx k)).val.map Γ.g.field) :=
      Multiset.mem_map.mpr ⟨k, by simp [FGraph.halfEdgesAt], hf⟩
    rcases wf.signature _ _ hs with hh | ⟨_, hh, _⟩
    · simp [hh] at hm
    · rw [he] at hh
      cases hh
  · exact ⟨g, hg⟩

/-- **[G.38.E84]** Order-two successful walks in the fermion channel
account for both gluon ends exactly once and contract distinct target legs. -/
private theorem pdfChain_order_two_data (t : Term Γ) {a b : Parton nf}
    (ha : a ≠ .gluon) (hb : b ≠ .gluon)
    (hpdf : Γ.IsPDF b) (hlegs : partonicTreeLegs Γ a) (horder : Γ.g.gPower = 2)
    (h₀ : Fin Γ.g.nH) (hs ks : List (Fin Γ.g.nH)) (s : ℂ) (k : Fin Γ.g.nH)
    (hc : pdfChain t = some (h₀ :: hs, ks, s)) (hk : ks.getLast? = some k) :
    ∃ h : Fin Γ.g.nH, gluonReps (Γ := Γ) = [h] ∧ h ≠ Γ.g.pair h ∧
      (∀ e ∈ [h, Γ.g.pair h], findField Γ (Γ.g.vtx e) .gluon 0 = some e) ∧
      (∀ e ∈ hs ++ ks.tail, ∃ f, Γ.g.kind (Γ.g.vtx e) = .qqg f) ∧
      (((ks.tail ++ hs).map Γ.g.vtx) ++
        (List.finRange Γ.g.nV).filter (fun v => Γ.g.kind v == .eikonalG)).Perm
        [Γ.g.vtx h, Γ.g.vtx (Γ.g.pair h)] ∧
      h₀ ≠ Γ.g.pair k ∧ Γ.g.kind (Γ.g.vtx h₀) = .target ∧
      Γ.g.kind (Γ.g.vtx (Γ.g.pair k)) = .target ∧
      (∃ f, Γ.g.field h₀ = .quark f ∨ Γ.g.field h₀ = .antiquark f) ∧
      (∃ f, Γ.g.field (Γ.g.pair k) = .quark f ∨ Γ.g.field (Γ.g.pair k) = .antiquark f) := by
  classical
  have hends := pdfChain_gluon_emission t (h₀ :: hs) ks s hc ha hb hpdf hlegs
  rcases gluonReps_eq_nil_or_singleton hpdf.wf horder hends with hnil | ⟨h, hrep⟩
  · exfalso
    have hgl (e : Fin Γ.g.nH) : Γ.g.field e ≠ .gluon := by
      intro hg
      have hp : Γ.g.field (Γ.g.pair e) = .gluon := by rw [hpdf.wf.dual, hg]; rfl
      by_cases he : e < Γ.g.pair e
      · have hm : e ∈ gluonReps (Γ := Γ) := by simp [gluonReps, he, hg]
        simp [hnil] at hm
      · have he' : Γ.g.pair e < e := lt_of_le_of_ne (le_of_not_gt he) (hpdf.wf.no_external e)
        have hm : Γ.g.pair e ∈ gluonReps (Γ := Γ) := by simp [gluonReps, he', hp, Γ.g.pair_invol]
        simp [hnil] at hm
    have hpow (v : Fin Γ.g.nV) : (Γ.g.kind v).gPower = 0 := by
      rcases pdfChain_vertices t (h₀ :: hs) ks s hc v with ht | ho | he | ⟨f, hf, _⟩
      · simp [ht, VertexKind.gPower]
      · cases hkind : Γ.g.kind v <;> simp [isPdfOp, hkind, VertexKind.gPower] at ho ⊢
      · obtain ⟨e, _, hge⟩ := emission_gluon_exists hpdf.wf v (Or.inr he)
        exact (hgl e hge).elim
      · obtain ⟨e, _, hge⟩ := emission_gluon_exists hpdf.wf v (Or.inl ⟨f, hf⟩)
        exact (hgl e hge).elim
    simp [FGraph.gPower, hpow] at horder
  obtain ⟨g₀, k₁, b', rfl, rfl, hk₁, hb', hkt, h₀t, ⟨f₀, hf₀⟩, ⟨f₁, hf₁⟩⟩ :=
    pdfChain_walk_data t h₀ hs ks s k hc hk
  let w₁ := walkQuark Γ.g.nH h₀
  let w₂ := walkQuark Γ.g.nH g₀
  have hwalk (e : Fin Γ.g.nH) (he : e ∈ w₁ ++ w₂) :
      (∃ f, Γ.g.field e = .quark f) ∧ Γ.g.kind (Γ.g.vtx e) ≠ .target ∧
        ∃ p, nextQuark p = some e := by
    rcases List.mem_append.mp he with h₁ | h₂
    · exact walkQuark_tail_spec _ _ _ h₁
    · exact walkQuark_tail_spec _ _ _ h₂
  have hkind := pdfChain_tail_emission t (h₀ :: w₁) (g₀ :: w₂) s hpdf.wf hc hwalk
  have hstop : nextQuark k = none := by simp [nextQuark, hkt]
  have hw₁ := walkQuark_isChain _ _ _ hk₁ (nextQuark_eq_none_of_pdfOp hpdf.wf k₁ b' hb')
  have hw₂ := walkQuark_isChain _ _ _ hk hstop
  have hd := quarkWalk_disjoint_of_last_ne (h₀ :: w₁) (g₀ :: w₂) hw₁ hw₂ (by
    rw [hk₁, hk]
    intro he
    have hh := Option.some.inj he
    rw [hh, hkt] at hb'
    contradiction)
  have hn : (w₂ ++ w₁).Nodup := by
    apply List.nodup_append'.mpr
    refine ⟨(quarkWalk_nodup_of_isChain (g₀ :: w₂) hw₂).tail,
      (quarkWalk_nodup_of_isChain (h₀ :: w₁) hw₁).tail, ?_⟩
    intro e he₂ he₁
    exact hd (List.mem_cons_of_mem _ he₁) (List.mem_cons_of_mem _ he₂)
  let vs := ((w₂ ++ w₁).map Γ.g.vtx) ++
    (List.finRange Γ.g.nV).filter (fun v => Γ.g.kind v == .eikonalG)
  have hrev (e : Fin Γ.g.nH) (he : e ∈ w₂ ++ w₁) : e ∈ w₁ ++ w₂ := by
    simpa [List.mem_append, or_comm] using he
  have hvs : ∀ v, v ∈ vs ↔ (∃ f, Γ.g.kind v = .qqg f) ∨ Γ.g.kind v = .eikonalG := by
    intro v
    constructor
    · intro hv
      rcases List.mem_append.mp hv with hv | hv
      · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hv
        exact Or.inl (hkind e (hrev e he))
      · exact Or.inr (by simpa using hv)
    · rintro (⟨f, hf⟩ | he)
      · rcases pdfChain_vertices t (h₀ :: w₁) (g₀ :: w₂) s hc v with
          ht | ho | he | ⟨_, _, e, hm, hv⟩
        · simp [hf] at ht
        · simp [isPdfOp, hf] at ho
        · simp [hf] at he
        · exact List.mem_append_left _ (List.mem_map.mpr
            ⟨e, by simpa [List.mem_append, or_comm] using hm, hv⟩)
      · exact List.mem_append_right _ (by simp [he])
  have hvsN : vs.Nodup := by
    apply List.nodup_append'.mpr
    refine ⟨hn.map_on ?_, (List.nodup_finRange _).filter _, ?_⟩
    · intro e he r hr hvr
      obtain ⟨f, hf⟩ := hkind e (hrev e he)
      exact qqg_quark_slot_eq hpdf.wf e r f hvr hf (hwalk e (hrev e he)).1 (hwalk r (hrev r hr)).1
    · intro v hv he
      obtain ⟨e, hm, rfl⟩ := List.mem_map.mp hv
      obtain ⟨f, hf⟩ := hkind e (hrev e hm)
      simp [hf] at he
  have hv := pdfFactorVertices_perm hpdf.wf h hrep vs hvsN hvs hends
  have hgl : Γ.g.field h = .gluon := by
    have hm : h ∈ gluonReps (Γ := Γ) := hrep ▸ by simp
    exact (show h < Γ.g.pair h ∧ Γ.g.field h = .gluon by simpa [gluonReps] using hm).2
  have hgp : Γ.g.field (Γ.g.pair h) = .gluon := by rw [hpdf.wf.dual, hgl]; rfl
  have hslots (e : Fin Γ.g.nH) (he : e ∈ [h, Γ.g.pair h]) :
      findField Γ (Γ.g.vtx e) .gluon 0 = some e := by
    have hf : Γ.g.field e = .gluon := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl <;> assumption
    exact findField_gluon_of_emission hpdf.wf e hf (hends e hf)
  have hkp : ∃ f, Γ.g.field (Γ.g.pair k) = .antiquark f := by
    rcases List.mem_cons.mp (List.mem_of_getLast? hk) with rfl | hkm
    · exact ⟨f₁, by rw [hpdf.wf.dual, hf₁]; rfl⟩
    · obtain ⟨f, hf⟩ := (walkQuark_tail_spec _ _ _ hkm).1
      exact ⟨f, by rw [hpdf.wf.dual, hf]; rfl⟩
  obtain ⟨f, hf⟩ := hkp
  have hne : h₀ ≠ Γ.g.pair k := by
    intro he
    rw [he, hf] at hf₀
    contradiction
  exact ⟨h, hrep, fun he => hpdf.wf.no_external h he.symm, hslots, hkind, hv,
    hne, h₀t, hkt, ⟨f₀, Or.inl hf₀⟩, ⟨f, Or.inr hf⟩⟩

/-- **[G.38.E81]** With a single gluon sewn to distinct factor vertices,
the open-fermion PDF numerator splits into a fixed Wilson factor and a
homogeneous core. Inactive walks contribute the zero core. -/
private theorem quarkPDFNumerator_regulator_split (t : Term Γ) (L : FullLoop Γ)
    (c : Fin Γ.g.loops → ℤ) (lp : ℝ) (d : ℂ)
    (hl : ∀ e, t.lsub e = MomSub.id Γ) (hins : ∀ e, t.ins e = 1)
    (hq : t.kin.q.minus = 0 ∧ t.kin.q.perp = 0)
    (hL : ∀ j, (L j).minus = 0 ∧ (L j).perp = 0)
    (hdata : ∀ h₀ hs ks s k, pdfChain t = some (h₀ :: hs, ks, s) → ks.getLast? = some k →
      ∃ h : Fin Γ.g.nH, gluonReps (Γ := Γ) = [h] ∧ h ≠ Γ.g.pair h ∧
        (∀ e ∈ [h, Γ.g.pair h], findField Γ (Γ.g.vtx e) .gluon 0 = some e) ∧
        (∀ e ∈ hs ++ ks.tail, ∃ f, Γ.g.kind (Γ.g.vtx e) = .qqg f) ∧
        (((ks.tail ++ hs).map Γ.g.vtx) ++
          (List.finRange Γ.g.nV).filter (fun v => Γ.g.kind v == .eikonalG)).Perm
          [Γ.g.vtx h, Γ.g.vtx (Γ.g.pair h)] ∧
        h₀ ≠ Γ.g.pair k ∧ Γ.g.kind (Γ.g.vtx h₀) = .target ∧
        Γ.g.kind (Γ.g.vtx (Γ.g.pair k)) = .target ∧
        (∃ f, Γ.g.field h₀ = .quark f ∨ Γ.g.field h₀ = .antiquark f) ∧
        (∃ f, Γ.g.field (Γ.g.pair k) = .quark f ∨ Γ.g.field (Γ.g.pair k) = .antiquark f))
    (hres : ∀ e, t.res e = none := by exact fun _ => rfl)
    (hvs : ∀ e, t.vsub e = MomSub.id Γ := by exact fun _ => rfl) :
    ∃ (F : ℝ → ℝ → ℝ → ℂ) (j : ℤ),
      (∀ ρ lm η, quarkPDFNumerator t (hardPoint L c lp lm ρ) η d =
        eikLinesD t (hardPoint L c lp 0 1) η * F ρ lm η) ∧
      ∀ ρ > 0, ∀ lm η,
        F ρ ((ρ ^ 2) * lm) η = (ρ : ℂ) ^ j * F 1 lm ((ρ ^ 2)⁻¹ * η) := by
  unfold quarkPDFNumerator
  split
  · rename_i h₀ hs ks s hchain
    split
    · refine ⟨fun _ _ _ => 0, 0, ?_, ?_⟩ <;> simp
    · rename_i k hk
      obtain ⟨h, hgl, hh, hslots, hkind, hv, hne, h₀t, hkt, hf, hkf⟩ :=
        hdata h₀ hs ks s k hchain hk
      let C : ℂ := (1 / ((Nat.factorial Γ.g.nV : ℂ) * (Nat.factorial Γ.g.nH : ℂ))) *
        (-1 : ℂ) ^ closedFermionLoops (Γ := Γ)
      let degree : ℤ := (ks.map quarkDeg).sum - 1 + ((h₀ :: hs).map quarkDeg).sum + gluonDeg h -
        (if Γ.g.kind (Γ.g.vtx h) == .eikonalG then 1 else 0) -
        (if Γ.g.kind (Γ.g.vtx (Γ.g.pair h)) == .eikonalG then 1 else 0)
      refine ⟨fun ρ lm η => C * quarkContraction t h₀ (Γ.g.pair k)
        (pdfMatD t (hardPoint L c lp lm ρ) η d (h₀ :: hs) ks s), degree + 1, ?_, ?_⟩
      · intro ρ lm η
        rw [eikLinesD_ray t L c lp lm ρ η hl hq hL]
        change (C * _) * _ = _
        ring
      · intro ρ hρ m η
        have hM := pdfMatD_single_gluon_ray hρ.ne' t L c lp m η d (h₀ :: hs) ks s h
          hgl hkind hh hslots hv hl hins hq hL hres hvs
        dsimp only at hM ⊢
        rw [hM, quarkContraction_ray hρ.ne' t _ _ hne h₀t hkt hf hkf]
        change C * ((ρ : ℂ) ^ (degree + 1) * _) = _
        ring
  · refine ⟨fun _ _ _ => 0, 0, ?_, ?_⟩ <;> simp

/-- **[G.38.E85]** The base PDF term has the open-chain regulator split
on a fermion target. A gluon operator never activates the quark walk. -/
private theorem quarkPDFNumerator_base_regulator_split {a b : Parton nf} (ha : a ≠ .gluon)
    (hpdf : Γ.IsPDF b) (hlegs : partonicTreeLegs Γ a) (horder : Γ.g.gPower = 2)
    (R : MomentumRouting Γ) (kin : Kin nf) (z : ℝ) (hkin : kin.pdf = some (b, z))
    (hx : kin.x = 0) (L : FullLoop Γ) (c : Fin Γ.g.loops → ℤ) (lp : ℝ) (d : ℂ)
    (hL : ∀ j, (L j).minus = 0 ∧ (L j).perp = 0) :
    let t := Term.base kin R
    ∃ (F : ℝ → ℝ → ℝ → ℂ) (j : ℤ),
      (∀ ρ lm η, quarkPDFNumerator t (hardPoint L c lp lm ρ) η d =
        eikLinesD t (hardPoint L c lp 0 1) η * F ρ lm η) ∧
      ∀ ρ > 0, ∀ lm η,
        F ρ ((ρ ^ 2) * lm) η = (ρ : ℂ) ^ j * F 1 lm ((ρ ^ 2)⁻¹ * η) := by
  dsimp only
  by_cases hb : b = .gluon
  · subst b
    have hc : pdfChain (Term.base kin R) = none := by
      unfold pdfChain
      simp only [Term.base, hkin]
      cases h : (List.finRange Γ.g.nV).find? (fun v => Γ.g.kind v == VertexKind.target)
      all_goals simp
    refine ⟨fun _ _ _ => 0, 0, ?_, ?_⟩ <;> simp [quarkPDFNumerator, hc]
  · exact quarkPDFNumerator_regulator_split _ L c lp d (fun _ => rfl) (fun _ => rfl)
      (pdfBase_q_collinear kin R hx) hL
      (pdfChain_order_two_data _ ha hb hpdf hlegs horder)

/-- **[G.38.E86]** The shared external label has degree zero, and sewing
a linear end through `fusionEnd` preserves its ray map. -/
private theorem fusionEnd_ray (ρ : ℂ) (x : GEnd) (k : ℤ)
    (hx : x = .label → k = 0) :
    fusionEnd Γ (x.ray k ρ) = (fusionEnd Γ x).ray k ρ := by
  cases x with
  | lin ts => rfl
  | label =>
    have hk := hx rfl
    subst k
    simp [fusionEnd, GEnd.ray, Chain.rayTerm, Chain.ftMap, Chain.fscale, Chain.Atom.map,
      Chain.Atom.wt]

/-- **[G.38.E86]** The three-line chain with two external gluon insertions
has the line degree plus the sum of the two sewn degrees. -/
private theorem fusionChain_ray {ρ : ℝ} (hρ : ρ ≠ 0)
    (t : Term Γ) (H₁ Hρ : HardSplit Γ) (η₁ ηρ : ℝ)
    (hs : List (Fin Γ.g.nH)) (l r : Fin Γ.g.nH)
    (x y : GEnd) (kx ky : ℤ)
    (hx : x = .label → kx = 0) (hy : y = .label → ky = 0)
    (hq : ∀ e ∈ hs, quarkLineD t Hρ ηρ e = (quarkLineD t H₁ η₁ e).map
      (Chain.rayTerm rayW (quarkDeg e) (ρ : ℂ) id))
    (hkind : ∀ e ∈ hs.tail, ∃ f, Γ.g.kind (Γ.g.vtx e) = .qqg f)
    (hl : findField Γ (Γ.g.vtx l) .gluon 0 = some l)
    (hr : findField Γ (Γ.g.vtx r) .gluon 0 = some r)
    (hlr : l ≠ r) (hpair : Γ.g.pair l ≠ r)
    (hvertices : (hs.tail.map Γ.g.vtx).Perm [Γ.g.vtx l, Γ.g.vtx r]) :
    let ch := fun x y =>
      ([(l, (1, fusionEnd Γ x, fusionEnd Γ x)), (r, (1, fusionEnd Γ y, fusionEnd Γ y))] :
        List (Fin Γ.g.nH × (ℂ × GEnd × GEnd)))
    chainLineD t Hρ ηρ .metric hs (ch (x.ray kx ρ) (y.ray ky ρ)) =
      (chainLineD t H₁ η₁ .metric hs (ch x y)).map
        (Chain.rayTerm rayW ((hs.map quarkDeg).sum + (kx + ky)) (ρ : ℂ) id) := by
  classical
  dsimp only
  let ch : GEnd → GEnd → List (Fin Γ.g.nH × (ℂ × GEnd × GEnd)) := fun x y =>
    [(l, (1, fusionEnd Γ x, fusionEnd Γ x)), (r, (1, fusionEnd Γ y, fusionEnd Γ y))]
  let degree := fun v => if v = Γ.g.vtx l then kx else ky
  have hvne : Γ.g.vtx l ≠ Γ.g.vtx r := by
    intro he
    rw [he, hr] at hl
    exact hlr (Option.some.inj hl).symm
  have hfindL (x y : GEnd) : (ch x y).find?
      (fun z => z.1 == l || Γ.g.pair z.1 == l) =
        some (l, (1, fusionEnd Γ x, fusionEnd Γ x)) := by simp [ch]
  have hfindR (x y : GEnd) : (ch x y).find?
      (fun z => z.1 == r || Γ.g.pair z.1 == r) =
        some (r, (1, fusionEnd Γ y, fusionEnd Γ y)) := by simp [ch, hlr, hpair]
  have hdeg (e : GEnd) (k : ℤ) (b : Bool) :
      endDeg (fusionEnd Γ e) k false b = k := by cases e <;> rfl
  have hv (e : Fin Γ.g.nH) (he : e ∈ hs.tail) :
      vertexLineD t .metric (ch (x.ray kx ρ) (y.ray ky ρ)) (Γ.g.vtx e) =
        (vertexLineD t .metric (ch x y) (Γ.g.vtx e)).map
          (Chain.rayTerm rayW (degree (Γ.g.vtx e)) (ρ : ℂ) id) := by
    have hm := hvertices.mem_iff.mp (List.mem_map.mpr ⟨e, he, rfl⟩)
    obtain ⟨f, hf⟩ := hkind e he
    have hn (f' : Fin nf) : Γ.g.kind (Γ.g.vtx e) ≠ .current f' := by simp [hf]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with hm | hm
    · simp [hm, degree]
      simpa only [beq_self_eq_true, ite_true, hdeg] using
        vertexLineD_ray hρ t .metric _ _ _ (fun f' => hm ▸ hn f') l l hl
          _ _ kx kx 1 (hfindL x y) (hfindL _ _) (by simp [fusionEnd_ray _ x kx hx])
    · simp [hm, degree, hvne.symm]
      simpa only [beq_self_eq_true, ite_true, hdeg] using
        vertexLineD_ray hρ t .metric _ _ _ (fun f' => hm ▸ hn f') r r hr
          _ _ ky ky 1 (hfindR x y) (hfindR _ _) (by simp [fusionEnd_ray _ y ky hy])
  change chainLineD t Hρ ηρ .metric hs (ch (x.ray kx ρ) (y.ray ky ρ)) = _
  rw [chainLineD_ray (by exact_mod_cast hρ) t H₁ Hρ η₁ ηρ .metric hs _ _ degree 0
    hq hv hkind (by simp [ch])]
  have hc := (hvertices.map degree).sum_eq
  simp only [List.map_map, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hc
  have hcount : (hs.tail.map fun e => degree (Γ.g.vtx e)).sum = kx + ky :=
    hc.trans (by simp [degree, hvne.symm])
  simp only [chainElemsDeg, hcount, add_zero, ch]

/-- **[G.38.E85]** At fixed measured plus momentum the open quark
numerator gives a scaleless real cut on a fermion target. -/
private theorem pdfReal_quark_eq_zero {a b : Parton nf} (ha : a ≠ .gluon)
    (hpdf : Γ.IsPDF b) (hlegs : partonicTreeLegs Γ a) (horder : Γ.g.gPower = 2)
    (R : MomentumRouting Γ) (kin : Kin nf) (z : ℝ) (hkin : kin.pdf = some (b, z))
    (hx : kin.x = 0) (L : FullLoop Γ) (c : Fin Γ.g.loops → ℤ) (w h : Fin Γ.g.nH)
    (ε : ℂ) (hL : ∀ j, (L j).minus = 0 ∧ (L j).perp = 0) :
    pdfReal radialDimReg (Term.base kin R) L c w h (quarkPDFNumerator (Term.base kin R)) z ε = 0 := by
  apply pdfReal_eq_zero_of_radial
  intro slope lp p0 pp _ _ hs
  have hpin := pdfPropMom_minus_zero (Term.base kin R) L h rfl (pdfBase_q_collinear kin R hx) hL
  obtain ⟨F, j, hnum, hscale⟩ := quarkPDFNumerator_base_regulator_split ha hpdf hlegs
    horder R kin z hkin hx L c lp (4 - 2 * ε) hL
  refine pdfReal_single_power_of_eikonal _ _ _ L c lp (slope h) pp p0.minus _ hs hpin
    (fun ρ η => F ρ (ρ ^ 2 * (slope h / (2 * pp))) η) j (fun ρ η => hnum ρ _ η) ?_
  intro ρ hρ
  exact Eventually.of_forall fun η => by simpa using hscale ρ hρ (slope h / (2 * pp)) η

/-- **[G.38.E85]** An interior plus momentum of a virtual loop on a base
quark chain has a single-power radial profile. -/
private theorem pdfVirtual_quark_eq_zero {a b : Parton nf}
    (hab : a = b) (hpdf : Γ.IsPDF b) (hlegs : partonicTreeLegs Γ a) (horder : Γ.g.gPower = 2)
    (R : MomentumRouting Γ) (kin : Kin nf) (hkin : kin.pdf = some (b, 1)) (hx : kin.x = 0)
    (L : FullLoop Γ) (c : Fin Γ.g.loops → ℤ) (ε : ℂ)
    (hL : ∀ j, (L j).minus = 0 ∧ (L j).perp = 0) :
    virtualLoop radialDimReg (Term.base kin R) L c (quarkPDFNumerator (Term.base kin R)) ε = 0 := by
  apply virtualLoop_eq_zero_of_radial
  intro slope lines bps B _ lp _
  by_cases ha : a = .gluon
  · have hb : b = .gluon := hab.symm.trans ha
    have hn : pdfChain (Term.base kin R) = none := by
      unfold pdfChain
      simp only [Term.base, hkin, hb]
      cases (List.finRange Γ.g.nV).find? (fun v => Γ.g.kind v == VertexKind.target) <;> simp
    refine ⟨0, 0, fun ρ _ => ?_⟩
    simpa only [quarkPDFNumerator, hn, integral_zero, zero_mul] using
      (tendsto_const_nhds (x := (0 : ℂ))).limUnder_eq
  · obtain ⟨F, j, hnum, hscale⟩ := quarkPDFNumerator_base_regulator_split ha hpdf hlegs
      horder R kin 1 hkin hx L c lp (4 - 2 * ε) hL
    exact pdfVirtual_single_power_of_eikonal _ _ _ _ _ _ _ F j hnum hscale

/-- **[G.38.E87]** A three-line walk ending at the target or operator
passes through two distinct quark-gluon vertices at order two. -/
private theorem threeLineWalk_emissions (wf : Γ.g.WellFormed)
    (hcur : ∀ v, (Γ.g.kind v).photonFlavor = none) (horder : Γ.g.gPower = 2)
    (h₀ h₁ h₂ : Fin Γ.g.nH)
    (h₁step : nextQuark h₀ = some h₁) (h₂step : nextQuark h₁ = some h₂)
    (hstop : nextQuark h₂ = none) :
    (∃ f, Γ.g.kind (Γ.g.vtx h₁) = .qqg f) ∧
      (∃ f, Γ.g.kind (Γ.g.vtx h₂) = .qqg f) ∧ Γ.g.vtx h₁ ≠ Γ.g.vtx h₂ ∧
      ∀ v, v ≠ Γ.g.vtx h₁ → v ≠ Γ.g.vtx h₂ → (Γ.g.kind v).gPower = 0 := by
  obtain ⟨h₁nt, h₁v, f₁, hq₀, hq₁⟩ := nextQuark_spec h₀ h₁ h₁step
  obtain ⟨h₂nt, h₂v, f₂, hq₁', hq₂⟩ := nextQuark_spec h₁ h₂ h₂step
  have hprev (e : Fin Γ.g.nH) (f : Fin nf) (v : Fin Γ.g.nV)
      (hf : Γ.g.field e = .quark f) (hv : Γ.g.vtx (Γ.g.pair e) = v)
      (k : Fin Γ.g.nH) (hk : Γ.g.field k = .quark f) (hkv : Γ.g.vtx k = v)
      (hlt : Γ.g.kind v ≠ .target) :
      (∃ g, Γ.g.kind v = .qqg g) ∨
        (∃ g j, Γ.g.kind v = .ctQuark g j) ∨
        (∃ g j, Γ.g.kind v = .ctQQG g j) := by
    have hdual : Γ.g.field (Γ.g.pair e) = .antiquark f := by rw [wf.dual, hf]; rfl
    have hmem (r : Fin Γ.g.nH) (hr : Γ.g.vtx r = v) :
        Γ.g.field r ∈ ((Γ.g.halfEdgesAt v).val.map Γ.g.field) :=
      Multiset.mem_map.mpr ⟨r, by simpa [FGraph.halfEdgesAt] using hr, rfl⟩
    have ha := hmem (Γ.g.pair e) hv
    have hq := hmem k hkv
    rw [hdual] at ha
    rw [hk] at hq
    have hcheck (s : Multiset (FieldKind nf)) (hs : (Γ.g.kind v).signature = some s)
        (hn : ∀ b, Γ.g.kind v ≠ .pdfOp b) (hm : FieldKind.quark f ∉ s) : False := by
      rcases wf.signature v s hs with he | ⟨b, hb, _⟩
      · exact hm (he ▸ hq)
      · exact hn b hb
    cases he : Γ.g.kind v
    case qqg g => exact Or.inl ⟨g, rfl⟩
    case ctQuark g j => exact Or.inr (Or.inl ⟨g, j, rfl⟩)
    case ctQQG g j => exact Or.inr (Or.inr ⟨g, j, rfl⟩)
    case target => exact (hlt he).elim
    case current g => simpa [he] using hcur v
    case ctCurrent g j => simpa [he] using hcur v
    case pdfOp b =>
      have hsig : (Γ.g.kind v).signature = some {b.toField, .eikonal} := by
        rw [he]
        cases b <;> rfl
      rcases wf.signature v _ hsig with hs | ⟨b', hb, hs⟩
      · rw [hs] at ha hq
        cases b <;> simp_all [Parton.toField]
      · rw [he] at hb
        cases hb
        rw [hs] at ha hq
        cases b <;> simp_all [Parton.toField, FieldKind.dual]
    all_goals
      exfalso
      refine hcheck _ (by rw [he]; rfl) (by simp [he]) ?_
      simp
  have h₁kind := hprev h₀ f₁ (Γ.g.vtx h₁) hq₀ h₁v.symm h₁ hq₁ rfl (h₁v ▸ h₁nt)
  have h₂kind := hprev h₁ f₂ (Γ.g.vtx h₂) hq₁' h₂v.symm h₂ hq₂ rfl (h₂v ▸ h₂nt)
  have hne : Γ.g.vtx h₁ ≠ Γ.g.vtx h₂ := by
    intro hsame
    have hfields : f₁ = f₂ := by rw [hq₁] at hq₁'; exact FieldKind.quark.inj hq₁'
    subst f₂
    have hget (e k : Fin Γ.g.nH) (hn : nextQuark e = some k)
        (hq : Γ.g.field e = .quark f₁) :
        findField Γ (Γ.g.vtx k) (.quark f₁) 0 = some k := by
      obtain ⟨hnt, hv, _, _, _⟩ := nextQuark_spec e k hn
      simpa [nextQuark, hnt, hq, hv] using hn
    have hsame' := hget h₀ h₁ h₁step hq₀
    rw [hsame, hget h₁ h₂ h₂step hq₁] at hsame'
    have heq := Option.some.inj hsame'
    rw [← heq, hstop] at h₂step
    contradiction
  have hweight (v : Fin Γ.g.nV)
      (hv : (∃ g, Γ.g.kind v = .qqg g) ∨ (∃ g j, Γ.g.kind v = .ctQuark g j) ∨
        (∃ g j, Γ.g.kind v = .ctQQG g j)) :
      1 ≤ (Γ.g.kind v).gPower ∧ ((Γ.g.kind v).gPower = 1 → ∃ g, Γ.g.kind v = .qqg g) := by
    rcases hv with ⟨g, hg⟩ | ⟨g, j, hg⟩ | ⟨g, j, hg⟩
    · rw [hg]
      simp [VertexKind.gPower]
    all_goals
      have hj := wf.ct_pos v j (by rw [hg]; rfl)
      simp only [hg, VertexKind.gPower]
      refine ⟨by omega, fun hz => ?_⟩
      omega
  have hp₁ := hweight _ h₁kind
  have hp₂ := hweight _ h₂kind
  have hsum : (Γ.g.kind (Γ.g.vtx h₁)).gPower + (Γ.g.kind (Γ.g.vtx h₂)).gPower ≤ 2 := by
    rw [← horder]
    have hh := Finset.sum_le_sum_of_subset (f := fun v => (Γ.g.kind v).gPower)
      (Finset.subset_univ ({Γ.g.vtx h₁, Γ.g.vtx h₂} : Finset _))
    rw [Finset.sum_insert (by simp [hne]), Finset.sum_singleton] at hh
    exact hh
  refine ⟨hp₁.2 (by omega), hp₂.2 (by omega), hne, ?_⟩
  intro v hv₁ hv₂
  have hn : v ∉ ({Γ.g.vtx h₁, Γ.g.vtx h₂} : Finset _) := by simp [hv₁, hv₂]
  have ht := Finset.sum_le_sum_of_subset (f := fun v => (Γ.g.kind v).gPower)
    (Finset.subset_univ (insert v ({Γ.g.vtx h₁, Γ.g.vtx h₂} : Finset _)))
  rw [Finset.sum_insert hn, Finset.sum_insert (by simp [hne]), Finset.sum_singleton] at ht
  change _ ≤ Γ.g.gPower at ht
  omega

/-- **[G.38.E88]** The filtered Dirac reduction preserves a common ray
degree. Its spinor conjugation drops out under the ordinary trace. -/
private theorem flatMatD_filter_trace_ray {ρ : ℝ} (hρ : ρ ≠ 0)
    (H₁ Hρ : HardSplit Γ) (h₁ : H₁.extra = false) (h₂ : Hρ.extra = false)
    (hlsq : Hρ.lsq = H₁.lsq) (d : ℂ) (k : ℤ)
    (as bs : List (Chain.FTerm (Fin 4 → ℂ)))
    (hflat : bs = as.map (Chain.rayTerm rayW k (ρ : ℂ) id)) :
    (flatMatD Hρ d (bs.filter fun x => decide (x.1 ≠ 0))).trace =
      (ρ : ℂ) ^ k * (flatMatD H₁ d (as.filter fun x => decide (x.1 ≠ 0))).trace := by
  have hρC : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ
  rw [hflat, filter_rayTerm hρC, flatMatD_rayTerm Hρ h₂ hρC]
  have hid : Chain.ftMap (id : (Fin 4 → ℂ) → (Fin 4 → ℂ)) = id :=
    funext Chain.ftMap_id
  simp only [hid, List.map_id, flatMatD, h₂, h₁, hlsq, trace_spinBoost hρC]

/-- **[G.38.E88]** Each transverse-density term in the closed fermion
chain has degree zero before sewing, as does the mixture of such terms. -/
private theorem closedPDF_density_trace_ray {ρ : ℝ} (hρ : ρ ≠ 0)
    (t : Term Γ) (H₁ Hρ : HardSplit Γ) (η₁ ηρ : ℝ)
    (h₁ : H₁.extra = false) (h₂ : Hρ.extra = false) (hlsq : Hρ.lsq = H₁.lsq)
    (hs : List (Fin Γ.g.nH)) (l r : Fin Γ.g.nH) (d s : ℂ)
    (hq : ∀ e ∈ hs, quarkLineD t Hρ ηρ e = (quarkLineD t H₁ η₁ e).map
      (Chain.rayTerm rayW (quarkDeg e) (ρ : ℂ) id))
    (hkind : ∀ e ∈ hs.tail, ∃ f, Γ.g.kind (Γ.g.vtx e) = .qqg f)
    (hl : findField Γ (Γ.g.vtx l) .gluon 0 = some l)
    (hr : findField Γ (Γ.g.vtx r) .gluon 0 = some r)
    (hlr : l ≠ r) (hpair : Γ.g.pair l ≠ r)
    (hvertices : (hs.tail.map Γ.g.vtx).Perm [Γ.g.vtx l, Γ.g.vtx r])
    (a b : Model.SM.Adj) :
    let contracted := fun H η x y =>
      let ch := [(l, (1, fusionEnd Γ x, fusionEnd Γ x)), (r, (1, fusionEnd Γ y, fusionEnd Γ y))]
      let flat := fmul (chainLineD t H η .metric hs ch) (pdfJunction s)
      (flatMatD H d (flat.filter fun term => decide (term.1 ≠ 0))).trace
    ((gluonDensity d a b).map fun (w, x, y) => w * contracted Hρ ηρ x y).sum =
      (ρ : ℂ) ^ ((hs.map quarkDeg).sum - 1) *
        ((gluonDensity d a b).map fun (w, x, y) => w * contracted H₁ η₁ x y).sum := by
  dsimp only
  let k := (hs.map quarkDeg).sum - 1
  let C := fun H η x y =>
    let ch := [(l, (1, fusionEnd Γ x, fusionEnd Γ x)), (r, (1, fusionEnd Γ y, fusionEnd Γ y))]
    let flat := fmul (chainLineD t H η .metric hs ch) (pdfJunction s)
    (flatMatD H d (flat.filter fun term => decide (term.1 ≠ 0))).trace
  change ((gluonDensity d a b).map fun (w, x, y) => w * C Hρ ηρ x y).sum =
    (ρ : ℂ) ^ k * ((gluonDensity d a b).map fun (w, x, y) => w * C H₁ η₁ x y).sum
  have hρC : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ
  have htrace (x y : GEnd) (kx ky : ℤ) (hsum : kx + ky = 0)
      (hx : x = .label → kx = 0) (hy : y = .label → ky = 0)
      (hx' : x.ray kx (ρ : ℂ) = x) (hy' : y.ray ky (ρ : ℂ) = y) :
      C Hρ ηρ x y = (ρ : ℂ) ^ k * C H₁ η₁ x y := by
    have hch := fusionChain_ray hρ t H₁ Hρ η₁ ηρ hs l r x y kx ky hx hy
      hq hkind hl hr hlr hpair hvertices
    dsimp only at hch
    rw [hx', hy', hsum, add_zero] at hch
    apply flatMatD_filter_trace_ray hρ H₁ Hρ h₁ h₂ hlsq d k
    rw [hch]
    nth_rw 1 [pdfJunction_ray hρ]
    rw [← Chain.fmul_rayTerm hρC]
    rfl
  have hn : (GEnd.lin [(1, [.vec (cvec wilsonDir)])]).ray (-1) (ρ : ℂ) =
      .lin [(1, [.vec (cvec wilsonDir)])] := by
    exact (congrArg GEnd.lin (wilsonLine_ray hρ)).symm
  have hnb : (GEnd.lin [(1, [.vec (cvec (momentum 1))])]).ray 1 (ρ : ℂ) =
      .lin [(1, [.vec (cvec (momentum 1))])] := by
    exact (congrArg GEnd.lin (plusLine_ray hρ 1)).symm
  by_cases hab : a = b
  · simp only [gluonDensity, hab, ite_true, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    rw [htrace .label .label 0 0 (by norm_num) (by simp) (by simp) rfl rfl,
      htrace _ _ (-1) 1 (by norm_num) (by simp) (by simp) hn hnb,
      htrace _ _ 1 (-1) (by norm_num) (by simp) (by simp) hnb hn]
    ring
  · simp [gluonDensity, hab]

/-- **[G.38.E87]** A two-element walk tail exposes both successful
quark steps. -/
private theorem walkQuark_pair_steps (n : ℕ) (h₀ h₁ h₂ : Fin Γ.g.nH)
    (h : walkQuark n h₀ = [h₁, h₂]) :
    nextQuark h₀ = some h₁ ∧ nextQuark h₁ = some h₂ := by
  cases n with
  | zero => simp [walkQuark] at h
  | succ n =>
    cases he : nextQuark h₀ with
    | none => simp [walkQuark, he] at h
    | some e =>
      simp only [walkQuark, he, List.cons.injEq] at h
      obtain ⟨rfl, hh⟩ := h
      refine ⟨rfl, ?_⟩
      cases n with
      | zero => simp [walkQuark] at hh
      | succ n =>
        cases hk : nextQuark e with
        | none => simp [walkQuark, hk] at hh
        | some k =>
          simp only [walkQuark, hk, List.cons.injEq] at hh
          rw [hh.1]

/-- **[G.38.E87]** A zero-power vertex of a well-formed PDF graph is the
target or one of its two PDF operators. -/
private theorem pdf_kind_of_gPower_zero {b : Parton nf} (hp : Γ.IsPDF b) (v : Fin Γ.g.nV)
    (hz : (Γ.g.kind v).gPower = 0) : Γ.g.kind v = .target ∨ Γ.g.kind v = .pdfOp b := by
  cases hk : Γ.g.kind v <;> simp [hk, VertexKind.gPower] at hz ⊢
  case current f => simpa [hk] using hp.no_current v
  case ctCurrent f j => simpa [hk] using hp.no_current v
  case pdfOp a =>
    obtain ⟨l, r, _, hl, hr, _, _, hops⟩ := hp.ops
    rcases hops v a hk with hv | hv
    · rw [hv, hl] at hk
      exact (VertexKind.pdfOp.inj hk).symm
    · rw [hv, hr] at hk
      exact (VertexKind.pdfOp.inj hk).symm
  all_goals
    have hp' := hp.wf.ct_pos v _ (by rw [hk]; rfl)
    omega

/-- **[G.38.E87]** A gluon does not occupy an operator slot of a fermion
PDF graph. -/
private theorem pdfOp_gluon_impossible {b : Parton nf} (hb : b ≠ .gluon) (hp : Γ.IsPDF b)
    (e : Fin Γ.g.nH) (hg : Γ.g.field e = .gluon)
    (ho : Γ.g.kind (Γ.g.vtx e) = .pdfOp b) : False := by
  have h := hp.op_orient e ho (by simp [hg])
  rw [hg] at h
  cases b with
  | gluon => exact hb rfl
  | quark f => cases he : Γ.side (Γ.g.vtx e) <;> simp [he, Parton.toField, FieldKind.dual] at h
  | antiquark f => cases he : Γ.side (Γ.g.vtx e) <;> simp [he, Parton.toField, FieldKind.dual] at h

/-- **[G.38.E87]** The two half-edges selected by the external pinning
are distinct target legs. -/
private theorem externalPoint_legs (R : MomentumRouting Γ) (q : LC)
    (hL hR : Fin Γ.g.nH) (L : FullLoop Γ)
    (hpoint : externalPoint R q = some (hL, hR, L)) :
    Γ.g.kind (Γ.g.vtx hL) = .target ∧ Γ.g.kind (Γ.g.vtx hR) = .target ∧ hL ≠ hR := by
  simp only [externalPoint, Bind.bind, Option.bind_eq_some_iff, Pure.pure, Option.some.injEq,
    Prod.mk.injEq] at hpoint
  obtain ⟨l, hl, r, hr, k, hk, rfl, rfl, rfl⟩ := hpoint
  have hleft := List.find?_some hl
  have hright : Γ.side (Γ.g.vtx (Γ.g.pair r)) = false := by simpa using List.find?_some hr
  exact ⟨by simpa using List.mem_of_find?_eq_some hl, by simpa using List.mem_of_find?_eq_some hr,
    fun he => by rw [he, hright] at hleft; contradiction⟩

/-- **[G.38.E87]** Every target leg in the gluon channel is a gluon slot. -/
private theorem gluon_target_field (hlegs : partonicTreeLegs Γ .gluon)
    (e : Fin Γ.g.nH) (he : Γ.g.kind (Γ.g.vtx e) = .target) :
    Γ.g.field e = .gluon := by
  unfold partonicTreeLegs at hlegs
  have hm : (Γ.g.field e, Γ.side (Γ.g.vtx (Γ.g.pair e))) ∈
      ((↑(((List.finRange Γ.g.nH).filter fun k => Γ.g.kind (Γ.g.vtx k) == .target).map
        fun k => (Γ.g.field k, Γ.side (Γ.g.vtx (Γ.g.pair k))))) : Multiset _) := by
    rw [Multiset.mem_coe]
    exact List.mem_map.mpr ⟨e, by simp [he], rfl⟩
  rw [hlegs] at hm
  simpa [Parton.toField, FieldKind.dual, ← and_or_left] using (show _ from hm)

set_option maxHeartbeats 1200000 in
/-- **[G.38.E89]** The closed quark-chain PDF numerator on a gluon target
splits into the fixed Wilson factor and an exactly homogeneous core. -/
private theorem closedPDFNumerator_regulator_split {b : Parton nf}
    (t : Term Γ) (hq : t.kin.q.minus = 0 ∧ t.kin.q.perp = 0)
    (hl : ∀ e, t.lsub e = MomSub.id Γ) (hi : ∀ e, t.ins e = 1)
    (L : FullLoop Γ) (c : Fin Γ.g.loops → ℤ) (lp m : ℝ) (d : ℂ)
    (hLcol : ∀ j, (L j).minus = 0 ∧ (L j).perp = 0)
    (hL hR : Fin Γ.g.nH) (hLt : Γ.g.kind (Γ.g.vtx hL) = .target)
    (hRt : Γ.g.kind (Γ.g.vtx hR) = .target) (hLR : hL ≠ hR)
    (hp : Γ.IsPDF b) (hlegs : partonicTreeLegs Γ .gluon) (horder : Γ.g.gPower = 2)
    (hres : ∀ e, t.res e = none := by exact fun _ => rfl) :
    ∃ (F : ℝ → ℝ → ℂ) (j : ℤ),
      (∀ ρ η, closedPDFNumerator t b hL hR (hardPoint L c lp (ρ ^ 2 * m) ρ) η d =
        eikLinesD t (hardPoint L c lp 0 1) η * F ρ η) ∧
      ∀ ρ > 0, ∀ η,
        F ρ η = (ρ : ℂ) ^ j * F 1 ((ρ ^ 2)⁻¹ * η) := by
  classical
  cases hstart : (List.finRange Γ.g.nH).find? (fun h =>
    Γ.g.kind (Γ.g.vtx h) == .pdfOp b &&
      (match Γ.g.field h with | .quark _ => true | _ => false)) with
  | none =>
    refine ⟨fun _ _ => 0, 0, ?_, by simp⟩
    intro ρ η
    unfold closedPDFNumerator
    dsimp only
    erw [hstart]
    simp only [mul_zero]
  | some h₀ =>
    by_cases hguard : (Γ.g.kind (Γ.g.vtx (Γ.g.pair
        ((h₀ :: walkQuark Γ.g.nH h₀).getLast (by simp)))) != .pdfOp b ||
        (h₀ :: walkQuark Γ.g.nH h₀).length != 3) = true
    · refine ⟨fun _ _ => 0, 0, ?_, by simp⟩
      intro ρ η
      unfold closedPDFNumerator
      dsimp only
      erw [hstart]
      simp only [hguard, ite_true, mul_zero]
    · have hstart' := List.find?_some hstart
      simp only [Bool.and_eq_true, beq_iff_eq] at hstart'
      have hb : b ≠ .gluon := by
        intro he
        have hf : ∃ f, Γ.g.field h₀ = .quark f := by
          have hx := hstart'.2
          cases hfield : Γ.g.field h₀ <;> simp [hfield] at hx ⊢
        obtain ⟨f, hf⟩ := hf
        have hf' := hp.op_orient h₀ hstart'.1 (by simp [hf])
        rw [hf, he] at hf'
        cases hv : Γ.side (Γ.g.vtx h₀) <;> simp [hv, Parton.toField, FieldKind.dual] at hf'
      have hg : Γ.g.kind (Γ.g.vtx (Γ.g.pair
          ((h₀ :: walkQuark Γ.g.nH h₀).getLast (by simp)))) = .pdfOp b ∧
          (h₀ :: walkQuark Γ.g.nH h₀).length = 3 := by
        simpa using hguard
      have hex : ∃ h₁ h₂, walkQuark Γ.g.nH h₀ = [h₁, h₂] := by
        generalize hw : walkQuark Γ.g.nH h₀ = xs at hg
        rcases xs with _ | ⟨h₁, _ | ⟨h₂, xs⟩⟩ <;> simp at hg
        cases xs <;> simp_all
      obtain ⟨h₁, h₂, hw⟩ := hex
      have hstop : nextQuark h₂ = none := by
        apply nextQuark_eq_none_of_pdfOp hp.wf _ b
        simpa [hw] using hg.1
      obtain ⟨hstep₁, hstep₂⟩ := walkQuark_pair_steps _ _ _ _ hw
      obtain ⟨hk₁, hk₂, hneq, hzero⟩ :=
        threeLineWalk_emissions hp.wf hp.no_current horder h₀ h₁ h₂ hstep₁ hstep₂ hstop
      let path := [h₀, h₁, h₂]
      let l := Γ.g.pair hL
      let r := Γ.g.pair hR
      have hLglu : Γ.g.field l = .gluon := by
        rw [show l = Γ.g.pair hL from rfl, hp.wf.dual, gluon_target_field hlegs hL hLt]
        rfl
      have hRglu : Γ.g.field r = .gluon := by
        rw [show r = Γ.g.pair hR from rfl, hp.wf.dual, gluon_target_field hlegs hR hRt]
        rfl
      have hlnt : Γ.g.kind (Γ.g.vtx l) ≠ .target := hp.wf.no_target_selfloop hL hLt
      have hrnt : Γ.g.kind (Γ.g.vtx r) ≠ .target := hp.wf.no_target_selfloop hR hRt
      have hend (e : Fin Γ.g.nH) (he : Γ.g.field e = .gluon)
          (hnt : Γ.g.kind (Γ.g.vtx e) ≠ .target) :
          Γ.g.vtx e = Γ.g.vtx h₁ ∨ Γ.g.vtx e = Γ.g.vtx h₂ := by
        by_contra! h
        rcases pdf_kind_of_gPower_zero hp _ (hzero _ h.1 h.2) with ht | ho
        · exact hnt ht
        · exact pdfOp_gluon_impossible hb hp e he ho
      have hslot (e : Fin Γ.g.nH) (he : Γ.g.field e = .gluon)
          (hnt : Γ.g.kind (Γ.g.vtx e) ≠ .target) :
          findField Γ (Γ.g.vtx e) .gluon 0 = some e := by
        apply findField_gluon_of_emission hp.wf e he
        left
        rcases hend e he hnt with hv | hv
        · rwa [hv]
        · rwa [hv]
      have hlr : l ≠ r := by
        intro he
        exact hLR (by simpa [l, r, Γ.g.pair_invol] using congrArg Γ.g.pair he)
      have hpair : Γ.g.pair l ≠ r := by
        intro he
        apply hrnt
        rw [← he, show Γ.g.pair l = hL from Γ.g.pair_invol hL]
        exact hLt
      have hls := hslot l hLglu hlnt
      have hrs := hslot r hRglu hrnt
      have hvne : Γ.g.vtx l ≠ Γ.g.vtx r := by
        intro he
        rw [he, hrs] at hls
        exact hlr (Option.some.inj hls).symm
      have hv : (path.tail.map Γ.g.vtx).Perm [Γ.g.vtx l, Γ.g.vtx r] := by
        rcases hend l hLglu hlnt with hvL | hvL <;>
          rcases hend r hRglu hrnt with hvR | hvR
        · exact (hvne (hvL.trans hvR.symm)).elim
        · simp [path, hvL, hvR]
        · simpa [path, hvL, hvR] using (List.Perm.swap (Γ.g.vtx h₂) (Γ.g.vtx h₁) [])
        · exact (hvne (hvL.trans hvR.symm)).elim
      have hkind : ∀ e ∈ path.tail, ∃ f, Γ.g.kind (Γ.g.vtx e) = .qqg f := by
        intro e he
        simp only [path, List.tail_cons, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl <;> assumption
      let s := match b with | .antiquark _ => antiquarkOpSign | _ => 1
      let core := fun (H : HardSplit Γ) η =>
        ∑ σ ∈ Finset.univ.filter (fun σ : Assign Γ => tgtSpinOnly σ ∧
            spin4 (Γ.g.field hL) (σ hL).1 = 0 ∧ spin4 (Γ.g.field hR) (σ hR).1 = 0),
          colorFactorD t σ *
            ((gluonDensity d (adjOf (Γ.g.field hL) (σ hL).2)
              (adjOf (Γ.g.field hR) (σ hR).2)).map fun (w, x, y) =>
                let ch := [(l, (1, fusionEnd Γ x, fusionEnd Γ x)),
                  (r, (1, fusionEnd Γ y, fusionEnd Γ y))]
                let flat := fmul (chainLineD t H η .metric path ch) (pdfJunction s)
                w * (flatMatD H d (flat.filter fun term => decide (term.1 ≠ 0))).trace).sum
      let coeff : ℂ := (1 / ((Nat.factorial Γ.g.nV : ℂ) * (Nat.factorial Γ.g.nH : ℂ))) *
        (-1 : ℂ) ^ closedFermionLoops (Γ := Γ)
      let k := (path.map quarkDeg).sum - 1
      refine ⟨fun ρ η => coeff * core (hardPoint L c lp (ρ ^ 2 * m) ρ) η, k, ?_, ?_⟩
      · intro ρ η
        unfold closedPDFNumerator
        dsimp only
        erw [hstart]
        simp only [hguard]
        rw [eikLinesD_ray t L c lp (ρ ^ 2 * m) ρ η hl hq hLcol, hw]
        change coeff * _ * core _ _ = _
        ring
      · intro ρ hρ η
        let H₁ := hardPoint L c lp m 1
        let Hρ := hardPoint L c lp (ρ ^ 2 * m) ρ
        have hm := fun e => pdfPropMom_boost hρ.ne' t L c e lp m (hl e) hq hLcol
        have hqline e := quarkLineD_ray hρ.ne' t H₁ Hρ rfl rfl η e hi
          (fun x => (hm x).1) (fun x => (hm x).2.1)
          (pdfSqD_scale t L c e lp m ρ (hl e) hq hLcol) (hres e)
        have hcore : core Hρ η = (ρ : ℂ) ^ k * core H₁ ((ρ ^ 2)⁻¹ * η) := by
          unfold core
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro σ _
          rw [closedPDF_density_trace_ray hρ.ne' t H₁ Hρ _ _ rfl rfl rfl path l r d s
            (fun e _ => hqline e) hkind hls hrs hlr hpair hv]
          ring
        dsimp only
        simp only [one_pow, one_mul]
        rw [hcore]
        ring

/-- **[G.38.E89]** The real cut of the closed fermion numerator is
scaleless on a gluon target. -/
private theorem pdfReal_closed_eq_zero {b : Parton nf}
    (R : MomentumRouting Γ) (kin : Kin nf) (hx : kin.x = 0) (z : ℝ)
    (L : FullLoop Γ) (c : Fin Γ.g.loops → ℤ) (w h hL hR : Fin Γ.g.nH)
    (ε : ℂ) (hpoint : externalPoint R (Term.base kin R).kin.q = some (hL, hR, L))
    (hp : Γ.IsPDF b) (hlegs : partonicTreeLegs Γ .gluon) (horder : Γ.g.gPower = 2) :
    pdfReal radialDimReg (Term.base kin R) L c w h
      (closedPDFNumerator (Term.base kin R) b hL hR) z ε = 0 := by
  apply pdfReal_eq_zero_of_radial
  intro slope lp p0 pp _ _ hs
  have hq := pdfBase_q_collinear kin R hx
  have hcol := pdfExternalPoint_collinear R _ hq hL hR L hpoint
  have hpin := pdfPropMom_minus_zero (Term.base kin R) L h rfl hq hcol
  obtain ⟨hLt, hRt, hLR⟩ := externalPoint_legs R _ hL hR L hpoint
  obtain ⟨F, j, hnum, hscale⟩ := closedPDFNumerator_regulator_split (Term.base kin R)
    hq (fun _ => rfl) (fun _ => rfl) L c lp (slope h / (2 * pp)) (4 - 2 * ε)
    hcol hL hR hLt hRt hLR hp hlegs horder
  exact pdfReal_single_power_of_eikonal _ _ _ L c lp (slope h) pp p0.minus _ hs hpin F j hnum
    (fun ρ hρ => Eventually.of_forall (hscale ρ hρ))

/-- **[G.38.E90]** The two target legs in the partonic signature have the
specified species and lie on opposite sides of the cut at their partners. -/
private theorem targetLeg_pair_mem {a : Parton nf} (hlegs : partonicTreeLegs Γ a)
    (e : Fin Γ.g.nH) (he : Γ.g.kind (Γ.g.vtx e) = .target) :
    (Γ.g.field e = a.toField ∧ Γ.side (Γ.g.vtx (Γ.g.pair e)) = true) ∨
      (Γ.g.field e = a.toField.dual ∧ Γ.side (Γ.g.vtx (Γ.g.pair e)) = false) := by
  unfold partonicTreeLegs at hlegs
  have hm : (Γ.g.field e, Γ.side (Γ.g.vtx (Γ.g.pair e))) ∈
      ((↑(((List.finRange Γ.g.nH).filter fun k => Γ.g.kind (Γ.g.vtx k) == .target).map
        fun k => (Γ.g.field k, Γ.side (Γ.g.vtx (Γ.g.pair k))))) : Multiset _) := by
    rw [Multiset.mem_coe]
    exact List.mem_map.mpr ⟨e, by simp [he], rfl⟩
  rw [hlegs] at hm
  simpa using hm

/-- **[G.38.E90]** A target-to-target three-line quark walk crosses the
cut on the line joining its two interaction vertices. -/
private theorem threeLineWalk_cut {a : Parton nf} (wf : Γ.g.WellFormed)
    (hlegs : partonicTreeLegs Γ a) (h₀ h₁ h₂ : Fin Γ.g.nH)
    (hstart : Γ.g.kind (Γ.g.vtx h₀) = .target)
    (hend : Γ.g.kind (Γ.g.vtx (Γ.g.pair h₂)) = .target)
    (h₁step : nextQuark h₀ = some h₁) (h₂step : nextQuark h₁ = some h₂) :
    Canon.isCut Γ h₁ = true := by
  obtain ⟨hnt₁, hv₁, f, hf₀, hf₁⟩ := nextQuark_spec h₀ h₁ h₁step
  obtain ⟨hnt₂, hv₂, g, hf₁', hf₂⟩ := nextQuark_spec h₁ h₂ h₂step
  have hfa : Γ.g.field (Γ.g.pair h₂) = .antiquark g := by rw [wf.dual, hf₂]; rfl
  have hl := targetLeg_pair_mem hlegs h₀ hstart
  have hr := targetLeg_pair_mem hlegs (Γ.g.pair h₂) hend
  rw [hf₀, ← hv₁] at hl
  rw [hfa, Γ.g.pair_invol, hv₂] at hr
  have h₁nt : Γ.g.kind (Γ.g.vtx h₁) ≠ .target := hv₁ ▸ hnt₁
  cases a <;> simp_all [Canon.isCut, Parton.toField, FieldKind.dual]

/-- **[G.38.E90]** Every physical cut is represented by its left
half-edge in a singleton cut list. -/
private theorem cutReps_singleton_pair (h e : Fin Γ.g.nH)
    (hl : cutReps (Γ := Γ) = [h]) (hc : Canon.isCut Γ e = true)
    (hf : Γ.g.field e ≠ .eikonal) (hfp : Γ.g.field (Γ.g.pair e) ≠ .eikonal) :
    e = h ∨ Γ.g.pair e = h := by
  by_cases hs : Γ.side (Γ.g.vtx e) = true
  · have hm : e ∈ cutReps (Γ := Γ) := by simp [cutReps, hc, hs, hf]
    rw [hl] at hm
    exact Or.inl (List.mem_singleton.mp hm)
  · have hflip : Γ.side (Γ.g.vtx (Γ.g.pair e)) = true := by
      have hn := (Bool.and_eq_true_iff.mp hc).2
      simpa [show Γ.side (Γ.g.vtx e) = false by simpa using hs] using hn
    have hcp : Canon.isCut Γ (Γ.g.pair e) = true := by
      have hc' := (Bool.and_eq_true_iff.mp hc).1
      obtain ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.mp hc'
      have hs' : Γ.side (Γ.g.vtx e) = false := by simpa using hs
      simp only [Canon.isCut, Γ.g.pair_invol, h₁, h₂, hflip, hs']
      rfl
    have hm : Γ.g.pair e ∈ cutReps (Γ := Γ) := by simp [cutReps, hcp, hflip, hfp]
    rw [hl] at hm
    exact Or.inr (List.mem_singleton.mp hm)

/-- **[G.38.E90]** The gluon PDF operator has exactly one gluon slot at
each operator vertex. -/
private theorem gluonPDF_gluon_slot_unique (wf : Γ.g.WellFormed)
    (v : Fin Γ.g.nV) (hv : Γ.g.kind v = .pdfOp .gluon) :
    ∀ e e' : Fin Γ.g.nH, Γ.g.vtx e = v → Γ.g.vtx e' = v →
      Γ.g.field e = .gluon → Γ.g.field e' = .gluon → e = e' := by
  let es := (hList Γ v).filter fun e => Γ.g.field e = .gluon
  have hlen : es.length = ((Γ.g.halfEdgesAt v).val.map Γ.g.field).count .gluon := by
    rw [Multiset.count_map, FGraph.halfEdgesAt, Fin.univ_def]
    simp [es, hList, eq_comm]
  have hs : (Γ.g.kind v).signature = some ({.gluon, .eikonal} : Multiset (FieldKind nf)) := by
    rw [hv]
    rfl
  have hone : es.length = 1 := by
    rw [hlen]
    rcases wf.signature v _ hs with hh | ⟨b, hb, hh⟩
    · simp [hh]
    · rw [hv] at hb
      cases hb
      simp [hh, Parton.toField, FieldKind.dual]
  obtain ⟨x, hx⟩ := List.length_eq_one_iff.mp hone
  intro e e' he he' hf hf'
  have hm : e ∈ es := by simp [es, hList, he, hf]
  have hm' : e' ∈ es := by simp [es, hList, he', hf']
  rw [hx] at hm hm'
  exact (List.mem_singleton.mp hm).trans (List.mem_singleton.mp hm').symm

/-- **[G.38.E90]** At order two the two gluon operator lines sew to the
distinct quark-gluon vertices of the open chain. -/
private theorem linearPDF_fusion_vertices {a : Parton nf} (hp : Γ.IsPDF .gluon)
    (hlegs : partonicTreeLegs Γ a)
    (h₀ h₁ h₂ e₁ e₂ h : Fin Γ.g.nH)
    (hstart : Γ.g.kind (Γ.g.vtx h₀) = .target)
    (hend : Γ.g.kind (Γ.g.vtx (Γ.g.pair h₂)) = .target)
    (hstep₁ : nextQuark h₀ = some h₁) (hstep₂ : nextQuark h₁ = some h₂)
    (hcuts : cutReps (Γ := Γ) = [h])
    (hops : ((List.finRange Γ.g.nH).filter fun e =>
      Γ.g.kind (Γ.g.vtx e) == .pdfOp .gluon && Γ.g.field e == .gluon) = [e₁, e₂])
    (horder : Γ.g.gPower = 2) :
    let l := Γ.g.pair e₁
    let r := Γ.g.pair e₂
    (∀ e ∈ [h₁, h₂], ∃ f, Γ.g.kind (Γ.g.vtx e) = .qqg f) ∧
      findField Γ (Γ.g.vtx l) .gluon 0 = some l ∧
      findField Γ (Γ.g.vtx r) .gluon 0 = some r ∧
      l ≠ r ∧ Γ.g.pair l ≠ r ∧
      [Γ.g.vtx h₁, Γ.g.vtx h₂].Perm [Γ.g.vtx l, Γ.g.vtx r] := by
  let l := Γ.g.pair e₁
  let r := Γ.g.pair e₂
  have hop (e : Fin Γ.g.nH) :
      e ∈ [e₁, e₂] ↔ Γ.g.kind (Γ.g.vtx e) = .pdfOp .gluon ∧ Γ.g.field e = .gluon := by
    rw [← hops]
    simp
  have he₁ := (hop e₁).1 (by simp)
  have he₂ := (hop e₂).1 (by simp)
  have hne : e₁ ≠ e₂ := by
    have hn := (List.nodup_finRange Γ.g.nH).filter
      (fun e => Γ.g.kind (Γ.g.vtx e) == .pdfOp .gluon && Γ.g.field e == .gluon)
    rw [hops] at hn
    simpa using hn
  have hvne : Γ.g.vtx e₁ ≠ Γ.g.vtx e₂ := by
    intro hv
    exact hne (gluonPDF_gluon_slot_unique hp.wf _ he₂.1 e₁ e₂ hv rfl he₁.2 he₂.2)
  have hsides : Γ.side (Γ.g.vtx e₁) ≠ Γ.side (Γ.g.vtx e₂) := by
    obtain ⟨v, v', hne', hv, hv', hs, hs', he⟩ := hp.ops
    rcases he _ _ he₁.1 with hl | hl <;> rcases he _ _ he₂.1 with hr | hr
    · exact (hvne (hl.trans hr.symm)).elim
    · simp [hl, hr, hs, hs']
    · simp [hl, hr, hs, hs']
    · exact (hvne (hl.trans hr.symm)).elim
  have hnonpair : l ≠ e₂ := by
    intro he
    change Γ.g.pair e₁ = e₂ at he
    have hc : Canon.isCut Γ e₁ = true := by simp [Canon.isCut, he₁.1, he, he₂.1, hsides]
    have hp' := cutReps_singleton_pair h e₁ hcuts hc (by simp [he₁.2]) (by simp [he, he₂.2])
    obtain ⟨_, _, f, hf₀, hf₁⟩ := nextQuark_spec h₀ h₁ hstep₁
    have hc' := threeLineWalk_cut hp.wf hlegs h₀ h₁ h₂ hstart hend hstep₁ hstep₂
    have hf₁' : Γ.g.field (Γ.g.pair h₁) = .antiquark f := by rw [hp.wf.dual, hf₁]; rfl
    have hp'' := cutReps_singleton_pair h h₁ hcuts hc' (by simp [hf₁]) (by simp [hf₁'])
    have hglh : Γ.g.field h = .gluon := by
      rcases hp' with he' | he'
      · exact he' ▸ he₁.2
      · rw [← he', he]
        exact he₂.2
    rcases hp'' with he'' | he''
    · rw [← he'', hf₁] at hglh
      contradiction
    · rw [← he'', hf₁'] at hglh
      contradiction
  have hno (e : Fin Γ.g.nH) (he : Γ.g.field e = .gluon) :
      Γ.g.kind (Γ.g.vtx e) ≠ .target := by
    intro ht
    obtain ⟨_, _, _, hf₀, _⟩ := nextQuark_spec h₀ h₁ hstep₁
    rcases a with f | f | _
    · simpa [he, Parton.toField, FieldKind.dual] using targetLeg_pair_mem hlegs e ht
    · simpa [he, Parton.toField, FieldKind.dual] using targetLeg_pair_mem hlegs e ht
    · simpa [hf₀, Parton.toField, FieldKind.dual] using targetLeg_pair_mem hlegs h₀ hstart
  have hstop : nextQuark h₂ = none := by simp [nextQuark, hend]
  obtain ⟨hk₁, hk₂, hneq, hzero⟩ :=
    threeLineWalk_emissions hp.wf hp.no_current horder h₀ h₁ h₂ hstep₁ hstep₂ hstop
  have hLglu : Γ.g.field l = .gluon := by rw [show l = Γ.g.pair e₁ from rfl, hp.wf.dual, he₁.2]; rfl
  have hRglu : Γ.g.field r = .gluon := by rw [show r = Γ.g.pair e₂ from rfl, hp.wf.dual, he₂.2]; rfl
  have hlOp : Γ.g.kind (Γ.g.vtx l) ≠ .pdfOp .gluon := by
    intro h
    have hm := (hop l).2 ⟨h, hLglu⟩
    simp [show l ≠ e₁ from hp.wf.no_external e₁, hnonpair] at hm
  have hrOp : Γ.g.kind (Γ.g.vtx r) ≠ .pdfOp .gluon := by
    intro h
    have hm := (hop r).2 ⟨h, hRglu⟩
    have hrne : r ≠ e₁ := by
      intro he
      exact hnonpair (by simpa [r, l, Γ.g.pair_invol] using (congrArg Γ.g.pair he).symm)
    simp [show r ≠ e₂ from hp.wf.no_external e₂, hrne] at hm
  have hends (e : Fin Γ.g.nH) (he : Γ.g.field e = .gluon)
      (heo : Γ.g.kind (Γ.g.vtx e) ≠ .pdfOp .gluon) :
      Γ.g.vtx e = Γ.g.vtx h₁ ∨ Γ.g.vtx e = Γ.g.vtx h₂ := by
    by_contra! hn
    rcases pdf_kind_of_gPower_zero hp _ (hzero _ hn.1 hn.2) with ht | ho
    · exact hno e he ht
    · exact heo ho
  have hs (e : Fin Γ.g.nH) (he : Γ.g.field e = .gluon)
      (heo : Γ.g.kind (Γ.g.vtx e) ≠ .pdfOp .gluon) :
      findField Γ (Γ.g.vtx e) .gluon 0 = some e := by
    apply findField_gluon_of_emission hp.wf e he
    left
    rcases hends e he heo with hv | hv <;> rwa [hv]
  have hlr : l ≠ r := fun he => hne (by simpa [l, r, Γ.g.pair_invol] using congrArg Γ.g.pair he)
  have hpair : Γ.g.pair l ≠ r := by
    intro he
    exact hnonpair (by simpa [l, r, Γ.g.pair_invol] using congrArg Γ.g.pair he)
  have hls := hs l hLglu hlOp
  have hrs := hs r hRglu hrOp
  have hvlr : Γ.g.vtx l ≠ Γ.g.vtx r := by
    intro he
    rw [he, hrs] at hls
    exact hlr (Option.some.inj hls).symm
  refine ⟨?_, hls, hrs, hlr, hpair, ?_⟩
  · intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl <;> assumption
  · change [Γ.g.vtx h₁, Γ.g.vtx h₂].Perm [Γ.g.vtx l, Γ.g.vtx r]
    rcases hends l hLglu hlOp with hvL | hvL <;>
      rcases hends r hRglu hrOp with hvR | hvR
    · exact (hvlr (hvL.trans hvR.symm)).elim
    · simp [hvL, hvR]
    · simpa [hvL, hvR] using (List.Perm.swap (Γ.g.vtx h₂) (Γ.g.vtx h₁) [])
    · exact (hvlr (hvL.trans hvR.symm)).elim

/-- **[G.38.E91]** The transverse momentum slash has ray degree one
and the squared transverse norm has degree two. -/
private theorem pdfPropMom_transverse_ray {ρ : ℝ} (hρ : ρ ≠ 0) (t : Term Γ)
    (L : FullLoop Γ) (c : Fin Γ.g.loops → ℤ) (e : Fin Γ.g.nH) (lp m : ℝ)
    (hl : t.lsub e = MomSub.id Γ) (hq : t.kin.q.minus = 0 ∧ t.kin.q.perp = 0)
    (hL : ∀ j, (L j).minus = 0 ∧ (L j).perp = 0) :
    let p₁ := t.propMom e (hardPoint L c lp m 1).loops
    let pρ := t.propMom e (hardPoint L c lp (ρ ^ 2 * m) ρ).loops
    (GEnd.lin [(1, [.vec (cvec ⟨0, 0, p₁.perp⟩)])]).ray 1 (ρ : ℂ) =
      .lin [(1, [.vec (cvec ⟨0, 0, pρ.perp⟩)])] ∧
      ((‖pρ.perp‖ ^ 2 : ℝ) : ℂ) = (ρ : ℂ) ^ 2 * ((‖p₁.perp‖ ^ 2 : ℝ) : ℂ) := by
  dsimp only
  rw [pdfPropMom_radial t L c e lp _ ρ hl hq hL, pdfPropMom_radial t L c e lp m 1 hl hq hL]
  let σ : ℝ := ∑ j, (t.route.loopCoeff e j : ℝ) * (c j : ℝ)
  let k := fun r => (⟨0, 0, EuclideanSpace.single 0 (σ * r)⟩ : LC)
  have hn : cvec (k 1) ≠ cvec wilsonDir := cvec_ne_wilsonDir _ (Or.inl (by simp [k]))
  have hb : cvec (k ρ) = (ρ : ℂ) • Chain.boostV (ρ : ℂ) (cvec (k 1)) := by
    simpa [k] using cvec_ray_scale hρ 0 0 σ
  refine ⟨?_, ?_⟩
  · change (GEnd.lin [(1, [.vec (cvec (k 1))])]).ray 1 (ρ : ℂ) =
      .lin [(1, [.vec (cvec (k ρ))])]
    simp [GEnd.ray, Chain.rayTerm, Chain.ftMap, Chain.fscale, Chain.Atom.map, Chain.Atom.wt,
      rayW, hn, hb]
  · change ((‖(k ρ).perp‖ ^ 2 : ℝ) : ℂ) = (ρ : ℂ) ^ 2 * ((‖(k 1).perp‖ ^ 2 : ℝ) : ℂ)
    simp only [k, EuclideanSpace.single, PiLp.norm_single, Real.norm_eq_abs, sq_abs, mul_one]
    push_cast
    ring

/-- **[G.38.E91]** All six terms of the linear field-strength tensor
have total ray degree zero before sewing to the fermion chain. -/
private theorem linearPDF_flat_ray {ρ : ℝ} (hρ : ρ ≠ 0)
    (t : Term Γ) (H₁ Hρ : HardSplit Γ) (η₁ ηρ : ℝ)
    (hs : List (Fin Γ.g.nH)) (l r : Fin Γ.g.nH)
    (hq : ∀ e ∈ hs, quarkLineD t Hρ ηρ e = (quarkLineD t H₁ η₁ e).map
      (Chain.rayTerm rayW (quarkDeg e) (ρ : ℂ) id))
    (hkind : ∀ e ∈ hs.tail, ∃ f, Γ.g.kind (Γ.g.vtx e) = .qqg f)
    (hl : findField Γ (Γ.g.vtx l) .gluon 0 = some l)
    (hr : findField Γ (Γ.g.vtx r) .gluon 0 = some r)
    (hlr : l ≠ r) (hpair : Γ.g.pair l ≠ r)
    (hvertices : (hs.tail.map Γ.g.vtx).Perm [Γ.g.vtx l, Γ.g.vtx r])
    (p₁ pρ : LC) (hplus : pρ.plus = p₁.plus)
    (hkt : (GEnd.lin [(1, [.vec (cvec ⟨0, 0, p₁.perp⟩)])]).ray 1 (ρ : ℂ) =
      .lin [(1, [.vec (cvec ⟨0, 0, pρ.perp⟩)])])
    (hnorm : ((‖pρ.perp‖ ^ 2 : ℝ) : ℂ) = (ρ : ℂ) ^ 2 * ((‖p₁.perp‖ ^ 2 : ℝ) : ℂ)) :
    let flat := fun H η (p : LC) =>
      let n : GEnd := .lin [(1, [.vec (cvec wilsonDir)])]
      let nb : GEnd := .lin [(1, [.vec (cvec (momentum 1))])]
      let kt : GEnd := .lin [(1, [.vec (cvec ⟨0, 0, p.perp⟩)])]
      let pp2 : ℂ := (p.plus : ℂ) ^ 2
      let tensor : List (ℂ × GEnd × GEnd) :=
        [(-pp2, .label, .label), (pp2, n, nb), (pp2, nb, n),
          (p.plus, kt, n), (p.plus, n, kt), ((‖p.perp‖ ^ 2 : ℝ), n, n)]
      tensor.flatMap fun (w, x, y) =>
        fsmul w (chainLineD t H η .metric hs
          [(l, (1, fusionEnd Γ x, fusionEnd Γ x)), (r, (1, fusionEnd Γ y, fusionEnd Γ y))])
    flat Hρ ηρ pρ = (flat H₁ η₁ p₁).map (Chain.rayTerm rayW (hs.map quarkDeg).sum (ρ : ℂ) id) := by
  dsimp only
  let sew := fun H η w x y =>
    fsmul w (chainLineD t H η .metric hs
      [(l, (1, fusionEnd Γ x, fusionEnd Γ x)), (r, (1, fusionEnd Γ y, fusionEnd Γ y))])
  let n : GEnd := .lin [(1, [.vec (cvec wilsonDir)])]
  let nb : GEnd := .lin [(1, [.vec (cvec (momentum 1))])]
  let kt := fun (p : LC) => GEnd.lin [(1, [.vec (cvec ⟨0, 0, p.perp⟩)])]
  let q : ℂ := p₁.plus
  let u := fun p : LC => ((‖p.perp‖ ^ 2 : ℝ) : ℂ)
  let k := (hs.map quarkDeg).sum
  simp only [hplus, List.flatMap_cons, List.flatMap_nil, List.map_append, List.map_nil]
  change sew Hρ ηρ (-q^2) .label .label ++ (sew Hρ ηρ (q^2) n nb ++
    (sew Hρ ηρ (q^2) nb n ++ (sew Hρ ηρ q (kt pρ) n ++
      (sew Hρ ηρ q n (kt pρ) ++ (sew Hρ ηρ (u pρ) n n ++ []))))) =
    (sew H₁ η₁ (-q^2) .label .label).map (Chain.rayTerm rayW k (ρ : ℂ) id) ++ _
  have hρC : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ
  have hscl (x y x' y' : GEnd) (kx ky j : ℤ) (hj : kx + ky + j = 0)
      (hx : x = .label → kx = 0) (hy : y = .label → ky = 0)
      (hx' : x.ray kx (ρ : ℂ) = x') (hy' : y.ray ky (ρ : ℂ) = y')
      (w w' : ℂ) (hw : w' = (ρ : ℂ) ^ j * w) :
      sew Hρ ηρ w' x' y' = (sew H₁ η₁ w x y).map (Chain.rayTerm rayW k (ρ : ℂ) id) := by
    have hch := fusionChain_ray hρ t H₁ Hρ η₁ ηρ hs l r x y kx ky hx hy
      hq hkind hl hr hlr hpair hvertices
    dsimp only at hch
    rw [hx', hy'] at hch
    unfold sew
    rw [hw, hch, Chain.fsmul_pow_rayTerm hρC]
    have hd : k + (kx + ky) + j = k := by omega
    rw [hd]
  have hn : n.ray (-1) (ρ : ℂ) = n := (congrArg GEnd.lin (wilsonLine_ray hρ)).symm
  have hnb : nb.ray 1 (ρ : ℂ) = nb := (congrArg GEnd.lin (plusLine_ray hρ 1)).symm
  rw [hscl .label .label .label .label 0 0 0 (by norm_num) (by simp) (by simp) rfl rfl (-q^2) (-q^2) (by simp),
    hscl n nb n nb (-1) 1 0 (by norm_num) (by simp [n]) (by simp [nb]) hn hnb (q^2) (q^2) (by simp),
    hscl nb n nb n 1 (-1) 0 (by norm_num) (by simp [nb]) (by simp [n]) hnb hn (q^2) (q^2) (by simp),
    hscl (kt p₁) n (kt pρ) n 1 (-1) 0 (by norm_num) (by simp [kt]) (by simp [n]) hkt hn q q (by simp),
    hscl n (kt p₁) n (kt pρ) (-1) 1 0 (by norm_num) (by simp [n]) (by simp [kt]) hn hkt q q (by simp),
    hscl n n n n (-1) (-1) 2 (by norm_num) (by simp [n]) (by simp [n]) hn hn (u p₁) (u pρ)
      (by simpa only [u, zpow_two, pow_two] using hnorm)]

/-- **[G.38.E92]** The trace adds one radius power and the two
gluon denominators contribute four inverse powers. -/
private theorem linearPDF_scale_fraction (ρ A z D₁ D₂ T : ℂ) (hρ : ρ ≠ 0) (k : ℤ) :
    A / (2 * z * (ρ ^ 2 * D₁) * (ρ ^ 2 * D₂)) * (ρ ^ (k + 1) * T) =
      ρ ^ (k - 3) * (A / (2 * z * D₁ * D₂) * T) := by
  have hp : ρ ^ (k - 3) = ρ ^ (k + 1) * ((ρ ^ (2 : ℕ))⁻¹ * (ρ ^ (2 : ℕ))⁻¹) := by
    rw [show k - 3 = k + 1 - 4 by omega, zpow_sub₀ hρ, zpow_ofNat, div_eq_mul_inv,
      ← mul_inv, ← pow_add]
  rw [hp]
  simp only [div_eq_mul_inv, mul_inv]
  ring

set_option maxHeartbeats 1200000 in
/-- **[G.38.E92]** The linear gluon numerator scales exactly when the
regulator scales with the line invariants. -/
private theorem linearGluonPDFNumerator_scaling {a : Parton nf}
    (t : Term Γ) (hq : t.kin.q.minus = 0 ∧ t.kin.q.perp = 0)
    (hl : ∀ e, t.lsub e = MomSub.id Γ) (hi : ∀ e, t.ins e = 1)
    (L : FullLoop Γ) (c : Fin Γ.g.loops → ℤ) (lp m z : ℝ) (d : ℂ)
    (hL : ∀ j, (L j).minus = 0 ∧ (L j).perp = 0)
    (h : Fin Γ.g.nH) (hcut : cutReps (Γ := Γ) = [h])
    (hp : Γ.IsPDF .gluon) (hlegs : partonicTreeLegs Γ a) (horder : Γ.g.gPower = 2)
    (hres : ∀ e, t.res e = none := by exact fun _ => rfl) :
    PDFNumScaling (linearGluonPDFNumerator t z) L c lp m d := by
  classical
  let ops := (List.finRange Γ.g.nH).filter fun h =>
    Γ.g.kind (Γ.g.vtx h) == .pdfOp .gluon && Γ.g.field h == .gluon
  let start := (List.finRange Γ.g.nH).find? fun h =>
    Γ.g.kind (Γ.g.vtx h) == .target &&
      (match Γ.g.field h with | .quark _ => true | _ => false)
  have eops : (List.finRange Γ.g.nH).filter (fun h =>
      Γ.g.kind (Γ.g.vtx h) == .pdfOp .gluon && Γ.g.field h == .gluon) = ops := rfl
  have estart : (List.finRange Γ.g.nH).find? (fun h =>
      Γ.g.kind (Γ.g.vtx h) == .target &&
        (match Γ.g.field h with | .quark _ => true | _ => false)) = start := rfl
  suffices ∃ k : ℤ, ∀ ρ > 0, ∀ η,
      linearGluonPDFNumerator t z (hardPoint L c lp (ρ ^ 2 * m) ρ) η d =
        (ρ : ℂ) ^ k * linearGluonPDFNumerator t z (hardPoint L c lp m 1) ((ρ ^ 2)⁻¹ * η) d by
    obtain ⟨k, hk⟩ := this
    refine ⟨fun ρ η => linearGluonPDFNumerator t z (hardPoint L c lp (ρ ^ 2 * m) ρ) η d,
      k, fun ρ hρ => Eventually.of_forall fun η => ?_, fun ρ hρ => ?_⟩
    · simpa only [one_pow, one_mul] using hk ρ hρ η
    · simpa only [sub_self] using (tendsto_const_nhds (x := (0 : ℂ)))
  have hn₁ : ∀ (p : HardSplit Γ) η, start = none → linearGluonPDFNumerator t z p η d = 0 := by
    intro p η hn
    unfold linearGluonPDFNumerator
    dsimp only
    erw [eops, estart, hn]
    cases ops with
    | nil => rfl
    | cons e es => rcases es with _ | ⟨f, _ | ⟨g, gs⟩⟩ <;> rfl
  cases hstart : start with
  | none => exact ⟨0, fun ρ hρ η => by simp only [hn₁ _ _ hstart, mul_zero]⟩
  | some h₀ =>
    have hstart' := List.find?_some (show
      (List.finRange Γ.g.nH).find? (fun h => Γ.g.kind (Γ.g.vtx h) == .target &&
        (match Γ.g.field h with | .quark _ => true | _ => false)) = some h₀ from hstart)
    have h₀t := beq_iff_eq.mp (Bool.and_eq_true_iff.mp hstart').1
    have hopn : ∀ (p : HardSplit Γ) η, (∀ e₁ e₂, ops ≠ [e₁, e₂]) →
        linearGluonPDFNumerator t z p η d = 0 := by
      intro p η hn
      unfold linearGluonPDFNumerator
      dsimp only
      erw [eops, estart, hstart]
      cases he : ops with
      | nil => rfl
      | cons e es =>
        rcases es with _ | ⟨f, _ | ⟨g, gs⟩⟩
        · rfl
        · exact (hn e f he).elim
        · rfl
    by_cases hops : ∃ e₁ e₂, ops = [e₁, e₂]
    · obtain ⟨e₁, e₂, hops⟩ := hops
      let hs := h₀ :: walkQuark Γ.g.nH h₀
      let hk := hs.getLast (by simp [hs])
      by_cases hguard : ((h₀ :: walkQuark Γ.g.nH h₀).length != 3 ||
        Γ.g.kind (Γ.g.vtx (Γ.g.pair ((h₀ :: walkQuark Γ.g.nH h₀).getLast (by simp)))) != .target) = true
      · refine ⟨0, fun ρ hρ η => ?_⟩
        have hz (H : HardSplit Γ) (η : ℝ) : linearGluonPDFNumerator t z H η d = 0 := by
          unfold linearGluonPDFNumerator
          dsimp only
          erw [eops, estart, hstart, hops]
          simp only [hguard, ite_true]
        simp only [hz, mul_zero]
      · have hg : hs.length = 3 ∧ Γ.g.kind (Γ.g.vtx (Γ.g.pair hk)) = .target := by
          simpa [hs, hk] using hguard
        have hex : ∃ h₁ h₂, walkQuark Γ.g.nH h₀ = [h₁, h₂] := by
          have hlen := hg.1
          change (h₀ :: walkQuark Γ.g.nH h₀).length = 3 at hlen
          generalize hw : walkQuark Γ.g.nH h₀ = xs at hlen
          rcases xs with _ | ⟨h₁, _ | ⟨h₂, xs⟩⟩ <;> simp at hlen
          cases xs <;> simp_all
        obtain ⟨h₁, h₂, hw⟩ := hex
        have h₂t : Γ.g.kind (Γ.g.vtx (Γ.g.pair h₂)) = .target := by simpa [hs, hk, hw] using hg.2
        obtain ⟨hstep₁, hstep₂⟩ := walkQuark_pair_steps _ _ _ _ hw
        obtain ⟨hkind, hls, hrs, hlr, hpair, hv⟩ := linearPDF_fusion_vertices hp hlegs
          h₀ h₁ h₂ e₁ e₂ h h₀t h₂t hstep₁ hstep₂ hcut hops horder
        let l := Γ.g.pair e₁
        let r := Γ.g.pair e₂
        let path := [h₀, h₁, h₂]
        let k := (path.map quarkDeg).sum
        refine ⟨k - 3, fun ρ hρ η => ?_⟩
        let H₁ := hardPoint L c lp m 1
        let Hρ := hardPoint L c lp (ρ ^ 2 * m) ρ
        let η₁ := (ρ ^ 2)⁻¹ * η
        have hρc : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
        have hm := fun e => pdfPropMom_boost hρ.ne' t L c e lp m (hl e) hq hL
        have hsq := fun e => pdfSqD_scale t L c e lp m ρ (hl e) hq hL
        have hqline e := quarkLineD_ray hρ.ne' t H₁ Hρ rfl rfl η e hi
          (fun x => (hm x).1) (fun x => (hm x).2.1) (hsq e) (hres e)
        obtain ⟨hkt, hnorm⟩ := pdfPropMom_transverse_ray hρ.ne' t L c l lp m (hl l) hq hL
        have hflat := linearPDF_flat_ray hρ.ne' t H₁ Hρ η₁ η path l r (fun e _ => hqline e)
          hkind hls hrs hlr hpair hv _ _ (hm l).2.2 hkt hnorm
        dsimp only at hflat
        simp only [linearGluonPDFNumerator, eops]
        erw [estart, hstart, hops]
        have hskip : ((0 + 1 + 1 + 1 : ℕ) != 3 || VertexKind.target (nf := nf) != .target) = false := rfl
        simp only [hw, List.length_cons,
          List.length_nil, List.getLast_cons_cons, List.getLast_singleton, h₂t, hskip,
          Bool.false_eq_true, ite_false]
        rw [hflat, filter_rayTerm hρc]
        rw [flatMatD_rayTerm Hρ rfl hρc]
        have hid : Chain.ftMap (id : (Fin 4 → ℂ) → (Fin 4 → ℂ)) = id :=
          funext Chain.ftMap_id
        simp only [hid, List.map_id]
        have hflatH (xs : List (Chain.FTerm (Fin 4 → ℂ))) : flatMatD Hρ d xs = flatMatD H₁ d xs := by
          simp only [flatMatD, show Hρ.extra = false from rfl, show H₁.extra = false from rfl,
            show Hρ.lsq = H₁.lsq from rfl]
        rw [hflatH]
        have htrace (M : Matrix (Fin 4) (Fin 4) ℂ) :
            ((ρ : ℂ) ^ k • (Chain.spinB ρ * M * Chain.spinBinv ρ) *
              DiracModel4.slashM (cvec (momentum 1))).trace =
            (ρ : ℂ) ^ (k + 1) * (M * DiracModel4.slashM (cvec (momentum 1))).trace :=
          trace_spinBoost_mul_plus hρ.ne' k M 1
        rw [htrace, hsq l, hsq r,
          feynmanDenom_ray hρ.ne' (Γ.side (Γ.g.vtx l)) (sqD t H₁ l) η,
          feynmanDenom_ray hρ.ne' (Γ.side (Γ.g.vtx r)) (sqD t H₁ r) η]
        exact linearPDF_scale_fraction _ _ _ _ _ _ hρc k
    · have hn : ∀ e₁ e₂, ops ≠ [e₁, e₂] := by
        intro e₁ e₂ he
        exact hops ⟨e₁, e₂, he⟩
      exact ⟨0, fun ρ hρ η => by simp only [hopn _ _ hn, mul_zero]⟩

/-- **[G.38.E21]** Each order-two fermion-PDF graph vanishes in radial
dimensional regularization by the virtual and real radial reductions. -/
theorem fermionPDFOneLoop_scaleless (th : QCDTheory) (ct : CounterTerms th.nf)
    (a b : Parton th.nf) (Γ : CutGraph th.nf) (μ : ℝ) (ε : ℂ) (horder : Γ.g.gPower = 2) :
    fermionPDFOneLoop th radialDimReg ct a b Γ μ ε = 0 := by
  classical
  unfold fermionPDFOneLoop
  split <;> try rfl
  rename_i hp
  split <;> try rfl
  dsimp only
  split <;> try rfl
  split <;> try rfl
  rename_i hL hR L j c hpoint hshape
  split <;> try rfl
  · split <;> try rfl
    rename_i hv
    change CoeffFn.mk _ 0 0 = CoeffFn.mk 0 0 0
    congr 1
    apply mul_eq_zero.mpr
    right
    apply pdfVirtual_quark_eq_zero hv.1 hp.1 hp.2 horder _ _ rfl rfl
    exact pdfExternalPoint_collinear _ _ (pdfBase_q_collinear _ _ rfl) hL hR L hpoint
  · cases a
    case' quark | antiquark =>
      apply pdfRealPlusCoeff_eq_zero
      intro e z
      split <;> try rfl
      apply pdfReal_quark_eq_zero (by simp) hp.1 hp.2 horder _ _ _ rfl rfl
      exact pdfExternalPoint_collinear _ _ (pdfBase_q_collinear _ _ rfl) hL hR L hpoint
    case' gluon =>
      change CoeffFn.mk 0 0 _ = CoeffFn.mk 0 0 0
      congr 1
      funext z
      split <;> try rfl
      exact pdfReal_closed_eq_zero _ _ rfl _ _ _ _ _ _ _ _ hpoint hp.1 hp.2 horder

/-- **[G.38.E22]** The order-two linear gluon operator on a fermion target
vanishes in radial dimensional regularization by the uniform
field-strength tensor degree. -/
theorem linearGluonPDF_scaleless (th : QCDTheory) (ct : CounterTerms th.nf)
    (a : Parton th.nf) (Γ : CutGraph th.nf) (μ : ℝ) (ε : ℂ) (horder : Γ.g.gPower = 2) :
    linearGluonPDF th radialDimReg ct a Γ μ ε = 0 := by
  classical
  unfold linearGluonPDF
  split <;> try rfl
  rename_i hp
  split <;> try rfl
  rename_i R w h hroute hw hcuts
  dsimp only
  split <;> try rfl
  split <;> try rfl
  rename_i hL hR L j c hpoint hshape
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
  case hscale =>
    exact linearGluonPDFNumerator_scaling _ (pdfBase_q_collinear _ _ rfl)
      (fun _ => rfl) (fun _ => rfl) L c lp _ z _
      (pdfExternalPoint_collinear _ _ (pdfBase_q_collinear _ _ rfl) _ _ _ hpoint)
      h hcuts hp.1 hp.2 horder

/-- **[G.38.E23]** Dispatch the per-graph results through [G.38] for
the order-two channels covered by the review. The gluon-on-gluon branch is
tracked in B44. -/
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
