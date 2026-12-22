import DISFact.DimReg.SplitMassless
import DISFact.DimReg.SplitMasslessCore
import DISFact.DimReg.BubbleDeriv2
import DISFact.DimReg.BubbleIBPCore
import DISFact.DimReg.BubbleIBPGeneral

/-!
# The bubble family along the external momentum [P0.M2.18]–[P0.M2.22]

Ingredients of [P0.M2.17] `bubbleI_hasDerivAt_smul` (`DISFact/DimReg/BubbleIBP.lean`), stated
for `splitDR 1` of the family `f_t = propagatorProduct 1 [(0,0,a), (t • p,0,b)]`
(route of `NOTES/blockers/B97.md`, "Reduction via scaling + p-derivative"):
* the pointwise `t`-derivative at `t = 1` is the propagator combination
  `−b [f(a,b) − f(a−1,b+1) + p² f(a,b+1)]` (no numerators, [P0.M2.20]);
* `splitDR 1` is linear on that combination ([P0.M2.21]);
* the derivative of the regulated value is the regulated value of the pointwise derivative
  ([P0.M2.22], TODO: differentiation under the split continuation).
-/

namespace DISFact.DR

open Complex Filter

/-- **[P0.M2.18]** The `t`-derivative integrand of the bubble family at `t = 1`:
`−b [(k²)^{−a} ((k+p)²)^{−b} − (k²)^{1−a} ((k+p)²)^{−b−1} + p² (k²)^{−a} ((k+p)²)^{−b−1}]`. -/
noncomputable def bubbleDerivIntegrand (a b : ℂ) (p : EuclideanSpace ℝ (Fin 1)) :
    DRIntegrand 1 :=
  (-b) • propagatorProduct 1 [(0, 0, a), (p, 0, b)] +
    (b • propagatorProduct 1 [(0, 0, a - 1), (p, 0, b + 1)] +
      (-b * ((‖p‖ ^ 2 : ℝ) : ℂ)) • propagatorProduct 1 [(0, 0, a), (p, 0, b + 1)])

/-- **[P0.M2.19]** Scalar multiples of good integrands are good, with value `c I(f)` off a discrete
set (from [P0.S12c]). -/
theorem SplitGood.smul' {r : ℕ} {f : DRIntegrand r} (hf : SplitGood r f) (c : ℂ) :
    SplitGood r (c • f) ∧ splitDR r (c • f) =ᶠ[codiscrete ℂ] fun s => c * splitDR r f s := by
  have h := hf.add_smul hf (c - 1)
  have e : (c - 1) • f + f = c • f := by rw [sub_smul, one_smul, sub_add_cancel]
  rw [e] at h
  refine ⟨h.1, h.2.mono fun s hs => ?_⟩
  rw [hs]; ring

/-- **[P0.M2.20] Pointwise derivative of the bubble family:** for `ρ > 0`,
`d/dt (v² + ρ²)^{−a} ((v + t p)² + ρ²)^{−b}` at `t = 1` is [P0.M2.18], using
`2 p·(v+p) = (v+p)² − v² + p²`. -/
theorem hasDerivAt_bubbleFam (a b : ℂ) (p v : EuclideanSpace ℝ (Fin 1)) {ρ : ℝ} (hρ : 0 < ρ) :
    HasDerivAt (fun t : ℝ => propagatorProduct 1 [(0, 0, a), (t • p, 0, b)] v ρ)
      (bubbleDerivIntegrand a b p v ρ) 1 := by
  set A : ℝ := ‖v‖ ^ 2 + ρ ^ 2 with hA
  set X : ℝ → ℝ := fun t => ‖v‖ ^ 2 + 2 * t * @inner ℝ _ _ v p + t ^ 2 * ‖p‖ ^ 2 + ρ ^ 2
    with hXdef
  have hX : ∀ t : ℝ, ‖v + t • p‖ ^ 2 + ρ ^ 2 + 0 ^ 2 = X t := by
    intro t
    simp only [hXdef]
    rw [norm_add_sq_real, norm_smul, real_inner_smul_right, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  have hApos : 0 < A := by positivity
  have hXpos : 0 < X 1 := by
    rw [← hX 1]; positivity
  have hfun : (fun t : ℝ => propagatorProduct 1 [(0, 0, a), (t • p, 0, b)] v ρ) =
      fun t => ((A : ℝ) : ℂ) ^ (-a) * ((X t : ℝ) : ℂ) ^ (-b) := by
    funext t
    simp only [propagatorProduct, propagatorIntegrand, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one, add_zero, hX]
    simp [hA]
  have hX' : HasDerivAt X (2 * @inner ℝ _ _ v p + 2 * ‖p‖ ^ 2) 1 := by
    have h1 := (hasDerivAt_id (1 : ℝ)).const_mul (2 * @inner ℝ _ _ v p)
    have h2 := (hasDerivAt_pow 2 (1 : ℝ)).mul_const (‖p‖ ^ 2)
    have h3 := ((h1.const_add (‖v‖ ^ 2)).add h2).add_const (ρ ^ 2)
    convert h3 using 1
    · funext t; simp only [hXdef, id, Pi.add_apply]; ring
    · simp
  have hslit : ((X 1 : ℝ) : ℂ) ∈ slitPlane := ofReal_mem_slitPlane.2 hXpos
  have hD := ((Complex.hasStrictDerivAt_cpow_const (c := -b) hslit).hasDerivAt.comp (1 : ℝ)
    hX'.ofReal_comp).const_mul (((A : ℝ) : ℂ) ^ (-a))
  rw [hfun]
  refine hD.congr_deriv ?_
  -- the algebra: `2 p·(v+p) = (v+p)² − v² + p²`
  have hB : ‖v + p‖ ^ 2 + ρ ^ 2 + 0 ^ 2 = X 1 := by simpa using hX 1
  have hA0 : ((A : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hApos.ne'
  have hX0 : ((X 1 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hXpos.ne'
  have eA : ((A : ℝ) : ℂ) ^ (-(a - 1)) = ((A : ℝ) : ℂ) ^ (-a) * ((A : ℝ) : ℂ) := by
    rw [show -(a - 1) = -a + 1 by ring, cpow_add _ _ hA0, cpow_one]
  have eB : ((X 1 : ℝ) : ℂ) ^ (-b) = ((X 1 : ℝ) : ℂ) ^ (-b - 1) * ((X 1 : ℝ) : ℂ) := by
    conv_lhs => rw [show -b = (-b - 1) + 1 by ring]
    rw [cpow_add _ _ hX0, cpow_one]
  have eB' : ((X 1 : ℝ) : ℂ) ^ (-(b + 1)) = ((X 1 : ℝ) : ℂ) ^ (-b - 1) := by
    rw [show -(b + 1) = -b - 1 by ring]
  simp only [bubbleDerivIntegrand, propagatorProduct, propagatorIntegrand, List.map_cons,
    List.map_nil, List.prod_cons, List.prod_nil, mul_one, add_zero, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, hB]
  simp only [← hA]
  simp only [show (0 : ℝ) ^ 2 = 0 by norm_num, add_zero]
  rw [eA, eB, eB']
  simp only [hXdef, hA]
  push_cast
  ring

/-- **[P0.M2.21] Linearity on the derivative integrand:** off a discrete set of `s`,
`splitDR 1` of [P0.M2.18] is `−b [I(a,b) − I(a−1,b+1) + p² I(a,b+1)]` (every propagator product is
good, [P0.G4a] via [P0.G4.h17], [P0.G4.h100]; linearity [P0.S12c]). -/
theorem splitDR_bubbleDerivIntegrand (a b : ℂ) (p : EuclideanSpace ℝ (Fin 1)) :
    splitDR 1 (bubbleDerivIntegrand a b p) =ᶠ[codiscrete ℂ] fun s =>
      -b * (splitDR 1 (propagatorProduct 1 [(0, 0, a), (p, 0, b)]) s -
        splitDR 1 (propagatorProduct 1 [(0, 0, a - 1), (p, 0, b + 1)]) s +
        ((‖p‖ ^ 2 : ℝ) : ℂ) * splitDR 1 (propagatorProduct 1 [(0, 0, a), (p, 0, b + 1)]) s) := by
  have hg : ∀ l, SplitGood 1 (propagatorProduct 1 l) := fun l => by
    have h := splitGood_translate_rescale_propagatorProduct_of_core
      (fun hr => masslessHardLoopGood_of_pos hr) l one_pos (0 : EuclideanSpace ℝ (Fin 1))
    have e : translate (rescale (propagatorProduct 1 l) 1) 0 = propagatorProduct 1 l := by
      funext v ρ; simp [translate, rescale]
    rwa [e] at h
  obtain ⟨g3, e3⟩ := (hg [(0, 0, a), (p, 0, b + 1)]).smul' (-b * ((‖p‖ ^ 2 : ℝ) : ℂ))
  obtain ⟨g23, e23⟩ := (hg [(0, 0, a - 1), (p, 0, b + 1)]).add_smul g3 b
  obtain ⟨_, e123⟩ := (hg [(0, 0, a), (p, 0, b)]).add_smul g23 (-b)
  filter_upwards [e3, e23, e123] with s h3 h23 h123
  rw [bubbleDerivIntegrand, h123, h23, h3]
  ring

open Set MeasureTheory Filter Topology in
/-- **[P0.M2.84] Dilation identity for the bubble, `p ≠ 0`:** [P0.M2.45] for `p 0 ≠ 0` and all
exponents, from the piece identities along the line [P0.M2.82], [P0.M2.83] and the assembly
[P0.M2.52] at a common stable radius. -/
theorem splitDR_bubbleDerivIntegrand_eq_dilation_of_ne (a b : ℂ) {p : EuclideanSpace ℝ (Fin 1)}
    (hq : p 0 ≠ 0) :
    splitDR 1 (bubbleDerivIntegrand a b p) =ᶠ[codiscrete ℂ] fun s =>
      (s - 2 * a - 2 * b) * splitDR 1 (propagatorProduct 1 [(0, 0, a), (p, 0, b)]) s := by
  have hg : ∀ l, SplitGood 1 (propagatorProduct 1 l) := fun l => by
    have h := splitGood_translate_rescale_propagatorProduct_of_core
      (fun hr => masslessHardLoopGood_of_pos hr) l one_pos (0 : EuclideanSpace ℝ (Fin 1))
    have e : translate (rescale (propagatorProduct 1 l) 1) 0 = propagatorProduct 1 l := by
      funext v ρ; simp [translate, rescale]
    rwa [e] at h
  obtain ⟨g3, -⟩ := (hg [(0, 0, a), (p, 0, b + 1)]).smul' (-b * ((‖p‖ ^ 2 : ℝ) : ℂ))
  obtain ⟨g23, -⟩ := (hg [(0, 0, a - 1), (p, 0, b + 1)]).add_smul g3 b
  obtain ⟨hgood, -⟩ := (hg [(0, 0, a), (p, 0, b)]).add_smul g23 (-b)
  obtain ⟨R₁, hR₁⟩ := (hg [(0, 0, a), (p, 0, b)]).1
  obtain ⟨R₂, hR₂⟩ := hgood.1
  obtain ⟨σI, hσI⟩ := bub_ir_dilation hq a b
  obtain ⟨σU, hσU⟩ := bub_uv_dilation a b p
  set R : ℝ := max (max R₁ R₂) (|p 0| + 1) with hRdef
  have hR1 : R₁ ≤ R := (le_max_left _ _).trans (le_max_left _ _)
  have hR2 : R₂ ≤ R := (le_max_right _ _).trans (le_max_left _ _)
  have hRq : |p 0| < R := lt_of_lt_of_le (lt_add_one _) (le_max_right _ _)
  have hRle : -R ≤ R := by linarith [abs_nonneg (p 0)]
  have hstab : ∀ {h : DRIntegrand 1} {R₀ : ℝ}, StableRadius 1 h R₀ → R₀ ≤ R →
      StableRadius 1 h R := fun {h} {R₀} hh hle =>
    ⟨lt_of_lt_of_le hh.1 hle, fun R' hR' => by
      obtain ⟨h1, h2, h3⟩ := hh.2 R' (hle.trans hR')
      exact ⟨h1, h2, h3.trans (hh.2 R hle).2.2.symm⟩⟩
  obtain ⟨⟨G₁, hG₁⟩, ⟨G₂, hG₂⟩, -⟩ := hR₁.2 R hR1
  obtain ⟨⟨H₁, hH₁⟩, ⟨H₂, hH₂⟩, -⟩ := hR₂.2 R hR2
  obtain ⟨σ₁, hc₁⟩ := id hG₁
  obtain ⟨σ₂, hc₂⟩ := id hG₂
  obtain ⟨σ₃, hc₃⟩ := id hH₁
  obtain ⟨σ₄, hc₄⟩ := id hH₂
  have hT : ∀ (h : DRIntegrand 1) (v : EuclideanSpace ℝ (Fin 1)),
      MeromorphicOn (fun s => transverseDR s 1 h v) univ := fun h v s _ => by
    have := (meromorphicOn_sphereArea_mul_radialDRAny (h v) (s - 1) trivial).comp_analyticAt
      (g := fun s : ℂ => s - 1) (by fun_prop)
    simpa [transverseDR, Function.comp_def] using this
  have hK : MeromorphicOn (fun s : ℂ => s - 2 * a - 2 * b) univ := fun s _ =>
    (by fun_prop : AnalyticAt ℂ (fun s : ℂ => s - 2 * a - 2 * b) s).meromorphicAt
  have hB : MeromorphicOn (fun s => (R : ℂ) * (bubTF a b p s R + bubTF a b p s (-R))) univ :=
    fun s _ => (MeromorphicAt.const _ s).mul
      (((hT _ _) s trivial).add ((hT _ _) s trivial))
  have hball : Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) R = bubCoord ⁻¹' Ioo (-R) R :=
    ball_eq_preimage_bubCoord R
  have hballc : (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) R)ᶜ =
      bubCoord ⁻¹' (Ioo (-R) R)ᶜ := by rw [hball, preimage_compl]
  refine splitDR_eq_of_piece_identities (hstab hR₁ hR1) (hstab hR₂ hR2) hK hB hG₁ hG₂ hH₁ hH₂
    (U := rightHalf (max (max σ₁ σ₃) σI)) (V := leftHalf (min (min σ₂ σ₄) σU))
    (isOpen_rightHalf _) (rightHalf_nonempty _) (isOpen_leftHalf _) (leftHalf_nonempty _) ?_ ?_
  · have hU1 : rightHalf (max (max σ₁ σ₃) σI) ⊆ rightHalf σ₁ := fun s (hs : _ < s.re) =>
      show σ₁ < s.re from lt_of_le_of_lt ((le_max_left _ _).trans (le_max_left _ _)) hs
    have hU3 : rightHalf (max (max σ₁ σ₃) σI) ⊆ rightHalf σ₃ := fun s (hs : _ < s.re) =>
      show σ₃ < s.re from lt_of_le_of_lt ((le_max_right _ _).trans (le_max_left _ _)) hs
    filter_upwards [hc₁.2.filter_mono (codiscreteWithin_mono hU1),
      hc₃.2.filter_mono (codiscreteWithin_mono hU3),
      hσI.filter_mono (codiscreteWithin_mono (subset_univ _)),
      self_mem_codiscreteWithin _] with s hfs hgs hIs hsU
    have hsI : σI < s.re := lt_of_le_of_lt (le_max_right _ _) hsU
    obtain ⟨hfi, hfv⟩ := hfs
    obtain ⟨hgi, hgv⟩ := hgs
    rw [hball] at hfi hgi
    have hfi' := (bub_transfer _ _).1.mp hfi
    have hgi' := (bub_transfer _ _).1.mp hgi
    have e := hIs hsI R hRq ((intervalIntegrable_iff_integrableOn_Ioo_of_le hRle).mpr hfi')
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le hRle).mpr hgi')
    simp only [intervalIntegral.integral_of_le hRle, integral_Ioc_eq_integral_Ioo] at e
    rw [hgv, hfv, pieceIntegral, pieceIntegral, hball, (bub_transfer _ _).2, (bub_transfer _ _).2]
    exact e
  · have hV2 : leftHalf (min (min σ₂ σ₄) σU) ⊆ leftHalf σ₂ := fun s (hs : s.re < _) =>
      show s.re < σ₂ from lt_of_lt_of_le hs ((min_le_left _ _).trans (min_le_left _ _))
    have hV4 : leftHalf (min (min σ₂ σ₄) σU) ⊆ leftHalf σ₄ := fun s (hs : s.re < _) =>
      show s.re < σ₄ from lt_of_lt_of_le hs ((min_le_left _ _).trans (min_le_right _ _))
    filter_upwards [hc₂.2.filter_mono (codiscreteWithin_mono hV2),
      hc₄.2.filter_mono (codiscreteWithin_mono hV4),
      hσU.filter_mono (codiscreteWithin_mono (subset_univ _)),
      self_mem_codiscreteWithin _] with s hfs hgs hUs hsV
    have hsU : s.re < σU := lt_of_lt_of_le hsV (min_le_right _ _)
    obtain ⟨hfi, hgv'⟩ := hfs
    obtain ⟨hgi, hgv⟩ := hgs
    rw [hballc] at hfi hgi
    have e := hUs hsU R hRq ((bub_transfer _ _).1.mp hfi) ((bub_transfer _ _).1.mp hgi)
    rw [hgv, hgv', pieceIntegral, pieceIntegral, hballc, (bub_transfer _ _).2,
      (bub_transfer _ _).2]
    exact e

/-- **[P0.M2.85] Dilation identity for the bubble, `p = 0`:** the derivative integrand vanishes
pointwise ([P0.M2.46]), and `(s − 2a − 2b) I(s) = 0` because the family [P0.M2.44] is constant
in `u` when `p = 0`. -/
theorem splitDR_bubbleDerivIntegrand_eq_dilation_zero (a b : ℂ) {p : EuclideanSpace ℝ (Fin 1)}
    (hq : p 0 = 0) :
    splitDR 1 (bubbleDerivIntegrand a b p) =ᶠ[codiscrete ℂ] fun s =>
      (s - 2 * a - 2 * b) * splitDR 1 (propagatorProduct 1 [(0, 0, a), (p, 0, b)]) s := by
  have hp : p = 0 := by
    ext i
    fin_cases i
    simpa using hq
  subst hp
  have hR : ∀ s : ℂ, (s - 2 * a - 2 * b) *
      splitDR 1 (propagatorProduct 1 [(0, 0, a), (0, 0, b)]) s = 0 := fun s => by
    have h := hasDerivAt_splitDR_bubbleFam a b 0 s
    simp only [smul_zero] at h
    exact h.unique (hasDerivAt_const _ _)
  have hT : ∀ s v, transverseDR s 1 (bubbleDerivIntegrand a b 0) v = 0 := fun s v => by
    unfold transverseDR
    rw [radialDRAny_congr (g := fun _ => (0 : ℂ)) (fun ρ (hρ : 0 < ρ) => ?_), radialDRAny_zero,
      mul_zero]
    have h := bubbleDeriv_apply_eq a b 0 v (ρ := ρ) (by positivity) (by positivity)
    rw [show (‖v + 0‖ ^ 2 - ‖v‖ ^ 2 + ‖(0 : EuclideanSpace ℝ (Fin 1))‖ ^ 2 : ℝ) = 0 by simp,
      ofReal_zero, mul_zero, zero_mul] at h
    exact h
  filter_upwards [(splitDR_of_transverseDR_eq_zero hT).2] with s hs
  rw [hs, hR s]

/-- **[P0.M2.45] Dilation identity for the bubble:** off a discrete set of `s`,
`splitDR 1` of the derivative integrand [P0.M2.18] is `(s − 2a − 2b) I(a,b)`. Pointwise,
[P0.M2.18] is `−(2a + 2b) f − (v ∂_v + ρ ∂_ρ) f`, so this is integration by parts for the dilation
generator under the split continuation. Both sides are meromorphic, so it suffices to check it on
the pieces (IR piece on a right half-plane, UV piece on a left half-plane, with opposite boundary
terms `∓R [F(R) + F(−R)]`, `F = transverseDR s 1 f`), then the identity theorem [P0.S3]
(`NOTES/blockers/B97.md`, route note 2026-12-22). -/
theorem splitDR_bubbleDerivIntegrand_eq_dilation (a b : ℂ) (p : EuclideanSpace ℝ (Fin 1)) :
    splitDR 1 (bubbleDerivIntegrand a b p) =ᶠ[codiscrete ℂ] fun s =>
      (s - 2 * a - 2 * b) * splitDR 1 (propagatorProduct 1 [(0, 0, a), (p, 0, b)]) s := by
  by_cases hq : p 0 = 0
  · exact splitDR_bubbleDerivIntegrand_eq_dilation_zero a b hq
  · exact splitDR_bubbleDerivIntegrand_eq_dilation_of_ne a b hq

/-- **[P0.M2.22] Differentiation under the split continuation for the bubble family:**
off a discrete set of `s`, `d/dt splitDR 1 (f_t)` at `t = 1` is `splitDR 1` of the pointwise
derivative [P0.M2.18] ([P0.M2.20]). The derivative exists at every `s` by exact homogeneity
[P0.M2.44]; its value is identified by the dilation identity [P0.M2.45]. -/
theorem splitDR_hasDerivAt_bubbleFam (a b : ℂ) (p : EuclideanSpace ℝ (Fin 1)) :
    ∀ᶠ s in codiscrete ℂ,
      HasDerivAt (fun t : ℝ => splitDR 1 (propagatorProduct 1 [(0, 0, a), (t • p, 0, b)]) s)
        (splitDR 1 (bubbleDerivIntegrand a b p) s) 1 := by
  filter_upwards [splitDR_bubbleDerivIntegrand_eq_dilation a b p] with s hs
  rw [hs]
  exact hasDerivAt_splitDR_bubbleFam a b p s

end DISFact.DR
