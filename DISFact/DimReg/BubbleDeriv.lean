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

/-- **[P0.M2.45] (TODO) Dilation identity for the bubble:** off a discrete set of `s`,
`splitDR 1` of the derivative integrand [P0.M2.18] is `(s − 2a − 2b) I(a,b)`. Pointwise,
[P0.M2.18] is `−(2a + 2b) f − (v ∂_v + ρ ∂_ρ) f`, so this is integration by parts for the dilation
generator under the split continuation. Both sides are meromorphic, so it suffices to check it on
the pieces (IR piece on a right half-plane, UV piece on a left half-plane, with opposite boundary
terms `∓R [F(R) + F(−R)]`, `F = transverseDR s 1 f`), then the identity theorem [P0.S3]
(`NOTES/blockers/B97.md`, route note 2026-12-22). -/
theorem splitDR_bubbleDerivIntegrand_eq_dilation (a b : ℂ) (p : EuclideanSpace ℝ (Fin 1)) :
    splitDR 1 (bubbleDerivIntegrand a b p) =ᶠ[codiscrete ℂ] fun s =>
      (s - 2 * a - 2 * b) * splitDR 1 (propagatorProduct 1 [(0, 0, a), (p, 0, b)]) s := by
  sorry

/-- **[P0.M2.22] Differentiation under the split continuation for the bubble family:**
off a discrete set of `s`, `d/dt splitDR 1 (f_t)` at `t = 1` is `splitDR 1` of the pointwise
derivative [P0.M2.18] ([P0.M2.20]). The derivative exists at every `s` by exact homogeneity
[P0.M2.44]; its value is identified by the dilation identity [P0.M2.45] (TODO). -/
theorem splitDR_hasDerivAt_bubbleFam (a b : ℂ) (p : EuclideanSpace ℝ (Fin 1)) :
    ∀ᶠ s in codiscrete ℂ,
      HasDerivAt (fun t : ℝ => splitDR 1 (propagatorProduct 1 [(0, 0, a), (t • p, 0, b)]) s)
        (splitDR 1 (bubbleDerivIntegrand a b p) s) 1 := by
  filter_upwards [splitDR_bubbleDerivIntegrand_eq_dilation a b p] with s hs
  rw [hs]
  exact hasDerivAt_splitDR_bubbleFam a b p s

end DISFact.DR
