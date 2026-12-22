import DISFact.DimReg.SplitMassless
import DISFact.DimReg.SplitMasslessCore
import DISFact.DimReg.WilsonScalingProof

/-!
# Exact homogeneity of the bubble family at every `s` [P0.M2.40]–[P0.M2.44]

Shortcut for [P0.M2.22] (`NOTES/blockers/B97.md`, route note of 2026-12-22, agent): the scaling
axiom [P0b.s18] holds off a discrete set, and both sides are in meromorphic normal form ([P0.S9b]),
so it holds at every `s`. For the bubble family `f_u = propagatorProduct 1 [(0,0,a),(u • p,0,b)]`
this gives `splitDR 1 f_u s = u^{s − 2a − 2b} splitDR 1 f_1 s` for every `u > 0` and every `s`,
hence the `u`-derivative at `u = 1` exists at every `s` and equals `(s − 2a − 2b) I(s)`.
-/

namespace DISFact.DR

open Complex Filter Set

/-- **[P0.M2.40] Scaling at every `s`:** for a good, scale-regular integrand and `c > 0`,
`splitDR r (rescale f c) s = c^{−s} splitDR r f s` for every `s` (normal-form upgrade of [P0b.s18]). -/
theorem splitDR_rescale_eq {r : ℕ} {f : DRIntegrand r} (hf : SplitGood r f)
    (hreg : ScaleRegular r f) {c : ℝ} (hc : 0 < c) (s : ℂ) :
    splitDR r (rescale f c) s = (c : ℂ) ^ (-s) * splitDR r f s := by
  have hc0 : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  have hNF : MeromorphicNFOn (fun s => (c : ℂ) ^ (-s) * splitDR r f s) univ := by
    have e : (fun s => (c : ℂ) ^ (-s) * splitDR r f s) =
        (fun s : ℂ => (c : ℂ) ^ (-s)) * splitDR r f := rfl
    rw [e, meromorphicNFOn_mul_iff_right_of_analyticOnNhd]
    · exact meromorphicNFOn_splitDR r f
    · exact (differentiable_neg.const_cpow (Or.inl hc0)).differentiableOn.analyticOnNhd
        isOpen_univ
    · intro u _; rw [Ne, cpow_eq_zero_iff]; tauto
  exact congrFun (eq_of_meromorphicNFOn_of_codiscrete (meromorphicNFOn_splitDR r _) hNF
    (splitDR_rescale_of_scaleRegular hf hreg hc)) s

/-- **[P0.M2.41] Constant multiples at every `s`:** for a good integrand and `κ ≠ 0`,
`splitDR r (κ • f) s = κ splitDR r f s` for every `s` (normal-form upgrade of [P0.S12c]). -/
theorem splitDR_const_smul_eq {r : ℕ} {f : DRIntegrand r} (hf : SplitGood r f) {κ : ℂ}
    (hκ : κ ≠ 0) (s : ℂ) : splitDR r (κ • f) s = κ * splitDR r f s := by
  have h := hf.add_smul hf (κ - 1)
  have e : (κ - 1) • f + f = κ • f := by rw [sub_smul, one_smul, sub_add_cancel]
  rw [e] at h
  have hNF : MeromorphicNFOn (κ • splitDR r f) univ :=
    (meromorphicNFOn_const_smul_iff_meromorphicNFOn hκ).2 (meromorphicNFOn_splitDR r f)
  have := eq_of_meromorphicNFOn_of_codiscrete (meromorphicNFOn_splitDR r _) hNF
    (h.2.mono fun s hs => by rw [hs, Pi.smul_apply, smul_eq_mul]; ring)
  rw [this, Pi.smul_apply, smul_eq_mul]

/-- **[P0.M2.42]** Every propagator product in one parallel dimension is good ([P0.G4a] via
[P0.G4.h17], [P0.G4.h100]). -/
theorem splitGood_propagatorProduct_one (l : List (EuclideanSpace ℝ (Fin 1) × ℝ × ℂ)) :
    SplitGood 1 (propagatorProduct 1 l) := by
  have h := splitGood_translate_rescale_propagatorProduct_of_core
    (fun hr => masslessHardLoopGood_of_pos hr) l one_pos (0 : EuclideanSpace ℝ (Fin 1))
  have e : translate (rescale (propagatorProduct 1 l) 1) 0 = propagatorProduct 1 l := by
    funext v ρ; simp [translate, rescale]
  rwa [e] at h

/-- **[P0.M2.43] Exact homogeneity of the bubble family:** for `u > 0` and every `s`,
`splitDR 1 f_u s = u^{s − 2a − 2b} splitDR 1 f_1 s`, written `exp(log u · (s − 2a − 2b))`. -/
theorem splitDR_bubbleFam_eq (a b : ℂ) (p : EuclideanSpace ℝ (Fin 1)) {u : ℝ} (hu : 0 < u)
    (s : ℂ) :
    splitDR 1 (propagatorProduct 1 [(0, 0, a), (u • p, 0, b)]) s =
      cexp (Real.log u * (s - 2 * a - 2 * b)) *
        splitDR 1 (propagatorProduct 1 [(0, 0, a), (p, 0, b)]) s := by
  set c : ℝ := u⁻¹ with hcdef
  have hc : 0 < c := inv_pos.2 hu
  have hc2 : 0 ≤ c ^ 2 := sq_nonneg c
  set κ : ℂ := ((c ^ 2 : ℝ) : ℂ) ^ (-a) * ((c ^ 2 : ℝ) : ℂ) ^ (-b) with hκdef
  have hcpow : ∀ (x : ℝ) (y : ℂ), 0 < x → ((x : ℝ) : ℂ) ^ y = cexp (Real.log x * y) := by
    intro x y hx
    rw [cpow_def_of_ne_zero (by exact_mod_cast hx.ne'), ofReal_log hx.le]
  have hlogc : Real.log (c ^ 2) = -2 * Real.log u := by
    rw [Real.log_pow, hcdef, Real.log_inv]; push_cast; ring
  have hκ : κ = cexp (-2 * Real.log u * (-a - b)) := by
    rw [hκdef, hcpow _ _ (by positivity), hcpow _ _ (by positivity), ← Complex.exp_add, hlogc]
    congr 1; push_cast; ring
  have hκ0 : κ ≠ 0 := by rw [hκ]; exact Complex.exp_ne_zero _
  -- the integrand identity `f_1(c v, c ρ) = κ f_u(v, ρ)`
  have hfun : rescale (propagatorProduct 1 [(0, 0, a), (p, 0, b)]) c =
      κ • propagatorProduct 1 [(0, 0, a), (u • p, 0, b)] := by
    funext v ρ
    have e1 : ‖c • v + 0‖ ^ 2 + (c * ρ) ^ 2 + (0 : ℝ) ^ 2 =
        c ^ 2 * (‖v + 0‖ ^ 2 + ρ ^ 2 + (0 : ℝ) ^ 2) := by
      rw [add_zero, add_zero, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; ring
    have e2 : ‖c • v + p‖ ^ 2 + (c * ρ) ^ 2 + (0 : ℝ) ^ 2 =
        c ^ 2 * (‖v + u • p‖ ^ 2 + ρ ^ 2 + (0 : ℝ) ^ 2) := by
      have : c • v + p = c • (v + u • p) := by
        rw [smul_add, smul_smul, hcdef, inv_mul_cancel₀ hu.ne', one_smul]
      rw [this, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; ring
    simp only [rescale, propagatorProduct, propagatorIntegrand, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one, Pi.smul_apply, smul_eq_mul]
    rw [e1, e2, ofReal_mul, ofReal_mul, mul_cpow_ofReal_nonneg hc2 (by positivity),
      mul_cpow_ofReal_nonneg hc2 (by positivity), hκdef]
    ring
  have h1 := splitDR_rescale_eq (splitGood_propagatorProduct_one [(0, 0, a), (p, 0, b)])
    (scaleRegular_propagatorProduct _) hc s
  rw [hfun, splitDR_const_smul_eq (splitGood_propagatorProduct_one _) hκ0] at h1
  have hcs : (c : ℂ) ^ (-s) = cexp (Real.log u * s) := by
    rw [hcpow _ _ hc, hcdef, Real.log_inv]; push_cast; ring_nf
  rw [hcs, hκ] at h1
  have h2 := congrArg (fun z => cexp (2 * Real.log u * (-a - b)) * z) h1
  rw [← mul_assoc, ← Complex.exp_add, show 2 * (Real.log u : ℂ) * (-a - b) +
    -2 * Real.log u * (-a - b) = 0 by ring, Complex.exp_zero, one_mul, ← mul_assoc,
    ← Complex.exp_add] at h2
  rw [h2]
  congr 2
  ring

/-- **[P0.M2.44] The `u`-derivative of the bubble family at every `s`:**
`d/du splitDR 1 f_u s |_{u=1} = (s − 2a − 2b) splitDR 1 f_1 s` (from [P0.M2.43]). -/
theorem hasDerivAt_splitDR_bubbleFam (a b : ℂ) (p : EuclideanSpace ℝ (Fin 1)) (s : ℂ) :
    HasDerivAt (fun u : ℝ => splitDR 1 (propagatorProduct 1 [(0, 0, a), (u • p, 0, b)]) s)
      ((s - 2 * a - 2 * b) * splitDR 1 (propagatorProduct 1 [(0, 0, a), (p, 0, b)]) s) 1 := by
  set w : ℂ := s - 2 * a - 2 * b
  have hE : HasDerivAt (fun u : ℝ => cexp (Real.log u * w)) w 1 := by
    have hl := ((Real.hasDerivAt_log one_ne_zero).ofReal_comp.mul_const w).cexp
    convert hl using 1
    simp
  have hD := hE.mul_const (splitDR 1 (propagatorProduct 1 [(0, 0, a), (p, 0, b)]) s)
  refine hD.congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds one_pos] with u hu
  exact splitDR_bubbleFam_eq a b p hu s

end DISFact.DR
