import DISFact.DimReg.SplitBubble

/-!
# Dilation identity for the bubble: generic pieces [P0.M2.46]–[P0.M2.52]

Helpers for [P0.M2.45] `splitDR_bubbleDerivIntegrand_eq_dilation` (`BubbleDeriv.lean`), route of
`NOTES/blockers/B97.md` (2026-12-22):
* the derivative integrand [P0.M2.18] is `−b (‖v+p‖² − ‖v‖² + ‖p‖²) · f(a, b+1)` pointwise, so its
  transverse continuation is that multiple of the transverse continuation of `f(a, b+1)`
  ([P0.M2.46], [P0.M2.47]);
* the one-dimensional FTC with the boundary terms of the dilation generator, on an interval and on
  the two half-lines ([P0.M2.48]–[P0.M2.51]);
* assembly: piece identities with opposite boundary terms give the identity of the split values
  off a discrete set ([P0.M2.52], identity theorem [P0.S3]).
-/

namespace DISFact.DR

open Complex MeasureTheory Set Filter Topology

/-- **[P0.M2.46] Pointwise form of the derivative integrand:** where both propagator bases are
positive, `−b f(a,b) + b f(a−1,b+1) − b p² f(a,b+1) = −b (‖v+p‖² − ‖v‖² + ‖p‖²) f(a,b+1)`. -/
theorem bubbleDeriv_apply_eq (a b : ℂ) (p v : EuclideanSpace ℝ (Fin 1)) {ρ : ℝ}
    (hA : 0 < ‖v‖ ^ 2 + ρ ^ 2) (hB : 0 < ‖v + p‖ ^ 2 + ρ ^ 2) :
    ((-b) • propagatorProduct 1 [(0, 0, a), (p, 0, b)] +
      (b • propagatorProduct 1 [(0, 0, a - 1), (p, 0, b + 1)] +
        (-b * ((‖p‖ ^ 2 : ℝ) : ℂ)) • propagatorProduct 1 [(0, 0, a), (p, 0, b + 1)])) v ρ =
      (-b * ((‖v + p‖ ^ 2 - ‖v‖ ^ 2 + ‖p‖ ^ 2 : ℝ) : ℂ)) *
        propagatorProduct 1 [(0, 0, a), (p, 0, b + 1)] v ρ := by
  simp only [propagatorProduct, propagatorIntegrand, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, mul_one, add_zero, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  simp only [show (0 : ℝ) ^ 2 = 0 by norm_num, add_zero]
  set A : ℝ := ‖v‖ ^ 2 + ρ ^ 2 with hAdef
  set B : ℝ := ‖v + p‖ ^ 2 + ρ ^ 2 with hBdef
  have hA0 : ((A : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hA.ne'
  have hB0 : ((B : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hB.ne'
  have eA : ((A : ℝ) : ℂ) ^ (-(a - 1)) = ((A : ℝ) : ℂ) ^ (-a) * ((A : ℝ) : ℂ) := by
    rw [show -(a - 1) = -a + 1 by ring, cpow_add _ _ hA0, cpow_one]
  have eB : ((B : ℝ) : ℂ) ^ (-b) = ((B : ℝ) : ℂ) ^ (-(b + 1)) * ((B : ℝ) : ℂ) := by
    conv_lhs => rw [show -b = -(b + 1) + 1 by ring]
    rw [cpow_add _ _ hB0, cpow_one]
  rw [eA, eB]
  generalize ((A : ℝ) : ℂ) ^ (-a) = X
  generalize ((B : ℝ) : ℂ) ^ (-(b + 1)) = Y
  simp only [hAdef, hBdef]
  push_cast
  ring

/-- **[P0.M2.47] Transverse form of the derivative integrand:** at a parallel point `v ∉ {0, −p}`,
the transverse continuation of [P0.M2.18] is `−b (‖v+p‖² − ‖v‖² + ‖p‖²)` times that of
`f(a, b+1)` (at every `s`). -/
theorem transverseDR_bubbleDeriv_eq (a b : ℂ) (p v : EuclideanSpace ℝ (Fin 1)) (hv : v ≠ 0)
    (hvp : v + p ≠ 0) (s : ℂ) :
    transverseDR s 1 ((-b) • propagatorProduct 1 [(0, 0, a), (p, 0, b)] +
      (b • propagatorProduct 1 [(0, 0, a - 1), (p, 0, b + 1)] +
        (-b * ((‖p‖ ^ 2 : ℝ) : ℂ)) • propagatorProduct 1 [(0, 0, a), (p, 0, b + 1)])) v =
      (-b * ((‖v + p‖ ^ 2 - ‖v‖ ^ 2 + ‖p‖ ^ 2 : ℝ) : ℂ)) *
        transverseDR s 1 (propagatorProduct 1 [(0, 0, a), (p, 0, b + 1)]) v := by
  have hv' : 0 < ‖v‖ := norm_pos_iff.2 hv
  have hvp' : 0 < ‖v + p‖ := norm_pos_iff.2 hvp
  unfold transverseDR
  have e : ((-b) • propagatorProduct 1 [(0, 0, a), (p, 0, b)] +
      (b • propagatorProduct 1 [(0, 0, a - 1), (p, 0, b + 1)] +
        (-b * ((‖p‖ ^ 2 : ℝ) : ℂ)) • propagatorProduct 1 [(0, 0, a), (p, 0, b + 1)])) v =
      fun ρ => (-b * ((‖v + p‖ ^ 2 - ‖v‖ ^ 2 + ‖p‖ ^ 2 : ℝ) : ℂ)) *
        propagatorProduct 1 [(0, 0, a), (p, 0, b + 1)] v ρ :=
    funext fun ρ => bubbleDeriv_apply_eq a b p v (by positivity) (by positivity)
  rw [e, radialDRAny_const_mul (nonempty_radialAdmissible_bubble a (b + 1) p v)]
  ring

/-- **[P0.M2.48] FTC for the dilation generator on an interval:** if `H(t) = t F(t)` is continuous
on `[u, w]` with derivative `(κ + 1) F − G` off a countable set, then
`∫_u^w G = (κ + 1) ∫_u^w F − (w F(w) − u F(u))`. -/
theorem integral_dilation_interval {F G : ℝ → ℂ} {κ : ℂ} {u w : ℝ} (huw : u ≤ w) {S : Set ℝ}
    (hS : S.Countable) (hc : ContinuousOn (fun t : ℝ => (t : ℂ) * F t) (Icc u w))
    (hd : ∀ t ∈ Ioo u w \ S, HasDerivAt (fun t : ℝ => (t : ℂ) * F t) ((κ + 1) * F t - G t) t)
    (hF : IntervalIntegrable F volume u w) (hG : IntervalIntegrable G volume u w) :
    ∫ t in u..w, G t = (κ + 1) * (∫ t in u..w, F t) - ((w : ℂ) * F w - (u : ℂ) * F u) := by
  have h := integral_eq_of_hasDerivAt_off_countable_of_le _ _ huw hS hc hd
    ((hF.const_mul (κ + 1)).sub hG)
  rw [intervalIntegral.integral_sub (hF.const_mul _) hG, intervalIntegral.integral_const_mul] at h
  linear_combination -h

/-- **[P0.M2.49] FTC for the dilation generator on `(w, ∞)`:** if `t F(t) → 0` at `+∞`, then
`∫_{t > w} G = (κ + 1) ∫_{t > w} F + w F(w)`. -/
theorem integral_dilation_Ioi {F G : ℝ → ℂ} {κ : ℂ} {w : ℝ}
    (hc : ContinuousWithinAt (fun t : ℝ => (t : ℂ) * F t) (Ici w) w)
    (hd : ∀ t ∈ Ioi w, HasDerivAt (fun t : ℝ => (t : ℂ) * F t) ((κ + 1) * F t - G t) t)
    (hF : IntegrableOn F (Ioi w)) (hG : IntegrableOn G (Ioi w))
    (hlim : Tendsto (fun t : ℝ => (t : ℂ) * F t) atTop (𝓝 0)) :
    ∫ t in Ioi w, G t = (κ + 1) * (∫ t in Ioi w, F t) + (w : ℂ) * F w := by
  have h := integral_Ioi_of_hasDerivAt_of_tendsto hc hd ((hF.const_mul (κ + 1)).sub hG) hlim
  rw [integral_sub (hF.const_mul _) hG, integral_const_mul] at h
  linear_combination -h

/-- **[P0.M2.50] FTC for the dilation generator on `(−∞, u]`:** if `t F(t) → 0` at `−∞`, then
`∫_{t ≤ u} G = (κ + 1) ∫_{t ≤ u} F − u F(u)`. -/
theorem integral_dilation_Iic {F G : ℝ → ℂ} {κ : ℂ} {u : ℝ}
    (hc : ContinuousWithinAt (fun t : ℝ => (t : ℂ) * F t) (Iic u) u)
    (hd : ∀ t ∈ Iio u, HasDerivAt (fun t : ℝ => (t : ℂ) * F t) ((κ + 1) * F t - G t) t)
    (hF : IntegrableOn F (Iic u)) (hG : IntegrableOn G (Iic u))
    (hlim : Tendsto (fun t : ℝ => (t : ℂ) * F t) atBot (𝓝 0)) :
    ∫ t in Iic u, G t = (κ + 1) * (∫ t in Iic u, F t) - (u : ℂ) * F u := by
  have h := integral_Iic_of_hasDerivAt_of_tendsto hc hd ((hF.const_mul (κ + 1)).sub hG) hlim
  rw [integral_sub (hF.const_mul _) hG, integral_const_mul] at h
  linear_combination -h

/-- **[P0.M2.51] The UV region `|t| ≥ R` of the line:** with the hypotheses of [P0.M2.49] at `R`
and of [P0.M2.50] at `−R`, `∫_{|t| ≥ R} G = (κ + 1) ∫_{|t| ≥ R} F + R (F(R) + F(−R))`. -/
theorem integral_dilation_compl_Ioo {F G : ℝ → ℂ} {κ : ℂ} {R : ℝ} (hR : 0 < R)
    (hcP : ContinuousWithinAt (fun t : ℝ => (t : ℂ) * F t) (Ici R) R)
    (hdP : ∀ t ∈ Ioi R, HasDerivAt (fun t : ℝ => (t : ℂ) * F t) ((κ + 1) * F t - G t) t)
    (hcM : ContinuousWithinAt (fun t : ℝ => (t : ℂ) * F t) (Iic (-R)) (-R))
    (hdM : ∀ t ∈ Iio (-R), HasDerivAt (fun t : ℝ => (t : ℂ) * F t) ((κ + 1) * F t - G t) t)
    (hF : IntegrableOn F (Ioo (-R) R)ᶜ) (hG : IntegrableOn G (Ioo (-R) R)ᶜ)
    (hlimP : Tendsto (fun t : ℝ => (t : ℂ) * F t) atTop (𝓝 0))
    (hlimM : Tendsto (fun t : ℝ => (t : ℂ) * F t) atBot (𝓝 0)) :
    ∫ t in (Ioo (-R) R)ᶜ, G t =
      (κ + 1) * (∫ t in (Ioo (-R) R)ᶜ, F t) + (R : ℂ) * (F R + F (-R)) := by
  have hset : (Ioo (-R) R)ᶜ = Iic (-R) ∪ Ici R := by
    ext t; simp only [mem_compl_iff, mem_Ioo, mem_union, mem_Iic, mem_Ici, not_and_or, not_lt]
  have hdisj : Disjoint (Iic (-R)) (Ici R) :=
    Iic_disjoint_Ici.2 (by linarith)
  have hsubM : Iic (-R) ⊆ (Ioo (-R) R)ᶜ := hset ▸ subset_union_left
  have hsubP : Ici R ⊆ (Ioo (-R) R)ᶜ := hset ▸ subset_union_right
  have hIoi : Ioi R ⊆ Ici R := Ioi_subset_Ici_self
  have eG : ∫ t in (Ioo (-R) R)ᶜ, G t = (∫ t in Iic (-R), G t) + ∫ t in Ioi R, G t := by
    rw [hset, setIntegral_union hdisj measurableSet_Ici (hG.mono_set hsubM) (hG.mono_set hsubP),
      integral_Ici_eq_integral_Ioi]
  have eF : ∫ t in (Ioo (-R) R)ᶜ, F t = (∫ t in Iic (-R), F t) + ∫ t in Ioi R, F t := by
    rw [hset, setIntegral_union hdisj measurableSet_Ici (hF.mono_set hsubM) (hF.mono_set hsubP),
      integral_Ici_eq_integral_Ioi]
  rw [eG, eF, integral_dilation_Iic hcM hdM (hF.mono_set hsubM) (hG.mono_set hsubM) hlimM,
    integral_dilation_Ioi hcP hdP (hF.mono_set (hIoi.trans hsubP))
      (hG.mono_set (hIoi.trans hsubP)) hlimP]
  push_cast
  ring

/-- **[P0.M2.52] Assembly of piece identities:** if, at a common stable radius `R`, the continued
IR pieces satisfy `H₁ = K G₁ − B` off a discrete subset of a nonempty open set and the continued UV
pieces satisfy `H₂ = K G₂ + B` likewise (opposite boundary terms `B`), then
`splitDR r g = K · splitDR r f` off a discrete set ([P0.S3], [P0.S7], [P0.S9a]). -/
theorem splitDR_eq_of_piece_identities {r : ℕ} {f g : DRIntegrand r} {R : ℝ}
    (hf : StableRadius r f R) (hg : StableRadius r g R) {K B G₁ G₂ H₁ H₂ : ℂ → ℂ}
    (hK : MeromorphicOn K univ) (hB : MeromorphicOn B univ)
    (hG₁ : IRContinues r f R G₁) (hG₂ : UVContinues r f R G₂)
    (hH₁ : IRContinues r g R H₁) (hH₂ : UVContinues r g R H₂)
    {U V : Set ℂ} (hU : IsOpen U) (hUne : U.Nonempty) (hV : IsOpen V) (hVne : V.Nonempty)
    (hIR : H₁ =ᶠ[codiscreteWithin U] fun s => K s * G₁ s - B s)
    (hUV : H₂ =ᶠ[codiscreteWithin V] fun s => K s * G₂ s + B s) :
    splitDR r g =ᶠ[codiscrete ℂ] fun s => K s * splitDR r f s := by
  have hG₁m := (hG₁).choose_spec.1
  have hG₂m := (hG₂).choose_spec.1
  have hH₁m := (hH₁).choose_spec.1
  have hH₂m := (hH₂).choose_spec.1
  have e₁ := eventuallyEq_codiscrete_of_codiscreteWithin hH₁m ((hK.mul hG₁m).sub hB) hU hUne hIR
  have e₂ := eventuallyEq_codiscrete_of_codiscreteWithin hH₂m ((hK.mul hG₂m).add hB) hV hVne hUV
  rw [splitDR_eq hg, splitDR_eq hf]
  filter_upwards [splitValue_eventuallyEq hH₁ hH₂, splitValue_eventuallyEq hG₁ hG₂, e₁, e₂]
    with s h₁ h₂ h₃ h₄
  rw [h₁, h₂]
  simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, h₃, h₄]
  ring

set_option maxHeartbeats 1000000 in
/-- **[P0.M2.53] Dilation derivative of the Feynman-parameter profile:** for `Re a, Re b > 0` and
`t₀ ∉ {0, −q}`, `d/dt [t g(c, t)] = (1 + 2c) g(c, t) − 2c q (t + q) g_{a, b+1}(c − 1, t)` at `t₀`
(`g = bubG`); pointwise in the Feynman parameter, `Q + 2c t (x t + (1−x)(t+q))
= (1 + 2c) Q − 2c q (t+q)(1−x)` with `Q = x t² + (1−x)(t+q)²`. -/
theorem hasDerivAt_mul_bubG {a b : ℂ} (ha : 0 < a.re) (hb : 0 < b.re) (q : ℝ) (c : ℂ) {t₀ : ℝ}
    (h0 : t₀ ≠ 0) (h1 : t₀ + q ≠ 0) :
    HasDerivAt (fun t : ℝ => (t : ℂ) * bubG a b q c t)
      ((1 + 2 * c) * bubG a b q c t₀ -
        2 * c * (((q * (t₀ + q)) : ℝ) : ℂ) * bubG a (b + 1) q (c - 1) t₀) t₀ := by
  have hm0 : 0 < min (t₀ ^ 2) ((t₀ + q) ^ 2) := lt_min (by positivity) (by positivity)
  set lo : ℝ := min (t₀ ^ 2) ((t₀ + q) ^ 2) / 2 with hlo_def
  set hi : ℝ := (|t₀| + |q| + 1) ^ 2 with hhi_def
  have hlo : 0 < lo := by rw [hlo_def]; linarith
  have hlt1 : lo < t₀ ^ 2 := by
    have := min_le_left (t₀ ^ 2) ((t₀ + q) ^ 2); rw [hlo_def]; linarith
  have hlt2 : lo < (t₀ + q) ^ 2 := by
    have := min_le_right (t₀ ^ 2) ((t₀ + q) ^ 2); rw [hlo_def]; linarith
  set S : Set ℝ := {t | lo < t ^ 2 ∧ lo < (t + q) ^ 2 ∧ |t - t₀| < 1} with hS
  have hSn : S ∈ 𝓝 t₀ := by
    have e1 : ∀ᶠ t in 𝓝 t₀, lo < t ^ 2 :=
      ((continuous_pow 2).tendsto t₀).eventually (lt_mem_nhds hlt1)
    have e2 : ∀ᶠ t in 𝓝 t₀, lo < (t + q) ^ 2 :=
      ((by fun_prop : Continuous fun t : ℝ => (t + q) ^ 2).tendsto t₀).eventually
        (lt_mem_nhds hlt2)
    filter_upwards [e1, e2, Metric.ball_mem_nhds t₀ one_pos] with t e1 e2 e3
    exact ⟨e1, e2, by rwa [Metric.mem_ball, Real.dist_eq] at e3⟩
  have hK : ∀ t ∈ S, ∀ x ∈ Ioo (0 : ℝ) 1, |q * (t + q) * (1 - x)| ≤ |q| * (|t₀| + |q| + 1) := by
    rintro t ⟨-, -, e3⟩ x hx
    have ht : |t| ≤ |t₀| + 1 := by have := abs_sub_abs_le_abs_sub t t₀; linarith
    have htq : |t + q| ≤ |t₀| + |q| + 1 := by have := abs_add_le t q; linarith
    have hx1 : |1 - x| ≤ 1 := by rw [abs_le]; constructor <;> linarith [hx.1, hx.2]
    rw [abs_mul, abs_mul]
    calc |q| * |t + q| * |1 - x| ≤ |q| * (|t₀| + |q| + 1) * 1 := by gcongr
      _ = _ := mul_one _
  have hQ : ∀ t ∈ S, ∀ x ∈ Ioo (0 : ℝ) 1, bubQ q x t ∈ Icc lo hi := by
    rintro t ⟨e1, e2, e3⟩ x hx
    have hx0 := hx.1.le
    have hx1 : 0 ≤ 1 - x := by linarith [hx.2]
    have ht : |t| ≤ |t₀| + |q| + 1 := by
      have := abs_sub_abs_le_abs_sub t t₀; linarith [abs_nonneg q]
    have htq : |t + q| ≤ |t₀| + |q| + 1 := by
      have := abs_add_le t q; have := abs_sub_abs_le_abs_sub t t₀; linarith
    have e4 : t ^ 2 ≤ hi := by
      rw [hhi_def, ← sq_abs t]; exact pow_le_pow_left₀ (abs_nonneg _) ht 2
    have e5 : (t + q) ^ 2 ≤ hi := by
      rw [hhi_def, ← sq_abs (t + q)]; exact pow_le_pow_left₀ (abs_nonneg _) htq 2
    simp only [bubQ]
    constructor
    · nlinarith [mul_le_mul_of_nonneg_left e1.le hx0, mul_le_mul_of_nonneg_left e2.le hx1]
    · nlinarith [mul_le_mul_of_nonneg_left e4 hx0, mul_le_mul_of_nonneg_left e5 hx1]
  have ht₀ : t₀ ∈ S := mem_of_mem_nhds hSn
  have hφ : ∀ t, Measurable fun x => bubQ q x t := fun t => by unfold bubQ; fun_prop
  have hW := integrableOn_bubW ha hb
  have hb1 : 0 < (b + 1).re := by simp; linarith
  have hW1 := integrableOn_bubW ha hb1
  have hint := (differentiable_integral_Ioo_cpow hW (hφ t₀) hlo (hQ t₀ ht₀)).1 c
  have hint1 := (differentiable_integral_Ioo_cpow hW1 (hφ t₀) hlo (hQ t₀ ht₀)).1 (c - 1)
  have mQ : ∀ (t : ℝ) (w : ℂ), AEStronglyMeasurable (fun x => ((bubQ q x t : ℝ) : ℂ) ^ w)
      (volume.restrict (Ioo (0 : ℝ) 1)) := fun t w =>
    ((measurable_ofReal.comp (hφ t)).pow_const w).aestronglyMeasurable
  set C : ℝ := ‖1 + 2 * c‖ * cpowBound lo hi c +
    ‖2 * c‖ * (|q| * (|t₀| + |q| + 1)) * cpowBound lo hi (c - 1) with hC
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioo (0 : ℝ) 1))
    (F := fun (t x : ℝ) => (t : ℂ) * (bubW a b x * ((bubQ q x t : ℝ) : ℂ) ^ c))
    (F' := fun (t x : ℝ) => bubW a b x * ((1 + 2 * c) * ((bubQ q x t : ℝ) : ℂ) ^ c -
      2 * c * (((q * (t + q) * (1 - x)) : ℝ) : ℂ) * ((bubQ q x t : ℝ) : ℂ) ^ (c - 1)))
    (bound := fun x => ‖bubW a b x‖ * C) hSn
    (Eventually.of_forall fun t => aestronglyMeasurable_const.mul
      (hW.aestronglyMeasurable.mul (mQ t c)))
    (hint.const_mul _)
    (hW.aestronglyMeasurable.mul ((aestronglyMeasurable_const.mul (mQ t₀ c)).sub
      ((aestronglyMeasurable_const.mul (measurable_ofReal.comp
        (by fun_prop : Measurable fun x : ℝ => q * (t₀ + q) * (1 - x))).aestronglyMeasurable).mul
        (mQ t₀ (c - 1)))))
    ?_ (hW.norm.mul_const C) ?_
  · have eF : (fun t : ℝ => (t : ℂ) * bubG a b q c t) =
        fun t : ℝ => ∫ x in Ioo (0 : ℝ) 1, (t : ℂ) * (bubW a b x * ((bubQ q x t : ℝ) : ℂ) ^ c) := by
      funext t; rw [integral_const_mul]; rfl
    rw [eF]
    convert key.2 using 1
    have hpt : ∀ x ∈ Ioo (0 : ℝ) 1, bubW a b x * ((1 + 2 * c) * ((bubQ q x t₀ : ℝ) : ℂ) ^ c -
        2 * c * (((q * (t₀ + q) * (1 - x)) : ℝ) : ℂ) * ((bubQ q x t₀ : ℝ) : ℂ) ^ (c - 1)) =
        (1 + 2 * c) * (bubW a b x * ((bubQ q x t₀ : ℝ) : ℂ) ^ c) -
          2 * c * (((q * (t₀ + q)) : ℝ) : ℂ) *
            (bubW a (b + 1) x * ((bubQ q x t₀ : ℝ) : ℂ) ^ (c - 1)) := by
      intro x hx
      have h1x : ((1 - x : ℝ) : ℂ) ≠ 0 := by
        have : 0 < 1 - x := by linarith [hx.2]
        exact_mod_cast this.ne'
      have eW : bubW a (b + 1) x = bubW a b x * ((1 - x : ℝ) : ℂ) := by
        unfold bubW
        rw [show b + 1 - 1 = (b - 1) + 1 by ring, cpow_add _ _ h1x, cpow_one]
        ring
      rw [eW]
      push_cast
      ring
    rw [setIntegral_congr_fun measurableSet_Ioo hpt, integral_sub (hint.const_mul _)
      (hint1.const_mul _), integral_const_mul, integral_const_mul]
    rfl
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx t ht
    have hn : ‖((bubQ q x t : ℝ) : ℂ)‖ ∈ Icc lo hi := by
      have h := hQ t ht x hx
      rw [norm_real, Real.norm_of_nonneg (hlo.le.trans h.1)]; exact h
    have b1 := norm_cpow_le_cpowBound (w₀ := c) (w := c) hlo hn (by simp)
    have b2 := norm_cpow_le_cpowBound (w₀ := c - 1) (w := c - 1) hlo hn (by simp)
    have b3 := hK t ht x hx
    calc _ = ‖bubW a b x‖ * ‖(1 + 2 * c) * ((bubQ q x t : ℝ) : ℂ) ^ c -
          2 * c * (((q * (t + q) * (1 - x)) : ℝ) : ℂ) * ((bubQ q x t : ℝ) : ℂ) ^ (c - 1)‖ :=
          norm_mul _ _
      _ ≤ ‖bubW a b x‖ * (‖1 + 2 * c‖ * ‖((bubQ q x t : ℝ) : ℂ) ^ c‖ +
          ‖2 * c‖ * |q * (t + q) * (1 - x)| * ‖((bubQ q x t : ℝ) : ℂ) ^ (c - 1)‖) := by
        gcongr
        refine (norm_sub_le _ _).trans (le_of_eq ?_)
        simp only [norm_mul, norm_real, Real.norm_eq_abs, abs_mul]
      _ ≤ ‖bubW a b x‖ * C := by rw [hC]; gcongr
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx t ht
    have hQp : 0 < bubQ q x t := hlo.trans_le (hQ t ht x hx).1
    have hslit : ((bubQ q x t : ℝ) : ℂ) ∈ slitPlane := ofReal_mem_slitPlane.2 hQp
    have hQ0 : ((bubQ q x t : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hQp.ne'
    have hQd : HasDerivAt (fun y : ℝ => bubQ q x y) (2 * x * t + 2 * (1 - x) * (t + q)) t := by
      have h := (((hasDerivAt_id t).pow 2).const_mul x).add
        ((((hasDerivAt_id t).add_const q).pow 2).const_mul (1 - x))
      convert h using 1
      · funext y; simp [bubQ]
      · simp only [id]; ring
    have hA : HasDerivAt (fun y : ℝ => (y : ℂ)) 1 t := by
      simpa using (hasDerivAt_id t).ofReal_comp
    have hB := (Complex.hasStrictDerivAt_cpow_const (c := c) hslit).hasDerivAt.comp t
      hQd.ofReal_comp
    simp only [Function.comp_def] at hB
    have hD : HasDerivAt (fun y : ℝ => (y : ℂ) * (bubW a b x * ((bubQ q x y : ℝ) : ℂ) ^ c))
        (1 * (bubW a b x * ((bubQ q x t : ℝ) : ℂ) ^ c) + (t : ℂ) * (bubW a b x *
          (c * ((bubQ q x t : ℝ) : ℂ) ^ (c - 1) * ((2 * x * t + 2 * (1 - x) * (t + q) : ℝ) : ℂ))))
        t := hA.mul (hB.const_mul _)
    refine hD.congr_deriv ?_
    have eQ : ((bubQ q x t : ℝ) : ℂ) ^ c =
        ((bubQ q x t : ℝ) : ℂ) ^ (c - 1) * ((bubQ q x t : ℝ) : ℂ) := by
      conv_lhs => rw [show c = (c - 1) + 1 by ring]
      rw [cpow_add _ _ hQ0, cpow_one]
    rw [eQ]
    generalize ((bubQ q x t : ℝ) : ℂ) ^ (c - 1) = Y
    simp only [bubQ]
    push_cast
    ring

/-- **[P0.M2.54] Transverse dilation identity (convergent exponents):** for `Re a, Re b > 0`, `s` off
the transverse poles of `f(a, b)` and `f(a, b+1)`, and a parallel point `t₀ ∉ {0, −p}` (coordinate
`t = v 0`), with `F = transverseDR s 1 f(a,b)` and `G` the transverse continuation of [P0.M2.18]:
`d/dt [t F(t)] = (s − 2a − 2b) F(t₀) − G(t₀)` (step (a) of `NOTES/blockers/B97.md`; from the closed
form [P0.G3.h68] and [P0.M2.53], [P0.M2.47]). -/
theorem hasDerivAt_mul_transverse_bubble {a b : ℂ} (ha : 0 < a.re) (hb : 0 < b.re)
    (p : EuclideanSpace ℝ (Fin 1)) {s : ℂ} (hs : s - 1 ∉ propagatorPoles 0 (a + b))
    (hs' : s - 1 ∉ propagatorPoles 0 (a + (b + 1))) {t₀ : ℝ} (h0 : t₀ ≠ 0) (h1 : t₀ + p 0 ≠ 0) :
    HasDerivAt (fun t : ℝ => (t : ℂ) *
        transverseDR s 1 (propagatorProduct 1 [(0, 0, a), (p, 0, b)]) (bubCoord.symm t))
      ((s - 2 * a - 2 * b) *
          transverseDR s 1 (propagatorProduct 1 [(0, 0, a), (p, 0, b)]) (bubCoord.symm t₀) -
        transverseDR s 1 ((-b) • propagatorProduct 1 [(0, 0, a), (p, 0, b)] +
          (b • propagatorProduct 1 [(0, 0, a - 1), (p, 0, b + 1)] +
            (-b * ((‖p‖ ^ 2 : ℝ) : ℂ)) • propagatorProduct 1 [(0, 0, a), (p, 0, b + 1)]))
          (bubCoord.symm t₀)) t₀ := by
  set c : ℂ := (s - 1) / 2 - a - b with hc
  set q : ℝ := p 0 with hq
  have hb1 : 0 < (b + 1).re := by simp; linarith
  have hev : (fun t : ℝ => (t : ℂ) *
      transverseDR s 1 (propagatorProduct 1 [(0, 0, a), (p, 0, b)]) (bubCoord.symm t)) =ᶠ[𝓝 t₀]
      fun t => bubP a b s * ((t : ℂ) * bubG a b q c t) := by
    have e1 : ∀ᶠ t in 𝓝 t₀, t ≠ 0 := isOpen_ne.mem_nhds h0
    have e2 : ∀ᶠ t in 𝓝 t₀, t + q ≠ 0 :=
      ((by fun_prop : Continuous fun t : ℝ => t + q).tendsto t₀).eventually (isOpen_ne.mem_nhds h1)
    have hne : ∀ᶠ t in 𝓝 t₀, t ≠ 0 ∧ t + q ≠ 0 := e1.and e2
    filter_upwards [hne] with t ht
    rw [bub_transverse ha hb p (bubCoord.symm t) (by rw [bubCoord_symm_apply]; exact ht.1)
      (by rw [bubCoord_symm_apply]; exact ht.2) hs, bubCoord_symm_apply]
    ring
  refine (((hasDerivAt_mul_bubG ha hb q c h0 h1).const_mul (bubP a b s)).congr_of_eventuallyEq
    hev).congr_deriv ?_
  -- the value at `t₀`
  set v := bubCoord.symm t₀ with hvdef
  have hv0 : v 0 = t₀ := bubCoord_symm_apply t₀
  have hv : v ≠ 0 := fun h => h0 (by rw [← hv0, h]; rfl)
  have hvp : v + p ≠ 0 := fun h => h1 (by
    have : (v + p) 0 = 0 := by rw [h]; rfl
    rwa [PiLp.add_apply, hv0] at this)
  have hn1 : ‖v‖ ^ 2 = t₀ ^ 2 := by rw [norm_sq_eq_zero_sq, hv0]
  have hn2 : ‖v + p‖ ^ 2 = (t₀ + q) ^ 2 := by rw [norm_sq_eq_zero_sq, PiLp.add_apply, hv0]
  have hn3 : ‖p‖ ^ 2 = q ^ 2 := by rw [norm_sq_eq_zero_sq]
  rw [transverseDR_bubbleDeriv_eq a b p v hv hvp s,
    bub_transverse ha hb p v (by rw [hv0]; exact h0) (by rw [hv0]; exact h1) hs,
    bub_transverse ha hb1 p v (by rw [hv0]; exact h0) (by rw [hv0]; exact h1) hs', hv0,
    hn1, hn2, hn3, show (s - 1) / 2 - a - (b + 1) = c - 1 by rw [hc]; ring]
  have hz : a + b - (s - 1) / 2 ≠ 0 := fun hz0 => hs (Or.inr (by
    rw [show a + b - (s - 1 + 0) / 2 = a + b - (s - 1) / 2 by ring, hz0, Complex.Gamma_zero]))
  have hb0 : b ≠ 0 := fun h => by rw [h] at hb; simp at hb
  have hGa : Gamma a ≠ 0 := Complex.Gamma_ne_zero_of_re_pos ha
  have hGb : Gamma b ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hb
  have eP : bubP a (b + 1) s = bubP a b s * (a + b - (s - 1) / 2) / b := by
    unfold bubP
    rw [show a + (b + 1) - (s - 1) / 2 = (a + b - (s - 1) / 2) + 1 by ring,
      Complex.Gamma_add_one _ hz, Complex.Gamma_add_one _ hb0]
    field_simp
  rw [eP]
  generalize bubG a b q c t₀ = g
  generalize bubG a (b + 1) q (c - 1) t₀ = g1
  field_simp
  rw [hc]
  push_cast
  ring

end DISFact.DR
