import DISFact.Assembly.HardKernelRegionRealLimit
import DISFact.Assembly.HardKernelVertexRegionGen

/-!
# [P4.h13.reg.b, graph side] A region term of real-emission form

`RealForm` collects what the per-graph traces have to supply: the two-cut data [P4.h13.reg.a.d1] and a pre-integrand
equal to the hard factor `h` times the target density at `(k̂⁺, ±k⁻, ±k_T)`. The outer integral of the hard loop's value
[GE.E29n] is then the abstract region term of [P4.h13.reg.b], and its `η → 0⁺` limit is the kernel on the density.

`realDens_of_holder` gives the conditions on the density from the [H3] bounds. `RealAdmissible` stays a hypothesis:
[H3] does not imply it.
-/

namespace DISFact.RegionReal

open Complex Filter Set Topology MeasureTheory _root_.DISFact.GE _root_.DISFact.OrderTwo

variable {nf : ℕ}

/-! ### The density -/

/-- **[P4.h13.reg.b.h1]** The majorant [P4.h14.b1] is at most `1`. -/
theorem treeDom_le_one (T : TargetSubgraph nf) (δ km : ℝ) (kT : EuclideanSpace ℝ (Fin 2)) :
    treeDom T δ km kT ≤ 1 := by
  unfold treeDom
  have h1 : (1 + (2 * (δ * T.Pplus) / T.m ^ 2 * km) ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by
    linarith [sq_nonneg (2 * (δ * T.Pplus) / T.m ^ 2 * km)])
  have h2 : (1 + ‖T.m⁻¹ • kT‖ ^ 2) ^ (-(4 : ℝ) / 2) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith [sq_nonneg ‖T.m⁻¹ • kT‖]) (by norm_num)
  exact (mul_le_mul h1 h2 (by positivity) zero_le_one).trans_eq (one_mul 1)

/-- **[P4.h13.reg.b.h2]** A density with the [H3] bounds is continuous in `(ξ, k⁻, k_T)` for `0 < ξ < 1`. -/
theorem continuousOn_of_holder {T : TargetSubgraph nf} {α : ℝ} {ρ : LC → ℂ} (hα : 0 < α)
    (h : HolderDensity T α ρ) :
    ContinuousOn (fun q : ℝ × LF.Momentum => ρ ⟨q.1 * T.Pplus, q.2.1, q.2.2⟩) (Ioo 0 1 ×ˢ univ) := by
  rintro ⟨ξ₀, p₀⟩ ⟨⟨h0, h1⟩, -⟩
  dsimp only at h0 h1
  refine ContinuousAt.continuousWithinAt ?_
  obtain ⟨δ, hδ, hδ0, hδ1⟩ : ∃ δ : ℝ, 0 < δ ∧ δ < ξ₀ ∧ ξ₀ < 1 - δ :=
    ⟨min ξ₀ (1 - ξ₀) / 2, by have := lt_min h0 (sub_pos.2 h1); linarith,
      by linarith [min_le_left ξ₀ (1 - ξ₀)], by linarith [min_le_right ξ₀ (1 - ξ₀)]⟩
  obtain ⟨C, hC, -, hH, hc⟩ := h δ hδ
  have hc0 : Continuous fun p : LF.Momentum => ρ ⟨ξ₀ * T.Pplus, p.1, p.2⟩ :=
    (hc ξ₀ ⟨hδ0.le, hδ1.le⟩).comp continuous_swap
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have hlim : Tendsto (fun q : ℝ × LF.Momentum => C * |q.1 - ξ₀| ^ α +
      ‖ρ ⟨ξ₀ * T.Pplus, q.2.1, q.2.2⟩ - ρ ⟨ξ₀ * T.Pplus, p₀.1, p₀.2⟩‖) (𝓝 (ξ₀, p₀)) (𝓝 0) := by
    have hcont : Continuous fun q : ℝ × LF.Momentum => C * |q.1 - ξ₀| ^ α +
        ‖ρ ⟨ξ₀ * T.Pplus, q.2.1, q.2.2⟩ - ρ ⟨ξ₀ * T.Pplus, p₀.1, p₀.2⟩‖ := by
      refine (continuous_const.mul ((continuous_fst.sub continuous_const).abs.rpow_const
        fun _ => Or.inr hα.le)).add ?_
      exact ((hc0.comp continuous_snd).sub continuous_const).norm
    have := hcont.tendsto (ξ₀, p₀)
    simpa [Real.zero_rpow hα.ne'] using this
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim
  have hev : ∀ᶠ q : ℝ × LF.Momentum in 𝓝 (ξ₀, p₀), q.1 ∈ Icc δ (1 - δ) :=
    continuous_fst.continuousAt.eventually (Icc_mem_nhds hδ0 hδ1)
  filter_upwards [hev] with q hq
  refine (norm_sub_le_norm_sub_add_norm_sub _ (ρ ⟨ξ₀ * T.Pplus, q.2.1, q.2.2⟩) _).trans ?_
  gcongr
  refine (hH q.1 hq ξ₀ ⟨hδ0.le, hδ1.le⟩ q.2.1 q.2.2).trans ?_
  exact mul_le_of_le_one_right (by positivity) (treeDom_le_one _ _ _ _)

/-- **[P4.h13.reg.b.h3]** The conditions [P4.h13.reg.b.d8] from the [H3] bounds and the support `0 < k⁺ ≤ P⁺`. -/
theorem realDens_of_holder {T : TargetSubgraph nf} {α : ℝ} {ρ : LC → ℂ} (hα : 0 < α) (h : HolderDensity T α ρ)
    (h0 : ∀ k : LC, k.plus ≤ 0 ∨ T.Pplus < k.plus → ρ k = 0) {x : ℝ} (hx0 : 0 < x) :
    RealDens (fun ξ p => ρ ⟨ξ * T.Pplus, p.1, p.2⟩) x := by
  have hP := T.Pplus_pos
  have hc := continuousOn_of_holder hα h
  refine ⟨fun p => ?_, ?_, fun ξ hξ p => h0 _ (Or.inr (by dsimp only; nlinarith)), ?_⟩
  · have h1 : ContinuousOn (fun ξ : ℝ => ρ ⟨ξ * T.Pplus, p.1, p.2⟩) (Ioo 0 1) :=
      hc.comp (f := fun ξ : ℝ => (ξ, p)) (by fun_prop) fun ξ hξ => ⟨hξ, trivial⟩
    classical
    have h2 : Measurable ((Ioo (0 : ℝ) 1).piecewise (fun ξ : ℝ => ρ ⟨ξ * T.Pplus, p.1, p.2⟩) fun _ => 0) :=
      h1.measurable_piecewise continuousOn_const measurableSet_Ioo
    have h3 : Measurable (({1} : Set ℝ).indicator fun _ => ρ ⟨1 * T.Pplus, p.1, p.2⟩) :=
      measurable_const.indicator (measurableSet_singleton 1)
    have h4 := h2.add h3
    refine cast (congrArg _ (funext fun ξ => ?_)) h4
    rw [Pi.add_apply]
    by_cases h4 : ξ ∈ Ioo (0 : ℝ) 1
    · simp [Set.piecewise, h4, h4.2.ne]
    · by_cases h5 : ξ = 1
      · subst h5; simp [Set.piecewise]
      · have : ρ ⟨ξ * T.Pplus, p.1, p.2⟩ = 0 := h0 _ (by
          dsimp only
          rcases le_or_gt ξ 0 with h6 | h6
          · exact Or.inl (mul_nonpos_of_nonpos_of_nonneg h6 hP.le)
          · refine Or.inr ?_
            have : 1 < ξ := lt_of_le_of_ne (not_lt.1 fun h7 => h4 ⟨h6, h7⟩) (Ne.symm h5)
            nlinarith)
        simp [Set.piecewise, h4, h5, this]
  · have h1 := (hc.mono (prod_mono (Ioo_subset_Ioo_left hx0.le) (subset_refl univ))).aestronglyMeasurable
      (μ := (volume : Measure ℝ).prod (volume : Measure LF.Momentum)) (measurableSet_Ioo.prod MeasurableSet.univ)
    rwa [← Measure.prod_restrict, Measure.restrict_univ] at h1
  · obtain ⟨C, -, hb, -⟩ := h x hx0
    exact ⟨fun p => C * treeDom T x p.1 p.2, (integrable_treeDom T hx0).swap.const_mul C,
      fun ξ hξ p => hb ξ ⟨hξ.1.le, hξ.2⟩ p.1 p.2⟩

/-! ### Constant factors -/

variable {h : ℝ → ℝ → ℝ → ℂ} {h0 : ℝ → ℝ → ℂ} {D : ℝ → LF.Momentum → ℂ} {P x qm : ℝ}

/-- **[P4.h13.reg.b.h4]** The conditions on the hard factor are stable under a constant. -/
theorem RealHard.const_mul (H : RealHard h h0 P x qm) (c : ℂ) :
    RealHard (fun η lp t => c * h η lp t) (fun ξ u => c * h0 ξ u) P x qm := by
  obtain ⟨M, hM⟩ := H.bound
  refine ⟨fun η => (H.meas η).const_mul c, ⟨‖c‖ * M, fun η hη ξ hξ u hu => ?_⟩, fun η hη lp hl => ?_,
    fun ξ hξ u hu => (H.lim ξ hξ u hu).const_mul c⟩
  · rw [norm_mul, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (hM η hη ξ hξ u hu) (norm_nonneg _)
  · obtain ⟨M', hM'⟩ := H.fixed η hη lp hl
    exact ⟨‖c‖ * M', fun t h1 h2 h3 => by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hM' t h1 h2 h3) (norm_nonneg _)⟩

/-- **[P4.h13.reg.b.h5]** Admissibility is stable under a constant. -/
theorem RealAdmissible.const_mul (H : RealAdmissible h D P x qm) (c : ℂ) :
    RealAdmissible (fun η lp t => c * h η lp t) D P x qm := by
  intro η hη lp hl p a ha
  obtain ⟨A⟩ := H η hη lp hl p a ha
  exact ⟨(A.addSmul A (c - 1)).congr fun ρ _ => by unfold regionF; ring⟩

/-! ### Region terms -/

variable {Γ : CutGraph nf}

/-- **[P4.h13.reg.b.d13]** A two-loop term of real-emission form: two cut lines with the gluon (loop `j`) in the hard
one, and a pre-integrand equal to `h` times the target density `dens` at `(k̂⁺, ±k⁻, ±k_T)`. The equation is asked only
where both cut factors are nonzero. -/
structure RealForm (t : Term Γ) (k j : Fin Γ.g.loops) (hq hg : Fin Γ.g.nH) (a s : ℤ) (P x qm : ℝ)
    (h : ℂ → ℝ → ℝ → ℝ → ℂ) (dens : LC → ℂ) : Prop where
  two : TwoCutReal t k j hq hg a s
  loops : Γ.g.loops = 2
  pdf : t.kin.pdf = none
  pct : t.pdfCt = none
  ons : onShellInsertion t = false
  shape : hardShape t.route = .one j (Pi.single j 1)
  q : t.factorTerm.kin.q = ⟨-(x * P), qm, 0⟩
  pre : ∀ (ℓ : LoopMomenta Γ) (ρ η : ℝ) (ε : ℂ), ε ≠ 0 → 0 < η → 0 < s * (ℓ j).1 →
    0 < qm - gluonMinus (s * (ℓ j).1) (‖(ℓ j).2‖ ^ 2 + ρ ^ 2) →
    preIntegrandD t ⟨Pi.single j 1, twoCutRealMom k j a s (-(x * P)) qm ρ ℓ, -ρ ^ 2, true⟩ η (4 - 2 * ε) =
      h ε η (s * (ℓ j).1) (‖(ℓ j).2‖ ^ 2 + ρ ^ 2) *
        dens ⟨realPlus (-(x * P)) qm (s * (ℓ j).1) (‖(ℓ j).2‖ ^ 2 + ρ ^ 2), a * (ℓ k).1, (a : ℝ) • (ℓ k).2⟩

/-- **[P4.h13.reg.b.d14]** The factor `(2π)^{−8+2ε}` of [GE.E29l]. -/
noncomputable def loopNorm (ε : ℂ) : ℂ := ((2 * Real.pi : ℂ) ^ 8)⁻¹ * (2 * Real.pi : ℂ) ^ (2 * ε)

namespace RealForm

variable {t : Term Γ} {k j : Fin Γ.g.loops} {hq hg : Fin Γ.g.nH} {a s : ℤ} {h : ℂ → ℝ → ℝ → ℝ → ℂ}
  {h0 : ℂ → ℝ → ℝ → ℂ} {dens : LC → ℂ}

/-- **[P4.h13.reg.b.i1]** The value [GE.E29l] is the region integrand [P4.h13.reg.b.d2]. -/
theorem termEvalDBlobAt_eq (H : RealForm t k j hq hg a s P x qm h dens) (hP : 0 < P) (ℓ : LoopMomenta Γ)
    (ρ : ℝ) {η : ℝ} (hη : 0 < η) {ε : ℂ} (hε : ε ≠ 0) :
    termEvalDBlobAt t true (Pi.single j 1) (-ρ ^ 2) ℓ η ε =
      regionF (fun lp t => loopNorm ε * h ε η lp t) (fun ξ => dens ⟨ξ * P, a * (ℓ k).1, (a : ℝ) • (ℓ k).2⟩)
        P x qm (s * (ℓ j).1) (‖(ℓ j).2‖ ^ 2 + ρ ^ 2) := by
  have hL : 4 * Γ.g.loops = 8 := by rw [H.loops]
  have h1 : t.factorTerm.kin.q.minus = qm := congrArg LC.minus H.q
  have h2 : t.factorTerm.kin.q.plus = -(x * P) := congrArg LC.plus H.q
  rw [H.two.termEvalDBlobAt_eq, h1, h2, hL]
  unfold regionF
  dsimp only
  rw [div_mul_cancel₀ _ hP.ne']
  by_cases c1 : 0 < s * (ℓ j).1
  · by_cases c2 : 0 < qm - gluonMinus (s * (ℓ j).1) (‖(ℓ j).2‖ ^ 2 + ρ ^ 2)
    · rw [H.pre ℓ ρ η ε hε hη c1 c2, loopNorm]; ring
    · have e : LF.cutFactor (qm - gluonMinus (s * (ℓ j).1) (‖(ℓ j).2‖ ^ 2 + ρ ^ 2)) = 0 := by
        unfold LF.cutFactor; exact ite_eq_right c2
      rw [e]; simp
  · have e : LF.cutFactor (s * (ℓ j).1) = 0 := by unfold LF.cutFactor; exact ite_eq_right c1
    rw [e]; simp

/-- **[P4.h13.reg.b.i2]** The hard loop's value [GE.E29n] is the abstract region term. -/
theorem hardValueOne_eq (H : RealForm t k j hq hg a s P x qm h dens) (hP : 0 < P)
    (z : {i // i ≠ j} → LF.Momentum) {η : ℝ} (hη : 0 < η) {ε : ℂ} (hε : ε ≠ 0) :
    hardValueOne radialDimReg t j (Pi.single j 1) z η ε =
      regionInner (fun lp t => loopNorm ε * h ε η lp t)
        (fun ξ => dens ⟨ξ * P, ((a : ℝ) • z ⟨k, H.two.ne⟩).1, ((a : ℝ) • z ⟨k, H.two.ne⟩).2⟩) P x qm ε := by
  have hwo : ∀ lp v, withHard j z lp v k = z ⟨k, H.two.ne⟩ := fun lp v => by simp [withHard, H.two.ne]
  have hwu : ∀ lp v, withHard j z lp v j = (lp, v) := fun lp v => by simp [withHard]
  unfold hardValueOne
  rw [show pinPlus t j = none from pinPlus_dis _ H.pdf _, H.two.hard]
  dsimp only
  simp only [H.termEvalDBlobAt_eq hP _ _ hη hε, hwo, hwu]
  unfold regionInner
  have hs : (s : ℝ) ≠ 0 := by rcases H.two.hs with e | e <;> rw [e] <;> norm_num
  have habs : |((s : ℝ))⁻¹| = 1 := by rcases H.two.hs with e | e <;> rw [e] <;> norm_num
  refine (Measure.integral_comp_mul_left (fun lp : ℝ => radialDimReg.integral (FR.transverseDim ε) 2 fun v ρ =>
    regionF (fun lp t => loopNorm ε * h ε η lp t)
      (fun ξ => dens ⟨ξ * P, a * (z ⟨k, H.two.ne⟩).1, (a : ℝ) • (z ⟨k, H.two.ne⟩).2⟩) P x qm lp
        (‖v‖ ^ 2 + ρ ^ 2)) (s : ℝ)).trans ?_
  rw [habs, one_smul]
  rfl

/-- **[P4.h13.reg.b.i3] The limit `η → 0⁺` of the outer integral** of a term of real-emission form, `Re ε < 0`. -/
theorem tendsto_integral_hardValueOne (H : RealForm t k j hq hg a s P x qm h dens) (hP : 0 < P) (hqm : 0 < qm)
    (hx : x < 1) {ε : ℂ} (hε : ε.re < 0) (Hh : RealHard (h ε) (h0 ε) P x qm)
    (HD : RealDens (fun ξ p => dens ⟨ξ * P, p.1, p.2⟩) x)
    (hadm : RealAdmissible (h ε) (fun ξ p => dens ⟨ξ * P, p.1, p.2⟩) P x qm) :
    Tendsto (fun η : ℝ => ∫ z, hardValueOne radialDimReg t j (Pi.single j 1) z η ε
        ∂pinMeasure (fun i : {i // i ≠ j} => pinPlus t i.1)) (𝓝[>] 0)
      (𝓝 (regionConst P ε * ∫ ξ in Ioo x 1, (∫ u in Ioo (0 : ℝ) 1,
        ((ttOf P x qm ξ u : ℝ) : ℂ) ^ (-ε) * (loopNorm ε * h0 ε ξ u)) *
          ∫ p : LF.Momentum, dens ⟨ξ * P, p.1, p.2⟩)) := by
  have hε0 : ε ≠ 0 := fun e => by simp [e] at hε
  refine (tendsto_integral_regionInner hP hqm hx hε (Hh.const_mul (loopNorm ε)) HD
    (hadm.const_mul (loopNorm ε))).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with η hη
  have h1 := integral_one_loop t H.pdf H.two.ne H.two.all _
    (fun p => regionInner (fun lp t => loopNorm ε * h ε η lp t)
      (fun ξ => dens ⟨ξ * P, ((a : ℝ) • p).1, ((a : ℝ) • p).2⟩) P x qm ε)
    fun z => H.hardValueOne_eq hP z hη hε0
  rw [h1]
  exact (integral_sign_smul H.two.ha fun p => regionInner (fun lp t => loopNorm ε * h ε η lp t)
    (fun ξ => dens ⟨ξ * P, p.1, p.2⟩) P x qm ε).symm

/-- **[P4.h13.reg.b.i] The bare value [GE.E30] near `ε = 0`** of a term of real-emission form, for any function `K`
meromorphic at `0` that is the kernel integral for `Re ε < 0` (the continuation is [P4.h13.reg.d]). -/
theorem termEvalDBare_eq (H : RealForm t k j hq hg a s P x qm h dens) (hP : 0 < P) (hqm : 0 < qm) (hx : 0 < x)
    (hx1 : x < 1) {c0 c1 c2 : ℂ → ℝ → ℂ}
    (Hh : ∀ᶠ ε in 𝓝[{z : ℂ | z.re < 0}] (0 : ℂ), RealHard (h ε) (h0 ε) P x qm ∧
      RealAdmissible (h ε) (fun ξ p => dens ⟨ξ * P, p.1, p.2⟩) P x qm ∧
      ∀ z ∈ Ioo x 1, ∀ u ∈ Ioo (0 : ℝ) 1, h0 ε (x / z) u = c0 ε z / u + c1 ε z + c2 ε z * u)
    (HD : RealDens (fun ξ p => dens ⟨ξ * P, p.1, p.2⟩) x) {K : ℂ → ℂ} (hK : MeromorphicAt K 0)
    (hKv : ∀ᶠ ε in 𝓝[{z : ℂ | z.re < 0}] (0 : ℂ), K ε = 2 * Real.pi ^ 2 * P * ∫ z in Ioo x 1,
      ((x / z ^ 2 : ℝ) : ℂ) * (HardKernelReal.yInt (2 * qm * (x * P)) z ε (loopNorm ε * c0 ε z)
        (loopNorm ε * c1 ε z) (loopNorm ε * c2 ε z) * ∫ p : LF.Momentum, dens ⟨x / z * P, p.1, p.2⟩)) :
    termEvalDBare radialDimReg t =ᶠ[𝓝[≠] 0] fun ε =>
      ctCoeff t ε * FR.couplingFactor t.kin.μ ε (Γ.g.gPower - 2 * ctOrderSum (Γ := Γ)) * K ε := by
  have hl : DR.limCont (fun (η : ℝ) (ε : ℂ) => ∫ z, hardValueOne radialDimReg t j (Pi.single j 1) z η ε
      ∂pinMeasure (fun i : {i // i ≠ j} => pinPlus t i.1)) =ᶠ[𝓝[≠] 0] K := by
    refine DR.limCont_eventuallyEq hK ?_
    filter_upwards [Hh, hKv, self_mem_nhdsWithin] with ε h1 h2 hre
    obtain ⟨h3, h4, h5⟩ := h1
    have h6 := H.tendsto_integral_hardValueOne hP hqm hx1 hre h3 HD h4
    rw [region_limit_eq_kernel hP hqm hx hre (h0 := fun ξ u => loopNorm ε * h0 ε ξ u)
      (c0 := fun z => loopNorm ε * c0 ε z) (c1 := fun z => loopNorm ε * c1 ε z)
      (c2 := fun z => loopNorm ε * c2 ε z) (fun z hz u hu => by rw [h5 z hz u hu]; ring)
      (fun ξ => ∫ p : LF.Momentum, dens ⟨ξ * P, p.1, p.2⟩)] at h6
    rw [h2]
    exact h6
  filter_upwards [hl] with ε hε
  unfold termEvalDBare
  rw [H.pct, H.ons, H.shape]
  simp only [Option.isSome_none, Bool.or_self, Bool.false_eq_true, ite_false]
  exact congrArg _ hε

end RealForm

end DISFact.RegionReal
