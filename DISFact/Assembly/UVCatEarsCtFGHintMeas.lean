import DISFact.Assembly.PartnerIdentityIntegrable
import DISFact.Assembly.UVCatEarsCtFGDCT
import DISFact.Assembly.UVCatEarsHaarNull
import DISFact.Assembly.UVCatEarsCtFGHintMaj

/-!
# [R.15a.3.E.h2w73] Measurability of the target amplitude along continuous leg maps

Step (ii)(d) of the `hint` input of [R.15a.3.E.h2w44] (B67): along a continuous map `g` into leg
configurations, `z ↦ T.amp legs (g z)` is a.e. strongly measurable once the boundary of the
interior region (`kⱼ⁺ = 0`, `|kⱼ⁺| = P⁺`, total left plus `= P⁺`) is null. Off momentum
conservation and off the support the amplitude vanishes ([H3] `conservation`, `support`,
`leg_support`); on the interior conserving set it is continuous ([H3] `holder`, via
[R.15a.3.p2j.h107]).
-/

open MeasureTheory Filter Topology

namespace DISFact.CtGraphs

variable {nf : ℕ}

/-- **[R.15a.3.E.h2w73] Measurability of the target amplitude** along a map `g` with continuous
components, if a.e. no leg has `kⱼ⁺ = 0` or `|kⱼ⁺| = P⁺` and the total left plus momentum is
not `P⁺`. -/
theorem aestronglyMeasurable_amp_comp {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] (μ : Measure E) {T : TargetSubgraph nf} (hT : T.CollinearScaling)
    (legs : List (FieldKind nf × Bool))
    (spins : (j : Fin legs.length) → (legs.get j).1.spinIdx)
    (colors : (j : Fin legs.length) → (legs.get j).1.colorIdx)
    (g : E → Fin legs.length → LC)
    (hp : ∀ j, Continuous fun z => (g z j).plus) (hm : ∀ j, Continuous fun z => (g z j).minus)
    (hv : ∀ j, Continuous fun z => (g z j).perp)
    (hnull : ∀ᵐ z ∂μ, (∀ j, (g z j).plus ≠ 0 ∧ |(g z j).plus| ≠ T.Pplus) ∧
      ∑ j with (legs.get j).2 = true, (g z j).plus ≠ T.Pplus) :
    AEStronglyMeasurable (fun z => T.amp legs (g z) spins colors) μ := by
  have hP : 0 < T.Pplus := T.Pplus_pos
  set F : E → ℂ := fun z => T.amp legs (g z) spins colors with hF
  set tot : E → ℝ := fun z => ∑ j with (legs.get j).2 = true, (g z j).plus with htot
  have htc : Continuous tot := continuous_finsetSum _ fun j _ => hp j
  set V : Set E := {z | (∀ j, 0 < |(g z j).plus| ∧ |(g z j).plus| < T.Pplus) ∧ 0 < tot z ∧
    tot z < T.Pplus ∧
    (∑ j with (legs.get j).2 = true, (g z j).plus) =
        ∑ j with (legs.get j).2 = false, (g z j).plus ∧
      (∑ j with (legs.get j).2 = true, (g z j).minus) =
        ∑ j with (legs.get j).2 = false, (g z j).minus ∧
      (∑ j with (legs.get j).2 = true, (g z j).perp) =
        ∑ j with (legs.get j).2 = false, (g z j).perp} with hVdef
  have hsp : ∀ b, Continuous fun z => ∑ j with (legs.get j).2 = b, (g z j).plus :=
    fun b => continuous_finsetSum _ fun j _ => hp j
  have hsm : ∀ b, Continuous fun z => ∑ j with (legs.get j).2 = b, (g z j).minus :=
    fun b => continuous_finsetSum _ fun j _ => hm j
  have hsv : ∀ b, Continuous fun z => ∑ j with (legs.get j).2 = b, (g z j).perp :=
    fun b => continuous_finsetSum _ fun j _ => hv j
  have hV : MeasurableSet V := by
    simp only [hVdef, Set.ofPred_and, Set.ofPred_forall]
    refine (MeasurableSet.iInter fun j =>
      (measurableSet_lt measurable_const (hp j).measurable.abs).inter
        (measurableSet_lt (hp j).measurable.abs measurable_const)).inter
      ((measurableSet_lt measurable_const htc.measurable).inter
        ((measurableSet_lt htc.measurable measurable_const).inter
          ((isClosed_eq (hsp true) (hsp false)).measurableSet.inter
            ((isClosed_eq (hsm true) (hsm false)).measurableSet.inter
              (isClosed_eq (hsv true) (hsv false)).measurableSet))))
  -- zero off `V`, a.e.
  have hae : V.indicator F =ᵐ[μ] F := by
    filter_upwards [hnull] with z ⟨hz1, hz2⟩
    by_cases hzV : z ∈ V
    · exact Set.indicator_of_mem hzV _
    · rw [Set.indicator_of_notMem hzV]
      by_contra hne
      have hne' : T.amp legs (g z) spins colors ≠ 0 := fun h => hne (by rw [hF]; exact h.symm)
      obtain ⟨hs1, hs2⟩ := hT.support _ _ _ _ hne'
      have hls := hT.leg_support _ _ _ _ hne'
      obtain ⟨c1, c2, c3⟩ := hT.conservation _ _ _ _ hne'
      refine hzV ⟨fun j => ⟨abs_pos.2 (hz1 j).1, lt_of_le_of_ne (hls j) (hz1 j).2⟩,
        (div_pos_iff_of_pos_right hP).1 hs1, lt_of_le_of_ne ?_ hz2, c1, c2, c3⟩
      exact (div_le_one hP).1 hs2
  -- continuous on `V`
  have hcon : ContinuousOn F V := by
    rw [continuousOn_iff_continuous_restrict, continuous_iff_continuousAt]
    intro x0
    have hx0 := x0.2
    obtain ⟨hx1, hx2, hx3, -⟩ := hx0
    set c : Fin legs.length → ℝ := fun j =>
      min (|(g x0 j).plus| / T.Pplus) (1 - |(g x0 j).plus| / T.Pplus) with hc
    have hcpos : ∀ j, 0 < c j := fun j => lt_min (div_pos (hx1 j).1 hP)
      (by rw [sub_pos, div_lt_one hP]; exact (hx1 j).2)
    set ct := min (tot x0 / T.Pplus) (1 - tot x0 / T.Pplus) with hct
    have hctpos : 0 < ct := lt_min (div_pos hx2 hP) (by rw [sub_pos, div_lt_one hP]; exact hx3)
    set S : Finset ℝ := insert ct (Finset.univ.image c) with hS
    have hSne : S.Nonempty := Finset.insert_nonempty _ _
    set δ0 := S.min' hSne with hδ0
    have hδ0pos : 0 < δ0 := by
      have hmem : δ0 ∈ S := S.min'_mem hSne
      rcases Finset.mem_insert.1 hmem with h | h
      · rw [h]; exact hctpos
      · obtain ⟨j, -, hj⟩ := Finset.mem_image.1 h
        rw [← hj]; exact hcpos j
    have hδc : ∀ j, δ0 ≤ c j := fun j => S.min'_le _ (by simp [hS])
    have hδt : δ0 ≤ ct := S.min'_le _ (by simp [hS])
    set δ := δ0 / 2 with hδ
    have hδpos : 0 < δ := by positivity
    have hpc : ∀ j, Continuous fun x : V => |(g x j).plus| / T.Pplus := fun j =>
      ((hp j).comp continuous_subtype_val).abs.div_const _
    have htc' : Continuous fun x : V => tot x / T.Pplus :=
      (htc.comp continuous_subtype_val).div_const _
    have e1 : ∀ᶠ x : V in 𝓝 x0, ∀ j, δ < |(g (x : E) j).plus| / T.Pplus ∧
        |(g (x : E) j).plus| / T.Pplus < 1 - δ := by
      refine Filter.eventually_all.2 fun j => ?_
      refine (continuousAt_const.eventually_lt (hpc j).continuousAt ?_).and
        ((hpc j).continuousAt.eventually_lt continuousAt_const ?_)
      · have := hδc j; have := min_le_left (|(g x0 j).plus| / T.Pplus) (1 - |(g x0 j).plus| / T.Pplus)
        simp only [hc] at *; linarith
      · have := hδc j; have := min_le_right (|(g x0 j).plus| / T.Pplus) (1 - |(g x0 j).plus| / T.Pplus)
        simp only [hc] at *; linarith
    have e2 : ∀ᶠ x : V in 𝓝 x0, δ < tot (x : E) / T.Pplus ∧ tot (x : E) / T.Pplus < 1 - δ := by
      refine (continuousAt_const.eventually_lt htc'.continuousAt ?_).and
        (htc'.continuousAt.eventually_lt continuousAt_const ?_)
      · have := min_le_left (tot x0 / T.Pplus) (1 - tot x0 / T.Pplus); simp only [hct] at *; linarith
      · have := min_le_right (tot x0 / T.Pplus) (1 - tot x0 / T.Pplus); simp only [hct] at *; linarith
    have hcd : Continuous fun x : V => T.collinearDist (g x) (g x0) := by
      unfold TargetSubgraph.collinearDist
      have h1 := fun j => (hp j).comp (continuous_subtype_val (p := (· ∈ V)))
      have h2 := fun j => (hm j).comp (continuous_subtype_val (p := (· ∈ V)))
      have h3 := fun j => (hv j).comp (continuous_subtype_val (p := (· ∈ V)))
      refine continuous_finsetSum _ fun j _ => ?_
      exact ((((h1 j).sub continuous_const).abs.div_const _).add
        ((((h2 j).sub continuous_const).abs.mul continuous_const).div_const _)).add
        (((h3 j).sub continuous_const).norm.div_const _)
    have hlim : Tendsto (fun x : V => T.collinearDist (g x) (g x0)) (𝓝 x0) (𝓝 0) := by
      have := hcd.tendsto x0
      simpa [TargetSubgraph.collinearDist] using this
    refine continuousAt_amp_of_holder hT legs spins colors (fun x : V => g x) x0 hlim hδpos ?_
    filter_upwards [e1, e2] with x hx1' hx2'
    obtain ⟨-, -, -, c1, c2, c3⟩ := x.2
    refine ⟨hx2'.1.le, hx2'.2.le, fun j => ⟨?_, ?_⟩, c1, c2, c3⟩
    · have := (hx1' j).1; rw [lt_div_iff₀ hP] at this; exact this.le
    · have := (hx1' j).2; rw [div_lt_iff₀ hP] at this; exact this.le
  exact ((aestronglyMeasurable_indicator_iff hV).2 (hcon.aestronglyMeasurable hV)).congr hae

/-- **[R.15a.3.E.h2w74] The four target legs of two loops** `z = (z₁, z₂)` with external shifts
`y`, `y'`: `z₁, z₁ + y, z₂, z₂ + y'` in `(k⁺, k⁻, k_T)` coordinates. -/
def twoLoopLeg (y y' : (ℝ × (ℝ × EuclideanSpace ℝ (Fin 2)))) (i : Fin 4) (z : (ℝ × (ℝ × EuclideanSpace ℝ (Fin 2))) × (ℝ × (ℝ × EuclideanSpace ℝ (Fin 2)))) : (ℝ × (ℝ × EuclideanSpace ℝ (Fin 2))) :=
  ![z.1, z.1 + y, z.2, z.2 + y'] i

/-- **[R.15a.3.E.h2w74]** The one-loop majorant is nonnegative. -/
theorem loopMaj_nonneg (mu P e : ℝ) (y x : (ℝ × (ℝ × EuclideanSpace ℝ (Fin 2)))) : 0 ≤ loopMaj mu P e y x := by
  have hp0 : ∀ a b, 0 ≤ loopPlus P a e b := fun a b =>
    Set.indicator_nonneg (fun _ _ => by positivity) _
  have hw0 : ∀ w z, 0 ≤ loopW mu w z := fun w z => by unfold loopW; positivity
  exact add_nonneg (mul_nonneg (hp0 _ _) (hw0 _ _)) (mul_nonneg (hp0 _ _) (hw0 _ _))

/-- **[R.15a.3.E.h2w74]** The plus component of one loop's momentum avoids any value a.e. -/
theorem ae_fst_fst_ne (b : ℝ) : ∀ᵐ z : (ℝ × (ℝ × EuclideanSpace ℝ (Fin 2))) × (ℝ × (ℝ × EuclideanSpace ℝ (Fin 2))), z.1.1 ≠ b := by
  have : (volume : Measure (ℝ × EuclideanSpace ℝ (Fin 2))).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure _ _
  have : (volume : Measure (ℝ × (ℝ × EuclideanSpace ℝ (Fin 2)))).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  have : (volume : Measure ((ℝ × (ℝ × EuclideanSpace ℝ (Fin 2))) × (ℝ × (ℝ × EuclideanSpace ℝ (Fin 2))))).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  exact ae_linearMap_ne volume ((LinearMap.fst ℝ ℝ _).comp (LinearMap.fst ℝ (ℝ × (ℝ × EuclideanSpace ℝ (Fin 2))) (ℝ × (ℝ × EuclideanSpace ℝ (Fin 2)))))
    (x₀ := ((1, 0), 0)) (by simp) b

/-- **[R.15a.3.E.h2w74]** The same for the second loop. -/
theorem ae_snd_fst_ne (b : ℝ) : ∀ᵐ z : (ℝ × (ℝ × EuclideanSpace ℝ (Fin 2))) × (ℝ × (ℝ × EuclideanSpace ℝ (Fin 2))), z.2.1 ≠ b := by
  have : (volume : Measure (ℝ × EuclideanSpace ℝ (Fin 2))).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure _ _
  have : (volume : Measure (ℝ × (ℝ × EuclideanSpace ℝ (Fin 2)))).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  have : (volume : Measure ((ℝ × (ℝ × EuclideanSpace ℝ (Fin 2))) × (ℝ × (ℝ × EuclideanSpace ℝ (Fin 2))))).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  exact ae_linearMap_ne volume ((LinearMap.fst ℝ ℝ _).comp (LinearMap.snd ℝ (ℝ × (ℝ × EuclideanSpace ℝ (Fin 2))) (ℝ × (ℝ × EuclideanSpace ℝ (Fin 2)))))
    (x₀ := (0, (1, 0))) (by simp) b

/-- **[R.15a.3.E.h2w74]** Each of the four legs has plus component `≠ b` a.e. -/
theorem ae_twoLoopLeg_ne (y y' : (ℝ × (ℝ × EuclideanSpace ℝ (Fin 2)))) (i : Fin 4) (b : ℝ) :
    ∀ᵐ z : (ℝ × (ℝ × EuclideanSpace ℝ (Fin 2))) × (ℝ × (ℝ × EuclideanSpace ℝ (Fin 2))), (twoLoopLeg y y' i z).1 ≠ b := by
  fin_cases i
  · filter_upwards [ae_fst_fst_ne b] with z hz; simpa [twoLoopLeg] using hz
  · filter_upwards [ae_fst_fst_ne (b - y.1)] with z hz
    simp only [twoLoopLeg]; simp; intro h; apply hz; linarith
  · filter_upwards [ae_snd_fst_ne b] with z hz; simpa [twoLoopLeg] using hz
  · filter_upwards [ae_snd_fst_ne (b - y'.1)] with z hz
    simp only [twoLoopLeg]; simp; intro h; apply hz; linarith

/-- **[R.15a.3.E.h2w74]** `w / |a/P|^{1−η} = P^{1−η} |a|^{η−1} w` for `a ≠ 0`, `P > 0`. -/
theorem div_abs_div_rpow {a P η w : ℝ} (ha : a ≠ 0) (hP : 0 < P) :
    w / |a / P| ^ (1 - η) = P ^ (1 - η) * (|a| ^ (η - 1) * w) := by
  have h1 : 0 < |a| ^ (1 - η) := Real.rpow_pos_of_pos (abs_pos.2 ha) _
  have h2 : 0 < P ^ (1 - η) := Real.rpow_pos_of_pos hP _
  rw [abs_div, abs_of_pos hP, Real.div_rpow (abs_nonneg a) hP.le, show η - 1 = -(1 - η) by ring,
    Real.rpow_neg (abs_nonneg a)]
  field_simp

/-- **[R.15a.3.E.h2w74] Integrability of a two-loop four-leg target amplitude** ([H3] `decay` at
`N = 3/2`, uniformly up to total left plus momentum `P⁺`, `leg_support`, [R.15a.3.E.h2w72], [R.15a.3.E.h2w73]): if the legs are, up to a
relabelling `π` and signs, `z₁, z₁ + y, z₂, z₂ + y'` with `y⁺, y'⁺ ≠ 0`, and the total left plus
momentum is a.e. not `P⁺`, then `z ↦ T.amp legs (g z)` is integrable on `(ℝ×(ℝ×ℝ²))²`. -/
theorem integrable_amp_twoLoop {T : TargetSubgraph nf} (hT : T.CollinearScaling)
    (legs : List (FieldKind nf × Bool))
    (spins : (j : Fin legs.length) → (legs.get j).1.spinIdx)
    (colors : (j : Fin legs.length) → (legs.get j).1.colorIdx)
    (g : (ℝ × (ℝ × EuclideanSpace ℝ (Fin 2))) × (ℝ × (ℝ × EuclideanSpace ℝ (Fin 2))) → Fin legs.length → LC)
    (hp : ∀ j, Continuous fun z => (g z j).plus) (hm : ∀ j, Continuous fun z => (g z j).minus)
    (hv : ∀ j, Continuous fun z => (g z j).perp)
    (y y' : (ℝ × (ℝ × EuclideanSpace ℝ (Fin 2)))) (hy : y.1 ≠ 0) (hy' : y'.1 ≠ 0) (π : Fin legs.length ≃ Fin 4)
    (hgp : ∀ z j, |(g z j).plus| = |(twoLoopLeg y y' (π j) z).1|)
    (hgw : ∀ z j, legW T.m ((g z j).plus, ((g z j).minus, (g z j).perp)) =
      legW T.m (twoLoopLeg y y' (π j) z))
    (htot : ∀ᵐ z : (ℝ × (ℝ × EuclideanSpace ℝ (Fin 2))) × (ℝ × (ℝ × EuclideanSpace ℝ (Fin 2))), ∑ j with (legs.get j).2 = true, (g z j).plus ≠ T.Pplus) :
    Integrable (fun z => T.amp legs (g z) spins colors) := by
  have hP : 0 < T.Pplus := T.Pplus_pos
  have hmu : 0 < T.m := T.m_pos
  obtain ⟨η, N₀, hη0, hη1, hN₀, hdec⟩ := hT.decayMargin.uniform
  obtain ⟨C, -, hC⟩ := hdec legs spins colors (3 / 2) hN₀.le
  have hleg : ∀ᵐ z : (ℝ × (ℝ × EuclideanSpace ℝ (Fin 2))) × (ℝ × (ℝ × EuclideanSpace ℝ (Fin 2))), ∀ j, (g z j).plus ≠ 0 ∧ |(g z j).plus| ≠ T.Pplus := by
    have h4 : ∀ᵐ z : (ℝ × (ℝ × EuclideanSpace ℝ (Fin 2))) × (ℝ × (ℝ × EuclideanSpace ℝ (Fin 2))), ∀ i : Fin 4, (twoLoopLeg y y' i z).1 ≠ 0 ∧
        (twoLoopLeg y y' i z).1 ≠ T.Pplus ∧ (twoLoopLeg y y' i z).1 ≠ -T.Pplus :=
      ae_all_iff.2 fun i => (ae_twoLoopLeg_ne y y' i 0).and
        ((ae_twoLoopLeg_ne y y' i _).and (ae_twoLoopLeg_ne y y' i _))
    filter_upwards [h4] with z hz j
    obtain ⟨h0, h1, h2⟩ := hz (π j)
    refine ⟨fun h => h0 (abs_eq_zero.1 ?_), fun h => ?_⟩
    · rw [← hgp z j, h, abs_zero]
    · rw [hgp z j] at h
      rcases (abs_eq hP.le).1 h with h | h
      · exact h1 h
      · exact h2 h
  have hM := (integrable_loopMaj_two (P := T.Pplus) (e := η - 1) hmu y y' hy hy' (by linarith)
    (by linarith)).const_mul (|C| * (T.Pplus ^ (1 - η)) ^ 4)
  refine hM.mono' (aestronglyMeasurable_amp_comp volume hT legs spins colors g hp hm hv
    (hleg.and htot)) ?_
  filter_upwards [hleg] with z hz
  have hMz : 0 ≤ |C| * (T.Pplus ^ (1 - η)) ^ 4 *
      (loopMaj T.m T.Pplus (η - 1) y z.1 * loopMaj T.m T.Pplus (η - 1) y' z.2) :=
    mul_nonneg (by positivity) (mul_nonneg (loopMaj_nonneg _ _ _ _ _) (loopMaj_nonneg _ _ _ _ _))
  by_cases h0 : T.amp legs (g z) spins colors = 0
  · rw [h0, norm_zero]; exact hMz
  have hls := hT.leg_support _ _ _ _ h0
  have hA : 0 < ∏ j, |(g z j).plus / T.Pplus| ^ (1 - η) :=
    Finset.prod_pos fun j _ => Real.rpow_pos_of_pos (abs_pos.2 (div_ne_zero (hz j).1 hP.ne')) _
  have hD : T.decayWeight (3 / 2) (g z) = ∏ j, legW T.m ((g z j).plus, ((g z j).minus, (g z j).perp)) := by
    unfold TargetSubgraph.decayWeight
    exact Finset.prod_congr rfl fun j _ => legW_lc T.m (g z j)
  set G : Fin 4 → ℝ := fun i =>
    T.Pplus ^ (1 - η) * (|(twoLoopLeg y y' i z).1| ^ (η - 1) * legW T.m (twoLoopLeg y y' i z))
    with hG
  have hQ : (∏ j, legW T.m ((g z j).plus, ((g z j).minus, (g z j).perp))) /
      ∏ j, |(g z j).plus / T.Pplus| ^ (1 - η) = ∏ i, G i := by
    rw [← Finset.prod_div_distrib, ← Equiv.prod_comp π G]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [div_abs_div_rpow (hz j).1 hP, hgp z j, hgw z j]
  have hb := hC (g z)
  rw [hD] at hb
  have h1 : ‖T.amp legs (g z) spins colors‖ ≤ C * ∏ i, G i := by
    rw [← hQ, mul_div_assoc', le_div_iff₀ hA]; linarith
  have hGnn : 0 ≤ ∏ i, G i := Finset.prod_nonneg fun i _ => by
    simp only [hG]; have := legW_nonneg T.m (twoLoopLeg y y' i z); positivity
  have hW : ∀ i, |(twoLoopLeg y y' i z).1| ≤ T.Pplus := fun i => by
    rw [← π.apply_symm_apply i, ← hgp z]; exact hls _
  have hL1 := le_loopMaj (P := T.Pplus) (e := η - 1) hmu y z.1 (by simpa [twoLoopLeg] using hW 0)
    (by simpa [twoLoopLeg] using hW 1)
  have hL2 := le_loopMaj (P := T.Pplus) (e := η - 1) hmu y' z.2 (by simpa [twoLoopLeg] using hW 2)
    (by simpa [twoLoopLeg] using hW 3)
  have hprod : ∏ i, G i = (T.Pplus ^ (1 - η)) ^ 4 *
      ((|z.1.1| ^ (η - 1) * |z.1.1 + y.1| ^ (η - 1) * (legW T.m z.1 * legW T.m (z.1 + y))) *
       (|z.2.1| ^ (η - 1) * |z.2.1 + y'.1| ^ (η - 1) * (legW T.m z.2 * legW T.m (z.2 + y')))) := by
    rw [Fin.prod_univ_four]; simp only [hG, twoLoopLeg]; simp; ring
  have hE1 : 0 ≤ |z.1.1| ^ (η - 1) * |z.1.1 + y.1| ^ (η - 1) * (legW T.m z.1 * legW T.m (z.1 + y)) := by
    have := legW_nonneg T.m z.1; have := legW_nonneg T.m (z.1 + y); positivity
  calc ‖T.amp legs (g z) spins colors‖ ≤ C * ∏ i, G i := h1
    _ ≤ |C| * ∏ i, G i := mul_le_mul_of_nonneg_right (le_abs_self C) hGnn
    _ ≤ |C| * (T.Pplus ^ (1 - η)) ^ 4 *
        (loopMaj T.m T.Pplus (η - 1) y z.1 * loopMaj T.m T.Pplus (η - 1) y' z.2) := by
      rw [hprod, ← mul_assoc]
      refine mul_le_mul_of_nonneg_left (mul_le_mul hL1 hL2 ?_ (loopMaj_nonneg _ _ _ _ _))
        (by positivity)
      have := legW_nonneg T.m z.2; have := legW_nonneg T.m (z.2 + y'); positivity

/-- **[R.15a.3.E.h2w75] Two loops' light-front variables and free minus components as
`(ℝ×(ℝ×ℝ²))²`**: `(ℓ, m) ↦ ((ℓ₀⁺, m₀, ℓ₀_T), (ℓ₁⁺, m₁, ℓ₁_T))` is measure preserving
(Lebesgue on both sides). -/
theorem measurePreserving_twoLoopLX :
    MeasurePreserving (fun p : (Fin 2 → LF.Momentum) × (Fin 2 → ℝ) =>
      (((p.1 0).1, (p.2 0, (p.1 0).2)), ((p.1 1).1, (p.2 1, (p.1 1).2))))
      (volume.prod volume) (volume.prod volume) := by
  have hr : MeasurePreserving (fun a : LF.Momentum × ℝ => (a.1.1, (a.2, a.1.2)))
      (volume.prod volume) (volume.prod (volume.prod volume)) := by
    have h := (MeasurePreserving.id (volume : Measure ℝ)).prod
      (Measure.measurePreserving_swap (μ := (volume : Measure (EuclideanSpace ℝ (Fin 2))))
        (ν := (volume : Measure ℝ)))
    exact h.comp (measurePreserving_prodAssoc volume volume volume)
  have h1 := (measurePreserving_arrowProdEquivProdArrow LF.Momentum ℝ (Fin 2)
    (fun _ => volume) (fun _ => volume)).symm
  have h2 := measurePreserving_pi (fun _ : Fin 2 => (volume : Measure (LF.Momentum × ℝ)))
    (fun _ : Fin 2 => (volume : Measure (ℝ × (ℝ × EuclideanSpace ℝ (Fin 2))))) (f := fun _ a => (a.1.1, (a.2, a.1.2))) fun _ => hr
  have h3 := measurePreserving_finTwoArrow (volume : Measure (ℝ × (ℝ × EuclideanSpace ℝ (Fin 2))))
  exact h3.comp (h2.comp h1)

end DISFact.CtGraphs
