import DISFact.Assembly.UVCatEarsTreeSum
import DISFact.Assembly.UVCatEarsN1Tree
import DISFact.Assembly.UVCatEarsCutRelabel

/-!
# [H.B1.h40]–[H.B1.h56] The order-zero cat's ears vanish as `Q → ∞` (B130, step 2)

Each photon joins two target legs `k`, `k + y` of one quark line, `y = ±q`, with `|y⁺| = x_N P⁺` bounded
below and `|y⁻| → ∞`. One of the two legs has `|k⁺| ≥ |y⁺|/2`; H3 `decay` confines its `k⁻`, and that of the other leg `k_T`
([H.B1.h43]). The other leg then has large `k⁻`, so its weight tends to `0` off `k⁺ = 0`, and its small-`k⁺`
growth is integrable after a shift of `k⁺` that keeps the singular point fixed: dominated convergence
([H.B1.h45]). The projector weights stay bounded ([H.B1.h52]). Only [H3] is used.
-/

namespace DISFact.CtGraphs

open DISFact.GE Filter Topology MeasureTheory

/-- **[H.B1.h41]** The coordinates `(k⁺, (k⁻, k_T))` of one loop. -/
abbrev LX : Type := ℝ × (ℝ × EuclideanSpace ℝ (Fin 2))

/-- **[H.B1.h41]** Lebesgue measure on the coordinates of one loop is translation invariant. -/
theorem isAddHaar_LX : (volume : Measure LX).IsAddHaarMeasure := by
  have : (volume : Measure (ℝ × EuclideanSpace ℝ (Fin 2))).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure _ _
  exact Measure.prod.instIsAddHaarMeasure _ _

/-- **[H.B1.h41]** The coordinates of a light-cone vector. -/
def lcX (k : LC) : LX := (k.plus, (k.minus, k.perp))

/-- **[H.B1.h42]** Small-`k⁺` growth `|s|^e` on the support `|s| ≤ P`. -/
noncomputable def smallPlus (P e : ℝ) : ℝ → ℝ := Set.indicator (Set.Icc (-P) P) fun s => |s| ^ e

/-- **[H.B1.h42]** Bound of one target leg by H3 `decay` at `N = 3/2` and `leg_support`. -/
noncomputable def legB (mu P e : ℝ) (x : LX) : ℝ := smallPlus P e x.1 * legW mu x

/-- **[H.B1.h42a]** Weight of `k⁻` for a leg with `|k⁺| ≥ δ`. -/
noncomputable def chainM (mu δ m : ℝ) : ℝ := (1 + ‖((mu ^ 2)⁻¹ * δ) * m‖) ^ (-(3 / 2 : ℝ))

/-- **[H.B1.h42a]** `chainM` is nonnegative. -/
theorem chainM_nonneg (mu δ m : ℝ) : 0 ≤ chainM mu δ m := by
  unfold chainM; positivity

/-- **[H.B1.h42]** Weight of `(k⁻, k_T)` for a pair of legs: `k⁻` from the leg with `|k⁺| ≥ δ`, `k_T` from the other leg. -/
noncomputable def chainU (mu δ : ℝ) (w : ℝ × EuclideanSpace ℝ (Fin 2)) : ℝ :=
  chainM mu δ w.1 * (1 + (2 * mu ^ 2)⁻¹ * ‖w.2‖ ^ 2) ^ (-(3 / 2 : ℝ))

/-- **[H.B1.h42]** One-chain majorant in the shifted variable `z = (k⁺ + y⁺, k⁻, k_T + y_T)`: the leg with small
`k⁺` keeps its decay factor. -/
noncomputable def chainF (mu P e δ : ℝ) (y z : LX) : ℝ :=
  smallPlus P e z.1 * chainM mu δ z.2.1 * legW mu (z + (0, (y.2.1, 0)))

/-- **[H.B1.h42]** `smallPlus` is nonnegative. -/
theorem smallPlus_nonneg (P e s : ℝ) : 0 ≤ smallPlus P e s :=
  Set.indicator_nonneg (fun _ _ => by positivity) _

/-- **[H.B1.h42]** `chainU` is nonnegative. -/
theorem chainU_nonneg (mu δ : ℝ) (w : ℝ × EuclideanSpace ℝ (Fin 2)) : 0 ≤ chainU mu δ w := by
  unfold chainU chainM; positivity

/-- **[H.B1.h42]** `legB` is nonnegative. -/
theorem legB_nonneg (mu P e : ℝ) (x : LX) : 0 ≤ legB mu P e x :=
  mul_nonneg (smallPlus_nonneg _ _ _) (legW_nonneg _ _)

/-- **[H.B1.h42]** `smallPlus` is measurable. -/
theorem measurable_smallPlus (P e : ℝ) : Measurable (smallPlus P e) :=
  (by fun_prop : Measurable fun s : ℝ => |s| ^ e).indicator measurableSet_Icc

/-- **[H.B1.h42]** `legW` is measurable. -/
theorem measurable_legW (mu : ℝ) : Measurable (legW mu) := by
  unfold legW; fun_prop

/-- **[H.B1.h42]** The fixed majorant `smallPlus · chainU` is integrable for `−1 < e`, `δ > 0`. -/
theorem integrable_smallPlus_chainU {mu P e δ : ℝ} (hmu : 0 < mu) (hP : 0 < P) (he : -1 < e) (hδ : 0 < δ) :
    Integrable fun z : LX => smallPlus P e z.1 * chainU mu δ z.2 := by
  have h1 : Integrable (smallPlus P e) := by
    unfold smallPlus
    rw [integrable_indicator_iff measurableSet_Icc, integrableOn_Icc_iff_integrableOn_Ioc,
      ← intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)]
    exact intervalIntegrable_abs_rpow he _ _
  have hc : (mu ^ 2)⁻¹ * δ ≠ 0 := by positivity
  have h2 : Integrable fun m : ℝ => (1 + ‖((mu ^ 2)⁻¹ * δ) * m‖) ^ (-(3 / 2 : ℝ)) :=
    (integrable_one_add_norm (E := ℝ) (μ := volume) (r := 3 / 2) (by simp; norm_num)).comp_mul_left' hc
  exact h1.mul_prod (h2.mul_prod (integrable_transW hmu))

/-- **[H.B1.h43]** A leg with `|k⁺| ≥ δ` is bounded by `δ^e` times the fixed weight in `k⁻`. -/
theorem legB_le {mu P e δ : ℝ} (hmu : 0 < mu) (he : e ≤ 0) (hδ : 0 < δ) {x : LX} (hx : δ ≤ |x.1|) :
    legB mu P e x ≤ δ ^ e * chainM mu δ x.2.1 := by
  have h1 : smallPlus P e x.1 ≤ δ ^ e := by
    unfold smallPlus
    by_cases h : x.1 ∈ Set.Icc (-P) P
    · rw [Set.indicator_of_mem h]; exact Real.rpow_le_rpow_of_nonpos hδ hx he
    · rw [Set.indicator_of_notMem h]; positivity
  have h2 : legW mu x ≤ chainM mu δ x.2.1 := by
    refine (weight_le hmu x.1 x.2.1 x.2.2).1.trans ?_
    refine Real.rpow_le_rpow_of_nonpos (by positivity) ?_ (by norm_num)
    have : ‖(mu ^ 2)⁻¹ * δ * x.2.1‖ ≤ ‖(mu ^ 2)⁻¹ * x.1 * x.2.1‖ := by
      simp only [norm_mul, Real.norm_eq_abs, abs_of_pos hδ]
      gcongr
    linarith
  exact mul_le_mul h1 h2 (legW_nonneg _ _) (by positivity)

/-- **[H.B1.h44] Pointwise bound of the two legs of one chain** by two shifted majorants, for
`2δ ≤ |y⁺|`. -/
theorem legB_mul_le {mu P e δ : ℝ} (hmu : 0 < mu) (he : e ≤ 0) (hδ : 0 < δ) {y : LX}
    (hy : 2 * δ ≤ |y.1|) (x : LX) :
    legB mu P e x * legB mu P e (x + y) ≤
      δ ^ e * (chainF mu P e δ y (x + (y.1, (0, y.2.2))) + chainF mu P e δ (-y) (x + (0, (y.2.1, 0)))) := by
  have hF : ∀ y z, 0 ≤ chainF mu P e δ y z := fun y z =>
    mul_nonneg (mul_nonneg (smallPlus_nonneg _ _ _) (chainM_nonneg _ _ _)) (legW_nonneg _ _)
  have hd : 0 < δ ^ e := Real.rpow_pos_of_pos hδ _
  have e1 : chainF mu P e δ y (x + (y.1, (0, y.2.2))) = chainM mu δ x.2.1 * legB mu P e (x + y) := by
    have h : x + (y.1, (0, y.2.2)) + (0, (y.2.1, 0)) = x + y := by ext <;> simp
    rw [chainF, h, legB]; simp only [Prod.fst_add, Prod.snd_add, add_zero]; ring
  have e2 : chainF mu P e δ (-y) (x + (0, (y.2.1, 0))) = chainM mu δ (x + y).2.1 * legB mu P e x := by
    have h : x + (0, (y.2.1, 0)) + (0, ((-y).2.1, 0)) = x := by ext <;> simp
    rw [chainF, h, legB]; simp only [Prod.fst_add, Prod.snd_add, add_zero]; ring
  rcases le_or_gt δ |x.1| with h | h
  · have := mul_le_mul_of_nonneg_right (legB_le (P := P) hmu he hδ h) (legB_nonneg mu P e (x + y))
    have h0 := mul_nonneg hd.le (hF (-y) (x + (0, (y.2.1, 0))))
    rw [mul_add, e1]; rw [← mul_assoc]; linarith
  · have h' : δ ≤ |(x + y).1| := by
      have := abs_sub_abs_le_abs_sub y.1 (-x.1)
      rw [abs_neg, sub_neg_eq_add, add_comm y.1] at this
      simp only [Prod.fst_add]; linarith
    have := mul_le_mul_of_nonneg_left (legB_le (P := P) hmu he hδ h') (legB_nonneg mu P e x)
    have h0 := mul_nonneg hd.le (hF y (x + (y.1, (0, y.2.2))))
    rw [mul_add, e2]; nlinarith

/-- **[H.B1.h45a]** The one-chain majorant is below the fixed majorant. -/
theorem norm_chainF_le {mu P e δ : ℝ} (hmu : 0 < mu) (y z : LX) :
    ‖chainF mu P e δ y z‖ ≤ smallPlus P e z.1 * chainU mu δ z.2 := by
  have h0 := mul_nonneg (smallPlus_nonneg P e z.1) (chainM_nonneg mu δ z.2.1)
  set w : LX := z + (0, (y.2.1, 0)) with hw
  have h1 := (weight_le hmu w.1 w.2.1 w.2.2).2
  have h2 : w.2.2 = z.2.2 := by simp [hw]
  rw [chainF, Real.norm_of_nonneg (mul_nonneg h0 (legW_nonneg _ _)), chainU, ← mul_assoc, ← h2]
  exact mul_le_mul_of_nonneg_left h1 h0

/-- **[H.B1.h45]** The one-chain majorant is integrable. -/
theorem integrable_chainF {mu P e δ : ℝ} (hmu : 0 < mu) (hP : 0 < P) (he : -1 < e) (hδ : 0 < δ) (y : LX) :
    Integrable (chainF mu P e δ y) := by
  refine (integrable_smallPlus_chainU hmu hP he hδ).mono' ?_ (ae_of_all _ fun z => ?_)
  · refine Measurable.aestronglyMeasurable ?_
    have := (measurable_smallPlus P e).comp (measurable_fst : Measurable (Prod.fst : LX → ℝ))
    have h2 := (measurable_legW mu).comp (measurable_id.add_const ((0, (y.2.1, 0)) : LX))
    have h3 : Measurable fun z : LX => chainM mu δ z.2.1 := by unfold chainM; fun_prop
    exact (this.mul h3).mul h2
  · exact norm_chainF_le hmu _ z

/-- **[H.B1.h45] The one-chain majorant vanishes** as `|y⁻| → ∞` (dominated convergence off `k⁺ = 0`). -/
theorem tendsto_integral_chainF {mu P e δ : ℝ} (hmu : 0 < mu) (hP : 0 < P) (he : -1 < e) (hδ : 0 < δ)
    {y : ℝ → LX} (hy : Tendsto (fun Q => |(y Q).2.1|) atTop atTop) :
    Tendsto (fun Q => ∫ z, chainF mu P e δ (y Q) z) atTop (𝓝 0) := by
  rw [← integral_zero LX ℝ (μ := volume)]
  refine tendsto_integral_filter_of_dominated_convergence _
    (Eventually.of_forall fun Q => (integrable_chainF hmu hP he hδ (y Q)).aestronglyMeasurable)
    (Eventually.of_forall fun Q => ae_of_all _ fun z => ?_) (integrable_smallPlus_chainU hmu hP he hδ) ?_
  · exact norm_chainF_le hmu _ z
  · have hne : ∀ᵐ z : LX, z.1 ≠ 0 := by
      have := isAddHaar_LX
      exact ae_linearMap_ne volume (LinearMap.fst ℝ ℝ (ℝ × EuclideanSpace ℝ (Fin 2)))
        (x₀ := (1, 0)) (by simp) 0
    filter_upwards [hne] with z hz
    have hc : 0 < |(mu ^ 2)⁻¹ * z.1| := abs_pos.2 (mul_ne_zero (by positivity) hz)
    have h1 : Tendsto (fun Q => 1 + ‖(mu ^ 2)⁻¹ * z.1 * (z.2.1 + (y Q).2.1)‖) atTop atTop := by
      refine tendsto_atTop_mono (fun Q => ?_)
        ((hy.atTop_add (tendsto_const_nhds (x := -|z.2.1|))).const_mul_atTop hc)
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      have : |(y Q).2.1| + -|z.2.1| ≤ |z.2.1 + (y Q).2.1| := by
        have := abs_sub_abs_le_abs_sub (y Q).2.1 (-z.2.1)
        rw [abs_neg, sub_neg_eq_add, add_comm (y Q).2.1] at this
        linarith
      have := mul_le_mul_of_nonneg_left this hc.le
      linarith
    have h2 := (tendsto_rpow_neg_atTop (y := 3 / 2) (by norm_num)).comp h1
    have h3 : Tendsto (fun Q => legW mu (z + (0, ((y Q).2.1, 0)))) atTop (𝓝 0) := by
      refine squeeze_zero (fun Q => legW_nonneg _ _) (fun Q => ?_) h2
      refine (weight_le hmu _ _ _).1.trans (le_of_eq ?_)
      simp
    simpa [chainF] using h3.const_mul (smallPlus P e z.1 * chainM mu δ z.2.1)

/-- **[H.B1.h46]** The product of the two leg bounds of one chain is integrable. -/
theorem integrable_chainPair {mu P e δ : ℝ} (hmu : 0 < mu) (hP : 0 < P) (he : -1 < e) (he0 : e ≤ 0)
    (hδ : 0 < δ) {y : LX} (hy : 2 * δ ≤ |y.1|) :
    Integrable fun x : LX => legB mu P e x * legB mu P e (x + y) := by
  have := isAddHaar_LX
  refine ((((integrable_chainF hmu hP he hδ y).comp_add_right (y.1, (0, y.2.2))).add
    ((integrable_chainF hmu hP he hδ (-y)).comp_add_right (0, (y.2.1, 0)))).const_mul (δ ^ e)).mono' ?_
    (ae_of_all _ fun x => ?_)
  · have hm : Measurable (legB mu P e) :=
      ((measurable_smallPlus P e).comp measurable_fst).mul (measurable_legW mu)
    exact (hm.mul (hm.comp (measurable_id.add_const y))).aestronglyMeasurable
  · rw [Real.norm_of_nonneg (mul_nonneg (legB_nonneg _ _ _ _) (legB_nonneg _ _ _ _))]
    exact legB_mul_le hmu he0 hδ hy x

/-- **[H.B1.h46] One chain vanishes**: `∫ legB(k) legB(k + y) → 0` if `|y⁺| ≥ 2δ` and `|y⁻| → ∞`. -/
theorem tendsto_integral_chainPair {mu P e δ : ℝ} (hmu : 0 < mu) (hP : 0 < P) (he : -1 < e) (he0 : e ≤ 0)
    (hδ : 0 < δ) {y : ℝ → LX} (hy : ∀ᶠ Q in atTop, 2 * δ ≤ |(y Q).1|)
    (hm : Tendsto (fun Q => |(y Q).2.1|) atTop atTop) :
    Tendsto (fun Q => ∫ x : LX, legB mu P e x * legB mu P e (x + y Q)) atTop (𝓝 0) := by
  have := isAddHaar_LX
  have h1 := tendsto_integral_chainF (e := e) hmu hP he hδ hm
  have h2 := tendsto_integral_chainF (e := e) (y := fun Q => -y Q) hmu hP he hδ (by simpa using hm)
  have h := (h1.add h2).const_mul (δ ^ e)
  rw [add_zero, mul_zero] at h
  refine squeeze_zero' (Eventually.of_forall fun Q => integral_nonneg fun x =>
    mul_nonneg (legB_nonneg _ _ _ _) (legB_nonneg _ _ _ _)) ?_ h
  filter_upwards [hy] with Q hQ
  have i1 := (integrable_chainF (e := e) hmu hP he hδ (y Q)).comp_add_right ((y Q).1, (0, (y Q).2.2))
  have i2 := (integrable_chainF (e := e) hmu hP he hδ (-y Q)).comp_add_right (0, ((y Q).2.1, 0))
  refine (integral_mono (integrable_chainPair hmu hP he he0 hδ hQ) ((i1.add i2).const_mul _)
    fun x => legB_mul_le hmu he0 hδ hQ x).trans (le_of_eq ?_)
  rw [integral_const_mul]
  congr 1
  refine (integral_add i1 i2).trans ?_
  rw [integral_add_right_eq_self (chainF mu P e δ (y Q)), integral_add_right_eq_self (chainF mu P e δ (-y Q))]

variable {nf : ℕ}

/-- **[H.B1.h47]** The uniform bound of [H3.d11] at the power `3/2` and a fixed exponent `η`. -/
def DecayAt (T : TargetSubgraph nf) (η : ℝ) : Prop :=
  ∀ legs spins colors, ∃ C : ℝ, ∀ ks, (∏ j, |(ks j).plus / T.Pplus| ^ (1 - η)) *
    ‖T.amp legs ks spins colors‖ ≤ C * T.decayWeight (3 / 2) ks

/-- **[H.B1.h47] H3 bound of the target amplitude by leg bounds**, off `kⱼ⁺ = 0`. -/
theorem norm_amp_le_prod {T : TargetSubgraph nf} (hT : T.CollinearScaling) {η : ℝ} (hdec : DecayAt T η)
    (legs : List (FieldKind nf × Bool)) (spins : (j : Fin legs.length) → (legs.get j).1.spinIdx)
    (colors : (j : Fin legs.length) → (legs.get j).1.colorIdx) :
    ∃ C, 0 ≤ C ∧ ∀ ks, (∀ j, (ks j).plus ≠ 0) →
      ‖T.amp legs ks spins colors‖ ≤ C * ∏ j, legB T.m T.Pplus (η - 1) (lcX (ks j)) := by
  have hP := T.Pplus_pos
  obtain ⟨C, hC⟩ := hdec legs spins colors
  refine ⟨|C| * (T.Pplus ^ (1 - η)) ^ legs.length, by positivity, fun ks hk => ?_⟩
  by_cases h0 : T.amp legs ks spins colors = 0
  · rw [h0, norm_zero]
    exact mul_nonneg (by positivity) (Finset.prod_nonneg fun j _ => legB_nonneg _ _ _ _)
  have hls := hT.leg_support _ _ _ _ h0
  have hA : 0 < ∏ j, |(ks j).plus / T.Pplus| ^ (1 - η) :=
    Finset.prod_pos fun j _ => Real.rpow_pos_of_pos (abs_pos.2 (div_ne_zero (hk j) hP.ne')) _
  have hD : T.decayWeight (3 / 2) ks = ∏ j, legW T.m (lcX (ks j)) :=
    Finset.prod_congr rfl fun j _ => legW_lc T.m (ks j)
  have hQ : (∏ j, legW T.m (lcX (ks j))) / ∏ j, |(ks j).plus / T.Pplus| ^ (1 - η) =
      (T.Pplus ^ (1 - η)) ^ legs.length * ∏ j, legB T.m T.Pplus (η - 1) (lcX (ks j)) := by
    rw [← Finset.prod_div_distrib]
    have : ∀ j, legW T.m (lcX (ks j)) / |(ks j).plus / T.Pplus| ^ (1 - η) =
        T.Pplus ^ (1 - η) * legB T.m T.Pplus (η - 1) (lcX (ks j)) := fun j => by
      rw [div_abs_div_rpow (hk j) hP, legB, smallPlus, Set.indicator_of_mem
        (show (lcX (ks j)).1 ∈ Set.Icc (-T.Pplus) T.Pplus from abs_le.1 (hls j))]
      rfl
    simp only [this, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hb := hC ks
  rw [hD] at hb
  have hD0 : 0 ≤ ∏ j, legW T.m (lcX (ks j)) := Finset.prod_nonneg fun j _ => legW_nonneg _ _
  rw [mul_assoc, ← hQ, mul_div_assoc', le_div_iff₀ hA]
  nlinarith [mul_le_mul_of_nonneg_right (le_abs_self C) hD0]

/-- **[H.B1.h48]** The leg bound is even. -/
theorem legB_zsmul (mu P e : ℝ) (s : ℤ) (hs : s = 1 ∨ s = -1) (x : LX) :
    legB mu P e (lcX (lcZsmul s (toLC x))) = legB mu P e x := by
  have h : smallPlus P e (lcX (lcZsmul s (toLC x))).1 = smallPlus P e x.1 := by
    rcases hs with rfl | rfl <;>
      simp [lcX, lcZsmul, toLC, smallPlus, Set.indicator, Set.mem_Icc, ← abs_le, ← abs_le']
  unfold legB
  rw [h]
  exact congrArg _ (legW_zsmul_sign mu s hs x)

/-- **[H.B1.h48]** H3 bound of the ordered target amplitude [GE.E11] of base terms: one constant for all `Q`
and loop momenta. -/
theorem norm_targetFactorOn_le {th : QCDTheory} (ct : CounterTerms th.nf) {T : TargetSubgraph th.nf}
    (hT : T.CollinearScaling) {η : ℝ} (hdec : DecayAt T η)
    {Γ : CutGraph th.nf} (R : MomentumRouting Γ) (i : StructFn) (x μr : ℝ) (σ : Assign Γ)
    (hs : List (Fin Γ.g.nH)) :
    ∃ C, 0 ≤ C ∧ ∀ Q L,
      (∀ h ∈ hs, (lineMomentum R (disKin th ct T i x Q μr).q h L).plus ≠ 0) →
      ‖targetFactorOn (Term.base (disKin th ct T i x Q μr) R) σ L hs‖ ≤
        C * (hs.map fun h => legB T.m T.Pplus (η - 1)
          (lcX (lineMomentum R (disKin th ct T i x Q μr).q h L))).prod := by
  let legs := hs.map fun h => (Γ.g.field h, Γ.side (Γ.g.vtx (Γ.g.pair h)))
  let edge : Fin legs.length → Fin Γ.g.nH := fun j => hs.get (Fin.cast (List.length_map _) j)
  have species : ∀ j, (legs.get j).1 = Γ.g.field (edge j) := fun j => by
    simp [legs, edge, List.get_eq_getElem]
  let sp := fun j => cast (congrArg FieldKind.spinIdx (species j).symm) (σ (edge j)).1
  let co := fun j => cast (congrArg FieldKind.colorIdx (species j).symm) (toColorIdx _ (σ (edge j)).2)
  obtain ⟨C, hC0, hC⟩ := norm_amp_le_prod hT hdec legs sp co
  refine ⟨C, hC0, fun Q L hne => ?_⟩
  set M : Fin Γ.g.nH → LC := fun h => lineMomentum R (disKin th ct T i x Q μr).q h L with hM
  have hv : ∀ h, (Term.base (disKin th ct T i x Q μr) R).vertexMom h L = M h := fun h => by
    simp [Term.vertexMom, Term.base, MomSub.id_apply, hM]
  let ks : Fin legs.length → LC := fun j =>
    if Γ.side (Γ.g.vtx (Γ.g.pair (edge j))) then M (edge j) else lcNeg (M (edge j))
  have hn : ∀ k : LC, lcNeg k = lcZsmul (-1) (toLC (lcX k)) := fun k => by
    apply lc_eq_of <;> simp [lcNeg, lcZsmul, toLC, lcX]
  have hB : ∀ j, legB T.m T.Pplus (η - 1) (lcX (ks j)) = legB T.m T.Pplus (η - 1) (lcX (M (edge j))) := by
    intro j
    simp only [ks]
    split
    · rfl
    · rw [hn, legB_zsmul _ _ _ _ (Or.inr rfl)]
  have hp : ∀ j, (ks j).plus ≠ 0 := fun j => by
    have := hne (edge j) (List.get_mem _ _)
    simp only [ks]
    split
    · exact this
    · simpa [lcNeg] using this
  have hA : targetFactorOn (Term.base (disKin th ct T i x Q μr) R) σ L hs = T.amp legs ks sp co := by
    unfold targetFactorOn
    simp only [hv]
    rfl
  rw [hA]
  refine (hC ks hp).trans (le_of_eq (congrArg _ ?_))
  simp only [hB]
  rw [← Fin.prod_univ_fun_getElem]
  exact Fintype.prod_equiv (finCongr (List.length_map _)) _ _ fun j => rfl

/-- **[H.B1.h49] Leg momenta of tree cut 1** for every routing: `s X`, `−s (X + s q)`, `s' X'`,
`−s' (X' − s' q)`, with `X`, `X'` the two loop momenta shifted by multiples of `q`. -/
theorem lineMomentum_tree (f g : Fin nf) (R : MomentumRouting (catEarsFGCut1 f g)) :
    ∃ a b : Fin (catEarsFGCut1 f g).g.loops, a ≠ b ∧ ∃ s s' n n' : ℤ, (s = 1 ∨ s = -1) ∧
      (s' = 1 ∨ s' = -1) ∧ ∀ (q : LC) (L : FullLoop (catEarsFGCut1 f g)),
        lineMomentum R q 0 L = lcZsmul s (toLC ((n : ℝ) • lcX q + lcX (L a))) ∧
        lineMomentum R q 1 L = lcZsmul (-s) (toLC ((n : ℝ) • lcX q + lcX (L a) + (s : ℝ) • lcX q)) ∧
        lineMomentum R q 2 L = lcZsmul s' (toLC ((n' : ℝ) • lcX q + lcX (L b))) ∧
        lineMomentum R q 3 L =
          lcZsmul (-s') (toLC ((n' : ℝ) • lcX q + lcX (L b) + (-(s' : ℝ)) • lcX q)) := by
  obtain ⟨e1, e3, n1, n3, hall⟩ := legRouting_catEarsCtCurrentLeftFG f g (routingTreeToCL f g R)
  change R.loopCoeff 1 = -R.loopCoeff 0 at e1
  change R.loopCoeff 3 = -R.loopCoeff 2 at e3
  change R.qCoeff 1 = -R.qCoeff 0 - 1 at n1
  change R.qCoeff 3 = 1 - R.qCoeff 2 at n3
  have hL : (catEarsFGCut1 f g).g.loops = 2 := by simp [FGraph.loops]
  obtain ⟨a, b, hab, s, s', hs, hs', hc0, hc2⟩ := twoChain_coeffs hL (R.loopCoeff 0) (R.loopCoeff 2)
    fun i => by rw [← R.coord_loop i]; exact hall _
  refine ⟨a, b, hab, s, s', s * R.qCoeff 0, s' * R.qCoeff 2, hs, hs', fun q L => ?_⟩
  refine ⟨?_, ?_, ?_, ?_⟩ <;> apply lc_eq_of <;>
    simp [lineMomentum, hc0, hc2, e1, e3, n1, n3, zlin, lcAdd, lcZsmul, toLC, lcX, Pi.single_apply] <;>
    rcases hs with rfl | rfl <;> rcases hs' with rfl | rfl <;> push_cast <;>
    first | ring1 | module

/-- **[H.B1.h50]** The product of the four leg bounds, in the momenta of [H.B1.h49]. -/
noncomputable def earsMaj (mu P e : ℝ) (y y' : LX) (X : LX × LX) : ℝ :=
  legB mu P e X.1 * legB mu P e (X.1 + y) * (legB mu P e X.2 * legB mu P e (X.2 + y'))

/-- **[H.B1.h51] Photon momentum at large `Q`**: `x_N ≤ x`, and `x_N` is bounded below. -/
theorem xNachtmann_bounds (m : ℝ) {x Q : ℝ} (hx : 0 < x) (hQ : 1 ≤ Q) :
    2 * x / (1 + Real.sqrt (1 + 4 * x ^ 2 * m ^ 2)) ≤ xNachtmann m x Q ∧ xNachtmann m x Q ≤ x := by
  have h0 : 0 ≤ 4 * x ^ 2 * m ^ 2 := by positivity
  have hQ2 : 1 ≤ Q ^ 2 := one_le_pow₀ hQ
  have h1 : 1 ≤ Real.sqrt (1 + 4 * x ^ 2 * m ^ 2 / Q ^ 2) :=
    Real.one_le_sqrt.2 (by linarith [div_nonneg h0 (by positivity : 0 ≤ Q ^ 2)])
  constructor
  · unfold xNachtmann
    have := Real.sqrt_le_sqrt (add_le_add_right (div_le_self h0 hQ2) 1)
    gcongr
  · unfold xNachtmann
    rw [div_le_iff₀ (by positivity)]
    nlinarith

/-- **[H.B1.h51]** `|q⁺|` is bounded below and `|q⁻| → ∞` as `Q → ∞`. -/
theorem exists_photonMom_bounds (T : TargetSubgraph nf) {x : ℝ} (hx : 0 < x) :
    ∃ δ : ℝ, 0 < δ ∧ (∀ᶠ Q in atTop, 2 * δ ≤ |(photonMom T.Pplus T.m x Q).plus|) ∧
      Tendsto (fun Q => |(photonMom T.Pplus T.m x Q).minus|) atTop atTop := by
  have hP := T.Pplus_pos
  refine ⟨2 * x / (1 + Real.sqrt (1 + 4 * x ^ 2 * T.m ^ 2)) * T.Pplus / 2, by positivity, ?_, ?_⟩
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with Q hQ
    have h := mul_le_mul_of_nonneg_right (xNachtmann_bounds T.m hx hQ).1 hP.le
    simp only [photonMom, abs_neg]
    refine le_trans ?_ (le_abs_self _)
    linarith
  · refine tendsto_atTop_mono' _ ?_ ((tendsto_pow_atTop (α := ℝ) (two_ne_zero)).atTop_div_const
      (by positivity : 0 < 2 * x * T.Pplus))
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with Q hQ
    obtain ⟨h1, h2⟩ := xNachtmann_bounds T.m hx hQ
    have h0 : 0 < xNachtmann T.m x Q := lt_of_lt_of_le (by positivity) h1
    simp only [photonMom]
    refine le_trans ?_ (le_abs_self _)
    gcongr

/-- **[H.B1.h52] Projector invariants at large `Q`**: `P·q ≥ Q²/(4x)`, hence with
`S = P² + (P·q)²/Q²`, `1/S ≤ 16 x²` and `P·q/S ≤ 4x`. -/
theorem projector_bounds (T : TargetSubgraph nf) {x : ℝ} (hx : 0 < x) :
    ∀ᶠ Q in atTop, ∀ Pq S : ℝ, Pq = LC.dot T.P (photonMom T.Pplus T.m x Q) →
      S = LC.dot T.P T.P + Pq ^ 2 / Q ^ 2 →
      0 ≤ S⁻¹ ∧ S⁻¹ ≤ 16 * x ^ 2 ∧ 0 ≤ Pq * S⁻¹ ∧ Pq * S⁻¹ ≤ 4 * x := by
  have hP := T.Pplus_pos
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    (tendsto_pow_atTop (two_ne_zero)).eventually_ge_atTop (2 * T.m ^ 2 * x ^ 2)] with Q hQ1 hQ2 Pq S hPq hS
  obtain ⟨hl, hu⟩ := xNachtmann_bounds T.m hx hQ1
  set xN := xNachtmann T.m x Q with hxN
  have hN : 0 < xN := lt_of_lt_of_le (by positivity) hl
  have e1 : Pq = Q ^ 2 / (2 * xN) - T.m ^ 2 * xN / 2 := by
    rw [hPq]; simp only [LC.dot, TargetSubgraph.P, photonMom, inner_zero_left, ← hxN]
    field_simp
    ring
  have e2 : LC.dot T.P T.P = T.m ^ 2 := by
    simp only [LC.dot, TargetSubgraph.P, inner_zero_left]
    field_simp
    ring
  have h1 : Q ^ 2 / (2 * x) ≤ Q ^ 2 / (2 * xN) := by gcongr
  have h2 : T.m ^ 2 * xN / 2 ≤ Q ^ 2 / (4 * x) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ T.m ^ 2 * x)]
  have h3 : Q ^ 2 / (4 * x) ≤ Pq := by
    have : Q ^ 2 / (2 * x) = Q ^ 2 / (4 * x) + Q ^ 2 / (4 * x) := by field_simp; ring
    linarith
  have hQ0 : 0 < Q ^ 2 := by positivity
  have hq0 : 0 < Pq := lt_of_lt_of_le (by positivity) h3
  have h4 : Pq / (4 * x) ≤ S := by
    have : Pq / (4 * x) ≤ Pq ^ 2 / Q ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) hQ0]
      rw [div_le_iff₀ (by positivity)] at h3
      nlinarith
    rw [hS, e2]; nlinarith [sq_nonneg T.m]
  have h5 : 1 / (16 * x ^ 2) ≤ S := by
    refine le_trans ?_ h4
    rw [div_le_iff₀ (by positivity)] at h3
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [one_le_pow₀ hQ1 (n := 2), mul_pos hx hx]
  have hS0 : 0 < S := lt_of_lt_of_le (by positivity) h5
  refine ⟨by positivity, ?_, by positivity, ?_⟩
  · rw [inv_le_comm₀ hS0 (by positivity)]; simpa using h5
  · rw [← div_eq_mul_inv, div_le_iff₀ hS0]
    rw [div_le_iff₀ (by positivity)] at h4
    linarith

/-- **[H.B1.h52]** The projector weights at `d = 4` and the ratio `r` are bounded as `Q → ∞`. -/
theorem exists_projector_bound {th : QCDTheory} (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf)
    {x : ℝ} (hx : 0 < x) (μr : ℝ) :
    ∃ W : ℝ, 0 ≤ W ∧ ∀ᶠ Q in atTop, ∀ i : StructFn,
      ‖f2Ratio (disKin th ct T i x Q μr)‖ ≤ W ∧ ∀ ρ, ‖phWt (disKin th ct T i x Q μr) ρ‖ ≤ W := by
  let N : ℝ := ∑ ρ : Fin 4, ‖(DiracModel4.η ρ : ℂ)‖
  have hN : ∀ ρ : Fin 4, ‖(DiracModel4.η ρ : ℂ)‖ ≤ N := fun ρ =>
    Finset.single_le_sum (f := fun ρ : Fin 4 => ‖(DiracModel4.η ρ : ℂ)‖) (fun _ _ => norm_nonneg _)
      (Finset.mem_univ ρ)
  have hN0 : 0 ≤ N := Finset.sum_nonneg fun _ _ => norm_nonneg _
  refine ⟨(1 + 16 * x ^ 2 + 4 * x + 2 * (4 * x) * (16 * x ^ 2)) * (1 + N), by positivity, ?_⟩
  filter_upwards [projector_bounds T hx] with Q hQ i
  set Pq : ℝ := LC.dot T.P (photonMom T.Pplus T.m x Q) with hPq
  set S : ℝ := LC.dot T.P T.P + Pq ^ 2 / Q ^ 2 with hS
  obtain ⟨a0, a1, b0, b1⟩ := hQ Pq S hPq hS
  have hSc : ((LC.dot T.P T.P : ℝ) : ℂ) + (Pq : ℂ) ^ 2 / (Q : ℂ) ^ 2 = (S : ℂ) := by
    rw [hS]; push_cast; rfl
  have hab : Pq * S⁻¹ * S⁻¹ ≤ 4 * x * (16 * x ^ 2) := mul_le_mul b1 a1 a0 (by positivity)
  have hab0 : 0 ≤ Pq * S⁻¹ * S⁻¹ := mul_nonneg b0 a0
  have key : ∀ (c : ℝ) (z : ℂ), ‖z‖ ≤ 1 + N → 0 ≤ c →
      c ≤ 1 + 16 * x ^ 2 + 4 * x + 2 * (4 * x) * (16 * x ^ 2) →
      ‖(c : ℂ) * z‖ ≤ (1 + 16 * x ^ 2 + 4 * x + 2 * (4 * x) * (16 * x ^ 2)) * (1 + N) := fun c z hz h0 h1 => by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h0]
    exact mul_le_mul h1 hz (norm_nonneg _) (by positivity)
  have z1 : ‖(1 : ℂ)‖ ≤ 1 + N := by rw [norm_one]; linarith
  have z2 : ∀ ρ : Fin 4, ‖-(DiracModel4.η ρ : ℂ)‖ ≤ 1 + N := fun ρ => by
    rw [norm_neg]; linarith [hN ρ]
  have p0 : 0 ≤ x ^ 3 := by positivity
  refine ⟨?_, fun ρ => ?_⟩
  · have : f2Ratio (disKin th ct T i x Q μr) = ((Pq * S⁻¹ : ℝ) : ℂ) * 1 := by
      change (Pq : ℂ) / (((LC.dot T.P T.P : ℝ) : ℂ) + (Pq : ℂ) ^ 2 / (Q : ℂ) ^ 2) = _
      rw [hSc, mul_one]; push_cast; rfl
    rw [this]; exact key _ _ z1 b0 (by nlinarith)
  · cases i <;> cases ρ with
    | none => ?_
    | some ρ => ?_
    · have : phWt (disKin th ct T .F1 x Q μr) none = ((1 / 2 * S⁻¹ : ℝ) : ℂ) * 1 := by
        change 1 / (((4 : ℂ) - 2) * (((LC.dot T.P T.P : ℝ) : ℂ) + (Pq : ℂ) ^ 2 / (Q : ℂ) ^ 2)) = _
        rw [hSc]; push_cast; rw [one_div, mul_inv, mul_one]; norm_num
      rw [this]; exact key _ _ z1 (by positivity) (by nlinarith)
    · have : phWt (disKin th ct T .F1 x Q μr) (some ρ) = ((1 / 2 : ℝ) : ℂ) * -DiracModel4.η ρ := by
        change -(1 / ((4 : ℂ) - 2)) * _ = _
        norm_num
      rw [this]; exact key _ _ (z2 ρ) (by norm_num) (by nlinarith)
    · have : phWt (disKin th ct T .F2 x Q μr) none = ((3 / 2 * (Pq * S⁻¹ * S⁻¹) : ℝ) : ℂ) * 1 := by
        change (Pq : ℂ) * (4 - 1) / (((4 : ℂ) - 2) *
          (((LC.dot T.P T.P : ℝ) : ℂ) + (Pq : ℂ) ^ 2 / (Q : ℂ) ^ 2) ^ 2) = _
        rw [hSc]; push_cast; rw [div_eq_mul_inv, mul_inv, ← inv_pow]; ring
      rw [this]; exact key _ _ z1 (by positivity) (by nlinarith)
    · have : phWt (disKin th ct T .F2 x Q μr) (some ρ) =
          ((1 / 2 * (Pq * S⁻¹) : ℝ) : ℂ) * -DiracModel4.η ρ := by
        change -((Pq : ℂ) / (((4 : ℂ) - 2) *
          (((LC.dot T.P T.P : ℝ) : ℂ) + (Pq : ℂ) ^ 2 / (Q : ℂ) ^ 2))) * _ = _
        rw [hSc]; push_cast; rw [div_eq_mul_inv, mul_inv]; ring
      rw [this]; exact key _ _ (z2 ρ) (by positivity) (by nlinarith)

/-- **[H.B1.h53] Pre-integrand bound at `d = 4`**: with one constant for all large `Q`, the pre-integrand of
tree cut 1 is at most the product of the four leg bounds, off `kⱼ⁺ = 0`. -/
theorem norm_preIntegrandD_tree_le {th : QCDTheory} (ct : CounterTerms th.nf) {T : TargetSubgraph th.nf}
    (hT : T.CollinearScaling) {η : ℝ} (hdec : DecayAt T η)
    (f g : Fin th.nf) (R : MomentumRouting (catEarsFGCut1 f g)) (i : StructFn) {x : ℝ} (hx : 0 < x)
    (μr : ℝ) :
    ∃ C, ∀ᶠ Q in atTop, ∀ L, (∀ h ∈ ([0, 1, 2, 3] : List (Fin (catEarsFGCut1 f g).g.nH)),
        (lineMomentum R (disKin th ct T i x Q μr).q h L).plus ≠ 0) →
      ‖preIntegrandD (Term.base (disKin th ct T i x Q μr) R) ⟨0, L, 0, true⟩ 0 4‖ ≤
        C * (([0, 1, 2, 3] : List (Fin (catEarsFGCut1 f g).g.nH)).map fun h => legB T.m T.Pplus (η - 1)
          (lcX (lineMomentum R (disKin th ct T i x Q μr).q h L))).prod := by
  obtain ⟨W, hW0, hW⟩ := exists_projector_bound ct T hx μr
  let k0 := disKin th ct T i x 1 μr
  have hperm : (targetFactorEdges (Term.base k0 R) 0).Perm [0, 1, 2, 3] := by
    simp only [targetFactorEdges, show hList (catEarsFGCut1 f g) 0 = [0, 1, 2, 3] from rfl]
    exact List.mergeSort_perm _ _
  choose C _ hC using fun σ => norm_targetFactorOn_le ct hT hdec R i x μr σ
    (targetFactorEdges (Term.base k0 R) 0)
  let p : ℂ := mcdPref (catEarsFGCut1 f g) * (photonConst (Γ := catEarsFGCut1 f g) k0 4 f *
    photonConst (Γ := catEarsFGCut1 f g) k0 6 g)
  let c : Option (Fin 4) → Assign (catEarsFGCut1 f g) → ℂ := fun ρ τ =>
    DiracModel4.γ (chainPhotonVec k0 ρ) (entryAt τ 0 4).1 (entryAt τ 0 4).2 *
      DiracModel4.γ (chainPhotonVec k0 ρ) (entryAt τ 2 6).1 (entryAt τ 2 6).2
  refine ⟨‖p‖ * ∑ ρ, W * ∑ τ ∈ Finset.univ.filter (fun τ : Assign (catEarsFGCut1 f g) => tgtSpinOnly τ),
    ‖colorFactorD (Term.base k0 R) τ‖ * (C τ * ‖c ρ τ‖), ?_⟩
  filter_upwards [hW] with Q hQ L hne
  set G : ℝ := (([0, 1, 2, 3] : List (Fin (catEarsFGCut1 f g).g.nH)).map fun h =>
    legB T.m T.Pplus (η - 1) (lcX (lineMomentum R (disKin th ct T i x Q μr).q h L))).prod with hG
  have hv : ∀ ρ, chainPhotonVec (disKin th ct T i x Q μr) ρ = chainPhotonVec k0 ρ := fun ρ => by
    cases ρ <;> rfl
  rw [preIntegrandD_tree_eq_sum f g _ rfl R L]
  simp only [hv]
  change ‖p * ∑ ρ, phWt (disKin th ct T i x Q μr) ρ * ∑ τ ∈ Finset.univ.filter
    (fun τ : Assign (catEarsFGCut1 f g) => tgtSpinOnly τ), colorFactorD (Term.base k0 R) τ *
      (targetFactor (Term.base (disKin th ct T i x Q μr) R) τ L 0 * c ρ τ)‖ ≤ _
  rw [norm_mul, mul_assoc, Finset.sum_mul]
  refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun ρ _ => ?_))
    (norm_nonneg _)
  rw [norm_mul, mul_assoc, Finset.sum_mul]
  refine mul_le_mul ((hQ i).2 ρ) ((norm_sum_le _ _).trans (Finset.sum_le_sum fun τ _ => ?_))
    (norm_nonneg _) hW0
  rw [norm_mul, norm_mul, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  have h := hC τ Q L fun h hh => hne h (hperm.subset hh)
  rw [(hperm.map _).prod_eq] at h
  rw [targetFactor, norm_mul, norm_fermionOrderSign, one_mul, mul_right_comm]
  exact mul_le_mul_of_nonneg_right h (norm_nonneg _)

set_option maxHeartbeats 1000000 in
/-- **[H.B1.h54] The `d = 4` value of tree cut 1 vanishes** as `Q → ∞`, for every routing. -/
theorem tendsto_integral_preIntegrandD_tree {th : QCDTheory} (ct : CounterTerms th.nf)
    {T : TargetSubgraph th.nf} (hT : T.CollinearScaling) (f g : Fin th.nf)
    (R : MomentumRouting (catEarsFGCut1 f g)) (i : StructFn) {x : ℝ} (hx₀ : 0 < x) (hx₁ : x < 1) (μr : ℝ) :
    Tendsto (fun Q => ∫ ℓ : LoopMomenta (catEarsFGCut1 f g), ∫ m : Fin (catEarsFGCut1 f g).g.loops → ℝ,
      preIntegrandD (Term.base (disKin th ct T i x Q μr) R) ⟨0, freeAll ℓ m, 0, true⟩ 0 4) atTop (𝓝 0) := by
  obtain ⟨η, N₀, hη0, hη1, hN₀, hdec'⟩ := hT.decayMargin.uniform
  have hdec : DecayAt T η := fun legs spins colors =>
    let ⟨C, _, hC⟩ := hdec' legs spins colors (3 / 2) hN₀.le
    ⟨C, hC⟩
  have hP := T.Pplus_pos
  have hmu := T.m_pos
  have he : -1 < η - 1 := by linarith
  have he0 : η - 1 ≤ 0 := by linarith
  obtain ⟨C, hC⟩ := norm_preIntegrandD_tree_le ct hT hdec f g R i hx₀ μr
  obtain ⟨a, b, hab, s, s', n, n', hs, hs', hmom⟩ := lineMomentum_tree f g R
  let q : ℝ → LC := fun Q => (disKin th ct T i x Q μr).q
  obtain ⟨δ, hδ, hq1, hq2⟩ : ∃ δ : ℝ, 0 < δ ∧ (∀ᶠ Q in atTop, 2 * δ ≤ |(q Q).plus|) ∧
      Tendsto (fun Q => |(q Q).minus|) atTop atTop := exists_photonMom_bounds T hx₀
  have habs : ∀ t : ℤ, (t = 1 ∨ t = -1) → |(t : ℝ)| = 1 := by
    rintro t (rfl | rfl) <;> simp
  let y : ℝ → LX := fun Q => (s : ℝ) • lcX (q Q)
  let y' : ℝ → LX := fun Q => (-(s' : ℝ)) • lcX (q Q)
  have hy : ∀ t : ℝ, |t| = 1 → (∀ᶠ Q in atTop, 2 * δ ≤ |(t • lcX (q Q)).1|) ∧
      Tendsto (fun Q => |(t • lcX (q Q)).2.1|) atTop atTop := fun t ht => by
    simpa [lcX, abs_mul, ht] using And.intro hq1 hq2
  obtain ⟨y1, y2⟩ := hy s (habs s hs)
  obtain ⟨y1', y2'⟩ := hy (-(s' : ℝ)) (by rw [abs_neg]; exact habs s' hs')
  have hlim := ((tendsto_integral_chainPair hmu hP he he0 hδ y1 y2).mul
    (tendsto_integral_chainPair hmu hP he he0 hδ y1' y2')).const_mul C
  rw [mul_zero, mul_zero] at hlim
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [hC, y1, y1'] with Q hQ hy hy'
  have hL : (catEarsFGCut1 f g).g.loops = 2 := by simp [FGraph.loops]
  let w : LX × LX := ((n : ℝ) • lcX (q Q), (n' : ℝ) • lcX (q Q))
  have hΦ := measurePreserving_loopsLX (Equiv.refl (Fin (catEarsFGCut1 f g).g.loops)) hL hab w
  have hI : Integrable (earsMaj T.m T.Pplus (η - 1) (y Q) (y' Q)) :=
    (integrable_chainPair hmu hP he he0 hδ hy).mul_prod (integrable_chainPair hmu hP he he0 hδ hy')
  have hJ := integral_prod_mul (μ := (volume : Measure LX)) (ν := (volume : Measure LX))
    (fun X => legB T.m T.Pplus (η - 1) X * legB T.m T.Pplus (η - 1) (X + y Q))
    fun X => legB T.m T.Pplus (η - 1) X * legB T.m T.Pplus (η - 1) (X + y' Q)
  have hc := integral_map (μ := (volume : Measure (LoopMomenta (catEarsFGCut1 f g))).prod
    (volume : Measure (Fin (catEarsFGCut1 f g).g.loops → ℝ))) hΦ.measurable.aemeasurable
    (f := earsMaj T.m T.Pplus (η - 1) (y Q) (y' Q)) (by rw [hΦ.map_eq]; exact hI.aestronglyMeasurable)
  rw [hΦ.map_eq] at hc
  rw [← hJ]
  refine le_of_le_of_eq ?_ (congrArg (C * ·) hc.symm)
  rw [← integral_const_mul]
  rw [integral_integral (integrable_preIntegrandD_catEarsFGCut1 f g _ rfl hT hx₀ hx₁ R)]
  refine norm_integral_le_of_norm_le ((hΦ.integrable_comp_of_integrable hI).const_mul C) ?_
  have hae : ∀ᵐ X : LX × LX, ∀ j : Fin 4, (twoLoopLeg (y Q) (y' Q) j X).1 ≠ 0 :=
    ae_all_iff.2 fun j => ae_twoLoopLeg_ne _ _ j 0
  filter_upwards [hΦ.quasiMeasurePreserving.ae hae] with z hz
  obtain ⟨m0, m1, m2, m3⟩ := hmom (q Q) (freeAll z.1 z.2)
  have hsn : ∀ t : ℤ, (t = 1 ∨ t = -1) → (-t = 1 ∨ -t = -1) := by
    rintro t (rfl | rfl) <;> simp
  have hp : ∀ (t : ℤ) (X : LX), (t = 1 ∨ t = -1) → X.1 ≠ 0 → (lcZsmul t (toLC X)).plus ≠ 0 := by
    rintro t X (rfl | rfl) h <;> simpa [lcZsmul, toLC] using h
  refine (hQ (freeAll z.1 z.2) ?_).trans (le_of_eq (congrArg _ ?_))
  · intro h hh
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
    rcases hh with rfl | rfl | rfl | rfl
    · exact m0 ▸ hp _ _ hs (hz 0)
    · exact m1 ▸ hp _ _ (hsn _ hs) (hz 1)
    · exact m2 ▸ hp _ _ hs' (hz 2)
    · exact m3 ▸ hp _ _ (hsn _ hs') (hz 3)
  · simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    change legB _ _ _ (lcX (lineMomentum R (q Q) 0 _)) * (legB _ _ _ (lcX (lineMomentum R (q Q) 1 _)) *
      (legB _ _ _ (lcX (lineMomentum R (q Q) 2 _)) * legB _ _ _ (lcX (lineMomentum R (q Q) 3 _)))) = _
    rw [m0, m1, m2, m3, legB_zsmul _ _ _ _ hs, legB_zsmul _ _ _ _ (hsn _ hs), legB_zsmul _ _ _ _ hs',
      legB_zsmul _ _ _ _ (hsn _ hs'), ← mul_assoc]
    rfl

/-- **[H.B1.h55] Dimension dependence of tree cut 1**: at every `d` the pre-integrand is a combination of
the `F1`, `F2` ones at `d = 4`, with coefficients affine in the ratio `r = f2Ratio`. -/
theorem preIntegrandD_tree_lin (f g : Fin nf) (R : MomentumRouting (catEarsFGCut1 f g)) (i : StructFn) (d : ℂ) :
    ∃ A B D : ℂ, ∀ (k : Kin nf), k.pdf = none → ∀ L,
      preIntegrandD (Term.base { k with i := i } R) ⟨0, L, 0, true⟩ 0 d =
        (A + B * f2Ratio k) * preIntegrandD (Term.base { k with i := .F1 } R) ⟨0, L, 0, true⟩ 0 4 +
          D * preIntegrandD (Term.base { k with i := .F2 } R) ⟨0, L, 0, true⟩ 0 4 := by
  let R' := routingTreeToCL f g R
  have htr : ∀ (k : Kin nf) (_ : k.pdf = none) L (d : ℂ), preIntegrandD (Term.base k R) ⟨0, L, 0, true⟩ 0 d =
      preIntegrandD (Term.base k R') ⟨0, L, 0, true⟩ 0 d := fun k hk L d =>
    (preIntegrandD_catEarsCtCurrentLeftFG_eq_tree f g k hk R' L 0 d).symm
  have hp := fun (k : Kin nf) (hk : k.pdf = none) => (catEarsCtCurrentLeftFG_ctInputs f g k hk).2.2 R'
  have hform := fun (k : Kin nf) (hk : k.pdf = none) (L : FullLoop (catEarsFGCut1 f g)) (d : ℂ) =>
    have hch := openChains_catEarsCtCurrentLeftFG f g k hk R'
    (htr k hk L d).trans (preIntegrandD_eq_chainValues4 k R' ⟨0, L, 0, true⟩ rfl 0 d hk
      (catEarsCtCurrentLeftFG_ctInputs f g k hk).1 _ 0 (hp k hk).1 hch
      (catEarsCtCurrentLeftFG_ctInputs f g k hk).2.1 (by simpa [hch] using (hp k hk).2))
  by_cases hd : d = 2
  · refine ⟨0, 0, 0, fun k hk L => ?_⟩
    rw [hform { k with i := i } hk L d]
    subst hd
    cases i <;> simp [photonSplit]
  cases i with
  | F1 =>
    refine ⟨2 / (d - 2), 0, 0, fun k hk L => ?_⟩
    rw [hform { k with i := .F1 } hk L d, hform { k with i := .F1 } hk L 4, photonSplit_F1_eq_smul d]
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  | F2 =>
    refine ⟨0, 2 / (d - 2) - 1, 1, fun k hk L => ?_⟩
    have hch := openChains_catEarsCtCurrentLeftFG f g k hk R'
    rw [htr { k with i := .F2 } hk L d, htr { k with i := .F1 } hk L 4, htr { k with i := .F2 } hk L 4,
      preIntegrandD_F2_eq k R' ⟨0, L, 0, true⟩ rfl 0 hd hk (catEarsCtCurrentLeftFG_ctInputs f g k hk).1 _ 0
        (fun i => (hp { k with i := i } hk).1)
        (fun i => openChains_catEarsCtCurrentLeftFG f g { k with i := i } hk R')
        (catEarsCtCurrentLeftFG_ctInputs f g k hk).2.1 (by simpa [hch] using (hp k hk).2)]
    ring

/-- **[H.B1.h56] The dim-reg integral of tree cut 1 vanishes** as `Q → ∞`, at every `d`. -/
theorem tendsto_integral_preIntegrandD_tree_d {th : QCDTheory} (ct : CounterTerms th.nf)
    {T : TargetSubgraph th.nf} (hT : T.CollinearScaling) (f g : Fin th.nf)
    (R : MomentumRouting (catEarsFGCut1 f g)) (i : StructFn) {x : ℝ} (hx₀ : 0 < x) (hx₁ : x < 1) (μr : ℝ)
    (c d : ℂ) :
    Tendsto (fun Q => ∫ ℓ : LoopMomenta (catEarsFGCut1 f g), c * ∫ m : Fin (catEarsFGCut1 f g).g.loops → ℝ,
      preIntegrandD (Term.base (disKin th ct T i x Q μr) R) ⟨0, freeAll ℓ m, 0, true⟩ 0 d) atTop (𝓝 0) := by
  obtain ⟨A, B, D, hlin⟩ := preIntegrandD_tree_lin f g R i d
  obtain ⟨W, hW0, hW⟩ := exists_projector_bound ct T hx₀ μr
  have h1 := tendsto_integral_preIntegrandD_tree ct hT f g R .F1 hx₀ hx₁ μr
  have h2 := tendsto_integral_preIntegrandD_tree ct hT f g R .F2 hx₀ hx₁ μr
  have hb : IsBoundedUnder (· ≤ ·) atTop
      (norm ∘ fun Q => c * (A + B * f2Ratio (disKin th ct T .F1 x Q μr))) := by
    refine isBoundedUnder_of_eventually_le (a := ‖c‖ * (‖A‖ + ‖B‖ * W)) ?_
    filter_upwards [hW] with Q hQ
    simp only [Function.comp_apply, norm_mul]
    refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans ?_) (norm_nonneg _)
    rw [norm_mul]
    exact add_le_add_right (mul_le_mul_of_nonneg_left (hQ .F1).1 (norm_nonneg _)) _
  have h := (h1.zero_mul_isBoundedUnder_le hb).add (h2.const_mul (c * D))
  rw [mul_zero, add_zero] at h
  refine h.congr fun Q => ?_
  have i1 := integrable_preIntegrandD_catEarsFGCut1 f g (disKin th ct T .F1 x Q μr) rfl hT hx₀ hx₁ R
  have i2 := (integrable_preIntegrandD_catEarsFGCut1 f g (disKin th ct T .F2 x Q μr) rfl hT hx₀ hx₁ R).const_mul D
  have e := integral_iterated_linear i1 i2 c (A + B * f2Ratio (disKin th ct T .F1 x Q μr))
  have hp : ∀ L, preIntegrandD (Term.base (disKin th ct T i x Q μr) R) ⟨0, L, 0, true⟩ 0 d = _ :=
    hlin (disKin th ct T .F1 x Q μr) rfl
  simp only [hp]
  refine Eq.trans ?_ e.symm
  simp only [integral_const_mul]
  change _ = (A + B * f2Ratio (disKin th ct T .F1 x Q μr)) * (c * _) + c * (D * _)
  ring

/-- **[H.B1.h40] The order-zero cat's ears vanish as `Q → ∞`** (B130, step 2): for a target with [H3]
collinear scaling and `0 < x < 1`, the dim-reg value of every labelling of `catEarsFG f g` tends to `0`, for
both structure functions and every `ε`. -/
theorem tendsto_evalD_catEarsFG {th : QCDTheory} (D : DimReg) (ct : CounterTerms th.nf)
    (T : TargetSubgraph th.nf) (hT : T.CollinearScaling) (f g : Fin th.nf) (i : StructFn) {x : ℝ}
    (hx₀ : 0 < x) (hx₁ : x < 1) (μr : ℝ) (ε : ℂ) (Γ : CutGraph th.nf) (hΓ : Γ ∈ labellings (catEarsFG f g)) :
    Tendsto (fun Q => evalD D (disExpr th ct T Γ i x Q μr) ε) atTop (𝓝 0) := by
  classical
  obtain ⟨⟨σV, σH⟩, -, rfl⟩ := Finset.mem_image.1 hΓ
  dsimp only
  have hD := catEarsFG_mem_disGraphs f g
  simp only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hD
  obtain ⟨R, hR⟩ := exists_routing_relabel hD.1.wf (Nat.zero_lt_succ _)
    (by simp [qSource, Fin.sum_univ_succ] : ∑ v, qSource (catEarsFG f g) v = 0) rfl σV σH
  have hadj := tgtAdj_relabel (Γ := catEarsFG f g) (tgtAdj_catEarsFGCut1 f g).1
    (tgtAdj_catEarsFGCut1 f g).2 σV σH
  have hc : cutReps (Γ := (catEarsFG f g).relabel σV σH) = [] :=
    cutReps_relabel_nil _ σV σH (cutReps_catEarsFG f g)
  have hO : ∀ t : Term ((catEarsFG f g).relabel σV σH), t.route = R → onShellInsertion t = false :=
    fun t _ => onShellInsertion_eq_false_of_target t fun h _ => (hadj.1 h).imp_right Or.inl
  have hu := uvSubsOf_eq_nil_of_tgtAdj R hadj.1
  have h := (tendsto_integral_preIntegrandD_tree_d ct hT f g R.unrelabel i hx₀ hx₁ μr
    ((2 * Real.pi : ℂ) ^ (4 * (catEarsFG f g).g.loops))⁻¹ (4 - 2 * ε)).const_mul
      (ctCoeff (Term.base (disKin th ct T i x 1 μr) R) ε * FR.couplingFactor μr ε
        (((catEarsFG f g).relabel σV σH).g.gPower - 2 * ctOrderSum (Γ := (catEarsFG f g).relabel σV σH)))
  rw [mul_zero] at h
  refine h.congr fun Q => ?_
  rw [evalD_disExpr_of_tree D ct T i x Q μr hR (GE.hardShape_eq_tree_of_target_lines R hadj.1) hO ε, hu,
    base_with_uvSub_nil, pinMeasure_of_none _ (pinPlus_dis _ rfl),
    (tendsto_integral_termEvalDAt_of_tgtAdj (Term.base (disKin th ct T i x Q μr) R) rfl hadj.1 hadj.2
      volume ε).limUnder_eq]
  refine congrArg _ (integral_congr_ae (ae_of_all _ fun ℓ => ?_))
  refine Eq.trans ?_ (termEvalDAt_base_of_noCut (disKin th ct T i x Q μr) R hc
    (virtFree_base_of_tgtCover (tgtCover_relabel (tgtCover_catEarsFGCut1 f g) σV σH) _ R) ℓ 0 ε).symm
  exact congrArg _ (integral_congr_ae (ae_of_all _ fun m =>
    (preIntegrandD_catEarsFG_unrelabel f g σV σH _ rfl R (freeAll ℓ m) 0 _).symm))

end DISFact.CtGraphs
