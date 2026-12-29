import DISFact.Assembly.PartnerIdentityLimit
import DISFact.Regions.DecayMargin

/-!
# Integrability of the `ctCurrent` handbag values ([R.15a.3.p2j], B61 step 3 (i))

The value [GE.E29] of the `ctCurrent` handbag at fixed light-front variables is, by
[R.15a.3.p2j.h63] and [R.15a.3.p2j.h48], the cut factor `π/p⁺` times the target amplitude at the
leg momentum `k = p − q` times an entry of the projected Born matrix, linear in the on-shell
momentum `p`. The amplitude vanishes unless `0 < p⁺ ≤ P⁺ − x_N P⁺` ([H3] `leg_support`), is
continuous inside ([H3] `holder`) and decays in `k² = x_N P⁺ p_T²/p⁺ − 2k⁺q⁻` ([H3] `decay`). With
`u = p_T²/p⁺` the integrand is dominated by `p⁺⁻¹ (1 + u)^{−2}`, integrable by the scaling
`p_T = √p⁺ w`.
-/

namespace DISFact

variable {nf : ℕ}

namespace CtGraphs

open DISFact.GE MeasureTheory Filter Topology

/-- **[R.15a.3.p2j.h105] Dominating function** on light-front momenta `(s, v)`:
`1_{(0,a]}(s) s⁻¹ (1 + ‖v‖²/s)^{−2}`, written with `‖v/√s‖²`. -/
noncomputable def lfDom (a : ℝ) (p : LF.Momentum) : ℝ :=
  Set.indicator (Set.Ioc 0 a) (fun s : ℝ => s⁻¹) p.1 *
    ((1 : ℝ) + ‖(Real.sqrt p.1)⁻¹ • p.2‖ ^ 2) ^ (-(4 : ℝ) / 2)

/-- **[R.15a.3.p2j.h106]** The dominating function [R.15a.3.p2j.h105] is integrable: each
`v`-slice is a rescaled `(1 + ‖w‖²)^{−2}` with integral independent of `s`. -/
theorem integrable_lfDom (a : ℝ) : Integrable (lfDom a) := by
  set g : EuclideanSpace ℝ (Fin 2) → ℝ := fun w => ((1 : ℝ) + ‖w‖ ^ 2) ^ (-(4 : ℝ) / 2) with hgdef
  have hg : Integrable g := integrable_rpow_neg_one_add_norm_sq (by simp; norm_num)
  have hg0 : ∀ w, 0 ≤ g w := fun w => Real.rpow_nonneg (by positivity) _
  have hmeas : Measurable (lfDom a) := by
    unfold lfDom
    refine Measurable.mul ((measurable_inv.indicator measurableSet_Ioc).comp measurable_fst) ?_
    fun_prop
  rw [Measure.volume_eq_prod, integrable_prod_iff (hmeas.aestronglyMeasurable)]
  refine ⟨ae_of_all _ fun s => ?_, ?_⟩
  · by_cases hs : s ∈ Set.Ioc 0 a
    · simp only [lfDom, Set.indicator_of_mem hs]
      exact (hg.comp_smul (inv_ne_zero (Real.sqrt_pos.2 hs.1).ne')).const_mul _
    · simp only [lfDom, Set.indicator, hs, if_false, zero_mul]
      exact integrable_zero _ _ _
  · have hK : ∀ s, ∫ v, ‖lfDom a (s, v)‖ =
        Set.indicator (Set.Ioc 0 a) (fun _ => ∫ w, g w) s := by
      intro s
      by_cases hs : s ∈ Set.Ioc 0 a
      · have hsq := Real.sqrt_pos.2 hs.1
        have e : (fun v => ‖lfDom a (s, v)‖) = fun v => s⁻¹ * g ((Real.sqrt s)⁻¹ • v) := by
          funext v
          simp only [lfDom, Set.indicator_of_mem hs]
          exact Real.norm_of_nonneg (mul_nonneg (inv_nonneg.2 hs.1.le) (hg0 _))
        rw [e, integral_const_mul, Measure.integral_comp_inv_smul_of_nonneg volume _ hsq.le,
          Set.indicator_of_mem hs, finrank_euclideanSpace, Fintype.card_fin, smul_eq_mul,
          Real.sq_sqrt hs.1.le, ← mul_assoc, inv_mul_cancel₀ hs.1.ne', one_mul]
      · simp [lfDom, Set.indicator, hs]
    simp_rw [hK]
    exact (continuous_const.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).integrable_indicator
      measurableSet_Ioc

/-- **[R.15a.3.p2j.h107] Continuity of the target amplitude from [H3] `holder`**: along a map
into leg configurations that stay interior and momentum conserving at a fixed margin near `x₀`
and whose collinear distance to the value at `x₀` tends to `0`, the amplitude is continuous at
`x₀` (decay weight at power `0`). -/
theorem continuousAt_amp_of_holder {T : TargetSubgraph nf} (hT : T.CollinearScaling)
    {X : Type*} [TopologicalSpace X] (legs : List (FieldKind nf × Bool))
    (spins : (j : Fin legs.length) → (legs.get j).1.spinIdx)
    (colors : (j : Fin legs.length) → (legs.get j).1.colorIdx)
    (g : X → Fin legs.length → LC) (x0 : X)
    (hg : Tendsto (fun x => T.collinearDist (g x) (g x0)) (𝓝 x0) (𝓝 0)) {δ : ℝ} (hδ : 0 < δ)
    (hev : ∀ᶠ x in 𝓝 x0, T.InteriorConserving δ legs (g x)) :
    ContinuousAt (fun x => T.amp legs (g x) spins colors) x0 := by
  obtain ⟨α, hα, -, hhol⟩ := hT.holder
  obtain ⟨C, hC⟩ := hhol legs spins colors δ hδ 0
  have hw : ∀ ks : Fin legs.length → LC, T.decayWeight 0 ks = 1 := fun ks => by
    simp [TargetSubgraph.decayWeight]
  have h0 : T.InteriorConserving δ legs (g x0) := hev.self_of_nhds
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have hlim : Tendsto (fun x => C * T.collinearDist (g x) (g x0) ^ α * 2) (𝓝 x0) (𝓝 0) := by
    simpa [Real.zero_rpow hα.ne'] using ((hg.rpow_const (Or.inr hα.le)).const_mul C).mul_const 2
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [hev] with x hx
  have h := hC _ _ hx h0
  rw [hw, hw] at h
  rw [norm_norm]
  linarith

/-- **[R.15a.3.p2j.h108] Lower bound of the decay variable** (real inequality behind the
domination): if `b ≥ 1 + |A u − B|/μ²` with `A > 0`, `u ≥ 0`, `|B| ≤ B₁`, then
`1 + u ≤ (1 + 2B₁/A)(1 + 2μ²/A) b`. -/
theorem one_add_le_of_decay {A μ u B B₁ b : ℝ} (hA : 0 < A) (hμ : 0 < μ) (hu : 0 ≤ u)
    (hB : |B| ≤ B₁) (hb : 1 + |A * u - B| / μ ^ 2 ≤ b) :
    1 + u ≤ (1 + 2 * B₁ / A) * (1 + 2 * μ ^ 2 / A) * b := by
  have hμ2 : 0 < μ ^ 2 := by positivity
  have hb1 : 1 ≤ b := le_trans (le_add_of_nonneg_right (by positivity)) hb
  have hB1 : 0 ≤ B₁ := (abs_nonneg _).trans hB
  have hc : 1 ≤ 1 + 2 * B₁ / A := le_add_of_nonneg_right (by positivity)
  have hc' : 1 ≤ 1 + 2 * μ ^ 2 / A := le_add_of_nonneg_right (by positivity)
  rcases le_or_gt (2 * |B|) (A * u) with h | h
  · have h1 : A * u / 2 ≤ |A * u - B| :=
      le_trans (by linarith [le_abs_self B]) (le_abs_self _)
    have h2 : 1 + A * u / (2 * μ ^ 2) ≤ b := by
      refine le_trans ?_ hb
      have : A * u / 2 / μ ^ 2 ≤ |A * u - B| / μ ^ 2 := div_le_div_of_nonneg_right h1 hμ2.le
      rw [div_div] at this
      linarith
    have e : (1 + 2 * μ ^ 2 / A) * (1 + A * u / (2 * μ ^ 2)) =
        1 + u + 2 * μ ^ 2 / A + A * u / (2 * μ ^ 2) := by
      field_simp
      ring
    have h3 : 1 + u ≤ (1 + 2 * μ ^ 2 / A) * (1 + A * u / (2 * μ ^ 2)) := by
      rw [e]
      have : 0 ≤ 2 * μ ^ 2 / A := by positivity
      have : 0 ≤ A * u / (2 * μ ^ 2) := by positivity
      linarith
    have h4 : (1 + 2 * μ ^ 2 / A) * (1 + A * u / (2 * μ ^ 2)) ≤ (1 + 2 * μ ^ 2 / A) * b :=
      mul_le_mul_of_nonneg_left h2 (by linarith)
    have h5 : (1 + 2 * μ ^ 2 / A) * b ≤ (1 + 2 * B₁ / A) * ((1 + 2 * μ ^ 2 / A) * b) :=
      le_mul_of_one_le_left (by nlinarith) hc
    rw [mul_assoc]
    linarith
  · have hu' : u ≤ 2 * B₁ / A := by
      rw [le_div_iff₀ hA]
      linarith
    have h6 : 1 ≤ (1 + 2 * μ ^ 2 / A) * b := by nlinarith
    have h7 : 1 + 2 * B₁ / A ≤ (1 + 2 * B₁ / A) * ((1 + 2 * μ ^ 2 / A) * b) :=
      le_mul_of_one_le_right (by linarith) h6
    rw [mul_assoc]
    linarith

/-- **[R.15a.3.p2j.h109]** The photon-vector components are bounded by the light-cone
components: `‖cvec v‖ ≤ |v⁺| + |v⁻| + ‖v_T‖` (sup norm). -/
theorem norm_cvec_le (v : LC) : ‖cvec v‖ ≤ |v.plus| + |v.minus| + ‖v.perp‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun μ => ?_
  have h0 : ‖v.perp 0‖ ≤ ‖v.perp‖ := PiLp.norm_apply_le v.perp 0
  have h1 : ‖v.perp 1‖ ≤ ‖v.perp‖ := PiLp.norm_apply_le v.perp 1
  have hs : 1 ≤ Real.sqrt 2 := Real.one_le_sqrt.2 (by norm_num)
  have hp : |v.plus + v.minus| / Real.sqrt 2 ≤ |v.plus| + |v.minus| :=
    (div_le_self (abs_nonneg _) hs).trans (abs_add_le _ _)
  have hm : |v.plus - v.minus| / Real.sqrt 2 ≤ |v.plus| + |v.minus| :=
    (div_le_self (abs_nonneg _) hs).trans (abs_sub _ _)
  have ha := abs_nonneg v.plus
  have hb := abs_nonneg v.minus
  have hc := norm_nonneg v.perp
  have e0 : ‖(v.plus : ℂ) + v.minus‖ = |v.plus + v.minus| := by
    rw [← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs]
  have e3 : ‖(v.plus : ℂ) - v.minus‖ = |v.plus - v.minus| := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  have e2 : |Real.sqrt 2| = Real.sqrt 2 := abs_of_pos (by positivity)
  rw [Real.norm_eq_abs] at h0 h1
  fin_cases μ <;>
    simp [cvec, DiracModel4.η, LC.toMink, Complex.norm_real, abs_div] <;>
    (try simp only [e0, e3, e2]) <;>
    linarith

/-- **[R.15a.3.p2j.h110] The `ctCurrent` handbag integrand** as a function of the light-front part
`p` of the cut momentum ([R.15a.3.p2j.h63] with [R.15a.3.p2j.h48], without the constant
prefactors): cut factor times the index sum of target amplitude at `k = p − q` and projected Born
matrix at the on-shell `p`. -/
noncomputable def ctCurrentVal (k : Kin nf) (f : Fin nf) (d : ℂ) (p : LF.Momentum) : ℂ :=
  (LF.cutFactor p.1 : ℂ) * ∑ x : Fin 3 × Fin 4 × Fin 4,
    handbagAmp k f (legMom k.q p) (legMom k.q p) x *
      (((k.charge f : ℂ) ^ 2) • handbagMat k d (LF.onShell p)) x.2.2 x.2.1

/-- **[R.15a.3.p2j.h111]** Each entry of the charge-weighted projected Born matrix
[R.15a.3.p2j.h47] is a continuous linear function of the photon vector `cvec v`. -/
theorem exists_handbagMat_entry (k : Kin nf) (f : Fin nf) (d : ℂ) (i j : Fin 4) :
    ∃ φ : (Fin 4 → ℂ) →L[ℂ] ℂ, ∀ v : LC,
      (((k.charge f : ℂ) ^ 2) • handbagMat k d v) i j = φ (cvec v) := by
  refine ⟨LinearMap.toContinuousLinearMap ((Matrix.entryLinearMap ℂ ℂ i j) ∘ₗ
    (((k.charge f : ℂ) ^ 2) • ((-(photonSplit d k.projectorP k.q k.Q k.i).1 * (2 - d)) • DiracModel4.γ +
      (photonSplit d k.projectorP k.q k.Q k.i).2 • (LinearMap.mulRight ℂ (DiracModel4.γ (cvec k.projectorP)) ∘ₗ
        LinearMap.mulLeft ℂ (DiracModel4.γ (cvec k.projectorP)) ∘ₗ DiracModel4.γ)))), fun v => ?_⟩
  simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.comp_apply, LinearMap.smul_apply,
    LinearMap.add_apply, LinearMap.mulRight_apply, LinearMap.mulLeft_apply,
    Matrix.entryLinearMap_apply, handbagMat, photonChainMat, Matrix.smul_apply, Matrix.add_apply,
    smul_eq_mul]
  ring

/-- The two legs of a handbag. -/
private abbrev hbLegs (f : Fin nf) : List (FieldKind nf × Bool) :=
  [(.quark f, true), (.antiquark f, false)]

/-- **[R.15a.3.p2j.h112]** Both legs of a handbag at `![m, m]` carry `m`. -/
theorem handbag_ks_apply (f : Fin nf) (m : LC) (j : Fin (hbLegs f).length) :
    (![m, m] : Fin 2 → LC) j = m := by
  fin_cases j <;> rfl

/-- **[R.15a.3.p2m.h82]** The two-leg interior condition depends on the cut sides and momenta. -/
theorem interiorConserving_two_leg_handbag (T : TargetSubgraph nf) (l r : FieldKind nf) (m : LC) {δ : ℝ}
    (h1 : δ ≤ m.plus / T.Pplus) (h2 : m.plus / T.Pplus ≤ 1 - δ) (hm : 0 < m.plus) :
    T.InteriorConserving δ ([(l, true), (r, false)] : List (FieldKind nf × Bool)) ![m, m] := by
  have hP := T.Pplus_pos
  have ht : (Finset.univ.filter fun j : Fin ([(l, true), (r, false)] : List (FieldKind nf × Bool)).length => (([(l, true), (r, false)] : List (FieldKind nf × Bool)).get j).2 = true) =
      {⟨0, by simp⟩} := by
    ext j; fin_cases j <;> simp (config := {decide := true}) [Fin.ext_iff]
  have hf : (Finset.univ.filter fun j : Fin ([(l, true), (r, false)] : List (FieldKind nf × Bool)).length => (([(l, true), (r, false)] : List (FieldKind nf × Bool)).get j).2 = false) =
      {⟨1, by simp⟩} := by
    ext j; fin_cases j <;> simp (config := {decide := true}) [Fin.ext_iff]
  have hks : ∀ j : Fin 2, (![m, m] : Fin 2 → LC) j = m := by
    intro j
    fin_cases j <;> rfl
  unfold TargetSubgraph.InteriorConserving
  simp only [hks, ht, hf, Finset.sum_singleton]
  refine ⟨h1, h2, fun _ => ⟨?_, ?_⟩, trivial, trivial, trivial⟩
  · rw [abs_of_pos hm]
    exact (le_div_iff₀ hP).1 h1
  · rw [abs_of_pos hm]
    exact (div_le_iff₀ hP).1 h2

/-- **[R.15a.3.p2j.h113] Interior handbag configurations**: `![m, m]` is interior and momentum
conserving at margin `δ` if `δ ≤ m⁺/P⁺ ≤ 1 − δ`. -/
theorem interiorConserving_handbag (T : TargetSubgraph nf) (f : Fin nf) (m : LC) {δ : ℝ}
    (h1 : δ ≤ m.plus / T.Pplus) (h2 : m.plus / T.Pplus ≤ 1 - δ) (hm : 0 < m.plus) :
    T.InteriorConserving δ (hbLegs f) ![m, m] :=
  interiorConserving_two_leg_handbag T (.quark f) (.antiquark f) m h1 h2 hm

/-- **[R.15a.3.p2j.h114] [H3] decay at a handbag configuration**: for each colour/Dirac label a
constant `C` with `(|m⁺/P⁺|^{1−η})² ‖amp‖ ≤ C (b^{−3/2})²`, `b = 1 + (|m²| + ‖m_T‖²)/m_T²`. -/
theorem exists_handbagAmp_bound (k : Kin nf) (hT : k.T.CollinearScaling) (f : Fin nf) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ ∀ x : Fin 3 × Fin 4 × Fin 4, ∃ C : ℝ, ∀ m : LC,
      (|m.plus / k.T.Pplus| ^ (1 - η)) ^ 2 * ‖handbagAmp k f m m x‖ ≤
        C * ((1 + (|LC.dot m m| + ‖m.perp‖ ^ 2) / k.T.m ^ 2) ^ (-(3 / 2 : ℝ))) ^ 2 := by
  obtain ⟨η, N₀, h0, h1, h2, hdec⟩ := hT.decayMargin.uniform
  refine ⟨η, h0, h1, fun x => ?_⟩
  obtain ⟨C, -, hC⟩ := hdec (hbLegs f)
    (Fin.cons x.2.1 (Fin.cons x.2.2 finZeroElim)) (Fin.cons x.1 (Fin.cons x.1 finZeroElim)) (3 / 2) h2.le
  refine ⟨C, fun m => ?_⟩
  have h := hC ![m, m]
  simp only [TargetSubgraph.decayWeight, handbag_ks_apply, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, List.length_cons, List.length_nil] at h
  exact h

/-- **[R.15a.3.p2j.h115]** Light-cone components of the target-leg momentum [R.15a.3.p2j.h77]
for `q_T = 0`. -/
theorem legMom_comps (q : LC) (hq : q.perp = 0) (p : LF.Momentum) :
    (legMom q p).plus = p.1 - q.plus ∧ (legMom q p).minus = LF.onShellMinus p.1 p.2 - q.minus ∧
      (legMom q p).perp = p.2 := by
  simp [legMom, lcAdd, lcZsmul, LF.onShell, hq, sub_eq_add_neg]

/-- **[R.15a.3.p2j.h116]** The virtuality of the target leg: for `p⁺ > 0`, `q_T = 0`,
`k² = (−q⁺) ‖p_T‖²/p⁺ − 2 (p⁺ − q⁺) q⁻`. -/
theorem dot_legMom (q : LC) (hq : q.perp = 0) (p : LF.Momentum) (hp : 0 < p.1) :
    LC.dot (legMom q p) (legMom q p) =
      -q.plus * (‖p.2‖ ^ 2 / p.1) - 2 * (p.1 - q.plus) * q.minus := by
  obtain ⟨h1, h2, h3⟩ := legMom_comps q hq p
  rw [LC.dot, h1, h2, h3, real_inner_self_eq_norm_sq, LF.onShellMinus]
  field_simp
  ring

/-- **[R.15a.3.p2j.h117]** A hyperplane of fixed plus component is Lebesgue-null. -/
theorem volume_plus_eq (a : ℝ) : volume {p : LF.Momentum | p.1 = a} = 0 := by
  have e : {p : LF.Momentum | p.1 = a} = {a} ×ˢ Set.univ := by ext p; simp
  rw [e, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]

/-- **[R.15a.3.p2j.h118]** The photon vector of the on-shell momentum is continuous at
`p⁺ ≠ 0`. -/
theorem continuousAt_cvec_onShell (p0 : LF.Momentum) (hp : p0.1 ≠ 0) :
    ContinuousAt (fun p : LF.Momentum => cvec (LF.onShell p)) p0 := by
  have hc : ∀ i, Continuous fun p : LF.Momentum => p.2 i := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp continuous_snd
  have hm : ContinuousAt (fun p : LF.Momentum => LF.onShellMinus p.1 p.2) p0 := by
    unfold LF.onShellMinus
    exact ((continuous_norm.comp continuous_snd).pow 2).continuousAt.div
      (continuousAt_const.mul continuousAt_fst) (mul_ne_zero two_ne_zero hp)
  refine continuousAt_pi.2 fun μ => ?_
  show ContinuousAt (fun p => DiracModel4.η μ * ((LC.toMink (LF.onShell p) μ : ℝ) : ℂ)) p0
  refine continuousAt_const.mul (Complex.continuous_ofReal.continuousAt.comp ?_)
  fin_cases μ
  · exact (continuousAt_fst.add hm).div_const _
  · exact (hc 0).continuousAt
  · exact (hc 1).continuousAt
  · exact (continuousAt_fst.sub hm).div_const _

set_option maxHeartbeats 1000000 in
/-- **[R.15a.3.p2m.h81]** The one-cut handbag integral is integrable for a target contraction
with [H3] support, interior continuity and decay, and any linear Born numerator. -/
theorem integrable_handbag_cut (k : Kin nf)
    (amp : LC → (Fin 3 × Fin 4 × Fin 4) → ℂ)
    (φ : Fin 3 × Fin 4 × Fin 4 → (Fin 4 → ℂ) →L[ℂ] ℂ)
    (hA : k.q.plus < 0) (hqT : k.q.perp = 0)
    (hampSupp : ∀ m x, amp m x ≠ 0 → |m.plus| ≤ k.T.Pplus)
    (hampCont : ∀ (x : Fin 3 × Fin 4 × Fin 4) (p : LF.Momentum), 0 < p.1 → p.1 < k.T.Pplus - (-k.q.plus) →
      ContinuousAt (fun z => amp (legMom k.q z) x) p)
    (hampBound : ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧
      ∀ x, ∃ C : ℝ, ∀ m : LC,
        (|m.plus / k.T.Pplus| ^ (1 - η)) ^ 2 * ‖amp m x‖ ≤
          C * ((1 + (|LC.dot m m| + ‖m.perp‖ ^ 2) / k.T.m ^ 2) ^ (-(3 / 2 : ℝ))) ^ 2) :
    Integrable (fun p : LF.Momentum => (LF.cutFactor p.1 : ℂ) *
      ∑ x, amp (legMom k.q p) x * φ x (cvec (LF.onShell p))) := by
  let val := fun p : LF.Momentum => (LF.cutFactor p.1 : ℂ) *
    ∑ x, amp (legMom k.q p) x * φ x (cvec (LF.onShell p))
  change Integrable val
  set P := k.T.Pplus with hPdef
  set A := -k.q.plus with hAdef
  have hP : 0 < P := k.T.Pplus_pos
  have hA0 : 0 < A := by rw [hAdef]; linarith
  set a := P - A with hadef
  set U : Set LF.Momentum := {p | 0 < p.1 ∧ p.1 < a} with hUdef
  have hUo : IsOpen U := by
    have : IsOpen ({p : LF.Momentum | 0 < p.1} ∩ {p | p.1 < a}) :=
      (isOpen_lt continuous_const continuous_fst).inter (isOpen_lt continuous_fst continuous_const)
    exact this
  have hUm : MeasurableSet U := hUo.measurableSet
  have hmp : ∀ p, (legMom k.q p).plus = p.1 + A := fun p => by
    rw [(legMom_comps k.q hqT p).1, hAdef]; ring
  -- zero outside `U` (up to the null hyperplane `p⁺ = a`)
  have hzero : ∀ p, p.1 ≠ a → p ∉ U → val p = 0 := by
    intro p hpa hpU
    by_cases h0 : 0 < p.1
    · have hgt : a < p.1 := by
        rcases lt_or_gt_of_ne hpa with h | h
        · exact absurd ⟨h0, h⟩ hpU
        · exact h
      unfold val
      refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun x _ => ?_)
      refine mul_eq_zero_of_left ?_ _
      by_contra hne
      have hs := hampSupp _ x hne
      rw [hmp, abs_of_pos (by linarith)] at hs
      linarith
    · simp [val, LF.cutFactor, h0]
  have hae : U.indicator (val) =ᵐ[volume] val := by
    have hn : ∀ᵐ p : LF.Momentum, p.1 ≠ a := by
      rw [ae_iff]; simpa using volume_plus_eq a
    filter_upwards [hn] with p hp
    by_cases hpU : p ∈ U
    · exact Set.indicator_of_mem hpU _
    · simp only [Set.indicator, hpU, ↓reduceIte]
      exact (hzero p hp hpU).symm
  have hca : ∀ p ∈ U, ContinuousAt val p := by
    intro p0 hp0
    unfold val
    refine ContinuousAt.mul ?_ ?_
    · have hev : (fun p : LF.Momentum => ((Real.pi / p.1 : ℝ) : ℂ)) =ᶠ[𝓝 p0]
          fun p => (LF.cutFactor p.1 : ℂ) := by
        filter_upwards [continuousAt_const.eventually_lt continuousAt_fst hp0.1] with p hp
        simp [LF.cutFactor, hp]
      exact (Complex.continuous_ofReal.continuousAt.comp
        (continuousAt_const.div continuousAt_fst hp0.1.ne')).congr hev
    · refine tendsto_finsetSum _ fun x _ => ?_
      exact (hampCont x p0 hp0.1 (by linarith [hp0.2])).mul
        ((φ x).continuous.continuousAt.comp (continuousAt_cvec_onShell p0 hp0.1.ne'))
  have hcon : ContinuousOn (val) U := fun p hp => (hca p hp).continuousWithinAt
  have hmeas : AEStronglyMeasurable (val) (volume.restrict U) :=
    hcon.aestronglyMeasurable hUm
  -- the bound on `U`
  obtain ⟨η, hη0, hη1, hb⟩ := hampBound
  choose C hC using hb
  set μm := k.T.m with hμdef
  have hμ : 0 < μm := k.T.m_pos
  set B1 := 2 * P * |k.q.minus| with hB1def
  have hB1 : 0 ≤ B1 := mul_nonneg (mul_nonneg zero_le_two hP.le) (abs_nonneg _)
  set G := (1 + 2 * B1 / A) * (1 + 2 * μm ^ 2 / A) with hGdef
  have hG1 : 1 ≤ 1 + 2 * B1 / A := le_add_of_nonneg_right (div_nonneg (by linarith) hA0.le)
  have hG2 : 1 ≤ 1 + 2 * μm ^ 2 / A :=
    le_add_of_nonneg_right (div_nonneg (by positivity) hA0.le)
  have hG : 0 < G := mul_pos (by linarith) (by linarith)
  set ξ := (A / P) ^ (1 - η) with hξdef
  have hξ : 0 < ξ := Real.rpow_pos_of_pos (div_pos hA0 hP) _
  set K := Real.pi * (1 + a) * G ^ 3 / ξ ^ 2 * ∑ x, |C x| * ‖φ x‖ with hKdef
  have hbound : ∀ p ∈ U, ‖val p‖ ≤ K * lfDom a p := by
    intro p hp
    obtain ⟨hs, hsa⟩ := hp
    have hu : 0 ≤ ‖p.2‖ ^ 2 / p.1 := div_nonneg (sq_nonneg _) hs.le
    set s := p.1 with hsdef
    set v := p.2 with hvdef
    set u := ‖v‖ ^ 2 / s with hudef
    have h1u : 0 < 1 + u := by linarith
    have hs0 : s ≠ 0 := hs.ne'
    have h1u0 : 1 + u ≠ 0 := h1u.ne'
    have hξ0 : ξ ≠ 0 := hξ.ne'
    have hcut : ‖(LF.cutFactor s : ℂ)‖ = Real.pi / s := by
      have e : LF.cutFactor s = Real.pi / s := by simp [LF.cutFactor, hs]
      rw [e, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (div_pos Real.pi_pos hs)]
    have hdom : lfDom a p = s⁻¹ * ((1 + u) ^ 2)⁻¹ := by
      have hsq := Real.sqrt_pos.2 hs
      have e : ‖(Real.sqrt s)⁻¹ • v‖ ^ 2 = u := by
        rw [norm_smul, mul_pow, Real.norm_eq_abs, abs_inv, abs_of_pos hsq, inv_pow,
          Real.sq_sqrt hs.le, hudef]
        ring
      rw [lfDom, ← hsdef, ← hvdef, Set.indicator_of_mem (show s ∈ Set.Ioc 0 a from ⟨hs, hsa.le⟩), e,
        show (-(4 : ℝ) / 2) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg h1u.le, Real.rpow_natCast]
    have hcv : ‖cvec (LF.onShell p)‖ ≤ (1 + a) * (1 + u) := by
      refine (norm_cvec_le _).trans ?_
      have hv : ‖v‖ ≤ 1 + s * u := by
        have : s * u = ‖v‖ ^ 2 := by rw [hudef, mul_div_assoc']; exact mul_div_cancel_left₀ _ hs0
        nlinarith [sq_nonneg (‖v‖ - 1), norm_nonneg v]
      have e2 : |LF.onShellMinus s v| = u / 2 := by
        rw [LF.onShellMinus, abs_of_nonneg (div_nonneg (sq_nonneg _) (by linarith)), hudef]
        ring
      change |s| + |LF.onShellMinus s v| + ‖v‖ ≤ (1 + a) * (1 + u)
      rw [abs_of_pos hs, e2]
      nlinarith [mul_le_mul_of_nonneg_right hsa.le hu]
    have hampb : ∀ x, ‖amp (legMom k.q p) x‖ ≤
        |C x| * G ^ 3 / ξ ^ 2 * ((1 + u) ^ 3)⁻¹ := by
      intro x
      have hmpl : (legMom k.q p).plus = s + A := hmp p
      set m := legMom k.q p with hmdef
      set b := 1 + (|LC.dot m m| + ‖m.perp‖ ^ 2) / μm ^ 2 with hbdef
      have hb1 : 1 ≤ b := le_add_of_nonneg_right (by positivity)
      have hb0 : 0 < b := by linarith
      have hdot : LC.dot m m = A * u - 2 * (s + A) * k.q.minus := by
        rw [hmdef, dot_legMom k.q hqT p hs, hAdef]; ring
      have hGb : 1 + u ≤ G * b := by
        refine one_add_le_of_decay hA0 hμ hu (B := 2 * (s + A) * k.q.minus) ?_ ?_
        · rw [abs_mul, abs_mul, abs_two, abs_of_pos (by linarith : (0 : ℝ) < s + A)]
          have := abs_nonneg k.q.minus
          nlinarith
        · rw [← hdot]
          have : |LC.dot m m| / μm ^ 2 ≤ (|LC.dot m m| + ‖m.perp‖ ^ 2) / μm ^ 2 :=
            div_le_div_of_nonneg_right (le_add_of_nonneg_right (sq_nonneg _)) (by positivity)
          linarith
      have hw : (b ^ (-(3 / 2 : ℝ))) ^ 2 = (b ^ 3)⁻¹ := by
        rw [sq, ← Real.rpow_add hb0, show -(3 / 2 : ℝ) + -(3 / 2) = -((3 : ℕ) : ℝ) by norm_num,
          Real.rpow_neg hb0.le, Real.rpow_natCast]
      have hb3 : (b ^ 3)⁻¹ ≤ G ^ 3 * ((1 + u) ^ 3)⁻¹ := by
        rw [← div_eq_mul_inv, le_div_iff₀ (pow_pos h1u 3)]
        calc (b ^ 3)⁻¹ * (1 + u) ^ 3 ≤ (b ^ 3)⁻¹ * (G * b) ^ 3 :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h1u.le hGb 3)
                (inv_nonneg.2 (pow_nonneg hb0.le 3))
          _ = G ^ 3 := by
              rw [mul_pow, ← mul_assoc, mul_comm _ (G ^ 3), mul_assoc,
                inv_mul_cancel₀ (pow_ne_zero 3 hb0.ne'), mul_one]
      have hξm : ξ ≤ |m.plus / P| ^ (1 - η) := by
        rw [hmpl, abs_of_pos (div_pos (by linarith) hP)]
        exact Real.rpow_le_rpow (div_pos hA0 hP).le
          (div_le_div_of_nonneg_right (by linarith) hP.le) (by linarith)
      have h := hC x m
      rw [hw] at h
      have hn := norm_nonneg (amp m x)
      have hξ2 : ξ ^ 2 ≤ (|m.plus / P| ^ (1 - η)) ^ 2 := pow_le_pow_left₀ hξ.le hξm 2
      calc ‖amp m x‖ = ξ ^ 2 * ‖amp m x‖ / ξ ^ 2 :=
            (mul_div_cancel_left₀ _ (pow_ne_zero 2 hξ0)).symm
        _ ≤ (|m.plus / P| ^ (1 - η)) ^ 2 * ‖amp m x‖ / ξ ^ 2 :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hξ2 hn) (sq_nonneg ξ)
        _ ≤ C x * (b ^ 3)⁻¹ / ξ ^ 2 := div_le_div_of_nonneg_right h (sq_nonneg ξ)
        _ ≤ |C x| * (G ^ 3 * ((1 + u) ^ 3)⁻¹) / ξ ^ 2 :=
            div_le_div_of_nonneg_right (mul_le_mul (le_abs_self _) hb3
              (inv_nonneg.2 (pow_nonneg hb0.le 3)) (abs_nonneg _)) (sq_nonneg ξ)
        _ = |C x| * G ^ 3 / ξ ^ 2 * ((1 + u) ^ 3)⁻¹ := by ring
    have hvalp : val p = (LF.cutFactor s : ℂ) * ∑ x : Fin 3 × Fin 4 × Fin 4,
        amp (legMom k.q p) x * φ x (cvec (LF.onShell p)) := by
      rfl
    rw [hvalp, norm_mul, hcut, hdom]
    calc Real.pi / s * ‖∑ x : Fin 3 × Fin 4 × Fin 4,
            amp (legMom k.q p) x * φ x (cvec (LF.onShell p))‖
        ≤ Real.pi / s * ∑ x : Fin 3 × Fin 4 × Fin 4,
            (|C x| * G ^ 3 / ξ ^ 2 * ((1 + u) ^ 3)⁻¹) * (‖φ x‖ * ((1 + a) * (1 + u))) := by
          refine mul_le_mul_of_nonneg_left ?_ (div_pos Real.pi_pos hs).le
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => ?_)
          rw [norm_mul]
          exact mul_le_mul (hampb x) (((φ x).le_opNorm _).trans
            (mul_le_mul_of_nonneg_left hcv (norm_nonneg _))) (norm_nonneg _)
            (le_trans (norm_nonneg _) (hampb x))
      _ = K * (s⁻¹ * ((1 + u) ^ 2)⁻¹) := by
          rw [hKdef, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun x _ => ?_
          field_simp
  have hOn : IntegrableOn (val) U :=
    Integrable.mono' ((integrable_lfDom a).const_mul K).integrableOn hmeas
      (ae_restrict_of_forall_mem hUm hbound)
  exact ((integrable_indicator_iff hUm).2 hOn).congr hae

set_option maxHeartbeats 1000000 in
/-- **[R.15a.3.p2m.h83]** Apply the one-cut integrability estimate to a target's two-leg
amplitude on opposite cut sides. The spin and colour labels may be chosen independently. -/
theorem integrable_target_handbag_cut (k : Kin nf) (hT : k.T.CollinearScaling)
    (l r : FieldKind nf)
    (spins : (Fin 3 × Fin 4 × Fin 4) → ∀ j : Fin 2,
      (([(l, true), (r, false)] : List (FieldKind nf × Bool)).get j).1.spinIdx)
    (colors : (Fin 3 × Fin 4 × Fin 4) → ∀ j : Fin 2,
      (([(l, true), (r, false)] : List (FieldKind nf × Bool)).get j).1.colorIdx)
    (φ : Fin 3 × Fin 4 × Fin 4 → (Fin 4 → ℂ) →L[ℂ] ℂ)
    (hA : k.q.plus < 0) (hqT : k.q.perp = 0) :
    Integrable (fun p : LF.Momentum => (LF.cutFactor p.1 : ℂ) * ∑ x,
      k.T.amp [(l, true), (r, false)] ![legMom k.q p, legMom k.q p] (spins x) (colors x) *
        φ x (cvec (LF.onShell p))) := by
  let legs := [(l, true), (r, false)]
  have hks : ∀ (m : LC) (j : Fin 2), (![m, m] : Fin 2 → LC) j = m := by
    intro m j
    fin_cases j <;> rfl
  refine integrable_handbag_cut k (fun m x => k.T.amp legs ![m, m] (spins x) (colors x))
    φ hA hqT ?_ ?_ ?_
  · intro m x hne
    simpa only [hks] using hT.leg_support _ _ _ _ hne ⟨0, Nat.zero_lt_succ _⟩
  · intro x p0 hpos hlt
    have hP := k.T.Pplus_pos
    have hmp : ∀ p, (legMom k.q p).plus = p.1 + (-k.q.plus) := fun p => by
      rw [(legMom_comps k.q hqT p).1]
      ring
    set t0 := (legMom k.q p0).plus / k.T.Pplus with ht0def
    have ht0 : 0 < t0 ∧ t0 < 1 := by
      rw [ht0def, hmp, lt_div_iff₀ hP, div_lt_one hP]
      exact ⟨by linarith [hpos], by linarith [hlt]⟩
    set δ := min t0 (1 - t0) / 2 with hδdef
    have hδ : 0 < δ := half_pos (lt_min ht0.1 (by linarith))
    have hδ1 : δ < t0 := by
      have := min_le_left t0 (1 - t0); rw [hδdef]; linarith
    have hδ2 : t0 < 1 - δ := by
      have := min_le_right t0 (1 - t0); rw [hδdef]; linarith
    have hct : ContinuousAt (fun p : LF.Momentum => (legMom k.q p).plus / k.T.Pplus) p0 := by
      simp only [hmp]; exact (continuousAt_fst.add continuousAt_const).div_const _
    refine continuousAt_amp_of_holder hT legs (spins x) (colors x)
      (fun p => ![legMom k.q p, legMom k.q p]) p0 ?_ hδ ?_
    · have hd : ContinuousAt (fun p : LF.Momentum => k.T.collinearDist (legs := legs)
          ![legMom k.q p, legMom k.q p] ![legMom k.q p0, legMom k.q p0]) p0 := by
        simp only [TargetSubgraph.collinearDist, hks, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, List.length_cons, List.length_nil,
          (legMom_comps k.q hqT _).1, (legMom_comps k.q hqT _).2.1,
          (legMom_comps k.q hqT _).2.2, LF.onShellMinus]
        have hm0 := k.T.m_pos.ne'
        have hm2 : k.T.m ^ 2 ≠ 0 := pow_ne_zero 2 hm0
        have hp1 := hpos.ne'
        have hp2 : 2 * p0.1 ≠ 0 := mul_ne_zero two_ne_zero hp1
        fun_prop (disch := assumption)
      have h0 : k.T.collinearDist (legs := legs) ![legMom k.q p0, legMom k.q p0]
          ![legMom k.q p0, legMom k.q p0] = 0 := by
        simp [TargetSubgraph.collinearDist]
      have := hd.tendsto
      rwa [h0] at this
    · have h1 := hct.eventually_lt continuousAt_const hδ2
      have h2 := continuousAt_const.eventually_lt hct hδ1
      have h3 : ∀ᶠ p in 𝓝 p0, 0 < p.1 :=
        continuousAt_const.eventually_lt continuousAt_fst hpos
      filter_upwards [h1, h2, h3] with p hp1 hp2 hp3
      exact interiorConserving_two_leg_handbag k.T l r _ hp2.le hp1.le (by rw [hmp]; linarith)
  · obtain ⟨η, N₀, h0, h1, h2, hdec⟩ := hT.decayMargin.uniform
    refine ⟨η, h0, h1, fun x => ?_⟩
    obtain ⟨C, -, hC⟩ := hdec legs (spins x) (colors x) (3 / 2) h2.le
    refine ⟨C, fun m => ?_⟩
    have h := hC ![m, m]
    simpa only [TargetSubgraph.decayWeight, hks, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, List.length_cons, List.length_nil, legs] using h

/-- **[R.15a.3.p2j.h119] Integrability of the `ctCurrent` handbag integrand**
[R.15a.3.p2j.h110] from [H3]: it vanishes outside `0 < p⁺ ≤ P⁺ + q⁺` up to a null set
(`leg_support`), is continuous inside (`holder`), and is dominated there by a multiple of
[R.15a.3.p2j.h105] (`decay` at power `3/2`, [R.15a.3.p2j.h108]). -/
theorem integrable_ctCurrentVal (k : Kin nf) (hT : k.T.CollinearScaling) (f : Fin nf) (d : ℂ)
    (hA : k.q.plus < 0) (hqT : k.q.perp = 0) : Integrable (ctCurrentVal k f d) := by
  -- the entries of the Born matrix
  obtain ⟨φ, hφ⟩ : ∃ φ : Fin 3 × Fin 4 × Fin 4 → (Fin 4 → ℂ) →L[ℂ] ℂ, ∀ x v,
      (((k.charge f : ℂ) ^ 2) • handbagMat k d v) x.2.2 x.2.1 = φ x (cvec v) :=
    ⟨fun x => (exists_handbagMat_entry k f d x.2.2 x.2.1).choose,
      fun x => (exists_handbagMat_entry k f d x.2.2 x.2.1).choose_spec⟩
  have hval : ctCurrentVal k f d = fun p => (LF.cutFactor p.1 : ℂ) *
      ∑ x : Fin 3 × Fin 4 × Fin 4,
        handbagAmp k f (legMom k.q p) (legMom k.q p) x * φ x (cvec (LF.onShell p)) := by
    funext p; simp only [ctCurrentVal, hφ]
  rw [hval]
  exact integrable_target_handbag_cut k hT (.quark f) (.antiquark f)
    (fun x => Fin.cons x.2.1 (Fin.cons x.2.2 finZeroElim))
    (fun x => Fin.cons x.1 (Fin.cons x.1 finZeroElim)) φ hA hqT

/-- **[R.15a.3.p2j.h120]** `−(−v) = v` for light-cone vectors. -/
theorem lcNeg_lcNeg_eq (v : LC) : lcNeg (lcNeg v) = v := by
  cases v; simp [lcNeg]

/-- **[R.15a.3.p2j.h121] Integrability under an affine change of variables** on one-point loop
spaces (integrable analogue of [R.15a.3.p2j.h69]): `ℓ ↦ G(s ℓ + w)`, `s ≠ 0`. -/
theorem integrable_comp_affine_loop {ι : Type*} [Fintype ι] (i0 : ι) (hi : ∀ i, i = i0)
    (G : LF.Momentum → ℂ) (hG : Integrable G) {s : ℝ} (hs : s ≠ 0) (w : LF.Momentum) :
    Integrable (fun ℓ : ι → LF.Momentum => G (s • ℓ i0 + w)) := by
  letI : Unique ι := ⟨⟨i0⟩, hi⟩
  have e : (inferInstance : Fintype ι) = Unique.fintype := Subsingleton.elim _ _
  subst e
  have h1 : Integrable (fun x : LF.Momentum => G (s • x + w)) := by
    rw [Measure.volume_eq_prod] at hG ⊢
    exact ((hG.comp_add_left w).comp_smul hs).congr (ae_of_all _ fun x => by simp only [add_comm])
  exact ((volume_preserving_funUnique ι LF.Momentum).integrable_comp_emb
    (MeasurableEquiv.funUnique ι LF.Momentum).measurableEmbedding).2 h1

/-- **[R.15a.3.p2j.h122] Integrability of the left `ctCurrent` value** [GE.E29] at `η = 0`:
by [R.15a.3.p2j.h63], [R.15a.3.p2j.h48] and [R.15a.3.p2j.h68] it is a constant times
[R.15a.3.p2j.h110] at the affine image [R.15a.3.p2j.h67] of the loop variable. -/
theorem integrable_termEvalDAt_ctCurrentLeft (f : Fin nf) (k : Kin nf) (hk : k.pdf = none)
    (hT : k.T.CollinearScaling) (hA : k.q.plus < 0) (hqT : k.q.perp = 0)
    (R' : MomentumRouting (ctCurrentLeft f)) (ε : ℂ) :
    Integrable (fun ℓ' => termEvalDAt (Term.base k R') false 0 0 ℓ' 0 ε)
      (pinMeasure (pinPlus (Term.base k R'))) := by
  have hj' := loop_eq_of_loops_one (Γ := ctCurrentLeft f) (by simp [FGraph.loops])
  set j0' : Fin (ctCurrentLeft f).g.loops := ⟨0, by simp [FGraph.loops]⟩
  obtain ⟨C1, C2, C3, C4⟩ := coeff_ctCurrentLeft f R'
  have haC : R'.loopCoeff 2 j0' = 1 ∨ R'.loopCoeff 2 j0' = -1 := by
    have := loopCoeff_eq_pm_one R' j0' 0 (loopCoeff_pm_ctCurrentLeft f R' j0')
    rwa [C3] at this
  have hval : ∀ ℓ', termEvalDAt (Term.base k R') false 0 0 ℓ' 0 ε =
      ((2 * Real.pi : ℂ) ^ (4 * (ctCurrentLeft f).g.loops))⁻¹ *
        (1 / ((Nat.factorial 3 : ℂ) * (Nat.factorial 6 : ℂ)) * (1 / (4 * Real.pi : ℂ))) *
        ctCurrentVal k f (4 - 2 * ε) (lfMom R' k.q 2 ℓ') := by
    intro ℓ'
    obtain ⟨m1, m2, m3⟩ := handbag_moms k R' 2 0 1 j0' (hj' · j0') (cutReps_ctHandbags f).1 haC
      ((eikCoord_ctHandbags f).1 R' j0') C1 C2 C3 C4 ℓ'
    rw [termEvalDAt_base_of_oneCut k R' 2 j0' (hj' · j0') (cutReps_ctHandbags f).1 haC
      ((eikCoord_ctHandbags f).1 R' j0') ℓ' 0 ε, preIntegrandD_ctCurrentLeft f k hk R' _ rfl]
    dsimp only
    rw [m1, m2, m3, lcNeg_lcNeg_eq]
    simp only [ctCurrentVal, legMom, lfMom]
    ring
  rw [pinMeasure_of_none _ (pinPlus_dis _ hk)]
  simp_rw [hval, lfMom_eq R' k.q 2 j0' (hj' · j0')]
  refine Integrable.const_mul ?_ _
  exact integrable_comp_affine_loop j0' (hj' · j0') _ (integrable_ctCurrentVal k hT f _ hA hqT)
    (by rcases haC with h | h <;> simp [h]) _

/-- **[R.15a.3.p2j.h123] Integrability of the right `ctCurrent` value** (as [h122]). -/
theorem integrable_termEvalDAt_ctCurrentRight (f : Fin nf) (k : Kin nf) (hk : k.pdf = none)
    (hT : k.T.CollinearScaling) (hA : k.q.plus < 0) (hqT : k.q.perp = 0)
    (R' : MomentumRouting (ctCurrentRight f)) (ε : ℂ) :
    Integrable (fun ℓ' => termEvalDAt (Term.base k R') false 0 0 ℓ' 0 ε)
      (pinMeasure (pinPlus (Term.base k R'))) := by
  have hj' := loop_eq_of_loops_one (Γ := ctCurrentRight f) (by simp [FGraph.loops])
  set j0' : Fin (ctCurrentRight f).g.loops := ⟨0, by simp [FGraph.loops]⟩
  obtain ⟨C1, C2, C3, C4⟩ := coeff_ctCurrentRight f R'
  have haC : R'.loopCoeff 2 j0' = 1 ∨ R'.loopCoeff 2 j0' = -1 := by
    have := loopCoeff_eq_pm_one R' j0' 0 (loopCoeff_pm_ctCurrentRight f R' j0')
    rwa [C3] at this
  have hval : ∀ ℓ', termEvalDAt (Term.base k R') false 0 0 ℓ' 0 ε =
      ((2 * Real.pi : ℂ) ^ (4 * (ctCurrentRight f).g.loops))⁻¹ *
        (1 / ((Nat.factorial 3 : ℂ) * (Nat.factorial 6 : ℂ)) * (1 / (4 * Real.pi : ℂ))) *
        ctCurrentVal k f (4 - 2 * ε) (lfMom R' k.q 2 ℓ') := by
    intro ℓ'
    obtain ⟨m1, m2, m3⟩ := handbag_moms k R' 2 0 1 j0' (hj' · j0') (cutReps_ctHandbags f).2.1 haC
      ((eikCoord_ctHandbags f).2.1 R' j0') C1 C2 C3 C4 ℓ'
    rw [termEvalDAt_base_of_oneCut k R' 2 j0' (hj' · j0') (cutReps_ctHandbags f).2.1 haC
      ((eikCoord_ctHandbags f).2.1 R' j0') ℓ' 0 ε, preIntegrandD_ctCurrentRight f k hk R' _ rfl]
    dsimp only
    rw [m1, m2, m3, lcNeg_lcNeg_eq]
    simp only [ctCurrentVal, legMom, lfMom]
    ring
  rw [pinMeasure_of_none _ (pinPlus_dis _ hk)]
  simp_rw [hval, lfMom_eq R' k.q 2 j0' (hj' · j0')]
  refine Integrable.const_mul ?_ _
  exact integrable_comp_affine_loop j0' (hj' · j0') _ (integrable_ctCurrentVal k hT f _ hA hqT)
    (by rcases haC with h | h <;> simp [h]) _

/-- **[R.15a.3.p2j.h124]** In the DIS frame [GE.3a], `q⁺ = −x_N P⁺ < 0` for `x > 0`. -/
theorem disKin_q_plus_neg {th : QCDTheory} (ct : CounterTerms th.nf)
    (T : TargetSubgraph th.nf) (i : StructFn) {x : ℝ} (Q μ : ℝ) (hx : 0 < x) :
    (disKin th ct T i x Q μ).q.plus < 0 := by
  have hxN : 0 < xNachtmann T.m x Q := by
    unfold xNachtmann
    positivity
  change -(xNachtmann T.m x Q * T.Pplus) < 0
  exact neg_neg_of_pos (mul_pos hxN T.Pplus_pos)

/-- **[R.15a.3.p2j.h125] The integrability input of [R.15a.3.p2j.h104]** for every `Q` and `ε`:
the `ctCurrent` values [GE.E29] at `η = 0` are integrable on both sides, for a target with [H3]
collinear scaling and `x > 0`. -/
theorem integrable_ctCurrent_dis {th : QCDTheory} (ct : CounterTerms th.nf)
    (T : TargetSubgraph th.nf) (hT : T.CollinearScaling) (f : Fin th.nf) (i : StructFn)
    {x : ℝ} (hx : 0 < x) (Q μ : ℝ) (ε : ℂ) :
    (∀ R' : MomentumRouting (ctCurrentLeft f), Integrable
        (fun ℓ' => termEvalDAt (Term.base (disKin th ct T i x Q μ) R') false 0 0 ℓ' 0 ε)
        (pinMeasure (pinPlus (Term.base (disKin th ct T i x Q μ) R')))) ∧
      (∀ R' : MomentumRouting (ctCurrentRight f), Integrable
        (fun ℓ' => termEvalDAt (Term.base (disKin th ct T i x Q μ) R') false 0 0 ℓ' 0 ε)
        (pinMeasure (pinPlus (Term.base (disKin th ct T i x Q μ) R')))) :=
  ⟨fun R' => integrable_termEvalDAt_ctCurrentLeft f _ rfl hT (disKin_q_plus_neg ct T i Q μ hx)
      rfl R' ε,
    fun R' => integrable_termEvalDAt_ctCurrentRight f _ rfl hT (disKin_q_plus_neg ct T i Q μ hx)
      rfl R' ε⟩

end CtGraphs

end DISFact
