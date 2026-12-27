import DISFact.Assembly.HardKernelRegionRealTrace

/-!
# [P4.h13.reg.c13] The region term `T_{T} Γ` of the struck line and of the interference cuts, `F₁` and `F₂`

On every labelling, and as class sum: the convolution of `disOneLoop …` of the graph with the bare tree PDF, times
`x` for `F₂` and `1` for `F₁` (`StructFn.weight x`). Analogue of [P4.h13.reg.c.ladder], [P4.h13.reg.c.sum] with the traces [P4.h13.reg.c12].
-/

namespace DISFact.RegionReal

open Complex Filter Set Topology MeasureTheory Chain _root_.DISFact.GE _root_.DISFact.PartonicEval
  _root_.DISFact.CtGraphs _root_.DISFact.OrderTwo _root_.DISFact.HardKernelReal _root_.DISFact.RegionLim

/-! ### The hard factors -/

section Hard

variable {P x qm : ℝ}

/-- **[P4.h13.reg.c13.h1]** The propagators at the point `(ξ, u)`. -/
theorem den_point (hP : 0 < P) (hq : 0 < qm) (hx : 0 < x) {ξ u : ℝ} (hξ : x < ξ) (hu : 0 < u) :
    denK (x * P) qm (ξ * P) (qm * u) ≠ 0 ∧ denR (x * P) qm (ξ * P) (qm * u) ≠ 0 ∧
      |denK (x * P) qm (ξ * P) (qm * u)| = 2 * (ξ - x) * P * qm ∧
      |denR (x * P) qm (ξ * P) (qm * u)| = 2 * ξ * P * qm * u := by
  have h1 := sub_pos.2 hξ
  have h2 := hx.trans hξ
  have e1 : denK (x * P) qm (ξ * P) (qm * u) = 2 * (ξ - x) * P * qm := by unfold denK; ring
  have e2 : denR (x * P) qm (ξ * P) (qm * u) = -(2 * ξ * P * qm * u) := by unfold denR; ring
  have p1 : 0 < 2 * (ξ - x) * P * qm := by positivity
  have p2 : 0 < 2 * ξ * P * qm * u := by positivity
  rw [e1, e2, abs_neg, abs_of_pos p1, abs_of_pos p2]
  exact ⟨p1.ne', (neg_neg_of_pos p2).ne, rfl, rfl⟩

/-- **[P4.h13.reg.c13.h2]** Continuity of the propagators and numerators. -/
theorem continuous_den (xP qm : ℝ) (ε : ℂ) : Continuous (Function.uncurry (denK xP qm)) ∧
    Continuous (Function.uncurry (denR xP qm)) ∧ Continuous (Function.uncurry (numS xP qm ε)) ∧
    Continuous (Function.uncurry (numO xP qm ε)) := by
  unfold Function.uncurry denK denR numS numO
  refine ⟨?_, ?_, ?_, ?_⟩ <;> fun_prop

/-- **[P4.h13.reg.c13.h3]** The bound for the numerator of the struck line. -/
theorem numS_bound (hP : 0 < P) (hq : 0 < qm) (hx : 0 < x) (ε : ℂ) {ξ u : ℝ} (hξ : ξ ∈ Ioo x 1)
    (hu : u ∈ Ioo (0 : ℝ) 1) : ‖numS (x * P) qm ε (ξ * P) (qm * u)‖ ≤ ‖16 * (1 - ε) ^ 2‖ / (4 * P) / ((ξ - x) * u) *
      (|denK (x * P) qm (ξ * P) (qm * u)| * |denK (x * P) qm (ξ * P) (qm * u)|) := by
  obtain ⟨-, -, e1, -⟩ := den_point hP hq hx hξ.1 hu.1
  have h1 := sub_pos.2 hξ.1
  have hu0 := hu.1
  rw [e1]
  unfold numS
  have h0 : 0 ≤ qm * u * (ξ * P - x * P) * qm := by
    rw [show qm * u * (ξ * P - x * P) * qm = qm * u * ((ξ - x) * P) * qm by ring]; positivity
  rw [norm_mul, norm_real, Real.norm_of_nonneg h0]
  have hc := norm_nonneg (16 * (1 - ε) ^ 2)
  generalize ‖16 * (1 - ε) ^ 2‖ = c at *
  have e : c / (4 * P) / ((ξ - x) * u) * (2 * (ξ - x) * P * qm * (2 * (ξ - x) * P * qm)) =
      c * ((ξ - x) * P * qm ^ 2 / u) := by field_simp; ring
  rw [e]
  refine mul_le_mul_of_nonneg_left ?_ hc
  rw [le_div_iff₀ hu0]
  have h2 : u * u ≤ 1 := by nlinarith [hu.2]
  have h3 : 0 ≤ (ξ - x) * P * qm ^ 2 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h2 h3]

/-- **[P4.h13.reg.c13.h4]** The bound for the numerator of the interference. -/
theorem numO_bound (hP : 0 < P) (hq : 0 < qm) (hx : 0 < x) (hx1 : x < 1) (ε : ℂ) {ξ u : ℝ} (hξ : ξ ∈ Ioo x 1)
    (hu : u ∈ Ioo (0 : ℝ) 1) : ‖numO (x * P) qm ε (ξ * P) (qm * u)‖ ≤
      ‖16 * (1 - ε)‖ * (1 + ‖ε‖) / (4 * x * P) / ((ξ - x) * u) *
      (|denK (x * P) qm (ξ * P) (qm * u)| * |denR (x * P) qm (ξ * P) (qm * u)|) := by
  obtain ⟨-, -, e1, e2⟩ := den_point hP hq hx hξ.1 hu.1
  have h1 := sub_pos.2 hξ.1
  have hu0 := hu.1
  have hu1 := sub_pos.2 hu.2
  have hξ0 := hx.trans hξ.1
  rw [e1, e2]
  unfold numO
  have a1 : x * P * (qm - qm * u) = P * qm * (x * (1 - u)) := by ring
  have a2 : qm * u * (ξ * P - x * P) = P * qm * (u * (ξ - x)) := by ring
  have b1 : x * (1 - u) ≤ 1 := by nlinarith
  have b2 : u * (ξ - x) ≤ 1 := by nlinarith [hu.2, hξ.2]
  have n1 : 0 ≤ P * qm * (x * (1 - u)) := by positivity
  have n2 : 0 ≤ P * qm * (u * (ξ - x)) := by positivity
  rw [a1, a2, norm_mul, norm_mul, norm_neg, norm_real, Real.norm_of_nonneg hq.le]
  have h2 : ‖((P * qm * (x * (1 - u)) : ℝ) : ℂ) + ε * ((P * qm * (u * (ξ - x)) : ℝ) : ℂ)‖ ≤
      P * qm * (1 + ‖ε‖) := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_real, norm_real, Real.norm_of_nonneg n1, Real.norm_of_nonneg n2]
    have hPq : 0 ≤ P * qm := by positivity
    have c1 := mul_le_mul_of_nonneg_left b1 hPq
    have c2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left b2 hPq) (norm_nonneg ε)
    linarith
  have hc := norm_nonneg (16 * (1 - ε))
  have hε := norm_nonneg ε
  generalize ‖16 * (1 - ε)‖ = c at *
  refine (mul_le_mul_of_nonneg_left h2 (by positivity)).trans ?_
  have e : c * (1 + ‖ε‖) / (4 * x * P) / ((ξ - x) * u) * (2 * (ξ - x) * P * qm * (2 * ξ * P * qm * u)) =
      c * qm * (P * qm * (1 + ‖ε‖)) * (ξ / x) := by field_simp; ring
  rw [e]
  exact le_mul_of_one_le_right (by positivity) ((one_le_div hx).2 hξ.1.le)

/-- **[P4.h13.reg.c13.a] The limit value of the hard factor of the struck line** is `c₂ u`. -/
theorem redH_struck (hP : 0 < P) (hq : 0 < qm) (hx : 0 < x) (C ε : ℂ) {z u : ℝ} (hz : z ∈ Ioo x 1)
    (hu : u ∈ Ioo (0 : ℝ) 1) :
    redH C (numS (x * P) qm ε) (denK (x * P) qm) (denK (x * P) qm) P x qm 0 (lpOf P x (x / z) u)
      (ttOf P x qm (x / z) u) = 0 / u + 0 + C * (4 * (1 - ε) ^ 2) * z / (x * P * (1 - z)) * u := by
  have hz0 := hx.trans hz.1
  have hξ : x < x / z := by rw [lt_div_iff₀ hz0]; nlinarith [hz.2]
  rw [redH_zero hP hq C _ _ _ hξ hu.1 hu.2]
  have e1 : x / z * P - x * P = x * P * (1 - z) / z := by field_simp
  unfold numS denK
  rw [e1]
  have hPC : (P : ℂ) ≠ 0 := by exact_mod_cast hP.ne'
  have hxC : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  have hzC : (z : ℂ) ≠ 0 := by exact_mod_cast hz0.ne'
  have hqC : (qm : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have hz1 : (1 - z : ℂ) ≠ 0 := by
    rw [show (1 - z : ℂ) = ((1 - z : ℝ) : ℂ) by push_cast; rfl]; exact_mod_cast (sub_pos.2 hz.2).ne'
  push_cast
  field_simp
  ring

/-- **[P4.h13.reg.c13.b] The limit value of the hard factor of the interference** is `c₀/u + c₁`, for both orders of
the propagators. -/
theorem redH_outer (hP : 0 < P) (hq : 0 < qm) (hx : 0 < x) (C ε : ℂ) {z u : ℝ} (hz : z ∈ Ioo x 1)
    (hu : u ∈ Ioo (0 : ℝ) 1) :
    redH C (numO (x * P) qm ε) (denR (x * P) qm) (denK (x * P) qm) P x qm 0 (lpOf P x (x / z) u)
      (ttOf P x qm (x / z) u) = C * (4 * (1 - ε)) * z ^ 2 / (x * P * (1 - z)) / u +
        C * (4 * (1 - ε)) * (ε * z * (1 - z) - z ^ 2) / (x * P * (1 - z)) + 0 * u ∧
    redH C (numO (x * P) qm ε) (denK (x * P) qm) (denR (x * P) qm) P x qm 0 (lpOf P x (x / z) u)
      (ttOf P x qm (x / z) u) = C * (4 * (1 - ε)) * z ^ 2 / (x * P * (1 - z)) / u +
        C * (4 * (1 - ε)) * (ε * z * (1 - z) - z ^ 2) / (x * P * (1 - z)) + 0 * u := by
  have hz0 := hx.trans hz.1
  have hξ : x < x / z := by rw [lt_div_iff₀ hz0]; nlinarith [hz.2]
  have e1 : x / z * P - x * P = x * P * (1 - z) / z := by field_simp
  have hPC : (P : ℂ) ≠ 0 := by exact_mod_cast hP.ne'
  have hxC : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  have hzC : (z : ℂ) ≠ 0 := by exact_mod_cast hz0.ne'
  have hqC : (qm : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have huC : (u : ℂ) ≠ 0 := by exact_mod_cast hu.1.ne'
  have hz1 : (1 - z : ℂ) ≠ 0 := by
    rw [show (1 - z : ℂ) = ((1 - z : ℝ) : ℂ) by push_cast; rfl]; exact_mod_cast (sub_pos.2 hz.2).ne'
  constructor <;> rw [redH_zero hP hq C _ _ _ hξ hu.1 hu.2] <;> unfold numO denK denR <;> rw [e1] <;> push_cast <;>
    field_simp <;> ring

end Hard

section Value

variable {th : QCDTheory}

/-- **[P4.h13.reg.c13.h5]** The common constant: `P⁺` times the coefficients is `realPre` times those of [P4.h13.v6.all], up to
the weights of [P4.h13.reg.c10.a]. -/
theorem redC_mul {i : StructFn} {ct : CounterTerms th.nf} {T : TargetSubgraph th.nf} {x Q μ : ℝ} (hx : 0 < x) (hQ : 0 < Q)
    (f : Fin th.nf) {ε : ℂ} (h1 : ‖ε‖ < 1) {z : ℝ} (hz : 0 < z) (c : ℂ) :
    x * (i.weight z : ℂ) *
        (T.Pplus * (redC (disKin th ct T i x Q μ) f T.Pplus x (Q ^ 2 / (2 * x * T.Pplus)) ε * c / (x * T.Pplus))) =
      (i.weight x : ℂ) * z * (realPre (th.charge f) * (photonA i z ε * (2 * c / z))) := by
  have hP := T.Pplus_pos
  have hsp := photonSplit_frame i (Q := Q) hP hx (qm := Q ^ 2 / (2 * x * T.Pplus)) (by positivity)
    (by field_simp) h1
  have hPC : (T.Pplus : ℂ) ≠ 0 := by exact_mod_cast hP.ne'
  have hxC : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  have hzC : (z : ℂ) ≠ 0 := by exact_mod_cast hz.ne'
  have hne : (1 - ε : ℂ) ≠ 0 := one_sub_ne_zero_of_norm h1
  unfold redC
  rw [show (disKin th ct T i x Q μ).Q = Q from rfl, show (disKin th ct T i x Q μ).i = i from rfl,
    show (disKin th ct T i x Q μ).charge f = th.charge f from rfl, hsp, photonA_eq, photonA_eq,
    show (2 - 2 * ε : ℂ) = 2 * (1 - ε) by ring]
  field_simp

/-- **[P4.h13.reg.c.struck.all] The region term `T_{T} Γ` of the struck line**, `F₁` and `F₂`, on every labelling: `StructFn.weight x` times the convolution
of the one-loop kernel `disOneLoop … (struckG f)` (which contains the labelling factor) with the bare tree PDF. -/
theorem evalD_struck_relabel_all (i : StructFn) {D : DimReg} (ren : MSbarScheme th D) (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf)
    (hT : T.CollinearScaling) {x Q μ : ℝ} (hx : 0 < x) (hx1 : x < 1) (hQ : 0 < Q) (hμ : 0 < μ) (μr : ℝ) (f : Fin th.nf)
    (σV : Equiv.Perm (Fin (struckG f).g.nV)) (σH : Equiv.Perm (Fin (struckG f).g.nH)) :
    targetTermD ct T i x Q μ ((struckG f).relabel σV σH) =ᶠ[𝓝[≠] 0] fun ε => (i.weight x : ℂ) *
      conv (disOneLoop th radialDimReg ct (.quark f) (struckG f) i Q μ ε) (ren.pdfBare T 0 (.quark f) μr ε) x := by
  have hP := T.Pplus_pos
  obtain ⟨k1, k2⟩ := factorKin_disKin_q_projectorP ct T i x Q μ
  set qm := Q ^ 2 / (2 * x * T.Pplus) with hqmd
  have hqm : 0 < qm := by positivity
  obtain ⟨t, k, j, a, s, h1, h2, h3, h4, G⟩ := exists_form_relabel (isDIS_real f).2.2.2 ct T (hq := 6) (hg := 8) rfl
    rfl (by decide) (by decide) rfl (by decide) (struckG_oneGluonChain f) rfl σV σH
    (exists_loopRoute_struck σV σH) fun {R k j} h l =>
      realForm_of_trace h (by decide) (disKin th ct T i x Q μ) rfl l k1 k2 (twoCutReal_struck h _ l)
        (insertions_struck f R _ rfl).2 (preIntegrandD_struck h _ rfl l)
        (N := numS (x * T.Pplus) qm) (A := denK (x * T.Pplus) qm) (B := denK (x * T.Pplus) qm)
        fun H η ε kh lp lm ρ w hε hk => trace_struck h _ l k2 H η ε kh lp lm ρ w hε hk
  rw [h1]
  refine termEvalDBare_real ren ct T hT hx hx1 hQ hμ μr f h2 h3 h4 G
    (h0 := fun ε ξ u => redH (redC (disKin th ct T i x Q μ) f T.Pplus x qm ε) (numS (x * T.Pplus) qm ε)
      (denK (x * T.Pplus) qm) (denK (x * T.Pplus) qm) T.Pplus x qm 0 (lpOf T.Pplus x ξ u) (ttOf T.Pplus x qm ξ u))
    (c0 := fun ε z => 0)
    (c1 := fun ε z => 0)
    (c2 := fun ε z => redC (disKin th ct T i x Q μ) f T.Pplus x qm ε * (4 * (1 - ε) ^ 2) * z / (x * T.Pplus * (1 - z)))
    (Eventually.of_forall fun ε => ⟨realHard_red hP hqm hx _ (continuous_den _ _ ε).2.2.1 (continuous_den _ _ ε).1
      (continuous_den _ _ ε).1 (fun ξ hξ u hu => ⟨(den_point hP hqm hx hξ.1 hu.1).1,
        (den_point hP hqm hx hξ.1 hu.1).1⟩) (M := ‖16 * (1 - ε) ^ 2‖ / (4 * T.Pplus))
      (fun ξ hξ u hu => numS_bound hP hqm hx ε hξ hu),
      fun z hz u hu => redH_struck hP hqm hx _ ε hz hu⟩)
    (polyFamily_real_all i th ct f hQ hμ).2.2.2
    (fun ε h0 h1 z hz => disOneLoop_struck_all th ct f hQ (hx.trans hz.1) hz.2 h0 h1 i) fun ε _ hε1 z hz => ?_
  have hPC : (T.Pplus : ℂ) ≠ 0 := by exact_mod_cast hP.ne'
  have hxC : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  have hne : (1 - ε : ℂ) ≠ 0 := one_sub_ne_zero_of_norm hε1
  have hzC : (z : ℂ) ≠ 0 := by exact_mod_cast (hx.trans hz.1).ne'
  have hz1 : (1 - z : ℂ) ≠ 0 := by
    rw [show (1 - z : ℂ) = ((1 - z : ℝ) : ℂ) by push_cast; rfl]; exact_mod_cast (sub_pos.2 hz.2).ne'
  refine ⟨by simp, by simp, ?_⟩
  have hm := redC_mul (i := i) (ct := ct) (T := T) (μ := μ) hx hQ f hε1 (hx.trans hz.1) (4 * (1 - ε) ^ 2 * z / (1 - z))
  refine (Eq.trans ?_ hm).trans ?_
  · rw [← hqmd]; field_simp
  · rw [show (z - 1 : ℂ) = -(1 - z) by ring]
    field_simp
    ring

/-- **[P4.h13.reg.c.struck] The region term `T_{T} Γ` of the struck line**, `F₂`, on every labelling: `x` times the convolution
of the one-loop kernel `disOneLoop … (struckG f)` (which contains the labelling factor) with the bare tree PDF. -/
theorem evalD_struck_relabel {D : DimReg} (ren : MSbarScheme th D) (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf)
    (hT : T.CollinearScaling) {x Q μ : ℝ} (hx : 0 < x) (hx1 : x < 1) (hQ : 0 < Q) (hμ : 0 < μ) (μr : ℝ) (f : Fin th.nf)
    (σV : Equiv.Perm (Fin (struckG f).g.nV)) (σH : Equiv.Perm (Fin (struckG f).g.nH)) :
    targetTermD ct T .F2 x Q μ ((struckG f).relabel σV σH) =ᶠ[𝓝[≠] 0] fun ε => (x : ℂ) *
      conv (disOneLoop th radialDimReg ct (.quark f) (struckG f) .F2 Q μ ε) (ren.pdfBare T 0 (.quark f) μr ε) x :=
  evalD_struck_relabel_all .F2 ren ct T hT hx hx1 hQ hμ μr f σV σH

/-- **[P4.h13.reg.c.struck.F1] The region term `T_{T} Γ` of the struck line**, `F₁`, on every labelling: the convolution
of the one-loop kernel `disOneLoop … (struckG f)` (which contains the labelling factor) with the bare tree PDF. -/
theorem evalD_struck_relabel_F1 {D : DimReg} (ren : MSbarScheme th D) (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf)
    (hT : T.CollinearScaling) {x Q μ : ℝ} (hx : 0 < x) (hx1 : x < 1) (hQ : 0 < Q) (hμ : 0 < μ) (μr : ℝ) (f : Fin th.nf)
    (σV : Equiv.Perm (Fin (struckG f).g.nV)) (σH : Equiv.Perm (Fin (struckG f).g.nH)) :
    targetTermD ct T .F1 x Q μ ((struckG f).relabel σV σH) =ᶠ[𝓝[≠] 0] fun ε =>
      conv (disOneLoop th radialDimReg ct (.quark f) (struckG f) .F1 Q μ ε) (ren.pdfBare T 0 (.quark f) μr ε) x := by
  simpa only [StructFn.weight, ofReal_one, one_mul] using evalD_struck_relabel_all .F1 ren ct T hT hx hx1 hQ hμ μr f σV σH

/-- **[P4.h13.reg.c.struck.sum] The class sum** of the region terms `T_{T} Γ` over the labellings of the struck line. -/
theorem sum_targetTermD_struck {D : DimReg} (ren : MSbarScheme th D) (ct : CounterTerms th.nf)
    (T : TargetSubgraph th.nf) (hT : T.CollinearScaling) {x Q μ : ℝ} (hx : 0 < x) (hx1 : x < 1) (hQ : 0 < Q)
    (hμ : 0 < μ) (μr : ℝ) (f : Fin th.nf) :
    (fun ε => ∑ Γ ∈ labellings (struckG f), targetTermD ct T .F2 x Q μ Γ ε) =ᶠ[𝓝[≠] 0] fun ε =>
      ((Nat.factorial 5 * Nat.factorial 12 : ℕ) : ℂ) * ((x : ℂ) *
        conv (disOneLoop th radialDimReg ct (.quark f) (struckG f) .F2 Q μ ε) (ren.pdfBare T 0 (.quark f) μr ε) x) :=
  sum_targetTermD_of_relabel (card_labellings_real f).2.2.2 fun σV σH =>
    evalD_struck_relabel ren ct T hT hx hx1 hQ hμ μr f σV σH

/-- **[P4.h13.reg.c.struck.sum.F1] The class sum** of the region terms `T_{T} Γ` over the labellings of the struck line, `F₁`. -/
theorem sum_targetTermD_struck_F1 {D : DimReg} (ren : MSbarScheme th D) (ct : CounterTerms th.nf)
    (T : TargetSubgraph th.nf) (hT : T.CollinearScaling) {x Q μ : ℝ} (hx : 0 < x) (hx1 : x < 1) (hQ : 0 < Q)
    (hμ : 0 < μ) (μr : ℝ) (f : Fin th.nf) :
    (fun ε => ∑ Γ ∈ labellings (struckG f), targetTermD ct T .F1 x Q μ Γ ε) =ᶠ[𝓝[≠] 0] fun ε =>
      ((Nat.factorial 5 * Nat.factorial 12 : ℕ) : ℂ) *
        conv (disOneLoop th radialDimReg ct (.quark f) (struckG f) .F1 Q μ ε) (ren.pdfBare T 0 (.quark f) μr ε) x :=
  sum_targetTermD_of_relabel (card_labellings_real f).2.2.2 fun σV σH =>
    evalD_struck_relabel_F1 ren ct T hT hx hx1 hQ hμ μr f σV σH

/-- **[P4.h13.reg.c.outerLeft.all] The region term `T_{T} Γ` of the interference, gluon from the left target leg**, `F₁` and `F₂`, on every labelling: `StructFn.weight x` times the convolution
of the one-loop kernel `disOneLoop … (outerLeftG f)` (which contains the labelling factor) with the bare tree PDF. -/
theorem evalD_outerLeft_relabel_all (i : StructFn) {D : DimReg} (ren : MSbarScheme th D) (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf)
    (hT : T.CollinearScaling) {x Q μ : ℝ} (hx : 0 < x) (hx1 : x < 1) (hQ : 0 < Q) (hμ : 0 < μ) (μr : ℝ) (f : Fin th.nf)
    (σV : Equiv.Perm (Fin (outerLeftG f).g.nV)) (σH : Equiv.Perm (Fin (outerLeftG f).g.nH)) :
    targetTermD ct T i x Q μ ((outerLeftG f).relabel σV σH) =ᶠ[𝓝[≠] 0] fun ε => (i.weight x : ℂ) *
      conv (disOneLoop th radialDimReg ct (.quark f) (outerLeftG f) i Q μ ε) (ren.pdfBare T 0 (.quark f) μr ε) x := by
  have hP := T.Pplus_pos
  obtain ⟨k1, k2⟩ := factorKin_disKin_q_projectorP ct T i x Q μ
  set qm := Q ^ 2 / (2 * x * T.Pplus) with hqmd
  have hqm : 0 < qm := by positivity
  obtain ⟨t, k, j, a, s, h1, h2, h3, h4, G⟩ := exists_form_relabel (isDIS_real f).2.1 ct T (hq := 2) (hg := 8) rfl
    rfl (by decide) (by decide) rfl (by decide) (outerLeftG_oneGluonChain f) rfl σV σH
    (exists_loopRoute_outerLeft σV σH) fun {R k j} h l =>
      realForm_of_trace h (by decide) (disKin th ct T i x Q μ) rfl l k1 k2 (twoCutReal_outerLeft h _ l)
        (insertions_outerLeft f R _ rfl).2 (preIntegrandD_outerLeft h _ rfl l)
        (N := numO (x * T.Pplus) qm) (A := denR (x * T.Pplus) qm) (B := denK (x * T.Pplus) qm)
        fun H η ε kh lp lm ρ w hε hk => trace_outerLeft h _ l k2 H η ε kh lp lm ρ w hε hk
  rw [h1]
  refine termEvalDBare_real ren ct T hT hx hx1 hQ hμ μr f h2 h3 h4 G
    (h0 := fun ε ξ u => redH (redC (disKin th ct T i x Q μ) f T.Pplus x qm ε) (numO (x * T.Pplus) qm ε)
      (denR (x * T.Pplus) qm) (denK (x * T.Pplus) qm) T.Pplus x qm 0 (lpOf T.Pplus x ξ u) (ttOf T.Pplus x qm ξ u))
    (c0 := fun ε z => redC (disKin th ct T i x Q μ) f T.Pplus x qm ε * (4 * (1 - ε)) * z ^ 2 / (x * T.Pplus * (1 - z)))
    (c1 := fun ε z => redC (disKin th ct T i x Q μ) f T.Pplus x qm ε * (4 * (1 - ε)) * (ε * z * (1 - z) - z ^ 2) / (x * T.Pplus * (1 - z)))
    (c2 := fun ε z => 0)
    (Eventually.of_forall fun ε => ⟨realHard_red hP hqm hx _ (continuous_den _ _ ε).2.2.2 (continuous_den _ _ ε).2.1
      (continuous_den _ _ ε).1 (fun ξ hξ u hu => ⟨(den_point hP hqm hx hξ.1 hu.1).2.1,
        (den_point hP hqm hx hξ.1 hu.1).1⟩) (M := ‖16 * (1 - ε)‖ * (1 + ‖ε‖) / (4 * x * T.Pplus))
      (fun ξ hξ u hu => (numO_bound hP hqm hx hx1 ε hξ hu).trans_eq (by rw [mul_comm |denK _ _ _ _|])),
      fun z hz u hu => (redH_outer hP hqm hx _ ε hz hu).1⟩)
    (polyFamily_real_all i th ct f hQ hμ).2.1
    (fun ε h0 h1 z hz => disOneLoop_outerLeft_all th ct f hQ (hx.trans hz.1) hz.2 h0 h1 i) fun ε _ hε1 z hz => ?_
  have hPC : (T.Pplus : ℂ) ≠ 0 := by exact_mod_cast hP.ne'
  have hxC : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  have hne : (1 - ε : ℂ) ≠ 0 := one_sub_ne_zero_of_norm hε1
  have hzC : (z : ℂ) ≠ 0 := by exact_mod_cast (hx.trans hz.1).ne'
  have hz1 : (1 - z : ℂ) ≠ 0 := by
    rw [show (1 - z : ℂ) = ((1 - z : ℝ) : ℂ) by push_cast; rfl]; exact_mod_cast (sub_pos.2 hz.2).ne'
  have hm0 := redC_mul (i := i) (ct := ct) (T := T) (μ := μ) hx hQ f hε1 (hx.trans hz.1) (4 * (1 - ε) * z ^ 2 / (1 - z))
  have hm1 := redC_mul (i := i) (ct := ct) (T := T) (μ := μ) hx hQ f hε1 (hx.trans hz.1)
    (4 * (1 - ε) * (ε * z * (1 - z) - z ^ 2) / (1 - z))
  refine ⟨(Eq.trans ?_ hm0).trans ?_, (Eq.trans ?_ hm1).trans ?_, by simp⟩
  · rw [← hqmd]; field_simp
  · rw [show (z - 1 : ℂ) = -(1 - z) by ring]
    field_simp
    ring
  · rw [← hqmd]; field_simp
  · rw [show (z - 1 : ℂ) = -(1 - z) by ring]
    field_simp
    ring

/-- **[P4.h13.reg.c.outerLeft] The region term `T_{T} Γ` of the interference, gluon from the left target leg**, `F₂`, on every labelling: `x` times the convolution
of the one-loop kernel `disOneLoop … (outerLeftG f)` (which contains the labelling factor) with the bare tree PDF. -/
theorem evalD_outerLeft_relabel {D : DimReg} (ren : MSbarScheme th D) (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf)
    (hT : T.CollinearScaling) {x Q μ : ℝ} (hx : 0 < x) (hx1 : x < 1) (hQ : 0 < Q) (hμ : 0 < μ) (μr : ℝ) (f : Fin th.nf)
    (σV : Equiv.Perm (Fin (outerLeftG f).g.nV)) (σH : Equiv.Perm (Fin (outerLeftG f).g.nH)) :
    targetTermD ct T .F2 x Q μ ((outerLeftG f).relabel σV σH) =ᶠ[𝓝[≠] 0] fun ε => (x : ℂ) *
      conv (disOneLoop th radialDimReg ct (.quark f) (outerLeftG f) .F2 Q μ ε) (ren.pdfBare T 0 (.quark f) μr ε) x :=
  evalD_outerLeft_relabel_all .F2 ren ct T hT hx hx1 hQ hμ μr f σV σH

/-- **[P4.h13.reg.c.outerLeft.F1] The region term `T_{T} Γ` of the interference, gluon from the left target leg**, `F₁`, on every labelling: the convolution
of the one-loop kernel `disOneLoop … (outerLeftG f)` (which contains the labelling factor) with the bare tree PDF. -/
theorem evalD_outerLeft_relabel_F1 {D : DimReg} (ren : MSbarScheme th D) (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf)
    (hT : T.CollinearScaling) {x Q μ : ℝ} (hx : 0 < x) (hx1 : x < 1) (hQ : 0 < Q) (hμ : 0 < μ) (μr : ℝ) (f : Fin th.nf)
    (σV : Equiv.Perm (Fin (outerLeftG f).g.nV)) (σH : Equiv.Perm (Fin (outerLeftG f).g.nH)) :
    targetTermD ct T .F1 x Q μ ((outerLeftG f).relabel σV σH) =ᶠ[𝓝[≠] 0] fun ε =>
      conv (disOneLoop th radialDimReg ct (.quark f) (outerLeftG f) .F1 Q μ ε) (ren.pdfBare T 0 (.quark f) μr ε) x := by
  simpa only [StructFn.weight, ofReal_one, one_mul] using evalD_outerLeft_relabel_all .F1 ren ct T hT hx hx1 hQ hμ μr f σV σH

/-- **[P4.h13.reg.c.outerLeft.sum] The class sum** of the region terms `T_{T} Γ` over the labellings of the interference, gluon from the left target leg. -/
theorem sum_targetTermD_outerLeft {D : DimReg} (ren : MSbarScheme th D) (ct : CounterTerms th.nf)
    (T : TargetSubgraph th.nf) (hT : T.CollinearScaling) {x Q μ : ℝ} (hx : 0 < x) (hx1 : x < 1) (hQ : 0 < Q)
    (hμ : 0 < μ) (μr : ℝ) (f : Fin th.nf) :
    (fun ε => ∑ Γ ∈ labellings (outerLeftG f), targetTermD ct T .F2 x Q μ Γ ε) =ᶠ[𝓝[≠] 0] fun ε =>
      ((Nat.factorial 5 * Nat.factorial 12 : ℕ) : ℂ) * ((x : ℂ) *
        conv (disOneLoop th radialDimReg ct (.quark f) (outerLeftG f) .F2 Q μ ε) (ren.pdfBare T 0 (.quark f) μr ε) x) :=
  sum_targetTermD_of_relabel (card_labellings_real f).2.1 fun σV σH =>
    evalD_outerLeft_relabel ren ct T hT hx hx1 hQ hμ μr f σV σH

/-- **[P4.h13.reg.c.outerLeft.sum.F1] The class sum** of the region terms `T_{T} Γ` over the labellings of the interference, gluon from the left target leg, `F₁`. -/
theorem sum_targetTermD_outerLeft_F1 {D : DimReg} (ren : MSbarScheme th D) (ct : CounterTerms th.nf)
    (T : TargetSubgraph th.nf) (hT : T.CollinearScaling) {x Q μ : ℝ} (hx : 0 < x) (hx1 : x < 1) (hQ : 0 < Q)
    (hμ : 0 < μ) (μr : ℝ) (f : Fin th.nf) :
    (fun ε => ∑ Γ ∈ labellings (outerLeftG f), targetTermD ct T .F1 x Q μ Γ ε) =ᶠ[𝓝[≠] 0] fun ε =>
      ((Nat.factorial 5 * Nat.factorial 12 : ℕ) : ℂ) *
        conv (disOneLoop th radialDimReg ct (.quark f) (outerLeftG f) .F1 Q μ ε) (ren.pdfBare T 0 (.quark f) μr ε) x :=
  sum_targetTermD_of_relabel (card_labellings_real f).2.1 fun σV σH =>
    evalD_outerLeft_relabel_F1 ren ct T hT hx hx1 hQ hμ μr f σV σH

/-- **[P4.h13.reg.c.outerRight.all] The region term `T_{T} Γ` of the interference, gluon from the right target leg**, `F₁` and `F₂`, on every labelling: `StructFn.weight x` times the convolution
of the one-loop kernel `disOneLoop … (outerRightG f)` (which contains the labelling factor) with the bare tree PDF. -/
theorem evalD_outerRight_relabel_all (i : StructFn) {D : DimReg} (ren : MSbarScheme th D) (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf)
    (hT : T.CollinearScaling) {x Q μ : ℝ} (hx : 0 < x) (hx1 : x < 1) (hQ : 0 < Q) (hμ : 0 < μ) (μr : ℝ) (f : Fin th.nf)
    (σV : Equiv.Perm (Fin (outerRightG f).g.nV)) (σH : Equiv.Perm (Fin (outerRightG f).g.nH)) :
    targetTermD ct T i x Q μ ((outerRightG f).relabel σV σH) =ᶠ[𝓝[≠] 0] fun ε => (i.weight x : ℂ) *
      conv (disOneLoop th radialDimReg ct (.quark f) (outerRightG f) i Q μ ε) (ren.pdfBare T 0 (.quark f) μr ε) x := by
  have hP := T.Pplus_pos
  obtain ⟨k1, k2⟩ := factorKin_disKin_q_projectorP ct T i x Q μ
  set qm := Q ^ 2 / (2 * x * T.Pplus) with hqmd
  have hqm : 0 < qm := by positivity
  obtain ⟨t, k, j, a, s, h1, h2, h3, h4, G⟩ := exists_form_relabel (isDIS_real f).2.2.1 ct T (hq := 9) (hg := 11) rfl
    rfl (by decide) (by decide) rfl (by decide) (outerRightG_oneGluonChain f) rfl σV σH
    (exists_loopRoute_outerRight σV σH) fun {R k j} h l =>
      realForm_of_trace h (by decide) (disKin th ct T i x Q μ) rfl l k1 k2 (twoCutReal_outerRight h _ l)
        (insertions_outerRight f R _ rfl).2 (preIntegrandD_outerRight h _ rfl l)
        (N := numO (x * T.Pplus) qm) (A := denK (x * T.Pplus) qm) (B := denR (x * T.Pplus) qm)
        fun H η ε kh lp lm ρ w hε hk => trace_outerRight h _ l k2 H η ε kh lp lm ρ w hε hk
  rw [h1]
  refine termEvalDBare_real ren ct T hT hx hx1 hQ hμ μr f h2 h3 h4 G
    (h0 := fun ε ξ u => redH (redC (disKin th ct T i x Q μ) f T.Pplus x qm ε) (numO (x * T.Pplus) qm ε)
      (denK (x * T.Pplus) qm) (denR (x * T.Pplus) qm) T.Pplus x qm 0 (lpOf T.Pplus x ξ u) (ttOf T.Pplus x qm ξ u))
    (c0 := fun ε z => redC (disKin th ct T i x Q μ) f T.Pplus x qm ε * (4 * (1 - ε)) * z ^ 2 / (x * T.Pplus * (1 - z)))
    (c1 := fun ε z => redC (disKin th ct T i x Q μ) f T.Pplus x qm ε * (4 * (1 - ε)) * (ε * z * (1 - z) - z ^ 2) / (x * T.Pplus * (1 - z)))
    (c2 := fun ε z => 0)
    (Eventually.of_forall fun ε => ⟨realHard_red hP hqm hx _ (continuous_den _ _ ε).2.2.2 (continuous_den _ _ ε).1
      (continuous_den _ _ ε).2.1 (fun ξ hξ u hu => ⟨(den_point hP hqm hx hξ.1 hu.1).1,
        (den_point hP hqm hx hξ.1 hu.1).2.1⟩) (M := ‖16 * (1 - ε)‖ * (1 + ‖ε‖) / (4 * x * T.Pplus))
      (fun ξ hξ u hu => numO_bound hP hqm hx hx1 ε hξ hu),
      fun z hz u hu => (redH_outer hP hqm hx _ ε hz hu).2⟩)
    (polyFamily_real_all i th ct f hQ hμ).2.2.1
    (fun ε h0 h1 z hz => disOneLoop_outerRight_all th ct f hQ (hx.trans hz.1) hz.2 h0 h1 i) fun ε _ hε1 z hz => ?_
  have hPC : (T.Pplus : ℂ) ≠ 0 := by exact_mod_cast hP.ne'
  have hxC : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  have hne : (1 - ε : ℂ) ≠ 0 := one_sub_ne_zero_of_norm hε1
  have hzC : (z : ℂ) ≠ 0 := by exact_mod_cast (hx.trans hz.1).ne'
  have hz1 : (1 - z : ℂ) ≠ 0 := by
    rw [show (1 - z : ℂ) = ((1 - z : ℝ) : ℂ) by push_cast; rfl]; exact_mod_cast (sub_pos.2 hz.2).ne'
  have hm0 := redC_mul (i := i) (ct := ct) (T := T) (μ := μ) hx hQ f hε1 (hx.trans hz.1) (4 * (1 - ε) * z ^ 2 / (1 - z))
  have hm1 := redC_mul (i := i) (ct := ct) (T := T) (μ := μ) hx hQ f hε1 (hx.trans hz.1)
    (4 * (1 - ε) * (ε * z * (1 - z) - z ^ 2) / (1 - z))
  refine ⟨(Eq.trans ?_ hm0).trans ?_, (Eq.trans ?_ hm1).trans ?_, by simp⟩
  · rw [← hqmd]; field_simp
  · rw [show (z - 1 : ℂ) = -(1 - z) by ring]
    field_simp
    ring
  · rw [← hqmd]; field_simp
  · rw [show (z - 1 : ℂ) = -(1 - z) by ring]
    field_simp
    ring

/-- **[P4.h13.reg.c.outerRight] The region term `T_{T} Γ` of the interference, gluon from the right target leg**, `F₂`, on every labelling: `x` times the convolution
of the one-loop kernel `disOneLoop … (outerRightG f)` (which contains the labelling factor) with the bare tree PDF. -/
theorem evalD_outerRight_relabel {D : DimReg} (ren : MSbarScheme th D) (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf)
    (hT : T.CollinearScaling) {x Q μ : ℝ} (hx : 0 < x) (hx1 : x < 1) (hQ : 0 < Q) (hμ : 0 < μ) (μr : ℝ) (f : Fin th.nf)
    (σV : Equiv.Perm (Fin (outerRightG f).g.nV)) (σH : Equiv.Perm (Fin (outerRightG f).g.nH)) :
    targetTermD ct T .F2 x Q μ ((outerRightG f).relabel σV σH) =ᶠ[𝓝[≠] 0] fun ε => (x : ℂ) *
      conv (disOneLoop th radialDimReg ct (.quark f) (outerRightG f) .F2 Q μ ε) (ren.pdfBare T 0 (.quark f) μr ε) x :=
  evalD_outerRight_relabel_all .F2 ren ct T hT hx hx1 hQ hμ μr f σV σH

/-- **[P4.h13.reg.c.outerRight.F1] The region term `T_{T} Γ` of the interference, gluon from the right target leg**, `F₁`, on every labelling: the convolution
of the one-loop kernel `disOneLoop … (outerRightG f)` (which contains the labelling factor) with the bare tree PDF. -/
theorem evalD_outerRight_relabel_F1 {D : DimReg} (ren : MSbarScheme th D) (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf)
    (hT : T.CollinearScaling) {x Q μ : ℝ} (hx : 0 < x) (hx1 : x < 1) (hQ : 0 < Q) (hμ : 0 < μ) (μr : ℝ) (f : Fin th.nf)
    (σV : Equiv.Perm (Fin (outerRightG f).g.nV)) (σH : Equiv.Perm (Fin (outerRightG f).g.nH)) :
    targetTermD ct T .F1 x Q μ ((outerRightG f).relabel σV σH) =ᶠ[𝓝[≠] 0] fun ε =>
      conv (disOneLoop th radialDimReg ct (.quark f) (outerRightG f) .F1 Q μ ε) (ren.pdfBare T 0 (.quark f) μr ε) x := by
  simpa only [StructFn.weight, ofReal_one, one_mul] using evalD_outerRight_relabel_all .F1 ren ct T hT hx hx1 hQ hμ μr f σV σH

/-- **[P4.h13.reg.c.outerRight.sum] The class sum** of the region terms `T_{T} Γ` over the labellings of the interference, gluon from the right target leg. -/
theorem sum_targetTermD_outerRight {D : DimReg} (ren : MSbarScheme th D) (ct : CounterTerms th.nf)
    (T : TargetSubgraph th.nf) (hT : T.CollinearScaling) {x Q μ : ℝ} (hx : 0 < x) (hx1 : x < 1) (hQ : 0 < Q)
    (hμ : 0 < μ) (μr : ℝ) (f : Fin th.nf) :
    (fun ε => ∑ Γ ∈ labellings (outerRightG f), targetTermD ct T .F2 x Q μ Γ ε) =ᶠ[𝓝[≠] 0] fun ε =>
      ((Nat.factorial 5 * Nat.factorial 12 : ℕ) : ℂ) * ((x : ℂ) *
        conv (disOneLoop th radialDimReg ct (.quark f) (outerRightG f) .F2 Q μ ε) (ren.pdfBare T 0 (.quark f) μr ε) x) :=
  sum_targetTermD_of_relabel (card_labellings_real f).2.2.1 fun σV σH =>
    evalD_outerRight_relabel ren ct T hT hx hx1 hQ hμ μr f σV σH

/-- **[P4.h13.reg.c.outerRight.sum.F1] The class sum** of the region terms `T_{T} Γ` over the labellings of the interference, gluon from the right target leg, `F₁`. -/
theorem sum_targetTermD_outerRight_F1 {D : DimReg} (ren : MSbarScheme th D) (ct : CounterTerms th.nf)
    (T : TargetSubgraph th.nf) (hT : T.CollinearScaling) {x Q μ : ℝ} (hx : 0 < x) (hx1 : x < 1) (hQ : 0 < Q)
    (hμ : 0 < μ) (μr : ℝ) (f : Fin th.nf) :
    (fun ε => ∑ Γ ∈ labellings (outerRightG f), targetTermD ct T .F1 x Q μ Γ ε) =ᶠ[𝓝[≠] 0] fun ε =>
      ((Nat.factorial 5 * Nat.factorial 12 : ℕ) : ℂ) *
        conv (disOneLoop th radialDimReg ct (.quark f) (outerRightG f) .F1 Q μ ε) (ren.pdfBare T 0 (.quark f) μr ε) x :=
  sum_targetTermD_of_relabel (card_labellings_real f).2.2.1 fun σV σH =>
    evalD_outerRight_relabel_F1 ren ct T hT hx hx1 hQ hμ μr f σV σH

end Value

end DISFact.RegionReal
