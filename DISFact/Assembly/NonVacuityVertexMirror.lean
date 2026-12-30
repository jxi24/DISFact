import DISFact.Assembly.NonVacuityVertexMirrorVirt
import DISFact.Assembly.NonVacuityVertexPole

/-!
# [P5.V.1.X8] The second vertex order follows from the first

The exact cuts of the two orders are conjugate at conjugate `ε` [P5.V.1.X8.6f, X8.8]. The UV pole and the limit of the region terms
are real. So the condition [P5.V.1.X4.d10] on the first order gives that on the second one, with the conjugate limit.
-/

namespace DISFact.NonVac

open Complex Filter Set Topology MeasureTheory Asymptotics _root_.DISFact.GE _root_.DISFact.CtGraphs _root_.DISFact.RegionReal
  _root_.DISFact.HardKernelReal _root_.DISFact.PartonicEval _root_.DISFact.OrderTwo _root_.DISFact.DR NonVacuityPdf
  _root_.DISFact.CatEarsResidue
open scoped ComplexConjugate

/-! ### The region terms are real -/

/-- **[P5.V.1.X8.9a]** `G V^a` for a real base, conjugated: `V ≥ 0` where `G ≠ 0`. -/
theorem wP_conj {X z : ℝ} (hX : 0 ≤ X) (hz : 0 ≤ z) (ε : ℂ) (k : LF.Momentum) : wP X z (conj ε) k = conj (wP X z ε k) := by
  unfold wP
  by_cases hk : k.1 < 0
  · have hV : 0 ≤ wV X z k := by
      unfold wV
      nlinarith [mul_nonneg hz (sq_nonneg ‖k.2‖), mul_nonneg hX (neg_nonneg.2 hk.le)]
    rw [map_mul, conj_ofReal, conj_cpow_ofReal hV, map_neg]
  · have h0 : NonVacuityPdf.wG k = 0 := by
      unfold NonVacuityPdf.wG
      rw [show spacelikeCutoff k.1 = 0 by unfold spacelikeCutoff; rw [max_eq_left (by linarith), min_eq_right zero_le_one]]; ring
    rw [h0]; simp

/-- **[P5.V.1.X8.9a]** -/
theorem wI_conj {X : ℝ} (hX : 0 ≤ X) (ε : ℂ) : wI X (conj ε) = conj (wI X ε) := by
  unfold wI
  rw [← integral_conj]
  exact integral_congr_ae (.of_forall fun k => wP_conj hX zero_le_one ε k)

/-- **[P5.V.1.X8.9a]** -/
theorem conj_wF : conj wF = wF := by
  unfold wF
  rw [← integral_conj]
  simp only [conj_ofReal]

/-- **[P5.V.1.X8.9a]** -/
theorem subF_conj {X : ℝ} (hX : 0 < X) (ε : ℂ) (y : ℝ × LF.Momentum) : subF X (conj ε) y = conj (subF X ε y) := by
  unfold subF
  by_cases hy : y.1 ∈ Ioo X 1
  · rw [indicator_of_mem hy, indicator_of_mem hy]
    have hp : 0 < y.1 := hX.trans hy.1
    have h1 : 0 ≤ 1 - X / y.1 := sub_nonneg.2 ((div_le_one hp).2 hy.1.le)
    unfold wW
    rw [wP_conj hX.le (div_nonneg hX.le hp.le), wP_conj hX.le zero_le_one]
    simp only [map_mul, map_sub, conj_ofReal]
    rw [conj_cpow_ofReal h1]
    simp
  · rw [indicator_of_notMem hy, indicator_of_notMem hy, map_zero]

/-- **[P5.V.1.X8.9a]** -/
theorem subI_conj {X : ℝ} (hX : 0 < X) (ε : ℂ) : (∫ y, subF X (conj ε) y) = conj (∫ y, subF X ε y) := by
  rw [← integral_conj]
  exact integral_congr_ae (.of_forall fun y => subF_conj hX ε y)

/-- **[P5.V.1.X8.9b]** -/
theorem vtxW_conj {x : ℝ} (hx : 0 < x) (Q : ℝ) (ε : ℂ) :
    vtxW1 x Q (conj ε) = conj (vtxW1 x Q ε) ∧ vtxW2 x Q (conj ε) = conj (vtxW2 x Q ε) := by
  unfold vtxW1 vtxW2
  constructor <;>
  · rw [← integral_conj]
    refine setIntegral_congr_fun measurableSet_Ioo fun p hp => ?_
    have h : 0 ≤ Q ^ 2 * (p - x) / x := div_nonneg (mul_nonneg (sq_nonneg Q) (sub_nonneg.2 hp.1.le)) hx.le
    simp only [map_mul, conj_ofReal]
    rw [conj_cpow_ofReal h, map_neg]

/-- **[P5.V.1.X8.9b]** -/
theorem ladN_conj (e : ℝ) (ε : ℂ) : ladN e (conj ε) = conj (ladN e ε) := by
  have hl : loopNorm (conj ε) = conj (loopNorm ε) := by rw [← loopNorm_conj (conj ε), conj_conj]
  unfold ladN wN wL
  rw [hl]
  simp only [map_mul, map_inv₀, map_pow, map_div₀, conj_ofReal, map_natCast, map_ofNat]
  rw [conj_cpow_ofReal Real.pi_pos.le]
  simp

/-- **[P5.V.1.X8.9b]** -/
theorem conj_regCoef (i : StructFn) (x : ℝ) : conj (regCoef i x) = regCoef i x := by
  have h2 : conj (2 : ℂ) = 2 := map_ofNat _ 2
  cases i <;> simp [regCoef, h2]

/-- **[P5.V.1.X8.9c] The region terms are real:** conjugate values at conjugate `ε`. -/
theorem vtxReg_conj (e : ℝ) (i : StructFn) {x : ℝ} (hx : 0 < x) (hx1 : x < 1) (Q : ℝ) (ε : ℂ) :
    vtxReg e i x Q (conj ε) = conj (vtxReg e i x Q ε) := by
  have k2 : conj (2 : ℂ) = 2 := map_ofNat _ 2
  have g1 : Gamma (1 - conj ε) = conj (Gamma (1 - ε)) := by rw [← Gamma_conj]; simp
  have g2 : Gamma (1 - 2 * conj ε) = conj (Gamma (1 - 2 * ε)) := by rw [← Gamma_conj]; simp [k2]
  have g3 : Gamma (1 + conj ε) = conj (Gamma (1 + ε)) := by rw [← Gamma_conj]; simp
  have g4 : Gamma (2 - conj ε) = conj (Gamma (2 - ε)) := by rw [← Gamma_conj]; simp [k2]
  have g5 : Gamma (2 - 2 * conj ε) = conj (Gamma (2 - 2 * ε)) := by rw [← Gamma_conj]; simp [k2]
  have c1 : ((Q ^ 2 * (1 - x) / x : ℝ) : ℂ) ^ (-conj ε) = conj (((Q ^ 2 * (1 - x) / x : ℝ) : ℂ) ^ (-ε)) := by
    rw [conj_cpow_ofReal (div_nonneg (mul_nonneg (sq_nonneg Q) (sub_nonneg.2 hx1.le)) hx.le), map_neg]
  have c2 : ((1 - x : ℝ) : ℂ) ^ (-conj ε) = conj (((1 - x : ℝ) : ℂ) ^ (-ε)) := by
    rw [conj_cpow_ofReal (sub_nonneg.2 hx1.le), map_neg]
  have c3 : ((Q ^ 2 : ℝ) : ℂ) ^ (-conj ε) = conj (((Q ^ 2 : ℝ) : ℂ) ^ (-ε)) := by
    rw [conj_cpow_ofReal (sq_nonneg Q), map_neg]
  have h1 : vtxT e i x Q (conj ε) = conj (vtxT e i x Q ε) := by
    unfold vtxT vtxI
    rw [(vtxW_conj hx Q ε).1, (vtxW_conj hx Q ε).2, ladN_conj, g1, g2, c1]
    simp only [map_mul, map_div₀, map_neg, map_sub, map_pow, map_one, map_ofNat, conj_wF, conj_regCoef, conj_ofReal]
  have h2 : vtxUR e i x (conj ε) = conj (vtxUR e i x ε) := by
    unfold vtxUR
    rw [subI_conj hx, wI_conj hx.le, ladN_conj, Gamma_conj, c2]
    simp only [map_mul, map_add, map_div₀, map_neg, conj_regCoef, conj_ofReal]
  have h3 : vtxV e i x Q (conj ε) = conj (vtxV e i x Q ε) := by
    unfold vtxV
    rw [ladN_conj, g1, g2, g3, c3]
    simp only [map_mul, map_add, map_div₀, map_neg, map_sub, map_pow, map_one, map_ofNat, conj_wF, conj_regCoef, conj_ofReal]
  have h4 : vtxUV e i x (conj ε) = conj (vtxUV e i x ε) := by
    unfold vtxUV wB
    rw [wI_conj hx.le, ladN_conj, Gamma_conj, g1, g4, g5]
    simp only [map_mul, map_div₀, map_neg, conj_regCoef, conj_ofReal]
  unfold vtxReg
  rw [h1, h2, h3, h4]
  simp only [map_add]

/-- **[P5.V.1.X8.9d]** -/
theorem couplingFactor_conj_two {μ : ℝ} (hμ : 0 < μ) (ε : ℂ) : FR.couplingFactor μ (conj ε) 2 = conj (FR.couplingFactor μ ε 2) := by
  have k2 : conj (2 : ℂ) = 2 := map_ofNat _ 2
  unfold FR.couplingFactor
  rw [conj_cpow_ofReal hμ.le]; simp [k2]

/-- **[P5.V.1.X8.9d]** -/
theorem poleFactor_conj (ε : ℂ) : poleFactor (conj ε) = conj (poleFactor ε) := by
  have g : Gamma (1 + conj ε) = conj (Gamma (1 + ε)) := by rw [← Gamma_conj]; simp
  have c : (4 * Real.pi : ℂ) ^ conj ε = conj ((4 * Real.pi : ℂ) ^ ε) := by
    rw [show (4 * Real.pi : ℂ) = ((4 * Real.pi : ℝ) : ℂ) by push_cast; rfl, conj_cpow_ofReal (by positivity)]
  unfold poleFactor
  rw [g, c]
  simp only [map_mul, conj_ofReal]

/-- **[P5.V.1.X8.9e]** A limit at `0` of a function with conjugate values at conjugate points is real. -/
theorem conj_limit {F G : ℂ → ℂ} (h : ∀ ε, G ε = conj (F (conj ε))) {L : ℂ} (hF : Tendsto F (𝓝[≠] 0) (𝓝 L)) :
    Tendsto G (𝓝[≠] 0) (𝓝 (conj L)) := by
  have h0 : Tendsto (fun z : ℂ => conj z) (𝓝[≠] (0 : ℂ)) (𝓝[≠] 0) := by simpa using tendsto_conj_nhdsNE 0
  exact ((continuous_conj.tendsto L).comp (hF.comp h0)).congr fun ε => (h ε).symm

/-- **[P5.V.1.X8.9] The limit of the region terms is real.** -/
theorem conj_vtxLim (e : ℝ) (i : StructFn) {x Q μ : ℝ} (hx : 0 < x) (hx1 : x < 1) (hQ : 0 < Q) (hμ : 0 < μ) :
    conj (vtxLim e i x Q μ) = vtxLim e i x Q μ := by
  have h := vtx_region_limit e i hx hx1 hμ Q hQ
  have hr : conj (vtxRes e i x) = vtxRes e i x := by
    have h0 : conj (ladN e 0) = ladN e 0 := by rw [← ladN_conj, map_zero]
    unfold vtxRes
    simp only [map_mul, h0, conj_regCoef, conj_wF, conj_ofReal]
  refine tendsto_nhds_unique (conj_limit (fun ε => ?_) h) h
  rw [couplingFactor_conj_two hμ, vtxReg_conj e i hx hx1, poleFactor_conj]
  simp only [map_sub, map_mul, map_div₀, map_inv₀, conj_conj, conj_ofReal, hr]

/-! ### The exact cuts -/

variable {th : QCDTheory} (f : Fin th.nf)

/-- **[P5.V.1.X8.10a]** The witness density is real. -/
theorem conj_edge_density (nf : ℕ) (f : Fin nf) (m : LC) :
    conj ((edgeQuarkTarget nf f).treeQuarkDensity f m) = (edgeQuarkTarget nf f).treeQuarkDensity f m := by
  have h := edgeDens_eq nf f m.plus m.minus m.perp
  change (edgeQuarkTarget nf f).treeQuarkDensity f m = _ at h
  rw [h, conj_ofReal]

/-- **[P5.V.1.X8.10b]** The exact Born graph of the witness is real at `ε = 0`. -/
theorem conj_born_edge (ct : CounterTerms th.nf) (i : StructFn) (x Q μ : ℝ) :
    conj (evalD radialDimReg (disExpr th ct (edgeQuarkTarget th.nf f) (handbag f) i x Q μ) 0) =
      evalD radialDimReg (disExpr th ct (edgeQuarkTarget th.nf f) (handbag f) i x Q μ) 0 := by
  rw [born_exact_edge th f ct i x Q μ]
  set K := disKin th ct (edgeQuarkTarget th.nf f) i x Q μ
  have hd : ∀ a b v, conj (edgeDens th.nf f a b v) = edgeDens th.nf f a b v := fun a b v => conj_edge_density _ f _
  have hs := photonSplit_conj 4 K.projectorP K.q K.Q K.i
  rw [show conj (4 : ℂ) = 4 from map_ofNat _ 4] at hs
  have hA : conj (struckA K 0) = struckA K 0 := by
    unfold struckA
    rw [mul_zero, sub_zero, map_mul, show conj (photonSplit 4 K.projectorP K.q K.Q K.i).1 = _ from (congrArg Prod.fst hs).symm]; simp
  have hB : conj (struckB K 0) = struckB K 0 := by
    unfold struckB
    rw [mul_zero, sub_zero, map_mul, show conj (photonSplit 4 K.projectorP K.q K.Q K.i).2 = _ from (congrArg Prod.snd hs).symm]; simp
  have hO : conj (outPsi (edgeDens th.nf f) (-K.q.plus) K.q.minus (struckA K 0) (struckB K 0) 0) =
      outPsi (edgeDens th.nf f) (-K.q.plus) K.q.minus (struckA K 0) (struckB K 0) 0 := by
    unfold outPsi
    rw [← integral_conj]
    refine integral_congr_ae (.of_forall fun p => ?_)
    dsimp only
    unfold outH
    split_ifs
    · simp only [map_mul, map_add, conj_ofReal, hd, hA, hB]
    · exact map_zero _
  rw [map_mul, hO]
  have k2 : conj (2 : ℂ) = 2 := map_ofNat _ 2
  have k4 : conj (4 : ℂ) = 4 := map_ofNat _ 4
  unfold handbagConst
  simp [k2, k4]

/-- **[P5.V.1.X8.10] What is left of the second order [P5.V.1.X4.d9]** at `ε` is the conjugate of that of the first at `conj ε`. -/
theorem vtxExact_mirror (hξ : th.gaugeParam = 1) (ct : CounterTerms th.nf) (i : StructFn) {x : ℝ} (hx : 0 < x) (Q : ℝ) {μ : ℝ}
    (hμ : 0 < μ) (σV : Equiv.Perm (Fin 5)) (σH : Equiv.Perm (Fin 12)) (ε : ℂ) :
    vtxExact ct f i ((outerRightG f).relabel σV σH) ((vertexRG f).relabel σV σH) x Q μ ε =
      conj (vtxExact ct f i ((outerLeftG f).relabel σV σH) ((vertexG f).relabel σV σH) x Q μ (conj ε)) := by
  have hT := gammaTarget_edge th.nf f
  have hd := conj_edge_density th.nf f
  have hq : (disKin th ct (edgeQuarkTarget th.nf f) i x Q μ).q.plus < 0 :=
     disKin_q_plus_neg ct _ i Q μ hx
  have hK : conj vtxK = vtxK := by
    unfold vtxK FR.CF
    simp only [map_mul, map_div₀, map_natCast, map_ratCast]
  unfold vtxExact
  rw [evalD_outerRight_eq ct _ hT hd i x Q hμ σV σV σH σH ε, evalD_vertexR_eq hξ ct _ hT hd i x Q hμ hq σV σV σH σH ε, poleFactor_conj]
  simp only [map_sub, map_add, map_mul, map_div₀, map_inv₀, conj_conj, conj_ofReal, hK, conj_born_edge]

/-- **[P5.V.1.X8] The second vertex order follows from the first:** the condition [P5.V.1.X4.d10] on `outerLeftG`, `vertexG` gives that
on `outerRightG`, `vertexRG`, in Feynman gauge. The limit is the conjugate one. -/
theorem exactVertexLimit_mirror (hξ : th.gaugeParam = 1)
    (h : ExactVertexLimit th f (fun σV σH => (outerLeftG f).relabel σV σH) (fun σV σH => (vertexG f).relabel σV σH)) :
    ExactVertexLimit th f (fun σV σH => (outerRightG f).relabel σV σH) (fun σV σH => (vertexRG f).relabel σV σH) := by
  intro i x μ hμ σV σH
  obtain ⟨E, ⟨p, hp, N, hE⟩, hl⟩ := h i x μ hμ σV σH
  refine ⟨fun Q => conj (E Q), ⟨p, hp, N, ?_⟩, fun Q hQ => ?_⟩
  · refine (IsBigO.of_norm_left (hE.norm_left)).norm_left.congr' ?_ .rfl |>.of_norm_left
    filter_upwards [eventually_gt_atTop 0] with Q hQ
    rw [← conj_vtxLim (th.charge f) i x.2.1 x.2.2 hQ hμ, ← map_sub, norm_conj, conj_vtxLim (th.charge f) i x.2.1 x.2.2 hQ hμ]
  · exact conj_limit (fun ε => vtxExact_mirror f hξ _ i x.2.1 Q hμ σV σH ε) (hl Q hQ)

/-- **[P5.V.1.X8.11] Both orders from the first one.** -/
theorem orderBound_vertex_of_first (hξ : th.gaugeParam = 1)
    (h : ExactVertexLimit th f (fun σV σH => (outerLeftG f).relabel σV σH) (fun σV σH => (vertexG f).relabel σV σH)) :
    OrderBound th f .vertexFirst ∧ OrderBound th f .vertexSecond :=
  ⟨(orderBound_vertex_of_exact f hξ).1 h, (orderBound_vertex_of_exact f hξ).2 (exactVertexLimit_mirror f hξ h)⟩

end DISFact.NonVac
