import DISFact.Assembly.HardKernelCoeff
import DISFact.Assembly.HardKernelDelta
import DISFact.Assembly.HardKernelF1Value

/-!
# [P4.h14.g] `coeff` at order one is the hard kernel

* `partonicDISOrderTwo_parts`: the order-two partonic sum [G.37.E35] of a quark target for `F₁` and `F₂/x`, as a
  coefficient function for all `0 < ‖ε‖ < 1` (labellings, vertices, counterterms and the external residue);
* `isCoeffLimit_coeff_one`: the subtracted pairing [A.1e] is `e_f²` times the pairing with `hardKernel i` near `ε = 0`,
  so `e_f² hardLimit i` satisfies the limit predicate [A.1f];
* `conv_coeff_one_treePdf`: `coeff ren 1 i (.quark f)` acts on the tree PDF as `e_f² hardLimit i`.
-/

namespace DISFact.HardKernelReal

open Complex Set Filter Topology MeasureTheory _root_.DISFact.GE _root_.DISFact.PartonicEval
  _root_.DISFact.CtGraphs _root_.DISFact.OrderTwo

-- as in `HardKernelDelta.lean`
attribute [local irreducible] CtGraphs.labellings

/-! ### The labelling sum of the real graphs at every `ε` -/

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
/-- **[P4.h14.g13]** The two-cut order-two DIS graphs of a quark target: the sum of any number `G` read off the values is
`5! 12!` times the sum over the four representatives, if `G` does not depend on the labelling. As [P4.h13.x1]. -/
theorem sum_twoCut_gen (sf : StructFn) (th : QCDTheory) (ct : CounterTerms th.nf) (f : Fin th.nf) {Q : ℝ} (μ : ℝ)
    (ε : ℂ) (hQ : 0 < Q) (G : CoeffFn → ℂ) (hG0 : G 0 = 0)
    (hr : (∀ σV σH, G (disOneLoop th radialDimReg ct (.quark f) ((ladderG f).relabel σV σH) sf Q μ ε) =
        G (disOneLoop th radialDimReg ct (.quark f) (ladderG f) sf Q μ ε)) ∧
      (∀ σV σH, G (disOneLoop th radialDimReg ct (.quark f) ((outerLeftG f).relabel σV σH) sf Q μ ε) =
        G (disOneLoop th radialDimReg ct (.quark f) (outerLeftG f) sf Q μ ε)) ∧
      (∀ σV σH, G (disOneLoop th radialDimReg ct (.quark f) ((outerRightG f).relabel σV σH) sf Q μ ε) =
        G (disOneLoop th radialDimReg ct (.quark f) (outerRightG f) sf Q μ ε)) ∧
      (∀ σV σH, G (disOneLoop th radialDimReg ct (.quark f) ((struckG f).relabel σV σH) sf Q μ ε) =
        G (disOneLoop th radialDimReg ct (.quark f) (struckG f) sf Q μ ε))) :
    (∑ Γ ∈ (disGraphs th.nf 2).filter (fun Γ => (cutReps (Γ := Γ)).length = 2),
      G (disOneLoop th radialDimReg ct (.quark f) Γ sf Q μ ε)) =
    ((Nat.factorial 5 : ℂ) * (Nat.factorial 12 : ℂ)) *
      (G (disOneLoop th radialDimReg ct (.quark f) (ladderG f) sf Q μ ε) +
        G (disOneLoop th radialDimReg ct (.quark f) (outerLeftG f) sf Q μ ε) +
        G (disOneLoop th radialDimReg ct (.quark f) (outerRightG f) sf Q μ ε) +
        G (disOneLoop th radialDimReg ct (.quark f) (struckG f) sf Q μ ε)) := by
  classical
  let g : CutGraph th.nf → ℂ := fun Γ => G (disOneLoop th radialDimReg ct (.quark f) Γ sf Q μ ε)
  let s := (disGraphs th.nf 2).filter (fun Γ => (cutReps (Γ := Γ)).length = 2)
  have hsub : ∀ Γ₀ : CutGraph th.nf, Γ₀.IsDIS → Γ₀.g.gPower = 2 → (cutReps (Γ := Γ₀)).length = 2 →
      labellings Γ₀ ⊆ s := by
    intro Γ₀ hD hg hc Γ hΓ
    refine Finset.mem_filter.2 ⟨?_, (length_cutReps_of_mem hΓ).trans hc⟩
    obtain ⟨σV, σH, rfl⟩ := exists_relabel_of_mem hΓ
    simp only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    exact ⟨hD.relabel σV σH, (CutGraph.gPower_relabel _ _ _).trans hg⟩
  have hgp : ∀ {p : Fin 12 → Fin 12} {hp : ∀ h, p (p h) = h} {sx sy : Bool},
      (realG f p hp sx sy).g.gPower = 2 := by
    intro p hp sx sy; simp [FGraph.gPower, Fin.sum_univ_succ, VertexKind.gPower]
  have s1 := hsub (ladderG f) (isDIS_real f).1 hgp (by rw [(data_ladder f).cut]; rfl)
  have s2 := hsub (outerLeftG f) (isDIS_real f).2.1 hgp (by rw [(data_outerLeft f).cut]; rfl)
  have s3 := hsub (outerRightG f) (isDIS_real f).2.2.1 hgp (by rw [(data_outerRight f).cut]; rfl)
  have s4 := hsub (struckG f) (isDIS_real f).2.2.2 hgp (by rw [(data_struck f).cut]; rfl)
  obtain ⟨⟨a1, b1⟩, ⟨a2, b2⟩, ⟨a3, b3⟩, a4, b4⟩ := nbKind_real f
  have d12 := disjoint_of_nbKind (Γ₁ := ladderG f) (Γ₂ := outerLeftG f) false true b1 b2
  have d13 := disjoint_of_nbKind (Γ₁ := ladderG f) (Γ₂ := outerRightG f) true false a1 a3
  have d14 := disjoint_of_nbKind (Γ₁ := ladderG f) (Γ₂ := struckG f) true false a1 a4
  have d23 := disjoint_of_nbKind (Γ₁ := outerLeftG f) (Γ₂ := outerRightG f) true false a2 a3
  have d24 := disjoint_of_nbKind (Γ₁ := outerLeftG f) (Γ₂ := struckG f) true false a2 a4
  have d34 := disjoint_of_nbKind (Γ₁ := outerRightG f) (Γ₂ := struckG f) false true b3 b4
  have hU : (∑ Γ ∈ s, g Γ) = ∑ Γ ∈ labellings (ladderG f) ∪ (labellings (outerLeftG f) ∪
      (labellings (outerRightG f) ∪ labellings (struckG f))), g Γ := by
    symm
    refine Finset.sum_subset (Finset.union_subset s1 (Finset.union_subset s2 (Finset.union_subset s3 s4)))
      fun Γ hΓ hn => ?_
    obtain ⟨hΓ, hc⟩ := Finset.mem_filter.1 hΓ
    have hz : disOneLoop th radialDimReg ct (.quark f) Γ sf Q μ ε = 0 := by
      by_cases hl : partonicTreeLegs Γ (.quark f)
      · refine disOneLoop_eq_zero_all sf ct f hc (fun k R => ?_) Q μ ε
        rcases ho : openChain (Term.base k R) with _ | hs
        · rfl
        · exfalso
          apply hn
          simp only [Finset.mem_union]
          exact mem_labellings_twoCut hΓ hc hl ho
      · unfold disOneLoop
        rw [dite_eq_left hQ, ite_eq_right fun h => hl h.2]
    change G _ = 0
    rw [hz, hG0]
  have hcl : ∀ Γ₀ : CutGraph th.nf, (labellings Γ₀).card = Nat.factorial 5 * Nat.factorial 12 →
      (∀ σV σH, g (Γ₀.relabel σV σH) = g Γ₀) →
      (∑ Γ ∈ labellings Γ₀, g Γ) = ((Nat.factorial 5 : ℂ) * (Nat.factorial 12 : ℂ)) * g Γ₀ := by
    intro Γ₀ hc hr
    rw [Finset.sum_congr rfl fun Γ hΓ => (by
      obtain ⟨σV, σH, rfl⟩ := exists_relabel_of_mem hΓ
      exact hr σV σH : g Γ = g Γ₀), Finset.sum_const, hc, nsmul_eq_mul, Nat.cast_mul]
  obtain ⟨c1, c2, c3, c4⟩ := card_labellings_real f
  have g1 := hcl (ladderG f) c1 hr.1
  have g2 := hcl (outerLeftG f) c2 hr.2.1
  have g3 := hcl (outerRightG f) c3 hr.2.2.1
  have g4 := hcl (struckG f) c4 hr.2.2.2
  change (∑ Γ ∈ s, g Γ) = _ * (g (ladderG f) + g (outerLeftG f) + g (outerRightG f) + g (struckG f))
  rw [hU, Finset.sum_union (Finset.disjoint_union_right.2 ⟨d12, Finset.disjoint_union_right.2 ⟨d13, d14⟩⟩),
    Finset.sum_union (Finset.disjoint_union_right.2 ⟨d23, d24⟩), Finset.sum_union d34, g1, g2, g3, g4]
  ring

/-- **[P4.h14.g14]** A polynomial profile [P4.h13.w2] has endpoint data for `‖ε‖ < 1`. -/
theorem IsPoly.data {ε : ℂ} (h1 : ‖ε‖ < 1) {g : ℝ → ℂ} (hp : IsPoly ε g) : Nonempty (DR.EndpointData g 1) := by
  obtain ⟨k0, k1, k2, hk⟩ := hp
  have hre := SE.re_lt_one_of_norm_lt_one h1
  have hre' : -1 < ε.re := by have := neg_le_of_abs_le (abs_re_le_norm ε); linarith
  have hdom : ∀ p : ℂ, 0 < p.re → ε ∈ DR.betaGenDomain p 1 0 (-1) := fun p hp => by
    constructor <;> simp [DR.affExp] <;> linarith
  exact ⟨(((DR.betaGenData 1 1 0 (-1) (hdom 1 (by simp))).smul k0).add
      (((DR.betaGenData 2 1 0 (-1) (hdom 2 (by simp))).smul k1).add
        ((DR.betaGenData 3 1 0 (-1) (hdom 3 (by simp))).smul k2))).congr
      (fun z hz => (hk z hz).symm)⟩

/-- **[P4.h14.g15]** The regular part of the kernel [P4.h14.e7]: endpoint data, integrability on `(0, 1)`. -/
theorem hardKernel_reg_data (sf : StructFn) {μr μf Q2 : ℝ} (hμ : 0 < μr) (hQ : 0 < Q2) {ε : ℂ} (h1 : ‖ε‖ < 1) :
    Nonempty (DR.EndpointData (HardKernel.hardKernel sf μr μf Q2 ε).reg 1) ∧
      IntervalIntegrable (HardKernel.hardKernel sf μr μf Q2 ε).reg volume 0 1 := by
  have hre := SE.re_lt_one_of_norm_lt_one h1
  have hre' : -1 < ε.re := by have := neg_le_of_abs_le (abs_re_le_norm ε); linarith
  have hdom : ε ∈ DR.betaGenDomain 2 1 1 (-1) := by constructor <;> simp [DR.affExp] <;> linarith
  have hb : IntervalIntegrable (DR.betaGen 2 1 1 (-1) ε) volume 0 1 :=
    betaIntegral_convergent (u := DR.affExp 2 1 ε) (v := DR.affExp 1 (-1) ε)
      (by simp [DR.affExp]; linarith) (by simp [DR.affExp]; linarith)
  obtain ⟨c, hc⟩ : ∃ c : ℂ, ∀ z ∈ Ioo (0 : ℝ) 1, c * DR.betaGen 2 1 1 (-1) ε z =
      (HardKernel.hardKernel sf μr μf Q2 ε).reg z := by
    cases sf
    · refine ⟨-(FR.CF * msbarFactor ε * ((μr : ℂ) ^ (2 * ε) * ((Q2 : ℝ) : ℂ) ^ (-ε)) * HardKernel.longCoef ε),
        fun z hz => ?_⟩
      have hzc : (z : ℂ) ≠ 0 := by exact_mod_cast hz.1.ne'
      simp only [HardKernel.hardKernel, HardKernel.longKernel, DR.betaGen, DR.affExp]
      rw [← HardKernel.powers_eq_exp hμ hQ hz ε, show (2 + 1 * ε - 1 : ℂ) = ε + 1 by ring,
        show (1 + -1 * ε - 1 : ℂ) = -ε by ring, cpow_add _ _ hzc, cpow_one]
      ring
    · exact ⟨0, fun z _ => by simp [HardKernel.hardKernel, HardKernel.quarkKernel]⟩
  refine ⟨⟨((DR.betaGenData 2 1 1 (-1) hdom).smul c).congr hc⟩, (hb.const_mul c).congr_uIoo fun z hz => ?_⟩
  rw [uIoo_of_le zero_le_one] at hz
  exact hc z hz

section Sum

variable (sf : StructFn) (th : QCDTheory) (ct : CounterTerms th.nf) (f : Fin th.nf) {Q μ : ℝ} (hQ : 0 < Q)
  (hμ : 0 < μ) {ε : ℂ} (h0 : ε ≠ 0) (h1 : ‖ε‖ < 1)

include hQ h0 h1

/-- **[P4.h14.g16]** The real graphs: no regular part, the `δ` part is the endpoint-regulated plus part. -/
theorem parts_real_all :
    let C := fun Γ : CutGraph th.nf => disOneLoop th radialDimReg ct (.quark f) Γ sf Q μ ε
    ((C (ladderG f)).delta = DR.endpointRegAny (C (ladderG f)).plus 1 ∧ (C (ladderG f)).reg = 0) ∧
    ((C (outerLeftG f)).delta = DR.endpointRegAny (C (outerLeftG f)).plus 1 ∧ (C (outerLeftG f)).reg = 0) ∧
    ((C (outerRightG f)).delta = DR.endpointRegAny (C (outerRightG f)).plus 1 ∧ (C (outerRightG f)).reg = 0) ∧
    ((C (struckG f)).delta = DR.endpointRegAny (C (struckG f)).plus 1 ∧ (C (struckG f)).reg = 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact disOneLoop_two_parts_all sf th ct f (data_ladder f).route (data_ladder f).ins (data_ladder f).cut
      (data_ladder f).dis (legs_real f (data_ladder f).s0 (data_ladder f).s1) μ hQ ε
  · exact disOneLoop_two_parts_all sf th ct f (data_outerLeft f).route (data_outerLeft f).ins (data_outerLeft f).cut
      (data_outerLeft f).dis (legs_real f (data_outerLeft f).s0 (data_outerLeft f).s1) μ hQ ε
  · exact disOneLoop_two_parts_all sf th ct f (data_outerRight f).route (data_outerRight f).ins (data_outerRight f).cut
      (data_outerRight f).dis (legs_real f (data_outerRight f).s0 (data_outerRight f).s1) μ hQ ε
  · exact disOneLoop_two_parts_all sf th ct f (data_struck f).route (data_struck f).ins (data_struck f).cut
      (data_struck f).dis (legs_real f (data_struck f).s0 (data_struck f).s1) μ hQ ε

include hμ

/-- **[P4.h14.g17]** The profile of the four real graphs, `F₁` and `F₂`: `w_i C₂(z)` plus the regular part of the kernel. -/
theorem sum_plus_real (μf : ℝ) {z : ℝ} (hz : z ∈ Ioo (0 : ℝ) 1) :
    (disOneLoop th radialDimReg ct (.quark f) (ladderG f) sf Q μ ε).plus z +
      (disOneLoop th radialDimReg ct (.quark f) (outerLeftG f) sf Q μ ε).plus z +
      (disOneLoop th radialDimReg ct (.quark f) (outerRightG f) sf Q μ ε).plus z +
      (disOneLoop th radialDimReg ct (.quark f) (struckG f) sf Q μ ε).plus z =
    1 / ((Nat.factorial 5 : ℂ) * (Nat.factorial 12 : ℂ)) * (th.charge f : ℂ) ^ 2 *
      (bornFactor sf * PartonicR.realC2 μ (Q ^ 2) ε z + (HardKernel.hardKernel sf μ μf (Q ^ 2) ε).reg z) := by
  cases sf
  · rw [sum_disOneLoop_plus_F1 th ct f hQ hμ h0 h1 hz.1 hz.2]
    simp only [bornFactor, if_true, HardKernel.hardKernel]
    ring
  · rw [sum_disOneLoop_plus th ct f hQ hz.1 hz.2 h0 h1]
    simp only [bornFactor_F2, HardKernel.hardKernel, HardKernel.quarkKernel]
    ring

/-- **[P4.h14.g18] The two-cut part of the order-two partonic sum**, `F₁` and `F₂/x`, for `0 < ‖ε‖ < 1`. -/
theorem sum_twoCut_parts (μf : ℝ) :
    (∑ Γ ∈ (disGraphs th.nf 2).filter (fun Γ => (cutReps (Γ := Γ)).length = 2),
      (disOneLoop th radialDimReg ct (.quark f) Γ sf Q μ ε).delta) = (th.charge f : ℂ) ^ 2 *
        (bornFactor sf * PartonicR.realC2Delta μ (Q ^ 2) ε +
          ∫ z in (0 : ℝ)..1, (HardKernel.hardKernel sf μ μf (Q ^ 2) ε).reg z) ∧
    (∀ z ∈ Ioo (0 : ℝ) 1, (∑ Γ ∈ (disGraphs th.nf 2).filter (fun Γ => (cutReps (Γ := Γ)).length = 2),
      (disOneLoop th radialDimReg ct (.quark f) Γ sf Q μ ε).plus z) = (th.charge f : ℂ) ^ 2 *
        (bornFactor sf * PartonicR.realC2 μ (Q ^ 2) ε z + (HardKernel.hardKernel sf μ μf (Q ^ 2) ε).reg z)) ∧
    ∀ z, (∑ Γ ∈ (disGraphs th.nf 2).filter (fun Γ => (cutReps (Γ := Γ)).length = 2),
      (disOneLoop th radialDimReg ct (.quark f) Γ sf Q μ ε).reg z) = 0 := by
  have hF : ((Nat.factorial 5 : ℂ) * (Nat.factorial 12 : ℂ)) ≠ 0 :=
    mul_ne_zero (by exact_mod_cast Nat.factorial_ne_zero 5) (by exact_mod_cast Nat.factorial_ne_zero 12)
  have hFF : ∀ c X : ℂ, ((Nat.factorial 5 : ℂ) * (Nat.factorial 12 : ℂ)) *
      (1 / ((Nat.factorial 5 : ℂ) * (Nat.factorial 12 : ℂ)) * c * X) = c * X := fun c X => by
    rw [← mul_assoc, ← mul_assoc, mul_one_div_cancel hF, one_mul]
  obtain ⟨r1, r2, r3, r4⟩ := parts_real_all sf th ct f (μ := μ) hQ h0 h1
  dsimp only at r1 r2 r3 r4
  have q1 := fun σV σH => parts_relabel_ladder_all sf th ct f σV σH μ hQ h0 h1
  have q2 := fun σV σH => parts_relabel_outerLeft_all sf th ct f σV σH μ hQ h0 h1
  have q3 := fun σV σH => parts_relabel_outerRight_all sf th ct f σV σH μ hQ h0 h1
  have q4 := fun σV σH => parts_relabel_struck_all sf th ct f σV σH μ hQ h0 h1
  refine ⟨?_, fun z hz => ?_, fun z => ?_⟩
  · rw [sum_twoCut_gen sf th ct f μ ε hQ CoeffFn.delta rfl
      ⟨fun σV σH => by rw [(q1 σV σH).2.2.1, r1.1]; exact DR.endpointRegAny_congr (q1 σV σH).1,
        fun σV σH => by rw [(q2 σV σH).2.2.1, r2.1]; exact DR.endpointRegAny_congr (q2 σV σH).1,
        fun σV σH => by rw [(q3 σV σH).2.2.1, r3.1]; exact DR.endpointRegAny_congr (q3 σV σH).1,
        fun σV σH => by rw [(q4 σV σH).2.2.1, r4.1]; exact DR.endpointRegAny_congr (q4 σV σH).1⟩]
    obtain ⟨P1, P2, P3, P4⟩ := isPoly_real_all th ct f μ hQ h0 h1 sf
    obtain ⟨D1⟩ := P1.data h1
    obtain ⟨D2⟩ := P2.data h1
    obtain ⟨D3⟩ := P3.data h1
    obtain ⟨D4⟩ := P4.data h1
    obtain ⟨⟨DL⟩, iL⟩ := hardKernel_reg_data sf (μf := μf) hμ (pow_pos hQ 2) h1
    have DR0 : DR.EndpointData (PartonicR.realC2 μ (Q ^ 2) ε) 1 := PartonicR.realC2Data (pow_pos hQ 2) h0 h1
    rw [r1.1, r2.1, r3.1, r4.1, ← DR.endpointRegAny_add D1 D2, ← DR.endpointRegAny_add (D1.add D2) D3,
      ← DR.endpointRegAny_add ((D1.add D2).add D3) D4,
      DR.endpointRegAny_congr (fun z hz => sum_plus_real sf th ct f hQ hμ h0 h1 μf hz),
      DR.endpointRegAny_smul ((DR0.smul (bornFactor sf)).add DL), DR.endpointRegAny_add (DR0.smul (bornFactor sf)) DL,
      DR.endpointRegAny_smul DR0, hFF, DR.endpointRegAny_eq DL,
      DR.endpointReg_eq_integral DL ⟨by norm_num, by norm_num⟩ iL]
    rfl
  · rw [sum_twoCut_gen sf th ct f μ ε hQ (fun C => C.plus z) rfl
      ⟨fun σV σH => (q1 σV σH).1 z hz, fun σV σH => (q2 σV σH).1 z hz, fun σV σH => (q3 σV σH).1 z hz,
        fun σV σH => (q4 σV σH).1 z hz⟩, sum_plus_real sf th ct f hQ hμ h0 h1 μf hz, hFF]
  · rw [sum_twoCut_gen sf th ct f μ ε hQ (fun C => C.reg z) rfl
      ⟨fun σV σH => by rw [(q1 σV σH).2.2.2, r1.2], fun σV σH => by rw [(q2 σV σH).2.2.2, r2.2],
        fun σV σH => by rw [(q3 σV σH).2.2.2, r3.2],
        fun σV σH => by rw [(q4 σV σH).2.2.2, r4.2]⟩, r1.2, r2.2, r3.2, r4.2]
    simp

omit hμ in
/-- **[P4.h14.g19]** The `δ` part of the graphs without exactly two cut lines, `F₁` and `F₂` ([P4.h13.y54]). -/
theorem sum_not_twoCut_all (hG : th.gaugeParam = 1) :
    (∑ Γ ∈ (disGraphs th.nf 2).filter (fun Γ => ¬ (cutReps (Γ := Γ)).length = 2),
      (disOneLoop th radialDimReg ct (.quark f) Γ sf Q μ ε).delta) =
      (th.charge f : ℂ) ^ 2 * (bornFactor sf * (2 * PartonicV.vertexFormFactor radialDimReg μ (Q ^ 2) ε +
        (2 * ct (.ctCurrent f 1) ε - ct (.ctQuark f 1) ε))) := by
  have a := sum_oneCut_noCt_all sf th ct f hG μ hQ h0 h1
  have b := sum_oneCut_ct_all sf th ct f hG μ hQ h0 h1
  refine Eq.trans ?_ (Eq.trans (congrArg₂ (· + ·) a b) (by ring))
  rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun Γ _ => ?_
  by_cases c1 : (cutReps (Γ := Γ)).length = 1
  · have c2 : ¬ (cutReps (Γ := Γ)).length = 2 := by omega
    by_cases hc : hasCt (Γ := Γ) = true
    · rw [ite_eq_left c2, ite_eq_right fun h => h.2 hc, ite_eq_left ⟨c1, hc⟩, zero_add]
    · rw [ite_eq_left c2, ite_eq_left ⟨c1, hc⟩, ite_eq_right fun h => hc h.2, add_zero]
  · have a1 : ¬ ((cutReps (Γ := Γ)).length = 1 ∧ ¬ hasCt (Γ := Γ) = true) := fun h => c1 h.1
    have a2 : ¬ ((cutReps (Γ := Γ)).length = 1 ∧ hasCt (Γ := Γ) = true) := fun h => c1 h.1
    rw [ite_eq_right a1, ite_eq_right a2, add_zero]
    by_cases c2 : (cutReps (Γ := Γ)).length = 2
    · exact ite_eq_right fun h => h c2
    · rw [ite_eq_left c2, disOneLoop_eq_zero_of_cuts radialDimReg ct (.quark f) c1 c2]
      rfl

omit hQ h0 h1 hμ in
/-- **[P4.h14.g20]** The residue [G.37.E22] of the two external legs, `F₁` and `F₂` ([P4.h13.y53]). -/
theorem sum_treeResidue_all :
    (∑ Γ ∈ disGraphs th.nf 0,
      (treeResidue ct (.quark f) ε (partonicDISValue th radialDimReg ct (.quark f) Γ sf Q μ ε)).delta) =
      -ct (.ctQuark f 1) ε * ((th.charge f : ℂ) ^ 2 * bornFactor sf) := by
  have hv : ∀ Γ ∈ disGraphs th.nf 0,
      (treeResidue ct (.quark f) ε (partonicDISValue th radialDimReg ct (.quark f) Γ sf Q μ ε)).delta =
        -ct (.ctQuark f 1) ε * (disTree th (.quark f) Γ sf).delta := by
    intro Γ hΓ
    rw [disTree_eq th radialDimReg ct (.quark f) Γ sf Q μ ε ((Set.Finite.mem_toFinset _).mp hΓ).2]
    change 2 * (-ct (.ctQuark f 1) ε / 2) * _ = _
    ring
  rw [Finset.sum_congr rfl hv, ← Finset.mul_sum]
  exact congrArg (-ct (.ctQuark f 1) ε * ·) (HardKernel.sum_disTree_fermion th sf false f)

/-- **[P4.h14.g21] The complete order-two partonic sum [G.37.E35] of a quark target**, `F₁` and `F₂/x`, for
`0 < ‖ε‖ < 1`: real emission, both vertices, the counterterm graphs and the external residue. -/
theorem partonicDISOrderTwo_parts (hG : th.gaugeParam = 1) (μf : ℝ) :
    (partonicDISOrderTwo th radialDimReg ct (.quark f) sf Q μ ε).delta = (th.charge f : ℂ) ^ 2 *
        (bornFactor sf * (PartonicR.realC2Delta μ (Q ^ 2) ε +
            2 * (PartonicV.vertexFormFactor radialDimReg μ (Q ^ 2) ε +
              (ct (.ctCurrent f 1) ε - ct (.ctQuark f 1) ε))) +
          ∫ z in (0 : ℝ)..1, (HardKernel.hardKernel sf μ μf (Q ^ 2) ε).reg z) ∧
    (∀ z ∈ Ioo (0 : ℝ) 1, (partonicDISOrderTwo th radialDimReg ct (.quark f) sf Q μ ε).plus z =
      (th.charge f : ℂ) ^ 2 *
        (bornFactor sf * PartonicR.realC2 μ (Q ^ 2) ε z + (HardKernel.hardKernel sf μ μf (Q ^ 2) ε).reg z)) ∧
    ∀ z, (partonicDISOrderTwo th radialDimReg ct (.quark f) sf Q μ ε).reg z = 0 := by
  have hval : ∀ Γ ∈ disGraphs th.nf 2, partonicDISValue th radialDimReg ct (.quark f) Γ sf Q μ ε =
      disOneLoop th radialDimReg ct (.quark f) Γ sf Q μ ε := by
    intro Γ hΓ
    have hg : Γ.g.gPower = 2 := ((Set.Finite.mem_toFinset _).mp hΓ).2
    simp [partonicDISValue, hg]
  obtain ⟨t1, t2, t3⟩ := sum_twoCut_parts sf th ct f hQ hμ h0 h1 μf
  have hsplit := fun G : CutGraph th.nf → ℂ =>
    Finset.sum_filter_add_sum_filter_not (disGraphs th.nf 2) (fun Γ => (cutReps (Γ := Γ)).length = 2) G
  refine ⟨?_, fun z hz => ?_, fun z => ?_⟩
  · change (∑ Γ ∈ disGraphs th.nf 2, (partonicDISValue th radialDimReg ct (.quark f) Γ sf Q μ ε).delta) +
      (∑ Γ ∈ disGraphs th.nf 0, _) = _
    rw [sum_treeResidue_all, Finset.sum_congr rfl fun Γ hΓ => by rw [hval Γ hΓ], ← hsplit, t1,
      sum_not_twoCut_all sf th ct f hQ h0 h1 hG]
    ring
  · change (∑ Γ ∈ disGraphs th.nf 2, (partonicDISValue th radialDimReg ct (.quark f) Γ sf Q μ ε).plus z) = _
    rw [Finset.sum_congr rfl fun Γ hΓ => by rw [hval Γ hΓ], ← hsplit, t2 z hz,
      Finset.sum_eq_zero fun Γ hΓ => congrFun (disOneLoop_flat radialDimReg ct (.quark f)
        (Finset.mem_filter.1 hΓ).2 sf Q μ ε).1 z, add_zero]
  · change (∑ Γ ∈ disGraphs th.nf 2, (partonicDISValue th radialDimReg ct (.quark f) Γ sf Q μ ε).reg z) = _
    rw [Finset.sum_congr rfl fun Γ hΓ => by rw [hval Γ hΓ], ← hsplit, t3 z,
      Finset.sum_eq_zero fun Γ hΓ => congrFun (disOneLoop_flat radialDimReg ct (.quark f)
        (Finset.mem_filter.1 hΓ).2 sf Q μ ε).2 z, add_zero]

/-- **[P4.h14.g22] The kernel from the partonic sum:** if the counterterms obey [H2.w], the order-two partonic sum minus
the Born-weighted `ρ^{−2ε} Z¹_qq` is `e_f²` times the kernel [P4.h14.e7], paired with smooth densities. -/
theorem conv_partonicDISOrderTwo_sub (hG : th.gaugeParam = 1) (hw : ct (.ctCurrent f 1) ε = ct (.ctQuark f 1) ε)
    (μf : ℝ) {φ : ℝ → ℂ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    conv (partonicDISOrderTwo th radialDimReg ct (.quark f) sf Q μ ε) φ x -
        (th.charge f : ℂ) ^ 2 * bornFactor sf *
          (((μf / μ : ℝ) : ℂ) ^ (-2 * ε) * conv (FR.expectedZ1qq ε) φ x) =
      (th.charge f : ℂ) ^ 2 * conv (HardKernel.hardKernel sf μ μf (Q ^ 2) ε) φ x := by
  obtain ⟨p1, p2, p3⟩ := partonicDISOrderTwo_parts sf th ct f hQ hμ h0 h1 hG μf
  rw [hw, sub_self, add_zero] at p1
  obtain ⟨-, iL⟩ := hardKernel_reg_data sf (μf := μf) hμ (pow_pos hQ 2) h1
  set r : ℝ → ℂ := (HardKernel.hardKernel sf μ μf (Q ^ 2) ε).reg with hr
  set d : ℂ := bornFactor sf * (PartonicR.realC2Delta μ (Q ^ 2) ε +
    2 * PartonicV.vertexFormFactor radialDimReg μ (Q ^ 2) ε) with hd
  let A : CoeffFn := ⟨d + ∫ z in (0 : ℝ)..1, r z, fun z => bornFactor sf * PartonicR.realC2 μ (Q ^ 2) ε z + r z, 0⟩
  let B : CoeffFn := ⟨d, fun z => bornFactor sf * PartonicR.realC2 μ (Q ^ 2) ε z, r⟩
  have hRR := PartonicR.realC2Coeff_regular μ (pow_pos hQ 2) h0 h1
  have hB : B.Regular := by
    refine ⟨fun δ hδ => (hRR.plus_int δ hδ).const_mul _, ?_, fun δ hδ => ?_⟩
    · refine (hRR.plus_weighted.const_mul (bornFactor sf)).congr (Eventually.of_forall fun z => ?_)
      change bornFactor sf * (_ * PartonicR.realC2 μ (Q ^ 2) ε z) = _ * (bornFactor sf * PartonicR.realC2 μ (Q ^ 2) ε z)
      ring
    · rw [integrableOn_Icc_iff_integrableOn_Ioc]
      exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1 iL).mono_set (Ioc_subset_Ioc_left hδ.1.le)
  have i0 : IntervalIntegrable r volume 0 x := iL.mono_set (by
    rw [uIcc_of_le hx.1.le, uIcc_of_le zero_le_one]; exact Icc_subset_Icc_right hx.2.le)
  have i1 : IntervalIntegrable r volume x 1 := iL.mono_set (by
    rw [uIcc_of_le hx.2.le, uIcc_of_le zero_le_one]; exact Icc_subset_Icc_left hx.1.le)
  obtain ⟨b1, b2, b3⟩ := hB.integrable_conv hφ hx
  have hAB : conv A φ x = conv B φ x := by
    have h := conv_sub_conv_eq (C := A) (C' := B) (f := φ) hx (Eventually.of_forall fun z _ => add_zero _) b1
      (intervalIntegrable_const (c := (0 : ℂ))) i1
      ((intervalIntegrable_const (c := (0 : ℂ))).congr_uIoo fun z _ => by simp [A]) b3
    have e1 : (∫ z in (0 : ℝ)..x, A.plus z) = (∫ z in (0 : ℝ)..x, B.plus z) + ∫ z in (0 : ℝ)..x, r z :=
      intervalIntegral.integral_add b2 i0
    have e2 : (∫ z in x..1, A.reg z) = 0 := by simp [A]
    have e3 : (∫ z in (0 : ℝ)..x, r z) + (∫ z in x..1, r z) = ∫ z in (0 : ℝ)..1, r z :=
      intervalIntegral.integral_add_adjacent_intervals i0 i1
    have e4 : A.delta - B.delta = ∫ z in (0 : ℝ)..1, r z := add_sub_cancel_left _ _
    have e5 : (∫ z in x..1, B.reg z) = ∫ z in x..1, r z := rfl
    rw [e1, e2, e4, e5, ← e3] at h
    refine sub_eq_zero.1 (h.trans ?_)
    ring
  have hP : conv (partonicDISOrderTwo th radialDimReg ct (.quark f) sf Q μ ε) φ x =
      (th.charge f : ℂ) ^ 2 * conv A φ x := by
    rw [← conv_smul_coeff]
    exact conv_congr_Ioo hx p1 p2 fun z _ => (p3 z).trans (mul_zero _).symm
  have hK : conv (HardKernel.hardKernel sf μ μf (Q ^ 2) ε) φ x = 1 * conv B φ x +
      (-(bornFactor sf * ((μf / μ : ℝ) : ℂ) ^ (-2 * ε))) * conv (FR.expectedZ1qq ε) φ x := by
    rw [← conv_lin hB (FR.expectedZ1qq_regular ε) _ _ hφ hx]
    have hz : ∀ z, (FR.expectedZ1qq ε).reg z = 0 := fun z => by simp [FR.expectedZ1qq, FR.P0qq]
    refine conv_congr_Ioo hx ?_ (fun z _ => ?_) fun z _ => ?_
    · change _ = 1 * d + _
      rw [hd]
      cases sf <;> simp only [HardKernel.hardKernel, HardKernel.quarkKernel, bornFactor, if_true, reduceCtorEq, if_false]
        <;> ring
    · change _ = 1 * (bornFactor sf * PartonicR.realC2 μ (Q ^ 2) ε z) + _
      cases sf <;> simp only [HardKernel.hardKernel, HardKernel.quarkKernel, bornFactor, if_true, reduceCtorEq, if_false]
        <;> ring
    · change r z = 1 * r z + _
      rw [hz]; ring
  rw [hP, hAB, hK]
  ring

end Sum

end DISFact.HardKernelReal

namespace DISFact.HardKernel

open Filter Topology MeasureTheory Set

/-- **[P4.h14.g23]** `e_f²` times the textbook coefficient [P4.h14.e8] at `ln(1/r_f²)`, `r_f = μ_f/Q`. -/
noncomputable def chargedLimit (i : StructFn) (e rf : ℝ) : CoeffFn :=
  ⟨(e : ℂ) ^ 2 * (hardLimit i (Real.log (1 / rf ^ 2))).delta,
    fun z => (e : ℂ) ^ 2 * (hardLimit i (Real.log (1 / rf ^ 2))).plus z,
    fun z => (e : ℂ) ^ 2 * (hardLimit i (Real.log (1 / rf ^ 2))).reg z⟩

/-- **[P4.h14.g24] The limit predicate for `coeff` at order one**, quark target, `F₁` and `F₂`: the subtracted pairing
[A.1e] that defines `coeff ren 1 i (.quark f)` has the limit `e_f² hardLimit i`. -/
theorem isCoeffLimit_coeff_one (i : StructFn) {th : QCDTheory} (ren : MSbarScheme th radialDimReg) (hren : ren.Valid)
    (hG : th.gaugeParam = 1) (f : Fin th.nf) {rr rf : ℝ} (hrr : 0 < rr) (hrf : 0 < rf) :
    IsCoeffLimit (coeffEpsPairing ren 1 i (.quark f) rr rf (fun l b => if l < 1 then coeff ren l i b rr rf else 0))
      (chargedLimit i (th.charge f) rf) := by
  obtain ⟨hreg, hlim⟩ := isCoeffLimit_hardKernel i hrr hrf one_pos
  refine ⟨⟨fun δ hδ => (hreg.plus_int δ hδ).const_mul _, ?_, fun δ hδ => (hreg.reg_int δ hδ).const_mul _⟩,
    fun φ hφ x hx => ?_⟩
  · refine (hreg.plus_weighted.const_mul ((th.charge f : ℂ) ^ 2)).congr (Eventually.of_forall fun z => ?_)
    simp only [chargedLimit]
    ring
  · have h := (hlim φ hφ x hx).const_mul ((th.charge f : ℂ) ^ 2)
    rw [← conv_smul_coeff] at h
    refine h.congr' ?_
    filter_upwards [eventually_coeffEpsPairing_one ren hren i false f rr rf, hren.ct_ward f, eventually_norm_lt one_pos,
      self_mem_nhdsWithin] with ε hε hw h1 h0
    have hK := HardKernelReal.conv_partonicDISOrderTwo_sub i th ren.ct f one_pos hrr h0 h1 hG hw rf hφ hx
    rw [one_pow] at hK
    exact hK.symm.trans (hε φ x).symm

/-- **[P4.h14.g] `coeff` at order one is the hard kernel on the tree PDF**, quark target, `F₁` and `F₂/x`: with
`r_f = μ_f/Q` the chosen coefficient [A.1h] acts on the tree PDF of a target obeying H3 as `e_f²` times the textbook
coefficient [P4.h14.e8] at `ln(1/r_f²) = ln(Q²/μ_f²)`. The tree PDF may be that of any quark or antiquark. -/
theorem conv_coeff_one_treePdf (i : StructFn) {th : QCDTheory} (ren : MSbarScheme th radialDimReg) (hren : ren.Valid)
    (hG : th.gaugeParam = 1) (T : TargetSubgraph th.nf) (hT : T.CollinearScaling) (f g : Fin th.nf) (anti : Bool)
    {rr rf μf μr x : ℝ} (hrr : 0 < rr) (hrf : 0 < rf) (hx : x ∈ Ioo (0 : ℝ) 1) :
    conv (coeff ren 1 i (.quark f) rr rf) (pdf ren T 0 (if anti then .antiquark g else .quark g) μf μr) x =
      (th.charge f : ℂ) ^ 2 * conv (hardLimit i (Real.log (1 / rf ^ 2)))
        (pdf ren T 0 (if anti then .antiquark g else .quark g) μf μr) x := by
  obtain ⟨α, hα, hα1, hf⟩ := exists_treePdf_holderAt ren hren T hT
  obtain ⟨F, L, hL, hF, hH, hc⟩ := hf g anti μf μr x hx
  have hs : 0 < α / 2 := half_pos hα
  obtain ⟨M, -, hb⟩ := exists_hardLimit_bound i hrf one_pos hs (by linarith)
  rw [coeff_one_eq, ← conv_smul_coeff]
  refine conv_chooseCoeff_eq (isCoeffLimit_coeff_one i ren hren hG f hrr hrf) hx hα hα1 hL hc hF hH
    (bp := fun z => ‖(th.charge f : ℂ) ^ 2‖ * M * (z ^ (-(α / 2)) * (1 - z) ^ (-1 - α / 2))) (fun z hz => ?_)
    (integrableOn_majorant hx hs (by linarith) (by linarith : α / 2 < α) _).2
  simp only [chargedLimit]
  rw [norm_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hb z hz) (norm_nonneg _)

/-- **[P4.h14.g25]** [P4.h14.g] at the scales of [P4]: `r_r = μ_r/Q`, `r_f = μ_f/Q`. -/
theorem conv_coeff_one_treePdf_scales (i : StructFn) {th : QCDTheory} (ren : MSbarScheme th radialDimReg)
    (hren : ren.Valid) (hG : th.gaugeParam = 1) (T : TargetSubgraph th.nf) (hT : T.CollinearScaling) (f : Fin th.nf)
    {Q μf μr x : ℝ} (hQ : 0 < Q) (hμf : 0 < μf) (hμr : 0 < μr) (hx : x ∈ Ioo (0 : ℝ) 1) :
    conv (coeff ren 1 i (.quark f) (μr / Q) (μf / Q)) (pdf ren T 0 (.quark f) μf μr) x =
      (th.charge f : ℂ) ^ 2 * conv (hardLimit i (Real.log (Q ^ 2 / μf ^ 2))) (pdf ren T 0 (.quark f) μf μr) x := by
  have h := conv_coeff_one_treePdf i ren hren hG T hT f f false (μf := μf) (μr := μr) (div_pos hμr hQ)
    (div_pos hμf hQ) hx
  rw [div_pow, one_div_div] at h
  exact h

end DISFact.HardKernel
