import DISFact.Assembly.HardKernelRegionRealRungValue
import DISFact.Assembly.HardKernelRegionRealValue

/-!
# [P4.h13.reg.c7] The region term `T_{T} Γ` of the rung on every labelling, and the class sum

The value, from the general steps [P4.h13.reg.c9], [P4.h13.reg.c10]: `x` times the convolution of
`disOneLoop … (ladderG f)` with the bare tree PDF.
-/

namespace DISFact.RegionReal

open Complex Filter Set Topology MeasureTheory Chain _root_.DISFact.GE _root_.DISFact.PartonicEval
  _root_.DISFact.CtGraphs _root_.DISFact.OrderTwo _root_.DISFact.HardKernelReal _root_.DISFact.RegionLim

section Chain

variable {nf : ℕ}

/-- **[P4.h13.reg.c7.h2]** The rung has one gluon line on one open chain [R.15a.3.p2.v59w]. -/
theorem ladderG_oneGluonChain (f : Fin nf) :
    OneGluonChain (ladderG f) (0 : Fin 5) (8 : Fin 12) [(0 : Fin 12), 6, 2, 4, 9] := by
  have key : ∀ (Γ : CutGraph nf) (h : ladderRep f false = Γ),
      OneGluonChain Γ (cast (congrArg (fun G : CutGraph nf => Fin G.g.nV) h) (0 : Fin 5))
        (cast (congrArg (fun G : CutGraph nf => Fin G.g.nH) h) (8 : Fin 12))
        (cast (congrArg (fun G : CutGraph nf => List (Fin G.g.nH)) h) (ladderChain false)) := by
    rintro _ rfl
    exact ladder_oneGluonChain f false
  exact key _ (graph_eq f f).1

end Chain

section Value

variable {th : QCDTheory}

/-- **[P4.h13.reg.c7.c] The limit value of the hard factor** is `c₀/u + c₁ + c₂ u` with `P⁺ cᵢ` the numerator
coefficients of `disOneLoop … (ladderG f)` [P4.h13.v6]. -/
theorem rungH_zero {P x qm : ℝ} (hP : 0 < P) (hq : 0 < qm) (hx : 0 < x) (C1 C2 : ℂ) {z u : ℝ} (hz : z ∈ Ioo x 1)
    (hu : u ∈ Ioo (0 : ℝ) 1) :
    rungH C1 C2 P x qm 0 (lpOf P x (x / z) u) (ttOf P x qm (x / z) u) =
      C1 * (z * (1 - z)) / (4 * x * P) / u + C2 * (qm * z ^ 2) / (4 * x ^ 2) +
        -(C2 * (qm * z ^ 2) / (4 * x ^ 2)) * u := by
  have hz0 := hx.trans hz.1
  have hξ : x < x / z := by rw [lt_div_iff₀ hz0]; nlinarith [hz.2]
  obtain ⟨h1, h2⟩ := rungG_zero hP hq hx hξ hu.1 hu.2
  unfold rungH
  rw [h1, h2]
  have hPC : (P : ℂ) ≠ 0 := by exact_mod_cast hP.ne'
  have hxC : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  have hzC : (z : ℂ) ≠ 0 := by exact_mod_cast hz0.ne'
  have huC : (u : ℂ) ≠ 0 := by exact_mod_cast hu.1.ne'
  push_cast
  field_simp
  ring

/-- **[P4.h13.reg.c7.d] The bare value [GE.E30] of a term with the hard factor of the rung**, `F₁` and `F₂`: `StructFn.weight x` times the
convolution of the one-loop kernel of the rung with the bare tree PDF. -/
theorem termEvalDBare_rung (i : StructFn) {D : DimReg} (ren : MSbarScheme th D) (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf)
    (hT : T.CollinearScaling) {x Q μ : ℝ} (hx : 0 < x) (hx1 : x < 1) (hQ : 0 < Q) (hμ : 0 < μ) (μr : ℝ) (f : Fin th.nf)
    {Γ : CutGraph th.nf} {t : Term Γ} (hk : t.kin = disKin th ct T i x Q μ) (hct : ∀ ε, ctCoeff t ε = 1)
    (hg : ∀ ε, FR.couplingFactor μ ε (Γ.g.gPower - 2 * ctOrderSum (Γ := Γ)) = FR.couplingFactor μ ε 2) {k j : Fin Γ.g.loops} {hq hg' : Fin Γ.g.nH} {a s : ℤ}
    (F : RealForm t k j hq hg' a s T.Pplus x (Q ^ 2 / (2 * x * T.Pplus))
      (fun ε => rungH (rungC1 (disKin th ct T i x Q μ) f T.Pplus x (Q ^ 2 / (2 * x * T.Pplus)) ε)
        (rungC2 (disKin th ct T i x Q μ) f T.Pplus x (Q ^ 2 / (2 * x * T.Pplus)) ε) T.Pplus x
          (Q ^ 2 / (2 * x * T.Pplus))) (T.treeQuarkDensity f)) :
    termEvalDBare radialDimReg t =ᶠ[𝓝[≠] 0] fun ε => (i.weight x : ℂ) *
      conv (disOneLoop th radialDimReg ct (.quark f) (ladderG f) i Q μ ε) (ren.pdfBare T 0 (.quark f) μr ε) x := by
  have hP := T.Pplus_pos
  set qm := Q ^ 2 / (2 * x * T.Pplus) with hqmd
  have hqm : 0 < qm := by positivity
  have hQ2 : 2 * qm * (x * T.Pplus) = Q ^ 2 := by rw [hqmd]; field_simp
  refine termEvalDBare_real ren ct T hT hx hx1 hQ hμ μr f hk hct hg F
    (h0 := fun ε ξ u => rungH (rungC1 (disKin th ct T i x Q μ) f T.Pplus x qm ε)
      (rungC2 (disKin th ct T i x Q μ) f T.Pplus x qm ε) T.Pplus x qm 0 (lpOf T.Pplus x ξ u) (ttOf T.Pplus x qm ξ u))
    (c0 := fun ε z => rungC1 (disKin th ct T i x Q μ) f T.Pplus x qm ε * (z * (1 - z)) / (4 * x * T.Pplus))
    (c1 := fun ε z => rungC2 (disKin th ct T i x Q μ) f T.Pplus x qm ε * (qm * z ^ 2) / (4 * x ^ 2))
    (c2 := fun ε z => -(rungC2 (disKin th ct T i x Q μ) f T.Pplus x qm ε * (qm * z ^ 2) / (4 * x ^ 2)))
    (Eventually.of_forall fun ε => ⟨realHard_rung hP hqm hx _ _, fun z hz u hu => rungH_zero hP hqm hx _ _ hz hu⟩)
    (polyFamily_real_all i th ct f hQ hμ).1
    (fun ε h0 h1 z hz => disOneLoop_ladder_all th ct f hQ (hx.trans hz.1) hz.2 h0 h1 i) fun ε _ hε1 z hz => ?_
  have hsp := photonSplit_frame i hP hx hqm hQ2 hε1
  have k1 : (disKin th ct T i x Q μ).Q = Q := rfl
  have k2 : (disKin th ct T i x Q μ).i = i := rfl
  have k3 : (disKin th ct T i x Q μ).charge f = th.charge f := rfl
  have hPC : (T.Pplus : ℂ) ≠ 0 := by exact_mod_cast hP.ne'
  have hxC : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  have hzC : (z : ℂ) ≠ 0 := by exact_mod_cast (hx.trans hz.1).ne'
  have hqC : (qm : ℂ) ≠ 0 := by exact_mod_cast hqm.ne'
  have hQC : (Q : ℂ) ≠ 0 := by exact_mod_cast hQ.ne'
  have hne : (1 - ε : ℂ) ≠ 0 := one_sub_ne_zero_of_norm hε1
  have h22 : (2 - 2 * ε : ℂ) = 2 * (1 - ε) := by ring
  have hQ2C : (Q : ℂ) ^ 2 = 2 * qm * (x * T.Pplus) := by exact_mod_cast hQ2.symm
  refine ⟨?_, ?_, ?_⟩
  · unfold rungC1; rw [k1, k2, k3, hsp, photonA_eq, photonA_eq, h22]; field_simp; ring
  · unfold rungC2; rw [k1, k2, k3, hsp, photonB_eq, photonB_eq, h22, hQ2C]; field_simp; ring
  · unfold rungC2; rw [k1, k2, k3, hsp, photonB_eq, photonB_eq, h22, hQ2C]; field_simp; ring

/-- **[P4.h13.reg.c.ladder.all] The region term `T_{T} Γ` of the rung**, `F₁` and `F₂`, on every labelling: `StructFn.weight x` times the convolution
of the one-loop kernel `disOneLoop … (ladderG f)` (which contains the labelling factor) with the bare tree PDF. -/
theorem evalD_ladder_relabel_all (i : StructFn) {D : DimReg} (ren : MSbarScheme th D) (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf)
    (hT : T.CollinearScaling) {x Q μ : ℝ} (hx : 0 < x) (hx1 : x < 1) (hQ : 0 < Q) (hμ : 0 < μ) (μr : ℝ) (f : Fin th.nf)
    (σV : Equiv.Perm (Fin (ladderG f).g.nV)) (σH : Equiv.Perm (Fin (ladderG f).g.nH)) :
    targetTermD ct T i x Q μ ((ladderG f).relabel σV σH) =ᶠ[𝓝[≠] 0] fun ε => (i.weight x : ℂ) *
      conv (disOneLoop th radialDimReg ct (.quark f) (ladderG f) i Q μ ε) (ren.pdfBare T 0 (.quark f) μr ε) x := by
  obtain ⟨k1, k2⟩ := factorKin_disKin_q_projectorP ct T i x Q μ
  obtain ⟨t, k, j, a, s, h1, h2, h3, h4, G⟩ := exists_form_relabel (isDIS_real f).1 ct T (hq := 2) (hg := 8) rfl rfl
    (by decide) (by decide) rfl (by decide) (ladderG_oneGluonChain f) rfl σV σH (exists_loopRoute_ladder σV σH)
    fun h l => realForm_ladder h (disKin th ct T i x Q μ) rfl l k1 k2
  rw [h1]
  exact termEvalDBare_rung i ren ct T hT hx hx1 hQ hμ μr f h2 h3 h4 G

/-- **[P4.h13.reg.c.ladder] The region term `T_{T} Γ` of the rung**, `F₂`, on every labelling: `x` times the convolution
of the one-loop kernel `disOneLoop … (ladderG f)` (which contains the labelling factor) with the bare tree PDF. -/
theorem evalD_ladder_relabel {D : DimReg} (ren : MSbarScheme th D) (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf)
    (hT : T.CollinearScaling) {x Q μ : ℝ} (hx : 0 < x) (hx1 : x < 1) (hQ : 0 < Q) (hμ : 0 < μ) (μr : ℝ) (f : Fin th.nf)
    (σV : Equiv.Perm (Fin (ladderG f).g.nV)) (σH : Equiv.Perm (Fin (ladderG f).g.nH)) :
    targetTermD ct T .F2 x Q μ ((ladderG f).relabel σV σH) =ᶠ[𝓝[≠] 0] fun ε => (x : ℂ) *
      conv (disOneLoop th radialDimReg ct (.quark f) (ladderG f) .F2 Q μ ε) (ren.pdfBare T 0 (.quark f) μr ε) x :=
  evalD_ladder_relabel_all .F2 ren ct T hT hx hx1 hQ hμ μr f σV σH

/-- **[P4.h13.reg.c.ladder.F1] The region term `T_{T} Γ` of the rung**, `F₁`, on every labelling: the convolution
of the one-loop kernel `disOneLoop … (ladderG f)` (which contains the labelling factor) with the bare tree PDF. -/
theorem evalD_ladder_relabel_F1 {D : DimReg} (ren : MSbarScheme th D) (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf)
    (hT : T.CollinearScaling) {x Q μ : ℝ} (hx : 0 < x) (hx1 : x < 1) (hQ : 0 < Q) (hμ : 0 < μ) (μr : ℝ) (f : Fin th.nf)
    (σV : Equiv.Perm (Fin (ladderG f).g.nV)) (σH : Equiv.Perm (Fin (ladderG f).g.nH)) :
    targetTermD ct T .F1 x Q μ ((ladderG f).relabel σV σH) =ᶠ[𝓝[≠] 0] fun ε =>
      conv (disOneLoop th radialDimReg ct (.quark f) (ladderG f) .F1 Q μ ε) (ren.pdfBare T 0 (.quark f) μr ε) x := by
  simpa only [StructFn.weight, ofReal_one, one_mul] using evalD_ladder_relabel_all .F1 ren ct T hT hx hx1 hQ hμ μr f σV σH

/-- **[P4.h13.reg.c.sum] The class sum** of the region terms `T_{T} Γ` over the labellings of the rung. -/
theorem sum_targetTermD_ladder {D : DimReg} (ren : MSbarScheme th D) (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf)
    (hT : T.CollinearScaling) {x Q μ : ℝ} (hx : 0 < x) (hx1 : x < 1) (hQ : 0 < Q) (hμ : 0 < μ) (μr : ℝ) (f : Fin th.nf) :
    (fun ε => ∑ Γ ∈ labellings (ladderG f), targetTermD ct T .F2 x Q μ Γ ε) =ᶠ[𝓝[≠] 0] fun ε =>
      ((Nat.factorial 5 * Nat.factorial 12 : ℕ) : ℂ) * ((x : ℂ) *
        conv (disOneLoop th radialDimReg ct (.quark f) (ladderG f) .F2 Q μ ε) (ren.pdfBare T 0 (.quark f) μr ε) x) := by
  exact sum_targetTermD_of_relabel (card_labellings_real f).1 fun σV σH =>
    evalD_ladder_relabel ren ct T hT hx hx1 hQ hμ μr f σV σH

/-- **[P4.h13.reg.c.ladder.sum.F1] The class sum** of the region terms `T_{T} Γ` over the labellings of the rung, `F₁`. -/
theorem sum_targetTermD_ladder_F1 {D : DimReg} (ren : MSbarScheme th D) (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf)
    (hT : T.CollinearScaling) {x Q μ : ℝ} (hx : 0 < x) (hx1 : x < 1) (hQ : 0 < Q) (hμ : 0 < μ) (μr : ℝ) (f : Fin th.nf) :
    (fun ε => ∑ Γ ∈ labellings (ladderG f), targetTermD ct T .F1 x Q μ Γ ε) =ᶠ[𝓝[≠] 0] fun ε =>
      ((Nat.factorial 5 * Nat.factorial 12 : ℕ) : ℂ) *
        conv (disOneLoop th radialDimReg ct (.quark f) (ladderG f) .F1 Q μ ε) (ren.pdfBare T 0 (.quark f) μr ε) x := by
  exact sum_targetTermD_of_relabel (card_labellings_real f).1 fun σV σH =>
    evalD_ladder_relabel_F1 ren ct T hT hx hx1 hQ hμ μr f σV σH

end Value

end DISFact.RegionReal
