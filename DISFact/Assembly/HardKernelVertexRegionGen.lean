import DISFact.Assembly.HardKernelVertexRegionLimit

/-!
# [P4.h13.reg.e14.a] Region values from a pre-integrand of vertex form

The steps [P4.h13.reg.e12], [P4.h13.reg.e13] for any two-loop term with one cut line whose pre-integrand is a
constant times a target density times the vertex kernel `vertexM s` [P4.h13.u24]. This covers every labelling,
both sides of the cut and both flows.
-/

namespace DISFact.HardKernelReal

open MeasureTheory Complex Set Filter Topology _root_.DISFact.GE _root_.DISFact.PartonicEval
  _root_.DISFact.OrderTwo

variable {nf : ℕ} {Γ : CutGraph nf}

/-- **[P4.h13.reg.e14.a.h1]** The kernel is integrable in `l⁻` on both sides of the cut, for `X ≠ 0, 1`. -/
theorem integrable_vertexM (s : Bool) {Q x : ℝ} (R : ℝ) (hx0 : x ≠ 0) (hx1 : x ≠ 1) (ε : ℂ) {η : ℝ}
    (hη : 0 < η) : Integrable (vertexM s Q x R ε η) := by
  cases s
  · exact (Complex.conjCLE : ℂ →L[ℝ] ℂ).integrable_comp
      (integrable_vertexMinus (Q := Q) R hx0 hx1 ((starRingEnd ℂ) ε) hη)
  · exact integrable_vertexMinus (Q := Q) R hx0 hx1 ε hη

/-- **[P4.h13.reg.e14.a.d1]** A two-loop term with one cut line and a pre-integrand of vertex form: constant
`C ε`, target density `dens` at `(k̂⁺, ±k⁻, ±k_T)`, kernel at `X = −b l⁺/k̂⁺`; `s` is the side of the cut. -/
structure VertexForm (t : Term Γ) (s : Bool) (o u : Fin Γ.g.loops) (hq : Fin Γ.g.nH) (a b : ℤ)
    (Q pp qm : ℝ) (C : ℂ → ℂ) (dens : LC → ℂ) : Prop where
  one : OneCutLoop t o u hq a
  loops : Γ.g.loops = 2
  pdf : t.kin.pdf = none
  pct : t.pdfCt = none
  ons : onShellInsertion t = false
  shape : hardShape t.route = .one u (Pi.single u 1)
  q : t.factorTerm.kin.q = ⟨-pp, qm, 0⟩
  hb : b = 1 ∨ b = -1
  pre : ∀ (ℓ : LoopMomenta Γ) (m ρ η : ℝ) (ε : ℂ), ε ≠ 0 →
    preIntegrandD t ⟨Pi.single u 1, oneCutMom o u a t.factorTerm.kin.q.plus ℓ m, -ρ ^ 2, true⟩ η (4 - 2 * ε) =
      C ε * dens ⟨pp, a * (ℓ o).1, (a : ℝ) • (ℓ o).2⟩ *
        vertexM s Q (-(b * (ℓ u).1) / pp) (‖(ℓ u).2‖ ^ 2 + ρ ^ 2) ε η (pp * -(b * m))

/-- **[P4.h13.reg.e14.a.d2]** The constant of the region value, as [P4.h13.reg.e12.d1]. -/
noncomputable def vertexFormConst (C : ℂ → ℂ) (qm : ℝ) (ε : ℂ) : ℂ :=
  ((2 * Real.pi : ℂ) ^ 8)⁻¹ * (2 * Real.pi : ℂ) ^ (2 * ε) * ((Real.pi : ℂ) / qm) * C ε

/-- **[P4.h13.reg.e14.a.h2]** It is meromorphic at `ε = 0` if `C` is. -/
theorem meromorphicAt_vertexFormConst {C : ℂ → ℂ} (hC : MeromorphicAt C 0) (qm : ℝ) :
    MeromorphicAt (vertexFormConst C qm) 0 := by
  have h2 : MeromorphicAt (fun ε : ℂ => (2 * Real.pi : ℂ) ^ (2 * ε)) 0 := by
    have : AnalyticAt ℂ (fun ε : ℂ => ((2 * Real.pi : ℝ) : ℂ) ^ (2 * ε)) 0 :=
      analyticAt_const.cpow (by fun_prop) (ofReal_mem_slitPlane.mpr (by positivity))
    simpa using this.meromorphicAt
  exact (((MeromorphicAt.const _ 0).mul h2).mul (MeromorphicAt.const _ 0)).mul hC

namespace VertexForm

variable {t : Term Γ} {s : Bool} {o u : Fin Γ.g.loops} {hq : Fin Γ.g.nH} {a b : ℤ} {Q pp qm : ℝ}
  {C : ℂ → ℂ} {dens : LC → ℂ}

/-- **[P4.h13.reg.e14.a.h3]** The value [GE.E29l] at fixed `l⁺`, `l_T`, for `X ≠ 0, 1`. -/
theorem termEvalDBlobAt_eq (h : VertexForm t s o u hq a b Q pp qm C dens) (hp : 0 < pp) (hqm : 0 < qm)
    (ℓ : LoopMomenta Γ) (ρ : ℝ) {η : ℝ} (hη : 0 < η) {ε : ℂ} (hε : ε ≠ 0)
    (h0 : -(b * (ℓ u).1) / pp ≠ 0) (h1 : -(b * (ℓ u).1) / pp ≠ 1) :
    termEvalDBlobAt t true (Pi.single u 1) (-ρ ^ 2) ℓ η ε =
      (vertexFormConst C qm ε * dens ⟨pp, a * (ℓ o).1, (a : ℝ) • (ℓ o).2⟩ * (pp : ℂ)⁻¹) *
          ∫ m : ℝ, vertexM s Q (-(b * (ℓ u).1) / pp) (‖(ℓ u).2‖ ^ 2 + ρ ^ 2) ε η m := by
  have hpre := fun m => h.pre ℓ m ρ η ε hε
  set X : ℝ := -(b * (ℓ u).1) / pp with hX
  have hs : ∀ m : ℝ, pp * -(b * m) = (-(pp * b)) * m := fun m => by ring
  have ha : -(pp * (b : ℝ)) ≠ 0 := by
    rcases h.hb with e | e <;> rw [e] <;> simp [hp.ne']
  have habs : |(-(pp * (b : ℝ)))⁻¹| = pp⁻¹ := by
    rw [abs_inv, abs_neg, abs_mul, abs_of_pos hp]
    rcases h.hb with e | e <;> rw [e] <;> simp
  have hV := integrable_vertexM s (Q := Q) (‖(ℓ u).2‖ ^ 2 + ρ ^ 2) h0 h1 ε hη
  have hint : Integrable fun m : ℝ => preIntegrandD t ⟨Pi.single u 1,
      oneCutMom o u a t.factorTerm.kin.q.plus ℓ m, -ρ ^ 2, true⟩ η (4 - 2 * ε) := by
    simp only [hpre, hs]
    exact (hV.comp_mul_left' ha).const_mul _
  have hL : 4 * Γ.g.loops = 8 := by rw [h.loops]
  have hq2 : t.factorTerm.kin.q.minus = qm := congrArg LC.minus h.q
  refine (h.one.termEvalDBlobAt_eq (-ρ ^ 2) η ℓ ε hint).trans ?_
  rw [hq2, ite_eq_left hqm, abs_of_pos hqm]
  have hI : ∫ m : ℝ, preIntegrandD t ⟨Pi.single u 1,
      oneCutMom o u a t.factorTerm.kin.q.plus ℓ m, -ρ ^ 2, true⟩ η (4 - 2 * ε) =
      C ε * dens ⟨pp, a * (ℓ o).1, (a : ℝ) • (ℓ o).2⟩ *
          ((pp : ℂ)⁻¹ * ∫ m : ℝ, vertexM s Q X (‖(ℓ u).2‖ ^ 2 + ρ ^ 2) ε η m) := by
    simp only [hpre, hs]
    rw [integral_const_mul, Measure.integral_comp_mul_left, habs, real_smul, ofReal_inv]
  refine (congrArg (fun z => _ * (_ * z)) hI).trans ?_
  rw [hL]
  unfold vertexFormConst
  push_cast
  ring

set_option maxHeartbeats 1000000 in
/-- **[P4.h13.reg.e14.a.h4]** The hard loop's value [GE.E29n]. -/
theorem hardValueOne_eq (h : VertexForm t s o u hq a b Q pp qm C dens) (hQ0 : 0 < Q) (hp : 0 < pp)
    (hqm : 0 < qm) (z : {k // k ≠ u} → LF.Momentum) {η : ℝ} (hη : 0 < η) {ε : ℂ} (hε : ε ≠ 0)
    (hε1 : ‖ε‖ < 1) :
    hardValueOne radialDimReg t u (Pi.single u 1) z η ε =
      vertexFormConst C qm ε *
        dens ⟨pp, a * (z ⟨o, h.one.ne⟩).1, (a : ℝ) • (z ⟨o, h.one.ne⟩).2⟩ *
        ∫ X in Ioo (0 : ℝ) 1, radialDimReg.integral (FR.transverseDim ε) 2
          (fun v ρ => ∫ m : ℝ, vertexM s Q X (‖v‖ ^ 2 + ρ ^ 2) ε η m) := by
  have hwo : ∀ lp v, withHard u z lp v o = z ⟨o, h.one.ne⟩ := fun lp v => by
    simp [withHard, h.one.ne]
  have hwu : ∀ lp v, withHard u z lp v u = (lp, v) := fun lp v => by simp [withHard]
  set dn := dens ⟨pp, a * (z ⟨o, h.one.ne⟩).1, (a : ℝ) • (z ⟨o, h.one.ne⟩).2⟩ with hdens
  set G : ℝ → ℂ := fun X => radialDimReg.integral (FR.transverseDim ε) 2
    (fun v ρ => ∫ m : ℝ, vertexM s Q X (‖v‖ ^ 2 + ρ ^ 2) ε η m) with hGd
  set c : ℝ := -(b : ℝ) / pp with hc
  have hc0 : c ≠ 0 := by rw [hc]; rcases h.hb with e | e <;> rw [e] <;> simp [hp.ne']
  have habs : |c⁻¹| = pp := by
    rw [hc, abs_inv, abs_div, abs_neg, abs_of_pos hp]
    rcases h.hb with e | e <;> rw [e] <;> simp
  have hX : ∀ lp : ℝ, -((b : ℝ) * lp) / pp = c * lp := fun lp => by rw [hc]; ring
  unfold hardValueOne
  rw [show pinPlus t u = none from pinPlus_dis _ h.pdf _, h.one.hard]
  dsimp only
  have hae : (fun lp : ℝ => radialDimReg.integral (FR.transverseDim ε) 2 fun v ρ =>
      termEvalDBlobAt t true (Pi.single u 1) (-ρ ^ 2) (withHard u z lp v) η ε) =ᵐ[volume]
      fun lp => (vertexFormConst C qm ε * dn * (pp : ℂ)⁻¹) * G (c * lp) := by
    have hz : ∀ᵐ lp : ℝ, lp ∉ ({0, c⁻¹} : Set ℝ) :=
      measure_eq_zero_iff_ae_notMem.1 ((Set.toFinite _).measure_zero _)
    filter_upwards [hz] with lp hlp
    simp only [mem_insert_iff, mem_singleton_iff, not_or] at hlp
    have h0 : c * lp ≠ 0 := mul_ne_zero hc0 hlp.1
    have h1 : c * lp ≠ 1 := fun e => hlp.2 (eq_inv_of_mul_eq_one_right e)
    rw [hGd]
    dsimp only
    rw [← radialDimReg_vertexM_const_mul _ s hQ0 h0 h1 hε hε1 hη]
    refine congrArg (radialDimReg.integral (FR.transverseDim ε) 2) (funext fun v => funext fun ρ => ?_)
    have := h.termEvalDBlobAt_eq hp hqm (withHard u z lp v) ρ hη hε
      (by rw [hwu, hX]; exact h0) (by rw [hwu, hX]; exact h1)
    rw [this, hwu, hwo, hX]
  rw [integral_congr_ae hae, integral_const_mul, Measure.integral_comp_mul_left, habs, real_smul, hGd,
    integral_radialDimReg_vertexM_support 2 s hQ0 ε hη]
  have hpC : (pp : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  field_simp

/-- **[P4.h13.reg.e14.a.h5]** The outer integral at `η > 0`. -/
theorem integral_hardValueOne (h : VertexForm t s o u hq a b Q pp qm C dens) (hQ0 : 0 < Q) (hp : 0 < pp)
    (hqm : 0 < qm) {η : ℝ} (hη : 0 < η) {ε : ℂ} (hε : ε ≠ 0) (hε1 : ‖ε‖ < 1) :
    ∫ z, hardValueOne radialDimReg t u (Pi.single u 1) z η ε
        ∂pinMeasure (fun i : {i // i ≠ u} => pinPlus t i.1) =
      vertexFormConst C qm ε * (∫ p : LF.Momentum, dens ⟨pp, p.1, p.2⟩) *
        ∫ X in Ioo (0 : ℝ) 1, radialDimReg.integral (FR.transverseDim ε) 2
          (fun v ρ => ∫ m : ℝ, vertexM s Q X (‖v‖ ^ 2 + ρ ^ 2) ε η m) := by
  refine (integral_one_loop t h.pdf h.one.ne h.one.all _
    (fun p => vertexFormConst C qm ε * dens ⟨pp, ((a : ℝ) • p).1, ((a : ℝ) • p).2⟩ *
      ∫ X in Ioo (0 : ℝ) 1, radialDimReg.integral (FR.transverseDim ε) 2
        (fun v ρ => ∫ m : ℝ, vertexM s Q X (‖v‖ ^ 2 + ρ ^ 2) ε η m))
    fun z => h.hardValueOne_eq hQ0 hp hqm z hη hε hε1).trans ?_
  rw [integral_mul_const, integral_const_mul,
    integral_sign_smul h.one.ha fun p => dens ⟨pp, p.1, p.2⟩]

/-- **[P4.h13.reg.e14.a.h6]** The limit `η → 0⁺` of the outer integral, for `Re ε < 0`. -/
theorem tendsto_integral_hardValueOne (h : VertexForm t s o u hq a b Q pp qm C dens) (hQ0 : 0 < Q)
    (hp : 0 < pp) (hqm : 0 < qm) {μ : ℝ} (hμ : 0 < μ) {ε : ℂ} (hε : ε.re < 0) (hε1 : ‖ε‖ < 1) :
    Tendsto (fun η : ℝ => ∫ z, hardValueOne radialDimReg t u (Pi.single u 1) z η ε
        ∂pinMeasure (fun i : {i // i ≠ u} => pinPlus t i.1)) (𝓝[>] 0)
      (𝓝 (vertexFormConst C qm ε * (∫ p : LF.Momentum, dens ⟨pp, p.1, p.2⟩) *
        (sgI s / I * vertexKernelLimit μ Q ε))) := by
  have h0 : ε ≠ 0 := fun e => by simp [e] at hε
  have hA := vertexNorm_ne_zero hμ ε
  have hT := (tendsto_vertexFormFactor_parallel one_le_two s μ hQ0 hε hε1).const_mul
    (2 * (Real.pi : ℂ) * FR.loopFactor ε * FR.couplingSqFactor μ ε * FR.CF)⁻¹
  have hk : sgI s / I * vertexKernelLimit μ Q ε =
      (2 * (Real.pi : ℂ) * FR.loopFactor ε * FR.couplingSqFactor μ ε * FR.CF)⁻¹ *
        (-8 * Real.pi * sgI s * Q ^ 2 * (1 - ε) * PartonicV.vertexFormFactor radialDimReg μ (Q ^ 2) ε) := by
    unfold vertexKernelLimit
    generalize (2 * (Real.pi : ℂ) * FR.loopFactor ε * FR.couplingSqFactor μ ε * FR.CF)⁻¹ = c
    have hI := I_ne_zero
    field_simp
  rw [hk]
  refine (hT.const_mul (vertexFormConst C qm ε * (∫ p : LF.Momentum, dens ⟨pp, p.1, p.2⟩))).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with η hη
  rw [h.integral_hardValueOne hQ0 hp hqm hη h0 hε1, inv_mul_cancel_left₀ hA]

/-- **[P4.h13.reg.e14.a] The bare value [GE.E30]** of a term of vertex form near `ε = 0`. -/
theorem termEvalDBare_eq (h : VertexForm t s o u hq a b Q pp qm C dens) (hC : MeromorphicAt C 0)
    (hQ0 : 0 < Q) (hp : 0 < pp) (hqm : 0 < qm) {μ : ℝ} (hμ : 0 < μ) :
    termEvalDBare radialDimReg t =ᶠ[𝓝[≠] 0] fun ε =>
      ctCoeff t ε * FR.couplingFactor t.kin.μ ε (Γ.g.gPower - 2 * ctOrderSum (Γ := Γ)) *
        (vertexFormConst C qm ε * (∫ p : LF.Momentum, dens ⟨pp, p.1, p.2⟩) *
          (sgI s / I * vertexKernelLimit μ Q ε)) := by
  have hl : DR.limCont (fun (η : ℝ) (ε : ℂ) => ∫ z, hardValueOne radialDimReg t u (Pi.single u 1) z η ε
      ∂pinMeasure (fun i : {i // i ≠ u} => pinPlus t i.1)) =ᶠ[𝓝[≠] 0]
      fun ε => vertexFormConst C qm ε * (∫ p : LF.Momentum, dens ⟨pp, p.1, p.2⟩) *
          (sgI s / I * vertexKernelLimit μ Q ε) := by
    refine DR.limCont_eventuallyEq (((meromorphicAt_vertexFormConst hC qm).mul
      (MeromorphicAt.const _ _)).mul ((MeromorphicAt.const _ _).mul
        (meromorphicAt_vertexKernelLimit hμ hQ0))) ?_
    have hb : ∀ᶠ z in 𝓝[{z : ℂ | z.re < 0}] (0 : ℂ), z ∈ Metric.ball (0 : ℂ) 1 :=
      nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 one_pos)
    filter_upwards [hb, self_mem_nhdsWithin] with z hz hre
    exact h.tendsto_integral_hardValueOne hQ0 hp hqm hμ hre (mem_ball_zero_iff.1 hz)
  filter_upwards [hl] with ε hε
  unfold termEvalDBare
  rw [h.pct, h.ons, h.shape]
  simp only [Option.isSome_none, Bool.or_self, Bool.false_eq_true, ite_false]
  exact congrArg _ hε

end VertexForm

/-! ### Relabelling -/

variable {σV : Equiv.Perm (Fin Γ.g.nV)} {σH : Equiv.Perm (Fin Γ.g.nH)}

/-- **[P4.h13.reg.e14.b.h1]** The one-cut data of a term of a labelling are those of its pull-back. -/
theorem _root_.DISFact.GE.OneCutLoop.of_unrelabel {t : Term (Γ.relabel σV σH)} {k j : Fin Γ.g.loops} {hq : Fin Γ.g.nH}
    {a : ℤ} (h : OneCutLoop t.unrelabel k j hq a) :
    OneCutLoop (Γ := Γ.relabel σV σH) t k j (σH hq) a where
  ne := h.ne
  all := h.all
  reps := by
    have := cutReps_relabel_perm (Γ := Γ) (σV := σV) (σH := σH)
    rw [h.reps] at this
    have h2 : (cutReps (Γ := Γ.relabel σV σH)).Perm [σH hq] := this
    exact List.perm_singleton.1 h2
  ha := h.ha
  qk := h.qk
  qj := h.qj
  ek := (eikCoord_unrelabel t.route k).trans h.ek
  hard := h.hard
  pq := h.pq
  lq := h.lq
  mom := h.mom

/-- **[P4.h13.reg.e14.b.h2]** The vertex form of a term of a labelling, from that of its pull-back and the
transport of the pre-integrand. -/
theorem VertexForm.of_unrelabel {t : Term (Γ.relabel σV σH)} {s : Bool} {o u : Fin Γ.g.loops}
    {hq : Fin Γ.g.nH} {a b : ℤ} {Q pp qm : ℝ} {C : ℂ → ℂ} {dens : LC → ℂ}
    (h : VertexForm t.unrelabel s o u hq a b Q pp qm C dens) (hct : t.pdfCt = none)
    (hpre : ∀ (L : FullLoop Γ) (lsq η : ℝ) (d : ℂ),
      preIntegrandD t ⟨Pi.single u 1, L, lsq, true⟩ η d =
        preIntegrandD t.unrelabel ⟨Pi.single u 1, L, lsq, true⟩ η d) :
    VertexForm (Γ := Γ.relabel σV σH) t s o u (σH hq) a b Q pp qm C dens where
  one := h.one.of_unrelabel
  loops := h.loops
  pdf := h.pdf
  pct := hct
  ons := (onShellInsertion_unrelabel_term t).trans h.ons
  shape := (hardShape_unrelabel t.route).trans h.shape
  q := h.q
  hb := h.hb
  pre := fun ℓ m ρ η ε hε => (hpre _ _ _ _).trans (h.pre ℓ m ρ η ε hε)

end DISFact.HardKernelReal
