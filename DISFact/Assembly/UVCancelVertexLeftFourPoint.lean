import DISFact.Assembly.UVCancelVertexLeftFourSum
import DISFact.Assembly.LinePolesIntegral

/-!
# `A₀` on `vertexLeft` at one point, and its `l⁻` integral for a general term (B62 V9.3 c)

`ℓ'` is a loop point that agrees with `ℓ` in the outer loop. No `Function.update`, no region term: both blow up
the elaboration.
-/

namespace DISFact

open Chain Polynomial MeasureTheory Filter GE
open scoped Topology

variable {th : QCDTheory}

/-- **[R.15a.3.p2.v112a]** [R.15a.3.p2.v109] at a point `ℓ'` over the outer point `ℓ`, with the data read at `ℓ`. -/
theorem vertexLeft_uvLogCoeff_point (f : Fin th.nf) (t : GE.Term (CtGraphs.vertexLeft f))
    {o u : Fin (CtGraphs.vertexLeft f).g.loops}
    (hC : GE.Centre (CtGraphs.vertexLeftQFrame false f) t.route 1 o u)
    (hq2 : t.route.qCoeff 2 = 0) (hq4 : t.route.qCoeff 4 = 0)
    (hq5 : t.route.qCoeff 5 = t.route.qCoeff 7) (θ : ℝ)
    (hl4 : ∀ L, (t.factorTerm.lsub 4).apply L u = L u) (hl2 : ∀ L, (t.factorTerm.lsub 2).apply L u = L u)
    (hl2o : ∀ L, (t.factorTerm.lsub 2).apply L o = ⟨(L o).plus, θ * (L o).minus, θ • (L o).perp⟩)
    (hl5 : ∀ L, (t.factorTerm.lsub 5).apply L u = L u)
    (hl5o : ∀ L, (t.factorTerm.lsub 5).apply L o = ⟨(L o).plus, θ * (L o).minus, θ • (L o).perp⟩)
    (hl7 : ∀ L, (t.factorTerm.lsub 7).apply L o = ⟨(L o).plus, θ * (L o).minus, θ • (L o).perp⟩)
    {ℓ ℓ' : LoopMomenta (CtGraphs.vertexLeft f)} (hℓ : ℓ' o = ℓ o) {l : ℝ} (hl : (ℓ' u).1 = l)
    {P D e : ℝ} {F : ℂ} {φ : Matrix (Fin 4) (Fin 4) ℂ →ₗ[ℂ] ℂ}
    (hD : D = θ * vertexLeftDelta f t o u (ℓ o).1) (he : e = vertexLeftE f t u)
    {B : Fin 3 → ℝ} {w : Fin 3 → EuclideanSpace ℝ (Fin 2)} {N : EuclideanSpace ℝ (Fin 2) → ℂ[X]}
    (h : GE.ShellForm t u ℓ' 1 ![2 * (ℓ' u).1, 2 * ((ℓ' u).1 + D + e), 2 * ((ℓ' u).1 + D)] B ![1, 1, 1] w N)
    (hB : LF.circleB B ![1, 1, 1] w = fun v j => GE.lineB t.factorTerm o u ℓ' v P 0 (vertexLeftLines j))
    (hN : ∀ v (y : ℝ), (N v).eval (y : ℂ) = F * (vertexLeftKappa f t.factorTerm * φ
      (vertexLeftNumMat f t.factorTerm ⟨Pi.single u 1, GE.frameLoops o u ℓ' v P y, 0, true⟩ (4 - 2 * 0)))) :
    uvLogCoeff (GE.uvBarInput t u ℓ' 0) = LF.loopA0 (fun n => l + ![D + e, D, 0] n)
      ![t.route.loopCoeff 2 u * (t.route.loopCoeff 7 o * P + t.route.qCoeff 7 * t.factorTerm.kin.q.plus),
        t.route.loopCoeff 2 u * (t.route.loopCoeff 7 o * P), 0]
      ![fun i => t.route.loopCoeff 2 u * (θ * t.route.loopCoeff 7 o) * (ℓ o).2 i,
        fun i => t.route.loopCoeff 2 u * (θ * t.route.loopCoeff 7 o) * (ℓ o).2 i, 0]
      (vertexLeftBil f t.factorTerm F φ (t.factorTerm.propMom 7 (GE.frameLoops o u ℓ 0 P 0))) := by
  have hcut : ∀ v y, t.factorTerm.propMom 7 (GE.frameLoops o u ℓ' v P y) =
      t.factorTerm.propMom 7 (GE.frameLoops o u ℓ 0 P 0) := fun v y =>
    vertexLeft_cut_mom f t.factorTerm hC (g := fun k => ⟨k.plus, θ * k.minus, θ • k.perp⟩) hl7 hℓ v P y
  have h5 := vertexLeft_uvLogCoeff_cross f t hC hq2 hq4 hq5 θ hl4 hl2 hl2o hl5 hl5o ℓ' hcut
    (by rw [hℓ]; exact hD) he h hB hN
  rw [hℓ, hl] at h5
  exact h5

/-- **[R.15a.3.p2.v112b]** `A₀(b)` at a point `ℓ'` over the outer point `ℓ`. -/
theorem vertexLeft_uvLogCoeff_exact (f : Fin th.nf) (b : GE.Term (CtGraphs.vertexLeft f))
    (hp : b.pairProj = []) (hpdf : b.kin.pdf = none) (hins : ∀ h, b.ins h = 1)
    (hres : ∀ e, b.res e = none) (h4 : b.gnum 4 = .feynman) (h9 : b.gnum 9 = .feynman)
    (hξ : b.kin.gaugeParam = 1) (hv : b.vsub 0 = GE.MomSub.id _) (hl : ∀ h, b.lsub h = GE.MomSub.id _)
    (hh : b.hardPlus = none) {o u : Fin (CtGraphs.vertexLeft f).g.loops}
    (hC : GE.Centre (CtGraphs.vertexLeftQFrame false f) b.route 1 o u)
    (hq2 : b.route.qCoeff 2 = 0) (hq4 : b.route.qCoeff 4 = 0)
    (hq5 : b.route.qCoeff 5 = b.route.qCoeff 7) {ℓ ℓ' : LoopMomenta (CtGraphs.vertexLeft f)}
    (hℓ : ℓ' o = ℓ o) {l : ℝ} (hlu : (ℓ' u).1 = l)
    (ho : VertexLeftOuter f b o u (ℓ o).1) (hi : VertexLeftInner f b o u (ℓ o).1 l) :
    uvLogCoeff (GE.uvBarInput b u ℓ' 0) =
      LF.loopA0 (fun n => l + ![vertexLeftDelta f b o u (ℓ o).1 + vertexLeftE f b u,
          vertexLeftDelta f b o u (ℓ o).1, 0] n)
        ![b.route.loopCoeff 2 u * (b.route.loopCoeff 7 o * GE.exactPlus b 7 o ℓ +
            b.route.qCoeff 7 * b.factorTerm.kin.q.plus),
          b.route.loopCoeff 2 u * (b.route.loopCoeff 7 o * GE.exactPlus b 7 o ℓ), 0]
        ![fun i => b.route.loopCoeff 2 u * (1 * b.route.loopCoeff 7 o) * (ℓ o).2 i,
          fun i => b.route.loopCoeff 2 u * (1 * b.route.loopCoeff 7 o) * (ℓ o).2 i, 0]
        (vertexLeftBil f b.factorTerm (GE.exactFactor b 7 o ℓ) (vertexLeftEntry f b o u ℓ (GE.exactPlus b 7 o ℓ))
          (b.factorTerm.propMom 7 (GE.frameLoops o u ℓ 0 (GE.exactPlus b 7 o ℓ) 0))) := by
  have hid : ∀ h L j, (b.factorTerm.lsub h).apply L j = L j := fun h L j => by
    change (b.lsub h).apply L j = _
    rw [hl, GE.MomSub.id_apply]
  have hid' : ∀ h L, (b.factorTerm.lsub h).apply L o =
      ⟨(L o).plus, 1 * (L o).minus, (1 : ℝ) • (L o).perp⟩ := fun h L => by
    rw [hid, one_mul, one_smul]
  have hP : GE.exactPlus b 7 o ℓ' = GE.exactPlus b 7 o ℓ := by unfold GE.exactPlus; rw [hℓ]
  have hE : GE.exactFactor b 7 o ℓ' = GE.exactFactor b 7 o ℓ := by unfold GE.exactFactor; rw [hℓ]
  obtain ⟨B, w, N, h1, h2, h3⟩ := vertexLeft_shellForm_exact f b hp hpdf hins hres h4 h9 hξ hv hl hh hC hq2 hq4 hq5
    ℓ' (by rw [hℓ]; exact ho) (by rw [hℓ, hlu]; exact hi)
  rw [hP, hE, (vertexLeft_weight_congr f b hv hC hℓ _).1] at h3
  rw [hP] at h2
  rw [hℓ] at h1
  exact vertexLeft_uvLogCoeff_point f b hC hq2 hq4 hq5 1 (fun L => hid 4 L u) (fun L => hid 2 L u) (hid' 2)
    (fun L => hid 5 L u) (hid' 5) (hid' 7) hℓ hlu (one_mul _).symm rfl h1 h2 h3

/-- **[R.15a.3.p2.v112c]** The tree matrix with the momentum of the cut line under a name. -/
theorem vertexLeftTreeMat_eq (f : Fin th.nf) (t : GE.Term (CtGraphs.vertexLeft f))
    (o u : Fin (CtGraphs.vertexLeft f).g.loops) (ℓ : LoopMomenta (CtGraphs.vertexLeft f)) (P : ℝ) {p : LC}
    (hp : p = t.factorTerm.propMom 7 (GE.frameLoops o u ℓ 0 P 0)) :
    vertexLeftTreeMat f t o u ℓ P = crossBorn (GE.photonSplit 4 t.factorTerm.kin.projectorP t.factorTerm.kin.q
      t.factorTerm.kin.Q t.factorTerm.kin.i) (DiracModel4.γ (cvec t.factorTerm.kin.projectorP)) (DiracModel4.γ (cvec p)) := by
  rw [hp, vertexLeftTreeMat]

/-- **[R.15a.3.p2.v112d] V9.3 c for `b`:** the `l⁻` integral of the closed form [R.15a.3.p2.v112b], for any factor `F`, functional `φ`
and `ℓ_o⁺ = P`. They stay variables: with [R.15a.3.p2.v98d] in their place the kernel check of this proof exceeds 8 GB. -/
theorem vertexLeft_integral_of_ae_exact (f : Fin th.nf) (t : GE.Term (CtGraphs.vertexLeft f))
    {o u : Fin (CtGraphs.vertexLeft f).g.loops} (ℓ : LoopMomenta (CtGraphs.vertexLeft f)) {D e P : ℝ} {F : ℂ}
    {φ : Matrix (Fin 4) (Fin 4) ℂ →ₗ[ℂ] ℂ} {p : LC} (hp : p = t.factorTerm.propMom 7 (GE.frameLoops o u ℓ 0 P 0))
    (hD : D ≠ 0) (he : e ≠ 0) (hs : D + e ≠ 0) {g : ℝ → ℂ} {r : Fin 3 → ℝ} {ρ : Fin 3 → Fin 2 → ℝ}
    (h : ∀ᵐ l : ℝ, g l = LF.loopA0 (fun n => l + ![D + e, D, 0] n) r ρ (vertexLeftBil f t.factorTerm F φ p)) :
    Integrable g ∧ ∫ l, g l = vertexLeftC f t * (F * φ (vertexLeftTreeMat f t o u ℓ P)) := by
  obtain ⟨i, h1⟩ := LF.integral_cross_of_ae hD he hs h
  refine ⟨i, h1.trans ?_⟩
  have h2 := vertexLeftBil_contract f t.factorTerm F φ p
  rw [← vertexLeftTreeMat_eq f t o u ℓ P hp] at h2
  rw [h2, vertexLeftC]
  generalize vertexLeftKappa f t.factorTerm = κ
  generalize F * φ (vertexLeftTreeMat f t o u ℓ P) = X
  ring

/-- **[R.15a.3.p2.v112e]** The cut line `7` at the hard kinematics is `(0, r q⁻, 0)`. -/
theorem vertexLeft_hard_cut_mom (f : Fin th.nf) (t : GE.Term (CtGraphs.vertexLeft f))
    {o u : Fin (CtGraphs.vertexLeft f).g.loops}
    (hC : GE.Centre (CtGraphs.vertexLeftQFrame false f) t.route 1 o u)
    (hl7 : ∀ L, (t.lsub 7).apply L o = ⟨(L o).plus, 0 * (L o).minus, (0 : ℝ) • (L o).perp⟩)
    (ℓ : LoopMomenta (CtGraphs.vertexLeft f)) :
    t.propMom 7 (GE.frameLoops o u ℓ 0 (-(t.route.loopCoeff 7 o * (t.route.qCoeff 7 * t.kin.q.plus))) 0) =
      ⟨0, t.route.qCoeff 7 * t.kin.q.minus, 0⟩ := by
  have hcu : t.route.loopCoeff 7 u = 0 := hC.cu
  have hco : (t.route.loopCoeff 7 o : ℝ) * t.route.loopCoeff 7 o = 1 := by
    have : t.route.loopCoeff 7 o = 1 ∨ t.route.loopCoeff 7 o = -1 := hC.co
    rcases this with h | h <;> rw [h] <;> norm_num
  have hz : (t.route.loopCoeff 7 o : ℝ) * -(t.route.loopCoeff 7 o * (t.route.qCoeff 7 * t.kin.q.plus)) =
      -(t.route.qCoeff 7 * t.kin.q.plus) := by linear_combination -(t.route.qCoeff 7 * t.kin.q.plus) * hco
  have Lo : (GE.frameLoops o u ℓ 0 (-(t.route.loopCoeff 7 o * (t.route.qCoeff 7 * t.kin.q.plus))) 0 o).plus =
      -(t.route.loopCoeff 7 o * (t.route.qCoeff 7 * t.kin.q.plus)) := by simp [GE.frameLoops]
  simp only [GE.Term.propMom, GE.lineMomentum_two _ _ _ hC.ne hC.all, hl7, hcu, Lo, hz, GE.Kin.q_perp]
  simp

/-- **[R.15a.3.p2.v112f]** The functional [R.15a.3.p2.v98b2] in the light-cone basis. -/
theorem traceFun_basis {ι : Type*} (c : ℂ) (S : Finset ι) (w : ι → ℂ) (i j : ι → Fin 4) (M : Matrix (Fin 4) (Fin 4) ℂ) :
    traceFun c S w i j M = c * tgtSum S w i j * (1 / 2) * Matrix.trace (M * lcBasis 0) := by
  have h : GE.D4.γ (GE.cvec ⟨1, 0, 0⟩) = lcBasis 0 := rfl
  simp only [traceFun, h, LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.mulRight_apply,
    Matrix.traceLinearMap_apply, mul_smul_comm, Matrix.trace_smul, smul_eq_mul]
  ring

/-- **[R.15a.3.p2.v112g]** The slashed vectors `(p, 0, 0)`, `(0, m, 0)`. -/
theorem slash_plus_minus (p m : ℝ) : DiracModel4.γ (cvec ⟨p, 0, 0⟩) = (p : ℂ) • lcBasis 0 ∧
    DiracModel4.γ (cvec ⟨0, m, 0⟩) = (m : ℂ) • lcBasis 1 := by
  constructor <;> rw [slash_eq_sum] <;> simp [Fin.sum_univ_four, LF.lineVec]

/-- **[R.15a.3.p2.v112h]** The target sum of `T_{0} b`: colour and target factor against the entries of `γ⁺/2`. -/
noncomputable def vertexLeftTgt (f : Fin th.nf) (t : GE.Term (CtGraphs.vertexLeft f))
    (o u : Fin (CtGraphs.vertexLeft f).g.loops) (ℓ : LoopMomenta (CtGraphs.vertexLeft f)) (P : ℝ) : ℂ :=
  tgtSum (Finset.univ.filter fun σ : GE.Assign (CtGraphs.vertexLeft f) => GE.tgtSpinOnly σ)
    (fun σ => GE.colorFactorD t.factorTerm σ * GE.targetFactor t σ (GE.frameLoops o u ℓ 0 P 0) 0)
    (fun σ => GE.spin4 ((CtGraphs.vertexLeft f).g.field 1) (σ 1).1)
    (fun σ => GE.spin4 ((CtGraphs.vertexLeft f).g.field 0) (σ 0).1)

/-- **[R.15a.3.p2.v112h]** -/
theorem vertexLeftTrace_eq (f : Fin th.nf) (t : GE.Term (CtGraphs.vertexLeft f))
    (o u : Fin (CtGraphs.vertexLeft f).g.loops) (ℓ : LoopMomenta (CtGraphs.vertexLeft f)) (P : ℝ) (M : Matrix (Fin 4) (Fin 4) ℂ) :
    vertexLeftTrace f t o u ℓ P M =
      vertexLeftPref f * vertexLeftTgt f t o u ℓ P * (1 / 2) * Matrix.trace (M * lcBasis 0) :=
  traceFun_basis _ _ _ _ _ _

/-- **[R.15a.3.p2.v112i] The tree value `T_{0} B` in closed form:** `4 a (r q⁻)` times the constants, `a` the metric part
of the photon split. -/
theorem vertexLeftTreeHard_eq (f : Fin th.nf) (t : GE.Term (CtGraphs.vertexLeft f)) {pp : ℝ}
    (hP : t.factorTerm.kin.projectorP = ⟨pp, 0, 0⟩) {o u : Fin (CtGraphs.vertexLeft f).g.loops}
    (hC : GE.Centre (CtGraphs.vertexLeftQFrame false f) t.route 1 o u)
    (hl7 : ∀ L, (t.factorTerm.lsub 7).apply L o = ⟨(L o).plus, 0 * (L o).minus, (0 : ℝ) • (L o).perp⟩)
    (ℓ : LoopMomenta (CtGraphs.vertexLeft f)) :
    vertexLeftTreeHard f t o u ℓ = vertexLeftHardFactor f t * (vertexLeftPref f * vertexLeftTgt f t o u ℓ
      (-(t.route.loopCoeff 7 o * (t.route.qCoeff 7 * t.factorTerm.kin.q.plus))) * 4 *
        (GE.photonSplit 4 t.factorTerm.kin.projectorP t.factorTerm.kin.q t.factorTerm.kin.Q t.factorTerm.kin.i).1 *
        ((t.route.qCoeff 7 * t.factorTerm.kin.q.minus : ℝ) : ℂ)) := by
  have hm := vertexLeft_hard_cut_mom f t.factorTerm hC hl7 ℓ
  rw [show t.factorTerm.route = t.route from rfl] at hm
  unfold vertexLeftTreeHard vertexLeftTreeMat
  dsimp only
  rw [vertexLeftTrace_eq, hm, (slash_plus_minus 0 _).2]
  generalize GE.photonSplit 4 t.factorTerm.kin.projectorP t.factorTerm.kin.q t.factorTerm.kin.Q
    t.factorTerm.kin.i = ab
  rw [hP, (slash_plus_minus pp 0).1, (crossBil_trace ab _ _).2.2.2.2.2]
  ring

/-- **[R.15a.3.p2.v112j] V9.3 c for a term with the hard kinematics of `T_{0} b`:** `∫ dl⁻ A₀ = −c T_{0} B`, from the
closed form with `θ = 0`. The gluon and the quark line `2` have the same minus component: [R.15a.3.p2.v111b]. -/
theorem vertexLeft_integral_of_ae_target (f : Fin th.nf) (t : GE.Term (CtGraphs.vertexLeft f)) {pp : ℝ}
    (hP : t.factorTerm.kin.projectorP = ⟨pp, 0, 0⟩) {o u : Fin (CtGraphs.vertexLeft f).g.loops}
    (hC : GE.Centre (CtGraphs.vertexLeftQFrame false f) t.route 1 o u)
    (hl7 : ∀ L, (t.factorTerm.lsub 7).apply L o = ⟨(L o).plus, 0 * (L o).minus, (0 : ℝ) • (L o).perp⟩)
    (ℓ : LoopMomenta (CtGraphs.vertexLeft f)) {e P : ℝ} (he : e ≠ 0)
    (hPd : P = -(t.route.loopCoeff 7 o * (t.route.qCoeff 7 * t.factorTerm.kin.q.plus)))
    {g : ℝ → ℂ} {r : Fin 3 → ℝ} {ρ : Fin 3 → Fin 2 → ℝ} (hρ : ρ = 0)
    (h : ∀ᵐ l : ℝ, g l = LF.loopA0 (fun n => l + ![0 + e, 0, 0] n) r ρ
      (vertexLeftBil f t.factorTerm (vertexLeftHardFactor f t) (vertexLeftTrace f t o u ℓ P)
        (t.factorTerm.propMom 7 (GE.frameLoops o u ℓ 0 P 0)))) :
    Integrable g ∧ ∫ l, g l = -(vertexLeftC f t * vertexLeftTreeHard f t o u ℓ) := by
  obtain ⟨i, h1⟩ := LF.integral_same_of_ae he hρ h
  refine ⟨i, h1.trans ?_⟩
  rw [vertexLeftTreeHard_eq f t hP hC hl7 ℓ, ← hPd]
  have hcm : t.factorTerm.propMom 7 (GE.frameLoops o u ℓ 0 P 0) =
      ⟨0, t.route.qCoeff 7 * t.factorTerm.kin.q.minus, 0⟩ := by
    rw [hPd]; exact vertexLeft_hard_cut_mom f t.factorTerm hC hl7 ℓ
  rw [hcm]
  unfold vertexLeftC vertexLeftBil
  simp only [vertexLeftTrace_eq]
  rw [(slash_plus_minus 0 _).2, hP, (slash_plus_minus pp 0).1]
  generalize GE.photonSplit 4 ⟨pp, 0, 0⟩ t.factorTerm.kin.q t.factorTerm.kin.Q t.factorTerm.kin.i = ab
  obtain ⟨t00, t01, t22, t33, t10, -⟩ := crossBil_trace ab
    ((t.route.qCoeff 7 * t.factorTerm.kin.q.minus : ℝ) : ℂ) (pp : ℂ)
  dsimp only at t00 t01 t22 t33 t10
  rw [t00, t01, t22, t33, t10]
  exact LF.target_arith _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl

end DISFact
