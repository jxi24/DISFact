import DISFact.Assembly.UVStruckKernel
import DISFact.Assembly.UVStruckPre
import DISFact.Assembly.UVVertexInput

/-!
# [R.15a.3.p3.s18]–[R.15a.3.p3.s25a] The residue terms on `selfEnergyCutLeft` in the loop frame (B95)

The virtual cut of the struck-line self-energy with the loop left of the cut, quark flow, `ξ = 1`: for `t'` and for the
term with the hard kinematics of `T_{0}` (`UVStruckLeftExact`, `UVStruckLeftHard`) the `l⁻` integral of `A₀` is `−π (4π)² Q_f²` times the tree (the cut line without
the loop), at every outer point. The half per side of [R.15a.d1r] is not included.
-/

namespace DISFact

open Chain CtGraphs MeasureTheory Filter
open scoped Topology

variable {th : QCDTheory}

/-- **[R.15a.3.p3.s18]** The slashed momentum in light-cone components. -/
theorem slash_components (k : LC) : DiracModel4.γ (GE.cvec k) =
    (k.plus : ℂ) • DiracModel4.γ (GE.cvec ⟨1, 0, 0⟩) + (k.minus : ℂ) • DiracModel4.γ (GE.cvec ⟨0, 1, 0⟩) +
      (k.perp 0 : ℂ) • DiracModel4.γ (GE.cvec ⟨0, 0, !₂[1, 0]⟩) +
        (k.perp 1 : ℂ) • DiracModel4.γ (GE.cvec ⟨0, 0, !₂[0, 1]⟩) := by
  simp only [← map_smul, ← map_add]
  congr 1
  funext μ
  simp only [GE.cvec, Pi.add_apply, Pi.smul_apply, smul_eq_mul, LC.toMink]
  fin_cases μ <;> simp <;> ring

/-- **[R.15a.3.p3.s18]** The coefficients of a linear functional of `k̸` in light-cone components. -/
noncomputable def slashCoeff (ψ : Matrix (Fin 4) (Fin 4) ℂ →ₗ[ℂ] ℂ) : Fin 4 → ℂ :=
  ![ψ (DiracModel4.γ (GE.cvec ⟨1, 0, 0⟩)), ψ (DiracModel4.γ (GE.cvec ⟨0, 1, 0⟩)),
    ψ (DiracModel4.γ (GE.cvec ⟨0, 0, !₂[1, 0]⟩)), ψ (DiracModel4.γ (GE.cvec ⟨0, 0, !₂[0, 1]⟩))]

/-- **[R.15a.3.p3.s18]** -/
theorem slashCoeff_apply (ψ : Matrix (Fin 4) (Fin 4) ℂ →ₗ[ℂ] ℂ) (k : LC) :
    ψ (DiracModel4.γ (GE.cvec k)) = slashCoeff ψ 0 * k.plus + slashCoeff ψ 1 * k.minus +
      slashCoeff ψ 2 * (k.perp 0 : ℝ) + slashCoeff ψ 3 * (k.perp 1 : ℝ) := by
  rw [slash_components]
  simp only [map_add, map_smul, smul_eq_mul, slashCoeff, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  ring

/-- **[R.15a.3.p3.s19]** The linear functional that reads the numerator matrix of `t'` (as [R.15a.3.p2.v98e]). -/
noncomputable def struckLeftEntry (f : Fin th.nf) (t : GE.Term (selfEnergyCutLeft f))
    (o u : Fin (selfEnergyCutLeft f).g.loops) (ℓ : LoopMomenta (selfEnergyCutLeft f)) (P : ℝ) :
    Matrix (Fin 4) (Fin 4) ℂ →ₗ[ℂ] ℂ :=
  entryFun (struckLeftPref f)
    (Finset.univ.filter fun σ : GE.Assign (selfEnergyCutLeft f) => GE.tgtSpinOnly σ)
    (fun σ => GE.colorFactorD t.factorTerm σ * GE.targetFactor t σ (GE.frameLoops o u ℓ 0 P 0) 0)
    (fun σ => GE.spin4 ((selfEnergyCutLeft f).g.field 1) (σ 1).1)
    (fun σ => GE.spin4 ((selfEnergyCutLeft f).g.field 0) (σ 0).1)

/-- **[R.15a.3.p3.s19]** The linear functional that reads the numerator matrix of `T_{0} t'` (as [R.15a.3.p2.v98f]): the
trace with `γ⁻/2`. -/
noncomputable def struckLeftTrace (f : Fin th.nf) (t : GE.Term (selfEnergyCutLeft f))
    (o u : Fin (selfEnergyCutLeft f).g.loops) (ℓ : LoopMomenta (selfEnergyCutLeft f)) (P : ℝ) :
    Matrix (Fin 4) (Fin 4) ℂ →ₗ[ℂ] ℂ :=
  traceFun (struckLeftPref f)
    (Finset.univ.filter fun σ : GE.Assign (selfEnergyCutLeft f) => GE.tgtSpinOnly σ)
    (fun σ => GE.colorFactorD t.factorTerm σ * GE.targetFactor t σ (GE.frameLoops o u ℓ 0 P 0) 0)
    (fun σ => GE.spin4 ((selfEnergyCutLeft f).g.field 1) (σ 1).1)
    (fun σ => GE.spin4 ((selfEnergyCutLeft f).g.field 0) (σ 0).1)

/-- **[R.15a.3.p3.s20] The tree value `B`** of `t'` at the outer point `ℓ_o`: measure and cut factor of the cut line `c`
(`c = 7`), colour and target factor, and the Born chain at the momentum of the cut line, without the charges. -/
noncomputable def struckLeftTree (f : Fin th.nf) (t : GE.Term (selfEnergyCutLeft f)) (c : Fin (selfEnergyCutLeft f).g.nH)
    (o u : Fin (selfEnergyCutLeft f).g.loops) (ℓ : LoopMomenta (selfEnergyCutLeft f)) : ℂ :=
  GE.exactFactor t c o ℓ * struckLeftEntry f t o u ℓ (GE.exactPlus t c o ℓ) (struckLeftBorn f t.factorTerm
    (DiracModel4.γ (GE.cvec (t.factorTerm.propMom c (GE.frameLoops o u ℓ 0 (GE.exactPlus t c o ℓ) 0)))))

/-- **[R.15a.3.p3.s20] The tree value `T_{0} B`:** hard kinematics and the trace of the target pair projection. -/
noncomputable def struckLeftTreeHard (f : Fin th.nf) (t : GE.Term (selfEnergyCutLeft f))
    (o u : Fin (selfEnergyCutLeft f).g.loops) (ℓ : LoopMomenta (selfEnergyCutLeft f)) : ℂ :=
  let P : ℝ := -(t.route.loopCoeff 7 o * (t.route.qCoeff 7 * t.factorTerm.kin.q.plus))
  ((2 * Real.pi : ℂ) ^ (4 * (selfEnergyCutLeft f).g.loops))⁻¹ *
    (LF.cutFactor (t.route.qCoeff 7 * t.factorTerm.kin.q.minus) : ℂ) *
      struckLeftTrace f t o u ℓ P (struckLeftBorn f t.factorTerm
        (DiracModel4.γ (GE.cvec (t.factorTerm.propMom 7 (GE.frameLoops o u ℓ 0 P 0)))))

/-- **[R.15a.3.p3.s20] The constant of the struck line:** `−π (4π)² Q_f²`. -/
noncomputable def struckLeftC (f : Fin th.nf) (t : GE.Term (selfEnergyCutLeft f)) : ℂ :=
  -(Real.pi * (4 * Real.pi) ^ 2 * (t.factorTerm.kin.charge f : ℂ) ^ 2)

/-- **[R.15a.3.p3.s21]** The target legs do not carry the gluon loop. -/
theorem struckLeft_leg_coeff (f : Fin th.nf) {R : GE.MomentumRouting (selfEnergyCutLeft f)}
    {o u : Fin (selfEnergyCutLeft f).g.loops} (B : GE.StruckBasis R (2 : Fin 12) (6 : Fin 12) u o) :
    R.loopCoeff 0 u = 0 ∧ R.loopCoeff 1 u = 0 ∧ R.loopCoeff 7 u = 0 := by
  have S := selfEnergyCutLeft_struckGraph f
  obtain ⟨c1, c2⟩ := S.leg_coeffs R
  have h7 : R.loopCoeff 7 u = 0 := ((S.coeffs R).2.2.1 u).trans B.ag
  refine ⟨(congrFun c1 u).trans B.ag, ?_, h7⟩
  have h := congrFun (R.pair_loop 10) u
  have h10 : R.loopCoeff 10 u = 0 := (congrFun c2 u).trans h7
  rw [Pi.neg_apply, h10, neg_zero] at h
  exact h

/-- **[R.15a.3.p3.s21]** The target factor does not see `ℓ_u` (as [R.15a.3.p2.v98a]). -/
theorem struckLeft_targetFactor_frame (f : Fin th.nf) (t : GE.Term (selfEnergyCutLeft f))
    (hv : t.vsub 0 = GE.MomSub.id _) {o u : Fin (selfEnergyCutLeft f).g.loops}
    (h0 : t.route.loopCoeff 0 u = 0) (h1 : t.route.loopCoeff 1 u = 0) (hall : ∀ j, j = u ∨ j = o)
    {ℓ ℓ' : LoopMomenta (selfEnergyCutLeft f)} (hℓ : ℓ o = ℓ' o) (v : EuclideanSpace ℝ (Fin 2))
    (P y : ℝ) (σ : GE.Assign (selfEnergyCutLeft f)) :
    GE.targetFactor t σ (GE.frameLoops o u ℓ v P y) 0 = GE.targetFactor t σ (GE.frameLoops o u ℓ' 0 P 0) 0 := by
  refine GE.targetFactor_congr_vertexMom t σ 0 fun x hx => ?_
  have hx' : x = 0 ∨ x = 1 := by
    revert hx
    fin_cases x <;> simp
  have hu : t.route.loopCoeff x u = 0 := by rcases hx' with rfl | rfl <;> assumption
  have key : ∀ j, (t.route.loopCoeff x j : ℝ) * (GE.frameLoops o u ℓ v P y j).plus =
        (t.route.loopCoeff x j : ℝ) * (GE.frameLoops o u ℓ' 0 P 0 j).plus ∧
      (t.route.loopCoeff x j : ℝ) * (GE.frameLoops o u ℓ v P y j).minus =
        (t.route.loopCoeff x j : ℝ) * (GE.frameLoops o u ℓ' 0 P 0 j).minus ∧
      (t.route.loopCoeff x j : ℝ) • (GE.frameLoops o u ℓ v P y j).perp =
        (t.route.loopCoeff x j : ℝ) • (GE.frameLoops o u ℓ' 0 P 0 j).perp := by
    intro j
    by_cases hj : j = o
    · simp [GE.frameLoops, hj, hℓ]
    · rw [(hall j).resolve_right hj, hu]; simp
  have hvx : t.vsub ((selfEnergyCutLeft f).g.vtx x) = GE.MomSub.id _ := by rw [hx, hv]
  rw [GE.Term.vertexMom, GE.Term.vertexMom, hvx]
  simp only [GE.MomSub.id_apply, GE.lineMomentum, GE.zlin, fun j => (key j).1,
    fun j => (key j).2.1, fun j => (key j).2.2]

/-- **[R.15a.3.p3.s22]** The factor of the loop over its denominators: `32 π² i Q_f² / (D_l D_{P−l})`, for a gluon line
with the propagator of [R.15a.3.p3.s15], in terms of the momenta of the gluon `k` and of the cut line `P`. -/
theorem struckLeft_factor_eq (f : Fin th.nf) (t : GE.Term (selfEnergyCutLeft f))
    (H : GE.HardSplit (selfEnergyCutLeft f)) (hl : H.lsq = 0) (η : ℝ) {k q : LC} (h6 : t.propMom 6 H.loops = k)
    (h4 : t.propMom 4 H.loops = q) :
    -2 * struckLeftFactor f t H η (-Complex.I / Model.SM.feynmanDenom true (GE.sqD t H 6) η) =
      32 * Real.pi ^ 2 * Complex.I * (t.kin.charge f : ℂ) ^ 2 /
        ((((2 * k.plus * k.minus - ‖k.perp‖ ^ 2 : ℝ) : ℂ) + η * Complex.I) *
          (((2 * q.plus * q.minus - ‖q.perp‖ ^ 2 : ℝ) : ℂ) + η * Complex.I)) := by
  have hd : ∀ p : LC, (LC.dot p p : ℝ) = 2 * p.plus * p.minus - ‖p.perp‖ ^ 2 := fun p => by
    simp only [LC.dot, real_inner_self_eq_norm_sq]; ring
  have hD : ∀ h, Model.SM.feynmanDenom true (GE.sqD t H h) η =
      ((LC.dot (t.propMom h H.loops) (t.propMom h H.loops) : ℝ) : ℂ) + η * Complex.I := fun h => by
    simp [Model.SM.feynmanDenom, GE.sqD, hl, Chain.i0Sign]
  rw [struckLeftFactor, hD, hD, h6, h4, hd, hd]
  generalize (((2 * k.plus * k.minus - ‖k.perp‖ ^ 2 : ℝ) : ℂ) + η * Complex.I) = X
  generalize (((2 * q.plus * q.minus - ‖q.perp‖ ^ 2 : ℝ) : ℂ) + η * Complex.I) = Y
  simp only [div_eq_mul_inv, mul_inv]
  push_cast
  linear_combination (-32 * Real.pi ^ 2 * (t.kin.charge f : ℂ) ^ 2 * X⁻¹ * Y⁻¹ * Complex.I *
    (Complex.I ^ 4 - Complex.I ^ 2 + 1)) * Complex.I_sq

/-- **[R.15a.3.p3.s23] The loop integrand** of the residue term from the momenta of the gluon and of the cut line. -/
theorem struckLeft_integrand (f : Fin th.nf) (t : GE.Term (selfEnergyCutLeft f))
    (H : GE.HardSplit (selfEnergyCutLeft f)) (hl : H.lsq = 0) (η : ℝ) (ψ : Matrix (Fin 4) (Fin 4) ℂ →ₗ[ℂ] ℂ)
    {κ y ρ Pm lm : ℝ} {PT lT : EuclideanSpace ℝ (Fin 2)} (h6 : t.propMom 6 H.loops = ⟨κ * y + ρ, lm, lT⟩)
    (h4 : t.propMom 4 H.loops = ⟨‖PT‖ ^ 2 / (2 * Pm) - (κ * y + ρ), Pm - lm, PT - lT⟩) :
    -2 * struckLeftFactor f t H η (-Complex.I / Model.SM.feynmanDenom true (GE.sqD t H 6) η) *
        ψ (DiracModel4.γ (GE.cvec (t.propMom 6 H.loops))) =
      let e : Fin 4 → ℂ := fun i => 32 * Real.pi ^ 2 * Complex.I * (t.kin.charge f : ℂ) ^ 2 * slashCoeff ψ i
      ((e 1 * lm + e 2 * (lT 0 : ℝ) + e 3 * (lT 1 : ℝ)) + e 0 * ((κ * y + ρ : ℝ) : ℂ)) /
        ((((2 * (κ * y + ρ) * lm - ‖lT‖ ^ 2 : ℝ) : ℂ) + η * Complex.I) *
          (((2 * (‖PT‖ ^ 2 / (2 * Pm) - (κ * y + ρ)) * (Pm - lm) - ‖PT - lT‖ ^ 2 : ℝ) : ℂ) + η * Complex.I)) := by
  rw [struckLeft_factor_eq f t H hl η h6 h4, h6, slashCoeff_apply]
  dsimp only
  ring

/-- **[R.15a.3.p3.s23a]** A scalar factor of the matrix comes out of the trace functional [R.15a.3.p2.v98f]. -/
theorem traceFun_scale {ι : Type*} (c : ℂ) (S : Finset ι) (w w' : ι → ℂ) (i j : ι → Fin 4) (a : ℂ)
    (M : Matrix (Fin 4) (Fin 4) ℂ) (hw : ∀ σ, w' σ = w σ) :
    c * ∑ σ ∈ S, w' σ * (a * Matrix.trace (M * ((1 / 2 : ℂ) • GE.D4.γ (GE.cvec ⟨1, 0, 0⟩))) *
      ((1 / 2 : ℂ) • GE.D4.γ (GE.cvec ⟨0, 1, 0⟩)) (i σ) (j σ)) = a * traceFun c S w i j M := by
  rw [← smul_eq_mul a (traceFun c S w i j M), ← (traceFun c S w i j).map_smul, traceFun_apply]
  simp only [hw]

/-- **[R.15a.3.p3.s24a]** The pre-integrand of `t'` as the functional [R.15a.3.p3.s19] of the gluon momentum. -/
theorem struckLeft_preIntegrand_entry (f : Fin th.nf) (t : GE.Term (selfEnergyCutLeft f)) (hp : t.pairProj = [])
    (hpdf : t.kin.pdf = none) (hins : ∀ h, t.ins h = 1)
    (hres : t.res = GE.struckRules (7 : Fin 12) (2 : Fin 12) (4 : Fin 12) (6 : Fin 12))
    (h6 : t.factorTerm.gnum 6 = .feynman) (h9 : t.factorTerm.gnum 9 = .feynman)
    (hξ : t.factorTerm.kin.gaugeParam = 1)
    (H : GE.HardSplit (selfEnergyCutLeft f)) (hx : H.extra = true) (η : ℝ)
    {o u : Fin (selfEnergyCutLeft f).g.loops} {ℓ : LoopMomenta (selfEnergyCutLeft f)} {P : ℝ}
    (hT : ∀ σ, GE.targetFactor t σ H.loops 0 = GE.targetFactor t σ (GE.frameLoops o u ℓ 0 P 0) 0) :
    GE.preIntegrandD t H η 4 =
      -2 * struckLeftFactor f t.factorTerm H η
          (-Complex.I / Model.SM.feynmanDenom true (GE.sqD t.factorTerm H 6) η) *
        (struckLeftEntry f t o u ℓ P ∘ₗ struckLeftBorn f t.factorTerm)
          (DiracModel4.γ (GE.cvec (t.factorTerm.propMom 6 H.loops))) := by
  obtain ⟨e, he⟩ := struckLeft_gluonTermsD f t.factorTerm H η h6 h9 hξ
  rw [struckLeft_preIntegrandD_none f t hp hpdf H hx η _ e e hins hres he, LinearMap.comp_apply]
  generalize struckLeftBorn f t.factorTerm _ = M
  generalize -2 * struckLeftFactor f t.factorTerm H η _ = a
  simp only [hT]
  rw [← smul_eq_mul a (struckLeftEntry f t o u ℓ P M), ← (struckLeftEntry f t o u ℓ P).map_smul]
  unfold struckLeftEntry
  rw [entryFun_apply]

/-- **[R.15a.3.p3.s25a]** The pre-integrand of `T_{0} t'` as the functional [R.15a.3.p3.s19] of the gluon momentum. -/
theorem struckLeft_preIntegrand_trace (f : Fin th.nf) (t : GE.Term (selfEnergyCutLeft f))
    (hp : t.pairProj = [.quark 0 1]) (hpdf : t.kin.pdf = none) (hins : ∀ h, t.ins h = 1)
    (hres : t.res = GE.struckRules (7 : Fin 12) (2 : Fin 12) (4 : Fin 12) (6 : Fin 12))
    (h6 : t.factorTerm.gnum 6 = .feynman) (h9 : t.factorTerm.gnum 9 = .feynman)
    (hξ : t.factorTerm.kin.gaugeParam = 1)
    (H : GE.HardSplit (selfEnergyCutLeft f)) (hx : H.extra = true) (η : ℝ)
    {o u : Fin (selfEnergyCutLeft f).g.loops} {ℓ : LoopMomenta (selfEnergyCutLeft f)} {P : ℝ}
    (hT : ∀ σ, GE.targetFactor t σ H.loops 0 = GE.targetFactor t σ (GE.frameLoops o u ℓ 0 P 0) 0) :
    GE.preIntegrandD t H η 4 =
      -2 * struckLeftFactor f t.factorTerm H η
          (-Complex.I / Model.SM.feynmanDenom true (GE.sqD t.factorTerm H 6) η) *
        (struckLeftTrace f t o u ℓ P ∘ₗ struckLeftBorn f t.factorTerm)
          (DiracModel4.γ (GE.cvec (t.factorTerm.propMom 6 H.loops))) := by
  obtain ⟨e, he⟩ := struckLeft_gluonTermsD f t.factorTerm H η h6 h9 hξ
  rw [struckLeft_preIntegrandD_target f t hp hpdf H hx η _ e e hins hres he, LinearMap.comp_apply]
  generalize struckLeftBorn f t.factorTerm _ = M
  generalize -2 * struckLeftFactor f t.factorTerm H η _ = a
  unfold struckLeftTrace
  generalize Finset.univ.filter (fun σ : GE.Assign (selfEnergyCutLeft f) => GE.tgtSpinOnly σ) = S
  refine traceFun_scale (struckLeftPref f) S _ _ _ _ a M fun σ => ?_
  rw [hT σ]

set_option maxHeartbeats 800000 in
/-- **[R.15a.3.p3.s24b]** The momenta of the cut line, the gluon and the loop quark of `t'` in the frame [GE.E29d]. -/
theorem struckLeft_momenta (f : Fin th.nf) (t : GE.Term (selfEnergyCutLeft f)) (hls : ∀ h, t.lsub h = GE.MomSub.id _)
    {o u : Fin (selfEnergyCutLeft f).g.loops} (B : GE.StruckBasis t.route (2 : Fin 12) (6 : Fin 12) u o)
    (hcut : GE.OneCut t (7 : Fin 12) o u) (ℓ : LoopMomenta (selfEnergyCutLeft f)) (w : EuclideanSpace ℝ (Fin 2)) :
    let P : ℝ := GE.exactPlus t 7 o ℓ
    let Pm : ℝ := (t.route.loopCoeff 7 o : ℝ) * (ℓ o).1 + t.route.qCoeff 7 * t.kin.q.minus
    let PT : EuclideanSpace ℝ (Fin 2) := (t.route.loopCoeff 7 o : ℝ) • (ℓ o).2
    let s : ℝ := (t.route.loopCoeff 6 u : ℝ)
    (∀ l v y, t.propMom 7 (GE.frameLoops o u (Function.update ℓ u (l, w)) v P y) =
      ⟨‖PT‖ ^ 2 / (2 * Pm), Pm, PT⟩) ∧
    (∀ l v y, t.propMom 6 (GE.frameLoops o u (Function.update ℓ u (l, w)) v P y) =
      ⟨s * y + t.route.qCoeff 6 * t.kin.q.plus, s * l + t.route.qCoeff 6 * t.kin.q.minus, s • v⟩) ∧
    ∀ l v y, t.propMom 4 (GE.frameLoops o u (Function.update ℓ u (l, w)) v P y) =
      ⟨‖PT‖ ^ 2 / (2 * Pm) - (s * y + t.route.qCoeff 6 * t.kin.q.plus),
        Pm - (s * l + t.route.qCoeff 6 * t.kin.q.minus), PT - s • v⟩ := by
  intro P Pm PT s
  have S := selfEnergyCutLeft_struckGraph f
  have hmom : ∀ h L, t.propMom h L = GE.lineMomentum t.route t.kin.q h L := fun h L => by
    rw [GE.Term.propMom, hls h, GE.MomSub.id_apply]
  set r7 : ℝ := (t.route.loopCoeff 7 o : ℝ) with hr7
  have hP : P = GE.exactPlus t 7 o ℓ := rfl
  have hPm : Pm = r7 * (ℓ o).1 + t.route.qCoeff 7 * t.kin.q.minus := rfl
  have hPT : PT = r7 • (ℓ o).2 := rfl
  have hs : s = (t.route.loopCoeff 6 u : ℝ) := rfl
  have hr7s : r7 * r7 = 1 := hcut.sq
  have p7 : ∀ l v y, t.propMom 7 (GE.frameLoops o u (Function.update ℓ u (l, w)) v P y) =
      ⟨‖PT‖ ^ 2 / (2 * Pm), Pm, PT⟩ := by
    intro l v y
    rw [hmom, hcut.line]
    simp only [GE.frameLoops, ite_true, Function.update_of_ne hcut.ne, GE.Kin.q_perp, smul_zero, add_zero]
    refine GE.lc_ext ?_ rfl rfl
    simp only [hP, GE.exactPlus, ← hr7, ← hPm, ← hPT, LF.onShellMinus]
    linear_combination (‖PT‖ ^ 2 / (2 * Pm) - t.route.qCoeff 7 * t.kin.q.plus) * hr7s
  have p6 : ∀ l v y, t.propMom 6 (GE.frameLoops o u (Function.update ℓ u (l, w)) v P y) =
      ⟨s * y + t.route.qCoeff 6 * t.kin.q.plus, s * l + t.route.qCoeff 6 * t.kin.q.minus, s • v⟩ := by
    intro l v y
    have hu2 : (Finset.univ : Finset (Fin (selfEnergyCutLeft f).g.loops)) = {u, o} := by
      ext j; simpa using B.two j
    rw [hmom]
    simp only [GE.lineMomentum, GE.zlin, GE.lcAdd, GE.lcZsmul, hu2, Finset.sum_pair B.ne, B.gt, GE.frameLoops,
      hcut.ne.symm, ite_true, ite_false, Function.update_self, GE.Kin.q_perp, Int.cast_zero, zero_mul, zero_smul,
      smul_zero, add_zero, ← hs]
  have p4 : ∀ l v y, t.propMom 4 (GE.frameLoops o u (Function.update ℓ u (l, w)) v P y) =
      ⟨‖PT‖ ^ 2 / (2 * Pm) - (s * y + t.route.qCoeff 6 * t.kin.q.plus),
        Pm - (s * l + t.route.qCoeff 6 * t.kin.q.minus), PT - s • v⟩ := by
    intro l v y
    obtain ⟨m1, m2, m3, m4⟩ := S.momenta t.route t.kin.q (GE.frameLoops o u (Function.update ℓ u (l, w)) v P y)
    rw [← m4, ← hmom, ← hmom, ← hmom, p7, p6] at m1 m2 m3
    refine GE.lc_ext ?_ ?_ ?_
    · linear_combination -m1
    · linear_combination -m2
    · first
      | exact eq_sub_of_add_eq m3.symm
      | exact eq_sub_of_add_eq' m3.symm
  exact ⟨p7, p6, p4⟩

end DISFact
