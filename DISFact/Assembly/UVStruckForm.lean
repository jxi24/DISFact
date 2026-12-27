import DISFact.Assembly.UVStruckInput
import DISFact.Assembly.UVStruckColor
import DISFact.Assembly.UVVertexInput
import DISFact.Assembly.UVVertexTreeValue

/-!
# [R.15a.3.p3.s50]–[R.15a.3.p3.s53] The loop of the struck line in Born form (B95)

`∫ dl⁻ A₀` of the residue term is `−16 π³ Q_f²` times the integrand of the Born handbag, in the closed form of
[R.15a.3.p2.v197], for any graph whose pre-integrand has the form of [R.15a.3.p3.s16].
-/

namespace DISFact

open CtGraphs GE MeasureTheory Filter
open scoped Topology

variable {th : QCDTheory} {Γ : CutGraph th.nf}

/-- **[R.15a.3.p3.s50]** The handbag amplitude of the flow `a` (`true`: quark) contracted with a spin matrix. -/
noncomputable def ampFun {nf : ℕ} (a : Bool) (k : Kin nf) (f : Fin nf) (m : LC) (N : Matrix (Fin 4) (Fin 4) ℂ) : ℂ :=
  match a with
  | true => ∑ x : Fin 3 × Fin 4 × Fin 4, handbagAmp k f m m x * N x.2.2 x.2.1
  | false => ∑ x : Fin 3 × Fin 4 × Fin 4, antiHandbagAmp k f m m x * N x.2.1 x.2.2

/-- **[R.15a.3.p3.s50]** Additivity. -/
theorem ampFun_add {nf : ℕ} (a : Bool) (k : Kin nf) (f : Fin nf) (m : LC) (N N' : Matrix (Fin 4) (Fin 4) ℂ) :
    ampFun a k f m (N + N') = ampFun a k f m N + ampFun a k f m N' := by
  cases a <;> simp only [ampFun, Matrix.add_apply, mul_add, Finset.sum_add_distrib]

/-- **[R.15a.3.p3.s50]** Homogeneity. -/
theorem ampFun_smul {nf : ℕ} (a : Bool) (k : Kin nf) (f : Fin nf) (m : LC) (c : ℂ) (N : Matrix (Fin 4) (Fin 4) ℂ) :
    ampFun a k f m (c • N) = c * ampFun a k f m N := by
  cases a <;> simp only [ampFun, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum] <;>
    exact Finset.sum_congr rfl fun x _ => by ring

/-- **[R.15a.3.p3.s26a]** The Born chain [R.15a.3.p3.s14] is the tree matrix [R.15a.3.p2.v108e] of the vertex graphs. -/
theorem struckBorn_eq_crossBorn (ab : ℂ × ℂ) (P X : Matrix (Fin 4) (Fin 4) ℂ) :
    struckBorn ab P X = crossBorn ab P X := by
  rw [struckBorn_apply]
  simp only [crossBorn]

/-- **[R.15a.3.p3.s26]** The constant of the struck line is `−1 ×` the one of the vertex side of [R.15a.3.p2] at equal charges;
with the half per side of [R.15a.d1r] the struck line has `−1/2` of it. -/
theorem struckLeftC_eq_neg_vertexLeftC (f : Fin th.nf) (b : GE.Term (vertexLeft f)) :
    -(16 * (Real.pi : ℂ) ^ 3 * (b.factorTerm.kin.charge f : ℂ) ^ 2) = -vertexLeftC f b := by
  rw [vertexLeftC, vertexLeftKappa]
  push_cast
  linear_combination (Real.pi * (4 * Real.pi) ^ 2 * (b.factorTerm.kin.charge f : ℂ) ^ 2 * (Complex.I ^ 2 - 1) *
    (Complex.I ^ 4 + 1)) * Complex.I_sq

/-- **[R.15a.3.p3.s51]** The Born chain for the kinematics `k`. -/
noncomputable def struckBornK {nf : ℕ} (k : Kin nf) : Matrix (Fin 4) (Fin 4) ℂ →ₗ[ℂ] Matrix (Fin 4) (Fin 4) ℂ :=
  struckBorn (photonSplit 4 k.projectorP k.q k.Q k.i) (DiracModel4.γ (cvec k.projectorP))

/-- **[R.15a.3.p3.s51]** At a momentum it is the matrix of the handbag. -/
theorem struckBornK_slash {nf : ℕ} (k : Kin nf) (v : LC) :
    struckBornK k (DiracModel4.γ (cvec v)) = handbagMat k 4 v := by
  rw [struckBornK, struckBorn_eq_crossBorn, crossBorn_eq_handbagMat]

/-- **[R.15a.3.p3.s51]** The functional of the gluon slash in the pre-integrand of the exact term. -/
noncomputable def struckFun {nf : ℕ} (a : Bool) (k : Kin nf) (f : Fin nf) (m : LC) : Matrix (Fin 4) (Fin 4) ℂ →ₗ[ℂ] ℂ where
  toFun X := struckPref * (FR.CF * ampFun a k f m (struckBornK k X))
  map_add' X Y := by rw [map_add, ampFun_add]; ring
  map_smul' c X := by rw [map_smul, ampFun_smul, RingHom.id_apply, smul_eq_mul]; ring

/-- **[R.15a.3.p3.s51]** The same for the region term: Born chain at the kinematics `K`, closed with the target projectors. -/
noncomputable def struckFunHard {nf : ℕ} (a : Bool) (k K : Kin nf) (f : Fin nf) (m : LC) :
    Matrix (Fin 4) (Fin 4) ℂ →ₗ[ℂ] ℂ where
  toFun X := struckPref * (FR.CF * (ampFun a k f m ((1 / 2 : ℂ) • D4.γ (cvec ⟨0, 1, 0⟩)) * projTr (struckBornK K X)))
  map_add' X Y := by
    simp only [projTr_eq_trace, map_add, add_mul, Matrix.trace_add]; ring
  map_smul' c X := by
    simp only [projTr_eq_trace, map_smul, Matrix.smul_mul, Matrix.trace_smul, RingHom.id_apply, smul_eq_mul]; ring

/-- **[R.15a.3.p3.s51]** Value of `struckFun`. -/
theorem struckFun_apply {nf : ℕ} (a : Bool) (k : Kin nf) (f : Fin nf) (m : LC) (X : Matrix (Fin 4) (Fin 4) ℂ) :
    struckFun a k f m X = struckPref * (FR.CF * ampFun a k f m (struckBornK k X)) := rfl

/-- **[R.15a.3.p3.s51]** Value of `struckFunHard`. -/
theorem struckFunHard_apply {nf : ℕ} (a : Bool) (k K : Kin nf) (f : Fin nf) (m : LC) (X : Matrix (Fin 4) (Fin 4) ℂ) :
    struckFunHard a k K f m X =
      struckPref * (FR.CF * (ampFun a k f m ((1 / 2 : ℂ) • D4.γ (cvec ⟨0, 1, 0⟩)) * projTr (struckBornK K X))) := rfl

/-- **[R.15a.3.p3.s52]** `B`: the integrand of the Born handbag at `p⁻ = s ℓ⁻ + q⁻`, as in [R.15a.3.p2.v197]. -/
noncomputable def struckTree {nf : ℕ} (a : Bool) (k : Kin nf) (f : Fin nf) (s : ℝ) (p : LF.Momentum) : ℂ :=
  vtxTreePref * ((LF.cutFactor (s * p.1 + k.q.minus) : ℂ) *
    bornAmpSum a k f ⟨LF.onShellMinus (s * p.1 + k.q.minus) (s • p.2), s * p.1 + k.q.minus, s • p.2⟩)

/-- **[R.15a.3.p3.s52]** `B₀`: hard trace times the tree density, as in [R.15a.3.p2.v197]. -/
noncomputable def struckTreeHard {nf : ℕ} (a : Bool) (T : TargetSubgraph nf) (K : Kin nf) (f : Fin nf) (s : ℝ)
    (p : LF.Momentum) : ℂ :=
  vtxTreePref * ((LF.cutFactor K.q.minus : ℂ) * projTr (handbagMat K 4 ⟨0, K.q.minus, 0⟩) *
    flowDensity a T f ⟨-K.q.plus, s * p.1, s • p.2⟩)

/-- **[R.15a.3.p3.s53] The target legs** `h0`, `h1` of a struck line carry `p_e − q` and its negative; the photon momentum
enters the cut line with coefficient `1`. -/
structure StruckTgt (R : MomentumRouting Γ) (e h0 h1 : Fin Γ.g.nH) : Prop where
  c0 : ∀ j, R.loopCoeff h0 j = R.loopCoeff e j
  c1 : ∀ j, R.loopCoeff h1 j = -R.loopCoeff e j
  qe : R.qCoeff e = 1
  q0 : R.qCoeff h0 = 0
  q1 : R.qCoeff h1 = 0

/-- **[R.15a.3.p3.s53]** The target-leg momenta at a frame point. -/
theorem StruckTgt.moms {t : Term Γ} {e h0 h1 : Fin Γ.g.nH} (E : StruckTgt t.route e h0 h1) {o u : Fin Γ.g.loops}
    (hcut : OneCut t e o u) (v0 : t.vsub (Γ.g.vtx h0) = MomSub.id _) (v1 : t.vsub (Γ.g.vtx h1) = MomSub.id _)
    (ℓ : LoopMomenta Γ) (v : EuclideanSpace ℝ (Fin 2)) (P y : ℝ) {s : ℝ} (hs : (t.route.loopCoeff e o : ℝ) = s) :
    t.vertexMom h0 (frameLoops o u ℓ v P y) = ⟨s * P, s * (ℓ o).1, s • (ℓ o).2⟩ ∧
      t.vertexMom h1 (frameLoops o u ℓ v P y) = lcNeg ⟨s * P, s * (ℓ o).1, s • (ℓ o).2⟩ := by
  have Lo : frameLoops o u ℓ v P y o = ⟨P, (ℓ o).1, (ℓ o).2⟩ := by simp [frameLoops]
  constructor
  · rw [Term.vertexMom, v0, MomSub.id_apply, lineMomentum_two _ _ _ hcut.ne hcut.all, E.c0, E.c0, E.q0, hcut.cu, Lo, hs]
    simp
  · rw [Term.vertexMom, v1, MomSub.id_apply, lineMomentum_two _ _ _ hcut.ne hcut.all, E.c1, E.c1, E.q1, hcut.cu, Lo]
    simp [lcNeg, hs]

/-- **[R.15a.3.p3.s53] `∫ dl⁻ A₀` in Born form**, exact term. -/
theorem struck_exact_form (left a : Bool) {t : Term Γ} {f : Fin th.nf} {e b g h0 h1 : Fin Γ.g.nH} {o u : Fin Γ.g.loops}
    (S : StruckLines t.route e b g u o) (hcut : OneCut t e o u) (E : StruckTgt t.route e h0 h1) (hL : Γ.g.loops = 2)
    (v0 : t.vsub (Γ.g.vtx h0) = MomSub.id _) (v1 : t.vsub (Γ.g.vtx h1) = MomSub.id _) (hh : t.hardPlus = none)
    (he : t.lsub e = MomSub.id _) (hb : t.lsub b = MomSub.id _) (hg : t.lsub g = MomSub.id _)
    (hpre : ∀ (H : HardSplit Γ) (η : ℝ) (m : LC), H.extra = true → H.lsq = 0 → t.vertexMom h0 H.loops = m →
      t.vertexMom h1 H.loops = lcNeg m → preIntegrandD t H η 4 =
        struckDen left ((t.kin.charge f : ℂ) ^ 2) (t.propMom g H.loops) (t.propMom b H.loops) η *
          struckFun a t.kin f m (DiracModel4.γ (cvec (t.propMom g H.loops))))
    (ℓ : LoopMomenta Γ) (w : EuclideanSpace ℝ (Fin 2)) :
    ∫ l : ℝ, uvLogCoeff (uvBarInput t u (Function.update ℓ u (l, w)) 0) =
      -(16 * (Real.pi : ℂ) ^ 3 * (t.kin.charge f : ℂ) ^ 2) * struckTree a t.kin f (t.route.loopCoeff e o) (ℓ o) := by
  set s : ℝ := (t.route.loopCoeff e o : ℝ) with hs
  have hss : s * s = 1 := hcut.sq
  have key := struck_integral_exact left S hcut hh he hb hg (q2 := (t.kin.charge f : ℂ) ^ 2)
    (ψ := struckFun a t.kin f ⟨s * exactPlus t e o ℓ, s * (ℓ o).1, s • (ℓ o).2⟩) ℓ w (fun l v y η => by
      obtain ⟨m0, m1⟩ := E.moms hcut v0 v1 (Function.update ℓ u (l, w)) v (exactPlus t e o ℓ) y hs.symm
      rw [Function.update_of_ne hcut.ne] at m0 m1
      exact hpre _ η _ rfl rfl m0 m1)
  refine key.trans (congrArg _ ?_)
  have hP : exactPlus t e o ℓ = s * (LF.onShellMinus (s * (ℓ o).1 + t.kin.q.minus) (s • (ℓ o).2) - t.kin.q.plus) := by
    simp only [exactPlus, ← hs, E.qe, Int.cast_one, one_mul]
  have hF : exactFactor t e o ℓ = ((2 * Real.pi : ℂ) ^ 8)⁻¹ * (LF.cutFactor (s * (ℓ o).1 + t.kin.q.minus) : ℂ) := by
    simp only [exactFactor, ← hs, E.qe, Int.cast_one, one_mul, hL]
  rw [struckFun_apply, struckBornK_slash, hF, E.qe, ← hs, Int.cast_one, one_mul, struckTree]
  have hm : (⟨s * exactPlus t e o ℓ, s * (ℓ o).1, s • (ℓ o).2⟩ : LC) =
      lcAdd ⟨LF.onShellMinus (s * (ℓ o).1 + t.kin.q.minus) (s • (ℓ o).2), s * (ℓ o).1 + t.kin.q.minus, s • (ℓ o).2⟩
        (lcZsmul (-1) t.kin.q) := by
    generalize LF.onShellMinus (s * (ℓ o).1 + t.kin.q.minus) (s • (ℓ o).2) = W at hP ⊢
    have : s * (s * (W - t.kin.q.plus)) = W + -t.kin.q.plus := by linear_combination (W - t.kin.q.plus) * hss
    rw [hP, this]
    simp [lcAdd, lcZsmul, Kin.q_perp]
  rw [hm]
  have hB : ∀ p : LC, ampFun a t.kin f (lcAdd p (lcZsmul (-1) t.kin.q)) (handbagMat t.kin 4 p) = bornAmpSum a t.kin f p :=
    fun p => by cases a <;> rfl
  have hw : ‖s • (ℓ o).2‖ ^ 2 / (2 * (s * (ℓ o).1 + t.kin.q.minus)) =
      LF.onShellMinus (s * (ℓ o).1 + t.kin.q.minus) (s • (ℓ o).2) := rfl
  rw [hw, hB, struckPref, vtxTreePref, Nat.cast_mul]
  ring

/-- **[R.15a.3.p3.s53] `∫ dl⁻ A₀` in Born form**, region term. -/
theorem struck_target_form (left a : Bool) {t : Term Γ} {f : Fin th.nf} {e b g h0 h1 : Fin Γ.g.nH} {o u : Fin Γ.g.loops}
    (S : StruckLines t.route e b g u o) (hcut : OneCut t e o u) (E : StruckTgt t.route e h0 h1) (hL : Γ.g.loops = 2)
    (v0 : t.vsub (Γ.g.vtx h0) = MomSub.id _) (v1 : t.vsub (Γ.g.vtx h1) = MomSub.id _) (hh : t.hardPlus = some o)
    (he : t.lsub e = tgtSub o) (hb : t.lsub b = tgtSub o) (hg : t.lsub g = tgtSub o)
    {K : Kin th.nf} (hK : t.factorTerm.kin = K)
    (hpre : ∀ (H : HardSplit Γ) (η : ℝ) (m : LC), H.extra = true → H.lsq = 0 → t.vertexMom h0 H.loops = m →
      t.vertexMom h1 H.loops = lcNeg m → preIntegrandD t H η 4 =
        struckDen left ((t.kin.charge f : ℂ) ^ 2) (t.factorTerm.propMom g H.loops) (t.factorTerm.propMom b H.loops) η *
          struckFunHard a t.kin K f m (DiracModel4.γ (cvec (t.factorTerm.propMom g H.loops))))
    (ℓ : LoopMomenta Γ) (w : EuclideanSpace ℝ (Fin 2)) :
    ∫ l : ℝ, uvLogCoeff (uvBarInput t u (Function.update ℓ u (l, w)) 0) =
      -(16 * (Real.pi : ℂ) ^ 3 * (t.kin.charge f : ℂ) ^ 2) *
        struckTreeHard a t.kin.T K f (t.route.loopCoeff e o) (ℓ o) := by
  set s : ℝ := (t.route.loopCoeff e o : ℝ) with hs
  have hss : s * s = 1 := hcut.sq
  have hP : -(s * ((t.route.qCoeff e : ℝ) * t.factorTerm.kin.q.plus)) = -(s * K.q.plus) := by
    rw [E.qe, hK, Int.cast_one, one_mul]
  have key := struck_integral_target left S hcut hh he hb hg (q2 := (t.kin.charge f : ℂ) ^ 2)
    (ψ := struckFunHard a t.kin K f ⟨-K.q.plus, s * (ℓ o).1, s • (ℓ o).2⟩) ℓ w (fun l v y η => by
      obtain ⟨m0, m1⟩ := E.moms hcut v0 v1 (Function.update ℓ u (l, w)) v
        (-(s * ((t.route.qCoeff e : ℝ) * t.factorTerm.kin.q.plus))) y hs.symm
      have hz : s * -(s * ((t.route.qCoeff e : ℝ) * t.factorTerm.kin.q.plus)) = -K.q.plus := by
        rw [hP]; linear_combination (-K.q.plus) * hss
      rw [Function.update_of_ne hcut.ne, hz] at m0 m1
      exact hpre _ η _ rfl rfl m0 m1)
  refine key.trans (congrArg _ ?_)
  have hA : ∀ m, ampFun a t.kin f m ((1 / 2 : ℂ) • D4.γ (cvec ⟨0, 1, 0⟩)) = flowDensity a t.kin.T f m := fun m => by
    cases a
    · exact (sum_handbagAmp_gammaPlus _ _ _).2
    · exact (sum_handbagAmp_gammaPlus _ _ _).1
  rw [struckFunHard_apply, struckBornK_slash, hA, hK, E.qe, Int.cast_one, one_mul, hL, struckTreeHard, struckPref,
    vtxTreePref, Nat.cast_mul]
  ring

end DISFact
