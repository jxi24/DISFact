import DISFact.Assembly.HardKernelRegionRealRungTrace
import DISFact.Assembly.HardKernelRegionLimReal
import DISFact.Assembly.HardKernelVertexRegionSum
import DISFact.Assembly.HardKernelTwoCut
import DISFact.Assembly.OrderTwoLadderFlip

/-!
# [P4.h13.reg.c8] The hard factor of a real-emission region term, for any graph

At the momenta of [P4.h13.reg.a] every hard line carries `m, n ∈ {0, 1}` with momentum `k̂ − m l + n q̂` (`hardLine`),
also if the photon momentum runs through the gluon. If the momenta photon mode has trace `0`, the hard factor is
`C N / (D D')` with the trace `N` of the metric mode (`realForm_of_trace`); `realHard_red` gives its conditions
[P4.h13.reg.b.d7].
-/

namespace DISFact.RegionReal

open Complex Filter Set Topology MeasureTheory Chain _root_.DISFact.GE _root_.DISFact.PartonicEval
  _root_.DISFact.CtGraphs _root_.DISFact.OrderTwo _root_.DISFact.HardKernelReal _root_.DISFact.RegionLim

/-! ### The hard lines -/

/-- **[P4.h13.reg.c8.d1]** The momentum `k̂ − m l + n q̂`, `k̂ = (kh, 0, 0)`, `l = (lp, lm, w)`, `q̂ = (−xP, qm, 0)`. -/
noncomputable def hardVec (xP qm kh lp lm : ℝ) (w : EuclideanSpace ℝ (Fin 2)) (m n : ℤ) : LC :=
  ⟨kh - m * lp - n * xP, n * qm - m * lm, -((m : ℝ) • w)⟩

/-- **[P4.h13.reg.c8.h1]** Scalar products of [P4.h13.reg.c8.d1]. -/
theorem dot_hardVec (xP qm kh lp lm : ℝ) (w : EuclideanSpace ℝ (Fin 2)) (m n m' n' : ℤ) :
    LC.dot (hardVec xP qm kh lp lm w m n) (hardVec xP qm kh lp lm w m' n') =
      (kh - m * lp - n * xP) * (n' * qm - m' * lm) + (n * qm - m * lm) * (kh - m' * lp - n' * xP) -
        m * m' * ‖w‖ ^ 2 ∧
    LC.dot (hardVec xP qm kh lp lm w m n) ⟨1, 0, 0⟩ = n * qm - m * lm := by
  simp only [hardVec, LC.dot, inner_neg_left, inner_neg_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_self_eq_norm_sq, inner_zero_right]
  constructor <;> ring

section Lines

variable {nf : ℕ} {f : Fin nf} {p : Fin 12 → Fin 12} {hp : ∀ h, p (p h) = h} {sx sy : Bool}

/-- **[P4.h13.reg.c8.a] The momentum of a hard line** at the momenta [P4.h13.reg.a.d4], for any `q` coefficient of the
gluon. -/
theorem LoopRoute.hardLine {R : MomentumRouting (realG f p hp sx sy)} {hq hg : Fin 12}
    {k j : Fin (realG f p hp sx sy).g.loops} (h : LoopRoute R hq hg k j) (h0 : p 0 ≠ 0 ∧ p 0 ≠ 1) (K : Kin nf)
    (l : List (UVSub (realG f p hp sx sy))) {P x qm : ℝ} (hK : (factorKin K).q = ⟨-(x * P), qm, 0⟩)
    (ℓ : LoopMomenta (realG f p hp sx sy)) (ρ : ℝ) {H : HardSplit (realG f p hp sx sy)} (hd : H.dir = Pi.single j 1)
    (hL : H.loops = twoCutRealMom k j (R.loopCoeff (0 : Fin 12) k) (R.loopCoeff hg j) (R.qCoeff hg) (-(x * P)) qm ρ ℓ)
    {e : Fin 12} (he : (e ≠ 0 ∧ e ≠ 1) ∧ p e ≠ 0 ∧ p e ≠ 1) {m n : ℤ}
    (ck : R.loopCoeff e k = R.loopCoeff (0 : Fin 12) k) (cj : R.loopCoeff e j = -(m * R.loopCoeff hg j))
    (cq : R.qCoeff e = n - m * R.qCoeff hg) {lp t : ℝ} (hlp : lp = R.loopCoeff hg j * (ℓ j).1 + R.qCoeff hg * -(x * P))
    (ht : t = ‖(ℓ j).2‖ ^ 2 + ρ ^ 2) :
    (realT0 K R l).factorTerm.propMom e H.loops = hardVec (x * P) qm (realPlus (-(x * P)) qm lp t) lp (gluonMinus lp t)
      ((R.loopCoeff hg j : ℝ) • (ℓ j).2) m n ∧
    ltCoeff (realT0 K R l).factorTerm H.dir e = -(m * (R.loopCoeff hg j : ℂ)) := by
  have ha0 : (R.loopCoeff (0 : Fin 12) k : ℝ) ≠ 0 := by rcases h.pk with e | e <;> rw [e] <;> norm_num
  have hss : (R.loopCoeff hg j : ℝ) * R.loopCoeff hg j = 1 := by rcases h.gj with e | e <;> rw [e] <;> norm_num
  have Lk : H.loops k = ⟨realPlus (-(x * P)) qm lp t / R.loopCoeff (0 : Fin 12) k, (ℓ k).1, (ℓ k).2⟩ := by
    rw [hL, hlp, ht]; exact ite_eq_left rfl
  have Lj : H.loops j = ⟨(ℓ j).1, R.loopCoeff hg j * (gluonMinus lp t - R.qCoeff hg * qm), (ℓ j).2⟩ := by
    rw [hL, hlp, ht]; exact ite_eq_right h.ne.symm
  constructor
  · refine (h.mom h0 (factorKin K) l he H.loops).trans ?_
    rw [Lk, Lj, ck, cj, cq, hK]
    simp only [hardVec, LC.mk.injEq]
    refine ⟨?_, ?_, ?_⟩
    · push_cast; rw [mul_div_cancel₀ _ ha0]; nth_rewrite 3 [hlp]; ring
    · push_cast; linear_combination (-(m : ℝ) * (gluonMinus lp t - R.qCoeff hg * qm)) * hss
    · push_cast; rw [neg_smul, mul_smul]
  · rw [hd]
    refine (h.lt h0 (factorKin K) l he).trans ?_
    rw [cj]; push_cast; ring

/-- **[P4.h13.reg.c8.d2]** The kinematics of the hard part: `H` at the regulated `l_T² = ‖w‖² + ρ²`, both cut lines on
shell, and the hard lines of [P4.h13.reg.c8.a]. -/
structure HardKin (R : MomentumRouting (realG f p hp sx sy)) (hg : Fin 12) (k j : Fin (realG f p hp sx sy).g.loops)
    (t : Term (realG f p hp sx sy)) (H : HardSplit (realG f p hp sx sy)) (xP qm kh lp lm ρ : ℝ)
    (w : EuclideanSpace ℝ (Fin 2)) : Prop where
  extra : H.extra = true
  lsq : H.lsq = -ρ ^ 2
  on1 : 2 * lp * lm = ‖w‖ ^ 2 + ρ ^ 2
  on2 : 2 * (kh - lp - xP) * (qm - lm) = ‖w‖ ^ 2 + ρ ^ 2
  sgn : (R.loopCoeff hg j : ℂ) * R.loopCoeff hg j = 1
  line : ∀ e : Fin 12, ((e ≠ 0 ∧ e ≠ 1) ∧ p e ≠ 0 ∧ p e ≠ 1) → ∀ m n : ℤ,
    R.loopCoeff e k = R.loopCoeff (0 : Fin 12) k → R.loopCoeff e j = -(m * R.loopCoeff hg j) →
    R.qCoeff e = n - m * R.qCoeff hg → t.propMom e H.loops = hardVec xP qm kh lp lm w m n ∧
      ltCoeff t H.dir e = -(m * (R.loopCoeff hg j : ℂ))

/-! ### The hard factor -/

/-- **[P4.h13.reg.c8.d3]** The hard factor `C N(k̂⁺, l⁻) / (D D')` at gluon plus momentum `lp`, `t = l_T²`, with the
propagators left and right of the cut. -/
noncomputable def redH (C : ℂ) (N : ℝ → ℝ → ℂ) (A B : ℝ → ℝ → ℝ) (P x qm η lp t : ℝ) : ℂ :=
  C * N (realPlus (-(x * P)) qm lp t) (gluonMinus lp t) /
    (Model.SM.feynmanDenom true (A (realPlus (-(x * P)) qm lp t) (gluonMinus lp t) : ℝ) η *
      Model.SM.feynmanDenom false (B (realPlus (-(x * P)) qm lp t) (gluonMinus lp t) : ℝ) η)

/-- **[P4.h13.reg.c8.d4]** The constant of the hard factor. -/
noncomputable def redC (K : Kin nf) (f : Fin nf) (P x qm : ℝ) (ε : ℂ) : ℂ :=
  2 * realPre (K.charge f) * (photonSplit (4 - 2 * ε) ⟨P, 0, 0⟩ ⟨-(x * P), qm, 0⟩ K.Q K.i).1

/-- **[P4.h13.reg.c8.b] The real-emission form** [P4.h13.reg.b.d13] from the two traces of the hard line with `γ⁻/2`:
`N` over the two propagators for the metric photon mode, `0` for the momenta mode. -/
theorem realForm_of_trace {R : MomentumRouting (realG f p hp sx sy)} {hq hg : Fin 12}
    {k j : Fin (realG f p hp sx sy).g.loops} (h : LoopRoute R hq hg k j) (h0 : p 0 ≠ 0 ∧ p 0 ≠ 1) (K : Kin nf)
    (hpdf : K.pdf = none) (l : List (UVSub (realG f p hp sx sy))) {P x qm : ℝ}
    (hK : (factorKin K).q = ⟨-(x * P), qm, 0⟩) (hP : (factorKin K).projectorP = ⟨P, 0, 0⟩)
    (two : TwoCutReal (realT0 K R l) k j hq hg (R.loopCoeff (0 : Fin 12) k) (R.loopCoeff hg j))
    (ons : onShellInsertion (realT0 K R l) = false) {hs : List (Fin 12)}
    (pre : ∀ (H : HardSplit (realG f p hp sx sy)) (η : ℝ) (d : ℂ),
      preIntegrandD (realT0 K R l) H η d = 1 / ((Nat.factorial 5 : ℂ) * (Nat.factorial 12 : ℂ)) *
        (1 / (4 * Real.pi : ℂ)) *
        (Matrix.trace (((-(photonSplit d (factorKin K).projectorP (factorKin K).q (factorKin K).Q (factorKin K).i).1) •
            hardMat (realT0 K R l).factorTerm H η d hs .metric +
          (photonSplit d (factorKin K).projectorP (factorKin K).q (factorKin K).Q (factorKin K).i).2 •
            hardMat (realT0 K R l).factorTerm H η d hs .momenta) * ((1 / 2 : ℂ) • D4.γ (cvec ⟨1, 0, 0⟩))) *
          (4 / 3 * K.T.treeQuarkDensity f ⟨R.loopCoeff (0 : Fin 12) k * (H.loops k).plus,
            R.loopCoeff (0 : Fin 12) k * (H.loops k).minus,
            (R.loopCoeff (0 : Fin 12) k : ℝ) • (H.loops k).perp⟩)))
    {N : ℂ → ℝ → ℝ → ℂ} {A B : ℝ → ℝ → ℝ}
    (tr : ∀ (H : HardSplit (realG f p hp sx sy)) (η : ℝ) (ε : ℂ) (kh lp lm ρ : ℝ) (w : EuclideanSpace ℝ (Fin 2)),
      ε ≠ 0 → HardKin R hg k j (realT0 K R l).factorTerm H (x * P) qm kh lp lm ρ w →
      Matrix.trace (hardMat (realT0 K R l).factorTerm H η (4 - 2 * ε) hs .metric *
          ((1 / 2 : ℂ) • DiracModel4.γ (cvec ⟨1, 0, 0⟩))) =
        -((4 * Real.pi) ^ 2 * (K.charge f : ℂ) ^ 2 / (Model.SM.feynmanDenom true (A kh lm : ℝ) η *
          Model.SM.feynmanDenom false (B kh lm : ℝ) η)) * N ε kh lm ∧
      Matrix.trace (hardMat (realT0 K R l).factorTerm H η (4 - 2 * ε) hs .momenta *
          ((1 / 2 : ℂ) • DiracModel4.γ (cvec ⟨1, 0, 0⟩))) = 0) :
    RealForm (realT0 K R l) k j hq hg (R.loopCoeff (0 : Fin 12) k) (R.loopCoeff hg j) P x qm
      (fun ε => redH (redC K f P x qm ε) (N ε) A B P x qm) (K.T.treeQuarkDensity f) where
  two := two
  loops := by simp [FGraph.loops]
  pdf := hpdf
  pct := rfl
  ons := ons
  shape := h.shape
  q := hK
  pre := by
    intro ℓ ρ η ε hε hη c1 c2
    rw [show (realT0 K R l).route.qCoeff hg = R.qCoeff hg from rfl] at c1 c2 ⊢
    have ha0 : (R.loopCoeff (0 : Fin 12) k : ℝ) ≠ 0 := by rcases h.pk with e | e <;> rw [e] <;> norm_num
    have hss : (R.loopCoeff hg j : ℝ) * R.loopCoeff hg j = 1 := by rcases h.gj with e | e <;> rw [e] <;> norm_num
    obtain ⟨lp, hlp⟩ : ∃ lp : ℝ, lp = R.loopCoeff hg j * (ℓ j).1 + R.qCoeff hg * -(x * P) := ⟨_, rfl⟩
    obtain ⟨tt, htt⟩ : ∃ tt : ℝ, tt = ‖(ℓ j).2‖ ^ 2 + ρ ^ 2 := ⟨_, rfl⟩
    set H : HardSplit (realG f p hp sx sy) := ⟨Pi.single j 1, twoCutRealMom k j (R.loopCoeff (0 : Fin 12) k)
      (R.loopCoeff hg j) (R.qCoeff hg) (-(x * P)) qm ρ ℓ, -ρ ^ 2, true⟩ with hH
    have Lk : H.loops k = ⟨realPlus (-(x * P)) qm lp tt / R.loopCoeff (0 : Fin 12) k, (ℓ k).1, (ℓ k).2⟩ := by
      rw [hlp, htt]; exact ite_eq_left rfl
    rw [← hlp, ← htt] at c2 ⊢
    rw [← hlp] at c1
    have hn : ‖(R.loopCoeff hg j : ℝ) • (ℓ j).2‖ ^ 2 = ‖(ℓ j).2‖ ^ 2 := by
      rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, sq, hss, one_mul]
    have hkin : HardKin R hg k j (realT0 K R l).factorTerm H (x * P) qm (realPlus (-(x * P)) qm lp tt) lp
        (gluonMinus lp tt) ρ ((R.loopCoeff hg j : ℝ) • (ℓ j).2) := by
      refine ⟨rfl, rfl, ?_, ?_, by exact_mod_cast hss, fun e he m n ck cj cq =>
        h.hardLine h0 K l hK ℓ ρ rfl rfl he ck cj cq hlp htt⟩
      · rw [hn, ← htt, gluonMinus]; field_simp
      · rw [hn, ← htt, realPlus]; field_simp; ring
    obtain ⟨M1, M2⟩ := tr H η ε _ _ _ _ _ hε hkin
    have hdens : (⟨R.loopCoeff (0 : Fin 12) k * (H.loops k).plus, R.loopCoeff (0 : Fin 12) k * (H.loops k).minus,
        (R.loopCoeff (0 : Fin 12) k : ℝ) • (H.loops k).perp⟩ : LC) = ⟨realPlus (-(x * P)) qm lp tt,
          R.loopCoeff (0 : Fin 12) k * (ℓ k).1, (R.loopCoeff (0 : Fin 12) k : ℝ) • (ℓ k).2⟩ := by
      rw [Lk, LC.mk.injEq]
      exact ⟨by field_simp, rfl, rfl⟩
    refine (pre H η (4 - 2 * ε)).trans ?_
    rw [hdens]
    have hγ : D4.γ (cvec ⟨1, 0, 0⟩) = DiracModel4.γ (cvec ⟨1, 0, 0⟩) := rfl
    rw [hγ, add_mul, Matrix.trace_add, smul_mul_assoc, smul_mul_assoc, Matrix.trace_smul, Matrix.trace_smul, M1, M2,
      hP, hK]
    unfold redH redC realPre
    rw [show (factorKin K).Q = K.Q from rfl, show (factorKin K).i = K.i from rfl]
    generalize Model.SM.feynmanDenom true _ η * Model.SM.feynmanDenom false _ η = D
    have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    simp only [smul_eq_mul, mul_zero, add_zero, div_eq_mul_inv]
    generalize D⁻¹ = D'
    field_simp
    ring

end Lines

/-! ### The conditions on the hard factor -/

section Hard

variable {P x qm : ℝ}

/-- **[P4.h13.reg.c8.h2]** Lower bounds of a propagator denominator. -/
theorem norm_feynmanDenom (b : Bool) (a η : ℝ) : |a| ≤ ‖Model.SM.feynmanDenom b (a : ℂ) η‖ ∧
    |η| ≤ ‖Model.SM.feynmanDenom b (a : ℂ) η‖ := by
  constructor
  · have := Complex.abs_re_le_norm (Model.SM.feynmanDenom b (a : ℂ) η)
    simpa [Model.SM.feynmanDenom] using this
  · have := Complex.abs_im_le_norm (Model.SM.feynmanDenom b (a : ℂ) η)
    cases b <;> simpa [Model.SM.feynmanDenom, Chain.i0Sign] using this

/-- **[P4.h13.reg.c8.h3]** `l⁻` and `k̂⁺` at the point `(ξ, u)`. -/
theorem kin_point (hP : 0 < P) (hq : 0 < qm) {ξ u : ℝ} (hξ : x < ξ) (hu0 : 0 < u) (hu1 : u < 1) :
    gluonMinus (lpOf P x ξ u) (ttOf P x qm ξ u) = qm * u ∧
      realPlus (-(x * P)) qm (lpOf P x ξ u) (ttOf P x qm ξ u) = ξ * P := by
  obtain ⟨-, -, -, h1, h2⟩ := kin_at hP hq hξ hu0 hu1
  exact ⟨by linarith, (div_eq_iff hP.ne').1 h2⟩

/-- **[P4.h13.reg.c8.h5]** The limit `η → 0` of a constant over two propagator denominators. -/
theorem tendsto_div_feynmanDenom (c : ℂ) {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) :
    Tendsto (fun η : ℝ => c / (Model.SM.feynmanDenom true a η * Model.SM.feynmanDenom false b η)) (𝓝[>] 0)
      (𝓝 (c / (Model.SM.feynmanDenom true a 0 * Model.SM.feynmanDenom false b 0))) := by
  have hD : ∀ (s : Bool) (a : ℂ), Continuous fun η : ℝ => Model.SM.feynmanDenom s a η := fun s a =>
    continuous_const.add ((continuous_ofReal.comp (continuous_const.mul continuous_id)).mul continuous_const)
  have h1 : Continuous fun η : ℝ => Model.SM.feynmanDenom true a η * Model.SM.feynmanDenom false b η :=
    (hD true a).mul (hD false b)
  have h2 : Model.SM.feynmanDenom true a 0 * Model.SM.feynmanDenom false b 0 ≠ 0 := by
    rw [feynmanDenom_zero, feynmanDenom_zero]; exact mul_ne_zero ha hb
  have h3 := ((h1.tendsto 0).inv₀ h2).const_mul c
  simp only [← div_eq_mul_inv] at h3
  exact h3.mono_left nhdsWithin_le_nhds

/-- **[P4.h13.reg.c8.c] The conditions [P4.h13.reg.b.d7]** for [P4.h13.reg.c8.d3], from the bound at `η = 0`. -/
theorem realHard_red (hP : 0 < P) (hq : 0 < qm) (hx : 0 < x) (C : ℂ) {N : ℝ → ℝ → ℂ} {A B : ℝ → ℝ → ℝ}
    (cN : Continuous (Function.uncurry N)) (cA : Continuous (Function.uncurry A)) (cB : Continuous (Function.uncurry B))
    (hne : ∀ ξ ∈ Ioo x 1, ∀ u ∈ Ioo (0 : ℝ) 1, A (ξ * P) (qm * u) ≠ 0 ∧ B (ξ * P) (qm * u) ≠ 0) {M : ℝ}
    (hb : ∀ ξ ∈ Ioo x 1, ∀ u ∈ Ioo (0 : ℝ) 1, ‖N (ξ * P) (qm * u)‖ ≤
      M / ((ξ - x) * u) * (|A (ξ * P) (qm * u)| * |B (ξ * P) (qm * u)|)) :
    RealHard (redH C N A B P x qm) (fun ξ u => redH C N A B P x qm 0 (lpOf P x ξ u) (ttOf P x qm ξ u)) P x qm := by
  refine ⟨fun η => ?_, ⟨‖C‖ * M, fun η hη ξ hξ u hu => ?_⟩, fun η hη lp hl => ?_, fun ξ hξ u hu => ?_⟩
  · have hm : Measurable fun y : ℝ × ℝ => (realPlus (-(x * P)) qm y.1 y.2, gluonMinus y.1 y.2) := by
      unfold realPlus gluonMinus; fun_prop
    have mN := cN.measurable.comp hm
    have mA := measurable_ofReal.comp (cA.measurable.comp hm)
    have mB := measurable_ofReal.comp (cB.measurable.comp hm)
    unfold Function.uncurry redH Model.SM.feynmanDenom
    exact (measurable_const.mul mN).div ((mA.add measurable_const).mul (mB.add measurable_const))
  · obtain ⟨e1, e2⟩ := kin_point hP hq hξ.1 hu.1 hu.2
    obtain ⟨nA, nB⟩ := hne ξ hξ u hu
    unfold redH
    rw [e1, e2, norm_div, norm_mul, norm_mul, mul_div_assoc, mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    have pA := abs_pos.2 nA
    have pB := abs_pos.2 nB
    refine (div_le_div_of_nonneg_left (norm_nonneg _) (mul_pos pA pB) (mul_le_mul (norm_feynmanDenom _ _ _).1
      (norm_feynmanDenom _ _ _).1 pB.le (norm_nonneg _))).trans ?_
    exact (div_le_iff₀ (mul_pos pA pB)).2 (hb ξ hξ u hu)
  · obtain ⟨M', hM'⟩ := (isCompact_Icc.prod isCompact_Icc : IsCompact (Icc (x * P) P ×ˢ Icc (0 : ℝ) qm)).exists_bound_of_continuousOn
      cN.continuousOn
    refine ⟨‖C‖ * M' / (η * η), fun t ht0 ht1 hk => ?_⟩
    have hm0 : 0 < gluonMinus lp t := by unfold gluonMinus; positivity
    have hm1 : gluonMinus lp t < qm := by
      unfold gluonMinus; rw [div_lt_iff₀ (by positivity)]; linarith
    have hk0 : x * P ≤ realPlus (-(x * P)) qm lp t := by
      have : 0 ≤ t / (2 * (qm - gluonMinus lp t)) := div_nonneg ht0.le (by linarith)
      unfold realPlus; linarith
    have hN := hM' (realPlus (-(x * P)) qm lp t, gluonMinus lp t) ⟨⟨hk0, hk⟩, hm0.le, hm1.le⟩
    have hη' : ∀ (b : Bool) (a : ℝ), η ≤ ‖Model.SM.feynmanDenom b (a : ℂ) η‖ := fun b a =>
      (le_abs_self η).trans (norm_feynmanDenom b a η).2
    have d1 := hη' true (A (realPlus (-(x * P)) qm lp t) (gluonMinus lp t))
    have d2 := hη' false (B (realPlus (-(x * P)) qm lp t) (gluonMinus lp t))
    unfold redH
    change ‖N (realPlus (-(x * P)) qm lp t) (gluonMinus lp t)‖ ≤ M' at hN
    generalize Model.SM.feynmanDenom true _ η = D1 at d1 ⊢
    generalize Model.SM.feynmanDenom false _ η = D2 at d2 ⊢
    generalize N _ _ = n at hN ⊢
    rw [norm_div, norm_mul, norm_mul]
    have h1 : ‖C‖ * ‖n‖ ≤ ‖C‖ * M' := mul_le_mul_of_nonneg_left hN (norm_nonneg _)
    have h2 : η * η ≤ ‖D1‖ * ‖D2‖ := mul_le_mul d1 d2 hη.le (norm_nonneg _)
    exact div_le_div₀ (mul_nonneg (norm_nonneg _) ((norm_nonneg _).trans hN)) h1 (mul_pos hη hη) h2
  · obtain ⟨e1, e2⟩ := kin_point hP hq hξ.1 hu.1 hu.2
    obtain ⟨nA, nB⟩ := hne ξ hξ u hu
    unfold redH
    rw [e1, e2]
    exact tendsto_div_feynmanDenom _ (by exact_mod_cast nA) (by exact_mod_cast nB)

/-- **[P4.h13.reg.c8.h4]** The limit value of the hard factor. -/
theorem redH_zero (hP : 0 < P) (hq : 0 < qm) (C : ℂ) (N : ℝ → ℝ → ℂ) (A B : ℝ → ℝ → ℝ) {ξ u : ℝ} (hξ : x < ξ)
    (hu0 : 0 < u) (hu1 : u < 1) : redH C N A B P x qm 0 (lpOf P x ξ u) (ttOf P x qm ξ u) =
      C * N (ξ * P) (qm * u) / ((A (ξ * P) (qm * u) : ℝ) * (B (ξ * P) (qm * u) : ℝ)) := by
  obtain ⟨e1, e2⟩ := kin_point hP hq hξ hu0 hu1
  unfold redH
  rw [e1, e2, feynmanDenom_zero, feynmanDenom_zero]

end Hard

end DISFact.RegionReal
