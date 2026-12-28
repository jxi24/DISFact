import DISFact.Assembly.HardKernelRealRoute

/-!
# `disOneLoop` on the real-emission graphs of a quark target equals the real-emission kernel (P4.h13)

* `disOneLoop_plus`: the two-particle profile of [G.37.E33] for a graph `realG` whose numerator has the form
  `X₀/y + X₁ + X₂ y` on the phase space ([P4.h13.f3]–[P4.h13.f6]);
* `sum_disOneLoop_plus`: the four representatives sum to `e_f²/(5! 12!)` times `realC2` [G.37.R11], for `F₂/x`.
-/

namespace DISFact.HardKernelReal

open Complex Set _root_.DISFact.GE _root_.DISFact.PartonicEval _root_.DISFact.CtGraphs _root_.DISFact.OrderTwo

variable {nf : ℕ} {Γ : CutGraph nf}

/-! ### Momenta -/

/-- **[P4.h13.k1]** Lines with the same loop coefficients. -/
theorem lineMomentum_shift (R : MomentumRouting Γ) (q : LC) (L : FullLoop Γ) {h e : Fin Γ.g.nH} (n : ℤ)
    (hl : R.loopCoeff h = R.loopCoeff e) (hq : R.qCoeff h = R.qCoeff e + n) :
    lineMomentum R q h L = lcAdd (lineMomentum R q e L) (lcZsmul n q) := by
  simp only [lineMomentum, hl, hq]
  generalize zlin (R.loopCoeff e) L = w
  simp only [lcAdd, lcZsmul, LC.mk.injEq]
  refine ⟨by push_cast; ring, by push_cast; ring, by push_cast; module⟩

/-- **[P4.h13.k1]** The momenta at the point [G.37.E26]. -/
theorem lineMomentum_hardPoint (R : MomentumRouting Γ) (q : LC) (L : FullLoop Γ) (c : Fin Γ.g.loops → ℤ)
    (lp lm ρ : ℝ) (h : Fin Γ.g.nH) :
    lineMomentum R q h (hardPoint L c lp lm ρ).loops = lcAdd (lineMomentum R q h L)
      (lcZsmul (∑ j, R.loopCoeff h j * c j) ⟨lp, lm, EuclideanSpace.single 0 ρ⟩) := by
  simp only [lineMomentum, zlin, hardPoint, lcAdd, lcZsmul, LC.mk.injEq]
  have key : ∀ (F : Fin Γ.g.loops → ℝ) (x : ℝ), (∑ j, (R.loopCoeff h j : ℝ) * (F j + (c j : ℝ) * x)) =
      (∑ j, (R.loopCoeff h j : ℝ) * F j) + ((∑ j, R.loopCoeff h j * c j : ℤ) : ℝ) * x := by
    intro F x
    push_cast
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  refine ⟨?_, ?_, ?_⟩
  · rw [key]; ring
  · rw [key]; ring
  · have : (∑ j, (R.loopCoeff h j : ℝ) • ((L j).perp + (c j : ℝ) • (EuclideanSpace.single 0 ρ : EuclideanSpace ℝ (Fin 2)))) =
        (∑ j, (R.loopCoeff h j : ℝ) • (L j).perp) +
          ((∑ j, R.loopCoeff h j * c j : ℤ) : ℝ) • EuclideanSpace.single 0 ρ := by
      push_cast
      rw [Finset.sum_smul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by rw [smul_add, smul_smul]
    rw [this]; abel

/-- **[P4.h13.k1]** Line momenta of a base term. -/
theorem propMom_base (kin : Kin nf) (R : MomentumRouting Γ) (h : Fin Γ.g.nH) (L : FullLoop Γ) :
    (Term.base kin R).propMom h L = lineMomentum R kin.q h L := by
  simp [Term.propMom, Term.base, MomSub.id_apply]

/-- **[P4.h13.k2]** The photon momentum in the frame of [G.37.E6]. -/
theorem photonMom_eq (z Q : ℝ) : photonMom 1 0 z Q = ⟨-z, Q ^ 2 / (2 * z), 0⟩ := by
  have hx : xNachtmann 0 z Q = z := by norm_num [xNachtmann]
  simp [photonMom, hx]

/-- **[P4.h13.k3]** The invariants [P4.h13.f1] of the on-shell cut quark with plus fraction `y`. -/
theorem realKin_of_point {z y Q : ℝ} (hz0 : 0 < z) (hz1 : z < 1) (hy0 : 0 < y) (k : LC)
    (hkp : k.plus = y * (1 - z))
    (hkm : k.minus = Q ^ 2 * (1 - z) / z * (y * (1 - y)) / (2 * (y * (1 - z))))
    (hkn : ‖k.perp‖ ^ 2 = Q ^ 2 * (1 - z) / z * (y * (1 - y))) :
    RealKin z y Q (lcAdd k (lcZsmul (-1) (photonMom 1 0 z Q))) k
      (lcAdd (momentum 1) (lcZsmul 1 (photonMom 1 0 z Q))) := by
  have h1 : (1 - z) ≠ 0 := (sub_pos.2 hz1).ne'
  have hzz := hz0.ne'
  have hyy := hy0.ne'
  rw [photonMom_eq]
  constructor <;>
    simp only [LC.dot, momentum, lcAdd, lcZsmul, smul_zero, add_zero, inner_zero_left, inner_zero_right,
      real_inner_self_eq_norm_sq, hkn, hkp, hkm] <;>
    push_cast <;> field_simp <;> ring

/-! ### The `y` integral -/

/-- **[P4.h13.y1]** The `y` integral of `S(ŝ y(1−y)) (c₀/y + c₁ + c₂ y)`, `S` the transverse sphere. -/
noncomputable def yInt (Q2 z : ℝ) (ε c0 c1 c2 : ℂ) : ℂ :=
  (Real.pi : ℂ) ^ (1 - ε) / Gamma (1 - ε) * ((PartonicR.shat Q2 z : ℝ) : ℂ) ^ (-ε) *
    (c0 * (Gamma (-ε) * Gamma (1 - ε) / Gamma (1 - 2 * ε)) +
      c1 * (Gamma (1 - ε) * Gamma (1 - ε) / Gamma (2 - 2 * ε)) +
      c2 * (Gamma (2 - ε) * Gamma (1 - ε) / Gamma (3 - 2 * ε)))

/-- **[P4.h13.y2]** [P4.h13.y1] is the endpoint-regulated integral, for `0 < ‖ε‖ < 1`. -/
theorem endpointRegAny_yInt {Q2 z : ℝ} (hQ : 0 < Q2) (hz0 : 0 < z) (hz1 : z < 1) {ε : ℂ} (h0 : ε ≠ 0)
    (h1 : ‖ε‖ < 1) (c0 c1 c2 : ℂ) {g : ℝ → ℂ}
    (hg : EqOn g (fun y => DR.sphereIntegral (FR.transverseDim ε) (PartonicR.shat Q2 z * (y * (1 - y)))
      (fun _ => 1) * (c0 / y + c1 + c2 * y)) (Ioo 0 1)) :
    DR.endpointRegAny g 1 = yInt Q2 z ε c0 c1 c2 := by
  have hre := SE.re_lt_one_of_norm_lt_one h1
  have hre' : -1 < ε.re := by have := neg_le_of_abs_le (abs_re_le_norm ε); linarith
  have hne : ∀ a : ℂ, a.re ≠ 0 → a ≠ 0 := fun a h ha => h (by rw [ha]; rfl)
  have hs : (0 : ℝ) < PartonicR.shat Q2 z := div_pos (mul_pos hQ (by linarith)) hz0
  have hdom1 : ε ∈ DR.betaGenDomain 0 (-1) 1 (-1) := by
    constructor <;> simp [DR.affExp] <;> linarith
  have hdom2 : ε ∈ DR.betaGenDomain 1 (-1) 1 (-1) := by
    constructor <;> simp [DR.affExp] <;> linarith
  have hdom3 : ε ∈ DR.betaGenDomain 2 (-1) 1 (-1) := by
    constructor <;> simp [DR.affExp] <;> linarith
  have hq0 : DR.affExp 0 (-1) ε ≠ 0 := by simp [DR.affExp, h0]
  have hp1 : DR.affExp 1 (-1) ε ≠ 0 := hne _ (by simp [DR.affExp]; linarith)
  have hp2 : DR.affExp 2 (-1) ε ≠ 0 := hne _ (by simp [DR.affExp]; linarith)
  have hW1 : ∃ ε', 0 < (DR.affExp 0 (-1) ε').re ∧ 0 < (DR.affExp 1 (-1) ε').re :=
    ⟨-1 / 2, by norm_num [DR.affExp], by norm_num [DR.affExp]⟩
  have hW2 : ∃ ε', 0 < (DR.affExp 1 (-1) ε').re ∧ 0 < (DR.affExp 1 (-1) ε').re :=
    ⟨0, by norm_num [DR.affExp], by norm_num [DR.affExp]⟩
  have hW3 : ∃ ε', 0 < (DR.affExp 2 (-1) ε').re ∧ 0 < (DR.affExp 1 (-1) ε').re :=
    ⟨0, by norm_num [DR.affExp], by norm_num [DR.affExp]⟩
  set b1 := DR.betaGen 0 (-1) 1 (-1) ε
  set b2 := DR.betaGen 1 (-1) 1 (-1) ε
  set b3 := DR.betaGen 2 (-1) 1 (-1) ε
  set A : ℂ := (Real.pi : ℂ) ^ (1 - ε) / Gamma (1 - ε) * ((PartonicR.shat Q2 z : ℝ) : ℂ) ^ (-ε)
  have hEq : EqOn g (fun y => (A * c0) * b1 y + ((A * c1) * b2 y + (A * c2) * b3 y)) (Ioo 0 1) := by
    intro y hy
    have hy0 : 0 < y := hy.1
    have h1y : 0 < 1 - y := by linarith [hy.2]
    have hyne : (y : ℂ) ≠ 0 := by exact_mod_cast hy0.ne'
    rw [hg hy]
    simp only [PartonicR.sphereIntegral_transverseDim, b1, b2, b3, A, DR.betaGen, DR.affExp]
    rw [ofReal_mul (PartonicR.shat Q2 z), mul_cpow_ofReal_nonneg hs.le (mul_pos hy0 h1y).le, ofReal_mul,
      mul_cpow_ofReal_nonneg hy0.le h1y.le, show ((1 - y : ℝ) : ℂ) = 1 - (y : ℂ) by push_cast; ring]
    rw [show (1 : ℂ) + -1 * ε - 1 = -ε by ring, show (0 : ℂ) + -1 * ε - 1 = -ε + -1 by ring,
      show (2 : ℂ) + -1 * ε - 1 = -ε + 1 by ring, cpow_add _ _ hyne, cpow_add _ _ hyne,
      cpow_neg_one, cpow_one]
    field_simp
    ring
  have D1 := (DR.betaGenData 0 (-1) 1 (-1) hdom1).smul (A * c0)
  have D2 := (DR.betaGenData 1 (-1) 1 (-1) hdom2).smul (A * c1)
  have D3 := (DR.betaGenData 2 (-1) 1 (-1) hdom3).smul (A * c2)
  rw [DR.endpointRegAny_congr hEq, DR.endpointRegAny_add D1 (D2.add D3),
    DR.endpointRegAny_add D2 D3,
    DR.endpointRegAny_smul_betaGen hW1 hdom1 hq0 hp1 (A * c0) (fun _ _ => rfl),
    DR.endpointRegAny_smul_betaGen hW2 hdom2 hp1 hp1 (A * c1) (fun _ _ => rfl),
    DR.endpointRegAny_smul_betaGen hW3 hdom3 hp2 hp1 (A * c2) (fun _ _ => rfl)]
  simp only [DR.affExp, yInt, A]
  ring_nf

/-! ### The profile of one graph -/

/-- **[P4.h13.v1.a]** The metric weight of the photon at `p = (1, 0, 0)`, `d = 4 − 2ε`. -/
noncomputable def photonA : StructFn → ℝ → ℂ → ℂ
  | .F1, _, ε => 1 / (2 - 2 * ε)
  | .F2, z, ε => 2 * z / (2 - 2 * ε)

/-- **[P4.h13.v1.b]** The momenta weight of the photon at `p = (1, 0, 0)`, `d = 4 − 2ε`. -/
noncomputable def photonB : StructFn → ℝ → ℝ → ℂ → ℂ
  | .F1, Q, z, ε => 4 * z ^ 2 / (Q ^ 2 * (2 - 2 * ε))
  | .F2, Q, z, ε => 8 * (3 - 2 * ε) * z ^ 3 / (Q ^ 2 * (2 - 2 * ε))

/-- **[P4.h13.v1.c]** The constant of the metric weight. -/
noncomputable def splitA : StructFn → ℂ
  | .F1 => 1
  | .F2 => 2

/-- **[P4.h13.v1.d]** The `ε`-dependent constant of the momenta weight. -/
noncomputable def splitB : StructFn → ℂ → ℂ
  | .F1, _ => 4
  | .F2, ε => 8 * (3 - 2 * ε)

/-- **[P4.h13.v1.e]** Both photon weights are `StructFn.weight z` times a function common to `F₁` and `F₂`. -/
theorem photonA_eq (i : StructFn) (z : ℝ) (ε : ℂ) :
    photonA i z ε = splitA i * (i.weight z : ℂ) / (2 - 2 * ε) := by
  cases i <;> simp [photonA, splitA, StructFn.weight]

/-- **[P4.h13.v1.f]** As [P4.h13.v1.e], momenta weight. -/
theorem photonB_eq (i : StructFn) (Q z : ℝ) (ε : ℂ) :
    photonB i Q z ε = splitB i ε * (i.weight z : ℂ) * z ^ 2 / (Q ^ 2 * (2 - 2 * ε)) := by
  cases i <;> simp only [photonB, splitB, StructFn.weight, ofReal_one] <;> ring

/-- **[P4.h13.v1.g]** The weight `1` or `z` does not vanish for `z > 0`. -/
theorem weight_ne_zero (i : StructFn) {z : ℝ} (hz : 0 < z) : (i.weight z : ℂ) ≠ 0 := by
  cases i
  · simp [StructFn.weight]
  · exact_mod_cast hz.ne'

/-- **[P4.h13.v1.h] The photon weights** of `F₁` and `F₂` in a frame `P = (P⁺, 0, 0)`, `q = (−xP⁺, q⁻, 0)`. -/
theorem photonSplit_frame (i : StructFn) {P x qm Q : ℝ} (hP : 0 < P) (hx : 0 < x) (hqm : 0 < qm)
    (hQ : 2 * qm * (x * P) = Q ^ 2) {ε : ℂ} (h1 : ‖ε‖ < 1) :
    photonSplit (4 - 2 * ε) ⟨P, 0, 0⟩ ⟨-(x * P), qm, 0⟩ Q i = (photonA i x ε, photonB i Q x ε) := by
  have hne : (1 - ε : ℂ) ≠ 0 := by
    intro h
    have := SE.re_lt_one_of_norm_lt_one h1
    have h' := congrArg Complex.re h
    simp at h'; linarith
  have h2 : (4 - 2 * ε - 2 : ℂ) = 2 * (1 - ε) := by ring
  have h3 : (2 - 2 * ε : ℂ) = 2 * (1 - ε) := by ring
  have h4 : (4 - 2 * ε - 1 : ℂ) = 3 - 2 * ε := by ring
  have hPC : (P : ℂ) ≠ 0 := by exact_mod_cast hP.ne'
  have hxC : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  have hqC : (qm : ℂ) ≠ 0 := by exact_mod_cast hqm.ne'
  have hQC : (Q : ℂ) ^ 2 = 2 * qm * (x * P) := by exact_mod_cast hQ.symm
  have e1 : LC.dot ⟨P, 0, 0⟩ ⟨-(x * P), qm, 0⟩ = P * qm := by simp [LC.dot]
  have e2 : LC.dot ⟨P, 0, 0⟩ ⟨P, 0, 0⟩ = 0 := by simp [LC.dot]
  cases i <;> simp only [photonSplit, photonA, photonB, e1, e2, h2, h3, h4, hQC] <;> push_cast <;>
    refine Prod.ext ?_ ?_ <;> field_simp <;> ring

/-- **[P4.h13.v1.i]** The photon weights of `F₁` and `F₂` at `p = (1, 0, 0)`, `d = 4 − 2ε`. -/
theorem photonSplit_all (i : StructFn) {z Q : ℝ} (hz0 : 0 < z) (hQ : 0 < Q) {ε : ℂ} (h1 : ‖ε‖ < 1) :
    photonSplit (4 - 2 * ε) (momentum 1) (photonMom 1 0 z Q) Q i = (photonA i z ε, photonB i Q z ε) := by
  have h := photonSplit_frame i (P := 1) (x := z) (qm := Q ^ 2 / (2 * z)) (Q := Q) one_pos hz0 (by positivity)
    (by field_simp) h1
  rw [photonMom_eq]
  rw [mul_one] at h
  exact h

/-- **[P4.h14.g8]** The Born weight of a structure function divided by its weight [G.3a]: `½` for `F₁`, `1` for `F₂`. -/
noncomputable def bornWeight (i : StructFn) : ℂ := if i = .F1 then 1 / 2 else 1

/-- **[P4.h14.g8]** -/
theorem bornWeight_F2 : bornWeight .F2 = 1 := rfl

/-- **[P4.h14.g8a]** The metric weight at the endpoint `z = 1` is the Born weight times that of `F₂`. -/
theorem photonA_one (i : StructFn) (ε : ℂ) : photonA i 1 ε = bornWeight i * (2 / (2 - 2 * ε)) := by
  cases i
  · simp only [photonA, bornWeight, if_true]
    ring
  · simp [photonA, bornWeight]

/-- **[P4.h13.v1]** The photon weights of `F₂` at `p = (1, 0, 0)`, `d = 4 − 2ε`. -/
theorem photonSplit_F2 {z Q : ℝ} (hz0 : 0 < z) (hQ : 0 < Q) {ε : ℂ} (h1 : ‖ε‖ < 1) :
    photonSplit (4 - 2 * ε) (momentum 1) (photonMom 1 0 z Q) Q .F2 =
      (2 * z / (2 - 2 * ε), 8 * (3 - 2 * ε) * z ^ 3 / (Q ^ 2 * (2 - 2 * ε))) := by
  have hne : (1 - ε : ℂ) ≠ 0 := by
    intro h
    have := SE.re_lt_one_of_norm_lt_one h1
    have h' := congrArg Complex.re h
    simp at h'; linarith
  have h2 : (4 - 2 * ε - 2 : ℂ) = 2 * (1 - ε) := by ring
  have h3 : (2 - 2 * ε : ℂ) = 2 * (1 - ε) := by ring
  have h4 : (4 - 2 * ε - 1 : ℂ) = 3 - 2 * ε := by ring
  have hzC : (z : ℂ) ≠ 0 := by exact_mod_cast hz0.ne'
  have hQC : (Q : ℂ) ≠ 0 := by exact_mod_cast hQ.ne'
  have e1 : LC.dot (momentum 1) (photonMom 1 0 z Q) = Q ^ 2 / (2 * z) := by
    rw [photonMom_eq]; simp [LC.dot, momentum]
  simp only [photonSplit, e1, momentum_sq, h2, h3, h4]
  push_cast
  refine Prod.ext ?_ ?_ <;> field_simp <;> ring

/-- **[P4.h13.v2]** The common factor of the profiles: couplings, `(2π)^{−d}`, phase space `2π²`. -/
noncomputable def realNorm (e μ : ℝ) (ε : ℂ) : ℂ :=
  FR.couplingFactor μ ε 2 * hardMeasure ε * (2 * (Real.pi : ℂ) ^ 2) * realPre e

/-- **[P4.h13.v2a.all]** The two-particle branch of [G.37.E33] for a quark target, `F₁` and `F₂`. -/
theorem disOneLoop_two_all (i : StructFn) {th : QCDTheory} (ct : CounterTerms th.nf) (f : Fin th.nf) {Γ : CutGraph th.nf}
    {R : MomentumRouting Γ} (hR : routing Γ = some R) (hD : Γ.IsDIS)
    (hlegs : partonicTreeLegs Γ (.quark f)) (hext : externalInsertion R = false)
    (hon : ∀ t : Term Γ, t.route = R → onShellInsertion t = false) {e e' : Fin Γ.g.nH}
    (hcut : cutReps (Γ := Γ) = [e, e']) {j : Fin Γ.g.loops} {c : Fin Γ.g.loops → ℤ}
    (hshape : hardShape R = .one j c) {Q : ℝ} (μ : ℝ) (hQ : 0 < Q) (ε : ℂ) :
    ((disOneLoop th radialDimReg ct (.quark f) Γ i Q μ ε).delta =
        DR.endpointRegAny (disOneLoop th radialDimReg ct (.quark f) Γ i Q μ ε).plus 1 ∧
      (disOneLoop th radialDimReg ct (.quark f) Γ i Q μ ε).reg = 0) ∧
    ∀ (z : ℝ) (hz0 : 0 < z), z < 1 → ∀ (a b : Fin Γ.g.nH) (L : FullLoop Γ),
      PartonicEval.externalPoint R (photonMom 1 0 z Q) = some (a, b, L) →
      (disOneLoop th radialDimReg ct (.quark f) Γ i Q μ ε).plus z =
        disTwoBody (disTerm th ct R i Q μ z hQ hz0) (.quark f) a b e L c z ε / (i.weight z : ℂ) := by
  classical
  have hcond : ¬ ((externalInsertion R || onShellInsertion (disTerm th ct R i Q μ 1 hQ one_pos)) =
      true) := by
    rw [hext, hon _ rfl]; decide
  unfold disOneLoop
  rw [dite_eq_left hQ, ite_eq_left ⟨hD, hlegs⟩]
  simp only [hR]
  rw [ite_eq_right hcond]
  simp only [hcut, hshape]
  refine ⟨⟨rfl, trivial⟩, fun z hz0 hz1 a b L hL => ?_⟩
  rw [dite_eq_left ⟨hz0, hz1⟩]
  simp only [disTerm_q, hL]

/-- **[P4.h13.v2a]** The two-particle branch of [G.37.E33] for a quark target. -/
theorem disOneLoop_two {th : QCDTheory} (ct : CounterTerms th.nf) (f : Fin th.nf) {Γ : CutGraph th.nf}
    {R : MomentumRouting Γ} (hR : routing Γ = some R) (hD : Γ.IsDIS)
    (hlegs : partonicTreeLegs Γ (.quark f)) (hext : externalInsertion R = false)
    (hon : ∀ t : Term Γ, t.route = R → onShellInsertion t = false) {e e' : Fin Γ.g.nH}
    (hcut : cutReps (Γ := Γ) = [e, e']) {j : Fin Γ.g.loops} {c : Fin Γ.g.loops → ℤ}
    (hshape : hardShape R = .one j c) {Q : ℝ} (μ : ℝ) (hQ : 0 < Q) (ε : ℂ) :
    ((disOneLoop th radialDimReg ct (.quark f) Γ .F2 Q μ ε).delta =
        DR.endpointRegAny (disOneLoop th radialDimReg ct (.quark f) Γ .F2 Q μ ε).plus 1 ∧
      (disOneLoop th radialDimReg ct (.quark f) Γ .F2 Q μ ε).reg = 0) ∧
    ∀ (z : ℝ) (hz0 : 0 < z), z < 1 → ∀ (a b : Fin Γ.g.nH) (L : FullLoop Γ),
      PartonicEval.externalPoint R (photonMom 1 0 z Q) = some (a, b, L) →
      (disOneLoop th radialDimReg ct (.quark f) Γ .F2 Q μ ε).plus z =
        disTwoBody (disTerm th ct R .F2 Q μ z hQ hz0) (.quark f) a b e L c z ε / (z : ℂ) :=
  disOneLoop_two_all .F2 ct f hR hD hlegs hext hon hcut hshape μ hQ ε

set_option maxHeartbeats 3200000 in
/-- **[P4.h13.v3.all] The two-particle profile of [G.37.E33]**, `F₁` and `F₂`, for a graph `realG` with cut quark `e`, cut gluon
`e'`, routing table `tab` and numerator coefficients `X`, `Y` in the powers `1/y, 1, y`. -/
theorem disOneLoop_plus_all (i : StructFn) (th : QCDTheory) (ct : CounterTerms th.nf) (f : Fin th.nf)
    {p : Fin 12 → Fin 12} {hp : ∀ h, p (p h) = h} {sx sy : Bool} {e e' : Fin 12} {tab : Fin 12 → ℤ × ℤ}
    (hroute : ∀ R : MomentumRouting (realG f p hp sx sy), RealRoute f R e tab)
    (hins : ∀ (R : MomentumRouting (realG f p hp sx sy)) (t : Term (realG f p hp sx sy)), t.route = R →
      externalInsertion R = false ∧ onShellInsertion t = false)
    (hcut : cutReps (Γ := realG f p hp sx sy) = [e, e'])
    (hs0 : (realG f p hp sx sy).side ((realG f p hp sx sy).g.vtx (p 0)) = true)
    (hs1 : (realG f p hp sx sy).side ((realG f p hp sx sy).g.vtx (p 1)) = false)
    (hD : (realG f p hp sx sy).IsDIS) (hlegs : partonicTreeLegs (realG f p hp sx sy) (.quark f))
    {Q μ z : ℝ} (hQ : 0 < Q) (hz0 : 0 < z) (hz1 : z < 1) {ε : ℂ} (h0 : ε ≠ 0) (h1 : ‖ε‖ < 1)
    (X0 X1 X2 Y0 Y1 Y2 : ℂ)
    (hnum : ∀ (R : MomentumRouting (realG f p hp sx sy)) (kin : Kin th.nf), kin.pdf = none →
      kin.q = photonMom 1 0 z Q → ∀ (H : HardSplit (realG f p hp sx sy)), H.dir = 0 → ∀ (y : ℝ), 0 < y → y < 1 →
      lineMomentum R kin.q (0 : Fin 12) H.loops = momentum 1 →
      RealKin z y Q (lcAdd (lineMomentum R kin.q e H.loops) (lcZsmul (-1) kin.q))
        (lineMomentum R kin.q e H.loops) (lcAdd (momentum 1) (lcZsmul 1 kin.q)) →
      quarkDISNumerator (Term.base kin R) H 0 (4 - 2 * ε) = realPre (kin.charge f) *
        ((photonSplit (4 - 2 * ε) (momentum 1) kin.q kin.Q kin.i).1 * (X0 / y + X1 + X2 * y) +
          (photonSplit (4 - 2 * ε) (momentum 1) kin.q kin.Q kin.i).2 * (Y0 / y + Y1 + Y2 * y))) :
    (disOneLoop th radialDimReg ct (.quark f) (realG f p hp sx sy) i Q μ ε).plus z =
      realNorm (th.charge f) μ ε * yInt (Q ^ 2) z ε
        (photonA i z ε * X0 + photonB i Q z ε * Y0)
        (photonA i z ε * X1 + photonB i Q z ε * Y1)
        (photonA i z ε * X2 + photonB i Q z ε * Y2) / (i.weight z : ℂ) := by
  classical
  obtain ⟨R, hR⟩ := exists_routing_of_canonical (realG f p hp sx sy)
    (Canon.hasCutWilson_eq_false_of_isDIS hD.1)
    (canonicalRouting_isSome _ hD.1.wf (Nat.zero_lt_succ 4) (by simp [qSource, Fin.sum_univ_succ]))
  have hr := hroute R
  obtain ⟨j, c, hshape, hac, hbc⟩ := hr.exists_hardShape
  have hi := fun t ht => hins R t ht
  have hz : 0 < z ∧ z < 1 := ⟨hz0, hz1⟩
  set t : Term (realG f p hp sx sy) := disTerm th ct R i Q μ z hQ hz0 with ht
  have hq : t.kin.q = photonMom 1 0 z Q := disTerm_q th ct R i Q μ z hQ hz0
  obtain ⟨L, hL, hL0, hLp⟩ := hr.externalPoint hs0 hs1 (photonMom 1 0 z Q) (by rw [photonMom_eq])
  have hval : (disOneLoop th radialDimReg ct (.quark f) (realG f p hp sx sy) i Q μ ε).plus z =
      disTwoBody t (.quark f) (0 : Fin 12) (1 : Fin 12) e L c z ε / (i.weight z : ℂ) :=
    (disOneLoop_two_all i ct f hR hD hlegs (hi (disTerm th ct R i Q μ z hQ hz0) rfl).1
      (fun t ht => (hi t ht).2) hcut hshape μ hQ ε).2 z hz0 hz1 _ _ L hL
  rw [hval]
  congr 1
  have hctc : ctCoeff t ε = 1 := by
    simp [ctCoeff, Fin.prod_univ_succ, VertexKind.ctOrder]
  have hcto : ctOrderSum (Γ := realG f p hp sx sy) = 0 := by
    simp [ctOrderSum, Fin.sum_univ_succ, VertexKind.ctOrder]
  have hgp : (realG f p hp sx sy).g.gPower = 2 := by
    simp [FGraph.gPower, Fin.sum_univ_succ, VertexKind.gPower]
  have hmom : ∀ (h : Fin 12) (M : FullLoop (realG f p hp sx sy)),
      t.propMom h M = lineMomentum R (photonMom 1 0 z Q) h M := by
    intro h M
    rw [← hq]
    exact propMom_base t.kin R h M
  have hsl : (∑ j, t.route.loopCoeff e j * c j : ℤ) =
      R.loopCoeff e i0 * c i0 + R.loopCoeff e i1 * c i1 :=
    (two_loops f).2.2.1 fun k => R.loopCoeff e k * c k
  obtain ⟨s, hs, hs'⟩ : ∃ s : ℤ, (∑ j, t.route.loopCoeff e j * c j : ℤ) = s ∧ (s = 1 ∨ s = -1) :=
    ⟨_, hsl, hbc⟩
  have hsR : (s : ℝ) ≠ 0 := by rcases hs' with rfl | rfl <;> norm_num
  have hs2 : (s : ℝ) ^ 2 = 1 := by rcases hs' with rfl | rfl <;> norm_num
  have hKp : (lcAdd (momentum 1) t.kin.q).plus = 1 - z := by
    rw [hq, photonMom_eq]; simp [lcAdd, momentum]; ring
  have h1z : 0 < 1 - z := by linarith
  have hpp : ((lineMomentum R (photonMom 1 0 z Q) e L)).perp = 0 := by
    simp [lineMomentum, lcAdd, zlin, lcZsmul, hLp, photonMom_eq]
  unfold disTwoBody
  simp only [hctc, hcto, hgp, hs, hKp, hmom, twoParticleCut]
  rw [ite_eq_left ⟨show 0 < t.kin.Q from hQ, hz0, hz1⟩]
  have hY : DR.endpointRegAny (fun y => DR.sphereIntegral (FR.transverseDim ε)
      (t.kin.Q ^ 2 * (1 - z) / z * (y * (1 - y))) (fun ρ =>
        quarkDISNumerator t (hardPoint L c ((y * (1 - z) - (lineMomentum R (photonMom 1 0 z Q) e L).plus) / (s : ℝ))
          ((ρ ^ 2 / (2 * (y * (1 - z))) - (lineMomentum R (photonMom 1 0 z Q) e L).minus) / (s : ℝ)) ρ) 0
          (4 - 2 * ε))) 1 =
      yInt (Q ^ 2) z ε
        (realPre (th.charge f) * (photonA i z ε * X0 + photonB i Q z ε * Y0))
        (realPre (th.charge f) * (photonA i z ε * X1 + photonB i Q z ε * Y1))
        (realPre (th.charge f) * (photonA i z ε * X2 + photonB i Q z ε * Y2)) := by
    refine endpointRegAny_yInt (pow_pos hQ 2) hz0 hz1 h0 h1 _ _ _ ?_
    intro y hy
    have hy1 : 0 < 1 - y := by linarith [hy.2]
    have ha : 0 ≤ Q ^ 2 * (1 - z) / z * (y * (1 - y)) := by
      have := hy.1; positivity
    set ρ := Real.sqrt (Q ^ 2 * (1 - z) / z * (y * (1 - y))) with hρ
    have hρ2 : ρ ^ 2 = Q ^ 2 * (1 - z) / z * (y * (1 - y)) := Real.sq_sqrt ha
    set H := hardPoint L c ((y * (1 - z) - (lineMomentum R (photonMom 1 0 z Q) e L).plus) / (s : ℝ))
      ((ρ ^ 2 / (2 * (y * (1 - z))) - (lineMomentum R (photonMom 1 0 z Q) e L).minus) / (s : ℝ)) ρ with hH
    have hke : lineMomentum R (photonMom 1 0 z Q) e H.loops = ⟨y * (1 - z), ρ ^ 2 / (2 * (y * (1 - z))),
        (s : ℝ) • EuclideanSpace.single 0 ρ⟩ := by
      rw [hH, lineMomentum_hardPoint, show (∑ j, R.loopCoeff e j * c j) = s from hs]
      simp only [lcAdd, lcZsmul, hpp, zero_add, LC.mk.injEq, and_true]
      constructor <;> field_simp <;> ring
    have hk0 : lineMomentum R (photonMom 1 0 z Q) (0 : Fin 12) H.loops = momentum 1 := by
      have h00 : (∑ j, R.loopCoeff (0 : Fin 12) j * c j) = 0 :=
        ((two_loops f).2.2.1 fun k => R.loopCoeff (0 : Fin 12) k * c k).trans hac
      rw [hH, lineMomentum_hardPoint, hL0, h00]
      simp [lcAdd, lcZsmul, momentum]
    have hkin := realKin_of_point (Q := Q) hz0 hz1 hy.1 (lineMomentum R (photonMom 1 0 z Q) e H.loops)
      (by rw [hke]) (by rw [hke]; simp only [hρ2]) (by
        rw [hke]
        simp only [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, hs2, one_mul]
        rw [show ‖(EuclideanSpace.single 0 ρ : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = ρ ^ 2 by
          simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]]
        exact hρ2)
    have hN := hnum R t.kin rfl hq H rfl y hy.1 hy.2 (by rw [hq]; exact hk0) (by rw [hq]; exact hkin)
    have hN' : quarkDISNumerator t H 0 (4 - 2 * ε) = _ := hN
    have hF := photonSplit_all i hz0 hQ h1
    have hF' : photonSplit (4 - 2 * ε) (momentum 1) t.kin.q t.kin.Q t.kin.i =
        (photonA i z ε, photonB i Q z ε) := by
      rw [hq]; exact hF
    rw [hF'] at hN'
    change DR.sphereArea (FR.transverseDim ε) * ((Q ^ 2 * (1 - z) / z * (y * (1 - y)) : ℝ) : ℂ) ^
      ((FR.transverseDim ε - 2) / 2) / 2 * quarkDISNumerator t H 0 (4 - 2 * ε) = _
    rw [hN']
    simp only [DR.sphereIntegral, PartonicR.shat]
    change _ * (realPre (th.charge f) * _) = _
    ring
  have hE : ∀ G : ℂ → ℝ → ℂ, DR.endpointDR G 1 ε = DR.endpointRegAny (G ε) 1 := fun _ => rfl
  rw [hE]
  refine (congrArg (fun x : ℂ => 1 * FR.couplingFactor t.kin.μ ε (2 - 2 * 0) * hardMeasure ε *
    (2 * (Real.pi : ℂ) ^ 2 * x)) hY).trans ?_
  simp only [realNorm, yInt]
  change 1 * FR.couplingFactor μ ε 2 * _ * _ = _
  ring

/-- **[P4.h13.v3] The two-particle profile of [G.37.E33]** for a graph `realG` with cut quark `e`, cut gluon
`e'`, routing table `tab` and numerator coefficients `X`, `Y` in the powers `1/y, 1, y`. -/
theorem disOneLoop_plus (th : QCDTheory) (ct : CounterTerms th.nf) (f : Fin th.nf)
    {p : Fin 12 → Fin 12} {hp : ∀ h, p (p h) = h} {sx sy : Bool} {e e' : Fin 12} {tab : Fin 12 → ℤ × ℤ}
    (hroute : ∀ R : MomentumRouting (realG f p hp sx sy), RealRoute f R e tab)
    (hins : ∀ (R : MomentumRouting (realG f p hp sx sy)) (t : Term (realG f p hp sx sy)), t.route = R →
      externalInsertion R = false ∧ onShellInsertion t = false)
    (hcut : cutReps (Γ := realG f p hp sx sy) = [e, e'])
    (hs0 : (realG f p hp sx sy).side ((realG f p hp sx sy).g.vtx (p 0)) = true)
    (hs1 : (realG f p hp sx sy).side ((realG f p hp sx sy).g.vtx (p 1)) = false)
    (hD : (realG f p hp sx sy).IsDIS) (hlegs : partonicTreeLegs (realG f p hp sx sy) (.quark f))
    {Q μ z : ℝ} (hQ : 0 < Q) (hz0 : 0 < z) (hz1 : z < 1) {ε : ℂ} (h0 : ε ≠ 0) (h1 : ‖ε‖ < 1)
    (X0 X1 X2 Y0 Y1 Y2 : ℂ)
    (hnum : ∀ (R : MomentumRouting (realG f p hp sx sy)) (kin : Kin th.nf), kin.pdf = none →
      kin.q = photonMom 1 0 z Q → ∀ (H : HardSplit (realG f p hp sx sy)), H.dir = 0 → ∀ (y : ℝ), 0 < y → y < 1 →
      lineMomentum R kin.q (0 : Fin 12) H.loops = momentum 1 →
      RealKin z y Q (lcAdd (lineMomentum R kin.q e H.loops) (lcZsmul (-1) kin.q))
        (lineMomentum R kin.q e H.loops) (lcAdd (momentum 1) (lcZsmul 1 kin.q)) →
      quarkDISNumerator (Term.base kin R) H 0 (4 - 2 * ε) = realPre (kin.charge f) *
        ((photonSplit (4 - 2 * ε) (momentum 1) kin.q kin.Q kin.i).1 * (X0 / y + X1 + X2 * y) +
          (photonSplit (4 - 2 * ε) (momentum 1) kin.q kin.Q kin.i).2 * (Y0 / y + Y1 + Y2 * y))) :
    (disOneLoop th radialDimReg ct (.quark f) (realG f p hp sx sy) .F2 Q μ ε).plus z =
      realNorm (th.charge f) μ ε * yInt (Q ^ 2) z ε
        (2 * z / (2 - 2 * ε) * X0 + 8 * (3 - 2 * ε) * z ^ 3 / (Q ^ 2 * (2 - 2 * ε)) * Y0)
        (2 * z / (2 - 2 * ε) * X1 + 8 * (3 - 2 * ε) * z ^ 3 / (Q ^ 2 * (2 - 2 * ε)) * Y1)
        (2 * z / (2 - 2 * ε) * X2 + 8 * (3 - 2 * ε) * z ^ 3 / (Q ^ 2 * (2 - 2 * ε)) * Y2) / z :=
  disOneLoop_plus_all .F2 th ct f hroute hins hcut hs0 hs1 hD hlegs hQ hz0 hz1 h0 h1 X0 X1 X2 Y0 Y1 Y2 hnum

/-! ### The four graphs -/

/-- **[P4.h13.v4]** A graph with target legs `a`, `b` of a quark target. -/
theorem legs_of {f : Fin nf} {a b : Fin Γ.g.nH}
    (hT : (List.finRange Γ.g.nH).filter (fun h => Γ.g.kind (Γ.g.vtx h) == .target) = [a, b])
    (ha : Γ.side (Γ.g.vtx (Γ.g.pair a)) = true) (hb : Γ.side (Γ.g.vtx (Γ.g.pair b)) = false)
    (fa : Γ.g.field a = .quark f) (fb : Γ.g.field b = .antiquark f) :
    partonicTreeLegs Γ (.quark f) := by
  unfold partonicTreeLegs
  simp only [hT, List.map_cons, List.map_nil, ha, hb, fa, fb]
  rfl

/-- **[P4.h13.v4]** The legs of `realG` are those of a quark target. -/
theorem legs_real (f : Fin nf) {p : Fin 12 → Fin 12} {hp : ∀ h, p (p h) = h} {sx sy : Bool}
    (hs0 : (realG f p hp sx sy).side ((realG f p hp sx sy).g.vtx (p 0)) = true)
    (hs1 : (realG f p hp sx sy).side ((realG f p hp sx sy).g.vtx (p 1)) = false) :
    partonicTreeLegs (realG f p hp sx sy) (.quark f) := by
  have hT : (List.finRange (realG f p hp sx sy).g.nH).filter (fun h =>
      (realG f p hp sx sy).g.kind ((realG f p hp sx sy).g.vtx h) == .target) =
      [(0 : Fin 12), (1 : Fin 12)] := by
    simp (config := {decide := true}) [List.finRange_succ]
  exact legs_of hT hs0 hs1 rfl rfl

/-- **[P4.h13.v5]** The four representatives are DIS graphs. -/
theorem isDIS_real (f : Fin nf) : (ladderG f).IsDIS ∧ (outerLeftG f).IsDIS ∧ (outerRightG f).IsDIS ∧
    (struckG f).IsDIS := by
  have key : ∀ S : OrderTwoShape, (S.graph f f false).IsDIS := fun S =>
    ((Set.Finite.mem_toFinset _).1 (S.graph_mem_disGraphs f f false)).1
  obtain ⟨e1, e2, e3, e4⟩ := graph_eq f f
  exact ⟨e1 ▸ key _, e2 ▸ key _, e3 ▸ key _, e4 ▸ key _⟩

set_option maxHeartbeats 1600000 in
/-- **[P4.h13.r10]** No insertion on `ladderG`. -/
theorem insertions_ladder (f : Fin nf) (R : MomentumRouting (ladderG f)) (t : Term (ladderG f)) (ht : t.route = R) :
    externalInsertion R = false ∧ onShellInsertion t = false := by
  obtain ⟨pr, v0, v1, v2, v3, v4⟩ := flow_q f R
  have p0 := pr 0
  have p1 := pr 1
  have p2 := pr 2
  have p3 := pr 3
  have p4 := pr 4
  have p8 := pr 8
  simp at p0 p1 p2 p3 p4 p8 v0 v1 v2 v3 v4
  refine (route_ladder R).insertions t ht ?_ ?_
  · intro h; fin_cases h <;> simp [Canon.isCut] <;> omega
  · intro h; fin_cases h <;> simp [Canon.isCut] <;> omega

set_option maxHeartbeats 1600000 in
/-- **[P4.h13.r10]** No insertion on `outerLeftG`. -/
theorem insertions_outerLeft (f : Fin nf) (R : MomentumRouting (outerLeftG f)) (t : Term (outerLeftG f)) (ht : t.route = R) :
    externalInsertion R = false ∧ onShellInsertion t = false := by
  obtain ⟨pr, v0, v1, v2, v3, v4⟩ := flow_q f R
  have p0 := pr 0
  have p1 := pr 1
  have p2 := pr 2
  have p3 := pr 3
  have p5 := pr 5
  have p8 := pr 8
  simp at p0 p1 p2 p3 p5 p8 v0 v1 v2 v3 v4
  refine (route_outerLeft R).insertions t ht ?_ ?_
  · intro h; fin_cases h <;> simp [Canon.isCut] <;> omega
  · intro h; fin_cases h <;> simp [Canon.isCut] <;> omega

set_option maxHeartbeats 1600000 in
/-- **[P4.h13.r10]** No insertion on `outerRightG`. -/
theorem insertions_outerRight (f : Fin nf) (R : MomentumRouting (outerRightG f)) (t : Term (outerRightG f)) (ht : t.route = R) :
    externalInsertion R = false ∧ onShellInsertion t = false := by
  obtain ⟨pr, v0, v1, v2, v3, v4⟩ := flow_q f R
  have p0 := pr 0
  have p1 := pr 1
  have p2 := pr 2
  have p4 := pr 4
  have p5 := pr 5
  have p8 := pr 8
  simp at p0 p1 p2 p4 p5 p8 v0 v1 v2 v3 v4
  refine (route_outerRight R).insertions t ht ?_ ?_
  · intro h; fin_cases h <;> simp [Canon.isCut] <;> omega
  · intro h; fin_cases h <;> simp [Canon.isCut] <;> omega

set_option maxHeartbeats 1600000 in
/-- **[P4.h13.r10]** No insertion on `struckG`. -/
theorem insertions_struck (f : Fin nf) (R : MomentumRouting (struckG f)) (t : Term (struckG f)) (ht : t.route = R) :
    externalInsertion R = false ∧ onShellInsertion t = false := by
  obtain ⟨pr, v0, v1, v2, v3, v4⟩ := flow_q f R
  have p0 := pr 0
  have p1 := pr 1
  have p2 := pr 2
  have p5 := pr 5
  have p6 := pr 6
  have p8 := pr 8
  simp at p0 p1 p2 p5 p6 p8 v0 v1 v2 v3 v4
  refine (route_struck R).insertions t ht ?_ ?_
  · intro h; fin_cases h <;> simp [Canon.isCut] <;> omega
  · intro h; fin_cases h <;> simp [Canon.isCut] <;> omega

section Four

variable (th : QCDTheory) (ct : CounterTerms th.nf) (f : Fin th.nf) {Q μ z : ℝ} (hQ : 0 < Q) (hz0 : 0 < z)
  (hz1 : z < 1) {ε : ℂ} (h0 : ε ≠ 0) (h1 : ‖ε‖ < 1)

include hQ hz0 hz1 h0 h1

set_option maxHeartbeats 1600000 in
/-- **[P4.h13.v6.all] The rung.** `F₁` and `F₂`. -/
theorem disOneLoop_ladder_all (i : StructFn) :
    (disOneLoop th radialDimReg ct (.quark f) (ladderG f) i Q μ ε).plus z =
      realNorm (th.charge f) μ ε * yInt (Q ^ 2) z ε
        (photonA i z ε * (8 * (ε - 1) ^ 2 * (1 - z)) +
          photonB i Q z ε * 0)
        (photonA i z ε * 0 +
          photonB i Q z ε * (4 * (1 - ε) * Q ^ 2 / z))
        (photonA i z ε * 0 +
          photonB i Q z ε * (-(4 * (1 - ε) * Q ^ 2 / z))) / (i.weight z : ℂ) := by
  refine disOneLoop_plus_all i th ct f (fun R => route_ladder R) ?_ (e' := 8) ?_ rfl rfl (isDIS_real f).1
    (legs_real f rfl rfl) hQ hz0 hz1 h0 h1 _ _ _ _ _ _ ?_
  · exact insertions_ladder f
  · simp (config := {decide := true}) [cutReps, Canon.isCut, List.finRange_succ]
  · intro R kin hpdf hq H hH y hy0 hy1 hk0 hk
    have hr := route_ladder R
    obtain ⟨pr, v0, v1, v2, v3, v4⟩ := flow_q f R
    have p2 := pr 2
    have p3 := pr 3
    simp at p2 p3 v0 v1 v2 v3 v4
    have m6 := lineMomentum_shift R kin.q H.loops (h := (6 : Fin 12)) (e := (2 : Fin 12)) (-1)
      (funext fun j => by have := hr.eq (6 : Fin 12) j; simpa using this) (by omega)
    have m4 := lineMomentum_shift R kin.q H.loops (h := (4 : Fin 12)) (e := (2 : Fin 12)) (-1)
      (funext fun j => by have := hr.eq (4 : Fin 12) j; simpa using this) (by omega)
    have hpm : ∀ h : Fin 12, (Term.base kin R).propMom h H.loops = lineMomentum R kin.q h H.loops :=
      fun h => propMom_base kin R h H.loops
    rw [numerator_ladder f kin hpdf R H hH ε hz0 hz1 hy0 hQ hk ((hpm 6).trans m6) (hpm 2)
      ((hpm 4).trans m4)]
    ring

/-- **[P4.h13.v6] The rung.** -/
theorem disOneLoop_ladder :
    (disOneLoop th radialDimReg ct (.quark f) (ladderG f) .F2 Q μ ε).plus z =
      realNorm (th.charge f) μ ε * yInt (Q ^ 2) z ε
        (2 * z / (2 - 2 * ε) * (8 * (ε - 1) ^ 2 * (1 - z)) +
          8 * (3 - 2 * ε) * z ^ 3 / (Q ^ 2 * (2 - 2 * ε)) * 0)
        (2 * z / (2 - 2 * ε) * 0 +
          8 * (3 - 2 * ε) * z ^ 3 / (Q ^ 2 * (2 - 2 * ε)) * (4 * (1 - ε) * Q ^ 2 / z))
        (2 * z / (2 - 2 * ε) * 0 +
          8 * (3 - 2 * ε) * z ^ 3 / (Q ^ 2 * (2 - 2 * ε)) * (-(4 * (1 - ε) * Q ^ 2 / z))) / z :=
  disOneLoop_ladder_all th ct f hQ hz0 hz1 h0 h1 .F2

set_option maxHeartbeats 1600000 in
/-- **[P4.h13.v7.all] The interference, gluon from the left target leg.** `F₁` and `F₂`. -/
theorem disOneLoop_outerLeft_all (i : StructFn) :
    (disOneLoop th radialDimReg ct (.quark f) (outerLeftG f) i Q μ ε).plus z =
      realNorm (th.charge f) μ ε * yInt (Q ^ 2) z ε
        (photonA i z ε * (8 * (ε - 1) * z / (z - 1)) +
          photonB i Q z ε * 0)
        (photonA i z ε * (-8 * (ε - 1) * (ε * z - ε + z) / (z - 1)) +
          photonB i Q z ε * 0)
        (photonA i z ε * 0 + photonB i Q z ε * 0) / (i.weight z : ℂ) := by
  have hz1C' : (z - 1 : ℂ) ≠ 0 := by
    rw [show (z - 1 : ℂ) = ((z - 1 : ℝ) : ℂ) by push_cast; rfl]
    exact_mod_cast (sub_neg.2 hz1).ne
  refine disOneLoop_plus_all i th ct f (fun R => route_outerLeft R) ?_ (e' := 8) ?_ rfl rfl
    (isDIS_real f).2.1 (legs_real f rfl rfl) hQ hz0 hz1 h0 h1 _ _ _ _ _ _ ?_
  · exact insertions_outerLeft f
  · simp (config := {decide := true}) [cutReps, Canon.isCut, List.finRange_succ]
  · intro R kin hpdf hq H hH y hy0 hy1 hk0 hk
    have hr := route_outerLeft R
    obtain ⟨pr, v0, v1, v2, v3, v4⟩ := flow_q f R
    have p1 := pr 1
    have p3 := pr 3
    have p5 := pr 5
    simp at p1 p3 p5 v0 v1 v2 v3 v4
    have m6 := lineMomentum_shift R kin.q H.loops (h := (6 : Fin 12)) (e := (2 : Fin 12)) (-1)
      (funext fun j => by have := hr.eq (6 : Fin 12) j; simpa using this) (by omega)
    have m9 := lineMomentum_shift R kin.q H.loops (h := (9 : Fin 12)) (e := (0 : Fin 12)) 1
      (funext fun j => by have := hr.eq (9 : Fin 12) j; simpa using this) (by omega)
    rw [hk0] at m9
    have hpm : ∀ h : Fin 12, (Term.base kin R).propMom h H.loops = lineMomentum R kin.q h H.loops :=
      fun h => propMom_base kin R h H.loops
    rw [numerator_outerLeft f kin hpdf R H hH ε hz0 hz1 hy0 hQ hk ((hpm 6).trans m6) (hpm 2)
      ((hpm 9).trans m9)]
    have hyC : (y : ℂ) ≠ 0 := by exact_mod_cast hy0.ne'
    congr 2
    · congr 1
      field_simp
      ring
    · ring

/-- **[P4.h13.v7] The interference, gluon from the left target leg.** -/
theorem disOneLoop_outerLeft :
    (disOneLoop th radialDimReg ct (.quark f) (outerLeftG f) .F2 Q μ ε).plus z =
      realNorm (th.charge f) μ ε * yInt (Q ^ 2) z ε
        (2 * z / (2 - 2 * ε) * (8 * (ε - 1) * z / (z - 1)) +
          8 * (3 - 2 * ε) * z ^ 3 / (Q ^ 2 * (2 - 2 * ε)) * 0)
        (2 * z / (2 - 2 * ε) * (-8 * (ε - 1) * (ε * z - ε + z) / (z - 1)) +
          8 * (3 - 2 * ε) * z ^ 3 / (Q ^ 2 * (2 - 2 * ε)) * 0)
        (2 * z / (2 - 2 * ε) * 0 + 8 * (3 - 2 * ε) * z ^ 3 / (Q ^ 2 * (2 - 2 * ε)) * 0) / z :=
  disOneLoop_outerLeft_all th ct f hQ hz0 hz1 h0 h1 .F2

set_option maxHeartbeats 1600000 in
/-- **[P4.h13.v8.all] The interference, gluon from the right target leg.** `F₁` and `F₂`. -/
theorem disOneLoop_outerRight_all (i : StructFn) :
    (disOneLoop th radialDimReg ct (.quark f) (outerRightG f) i Q μ ε).plus z =
      realNorm (th.charge f) μ ε * yInt (Q ^ 2) z ε
        (photonA i z ε * (8 * (ε - 1) * z / (z - 1)) +
          photonB i Q z ε * 0)
        (photonA i z ε * (-8 * (ε - 1) * (ε * z - ε + z) / (z - 1)) +
          photonB i Q z ε * 0)
        (photonA i z ε * 0 + photonB i Q z ε * 0) / (i.weight z : ℂ) := by
  have hz1C' : (z - 1 : ℂ) ≠ 0 := by
    rw [show (z - 1 : ℂ) = ((z - 1 : ℝ) : ℂ) by push_cast; rfl]
    exact_mod_cast (sub_neg.2 hz1).ne
  refine disOneLoop_plus_all i th ct f (fun R => route_outerRight R) ?_ (e' := 11) ?_ rfl rfl
    (isDIS_real f).2.2.1 (legs_real f rfl rfl) hQ hz0 hz1 h0 h1 _ _ _ _ _ _ ?_
  · exact insertions_outerRight f
  · simp (config := {decide := true}) [cutReps, Canon.isCut, List.finRange_succ]
  · intro R kin hpdf hq H hH y hy0 hy1 hk0 hk
    have hr := route_outerRight R
    obtain ⟨pr, v0, v1, v2, v3, v4⟩ := flow_q f R
    have p0 := pr 0
    have p5 := pr 5
    simp at p0 p5 v0 v1 v2 v3 v4
    have m2 := lineMomentum_shift R kin.q H.loops (h := (2 : Fin 12)) (e := (0 : Fin 12)) 1
      (funext fun j => by have := hr.eq (2 : Fin 12) j; simpa using this) (by omega)
    have m4 := lineMomentum_shift R kin.q H.loops (h := (4 : Fin 12)) (e := (9 : Fin 12)) (-1)
      (funext fun j => by have := hr.eq (4 : Fin 12) j; simpa using this) (by omega)
    rw [hk0] at m2
    have hpm : ∀ h : Fin 12, (Term.base kin R).propMom h H.loops = lineMomentum R kin.q h H.loops :=
      fun h => propMom_base kin R h H.loops
    rw [numerator_outerRight f kin hpdf R H hH ε hz0 hz1 hy0 hQ hk ((hpm 2).trans m2) (hpm 9)
      ((hpm 4).trans m4)]
    have hyC : (y : ℂ) ≠ 0 := by exact_mod_cast hy0.ne'
    congr 2
    · congr 1
      field_simp
      ring
    · ring

/-- **[P4.h13.v8] The interference, gluon from the right target leg.** -/
theorem disOneLoop_outerRight :
    (disOneLoop th radialDimReg ct (.quark f) (outerRightG f) .F2 Q μ ε).plus z =
      realNorm (th.charge f) μ ε * yInt (Q ^ 2) z ε
        (2 * z / (2 - 2 * ε) * (8 * (ε - 1) * z / (z - 1)) +
          8 * (3 - 2 * ε) * z ^ 3 / (Q ^ 2 * (2 - 2 * ε)) * 0)
        (2 * z / (2 - 2 * ε) * (-8 * (ε - 1) * (ε * z - ε + z) / (z - 1)) +
          8 * (3 - 2 * ε) * z ^ 3 / (Q ^ 2 * (2 - 2 * ε)) * 0)
        (2 * z / (2 - 2 * ε) * 0 + 8 * (3 - 2 * ε) * z ^ 3 / (Q ^ 2 * (2 - 2 * ε)) * 0) / z :=
  disOneLoop_outerRight_all th ct f hQ hz0 hz1 h0 h1 .F2

set_option maxHeartbeats 1600000 in
/-- **[P4.h13.v9.all] The struck line.** `F₁` and `F₂`. -/
theorem disOneLoop_struck_all (i : StructFn) :
    (disOneLoop th radialDimReg ct (.quark f) (struckG f) i Q μ ε).plus z =
      realNorm (th.charge f) μ ε * yInt (Q ^ 2) z ε
        (photonA i z ε * 0 + photonB i Q z ε * 0)
        (photonA i z ε * 0 + photonB i Q z ε * 0)
        (photonA i z ε * (-8 * (ε - 1) ^ 2 / (z - 1)) +
          photonB i Q z ε * 0) / (i.weight z : ℂ) := by
  refine disOneLoop_plus_all i th ct f (fun R => route_struck R) ?_ (e' := 8) ?_ rfl rfl
    (isDIS_real f).2.2.2 (legs_real f rfl rfl) hQ hz0 hz1 h0 h1 _ _ _ _ _ _ ?_
  · exact insertions_struck f
  · simp (config := {decide := true}) [cutReps, Canon.isCut, List.finRange_succ]
  · intro R kin hpdf hq H hH y hy0 hy1 hk0 hk
    have hr := route_struck R
    obtain ⟨pr, v0, v1, v2, v3, v4⟩ := flow_q f R
    have p0 := pr 0
    have p1 := pr 1
    have p5 := pr 5
    simp at p0 p1 p5 v0 v1 v2 v3 v4
    have m2 := lineMomentum_shift R kin.q H.loops (h := (2 : Fin 12)) (e := (0 : Fin 12)) 1
      (funext fun j => by have := hr.eq (2 : Fin 12) j; simpa using this) (by omega)
    have m9 := lineMomentum_shift R kin.q H.loops (h := (9 : Fin 12)) (e := (0 : Fin 12)) 1
      (funext fun j => by have := hr.eq (9 : Fin 12) j; simpa using this) (by omega)
    rw [hk0] at m2 m9
    have hpm : ∀ h : Fin 12, (Term.base kin R).propMom h H.loops = lineMomentum R kin.q h H.loops :=
      fun h => propMom_base kin R h H.loops
    rw [numerator_struck f kin hpdf R H hH ε hz0 hz1 hy0 hQ hk ((hpm 2).trans m2) (hpm 6)
      ((hpm 9).trans m9)]
    ring

/-- **[P4.h13.v9] The struck line.** -/
theorem disOneLoop_struck :
    (disOneLoop th radialDimReg ct (.quark f) (struckG f) .F2 Q μ ε).plus z =
      realNorm (th.charge f) μ ε * yInt (Q ^ 2) z ε
        (2 * z / (2 - 2 * ε) * 0 + 8 * (3 - 2 * ε) * z ^ 3 / (Q ^ 2 * (2 - 2 * ε)) * 0)
        (2 * z / (2 - 2 * ε) * 0 + 8 * (3 - 2 * ε) * z ^ 3 / (Q ^ 2 * (2 - 2 * ε)) * 0)
        (2 * z / (2 - 2 * ε) * (-8 * (ε - 1) ^ 2 / (z - 1)) +
          8 * (3 - 2 * ε) * z ^ 3 / (Q ^ 2 * (2 - 2 * ε)) * 0) / z :=
  disOneLoop_struck_all th ct f hQ hz0 hz1 h0 h1 .F2

/-- **[P4.h13.v10] The real part of the partonic side equals the kernel.** The four real-emission
representatives, each with its labelling factor `1/(5! 12!)`, sum to `e_f²/(5! 12!)` times `realC2`
[G.37.R11], the plus part of [G.37.R14] `realC2Coeff`. -/
theorem sum_disOneLoop_plus :
    (disOneLoop th radialDimReg ct (.quark f) (ladderG f) .F2 Q μ ε).plus z +
      (disOneLoop th radialDimReg ct (.quark f) (outerLeftG f) .F2 Q μ ε).plus z +
      (disOneLoop th radialDimReg ct (.quark f) (outerRightG f) .F2 Q μ ε).plus z +
      (disOneLoop th radialDimReg ct (.quark f) (struckG f) .F2 Q μ ε).plus z =
    1 / ((Nat.factorial 5 : ℂ) * (Nat.factorial 12 : ℂ)) * ((th.charge f : ℂ) ^ 2 *
      PartonicR.realC2 μ (Q ^ 2) ε z) := by
  rw [disOneLoop_ladder th ct f hQ hz0 hz1 h0 h1, disOneLoop_outerLeft th ct f hQ hz0 hz1 h0 h1,
    disOneLoop_outerRight th ct f hQ hz0 hz1 h0 h1, disOneLoop_struck th ct f hQ hz0 hz1 h0 h1]
  have hre := SE.re_lt_one_of_norm_lt_one h1
  have hne : (1 - ε : ℂ) ≠ 0 := by
    intro h
    have h' := congrArg Complex.re h
    simp at h'; linarith
  have h22 : (2 - 2 * ε : ℂ) ≠ 0 := by
    rw [show (2 - 2 * ε : ℂ) = 2 * (1 - ε) by ring]; exact mul_ne_zero two_ne_zero hne
  have hzC : (z : ℂ) ≠ 0 := by exact_mod_cast hz0.ne'
  have hQC : (Q : ℂ) ≠ 0 := by exact_mod_cast hQ.ne'
  have hz1C : (1 - z : ℂ) ≠ 0 := by
    rw [show (1 - z : ℂ) = ((1 - z : ℝ) : ℂ) by push_cast; rfl]
    exact_mod_cast (sub_pos.2 hz1).ne'
  have hz1C' : (z - 1 : ℂ) ≠ 0 := by
    rw [← neg_sub]; exact neg_ne_zero.2 hz1C
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hpow : ((2 * Real.pi : ℂ) ^ (4 - 2 * ε)) ≠ 0 :=
    cpow_ne_zero_iff.mpr (Or.inl (mul_ne_zero two_ne_zero hpi))
  -- the Gamma functions
  have g2 : Gamma (2 - ε) = (1 - ε) * Gamma (1 - ε) := by
    rw [show (2 - ε : ℂ) = (1 - ε) + 1 by ring, Gamma_add_one _ hne]
  have g3 : Gamma (3 - 2 * ε) = (2 - 2 * ε) * Gamma (2 - 2 * ε) := by
    rw [show (3 - 2 * ε : ℂ) = (2 - 2 * ε) + 1 by ring, Gamma_add_one _ h22]
  -- normalization
  have hN : realNorm (th.charge f) μ ε * ((Real.pi : ℂ) ^ (1 - ε) / Gamma (1 - ε)) =
      1 / ((Nat.factorial 5 : ℂ) * (Nat.factorial 12 : ℂ)) * (th.charge f : ℂ) ^ 2 *
        (4 / 3 * (msbarFactor ε * (μ : ℂ) ^ (2 * ε) / 4)) := by
    rw [← PartonicR.realPS_norm]
    have hc : FR.couplingFactor μ ε 2 = FR.couplingSqFactor μ ε := by
      simp [FR.couplingFactor, FR.couplingSqFactor]
    simp only [realNorm, realPre, hardMeasure, FR.loopFactor, hc]
    generalize (Real.pi : ℂ) ^ (1 - ε) / Gamma (1 - ε) = w
    field_simp
    ring
  have hG2 : Gamma (2 - 2 * ε) ≠ 0 := Gamma_ne_zero_of_re_pos (by simp; linarith)
  have hB : Gamma (2 - ε) * Gamma (1 - ε) / Gamma (3 - 2 * ε) =
      Gamma (1 - ε) * Gamma (1 - ε) / Gamma (2 - 2 * ε) / 2 := by
    rw [g2, g3, div_div, div_eq_div_iff (mul_ne_zero h22 hG2) (mul_ne_zero hG2 two_ne_zero)]
    ring
  rw [PartonicR.realC2, PartonicR.realF2, PartonicR.realWg_closed μ (pow_pos hQ 2) hz0 hz1 h0 h1,
    PartonicR.realWpp_closed μ (pow_pos hQ 2) hz0 hz1 h1, hB,
    mul_comm (Gamma (1 - ε)) (Gamma (-ε))]
  simp only [yInt, hB, PartonicR.realNum, FR.CF_eq, FR.transverseDim]
  generalize ((PartonicR.shat (Q ^ 2) z : ℝ) : ℂ) ^ (-ε) = S
  generalize Gamma (-ε) * Gamma (1 - ε) / Gamma (1 - 2 * ε) = A
  generalize Gamma (1 - ε) * Gamma (1 - ε) / Gamma (2 - 2 * ε) = B
  generalize (Real.pi : ℂ) ^ (1 - ε) / Gamma (1 - ε) = w at *
  generalize realNorm (th.charge f) μ ε = N at *
  generalize msbarFactor ε = m at *
  generalize (μ : ℂ) ^ (2 * ε) = u at *
  generalize 1 / ((Nat.factorial 5 : ℂ) * (Nat.factorial 12 : ℂ)) = F at *
  generalize (th.charge f : ℂ) = e at *
  refine Eq.trans (b := (N * w) * (S * ((2 * z / (2 - 2 * ε)) * ((8 * (ε - 1) ^ 2 * (1 - z) +
      2 * (8 * (ε - 1) * z / (z - 1))) * A + 2 * (-8 * (ε - 1) * (ε * z - ε + z) / (z - 1)) * B +
      (-8 * (ε - 1) ^ 2 / (z - 1)) * (B / 2)) +
      8 * (3 - 2 * ε) * z ^ 3 / (Q ^ 2 * (2 - 2 * ε)) * (4 * (1 - ε) * Q ^ 2 / z) * (B - B / 2)) / z))
    (by ring) ?_
  rw [hN]
  push_cast
  field_simp
  ring

end Four

end DISFact.HardKernelReal
