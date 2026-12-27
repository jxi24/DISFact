import DISFact.Assembly.HardKernelRealValue

/-!
# The real-emission part of the partonic side as a distribution (P4.h13)

The two-particle values of [G.37.E33] on the four representatives are `CoeffFn`s whose plus part is
`z^ε (1−z)^{−1−ε}` times a quadratic polynomial (`exists_poly_*`). For `Re ε < 0` their pairing with a continuous `φ` is an
absolutely convergent integral, and the sum over the representatives is `e_f²/(5! 12!)` times the pairing of `realC2Coeff`
[G.37.R14] (`sum_pair_real`): [G.37.R14.check] without the sum over labellings (`HardKernelTwoCut.lean`).
-/

namespace DISFact.HardKernelReal

open Complex Set MeasureTheory _root_.DISFact.GE _root_.DISFact.PartonicEval _root_.DISFact.CtGraphs _root_.DISFact.OrderTwo

variable {nf : ℕ}

/-- **[P4.h13.w1]** The plus part is `z^ε (1−z)^{−1−ε}` times a quadratic polynomial on `(0, 1)`. -/
def IsPoly (ε : ℂ) (g : ℝ → ℂ) : Prop :=
  ∃ k0 k1 k2 : ℂ, ∀ z ∈ Ioo (0 : ℝ) 1, g z = k0 * DR.betaGen 1 1 0 (-1) ε z +
    (k1 * DR.betaGen 2 1 0 (-1) ε z + k2 * DR.betaGen 3 1 0 (-1) ε z)

/-- **[P4.h13.w2]** The Beta form of a quadratic polynomial. -/
theorem poly_eq {z : ℝ} (hz : z ∈ Ioo (0 : ℝ) 1) (ε k0 k1 k2 : ℂ) :
    k0 * DR.betaGen 1 1 0 (-1) ε z +
        (k1 * DR.betaGen 2 1 0 (-1) ε z + k2 * DR.betaGen 3 1 0 (-1) ε z) =
      ((1 - z : ℝ) : ℂ) ^ (-ε) / (z : ℂ) ^ (-ε) * ((k0 + k1 * z + k2 * z ^ 2) / (1 - z)) := by
  obtain ⟨hz₀, hz₁⟩ := hz
  have hzc : (z : ℂ) ≠ 0 := by exact_mod_cast hz₀.ne'
  have h1zc : (1 - (z : ℂ)) ≠ 0 := by
    rw [show (1 - (z : ℂ)) = ((1 - z : ℝ) : ℂ) by push_cast; ring]
    exact_mod_cast (sub_pos.2 hz₁).ne'
  have hze : (z : ℂ) ^ (-ε) ≠ 0 := cpow_ne_zero_iff.mpr (Or.inl hzc)
  have hzp : (z : ℂ) ^ ε = ((z : ℂ) ^ (-ε))⁻¹ := by rw [← cpow_neg, neg_neg]
  simp only [DR.betaGen, DR.affExp]
  rw [show ((1 - z : ℝ) : ℂ) = 1 - (z : ℂ) by push_cast; ring,
    show (1 : ℂ) + 1 * ε - 1 = ε by ring, show (2 : ℂ) + 1 * ε - 1 = ε + 1 by ring,
    show (3 : ℂ) + 1 * ε - 1 = ε + (2 : ℕ) by push_cast; ring,
    show (0 : ℂ) + -1 * ε - 1 = -ε + -1 by ring,
    cpow_add _ _ hzc, cpow_add _ _ hzc, cpow_add _ _ h1zc, cpow_neg_one, cpow_one, cpow_natCast, hzp]
  field_simp
  ring

/-- **[P4.h13.w3]** For `Re ε < 0` a `CoeffFn` with such a plus part, the endpoint-regulated `δ` part and no
regular part is an integrable function. -/
theorem pair_of_isPoly {ε : ℂ} (h1 : ‖ε‖ < 1) (hneg : ε.re < 0) {C : CoeffFn}
    (hp : IsPoly ε C.plus) (hd : C.delta = DR.endpointRegAny C.plus 1) (hr : C.reg = 0) :
    IntervalIntegrable C.plus volume 0 1 ∧ C.delta = (∫ z in (0 : ℝ)..1, C.plus z) ∧
    ∀ φ : ℝ → ℂ, ContinuousOn φ (uIcc 0 1) → FR.pair C φ = ∫ z in (0 : ℝ)..1, C.plus z * φ z := by
  obtain ⟨k0, k1, k2, hk⟩ := hp
  have hre := SE.re_lt_one_of_norm_lt_one h1
  have hre' : -1 < ε.re := by have := neg_le_of_abs_le (abs_re_le_norm ε); linarith
  have hb : ∀ p : ℂ, 1 ≤ p.re → IntervalIntegrable (DR.betaGen p 1 0 (-1) ε) volume 0 1 :=
    fun p hp => betaIntegral_convergent (u := DR.affExp p 1 ε) (v := DR.affExp 0 (-1) ε)
      (by simp [DR.affExp]; linarith) (by simp [DR.affExp]; linarith)
  have hsum : IntervalIntegrable (fun z => k0 * DR.betaGen 1 1 0 (-1) ε z +
      (k1 * DR.betaGen 2 1 0 (-1) ε z + k2 * DR.betaGen 3 1 0 (-1) ε z)) volume 0 1 :=
    ((hb 1 (by simp)).const_mul _).add
      (((hb 2 (by norm_num)).const_mul _).add ((hb 3 (by norm_num)).const_mul _))
  have hint : IntervalIntegrable C.plus volume 0 1 := by
    refine hsum.congr_uIoo fun z hz => ?_
    rw [uIoo_of_le zero_le_one] at hz
    exact (hk z hz).symm
  have hdom : ∀ p : ℂ, 0 < p.re → ε ∈ DR.betaGenDomain p 1 0 (-1) := fun p hp => by
    constructor <;> simp [DR.affExp] <;> linarith
  have D : DR.EndpointData C.plus 1 :=
    (((DR.betaGenData 1 1 0 (-1) (hdom 1 (by simp))).smul k0).add
      (((DR.betaGenData 2 1 0 (-1) (hdom 2 (by simp))).smul k1).add
        ((DR.betaGenData 3 1 0 (-1) (hdom 3 (by simp))).smul k2))).congr
      (fun z hz => (hk z hz).symm)
  have hdelta : C.delta = ∫ z in (0 : ℝ)..1, C.plus z := by
    rw [hd, DR.endpointRegAny_eq D, DR.endpointReg_eq_integral _ ⟨by norm_num, by norm_num⟩ hint]
  refine ⟨hint, hdelta, fun φ hφ => ?_⟩
  have h := FR.pair_ofIntegrable hint hφ
  rw [← hdelta] at h
  have hC : C = ⟨C.delta, C.plus, 0⟩ := by
    cases C; simp only at hr; subst hr; rfl
  rw [hC]
  exact h

/-- **[P4.h13.w4.all]** The two-cut value of [G.37.E33] on `realG`, `F₁` and `F₂`: the `δ` part is the endpoint-regulated plus part. -/
theorem disOneLoop_two_parts_all (i : StructFn) (th : QCDTheory) (ct : CounterTerms th.nf) (f : Fin th.nf)
    {p : Fin 12 → Fin 12} {hp : ∀ h, p (p h) = h} {sx sy : Bool} {e e' : Fin 12} {tab : Fin 12 → ℤ × ℤ}
    (hroute : ∀ R : MomentumRouting (realG f p hp sx sy), RealRoute f R e tab)
    (hins : ∀ (R : MomentumRouting (realG f p hp sx sy)) (t : Term (realG f p hp sx sy)), t.route = R →
      externalInsertion R = false ∧ onShellInsertion t = false)
    (hcut : cutReps (Γ := realG f p hp sx sy) = [e, e'])
    (hD : (realG f p hp sx sy).IsDIS) (hlegs : partonicTreeLegs (realG f p hp sx sy) (.quark f))
    {Q : ℝ} (μ : ℝ) (hQ : 0 < Q) (ε : ℂ) :
    let C := disOneLoop th radialDimReg ct (.quark f) (realG f p hp sx sy) i Q μ ε
    C.delta = DR.endpointRegAny C.plus 1 ∧ C.reg = 0 := by
  classical
  obtain ⟨R, hR⟩ := exists_routing_of_canonical (realG f p hp sx sy)
    (Canon.hasCutWilson_eq_false_of_isDIS hD.1)
    (canonicalRouting_isSome _ hD.1.wf (Nat.zero_lt_succ 4) (by simp [qSource, Fin.sum_univ_succ]))
  obtain ⟨j, c, hshape, -, -⟩ := (hroute R).exists_hardShape
  exact (disOneLoop_two_all i ct f hR hD hlegs (hins R (disTerm th ct R i Q μ 1 hQ one_pos) rfl).1
    (fun t ht => (hins R t ht).2) hcut hshape μ hQ ε).1

/-- **[P4.h13.w4]** The two-cut value of [G.37.E33] on `realG`: the `δ` part is the endpoint-regulated plus part. -/
theorem disOneLoop_two_parts (th : QCDTheory) (ct : CounterTerms th.nf) (f : Fin th.nf)
    {p : Fin 12 → Fin 12} {hp : ∀ h, p (p h) = h} {sx sy : Bool} {e e' : Fin 12} {tab : Fin 12 → ℤ × ℤ}
    (hroute : ∀ R : MomentumRouting (realG f p hp sx sy), RealRoute f R e tab)
    (hins : ∀ (R : MomentumRouting (realG f p hp sx sy)) (t : Term (realG f p hp sx sy)), t.route = R →
      externalInsertion R = false ∧ onShellInsertion t = false)
    (hcut : cutReps (Γ := realG f p hp sx sy) = [e, e'])
    (hD : (realG f p hp sx sy).IsDIS) (hlegs : partonicTreeLegs (realG f p hp sx sy) (.quark f))
    {Q : ℝ} (μ : ℝ) (hQ : 0 < Q) (ε : ℂ) :
    let C := disOneLoop th radialDimReg ct (.quark f) (realG f p hp sx sy) .F2 Q μ ε
    C.delta = DR.endpointRegAny C.plus 1 ∧ C.reg = 0 :=
  disOneLoop_two_parts_all .F2 th ct f hroute hins hcut hD hlegs μ hQ ε

/-- **[P4.h13.w5.all]** A profile [P4.h13.v3] whose integrand coefficients combine to a quadratic polynomial over
`1 − z`, with a general denominator `w`. -/
theorem isPoly_of_yInt_all {Q : ℝ} (hQ : 0 < Q) (ε N : ℂ) {g w : ℝ → ℂ} {c0 c1 c2 : ℝ → ℂ} (k0 k1 k2 : ℂ)
    (hg : ∀ z ∈ Ioo (0 : ℝ) 1, g z = N * yInt (Q ^ 2) z ε (c0 z) (c1 z) (c2 z) / w z)
    (hk : ∀ z ∈ Ioo (0 : ℝ) 1, (c0 z * (Gamma (-ε) * Gamma (1 - ε) / Gamma (1 - 2 * ε)) +
      c1 z * (Gamma (1 - ε) * Gamma (1 - ε) / Gamma (2 - 2 * ε)) +
      c2 z * (Gamma (2 - ε) * Gamma (1 - ε) / Gamma (3 - 2 * ε))) / w z =
      (k0 + k1 * z + k2 * z ^ 2) / (1 - z)) : IsPoly ε g := by
  set W : ℂ := N * ((Real.pi : ℂ) ^ (1 - ε) / Gamma (1 - ε)) * ((Q ^ 2 : ℝ) : ℂ) ^ (-ε)
  refine ⟨W * k0, W * k1, W * k2, fun z hz => ?_⟩
  rw [poly_eq hz, hg z hz, yInt, PartonicR.shat_cpow (pow_pos hQ 2).le hz.1 hz.2.le]
  have h := hk z hz
  rw [show (W * k0 + W * k1 * z + W * k2 * z ^ 2) / (1 - (z : ℂ)) =
    W * ((k0 + k1 * z + k2 * z ^ 2) / (1 - z)) by ring, ← h]
  simp only [W]
  ring

/-- **[P4.h13.w5]** A profile [P4.h13.v3] whose integrand coefficients combine to a quadratic polynomial over
`1 − z`. -/
theorem isPoly_of_yInt {Q : ℝ} (hQ : 0 < Q) (ε N : ℂ) {g : ℝ → ℂ} {c0 c1 c2 : ℝ → ℂ} (k0 k1 k2 : ℂ)
    (hg : ∀ z ∈ Ioo (0 : ℝ) 1, g z = N * yInt (Q ^ 2) z ε (c0 z) (c1 z) (c2 z) / z)
    (hk : ∀ z ∈ Ioo (0 : ℝ) 1, (c0 z * (Gamma (-ε) * Gamma (1 - ε) / Gamma (1 - 2 * ε)) +
      c1 z * (Gamma (1 - ε) * Gamma (1 - ε) / Gamma (2 - 2 * ε)) +
      c2 z * (Gamma (2 - ε) * Gamma (1 - ε) / Gamma (3 - 2 * ε))) / z =
      (k0 + k1 * z + k2 * z ^ 2) / (1 - z)) : IsPoly ε g :=
  isPoly_of_yInt_all hQ ε N (w := fun z => z) k0 k1 k2 hg hk

section Four

variable (th : QCDTheory) (ct : CounterTerms th.nf) (f : Fin th.nf) {Q : ℝ} (μ : ℝ) (hQ : 0 < Q)
  {ε : ℂ} (h0 : ε ≠ 0) (h1 : ‖ε‖ < 1)

/-- **[P4.h13.w6]** `z ≠ 0`, `1 − z ≠ 0`, `z − 1 ≠ 0` in `ℂ` on `(0, 1)`. -/
theorem ne_of_Ioo {z : ℝ} (hz : z ∈ Ioo (0 : ℝ) 1) : (z : ℂ) ≠ 0 ∧ (1 - z : ℂ) ≠ 0 ∧ (z - 1 : ℂ) ≠ 0 := by
  have h : (1 - z : ℂ) ≠ 0 := by
    rw [show (1 - z : ℂ) = ((1 - z : ℝ) : ℂ) by push_cast; rfl]
    exact_mod_cast (sub_pos.2 hz.2).ne'
  exact ⟨by exact_mod_cast hz.1.ne', h, by rw [← neg_sub]; exact neg_ne_zero.2 h⟩

include hQ h0 h1

/-- **[P4.h13.w7.all]** The plus parts of the four graphs are polynomial, `F₁` and `F₂`. -/
theorem isPoly_real_all (i : StructFn) :
    IsPoly ε (disOneLoop th radialDimReg ct (.quark f) (ladderG f) i Q μ ε).plus ∧
    IsPoly ε (disOneLoop th radialDimReg ct (.quark f) (outerLeftG f) i Q μ ε).plus ∧
    IsPoly ε (disOneLoop th radialDimReg ct (.quark f) (outerRightG f) i Q μ ε).plus ∧
    IsPoly ε (disOneLoop th radialDimReg ct (.quark f) (struckG f) i Q μ ε).plus := by
  have hQC : (Q : ℂ) ≠ 0 := by exact_mod_cast hQ.ne'
  have hne : (2 - 2 * ε : ℂ) ≠ 0 := by
    intro h
    have := SE.re_lt_one_of_norm_lt_one h1
    have h' := congrArg Complex.re h
    simp at h'; linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine isPoly_of_yInt_all hQ ε _ (w := fun z => (i.weight z : ℂ))
      (8 * splitA i * (ε - 1) ^ 2 / (2 - 2 * ε) * (Gamma (-ε) * Gamma (1 - ε) / Gamma (1 - 2 * ε)))
      (-16 * splitA i * (ε - 1) ^ 2 / (2 - 2 * ε) * (Gamma (-ε) * Gamma (1 - ε) / Gamma (1 - 2 * ε)) +
        4 * splitB i ε * (1 - ε) / (2 - 2 * ε) *
          (Gamma (1 - ε) * Gamma (1 - ε) / Gamma (2 - 2 * ε) - Gamma (2 - ε) * Gamma (1 - ε) / Gamma (3 - 2 * ε)))
      (8 * splitA i * (ε - 1) ^ 2 / (2 - 2 * ε) * (Gamma (-ε) * Gamma (1 - ε) / Gamma (1 - 2 * ε)) -
        4 * splitB i ε * (1 - ε) / (2 - 2 * ε) *
          (Gamma (1 - ε) * Gamma (1 - ε) / Gamma (2 - 2 * ε) - Gamma (2 - ε) * Gamma (1 - ε) / Gamma (3 - 2 * ε)))
      (fun z hz => disOneLoop_ladder_all th ct f hQ hz.1 hz.2 h0 h1 i) fun z hz => ?_
    obtain ⟨z0, z1, z2⟩ := ne_of_Ioo hz
    have hw := weight_ne_zero i hz.1
    rw [photonA_eq, photonB_eq]
    generalize (i.weight z : ℂ) = w at hw ⊢
    generalize splitA i = a
    generalize splitB i ε = b
    generalize Gamma (-ε) * Gamma (1 - ε) / Gamma (1 - 2 * ε) = A
    generalize Gamma (1 - ε) * Gamma (1 - ε) / Gamma (2 - 2 * ε) = B
    generalize Gamma (2 - ε) * Gamma (1 - ε) / Gamma (3 - 2 * ε) = D
    field_simp
    ring
  · refine isPoly_of_yInt_all hQ ε _ (w := fun z => (i.weight z : ℂ))
      (-8 * splitA i * (ε - 1) * ε / (2 - 2 * ε) * (Gamma (1 - ε) * Gamma (1 - ε) / Gamma (2 - 2 * ε)))
      (8 * splitA i * (ε - 1) / (2 - 2 * ε) * (-(Gamma (-ε) * Gamma (1 - ε) / Gamma (1 - 2 * ε)) +
        (ε + 1) * (Gamma (1 - ε) * Gamma (1 - ε) / Gamma (2 - 2 * ε)))) 0
      (fun z hz => disOneLoop_outerLeft_all th ct f hQ hz.1 hz.2 h0 h1 i) fun z hz => ?_
    obtain ⟨z0, z1, z2⟩ := ne_of_Ioo hz
    have hw := weight_ne_zero i hz.1
    rw [photonA_eq, photonB_eq]
    generalize (i.weight z : ℂ) = w at hw ⊢
    generalize splitA i = a
    generalize splitB i ε = b
    generalize Gamma (-ε) * Gamma (1 - ε) / Gamma (1 - 2 * ε) = A
    generalize Gamma (1 - ε) * Gamma (1 - ε) / Gamma (2 - 2 * ε) = B
    generalize Gamma (2 - ε) * Gamma (1 - ε) / Gamma (3 - 2 * ε) = D
    field_simp
    ring
  · refine isPoly_of_yInt_all hQ ε _ (w := fun z => (i.weight z : ℂ))
      (-8 * splitA i * (ε - 1) * ε / (2 - 2 * ε) * (Gamma (1 - ε) * Gamma (1 - ε) / Gamma (2 - 2 * ε)))
      (8 * splitA i * (ε - 1) / (2 - 2 * ε) * (-(Gamma (-ε) * Gamma (1 - ε) / Gamma (1 - 2 * ε)) +
        (ε + 1) * (Gamma (1 - ε) * Gamma (1 - ε) / Gamma (2 - 2 * ε)))) 0
      (fun z hz => disOneLoop_outerRight_all th ct f hQ hz.1 hz.2 h0 h1 i) fun z hz => ?_
    obtain ⟨z0, z1, z2⟩ := ne_of_Ioo hz
    have hw := weight_ne_zero i hz.1
    rw [photonA_eq, photonB_eq]
    generalize (i.weight z : ℂ) = w at hw ⊢
    generalize splitA i = a
    generalize splitB i ε = b
    generalize Gamma (-ε) * Gamma (1 - ε) / Gamma (1 - 2 * ε) = A
    generalize Gamma (1 - ε) * Gamma (1 - ε) / Gamma (2 - 2 * ε) = B
    generalize Gamma (2 - ε) * Gamma (1 - ε) / Gamma (3 - 2 * ε) = D
    field_simp
    ring
  · refine isPoly_of_yInt_all hQ ε _ (w := fun z => (i.weight z : ℂ))
      (8 * splitA i * (ε - 1) ^ 2 / (2 - 2 * ε) * (Gamma (2 - ε) * Gamma (1 - ε) / Gamma (3 - 2 * ε))) 0 0
      (fun z hz => disOneLoop_struck_all th ct f hQ hz.1 hz.2 h0 h1 i) fun z hz => ?_
    obtain ⟨z0, z1, z2⟩ := ne_of_Ioo hz
    have hw := weight_ne_zero i hz.1
    rw [photonA_eq, photonB_eq]
    generalize (i.weight z : ℂ) = w at hw ⊢
    generalize splitA i = a
    generalize splitB i ε = b
    generalize Gamma (-ε) * Gamma (1 - ε) / Gamma (1 - 2 * ε) = A
    generalize Gamma (1 - ε) * Gamma (1 - ε) / Gamma (2 - 2 * ε) = B
    generalize Gamma (2 - ε) * Gamma (1 - ε) / Gamma (3 - 2 * ε) = D
    field_simp
    ring

/-- **[P4.h13.w7]** The plus parts of the four graphs are polynomial. -/
theorem isPoly_real :
    IsPoly ε (disOneLoop th radialDimReg ct (.quark f) (ladderG f) .F2 Q μ ε).plus ∧
    IsPoly ε (disOneLoop th radialDimReg ct (.quark f) (outerLeftG f) .F2 Q μ ε).plus ∧
    IsPoly ε (disOneLoop th radialDimReg ct (.quark f) (outerRightG f) .F2 Q μ ε).plus ∧
    IsPoly ε (disOneLoop th radialDimReg ct (.quark f) (struckG f) .F2 Q μ ε).plus :=
  isPoly_real_all th ct f μ hQ h0 h1 .F2

/-- **[P4.h13.w8] [G.37.R14.check] on the representatives.** For `Re ε < 0` the four labelled real-emission
graphs, each with its factor `1/(5! 12!)`, pair with `φ` like `e_f²/(5! 12!)` times `realC2Coeff` [G.37.R14],
`δ` part included. Stated for `disOneLoop` [G.37.E33]: `partonicDISValue` [G.37] still has a TODO branch at higher orders. -/
theorem sum_pair_oneLoop (hneg : ε.re < 0) (φ : ℝ → ℂ) (hφ : ContinuousOn φ (uIcc 0 1)) :
    FR.pair (disOneLoop th radialDimReg ct (.quark f) (ladderG f) .F2 Q μ ε) φ +
      FR.pair (disOneLoop th radialDimReg ct (.quark f) (outerLeftG f) .F2 Q μ ε) φ +
      FR.pair (disOneLoop th radialDimReg ct (.quark f) (outerRightG f) .F2 Q μ ε) φ +
      FR.pair (disOneLoop th radialDimReg ct (.quark f) (struckG f) .F2 Q μ ε) φ =
    1 / ((Nat.factorial 5 : ℂ) * (Nat.factorial 12 : ℂ)) * ((th.charge f : ℂ) ^ 2 *
      FR.pair (PartonicR.realC2Coeff μ (Q ^ 2) ε) φ) := by
  obtain ⟨P1, P2, P3, P4⟩ := isPoly_real th ct f μ hQ h0 h1
  have d1 := disOneLoop_two_parts th ct f (fun R => route_ladder R) (insertions_ladder f) (e' := 8)
    (by simp (config := {decide := true}) [cutReps, Canon.isCut, List.finRange_succ])
    (isDIS_real f).1 (legs_real f rfl rfl) μ hQ ε
  have d2 := disOneLoop_two_parts th ct f (fun R => route_outerLeft R) (insertions_outerLeft f) (e' := 8)
    (by simp (config := {decide := true}) [cutReps, Canon.isCut, List.finRange_succ])
    (isDIS_real f).2.1 (legs_real f rfl rfl) μ hQ ε
  have d3 := disOneLoop_two_parts th ct f (fun R => route_outerRight R) (insertions_outerRight f) (e' := 11)
    (by simp (config := {decide := true}) [cutReps, Canon.isCut, List.finRange_succ])
    (isDIS_real f).2.2.1 (legs_real f rfl rfl) μ hQ ε
  have d4 := disOneLoop_two_parts th ct f (fun R => route_struck R) (insertions_struck f) (e' := 8)
    (by simp (config := {decide := true}) [cutReps, Canon.isCut, List.finRange_succ])
    (isDIS_real f).2.2.2 (legs_real f rfl rfl) μ hQ ε
  obtain ⟨i1, -, p1⟩ := pair_of_isPoly h1 hneg P1 d1.1 d1.2
  obtain ⟨i2, -, p2⟩ := pair_of_isPoly h1 hneg P2 d2.1 d2.2
  obtain ⟨i3, -, p3⟩ := pair_of_isPoly h1 hneg P3 d3.1 d3.2
  obtain ⟨i4, -, p4⟩ := pair_of_isPoly h1 hneg P4 d4.1 d4.2
  rw [p1 φ hφ, p2 φ hφ, p3 φ hφ, p4 φ hφ,
    PartonicR.pair_realC2Coeff μ (pow_pos hQ 2) h0 h1 hneg hφ,
    ← intervalIntegral.integral_add (i1.mul_continuousOn hφ) (i2.mul_continuousOn hφ),
    ← intervalIntegral.integral_add ((i1.mul_continuousOn hφ).add (i2.mul_continuousOn hφ))
      (i3.mul_continuousOn hφ),
    ← intervalIntegral.integral_add (((i1.mul_continuousOn hφ).add (i2.mul_continuousOn hφ)).add
      (i3.mul_continuousOn hφ)) (i4.mul_continuousOn hφ),
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr_uIoo fun z hz => ?_
  rw [uIoo_of_le zero_le_one] at hz
  have h := sum_disOneLoop_plus th ct f (μ := μ) hQ hz.1 hz.2 h0 h1
  linear_combination φ z * h

/-- **[P4.h13.w9] [G.37.R14.check] on the representatives.** For `Re ε < 0` the four labelled real-emission
graphs, each with its factor `1/(5! 12!)`, pair with `φ` like `e_f²/(5! 12!)` times `realC2Coeff` [G.37.R14],
`δ` part included, for [G.37] `partonicDISValue`. -/
theorem sum_pair_real (hneg : ε.re < 0) (φ : ℝ → ℂ) (hφ : ContinuousOn φ (uIcc 0 1)) :
    FR.pair (partonicDISValue th radialDimReg ct (.quark f) (ladderG f) .F2 Q μ ε) φ +
      FR.pair (partonicDISValue th radialDimReg ct (.quark f) (outerLeftG f) .F2 Q μ ε) φ +
      FR.pair (partonicDISValue th radialDimReg ct (.quark f) (outerRightG f) .F2 Q μ ε) φ +
      FR.pair (partonicDISValue th radialDimReg ct (.quark f) (struckG f) .F2 Q μ ε) φ =
    1 / ((Nat.factorial 5 : ℂ) * (Nat.factorial 12 : ℂ)) * ((th.charge f : ℂ) ^ 2 *
      FR.pair (PartonicR.realC2Coeff μ (Q ^ 2) ε) φ) := by
  have hv : ∀ {p : Fin 12 → Fin 12} {hp : ∀ h, p (p h) = h} {sx sy : Bool},
      partonicDISValue th radialDimReg ct (.quark f) (realG f p hp sx sy) .F2 Q μ ε =
        disOneLoop th radialDimReg ct (.quark f) (realG f p hp sx sy) .F2 Q μ ε := by
    intro p hp sx sy
    have hgp : (realG f p hp sx sy).g.gPower = 2 := by
      simp [FGraph.gPower, Fin.sum_univ_succ, VertexKind.gPower]
    simp [partonicDISValue, hgp]
  rw [hv, hv, hv, hv]
  exact sum_pair_oneLoop th ct f μ hQ h0 h1 hneg φ hφ

end Four

end DISFact.HardKernelReal
