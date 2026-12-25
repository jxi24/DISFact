import DISFact.Assembly.WitnessStruckLink
import DISFact.Assembly.WitnessStruckKernel

/-!
# The real cut of the struck line in the evaluator [P5.V.d2] (B99 (A))

`tendsto_termEvalAt_struck_real`: for the exact graph, every labelling and routing with an invertible cut matrix, the
`i0 → 0⁺` limit of `termEvalAt` [GE.E15] on the real cut is a constant times the kernel `LF.struckRealK`, with `Φ`
the functional `struckPhi` at the solved momenta.
-/

namespace DISFact

namespace GE

open Finset Filter Topology

variable {nf : ℕ} {Γ : CutGraph nf} {f : Fin nf} {T p q x y : Fin Γ.g.nV} {a b c g l r : Fin Γ.g.nH}

/-- **[P5.V.d2] Momentum conservation at the insertion**, for every routing: `P = s + l` and `P` again after the
insertion. -/
theorem StruckGraph.coeffs (S : StruckGraph Γ f T p q x y a b c g l r) (R : MomentumRouting Γ) :
    (∀ j, R.loopCoeff a j = R.loopCoeff b j + R.loopCoeff g j) ∧
      R.qCoeff a = R.qCoeff b + R.qCoeff g ∧
      (∀ j, R.loopCoeff c j = R.loopCoeff a j) ∧ R.qCoeff c = R.qCoeff a := by
  classical
  have hf : ∀ h, Γ.g.field h = .quark f ∨ Γ.g.field h = .antiquark f ∨ Γ.g.field h = .gluon := by
    intro h
    have hd : ∀ {k : Fin Γ.g.nH}, Γ.g.pair h = k → Γ.g.field h = (Γ.g.field k).dual := by
      rintro k rfl; rw [← S.legs.wf.dual, Γ.g.pair_invol]
    rcases S.lines h with (e | e | e | e | e | e) | (e | e | e | e | e | e)
    · exact .inl (e ▸ S.legs.fa)
    · exact .inl (e ▸ S.legs.Vp.fo)
    · exact .inl (e ▸ S.legs.Vq.fo)
    · exact .inr (.inr (e ▸ S.legs.Vp.fg))
    · exact .inl (e ▸ S.fl)
    · exact .inl (e ▸ S.fr)
    · exact .inr (.inl (by rw [hd e, S.legs.fa]; rfl))
    · exact .inr (.inl (by rw [hd e, S.legs.Vp.fo]; rfl))
    · exact .inr (.inl (by rw [hd e, S.legs.Vq.fo]; rfl))
    · exact .inr (.inr (by rw [hd e, S.legs.Vp.fg]; rfl))
    · exact .inr (.inl (by rw [hd e, S.fl]; rfl))
    · exact .inr (.inl (by rw [hd e, S.fr]; rfl))
  have hset : ∀ {v : Fin Γ.g.nV} {hi ho hg : Fin Γ.g.nH}, VertexLegs Γ v f hi ho hg →
      Γ.g.halfEdgesAt v = {hi, ho, hg} ∧ hi ∉ ({ho, hg} : Finset (Fin Γ.g.nH)) ∧ ho ≠ hg := by
    intro v hi ho hg V
    have n1 : hi ≠ ho := fun e => by have := V.fi; rw [e, V.fo] at this; cases this
    have n2 : hi ≠ hg := fun e => by have := V.fi; rw [e, V.fg] at this; cases this
    have n3 : ho ≠ hg := fun e => by have := V.fo; rw [e, V.fg] at this; cases this
    refine ⟨?_, by simp [n1, n2], n3⟩
    ext h
    simp only [FGraph.halfEdgesAt, mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
    constructor
    · intro hv
      rcases hf h with e | e | e
      · exact .inr (.inl (V.uniq _ _ hv V.vo (e.trans V.fo.symm)))
      · exact .inl (V.uniq _ _ hv V.vi (e.trans V.fi.symm))
      · exact .inr (.inr (V.uniq _ _ hv V.vg (e.trans V.fg.symm)))
    · rintro (rfl | rfl | rfl)
      exacts [V.vi, V.vo, V.vg]
  obtain ⟨p1, p2, p3⟩ := hset S.legs.Vp
  obtain ⟨q1, q2, q3⟩ := hset S.legs.Vq
  have lp : ∀ j, R.loopCoeff (Γ.g.pair a) j + (R.loopCoeff b j + R.loopCoeff g j) = 0 := fun j => by
    have := congrFun (R.cons_loop p) j
    rwa [p1, sum_insert p2, sum_pair p3] at this
  have lq : ∀ j, R.loopCoeff (Γ.g.pair b) j + (R.loopCoeff c j + R.loopCoeff (Γ.g.pair g) j) = 0 :=
    fun j => by
      have := congrFun (R.cons_loop q) j
      rwa [q1, sum_insert q2, sum_pair q3] at this
  have qp : R.qCoeff (Γ.g.pair a) + (R.qCoeff b + R.qCoeff g) = 0 := by
    have := R.cons_q p
    rw [p1, sum_insert p2, sum_pair p3] at this
    simpa [qSource, S.legs.Vp.kind] using this
  have qq : R.qCoeff (Γ.g.pair b) + (R.qCoeff c + R.qCoeff (Γ.g.pair g)) = 0 := by
    have := R.cons_q q
    rw [q1, sum_insert q2, sum_pair q3] at this
    simpa [qSource, S.legs.Vq.kind] using this
  have pl : ∀ h j, R.loopCoeff (Γ.g.pair h) j = -R.loopCoeff h j := fun h j =>
    congrFun (R.pair_loop h) j
  simp only [pl] at lp lq
  simp only [R.pair_q] at qp qq
  refine ⟨fun j => ?_, ?_, fun j => ?_, ?_⟩
  · have := lp j; omega
  · omega
  · have := lp j; have := lq j; omega
  · omega

/-- **[P5.V.d2]** Conservation for the momenta on the lines. -/
theorem StruckGraph.momenta (S : StruckGraph Γ f T p q x y a b c g l r) (R : MomentumRouting Γ)
    (k : LC) (L : FullLoop Γ) :
    (lineMomentum R k a L).plus = (lineMomentum R k b L).plus + (lineMomentum R k g L).plus ∧
    (lineMomentum R k a L).minus = (lineMomentum R k b L).minus + (lineMomentum R k g L).minus ∧
    (lineMomentum R k a L).perp = (lineMomentum R k b L).perp + (lineMomentum R k g L).perp ∧
    lineMomentum R k c L = lineMomentum R k a L := by
  obtain ⟨h1, h2, h3, h4⟩ := S.coeffs R
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [lineMomentum, lcAdd, zlin, lcZsmul, h1, h2, Int.cast_add, add_mul, sum_add_distrib]
    ring
  · simp only [lineMomentum, lcAdd, zlin, lcZsmul, h1, h2, Int.cast_add, add_mul, sum_add_distrib]
    ring
  · simp only [lineMomentum, lcAdd, zlin, lcZsmul, h1, h2, Int.cast_add, add_smul, sum_add_distrib]
    abel
  · have : R.loopCoeff c = R.loopCoeff a := funext h3
    simp only [lineMomentum, this, h4]

/-- **[P5.V.d2]** `cvec` is additive in the components. -/
theorem cvec_of_add {P s k : LC} (h1 : P.plus = s.plus + k.plus) (h2 : P.minus = s.minus + k.minus)
    (h3 : P.perp = s.perp + k.perp) : cvec P = cvec s + cvec k := by
  funext μ
  simp only [cvec, Pi.add_apply, LC.toMink, h1, h2, h3]
  fin_cases μ <;> simp <;> ring

/-- **[P5.V.d2]** A term with exact kinematics is its own factor term [GE.12.h1]. -/
theorem factorTerm_of_exact (t : Term Γ) (h : t.leadingPower = false) : t.factorTerm = t := by
  cases t
  simp only at h
  subst h
  simp only [Term.factorTerm, Bool.or_false] <;> rfl

/-- **[P5.V.d2]** The two ends of a line see opposite momenta. -/
theorem lineMomentum_pair_neg (R : MomentumRouting Γ) (k : LC) (h : Fin Γ.g.nH) (L : FullLoop Γ) :
    lineMomentum R k (Γ.g.pair h) L = lcNeg (lineMomentum R k h L) := by
  have e : ∀ j, R.loopCoeff (Γ.g.pair h) j = -R.loopCoeff h j := fun j => congrFun (R.pair_loop h) j
  have ext : ∀ u v : LC, u.plus = v.plus → u.minus = v.minus → u.perp = v.perp → u = v := by
    rintro ⟨_, _, _⟩ ⟨_, _, _⟩ rfl rfl rfl; rfl
  refine ext _ _ ?_ ?_ ?_ <;>
    simp [lineMomentum, lcAdd, zlin, lcZsmul, lcNeg, e, R.pair_q h, add_comm]

/-- **[P5.V.d2]** `P²/((P²)² + η²) → 1/P²`. -/
theorem tendsto_virtuality {D : ℝ} (hD : D ≠ 0) (z : ℝ) :
    Tendsto (fun η : ℝ => z * D / (D ^ 2 + η ^ 2)) (𝓝[>] 0) (𝓝 (z / D)) := by
  have h : ContinuousAt (fun η : ℝ => z * D / (D ^ 2 + η ^ 2)) 0 :=
    (continuous_const.continuousAt).div
      ((continuous_const.add (continuous_id.pow 2)).continuousAt) (by
        change D ^ 2 + (0 : ℝ) ^ 2 ≠ 0
        rw [zero_pow two_ne_zero, add_zero]
        exact pow_ne_zero 2 hD)
  have h' := h.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  have e : z * D / (D ^ 2 + (0 : ℝ) ^ 2) = z / D := by field_simp; ring
  rwa [e] at h'

set_option maxHeartbeats 1600000 in
/-- **[P5.V.d2] The real cut of the struck line in the evaluator.** `L` are the solved momenta; the hypotheses on
the routing are: no free loop, as many solve loops as cut lines, invertible cut matrix, and that `b`, `g` are the
cut lines (`hrep`), with positive minus components. -/
theorem tendsto_termEvalAt_struck_real (S : StruckGraph Γ f T p q x y a b c g l r) (hD : Γ.IsDIS)
    (t : Term Γ) (hpdf : t.kin.pdf = none) (hpp : t.pairProj = []) (hgn : ∀ h, t.gnum h = .feynman)
    (hξ : t.kin.gaugeParam = 1) (hins : ∀ h, t.ins h = 1) (hres : ∀ h, t.res h = none)
    (hls : ∀ h, t.lsub h = MomSub.id Γ) (hh : t.hardPlus = none)
    (hlp : t.leadingPower = false)
    (sx : Γ.side x = true) (sp : Γ.side p = true) (sq : Γ.side q = false) (sy : Γ.side y = false)
    [IsEmpty (FreeLoop t)] (hlen : (solveLoops t).length = (cutReps (Γ := Γ)).length)
    (hdet : (cutMat t).det ≠ 0) {ib ig : Fin (cutReps (Γ := Γ)).length} (hbg : ib ≠ ig)
    (hrep : ∀ i, i = ib ∨ i = ig) (hib : (cutReps (Γ := Γ)).get ib = b)
    (hig : (cutReps (Γ := Γ)).get ig = g) (ℓ : LoopMomenta Γ)
    (ha' : ℝ → ℂ) (hb' : ℝ → ℂ) :
    let L := assembleMinusD t 0 0 ℓ 0
    let P := lineMomentum t.route t.kin.q a L
    let k := lineMomentum t.route t.kin.q g L
    0 < k.minus → k.minus < P.minus → LF.struckRel P.minus k.minus P.perp k.perp ≠ 0 →
    ha' P.plus = struckPhi t L 0 T x y a c l r (DiracModel4.γ (cvec ⟨0, k.minus, k.perp⟩)) →
    hb' P.plus = struckPhi t L 0 T x y a c l r (DiracModel4.γ (cvec ⟨1, 0, 0⟩)) →
    P.plus = LF.struckPlusReal P.minus k.minus P.perp k.perp ∧
    Tendsto (fun η => termEvalAt t ℓ η) (𝓝[>] 0)
      (𝓝 (((2 * Real.pi : ℂ) ^ (4 * Γ.g.loops))⁻¹ * (|(cutMat t).det|⁻¹ : ℝ) *
        ((4 * Real.pi) ^ 2 / (12 ^ 4 * 32 ^ 2)) *
        LF.struckRealK ha' hb' P.minus k.minus P.perp k.perp)) := by
  intro L P k hk0 hk1 hrel hA hB
  have hhc : hardCutOf t = none := by simp [hardCutOf, hh]
  obtain ⟨m1, m2, m3, m4⟩ := S.momenta t.route t.kin.q L
  set s := lineMomentum t.route t.kin.q b L with hs
  have hs0 : 0 < s.minus := by
    have : P.minus = s.minus + k.minus := m2
    linarith
  have hft : t.factorTerm = t := factorTerm_of_exact t hlp
  have hprop : ∀ h, t.factorTerm.propMom h L = lineMomentum t.route t.kin.q h L := by
    intro h
    rw [hft, Term.propMom, hls h, MomSub.id_apply]
  have onb := lineMomentum_assembleMinusD_plus t 0 0 ℓ 0 hlen hdet ib (by rw [hhc]; simp)
  have ong := lineMomentum_assembleMinusD_plus t 0 0 ℓ 0 hlen hdet ig (by rw [hhc]; simp)
  obtain ⟨b2, b3⟩ := lineMomentum_assembleMinusD_minus_perp t 0 0 ℓ 0 b
  obtain ⟨g2, g3⟩ := lineMomentum_assembleMinusD_minus_perp t 0 0 ℓ 0 g
  rw [cutTerm_of_none t hhc, hib, cutTargetPlus] at onb
  rw [cutTerm_of_none t hhc, hig, cutTargetPlus] at ong
  simp only [mul_zero, zero_div, sub_zero, ← b2, ← b3, LF.onShellMinus] at onb
  simp only [mul_zero, zero_div, sub_zero, ← g2, ← g3, LF.onShellMinus] at ong
  have hsp : s.plus = ‖s.perp‖ ^ 2 / (2 * s.minus) := onb
  have hkp : k.plus = ‖k.perp‖ ^ 2 / (2 * k.minus) := ong
  have hsm : s.minus = P.minus - k.minus := by have : P.minus = s.minus + k.minus := m2; linarith
  have hsT : s.perp = P.perp - k.perp := by
    have : P.perp = s.perp + k.perp := m3
    rw [this, add_sub_cancel_right]
  have hPp : P.plus = LF.struckPlusReal P.minus k.minus P.perp k.perp := by
    have : P.plus = s.plus + k.plus := m1
    rw [this, hsp, hkp, hsm, hsT, LF.struckPlusReal, add_comm]
  refine ⟨hPp, ?_⟩
  have onshell : ∀ v : LC, v.minus ≠ 0 → v.plus = ‖v.perp‖ ^ 2 / (2 * v.minus) →
      LC.dot v v = 0 := by
    intro v hv hvp
    simp only [LC.dot, hvp, real_inner_self_eq_norm_sq]
    field_simp
    ring
  have hs2 : LC.dot s s = 0 := onshell s hs0.ne' hsp
  have hk2 : LC.dot k k = 0 := onshell k hk0.ne' hkp
  set D := LC.dot P P with hDdef
  have hDval : D = 2 * LF.struckPlusReal P.minus k.minus P.perp k.perp * P.minus - ‖P.perp‖ ^ 2 := by
    simp only [hDdef, LC.dot, real_inner_self_eq_norm_sq, ← hPp]
    ring
  have hP0 : 0 < P.minus := hk0.trans hk1
  have hDne : D ≠ 0 := by
    rw [hDval, LF.struck_virtuality hk0.ne' (sub_pos.mpr hk1).ne' hP0.ne']
    have : 0 < ‖LF.struckRel P.minus k.minus P.perp k.perp‖ := norm_pos_iff.mpr hrel
    have : 0 < P.minus - k.minus := sub_pos.mpr hk1
    positivity
  -- the insertion at finite `η`
  have hgs : ∀ η, gluonScalar t.factorTerm L η (Γ.g.pair g) = gluonScalar t.factorTerm L η g := by
    intro η
    refine gluonScalar_pair S _ L η ?_
    rw [hprop, hprop]
    have h1 : lineMomentum t.route t.kin.q (Γ.g.pair g) L = lcNeg k := lineMomentum_pair_neg _ _ _ _
    rw [h1]
    simp [LC.dot, lcNeg]
    rfl
  have hphi : ∀ η N, struckPhi t L η T x y a c l r N = struckPhi t L 0 T x y a c l r N := by
    intro η N
    have q1 : ∀ η, quarkLineMat t.factorTerm L η l = 1 := fun η =>
      quarkLineMat_target _ _ _ (by exact hins) (.inl (by rw [S.lT, S.kT]))
    have q2 : ∀ η, quarkLineMat t.factorTerm L η r = 1 := fun η =>
      quarkLineMat_target _ _ _ (by exact hins) (.inr (by rw [S.rT, S.kT]))
    simp only [struckPhi, struckOuter, q1, q2]
  set Z : ℂ := struckPhi t L 0 T x y a c l r (DiracModel4.γ (cvec k)) with hZ
  have hpre : ∀ η : ℝ, 0 < η → preIntegrand t L η =
      ((2 * (4 * Real.pi) ^ 2 * D / (D ^ 2 + η ^ 2) : ℝ) : ℂ) * Z / (12 ^ 4 * 32 ^ 2) := by
    intro η hη
    have h1 := preIntegrand_eq_struckPhi S hD t hpdf hpp hgn hξ L η (hgs η)
    rw [struckInsertion_real S t.factorTerm L η (by exact hins) (by exact hres) sx sp sq sy
      (by rw [hprop, hprop]; exact m4) (by rw [hprop, hprop, hprop]; exact cvec_of_add m1 m2 m3)
      (by rw [hprop]; exact hs2) (by rw [hprop]; exact hk2), struckPhi_smul, hphi, hprop, hprop] at h1
    rw [eq_div_iff (by norm_num), mul_comm]
    exact h1
  -- the cut Jacobian
  have hJ : cutJacMinus t ℓ = LF.cutFactor k.minus * LF.cutFactor (P.minus - k.minus) *
      |(cutMat t).det|⁻¹ := by
    classical
    have huniv : (univ : Finset (Fin (cutReps (Γ := Γ)).length)) = {ib, ig} := by
      ext i; simpa using hrep i
    rw [cutJacMinus, huniv, prod_pair hbg, cutTerm_of_none t hhc, cutTerm_of_none t hhc, hhc, hib, hig]
    simp only [reduceCtorEq, ite_false]
    have e1 : (lineMomentum t.route t.kin.q b (freePartMinus t ℓ 0)).minus = P.minus - k.minus := by
      rw [← b2, ← hsm]
    have e2 : (lineMomentum t.route t.kin.q g (freePartMinus t ℓ 0)).minus = k.minus := g2.symm
    rw [e1, e2, mul_comm (LF.cutFactor (P.minus - k.minus))]
  have hval : ∀ η : ℝ, 0 < η → termEvalAt t ℓ η = ((2 * Real.pi : ℂ) ^ (4 * Γ.g.loops))⁻¹ *
      (cutJacMinus t ℓ : ℂ) *
        (((2 * (4 * Real.pi) ^ 2 * D / (D ^ 2 + η ^ 2) : ℝ) : ℂ) * Z / (12 ^ 4 * 32 ^ 2)) := by
    intro η hη
    rw [termEvalAt, LF.minusValue_of_isEmpty]
    simp only [hardMapMinus_of_none t hh, Complex.ofReal_one, one_mul]
    rw [hpre η hη]
  have hlim : Tendsto (fun η : ℝ => ((2 * Real.pi : ℂ) ^ (4 * Γ.g.loops))⁻¹ *
      (cutJacMinus t ℓ : ℂ) *
        (((2 * (4 * Real.pi) ^ 2 * D / (D ^ 2 + η ^ 2) : ℝ) : ℂ) * Z / (12 ^ 4 * 32 ^ 2)))
      (𝓝[>] 0) (𝓝 (((2 * Real.pi : ℂ) ^ (4 * Γ.g.loops))⁻¹ * (cutJacMinus t ℓ : ℂ) *
        (((2 * (4 * Real.pi) ^ 2 / D : ℝ) : ℂ) * Z / (12 ^ 4 * 32 ^ 2)))) :=
    ((((Complex.continuous_ofReal.tendsto _).comp (tendsto_virtuality hDne _)).mul_const _).div_const
      _).const_mul _
  have hZ' : Z = ha' P.plus + hb' P.plus * ((‖k.perp‖ ^ 2 / (2 * k.minus) : ℝ) : ℂ) := by
    rw [hZ, struckPhi_slash, hA, hB, ← hkp]
  have hfin : ((2 * Real.pi : ℂ) ^ (4 * Γ.g.loops))⁻¹ * (cutJacMinus t ℓ : ℂ) *
      (((2 * (4 * Real.pi) ^ 2 / D : ℝ) : ℂ) * Z / (12 ^ 4 * 32 ^ 2)) =
      ((2 * Real.pi : ℂ) ^ (4 * Γ.g.loops))⁻¹ * (|(cutMat t).det|⁻¹ : ℝ) *
        ((4 * Real.pi) ^ 2 / (12 ^ 4 * 32 ^ 2)) *
        LF.struckRealK ha' hb' P.minus k.minus P.perp k.perp := by
    rw [LF.struckRealK, ← hPp, ← hZ', hJ, hPp, ← hDval]
    push_cast
    ring
  rw [← hfin]
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with η hη
  exact (hval η hη).symm

end GE

end DISFact
