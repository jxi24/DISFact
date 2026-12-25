import DISFact.Assembly.WitnessStruckTarget
import DISFact.Assembly.WitnessStruckCancel

/-!
# The three cuts of `T_{T}Γ` for the struck line, in the evaluator [P5.V.d2] (B99 (A))

`tendsto_termEvalAt_target_real`: the real cut of the target-region term, with the hard cut line the quark's
[GE.E14n] and `k̂⁺` from [GE.E15m6]: `struckC` times `struckRealK`, the form of the exact graph. With
`tendsto_termEvalAt_target_left`, `_right` all three cuts of `T_{T}Γ` are linked to the kernels.
-/

namespace DISFact

namespace GE

open Finset Filter Topology Complex

variable {nf : ℕ} {Γ : CutGraph nf} {f : Fin nf} {T p q x y : Fin Γ.g.nV} {a b c g l r : Fin Γ.g.nH}

set_option maxHeartbeats 3200000 in
/-- **[P5.V.d2] The real cut of `T_{T}Γ` in the evaluator.** It holds for
every path of the photon momentum: the gluon's cut condition and the factors read the same `q̂` ([GE.E14u], B126 (B)). -/
theorem tendsto_termEvalAt_target_real (S : StruckGraph Γ f T p q x y a b c g l r) (hD : Γ.IsDIS)
    (t : Term Γ) {jg jt : Fin Γ.g.loops} (E : TargetTerm t T a b c g l r jt) (hres : ∀ h, t.res h = none)
    (B : StruckBasis t.route a g jg jt) (hlen : (solveLoops t).length = 2)
    (sx : Γ.side x = true) (sp : Γ.side p = true) (sq : Γ.side q = false) (sy : Γ.side y = false)
    (ℓ : LoopMomenta Γ) :
    let L := (hardMapMinus t 0 0 ℓ 0).1
    let P := t.factorTerm.propMom a L
    let k := t.factorTerm.propMom g L
    0 < k.minus → k.minus < P.minus → LF.struckRel P.minus k.minus P.perp k.perp ≠ 0 →
    k.plus = ‖k.perp‖ ^ 2 / (2 * k.minus) ∧ P.plus = LF.struckPlusReal P.minus k.minus P.perp k.perp ∧
    Tendsto (fun η => termEvalAt t ℓ η) (𝓝[>] 0) (𝓝 (struckC Γ * LF.struckRealK
      (fun _ => struckPhiP t L 0 T x y a c l r (DiracModel4.γ (cvec ⟨0, k.minus, k.perp⟩)))
      (fun _ => struckPhiP t L 0 T x y a c l r (DiracModel4.γ (cvec ⟨1, 0, 0⟩)))
      P.minus k.minus P.perp k.perp)) := by
  intro L P k h0 h1 hd
  set u := t.factorTerm with hu
  have two := B.two
  have ne := B.ne
  obtain ⟨hE, hdet⟩ := B.real S sx sp sq sy hlen
  haveI := hE
  have hdet0 : (cutMat t).det ≠ 0 := fun e => by rw [e, abs_zero] at hdet; exact zero_ne_one hdet
  have hl2 : (cutReps (Γ := Γ)).length = 2 := by
    rcases S.cutReps_real sx sp sq sy with h | h <;> rw [h] <;> rfl
  have hidx : ∃ ib ig : Fin (cutReps (Γ := Γ)).length, ib ≠ ig ∧ (∀ i, i = ib ∨ i = ig) ∧
      (cutReps (Γ := Γ)).get ib = b ∧ (cutReps (Γ := Γ)).get ig = g := by
    have i0 : 0 < (cutReps (Γ := Γ)).length := by rw [hl2]; exact two_pos
    have i1 : 1 < (cutReps (Γ := Γ)).length := by rw [hl2]; exact one_lt_two
    have hi : ∀ i : Fin (cutReps (Γ := Γ)).length, i = ⟨0, i0⟩ ∨ i = ⟨1, i1⟩ := by
      intro i
      have h2 : (i : ℕ) < 2 := hl2 ▸ i.2
      rcases Nat.lt_succ_iff_lt_or_eq.mp h2 with h3 | h3
      · exact .inl (Fin.ext (Nat.lt_one_iff.mp h3))
      · exact .inr (Fin.ext h3)
    have hne : (⟨0, i0⟩ : Fin (cutReps (Γ := Γ)).length) ≠ ⟨1, i1⟩ := fun e => by
      have := congrArg Fin.val e
      simp at this
    rcases S.cutReps_real sx sp sq sy with h | h
    · exact ⟨⟨0, i0⟩, ⟨1, i1⟩, hne, hi, by simp [h], by simp [h]⟩
    · exact ⟨⟨1, i1⟩, ⟨0, i0⟩, hne.symm, fun i => (hi i).symm, by simp [h], by simp [h]⟩
  obtain ⟨ib, ig, hbg, hrep, hib, hig⟩ := hidx
  -- coefficients of the loop quark
  have hbt : t.route.loopCoeff b jt = t.route.loopCoeff a jt := by
    have h := (S.coeffs t.route).1 jt
    rw [B.gt, add_zero] at h
    exact h.symm
  have hbt0 : (t.route.loopCoeff b jt : ℝ) ≠ 0 := by
    rw [hbt]
    rcases B.at' with h | h <;> rw [h] <;> norm_num
  have habsb : |(t.route.loopCoeff b jt : ℝ)| = 1 := by
    rw [hbt]
    rcases B.at' with h | h <;> rw [h] <;> norm_num
  have hpb : plusCoeff t jt b = t.route.loopCoeff b jt := plusCoeff_tgtSub t two ne E.lb
  have hpg : plusCoeff t jt g = 0 := by
    rw [plusCoeff_tgtSub t two ne E.lg, B.gt, Int.cast_zero]
  have hcut : hardCut t jt = some ib :=
    hardCut_eq_some t jt ib (by rw [hib, hpb]; exact hbt0) fun i' hne => by
      rcases hrep i' with h | h
      · exact absurd h hne
      · rw [h, hig]; exact ⟨hpg, B.gt⟩
  have hhc : hardCutOf t = some ib := by rw [hardCutOf, E.hard]; exact hcut
  have hcl : cutLoop t jt = true := by
    by_contra hc
    exact hE.false ⟨jt, by simpa using hc⟩
  have hM := hardMapMinus_of_some t E.hard hcut hib hcl ℓ 0
  dsimp only at hM
  set A := assembleMinusD t 0 0 ℓ 0 with hA
  set L0 := Function.update A jt ⟨0, (A jt).minus, (A jt).perp⟩ with hL0
  have hLg : L jg = A jg := by
    change (hardMapMinus t 0 0 ℓ 0).1 jg = A jg
    rw [hM]; exact Function.update_of_ne ne _ _
  have hLt : (L jt).plus = (‖(u.propMom b L0).perp‖ ^ 2 / (2 * (u.propMom b L0).minus) -
      (u.propMom b L0).plus) / (t.route.loopCoeff b jt : ℝ) := by
    change ((hardMapMinus t 0 0 ℓ 0).1 jt).plus = _
    rw [hM]; dsimp only; rw [Function.update_self, hpb]
  have comp : ∀ {h : Fin Γ.g.nH}, t.lsub h = tgtSub jt → ∀ L',
      (u.propMom h L').plus = t.route.loopCoeff h jg * (L' jg).plus + t.route.loopCoeff h jt * (L' jt).plus +
        t.route.qCoeff h * u.kin.q.plus ∧
      (u.propMom h L').minus = t.route.loopCoeff h jg * (L' jg).minus + t.route.qCoeff h * u.kin.q.minus ∧
      (u.propMom h L').perp = (t.route.loopCoeff h jg : ℝ) • (L' jg).perp +
        (t.route.qCoeff h : ℝ) • u.kin.q.perp := fun hs L' => propMom_tgtSub u two ne hs L'
  have hL0g : L0 jg = A jg := Function.update_of_ne ne _ _
  have hL0t : (L0 jt).plus = 0 := by rw [hL0, Function.update_self]
  -- the quark is on shell
  obtain ⟨b1, b2, b3⟩ := comp E.lb L
  obtain ⟨b1', b2', b3'⟩ := comp E.lb L0
  rw [hL0g] at b1' b2' b3'
  rw [hLg] at b1 b2 b3
  have hbm : (u.propMom b L).minus = (u.propMom b L0).minus := b2.trans b2'.symm
  have hbp : (u.propMom b L).perp = (u.propMom b L0).perp := b3.trans b3'.symm
  have hbon : (u.propMom b L).plus = ‖(u.propMom b L).perp‖ ^ 2 / (2 * (u.propMom b L).minus) := by
    rw [hbm, hbp, b1, hLt, mul_div_cancel₀ _ hbt0, b1', hL0t]
    ring
  -- the gluon is on shell
  obtain ⟨g1, g2, g3⟩ := comp E.lg L
  have hu2 : (univ : Finset (Fin Γ.g.loops)) = {jg, jt} := by
    ext j; simpa using two j
  have hge : lineMomentum t.route u.kin.q g A = k := by
    refine lc_ext ?_ ?_ ?_
    · refine Eq.trans ?_ g1.symm
      simp [lineMomentum, lcAdd, zlin, lcZsmul, hu2, sum_pair ne, B.gt, hLg]
    · refine Eq.trans ?_ g2.symm
      simp [lineMomentum, lcAdd, zlin, lcZsmul, hu2, sum_pair ne, B.gt, hLg]
    · refine Eq.trans ?_ g3.symm
      simp [lineMomentum, lcAdd, zlin, lcZsmul, hu2, sum_pair ne, B.gt, hLg]
  have hgon : k.plus = ‖k.perp‖ ^ 2 / (2 * k.minus) := by
    have h := lineMomentum_assembleMinusD_plus t 0 0 ℓ 0 (hlen.trans hl2.symm) hdet0 ig (by
      rw [hhc]; exact fun e => hbg (Option.some.inj e))
    have n2 : (lineMomentum t.route u.kin.q g (assembleMinusD t 0 0 ℓ 0)).minus =
        (lineMomentum t.route u.kin.q g (freePartMinus t ℓ 0)).minus := by
      simp [lineMomentum, lcAdd, zlin, lcZsmul, assembleMinusD, freePartMinus]
    have n3 : (lineMomentum t.route u.kin.q g (assembleMinusD t 0 0 ℓ 0)).perp =
        (lineMomentum t.route u.kin.q g (freePartMinus t ℓ 0)).perp := by
      simp [lineMomentum, lcAdd, zlin, lcZsmul, assembleMinusD, freePartMinus]
    rw [cutTerm_of_ne t hhc (Ne.symm hbg), ← hu, hig, cutTargetPlus, show u.route = t.route from rfl] at h
    simp only [mul_zero, zero_div, sub_zero, LF.onShellMinus, ← n2, ← n3] at h
    rw [← hA, hge] at h
    exact h
  -- conservation for the projected momenta
  have hlm : ∀ {h : Fin Γ.g.nH}, t.lsub h = tgtSub jt →
      u.propMom h L = lineMomentum t.route u.kin.q h ((tgtSub (Γ := Γ) jt).apply L) := by
    intro h hs
    have : u.lsub h = tgtSub jt := hs
    rw [Term.propMom, this]; rfl
  obtain ⟨m1, m2, m3, m4⟩ := S.momenta t.route u.kin.q ((tgtSub (Γ := Γ) jt).apply L)
  rw [← hlm E.la, ← hlm E.lb, ← hlm E.lg] at m1 m2 m3
  rw [← hlm E.la, ← hlm E.lc] at m4
  set s := u.propMom b L with hs
  have m1' : P.plus = s.plus + k.plus := m1
  have m2' : P.minus = s.minus + k.minus := m2
  have m3' : P.perp = s.perp + k.perp := m3
  have hsm : s.minus = P.minus - k.minus := by rw [m2', add_sub_cancel_right]
  have hsT : s.perp = P.perp - k.perp := by rw [m3', add_sub_cancel_right]
  have hs0 : 0 < s.minus := by rw [hsm]; exact sub_pos.mpr h1
  have hPp : P.plus = LF.struckPlusReal P.minus k.minus P.perp k.perp := by
    rw [m1', hbon, hgon, hsm, hsT, LF.struckPlusReal, add_comm]
  refine ⟨hgon, hPp, ?_⟩
  have onshell : ∀ v : LC, v.minus ≠ 0 → v.plus = ‖v.perp‖ ^ 2 / (2 * v.minus) → LC.dot v v = 0 := by
    intro v hv hvp
    simp only [LC.dot, hvp, real_inner_self_eq_norm_sq]
    field_simp
    ring
  have hs2 : LC.dot s s = 0 := onshell s hs0.ne' hbon
  have hk2 : LC.dot k k = 0 := onshell k h0.ne' hgon
  set D := LC.dot P P with hDdef
  have hDval : D = 2 * LF.struckPlusReal P.minus k.minus P.perp k.perp * P.minus - ‖P.perp‖ ^ 2 := by
    simp only [hDdef, LC.dot, real_inner_self_eq_norm_sq, ← hPp]
    ring
  have hP0 : 0 < P.minus := h0.trans h1
  have hDne : D ≠ 0 := by
    rw [hDval, LF.struck_virtuality h0.ne' (sub_pos.mpr h1).ne' hP0.ne']
    have : 0 < ‖LF.struckRel P.minus k.minus P.perp k.perp‖ := norm_pos_iff.mpr hd
    have : 0 < P.minus - k.minus := sub_pos.mpr h1
    positivity
  have hphi : ∀ η N, struckPhiP t L η T x y a c l r N = struckPhiP t L 0 T x y a c l r N := fun η N =>
    struckPhiP_congr (G := Γ.g) (s := Γ.side) (s' := Γ.side) S S rfl sx sy sx sy t t rfl rfl E.ins E.ins
      E.blob E.blob L L η 0 rfl rfl N
  set Z : ℂ := struckPhiP t L 0 T x y a c l r (DiracModel4.γ (cvec k)) with hZ
  have hpre : ∀ η : ℝ, preIntegrand t L η =
      ((2 * (4 * Real.pi) ^ 2 * D / (D ^ 2 + η ^ 2) : ℝ) : ℂ) * Z / (12 ^ 4 * 32 ^ 2) := by
    intro η
    have hgs : gluonScalar u L η (Γ.g.pair g) = gluonScalar u L η g := by
      refine gluonScalar_pair S _ L η ?_
      rw [hlm E.lg', hlm E.lg, lineMomentum_pair_neg]
      simp [LC.dot, lcNeg]
    have q1 := preIntegrand_eq_struckPhiP S hD t E.pdf E.pair E.gnum E.gauge L η hgs
    rw [struckInsertion_real S u L η (by exact E.ins) (by exact hres) sx sp sq sy m4
      (cvec_of_add m1' m2' m3') hs2 hk2, struckPhiP_smul, hphi] at q1
    rw [eq_div_iff (by norm_num), mul_comm]
    exact q1
  have hJ : cutJacMinus t ℓ = LF.cutFactor k.minus := by
    classical
    have huniv : (univ : Finset (Fin (cutReps (Γ := Γ)).length)) = {ib, ig} := by
      ext i; simpa using hrep i
    have e2 : (lineMomentum t.route u.kin.q g (freePartMinus t ℓ 0)).minus = k.minus := by
      rw [← hge, hA]
      simp [lineMomentum, lcAdd, zlin, lcZsmul, assembleMinusD, freePartMinus]
    rw [cutJacMinus, hdet, huniv, prod_pair hbg, cutTerm_of_ne t hhc (Ne.symm hbg), ← hu, hhc, hib, hig, e2]
    simp [hbg]
  have hw : (hardMapMinus t 0 0 ℓ 0).2 = LF.cutFactor (P.minus - k.minus) := by
    rw [hM]
    dsimp only
    rw [← hbm, hpb, habsb, hsm, LF.cutFactor, ite_eq_left (sub_pos.mpr h1), ite_eq_left (sub_pos.mpr h1),
      abs_of_pos (sub_pos.mpr h1)]
    ring
  have hval : ∀ η : ℝ, termEvalAt t ℓ η = ((2 * Real.pi : ℂ) ^ (4 * Γ.g.loops))⁻¹ *
      (LF.cutFactor k.minus : ℂ) * ((LF.cutFactor (P.minus - k.minus) : ℂ) *
        (((2 * (4 * Real.pi) ^ 2 * D / (D ^ 2 + η ^ 2) : ℝ) : ℂ) * Z / (12 ^ 4 * 32 ^ 2))) := by
    intro η
    rw [termEvalAt, LF.minusValue_of_isEmpty, hJ, hw]
    rw [show (hardMapMinus t 0 0 ℓ 0).1 = L from rfl, hpre η]
  have hlim : Tendsto (fun η : ℝ => ((2 * Real.pi : ℂ) ^ (4 * Γ.g.loops))⁻¹ *
      (LF.cutFactor k.minus : ℂ) * ((LF.cutFactor (P.minus - k.minus) : ℂ) *
        (((2 * (4 * Real.pi) ^ 2 * D / (D ^ 2 + η ^ 2) : ℝ) : ℂ) * Z / (12 ^ 4 * 32 ^ 2))))
      (𝓝[>] 0) (𝓝 (((2 * Real.pi : ℂ) ^ (4 * Γ.g.loops))⁻¹ *
      (LF.cutFactor k.minus : ℂ) * ((LF.cutFactor (P.minus - k.minus) : ℂ) *
        (((2 * (4 * Real.pi) ^ 2 / D : ℝ) : ℂ) * Z / (12 ^ 4 * 32 ^ 2))))) :=
    (((((Complex.continuous_ofReal.tendsto _).comp (tendsto_virtuality hDne _)).mul_const _).div_const
      _).const_mul _).const_mul _
  have hZ' : Z = struckPhiP t L 0 T x y a c l r (DiracModel4.γ (cvec ⟨0, k.minus, k.perp⟩)) +
      struckPhiP t L 0 T x y a c l r (DiracModel4.γ (cvec ⟨1, 0, 0⟩)) *
        ((‖k.perp‖ ^ 2 / (2 * k.minus) : ℝ) : ℂ) := by
    rw [hZ, struckPhiP_slash, ← hgon]
  have hfin : ((2 * Real.pi : ℂ) ^ (4 * Γ.g.loops))⁻¹ *
      (LF.cutFactor k.minus : ℂ) * ((LF.cutFactor (P.minus - k.minus) : ℂ) *
        (((2 * (4 * Real.pi) ^ 2 / D : ℝ) : ℂ) * Z / (12 ^ 4 * 32 ^ 2))) =
      struckC Γ * LF.struckRealK
      (fun _ => struckPhiP t L 0 T x y a c l r (DiracModel4.γ (cvec ⟨0, k.minus, k.perp⟩)))
      (fun _ => struckPhiP t L 0 T x y a c l r (DiracModel4.γ (cvec ⟨1, 0, 0⟩)))
      P.minus k.minus P.perp k.perp := by
    rw [LF.struckRealK, struckC, ← hZ', ← hDval]
    push_cast
    ring
  rw [← hfin]
  exact hlim.congr fun η => (hval η).symm

end GE

end DISFact
