import DISFact.Assembly.WitnessStruckApprox

/-!
# The three cuts of `T_{T}Γ` for the struck line, bounded together [P5.V.d2]

`norm_struck_target_cuts_le`: as `norm_struck_three_cuts_le`, for terms with the data `TargetTerm`. It holds for
every path of the photon momentum, since the cut conditions and the factors read one `q̂` (B126 (B)).
-/

namespace DISFact

namespace GE

open Finset Filter Topology Complex

variable {nf : ℕ} {Γ : CutGraph nf} {f : Fin nf} {T p q x y : Fin Γ.g.nV} {a b c g l r : Fin Γ.g.nH}

/-- **[P5.V.d2]** The hard map [GE.E15m6] keeps the minus and transverse coordinates. -/
theorem hardMapMinus_minus_perp (t : Term Γ) (ℓ : LoopMomenta Γ) (m : FreeLoop t → ℝ) (j : Fin Γ.g.loops) :
    ((hardMapMinus t 0 0 ℓ m).1 j).minus = (ℓ j).1 ∧ ((hardMapMinus t 0 0 ℓ m).1 j).perp = (ℓ j).2 := by
  unfold hardMapMinus
  dsimp only
  split
  · exact ⟨rfl, rfl⟩
  · rename_i k _
    split
    · exact ⟨rfl, rfl⟩
    · dsimp only
      by_cases h : j = k
      · subst h; rw [Function.update_self]; exact ⟨rfl, rfl⟩
      · rw [Function.update_of_ne h]; exact ⟨rfl, rfl⟩

/-- **[P5.V.d2]** The minus and transverse components of a projected line in the coordinates. -/
theorem propMom_target_minus_perp (t : Term Γ) {jg jt : Fin Γ.g.loops} (B : StruckBasis t.route a g jg jt)
    {h : Fin Γ.g.nH} (hs : t.lsub h = tgtSub jt) (ℓ : LoopMomenta Γ) (m : FreeLoop t → ℝ) :
    (t.factorTerm.propMom h (hardMapMinus t 0 0 ℓ m).1).minus =
        t.route.loopCoeff h jg * (ℓ jg).1 + t.route.qCoeff h * t.factorTerm.kin.q.minus ∧
      (t.factorTerm.propMom h (hardMapMinus t 0 0 ℓ m).1).perp =
        (t.route.loopCoeff h jg : ℝ) • (ℓ jg).2 + (t.route.qCoeff h : ℝ) • t.factorTerm.kin.q.perp := by
  obtain ⟨-, h2, h3⟩ := propMom_tgtSub t.factorTerm B.two B.ne (h := h) hs (hardMapMinus t 0 0 ℓ m).1
  obtain ⟨e2, e3⟩ := hardMapMinus_minus_perp t ℓ m jg
  exact ⟨by rw [h2, e2]; rfl, by rw [h3, e3]; rfl⟩

/-- **[P5.V.d2]** On two cuts with the same `P̂⁺` the target legs carry the same exact momenta. -/
theorem target_legs_eq {G : FGraph nf} {s s' : Fin G.nV → Bool} {T p q x y : Fin G.nV} {a b c g l r : Fin G.nH}
    (S : StruckGraph (⟨G, s⟩ : CutGraph nf) f T p q x y a b c g l r)
    (t : Term (⟨G, s⟩ : CutGraph nf)) (t' : Term (⟨G, s'⟩ : CutGraph nf)) {jg jt : Fin G.loops}
    (E : TargetTerm t T a b c g l r jt) (E' : TargetTerm t' T a b c g l r jt)
    (B : StruckBasis t.route a g jg jt) (B' : StruckBasis t'.route a g jg jt) (hk : t'.kin = t.kin)
    (hlp : t'.leadingPower = t.leadingPower) (hc : t'.route.loopCoeff = t.route.loopCoeff)
    (hq : t'.route.qCoeff = t.route.qCoeff) (ℓ : LoopMomenta (⟨G, s⟩ : CutGraph nf))
    (hP : (t'.factorTerm.propMom a (hardMapMinus t' 0 0 ℓ 0).1).plus =
      (t.factorTerm.propMom a (hardMapMinus t 0 0 ℓ 0).1).plus) :
    t'.vertexMom l (hardMapMinus t' 0 0 ℓ 0).1 = t.vertexMom l (hardMapMinus t 0 0 ℓ 0).1 ∧
      t'.vertexMom (G.pair r) (hardMapMinus t' 0 0 ℓ 0).1 =
        t.vertexMom (G.pair r) (hardMapMinus t 0 0 ℓ 0).1 := by
  set L := (hardMapMinus t 0 0 ℓ 0).1 with hL
  set L' := (hardMapMinus t' 0 0 ℓ 0).1 with hL'
  have hfk : t'.factorTerm.kin = t.factorTerm.kin := by simp only [Term.factorTerm, hk, hlp]
  have hcc : ∀ h j, t'.route.loopCoeff h j = t.route.loopCoeff h j := fun h j => congrFun (congrFun hc h) j
  have hqq : ∀ h, t'.route.qCoeff h = t.route.qCoeff h := fun h => congrFun hq h
  have at0 : (t.route.loopCoeff a jt : ℝ) ≠ 0 := by
    rcases B.at' with h | h <;> rw [h] <;> norm_num
  have p1 : (t.factorTerm.propMom a L).plus = t.route.loopCoeff a jg * (L jg).plus +
      t.route.loopCoeff a jt * (L jt).plus + t.route.qCoeff a * t.factorTerm.kin.q.plus :=
    (propMom_tgtSub t.factorTerm B.two B.ne (h := a) E.la L).1
  have p2 : (t'.factorTerm.propMom a L').plus = t'.route.loopCoeff a jg * (L' jg).plus +
      t'.route.loopCoeff a jt * (L' jt).plus + t'.route.qCoeff a * t'.factorTerm.kin.q.plus :=
    (propMom_tgtSub t'.factorTerm B'.two B'.ne (h := a) E'.la L').1
  rw [p1, p2, hcc, hcc, hqq, hfk, B.ag, Int.cast_zero, zero_mul, zero_mul, zero_add, zero_add] at hP
  have hpl : (L' jt).plus = (L jt).plus := mul_left_cancel₀ at0 (add_right_cancel hP)
  have m1 := hardMapMinus_minus_perp t ℓ 0 jt
  have m2 := hardMapMinus_minus_perp t' ℓ 0 jt
  have hj : L' jt = L jt := lc_ext hpl (m2.1.trans m1.1.symm) (m2.2.trans m1.2.symm)
  obtain ⟨c1, c2⟩ := S.leg_coeffs t.route
  have c3 : t.route.loopCoeff r = t.route.loopCoeff a := c2.trans (funext (S.coeffs t.route).2.2.1)
  have key : ∀ h, G.vtx h = T → t.route.loopCoeff h jg = 0 → t'.vertexMom h L' = t.vertexMom h L := by
    intro h hh h0
    have v1 : t.vsub (G.vtx h) = MomSub.id _ := by rw [hh]; exact E.vT
    have v2 : t'.vsub (G.vtx h) = MomSub.id _ := by rw [hh]; exact E'.vT
    have e1 : t.vertexMom h L = lineMomentum t.route t.kin.q h L := by
      change lineMomentum t.route t.kin.q h ((t.vsub (G.vtx h)).apply L) = _
      rw [v1, MomSub.id_apply]
    have e2 : t'.vertexMom h L' = lineMomentum t'.route t'.kin.q h L' := by
      change lineMomentum t'.route t'.kin.q h ((t'.vsub (G.vtx h)).apply L') = _
      rw [v2, MomSub.id_apply]
    have z : zlin (t'.route.loopCoeff h) L' = zlin (t.route.loopCoeff h) L := by
      unfold zlin
      congr 1 <;> refine Finset.sum_congr rfl fun j _ => ?_ <;> rw [hcc] <;>
        rcases B.two j with e | e <;> rw [e]
      all_goals first
        | rw [hj]
        | rw [h0, Int.cast_zero, zero_mul, zero_mul]
        | rw [h0, Int.cast_zero, zero_smul, zero_smul]
    rw [e1, e2]
    unfold lineMomentum
    rw [z, hqq, hk]
  refine ⟨key l S.lT (by rw [c1]; exact B.ag), key (G.pair r) S.rT ?_⟩
  have h1 : t.route.loopCoeff (G.pair r) = -t.route.loopCoeff r := t.route.pair_loop r
  rw [h1, Pi.neg_apply, c3, B.ag, neg_zero]

/-- **[P5.V.d2]** The residue rules do not change the data of `T_{T}Γ`. -/
theorem TargetTerm.withRes {t : Term Γ} {jt : Fin Γ.g.loops} (E : TargetTerm t T a b c g l r jt)
    (ρ : Fin Γ.g.nH → Option (LineRes Γ)) : TargetTerm (t.withRes ρ) T a b c g l r jt :=
  ⟨E.pdf, E.pair, E.gnum, E.gauge, E.ins, E.la, E.lb, E.lc, E.lg, E.lg', E.vT, E.blob, E.hard⟩

/-- **[P5.V.d2]** The common value of a virtual cut of `T_{T}Γ` before its rays. -/
noncomputable def struckTgtVirt (t : Term Γ) (T x y : Fin Γ.g.nV) (a c g l r : Fin Γ.g.nH) (ℓ : LoopMomenta Γ)
    (σ : ℝ) : ℂ :=
  let L := (hardMapMinus t 0 0 ℓ 0).1
  let P := t.factorTerm.propMom a L
  let k := t.factorTerm.propMom g L
  struckC Γ * LF.struckVirtK (struckPhiP t L 0 T x y a c l r (DiracModel4.γ (cvec ⟨0, k.minus, k.perp⟩)))
    (struckPhiP t L 0 T x y a c l r (DiracModel4.γ (cvec ⟨1, 0, 0⟩))) P.minus k.minus P.perp k.perp
    (if 0 < σ then LF.struckLoopPlus P.minus k.minus P.perp k.perp else ‖k.perp‖ ^ 2 / (2 * k.minus))

set_option maxHeartbeats 1600000 in
/-- **[P5.V.d2] [GE.14r] for `T_{T}Γ` on the cut with the loop left**, and `P̂` is on shell there. -/
theorem struckEval_target_left (S : StruckGraph Γ f T p q x y a b c g l r) (hD : Γ.IsDIS) (t : Term Γ)
    {jg jt : Fin Γ.g.loops} (E : TargetTerm t T a b c g l r jt) (B : StruckBasis t.route a g jg jt)
    (hg2 : Γ.g.gPower = 2) (hct : hasCt (Γ := Γ) = false) (hpct : t.pdfCt = none)
    (sx : Γ.side x = true) (sp : Γ.side p = true) (sq : Γ.side q = true) (sy : Γ.side y = false)
    (ℓ : LoopMomenta Γ) :
    let L := (hardMapMinus t 0 0 ℓ 0).1
    let P := t.factorTerm.propMom a L
    let k := t.factorTerm.propMom g L
    0 < k.minus → k.minus < P.minus → LF.struckRel P.minus k.minus P.perp k.perp ≠ 0 →
    P.plus = ‖P.perp‖ ^ 2 / (2 * P.minus) ∧
    struckEval t ℓ + struckRays t c a b g ℓ = struckTgtVirt t T x y a c g l r ℓ (t.route.loopCoeff g jg) := by
  intro L P k h0 h1 hd
  have hn := S.nodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true,
    List.nodup_nil, and_true] at hn
  obtain ⟨-, ⟨npq, npx, -⟩, ⟨nqx, -⟩, -⟩ := hn
  have nab : a ≠ b := fun e => npx (by rw [← S.legs.Vp.vo, ← e, S.ax])
  have nac : a ≠ c := fun e => nqx (by rw [← S.legs.Vq.vo, ← e, S.ax])
  have nbc : b ≠ c := fun e => npq (by rw [← S.legs.Vp.vo, e, S.legs.Vq.vo])
  obtain ⟨-, -, h3, h4⟩ := S.coeffs t.route
  have R := B.route S (funext h3) (S.cutReps_left sx sp sq sy)
  set t' := t.withRes (struckRules c a b g) with ht'
  have ra : t'.res a = some .prop := by simp [t', Term.withRes, struckRules, nac]
  have rb : t'.res b = some (.num g) := by simp [t', Term.withRes, struckRules, nab.symm, nbc]
  have rc : t'.res c = some .cut := by simp [t', Term.withRes, struckRules]
  have hse : struckSE t = some t' := struckSE_struck S t hg2 (z := c) (w := a) (.inl ⟨rfl, rfl⟩)
    (by rw [S.isCut_c]; simp [sx, sp, sq, sy]) (by rw [S.isCut_a]; simp [sx, sp, sq, sy])
    (by rw [S.isCut_b]; simp [sp, sq]) h4.symm (funext h3).symm (R.loopCoeff_ne S (funext h3))
  have E' : TargetTerm t' T a b c g l r jt := E.withRes _
  have hon := (tendsto_termEvalAt_target_of_insertion S hD t' E' B sx sy (R.withRes _) E'.lc
    ⟨funext h3, h4⟩ ℓ (2 * I * (4 * Real.pi) ^ 2) (ς := 1) (.inl rfl) (by
      intro η L
      rw [struckInsertion_left S t'.factorTerm L η (by exact E'.ins) (by exact ra) (by exact rb)
        (by exact rc) sx sp sq sy]
      congr 3 <;> · push_cast; ring) h0 h1 hd).1
  refine ⟨hon, ?_⟩
  have hlim := (tendsto_termEvalAt_target_left S hD t' E' B ra rb rc sx sp sq sy ℓ h0 h1 hd).limUnder_eq
  have hphi : ∀ N, struckPhiP t' (hardMapMinus t' 0 0 ℓ 0).1 0 T x y a c l r N =
      struckPhiP t L 0 T x y a c l r N := fun N =>
    struckPhiP_congr (G := Γ.g) (s := Γ.side) (s' := Γ.side) S S rfl sx sy sx sy t' t rfl rfl E.ins E.ins
      E.blob E.blob _ L 0 0 rfl rfl N
  unfold struckEval
  simp only [hse]
  rw [ite_eq_right (by
    intro hc
    simp [hpct, E.pdf, hct, E.gauge] at hc)]
  rw [hlim]
  simp only [hphi]
  change (1 / 2 : ℂ) * (_ - _) + (1 / 2 : ℂ) * _ = _
  rw [mul_sub]
  refine (sub_add_cancel _ _).trans ?_
  change (1 / 2 : ℂ) * (struckC Γ * (2 * _)) = struckC Γ * _
  rw [mul_left_comm, ← mul_assoc (1 / 2 : ℂ) 2, one_div, inv_mul_cancel₀ (two_ne_zero), one_mul]
  rfl

set_option maxHeartbeats 1600000 in
/-- **[P5.V.d2] [GE.14r] for `T_{T}Γ` on the cut with the loop right**, and `P̂` is on shell there. -/
theorem struckEval_target_right (S : StruckGraph Γ f T p q x y a b c g l r) (hD : Γ.IsDIS) (t : Term Γ)
    {jg jt : Fin Γ.g.loops} (E : TargetTerm t T a b c g l r jt) (B : StruckBasis t.route a g jg jt)
    (hg2 : Γ.g.gPower = 2) (hct : hasCt (Γ := Γ) = false) (hpct : t.pdfCt = none)
    (sx : Γ.side x = true) (sp : Γ.side p = false) (sq : Γ.side q = false) (sy : Γ.side y = false)
    (ℓ : LoopMomenta Γ) :
    let L := (hardMapMinus t 0 0 ℓ 0).1
    let P := t.factorTerm.propMom a L
    let k := t.factorTerm.propMom g L
    0 < k.minus → k.minus < P.minus → LF.struckRel P.minus k.minus P.perp k.perp ≠ 0 →
    P.plus = ‖P.perp‖ ^ 2 / (2 * P.minus) ∧
    struckEval t ℓ + struckRays t a c b g ℓ = struckTgtVirt t T x y a c g l r ℓ (-t.route.loopCoeff g jg) := by
  intro L P k h0 h1 hd
  have hn := S.nodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true,
    List.nodup_nil, and_true] at hn
  obtain ⟨-, ⟨npq, npx, -⟩, ⟨nqx, -⟩, -⟩ := hn
  have nab : a ≠ b := fun e => npx (by rw [← S.legs.Vp.vo, ← e, S.ax])
  have nac : a ≠ c := fun e => nqx (by rw [← S.legs.Vq.vo, ← e, S.ax])
  have nbc : b ≠ c := fun e => npq (by rw [← S.legs.Vp.vo, e, S.legs.Vq.vo])
  obtain ⟨-, -, h3, h4⟩ := S.coeffs t.route
  have R := B.route S (e := a) rfl (S.cutReps_right sx sp sq sy)
  set t' := t.withRes (struckRules a c b g) with ht'
  have ra : t'.res a = some .cut := by simp [t', Term.withRes, struckRules]
  have rb : t'.res b = some (.num g) := by simp [t', Term.withRes, struckRules, nab.symm, nbc]
  have rc : t'.res c = some .prop := by simp [t', Term.withRes, struckRules, nac.symm]
  have hse : struckSE t = some t' := struckSE_struck S t hg2 (z := a) (w := c) (.inr ⟨rfl, rfl⟩)
    (by rw [S.isCut_a]; simp [sx, sp, sq, sy]) (by rw [S.isCut_c]; simp [sx, sp, sq, sy])
    (by rw [S.isCut_b]; simp [sp, sq]) h4.symm (funext h3).symm (R.loopCoeff_ne S rfl)
  have E' : TargetTerm t' T a b c g l r jt := E.withRes _
  have hon := (tendsto_termEvalAt_target_of_insertion S hD t' E' B sx sy (R.withRes _) E'.la
    ⟨rfl, rfl⟩ ℓ (-(2 * I) * (4 * Real.pi) ^ 2) (ς := -1) (.inr rfl) (by
      intro η L
      rw [struckInsertion_right S t'.factorTerm L η (by exact E'.ins) (by exact ra) (by exact rb)
        (by exact rc) sx sp sq sy]
      congr 3 <;> · push_cast; ring) h0 h1 hd).1
  refine ⟨hon, ?_⟩
  have hlim := (tendsto_termEvalAt_target_right S hD t' E' B ra rb rc sx sp sq sy ℓ h0 h1 hd).limUnder_eq
  have hphi : ∀ N, struckPhiP t' (hardMapMinus t' 0 0 ℓ 0).1 0 T x y a c l r N =
      struckPhiP t L 0 T x y a c l r N := fun N =>
    struckPhiP_congr (G := Γ.g) (s := Γ.side) (s' := Γ.side) S S rfl sx sy sx sy t' t rfl rfl E.ins E.ins
      E.blob E.blob _ L 0 0 rfl rfl N
  unfold struckEval
  simp only [hse]
  rw [ite_eq_right (by
    intro hc
    simp [hpct, E.pdf, hct, E.gauge] at hc)]
  rw [hlim]
  simp only [hphi]
  change (1 / 2 : ℂ) * (_ - _) + (1 / 2 : ℂ) * _ = _
  rw [mul_sub]
  refine (sub_add_cancel _ _).trans ?_
  change (1 / 2 : ℂ) * (struckC Γ * (2 * _)) = struckC Γ * _
  rw [mul_left_comm, ← mul_assoc (1 / 2 : ℂ) 2, one_div, inv_mul_cancel₀ (two_ne_zero), one_mul]
  rfl

set_option maxHeartbeats 3200000 in
/-- **[P5.V.d2] The three cuts of `T_{T}Γ`, in the evaluator.** `t₀`, `t₁`, `t₂` are the approximated terms on the real cut
and on the cuts with the loop left and right. It holds for every labelling, also when
the photon momentum runs through the gluon (B126 (B)). `hL` is the only analytic input, as in `norm_struck_three_cuts_le`. -/
theorem norm_struck_target_cuts_le {G : FGraph nf} {s₀ s₁ s₂ : Fin G.nV → Bool} {T p q x y : Fin G.nV}
    {a b c g l r : Fin G.nH} (S₀ : StruckGraph (⟨G, s₀⟩ : CutGraph nf) f T p q x y a b c g l r)
    (S₁ : StruckGraph (⟨G, s₁⟩ : CutGraph nf) f T p q x y a b c g l r)
    (S₂ : StruckGraph (⟨G, s₂⟩ : CutGraph nf) f T p q x y a b c g l r)
    (hD₀ : (⟨G, s₀⟩ : CutGraph nf).IsDIS) (hD₁ : (⟨G, s₁⟩ : CutGraph nf).IsDIS)
    (hD₂ : (⟨G, s₂⟩ : CutGraph nf).IsDIS)
    (σ₀ : s₀ x = true ∧ s₀ p = true ∧ s₀ q = false ∧ s₀ y = false)
    (σ₁ : s₁ x = true ∧ s₁ p = true ∧ s₁ q = true ∧ s₁ y = false)
    (σ₂ : s₂ x = true ∧ s₂ p = false ∧ s₂ q = false ∧ s₂ y = false)
    (t₀ : Term (⟨G, s₀⟩ : CutGraph nf)) (t₁ : Term (⟨G, s₁⟩ : CutGraph nf))
    (t₂ : Term (⟨G, s₂⟩ : CutGraph nf)) {jg jt : Fin G.loops} (E₀ : TargetTerm t₀ T a b c g l r jt)
    (E₁ : TargetTerm t₁ T a b c g l r jt) (E₂ : TargetTerm t₂ T a b c g l r jt) (hres : ∀ h, t₀.res h = none)
    (hk₁ : t₁.kin = t₀.kin) (hk₂ : t₂.kin = t₀.kin) (hp₁ : t₁.leadingPower = t₀.leadingPower)
    (hp₂ : t₂.leadingPower = t₀.leadingPower)
    (hc₁ : t₁.route.loopCoeff = t₀.route.loopCoeff) (hc₂ : t₂.route.loopCoeff = t₀.route.loopCoeff)
    (hq₁ : t₁.route.qCoeff = t₀.route.qCoeff) (hq₂ : t₂.route.qCoeff = t₀.route.qCoeff)
    (hg2 : G.gPower = 2) (hct₁ : hasCt (Γ := (⟨G, s₁⟩ : CutGraph nf)) = false)
    (hct₂ : hasCt (Γ := (⟨G, s₂⟩ : CutGraph nf)) = false)
    (hd₁ : t₁.pdfCt = none) (hd₂ : t₂.pdfCt = none)
    (B₀ : StruckBasis t₀.route a g jg jt) (hlen : (solveLoops t₀).length = 2)
    (ℓ : LoopMomenta (⟨G, s₀⟩ : CutGraph nf)) (M : ℝ) :
    let L := (hardMapMinus t₀ 0 0 ℓ 0).1
    let L₁ := (hardMapMinus t₁ 0 0 ℓ 0).1
    let P := t₀.factorTerm.propMom a L
    let k := t₀.factorTerm.propMom g L
    0 < k.minus → k.minus < P.minus → LF.struckRel P.minus k.minus P.perp k.perp ≠ 0 →
    ‖struckPhiP t₀ L 0 T x y a c l r (DiracModel4.γ (cvec k)) -
        struckPhiP t₁ L₁ 0 T x y a c l r (DiracModel4.γ (cvec k))‖ ≤
      M * |P.plus - ‖P.perp‖ ^ 2 / (2 * P.minus)| →
    ‖limUnder (𝓝[>] (0 : ℝ)) (fun η : ℝ => termEvalAt t₀ ℓ η) +
        (struckEval t₁ ℓ + struckRays t₁ c a b g ℓ) + (struckEval t₂ ℓ + struckRays t₂ a c b g ℓ)‖ ≤
      ‖struckC (⟨G, s₀⟩ : CutGraph nf)‖ * (Real.pi ^ 2 / (2 * P.minus * k.minus * (P.minus - k.minus)) *
        (2 * M + 2 * ‖struckPhiP t₁ L₁ 0 T x y a c l r (DiracModel4.γ (cvec ⟨1, 0, 0⟩))‖)) := by
  intro L L₁ P k h0 h1 hd hL
  obtain ⟨hkp, hPp, hreal⟩ := tendsto_termEvalAt_target_real S₀ hD₀ t₀ E₀ hres B₀ hlen σ₀.1 σ₀.2.1
    σ₀.2.2.1 σ₀.2.2.2 ℓ h0 h1 hd
  have B₁ : StruckBasis t₁.route a g jg jt := ⟨B₀.two, B₀.ne, by rw [hc₁]; exact B₀.gg,
    by rw [hc₁]; exact B₀.gt, by rw [hc₁]; exact B₀.ag, by rw [hc₁]; exact B₀.at'⟩
  have B₂ : StruckBasis t₂.route a g jg jt := ⟨B₀.two, B₀.ne, by rw [hc₂]; exact B₀.gg,
    by rw [hc₂]; exact B₀.gt, by rw [hc₂]; exact B₀.ag, by rw [hc₂]; exact B₀.at'⟩
  have f₁ : t₁.factorTerm.kin = t₀.factorTerm.kin := by simp only [Term.factorTerm, hk₁, hp₁]
  have f₂ : t₂.factorTerm.kin = t₀.factorTerm.kin := by simp only [Term.factorTerm, hk₂, hp₂]
  have comp₁ : ∀ {h}, t₀.lsub h = tgtSub jt → t₁.lsub h = tgtSub jt →
      (t₁.factorTerm.propMom h L₁).minus = (t₀.factorTerm.propMom h L).minus ∧
      (t₁.factorTerm.propMom h L₁).perp = (t₀.factorTerm.propMom h L).perp := by
    intro h e₀ e₁
    have u := propMom_target_minus_perp t₁ B₁ e₁ ℓ 0
    have v := propMom_target_minus_perp t₀ B₀ e₀ ℓ 0
    exact ⟨u.1.trans (Eq.trans (by rw [hc₁, hq₁, f₁]) v.1.symm),
      u.2.trans (Eq.trans (by rw [hc₁, hq₁, f₁]) v.2.symm)⟩
  have comp₂ : ∀ {h}, t₀.lsub h = tgtSub jt → t₂.lsub h = tgtSub jt →
      (t₂.factorTerm.propMom h (hardMapMinus t₂ 0 0 ℓ 0).1).minus = (t₀.factorTerm.propMom h L).minus ∧
      (t₂.factorTerm.propMom h (hardMapMinus t₂ 0 0 ℓ 0).1).perp = (t₀.factorTerm.propMom h L).perp := by
    intro h e₀ e₁
    have u := propMom_target_minus_perp t₂ B₂ e₁ ℓ 0
    have v := propMom_target_minus_perp t₀ B₀ e₀ ℓ 0
    exact ⟨u.1.trans (Eq.trans (by rw [hc₂, hq₂, f₂]) v.1.symm),
      u.2.trans (Eq.trans (by rw [hc₂, hq₂, f₂]) v.2.symm)⟩
  obtain ⟨a1, a2⟩ := comp₁ E₀.la E₁.la
  obtain ⟨g1, g2⟩ := comp₁ E₀.lg E₁.lg
  obtain ⟨a3, a4⟩ := comp₂ E₀.la E₂.la
  obtain ⟨g3, g4⟩ := comp₂ E₀.lg E₂.lg
  obtain ⟨o₁, w₁⟩ := struckEval_target_left S₁ hD₁ t₁ E₁ B₁ hg2 hct₁ hd₁ σ₁.1 σ₁.2.1 σ₁.2.2.1 σ₁.2.2.2 ℓ
    (g1 ▸ h0) (g1 ▸ a1 ▸ h1) (g1 ▸ a1 ▸ g2 ▸ a2 ▸ hd)
  obtain ⟨o₂, w₂⟩ := struckEval_target_right S₂ hD₂ t₂ E₂ B₂ hg2 hct₂ hd₂ σ₂.1 σ₂.2.1 σ₂.2.2.1 σ₂.2.2.2 ℓ
    (g3 ▸ h0) (g3 ▸ a3 ▸ h1) (g3 ▸ a3 ▸ g4 ▸ a4 ▸ hd)
  have hplus : (t₂.factorTerm.propMom a (hardMapMinus t₂ 0 0 ℓ 0).1).plus =
      (t₁.factorTerm.propMom a (hardMapMinus t₁ 0 0 ℓ 0).1).plus :=
    o₂.trans (Eq.trans (by rw [a3, a4, a1, a2]) o₁.symm)
  have hlegs := target_legs_eq S₁ t₁ t₂ E₁ E₂ B₁ B₂ (hk₂.trans hk₁.symm) (hp₂.trans hp₁.symm)
    (hc₂.trans hc₁.symm) (hq₂.trans hq₁.symm) ℓ hplus
  have hphi : ∀ N, struckPhiP t₂ (hardMapMinus t₂ 0 0 ℓ 0).1 0 T x y a c l r N =
      struckPhiP t₁ L₁ 0 T x y a c l r N := fun N =>
    struckPhiP_congr S₂ S₁ (disPrefactor_congr S₂ S₁ σ₂.1 σ₂.2.2.2
      (fun h => by rw [σ₂.2.2.1] at h; cases h) σ₁.1 σ₁.2.2.2 fun _ => σ₁.2.1)
      σ₂.1 σ₂.2.2.2 σ₁.1 σ₁.2.2.2 t₂ t₁ (hk₂.trans hk₁.symm) (hp₂.trans hp₁.symm)
      E₂.ins E₁.ins E₂.blob E₁.blob _ _ 0 0 hlegs.1 hlegs.2 N
  set A := struckPhiP t₁ L₁ 0 T x y a c l r (DiracModel4.γ (cvec ⟨0, k.minus, k.perp⟩)) with hA
  set C := struckPhiP t₁ L₁ 0 T x y a c l r (DiracModel4.γ (cvec ⟨1, 0, 0⟩)) with hC
  have x₁ : struckTgtVirt t₁ T x y a c g l r ℓ (t₁.route.loopCoeff g jg) = struckC (⟨G, s₀⟩ : CutGraph nf) *
      LF.struckVirtK A C P.minus k.minus P.perp k.perp
        (if 0 < (t₁.route.loopCoeff g jg : ℝ) then LF.struckLoopPlus P.minus k.minus P.perp k.perp
          else ‖k.perp‖ ^ 2 / (2 * k.minus)) := by
    unfold struckTgtVirt
    dsimp only
    rw [show (hardMapMinus t₁ 0 0 ℓ 0).1 = L₁ from rfl, a1, a2, g1, g2]
    rfl
  have x₂ : struckTgtVirt t₂ T x y a c g l r ℓ (-t₂.route.loopCoeff g jg) = struckC (⟨G, s₀⟩ : CutGraph nf) *
      LF.struckVirtK A C P.minus k.minus P.perp k.perp
        (if 0 < (-t₂.route.loopCoeff g jg : ℝ) then LF.struckLoopPlus P.minus k.minus P.perp k.perp
          else ‖k.perp‖ ^ 2 / (2 * k.minus)) := by
    unfold struckTgtVirt
    dsimp only
    rw [hphi, hphi, a3, a4, g3, g4]
    rfl
  have pole : ∀ (Q : Prop) [Decidable Q], (if Q then LF.struckLoopPlus P.minus k.minus P.perp k.perp
      else ‖k.perp‖ ^ 2 / (2 * k.minus)) = LF.struckLoopPlus P.minus k.minus P.perp k.perp ∨
      (if Q then LF.struckLoopPlus P.minus k.minus P.perp k.perp
      else ‖k.perp‖ ^ 2 / (2 * k.minus)) = ‖k.perp‖ ^ 2 / (2 * k.minus) := by
    intro Q _
    split_ifs
    exacts [.inl rfl, .inr rfl]
  have hb := LF.norm_struckCuts_le (M := M)
    (fun _ => struckPhiP t₀ L 0 T x y a c l r (DiracModel4.γ (cvec ⟨0, k.minus, k.perp⟩)))
    (fun _ => struckPhiP t₀ L 0 T x y a c l r (DiracModel4.γ (cvec ⟨1, 0, 0⟩))) h0 h1 hd A C
    (pole (0 < (t₁.route.loopCoeff g jg : ℝ))) (pole (0 < (-t₂.route.loopCoeff g jg : ℝ))) (by
      rw [← hPp, ← hkp, hA, hC, ← struckPhiP_slash, ← struckPhiP_slash]
      exact hL)
  rw [hreal.limUnder_eq, w₁, w₂, x₁, x₂, ← mul_add, ← mul_add, norm_mul]
  exact mul_le_mul_of_nonneg_left hb (norm_nonneg _)

end GE

end DISFact
