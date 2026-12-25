import DISFact.Assembly.WitnessStruckRouting

/-!
# The three cuts of the struck line cancel in the evaluator [P5.V.d2] (B99 (A))

`norm_struck_three_cuts_le`: for the exact graph, `0 < l⁻ < P⁻` and `δ ≠ 0`, the real cut plus the two virtual cuts
[GE.14r] (before their ray subtractions) is bounded by `C/(P⁻ l⁻ (P⁻ − l⁻))` times the difference quotient of the
common functional in `P⁺`: the `1/δ²` of each cut cancels. All routing hypotheses are discharged from
`StruckBasis`, except the number of solve loops of the real cut (`StruckBasis.solveLoops_length`).
-/

namespace DISFact

namespace GE

open Finset Filter Topology Complex

variable {nf : ℕ} {Γ : CutGraph nf} {f : Fin nf} {T p q x y : Fin Γ.g.nV} {a b c g l r : Fin Γ.g.nH}

/-- **[P5.V.d2]** The data of an exact Feynman-gauge term without insertions. -/
structure ExactTerm (t : Term Γ) : Prop where
  pdf : t.kin.pdf = none
  pair : t.pairProj = []
  gnum : ∀ h, t.gnum h = .feynman
  gauge : t.kin.gaugeParam = 1
  ins : ∀ h, t.ins h = 1
  res : ∀ h, t.res h = none
  lsub : ∀ h, t.lsub h = MomSub.id Γ
  vsub : ∀ v, t.vsub v = MomSub.id Γ
  blob : t.blobMap = none
  lead : t.leadingPower = false
  hard : t.hardPlus = none

/-- **[P5.V.d2] The real cut with the routing hypotheses discharged.** -/
theorem tendsto_struck_real_basis (S : StruckGraph Γ f T p q x y a b c g l r) (hD : Γ.IsDIS)
    (t : Term Γ) (E : ExactTerm t) (sx : Γ.side x = true) (sp : Γ.side p = true)
    (sq : Γ.side q = false) (sy : Γ.side y = false) {jg jt : Fin Γ.g.loops}
    (B : StruckBasis t.route a g jg jt) (hlen : (solveLoops t).length = 2) (ℓ : LoopMomenta Γ) :
    let L := assembleMinusD t 0 0 ℓ 0
    let P := lineMomentum t.route t.kin.q a L
    let k := lineMomentum t.route t.kin.q g L
    0 < k.minus → k.minus < P.minus → LF.struckRel P.minus k.minus P.perp k.perp ≠ 0 →
    k.plus = ‖k.perp‖ ^ 2 / (2 * k.minus) ∧ P.plus = LF.struckPlusReal P.minus k.minus P.perp k.perp ∧
    Tendsto (fun η => termEvalAt t ℓ η) (𝓝[>] 0) (𝓝 (struckC Γ * LF.struckRealK
      (fun _ => struckPhi t L 0 T x y a c l r (DiracModel4.γ (cvec ⟨0, k.minus, k.perp⟩)))
      (fun _ => struckPhi t L 0 T x y a c l r (DiracModel4.γ (cvec ⟨1, 0, 0⟩)))
      P.minus k.minus P.perp k.perp)) := by
  intro L P k h0 h1 hd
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
  have hhc : hardCutOf t = none := by simp [hardCutOf, E.hard]
  have key := tendsto_termEvalAt_struck_real S hD t E.pdf E.pair E.gnum E.gauge E.ins E.res E.lsub
    E.hard E.lead sx sp sq sy (hlen.trans hl2.symm) hdet0 hbg hrep hib hig ℓ
    (fun _ => struckPhi t L 0 T x y a c l r (DiracModel4.γ (cvec ⟨0, k.minus, k.perp⟩)))
    (fun _ => struckPhi t L 0 T x y a c l r (DiracModel4.γ (cvec ⟨1, 0, 0⟩))) h0 h1 hd rfl rfl
  refine ⟨?_, key.1, ?_⟩
  · have h := lineMomentum_assembleMinusD_plus t 0 0 ℓ 0 (hlen.trans hl2.symm) hdet0 ig (by rw [hhc]; simp)
    obtain ⟨g2, g3⟩ := lineMomentum_assembleMinusD_minus_perp t 0 0 ℓ 0 g
    rw [cutTerm_of_none t hhc, hig, cutTargetPlus] at h
    simp only [mul_zero, zero_div, sub_zero, LF.onShellMinus, ← g2, ← g3] at h
    exact h
  · have h := key.2
    rw [hdet, inv_one, Complex.ofReal_one, mul_one] at h
    exact h

/-- **[P5.V.d2]** The minus and transverse components of a line in the coordinates `(ℓ⁻, ℓ_T)`. -/
theorem lineMomentum_minusCoord (t : Term Γ) (ℓ : LoopMomenta Γ) (m : FreeLoop t → ℝ) (h : Fin Γ.g.nH) :
    (lineMomentum t.route t.kin.q h (assembleMinusD t 0 0 ℓ m)).minus =
        ∑ j, (t.route.loopCoeff h j : ℝ) * (ℓ j).1 + t.route.qCoeff h * t.kin.q.minus ∧
      (lineMomentum t.route t.kin.q h (assembleMinusD t 0 0 ℓ m)).perp =
        ∑ j, (t.route.loopCoeff h j : ℝ) • (ℓ j).2 + (t.route.qCoeff h : ℝ) • t.kin.q.perp := by
  constructor <;> simp [lineMomentum, lcAdd, zlin, lcZsmul, assembleMinusD]

/-- **[P5.V.d2]** Lines with the same loop coefficients differ by a multiple of `q`. -/
theorem lineMomentum_shift (R : MomentumRouting Γ) (k : LC) {h h' : Fin Γ.g.nH}
    (hc : R.loopCoeff h = R.loopCoeff h') (L : FullLoop Γ) :
    lineMomentum R k h L = lcAdd (lineMomentum R k h' L) (lcZsmul (R.qCoeff h - R.qCoeff h') k) := by
  refine lc_ext ?_ ?_ ?_
  · simp only [lineMomentum, lcAdd, lcZsmul, hc]; push_cast; ring
  · simp only [lineMomentum, lcAdd, lcZsmul, hc]; push_cast; ring
  · simp only [lineMomentum, lcAdd, lcZsmul, hc]; push_cast; rw [sub_smul]; abel

/-- **[P5.V.d2] The functional on two cuts of one forward graph** with equal prefactors ([P5.V.d2c]) agrees at the same momentum of the
struck line.
Old → new (Q-CUTSIGN (a), project lead 2026-12-25): new hypothesis `hpre`, equal prefactors ([P5.V.d2c]). -/
theorem struckPhi_eq_across {G : FGraph nf} {s s' : Fin G.nV → Bool} {T p q x y : Fin G.nV}
    {a b c g l r : Fin G.nH} (S : StruckGraph (⟨G, s⟩ : CutGraph nf) f T p q x y a b c g l r)
    (S' : StruckGraph (⟨G, s'⟩ : CutGraph nf) f T p q x y a b c g l r)
    (hpre : disPrefactor (⟨G, s⟩ : CutGraph nf) = disPrefactor (⟨G, s'⟩ : CutGraph nf))
    (sx : s x = true) (sy : s y = false) (sx' : s' x = true) (sy' : s' y = false)
    (t : Term (⟨G, s⟩ : CutGraph nf)) (t' : Term (⟨G, s'⟩ : CutGraph nf)) (hkin : t.kin = t'.kin)
    (E : ExactTerm t) (E' : ExactTerm t') (hq : t.route.qCoeff = t'.route.qCoeff)
    (L : FullLoop (⟨G, s⟩ : CutGraph nf)) (L' : FullLoop (⟨G, s'⟩ : CutGraph nf))
    (hP : lineMomentum t.route t.kin.q a L = lineMomentum t'.route t'.kin.q a L')
    (N : Matrix (Fin 4) (Fin 4) ℂ) :
    struckPhi t L 0 T x y a c l r N = struckPhi t' L' 0 T x y a c l r N := by
  have side : ∀ {s : Fin G.nV → Bool} (S : StruckGraph (⟨G, s⟩ : CutGraph nf) f T p q x y a b c g l r)
      (R : MomentumRouting (⟨G, s⟩ : CutGraph nf)),
      R.loopCoeff l = R.loopCoeff a ∧ R.loopCoeff r = R.loopCoeff a := fun S R =>
    ⟨(S.leg_coeffs R).1, (S.leg_coeffs R).2.trans (funext (S.coeffs R).2.2.1)⟩
  obtain ⟨c1, c2⟩ := side S t.route
  obtain ⟨d1, d2⟩ := side S' t'.route
  have hk : t.kin.q = t'.kin.q := by rw [hkin]
  have ql : ∀ h, t.route.qCoeff h = t'.route.qCoeff h := fun h => congrFun hq h
  refine struckPhi_congr S S' hpre sx sy sx' sy' t t' hkin (E.lead.trans E'.lead.symm) E.ins E'.ins E.blob
    E'.blob L L' 0 0 ?_ ?_ N
  · simp only [Term.vertexMom, E.vsub, E'.vsub, MomSub.id_apply]
    rw [lineMomentum_shift _ _ c1, lineMomentum_shift _ _ d1, hP, ql, ql, hk]
  · simp only [Term.vertexMom, E.vsub, E'.vsub, MomSub.id_apply]
    refine (lineMomentum_pair_neg t.route _ r L).trans
      (Eq.trans ?_ (lineMomentum_pair_neg t'.route _ r L').symm)
    rw [lineMomentum_shift _ _ c2, lineMomentum_shift _ _ d2, hP, ql, ql, hk]

/-- **[P5.V.d2]** Half the ray subtractions of the residue term in [GE.14r]. -/
noncomputable def struckRays (t : Term Γ) (z w b g : Fin Γ.g.nH) (ℓ : LoopMomenta Γ) : ℂ :=
  (1 / 2 : ℂ) * (t.uvSub.map fun u =>
    uvSubtractionRay (uvRayInput (t.withRes (struckRules z w b g)) u.loop ℓ)
      (uvBarInput (t.withRes (struckRules z w b g)) u.loop ℓ) t.kin.μ (ℓ u.loop).2).sum

set_option maxHeartbeats 3200000 in
/-- **[P5.V.d2] The three cuts of the struck line, in the evaluator.** `t₀`, `t₁`, `t₂` are the exact terms on the real
cut and on the cuts with the loop left and right, with one routing of the forward graph; `hL` is the only analytic input:
the difference of the common functional between the two values of `P⁺`, over `l̸` at the on-shell gluon. -/
theorem norm_struck_three_cuts_le {G : FGraph nf} {s₀ s₁ s₂ : Fin G.nV → Bool} {T p q x y : Fin G.nV}
    {a b c g l r : Fin G.nH} (S₀ : StruckGraph (⟨G, s₀⟩ : CutGraph nf) f T p q x y a b c g l r)
    (S₁ : StruckGraph (⟨G, s₁⟩ : CutGraph nf) f T p q x y a b c g l r)
    (S₂ : StruckGraph (⟨G, s₂⟩ : CutGraph nf) f T p q x y a b c g l r)
    (hD₀ : (⟨G, s₀⟩ : CutGraph nf).IsDIS) (hD₁ : (⟨G, s₁⟩ : CutGraph nf).IsDIS)
    (hD₂ : (⟨G, s₂⟩ : CutGraph nf).IsDIS)
    (σ₀ : s₀ x = true ∧ s₀ p = true ∧ s₀ q = false ∧ s₀ y = false)
    (σ₁ : s₁ x = true ∧ s₁ p = true ∧ s₁ q = true ∧ s₁ y = false)
    (σ₂ : s₂ x = true ∧ s₂ p = false ∧ s₂ q = false ∧ s₂ y = false)
    (t₀ : Term (⟨G, s₀⟩ : CutGraph nf)) (t₁ : Term (⟨G, s₁⟩ : CutGraph nf))
    (t₂ : Term (⟨G, s₂⟩ : CutGraph nf)) (E₀ : ExactTerm t₀) (E₁ : ExactTerm t₁) (E₂ : ExactTerm t₂)
    (hk₁ : t₁.kin = t₀.kin) (hk₂ : t₂.kin = t₀.kin)
    (hc₁ : t₁.route.loopCoeff = t₀.route.loopCoeff) (hc₂ : t₂.route.loopCoeff = t₀.route.loopCoeff)
    (hq₁ : t₁.route.qCoeff = t₀.route.qCoeff) (hq₂ : t₂.route.qCoeff = t₀.route.qCoeff)
    (hg2 : G.gPower = 2) (hct₁ : hasCt (Γ := (⟨G, s₁⟩ : CutGraph nf)) = false)
    (hct₂ : hasCt (Γ := (⟨G, s₂⟩ : CutGraph nf)) = false)
    (hp₁ : t₁.pdfCt = none) (hp₂ : t₂.pdfCt = none) {jg jt : Fin G.loops}
    (B₀ : StruckBasis t₀.route a g jg jt) (hlen : (solveLoops t₀).length = 2)
    (ℓ : LoopMomenta (⟨G, s₀⟩ : CutGraph nf)) (M : ℝ) :
    let L := assembleMinusD t₀ 0 0 ℓ 0
    let L₁ := assembleMinusD t₁ 0 0 ℓ 0
    let P := lineMomentum t₀.route t₀.kin.q a L
    let k := lineMomentum t₀.route t₀.kin.q g L
    0 < k.minus → k.minus < P.minus → LF.struckRel P.minus k.minus P.perp k.perp ≠ 0 →
    ‖struckPhi t₀ L 0 T x y a c l r (DiracModel4.γ (cvec k)) -
        struckPhi t₁ L₁ 0 T x y a c l r (DiracModel4.γ (cvec k))‖ ≤
      M * |P.plus - ‖P.perp‖ ^ 2 / (2 * P.minus)| →
    ‖limUnder (𝓝[>] (0 : ℝ)) (fun η : ℝ => termEvalAt t₀ ℓ η) +
        (struckEval t₁ ℓ + struckRays t₁ c a b g ℓ) + (struckEval t₂ ℓ + struckRays t₂ a c b g ℓ)‖ ≤
      ‖struckC (⟨G, s₀⟩ : CutGraph nf)‖ * (Real.pi ^ 2 / (2 * P.minus * k.minus * (P.minus - k.minus)) *
        (2 * M + 2 * ‖struckPhi t₁ L₁ 0 T x y a c l r (DiracModel4.γ (cvec ⟨1, 0, 0⟩))‖)) := by
  intro L L₁ P k h0 h1 hd hL
  obtain ⟨hkp, hPp, hreal⟩ := tendsto_struck_real_basis S₀ hD₀ t₀ E₀ σ₀.1 σ₀.2.1 σ₀.2.2.1 σ₀.2.2.2 B₀ hlen ℓ
    h0 h1 hd
  have B₁ : StruckBasis t₁.route a g jg jt := ⟨B₀.two, B₀.ne, by rw [hc₁]; exact B₀.gg,
    by rw [hc₁]; exact B₀.gt, by rw [hc₁]; exact B₀.ag, by rw [hc₁]; exact B₀.at'⟩
  have B₂ : StruckBasis t₂.route a g jg jt := ⟨B₀.two, B₀.ne, by rw [hc₂]; exact B₀.gg,
    by rw [hc₂]; exact B₀.gt, by rw [hc₂]; exact B₀.ag, by rw [hc₂]; exact B₀.at'⟩
  have e₁ : t₁.route.loopCoeff c = t₁.route.loopCoeff a := funext (S₁.coeffs t₁.route).2.2.1
  have R₁ := B₁.route S₁ e₁ (S₁.cutReps_left σ₁.1 σ₁.2.1 σ₁.2.2.1 σ₁.2.2.2)
  have R₂ := B₂.route S₂ (e := a) rfl (S₂.cutReps_right σ₂.1 σ₂.2.1 σ₂.2.2.1 σ₂.2.2.2)
  -- the same minus and transverse components on every cut
  have comp₁ : ∀ h, (lineMomentum t₁.route t₁.kin.q h L₁).minus =
      (lineMomentum t₀.route t₀.kin.q h L).minus ∧
      (lineMomentum t₁.route t₁.kin.q h L₁).perp = (lineMomentum t₀.route t₀.kin.q h L).perp := by
    intro h
    have u := lineMomentum_minusCoord t₁ ℓ 0 h
    have v := lineMomentum_minusCoord t₀ ℓ 0 h
    exact ⟨u.1.trans (Eq.trans (by rw [hc₁, hq₁, hk₁]) v.1.symm),
      u.2.trans (Eq.trans (by rw [hc₁, hq₁, hk₁]) v.2.symm)⟩
  have comp₂ : ∀ h, (lineMomentum t₂.route t₂.kin.q h (assembleMinusD t₂ 0 0 ℓ 0)).minus =
      (lineMomentum t₀.route t₀.kin.q h L).minus ∧
      (lineMomentum t₂.route t₂.kin.q h (assembleMinusD t₂ 0 0 ℓ 0)).perp =
        (lineMomentum t₀.route t₀.kin.q h L).perp := by
    intro h
    have u := lineMomentum_minusCoord t₂ ℓ 0 h
    have v := lineMomentum_minusCoord t₀ ℓ 0 h
    exact ⟨u.1.trans (Eq.trans (by rw [hc₂, hq₂, hk₂]) v.1.symm),
      u.2.trans (Eq.trans (by rw [hc₂, hq₂, hk₂]) v.2.symm)⟩
  obtain ⟨a1, a2⟩ := comp₁ a
  obtain ⟨g1, g2'⟩ := comp₁ g
  obtain ⟨a3, a4⟩ := comp₂ a
  obtain ⟨g3, g4⟩ := comp₂ g
  have plus₁ : (lineMomentum t₁.route t₁.kin.q a L₁).plus = ‖P.perp‖ ^ 2 / (2 * P.minus) := by
    have h := R₁.onShell E₁.hard ℓ 0
    have hca : lineMomentum t₁.route t₁.kin.q c L₁ = lineMomentum t₁.route t₁.kin.q a L₁ :=
      (S₁.momenta t₁.route t₁.kin.q L₁).2.2.2
    change (lineMomentum t₁.route t₁.kin.q c L₁).plus =
      ‖(lineMomentum t₁.route t₁.kin.q c L₁).perp‖ ^ 2 /
        (2 * (lineMomentum t₁.route t₁.kin.q c L₁).minus) at h
    rw [hca, a1, a2] at h
    exact h
  have plus₂ : (lineMomentum t₂.route t₂.kin.q a (assembleMinusD t₂ 0 0 ℓ 0)).plus =
      ‖P.perp‖ ^ 2 / (2 * P.minus) := by
    have h := R₂.onShell E₂.hard ℓ 0
    rw [a3, a4] at h
    exact h
  have hP₂ : lineMomentum t₂.route t₂.kin.q a (assembleMinusD t₂ 0 0 ℓ 0) =
      lineMomentum t₁.route t₁.kin.q a L₁ :=
    lc_ext (plus₂.trans plus₁.symm) (a3.trans a1.symm) (a4.trans a2.symm)
  have hphi : ∀ N, struckPhi t₂ (assembleMinusD t₂ 0 0 ℓ 0) 0 T x y a c l r N =
      struckPhi t₁ L₁ 0 T x y a c l r N := fun N =>
    struckPhi_eq_across S₂ S₁ (disPrefactor_congr S₂ S₁ σ₂.1 σ₂.2.2.2
      (fun h => by rw [σ₂.2.2.1] at h; cases h) σ₁.1 σ₁.2.2.2 fun _ => σ₁.2.1)
      σ₂.1 σ₂.2.2.2 σ₁.1 σ₁.2.2.2 t₂ t₁ (hk₂.trans hk₁.symm) E₂ E₁
      (hq₂.trans hq₁.symm) _ _ hP₂ N
  have v₁ := struckEval_struck_left S₁ hD₁ t₁ hg2 hct₁ hp₁ E₁.pdf E₁.pair E₁.gnum E₁.gauge E₁.ins
    E₁.lsub E₁.vsub E₁.blob E₁.lead E₁.hard σ₁.1 σ₁.2.1 σ₁.2.2.1 σ₁.2.2.2 R₁ ℓ
  have v₂ := struckEval_struck_right S₂ hD₂ t₂ hg2 hct₂ hp₂ E₂.pdf E₂.pair E₂.gnum E₂.gauge E₂.ins
    E₂.lsub E₂.vsub E₂.blob E₂.lead E₂.hard σ₂.1 σ₂.2.1 σ₂.2.2.1 σ₂.2.2.2 R₂ ℓ
  dsimp only at v₁ v₂
  rw [B₁.abs_minor e₁, inv_one, Complex.ofReal_one, mul_one] at v₁
  rw [B₂.abs_minor (e := a) rfl, inv_one, Complex.ofReal_one, mul_one] at v₂
  rw [show assembleMinusD t₁ 0 0 ℓ 0 = L₁ from rfl, a1, a2, g1, g2'] at v₁
  rw [a3, a4, g3, g4] at v₂
  simp only [hphi] at v₂
  have w₁ := v₁ h0 h1 hd
  have w₂ := v₂ h0 h1 hd
  set A := struckPhi t₁ L₁ 0 T x y a c l r (DiracModel4.γ (cvec ⟨0, k.minus, k.perp⟩)) with hA
  set B := struckPhi t₁ L₁ 0 T x y a c l r (DiracModel4.γ (cvec ⟨1, 0, 0⟩)) with hB
  have pole : ∀ (Q : Prop) [Decidable Q], (if Q then LF.struckLoopPlus P.minus k.minus P.perp k.perp
      else ‖k.perp‖ ^ 2 / (2 * k.minus)) = LF.struckLoopPlus P.minus k.minus P.perp k.perp ∨
      (if Q then LF.struckLoopPlus P.minus k.minus P.perp k.perp
      else ‖k.perp‖ ^ 2 / (2 * k.minus)) = ‖k.perp‖ ^ 2 / (2 * k.minus) := by
    intro Q _
    split_ifs
    exacts [.inl rfl, .inr rfl]
  have hb := LF.norm_struckCuts_le (M := M)
    (fun _ => struckPhi t₀ L 0 T x y a c l r (DiracModel4.γ (cvec ⟨0, k.minus, k.perp⟩)))
    (fun _ => struckPhi t₀ L 0 T x y a c l r (DiracModel4.γ (cvec ⟨1, 0, 0⟩))) h0 h1 hd A B
    (pole (0 < struckSlope t₁ c g jg jt)) (pole (0 < -struckSlope t₂ a g jg jt)) (by
      rw [← hPp, ← hkp, hA, hB, ← struckPhi_slash, ← struckPhi_slash]
      exact hL)
  have hsum : limUnder (𝓝[>] (0 : ℝ)) (fun η : ℝ => termEvalAt t₀ ℓ η) +
        (struckEval t₁ ℓ + struckRays t₁ c a b g ℓ) + (struckEval t₂ ℓ + struckRays t₂ a c b g ℓ) =
      struckC (⟨G, s₀⟩ : CutGraph nf) * (LF.struckRealK
        (fun _ => struckPhi t₀ L 0 T x y a c l r (DiracModel4.γ (cvec ⟨0, k.minus, k.perp⟩)))
        (fun _ => struckPhi t₀ L 0 T x y a c l r (DiracModel4.γ (cvec ⟨1, 0, 0⟩)))
        P.minus k.minus P.perp k.perp +
        LF.struckVirtK A B P.minus k.minus P.perp k.perp
          (if 0 < struckSlope t₁ c g jg jt then LF.struckLoopPlus P.minus k.minus P.perp k.perp
            else ‖k.perp‖ ^ 2 / (2 * k.minus)) +
        LF.struckVirtK A B P.minus k.minus P.perp k.perp
          (if 0 < -struckSlope t₂ a g jg jt then LF.struckLoopPlus P.minus k.minus P.perp k.perp
            else ‖k.perp‖ ^ 2 / (2 * k.minus))) := by
    rw [hreal.limUnder_eq]
    have x₁ : struckEval t₁ ℓ + struckRays t₁ c a b g ℓ = struckC (⟨G, s₀⟩ : CutGraph nf) *
        LF.struckVirtK A B P.minus k.minus P.perp k.perp
          (if 0 < struckSlope t₁ c g jg jt then LF.struckLoopPlus P.minus k.minus P.perp k.perp
            else ‖k.perp‖ ^ 2 / (2 * k.minus)) := by
      rw [w₁]; exact sub_add_cancel _ _
    have x₂ : struckEval t₂ ℓ + struckRays t₂ a c b g ℓ = struckC (⟨G, s₀⟩ : CutGraph nf) *
        LF.struckVirtK A B P.minus k.minus P.perp k.perp
          (if 0 < -struckSlope t₂ a g jg jt then LF.struckLoopPlus P.minus k.minus P.perp k.perp
            else ‖k.perp‖ ^ 2 / (2 * k.minus)) := by
      rw [w₂]; exact sub_add_cancel _ _
    rw [x₁, x₂, ← mul_add, ← mul_add]
  rw [hsum, norm_mul]
  exact mul_le_mul_of_nonneg_left hb (norm_nonneg _)

end GE

end DISFact
