import DISFact.Assembly.HardKernelRealTopPre

/-!
# [P4.h13.reg.c.w] `T_{T,x} Γ` of the interference cuts at the momenta of the two cuts

The momenta, two-cut data and pre-integrand of the region term `T_{T,x} Γ` on every routing without `q` in the gluon. The
hypotheses of `HardKernelRealTopPre.lean` on the line momenta hold there.
-/

namespace DISFact.RegionReal

open Complex Chain MeasureTheory _root_.DISFact.GE _root_.DISFact.PartonicEval _root_.DISFact.CtGraphs
  _root_.DISFact.OrderTwo _root_.DISFact.HardKernelReal

variable {nf : ℕ} {f : Fin nf} {p : Fin 12 → Fin 12} {hp : ∀ h, p (p h) = h} {sx sy : Bool}

/-- **[P4.h13.reg.c.w.c0]** The regulated coefficient depends on the line momentum only. -/
theorem ltCoeff_congr {Γ : CutGraph nf} {t t' : Term Γ} {e : Fin Γ.g.nH} (h : ∀ L, t.propMom e L = t'.propMom e L)
    (dir : Fin Γ.g.loops → ℤ) : ltCoeff t dir e = ltCoeff t' dir e := by
  unfold ltCoeff
  simp only [h]

/-- **[P4.h13.reg.c.w.d1]** `S²` of the uncut quark line `S = k − l` with `S⁺ = X`: `l` on shell, `l_reg² = −ρ²`. -/
noncomputable def topS2 (X lp m : ℝ) (kT lT : EuclideanSpace ℝ (Fin 2)) (ρ : ℝ) : ℝ :=
  2 * X * (m - (‖lT‖ ^ 2 + ρ ^ 2) / (2 * lp)) - ‖kT - lT‖ ^ 2 - ρ ^ 2

namespace LoopRoute

variable {R : MomentumRouting (realG f p hp sx sy)} {hq hg : Fin 12} {k j : Fin (realG f p hp sx sy).g.loops}

/-- **[P4.h13.reg.c.w.c1]** Off `x` the lines of `T_{T,x} Γ` have the momenta of the nested term. -/
theorem tx_off (h : LoopRoute R hq hg k j) (hg8 : hg = 8 ∨ hg = 11) (p8 : p 8 = 11) {c : Fin 12} (hc : c = 0 ∨ c = 1)
    (hc' : ¬ (p c = 0 ∨ p c = 1 ∨ p c = 6 ∨ p c = 7 ∨ p c = 8)) (K : Kin nf) (l : List (UVSub (realG f p hp sx sy)))
    (qa qb : Fin 12) {e : Fin 12} (he : OffX p e) (L : FullLoop (realG f p hp sx sy)) :
    (realTx K R l qa qb).propMom e L = (realT01 K R l qa qb).propMom e L := by
  refine Eq.trans ?_ (h.mom_off hg8 p8 hc hc' K l qa qb he L).symm
  have hh : ∀ i, ((realTx K R l qa qb).lsub e).apply L i = ⟨(L i).plus, 0, 0⟩ := by
    intro i
    refine (pairRegionTerm_lsub_apply _ _ _ _ _ _).trans ((ite_eq_left ⟨⟨fun h' => he.1 ((vtx_pair _).1 h'),
      fun h' => he.2 ((vtx_pair _).1 h')⟩, h.inflow_pair hg8 p8 hc hc' i⟩).trans ?_)
    simp only [Term.base, MomSub.id_apply, LC.collinearProj]
  rw [Term.propMom]
  change lineMomentum R K.q e (((realTx K R l qa qb).lsub e).apply L) = _
  rw [lineMomentum_two _ _ _ h.ne h.all, hh, hh, Kin.q_perp]
  simp

/-- **[P4.h13.reg.c.w.c2]** A line with an end at the target or at `x` keeps its momentum. -/
theorem tx_on (K : Kin nf) (l : List (UVSub (realG f p hp sx sy))) (qa qb : Fin 12) {e : Fin 12} (he : ¬ OffX p e)
    (L : FullLoop (realG f p hp sx sy)) : (realTx K R l qa qb).propMom e L = lineMomentum R K.q e L := by
  refine congrArg (lineMomentum R K.q e) (funext fun i => ?_)
  refine (pairRegionTerm_lsub_apply _ _ _ _ _ _).trans ((ite_eq_right fun hh => he ⟨fun h' => hh.1.1 ((vtx_pair _).2 h'),
    fun h' => hh.1.2 ((vtx_pair _).2 h')⟩).trans ?_)
  simp only [Term.base, MomSub.id_apply]

/-- **[P4.h13.reg.c.w.c3]** The gluon momentum seen by the hard vertex `y`. -/
theorem tx_y (h : LoopRoute R hq hg k j) (hg8 : hg = 8 ∨ hg = 11) (p8 : p 8 = 11) {c : Fin 12} (hc : c = 0 ∨ c = 1)
    (hc' : ¬ (p c = 0 ∨ p c = 1 ∨ p c = 6 ∨ p c = 7 ∨ p c = 8)) (hq0 : R.qCoeff hg = 0) (K : Kin nf)
    (l : List (UVSub (realG f p hp sx sy))) (qa qb : Fin 12) (L : FullLoop (realG f p hp sx sy)) :
    (realTx K R l qa qb).vertexMom (11 : Fin 12) L = ⟨R.loopCoeff (11 : Fin 12) j * (L j).plus, 0, 0⟩ := by
  refine Eq.trans ?_ (h.vertexMom_y hg8 p8 hc hc' hq0 K l qa qb L)
  refine congrArg (lineMomentum R K.q (11 : Fin 12)) (funext fun i => ?_)
  change ((realTx K R l qa qb).vsub (4 : Fin 5)).apply L i = ((realT01 K R l qa qb).vsub (4 : Fin 5)).apply L i
  have h3 : ((realTx K R l qa qb).vsub (4 : Fin 5)).apply L i = ⟨(L i).plus, 0, 0⟩ := by
    refine (pairRegionTerm_vsub_apply _ _ _ _ _ _).trans ((ite_eq_left ⟨(by decide : (4 : Fin 5) ∉ ({(0 : Fin 5), 3} : Finset (Fin 5))),
      h.inflow_pair hg8 p8 hc hc' i⟩).trans ?_)
    simp only [Term.base, MomSub.id_apply, LC.collinearProj]
  refine h3.trans (Eq.symm ?_)
  refine (pairRegionTerm_vsub_apply _ _ _ _ _ _).trans ?_
  rw [h3]
  split_ifs <;> rfl

/-- **[P4.h13.reg.c.w.c4]** The target legs of `T_{T,x} Γ` see the full loop momenta. -/
theorem tx_leg (h : LoopRoute R hq hg k j) (K : Kin nf) (l : List (UVSub (realG f p hp sx sy))) (qa qb : Fin 12)
    (L : FullLoop (realG f p hp sx sy)) :
    (realTx K R l qa qb).vertexMom (0 : Fin 12) L = ⟨R.loopCoeff (0 : Fin 12) k * (L k).plus,
        R.loopCoeff (0 : Fin 12) k * (L k).minus, (R.loopCoeff (0 : Fin 12) k : ℝ) • (L k).perp⟩ ∧
      (realTx K R l qa qb).vertexMom (1 : Fin 12) L = lcNeg ⟨R.loopCoeff (0 : Fin 12) k * (L k).plus,
        R.loopCoeff (0 : Fin 12) k * (L k).minus, (R.loopCoeff (0 : Fin 12) k : ℝ) • (L k).perp⟩ := by
  have hv : (realTx K R l qa qb).vsub (0 : Fin 5) = (realT0 K R l).vsub (0 : Fin 5) := by
    simp (config := {decide := true}) [addPair, kGluonsExcept, onShellHard, momProj, Term.base]
  obtain ⟨g0, g1⟩ := h.leg K l L
  exact ⟨(congrArg (fun σ : MomSub (realG f p hp sx sy) => lineMomentum R K.q (0 : Fin 12) (σ.apply L)) hv).trans g0,
    (congrArg (fun σ : MomSub (realG f p hp sx sy) => lineMomentum R K.q (1 : Fin 12) (σ.apply L)) hv).trans g1⟩

set_option maxHeartbeats 1600000 in
/-- **[P4.h13.reg.c.w.c5]** The uncut quark line `S = k − l` at the momenta of the two cuts: `S⁺ = X` and `S²`. -/
theorem tx_S (h : LoopRoute R hq hg k j) (hq0 : R.qCoeff hg = 0) (K : Kin nf) (l : List (UVSub (realG f p hp sx sy)))
    (qa qb : Fin 12) {e : Fin 12} (he : ¬ OffX p e) (F : LineCo R (0 : Fin 12) hg k j e 1 0) (X : ℝ)
    (ℓ : LoopMomenta (realG f p hp sx sy)) (ρ : ℝ) :
    ((realTx K R l qa qb).propMom e (twoCutMom k j (R.loopCoeff (0 : Fin 12) k) (-R.loopCoeff hg j) (R.loopCoeff hg j)
        (-X) ρ ℓ)).plus = X ∧
      sqD (realTx K R l qa qb) ⟨Pi.single j 1, twoCutMom k j (R.loopCoeff (0 : Fin 12) k) (-R.loopCoeff hg j)
        (R.loopCoeff hg j) (-X) ρ ℓ, -ρ ^ 2, true⟩ e =
        ((topS2 X (R.loopCoeff hg j * (ℓ j).1) (R.loopCoeff (0 : Fin 12) k * (ℓ k).1)
          ((R.loopCoeff (0 : Fin 12) k : ℝ) • (ℓ k).2) ((R.loopCoeff hg j : ℝ) • (ℓ j).2) ρ : ℝ) : ℂ) := by
  obtain ⟨ck, cj, cq⟩ := F
  have cj' : R.loopCoeff e j = -R.loopCoeff hg j := by rw [cj, one_mul]
  have cq' : R.qCoeff e = 0 := by rw [cq, hq0]; norm_num
  have ha0 : (R.loopCoeff (0 : Fin 12) k : ℝ) ≠ 0 := by rcases h.pk with e | e <;> rw [e] <;> norm_num
  have hss : (R.loopCoeff hg j : ℝ) * R.loopCoeff hg j = 1 := by rcases h.gj with e | e <;> rw [e] <;> norm_num
  set s : ℝ := (R.loopCoeff hg j : ℝ) with hs
  set a : ℝ := (R.loopCoeff (0 : Fin 12) k : ℝ) with ha
  set T : ℝ := ‖s • (ℓ j).2‖ ^ 2 + ρ ^ 2 with hT
  set L := twoCutMom k j (R.loopCoeff (0 : Fin 12) k) (-R.loopCoeff hg j) (R.loopCoeff hg j) (-X) ρ ℓ with hL
  have Lk : a * (L k).plus = s * (ℓ j).1 + X ∧ (L k).minus = (ℓ k).1 ∧ (L k).perp = (ℓ k).2 := by
    rw [hL]; unfold twoCutMom
    rw [ite_eq_left rfl]
    refine ⟨?_, rfl, rfl⟩
    dsimp only
    rw [← ha, mul_div_cancel₀ _ ha0]; push_cast; ring
  have Lj : L j = ⟨(ℓ j).1, s * (T / (2 * (s * (ℓ j).1))), (ℓ j).2⟩ := by
    rw [hL]; unfold twoCutMom
    rw [ite_eq_right h.ne.symm, LF.onShellMinus, hT, ← hs]
    congr 1
    ring
  have hm : (realTx K R l qa qb).propMom e L = ⟨X, a * (ℓ k).1 - T / (2 * (s * (ℓ j).1)), a • (ℓ k).2 - s • (ℓ j).2⟩ := by
    rw [tx_on K l qa qb he L, lineMomentum_two _ _ _ h.ne h.all, ck, cj', cq', Lj, Lk.2.1, Lk.2.2, Kin.q_perp, ← ha]
    simp only [LC.mk.injEq]
    refine ⟨?_, ?_, ?_⟩
    · rw [Lk.1]; push_cast; ring
    · push_cast; linear_combination (-(T / (2 * (s * (ℓ j).1)))) * hss
    · push_cast; rw [smul_zero, add_zero, neg_smul, ← sub_eq_add_neg]
  have ht : ltCoeff (realTx K R l qa qb) (Pi.single j 1) e = -(s : ℂ) := by
    unfold ltCoeff
    dsimp only
    rw [tx_on K l qa qb he, tx_on K l qa qb he, lineMomentum_two _ _ _ h.ne h.all, lineMomentum_two _ _ _ h.ne h.all, cj', cq']
    simp [h.ne]
    rw [hs, ofReal_intCast]
  refine ⟨by rw [hm], ?_⟩
  have hssC : (s : ℂ) ^ 2 = 1 := by rw [sq]; exact_mod_cast hss
  unfold sqD
  dsimp only
  rw [hm, ht, neg_sq, hssC, one_mul, ← ofReal_add]
  refine congrArg _ ?_
  simp only [LC.dot, real_inner_self_eq_norm_sq, topS2]
  rw [← hT]
  ring

set_option maxHeartbeats 1600000 in
/-- **[P4.h13.reg.c.w.c6] The two-cut data of `T_{T,x} Γ`**, from those of the nested term. -/
theorem twoCutTop (h : LoopRoute R hq hg k j) (h0 : p 0 ≠ 0 ∧ p 0 ≠ 1) (hg8 : hg = 8 ∨ hg = 11) (p8 : p 8 = 11)
    {c : Fin 12} (hc0 : c = 0 ∨ c = 1) (hc' : ¬ (p c = 0 ∨ p c = 1 ∨ p c = 6 ∨ p c = 7 ∨ p c = 8))
    (hq0 : R.qCoeff hg = 0) (K : Kin nf) (l : List (UVSub (realG f p hp sx sy))) (qa qb : Fin 12)
    (ho : OffX p hq) (hgx : ¬ OffX p hg) (h8 : (hg ≠ 0 ∧ hg ≠ 1) ∧ p hg ≠ 0 ∧ p hg ≠ 1) {a b : ℤ}
    (N : TwoCutNest (realT01 K R l qa qb) k j hq hg a b (R.loopCoeff hg j)) :
    TwoCutNest (realTx K R l qa qb) k j hq hg a b (R.loopCoeff hg j) := by
  have e1 := fun (K : Kin nf) L => h.tx_off hg8 p8 hc0 hc' K l qa qb ho L
  have e2 : ∀ (K : Kin nf) L, (realTx K R l qa qb).propMom hg L = (realT01 K R l qa qb).propMom hg L := fun K L => by
    rw [tx_on K l qa qb hgx L, h.mom_x h0 K l qa qb h8 hgx L, lineMomentum_two _ _ _ h.ne h.all, h.gk, hq0, Kin.q_perp]
    simp
  refine
    { ne := N.ne, all := N.all, nqg := N.nqg, reps := N.reps, solve := N.solve, len := N.len, det := N.det, ha := N.ha, hs := N.hs
      qk := N.qk, gk := N.gk, gj := N.gj, gq := N.gq, hard := N.hard, pq := ?_, pg := ?_, lg := ?_, lq := ?_, mom := ?_ }
  · refine Eq.trans ?_ N.pq
    unfold plusCoeff
    simp only [e1]
  · refine Eq.trans ?_ N.pg
    unfold plusCoeff
    simp only [e2]
  · intro i
    have hm9 := fun L => (e2 (cutTerm (realTx K R l qa qb) i).kin L).trans
      (h.mom_x h0 (cutTerm (realTx K R l qa qb) i).kin l qa qb h8 hgx L)
    change ltCoeff (realTx (cutTerm (realTx K R l qa qb) i).kin R l qa qb) _ _ = _
    unfold ltCoeff
    dsimp only
    rw [hm9, hm9]
    simp
  · exact (ltCoeff_congr (fun L => e1 K L) _).trans N.lq
  · intro L
    exact (e1 (factorKin K) L).trans (N.mom L)

end LoopRoute

set_option maxHeartbeats 1600000 in
/-- **[P4.h13.reg.c.w.c7] The pre-integrand of `T_{T,x} Γ` for `outerLeftG`** on every routing [P4.h13.reg.c3.d1] without `q` in
the gluon, at the momenta of the two cuts: `l⁺ = ±ℓ_j⁺`, `k⁺ = l⁺ + X`, `S = k − l`, `S⁺ = X`. -/
theorem preIntegrandD_topLeft {R : MomentumRouting (outerLeftG f)} {k j : Fin (outerLeftG f).g.loops}
    (h : LoopRoute R (2 : Fin 12) (8 : Fin 12) k j) (hq0 : R.qCoeff (8 : Fin 12) = 0) (K : Kin nf) (hpdf : K.pdf = none)
    (l : List (UVSub (outerLeftG f))) {P X qm : ℝ} (hK : (factorKin K).q = ⟨-X, qm, 0⟩) (hP : (factorKin K).projectorP = ⟨P, 0, 0⟩)
    (hqm : qm ≠ 0) (ℓ : LoopMomenta (outerLeftG f)) (ρ η : ℝ) (d : ℂ) (hl : R.loopCoeff (8 : Fin 12) j * (ℓ j).1 ≠ 0) :
    preIntegrandD (realTx K R l 6 1) ⟨Pi.single j 1, twoCutMom k j (R.loopCoeff (0 : Fin 12) k)
        (-R.loopCoeff (8 : Fin 12) j) (R.loopCoeff (8 : Fin 12) j) (-X) ρ ℓ, -ρ ^ 2, true⟩ η d =
      bornX (factorKin K) f qm d * (1 / ((Nat.factorial 5 : ℂ) * (Nat.factorial 12 : ℂ)) *
        Model.SM.eikonalProp false (R.loopCoeff (8 : Fin 12) j * (ℓ j).1) (η / (2 * qm)) *
          (-(4 * Real.pi : ℂ) ^ 2 * (2 * X) * (Chain.sideConj true I / Model.SM.feynmanDenom true
              ((topS2 X (R.loopCoeff (8 : Fin 12) j * (ℓ j).1) (R.loopCoeff (0 : Fin 12) k * (ℓ k).1)
                ((R.loopCoeff (0 : Fin 12) k : ℝ) • (ℓ k).2) ((R.loopCoeff (8 : Fin 12) j : ℝ) • (ℓ j).2) ρ : ℝ) : ℂ) η) *
            (4 / 3 * K.T.treeQuarkDensity f ⟨R.loopCoeff (8 : Fin 12) j * (ℓ j).1 + X,
              R.loopCoeff (0 : Fin 12) k * (ℓ k).1, (R.loopCoeff (0 : Fin 12) k : ℝ) • (ℓ k).2⟩))) := by
  set lp : ℝ := R.loopCoeff (8 : Fin 12) j * (ℓ j).1 with hlp
  set L := twoCutMom k j (R.loopCoeff (0 : Fin 12) k) (-R.loopCoeff (8 : Fin 12) j) (R.loopCoeff (8 : Fin 12) j) (-X) ρ ℓ
    with hL
  obtain ⟨F1, F2, F3⟩ := lines_outerLeft h
  have hc' : ¬ ((![7, 4, 10, 6, 1, 9, 3, 0, 11, 5, 2, 8] : Fin 12 → Fin 12) 1 = 0 ∨ (![7, 4, 10, 6, 1, 9, 3, 0, 11, 5, 2, 8] : Fin 12 → Fin 12) 1 = 1 ∨ (![7, 4, 10, 6, 1, 9, 3, 0, 11, 5, 2, 8] : Fin 12 → Fin 12) 1 = 6 ∨
    (![7, 4, 10, 6, 1, 9, 3, 0, 11, 5, 2, 8] : Fin 12 → Fin 12) 1 = 7 ∨ (![7, 4, 10, 6, 1, 9, 3, 0, 11, 5, 2, 8] : Fin 12 → Fin 12) 1 = 8) := by decide
  have off : ∀ e : Fin 12, e = 9 ∨ e = 2 → OffX ![7, 4, 10, 6, 1, 9, 3, 0, 11, 5, 2, 8] e := by unfold OffX; decide
  have onx : ¬ OffX ![7, 4, 10, 6, 1, 9, 3, 0, 11, 5, 2, 8] 6 := by unfold OffX; decide
  have line := fun {e : Fin 12} {m n : ℤ} (E : LineCo R (0 : Fin 12) (8 : Fin 12) k j e m n) =>
    h.nestLine (by decide) (by decide) rfl (c := 1) (by decide) hc' hq0 K l 6 1 hK ℓ ρ hlp rfl E
  have tx := fun (e : Fin 12) (he : OffX ![7, 4, 10, 6, 1, 9, 3, 0, 11, 5, 2, 8] e) L =>
    h.tx_off (by decide) rfl (c := 1) (by decide) hc' (factorKin K) l 6 1 he L
  obtain ⟨mK, tK⟩ := (line F3).1 (off _ (.inl rfl))
  obtain ⟨mQ, tQ⟩ := (line F2).1 (off _ (.inr rfl))
  have hq1 : (⟨lp + X - ((1 : ℤ) : ℝ) * lp - ((1 : ℤ) : ℝ) * X, ((1 : ℤ) : ℝ) * qm, 0⟩ : LC) = ⟨0, qm, 0⟩ := by
    congr 1 <;> push_cast <;> ring
  have hk1 : (⟨lp + X - ((0 : ℤ) : ℝ) * lp - ((1 : ℤ) : ℝ) * X, ((1 : ℤ) : ℝ) * qm, 0⟩ : LC) = ⟨lp, qm, 0⟩ := by
    congr 1 <;> push_cast <;> ring
  obtain ⟨mS, tS⟩ := h.tx_S hq0 (factorKin K) l 6 1 onx F1 X ℓ ρ
  have R11 : R.loopCoeff (11 : Fin 12) j = -R.loopCoeff (8 : Fin 12) j := (flow_loop f R j).pair 8
  have Lj : (L j).plus = (ℓ j).1 := by rw [hL]; unfold twoCutMom; rw [ite_eq_right h.ne.symm]
  have hv := fun L => h.tx_y (by decide) rfl (c := 1) (by decide) hc' hq0 (factorKin K) l 6 1 L
  have hleg := h.tx_leg K l 6 1 L
  have hLk : (⟨R.loopCoeff (0 : Fin 12) k * (L k).plus, R.loopCoeff (0 : Fin 12) k * (L k).minus,
      (R.loopCoeff (0 : Fin 12) k : ℝ) • (L k).perp⟩ : LC) = ⟨lp + X, R.loopCoeff (0 : Fin 12) k * (ℓ k).1, (R.loopCoeff (0 : Fin 12) k : ℝ) • (ℓ k).2⟩ := by
    have ha0 : (R.loopCoeff (0 : Fin 12) k : ℝ) ≠ 0 := by rcases h.pk with e | e <;> rw [e] <;> norm_num
    rw [hL]; unfold twoCutMom
    rw [ite_eq_left rfl]
    dsimp only
    rw [mul_div_cancel₀ _ ha0, hlp]
    congr 1
    push_cast; ring
  rw [hLk] at hleg
  refine (preIntegrandD_xLeft K hpdf l hP hqm hl ⟨Pi.single j 1, L, -ρ ^ 2, true⟩ rfl η d
    ((tx _ (off _ (.inl rfl)) L).trans (mK.trans hk1))
    ((ltCoeff_congr (fun L => tx _ (off _ (.inl rfl)) L) _).trans tK)
    ((tx _ (off _ (.inr rfl)) L).trans (mQ.trans hq1))
    ((ltCoeff_congr (fun L => tx _ (off _ (.inr rfl)) L) _).trans tQ)
    (fun L => congrArg LC.perp (hv L)) ((hv L).trans ?_) hleg.1 hleg.2).trans ?_
  · rw [Lj, hlp]
    congr 1
    rw [R11]; push_cast; ring
  · have hw : wilsonFac (realTx K R l 6 1).factorTerm ⟨Pi.single j 1, L, -ρ ^ 2, true⟩ η (6 : Fin 12) =
        -(4 * Real.pi : ℂ) ^ 2 * (2 * X) * (Chain.sideConj true I / Model.SM.feynmanDenom true
          ((topS2 X lp (R.loopCoeff (0 : Fin 12) k * (ℓ k).1) ((R.loopCoeff (0 : Fin 12) k : ℝ) • (ℓ k).2) ((R.loopCoeff (8 : Fin 12) j : ℝ) • (ℓ j).2) ρ : ℝ) : ℂ) η) := by
      unfold wilsonFac propFac
      exact congrArg₂ (fun (x : ℝ) (y : ℂ) => -(4 * Real.pi : ℂ) ^ 2 * (2 * (x : ℂ)) *
        (Chain.sideConj true I / Model.SM.feynmanDenom true y η)) mS tS
    rw [hw]

set_option maxHeartbeats 1600000 in
/-- **[P4.h13.reg.c.w.c8] The pre-integrand of `T_{T,x} Γ` for `outerRightG`** on every routing [P4.h13.reg.c3.d1] without `q` in
the gluon, at the momenta of the two cuts: `l⁺ = ±ℓ_j⁺`, `k⁺ = l⁺ + X`, `S = k − l`, `S⁺ = X`. -/
theorem preIntegrandD_topRight {R : MomentumRouting (outerRightG f)} {k j : Fin (outerRightG f).g.loops}
    (h : LoopRoute R (9 : Fin 12) (11 : Fin 12) k j) (hq0 : R.qCoeff (11 : Fin 12) = 0) (K : Kin nf) (hpdf : K.pdf = none)
    (l : List (UVSub (outerRightG f))) {P X qm : ℝ} (hK : (factorKin K).q = ⟨-X, qm, 0⟩) (hP : (factorKin K).projectorP = ⟨P, 0, 0⟩)
    (hqm : qm ≠ 0) (ℓ : LoopMomenta (outerRightG f)) (ρ η : ℝ) (d : ℂ) (hl : R.loopCoeff (11 : Fin 12) j * (ℓ j).1 ≠ 0) :
    preIntegrandD (realTx K R l 0 7) ⟨Pi.single j 1, twoCutMom k j (R.loopCoeff (0 : Fin 12) k)
        (-R.loopCoeff (11 : Fin 12) j) (R.loopCoeff (11 : Fin 12) j) (-X) ρ ℓ, -ρ ^ 2, true⟩ η d =
      bornX (factorKin K) f qm d * (1 / ((Nat.factorial 5 : ℂ) * (Nat.factorial 12 : ℂ)) *
        Model.SM.eikonalProp true (R.loopCoeff (11 : Fin 12) j * (ℓ j).1) (η / (2 * qm)) *
          (-(4 * Real.pi : ℂ) ^ 2 * (2 * X) * (Chain.sideConj false I / Model.SM.feynmanDenom false
              ((topS2 X (R.loopCoeff (11 : Fin 12) j * (ℓ j).1) (R.loopCoeff (0 : Fin 12) k * (ℓ k).1)
                ((R.loopCoeff (0 : Fin 12) k : ℝ) • (ℓ k).2) ((R.loopCoeff (11 : Fin 12) j : ℝ) • (ℓ j).2) ρ : ℝ) : ℂ) η) *
            (4 / 3 * K.T.treeQuarkDensity f ⟨R.loopCoeff (11 : Fin 12) j * (ℓ j).1 + X,
              R.loopCoeff (0 : Fin 12) k * (ℓ k).1, (R.loopCoeff (0 : Fin 12) k : ℝ) • (ℓ k).2⟩))) := by
  set lp : ℝ := R.loopCoeff (11 : Fin 12) j * (ℓ j).1 with hlp
  set L := twoCutMom k j (R.loopCoeff (0 : Fin 12) k) (-R.loopCoeff (11 : Fin 12) j) (R.loopCoeff (11 : Fin 12) j) (-X) ρ ℓ
    with hL
  obtain ⟨F1, F2, F3⟩ := lines_outerRight h
  have hc' : ¬ ((![3, 6, 10, 0, 7, 9, 1, 4, 11, 5, 2, 8] : Fin 12 → Fin 12) 0 = 0 ∨ (![3, 6, 10, 0, 7, 9, 1, 4, 11, 5, 2, 8] : Fin 12 → Fin 12) 0 = 1 ∨ (![3, 6, 10, 0, 7, 9, 1, 4, 11, 5, 2, 8] : Fin 12 → Fin 12) 0 = 6 ∨
    (![3, 6, 10, 0, 7, 9, 1, 4, 11, 5, 2, 8] : Fin 12 → Fin 12) 0 = 7 ∨ (![3, 6, 10, 0, 7, 9, 1, 4, 11, 5, 2, 8] : Fin 12 → Fin 12) 0 = 8) := by decide
  have off : ∀ e : Fin 12, e = 2 ∨ e = 9 → OffX ![3, 6, 10, 0, 7, 9, 1, 4, 11, 5, 2, 8] e := by unfold OffX; decide
  have onx : ¬ OffX ![3, 6, 10, 0, 7, 9, 1, 4, 11, 5, 2, 8] 4 := by unfold OffX; decide
  have line := fun {e : Fin 12} {m n : ℤ} (E : LineCo R (0 : Fin 12) (11 : Fin 12) k j e m n) =>
    h.nestLine (by decide) (by decide) rfl (c := 0) (by decide) hc' hq0 K l 0 7 hK ℓ ρ hlp rfl E
  have tx := fun (e : Fin 12) (he : OffX ![3, 6, 10, 0, 7, 9, 1, 4, 11, 5, 2, 8] e) L =>
    h.tx_off (by decide) rfl (c := 0) (by decide) hc' (factorKin K) l 0 7 he L
  obtain ⟨mK, tK⟩ := (line F1).1 (off _ (.inl rfl))
  obtain ⟨mQ, tQ⟩ := (line F2).1 (off _ (.inr rfl))
  have hq1 : (⟨lp + X - ((1 : ℤ) : ℝ) * lp - ((1 : ℤ) : ℝ) * X, ((1 : ℤ) : ℝ) * qm, 0⟩ : LC) = ⟨0, qm, 0⟩ := by
    congr 1 <;> push_cast <;> ring
  have hk1 : (⟨lp + X - ((0 : ℤ) : ℝ) * lp - ((1 : ℤ) : ℝ) * X, ((1 : ℤ) : ℝ) * qm, 0⟩ : LC) = ⟨lp, qm, 0⟩ := by
    congr 1 <;> push_cast <;> ring
  obtain ⟨mS, tS⟩ := h.tx_S hq0 (factorKin K) l 0 7 onx F3 X ℓ ρ
  have R11 : R.loopCoeff (11 : Fin 12) j = -R.loopCoeff (8 : Fin 12) j := (flow_loop f R j).pair 8
  have Lj : (L j).plus = (ℓ j).1 := by rw [hL]; unfold twoCutMom; rw [ite_eq_right h.ne.symm]
  have hv := fun L => h.tx_y (by decide) rfl (c := 0) (by decide) hc' hq0 (factorKin K) l 0 7 L
  have hleg := h.tx_leg K l 0 7 L
  have hLk : (⟨R.loopCoeff (0 : Fin 12) k * (L k).plus, R.loopCoeff (0 : Fin 12) k * (L k).minus,
      (R.loopCoeff (0 : Fin 12) k : ℝ) • (L k).perp⟩ : LC) = ⟨lp + X, R.loopCoeff (0 : Fin 12) k * (ℓ k).1, (R.loopCoeff (0 : Fin 12) k : ℝ) • (ℓ k).2⟩ := by
    have ha0 : (R.loopCoeff (0 : Fin 12) k : ℝ) ≠ 0 := by rcases h.pk with e | e <;> rw [e] <;> norm_num
    rw [hL]; unfold twoCutMom
    rw [ite_eq_left rfl]
    dsimp only
    rw [mul_div_cancel₀ _ ha0, hlp]
    congr 1
    push_cast; ring
  rw [hLk] at hleg
  refine (preIntegrandD_xRight K hpdf l hP hqm hl ⟨Pi.single j 1, L, -ρ ^ 2, true⟩ rfl η d
    ((tx _ (off _ (.inl rfl)) L).trans (mK.trans hk1))
    ((ltCoeff_congr (fun L => tx _ (off _ (.inl rfl)) L) _).trans tK)
    ((tx _ (off _ (.inr rfl)) L).trans (mQ.trans hq1))
    ((ltCoeff_congr (fun L => tx _ (off _ (.inr rfl)) L) _).trans tQ)
    (fun L => congrArg LC.perp (hv L)) ((hv L).trans ?_) hleg.1 hleg.2).trans ?_
  · rw [Lj, hlp]
  · have hw : wilsonFac (realTx K R l 0 7).factorTerm ⟨Pi.single j 1, L, -ρ ^ 2, true⟩ η (4 : Fin 12) =
        -(4 * Real.pi : ℂ) ^ 2 * (2 * X) * (Chain.sideConj false I / Model.SM.feynmanDenom false
          ((topS2 X lp (R.loopCoeff (0 : Fin 12) k * (ℓ k).1) ((R.loopCoeff (0 : Fin 12) k : ℝ) • (ℓ k).2) ((R.loopCoeff (11 : Fin 12) j : ℝ) • (ℓ j).2) ρ : ℝ) : ℂ) η) := by
      unfold wilsonFac propFac
      exact congrArg₂ (fun (x : ℝ) (y : ℂ) => -(4 * Real.pi : ℂ) ^ 2 * (2 * (x : ℂ)) *
        (Chain.sideConj false I / Model.SM.feynmanDenom false y η)) mS tS
    rw [hw]

end DISFact.RegionReal
