import DISFact.Assembly.HardKernelRealNestedPre

/-!
# [P4.h13.reg.c.q] The nested form of `T_{T} T_{T,x} Γ` for both interference cuts

The lines of the nested term at the momenta of the two cuts, the pre-integrand from the pieces of
`HardKernelRealNestedPre.lean`, and the nested form [P4.h13.reg.c.v.d4] of `outerLeftG`, `outerRightG`.
-/

namespace DISFact.RegionReal

open Complex Chain MeasureTheory _root_.DISFact.GE _root_.DISFact.PartonicEval _root_.DISFact.CtGraphs
  _root_.DISFact.OrderTwo _root_.DISFact.HardKernelReal

variable {nf : ℕ} {f : Fin nf}

section General

variable {p : Fin 12 → Fin 12} {hp : ∀ h, p (p h) = h} {sx sy : Bool}

/-- **[P4.h13.reg.c.q.a1] The lines of the nested term** at the momenta of the two cuts: `k̂⁺ = l⁺ + X`. -/
theorem LoopRoute.nestLine {R : MomentumRouting (realG f p hp sx sy)} {hq hg : Fin 12}
    {k j : Fin (realG f p hp sx sy).g.loops} (h : LoopRoute R hq hg k j) (h0 : p 0 ≠ 0 ∧ p 0 ≠ 1) (hg8 : hg = 8 ∨ hg = 11)
    (p8 : p 8 = 11) {c : Fin 12} (hc : c = 0 ∨ c = 1)
    (hc' : ¬ (p c = 0 ∨ p c = 1 ∨ p c = 6 ∨ p c = 7 ∨ p c = 8)) (hq0 : R.qCoeff hg = 0) (K : Kin nf)
    (l : List (UVSub (realG f p hp sx sy))) (qa qb : Fin 12) {X qm : ℝ} (hK : (factorKin K).q = ⟨-X, qm, 0⟩)
    (ℓ : LoopMomenta (realG f p hp sx sy)) (ρ : ℝ) {lp T : ℝ} (hlp : lp = R.loopCoeff hg j * (ℓ j).1)
    (hT : T = ‖(ℓ j).2‖ ^ 2 + ρ ^ 2) {e : Fin 12} {m n : ℤ} (E : LineCo R (0 : Fin 12) hg k j e m n) :
    (OffX p e → (realT01 K R l qa qb).factorTerm.propMom e
        (twoCutMom k j (R.loopCoeff (0 : Fin 12) k) (-R.loopCoeff hg j) (R.loopCoeff hg j) (-X) ρ ℓ) =
          ⟨lp + X - m * lp - n * X, n * qm, 0⟩ ∧
        ltCoeff (realT01 K R l qa qb).factorTerm (Pi.single j 1) e = 0) ∧
    (¬ OffX p e → (e ≠ 0 ∧ e ≠ 1) ∧ p e ≠ 0 ∧ p e ≠ 1 → (realT01 K R l qa qb).factorTerm.propMom e
        (twoCutMom k j (R.loopCoeff (0 : Fin 12) k) (-R.loopCoeff hg j) (R.loopCoeff hg j) (-X) ρ ℓ) =
          ⟨lp + X - m * lp - n * X, n * qm - m * (T / (2 * lp)), -((m : ℝ) • ((R.loopCoeff hg j : ℝ) • (ℓ j).2))⟩ ∧
        ltCoeff (realT01 K R l qa qb).factorTerm (Pi.single j 1) e = -(m * (R.loopCoeff hg j : ℂ))) := by
  obtain ⟨ck, cj, cq⟩ := E
  rw [hq0, mul_zero, sub_zero] at cq
  have ha0 : (R.loopCoeff (0 : Fin 12) k : ℝ) ≠ 0 := by rcases h.pk with e | e <;> rw [e] <;> norm_num
  have hss : (R.loopCoeff hg j : ℝ) * R.loopCoeff hg j = 1 := by rcases h.gj with e | e <;> rw [e] <;> norm_num
  have hn : ‖(R.loopCoeff hg j : ℝ) • (ℓ j).2‖ ^ 2 = ‖(ℓ j).2‖ ^ 2 := by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, sq, hss, one_mul]
  set L := twoCutMom k j (R.loopCoeff (0 : Fin 12) k) (-R.loopCoeff hg j) (R.loopCoeff hg j) (-X) ρ ℓ with hL
  have Lk : (R.loopCoeff (0 : Fin 12) k : ℝ) * (L k).plus = lp + X := by
    rw [hL]; unfold twoCutMom
    rw [ite_eq_left rfl]
    dsimp only
    rw [mul_div_cancel₀ _ ha0, hlp]; push_cast; ring
  have Lj : L j = ⟨(ℓ j).1, R.loopCoeff hg j * (T / (2 * lp)), (ℓ j).2⟩ := by
    rw [hL]; unfold twoCutMom
    rw [ite_eq_right h.ne.symm, LF.onShellMinus, hn, hT, hlp]
    congr 1
    ring
  constructor
  · intro ho
    have hm := fun L => h.mom_off hg8 p8 hc hc' (factorKin K) l qa qb ho L
    constructor
    · refine (hm L).trans ?_
      rw [ck, Lk, Lj, cj, cq, hK]
      simp only [LC.mk.injEq, and_true]
      push_cast; rw [hlp]; ring
    · unfold ltCoeff
      dsimp only
      change (((realT01 (factorKin K) R l qa qb).propMom e _).perp 0 - ((realT01 (factorKin K) R l qa qb).propMom e _).perp 0 : ℝ) = (0 : ℂ)
      rw [hm, hm]
      simp
  · intro ho he
    have hm := fun L => h.mom_x h0 (factorKin K) l qa qb he ho L
    constructor
    · refine (hm L).trans ?_
      rw [ck, Lk, Lj, cj, cq, hK]
      simp only [LC.mk.injEq]
      refine ⟨?_, ?_, ?_⟩
      · push_cast; rw [hlp]; ring
      · push_cast; linear_combination (-(m : ℝ) * (T / (2 * lp))) * hss
      · push_cast; rw [neg_smul, mul_smul]
    · unfold ltCoeff
      dsimp only
      change ((((realT01 (factorKin K) R l qa qb).propMom e _).perp 0 - ((realT01 (factorKin K) R l qa qb).propMom e _).perp 0 : ℝ) : ℂ) = _
      rw [hm, hm, cj]
      simp

/-- **[P4.h13.reg.c.q.a2]** The K-marked cut gluon, with the marked end at the vertex `y`. -/
theorem gluonTermsD_nest (p8 : p 8 = 11) (hcut : Canon.isCut (realG f p hp sx sy) (8 : Fin 12) = true)
    (t : Term (realG f p hp sx sy)) (H : HardSplit (realG f p hp sx sy)) (η : ℝ)
    (g8 : t.gnum (8 : Fin 12) = .feynman) (g11 : t.gnum (11 : Fin 12) = .kGluon) {w : ℝ → ℝ} {W : ℝ}
    (hv : ∀ L, (t.vertexMom (11 : Fin 12) L).perp = 0) (hW : t.vertexMom (11 : Fin 12) H.loops = ⟨W, 0, 0⟩) :
    gluonTermsD t H η (8 : Fin 12) = [(-(1 / (W : ℂ)), .lin [(1, [.vec (cvec wilsonDir)])],
      .lin (fsmul (-1) [(1, [.vec (cvec ⟨-W, 0, 0⟩)]), (-0, [.lT])]))] := by
  have hz : vtxLtCoeff t H.dir (11 : Fin 12) = 0 := by
    unfold vtxLtCoeff
    dsimp only
    rw [hv, hv]
    simp
  have hneg : lcNeg (⟨W, 0, 0⟩ : LC) = ⟨-W, 0, 0⟩ := by simp [lcNeg]
  have hd : LC.dot wilsonDir ⟨W, 0, 0⟩ = W := by simp [LC.dot, wilsonDir]
  unfold gluonTermsD
  dsimp only
  rw [ite_eq_left hcut, p8, g8, g11]
  dsimp only
  unfold vtxLineRev
  rw [hz, hW, hneg, hd]

/-- **[P4.h13.reg.c.q.a3]** The pre-integrand of a nested term of `realG` from its two pieces. -/
theorem preIntegrandD_nest (hs0 : (realG f p hp sx sy).side ((realG f p hp sx sy).g.vtx (p 0)) = true)
    (hs1 : (realG f p hp sx sy).side ((realG f p hp sx sy).g.vtx (p 1)) = false)
    (t : Term (realG f p hp sx sy)) {q : PairProj (realG f p hp sx sy)} (hpp : t.pairProj = [q])
    (hpdf : t.kin.pdf = none) (hb : t.blobMap = none) (H : HardSplit (realG f p hp sx sy)) (η : ℝ) (d : ℂ)
    {hs : List (Fin 12)} {cs : List (ℕ × ℕ)} (hoc : openChain { t with pairProj := [] } = some hs)
    (hcs : pairCuts (Γ := realG f p hp sx sy) hs [q] = some cs)
    (hon : pairOnTargets (Γ := realG f p hp sx sy) hs [q] = false)
    (hh : hs.head? = some 0) (hl : hs.getLast? = some (p 1))
    (hin : innerGluonReps (Γ := realG f p hp sx sy) = [(8 : Fin 12)])
    (htg : tgtGluonReps (Γ := realG f p hp sx sy) = []) (hcl : closedFermionLoops (Γ := realG f p hp sx sy) = 0)
    (hcol : ∀ F : Fin 4 → Fin 4 → Fin 3 → Fin 3 → ℂ,
      ∑ σ ∈ Finset.univ.filter (fun σ : Assign (realG f p hp sx sy) => tgtSpinOnly σ),
        colorFactorD t.factorTerm σ * F (spin4 (.quark f) (σ (0 : Fin 12)).1)
          (spin4 (.antiquark f) (σ (1 : Fin 12)).1) (col3 (.quark f) (σ (0 : Fin 12)).2)
            (col3 (.antiquark f) (σ (1 : Fin 12)).2) = 4 / 3 * ∑ s, ∑ r, ∑ i, F s r i i)
    {cg : ℂ} {e1 e2 : GEnd} (hgt : gluonTermsD t.factorTerm H η (8 : Fin 12) = [(cg, e1, e2)])
    {hard : PhotonMode → List (FTerm (Fin 4 → ℂ))} {rung : List (FTerm (Fin 4 → ℂ))}
    (hpl : ∀ pm, pairPieceLines (Γ := realG f p hp sx sy) t.factorTerm H η pm hs cs [((8 : Fin 12), (cg, e1, e2))] = [hard pm, rung])
    (h1 : ∀ pm, labelsPaired (hard pm) = true) (h2 : labelsPaired rung = true)
    {A : PhotonMode → Matrix (Fin 4) (Fin 4) ℂ} {κ : ℂ}
    (hA : ∀ pm, flatMatD H d (hard pm) = A pm)
    (hB : flatMatD H d rung = κ • ((1 / 2 : ℂ) • DiracModel4.γ (cvec ⟨0, 1, 0⟩)))
    {m : LC} (m0 : t.vertexMom (0 : Fin 12) H.loops = m) (m1 : t.vertexMom (1 : Fin 12) H.loops = lcNeg m) :
    preIntegrandD t H η d = 1 / ((Nat.factorial 5 : ℂ) * (Nat.factorial 12 : ℂ)) * (1 / (4 * Real.pi : ℂ)) *
      (((-(photonSplit d t.factorTerm.kin.projectorP t.factorTerm.kin.q t.factorTerm.kin.Q t.factorTerm.kin.i).1) *
          Matrix.trace (A .metric * ((1 / 2 : ℂ) • DiracModel4.γ (cvec ⟨1, 0, 0⟩))) +
        (photonSplit d t.factorTerm.kin.projectorP t.factorTerm.kin.q t.factorTerm.kin.Q t.factorTerm.kin.i).2 *
          Matrix.trace (A .momenta * ((1 / 2 : ℂ) • DiracModel4.γ (cvec ⟨1, 0, 0⟩)))) * cg * κ *
        (4 / 3 * t.kin.T.treeQuarkDensity f m)) := by
  have hT : (List.finRange (realG f p hp sx sy).g.nV).find? (fun v => (realG f p hp sx sy).g.kind v == .target) =
      some (0 : Fin 5) := by simp (config := {decide := true}) [List.finRange_succ]
  have hk1 : (realG f p hp sx sy).g.pair (p 1) = (1 : Fin 12) := hp 1
  rw [preIntegrandD_eq_PPD t hpdf (by simp [hpp]),
    preIntegrandPPD_of_not_pairOnTargets _ _ _ (pairChain_of_pairCuts t hs cs hoc (hpp ▸ hcs)) hT (hpp ▸ hon) H η d,
    preIntegrandPPN_lin t H η d (0 : Fin 5) (hpp ▸ hcs) hh hl hin htg hgt hcl hpl h1 h2 hA hB]
  refine congrArg _ (Eq.trans (Finset.sum_congr rfl fun σ _ => ?_)
    (sum_target hs0 hs1 t t.factorTerm hb H.loops m0 m1 hcol _))
  rw [hk1, Matrix.smul_apply, smul_eq_mul, mul_assoc (_ * cg)]
  rfl

end General

/-- **[P4.h13.reg.c.q.d1]** The constant of the nested term. -/
noncomputable def nestC (K : Kin nf) (f : Fin nf) (X qm : ℝ) (ε : ℂ) : ℂ :=
  1 / ((Nat.factorial 5 : ℂ) * (Nat.factorial 12 : ℂ)) * (1 / (4 * Real.pi : ℂ)) *
    ((photonSplit (4 - 2 * ε) K.projectorP K.q K.Q K.i).1 * ((2 - (4 - 2 * ε)) * (4 * qm ^ 2)) * (2 * X) * (4 / 3) *
      ((4 * Real.pi) ^ 2 * (K.charge f : ℂ) ^ 2))

set_option maxHeartbeats 3200000 in
/-- **[P4.h13.reg.c.q.l1] The pre-integrand of the nested term**: the interference, gluon from the left target leg. -/
theorem preIntegrandD_nestLeft {R : MomentumRouting (outerLeftG f)} {k j : Fin (outerLeftG f).g.loops}
    (h : LoopRoute R (2 : Fin 12) (8 : Fin 12) k j) (hq0 : R.qCoeff (8 : Fin 12) = 0) (K : Kin nf) (hpdf : K.pdf = none)
    (l : List (UVSub (outerLeftG f))) {P X qm : ℝ} (hK : (factorKin K).q = ⟨-X, qm, 0⟩) (hP : (factorKin K).projectorP = ⟨P, 0, 0⟩)
    (ℓ : LoopMomenta (outerLeftG f)) (ρ η : ℝ) (ε : ℂ) (hl : 0 < R.loopCoeff (8 : Fin 12) j * (ℓ j).1) :
    preIntegrandD (realT01 K R l 6 1) ⟨Pi.single j 1, twoCutMom k j (R.loopCoeff (0 : Fin 12) k)
        (-R.loopCoeff (8 : Fin 12) j) (R.loopCoeff (8 : Fin 12) j) (-X) ρ ℓ, -ρ ^ 2, true⟩ η (4 - 2 * ε) =
      nestC (factorKin K) f X qm ε * K.T.treeQuarkDensity f ⟨R.loopCoeff (8 : Fin 12) j * (ℓ j).1 + X,
        R.loopCoeff (0 : Fin 12) k * (ℓ k).1, (R.loopCoeff (0 : Fin 12) k : ℝ) • (ℓ k).2⟩ *
        nestG true qm X η (R.loopCoeff (8 : Fin 12) j * (ℓ j).1) (‖(ℓ j).2‖ ^ 2 + ρ ^ 2) := by
  set lp : ℝ := R.loopCoeff (8 : Fin 12) j * (ℓ j).1 with hlp
  set T : ℝ := ‖(ℓ j).2‖ ^ 2 + ρ ^ 2 with hT
  set L := twoCutMom k j (R.loopCoeff (0 : Fin 12) k) (-R.loopCoeff (8 : Fin 12) j) (R.loopCoeff (8 : Fin 12) j) (-X) ρ ℓ
    with hL
  set H : HardSplit (outerLeftG f) := ⟨Pi.single j 1, L, -ρ ^ 2, true⟩ with hH
  obtain ⟨F1, F2, F3⟩ := lines_outerLeft h
  have hc' : ¬ ((![7, 4, 10, 6, 1, 9, 3, 0, 11, 5, 2, 8] : Fin 12 → Fin 12) 1 = 0 ∨ (![7, 4, 10, 6, 1, 9, 3, 0, 11, 5, 2, 8] : Fin 12 → Fin 12) 1 = 1 ∨ (![7, 4, 10, 6, 1, 9, 3, 0, 11, 5, 2, 8] : Fin 12 → Fin 12) 1 = 6 ∨
    (![7, 4, 10, 6, 1, 9, 3, 0, 11, 5, 2, 8] : Fin 12 → Fin 12) 1 = 7 ∨ (![7, 4, 10, 6, 1, 9, 3, 0, 11, 5, 2, 8] : Fin 12 → Fin 12) 1 = 8) := by decide
  have off : ∀ e : Fin 12, e = 9 ∨ e = 2 → OffX ![7, 4, 10, 6, 1, 9, 3, 0, 11, 5, 2, 8] e := by unfold OffX; decide
  have onx : ¬ OffX ![7, 4, 10, 6, 1, 9, 3, 0, 11, 5, 2, 8] 6 := by unfold OffX; decide
  have line := fun {e : Fin 12} {m n : ℤ} (E : LineCo R (0 : Fin 12) (8 : Fin 12) k j e m n) =>
    h.nestLine (by decide) (by decide) rfl (c := 1) (by decide) hc' hq0 K l 6 1 hK ℓ ρ hlp hT E
  obtain ⟨mK, tK⟩ := (line F3).1 (off _ (.inl rfl))
  obtain ⟨mQ, tQ⟩ := (line F2).1 (off _ (.inr rfl))
  obtain ⟨mS, tS⟩ := (line F1).2 onx (by decide)
  set t := (realT01 K R l 6 1).factorTerm with ht
  have hins : ∀ h, t.ins h = 1 := fun _ => rfl
  have hres : ∀ h, t.res h = none := fun _ => rfl
  have hv := fun L => h.vertexMom_y (by decide) rfl (c := 1) (by decide) hc' hq0 (factorKin K) l 6 1 L
  have g8 : t.gnum (8 : Fin 12) = .feynman := by
    simp (config := {decide := true}) [ht, Term.factorTerm, pairRegionTerm, addPair, kGluonsExcept, hardAttach, onShellHard,
      momProj, Term.base]
  have g11 : t.gnum (11 : Fin 12) = .kGluon := by
    simp (config := {decide := true}) [ht, Term.factorTerm, pairRegionTerm, addPair, kGluonsExcept, hardAttach, onShellHard,
      momProj, Term.base]
  have Lj : (L j).plus = (ℓ j).1 := by rw [hL]; unfold twoCutMom; rw [ite_eq_right h.ne.symm]
  set W : ℝ := R.loopCoeff (11 : Fin 12) j * (ℓ j).1 with hW
  have hW0 : W ≠ 0 := by
    have hx : R.loopCoeff (11 : Fin 12) j = -R.loopCoeff (8 : Fin 12) j := (flow_loop f R j).pair 8
    intro hh
    have : W = lp ∨ W = -lp := by
      rw [hW, hlp]
      first
        | exact .inl rfl
        | exact .inr (by rw [hx]; push_cast; ring)
    rcases this with e | e <;> rw [e] at hh <;> linarith
  have hgt := gluonTermsD_nest (w := id) (W := W) rfl rfl t H η g8 g11 (fun L => by rw [ht]; exact congrArg LC.perp (hv L))
    (by refine (hv L).trans ?_; rw [Lj])
  have LK := line_prop t hins hres H η (ho := (9 : Fin 12)) rfl rfl
  have LQ := line_cut t hins hres H η (ho := (2 : Fin 12)) rfl rfl rfl
  have LS := line_prop t hins hres H η (ho := (6 : Fin 12)) rfl rfl
  have hq1 : (⟨lp + X - ((1 : ℤ) : ℝ) * lp - ((1 : ℤ) : ℝ) * X, ((1 : ℤ) : ℝ) * qm, 0⟩ : LC) = ⟨0, qm, 0⟩ := by
    congr 1 <;> push_cast <;> ring
  have hk1 : (⟨lp + X - ((0 : ℤ) : ℝ) * lp - ((1 : ℤ) : ℝ) * X, ((1 : ℤ) : ℝ) * qm, 0⟩ : LC) = ⟨lp, qm, 0⟩ := by
    congr 1 <;> push_cast <;> ring
  rw [hq1] at mQ
  rw [hk1] at mK
  have zK : sqD t H (9 : Fin 12) = ((2 * lp * qm : ℝ) : ℂ) := by
    unfold sqD
    rw [mK, tK]
    simp only [LC.dot, inner_zero_left]
    push_cast; ring
  have zS : sqD t H (6 : Fin 12) = ((-(T * (lp + X) / lp) : ℝ) : ℂ) := by
    have hss : (R.loopCoeff (8 : Fin 12) j : ℝ) * R.loopCoeff (8 : Fin 12) j = 1 := by
      rcases h.gj with e | e <;> rw [e] <;> norm_num
    have hssC : (R.loopCoeff (8 : Fin 12) j : ℂ) * R.loopCoeff (8 : Fin 12) j = 1 := by exact_mod_cast hss
    unfold sqD
    rw [mS, tS, neg_sq, mul_pow, sq (R.loopCoeff (8 : Fin 12) j : ℂ), hssC, ← ofReal_intCast, ← ofReal_one, ← ofReal_pow, ← ofReal_mul,
      ← ofReal_mul, ← ofReal_add]
    refine congrArg _ ?_
    simp only [LC.dot, inner_neg_neg, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
    have hTn : ‖((1 : ℤ) : ℝ) • ((R.loopCoeff (8 : Fin 12) j : ℝ) • (ℓ j).2)‖ ^ 2 = T - ρ ^ 2 := by
      rw [Int.cast_one, one_smul, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, sq (R.loopCoeff (8 : Fin 12) j : ℝ), hss, hT]
      ring
    rw [hTn, show H.lsq = -ρ ^ 2 from rfl]
    have hl0 := hl.ne'
    push_cast
    field_simp
    ring
  have pK : propFac t H η (9 : Fin 12) = Chain.sideConj false I / Model.SM.feynmanDenom false ((2 * lp * qm : ℝ) : ℂ) η := by
    unfold propFac; rw [zK]; rfl
  have pS : propFac t H η (6 : Fin 12) = Chain.sideConj true I / Model.SM.feynmanDenom true ((-(T * (lp + X) / lp) : ℝ) : ℂ) η := by
    unfold propFac; rw [zS]; rfl
  rw [mK, tK, pK] at LK
  rw [mQ, tQ] at LQ
  rw [mS, tS, pS] at LS
  set S : LC := ⟨lp + X - ((1 : ℤ) : ℝ) * lp - ((0 : ℤ) : ℝ) * X, ((0 : ℤ) : ℝ) * qm - ((1 : ℤ) : ℝ) * (T / (2 * lp)),
    -(((1 : ℤ) : ℝ) • ((R.loopCoeff (8 : Fin 12) j : ℝ) • (ℓ j).2))⟩ with hS
  have hSp : S.plus = X := by rw [hS]; push_cast; ring
  have V1 := fun pm => vertex_current t H pm [((8 : Fin 12), (-(1 / (W : ℂ)), .lin [(1, [.vec (cvec wilsonDir)])],
      .lin (fsmul (-1) [(1, [.vec (cvec ⟨-W, 0, 0⟩)]), (-0, [.lT])])))] (ho := (2 : Fin 12)) (f := f) rfl
  have V2 := fun pm => vertex_current t H pm [((8 : Fin 12), (-(1 / (W : ℂ)), .lin [(1, [.vec (cvec wilsonDir)])],
      .lin (fsmul (-1) [(1, [.vec (cvec ⟨-W, 0, 0⟩)]), (-0, [.lT])])))] (ho := (4 : Fin 12)) (f := f) rfl
  have VY := fun pm => vertex_lin t H pm (ho := (9 : Fin 12)) (hg := (11 : Fin 12)) (r := (8 : Fin 12)) (f := f) (-(1 / (W : ℂ)))
    (e1 := .lin [(1, [.vec (cvec wilsonDir)])]) (e2 := .lin (fsmul (-1) [(1, [.vec (cvec ⟨-W, 0, 0⟩)]), (-0, [.lT])])) rfl
    (by simp (config := {decide := true}) [findField, hList, List.finRange_succ]) rfl rfl
  have VX := fun pm => vertex_lin t H pm (ho := (6 : Fin 12)) (hg := (8 : Fin 12)) (r := (8 : Fin 12)) (f := f) (-(1 / (W : ℂ)))
    (e1 := .lin [(1, [.vec (cvec wilsonDir)])]) (e2 := .lin (fsmul (-1) [(1, [.vec (cvec ⟨-W, 0, 0⟩)]), (-0, [.lT])])) rfl
    (by simp (config := {decide := true}) [findField, hList, List.finRange_succ]) rfl rfl
  have T0 := line_target t hins H η (ho := (0 : Fin 12)) rfl
  have T1 := line_target t hins H η (ho := (4 : Fin 12)) rfl
  have hleg := h.leg_nest K l 6 1 L
  have hLk : (⟨R.loopCoeff (0 : Fin 12) k * (L k).plus, R.loopCoeff (0 : Fin 12) k * (L k).minus,
      (R.loopCoeff (0 : Fin 12) k : ℝ) • (L k).perp⟩ : LC) =
      ⟨lp + X, R.loopCoeff (0 : Fin 12) k * (ℓ k).1, (R.loopCoeff (0 : Fin 12) k : ℝ) • (ℓ k).2⟩ := by
    have ha0 : (R.loopCoeff (0 : Fin 12) k : ℝ) ≠ 0 := by rcases h.pk with e | e <;> rw [e] <;> norm_num
    rw [hL]; unfold twoCutMom
    rw [ite_eq_left rfl]
    dsimp only
    rw [mul_div_cancel₀ _ ha0, hlp]
    congr 1
    push_cast; ring
  rw [hLk] at hleg
  have hP' : t.kin.projectorP = ⟨P, 0, 0⟩ := hP
  have hpre := preIntegrandD_nest (p := ![7, 4, 10, 6, 1, 9, 3, 0, 11, 5, 2, 8]) (sx := true) (sy := false) rfl rfl (realT01 K R l 6 1)
    (q := .quark (6 : Fin 12) (1 : Fin 12)) rfl hpdf rfl H η (4 - 2 * ε) (hs := [(0 : Fin 12), 6, 2, 9, 4]) (cs := [(1, 4)]) (by
      simp (config := {decide := true}) [openChain, pairRegionTerm, addPair, kGluonsExcept, onShellHard, momProj,
        Term.base, hList, walkQuark, nextQuark, findField, List.finRange_succ, List.find?, List.filter, hpdf]) (by
      simp (config := {decide := true}) [pairCuts, pairPos, pairFlow, pairPosAt, pairNested]) (by
      simp (config := {decide := true}) [pairOnTargets]) rfl rfl (by
      simp (config := {decide := true}) [innerGluonReps, gluonReps, List.finRange_succ]) (by
      simp (config := {decide := true}) [tgtGluonReps, gluonReps, List.finRange_succ]) (by
      refine closedFermionLoops_of_uncut (a := false) rfl ?_
      simp (config := {decide := true}) [uncutFermionLoops, walkQuark, nextQuark, findField, hList, List.finRange_succ])
    (colourSum_real (p := ![7, 4, 10, 6, 1, 9, 3, 0, 11, 5, 2, 8]) (sx := true) (sy := false) f _
      ![0, 2, 1, 1, 2, 2, 1, 0, 0, 2, 1, 0] 2 (by decide) (by decide) rfl rfl rfl rfl rfl (by decide)
      rfl rfl (by decide) (by
      intro c hc h23 h45 h h8 h11
      have e0 := hc 0 (by decide) (by decide)
      have e1 := hc 1 (by decide) (by decide)
      have e2 := hc 2 (by decide) (by decide)
      have e4 := hc 4 (by decide) (by decide)
      have e5 := hc 5 (by decide) (by decide)
      have e6 := hc 6 (by decide) (by decide)
      have e9 := hc 9 (by decide) (by decide)
      simp at e0 e1 e2 e4 e5 e6 e9
      fin_cases h <;> simp at h8 h11 ⊢ <;> grind)) hgt
    (hard := fun pm => hardFlat t pm (Chain.sideConj false (I * (t.kin.charge f : ℂ))) (Chain.sideConj false I / Model.SM.feynmanDenom false ((2 * lp * qm : ℝ) : ℂ) η)
      (Chain.sideConj false (I * (4 * Real.pi : ℝ))) 1 (Chain.sideConj true (I * (t.kin.charge f : ℂ))) (cvec ⟨lp, qm, 0⟩) (cvec ⟨-W, 0, 0⟩) (cvec ⟨0, qm, 0⟩))
    (rung := [(1 / 2 * ((Chain.sideConj true I / Model.SM.feynmanDenom true ((-(T * (lp + X) / lp) : ℝ) : ℂ) η) * Chain.sideConj true (I * (4 * Real.pi : ℝ))), [.vec (cvec ⟨0, 1, 0⟩), .vec (cvec S), .vec (cvec wilsonDir)]),
        (1 / 2 * ((Chain.sideConj true I / Model.SM.feynmanDenom true ((-(T * (lp + X) / lp) : ℝ) : ℂ) η) * -(((1 : ℤ) : ℂ) * (R.loopCoeff (8 : Fin 12) j : ℂ)) * Chain.sideConj true (I * (4 * Real.pi : ℝ))), [.vec (cvec ⟨0, 1, 0⟩), .lT, .vec (cvec wilsonDir)])])
    (fun pm => by
      refine (pairPieceLines_outer t H η pm (0 : Fin 12) 6 2 9 4 _).1.trans ?_
      dsimp only
      rw [LK, LQ, LS, T0, T1]
      have v1 := V1 pm
      have v2 := V2 pm
      have vy := VY pm
      have vx := VX pm
      refine congrArg₂ (fun x y => [x, y]) ?_ ?_
      · unfold hardFlat
        exact congrArg₂ fmul v2 (congrArg (fmul _) (congrArg₂ fmul vy (congrArg (fmul _) (congrArg₂ fmul v1 rfl))))
      · refine (congrArg (fun z => fmul (fmul [(1, [])] fone) (fmul gPlusLine (fmul _ (fmul z (fmul [(1, [])] fone))))) vx).trans ?_
        simp [fmul, fsmul, fone, gPlusLine]
        try ring_nf
        try trivial)
    (fun pm => labelsPaired_hardFlat t pm _ _ _ _ _ _ _ _) (by simp [labelsPaired])
    (fun pm => flatMatD_hardFlat H rfl t pm _ _ _ _ _ _ _ _) (flatMatD_rungFlat H rfl _ _ _ S) hleg.1 hleg.2
  refine hpre.trans ?_
  have tr := fun pm => (trace_hardThree t hP' (4 - 2 * ε) lp qm (-W) pm).1
  have tr1 := tr .metric
  have tr2 := tr .momenta
  dsimp only at tr1 tr2
  simp only [smul_mul_assoc, Matrix.trace_smul, tr1, tr2, smul_eq_mul, hSp]
  have hkin : (realT01 K R l 6 1).factorTerm.kin = factorKin K := rfl
  have hch' : (factorKin K).charge f = K.charge f := rfl
  have hkT : (realT01 K R l 6 1).kin.T = K.T := rfl
  rw [hkin, hkT]
  unfold nestC nestG
  rw [hch']
  have hw' : (W : ℂ) * (W : ℂ)⁻¹ = 1 := mul_inv_cancel₀ (by exact_mod_cast hW0)
  have hI : I ^ 6 = -1 := by rw [show (6 : ℕ) = 2 * 3 by rfl, pow_mul, I_sq]; norm_num
  simp only [Chain.sideConj, Bool.not_true, Bool.not_false, Complex.star_def, map_mul, map_ofNat, conj_I, conj_ofReal, ↓reduceIte, Bool.false_eq_true]
  push_cast
  generalize Model.SM.feynmanDenom true _ η = D1
  generalize Model.SM.feynmanDenom false _ η = D2
  generalize (photonSplit (4 - 2 * ε) _ _ _ _).1 = a1
  generalize K.T.treeQuarkDensity f _ = dn
  linear_combination (-(1 / ((Nat.factorial 5 : ℂ) * (Nat.factorial 12 : ℂ)) * (1 / (4 * Real.pi : ℂ)) *
    (a1 * ((2 - (4 - 2 * ε)) * (4 * (qm : ℂ) ^ 2)) * (2 * X) * (4 / 3) * ((4 * Real.pi) ^ 2 * (K.charge f : ℂ) ^ 2)) * dn *
      (D1⁻¹ * D2⁻¹))) * (I ^ 6 * hw' + hI)


/-- **[P4.h13.reg.c.q.l2] The nested form** [P4.h13.reg.c.v.d4] of the interference, gluon from the left target leg. -/
theorem nestForm_outerLeft {R : MomentumRouting (outerLeftG f)} {k j : Fin (outerLeftG f).g.loops}
    (h : LoopRoute R (2 : Fin 12) (8 : Fin 12) k j) (hq0 : R.qCoeff (8 : Fin 12) = 0) (K : Kin nf) (hpdf : K.pdf = none)
    (l : List (UVSub (outerLeftG f))) {P x qm : ℝ} (hK : (factorKin K).q = ⟨-(x * P), qm, 0⟩)
    (hP : (factorKin K).projectorP = ⟨P, 0, 0⟩) :
    NestForm (realT01 K R l 6 1) k j (2 : Fin 12) (8 : Fin 12) (R.loopCoeff (0 : Fin 12) k)
      (R.loopCoeff (8 : Fin 12) j) true P x qm (nestC (factorKin K) f (x * P) qm) (K.T.treeQuarkDensity f) where
  two := by
    obtain ⟨c1, c2, c3⟩ : LineCo R (0 : Fin 12) (8 : Fin 12) k j (2 : Fin 12) 1 1 := (lines_outerLeft h).2.1
    refine h.twoCutNest (by decide) (by decide) rfl (c := 1) (by decide) (by decide) hq0 K l 6 1 (.inl ?_) (by decide) (by decide)
      (by unfold OffX; decide) (by unfold OffX; decide) (by decide) c1 (by rw [c2, one_mul]) (by rw [c3, one_mul])
    simp (config := {decide := true}) [cutReps, Canon.isCut, List.finRange_succ]
  loops := by simp [FGraph.loops]
  pdf := hpdf
  pct := rfl
  ons := (insertions_outerLeft f R _ rfl).2
  shape := h.shape
  q := hK
  pre := fun ℓ ρ η ε _ _ hl => preIntegrandD_nestLeft h hq0 K hpdf l hK hP ℓ ρ η ε hl

set_option maxHeartbeats 3200000 in
/-- **[P4.h13.reg.c.q.r1] The pre-integrand of the nested term**: the interference, gluon from the right target leg. -/
theorem preIntegrandD_nestRight {R : MomentumRouting (outerRightG f)} {k j : Fin (outerRightG f).g.loops}
    (h : LoopRoute R (9 : Fin 12) (11 : Fin 12) k j) (hq0 : R.qCoeff (11 : Fin 12) = 0) (K : Kin nf) (hpdf : K.pdf = none)
    (l : List (UVSub (outerRightG f))) {P X qm : ℝ} (hK : (factorKin K).q = ⟨-X, qm, 0⟩) (hP : (factorKin K).projectorP = ⟨P, 0, 0⟩)
    (ℓ : LoopMomenta (outerRightG f)) (ρ η : ℝ) (ε : ℂ) (hl : 0 < R.loopCoeff (11 : Fin 12) j * (ℓ j).1) :
    preIntegrandD (realT01 K R l 0 7) ⟨Pi.single j 1, twoCutMom k j (R.loopCoeff (0 : Fin 12) k)
        (-R.loopCoeff (11 : Fin 12) j) (R.loopCoeff (11 : Fin 12) j) (-X) ρ ℓ, -ρ ^ 2, true⟩ η (4 - 2 * ε) =
      nestC (factorKin K) f X qm ε * K.T.treeQuarkDensity f ⟨R.loopCoeff (11 : Fin 12) j * (ℓ j).1 + X,
        R.loopCoeff (0 : Fin 12) k * (ℓ k).1, (R.loopCoeff (0 : Fin 12) k : ℝ) • (ℓ k).2⟩ *
        nestG false qm X η (R.loopCoeff (11 : Fin 12) j * (ℓ j).1) (‖(ℓ j).2‖ ^ 2 + ρ ^ 2) := by
  set lp : ℝ := R.loopCoeff (11 : Fin 12) j * (ℓ j).1 with hlp
  set T : ℝ := ‖(ℓ j).2‖ ^ 2 + ρ ^ 2 with hT
  set L := twoCutMom k j (R.loopCoeff (0 : Fin 12) k) (-R.loopCoeff (11 : Fin 12) j) (R.loopCoeff (11 : Fin 12) j) (-X) ρ ℓ
    with hL
  set H : HardSplit (outerRightG f) := ⟨Pi.single j 1, L, -ρ ^ 2, true⟩ with hH
  obtain ⟨F1, F2, F3⟩ := lines_outerRight h
  have hc' : ¬ ((![3, 6, 10, 0, 7, 9, 1, 4, 11, 5, 2, 8] : Fin 12 → Fin 12) 0 = 0 ∨ (![3, 6, 10, 0, 7, 9, 1, 4, 11, 5, 2, 8] : Fin 12 → Fin 12) 0 = 1 ∨ (![3, 6, 10, 0, 7, 9, 1, 4, 11, 5, 2, 8] : Fin 12 → Fin 12) 0 = 6 ∨
    (![3, 6, 10, 0, 7, 9, 1, 4, 11, 5, 2, 8] : Fin 12 → Fin 12) 0 = 7 ∨ (![3, 6, 10, 0, 7, 9, 1, 4, 11, 5, 2, 8] : Fin 12 → Fin 12) 0 = 8) := by decide
  have off : ∀ e : Fin 12, e = 2 ∨ e = 9 → OffX ![3, 6, 10, 0, 7, 9, 1, 4, 11, 5, 2, 8] e := by unfold OffX; decide
  have onx : ¬ OffX ![3, 6, 10, 0, 7, 9, 1, 4, 11, 5, 2, 8] 4 := by unfold OffX; decide
  have line := fun {e : Fin 12} {m n : ℤ} (E : LineCo R (0 : Fin 12) (11 : Fin 12) k j e m n) =>
    h.nestLine (by decide) (by decide) rfl (c := 0) (by decide) hc' hq0 K l 0 7 hK ℓ ρ hlp hT E
  obtain ⟨mK, tK⟩ := (line F1).1 (off _ (.inl rfl))
  obtain ⟨mQ, tQ⟩ := (line F2).1 (off _ (.inr rfl))
  obtain ⟨mS, tS⟩ := (line F3).2 onx (by decide)
  set t := (realT01 K R l 0 7).factorTerm with ht
  have hins : ∀ h, t.ins h = 1 := fun _ => rfl
  have hres : ∀ h, t.res h = none := fun _ => rfl
  have hv := fun L => h.vertexMom_y (by decide) rfl (c := 0) (by decide) hc' hq0 (factorKin K) l 0 7 L
  have g8 : t.gnum (8 : Fin 12) = .feynman := by
    simp (config := {decide := true}) [ht, Term.factorTerm, pairRegionTerm, addPair, kGluonsExcept, hardAttach, onShellHard,
      momProj, Term.base]
  have g11 : t.gnum (11 : Fin 12) = .kGluon := by
    simp (config := {decide := true}) [ht, Term.factorTerm, pairRegionTerm, addPair, kGluonsExcept, hardAttach, onShellHard,
      momProj, Term.base]
  have Lj : (L j).plus = (ℓ j).1 := by rw [hL]; unfold twoCutMom; rw [ite_eq_right h.ne.symm]
  set W : ℝ := R.loopCoeff (11 : Fin 12) j * (ℓ j).1 with hW
  have hW0 : W ≠ 0 := by
    have hx : R.loopCoeff (11 : Fin 12) j = -R.loopCoeff (8 : Fin 12) j := (flow_loop f R j).pair 8
    intro hh
    have : W = lp ∨ W = -lp := by
      rw [hW, hlp]
      first
        | exact .inl rfl
        | exact .inr (by rw [hx]; push_cast; ring)
    rcases this with e | e <;> rw [e] at hh <;> linarith
  have hgt := gluonTermsD_nest (w := id) (W := W) rfl rfl t H η g8 g11 (fun L => by rw [ht]; exact congrArg LC.perp (hv L))
    (by refine (hv L).trans ?_; rw [Lj])
  have LK := line_prop t hins hres H η (ho := (2 : Fin 12)) rfl rfl
  have LQ := line_cut t hins hres H η (ho := (9 : Fin 12)) rfl rfl rfl
  have LS := line_prop t hins hres H η (ho := (4 : Fin 12)) rfl rfl
  have hq1 : (⟨lp + X - ((1 : ℤ) : ℝ) * lp - ((1 : ℤ) : ℝ) * X, ((1 : ℤ) : ℝ) * qm, 0⟩ : LC) = ⟨0, qm, 0⟩ := by
    congr 1 <;> push_cast <;> ring
  have hk1 : (⟨lp + X - ((0 : ℤ) : ℝ) * lp - ((1 : ℤ) : ℝ) * X, ((1 : ℤ) : ℝ) * qm, 0⟩ : LC) = ⟨lp, qm, 0⟩ := by
    congr 1 <;> push_cast <;> ring
  rw [hq1] at mQ
  rw [hk1] at mK
  have zK : sqD t H (2 : Fin 12) = ((2 * lp * qm : ℝ) : ℂ) := by
    unfold sqD
    rw [mK, tK]
    simp only [LC.dot, inner_zero_left]
    push_cast; ring
  have zS : sqD t H (4 : Fin 12) = ((-(T * (lp + X) / lp) : ℝ) : ℂ) := by
    have hss : (R.loopCoeff (11 : Fin 12) j : ℝ) * R.loopCoeff (11 : Fin 12) j = 1 := by
      rcases h.gj with e | e <;> rw [e] <;> norm_num
    have hssC : (R.loopCoeff (11 : Fin 12) j : ℂ) * R.loopCoeff (11 : Fin 12) j = 1 := by exact_mod_cast hss
    unfold sqD
    rw [mS, tS, neg_sq, mul_pow, sq (R.loopCoeff (11 : Fin 12) j : ℂ), hssC, ← ofReal_intCast, ← ofReal_one, ← ofReal_pow, ← ofReal_mul,
      ← ofReal_mul, ← ofReal_add]
    refine congrArg _ ?_
    simp only [LC.dot, inner_neg_neg, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
    have hTn : ‖((1 : ℤ) : ℝ) • ((R.loopCoeff (11 : Fin 12) j : ℝ) • (ℓ j).2)‖ ^ 2 = T - ρ ^ 2 := by
      rw [Int.cast_one, one_smul, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, sq (R.loopCoeff (11 : Fin 12) j : ℝ), hss, hT]
      ring
    rw [hTn, show H.lsq = -ρ ^ 2 from rfl]
    have hl0 := hl.ne'
    push_cast
    field_simp
    ring
  have pK : propFac t H η (2 : Fin 12) = Chain.sideConj true I / Model.SM.feynmanDenom true ((2 * lp * qm : ℝ) : ℂ) η := by
    unfold propFac; rw [zK]; rfl
  have pS : propFac t H η (4 : Fin 12) = Chain.sideConj false I / Model.SM.feynmanDenom false ((-(T * (lp + X) / lp) : ℝ) : ℂ) η := by
    unfold propFac; rw [zS]; rfl
  rw [mK, tK, pK] at LK
  rw [mQ, tQ] at LQ
  rw [mS, tS, pS] at LS
  set S : LC := ⟨lp + X - ((1 : ℤ) : ℝ) * lp - ((0 : ℤ) : ℝ) * X, ((0 : ℤ) : ℝ) * qm - ((1 : ℤ) : ℝ) * (T / (2 * lp)),
    -(((1 : ℤ) : ℝ) • ((R.loopCoeff (11 : Fin 12) j : ℝ) • (ℓ j).2))⟩ with hS
  have hSp : S.plus = X := by rw [hS]; push_cast; ring
  have V1 := fun pm => vertex_current t H pm [((8 : Fin 12), (-(1 / (W : ℂ)), .lin [(1, [.vec (cvec wilsonDir)])],
      .lin (fsmul (-1) [(1, [.vec (cvec ⟨-W, 0, 0⟩)]), (-0, [.lT])])))] (ho := (2 : Fin 12)) (f := f) rfl
  have V2 := fun pm => vertex_current t H pm [((8 : Fin 12), (-(1 / (W : ℂ)), .lin [(1, [.vec (cvec wilsonDir)])],
      .lin (fsmul (-1) [(1, [.vec (cvec ⟨-W, 0, 0⟩)]), (-0, [.lT])])))] (ho := (4 : Fin 12)) (f := f) rfl
  have VY := fun pm => vertex_lin t H pm (ho := (9 : Fin 12)) (hg := (11 : Fin 12)) (r := (8 : Fin 12)) (f := f) (-(1 / (W : ℂ)))
    (e1 := .lin [(1, [.vec (cvec wilsonDir)])]) (e2 := .lin (fsmul (-1) [(1, [.vec (cvec ⟨-W, 0, 0⟩)]), (-0, [.lT])])) rfl
    (by simp (config := {decide := true}) [findField, hList, List.finRange_succ]) rfl rfl
  have VX := fun pm => vertex_lin t H pm (ho := (6 : Fin 12)) (hg := (8 : Fin 12)) (r := (8 : Fin 12)) (f := f) (-(1 / (W : ℂ)))
    (e1 := .lin [(1, [.vec (cvec wilsonDir)])]) (e2 := .lin (fsmul (-1) [(1, [.vec (cvec ⟨-W, 0, 0⟩)]), (-0, [.lT])])) rfl
    (by simp (config := {decide := true}) [findField, hList, List.finRange_succ]) rfl rfl
  have T0 := line_target t hins H η (ho := (0 : Fin 12)) rfl
  have T1 := line_target t hins H η (ho := (6 : Fin 12)) rfl
  have hleg := h.leg_nest K l 0 7 L
  have hLk : (⟨R.loopCoeff (0 : Fin 12) k * (L k).plus, R.loopCoeff (0 : Fin 12) k * (L k).minus,
      (R.loopCoeff (0 : Fin 12) k : ℝ) • (L k).perp⟩ : LC) =
      ⟨lp + X, R.loopCoeff (0 : Fin 12) k * (ℓ k).1, (R.loopCoeff (0 : Fin 12) k : ℝ) • (ℓ k).2⟩ := by
    have ha0 : (R.loopCoeff (0 : Fin 12) k : ℝ) ≠ 0 := by rcases h.pk with e | e <;> rw [e] <;> norm_num
    rw [hL]; unfold twoCutMom
    rw [ite_eq_left rfl]
    dsimp only
    rw [mul_div_cancel₀ _ ha0, hlp]
    congr 1
    push_cast; ring
  rw [hLk] at hleg
  have hP' : t.kin.projectorP = ⟨P, 0, 0⟩ := hP
  have hpre := preIntegrandD_nest (p := ![3, 6, 10, 0, 7, 9, 1, 4, 11, 5, 2, 8]) (sx := false) (sy := true) rfl rfl (realT01 K R l 0 7)
    (q := .quark (0 : Fin 12) (7 : Fin 12)) rfl hpdf rfl H η (4 - 2 * ε) (hs := [(0 : Fin 12), 2, 9, 4, 6]) (cs := [(0, 3)]) (by
      simp (config := {decide := true}) [openChain, pairRegionTerm, addPair, kGluonsExcept, onShellHard, momProj,
        Term.base, hList, walkQuark, nextQuark, findField, List.finRange_succ, List.find?, List.filter, hpdf]) (by
      simp (config := {decide := true}) [pairCuts, pairPos, pairFlow, pairPosAt, pairNested]) (by
      simp (config := {decide := true}) [pairOnTargets]) rfl rfl (by
      simp (config := {decide := true}) [innerGluonReps, gluonReps, List.finRange_succ]) (by
      simp (config := {decide := true}) [tgtGluonReps, gluonReps, List.finRange_succ]) (by
      refine closedFermionLoops_of_uncut (a := false) rfl ?_
      simp (config := {decide := true}) [uncutFermionLoops, walkQuark, nextQuark, findField, hList, List.finRange_succ])
    (colourSum_real (p := ![3, 6, 10, 0, 7, 9, 1, 4, 11, 5, 2, 8]) (sx := false) (sy := true) f _
      ![0, 2, 0, 0, 1, 1, 2, 1, 0, 1, 0, 0] 4 (by decide) (by decide) rfl rfl rfl rfl rfl (by decide)
      rfl rfl (by decide) (by
      intro c hc h23 h45 h h8 h11
      have e0 := hc 0 (by decide) (by decide)
      have e1 := hc 1 (by decide) (by decide)
      have e2 := hc 2 (by decide) (by decide)
      have e4 := hc 4 (by decide) (by decide)
      have e5 := hc 5 (by decide) (by decide)
      have e6 := hc 6 (by decide) (by decide)
      have e9 := hc 9 (by decide) (by decide)
      simp at e0 e1 e2 e4 e5 e6 e9
      fin_cases h <;> simp at h8 h11 ⊢ <;> grind)) hgt
    (hard := fun pm => hardFlat t pm (Chain.sideConj false (I * (t.kin.charge f : ℂ))) 1
      (Chain.sideConj true (I * (4 * Real.pi : ℝ))) (Chain.sideConj true I / Model.SM.feynmanDenom true ((2 * lp * qm : ℝ) : ℂ) η) (Chain.sideConj true (I * (t.kin.charge f : ℂ))) (cvec ⟨0, qm, 0⟩) (cvec ⟨-W, 0, 0⟩) (cvec ⟨lp, qm, 0⟩))
    (rung := [(1 / 2 * ((Chain.sideConj false I / Model.SM.feynmanDenom false ((-(T * (lp + X) / lp) : ℝ) : ℂ) η) * Chain.sideConj false (I * (4 * Real.pi : ℝ))), [.vec (cvec ⟨0, 1, 0⟩), .vec (cvec S), .vec (cvec wilsonDir)]),
        (1 / 2 * ((Chain.sideConj false I / Model.SM.feynmanDenom false ((-(T * (lp + X) / lp) : ℝ) : ℂ) η) * -(((1 : ℤ) : ℂ) * (R.loopCoeff (11 : Fin 12) j : ℂ)) * Chain.sideConj false (I * (4 * Real.pi : ℝ))), [.vec (cvec ⟨0, 1, 0⟩), .lT, .vec (cvec wilsonDir)])])
    (fun pm => by
      refine (pairPieceLines_outer t H η pm (0 : Fin 12) 2 9 4 6 _).2.trans ?_
      dsimp only
      rw [LK, LQ, LS, T0, T1]
      have v1 := V1 pm
      have v2 := V2 pm
      have vy := VY pm
      have vx := VX pm
      refine congrArg₂ (fun x y => [x, y]) ?_ ?_
      · unfold hardFlat
        exact congrArg₂ fmul v2 (congrArg (fmul _) (congrArg₂ fmul vy (congrArg (fmul _) (congrArg₂ fmul v1 rfl))))
      · refine (congrArg (fun z => fmul (fmul [(1, [])] (fmul z (fmul _ fone))) (fmul gPlusLine (fmul [(1, [])] fone))) vx).trans ?_
        simp [fmul, fsmul, fone, gPlusLine]
        try ring_nf
        try trivial)
    (fun pm => labelsPaired_hardFlat t pm _ _ _ _ _ _ _ _) (by simp [labelsPaired])
    (fun pm => flatMatD_hardFlat H rfl t pm _ _ _ _ _ _ _ _) (flatMatD_rungFlat H rfl _ _ _ S) hleg.1 hleg.2
  refine hpre.trans ?_
  have tr := fun pm => (trace_hardThree t hP' (4 - 2 * ε) lp qm (-W) pm).2
  have tr1 := tr .metric
  have tr2 := tr .momenta
  dsimp only at tr1 tr2
  simp only [smul_mul_assoc, Matrix.trace_smul, tr1, tr2, smul_eq_mul, hSp]
  have hkin : (realT01 K R l 0 7).factorTerm.kin = factorKin K := rfl
  have hch' : (factorKin K).charge f = K.charge f := rfl
  have hkT : (realT01 K R l 0 7).kin.T = K.T := rfl
  rw [hkin, hkT]
  unfold nestC nestG
  rw [hch']
  have hw' : (W : ℂ) * (W : ℂ)⁻¹ = 1 := mul_inv_cancel₀ (by exact_mod_cast hW0)
  have hI : I ^ 6 = -1 := by rw [show (6 : ℕ) = 2 * 3 by rfl, pow_mul, I_sq]; norm_num
  simp only [Chain.sideConj, Bool.not_true, Bool.not_false, Complex.star_def, map_mul, map_ofNat, conj_I, conj_ofReal, ↓reduceIte, Bool.false_eq_true]
  push_cast
  generalize Model.SM.feynmanDenom true _ η = D1
  generalize Model.SM.feynmanDenom false _ η = D2
  generalize (photonSplit (4 - 2 * ε) _ _ _ _).1 = a1
  generalize K.T.treeQuarkDensity f _ = dn
  linear_combination (-(1 / ((Nat.factorial 5 : ℂ) * (Nat.factorial 12 : ℂ)) * (1 / (4 * Real.pi : ℂ)) *
    (a1 * ((2 - (4 - 2 * ε)) * (4 * (qm : ℂ) ^ 2)) * (2 * X) * (4 / 3) * ((4 * Real.pi) ^ 2 * (K.charge f : ℂ) ^ 2)) * dn *
      (D1⁻¹ * D2⁻¹))) * (I ^ 6 * hw' + hI)


/-- **[P4.h13.reg.c.q.r2] The nested form** [P4.h13.reg.c.v.d4] of the interference, gluon from the right target leg. -/
theorem nestForm_outerRight {R : MomentumRouting (outerRightG f)} {k j : Fin (outerRightG f).g.loops}
    (h : LoopRoute R (9 : Fin 12) (11 : Fin 12) k j) (hq0 : R.qCoeff (11 : Fin 12) = 0) (K : Kin nf) (hpdf : K.pdf = none)
    (l : List (UVSub (outerRightG f))) {P x qm : ℝ} (hK : (factorKin K).q = ⟨-(x * P), qm, 0⟩)
    (hP : (factorKin K).projectorP = ⟨P, 0, 0⟩) :
    NestForm (realT01 K R l 0 7) k j (9 : Fin 12) (11 : Fin 12) (R.loopCoeff (0 : Fin 12) k)
      (R.loopCoeff (11 : Fin 12) j) false P x qm (nestC (factorKin K) f (x * P) qm) (K.T.treeQuarkDensity f) where
  two := by
    obtain ⟨c1, c2, c3⟩ : LineCo R (0 : Fin 12) (11 : Fin 12) k j (9 : Fin 12) 1 1 := (lines_outerRight h).2.1
    refine h.twoCutNest (by decide) (by decide) rfl (c := 0) (by decide) (by decide) hq0 K l 0 7 (.inl ?_) (by decide) (by decide)
      (by unfold OffX; decide) (by unfold OffX; decide) (by decide) c1 (by rw [c2, one_mul]) (by rw [c3, one_mul])
    simp (config := {decide := true}) [cutReps, Canon.isCut, List.finRange_succ]
  loops := by simp [FGraph.loops]
  pdf := hpdf
  pct := rfl
  ons := (insertions_outerRight f R _ rfl).2
  shape := h.shape
  q := hK
  pre := fun ℓ ρ η ε _ _ hl => preIntegrandD_nestRight h hq0 K hpdf l hK hP ℓ ρ η ε hl

end DISFact.RegionReal
