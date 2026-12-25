import DISFact.Assembly.WitnessStruckCuts

/-!
# Residue rules and cut kinematics of the struck line [P5.V.d2] (B99 (A))

* `struckSE_struck`: for every labelling, `struckSE` [GE.E27s] of a virtual cut of a struck-line graph is the term with
  the rules `cut`, `prop` on the lines `a`, `c` and `num g` on the loop quark `b`. The routing enters only through the
  coefficients of `a`, `b`, `c`.
* `lineMomentum_assembleMinusD_plus`: with an invertible cut matrix [GE.E14h] the momenta [GE.E15m4] put every cut
  line on shell in its plus component, for any number of loops and cut lines.
-/

namespace DISFact

namespace GE

open Finset

variable {nf : ℕ} {Γ : CutGraph nf}

/-- **[P5.V.d2]** A `flatMap` with a single nonempty value. -/
theorem flatMap_eq_of_single {α β : Type*} (F : α → List β) (z : α) :
    ∀ l : List α, l.Nodup → z ∈ l → (∀ w ∈ l, w ≠ z → F w = []) → l.flatMap F = F z
  | [], _, hz, _ => by cases hz
  | w :: l, hnd, hz, h => by
    rw [List.nodup_cons] at hnd
    rw [List.flatMap_cons]
    by_cases hw : w = z
    · subst hw
      have : l.flatMap F = [] := List.flatMap_eq_nil_iff.mpr fun v hv =>
        h v (List.mem_cons_of_mem _ hv) fun e => hnd.1 (e ▸ hv)
      rw [this, List.append_nil]
    · rw [h w List.mem_cons_self hw, List.nil_append]
      exact flatMap_eq_of_single F z l hnd.2
        ((List.mem_cons.mp hz).resolve_left fun e => hw e.symm)
        fun v hv => h v (List.mem_cons_of_mem _ hv)

section

variable {f : Fin nf} {T p q x y : Fin Γ.g.nV} {a b c g l r : Fin Γ.g.nH}

/-- **[P5.V.d2] The struck pair** [GE.E27q] of a virtual cut: `z` the cut one, `w` the uncut one of the lines
`a`, `c`. -/
theorem struckLines_struck (S : StruckGraph Γ f T p q x y a b c g l r) (t : Term Γ)
    (hg : Γ.g.gPower = 2) {z w : Fin Γ.g.nH} (hzw : (z = c ∧ w = a) ∨ (z = a ∧ w = c))
    (cz : Canon.isCut Γ z = true) (cw : Canon.isCut Γ w = false) (cb : Canon.isCut Γ b = false)
    (hq : t.route.qCoeff a = t.route.qCoeff c) (hl : t.route.loopCoeff a = t.route.loopCoeff c)
    (hb : t.route.loopCoeff b ≠ t.route.loopCoeff c) :
    struckLines t = [(z, w)] := by
  obtain ⟨⟨a1, a2⟩, -, ⟨c1, c2⟩⟩ := S.off_target
  have hQ : ∀ {h : Fin Γ.g.nH}, (match Γ.g.field h with | .quark _ => true | _ => false) = true →
      ∃ f', Γ.g.field h = .quark f' := by
    intro h hh
    cases e : Γ.g.field h <;> simp_all
  have fz : Γ.g.field z = .quark f ∧ Γ.g.kind (Γ.g.vtx z) ≠ .target ∧
      Γ.g.kind (Γ.g.vtx (Γ.g.pair z)) ≠ .target := by
    rcases hzw with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact ⟨S.legs.Vq.fo, c1, c2⟩
    · exact ⟨S.legs.fa, a1, a2⟩
  have fw : Γ.g.field w = .quark f ∧ Γ.g.kind (Γ.g.vtx w) ≠ .target ∧
      Γ.g.kind (Γ.g.vtx (Γ.g.pair w)) ≠ .target := by
    rcases hzw with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · exact ⟨S.legs.fa, a1, a2⟩
    · exact ⟨S.legs.Vq.fo, c1, c2⟩
  have hqz : t.route.qCoeff w = t.route.qCoeff z := by
    rcases hzw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [hq]
  have hlz : t.route.loopCoeff w = t.route.loopCoeff z := by
    rcases hzw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [hl]
  have hbz : t.route.loopCoeff b ≠ t.route.loopCoeff z := by
    rcases hzw with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact hb
    · rw [hl]; exact hb
  have cases3 : ∀ h, h = a ∨ h = b ∨ h = c → h = z ∨ h = w ∨ h = b := by
    rintro h (e | e | e) <;> rcases hzw with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e1, e2, e] <;> simp
  unfold struckLines
  dsimp only
  rw [ite_eq_left hg]
  simp only [List.filter_filter]
  rw [filter_finRange_eq_singleton _ z (by simp [cz, fz.1, fz.2.1, fz.2.2]) ?_]
  · rw [List.flatMap_cons, List.flatMap_nil, List.append_nil,
      filter_finRange_eq_singleton _ w (by simp [cw, fw.1, fw.2.1, fw.2.2, hqz, hlz]) ?_]
    · rfl
    · intro h hh
      simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff, beq_eq_false_iff_ne,
        beq_iff_eq, List.all_eq_true] at hh
      obtain ⟨⟨⟨h1, -⟩, h2⟩, h3, h4, h5⟩ := hh
      obtain ⟨f', hf'⟩ := hQ h3
      rcases cases3 h (S.quark_cases hf' h4 h5) with e | e | e
      · rw [e, cz] at h1; cases h1
      · exact e
      · exact absurd (funext fun j => e ▸ h2 j (List.mem_finRange j)) hbz
  · intro h hh
    simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hh
    obtain ⟨h1, h3, h4, h5⟩ := hh
    obtain ⟨f', hf'⟩ := hQ h3
    rcases cases3 h (S.quark_cases hf' h4 h5) with e | e | e
    · exact e
    · rw [e, cw] at h1; cases h1
    · rw [e, cb] at h1; cases h1

/-- **[P5.V.d2] The residue term** [GE.E27s] of a virtual cut of the struck line. -/
theorem struckSE_struck (S : StruckGraph Γ f T p q x y a b c g l r) (t : Term Γ)
    (hg : Γ.g.gPower = 2) {z w : Fin Γ.g.nH} (hzw : (z = c ∧ w = a) ∨ (z = a ∧ w = c))
    (cz : Canon.isCut Γ z = true) (cw : Canon.isCut Γ w = false) (cb : Canon.isCut Γ b = false)
    (hq : t.route.qCoeff a = t.route.qCoeff c) (hl : t.route.loopCoeff a = t.route.loopCoeff c)
    (hb : t.route.loopCoeff b ≠ t.route.loopCoeff c) :
    struckSE t = some (t.withRes fun h => if h = z then some .cut else if h = w then some .prop
      else if h = b then some (.num g) else none) := by
  have hn := S.nodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true,
    List.nodup_nil, and_true] at hn
  obtain ⟨-, ⟨npq, npx, npy⟩, ⟨nqx, nqy⟩, nxy⟩ := hn
  have cg : Canon.isCut Γ g = false := by rw [S.isCut_g, ← S.isCut_b]; exact cb
  have hQ : ∀ {h : Fin Γ.g.nH}, (match Γ.g.field h with | .quark _ => true | _ => false) = true →
      ∃ f', Γ.g.field h = .quark f' := by
    intro h hh
    cases e : Γ.g.field h <;> simp_all
  have hG : ∀ h, Γ.g.field h = .gluon → h = g ∨ h = Γ.g.pair g := by
    intro h hh
    have hd : ∀ {k : Fin Γ.g.nH}, Γ.g.pair h = k → Γ.g.field k = .gluon := by
      rintro k rfl; rw [S.legs.wf.dual, hh]; rfl
    rcases S.lines h with (e | e | e | e | e | e) | (e | e | e | e | e | e)
    · rw [e, S.legs.fa] at hh; cases hh
    · rw [e, S.legs.Vp.fo] at hh; cases hh
    · rw [e, S.legs.Vq.fo] at hh; cases hh
    · exact .inl e
    · rw [e, S.fl] at hh; cases hh
    · rw [e, S.fr] at hh; cases hh
    · have := hd e; rw [S.legs.fa] at this; cases this
    · have := hd e; rw [S.legs.Vp.fo] at this; cases this
    · have := hd e; rw [S.legs.Vq.fo] at this; cases this
    · exact .inr (by rw [← e, Γ.g.pair_invol])
    · have := hd e; rw [S.fl] at this; cases this
    · have := hd e; rw [S.fr] at this; cases this
  have hends : ((Γ.g.vtx (Γ.g.pair w) == Γ.g.vtx b && Γ.g.vtx z == Γ.g.vtx (Γ.g.pair b)) ||
      (Γ.g.vtx (Γ.g.pair z) == Γ.g.vtx b && Γ.g.vtx w == Γ.g.vtx (Γ.g.pair b))) = true := by
    rcases hzw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp [S.legs.Vp.vi, S.legs.Vp.vo, S.legs.Vq.vi, S.legs.Vq.vo]
  unfold struckSE
  rw [struckLines_struck S t hg hzw cz cw cb hq hl hb]
  dsimp only
  rw [flatMap_eq_of_single _ b _ (List.nodup_finRange _) (List.mem_finRange _) ?_,
    filter_finRange_eq_singleton _ g ?_ ?_]
  · rfl
  · simp only [S.legs.Vp.fo, S.legs.Vp.fg, cb, cg, S.legs.Vp.vg, S.legs.Vp.vo, S.legs.Vq.vg,
      S.legs.Vq.vi, beq_self_eq_true, Bool.not_false, Bool.true_and, Bool.and_self]
    simpa [S.legs.Vp.vo, S.legs.Vq.vi] using hends
  · intro h hh
    simp only [Bool.and_eq_true, beq_iff_eq] at hh
    have h1 := hh.1.1.1.1.1.2
    have h2 := hh.1.1.2
    exact S.uniq h g (h2.trans (S.legs.Vp.vo.trans S.legs.Vp.vg.symm)) (h1.trans S.legs.Vp.fg.symm)
  · intro s _ hs
    rw [List.map_eq_nil_iff, List.filter_eq_nil_iff]
    intro h _ hh
    simp only [Bool.and_eq_true, beq_iff_eq] at hh
    obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, -⟩, -⟩, h3⟩, h4⟩, -⟩ := hh
    obtain ⟨f', hf'⟩ := hQ h1
    have hv : Γ.g.kind (Γ.g.vtx s) ≠ .target := by
      rw [← h3]
      rcases hG h h2 with e | e <;> rw [e]
      · rw [S.legs.Vp.vg, S.legs.Vp.kind]; simp
      · rw [S.legs.Vq.vg, S.legs.Vq.kind]; simp
    have hv' : Γ.g.kind (Γ.g.vtx (Γ.g.pair s)) ≠ .target := by
      rw [← h4]
      rcases hG h h2 with e | e <;> rw [e]
      · rw [S.legs.Vq.vg, S.legs.Vq.kind]; simp
      · rw [Γ.g.pair_invol, S.legs.Vp.vg, S.legs.Vp.kind]; simp
    rcases S.quark_cases hf' hv hv' with e | e | e
    · rw [e, S.ax] at h3
      rcases hG h h2 with e' | e' <;> rw [e'] at h3
      · exact npx (S.legs.Vp.vg.symm.trans h3)
      · exact nqx (S.legs.Vq.vg.symm.trans h3)
    · exact hs e
    · rw [e, S.cy] at h4
      rcases hG h h2 with e' | e' <;> rw [e'] at h4
      · exact nqy (S.legs.Vq.vg.symm.trans h4)
      · rw [Γ.g.pair_invol] at h4
        exact npy (S.legs.Vp.vg.symm.trans h4)

end

/-! ### Cut lines are on shell in `(ℓ⁻, ℓ_T)` -/

/-- **[P5.V.d2]** The plus component of a line momentum. -/
theorem lineMomentum_plus_eq (R : MomentumRouting Γ) (q : LC) (h : Fin Γ.g.nH) (L : FullLoop Γ) :
    (lineMomentum R q h L).plus = ∑ j, (R.loopCoeff h j : ℝ) * (L j).plus + R.qCoeff h * q.plus := by
  simp [lineMomentum, lcAdd, zlin, lcZsmul]

/-- **[P5.V.d2]** The minus and transverse components of [GE.E15m4] are the coordinates. -/
theorem lineMomentum_assembleMinusD_minus_perp (t : Term Γ) (dir : Fin Γ.g.loops → ℤ) (lsq : ℝ)
    (ℓ : LoopMomenta Γ) (m : FreeLoop t → ℝ) (h : Fin Γ.g.nH) :
    (lineMomentum t.route t.kin.q h (assembleMinusD t dir lsq ℓ m)).minus =
        (lineMomentum t.route t.kin.q h (freePartMinus t ℓ m)).minus ∧
      (lineMomentum t.route t.kin.q h (assembleMinusD t dir lsq ℓ m)).perp =
        (lineMomentum t.route t.kin.q h (freePartMinus t ℓ m)).perp := by
  constructor <;> simp [lineMomentum, lcAdd, zlin, lcZsmul, assembleMinusD, freePartMinus]

/-- **[P5.V.d2] The cut `δ⁺` are solved:** with as many solve loops as cut lines and an invertible cut matrix, the
momenta [GE.E15m4] give every cut line but the hard one the on-shell plus component [GE.E15m2]. -/
theorem lineMomentum_assembleMinusD_plus (t : Term Γ) (dir : Fin Γ.g.loops → ℤ) (lsq : ℝ)
    (ℓ : LoopMomenta Γ) (m : FreeLoop t → ℝ)
    (hlen : (solveLoops t).length = (cutReps (Γ := Γ)).length) (hdet : (cutMat t).det ≠ 0)
    (i : Fin (cutReps (Γ := Γ)).length) (hi : hardCutOf t ≠ some i) :
    (lineMomentum t.route (cutTerm t i).kin.q ((cutReps (Γ := Γ)).get i)
        (assembleMinusD t dir lsq ℓ m)).plus =
      cutTargetPlus (cutTerm t i) dir lsq (freePartMinus t ℓ m) ((cutReps (Γ := Γ)).get i) := by
  classical
  set X := cutSolvePlus t dir lsq ℓ m with hX
  let sl : Fin (cutReps (Γ := Γ)).length → Fin Γ.g.loops := fun i' =>
    (solveLoops t).get (Fin.cast hlen.symm i')
  have hnd := (solveLoops_nodup_length t).1
  have hidx : ∀ i', (solveLoops t).idxOf (sl i') = i' := fun i' => by
    have := hnd.idxOf_getElem (i' : ℕ) (by rw [hlen]; exact i'.2)
    simpa [sl] using this
  have hplus : ∀ j, (assembleMinusD t dir lsq ℓ m j).plus = (freePartMinus t ℓ m j).plus +
      ∑ i', if sl i' = j then X i' else 0 := by
    intro j
    by_cases hj : cutLoop t j = true
    · have hmem : j ∈ solveLoops t := by simpa [cutLoop] using hj
      have hlt : (solveLoops t).idxOf j < (cutReps (Γ := Γ)).length := by
        rw [← hlen]; exact List.idxOf_lt_length_iff.mpr hmem
      have hs : sl ⟨_, hlt⟩ = j := by simp [sl]
      rw [Finset.sum_eq_single ⟨_, hlt⟩ (fun i' _ hne => ite_eq_right fun e => hne (Fin.ext (by
        rw [← hidx i', e]))) (by simp), ite_eq_left hs]
      simp [assembleMinusD, freePartMinus, hj, hlt, hX]
    · have h0 : ∀ i', sl i' ≠ j := fun i' e => hj (by
        rw [← e]
        simp [cutLoop, sl])
      rw [Finset.sum_eq_zero fun i' _ => ite_eq_right (h0 i'), add_zero]
      simp [assembleMinusD, freePartMinus, hj]
  have hA : ∀ i', cutMat t i i' = (t.route.loopCoeff ((cutReps (Γ := Γ)).get i) (sl i') : ℝ) := by
    intro i'
    have : (solveLoops t)[(i' : ℕ)]? = some (sl i') := by
      rw [List.getElem?_eq_getElem (by rw [hlen]; exact i'.2)]
      simp [sl]
    simp only [cutMat, this]
  have hsolve : (cutMat t).mulVec X i = cutTargetPlus (cutTerm t i) dir lsq (freePartMinus t ℓ m)
      ((cutReps (Γ := Γ)).get i) - (lineMomentum t.route (cutTerm t i).kin.q ((cutReps (Γ := Γ)).get i)
        (freePartMinus t ℓ m)).plus := by
    rw [hX, cutSolvePlus]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet),
      Matrix.one_mulVec, ite_eq_right hi]
  rw [lineMomentum_plus_eq]
  simp only [hplus, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  rw [Finset.sum_comm]
  have h1 : ∀ i', ∑ j, (t.route.loopCoeff ((cutReps (Γ := Γ)).get i) j : ℝ) *
      (if sl i' = j then X i' else 0) = cutMat t i i' * X i' := by
    intro i'
    rw [Finset.sum_eq_single (sl i') (fun j _ hne => by rw [ite_eq_right hne.symm, mul_zero])
      (by simp), ite_eq_left rfl, hA]
  simp only [h1]
  have h2 : ∑ i', cutMat t i i' * X i' = (cutMat t).mulVec X i := rfl
  rw [h2, hsolve, lineMomentum_plus_eq]
  ring

/-- **[P5.V.d2]** At `lsq = 0` every cut line but the hard one is on shell, `p² = 0`, if its minus component
is not `0`. -/
theorem dot_cutLine_eq_zero (t : Term Γ) (dir : Fin Γ.g.loops → ℤ)
    (ℓ : LoopMomenta Γ) (m : FreeLoop t → ℝ)
    (hlen : (solveLoops t).length = (cutReps (Γ := Γ)).length) (hdet : (cutMat t).det ≠ 0)
    (i : Fin (cutReps (Γ := Γ)).length) (hi : hardCutOf t ≠ some i) (hu : cutTerm t i = t)
    (hm : (lineMomentum t.route t.kin.q ((cutReps (Γ := Γ)).get i) (freePartMinus t ℓ m)).minus ≠ 0) :
    LC.dot (lineMomentum t.route t.kin.q ((cutReps (Γ := Γ)).get i) (assembleMinusD t dir 0 ℓ m))
      (lineMomentum t.route t.kin.q ((cutReps (Γ := Γ)).get i) (assembleMinusD t dir 0 ℓ m)) = 0 := by
  obtain ⟨h1, h2⟩ := lineMomentum_assembleMinusD_minus_perp t dir 0 ℓ m ((cutReps (Γ := Γ)).get i)
  have h3 := lineMomentum_assembleMinusD_plus t dir 0 ℓ m hlen hdet i hi
  rw [hu] at h3
  simp only [LC.dot, h1, h2, h3, cutTargetPlus, mul_zero, zero_div, sub_zero, LF.onShellMinus,
    real_inner_self_eq_norm_sq]
  field_simp
  ring

end GE

end DISFact
