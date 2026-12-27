import DISFact.Assembly.TwoCutValue

/-!
# [P4.h13.reg.a] The value of a region term with two cut lines and the loop through the hard cut line

`TwoCut` ([P4.h11.v.d1]) asks that the hard cut line does not see `l⁻` and `l_T`. In the region term `T_{T}` of a
real-emission graph the hard cut line is `p̂ = k̂ + q̂ − l` with the full on-shell gluon momentum `l`. Its on-shell
condition then gives `k̂⁺ = l⁺ − q̂⁺ + l_T²/(2(q̂⁻ − l⁻))` and the factor `π θ(q̂⁻ − l⁻)/(q̂⁻ − l⁻)`.

The lemmas on the gluon line and the cut matrix are those of `TwoCut`; they do not use its fields `lq`, `mom`.
-/

namespace DISFact.GE

variable {nf : ℕ} {Γ : CutGraph nf}

/-- **[P4.h13.reg.a.d1]** Two loops and two cut lines: `hg` is the gluon and carries `l = s j + σ q̂`, `s = ±1`, `σ` its
`q` coefficient; the hard cut line `hq` carries `a k − l + q̂`, with loop `k` projected on its plus component. `σ ≠ 0`
occurs: in some labellings of the struck line the photon momentum runs through the gluon (`exists_qCoeff_gluon_ne_zero`). -/
structure TwoCutReal (t : Term Γ) (k j : Fin Γ.g.loops) (hq hg : Fin Γ.g.nH) (a s : ℤ) : Prop where
  ne : k ≠ j
  all : ∀ i, i = k ∨ i = j
  nqg : hq ≠ hg
  reps : ∀ h, h ∈ cutReps (Γ := Γ) ↔ h = hq ∨ h = hg
  solve : ∀ i, i ∈ solveLoops t
  len : (solveLoops t).length = (cutReps (Γ := Γ)).length
  det : |(cutMat t).det| = 1
  ha : a = 1 ∨ a = -1
  hs : s = 1 ∨ s = -1
  qk : t.route.loopCoeff hq k = a
  gk : t.route.loopCoeff hg k = 0
  gj : t.route.loopCoeff hg j = s
  hard : t.hardPlus = some k
  pq : plusCoeff t k hq = a
  pg : plusCoeff t k hg = 0
  lg : ∀ i, ltCoeff (cutTerm t i) (Pi.single j 1) hg = s
  lq : ltCoeff t (Pi.single j 1) hq = -(s : ℂ)
  mom : ∀ L : FullLoop Γ, t.factorTerm.propMom hq L =
    ⟨a * (L k).plus - (s * (L j).plus + t.route.qCoeff hg * t.factorTerm.kin.q.plus) + t.factorTerm.kin.q.plus,
      t.factorTerm.kin.q.minus - (s * (L j).minus + t.route.qCoeff hg * t.factorTerm.kin.q.minus),
      -((s : ℝ) • (L j).perp)⟩

/-- **[P4.h13.reg.a.d2]** The minus component of the on-shell gluon, `(‖l_T‖² + ρ²)/(2 l⁺)`. -/
noncomputable def gluonMinus (lp tt : ℝ) : ℝ := tt / (2 * lp)

/-- **[P4.h13.reg.a.d3]** The plus component of the target line fixed by the hard cut line,
`k̂⁺ = l⁺ − q̂⁺ + l_T²/(2(q̂⁻ − l⁻))`. -/
noncomputable def realPlus (qp qm lp tt : ℝ) : ℝ := lp - qp + tt / (2 * (qm - gluonMinus lp tt))

/-- **[P4.h13.reg.a.d4]** The momenta of [GE.E29k]: loop `k` at the blob's `(k⁻, k_T)` with `a k⁺ = k̂⁺`, the
gluon `s j + σ q̂` on shell. -/
noncomputable def twoCutRealMom (k j : Fin Γ.g.loops) (a s σ : ℤ) (qp qm ρ : ℝ) (ℓ : LoopMomenta Γ) :
    FullLoop Γ := fun i =>
  if i = k then ⟨realPlus qp qm (s * (ℓ j).1 + σ * qp) (‖(ℓ j).2‖ ^ 2 + ρ ^ 2) / a, (ℓ k).1, (ℓ k).2⟩
  else ⟨(ℓ j).1, s * (gluonMinus (s * (ℓ j).1 + σ * qp) (‖(ℓ j).2‖ ^ 2 + ρ ^ 2) - σ * qm), (ℓ j).2⟩

namespace TwoCutReal

variable {t : Term Γ} {k j : Fin Γ.g.loops} {hq hg : Fin Γ.g.nH} {a s : ℤ}

/-- **[P4.h13.reg.a.h1]** The momentum of the gluon line. -/
theorem lineMom (H : TwoCutReal t k j hq hg a s) (q : LC) (hq0 : q.perp = 0) (L : FullLoop Γ) :
    lineMomentum t.route q hg L = ⟨s * (L j).plus + t.route.qCoeff hg * q.plus,
      s * (L j).minus + t.route.qCoeff hg * q.minus, (s : ℝ) • (L j).perp⟩ := by
  have hR : ∀ x : Fin Γ.g.loops → ℝ, ∑ i, (t.route.loopCoeff hg i : ℝ) * x i = s * x j := fun x => by
    rw [Fintype.sum_eq_add k j H.ne (fun i hi => ((H.all i).elim hi.1 hi.2).elim), H.gk, H.gj]
    simp
  have hP : ∑ i, (t.route.loopCoeff hg i : ℝ) • (L i).perp = (s : ℝ) • (L j).perp := by
    rw [Fintype.sum_eq_add k j H.ne (fun i hi => ((H.all i).elim hi.1 hi.2).elim), H.gk, H.gj]
    simp
  simp only [lineMomentum, zlin, lcAdd, lcZsmul, hR, hP, hq0, smul_zero, add_zero]

/-- **[P4.h13.reg.a.h2]** The two cut lines by index. -/
theorem index (H : TwoCutReal t k j hq hg a s) : ∃ iq ig : Fin (cutReps (Γ := Γ)).length,
    (cutReps (Γ := Γ)).get iq = hq ∧ (cutReps (Γ := Γ)).get ig = hg ∧ iq ≠ ig ∧
      ∀ i, i = iq ∨ i = ig := by
  obtain ⟨iq, h1⟩ := List.mem_iff_get.1 ((H.reps hq).2 (.inl rfl))
  obtain ⟨ig, h2⟩ := List.mem_iff_get.1 ((H.reps hg).2 (.inr rfl))
  have hinj := List.nodup_iff_injective_get.1
    (show (cutReps (Γ := Γ)).Nodup from (List.nodup_finRange _).filter _)
  refine ⟨iq, ig, h1, h2, fun h => H.nqg (by rw [← h1, ← h2, h]), fun i => ?_⟩
  rcases (H.reps _).1 (List.get_mem _ i) with h | h
  · exact .inl (hinj (h.trans h1.symm))
  · exact .inr (hinj (h.trans h2.symm))

/-- **[P4.h13.reg.a.h3]** The hard cut line [GE.E14n]. -/
theorem hardCut_eq (H : TwoCutReal t k j hq hg a s) {iq ig : Fin (cutReps (Γ := Γ)).length}
    (h1 : (cutReps (Γ := Γ)).get iq = hq) (h2 : (cutReps (Γ := Γ)).get ig = hg)
    (hall : ∀ i, i = iq ∨ i = ig) : hardCut t k = some iq := by
  have ha0 : (a : ℝ) ≠ 0 := by rcases H.ha with h | h <;> rw [h] <;> norm_num
  have hf : ∀ inst : ∀ i, Decidable (plusCoeff t k ((cutReps (Γ := Γ)).get i) ≠ 0),
      (List.finRange (cutReps (Γ := Γ)).length).filter (fun i => @decide _ (inst i)) = [iq] := by
    intro inst
    refine eq_singleton_of_mem_iff ((List.nodup_finRange _).filter _) fun i => ?_
    rw [List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨-, h⟩
      refine (hall i).resolve_right fun h' => h ?_
      rw [h', h2, H.pg]
    · rintro rfl
      exact ⟨List.mem_finRange _, by rw [h1, H.pq]; exact ha0⟩
  unfold hardCut
  dsimp only
  rw [hf]
  dsimp only
  refine ite_eq_left (List.all_eq_true.2 fun i _ => ?_)
  rcases hall i with h | h
  · simp [h]
  · rw [h, h2, H.gk]; simp

/-- **[P4.h13.reg.a.h3a]** The hard cut line contains `l_T` [GE.E14v]. -/
theorem hasLT (H : TwoCutReal t k j hq hg a s) : hardCutHasLT t (Pi.single j 1) := by
  obtain ⟨iq, ig, h1, h2, -, hall⟩ := H.index
  refine ⟨iq, ?_, ?_⟩
  · unfold hardCutOf
    rw [H.hard]
    exact H.hardCut_eq h1 h2 hall
  · rw [h1, H.lq, neg_ne_zero]
    exact_mod_cast (by rcases H.hs with e | e <;> rw [e] <;> norm_num : s ≠ 0)

/-- **[P4.h13.reg.a.h3b]** The gluon reads the photon momentum of the hard factors [GE.E14u]. -/
theorem cutTerm_gluon (H : TwoCutReal t k j hq hg a s) {iq ig : Fin (cutReps (Γ := Γ)).length}
    (h1 : (cutReps (Γ := Γ)).get iq = hq) (h2 : (cutReps (Γ := Γ)).get ig = hg) (hne : iq ≠ ig)
    (hall : ∀ i, i = iq ∨ i = ig) : (cutTerm t ig).kin = t.factorTerm.kin := by
  have hc : hardCutOf t = some iq := by
    unfold hardCutOf
    rw [H.hard]
    exact H.hardCut_eq h1 h2 hall
  simp only [cutTerm, hc]
  exact ite_eq_right hne.symm

/-- **[P4.h13.reg.a.h4]** The cut Jacobian [GE.E14a]: the factor of the gluon. -/
theorem cutJac_eq (H : TwoCutReal t k j hq hg a s) (ℓ : LoopMomenta Γ) :
    cutJac t ℓ = LF.cutFactor (s * (ℓ j).1 + t.route.qCoeff hg * t.factorTerm.kin.q.plus) := by
  obtain ⟨iq, ig, h1, h2, hne, hall⟩ := H.index
  have hc : hardCutOf t = some iq := by
    unfold hardCutOf
    rw [H.hard]
    exact H.hardCut_eq h1 h2 hall
  unfold cutJac
  rw [H.det, inv_one, mul_one, Fintype.prod_eq_mul iq ig hne
    (fun i hi => ((hall i).elim hi.1 hi.2).elim), ite_eq_left hc, one_mul,
    ite_eq_right (by rw [hc]; exact fun h => hne (Option.some.inj h)), h2, H.lineMom _ rfl,
    H.cutTerm_gluon h1 h2 hne hall]
  rfl

/-- **[P4.h13.reg.a.h5]** The solved gluon momentum [GE.E14c]. -/
theorem assembleD_gluon (H : TwoCutReal t k j hq hg a s) (ρ : ℝ) (ℓ : LoopMomenta Γ)
    (m : FreeLoop t → ℝ) : assembleD t (Pi.single j 1) (-ρ ^ 2) ℓ m j =
      ⟨(ℓ j).1, s * (LF.onShellMinus (s * (ℓ j).1 + t.route.qCoeff hg * t.factorTerm.kin.q.plus)
        ((s : ℝ) • (ℓ j).2) + ρ ^ 2 / (2 * (s * (ℓ j).1 + t.route.qCoeff hg * t.factorTerm.kin.q.plus)) -
          t.route.qCoeff hg * t.factorTerm.kin.q.minus), (ℓ j).2⟩ := by
  obtain ⟨iq, ig, h1, h2, hne, hall⟩ := H.index
  have hcl : ∀ i, cutLoop t i = true := fun i => by
    unfold cutLoop; exact List.contains_iff_mem.2 (H.solve i)
  have hidx : (solveLoops t).idxOf j < (cutReps (Γ := Γ)).length := by
    rw [← H.len]; exact List.idxOf_lt_length_iff.2 (H.solve j)
  have hss : (s : ℝ) * s = 1 := by rcases H.hs with h | h <;> rw [h] <;> norm_num
  have hdet : (cutMat t).det ≠ 0 := fun h => by
    have := H.det; rw [h, abs_zero] at this; exact zero_ne_one this
  have hnd := (solveLoops_nodup_length t).1
  have hj : (solveLoops t)[(solveLoops t).idxOf j]? = some j :=
    List.getElem?_idxOf (H.solve j)
  have hrow := mulVec_inv_row (cutMat t) hdet
    (fun i => cutTarget (cutTerm t i) (Pi.single j 1) (-ρ ^ 2) (freePart t ℓ m)
        ((cutReps (Γ := Γ)).get i) -
      (lineMomentum t.route (cutTerm t i).kin.q ((cutReps (Γ := Γ)).get i) (freePart t ℓ m)).minus)
    ig ⟨_, hidx⟩ (fun i hi => by
      unfold cutMat
      cases hx : (solveLoops t)[(i : ℕ)]? with
      | none => rfl
      | some x =>
        dsimp only
        rcases H.all x with rfl | rfl
        · rw [h2, H.gk]; simp
        · refine absurd (Fin.ext ?_) hi
          obtain ⟨hlt, hx'⟩ := List.getElem?_eq_some_iff.1 hx
          change (i : ℕ) = (solveLoops t).idxOf x
          rw [← hx']
          exact (hnd.idxOf_getElem _ hlt).symm)
  have hent : cutMat t ig ⟨_, hidx⟩ = s := by
    unfold cutMat
    dsimp only
    rw [hj]
    dsimp only
    rw [h2, H.gj]
  have hfree : freePart t ℓ m j = ⟨(ℓ j).1, 0, (ℓ j).2⟩ := by
    unfold freePart
    rw [dite_eq_left (hcl j)]
  have hlt : ltCoeff (cutTerm t ig) (Pi.single j 1) hg = s := H.lg ig
  have hr : cutTarget (cutTerm t ig) (Pi.single j 1) (-ρ ^ 2) (freePart t ℓ m) hg -
      (lineMomentum t.route (cutTerm t ig).kin.q hg (freePart t ℓ m)).minus =
      LF.onShellMinus (s * (ℓ j).1 + t.route.qCoeff hg * t.factorTerm.kin.q.plus) ((s : ℝ) • (ℓ j).2) +
        ρ ^ 2 / (2 * (s * (ℓ j).1 + t.route.qCoeff hg * t.factorTerm.kin.q.plus)) -
          t.route.qCoeff hg * t.factorTerm.kin.q.minus := by
    unfold cutTarget
    dsimp only
    rw [show (cutTerm t ig).route = t.route from rfl, H.lineMom _ rfl, hfree, hlt, H.cutTerm_gluon h1 h2 hne hall]
    simp only [mul_zero, zero_add, Complex.intCast_re]
    rw [show ((s : ℝ)) ^ 2 = 1 by rw [sq, hss]]
    ring
  rw [hent, h2, hr] at hrow
  unfold assembleD
  rw [dite_eq_left (hcl j), dite_eq_left hidx]
  congr 1
  rw [← hrow, ← mul_assoc, hss, one_mul]
  rfl

/-- **[P4.h13.reg.a.h6] On-shell hard kinematics [GE.E29k]** with the gluon in the hard cut line. -/
theorem hardMapBlob_eq (H : TwoCutReal t k j hq hg a s) (ρ : ℝ) (ℓ : LoopMomenta Γ)
    (m : FreeLoop t → ℝ) : hardMapBlob t (Pi.single j 1) (-ρ ^ 2) ℓ m =
      (twoCutRealMom k j a s (t.route.qCoeff hg) t.factorTerm.kin.q.plus t.factorTerm.kin.q.minus ρ ℓ,
        LF.cutFactor (t.factorTerm.kin.q.minus - gluonMinus
          (s * (ℓ j).1 + t.route.qCoeff hg * t.factorTerm.kin.q.plus) (‖(ℓ j).2‖ ^ 2 + ρ ^ 2))) := by
  obtain ⟨iq, ig, h1, h2, hne, hall⟩ := H.index
  have hcl : cutLoop t k = true := by
    unfold cutLoop; exact List.contains_iff_mem.2 (H.solve k)
  have habs : |(a : ℝ)| = 1 := by rcases H.ha with h | h <;> rw [h] <;> norm_num
  have hss : (s : ℝ) * s = 1 := by rcases H.hs with h | h <;> rw [h] <;> norm_num
  have hsn : ‖(s : ℝ)‖ = 1 := by rcases H.hs with h | h <;> rw [h] <;> norm_num
  have hgm : ∀ lp : ℝ, LF.onShellMinus lp ((s : ℝ) • (ℓ j).2) + ρ ^ 2 / (2 * lp) =
      gluonMinus lp (‖(ℓ j).2‖ ^ 2 + ρ ^ 2) := fun lp => by
    rw [LF.onShellMinus, gluonMinus, norm_smul, hsn, one_mul, add_div]
  have hre : (-(s : ℂ)).re ^ 2 = 1 := by
    rw [Complex.neg_re, Complex.intCast_re, neg_sq, sq, hss]
  unfold hardMapBlob
  rw [H.hard]
  dsimp only
  rw [H.hardCut_eq h1 h2 hall]
  dsimp only
  rw [h1, H.mom, H.pq, H.lq, H.qk, ite_eq_left hcl, Function.update_self,
    Function.update_of_ne H.ne.symm, H.assembleD_gluon, habs, hgm]
  dsimp only
  rw [← mul_assoc, hss, one_mul, sub_add_cancel, norm_neg, norm_smul, hsn, one_mul, hre]
  refine Prod.ext ?_ ?_
  · funext i
    dsimp only
    unfold twoCutRealMom
    rcases H.all i with rfl | rfl
    · rw [Function.update_self, ite_eq_left rfl]
      congr 1
      unfold realPlus
      ring
    · rw [Function.update_of_ne H.ne.symm, ite_eq_right H.ne.symm, H.assembleD_gluon, hgm]
  · dsimp only
    unfold LF.cutFactor
    split_ifs with h
    · rw [abs_of_pos h]; ring
    · simp

/-- **[P4.h13.reg.a] The value [GE.E29l] with two cut lines and the gluon in the hard cut line.** -/
theorem termEvalDBlobAt_eq (H : TwoCutReal t k j hq hg a s) (ρ η : ℝ) (ℓ : LoopMomenta Γ) (ε : ℂ) :
    termEvalDBlobAt t true (Pi.single j 1) (-ρ ^ 2) ℓ η ε =
      ((2 * Real.pi : ℂ) ^ (4 * Γ.g.loops))⁻¹ * (2 * Real.pi : ℂ) ^ (2 * ε) *
        (LF.cutFactor (s * (ℓ j).1 + t.route.qCoeff hg * t.factorTerm.kin.q.plus) : ℂ) *
        ((LF.cutFactor (t.factorTerm.kin.q.minus -
            gluonMinus (s * (ℓ j).1 + t.route.qCoeff hg * t.factorTerm.kin.q.plus) (‖(ℓ j).2‖ ^ 2 + ρ ^ 2)) : ℂ) *
          preIntegrandD t ⟨Pi.single j 1, twoCutRealMom k j a s (t.route.qCoeff hg) t.factorTerm.kin.q.plus
            t.factorTerm.kin.q.minus ρ ℓ, -ρ ^ 2, true⟩ η (4 - 2 * ε)) := by
  have : IsEmpty (FreeLoop t) := ⟨fun i => by
    have h : cutLoop t i.1 = true := by
      unfold cutLoop; exact List.contains_iff_mem.2 (H.solve i.1)
    exact Bool.false_ne_true (i.2.symm.trans h)⟩
  unfold termEvalDBlobAt
  rw [LF.minusValue_of_isEmpty, H.hardMapBlob_eq, H.cutJac_eq, ite_eq_left rfl]

end TwoCutReal

end DISFact.GE
