import DISFact.Assembly.TwoCutValue

/-!
# The hard region term with a real gluon: kinematics and phase space (P4.h13 region)

First steps for `evalD (T_{T}Γ)` of the two-cut graphs (`NOTES/design-p4-k2-kernel.md` §5, "Paper argument for the hard region term").
* `HardTwoCut.hardMapBlob_eq`, `HardTwoCut.termEvalDBlobAt_eq`: [GE.E29k], [GE.E29l] when the gluon, the second cut line, is in the hard
  part, so that the hard cut line has the minus component `q̂⁻ ± l⁻`. `TwoCut` [P4.h11.v.d1] is the case `c = 0`: the line does not see `l⁻`.
* `integral_plus_transverse`: `(l⁺, l_T²)` in terms of the quark's plus fraction `u` and the total plus momentum `w = k̂⁺ + q̂⁺`.
-/

namespace DISFact.GE

variable {nf : ℕ} {Γ : CutGraph nf}

/-- **[P4.h13.t1]** Two loops and two cut lines as [P4.h11.v.d1], with the coefficient `c` of loop `j` in the minus and transverse
components of the hard cut line `hq`. -/
structure HardTwoCut (t : Term Γ) (k j : Fin Γ.g.loops) (hq hg : Fin Γ.g.nH) (a b c s : ℤ) : Prop where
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
  gq : t.route.qCoeff hg = 0
  hard : t.hardPlus = some k
  pq : plusCoeff t k hq = a
  pg : plusCoeff t k hg = 0
  lg : t.lsub hg = MomSub.id Γ
  lq : ltCoeff t (Pi.single j 1) hq = c
  mom : ∀ L : FullLoop Γ, t.factorTerm.propMom hq L =
    ⟨a * (L k).plus + b * (L j).plus + t.factorTerm.kin.q.plus, c * (L j).minus + t.factorTerm.kin.q.minus,
      (c : ℝ) • (L j).perp⟩

/-- **[P4.h13.t1a]** The on-shell minus component of the gluon loop. -/
noncomputable def gluonMinus (j : Fin Γ.g.loops) (s : ℤ) (ρ : ℝ) (ℓ : LoopMomenta Γ) : ℝ :=
  s * (LF.onShellMinus (s * (ℓ j).1) ((s : ℝ) • (ℓ j).2) + ρ ^ 2 / (2 * (s * (ℓ j).1)))

/-- **[P4.h13.t1b]** The minus component `q̂⁻ + c l⁻` of the hard cut line. -/
noncomputable def hardMinus (j : Fin Γ.g.loops) (c s : ℤ) (qm ρ : ℝ) (ℓ : LoopMomenta Γ) : ℝ :=
  c * gluonMinus j s ρ ℓ + qm

/-- **[P4.h13.t1c]** The momenta of [GE.E29k]: loop `k` at the blob's `(k⁻, k_T)` with `k⁺` from the hard cut line, loop `j` on shell. -/
noncomputable def hardTwoCutMom (k j : Fin Γ.g.loops) (a b c s : ℤ) (qp qm ρ : ℝ) (ℓ : LoopMomenta Γ) :
    FullLoop Γ := fun i =>
  if i = k then ⟨((‖(c : ℝ) • (ℓ j).2‖ ^ 2 + (c : ℝ) ^ 2 * ρ ^ 2) / (2 * hardMinus j c s qm ρ ℓ) - (b * (ℓ j).1 + qp)) / a,
    (ℓ k).1, (ℓ k).2⟩
  else ⟨(ℓ j).1, gluonMinus j s ρ ℓ, (ℓ j).2⟩

namespace HardTwoCut

variable {t : Term Γ} {k j : Fin Γ.g.loops} {hq hg : Fin Γ.g.nH} {a b c s : ℤ}

/-- **[P4.h13.t2]** The momentum of the gluon line. -/
theorem lineMom (H : HardTwoCut t k j hq hg a b c s) (q : LC) (L : FullLoop Γ) :
    lineMomentum t.route q hg L =
      ⟨s * (L j).plus, s * (L j).minus, (s : ℝ) • (L j).perp⟩ := by
  have hR : ∀ x : Fin Γ.g.loops → ℝ, ∑ i, (t.route.loopCoeff hg i : ℝ) * x i = s * x j := fun x => by
    rw [Fintype.sum_eq_add k j H.ne (fun i hi => ((H.all i).elim hi.1 hi.2).elim), H.gk, H.gj]
    simp
  have hP : ∑ i, (t.route.loopCoeff hg i : ℝ) • (L i).perp = (s : ℝ) • (L j).perp := by
    rw [Fintype.sum_eq_add k j H.ne (fun i hi => ((H.all i).elim hi.1 hi.2).elim), H.gk, H.gj]
    simp
  simp only [lineMomentum, zlin, lcAdd, lcZsmul, H.gq, hR, hP, Int.cast_zero, zero_mul, zero_smul,
    add_zero]

/-- **[P4.h13.t3]** The two cut lines by index. -/
theorem index (H : HardTwoCut t k j hq hg a b c s) : ∃ iq ig : Fin (cutReps (Γ := Γ)).length,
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

/-- **[P4.h13.t4]** The hard cut line [GE.E14n]. -/
theorem hardCut_eq (H : HardTwoCut t k j hq hg a b c s) {iq ig : Fin (cutReps (Γ := Γ)).length}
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
  refine if_pos (List.all_eq_true.2 fun i _ => ?_)
  rcases hall i with h | h
  · simp [h]
  · rw [h, h2, H.gk]; simp

/-- **[P4.h13.t5]** The cut Jacobian [GE.E14a]: the factor of the gluon. -/
theorem cutJac_eq (H : HardTwoCut t k j hq hg a b c s) (ℓ : LoopMomenta Γ) :
    cutJac t ℓ = LF.cutFactor (s * (ℓ j).1) := by
  obtain ⟨iq, ig, h1, h2, hne, hall⟩ := H.index
  have hc : hardCutOf t = some iq := by
    unfold hardCutOf
    rw [H.hard]
    exact H.hardCut_eq h1 h2 hall
  unfold cutJac
  rw [H.det, inv_one, mul_one, Fintype.prod_eq_mul iq ig hne
    (fun i hi => ((hall i).elim hi.1 hi.2).elim), if_pos hc, one_mul,
    if_neg (by rw [hc]; exact fun h => hne (Option.some.inj h)), h2, H.lineMom]
  rfl

/-- **[P4.h13.t6]** The solved gluon momentum [GE.E14c]. -/
theorem assembleD_gluon (H : HardTwoCut t k j hq hg a b c s) (ρ : ℝ) (ℓ : LoopMomenta Γ)
    (m : FreeLoop t → ℝ) : assembleD t (Pi.single j 1) (-ρ ^ 2) ℓ m j =
      ⟨(ℓ j).1, s * (LF.onShellMinus (s * (ℓ j).1) ((s : ℝ) • (ℓ j).2) +
        ρ ^ 2 / (2 * (s * (ℓ j).1))), (ℓ j).2⟩ := by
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
    rw [dif_pos (hcl j)]
  have hlt : ltCoeff (cutTerm t ig) (Pi.single j 1) hg = s := by
    rw [ltCoeff_eq_sum (cutTerm t ig) _ hg H.lg]
    change ((∑ i, t.route.loopCoeff hg i * (Pi.single (M := fun _ => ℤ) j 1 : _ → ℤ) i : ℤ) : ℂ) = s
    rw [Fintype.sum_eq_single j (fun i hi => by rw [Pi.single_eq_of_ne hi, mul_zero]),
      Pi.single_eq_same, mul_one, H.gj]
  have hr : cutTarget (cutTerm t ig) (Pi.single j 1) (-ρ ^ 2) (freePart t ℓ m) hg -
      (lineMomentum t.route (cutTerm t ig).kin.q hg (freePart t ℓ m)).minus =
      LF.onShellMinus (s * (ℓ j).1) ((s : ℝ) • (ℓ j).2) + ρ ^ 2 / (2 * (s * (ℓ j).1)) := by
    unfold cutTarget
    dsimp only
    rw [show (cutTerm t ig).route = t.route from rfl, H.lineMom, hfree, hlt]
    simp only [mul_zero, sub_zero, Complex.intCast_re]
    rw [show ((s : ℝ)) ^ 2 = 1 by rw [sq, hss]]
    ring
  rw [hent, h2, hr] at hrow
  unfold assembleD
  rw [dif_pos (hcl j), dif_pos hidx]
  congr 1
  rw [← hrow, ← mul_assoc, hss, one_mul]
  rfl

/-- **[P4.h13.t7] On-shell hard kinematics [GE.E29k]** with the gluon in the hard part. -/
theorem hardMapBlob_eq (H : HardTwoCut t k j hq hg a b c s) (ρ : ℝ) (ℓ : LoopMomenta Γ)
    (m : FreeLoop t → ℝ) : hardMapBlob t (Pi.single j 1) (-ρ ^ 2) ℓ m =
      (hardTwoCutMom k j a b c s t.factorTerm.kin.q.plus t.factorTerm.kin.q.minus ρ ℓ,
        Real.pi * (if 0 < hardMinus j c s t.factorTerm.kin.q.minus ρ ℓ then 1 else 0) /
          |hardMinus j c s t.factorTerm.kin.q.minus ρ ℓ|) := by
  obtain ⟨iq, ig, h1, h2, hne, hall⟩ := H.index
  have hcl : cutLoop t k = true := by
    unfold cutLoop; exact List.contains_iff_mem.2 (H.solve k)
  have habs : |(a : ℝ)| = 1 := by rcases H.ha with h | h <;> rw [h] <;> norm_num
  unfold hardMapBlob
  rw [H.hard]
  dsimp only
  rw [H.hardCut_eq h1 h2 hall]
  dsimp only
  rw [h1, H.mom, H.pq, H.lq, H.qk, if_pos hcl, Function.update_self,
    Function.update_of_ne H.ne.symm, H.assembleD_gluon, habs]
  refine Prod.ext ?_ (by simp only [one_mul]; rfl)
  funext i
  dsimp only
  unfold hardTwoCutMom
  rcases H.all i with rfl | rfl
  · rw [Function.update_self, if_pos rfl]
    congr 1
    simp only [Complex.intCast_re, mul_zero, zero_add, mul_neg, sub_neg_eq_add]
    rfl
  · rw [Function.update_of_ne H.ne.symm, if_neg H.ne.symm, H.assembleD_gluon]
    rfl

/-- **[P4.h13.t8] The value [GE.E29l]** with the gluon in the hard part. -/
theorem termEvalDBlobAt_eq (H : HardTwoCut t k j hq hg a b c s) (ρ η : ℝ) (ℓ : LoopMomenta Γ) (ε : ℂ) :
    termEvalDBlobAt t true (Pi.single j 1) (-ρ ^ 2) ℓ η ε =
      ((2 * Real.pi : ℂ) ^ (4 * Γ.g.loops))⁻¹ * (2 * Real.pi : ℂ) ^ (2 * ε) *
        (LF.cutFactor (s * (ℓ j).1) : ℂ) *
        (((Real.pi * (if 0 < hardMinus j c s t.factorTerm.kin.q.minus ρ ℓ then 1 else 0) /
            |hardMinus j c s t.factorTerm.kin.q.minus ρ ℓ| : ℝ) : ℂ) *
          preIntegrandD t ⟨Pi.single j 1,
            hardTwoCutMom k j a b c s t.factorTerm.kin.q.plus t.factorTerm.kin.q.minus ρ ℓ, -ρ ^ 2, true⟩
            η (4 - 2 * ε)) := by
  haveI : IsEmpty (FreeLoop t) := ⟨fun i => by
    have h : cutLoop t i.1 = true := by
      unfold cutLoop; exact List.contains_iff_mem.2 (H.solve i.1)
    exact Bool.false_ne_true (i.2.symm.trans h)⟩
  unfold termEvalDBlobAt
  rw [LF.minusValue_of_isEmpty, H.hardMapBlob_eq, H.cutJac_eq, if_pos rfl]

end HardTwoCut

end DISFact.GE

namespace DISFact.HardKernelReal

open MeasureTheory Set

/-- **[P4.h13.t9]** On-shell kinematics of the hard real cut: with `l⁺ = (1 − u) w`, `l_T² = 2q⁻ l⁺ u`, the gluon has `l⁻ = u q⁻`,
the quark has `p̂⁻ = (1 − u) q⁻`, and `l⁺ + l_T²/(2p̂⁻) = w` is the total plus momentum. -/
theorem region_kinematics {q u w : ℝ} (hq : 0 < q) (hu : u ∈ Ioo (0 : ℝ) 1) (hw : 0 < w) :
    2 * q * ((1 - u) * w) * u / (2 * ((1 - u) * w)) = u * q ∧
      (1 - u) * w + 2 * q * ((1 - u) * w) * u / (2 * (q - u * q)) = w := by
  have h1 : 1 - u ≠ 0 := (sub_pos.2 hu.2).ne'
  have h2 : q - u * q ≠ 0 := by
    rw [show q - u * q = (1 - u) * q by ring]
    exact mul_ne_zero h1 hq.ne'
  constructor
  · field_simp
  · field_simp
    ring

/-- **[P4.h13.t10] Phase space of the hard region term:** the integral over the gluon's `l⁺ > 0` and `r = l_T² < 2q⁻l⁺` in terms of
`u` and `w` of [P4.h13.t9]. -/
theorem integral_plus_transverse (q : ℝ) (F : ℝ → ℝ → ℂ)
    (hF : Integrable (Function.uncurry fun l u : ℝ => (2 * q * l) • F l (2 * q * l * u))
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioc 0 1)))) :
    (∫ l in Ioi (0 : ℝ), ∫ r in (0 : ℝ)..(2 * q * l), F l r) =
      ∫ u in (0 : ℝ)..1, ∫ w in Ioi (0 : ℝ),
        (2 * q * (1 - u) ^ 2 * w) • F ((1 - u) * w) (2 * q * ((1 - u) * w) * u) := by
  have e1 : ∀ l : ℝ, (∫ r in (0 : ℝ)..(2 * q * l), F l r) = ∫ u in Ioc (0 : ℝ) 1, (2 * q * l) • F l (2 * q * l * u) := by
    intro l
    have h := intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := 1) (F l) (2 * q * l)
    rw [mul_zero, mul_one] at h
    rw [← h, ← intervalIntegral.integral_smul, intervalIntegral.integral_of_le zero_le_one]
  simp only [e1]
  rw [integral_integral_swap hF, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
    integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun u hu => ?_
  have h1u : 0 < 1 - u := sub_pos.2 hu.2
  have h := integral_comp_mul_left_Ioi (fun l => (2 * q * l) • F l (2 * q * l * u)) 0 h1u
  rw [mul_zero] at h
  have h' : (∫ l in Ioi (0 : ℝ), (2 * q * l) • F l (2 * q * l * u)) =
      (1 - u) • ∫ w in Ioi (0 : ℝ), (2 * q * ((1 - u) * w)) • F ((1 - u) * w) (2 * q * ((1 - u) * w) * u) := by
    rw [h, smul_inv_smul₀ h1u.ne']
  refine h'.trans ?_
  rw [← integral_smul]
  refine setIntegral_congr_fun measurableSet_Ioi fun w _ => ?_
  rw [smul_smul]
  congr 1
  ring

end DISFact.HardKernelReal
