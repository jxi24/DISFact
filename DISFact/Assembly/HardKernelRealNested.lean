import DISFact.Assembly.HardKernelRealNestedTerms
import DISFact.Assembly.HardKernelRegionRealTerms
import DISFact.Assembly.HardKernelVertexNestedSum
import DISFact.Assembly.OrderTwoLadderTop

/-!
# [P4.h13.reg.c.v] The nested term `T_{T} T_{T,x} Γ` of the interference cuts has value `0`

Two cut lines: the hard line with `(k̂⁺ − l⁺ − xP⁺, q̂⁻, 0)`, so `k̂⁺ = l⁺ + xP⁺`, and the gluon on shell. After the
projections the invariants are `Ŝ² = −l_T² (l⁺ + xP⁺)/l⁺` and `K̂² = 2 l⁺ q̂⁻`. The continued `l_T` integral is a tadpole
with mass squared `∓iη l⁺/(l⁺ + xP⁺)`, of size `η^{−Re ε}`, and the rest is integrable for `Re ε < 0`.
-/

open Complex Filter Set Topology MeasureTheory

namespace DISFact.GE

variable {nf : ℕ} {Γ : CutGraph nf}

/-- **[P4.h13.reg.c.v.d1]** Two loops and two cut lines: `hq` is the hard cut line with coefficients `a, b` on
the loops `k, j`, and `hg` carries `±` loop `j` only. As [P4.h11.v.d1], but the gluon line may see a projection of loop
`k`, which it does not carry; only its regulated coefficient is asked. -/
structure TwoCutNest (t : Term Γ) (k j : Fin Γ.g.loops) (hq hg : Fin Γ.g.nH) (a b s : ℤ) : Prop where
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
  lg : ∀ i, ltCoeff (cutTerm t i) (Pi.single j 1) hg = s
  lq : ltCoeff t (Pi.single j 1) hq = 0
  mom : ∀ L : FullLoop Γ, t.factorTerm.propMom hq L =
    ⟨a * (L k).plus + b * (L j).plus + t.factorTerm.kin.q.plus, t.factorTerm.kin.q.minus, 0⟩

namespace TwoCutNest

variable {t : Term Γ} {k j : Fin Γ.g.loops} {hq hg : Fin Γ.g.nH} {a b s : ℤ}


/-- **[P4.h13.reg.c.v.t2]** The momentum of the gluon line. -/
theorem lineMom (H : TwoCutNest t k j hq hg a b s) (q : LC) (L : FullLoop Γ) :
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

/-- **[P4.h13.reg.c.v.t3]** The two cut lines by index. -/
theorem index (H : TwoCutNest t k j hq hg a b s) : ∃ iq ig : Fin (cutReps (Γ := Γ)).length,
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

/-- **[P4.h13.reg.c.v.t4]** The hard cut line [GE.E14n]. -/
theorem hardCut_eq (H : TwoCutNest t k j hq hg a b s) {iq ig : Fin (cutReps (Γ := Γ)).length}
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

/-- **[P4.h13.reg.c.v.t5]** The cut Jacobian [GE.E14a]: the factor of the gluon. -/
theorem cutJac_eq (H : TwoCutNest t k j hq hg a b s) (ℓ : LoopMomenta Γ) :
    cutJac t ℓ = LF.cutFactor (s * (ℓ j).1) := by
  obtain ⟨iq, ig, h1, h2, hne, hall⟩ := H.index
  have hc : hardCutOf t = some iq := by
    unfold hardCutOf
    rw [H.hard]
    exact H.hardCut_eq h1 h2 hall
  unfold cutJac
  rw [H.det, inv_one, mul_one, Fintype.prod_eq_mul iq ig hne
    (fun i hi => ((hall i).elim hi.1 hi.2).elim), ite_eq_left hc, one_mul,
    ite_eq_right (by rw [hc]; exact fun h => hne (Option.some.inj h)), h2, H.lineMom]
  rfl

/-- **[P4.h13.reg.c.v.t5a]** The hard cut line does not contain `l_T` [GE.E14v]. -/
theorem not_hasLT (H : TwoCutNest t k j hq hg a b s) : ¬ hardCutHasLT t (Pi.single j 1) := by
  obtain ⟨iq, ig, h1, h2, -, hall⟩ := H.index
  refine not_hardCutHasLT t _ fun i hi => ?_
  have hc : hardCutOf t = some iq := by
    unfold hardCutOf
    rw [H.hard]
    exact H.hardCut_eq h1 h2 hall
  rw [← Option.some.inj (hc.symm.trans hi), h1, H.lq]

/-- **[P4.h13.reg.c.v.t6]** The solved gluon momentum [GE.E14c]. -/
theorem assembleD_gluon (H : TwoCutNest t k j hq hg a b s) (ρ : ℝ) (ℓ : LoopMomenta Γ)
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
    rw [dite_eq_left (hcl j)]
  have hlt : ltCoeff (cutTerm t ig) (Pi.single j 1) hg = s := H.lg ig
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
  rw [dite_eq_left (hcl j), dite_eq_left hidx]
  congr 1
  rw [← hrow, ← mul_assoc, hss, one_mul]
  rfl

/-- **[P4.h13.reg.c.v.t7] On-shell hard kinematics [GE.E29k] with two cut lines.** -/
theorem hardMapBlob_eq (H : TwoCutNest t k j hq hg a b s) (ρ : ℝ) (ℓ : LoopMomenta Γ)
    (m : FreeLoop t → ℝ) : hardMapBlob t (Pi.single j 1) (-ρ ^ 2) ℓ m =
      (twoCutMom k j a b s t.factorTerm.kin.q.plus ρ ℓ,
        Real.pi * (if 0 < t.factorTerm.kin.q.minus then 1 else 0) / |t.factorTerm.kin.q.minus|) := by
  obtain ⟨iq, ig, h1, h2, hne, hall⟩ := H.index
  have hcl : cutLoop t k = true := by
    unfold cutLoop; exact List.contains_iff_mem.2 (H.solve k)
  have habs : |(a : ℝ)| = 1 := by rcases H.ha with h | h <;> rw [h] <;> norm_num
  unfold hardMapBlob
  rw [H.hard]
  dsimp only
  rw [H.hardCut_eq h1 h2 hall]
  dsimp only
  rw [h1, H.mom, H.pq, H.lq, H.qk, ite_eq_left hcl, Function.update_self,
    Function.update_of_ne H.ne.symm, H.assembleD_gluon, habs]
  refine Prod.ext ?_ (by simp)
  funext i
  dsimp only
  unfold twoCutMom
  rcases H.all i with rfl | rfl
  · rw [Function.update_self, ite_eq_left rfl]
    congr 1
    simp
  · rw [Function.update_of_ne H.ne.symm, ite_eq_right H.ne.symm, H.assembleD_gluon]

/-- **[P4.h13.reg.c.v.t] The value [GE.E29l] with two cut lines.** -/
theorem termEvalDBlobAt_eq (H : TwoCutNest t k j hq hg a b s) (ρ η : ℝ) (ℓ : LoopMomenta Γ) (ε : ℂ) :
    termEvalDBlobAt t true (Pi.single j 1) (-ρ ^ 2) ℓ η ε =
      ((2 * Real.pi : ℂ) ^ (4 * Γ.g.loops))⁻¹ * (2 * Real.pi : ℂ) ^ (2 * ε) *
        (LF.cutFactor (s * (ℓ j).1) : ℂ) *
        (((Real.pi * (if 0 < t.factorTerm.kin.q.minus then 1 else 0) /
            |t.factorTerm.kin.q.minus| : ℝ) : ℂ) *
          preIntegrandD t ⟨Pi.single j 1, twoCutMom k j a b s t.factorTerm.kin.q.plus ρ ℓ, -ρ ^ 2, true⟩
            η (4 - 2 * ε)) := by
  have : IsEmpty (FreeLoop t) := ⟨fun i => by
    have h : cutLoop t i.1 = true := by
      unfold cutLoop; exact List.contains_iff_mem.2 (H.solve i.1)
    exact Bool.false_ne_true (i.2.symm.trans h)⟩
  unfold termEvalDBlobAt
  rw [LF.minusValue_of_isEmpty, H.hardMapBlob_eq, H.cutJac_eq, ite_eq_left rfl]

end TwoCutNest

end DISFact.GE

namespace DISFact.RegionReal

open _root_.DISFact.GE _root_.DISFact.HardKernelReal _root_.DISFact.OrderTwo

/-! ### The `l_T` integral and the bound -/

/-- **[P4.h13.reg.c.v.h1]** The denominators with the sign of the side. -/
theorem feynmanDenom_sgI (b : Bool) (z : ℂ) (η : ℝ) : Model.SM.feynmanDenom b z η = z + sgI b * η := by
  cases b <;> simp [Model.SM.feynmanDenom, Chain.i0Sign, sgI] <;> ring

/-- **[P4.h13.reg.c.v.d2]** The two propagators of the nested term, `K̂² = 2 l⁺ q̂⁻` on the side `!b` and
`Ŝ² = −t (l⁺ + X)/l⁺` on the side `b`; `X = xP⁺`, `t = l_T²`. -/
noncomputable def nestG (b : Bool) (qm X η l t : ℝ) : ℂ :=
  (Model.SM.feynmanDenom (!b) ((2 * l * qm : ℝ) : ℂ) η)⁻¹ * (Model.SM.feynmanDenom b ((-(t * (l + X) / l) : ℝ) : ℂ) η)⁻¹

/-- **[P4.h13.reg.c.v.d3]** The value of the `l_T` integral of [P4.h13.reg.c.v.d2]. -/
noncomputable def nestT (b : Bool) (qm X : ℝ) (ε : ℂ) (η l : ℝ) : ℂ :=
  (Real.pi : ℂ) ^ (1 - ε) * Gamma ε * (-((l / (l + X) : ℝ) : ℂ) * (Model.SM.feynmanDenom (!b) ((2 * l * qm : ℝ) : ℂ) η)⁻¹ *
    (-(sgI b * ((η * (l / (l + X)) : ℝ) : ℂ))) ^ (-ε))

/-- **[P4.h13.reg.c.v.a] The `l_T` integral**: one tadpole with mass squared `∓iη l⁺/(l⁺ + X)`. -/
theorem radialDimReg_nestG (c : ℂ) (b : Bool) (qm : ℝ) {X l η : ℝ} (hX : 0 < X) (hl : 0 < l) (hη : 0 < η) {ε : ℂ} (h0 : ε ≠ 0)
    (h1 : ‖ε‖ < 1) : radialDimReg.integral (FR.transverseDim ε) 2 (fun v ρ => c * nestG b qm X η l (‖v‖ ^ 2 + ρ ^ 2)) =
      c * nestT b qm X ε η l := by
  have hy : 0 < η * (l / (l + X)) := by positivity
  obtain ⟨_, hi⟩ := etaShift_facts b hy
  have hs := mem_slitPlane_iff.2 (Or.inr hi)
  have h := radialDimReg_two_tadpoles_parallel (r := 2) one_le_two hs hs h0 h1
    (c * (-((l / (l + X) : ℝ) : ℂ) * (Model.SM.feynmanDenom (!b) ((2 * l * qm : ℝ) : ℂ) η)⁻¹)) 0
  refine Eq.trans (congrArg _ (funext fun v => funext fun ρ => ?_)) (h.trans ?_)
  · have e : Model.SM.feynmanDenom b ((-((‖v‖ ^ 2 + ρ ^ 2) * (l + X) / l) : ℝ) : ℂ) η =
        -(((l + X) / l : ℝ) : ℂ) * (((‖v‖ ^ 2 + ρ ^ 2 : ℝ) : ℂ) + -(sgI b * ((η * (l / (l + X)) : ℝ) : ℂ))) := by
      have hlC : (l : ℂ) ≠ 0 := by exact_mod_cast hl.ne'
      have hlX : (l + X : ℂ) ≠ 0 := by exact_mod_cast (add_pos hl hX).ne'
      rw [feynmanDenom_sgI]
      push_cast
      field_simp
      ring
    unfold nestG
    rw [e, mul_inv, ← neg_inv, ← ofReal_inv, inv_div, zero_div, add_zero, div_eq_mul_inv]
    ring
  · unfold nestT; ring

/-- **[P4.h13.reg.c.v.b] The bound** `O(η^{−Re ε} (l⁺)^{−Re ε})` of [P4.h13.reg.c.v.d3]. -/
theorem norm_nestT_le (b : Bool) {qm X l η : ℝ} (hq : 0 < qm) (hX : 0 < X) (hl : 0 < l) (hη : 0 < η) {ε : ℂ} (h0 : ε.re < 0) :
    ‖nestT b qm X ε η l‖ ≤ ‖(Real.pi : ℂ) ^ (1 - ε) * Gamma ε‖ * (Real.exp (Real.pi * |(-ε).im|) *
      ((2 * qm * X)⁻¹ * X⁻¹ ^ (-ε.re))) * η ^ (-ε.re) * l ^ (-ε.re) := by
  have hs : 0 < -ε.re := by linarith
  have hlX : 0 < l + X := by positivity
  have hr : l / (l + X) ≤ l * X⁻¹ := by
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ hX (by linarith)) hl.le
  have hsg : ‖sgI b‖ = 1 := by cases b <;> simp [sgI]
  have n1 : ‖-((l / (l + X) : ℝ) : ℂ) * (Model.SM.feynmanDenom (!b) ((2 * l * qm : ℝ) : ℂ) η)⁻¹‖ ≤ (2 * qm * X)⁻¹ := by
    have hd := (norm_feynmanDenom (!b) (2 * l * qm) η).1
    rw [abs_of_pos (by positivity)] at hd
    rw [norm_mul, norm_neg, norm_inv, norm_real, Real.norm_of_nonneg (by positivity)]
    calc _ ≤ l * X⁻¹ * (2 * l * qm)⁻¹ := mul_le_mul hr (inv_anti₀ (by positivity) hd) (by positivity) (by positivity)
      _ = _ := by field_simp
  have n2 : ‖(-(sgI b * ((η * (l / (l + X)) : ℝ) : ℂ))) ^ (-ε)‖ ≤
      Real.exp (Real.pi * |(-ε).im|) * (η ^ (-ε.re) * (l ^ (-ε.re) * X⁻¹ ^ (-ε.re))) := by
    refine (norm_cpow_le_exp _ _).trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
    rw [norm_neg, norm_mul, hsg, one_mul, norm_real, Real.norm_of_nonneg (by positivity), neg_re,
      ← Real.mul_rpow hl.le (by positivity), ← Real.mul_rpow hη.le (by positivity)]
    exact Real.rpow_le_rpow (by positivity) (mul_le_mul_of_nonneg_left hr hη.le) hs.le
  unfold nestT
  rw [norm_mul, norm_mul (_ * _) (_ ^ _)]
  calc _ ≤ ‖(Real.pi : ℂ) ^ (1 - ε) * Gamma ε‖ * ((2 * qm * X)⁻¹ *
        (Real.exp (Real.pi * |(-ε).im|) * (η ^ (-ε.re) * (l ^ (-ε.re) * X⁻¹ ^ (-ε.re))))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul n1 n2 (norm_nonneg _) (by positivity)) (norm_nonneg _)
    _ = _ := by ring

/-! ### The form of the nested term -/

variable {nf : ℕ} {Γ : CutGraph nf} {P x qm : ℝ}

/-- **[P4.h13.reg.c.v.d4] The nested form with two cut lines**: the pre-integrand is a constant times the target density at
`(l⁺ + xP⁺, ±k⁻, ±k_T)` times the propagators [P4.h13.reg.c.v.d2]. -/
structure NestForm (t : Term Γ) (k j : Fin Γ.g.loops) (hq hg : Fin Γ.g.nH) (a s : ℤ) (b : Bool) (P x qm : ℝ)
    (C : ℂ → ℂ) (dens : LC → ℂ) : Prop where
  two : TwoCutNest t k j hq hg a (-s) s
  loops : Γ.g.loops = 2
  pdf : t.kin.pdf = none
  pct : t.pdfCt = none
  ons : onShellInsertion t = false
  shape : hardShape t.route = .one j (Pi.single j 1)
  q : t.factorTerm.kin.q = ⟨-(x * P), qm, 0⟩
  pre : ∀ (ℓ : LoopMomenta Γ) (ρ η : ℝ) (ε : ℂ), ε ≠ 0 → 0 < η → 0 < s * (ℓ j).1 →
    preIntegrandD t ⟨Pi.single j 1, twoCutMom k j a (-s) s (-(x * P)) ρ ℓ, -ρ ^ 2, true⟩ η (4 - 2 * ε) =
      C ε * dens ⟨s * (ℓ j).1 + x * P, a * (ℓ k).1, (a : ℝ) • (ℓ k).2⟩ *
        nestG b qm (x * P) η (s * (ℓ j).1) (‖(ℓ j).2‖ ^ 2 + ρ ^ 2)

/-- **[P4.h13.reg.c.v.d5]** The `l⁺` integrand of the nested term after the `l_T` integral. -/
noncomputable def nestW (b : Bool) (P x qm : ℝ) (C : ℂ → ℂ) (ε : ℂ) (η : ℝ) (D : ℝ → ℂ) (l : ℝ) : ℂ :=
  if 0 < l then loopNorm ε * ((Real.pi / l : ℝ) : ℂ) * ((Real.pi / qm : ℝ) : ℂ) * C ε * D ((l + x * P) / P) *
    nestT b qm (x * P) ε η l else 0

namespace NestForm

variable {t : Term Γ} {k j : Fin Γ.g.loops} {hq hg : Fin Γ.g.nH} {a s : ℤ} {b : Bool} {C : ℂ → ℂ} {dens : LC → ℂ}

/-- **[P4.h13.reg.c.v.c1]** The hard loop's value [GE.E29n] of the nested term. -/
theorem hardValueOne_eq (H : NestForm t k j hq hg a s b P x qm C dens) (hP : 0 < P) (hx : 0 < x) (hqm : 0 < qm)
    (z : {i // i ≠ j} → LF.Momentum) {η : ℝ} (hη : 0 < η) {ε : ℂ} (hε : ε ≠ 0) (hε1 : ‖ε‖ < 1) :
    hardValueOne radialDimReg t j (Pi.single j 1) z η ε =
      ∫ l, nestW b P x qm C ε η (fun ξ => dens ⟨ξ * P, ((a : ℝ) • z ⟨k, H.two.ne⟩).1, ((a : ℝ) • z ⟨k, H.two.ne⟩).2⟩) l := by
  have hwo : ∀ lp v, withHard j z lp v k = z ⟨k, H.two.ne⟩ := fun lp v => by simp [withHard, H.two.ne]
  have hwu : ∀ lp v, withHard j z lp v j = (lp, v) := fun lp v => by simp [withHard]
  have h1 : t.factorTerm.kin.q.minus = qm := congrArg LC.minus H.q
  have h2 : t.factorTerm.kin.q.plus = -(x * P) := congrArg LC.plus H.q
  have hL : 4 * Γ.g.loops = 8 := by rw [H.loops]
  rw [hardValueOne_of_not_hasLT _ _ _ _ _ _ _ (pinPlus_dis _ H.pdf _) H.two.hard H.two.not_hasLT]
  have habs : |((s : ℝ))⁻¹| = 1 := by rcases H.two.hs with e | e <;> rw [e] <;> norm_num
  set D : ℝ → ℂ := fun ξ => dens ⟨ξ * P, ((a : ℝ) • z ⟨k, H.two.ne⟩).1, ((a : ℝ) • z ⟨k, H.two.ne⟩).2⟩ with hD
  have hsub := Measure.integral_comp_mul_left (fun l : ℝ => nestW b P x qm C ε η D l) (s : ℝ)
  rw [habs, one_smul] at hsub
  refine Eq.trans (integral_congr_ae (.of_forall fun lp => ?_)) hsub
  dsimp only
  simp only [H.two.termEvalDBlobAt_eq, h1, h2, hL, hwu]
  unfold nestW
  by_cases hl : 0 < s * lp
  · rw [ite_eq_left hl]
    refine Eq.trans (congrArg _ (funext fun v => funext fun ρ => ?_))
      (radialDimReg_nestG (loopNorm ε * ((Real.pi / (s * lp) : ℝ) : ℂ) * ((Real.pi / qm : ℝ) : ℂ) * C ε *
        D ((s * lp + x * P) / P)) b qm (mul_pos hx hP) hl hη hε hε1)
    have hpre := H.pre (withHard j z lp v) ρ η ε hε hη (by rw [hwu]; exact hl)
    rw [hpre, hwo, hwu, hD]
    dsimp only
    rw [div_mul_cancel₀ _ hP.ne', LF.cutFactor, ite_eq_left hl, ite_eq_left hqm, abs_of_pos hqm, mul_one, loopNorm]
    rw [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  · rw [ite_eq_right hl]
    have e : LF.cutFactor (s * lp) = 0 := by unfold LF.cutFactor; exact ite_eq_right hl
    simp only [e, ofReal_zero, mul_zero, zero_mul]
    exact radialDimReg_zero _ _

/-- **[P4.h13.reg.c.v.c2] The limit `η → 0⁺` of the outer integral** is `0` for `Re ε < 0`. -/
theorem tendsto_integral_hardValueOne (H : NestForm t k j hq hg a s b P x qm C dens) (hP : 0 < P) (hqm : 0 < qm)
    (hx : 0 < x) {ε : ℂ} (hε : ε.re < 0) (hε1 : ‖ε‖ < 1)
    (HD : RealDens (fun ξ p => dens ⟨ξ * P, p.1, p.2⟩) x) :
    Tendsto (fun η : ℝ => ∫ z, hardValueOne radialDimReg t j (Pi.single j 1) z η ε
        ∂pinMeasure (fun i : {i // i ≠ j} => pinPlus t i.1)) (𝓝[>] 0) (𝓝 0) := by
  have hε0 : ε ≠ 0 := fun e => by simp [e] at hε
  obtain ⟨g₀, hg₀, hgb₀⟩ := HD.dom
  set g : LF.Momentum → ℝ := fun p => |g₀ p| with hgdef
  have hg : Integrable g := hg₀.abs
  have hgb : ∀ ξ ∈ Ioc x 1, ∀ p : LF.Momentum, ‖dens ⟨ξ * P, p.1, p.2⟩‖ ≤ g p :=
    fun ξ hξ p => (hgb₀ ξ hξ p).trans (le_abs_self _)
  have hgn : ∀ p, 0 ≤ g p := fun p => abs_nonneg _
  set σ : ℝ := -ε.re with hσ
  have hσ0 : 0 < σ := by rw [hσ]; linarith
  have hX : 0 < x * P := mul_pos hx hP
  set B0 : ℝ := ‖(Real.pi : ℂ) ^ (1 - ε) * Gamma ε‖ * (Real.exp (Real.pi * |(-ε).im|) *
      ((2 * qm * (x * P))⁻¹ * (x * P)⁻¹ ^ σ)) with hB0
  have hB00 : 0 ≤ B0 := by positivity
  set B : ℝ := ‖loopNorm ε‖ * Real.pi * (Real.pi / qm) * ‖C ε‖ * B0 with hB
  have hint : IntegrableOn (fun l : ℝ => l ^ (σ - 1)) (Ioo (0 : ℝ) P) :=
    (intervalIntegral.integrableOn_Ioo_rpow_iff hP).2 (by linarith)
  set J : ℝ := ∫ l in Ioo (0 : ℝ) P, l ^ (σ - 1) with hJ
  -- the bound at fixed target momentum
  have hin : ∀ η, 0 < η → ∀ p : LF.Momentum,
      ‖∫ l, nestW b P x qm C ε η (fun ξ => dens ⟨ξ * P, p.1, p.2⟩) l‖ ≤ B * η ^ σ * J * g p := by
    intro η hη p
    have hi : Integrable (fun l => B * η ^ σ * g p * (Ioo (0 : ℝ) P).indicator (fun l => l ^ (σ - 1)) l) :=
      ((integrable_indicator_iff measurableSet_Ioo).2 hint).const_mul _
    refine (norm_integral_le_of_norm_le hi (.of_forall fun l => ?_)).trans_eq ?_
    · unfold nestW
      by_cases hl : 0 < l
      · rw [ite_eq_left hl]
        have hξx : x < (l + x * P) / P := by rw [lt_div_iff₀ hP]; linarith
        by_cases hξ : (l + x * P) / P ≤ 1
        · have hlP : l < P := by rw [div_le_one hP] at hξ; linarith
          have hd := hgb _ ⟨hξx, hξ⟩ p
          have hT := norm_nestT_le b hqm hX hl hη hε
          rw [indicator_of_mem (show l ∈ Ioo (0 : ℝ) P from ⟨hl, hlP⟩)]
          have hpow : l ^ σ = l ^ (σ - 1) * l := by
            rw [Real.rpow_sub_one hl.ne', div_mul_cancel₀ _ hl.ne']
          have n0 : ‖((Real.pi / l : ℝ) : ℂ)‖ = Real.pi / l := by
            rw [norm_real, Real.norm_of_nonneg (by positivity)]
          have n1 : ‖((Real.pi / qm : ℝ) : ℂ)‖ = Real.pi / qm := by
            rw [norm_real, Real.norm_of_nonneg (by positivity)]
          have hg0 : 0 ≤ g p := (norm_nonneg _).trans hd
          rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, n0, n1]
          refine (mul_le_mul (mul_le_mul_of_nonneg_left hd (by positivity)) hT (norm_nonneg _) (by positivity)).trans_eq ?_
          rw [← hσ, ← hB0, hpow, hB]
          field_simp
        · have hz : dens ⟨(l + x * P) / P * P, p.1, p.2⟩ = 0 := HD.zero _ (not_le.1 hξ) p
          have hg0 := hgn p
          dsimp only
          rw [hz, mul_zero, zero_mul, norm_zero]
          exact mul_nonneg (by positivity) (indicator_nonneg (fun l (hl : l ∈ Ioo (0 : ℝ) P) => Real.rpow_nonneg hl.1.le _) _)
      · rw [ite_eq_right hl, norm_zero, indicator_of_notMem (show l ∉ Ioo (0 : ℝ) P from fun h => hl h.1), mul_zero]
    · rw [integral_const_mul, integral_indicator measurableSet_Ioo, ← hJ]; ring
  have hlim : Tendsto (fun η : ℝ => B * η ^ σ * J * ∫ p, g p) (𝓝[>] 0) (𝓝 0) := by
    have h := ((Real.continuousAt_rpow_const (0 : ℝ) σ (Or.inr hσ0.le)).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))).const_mul B |>.mul_const J |>.mul_const (∫ p, g p)
    simpa [Real.zero_rpow hσ0.ne'] using h
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [self_mem_nhdsWithin] with η hη
  rw [integral_one_loop t H.pdf H.two.ne H.two.all _
    (fun p => ∫ l, nestW b P x qm C ε η (fun ξ => dens ⟨ξ * P, ((a : ℝ) • p).1, ((a : ℝ) • p).2⟩) l)
    fun z => H.hardValueOne_eq hP hx hqm z hη hε0 hε1, ← integral_const_mul]
  refine (congrArg norm (integral_sign_smul H.two.ha fun p => ∫ l, nestW b P x qm C ε η
    (fun ξ => dens ⟨ξ * P, p.1, p.2⟩) l)).trans_le ?_
  exact norm_integral_le_of_norm_le (hg.const_mul _) (.of_forall fun p => hin η hη p)

/-- **[P4.h13.reg.c.v.c] The bare value [GE.E30] of a term of nested form is `0`** near `ε = 0`. -/
theorem termEvalDBare_eq_zero (H : NestForm t k j hq hg a s b P x qm C dens) (hP : 0 < P) (hqm : 0 < qm) (hx : 0 < x)
    (HD : RealDens (fun ξ p => dens ⟨ξ * P, p.1, p.2⟩) x) : termEvalDBare radialDimReg t =ᶠ[𝓝[≠] 0] fun _ => 0 := by
  have hl : DR.limCont (fun (η : ℝ) (ε : ℂ) => ∫ z, hardValueOne radialDimReg t j (Pi.single j 1) z η ε
      ∂pinMeasure (fun i : {i // i ≠ j} => pinPlus t i.1)) =ᶠ[𝓝[≠] 0] fun _ => 0 := by
    refine DR.limCont_eventuallyEq (MeromorphicAt.const _ _) ?_
    have hb : ∀ᶠ z in 𝓝[{z : ℂ | z.re < 0}] (0 : ℂ), z ∈ Metric.ball (0 : ℂ) 1 :=
      nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 one_pos)
    filter_upwards [hb, self_mem_nhdsWithin] with z hz hre
    exact H.tendsto_integral_hardValueOne hP hqm hx hre (mem_ball_zero_iff.1 hz) HD
  filter_upwards [hl] with ε hε
  unfold termEvalDBare
  rw [H.pct, H.ons, H.shape]
  simp only [Option.isSome_none, Bool.or_self, Bool.false_eq_true, ite_false]
  exact (congrArg _ hε).trans (mul_zero _)

end NestForm

end DISFact.RegionReal
