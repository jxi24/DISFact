import DISFact.Assembly.NonVacuityStruckInner
import DISFact.Assembly.HardKernelRegionRealValue
import DISFact.Assembly.WilsonOnePdfValue

/-!
# [P5.V.1.S1] Exact two-cut kinematics of a self-energy cut and the value of the hard loop

`ExactForm`: an exact two-loop term with two cut lines, the gluon `hg` (loop `j`) and the quark `hq`, whose sum is the
momentum `K = k + q` of the uncut lines. At fixed target leg the hard loop has the value
`N(ε) X⁻¹ ∫₀^∞ dK K^{-ε} K/(K²+η²) (α K⁻ + β K⁺) ρ(k)`, `X = K⁺` (`ExactForm.hardValueOne_eq`), and `0` for `X ≤ 0`.
-/

namespace DISFact.NonVac

open Complex Filter Set Topology MeasureTheory _root_.DISFact.GE _root_.DISFact.DR

variable {nf : ℕ} {Γ : CutGraph nf}

/-- **[P5.V.1.S1.e1] Exact cut lines are on shell:** if all loops are solved, the minus component of a cut line at the
assembled momenta [GE.E14c] is its on-shell value [GE.E14]. -/
theorem cut_minus (t : Term Γ) (hh : t.hardPlus = none) (hs : ∀ i, i ∈ solveLoops t)
    (hl : (solveLoops t).length = (cutReps (Γ := Γ)).length) (hd : (cutMat t).det ≠ 0) (dir : Fin Γ.g.loops → ℤ)
    (lsq : ℝ) (ℓ : LoopMomenta Γ) (m : FreeLoop t → ℝ) (i : Fin (cutReps (Γ := Γ)).length) :
    (lineMomentum t.route t.kin.q ((cutReps (Γ := Γ)).get i) (assembleD t dir lsq ℓ m)).minus =
      cutTarget t dir lsq (freePart t ℓ m) ((cutReps (Γ := Γ)).get i) := by
  have hcl : ∀ j, cutLoop t j = true := fun j => by unfold cutLoop; exact List.contains_iff_mem.2 (hs j)
  have hidx : ∀ j, (solveLoops t).idxOf j < (cutReps (Γ := Γ)).length := fun j => by
    rw [← hl]; exact List.idxOf_lt_length_iff.2 (hs j)
  have hnd := (solveLoops_nodup_length t).1
  set r : Fin (cutReps (Γ := Γ)).length → ℝ := fun i =>
    cutTarget t dir lsq (freePart t ℓ m) ((cutReps (Γ := Γ)).get i) -
      (lineMomentum t.route t.kin.q ((cutReps (Γ := Γ)).get i) (freePart t ℓ m)).minus with hr
  have hsol : ∀ j, (assembleD t dir lsq ℓ m j).minus = ((cutMat t)⁻¹.mulVec r) ⟨_, hidx j⟩ := by
    intro j
    unfold assembleD
    rw [dite_eq_left (hcl j), dite_eq_left (hidx j)]
    unfold cutSolve
    simp only [cutTerm_of_hardPlus_none t hh]
    rfl
  have hfree : ∀ j, (freePart t ℓ m j).minus = 0 := fun j => by unfold freePart; rw [dite_eq_left (hcl j)]
  have h1 : (cutMat t).mulVec ((cutMat t)⁻¹.mulVec r) i = r i := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hd), Matrix.one_mulVec]
  have h2 : ∑ j, (t.route.loopCoeff ((cutReps (Γ := Γ)).get i) j : ℝ) * (assembleD t dir lsq ℓ m j).minus = r i := by
    rw [← h1, Matrix.mulVec, dotProduct]
    refine Finset.sum_bij (fun j _ => (⟨_, hidx j⟩ : Fin (cutReps (Γ := Γ)).length)) (fun _ _ => Finset.mem_univ _)
      (fun a _ b _ hab => (List.idxOf_inj (hs a)).1 (Fin.mk.inj hab)) (fun b _ => ?_) (fun j _ => ?_)
    · have hb : (b : ℕ) < (solveLoops t).length := by rw [hl]; exact b.2
      exact ⟨(solveLoops t)[(b : ℕ)], Finset.mem_univ _, Fin.ext (hnd.idxOf_getElem _ hb)⟩
    · rw [hsol j]
      congr 1
      unfold cutMat
      dsimp only
      rw [List.getElem?_idxOf (hs j)]
  have h3 : ∀ L : FullLoop Γ, (lineMomentum t.route t.kin.q ((cutReps (Γ := Γ)).get i) L).minus =
      ∑ j, (t.route.loopCoeff ((cutReps (Γ := Γ)).get i) j : ℝ) * (L j).minus +
        t.route.qCoeff ((cutReps (Γ := Γ)).get i) * t.kin.q.minus := fun L => by
    simp only [lineMomentum, zlin, lcAdd, lcZsmul]
  have h4 : r i = cutTarget t dir lsq (freePart t ℓ m) ((cutReps (Γ := Γ)).get i) -
      (lineMomentum t.route t.kin.q ((cutReps (Γ := Γ)).get i) (freePart t ℓ m)).minus := rfl
  rw [h3, h2, h4, h3]
  simp only [hfree, mul_zero, Finset.sum_const_zero, zero_add]
  ring

/-- **[P5.V.1.S1.d11] An exact term of self-energy form:** two loops, two cut lines `hq` (quark, `k + q - l`) and `hg`
(gluon `l`, loop `j`), and a pre-integrand equal to the virtuality kernel [P5.V.1.S1.d2] at `K = k + q` times
`α l⁻ + β l⁺` times the target density at `k`. Loop `k` runs through the target. -/
structure ExactForm (t : Term Γ) (k j : Fin Γ.g.loops) (hq hg : Fin Γ.g.nH) (a s : ℤ) (qp qm : ℝ) (C α β : ℂ → ℂ)
    (dens : LC → ℂ) : Prop where
  ne : k ≠ j
  all : ∀ i, i = k ∨ i = j
  loops : Γ.g.loops = 2
  nqg : hq ≠ hg
  reps : ∀ h, h ∈ cutReps (Γ := Γ) ↔ h = hq ∨ h = hg
  solve : ∀ i, i ∈ solveLoops t
  len : (solveLoops t).length = (cutReps (Γ := Γ)).length
  det : |(cutMat t).det| = 1
  ha : a = 1 ∨ a = -1
  hs : s = 1 ∨ s = -1
  qk : t.route.loopCoeff hq k = a
  qj : t.route.loopCoeff hq j = -s
  qq : t.route.qCoeff hq = 1 - t.route.qCoeff hg
  gk : t.route.loopCoeff hg k = 0
  gj : t.route.loopCoeff hg j = s
  hard : t.hardPlus = none
  exact : t.factorTerm = t
  pdf : t.kin.pdf = none
  pct : t.pdfCt = none
  ons : onShellInsertion t = false
  shape : hardShape t.route = .one j (Pi.single j 1)
  q : t.kin.q = ⟨qp, qm, 0⟩
  lsub : ∀ h, t.lsub h = MomSub.id Γ
  lines : ∀ h, t.route.loopCoeff h j ≠ 0 → ∃ u : ℤ, (u = 1 ∨ u = -1) ∧
    ((t.route.loopCoeff h k = 0 ∧ t.route.loopCoeff h j = u * s ∧ t.route.qCoeff h = u * t.route.qCoeff hg) ∨
      (t.route.loopCoeff h k = u * a ∧ t.route.loopCoeff h j = -(u * s) ∧
        t.route.qCoeff h = u * (1 - t.route.qCoeff hg)))
  pre : ∀ (L : FullLoop Γ) (ρ η : ℝ) (ε : ℂ) (K : LC), ε ≠ 0 → 0 < η →
    K = ⟨a * (L k).plus + qp, a * (L k).minus + qm, (a : ℝ) • (L k).perp⟩ →
    2 * LC.dot K (lineMomentum t.route t.kin.q hq L) = LC.dot K K →
    preIntegrandD t ⟨Pi.single j 1, L, -ρ ^ 2, true⟩ η (4 - 2 * ε) = C ε * virtKer η (LC.dot K K) *
      (α ε * ((lineMomentum t.route t.kin.q hg L).minus : ℝ) + β ε * ((lineMomentum t.route t.kin.q hg L).plus : ℝ)) *
        dens ⟨a * (L k).plus, a * (L k).minus, (a : ℝ) • (L k).perp⟩

namespace ExactForm

variable {t : Term Γ} {k j : Fin Γ.g.loops} {hq hg : Fin Γ.g.nH} {a s : ℤ} {qp qm : ℝ} {C α β : ℂ → ℂ} {dens : LC → ℂ}

/-- **[P5.V.1.S1.e2]** The two cut lines by index. -/
theorem index (F : ExactForm t k j hq hg a s qp qm C α β dens) : ∃ iq ig : Fin (cutReps (Γ := Γ)).length,
    (cutReps (Γ := Γ)).get iq = hq ∧ (cutReps (Γ := Γ)).get ig = hg ∧ iq ≠ ig ∧ ∀ i, i = iq ∨ i = ig := by
  obtain ⟨iq, h1⟩ := List.mem_iff_get.1 ((F.reps hq).2 (.inl rfl))
  obtain ⟨ig, h2⟩ := List.mem_iff_get.1 ((F.reps hg).2 (.inr rfl))
  have hinj := List.nodup_iff_injective_get.1
    (show (cutReps (Γ := Γ)).Nodup from (List.nodup_finRange _).filter _)
  refine ⟨iq, ig, h1, h2, fun h => F.nqg (by rw [← h1, ← h2, h]), fun i => ?_⟩
  rcases (F.reps _).1 (List.get_mem _ i) with h | h
  · exact .inl (hinj (h.trans h1.symm))
  · exact .inr (hinj (h.trans h2.symm))

/-- **[P5.V.1.S1.e3]** The momenta of the two cut lines. -/
theorem lineMom (F : ExactForm t k j hq hg a s qp qm C α β dens) (L : FullLoop Γ) :
    lineMomentum t.route t.kin.q hg L = ⟨s * (L j).plus + t.route.qCoeff hg * qp,
      s * (L j).minus + t.route.qCoeff hg * qm, (s : ℝ) • (L j).perp⟩ ∧
    lineMomentum t.route t.kin.q hq L = ⟨a * (L k).plus + qp - (s * (L j).plus + t.route.qCoeff hg * qp),
      a * (L k).minus + qm - (s * (L j).minus + t.route.qCoeff hg * qm),
        (a : ℝ) • (L k).perp - (s : ℝ) • (L j).perp⟩ := by
  constructor
  · rw [lineMomentum_two _ _ _ F.ne F.all, F.gk, F.gj, F.q]
    simp
  · rw [lineMomentum_two _ _ _ F.ne F.all, F.qk, F.qj, F.qq, F.q, LC.mk.injEq]
    refine ⟨by push_cast; ring, by push_cast; ring, ?_⟩
    push_cast
    rw [smul_zero, add_zero, neg_smul, sub_eq_add_neg]

/-- **[P5.V.1.S1.e4]** The regulated coefficients of the cut lines. -/
theorem lt (F : ExactForm t k j hq hg a s qp qm C α β dens) :
    ltCoeff t (Pi.single j 1) hg = s ∧ ltCoeff t (Pi.single j 1) hq = -(s : ℂ) := by
  constructor <;> rw [ltCoeff_eq_sum _ _ _ (F.lsub _), Fintype.sum_eq_add k j F.ne
    (fun i hi => ((F.all i).elim hi.1 hi.2).elim)]
  · simp [F.ne, F.gj]
  · simp [F.ne, F.qj]

/-- **[P5.V.1.S1.e5]** The cut lines on shell, extra transverse momentum `ρ`. -/
theorem onShell (F : ExactForm t k j hq hg a s qp qm C α β dens) (ρ : ℝ) (ℓ : LoopMomenta Γ) (m : FreeLoop t → ℝ) :
    (lineMomentum t.route t.kin.q hg (assembleD t (Pi.single j 1) (-ρ ^ 2) ℓ m)).minus =
      (‖(s : ℝ) • (ℓ j).2‖ ^ 2 + ρ ^ 2) / (2 * (s * (ℓ j).1 + t.route.qCoeff hg * qp)) ∧
    (lineMomentum t.route t.kin.q hq (assembleD t (Pi.single j 1) (-ρ ^ 2) ℓ m)).minus =
      (‖(a : ℝ) • (ℓ k).2 - (s : ℝ) • (ℓ j).2‖ ^ 2 + ρ ^ 2) /
        (2 * (a * (ℓ k).1 + qp - (s * (ℓ j).1 + t.route.qCoeff hg * qp))) := by
  obtain ⟨iq, ig, h1, h2, -, -⟩ := F.index
  have hd : (cutMat t).det ≠ 0 := fun h => by
    have := F.det; rw [h, abs_zero] at this; exact zero_ne_one this
  have hss : (s : ℝ) * s = 1 := by rcases F.hs with h | h <;> rw [h] <;> norm_num
  have hg' := cut_minus t F.hard F.solve F.len hd (Pi.single j 1) (-ρ ^ 2) ℓ m ig
  have hq' := cut_minus t F.hard F.solve F.len hd (Pi.single j 1) (-ρ ^ 2) ℓ m iq
  rw [h2] at hg'
  rw [h1] at hq'
  rw [hg', hq']
  unfold cutTarget
  dsimp only
  rw [F.lt.1, F.lt.2, (F.lineMom _).1, (F.lineMom _).2, neg_re, intCast_re, neg_sq, sq (s : ℝ), hss]
  unfold LF.onShellMinus freePart
  dsimp only
  constructor <;> ring

/-- **[P5.V.1.S1.e6]** The cut Jacobian: both factors. -/
theorem cutJac_eq (F : ExactForm t k j hq hg a s qp qm C α β dens) (ℓ : LoopMomenta Γ) :
    cutJac t ℓ = LF.cutFactor (a * (ℓ k).1 + qp - (s * (ℓ j).1 + t.route.qCoeff hg * qp)) *
      LF.cutFactor (s * (ℓ j).1 + t.route.qCoeff hg * qp) := by
  obtain ⟨iq, ig, h1, h2, hne, hall⟩ := F.index
  have hc : hardCutOf t = none := by simp [hardCutOf, F.hard]
  unfold cutJac
  simp only [hc, reduceCtorEq, ite_false, cutTerm_of_hardPlus_none t F.hard]
  rw [F.det, inv_one, mul_one, Fintype.prod_eq_mul iq ig hne (fun i hi => ((hall i).elim hi.1 hi.2).elim), h1, h2,
    (F.lineMom _).1, (F.lineMom _).2]
  rfl

/-- **[P5.V.1.S1.e7]** The value [GE.E29] without free loops. -/
theorem termEvalDAt_eq (F : ExactForm t k j hq hg a s qp qm C α β dens) (ρ η : ℝ) (ℓ : LoopMomenta Γ) (ε : ℂ) :
    ∃ m : FreeLoop t → ℝ, termEvalDAt t true (Pi.single j 1) (-ρ ^ 2) ℓ η ε = RegionReal.loopNorm ε * (cutJac t ℓ : ℂ) *
      preIntegrandD t ⟨Pi.single j 1, assembleD t (Pi.single j 1) (-ρ ^ 2) ℓ m, -ρ ^ 2, true⟩ η (4 - 2 * ε) := by
  have : IsEmpty (FreeLoop t) := ⟨fun i => by
    have h : cutLoop t i.1 = true := by unfold cutLoop; exact List.contains_iff_mem.2 (F.solve i.1)
    exact Bool.false_ne_true (i.2.symm.trans h)⟩
  have h8 : 4 * Γ.g.loops = 8 := by rw [F.loops]
  refine ⟨0, ?_⟩
  unfold termEvalDAt RegionReal.loopNorm
  rw [LF.minusValue_of_isEmpty, hardMap_of_none t F.hard, ite_eq_left rfl, h8]
  simp only [ofReal_one, one_mul]

/-- **[P5.V.1.S1.e8] The integrand of the hard loop** for `0 < l⁺ < X`, `X = k⁺ + q⁺`, `y = l⁺/X`: the isotropic part and
the linear part of [P5.V.1.S1.d5], [P5.V.1.S1.d6]. -/
theorem hardIntegrand_eq (F : ExactForm t k j hq hg a s qp qm C α β dens) (z : {i // i ≠ j} → LF.Momentum) {η : ℝ}
    (hη : 0 < η) {ε : ℂ} (hε : ε ≠ 0) {X : ℝ} (hX : X = a * (z ⟨k, F.ne⟩).1 + qp) (l0 : ℝ)
    (h0 : 0 < s * l0 + t.route.qCoeff hg * qp) (h1 : s * l0 + t.route.qCoeff hg * qp < X) :
    (fun v ρ => hardIntegrand t j (Pi.single j 1) z η ε l0 v ρ) =
      let y := (s * l0 + t.route.qCoeff hg * qp) / X
      let κ := ‖(a : ℝ) • (z ⟨k, F.ne⟩).2‖ ^ 2
      let g := fun u => dens ⟨a * (z ⟨k, F.ne⟩).1, u, (a : ℝ) • (z ⟨k, F.ne⟩).2⟩
      let C' := RegionReal.loopNorm ε * C ε * ((Real.pi ^ 2 / (y * (1 - y) * X ^ 2) : ℝ) : ℂ)
      linInt ((s * y : ℝ) • (a : ℝ) • (z ⟨k, F.ne⟩).2) ((s : ℝ) • (a : ℝ) • (z ⟨k, F.ne⟩).2)
        (isoPart g X κ qm η y C' (α ε) (β ε)) (linPart g X κ qm η y C' (α ε)) := by
  funext v ρ
  obtain ⟨m, hm⟩ := F.termEvalDAt_eq ρ η (withHard j z l0 v) ε
  have hwk : withHard j z l0 v k = z ⟨k, F.ne⟩ := by simp [withHard, F.ne]
  have hwj : withHard j z l0 v j = (l0, v) := by simp [withHard]
  have hss : (s : ℝ) * s = 1 := by rcases F.hs with h | h <;> rw [h] <;> norm_num
  unfold hardIntegrand
  rw [hm, F.cutJac_eq, hwk, hwj]
  set L := assembleD t (Pi.single j 1) (-ρ ^ 2) (withHard j z l0 v) m with hL
  have Lk : (L k).plus = (z ⟨k, F.ne⟩).1 ∧ (L k).perp = (z ⟨k, F.ne⟩).2 := by
    rw [hL]; unfold assembleD; rw [hwk]; exact ⟨rfl, rfl⟩
  have Lj : (L j).plus = l0 ∧ (L j).perp = v := by rw [hL]; unfold assembleD; rw [hwj]; exact ⟨rfl, rfl⟩
  obtain ⟨g1, q1⟩ := F.onShell ρ (withHard j z l0 v) m
  rw [← hL, hwj] at g1
  rw [← hL, hwk, hwj] at q1
  dsimp only at g1 q1 ⊢
  obtain ⟨g2, q2⟩ := F.lineMom L
  rw [Lj.1, Lj.2] at g2 q2
  rw [Lk.1, Lk.2] at q2
  set lp := s * l0 + t.route.qCoeff hg * qp with hlp
  set kT := (a : ℝ) • (z ⟨k, F.ne⟩).2 with hkT
  rw [← hX] at q1 q2 ⊢
  have hX0 : 0 < X := h0.trans h1
  have hXl : 0 < X - lp := sub_pos.2 h1
  -- scalars
  set W := ‖v‖ ^ 2 with hW
  set I := inner ℝ v kT with hI
  set κ := ‖kT‖ ^ 2 with hκ
  have n1 : ‖(s : ℝ) • v‖ ^ 2 = W := by rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, sq, hss, one_mul]
  have n2 : ‖kT - (s : ℝ) • v‖ ^ 2 = κ - 2 * (s * I) + W := by
    rw [norm_sub_sq_real, n1, real_inner_smul_right, real_inner_comm]
  have n3 : ‖v - (s * (lp / X) : ℝ) • kT‖ ^ 2 = W - 2 * (lp / X * (s * I)) + (lp / X) ^ 2 * κ := by
    rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    linear_combination (lp / X) ^ 2 * κ * hss
  have n4 : inner ℝ (v - (s * (lp / X) : ℝ) • kT) ((s : ℝ) • kT) = s * I - lp / X * κ := by
    rw [real_inner_smul_right, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
    linear_combination -(lp / X * κ) * hss
  rw [n1] at g1
  rw [n2] at q1
  set lm := (lineMomentum t.route t.kin.q hg L).minus with hlm
  set Qm := (lineMomentum t.route t.kin.q hq L).minus with hQm
  have hsum : a * (L k).minus + qm = lm + Qm := by
    rw [hlm, hQm, g2, q2]; ring
  set K : LC := ⟨X, a * (L k).minus + qm, kT⟩ with hK
  have hQ : lineMomentum t.route t.kin.q hq L = ⟨X - lp, Qm, kT - (s : ℝ) • v⟩ := by rw [hQm, q2]
  have hG : (lineMomentum t.route t.kin.q hg L).plus = lp := by rw [g2]
  have hKK : LC.dot K K = 2 * X * (lm + Qm) - κ := by
    simp only [LC.dot, hK, real_inner_self_eq_norm_sq, hsum]; ring
  have hdot : 2 * LC.dot K (lineMomentum t.route t.kin.q hq L) = LC.dot K K := by
    rw [hKK, hQ]
    simp only [LC.dot, hK, hsum, inner_sub_right, real_inner_self_eq_norm_sq, real_inner_smul_right]
    rw [real_inner_comm]
    have e1 : 2 * lp * lm = W + ρ ^ 2 := by rw [g1]; field_simp
    have e2 : 2 * (X - lp) * Qm = κ - 2 * (s * I) + W + ρ ^ 2 := by rw [q1]; field_simp
    linear_combination e2 - e1
  have hy : LC.dot K K = (‖v - (s * (lp / X) : ℝ) • kT‖ ^ 2 + ρ ^ 2) / (lp / X * (1 - lp / X)) := by
    rw [hKK, n3, g1, q1]
    have h3 : 1 - lp / X ≠ 0 := by rw [one_sub_div hX0.ne']; exact (div_pos hXl hX0).ne'
    have h4 : X - lp ≠ 0 := hXl.ne'
    rw [one_sub_div hX0.ne'] at h3 ⊢
    field_simp
    ring
  have hkm : a * (L k).minus = (LC.dot K K + κ) / (2 * X) - qm := by
    rw [hKK]; field_simp; linear_combination 2 * X * hsum
  have hlm' : lm = (‖v - (s * (lp / X) : ℝ) • kT‖ ^ 2 + ρ ^ 2 + (lp / X) ^ 2 * κ) / (2 * (lp / X * X)) +
      (s * I - lp / X * κ) * X⁻¹ := by
    rw [g1, n3]; field_simp; ring
  have hp := F.pre L ρ η ε K hε hη (by rw [hK, Lk.1, Lk.2, hX]) hdot
  rw [hp, Lk.1, Lk.2, hG, ← hlm, ← hkT, hkm, hy]
  unfold linInt isoPart linPart virtDens
  rw [n4, hlm']
  have hj : LF.cutFactor (X - lp) * LF.cutFactor lp = Real.pi ^ 2 / (lp / X * (1 - lp / X) * X ^ 2) := by
    unfold LF.cutFactor
    rw [ite_eq_left hXl, ite_eq_left h0, one_sub_div hX0.ne']
    field_simp
  rw [hj, div_mul_cancel₀ lp hX0.ne']
  push_cast
  ring

end ExactForm

end DISFact.NonVac
