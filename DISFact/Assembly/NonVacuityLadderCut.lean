import DISFact.Assembly.NonVacuityStruckValue

/-!
# [P5.V.1.L5] Two-cut kinematics with a general pre-integrand

`CutForm`: an exact two-loop term with a quark and a gluon in the final state. The uncut lines may carry `k + q` or `k - l`,
so the real cuts of the ladder and of the vertex graph have this form. The hard loop has the breakpoints `l⁺ = 0`, `X`, `k⁺`,
with `X = k⁺ + q⁺ < k⁺`; only `0 < l⁺ < X` contributes.
-/

namespace DISFact.NonVac

open Complex Filter Set Topology MeasureTheory _root_.DISFact.GE _root_.DISFact.DR

variable {nf : ℕ} {Γ : CutGraph nf}

/-- **[P5.V.1.L5.d1] An exact term with a quark cut `hq` and a gluon cut `hg`:** two loops, the gluon `l` on loop `j`, the target
leg `k` on loop `k`, and a pre-integrand `Pre ε η ρ k c l`, `c = k + q - l`. As [P5.V.1.S1.d11], with a general pre-integrand;
the uncut lines may also carry `k - l`. -/
structure CutForm (t : Term Γ) (k j : Fin Γ.g.loops) (hq hg : Fin Γ.g.nH) (a s : ℤ) (qp qm : ℝ) (Pre : ℂ → ℝ → ℝ → LC → LC → LC → ℂ) : Prop where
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
        t.route.qCoeff h = u * (1 - t.route.qCoeff hg)) ∨
      (t.route.loopCoeff h k = u * a ∧ t.route.loopCoeff h j = -(u * s) ∧ t.route.qCoeff h = -(u * t.route.qCoeff hg)))
  pre : ∀ (L : FullLoop Γ) (ρ η : ℝ) (ε : ℂ), ε ≠ 0 → 0 < η →
    preIntegrandD t ⟨Pi.single j 1, L, -ρ ^ 2, true⟩ η (4 - 2 * ε) =
      Pre ε η ρ ⟨a * (L k).plus, a * (L k).minus, (a : ℝ) • (L k).perp⟩ (lineMomentum t.route t.kin.q hq L)
        (lineMomentum t.route t.kin.q hg L)

namespace CutForm

variable {t : Term Γ} {k j : Fin Γ.g.loops} {hq hg : Fin Γ.g.nH} {a s : ℤ} {qp qm : ℝ} {Pre : ℂ → ℝ → ℝ → LC → LC → LC → ℂ}

/-- **[P5.V.1.L5.a1]** The two cut lines by index. -/
theorem index (F : CutForm t k j hq hg a s qp qm Pre) : ∃ iq ig : Fin (cutReps (Γ := Γ)).length,
    (cutReps (Γ := Γ)).get iq = hq ∧ (cutReps (Γ := Γ)).get ig = hg ∧ iq ≠ ig ∧ ∀ i, i = iq ∨ i = ig := by
  obtain ⟨iq, h1⟩ := List.mem_iff_get.1 ((F.reps hq).2 (.inl rfl))
  obtain ⟨ig, h2⟩ := List.mem_iff_get.1 ((F.reps hg).2 (.inr rfl))
  have hinj := List.nodup_iff_injective_get.1
    (show (cutReps (Γ := Γ)).Nodup from (List.nodup_finRange _).filter _)
  refine ⟨iq, ig, h1, h2, fun h => F.nqg (by rw [← h1, ← h2, h]), fun i => ?_⟩
  rcases (F.reps _).1 (List.get_mem _ i) with h | h
  · exact .inl (hinj (h.trans h1.symm))
  · exact .inr (hinj (h.trans h2.symm))

/-- **[P5.V.1.L5.a2]** The momenta of the two cut lines. -/
theorem lineMom (F : CutForm t k j hq hg a s qp qm Pre) (L : FullLoop Γ) :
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

/-- **[P5.V.1.L5.a3]** The regulated coefficients of the cut lines. -/
theorem lt (F : CutForm t k j hq hg a s qp qm Pre) :
    ltCoeff t (Pi.single j 1) hg = s ∧ ltCoeff t (Pi.single j 1) hq = -(s : ℂ) := by
  constructor <;> rw [ltCoeff_eq_sum _ _ _ (F.lsub _), Fintype.sum_eq_add k j F.ne
    (fun i hi => ((F.all i).elim hi.1 hi.2).elim)]
  · simp [F.ne, F.gj]
  · simp [F.ne, F.qj]

/-- **[P5.V.1.L5.a4]** The cut lines on shell, extra transverse momentum `ρ`. -/
theorem onShell (F : CutForm t k j hq hg a s qp qm Pre) (ρ : ℝ) (ℓ : LoopMomenta Γ) (m : FreeLoop t → ℝ) :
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

/-- **[P5.V.1.L5.a5]** The cut Jacobian: both factors. -/
theorem cutJac_eq (F : CutForm t k j hq hg a s qp qm Pre) (ℓ : LoopMomenta Γ) :
    cutJac t ℓ = LF.cutFactor (a * (ℓ k).1 + qp - (s * (ℓ j).1 + t.route.qCoeff hg * qp)) *
      LF.cutFactor (s * (ℓ j).1 + t.route.qCoeff hg * qp) := by
  obtain ⟨iq, ig, h1, h2, hne, hall⟩ := F.index
  have hc : hardCutOf t = none := by simp [hardCutOf, F.hard]
  unfold cutJac
  simp only [hc, reduceCtorEq, ite_false, cutTerm_of_hardPlus_none t F.hard]
  rw [F.det, inv_one, mul_one, Fintype.prod_eq_mul iq ig hne (fun i hi => ((hall i).elim hi.1 hi.2).elim), h1, h2,
    (F.lineMom _).1, (F.lineMom _).2]
  rfl

/-- **[P5.V.1.L5.a6]** The value [GE.E29] without free loops. -/
theorem termEvalDAt_eq (F : CutForm t k j hq hg a s qp qm Pre) (ρ η : ℝ) (ℓ : LoopMomenta Γ) (ε : ℂ) :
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

/-- **[P5.V.1.L5.b1] The integrand of the hard loop** for `0 < l⁺ < X`: both cut lines on shell. -/
theorem hardIntegrand_eq (F : CutForm t k j hq hg a s qp qm Pre) (z : {i // i ≠ j} → LF.Momentum) {η : ℝ}
    (hη : 0 < η) {ε : ℂ} (hε : ε ≠ 0) {X lp : ℝ} (hX : X = a * (z ⟨k, F.ne⟩).1 + qp) {l0 : ℝ}
    (hl : lp = s * l0 + t.route.qCoeff hg * qp) (h0 : 0 < lp) (h1 : lp < X) (v : EuclideanSpace ℝ (Fin 2)) (ρ : ℝ) :
    hardIntegrand t j (Pi.single j 1) z η ε l0 v ρ =
      RegionReal.loopNorm ε * ((Real.pi ^ 2 / ((X - lp) * lp) : ℝ) : ℂ) * Pre ε η ρ
        ⟨X - qp, (‖(s : ℝ) • v‖ ^ 2 + ρ ^ 2) / (2 * lp) +
          (‖(a : ℝ) • (z ⟨k, F.ne⟩).2 - (s : ℝ) • v‖ ^ 2 + ρ ^ 2) / (2 * (X - lp)) - qm, (a : ℝ) • (z ⟨k, F.ne⟩).2⟩
        ⟨X - lp, (‖(a : ℝ) • (z ⟨k, F.ne⟩).2 - (s : ℝ) • v‖ ^ 2 + ρ ^ 2) / (2 * (X - lp)),
          (a : ℝ) • (z ⟨k, F.ne⟩).2 - (s : ℝ) • v⟩
        ⟨lp, (‖(s : ℝ) • v‖ ^ 2 + ρ ^ 2) / (2 * lp), (s : ℝ) • v⟩ := by
  obtain ⟨m, hm⟩ := F.termEvalDAt_eq ρ η (withHard j z l0 v) ε
  have hwk : withHard j z l0 v k = z ⟨k, F.ne⟩ := by simp [withHard, F.ne]
  have hwj : withHard j z l0 v j = (l0, v) := by simp [withHard]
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
  rw [← hX, ← hl] at q1 q2 ⊢
  rw [← hl] at g1 g2
  have hg : lineMomentum t.route t.kin.q hg L = ⟨lp, (‖(s : ℝ) • v‖ ^ 2 + ρ ^ 2) / (2 * lp), (s : ℝ) • v⟩ := by
    rw [← g1, g2]
  have hq : lineMomentum t.route t.kin.q hq L =
      ⟨X - lp, (‖(a : ℝ) • (z ⟨k, F.ne⟩).2 - (s : ℝ) • v‖ ^ 2 + ρ ^ 2) / (2 * (X - lp)),
        (a : ℝ) • (z ⟨k, F.ne⟩).2 - (s : ℝ) • v⟩ := by
    rw [← q1, q2]
  have hsum : a * (L k).minus = (‖(s : ℝ) • v‖ ^ 2 + ρ ^ 2) / (2 * lp) +
      (‖(a : ℝ) • (z ⟨k, F.ne⟩).2 - (s : ℝ) • v‖ ^ 2 + ρ ^ 2) / (2 * (X - lp)) - qm := by
    rw [← g1, ← q1, g2, q2]; ring
  rw [F.pre L ρ η ε hε hη, hg, hq, hsum, Lk.1, Lk.2, show a * (z ⟨k, F.ne⟩).1 = X - qp by rw [hX]; ring]
  have hj : LF.cutFactor (X - lp) * LF.cutFactor lp = Real.pi ^ 2 / ((X - lp) * lp) := by
    have h2 : 0 < X - lp := sub_pos.2 h1
    unfold LF.cutFactor
    rw [ite_eq_left h2, ite_eq_left h0]
    field_simp
  rw [hj]

/-- **[P5.V.1.L5.b2]** Outside `0 < l⁺ < X` the hard loop vanishes. -/
theorem hardPlus_zero (F : CutForm t k j hq hg a s qp qm Pre) (z : {i // i ≠ j} → LF.Momentum) (η : ℝ) (ε : ℂ) {l0 : ℝ}
    (h : ¬ (0 < s * l0 + t.route.qCoeff hg * qp ∧ s * l0 + t.route.qCoeff hg * qp < a * (z ⟨k, F.ne⟩).1 + qp)) :
    hardPlusIntegrand radialDimReg t j (Pi.single j 1) z η ε l0 = 0 := by
  unfold hardPlusIntegrand
  refine Eq.trans (congrArg _ ?_) (radialDimReg_integral_zero _ 2)
  funext v ρ
  obtain ⟨m, hm⟩ := F.termEvalDAt_eq ρ η (withHard j z l0 v) ε
  unfold hardIntegrand
  have hwk : withHard j z l0 v k = z ⟨k, F.ne⟩ := by simp [withHard, F.ne]
  have hwj : withHard j z l0 v j = (l0, v) := by simp [withHard]
  rw [hm, F.cutJac_eq, hwk, hwj]
  dsimp only
  set lq := s * l0 + t.route.qCoeff hg * qp
  have : LF.cutFactor (a * (z ⟨k, F.ne⟩).1 + qp - lq) * LF.cutFactor lq = 0 := by
    unfold LF.cutFactor
    by_cases c : 0 < lq
    · rw [ite_eq_right (fun h' => h ⟨c, by linarith⟩), zero_mul]
    · rw [ite_eq_right c, mul_zero]
  rw [this]; simp

/-- **[P5.V.1.L5.b3]** The breakpoints [GE.E29b] of the hard loop: `l⁺ = 0`, `X`, and `k⁺ = X - q⁺` if an uncut line carries `k - l`. -/
theorem breakpoint_iff (F : CutForm t k j hq hg a s qp qm Pre) (z : {i // i ≠ j} → LF.Momentum) {X : ℝ}
    (hX : X = a * (z ⟨k, F.ne⟩).1 + qp) {hr : Fin Γ.g.nH} (r1 : t.route.loopCoeff hr k = a)
    (r2 : t.route.loopCoeff hr j = -s) (r3 : t.route.qCoeff hr = -t.route.qCoeff hg) (v : ℝ) :
    (∃ y, plusCoeff t j y ≠ 0 ∧ -(t.factorTerm.propMom y (WilsonOne.bpLoops j (withHard j z 0 0))).plus / plusCoeff t j y = v) ↔
      (s * v + t.route.qCoeff hg * qp = 0 ∨ s * v + t.route.qCoeff hg * qp = X ∨ s * v + t.route.qCoeff hg * qp = X - qp) := by
  have hP : ∀ h L, t.propMom h L = lineMomentum t.route t.kin.q h L := fun h L => by
    unfold Term.propMom
    rw [F.lsub]
    exact congrArg _ (funext fun i => by simp only [MomSub.id_apply])
  have hc : ∀ h, plusCoeff t j h = t.route.loopCoeff h j := fun h => by
    unfold plusCoeff
    dsimp only
    rw [hP, hP, lineMomentum_two _ _ _ F.ne F.all, lineMomentum_two _ _ _ F.ne F.all]
    simp [F.ne]
  have hv : ∀ h, (t.factorTerm.propMom h (WilsonOne.bpLoops j (withHard j z 0 0))).plus =
      t.route.loopCoeff h k * (z ⟨k, F.ne⟩).1 + t.route.qCoeff h * qp := fun h => by
    rw [F.exact, hP, lineMomentum_two _ _ _ F.ne F.all, F.q]
    simp [WilsonOne.bpLoops, withHard, F.ne]
  have hss : (s : ℝ) * s = 1 := by rcases F.hs with e | e <;> rw [e] <;> norm_num
  have hs0 : (s : ℝ) ≠ 0 := by rcases F.hs with e | e <;> rw [e] <;> norm_num
  have hsz : s ≠ 0 := by rcases F.hs with e | e <;> rw [e] <;> decide
  have hs1 : (-(s : ℝ)) ≠ 0 := neg_ne_zero.2 hs0
  constructor
  · rintro ⟨h, h1, h2⟩
    rw [hc] at h1 h2
    rw [hv] at h2
    have h1' : t.route.loopCoeff h j ≠ 0 := fun e => h1 (by rw [e]; simp)
    rw [div_eq_iff h1] at h2
    obtain ⟨u, hu, ⟨c1, c2, c3⟩ | ⟨c1, c2, c3⟩ | ⟨c1, c2, c3⟩⟩ := F.lines h h1' <;> rw [c1, c2, c3] at h2 <;> push_cast at h2
    · left
      rcases hu with e | e <;> rw [e] at h2 <;> push_cast at h2 <;> linarith
    · right; left
      rw [hX]
      rcases hu with e | e <;> rw [e] at h2 <;> push_cast at h2 <;> linarith
    · right; right
      rw [hX]
      rcases hu with e | e <;> rw [e] at h2 <;> push_cast at h2 <;> linarith
  · rintro (h | h | h)
    · refine ⟨hg, by rw [hc, F.gj]; exact hs0, ?_⟩
      rw [hc, hv, F.gk, F.gj, div_eq_iff hs0]
      push_cast; linarith
    · refine ⟨hq, by rw [hc, F.qj]; exact_mod_cast neg_ne_zero.2 hsz, ?_⟩
      rw [hc, hv, F.qk, F.qj, F.qq]
      push_cast
      rw [div_eq_iff hs1]
      linarith
    · refine ⟨hr, by rw [hc, r2]; exact_mod_cast neg_ne_zero.2 hsz, ?_⟩
      rw [hc, hv, r1, r2, r3]
      push_cast
      rw [div_eq_iff hs1]
      linarith

/-- **[P5.V.1.L5.b4]** Three breakpoints. -/
theorem breakpoints_eq_three (t : Term Γ) (u : Fin Γ.g.loops) (ℓ : LoopMomenta Γ) {b₁ b₂ b₃ : ℝ} (h12 : b₁ < b₂) (h23 : b₂ < b₃)
    (h : ∀ v : ℝ, (∃ y, plusCoeff t u y ≠ 0 ∧ -(t.factorTerm.propMom y (WilsonOne.bpLoops u ℓ)).plus / plusCoeff t u y = v) ↔
      v = b₁ ∨ v = b₂ ∨ v = b₃) : breakpoints t u ℓ = [b₁, b₂, b₃] := by
  have hs : ([b₁, b₂, b₃] : List ℝ).Pairwise (· ≤ ·) := by
    simp [h12.le, h23.le, (h12.trans h23).le]
  have hn : ([b₁, b₂, b₃] : List ℝ).Nodup := by
    simp [h12.ne, h23.ne, (h12.trans h23).ne]
  unfold breakpoints
  refine List.Perm.eq_of_pairwise' (List.pairwise_insertionSort _ _) hs ?_
  refine (List.perm_insertionSort _ _).trans ((List.perm_ext_iff_of_nodup (List.nodup_dedup _) hn).2 fun v => ?_)
  rw [List.mem_dedup, List.mem_map]
  refine Iff.trans ?_ ((h v).trans (by simp))
  refine exists_congr fun y => and_congr ?_ Iff.rfl
  rw [List.mem_filter, bne_iff_ne]
  exact and_iff_right (List.mem_finRange y)

/-- **[P5.V.1.L5.b5]** The endpoint integral of a function that is continuous and bounded inside the interval. -/
theorem endpoint_eq {φ G : ℝ → ℂ} {X C : ℝ} (h0 : 0 < X) (h1 : ∀ x ∈ Ioo (0 : ℝ) X, φ x = G x) (h2 : ContinuousOn G (Ioo 0 X))
    (h3 : ∀ x ∈ Ioo (0 : ℝ) X, ‖G x‖ ≤ C) : endpointRegAny φ X = ∫ x in (0 : ℝ)..X, G x := by
  rw [endpointRegAny_of_bounded h0 (h2.congr h1) fun x hx => by rw [h1 x hx]; exact h3 x hx,
    intervalIntegral.integral_of_le h0.le, intervalIntegral.integral_of_le h0.le, integral_Ioc_eq_integral_Ioo,
    integral_Ioc_eq_integral_Ioo]
  exact setIntegral_congr_fun measurableSet_Ioo h1

/-- **[P5.V.1.L5.b] The value of the hard loop** is the integral over `0 < l⁺ < X` of its `l⁺` integrand, if that is
continuous and bounded; `0` for `X ≤ 0`. -/
theorem hardValueOne_eq (F : CutForm t k j hq hg a s qp qm Pre) (z : {i // i ≠ j} → LF.Momentum) {η : ℝ} {ε : ℂ}
    (hqp : qp < 0) {hr : Fin Γ.g.nH} (r1 : t.route.loopCoeff hr k = a) (r2 : t.route.loopCoeff hr j = -s)
    (r3 : t.route.qCoeff hr = -t.route.qCoeff hg) {G : ℝ → ℂ} {C : ℝ}
    (hG : ∀ l0, s * l0 + t.route.qCoeff hg * qp ∈ Ioo (0 : ℝ) (a * (z ⟨k, F.ne⟩).1 + qp) →
      hardPlusIntegrand radialDimReg t j (Pi.single j 1) z η ε l0 = G (s * l0 + t.route.qCoeff hg * qp))
    (hc : ContinuousOn G (Ioo 0 (a * (z ⟨k, F.ne⟩).1 + qp)))
    (hb : ∀ lp ∈ Ioo (0 : ℝ) (a * (z ⟨k, F.ne⟩).1 + qp), ‖G lp‖ ≤ C) :
    hardValueOne radialDimReg t j (Pi.single j 1) z η ε =
      if 0 < a * (z ⟨k, F.ne⟩).1 + qp then ∫ lp in (0 : ℝ)..(a * (z ⟨k, F.ne⟩).1 + qp), G lp else 0 := by
  have hpin : pinPlus t j = none := pinPlus_dis _ F.pdf _
  have hzero := fun l0 => F.hardPlus_zero z η ε (l0 := l0)
  have hbp := F.breakpoint_iff z rfl r1 r2 r3
  rw [hardValueOne_of_none _ _ _ _ _ _ _ hpin F.hard]
  unfold hardValue endpointDR
  set X := a * (z ⟨k, F.ne⟩).1 + qp with hX
  set d := t.route.qCoeff hg * qp with hd
  split_ifs with h0
  swap
  · have hz : ∀ lp, hardPlusIntegrand radialDimReg t j (Pi.single j 1) z η ε lp = 0 := fun lp =>
      hzero lp fun h => h0 (h.1.trans h.2)
    simp only [hz, endpointRegAny_zero_fun]
    exact List.sum_eq_zero fun x hx => by
      obtain ⟨_, -, rfl⟩ := List.mem_map.1 hx
      rfl
  rcases F.hs with e | e
  · have e' : (s : ℝ) = 1 := by rw [e]; norm_num
    rw [breakpoints_eq_three t j _ (b₁ := -d) (b₂ := -d + X) (b₃ := -d + X - qp) (by linarith) (by linarith) fun v =>
      (hbp v).trans (by
        rw [e']
        constructor
        · rintro (h | h | h)
          · left; linarith
          · right; left; linarith
          · right; right; linarith
        · rintro (h | h | h)
          · left; linarith
          · right; left; linarith
          · right; right; linarith)]
    simp only [List.tail_cons, List.zip_cons_cons, List.zip_nil_right, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero]
    have p2 : endpointRegAny (fun x => hardPlusIntegrand radialDimReg t j (Pi.single j 1) z η ε (-d + X + x))
        (-d + X - qp - (-d + X)) = 0 := by
      rw [endpoint_eq (G := fun _ => 0) (C := 0) (by linarith) (fun x hx => hzero _ fun h => ?_) continuousOn_const (by simp)]
      · simp
      · have h2 := h.2
        rw [e'] at h2
        linarith [hx.1]
    refine (congrArg₂ (· + ·) ?_ p2).trans (add_zero _)
    rw [show -d + X - -d = X by ring]
    refine endpoint_eq h0 (fun x hx => ?_) hc hb
    have h5 : (s : ℝ) * (-d + x) + d = x := by rw [e']; ring
    rw [hG _ (by rw [h5]; exact hx), h5]
  · have e' : (s : ℝ) = -1 := by rw [e]; norm_num
    rw [breakpoints_eq_three t j _ (b₁ := d - X + qp) (b₂ := d - X) (b₃ := d) (by linarith) (by linarith) fun v =>
      (hbp v).trans (by
        rw [e']
        constructor
        · rintro (h | h | h)
          · right; right; linarith
          · right; left; linarith
          · left; linarith
        · rintro (h | h | h)
          · right; right; linarith
          · right; left; linarith
          · left; linarith)]
    simp only [List.tail_cons, List.zip_cons_cons, List.zip_nil_right, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero]
    have p2 : endpointRegAny (fun x => hardPlusIntegrand radialDimReg t j (Pi.single j 1) z η ε (d - X + qp + x))
        (d - X - (d - X + qp)) = 0 := by
      rw [endpoint_eq (G := fun _ => 0) (C := 0) (by linarith) (fun x hx => hzero _ fun h => ?_) continuousOn_const (by simp)]
      · simp
      · have h2 := h.2
        rw [e'] at h2
        linarith [hx.2]
    refine (congrArg₂ (· + ·) p2 ?_).trans (zero_add _)
    rw [show d - (d - X) = X by ring]
    have hr' : ∀ x ∈ Ioo (0 : ℝ) X, X - x ∈ Ioo (0 : ℝ) X := fun x hx => ⟨sub_pos.2 hx.2, by linarith [hx.1]⟩
    refine (endpoint_eq (G := fun x => G (X - x)) h0 (fun x hx => ?_) (hc.comp (by fun_prop) hr') fun x hx => hb _ (hr' x hx)).trans ?_
    · have h5 : (s : ℝ) * (d - X + x) + d = X - x := by rw [e']; ring
      rw [hG _ (by rw [h5]; exact hr' x hx), h5]
    · rw [intervalIntegral.integral_comp_sub_left G X, sub_self, sub_zero]

end CutForm

end DISFact.NonVac
