import DISFact.Assembly.NonVacuityVertexMirrorReal
import DISFact.Assembly.NonVacuityVertexVirtGraph

/-!
# [P5.V.1.X8.7] The profile of an exact virtual vertex cut and of its mirror

The `l⁻` integral of a virtual cut depends on the sign of the loop variable only through the arc term, which does not depend on the
transverse momentum. That term drops out of the regulated integral, so a virtual cut has a profile. The same holds for the conjugate
pre-integrand, with the conjugate profile.
-/

namespace DISFact.NonVac

open Complex Filter Set Topology MeasureTheory _root_.DISFact.GE _root_.DISFact.CtGraphs _root_.DISFact.RegionReal
  _root_.DISFact.HardKernelReal _root_.DISFact.PartonicEval _root_.DISFact.OrderOne _root_.DISFact.DR _root_.DISFact.LF
open scoped ComplexConjugate

/-! ### The `l⁻` integral -/

/-- **[P5.V.1.X8.7a]** `-2πi` times the residues in the lower half-plane. -/
noncomputable def lowSum (x r E : Fin 3 → ℝ) (η : ℝ) (A₀ A₁ A₂ : ℂ) : ℂ :=
  (∏ j, (2 * (x j : ℂ)))⁻¹ * (2 * Real.pi * I *
    -∑ j ∈ Finset.univ.filter (fun j => 0 < x j), threeRes (fun j => lfPole (x j) (r j) (E j) η) A₀ A₁ A₂ j)

/-- **[P5.V.1.X8.7a]** The arc term. -/
noncomputable def arcTerm (x : Fin 3 → ℝ) (A₂ : ℂ) : ℂ := (∏ j, (2 * (x j : ℂ)))⁻¹ * (2 * Real.pi * I * A₂)

/-- **[P5.V.1.X8.7a]** The residues at the poles with `x < 0` and `x > 0` sum to the leading coefficient. -/
theorem sum_neg_threeRes {x r E : Fin 3 → ℝ} {η : ℝ} (hη : 0 < η) (hx : ∀ j, x j ≠ 0) (hinj : Function.Injective x) (A₀ A₁ A₂ : ℂ) :
    ∑ j ∈ Finset.univ.filter (fun j => x j < 0), threeRes (fun j => lfPole (x j) (r j) (E j) η) A₀ A₁ A₂ j =
      A₂ - ∑ j ∈ Finset.univ.filter (fun j => 0 < x j), threeRes (fun j => lfPole (x j) (r j) (E j) η) A₀ A₁ A₂ j := by
  have h1 := sum_threeRes (lfPole_injective r E hη hx hinj) A₀ A₁ A₂
  rw [← Fin.sum_univ_three (threeRes (fun j => lfPole (x j) (r j) (E j) η) A₀ A₁ A₂)] at h1
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j => x j < 0)] at h1
  have h2 : Finset.univ.filter (fun j => ¬ x j < 0) = Finset.univ.filter (fun j => 0 < x j) :=
    Finset.filter_congr fun j _ => ⟨fun h => lt_of_le_of_ne (not_lt.1 h) (hx j).symm, fun h => not_lt.2 h.le⟩
  rw [h2] at h1
  exact eq_sub_of_add_eq h1

/-- **[P5.V.1.X8.7b]** The `l⁻` integral [P5.V.1.X5.c1] is [P5.V.1.X8.7a] up to the arc term. -/
theorem minusValue_low {ι : Type*} [Fintype ι] [Unique ι] {s : ℤ} (hs : s = 1 ∨ s = -1) (c : ℝ) (x r E : Fin 3 → ℝ)
    {η : ℝ} (hη : 0 < η) (hx : ∀ j, x j ≠ 0) (hinj : Function.Injective x) (A₀ A₁ A₂ : ℂ) :
    minusValue (fun _ => true) (fun m : ι → ℝ =>
      (A₀ + A₁ * ((s * m default + c : ℝ) : ℂ) + A₂ * ((s * m default + c : ℝ) : ℂ) ^ 2) /
        ∏ j, (2 * (x j : ℂ) * (((s * m default + c : ℝ) : ℂ) + r j) - E j + η * I)) =
      lowSum x r E η A₀ A₁ A₂ + if s = 1 then arcTerm x A₂ else 0 := by
  rw [minusValue_three hs c x r E hη hx hinj, sum_neg_threeRes hη hx hinj]
  unfold lowSum arcTerm
  split_ifs <;> ring

/-- **[P5.V.1.X8.7b]** The poles of the conjugate denominators. -/
theorem lfPole_neg (x r E η : ℝ) : lfPole (-x) r (-E) η = conj (lfPole x r E η) := by
  unfold lfPole
  simp only [map_add, map_neg, map_div₀, map_sub, map_mul, conj_ofReal, conj_I, map_ofNat]
  push_cast
  rw [show (-(E : ℂ) - η * I) = -(E - η * -I) by ring, show (2 * -(x : ℂ)) = -(2 * x) by ring, neg_div_neg_eq]

/-- **[P5.V.1.X8.7c] The `l⁻` integral of the conjugate integrand** is the conjugate of [P5.V.1.X8.7a], up to an arc term. -/
theorem minusValue_low_conj {ι : Type*} [Fintype ι] [Unique ι] {s : ℤ} (hs : s = 1 ∨ s = -1) (c : ℝ) (x r E : Fin 3 → ℝ)
    {η : ℝ} (hη : 0 < η) (hx : ∀ j, x j ≠ 0) (hinj : Function.Injective x) (A₀ A₁ A₂ : ℂ) :
    minusValue (fun _ => true) (fun m : ι → ℝ =>
      conj ((A₀ + A₁ * ((s * m default + c : ℝ) : ℂ) + A₂ * ((s * m default + c : ℝ) : ℂ) ^ 2) /
        ∏ j, (2 * (x j : ℂ) * (((s * m default + c : ℝ) : ℂ) + r j) - E j + η * I))) =
      conj (lowSum x r E η A₀ A₁ A₂) + if s = 1 then 0 else conj (arcTerm x A₂) := by
  have hx' : ∀ j, (fun j => -x j) j ≠ 0 := fun j => neg_ne_zero.2 (hx j)
  have hi' : Function.Injective fun j => -x j := fun i j h => hinj (neg_injective h)
  have h := minusValue_three (ι := ι) hs c (fun j => -x j) r (fun j => -E j) hη hx' hi' (-conj A₀) (-conj A₁) (-conj A₂)
  have e : (fun m : ι → ℝ => conj ((A₀ + A₁ * ((s * m default + c : ℝ) : ℂ) + A₂ * ((s * m default + c : ℝ) : ℂ) ^ 2) /
        ∏ j, (2 * (x j : ℂ) * (((s * m default + c : ℝ) : ℂ) + r j) - E j + η * I))) = fun m : ι → ℝ =>
      (-conj A₀ + -conj A₁ * ((s * m default + c : ℝ) : ℂ) + -conj A₂ * ((s * m default + c : ℝ) : ℂ) ^ 2) /
        ∏ j, (2 * ((-x j : ℝ) : ℂ) * (((s * m default + c : ℝ) : ℂ) + r j) - ((-E j : ℝ) : ℂ) + η * I) := by
    funext m
    generalize (s * m default + c : ℝ) = M
    rw [map_div₀, ← neg_div_neg_eq, Fin.prod_univ_three, Fin.prod_univ_three]
    simp only [map_add, map_mul, map_sub, map_pow, conj_ofReal, conj_I, map_ofNat]
    refine congrArg₂ (· / ·) (by ring) ?_
    push_cast
    ring
  have hr : ∀ j, threeRes (fun j => lfPole (-x j) (r j) (-E j) η) (-conj A₀) (-conj A₁) (-conj A₂) j =
      -conj (threeRes (fun j => lfPole (x j) (r j) (E j) η) A₀ A₁ A₂ j) := fun j => by
    unfold threeRes
    simp only [lfPole_neg, map_div₀, map_add, map_mul, map_pow, map_prod, map_sub]
    ring
  have hp : ∏ j, (2 * ((-x j : ℝ) : ℂ)) = -∏ j, (2 * (x j : ℂ)) := by
    rw [Fin.prod_univ_three, Fin.prod_univ_three]; push_cast; ring
  have hpc : conj (∏ j, (2 * (x j : ℂ))) = ∏ j, (2 * (x j : ℂ)) := by
    simp only [map_prod, map_mul, conj_ofReal, map_ofNat]
  rw [e, h, hp]
  simp only [hr, neg_lt_zero, Left.neg_pos_iff, Finset.sum_neg_distrib, ← map_sum]
  rw [sum_neg_threeRes hη hx hinj]
  unfold lowSum arcTerm
  simp only [map_mul, map_inv₀, map_neg, map_sub, hpc, conj_ofReal, conj_I, map_ofNat, inv_neg]
  split_ifs <;> ring

/-! ### The form of a virtual cut with a general pre-integrand -/

variable {nf : ℕ} {Γ : CutGraph nf}

/-- **[P5.V.1.X8.7d]** As [P5.V.1.X5.d15], with a general pre-integrand and with the coefficients of all lines that contain the loop
`j`: they carry `l`, `K - l` or `k - l`. -/
structure VirtGen (t : Term Γ) (k j : Fin Γ.g.loops) (hc hg : Fin Γ.g.nH) (a s : ℤ) (K : Kin nf)
    (Pre : ℂ → ℝ → ℝ → LC → LC → LC → ℂ) : Prop where
  one : OneCut t hc k j
  loops : Γ.g.loops = 2
  ha : a = 1 ∨ a = -1
  hs : s = 1 ∨ s = -1
  ck : t.route.loopCoeff hc k = a
  cq : t.route.qCoeff hc = 1
  gk : t.route.loopCoeff hg k = 0
  gj : t.route.loopCoeff hg j = s
  hard : t.hardPlus = none
  exact : t.factorTerm = t
  pdf : t.kin.pdf = none
  pct : t.pdfCt = none
  ons : onShellInsertion t = false
  shape : hardShape t.route = .one j (Pi.single j 1)
  kin : t.kin = K
  lsub : ∀ h, t.lsub h = MomSub.id Γ
  lines : ∀ h, t.route.loopCoeff h j ≠ 0 → ∃ u : ℤ, (u = 1 ∨ u = -1) ∧
    ((t.route.loopCoeff h k = 0 ∧ t.route.loopCoeff h j = u * s ∧ t.route.qCoeff h = u * t.route.qCoeff hg) ∨
      (t.route.loopCoeff h k = u * a ∧ t.route.loopCoeff h j = -(u * s) ∧
        t.route.qCoeff h = u * (1 - t.route.qCoeff hg)) ∨
      (t.route.loopCoeff h k = u * a ∧ t.route.loopCoeff h j = -(u * s) ∧ t.route.qCoeff h = -(u * t.route.qCoeff hg)))
  l2 : ∃ h, t.route.loopCoeff h k = a ∧ t.route.loopCoeff h j = -s ∧ t.route.qCoeff h = 1 - t.route.qCoeff hg
  l3 : ∃ h, t.route.loopCoeff h k = a ∧ t.route.loopCoeff h j = -s ∧ t.route.qCoeff h = -t.route.qCoeff hg
  pre : ∀ (L : FullLoop Γ) (ρ η : ℝ) (ε : ℂ), ε ≠ 0 →
    preIntegrandD t ⟨Pi.single j 1, L, -ρ ^ 2, true⟩ η (4 - 2 * ε) =
      Pre ε η ρ ⟨a * (L k).plus, a * (L k).minus, (a : ℝ) • (L k).perp⟩ (lineMomentum t.route K.q hc L)
        (lineMomentum t.route K.q hg L)

/-- **[P5.V.1.X8.7g]** The cut quark at the target leg `p`. -/
noncomputable def virtK (K : Kin nf) (p : LF.Momentum) : LC :=
  ⟨p.1 + K.q.plus, LF.onShellMinus (p.1 + K.q.plus) p.2, p.2⟩

/-- **[P5.V.1.X8.7g]** The target leg, off shell. -/
noncomputable def virtLeg (K : Kin nf) (p : LF.Momentum) : LC := ⟨p.1, (virtK K p).minus - K.q.minus, p.2⟩

namespace VirtGen

variable {t : Term Γ} {k j : Fin Γ.g.loops} {hc hg : Fin Γ.g.nH} {a s : ℤ} {K : Kin nf} {Pre : ℂ → ℝ → ℝ → LC → LC → LC → ℂ}

/-- **[P5.V.1.X8.7e]** The cut Jacobian. -/
theorem cutJac_eq (F : VirtGen t k j hc hg a s K Pre) (ℓ : LoopMomenta Γ) :
    cutJac t ℓ = LF.cutFactor (a * (ℓ k).1 + K.q.plus) := by
  have hH : hardCutOf t = none := by simp [hardCutOf, F.hard]
  let i : Fin (cutReps (Γ := Γ)).length := ⟨0, by rw [F.one.length]; exact one_pos⟩
  have : Subsingleton (Fin (cutReps (Γ := Γ)).length) := by rw [F.one.length]; infer_instance
  rw [cutJac, F.one.det, mul_one, Fintype.prod_subsingleton _ i]
  simp only [cutTerm_of_hardPlus_none t F.hard, hH, F.one.get, F.one.line, reduceCtorEq, ite_false, F.ck, F.cq, F.kin,
    fullOf]
  simp

/-- **[P5.V.1.X8.7e]** The momenta after the cut step: the cut line is on shell, the loop `j` is free. -/
theorem assemble (F : VirtGen t k j hc hg a s K Pre) (ℓ : LoopMomenta Γ) (lsq : ℝ) (m : FreeLoop t → ℝ) :
    assembleD t (Pi.single j 1) lsq ℓ m k = ⟨(ℓ k).1, a * (LF.onShellMinus (a * (ℓ k).1 + K.q.plus) ((a : ℝ) • (ℓ k).2) -
        K.q.minus), (ℓ k).2⟩ ∧
      assembleD t (Pi.single j 1) lsq ℓ m j = ⟨(ℓ j).1, m ⟨j, F.one.free⟩, (ℓ j).2⟩ := by
  have hlt : ltCoeff t (Pi.single j 1) hc = 0 := by
    rw [ltCoeff_eq_sum t _ hc (F.lsub hc), Finset.sum_eq_single j (fun i _ hi => by simp [hi]) (by simp), F.one.cu]
    simp
  have hct : ∀ L i, cutTarget t (Pi.single j 1) lsq L ((cutReps (Γ := Γ)).get i) =
      cutTarget t 0 0 L ((cutReps (Γ := Γ)).get i) := fun L i => by
    rw [F.one.get i]
    unfold cutTarget
    simp [hlt]
  have hA : assembleD t (Pi.single j 1) lsq ℓ m = assembleD t 0 0 ℓ m := by
    have hs : cutSolve t (Pi.single j 1) lsq ℓ m = cutSolve t 0 0 ℓ m := by
      unfold cutSolve
      simp only [cutTerm_of_hardPlus_none t F.hard, hct]
    funext i
    simp only [assembleD, hs]
  obtain ⟨h1, h2⟩ := assembleD_two_loops F.loops t F.one.ne.symm F.one.reps F.one.solve F.cq (s := a) (r := 0)
    (by rw [F.ck]) (by rw [F.one.cu, Int.cast_zero]) (by have := F.one.sq; rwa [F.ck] at this) F.one.free ℓ m
  rw [hA]
  refine ⟨h1.trans ?_, h2⟩
  rw [F.kin, Kin.q_perp]
  simp

/-- **[P5.V.1.X8.7e]** The momentum of the gluon line. -/
theorem gluon (F : VirtGen t k j hc hg a s K Pre) (L : FullLoop Γ) : lineMomentum t.route K.q hg L =
    ⟨s * (L j).plus + t.route.qCoeff hg * K.q.plus, s * (L j).minus + t.route.qCoeff hg * K.q.minus, (s : ℝ) • (L j).perp⟩ := by
  rw [lineMomentum_two _ _ _ F.one.ne F.one.all, F.gk, F.gj, Kin.q_perp]
  simp

/-- **[P5.V.1.X8.7e]** The free minus component is that of the loop `j`. -/
@[reducible] def unique (F : VirtGen t k j hc hg a s K Pre) : Unique (FreeLoop t) :=
  ⟨⟨⟨j, F.one.free⟩⟩, fun i => Subtype.ext ((F.one.all i.1).resolve_left fun e => by
    have := i.2; rw [F.one.cutLoop_eq, e] at this; simp at this)⟩

/-- **[P5.V.1.X8.7e]** The integrand of the hard loop as an `l⁻` value, as [P5.V.1.X5.e1]. -/
theorem hardIntegrand_eq (F : VirtGen t k j hc hg a s K Pre) (z : {i // i ≠ j} → LF.Momentum) (η : ℝ) {ε : ℂ}
    (hε : ε ≠ 0) (l₀ : ℝ) (v : EuclideanSpace ℝ (Fin 2)) (ρ : ℝ) :
    hardIntegrand t j (Pi.single j 1) z η ε l₀ v ρ =
      loopNorm ε * LF.cutFactor (((a : ℝ) • z ⟨k, F.one.ne⟩).1 + K.q.plus) *
        LF.minusValue (fun _ => true) (fun m : FreeLoop t → ℝ =>
          Pre ε η ρ (virtLeg K ((a : ℝ) • z ⟨k, F.one.ne⟩)) (virtK K ((a : ℝ) • z ⟨k, F.one.ne⟩))
            ⟨s * l₀ + t.route.qCoeff hg * K.q.plus, s * m (@default _ F.unique.toInhabited) + t.route.qCoeff hg * K.q.minus, (s : ℝ) • v⟩) := by
  have e1 : ((a : ℝ) • z ⟨k, F.one.ne⟩).1 = a * (z ⟨k, F.one.ne⟩).1 := rfl
  have e2 : ((a : ℝ) • z ⟨k, F.one.ne⟩).2 = (a : ℝ) • (z ⟨k, F.one.ne⟩).2 := rfl
  have hd : (@default _ F.unique.toInhabited : FreeLoop t) = ⟨j, F.one.free⟩ := rfl
  have hwk : withHard j z l₀ v k = z ⟨k, F.one.ne⟩ := by simp [withHard, F.one.ne]
  have hwj : withHard j z l₀ v j = (l₀, v) := by simp [withHard]
  have haa : (a : ℝ) * a = 1 := by rcases F.ha with h | h <;> rw [h] <;> norm_num
  have h8 : 4 * Γ.g.loops = 8 := by rw [F.loops]
  have hv : virtFree t = fun _ => true := funext fun i => by
    have hi : i.1 = j := (F.one.all i.1).resolve_left fun e => by
      have := i.2; rw [F.one.cutLoop_eq, e] at this; simp at this
    simp only [virtFree, hi, F.one.tgt, F.one.eik]; rfl
  unfold hardIntegrand termEvalDAt
  simp only [hardMap_of_none t F.hard, ite_true]
  rw [F.cutJac_eq, hwk, h8, hv, e1, hd]
  refine congrArg₂ (· * ·) rfl (congrArg _ (funext fun m => ?_))
  obtain ⟨A1, A2⟩ := F.assemble (withHard j z l₀ v) (-ρ ^ 2) m
  rw [hwk] at A1
  rw [hwj] at A2
  set L := assembleD t (Pi.single j 1) (-ρ ^ 2) (withHard j z l₀ v) m with hL
  have g1 : lineMomentum t.route K.q hg L = ⟨s * l₀ + t.route.qCoeff hg * K.q.plus,
      s * m ⟨j, F.one.free⟩ + t.route.qCoeff hg * K.q.minus, (s : ℝ) • v⟩ := by
    rw [F.gluon, A2]
  have hk0 : (⟨a * (L k).plus, a * (L k).minus, (a : ℝ) • (L k).perp⟩ : LC) = virtLeg K ((a : ℝ) • z ⟨k, F.one.ne⟩) := by
    rw [A1]
    simp only [virtLeg, virtK, e1, e2, LC.mk.injEq, true_and, and_true]
    rw [← mul_assoc, haa, one_mul]
  have g2 : lineMomentum t.route K.q hc L = virtK K ((a : ℝ) • z ⟨k, F.one.ne⟩) := by
    rw [F.one.line, F.ck, F.cq, A1, Kin.q_perp]
    simp only [virtK, e1, e2, LC.mk.injEq]
    refine ⟨by push_cast; ring, ?_, by simp⟩
    rw [← mul_assoc, haa]
    push_cast; ring
  have hpre := F.pre L ρ η ε hε
  rw [ofReal_one, one_mul, hpre, g1, g2, hk0]

/-- **[P5.V.1.X8.7f]** The breakpoints: `l⁺ = 0`, `K⁺`, `k⁺`. -/
theorem brk (F : VirtGen t k j hc hg a s K Pre) (z : {i // i ≠ j} → LF.Momentum) (v : ℝ) :
    (∃ y, plusCoeff t j y ≠ 0 ∧ -(t.factorTerm.propMom y (WilsonOne.bpLoops j (withHard j z 0 0))).plus / plusCoeff t j y = v) ↔
      s * v + t.route.qCoeff hg * K.q.plus ∈ ({0, ((a : ℝ) • z ⟨k, F.one.ne⟩).1 + K.q.plus, ((a : ℝ) • z ⟨k, F.one.ne⟩).1} : Finset ℝ) := by
  have ne := F.one.ne
  have hP : ∀ h L, t.propMom h L = lineMomentum t.route t.kin.q h L := fun h L => by
    unfold Term.propMom
    rw [F.lsub]
    exact congrArg _ (funext fun i => by simp only [MomSub.id_apply])
  have hpc : ∀ h, plusCoeff t j h = t.route.loopCoeff h j := fun h => by
    unfold plusCoeff
    dsimp only
    rw [hP, hP, lineMomentum_two _ _ _ ne F.one.all, lineMomentum_two _ _ _ ne F.one.all]
    simp [ne]
  have hv : ∀ h, (t.factorTerm.propMom h (WilsonOne.bpLoops j (withHard j z 0 0))).plus =
      t.route.loopCoeff h k * (z ⟨k, ne⟩).1 + t.route.qCoeff h * K.q.plus := fun h => by
    rw [F.exact, hP, lineMomentum_two _ _ _ ne F.one.all, F.kin]
    simp [WilsonOne.bpLoops, withHard, ne]
  have hs0 : (s : ℝ) ≠ 0 := by rcases F.hs with e | e <;> rw [e] <;> norm_num
  have hsz : s ≠ 0 := by rcases F.hs with e | e <;> rw [e] <;> decide
  have hs1 : (-(s : ℝ)) ≠ 0 := neg_ne_zero.2 hs0
  have e1 : ((a : ℝ) • z ⟨k, F.one.ne⟩).1 = a * (z ⟨k, ne⟩).1 := rfl
  simp only [Finset.mem_insert, Finset.mem_singleton]
  rw [e1]
  constructor
  · rintro ⟨h, h1, h2⟩
    rw [hpc] at h1 h2
    rw [hv] at h2
    have h1' : t.route.loopCoeff h j ≠ 0 := fun e => h1 (by rw [e]; simp)
    rw [div_eq_iff h1] at h2
    obtain ⟨u, hu, ⟨c1, c2, c3⟩ | ⟨c1, c2, c3⟩ | ⟨c1, c2, c3⟩⟩ := F.lines h h1' <;> rw [c1, c2, c3] at h2 <;> push_cast at h2
    · left
      rcases hu with e | e <;> rw [e] at h2 <;> push_cast at h2 <;> linarith
    · right; left
      rcases hu with e | e <;> rw [e] at h2 <;> push_cast at h2 <;> linarith
    · right; right
      rcases hu with e | e <;> rw [e] at h2 <;> push_cast at h2 <;> linarith
  · obtain ⟨h2, a1, a2, a3⟩ := F.l2
    obtain ⟨h3, b1, b2, b3⟩ := F.l3
    rintro (h | h | h)
    · refine ⟨hg, by rw [hpc, F.gj]; exact hs0, ?_⟩
      rw [hpc, hv, F.gk, F.gj, div_eq_iff hs0]
      push_cast; linarith
    · refine ⟨h2, by rw [hpc, a2]; exact_mod_cast neg_ne_zero.2 hsz, ?_⟩
      rw [hpc, hv, a1, a2, a3]
      push_cast
      rw [div_eq_iff hs1]
      linarith
    · refine ⟨h3, by rw [hpc, b2]; exact_mod_cast neg_ne_zero.2 hsz, ?_⟩
      rw [hpc, hv, b1, b2, b3]
      push_cast
      rw [div_eq_iff hs1]
      linarith

end VirtGen

/-! ### The profile -/

/-- **[P5.V.1.X8.7g]** The pre-integrand [P5.V.1.X5.b]. -/
noncomputable def virtPre (K : Kin nf) (C : ℂ) (dens : LC → ℂ) (ε : ℂ) (η ρ : ℝ) (k₀ k' l : LC) : ℂ :=
  I * C / virtDen (LC.dot l l - ρ ^ 2) (LC.dot (lcSub k₀ l) (lcSub k₀ l) - ρ ^ 2)
    (LC.dot (lcSub k' l) (lcSub k' l) - ρ ^ 2) η * virtNumL K ε ρ k₀ k' l * dens k₀

/-- **[P5.V.1.X8.7g]** The transverse integrand of a virtual cut, without arc term. -/
noncomputable def virtInt (K : Kin nf) (C : ℂ) (dens : LC → ℂ) (ε : ℂ) (η : ℝ) (p : LF.Momentum) (y : ℝ)
    (v : EuclideanSpace ℝ (Fin 2)) (ρ : ℝ) : ℂ :=
  loopNorm ε * LF.cutFactor (p.1 + K.q.plus) * lowSum (virtX p.1 (p.1 + K.q.plus) y)
    (virtR (virtLeg K p).minus (virtK K p).minus) (virtE p.2 v ρ) η
    (I * C * dens (virtLeg K p) * virtNumL K ε ρ (virtLeg K p) (virtK K p) ⟨y, 0, v⟩)
    (I * C * dens (virtLeg K p) * virtA1 K ε ρ (virtLeg K p) (virtK K p) y v)
    (I * C * dens (virtLeg K p) * virtA2 K ε (virtK K p))

/-- **[P5.V.1.X8.7g]** The profile of a virtual cut. -/
noncomputable def virtProf (K : Kin nf) (C : ℂ) (dens : LC → ℂ) (ε : ℂ) (η : ℝ) (p : LF.Momentum) (y : ℝ) : ℂ :=
  splitDR 2 (virtInt K C dens ε η p y) (FR.transverseDim ε)

/-- **[P5.V.1.X8.7h]** The pre-integrand as a function of `l⁻`. -/
theorem virtPre_eq (K : Kin nf) (C : ℂ) (dens : LC → ℂ) (ε : ℂ) (η ρ : ℝ) (p : LF.Momentum) (y M : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    virtPre K C dens ε η ρ (virtLeg K p) (virtK K p) ⟨y, M, v⟩ =
      (I * C * dens (virtLeg K p) * virtNumL K ε ρ (virtLeg K p) (virtK K p) ⟨y, 0, v⟩ +
        I * C * dens (virtLeg K p) * virtA1 K ε ρ (virtLeg K p) (virtK K p) y v * (M : ℂ) +
        I * C * dens (virtLeg K p) * virtA2 K ε (virtK K p) * (M : ℂ) ^ 2) /
      ∏ i, (2 * (virtX p.1 (p.1 + K.q.plus) y i : ℂ) * ((M : ℂ) + virtR (virtLeg K p).minus (virtK K p).minus i) - virtE p.2 v ρ i + η * I) := by
  have h := virtDen_eq p.1 (virtLeg K p).minus (p.1 + K.q.plus) (virtK K p).minus y M ρ η p.2 v
  unfold virtPre
  rw [virtNumL_quadratic]
  refine Eq.trans (congrArg (fun D : ℂ => I * C / D * _ * _) h) ?_
  simp only [div_eq_mul_inv]
  ring

/-- **[P5.V.1.X8.7i]** The three slopes are nonzero and distinct off the breakpoints. -/
theorem virtX_good {K : Kin nf} (hq : K.q.plus < 0) {p : LF.Momentum} (hp : 0 < p.1 + K.q.plus) {y : ℝ}
    (hy : y ∉ ({0, p.1 + K.q.plus, p.1} : Finset ℝ)) :
    (∀ i, virtX p.1 (p.1 + K.q.plus) y i ≠ 0) ∧ Function.Injective (virtX p.1 (p.1 + K.q.plus) y) := by
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy
  obtain ⟨h1, h2, h3⟩ := hy
  constructor
  · intro i
    fin_cases i
    · exact h1
    · exact sub_ne_zero.2 h3
    · exact sub_ne_zero.2 h2
  · intro i i' h
    fin_cases i <;> fin_cases i' <;> first | rfl | (exfalso; simp [virtX] at h; linarith)

variable {t : Term Γ} {k j : Fin Γ.g.loops} {hc hg : Fin Γ.g.nH} {a s : ℤ} {K : Kin nf} {C : ℂ} {dens : LC → ℂ}

/-- **[P5.V.1.X8.7] A virtual cut has the profile [P5.V.1.X8.7g].** -/
theorem VirtGen.profile (F : VirtGen t k j hc hg a s K (virtPre K C dens)) (hq : K.q.plus < 0) :
    LoopProfile t k j a s (t.route.qCoeff hg * K.q.plus) (fun p => {0, p.1 + K.q.plus, p.1}) (virtProf K C dens) where
  ne := F.one.ne
  all := F.one.all
  ha := F.ha
  hs := F.hs
  hard := F.hard
  pdf := F.pdf
  pct := F.pct
  ons := F.ons
  shape := F.shape
  brk := F.brk
  val z η hη ε hε l₀ hy := by
    have hε0 : ε ≠ 0 := fun h => by rw [h] at hε; simp at hε
    have hI := fun v ρ => F.hardIntegrand_eq z η hε0 l₀ v ρ
    generalize (a : ℝ) • z ⟨k, F.one.ne⟩ = p at hI hy ⊢
    generalize s * l₀ + t.route.qCoeff hg * K.q.plus = y at hI hy ⊢
    let U : Unique (FreeLoop t) := F.unique
    unfold hardPlusIntegrand virtProf
    change splitDR 2 _ _ = _
    by_cases hp : 0 < p.1 + K.q.plus
    · obtain ⟨g1, g2⟩ := virtX_good hq hp hy
      refine Eq.trans ?_ (congrFun ((splitDR_add_const _ (loopNorm ε * LF.cutFactor (p.1 + K.q.plus) * if s = 1 then
        arcTerm (virtX p.1 (p.1 + K.q.plus) y) (I * C * dens (virtLeg K p) * virtA2 K ε (virtK K p)) else 0)).trans
          (splitDR_sign F.hs (virtInt K C dens ε η p y))) _)
      refine congrArg (fun f => splitDR 2 f (FR.transverseDim ε)) ?_
      funext v ρ
      rw [hI v ρ]
      simp only [virtPre_eq]
      refine (congrArg (fun w => loopNorm ε * LF.cutFactor (p.1 + K.q.plus) * w) (minusValue_low (ι := FreeLoop t) F.hs
        (t.route.qCoeff hg * K.q.minus) _ _ _ hη g1 g2 _ _ _)).trans ?_
      rw [mul_add]
      rfl
    · refine congrArg (fun f => splitDR 2 f (FR.transverseDim ε)) ?_
      funext v ρ
      rw [hI v ρ]
      have h0 : LF.cutFactor (p.1 + K.q.plus) = 0 := by unfold LF.cutFactor; rw [ite_eq_right hp]
      unfold virtInt
      rw [h0]; simp

/-- **[P5.V.1.X8.7'] The conjugate pre-integrand has the conjugate profile.** -/
theorem VirtGen.profile_conj (F : VirtGen t k j hc hg a s K fun ε η ρ k₀ k' l => conj (virtPre K C dens (conj ε) η ρ k₀ k' l))
    (hq : K.q.plus < 0) : LoopProfile t k j a s (t.route.qCoeff hg * K.q.plus) (fun p => {0, p.1 + K.q.plus, p.1})
      (fun ε η p y => conj (virtProf K C dens (conj ε) η p y)) where
  ne := F.one.ne
  all := F.one.all
  ha := F.ha
  hs := F.hs
  hard := F.hard
  pdf := F.pdf
  pct := F.pct
  ons := F.ons
  shape := F.shape
  brk := F.brk
  val z η hη ε hε l₀ hy := by
    have hε0 : ε ≠ 0 := fun h => by rw [h] at hε; simp at hε
    have hI := fun v ρ => F.hardIntegrand_eq z η hε0 l₀ v ρ
    generalize (a : ℝ) • z ⟨k, F.one.ne⟩ = p at hI hy ⊢
    generalize s * l₀ + t.route.qCoeff hg * K.q.plus = y at hI hy ⊢
    let U : Unique (FreeLoop t) := F.unique
    have hR : conj (virtProf K C dens (conj ε) η p y) =
        splitDR 2 (fun v ρ => conj (virtInt K C dens (conj ε) η p y v ρ)) (FR.transverseDim ε) := by
      unfold virtProf
      rw [transverseDim_conj, ← splitDR_conj]
    rw [hR]
    unfold hardPlusIntegrand
    change splitDR 2 _ _ = _
    by_cases hp : 0 < p.1 + K.q.plus
    · obtain ⟨g1, g2⟩ := virtX_good hq hp hy
      refine Eq.trans ?_ (congrFun ((splitDR_add_const _ (loopNorm ε * LF.cutFactor (p.1 + K.q.plus) * if s = 1 then 0 else
        conj (arcTerm (virtX p.1 (p.1 + K.q.plus) y) (I * C * dens (virtLeg K p) * virtA2 K (conj ε) (virtK K p))))).trans
          (splitDR_sign F.hs (fun v ρ => conj (virtInt K C dens (conj ε) η p y v ρ)))) _)
      refine congrArg (fun f => splitDR 2 f (FR.transverseDim ε)) ?_
      funext v ρ
      rw [hI v ρ]
      simp only [virtPre_eq]
      refine (congrArg (fun w => loopNorm ε * LF.cutFactor (p.1 + K.q.plus) * w) (minusValue_low_conj (ι := FreeLoop t) F.hs
        (t.route.qCoeff hg * K.q.minus) _ _ _ hη g1 g2 _ _ _)).trans ?_
      rw [mul_add]
      unfold virtInt
      rw [map_mul, map_mul, loopNorm_conj, conj_ofReal]
    · refine congrArg (fun f => splitDR 2 f (FR.transverseDim ε)) ?_
      funext v ρ
      rw [hI v ρ]
      have h0 : LF.cutFactor (p.1 + K.q.plus) = 0 := by unfold LF.cutFactor; rw [ite_eq_right hp]
      unfold virtInt
      rw [h0]; simp

end DISFact.NonVac
