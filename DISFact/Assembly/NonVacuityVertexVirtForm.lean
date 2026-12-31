import DISFact.Assembly.NonVacuityVertexVirtPre
import DISFact.Assembly.NonVacuityVertexVirtMinus
import DISFact.Assembly.UVCancelVertexFrame

/-!
# [P5.V.1.X5] The integrand of the hard loop of the exact virtual vertex cut

At finite `i0 = η` and fixed `(k⁺, k_T)` the cut fixes `k⁻`. The `l⁻` integral [P5.V.1.X5.c1] leaves a rational function of
the transverse momentum.
-/

namespace DISFact.NonVac

open Complex Filter Set Topology MeasureTheory _root_.DISFact.GE _root_.DISFact.CtGraphs _root_.DISFact.RegionReal
  _root_.DISFact.HardKernelReal _root_.DISFact.PartonicEval _root_.DISFact.OrderOne

variable {nf : ℕ} {Γ : CutGraph nf}

/-- **[P5.V.1.X5.d8]** Difference of two momenta. -/
def lcSub (a b : LC) : LC := ⟨a.plus - b.plus, a.minus - b.minus, a.perp - b.perp⟩

/-- **[P5.V.1.X5.d9]** The numerator [P5.V.1.X5.d6] at the loop momentum `l`. -/
noncomputable def virtNumL (K : Kin nf) (ε : ℂ) (ρ : ℝ) (k k' l : LC) : ℂ :=
  virtNum K ε (LC.dot (lcSub k l) (lcSub k' l) - ρ ^ 2) k' (lcSub k l) (lcSub k' l)

/-- **[P5.V.1.X5.d10]** The coefficient of `(l⁻)²` in the numerator. It does not depend on `l`. -/
noncomputable def virtA2 (K : Kin nf) (ε : ℂ) (k' : LC) : ℂ :=
  (photonSplit (4 - 2 * ε) K.projectorP K.q K.Q K.i).1 * (1 - ε) * (-2 * k'.plus) -
    (photonSplit (4 - 2 * ε) K.projectorP K.q K.Q K.i).2 * ((1 - ε) *
      (k'.minus * K.projectorP.plus ^ 2 - LC.dot k' K.projectorP * K.projectorP.plus -
        k'.plus * K.projectorP.minus * K.projectorP.plus))

/-- **[P5.V.1.X5.d11]** The coefficient of `l⁻` in the numerator. -/
noncomputable def virtA1 (K : Kin nf) (ε : ℂ) (ρ : ℝ) (k k' : LC) (lp : ℝ) (v : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  virtNumL K ε ρ k k' ⟨lp, 1, v⟩ - virtNumL K ε ρ k k' ⟨lp, 0, v⟩ - virtA2 K ε k'

/-- **[P5.V.1.X5.h8]** The numerator is quadratic in `l⁻`. -/
theorem virtNumL_quadratic (K : Kin nf) (ε : ℂ) (ρ : ℝ) (k k' : LC) (lp M : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    virtNumL K ε ρ k k' ⟨lp, M, v⟩ = virtNumL K ε ρ k k' ⟨lp, 0, v⟩ + virtA1 K ε ρ k k' lp v * M + virtA2 K ε k' * M ^ 2 := by
  unfold virtA1 virtA2 virtNumL virtNum virtN1 virtN2 lcSub
  generalize (photonSplit (4 - 2 * ε) K.projectorP K.q K.Q K.i).1 = A
  generalize (photonSplit (4 - 2 * ε) K.projectorP K.q K.Q K.i).2 = B
  simp only [LC.dot]
  push_cast
  ring

/-- **[P5.V.1.X5.d12]** The slopes in `l⁻` of the three denominators, divided by 2. -/
def virtX (pp Kp lp : ℝ) : Fin 3 → ℝ := ![lp, lp - pp, lp - Kp]

/-- **[P5.V.1.X5.d13]** The shifts of `l⁻` in the three denominators. -/
def virtR (km Km : ℝ) : Fin 3 → ℝ := ![0, -km, -Km]

/-- **[P5.V.1.X5.d14]** The transverse energies of the three denominators. -/
noncomputable def virtE (kT v : EuclideanSpace ℝ (Fin 2)) (ρ : ℝ) : Fin 3 → ℝ :=
  ![‖v‖ ^ 2 + ρ ^ 2, ‖kT - v‖ ^ 2 + ρ ^ 2, ‖kT - v‖ ^ 2 + ρ ^ 2]

/-- **[P5.V.1.X5.h9]** The three Feynman denominators as light-front denominators. -/
theorem virtDen_eq (pp km Kp Km lp M ρ η : ℝ) (kT v : EuclideanSpace ℝ (Fin 2)) :
    let k : LC := ⟨pp, km, kT⟩
    let k' : LC := ⟨Kp, Km, kT⟩
    let l : LC := ⟨lp, M, v⟩
    virtDen (LC.dot l l - ρ ^ 2) (LC.dot (lcSub k l) (lcSub k l) - ρ ^ 2) (LC.dot (lcSub k' l) (lcSub k' l) - ρ ^ 2) η =
      ∏ j, (2 * (virtX pp Kp lp j : ℂ) * ((M : ℂ) + virtR km Km j) - virtE kT v ρ j + η * I) := by
  intro k k' l
  have hD : ∀ x : ℝ, Model.SM.feynmanDenom true (x : ℂ) η = (x : ℂ) + η * I := fun x => by
    simp [Model.SM.feynmanDenom, Chain.i0Sign]
  unfold virtDen
  rw [hD, hD, hD, Fin.prod_univ_three]
  simp only [virtX, virtR, virtE, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, LC.dot, k, k', l, lcSub,
    real_inner_self_eq_norm_sq]
  push_cast
  ring

/-- **[P5.V.1.X5.d15] The exact form of the virtual cut:** one cut line `hc` with momentum `K = a ℓ_k + q`, one virtual loop
`j` along the gluon `hg`, and the pre-integrand [P5.V.1.X5.b]. -/
structure VirtForm (t : Term Γ) (k j : Fin Γ.g.loops) (hc hg : Fin Γ.g.nH) (a s : ℤ) (K : Kin nf) (C : ℂ)
    (dens : LC → ℂ) : Prop where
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
  kin : t.kin = K
  lsub : ∀ h, t.lsub h = MomSub.id Γ
  pre : ∀ (L : FullLoop Γ) (ρ η : ℝ) (ε : ℂ), ε ≠ 0 →
    let l := lineMomentum t.route K.q hg L
    let k' := lineMomentum t.route K.q hc L
    let k₀ : LC := ⟨a * (L k).plus, a * (L k).minus, (a : ℝ) • (L k).perp⟩
    preIntegrandD t ⟨Pi.single j 1, L, -ρ ^ 2, true⟩ η (4 - 2 * ε) =
      I * C / virtDen (LC.dot l l - ρ ^ 2) (LC.dot (lcSub k₀ l) (lcSub k₀ l) - ρ ^ 2)
        (LC.dot (lcSub k' l) (lcSub k' l) - ρ ^ 2) η * virtNumL K ε ρ k₀ k' l * dens k₀

namespace VirtForm

variable {t : Term Γ} {k j : Fin Γ.g.loops} {hc hg : Fin Γ.g.nH} {a s : ℤ} {K : Kin nf} {C : ℂ} {dens : LC → ℂ}

/-- **[P5.V.1.X5.h10]** The cut Jacobian. -/
theorem cutJac_eq (F : VirtForm t k j hc hg a s K C dens) (ℓ : LoopMomenta Γ) :
    cutJac t ℓ = LF.cutFactor (a * (ℓ k).1 + K.q.plus) := by
  have hH : hardCutOf t = none := by simp [hardCutOf, F.hard]
  let i : Fin (cutReps (Γ := Γ)).length := ⟨0, by rw [F.one.length]; exact one_pos⟩
  have : Subsingleton (Fin (cutReps (Γ := Γ)).length) := by rw [F.one.length]; infer_instance
  rw [cutJac, F.one.det, mul_one, Fintype.prod_subsingleton _ i]
  simp only [cutTerm_of_hardPlus_none t F.hard, hH, F.one.get, F.one.line, reduceCtorEq, ite_false, F.ck, F.cq, F.kin,
    fullOf]
  simp

/-- **[P5.V.1.X5.h11]** The momenta after the cut step: the cut line is on shell, the loop `j` is free. -/
theorem assemble (F : VirtForm t k j hc hg a s K C dens) (ℓ : LoopMomenta Γ) (lsq : ℝ) (m : FreeLoop t → ℝ) :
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

/-- **[P5.V.1.X5.h12]** The momentum of the gluon line. -/
theorem gluon (F : VirtForm t k j hc hg a s K C dens) (L : FullLoop Γ) : lineMomentum t.route K.q hg L =
    ⟨s * (L j).plus + t.route.qCoeff hg * K.q.plus, s * (L j).minus + t.route.qCoeff hg * K.q.minus, (s : ℝ) • (L j).perp⟩ := by
  rw [lineMomentum_two _ _ _ F.one.ne F.one.all, F.gk, F.gj, Kin.q_perp]
  simp

/-- **[P5.V.1.X5.e1] The integrand of the hard loop at finite `η`** as an `l⁻` value: `K⁺ = k⁺ + q⁺`, `k⁻ = k_T²/(2K⁺) - q⁻`,
gluon `l⁺ = s l₀ + c q⁺`, `l_T = s v`. -/
theorem hardIntegrand_eq (F : VirtForm t k j hc hg a s K C dens) (z : {i // i ≠ j} → LF.Momentum) (η : ℝ) {ε : ℂ}
    (hε : ε ≠ 0) (l₀ : ℝ) (v : EuclideanSpace ℝ (Fin 2)) (ρ : ℝ) :
    let pp : ℝ := a * (z ⟨k, F.one.ne⟩).1
    let kT : EuclideanSpace ℝ (Fin 2) := (a : ℝ) • (z ⟨k, F.one.ne⟩).2
    let Kp : ℝ := pp + K.q.plus
    let Km : ℝ := LF.onShellMinus Kp kT
    let k₀ : LC := ⟨pp, Km - K.q.minus, kT⟩
    let k' : LC := ⟨Kp, Km, kT⟩
    let lp : ℝ := s * l₀ + t.route.qCoeff hg * K.q.plus
    let w : EuclideanSpace ℝ (Fin 2) := (s : ℝ) • v
    hardIntegrand t j (Pi.single j 1) z η ε l₀ v ρ = loopNorm ε * LF.cutFactor Kp *
      LF.minusValue (fun _ => true) (fun m : FreeLoop t → ℝ =>
        (I * C * dens k₀ * virtNumL K ε ρ k₀ k' ⟨lp, 0, w⟩ +
          I * C * dens k₀ * virtA1 K ε ρ k₀ k' lp w * ((s * m ⟨j, F.one.free⟩ + t.route.qCoeff hg * K.q.minus : ℝ) : ℂ) +
          I * C * dens k₀ * virtA2 K ε k' * ((s * m ⟨j, F.one.free⟩ + t.route.qCoeff hg * K.q.minus : ℝ) : ℂ) ^ 2) /
        ∏ i, (2 * (virtX pp Kp lp i : ℂ) * (((s * m ⟨j, F.one.free⟩ + t.route.qCoeff hg * K.q.minus : ℝ) : ℂ) +
          virtR (Km - K.q.minus) Km i) - virtE kT w ρ i + η * I)) := by
  intro pp kT Kp Km k₀ k' lp w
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
  rw [F.cutJac_eq, hwk, h8, hv]
  refine congrArg₂ (· * ·) rfl (congrArg _ (funext fun m => ?_))
  obtain ⟨A1, A2⟩ := F.assemble (withHard j z l₀ v) (-ρ ^ 2) m
  rw [hwk] at A1
  rw [hwj] at A2
  set L := assembleD t (Pi.single j 1) (-ρ ^ 2) (withHard j z l₀ v) m with hL
  have g1 : lineMomentum t.route K.q hg L = ⟨lp, s * m ⟨j, F.one.free⟩ + t.route.qCoeff hg * K.q.minus, w⟩ := by
    rw [F.gluon, A2]
  have hk0 : (⟨a * (L k).plus, a * (L k).minus, (a : ℝ) • (L k).perp⟩ : LC) = k₀ := by
    rw [A1]
    simp only [k₀, pp, kT, Km, Kp, LC.mk.injEq, true_and, and_true]
    rw [← mul_assoc, haa, one_mul]
  have g2 : lineMomentum t.route K.q hc L = k' := by
    rw [F.one.line, F.ck, F.cq, A1, Kin.q_perp]
    simp only [k', pp, kT, Km, Kp, LC.mk.injEq]
    refine ⟨by push_cast; ring, ?_, by simp⟩
    rw [← mul_assoc, haa]
    push_cast; ring
  have hpre := F.pre L ρ η ε hε
  dsimp only at hpre ⊢
  rw [ofReal_one, one_mul, hpre, g1, g2, hk0, virtDen_eq, virtNumL_quadratic]
  simp only [div_eq_mul_inv]
  ring

end VirtForm

end DISFact.NonVac
