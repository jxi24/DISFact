import DISFact.Assembly.WitnessStruckRouting
import DISFact.Assembly.WitnessStruckProjected

/-!
# The virtual cuts of `T_{T}Γ` for the struck line, in the evaluator [P5.V.d2] (B99 (A))

`TargetTerm`: the data of the target-region term (quark pair projection, collinear projection of the target loop in the
hard lines, on-shell hard kinematics [GE.E15m6]). `tendsto_termEvalAt_target_left`, `_right`: the `i0 → 0⁺` limit of
its residue term is `struckC` times `2 struckVirtK` with the functional `struckPhiP` at `k̂⁺`: the same form as for `Γ`.
-/

namespace DISFact

namespace GE

open Finset Filter Topology Complex

variable {nf : ℕ} {Γ : CutGraph nf} {f : Fin nf} {T p q x y : Fin Γ.g.nV} {a b c g l r : Fin Γ.g.nH}

set_option maxHeartbeats 1600000 in
/-- **[P5.V.d2] One free loop, hard kinematics allowed:** `StruckRoute.tendsto_termEvalAt` for any affine gluon
momentum `κ m + ρ` and a constant weight `w`. -/
theorem tendsto_termEvalAt_affine (t : Term Γ) (ℓ : LoopMomenta Γ) (j : FreeLoop t) (hj : ∀ i, i = j)
    (hv : virtFree t j = true) (K A B : ℂ) {ς κ ρ : ℝ} (hς : ς = 1 ∨ ς = -1) (hκ : κ ≠ 0)
    (Pm lm w : ℝ) (PT lT : EuclideanSpace ℝ (Fin 2)) (h0 : 0 < lm) (h1 : lm < Pm)
    (hd : LF.struckRel Pm lm PT lT ≠ 0)
    (hpre : ∀ η : ℝ, 0 < η → ∀ m : FreeLoop t → ℝ, ∀ kp : ℝ, kp = κ * m j + ρ →
      ((hardMapMinus t 0 0 ℓ m).2 : ℂ) * preIntegrand t (hardMapMinus t 0 0 ℓ m).1 η =
        (w : ℂ) * (K * (A + B * (kp : ℂ)) /
        ((((2 * kp * lm - ‖lT‖ ^ 2 : ℝ) : ℂ) + (ς * η : ℝ) * I) *
          (((2 * (‖PT‖ ^ 2 / (2 * Pm) - kp) * (Pm - lm) - ‖PT - lT‖ ^ 2 : ℝ) : ℂ) + (ς * η : ℝ) * I)))) :
    Tendsto (fun η => termEvalAt t ℓ η) (𝓝[>] 0)
      (𝓝 (((2 * Real.pi : ℂ) ^ (4 * Γ.g.loops))⁻¹ * ((cutJacMinus t ℓ * w * Pm / (Real.pi * |κ|) : ℝ) : ℂ) *
        (-(ς * I) * K * LF.struckVirtK A B Pm lm PT lT
          (if 0 < ς * κ then LF.struckLoopPlus Pm lm PT lT else ‖lT‖ ^ 2 / (2 * lm))))) := by
  have hPm : 0 < Pm := h0.trans h1
  have hsm : 0 < Pm - lm := sub_pos.mpr h1
  have hς0 : ς ≠ 0 := by rcases hς with rfl | rfl <;> norm_num
  have hn : ‖LF.struckRel Pm lm PT lT‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hd)
  have hden := LF.struck_virtual_denom h0.ne' hsm.ne' hPm.ne' PT lT
  have hΔ : 2 * lm * (Pm - lm) * (ς * (‖PT‖ ^ 2 / (2 * Pm))) - lm * (ς * ‖PT - lT‖ ^ 2) -
      (Pm - lm) * (ς * ‖lT‖ ^ 2) = -(ς * (Pm * ‖LF.struckRel Pm lm PT lT‖ ^ 2)) := by
    linear_combination ς * hden
  letI : Unique (FreeLoop t) := { default := j, uniq := hj }
  have key := LF.tendsto_minusValue_struck (ι := FreeLoop t) (w * (K * A)) (ς * (w * (K * B)))
    (ρ := ς * ρ) (mul_ne_zero hς0 hκ) h0 hsm (P0 := ς * (‖PT‖ ^ 2 / (2 * Pm))) (E₁ := ς * ‖lT‖ ^ 2)
    (E₂ := ς * ‖PT - lT‖ ^ 2) (by
      rw [hΔ]; exact neg_ne_zero.mpr (mul_ne_zero hς0 (mul_ne_zero hPm.ne' hn)))
  have key' := key.const_mul (((2 * Real.pi : ℂ) ^ (4 * Γ.g.loops))⁻¹ * (cutJacMinus t ℓ : ℂ))
  have hv' : virtFree t = fun _ => true := by
    funext i
    rw [hj i, hv]
  have heq : ∀ η : ℝ, 0 < η → termEvalAt t ℓ η =
      ((2 * Real.pi : ℂ) ^ (4 * Γ.g.loops))⁻¹ * (cutJacMinus t ℓ : ℂ) *
      LF.minusValue (fun _ : FreeLoop t => true) fun m =>
        (w * (K * A) + ς * (w * (K * B)) * ((ς * κ * m default + ς * ρ : ℝ) : ℂ)) /
        ((((2 * (ς * κ * m default + ς * ρ) * lm - ς * ‖lT‖ ^ 2 : ℝ) : ℂ) + η * I) *
          (((2 * (ς * (‖PT‖ ^ 2 / (2 * Pm)) - (ς * κ * m default + ς * ρ)) * (Pm - lm) -
            ς * ‖PT - lT‖ ^ 2 : ℝ) : ℂ) + η * I)) := by
    intro η hη
    rw [termEvalAt, hv']
    congr 2
    funext m
    rw [hpre η hη m _ rfl, ← mul_div_assoc]
    change _ = (w * (K * A) + ς * (w * (K * B)) * ((ς * κ * m j + ς * ρ : ℝ) : ℂ)) /
        ((((2 * (ς * κ * m j + ς * ρ) * lm - ς * ‖lT‖ ^ 2 : ℝ) : ℂ) + η * I) *
          (((2 * (ς * (‖PT‖ ^ 2 / (2 * Pm)) - (ς * κ * m j + ς * ρ)) * (Pm - lm) -
            ς * ‖PT - lT‖ ^ 2 : ℝ) : ℂ) + η * I))
    rcases hς with rfl | rfl
    · congr 1 <;> · push_cast; ring
    · congr 1 <;> · push_cast; ring
  have h := key'.congr' (f₂ := fun η => termEvalAt t ℓ η) (by
    filter_upwards [self_mem_nhdsWithin] with η hη
    exact (heq η hη).symm)
  convert h using 2
  refine Eq.symm ?_
  have hpole : LF.struckPoleR (ς * κ) (ς * (‖PT‖ ^ 2 / (2 * Pm)))
      (ς * ‖lT‖ ^ 2) (ς * ‖PT - lT‖ ^ 2) lm (Pm - lm) =
      ς * (if 0 < ς * κ then LF.struckLoopPlus Pm lm PT lT else ‖lT‖ ^ 2 / (2 * lm)) := by
    unfold LF.struckPoleR LF.struckLoopPlus
    split_ifs <;> ring
  have habs : |ς * κ| = |κ| := by
    rw [abs_mul]
    rcases hς with rfl | rfl <;> simp
  rw [hΔ, hpole, habs, LF.struckVirtK]
  generalize (if 0 < ς * κ then LF.struckLoopPlus Pm lm PT lT else ‖lT‖ ^ 2 / (2 * lm)) = z
  have hu : |κ| ≠ 0 := abs_ne_zero.mpr hκ
  generalize |κ| = u at hu ⊢
  generalize cutJacMinus t ℓ = v
  generalize ‖LF.struckRel Pm lm PT lT‖ ^ 2 = d at hn ⊢
  generalize ((2 * Real.pi : ℂ) ^ (4 * Γ.g.loops))⁻¹ = w'
  have cu : (u : ℂ) ≠ 0 := ofReal_ne_zero.mpr hu
  have cd : (d : ℂ) ≠ 0 := ofReal_ne_zero.mpr hn
  have cP : (Pm : ℂ) ≠ 0 := ofReal_ne_zero.mpr hPm.ne'
  have cπ : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  rcases hς with rfl | rfl
  · push_cast
    field_simp
  · push_cast
    field_simp
    try ring

/-! ### The hard kinematics -/

/-- **[P5.V.d2]** The collinear projection of the target loop only ([RG.11.d4] for `A = {T}`). -/
def tgtSub (jt : Fin Γ.g.loops) : MomSub Γ := fun j k =>
  if j = k then (if j = jt then CompScale.collinear else ⟨1, 1, 1⟩) else ⟨0, 0, 0⟩

/-- **[P5.V.d2]** `tgtSub` on loop momenta. -/
theorem tgtSub_apply (jt : Fin Γ.g.loops) (L : FullLoop Γ) (j : Fin Γ.g.loops) :
    (tgtSub (Γ := Γ) jt).apply L j = if j = jt then LC.collinearProj (L j) else L j := by
  by_cases hj : j = jt <;>
  simp [MomSub.apply, tgtSub, hj, CompScale.apply, CompScale.collinear,
    LC.collinearProj, apply_ite CompScale.plus, apply_ite CompScale.minus,
    apply_ite CompScale.perp, ite_mul, ite_smul, Finset.sum_ite_eq]

/-- **[P5.V.d2]** The components of a projected line momentum, two loops. -/
theorem propMom_tgtSub (t : Term Γ) {jg jt : Fin Γ.g.loops} (two : ∀ j, j = jg ∨ j = jt) (ne : jg ≠ jt)
    {h : Fin Γ.g.nH} (hs : t.lsub h = tgtSub jt) (L : FullLoop Γ) :
    (t.propMom h L).plus = t.route.loopCoeff h jg * (L jg).plus + t.route.loopCoeff h jt * (L jt).plus +
        t.route.qCoeff h * t.kin.q.plus ∧
      (t.propMom h L).minus = t.route.loopCoeff h jg * (L jg).minus + t.route.qCoeff h * t.kin.q.minus ∧
      (t.propMom h L).perp = (t.route.loopCoeff h jg : ℝ) • (L jg).perp +
        (t.route.qCoeff h : ℝ) • t.kin.q.perp := by
  classical
  have hu : (univ : Finset (Fin Γ.g.loops)) = {jg, jt} := by
    ext j; simpa using two j
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [Term.propMom, hs, lineMomentum, lcAdd, zlin, lcZsmul, hu, sum_pair ne, tgtSub_apply, ne,
      LC.collinearProj]

/-- **[P5.V.d2]** The hard cut line [GE.E14n], from the coefficients of the cut lines. -/
theorem hardCut_eq_some (t : Term Γ) (k : Fin Γ.g.loops) (i : Fin (cutReps (Γ := Γ)).length)
    (h1 : plusCoeff t k ((cutReps (Γ := Γ)).get i) ≠ 0)
    (h2 : ∀ i', i' ≠ i → plusCoeff t k ((cutReps (Γ := Γ)).get i') = 0 ∧
      t.route.loopCoeff ((cutReps (Γ := Γ)).get i') k = 0) : hardCut t k = some i := by
  unfold hardCut
  dsimp only
  split
  · rename_i i' heq
    have hi' : i ∈ [i'] := by
      rw [← heq, List.mem_filter]
      exact ⟨List.mem_finRange _, by simpa using h1⟩
    obtain rfl : i = i' := by simpa using hi'
    rw [ite_eq_left]
    rw [List.all_eq_true]
    intro w _
    by_cases hw : w = i
    · simp [hw]
    · have := (h2 w hw).2
      simp only [List.get_eq_getElem] at this
      simp [this]
  · rename_i hne
    refine absurd ?_ (hne i)
    refine filter_finRange_eq_singleton _ i (by simpa using h1) fun w hw => ?_
    by_contra hw'
    have h3 := (h2 w hw').1
    have h4 : plusCoeff t k ((cutReps (Γ := Γ)).get w) ≠ 0 := by simpa using hw
    exact h4 h3

/-- **[P5.V.d2]** [GE.E15m6] at `lsq = 0` with a hard cut line. -/
theorem hardMapMinus_of_some (t : Term Γ) {k : Fin Γ.g.loops} {i : Fin (cutReps (Γ := Γ)).length}
    {h : Fin Γ.g.nH} (hh : t.hardPlus = some k) (hc : hardCut t k = some i)
    (hi : (cutReps (Γ := Γ)).get i = h) (hcl : cutLoop t k = true) (ℓ : LoopMomenta Γ)
    (m : FreeLoop t → ℝ) :
    let L := assembleMinusD t 0 0 ℓ m
    let p0 := t.factorTerm.propMom h (Function.update L k ⟨0, (L k).minus, (L k).perp⟩)
    hardMapMinus t 0 0 ℓ m = (Function.update L k
        ⟨(‖p0.perp‖ ^ 2 / (2 * p0.minus) - p0.plus) / plusCoeff t k h, (L k).minus, (L k).perp⟩,
      |(t.route.loopCoeff h k : ℝ)| * Real.pi * (if 0 < p0.minus then 1 else 0) /
        (|plusCoeff t k h| * |p0.minus|)) := by
  subst hi
  unfold hardMapMinus
  dsimp only
  rw [hh]
  dsimp only
  rw [hc]
  simp only [mul_zero, sub_zero, hcl, ↓reduceIte]

/-- **[P5.V.d2] The data of the term `T_{T}Γ`** ([RG.11.d8] for `A = {T}`) with target loop `jt`. -/
structure TargetTerm (t : Term Γ) (T : Fin Γ.g.nV) (a b c g l r : Fin Γ.g.nH) (jt : Fin Γ.g.loops) :
    Prop where
  pdf : t.kin.pdf = none
  pair : t.pairProj = [.quark l (Γ.g.pair r)]
  gnum : ∀ h, t.gnum h = .feynman
  gauge : t.kin.gaugeParam = 1
  ins : ∀ h, t.ins h = 1
  la : t.lsub a = tgtSub jt
  lb : t.lsub b = tgtSub jt
  lc : t.lsub c = tgtSub jt
  lg : t.lsub g = tgtSub jt
  lg' : t.lsub (Γ.g.pair g) = tgtSub jt
  vT : t.vsub T = MomSub.id Γ
  blob : t.blobMap = none
  hard : t.hardPlus = some jt

/-- **[P5.V.d2]** The coefficient of `ℓ⁺_t` in a projected line. -/
theorem plusCoeff_tgtSub (t : Term Γ) {jg jt : Fin Γ.g.loops} (two : ∀ j, j = jg ∨ j = jt) (ne : jg ≠ jt)
    {h : Fin Γ.g.nH} (hs : t.lsub h = tgtSub jt) : plusCoeff t jt h = t.route.loopCoeff h jt := by
  rw [plusCoeff]
  rw [(propMom_tgtSub t two ne hs _).1, (propMom_tgtSub t two ne hs _).1]
  simp [ne]

set_option maxHeartbeats 1600000 in
/-- **[P5.V.d2] A virtual cut of `T_{T}Γ` in the evaluator**, from the form of the insertion. `e` is the cut line, `P̂`
and `k̂` are the projected momenta of the struck line and the gluon. -/
theorem tendsto_termEvalAt_target_of_insertion (S : StruckGraph Γ f T p q x y a b c g l r) (hD : Γ.IsDIS)
    (t : Term Γ) {jg jt : Fin Γ.g.loops} (E : TargetTerm t T a b c g l r jt)
    (B : StruckBasis t.route a g jg jt) (sx : Γ.side x = true) (sy : Γ.side y = false)
    {e : Fin Γ.g.nH} (R : StruckRoute t e g jg jt) (he : t.lsub e = tgtSub jt)
    (hea : t.route.loopCoeff e = t.route.loopCoeff a ∧ t.route.qCoeff e = t.route.qCoeff a)
    (ℓ : LoopMomenta Γ) (κ₀ : ℂ) {ς : ℝ} (hς : ς = 1 ∨ ς = -1)
    (hI : ∀ (η : ℝ) L, struckInsertion t.factorTerm L η p q a b c g =
      (κ₀ / (((LC.dot (t.factorTerm.propMom b L) (t.factorTerm.propMom b L) : ℂ) + (ς * η : ℝ) * I) *
          ((LC.dot (t.factorTerm.propMom g L) (t.factorTerm.propMom g L) : ℂ) + (ς * η : ℝ) * I))) •
        DiracModel4.γ (cvec (t.factorTerm.propMom g L))) :
    let L := (hardMapMinus t 0 0 ℓ 0).1
    let P := t.factorTerm.propMom a L
    let k := t.factorTerm.propMom g L
    0 < k.minus → k.minus < P.minus → LF.struckRel P.minus k.minus P.perp k.perp ≠ 0 →
    P.plus = ‖P.perp‖ ^ 2 / (2 * P.minus) ∧
    Tendsto (fun η => termEvalAt t ℓ η) (𝓝[>] 0)
      (𝓝 (((2 * Real.pi : ℂ) ^ (4 * Γ.g.loops))⁻¹ * (-(ς * I) * (κ₀ / (12 ^ 4 * 32 ^ 2)) *
        LF.struckVirtK (struckPhiP t L 0 T x y a c l r (DiracModel4.γ (cvec ⟨0, k.minus, k.perp⟩)))
          (struckPhiP t L 0 T x y a c l r (DiracModel4.γ (cvec ⟨1, 0, 0⟩)))
          P.minus k.minus P.perp k.perp
          (if 0 < ς * t.route.loopCoeff g jg then LF.struckLoopPlus P.minus k.minus P.perp k.perp
            else ‖k.perp‖ ^ 2 / (2 * k.minus))))) := by
  intro L P k h0 h1 hd
  set u := t.factorTerm with hu
  have two := B.two
  have ne := B.ne
  -- the hard cut line
  have hpc : plusCoeff t jt e = t.route.loopCoeff e jt := plusCoeff_tgtSub t two ne he
  have hα : (t.route.loopCoeff e jt : ℝ) ≠ 0 := by exact_mod_cast R.solve_ne
  have hget := cutReps_get_of_oneCut e R.reps
  have hsub : ∀ i i' : Fin (cutReps (Γ := Γ)).length, i = i' := fun i i' => Fin.ext (by
    rw [cutIdx_val_eq_zero e R.reps i, cutIdx_val_eq_zero e R.reps i'])
  have hcut : hardCut t jt = some ⟨0, R.length_pos⟩ :=
    hardCut_eq_some t jt _ (by rw [hget, hpc]; exact hα) fun i' hne => absurd (hsub _ _) hne
  have hcl : cutLoop t jt = true := by simp [cutLoop, R.solve]
  have hM := fun m => hardMapMinus_of_some t E.hard hcut (hget _) hcl ℓ m
  dsimp only at hM
  -- components of the projected lines
  have ce : t.route.loopCoeff e jg = 0 := by rw [hea.1]; exact B.ag
  have comp : ∀ {h : Fin Γ.g.nH}, t.lsub h = tgtSub jt → ∀ L',
      (u.propMom h L').plus = t.route.loopCoeff h jg * (L' jg).plus + t.route.loopCoeff h jt * (L' jt).plus +
        t.route.qCoeff h * u.kin.q.plus ∧
      (u.propMom h L').minus = t.route.loopCoeff h jg * (L' jg).minus + t.route.qCoeff h * u.kin.q.minus ∧
      (u.propMom h L').perp = (t.route.loopCoeff h jg : ℝ) • (L' jg).perp +
        (t.route.qCoeff h : ℝ) • u.kin.q.perp := fun hs L' => propMom_tgtSub u two ne hs L'
  have hAg : ∀ m, (assembleMinusD t 0 0 ℓ m jg).plus = m ⟨jg, R.free⟩ := fun m => by
    simp [assembleMinusD, R.free]
  have hAm : ∀ m j, (assembleMinusD t 0 0 ℓ m j).minus = (ℓ j).1 ∧
      (assembleMinusD t 0 0 ℓ m j).perp = (ℓ j).2 := fun m j => ⟨rfl, rfl⟩
  set Pm := (t.route.qCoeff a : ℝ) * u.kin.q.minus with hPmdef
  set PT := (t.route.qCoeff a : ℝ) • u.kin.q.perp with hPTdef
  set kh := (‖PT‖ ^ 2 / (2 * Pm) - t.route.qCoeff a * u.kin.q.plus) / (t.route.loopCoeff e jt : ℝ) with hkh
  let L0f : (FreeLoop t → ℝ) → FullLoop Γ := fun m =>
    Function.update (assembleMinusD t 0 0 ℓ m) jt
      ⟨0, (assembleMinusD t 0 0 ℓ m jt).minus, (assembleMinusD t 0 0 ℓ m jt).perp⟩
  have p0 : ∀ m,
      (u.propMom e (L0f m)).plus = t.route.qCoeff a * u.kin.q.plus ∧ (u.propMom e (L0f m)).minus = Pm ∧
        (u.propMom e (L0f m)).perp = PT := by
    intro m
    obtain ⟨c1, c2, c3⟩ := comp he (L0f m)
    rw [ce] at c1 c2 c3
    refine ⟨?_, ?_, ?_⟩
    · rw [c1, hea.2]; simp [L0f]
    · rw [c2, hea.2]; simp [hPmdef]
    · rw [c3, hea.2]; simp [hPTdef]
  have hM1 : ∀ m, (hardMapMinus t 0 0 ℓ m).1 jt = ⟨kh, (ℓ jt).1, (ℓ jt).2⟩ := by
    intro m
    obtain ⟨c1, c2, c3⟩ := p0 m
    simp only [L0f] at c1 c2 c3
    rw [hM m]
    dsimp only
    rw [Function.update_self, c1, c2, c3, hpc]
    rfl
  have hM2 : ∀ m, (hardMapMinus t 0 0 ℓ m).1 jg = ⟨m ⟨jg, R.free⟩, (ℓ jg).1, (ℓ jg).2⟩ := by
    intro m
    rw [hM m]
    dsimp only
    rw [Function.update_of_ne ne]
    exact lc_ext (hAg m) rfl rfl
  have hw : ∀ m, (hardMapMinus t 0 0 ℓ m).2 = |(t.route.loopCoeff e jt : ℝ)| * Real.pi *
      (if 0 < Pm then 1 else 0) / (|(t.route.loopCoeff e jt : ℝ)| * |Pm|) := by
    intro m
    obtain ⟨c1, c2, c3⟩ := p0 m
    simp only [L0f] at c1 c2 c3
    rw [hM m]
    dsimp only
    rw [c2, hpc]
  -- the momenta of the struck line and the gluon
  have ha : ∀ m, (u.propMom a (hardMapMinus t 0 0 ℓ m).1).plus = ‖PT‖ ^ 2 / (2 * Pm) ∧
      (u.propMom a (hardMapMinus t 0 0 ℓ m).1).minus = Pm ∧
      (u.propMom a (hardMapMinus t 0 0 ℓ m).1).perp = PT := by
    intro m
    obtain ⟨c1, c2, c3⟩ := comp E.la (hardMapMinus t 0 0 ℓ m).1
    rw [B.ag] at c1 c2 c3
    refine ⟨?_, ?_, ?_⟩
    · rw [c1, hM1, hkh, ← hea.1]
      field_simp
      push_cast
      ring
    · rw [c2]; simp [hPmdef]
    · rw [c3]; simp [hPTdef]
  have hg : ∀ m, (u.propMom g (hardMapMinus t 0 0 ℓ m).1).plus =
        (t.route.loopCoeff g jg : ℝ) * m ⟨jg, R.free⟩ + t.route.qCoeff g * u.kin.q.plus ∧
      (u.propMom g (hardMapMinus t 0 0 ℓ m).1).minus = k.minus ∧
      (u.propMom g (hardMapMinus t 0 0 ℓ m).1).perp = k.perp := by
    intro m
    obtain ⟨c1, c2, c3⟩ := comp E.lg (hardMapMinus t 0 0 ℓ m).1
    obtain ⟨-, d2, d3⟩ := comp E.lg (hardMapMinus t 0 0 ℓ 0).1
    refine ⟨?_, ?_, ?_⟩
    · rw [c1, hM2, B.gt]; simp
    · rw [c2]
      refine Eq.trans ?_ d2.symm
      rw [hM2, hM2]
    · rw [c3]
      refine Eq.trans ?_ d3.symm
      rw [hM2, hM2]
  obtain ⟨a1, a2, a3⟩ := ha 0
  have hPmin : P.minus = Pm := a2
  have hPperp : P.perp = PT := a3
  have hPm0 : 0 < Pm := by rw [← hPmin]; exact h0.trans h1
  refine ⟨by rw [hPmin, hPperp]; exact a1, ?_⟩
  have hgg : (t.route.loopCoeff g jg : ℝ) ≠ 0 := by
    rcases B.gg with h | h <;> rw [h] <;> norm_num
  have habsg : |(t.route.loopCoeff g jg : ℝ)| = 1 := by
    rcases B.gg with h | h <;> rw [h] <;> norm_num
  have habse : |(t.route.loopCoeff e jt : ℝ)| = 1 := by
    rw [hea.1]
    rcases B.at' with h | h <;> rw [h] <;> norm_num
  have hj : ∀ i : FreeLoop t, i = ⟨jg, R.free⟩ := R.unique.uniq
  have hv : virtFree t ⟨jg, R.free⟩ = true := by simp [virtFree, R.virt, R.eik]
  have key := tendsto_termEvalAt_affine t ℓ ⟨jg, R.free⟩ hj hv (κ₀ / (12 ^ 4 * 32 ^ 2))
    (struckPhiP t L 0 T x y a c l r (DiracModel4.γ (cvec ⟨0, k.minus, k.perp⟩)))
    (struckPhiP t L 0 T x y a c l r (DiracModel4.γ (cvec ⟨1, 0, 0⟩)))
    (ρ := t.route.qCoeff g * u.kin.q.plus) hς hgg P.minus k.minus (Real.pi / Pm) P.perp k.perp h0 h1 hd
    (by
      intro η hη m kp hkp
      have hw' : (hardMapMinus t 0 0 ℓ m).2 = Real.pi / Pm := by
        rw [hw m, habse, ite_eq_left hPm0, abs_of_pos hPm0]; ring
      rw [hw']
      congr 1
      obtain ⟨b1, b2, b3⟩ := ha m
      obtain ⟨g1, g2', g3⟩ := hg m
      set Lm := (hardMapMinus t 0 0 ℓ m).1 with hLm
      rw [← hkp] at g1
      -- conservation for the projected momenta
      have hlm : ∀ {h : Fin Γ.g.nH}, t.lsub h = tgtSub jt →
          u.propMom h Lm = lineMomentum t.route u.kin.q h ((tgtSub (Γ := Γ) jt).apply Lm) := by
        intro h hs
        have : u.lsub h = tgtSub jt := hs
        rw [Term.propMom, this]; rfl
      obtain ⟨m1, m2, m3, -⟩ := S.momenta t.route u.kin.q ((tgtSub (Γ := Γ) jt).apply Lm)
      rw [← hlm E.la, ← hlm E.lb, ← hlm E.lg] at m1 m2 m3
      have hgs : gluonScalar u Lm η (Γ.g.pair g) = gluonScalar u Lm η g := by
        refine gluonScalar_pair S _ Lm η ?_
        rw [hlm E.lg', hlm E.lg, lineMomentum_pair_neg]
        simp [LC.dot, lcNeg]
      have q1 := preIntegrand_eq_struckPhiP S hD t E.pdf E.pair E.gnum E.gauge Lm η hgs
      have hphi : ∀ N, struckPhiP t Lm η T x y a c l r N = struckPhiP t L 0 T x y a c l r N := by
        intro N
        obtain ⟨c1, c2⟩ := S.leg_coeffs t.route
        have c3 : t.route.loopCoeff r = t.route.loopCoeff a :=
          c2.trans (funext (S.coeffs t.route).2.2.1)
        have hu2 : (univ : Finset (Fin Γ.g.loops)) = {jg, jt} := by
          ext j; simpa using two j
        have hleg : ∀ h, t.route.loopCoeff h = t.route.loopCoeff a →
            lineMomentum t.route t.kin.q h Lm = lineMomentum t.route t.kin.q h L := by
          intro h hh
          have hjt : Lm jt = L jt := (hM1 m).trans (hM1 0).symm
          simp only [lineMomentum, zlin, hu2, sum_pair ne, hh, B.ag, hjt, Int.cast_zero, zero_mul,
            zero_smul]
        refine struckPhiP_congr (G := Γ.g) (s := Γ.side) (s' := Γ.side) S S rfl sx sy sx sy t t rfl rfl
          E.ins E.ins E.blob E.blob Lm L η 0 ?_ ?_ N
        · simp only [Term.vertexMom, S.lT, E.vT, MomSub.id_apply]
          exact hleg l c1
        · have hvr : Γ.g.vtx (Γ.g.pair r) = T := S.rT
          simp only [Term.vertexMom, hvr, E.vT, MomSub.id_apply]
          exact (lineMomentum_pair_neg _ _ _ _).trans
            ((congrArg lcNeg (hleg r c3)).trans (lineMomentum_pair_neg _ _ _ _).symm)
      rw [hI, struckPhiP_smul, hphi, struckPhiP_slash, g1, g2', g3] at q1
      have dk : LC.dot (u.propMom g Lm) (u.propMom g Lm) = 2 * kp * k.minus - ‖k.perp‖ ^ 2 := by
        simp only [LC.dot, real_inner_self_eq_norm_sq, g1, g2', g3]
        ring
      have ds : LC.dot (u.propMom b Lm) (u.propMom b Lm) =
          2 * (‖P.perp‖ ^ 2 / (2 * P.minus) - kp) * (P.minus - k.minus) - ‖P.perp - k.perp‖ ^ 2 := by
        have s1 : (u.propMom b Lm).plus = ‖P.perp‖ ^ 2 / (2 * P.minus) - kp := by
          rw [hPmin, hPperp, ← b1, m1, g1]; ring
        have s2 : (u.propMom b Lm).minus = P.minus - k.minus := by
          rw [hPmin, ← b2, m2, g2']; ring
        have s3 : (u.propMom b Lm).perp = P.perp - k.perp := by
          rw [hPperp, ← b3, m3, g3, add_sub_cancel_right]
        simp only [LC.dot, real_inner_self_eq_norm_sq, s1, s2, s3]
        ring
      rw [dk, ds] at q1
      have hN : ((12 : ℂ) ^ 4 * 32 ^ 2) ≠ 0 := by norm_num
      refine mul_left_cancel₀ hN (q1.trans ?_)
      rw [mul_comm ((((2 * (‖P.perp‖ ^ 2 / (2 * P.minus) - kp) * (P.minus - k.minus) -
            ‖P.perp - k.perp‖ ^ 2 : ℝ) : ℂ) + (ς * η : ℝ) * I))]
      generalize ((((2 * kp * k.minus - ‖k.perp‖ ^ 2 : ℝ) : ℂ) + (ς * η : ℝ) * I) *
          (((2 * (‖P.perp‖ ^ 2 / (2 * P.minus) - kp) * (P.minus - k.minus) -
            ‖P.perp - k.perp‖ ^ 2 : ℝ) : ℂ) + (ς * η : ℝ) * I)) = D
      ring)
  have hJ : cutJacMinus t ℓ = 1 := by
    haveI : Subsingleton (Fin (cutReps (Γ := Γ)).length) := ⟨hsub⟩
    have hhc : hardCutOf t = some ⟨0, R.length_pos⟩ := by
      rw [hardCutOf, E.hard]; exact hcut
    rw [cutJacMinus, R.det_eq, habse, Fintype.prod_subsingleton _ ⟨0, R.length_pos⟩, hhc]
    simp
  have hone : cutJacMinus t ℓ * (Real.pi / Pm) * P.minus / (Real.pi * |(t.route.loopCoeff g jg : ℝ)|) = 1 := by
    rw [hJ, habsg, hPmin]
    have := hPm0.ne'
    have := Real.pi_ne_zero
    field_simp
  rw [hone, Complex.ofReal_one, mul_one] at key
  exact key

/-- **[P5.V.d2] `T_{T}Γ` on the cut with the loop left**, residue rules of [GE.E27s]. -/
theorem tendsto_termEvalAt_target_left (S : StruckGraph Γ f T p q x y a b c g l r) (hD : Γ.IsDIS)
    (t : Term Γ) {jg jt : Fin Γ.g.loops} (E : TargetTerm t T a b c g l r jt)
    (B : StruckBasis t.route a g jg jt) (ra : t.res a = some .prop) (rb : t.res b = some (.num g))
    (rc : t.res c = some .cut) (sx : Γ.side x = true) (sp : Γ.side p = true) (sq : Γ.side q = true)
    (sy : Γ.side y = false) (ℓ : LoopMomenta Γ) :
    let L := (hardMapMinus t 0 0 ℓ 0).1
    let P := t.factorTerm.propMom a L
    let k := t.factorTerm.propMom g L
    0 < k.minus → k.minus < P.minus → LF.struckRel P.minus k.minus P.perp k.perp ≠ 0 →
    Tendsto (fun η => termEvalAt t ℓ η) (𝓝[>] 0) (𝓝 (struckC Γ *
      (2 * LF.struckVirtK (struckPhiP t L 0 T x y a c l r (DiracModel4.γ (cvec ⟨0, k.minus, k.perp⟩)))
          (struckPhiP t L 0 T x y a c l r (DiracModel4.γ (cvec ⟨1, 0, 0⟩)))
          P.minus k.minus P.perp k.perp
          (if 0 < (t.route.loopCoeff g jg : ℝ) then LF.struckLoopPlus P.minus k.minus P.perp k.perp
            else ‖k.perp‖ ^ 2 / (2 * k.minus))))) := by
  intro L P k h0 h1 hd
  have hca : t.route.loopCoeff c = t.route.loopCoeff a ∧ t.route.qCoeff c = t.route.qCoeff a :=
    ⟨funext (S.coeffs t.route).2.2.1, (S.coeffs t.route).2.2.2⟩
  have R := B.route S hca.1 (S.cutReps_left sx sp sq sy)
  have key := (tendsto_termEvalAt_target_of_insertion S hD t E B sx sy R E.lc hca ℓ
    (2 * I * (4 * Real.pi) ^ 2) (ς := 1) (.inl rfl) (by
      intro η L
      rw [struckInsertion_left S t.factorTerm L η (by exact E.ins) (by exact ra) (by exact rb)
        (by exact rc) sx sp sq sy]
      congr 3 <;> · push_cast; ring) h0 h1 hd).2
  simp only [one_mul] at key
  convert key using 2
  rw [struckC]
  push_cast
  linear_combination ((2 * Real.pi : ℂ) ^ (4 * Γ.g.loops))⁻¹ * (2 * (4 * Real.pi) ^ 2 / (12 ^ 4 * 32 ^ 2)) *
    (LF.struckVirtK (struckPhiP t L 0 T x y a c l r (DiracModel4.γ (cvec ⟨0, k.minus, k.perp⟩)))
          (struckPhiP t L 0 T x y a c l r (DiracModel4.γ (cvec ⟨1, 0, 0⟩)))
          P.minus k.minus P.perp k.perp
          (if 0 < (t.route.loopCoeff g jg : ℝ) then LF.struckLoopPlus P.minus k.minus P.perp k.perp
            else ‖k.perp‖ ^ 2 / (2 * k.minus))) * I_sq

/-- **[P5.V.d2] `T_{T}Γ` on the cut with the loop right**, residue rules of [GE.E27s]. -/
theorem tendsto_termEvalAt_target_right (S : StruckGraph Γ f T p q x y a b c g l r) (hD : Γ.IsDIS)
    (t : Term Γ) {jg jt : Fin Γ.g.loops} (E : TargetTerm t T a b c g l r jt)
    (B : StruckBasis t.route a g jg jt) (ra : t.res a = some .cut) (rb : t.res b = some (.num g))
    (rc : t.res c = some .prop) (sx : Γ.side x = true) (sp : Γ.side p = false) (sq : Γ.side q = false)
    (sy : Γ.side y = false) (ℓ : LoopMomenta Γ) :
    let L := (hardMapMinus t 0 0 ℓ 0).1
    let P := t.factorTerm.propMom a L
    let k := t.factorTerm.propMom g L
    0 < k.minus → k.minus < P.minus → LF.struckRel P.minus k.minus P.perp k.perp ≠ 0 →
    Tendsto (fun η => termEvalAt t ℓ η) (𝓝[>] 0) (𝓝 (struckC Γ *
      (2 * LF.struckVirtK (struckPhiP t L 0 T x y a c l r (DiracModel4.γ (cvec ⟨0, k.minus, k.perp⟩)))
          (struckPhiP t L 0 T x y a c l r (DiracModel4.γ (cvec ⟨1, 0, 0⟩)))
          P.minus k.minus P.perp k.perp
          (if 0 < -(t.route.loopCoeff g jg : ℝ) then LF.struckLoopPlus P.minus k.minus P.perp k.perp
            else ‖k.perp‖ ^ 2 / (2 * k.minus))))) := by
  intro L P k h0 h1 hd
  have R := B.route S (e := a) rfl (S.cutReps_right sx sp sq sy)
  have key := (tendsto_termEvalAt_target_of_insertion S hD t E B sx sy R E.la ⟨rfl, rfl⟩ ℓ
    (-(2 * I) * (4 * Real.pi) ^ 2) (ς := -1) (.inr rfl) (by
      intro η L
      rw [struckInsertion_right S t.factorTerm L η (by exact E.ins) (by exact ra) (by exact rb)
        (by exact rc) sx sp sq sy]
      congr 3 <;> · push_cast; ring) h0 h1 hd).2
  simp only [neg_one_mul] at key
  convert key using 2
  rw [struckC]
  push_cast
  linear_combination ((2 * Real.pi : ℂ) ^ (4 * Γ.g.loops))⁻¹ * (2 * (4 * Real.pi) ^ 2 / (12 ^ 4 * 32 ^ 2)) *
    (LF.struckVirtK (struckPhiP t L 0 T x y a c l r (DiracModel4.γ (cvec ⟨0, k.minus, k.perp⟩)))
          (struckPhiP t L 0 T x y a c l r (DiracModel4.γ (cvec ⟨1, 0, 0⟩)))
          P.minus k.minus P.perp k.perp
          (if 0 < -(t.route.loopCoeff g jg : ℝ) then LF.struckLoopPlus P.minus k.minus P.perp k.perp
            else ‖k.perp‖ ^ 2 / (2 * k.minus))) * I_sq

end GE

end DISFact
