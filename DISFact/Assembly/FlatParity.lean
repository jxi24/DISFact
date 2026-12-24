import DISFact.Assembly.RoutePreint

/-!
# [P4.h11.c1.p] Reversing the regulated direction

The `r = 2` pipeline [N.E2] keeps only words with an even number of `l̸_T`. So a flat line and the line
with `l̸_T → −l̸_T` have the same Dirac matrix [GE.E24g]: the sign of the regulated direction [GE.E21] does
not matter.
-/

namespace DISFact

namespace GE

variable {nf : ℕ} {Γ : CutGraph nf}

/-- **[P4.h11.c1.p1]** `l̸_T → −l̸_T` in one term of a flat line. -/
noncomputable def ltFlip {V : Type*} (t : Chain.FTerm V) : Chain.FTerm V :=
  ((-1) ^ Chain.ltCount t.2 * t.1, t.2)

/-- **[P4.h11.c1.p2]** `l̸_T → −l̸_T` in a flat line. -/
noncomputable def flipLT {V : Type*} (ts : List (Chain.FTerm V)) : List (Chain.FTerm V) :=
  ts.map ltFlip

/-- **[P4.h11.c1.p3]** The number of `l̸_T` is additive. -/
theorem ltCount_append {V : Type*} (a b : List (Chain.Atom V)) :
    Chain.ltCount (a ++ b) = Chain.ltCount a + Chain.ltCount b := by
  simp [Chain.ltCount]

/-- **[P4.h11.c1.p4]** The unit line has no `l̸_T`. -/
theorem flipLT_fone {V : Type*} : flipLT (fone : List (Chain.FTerm V)) = fone := by
  simp [flipLT, fone, ltFlip, Chain.ltCount]

/-- **[P4.h11.c1.p4]** The reversal of a sum of lines. -/
theorem flipLT_append {V : Type*} (a b : List (Chain.FTerm V)) :
    flipLT (a ++ b) = flipLT a ++ flipLT b := List.map_append

/-- **[P4.h11.c1.p4]** The reversal of a multiple of a line. -/
theorem flipLT_fsmul {V : Type*} (c : ℂ) (a : List (Chain.FTerm V)) :
    flipLT (fsmul c a) = fsmul c (flipLT a) := by
  simp only [flipLT, fsmul, List.map_map]
  refine List.map_congr_left fun t _ => Prod.ext ?_ rfl
  simp only [Function.comp_apply, ltFlip]
  ring

/-- **[P4.h11.c1.p4]** The reversal of a product of lines. -/
theorem flipLT_fmul {V : Type*} (a b : List (Chain.FTerm V)) :
    flipLT (fmul a b) = fmul (flipLT a) (flipLT b) := by
  simp only [flipLT, fmul, List.map_flatMap, List.flatMap_map, List.map_map]
  congr 1
  funext t
  refine List.map_congr_left fun u _ => Prod.ext ?_ rfl
  simp only [Function.comp_apply, ltFlip, ltCount_append, pow_add]
  ring

/-- **[P4.h11.c1.p4]** The reversal of an ordered product of lines. -/
theorem flipLT_foldr {V : Type*} (E : List (List (Chain.FTerm V))) :
    flipLT (E.foldr fmul fone) = (E.map flipLT).foldr fmul fone := by
  induction E with
  | nil => exact flipLT_fone
  | cons a E ih => rw [List.foldr_cons, flipLT_fmul, ih, List.map_cons, List.foldr_cons]

/-- **[P4.h11.c1.p5]** The extra-dimensional average [N.E1] of a term does not see the sign of `l̸_T`. -/
theorem cdrTermEps_ltFlip {V : Type*} (n nb e₁ e₂ : V) (d : ℂ) (t : Chain.FTerm V) :
    Chain.cdrTermEps n nb e₁ e₂ d (ltFlip t) = Chain.cdrTermEps n nb e₁ e₂ d t := by
  unfold Chain.cdrTermEps
  by_cases h0 : Chain.ltCount t.2 = 0
  · have h : ltFlip t = t := Prod.ext (by simp [ltFlip, h0]) rfl
    rw [h]
  · by_cases h1 : Chain.ltCount t.2 % 2 = 1
    · simp only [ltFlip, h0, h1, ↓reduceIte]
    · by_cases h2 : Chain.ltCount t.2 = 2
      · have h : ltFlip t = t := Prod.ext (by simp [ltFlip, h2]) rfl
        rw [h]
      · simp only [ltFlip, h0, h1, h2, ↓reduceIte]

/-- **[P4.h11.c1.p6] The Dirac matrix [GE.E24g] of a flat line in the `r = 2` scheme does not see the sign
of `l̸_T`.** -/
theorem flatMatD_flipLT (H H' : HardSplit Γ) (hx : H.extra = true) (hx' : H'.extra = true)
    (hl : H'.lsq = H.lsq) (d : ℂ) (ts : List (Chain.FTerm (Fin 4 → ℂ))) :
    flatMatD H' d (flipLT ts) = flatMatD H d ts := by
  have hf : (flipLT ts).filter (fun t => decide (t.1 ≠ 0)) =
      flipLT (ts.filter fun t => decide (t.1 ≠ 0)) := by
    unfold flipLT
    rw [List.filter_map]
    refine congrArg (List.map ltFlip) (List.filter_congr fun t _ => ?_)
    simp [ltFlip]
  have hm : ∀ l : List (Chain.FTerm (Fin 4 → ℂ)),
      (flipLT l).mapM (Chain.cdrTermEps Chain.FourD.nP Chain.FourD.nM Chain.FourD.e1 Chain.FourD.e2 d) =
        l.mapM (Chain.cdrTermEps Chain.FourD.nP Chain.FourD.nM Chain.FourD.e1 Chain.FourD.e2 d) := by
    intro l
    induction l with
    | nil => rfl
    | cons a l ih =>
      rw [flipLT, List.map_cons, List.mapM_cons, List.mapM_cons, cdrTermEps_ltFlip]
      rw [flipLT] at ih
      rw [ih]
  unfold flatMatD
  simp only [hx, hx', hl, ↓reduceIte, hf]
  unfold Chain.uncrossSplitEps
  rw [hm]

/-- **[P4.h11.c1.p7]** The regulated coefficient [GE.E21a] is odd in the direction. -/
theorem ltCoeff_neg_dir (t : Term Γ) (dir : Fin Γ.g.loops → ℤ) (h : Fin Γ.g.nH) :
    ltCoeff t (-dir) h = -ltCoeff t dir h := by
  simp only [ltCoeff, Term.propMom, lineMomentum, lcAdd, zlin, lcZsmul, MomSub.apply, CompScale.apply,
    PiLp.add_apply, Pi.neg_apply, Int.cast_neg, neg_smul, smul_neg, Finset.sum_neg_distrib,
    smul_zero, Finset.sum_const_zero, PiLp.neg_apply, PiLp.zero_apply]
  push_cast
  ring

/-- **[P4.h11.c1.p8]** Slashed line momenta [GE.E21b] at the reversed direction. -/
theorem momLine_neg_dir (t : Term Γ) (H : HardSplit Γ) (h : Fin Γ.g.nH) (v : LC) :
    momLine t ⟨-H.dir, H.loops, H.lsq, H.extra⟩ h v = flipLT (momLine t H h v) := by
  simp [momLine, flipLT, ltFlip, Chain.ltCount, Chain.Atom.isLT, ltCoeff_neg_dir]

/-- **[P4.h11.c1.p9]** Squared line momenta [GE.E21c] are even in the direction. -/
theorem sqD_neg_dir (t : Term Γ) (H : HardSplit Γ) (h : Fin Γ.g.nH) :
    sqD t ⟨-H.dir, H.loops, H.lsq, H.extra⟩ h = sqD t H h := by
  simp only [sqD, ltCoeff_neg_dir, neg_sq]

/-- **[P4.h11.c1.p10]** Dirac insertions carry no `l̸_T`. -/
theorem flipLT_matLine (M : Matrix (Fin 4) (Fin 4) ℂ) : flipLT (matLine M) = matLine M := by
  classical
  have h0 : ∀ l : List (Fin 4),
      Chain.ltCount (l.map fun μ => (Chain.Atom.vec (Pi.single μ 1) : Chain.Atom (Fin 4 → ℂ))) = 0 := by
    intro l
    unfold Chain.ltCount
    rw [List.countP_eq_zero]
    intro a ha
    obtain ⟨μ, -, rfl⟩ := List.mem_map.1 ha
    exact Bool.false_ne_true
  unfold matLine
  split_ifs
  · exact flipLT_fone
  · unfold flipLT
    rw [List.map_ofFn]
    congr 1
    funext I
    refine Prod.ext ?_ rfl
    simp [ltFlip, h0]

set_option maxHeartbeats 800000 in
/-- **[P4.h11.c1.p11]** Quark lines [GE.E22] at the reversed direction. -/
theorem quarkLineD_neg_dir (t : Term Γ) (H : HardSplit Γ) (η : ℝ) (ho : Fin Γ.g.nH) :
    quarkLineD t ⟨-H.dir, H.loops, H.lsq, H.extra⟩ η ho = flipLT (quarkLineD t H η ho) := by
  unfold quarkLineD
  dsimp only
  rw [flipLT_fmul, flipLT_fmul, flipLT_matLine, flipLT_matLine]
  refine congrArg _ (congrArg (fun x => fmul x _) ?_)
  generalize t.res ho = r
  split_ifs
  · exact flipLT_fone.symm
  all_goals
    rcases r with _ | (_ | _ | _) <;>
      simp only [momLine_neg_dir, sqD_neg_dir, flipLT_fsmul, flipLT_fone]

/-- **[P4.h11.c1.p12]** Label counts do not see the reversal [GE.E24z3]. -/
theorem labelsPaired_flipLT (ts : List (Chain.FTerm (Fin 4 → ℂ))) :
    labelsPaired (flipLT ts) = labelsPaired ts := by
  simp only [labelsPaired, flipLT, List.all_map]
  rfl

end GE

end DISFact
