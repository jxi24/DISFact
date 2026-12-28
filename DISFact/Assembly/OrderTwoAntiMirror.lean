import DISFact.Assembly.OrderTwoLadderNestClass
import DISFact.Assembly.HardKernelAntiValue
import DISFact.Assembly.UVVertexAntiLeft

/-!
# [P4.h13.anti.r] Region terms of a reversed graph, general part

A term on `Γ` with the target `T' = C T C` [R.15a.3.p2.v142b], read on the reversed graph [P4.h13.a1] with the target `T`. The target conditions
[H3], the bare tree PDF, the value [GE.E30] and the approximators [RG.11.d8] pass from one to the other. What is left for each graph is the
equality of the two pre-integrands [GE.E26].
-/

namespace DISFact.GE

open Complex MeasureTheory Filter Topology

variable {nf : ℕ} {Γ : CutGraph nf}

/-- **[P4.h13.anti.r.d1]** A pair projection [GE.11d], read on the reversed graph. -/
def revPair : PairProj Γ → PairProj Γ.rev
  | .quark a b => .quark a b
  | .gluon a b => .gluon a b

/-- **[P4.h13.anti.r.d2]** A UV entry [GE.11f], read on the reversed graph. -/
def revUV (u : UVSub Γ) : UVSub Γ.rev := ⟨u.loop, u.kind⟩

/-- **[P4.h13.anti.r.d3]** A term, read on the reversed graph with the target `T`. The PDF counterterm and the residue rules are dropped. -/
def revTerm (T : TargetSubgraph nf) (t : Term Γ) : Term Γ.rev where
  kin := { t.kin with T := T }
  route := revRouting t.route
  vsub := t.vsub
  lsub := t.lsub
  ins := t.ins
  gnum := t.gnum
  pdfCt := none
  pairProj := t.pairProj.map revPair
  uvSub := t.uvSub.map revUV
  blobMap := t.blobMap
  hardPlus := t.hardPlus
  leadingPower := t.leadingPower

/-- **[P4.h13.anti.r.v1]** The solve loops [GE.E14g] agree. -/
theorem solveLoops_revTerm (T : TargetSubgraph nf) (t : Term Γ) : solveLoops (revTerm T t) = solveLoops t := by
  have he : eikCoord (revTerm T t).route = eikCoord t.route := funext (eikCoord_rev t.route)
  have hc : coordLoop (revTerm T t) = coordLoop t := by
    funext h
    unfold coordLoop
    rw [he]
    rfl
  have hs : solveStep (revTerm T t) = solveStep t := by
    funext a b h
    unfold solveStep
    rw [hc, he]
    delta solveStep.match_1
    rfl
  have hr := cutReps_rev (Γ := Γ)
  unfold solveLoops solveLoopsGreedy solveCands solveMat
  rw [hs, hc, he]
  delta solveStep.match_1
  generalize cutReps (Γ := Γ.rev) = C at hr ⊢
  subst hr
  rfl

section Aux

/-! ### The blob form [GE.E29l] as a function of data without species -/

/-- **[P4.h13.anti.r.d4]** What [GE.E29l] reads of a term with `L` loops and `N` half-edges, apart from the pre-integrand. The flag of `tg` and `q`
selects the factor term [GE.12.h1]. -/
structure EvData (L N : ℕ) where
  /-- cut lines, solve loops, eikonal test, target loops -/
  C : List (Fin N)
  S : List (Fin L)
  E : Fin L → Bool
  tl : Fin L → Bool
  /-- on-shell loop, loop coefficients, plus coefficients, coefficients of the regulated direction -/
  hp : Option (Fin L)
  lc : Fin N → Fin L → ℤ
  pc : Fin L → Fin N → ℝ
  ltc : (Fin L → ℤ) → Fin N → ℂ
  /-- on-shell minus components, photon momentum, line momenta, momenta of the factor term -/
  tg : Bool → (Fin L → ℤ) → ℝ → (Fin L → LC) → Fin N → ℝ
  q : Bool → LC
  lm : LC → Fin N → (Fin L → LC) → LC
  pm : Fin N → (Fin L → LC) → LC

namespace EvData

variable {L N : ℕ} (X : EvData L N)

/-- **[P4.h13.anti.r.d5]** [GE.E14n]. -/
noncomputable def cut (k : Fin L) : Option (Fin X.C.length) :=
  open Classical in
  match (List.finRange X.C.length).filter (fun i => decide (X.pc k (X.C.get i) ≠ 0)) with
  | [i] => if (List.finRange X.C.length).all (fun i' => i' == i || X.lc (X.C.get i') k == 0) then some i else none
  | _ => none

/-- **[P4.h13.anti.r.d5]** [GE.E14q]. -/
noncomputable def cutOf : Option (Fin X.C.length) := X.hp.bind X.cut

/-- **[P4.h13.anti.r.d5]** The lines that read the factor term in [GE.E14u]. -/
noncomputable def sel (i : Fin X.C.length) : Bool := X.cutOf.elim false fun i' => !decide (i = i')

/-- **[P4.h13.anti.r.d6]** [GE.E14h]. -/
noncomputable def mat : Matrix (Fin X.C.length) (Fin X.C.length) ℝ :=
  fun i i' => (X.S[(i' : ℕ)]?).elim 0 fun j => (X.lc (X.C.get i) j : ℝ)

/-- **[P4.h13.anti.r.d7]** [GE.E14i]. -/
noncomputable def free (ℓ : Fin L → LF.Momentum) (m : {j : Fin L // X.S.contains j = false} → ℝ) : Fin L → LC :=
  fun j => ⟨(ℓ j).1, if h : X.S.contains j = true then 0 else m ⟨j, by simpa using h⟩, (ℓ j).2⟩

/-- **[P4.h13.anti.r.d8]** [GE.E14c]. -/
noncomputable def asm (dir : Fin L → ℤ) (lsq : ℝ) (ℓ : Fin L → LF.Momentum) (m : {j : Fin L // X.S.contains j = false} → ℝ) :
    Fin L → LC :=
  fun j => ⟨(ℓ j).1,
    if h : X.S.contains j = true then
      (if hi : X.S.idxOf j < X.C.length then
        Matrix.mulVec X.mat⁻¹ (fun i => X.tg (X.sel i) dir lsq (X.free ℓ m) (X.C.get i) -
          (X.lm (X.q (X.sel i)) (X.C.get i) (X.free ℓ m)).minus) ⟨_, hi⟩ else 0)
    else m ⟨j, by simpa using h⟩, (ℓ j).2⟩

/-- **[P4.h13.anti.r.d9]** [GE.E29k] at the hard cut line `i` of the loop `k`. -/
noncomputable def mapAt (dir : Fin L → ℤ) (lsq : ℝ) (ℓ : Fin L → LF.Momentum) (M : Fin L → LC) (k : Fin L) (i : Fin X.C.length) :
    (Fin L → LC) × ℝ :=
  let h := X.C.get i
  let p0 := X.pm h (Function.update M k ⟨0, (ℓ k).1, (ℓ k).2⟩)
  let α := X.pc k h
  let khat : ℝ := ((‖p0.perp‖ ^ 2 - (X.ltc dir h).re ^ 2 * lsq) / (2 * p0.minus) - p0.plus) / α
  (Function.update M k ⟨khat, (ℓ k).1, (ℓ k).2⟩,
    if X.S.contains k then
      |(X.lc h k : ℝ)| * Real.pi * (if 0 < p0.minus then 1 else 0) / (|α| * |p0.minus|)
    else 0)

/-- **[P4.h13.anti.r.d9]** [GE.E29k]. -/
noncomputable def map (dir : Fin L → ℤ) (lsq : ℝ) (ℓ : Fin L → LF.Momentum) (m : {j : Fin L // X.S.contains j = false} → ℝ) :
    (Fin L → LC) × ℝ :=
  X.hp.elim (X.asm dir lsq ℓ m, 1) fun k => (X.cut k).elim (X.asm dir lsq ℓ m, 0) fun i =>
    X.mapAt dir lsq ℓ (X.asm dir lsq ℓ m) k i

/-- **[P4.h13.anti.r.d10]** [GE.E29l] for the pre-integrand `g`. -/
noncomputable def blob (g : (Fin L → LC) → ℂ) (hard : Bool) (dir : Fin L → ℤ) (lsq : ℝ) (ℓ : Fin L → LF.Momentum) (ε : ℂ) : ℂ :=
  ((2 * Real.pi : ℂ) ^ (4 * L))⁻¹ * (if hard then (2 * Real.pi : ℂ) ^ (2 * ε) else 1) *
    (((∏ i, if X.cutOf = some i then 1 else LF.cutFactor (X.lm (X.q (X.sel i)) (X.C.get i)
      (fun j => ⟨(ℓ j).1, 0, (ℓ j).2⟩)).plus) * |X.mat.det|⁻¹ : ℝ) : ℂ) *
    LF.minusValue (fun j : {j : Fin L // X.S.contains j = false} => !X.tl j.1 && !X.E j.1) fun m =>
      ((X.map dir lsq ℓ m).2 : ℂ) * g (X.map dir lsq ℓ m).1

/-- **[P4.h13.anti.r.d10]** The condition [GE.E14v]. -/
def hasLT (c : Fin L → ℤ) : Prop := ∃ i, X.cutOf = some i ∧ X.ltc c (X.C.get i) ≠ 0

end EvData

/-- **[P4.h13.anti.r.d11]** The data [P4.h13.anti.r.d4] of a term. -/
noncomputable def evData (t : Term Γ) : EvData Γ.g.loops Γ.g.nH where
  C := cutReps (Γ := Γ)
  S := solveLoops t
  E := eikCoord t.route
  tl := tgtLoop t
  hp := t.hardPlus
  lc := t.route.loopCoeff
  pc := plusCoeff t
  ltc := ltCoeff t
  tg b := cutTarget { t with kin := cond b t.factorTerm.kin t.kin }
  q b := (cond b t.factorTerm.kin t.kin).q
  lm := lineMomentum t.route
  pm := t.factorTerm.propMom

/-- **[P4.h13.anti.r.v2a]** The hard cut line [GE.E14n]. -/
theorem hardCut_eq (t : Term Γ) : hardCut t = (evData t).cut := by
  funext k
  unfold hardCut EvData.cut
  dsimp only [evData]
  generalize h1 : List.filter _ _ = l
  generalize h2 : List.filter _ _ = l'
  obtain rfl : l = l' := h1.symm.trans h2
  clear h1 h2
  rcases l with _ | ⟨i, _ | ⟨i', l⟩⟩ <;> rfl

/-- **[P4.h13.anti.r.v2a]** The hard cut line [GE.E14q]. -/
theorem hardCutOf_eq (t : Term Γ) : hardCutOf t = (evData t).cutOf := by
  unfold hardCutOf
  rw [hardCut_eq]
  rfl

/-- **[P4.h13.anti.r.v2b]** The term read by a cut line [GE.E14u]. -/
theorem cutTerm_eq (t : Term Γ) (i : Fin (cutReps (Γ := Γ)).length) :
    cutTerm t i = { t with kin := cond ((evData t).sel i) t.factorTerm.kin t.kin } := by
  unfold cutTerm EvData.sel
  rw [hardCutOf_eq]
  cases (evData t).cutOf with
  | none => rfl
  | some i' =>
    have key : ∀ (n : ℕ) (a b : Fin n) (x y : Kin nf), (if a = b then x else y) = cond (!decide (a = b)) y x := by
      intro n a b x y
      by_cases h : a = b <;> simp [h]
    exact congrArg (fun K : Kin nf => { t with kin := K }) (key _ i i' _ _)

/-- **[P4.h13.anti.r.v2c]** The cut matrix [GE.E14h]. -/
theorem cutMat_eq (t : Term Γ) : cutMat t = (evData t).mat := by
  funext i i'
  unfold cutMat EvData.mat
  change _ = ((solveLoops t)[(i' : ℕ)]?).elim 0 _
  cases (solveLoops t)[(i' : ℕ)]? <;> rfl

/-- **[P4.h13.anti.r.v2d]** The loop momenta [GE.E14c]. -/
theorem assembleD_eq (t : Term Γ) (dir : Fin Γ.g.loops → ℤ) (lsq : ℝ) (ℓ : LoopMomenta Γ) (m : FreeLoop t → ℝ) :
    assembleD t dir lsq ℓ m = (evData t).asm dir lsq ℓ m := by
  have h : cutSolve t dir lsq ℓ m = Matrix.mulVec (evData t).mat⁻¹ (fun i =>
      (evData t).tg ((evData t).sel i) dir lsq ((evData t).free ℓ m) ((evData t).C.get i) -
          ((evData t).lm ((evData t).q ((evData t).sel i)) ((evData t).C.get i) ((evData t).free ℓ m)).minus) := by
    unfold cutSolve
    rw [cutMat_eq]
    simp only [cutTerm_eq]
    rfl
  unfold assembleD
  rw [h]
  rfl

/-- **[P4.h13.anti.r.v2e]** The momenta and the factor [GE.E29k]. -/
theorem hardMapBlob_eq (t : Term Γ) (dir : Fin Γ.g.loops → ℤ) (lsq : ℝ) (ℓ : LoopMomenta Γ) (m : FreeLoop t → ℝ) :
    hardMapBlob t dir lsq ℓ m = (evData t).map dir lsq ℓ m := by
  unfold hardMapBlob EvData.map
  rw [assembleD_eq, hardCut_eq]
  change _ = t.hardPlus.elim _ _
  cases t.hardPlus with
  | none => rfl
  | some k =>
    dsimp only [Option.elim_some]
    cases (evData t).cut k <;> rfl

/-- **[P4.h13.anti.r.v2] [GE.E29l]** as a function of the data. -/
theorem termEvalDBlobAt_eq (t : Term Γ) (hard : Bool) (dir : Fin Γ.g.loops → ℤ) (lsq : ℝ) (ℓ : LoopMomenta Γ) (η : ℝ) (ε : ℂ) :
    termEvalDBlobAt t hard dir lsq ℓ η ε =
      (evData t).blob (fun L => preIntegrandD t ⟨dir, L, lsq, true⟩ η (4 - 2 * ε)) hard dir lsq ℓ ε := by
  unfold termEvalDBlobAt cutJac
  rw [hardCutOf_eq, cutMat_eq]
  simp only [cutTerm_eq, hardMapBlob_eq]
  rfl

/-- **[P4.h13.anti.r.v3] The data** of a term and of its reversal agree. -/
theorem evData_revTerm {T : TargetSubgraph nf} {t : Term Γ} (hT : t.kin.T = cjTarget T) : evData (revTerm T t) = evData t := by
  obtain ⟨⟨c1, c2, c3, T', c5, c6, c7, c8, c9, c10⟩, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12⟩ := t
  obtain rfl : T' = cjTarget T := hT
  generalize ht : (⟨⟨c1, c2, c3, cjTarget T, c5, c6, c7, c8, c9, c10⟩, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12⟩ : Term Γ) = t
  have hS := solveLoops_revTerm T t
  have hE : eikCoord (revTerm T t).route = eikCoord t.route := funext (eikCoord_rev t.route)
  have hC := cutReps_rev (Γ := Γ)
  have hqq : (evData (revTerm T t)).q = (evData t).q := by
    subst ht
    funext b
    cases b <;> rfl
  have htg : (evData (revTerm T t)).tg = (evData t).tg := by
    subst ht
    funext b dir lsq M h
    cases b <;> rfl
  have key : ∀ (C C' : List (Fin Γ.g.nH)) (S S' : List (Fin Γ.g.loops)) (E E' : Fin Γ.g.loops → Bool) (a b c d e)
      (g g' : Bool → (Fin Γ.g.loops → ℤ) → ℝ → (Fin Γ.g.loops → LC) → Fin Γ.g.nH → ℝ) (h h' : Bool → LC) (i j),
      C = C' → S = S' → E = E' → g = g' → h = h' →
      (⟨C, S, E, a, b, c, d, e, g, h, i, j⟩ : EvData Γ.g.loops Γ.g.nH) = ⟨C', S', E', a, b, c, d, e, g', h', i, j⟩ := by
    rintro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl
    rfl
  subst ht
  set t : Term Γ := ⟨⟨c1, c2, c3, cjTarget T, c5, c6, c7, c8, c9, c10⟩, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12⟩ with htd
  exact key _ _ _ _ _ _ (tgtLoop t) t.hardPlus t.route.loopCoeff (plusCoeff t) (ltCoeff t) (evData (revTerm T t)).tg (evData t).tg
    (evData (revTerm T t)).q (evData t).q (lineMomentum t.route) t.factorTerm.propMom hC hS hE htg hqq

end Aux

/-- **[P4.h13.anti.r.v3a]** The continuation [P0.d40] sees only `Re ε < 0`. -/
theorem limCont_congr_neg {v w : ℝ → ℂ → ℂ} (h : ∀ z : ℂ, z.re < 0 → ∀ η, v η z = w η z) : DR.limCont v = DR.limCont w := by
  have he : DR.IsLimCont v = DR.IsLimCont w := funext₂ fun G r => propext <|
    and_congr_right fun _ => forall₂_congr fun z _ => forall_congr' fun hz => by
      rw [show (fun η => v η z) = fun η => w η z from funext (h z hz)]
  funext ε
  unfold DR.limCont
  rw [he]

section Value

variable {T : TargetSubgraph nf} {t : Term Γ} (hT : t.kin.T = cjTarget T)

include hT

/-- **[P4.h13.anti.r.v3b]** The blob form [GE.E29l] agrees. -/
theorem termEvalDBlobAt_revTerm {ε : ℂ}
    (h : ∀ H : HardSplit Γ, H.extra = true → ∀ η, preIntegrandD (revTerm T t) (revSplit H) η (4 - 2 * ε) = preIntegrandD t H η (4 - 2 * ε))
    (hard : Bool) (dir : Fin Γ.g.loops → ℤ) (lsq : ℝ) (ℓ : LoopMomenta Γ) (η : ℝ) :
    termEvalDBlobAt (revTerm T t) hard dir lsq ℓ η ε = termEvalDBlobAt t hard dir lsq ℓ η ε := by
  have h' : (fun L => preIntegrandD (revTerm T t) ⟨dir, L, lsq, true⟩ η (4 - 2 * ε)) =
      fun L => preIntegrandD t ⟨dir, L, lsq, true⟩ η (4 - 2 * ε) := funext fun L => h ⟨dir, L, lsq, true⟩ rfl η
  refine (termEvalDBlobAt_eq (revTerm T t) hard dir lsq ℓ η ε).trans (Eq.trans ?_ (termEvalDBlobAt_eq t hard dir lsq ℓ η ε).symm)
  exact congrArg₂ (fun (X : EvData Γ.g.loops Γ.g.nH) g => X.blob g hard dir lsq ℓ ε) (evData_revTerm hT) h'

/-- **[P4.h13.anti.r.v4]** The hard loop's value [GE.E29n] agrees for a term with on-shell hard kinematics and no PDF data. -/
theorem hardValueOne_revTerm (D : DimReg) (hp : t.hardPlus ≠ none) (hpdf : t.kin.pdf = none) {ε : ℂ}
    (h : ∀ H : HardSplit Γ, H.extra = true → ∀ η, preIntegrandD (revTerm T t) (revSplit H) η (4 - 2 * ε) = preIntegrandD t H η (4 - 2 * ε))
    (j : Fin Γ.g.loops) (c : Fin Γ.g.loops → ℤ) (b : {k // k ≠ j} → LF.Momentum) (η : ℝ) :
    hardValueOne D (revTerm T t) j c b η ε = hardValueOne D t j c b η ε := by
  have h1 : pinPlus (revTerm T t) j = none := by unfold pinPlus; rw [show (revTerm T t).kin.pdf = none from hpdf]
  have h2 : pinPlus t j = none := by unfold pinPlus; rw [hpdf]
  have hl0 : ∀ {Δ : CutGraph nf} (u : Term Δ) (c : Fin Δ.g.loops → ℤ), hardCutHasLT u c = (evData u).hasLT c := fun u c => by
    unfold hardCutHasLT
    rw [hardCutOf_eq]
    rfl
  have hl : hardCutHasLT (revTerm T t) c = hardCutHasLT t c :=
    (hl0 (revTerm T t) c).trans ((congrArg (fun X : EvData Γ.g.loops Γ.g.nH => X.hasLT c) (evData_revTerm hT)).trans (hl0 t c).symm)
  obtain ⟨k, hk⟩ := Option.ne_none_iff_exists'.1 hp
  have hk' : (revTerm T t).hardPlus = some k := hk
  unfold hardValueOne
  rw [h1, h2, hk, hk']
  dsimp only
  have hb := fun lsq ℓ => termEvalDBlobAt_revTerm hT h true c lsq ℓ η
  by_cases hc : hardCutHasLT t c
  · rw [ite_eq_left hc, ite_eq_left (hl.symm ▸ hc : hardCutHasLT (revTerm T t) c)]
    refine congrArg (fun F : ℝ → ℂ => ∫ lp : ℝ, F lp) (funext fun lp => ?_)
    exact congrArg (fun F : EuclideanSpace ℝ (Fin 2) → ℝ → ℂ => DR.lebesgueDR (FR.transverseDim ε) 2 F)
      (funext fun v => funext fun ρ => hb _ _)
  · rw [ite_eq_right hc, ite_eq_right (fun x => hc (hl ▸ x) : ¬ hardCutHasLT (revTerm T t) c)]
    refine congrArg (fun F : ℝ → ℂ => ∫ lp : ℝ, F lp) (funext fun lp => ?_)
    exact congrArg (fun F : EuclideanSpace ℝ (Fin 2) → ℝ → ℂ => D.integral (FR.transverseDim ε) 2 F)
      (funext fun v => funext fun ρ => hb _ _)

/-- **[P4.h13.anti.r.v5] The bare value [GE.E30]** of a term with one hard direction and of its reversal agree if the pre-integrands do. -/
theorem termEvalDBare_revTerm (D : DimReg) (hct : t.pdfCt = none) (hon : onShellInsertion t = false) (hp : t.hardPlus ≠ none)
    (hpdf : t.kin.pdf = none) (hsh : hardShape t.route ≠ .tree)
    (h : ∀ H : HardSplit Γ, H.extra = true → ∀ η (z : ℂ), z.re < 0 →
      preIntegrandD (revTerm T t) (revSplit H) η (4 - 2 * z) = preIntegrandD t H η (4 - 2 * z)) (ε : ℂ) :
    termEvalDBare D (revTerm T t) ε = termEvalDBare D t ε := by
  have hpin : pinPlus (revTerm T t) = pinPlus t := by
    funext k
    unfold pinPlus
    rw [hpdf, show (revTerm T t).kin.pdf = none from hpdf]
  have ho : onShellInsertion (revTerm T t) = false := (onShellInsertion_rev (t := t) (t' := revTerm T t) rfl).trans hon
  have hs : hardShape (revTerm T t).route = hardShape t.route := hardShape_rev t.route
  have hct' : (revTerm T t).pdfCt = none := rfl
  unfold termEvalDBare
  rw [hct, hct', ho, hon, hs, hpin]
  simp only [Option.isSome_none, Bool.or_self, Bool.false_eq_true, ite_false]
  refine congrArg₂ (· * ·) rfl ?_
  cases hc : hardShape t.route with
  | tree => exact absurd hc hsh
  | one j c =>
    dsimp only
    refine congrFun (limCont_congr_neg fun z hz η => ?_) ε
    exact integral_congr_ae (.of_forall fun b => hardValueOne_revTerm hT D hp hpdf (fun H hx η => h H hx η z hz) j c b η)
  | other => rfl

end Value

end DISFact.GE
