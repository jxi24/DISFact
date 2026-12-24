import DISFact.Assembly.RelabelTerm
import DISFact.Assembly.RemainderPieces

/-!
# Evaluator transport along a relabelling, one cut line (V6 step (A) of [R.15a.3.p2] at k = 2)

The plus solve [GE.E15m3], the cut Jacobian and the on-shell hard kinematics of a term read the cut lines only
through the function `Fin n → half-edge` of the cut representatives and the list of solve loops. The
`core…` functions below take these two as arguments. With one cut line both are transported by
[R.15a.3.p2.v49] `Term.unrelabel`, so [GE.E30b], [GE.E30a], [R.15a.d1a] and [R.15a.d1b] are invariant as
soon as the pre-integrand [GE.E26] is. Ladder: `NOTES/blockers/B62.md`, "V6 route".
-/

open MeasureTheory

namespace DISFact

namespace GE

variable {nf : ℕ}

section Core

variable {G : CutGraph nf} {n : ℕ}

/-- **[R.15a.3.p2.v56a]** [GE.E14h] for given cut lines `g` and solve loops `S`. -/
noncomputable def coreMat (t : Term G) (g : Fin n → Fin G.g.nH) (S : List (Fin G.g.loops)) :
    Matrix (Fin n) (Fin n) ℝ :=
  fun i i' => (S[(i' : ℕ)]?).elim 0 fun j => (t.route.loopCoeff (g i) j : ℝ)

/-- **[R.15a.3.p2.v56c]** [GE.E14n] for given cut lines `g`. -/
noncomputable def coreHardCut (t : Term G) (g : Fin n → Fin G.g.nH) (k : Fin G.g.loops) :
    Option (Fin n) :=
  open Classical in
  match (List.finRange n).filter (fun i => decide (plusCoeff t k (g i) ≠ 0)) with
  | [i] =>
    if (List.finRange n).all
        (fun i' => i' == i || t.route.loopCoeff (g i') k == 0) then some i else none
  | _ => none

/-- **[R.15a.3.p2.v56c1]** [GE.E14u] for given cut lines `g`: the term whose photon momentum cut line `i` reads
(B126 (B)). -/
noncomputable def coreCutTerm (t : Term G) (g : Fin n → Fin G.g.nH) (i : Fin n) : Term G :=
  { t with kin := match t.hardPlus.bind (coreHardCut t g) with
      | none => t.kin
      | some i' => if i = i' then t.kin else t.factorTerm.kin }

/-- **[R.15a.3.p2.v56b]** [GE.E15m4] for given cut lines `g` and solve loops `S` (old, before B99 (A):
[GE.E14c]). Old → new (B126 (B)): photon momentum of row `i`, `t.kin.q` → `(coreCutTerm t g i).kin.q`. -/
noncomputable def coreAssemble (t : Term G) (g : Fin n → Fin G.g.nH) (S : List (Fin G.g.loops))
    (dir : Fin G.g.loops → ℤ) (lsq : ℝ) (ℓ : LoopMomenta G)
    (m : {j : Fin G.g.loops // S.contains j = false} → ℝ) : FullLoop G :=
  let L0 : FullLoop G := fun j =>
    ⟨if h : S.contains j = true then 0 else m ⟨j, by simpa using h⟩, (ℓ j).1, (ℓ j).2⟩
  fun j => ⟨if h : S.contains j = true then
      (if hi : S.idxOf j < n then
        Matrix.mulVec (coreMat t g S)⁻¹ (fun i =>
          if t.hardPlus.bind (coreHardCut t g) = some i then 0 else
            cutTargetPlus (coreCutTerm t g i) dir lsq L0 (g i) -
              (lineMomentum t.route (coreCutTerm t g i).kin.q (g i) L0).plus) ⟨_, hi⟩ else 0)
    else m ⟨j, by simpa using h⟩, (ℓ j).1, (ℓ j).2⟩

/-- **[R.15a.3.p2.v56d]** [GE.E15m5] for given cut lines `g` and solve loops `S` (old, before B99 (A):
[GE.E14a]). Old → new (B126 (B)): photon momentum `t.kin.q` → `(coreCutTerm t g i).kin.q`. -/
noncomputable def coreJac (t : Term G) (g : Fin n → Fin G.g.nH) (S : List (Fin G.g.loops))
    (ℓ : LoopMomenta G) : ℝ :=
  (∏ i, if t.hardPlus.bind (coreHardCut t g) = some i then 1 else LF.cutFactor
      (lineMomentum t.route (coreCutTerm t g i).kin.q (g i) (fun j => ⟨0, (ℓ j).1, (ℓ j).2⟩)).minus) *
    |(coreMat t g S).det|⁻¹

/-- **[R.15a.3.p2.v56e]** [GE.E15m6] for given cut lines `g` and solve loops `S` (old, before B99 (A):
[GE.E14m]). -/
noncomputable def coreHardMap (t : Term G) (g : Fin n → Fin G.g.nH) (S : List (Fin G.g.loops))
    (dir : Fin G.g.loops → ℤ) (lsq : ℝ) (ℓ : LoopMomenta G)
    (m : {j : Fin G.g.loops // S.contains j = false} → ℝ) : FullLoop G × ℝ :=
  let L := coreAssemble t g S dir lsq ℓ m
  match t.hardPlus with
  | none => (L, 1)
  | some k =>
    match coreHardCut t g k with
    | none => (L, 0)
    | some i =>
      let h := g i
      let L0 : FullLoop G := Function.update L k ⟨0, (L k).minus, (L k).perp⟩
      let p0 := t.factorTerm.propMom h L0
      let α := plusCoeff t k h
      let khat : ℝ :=
        ((‖p0.perp‖ ^ 2 - (ltCoeff t dir h).re ^ 2 * lsq) / (2 * p0.minus) - p0.plus) / α
      (Function.update L k ⟨khat, (L k).minus, (L k).perp⟩,
        if S.contains k then
          |(t.route.loopCoeff h k : ℝ)| * Real.pi * (if 0 < p0.minus then 1 else 0) /
            (|α| * |p0.minus|)
        else 0)

/-- **[R.15a.3.p2.v56f]** Cut Jacobian times virtual-loop value of a function `F` of the solved
momenta (the common part of [GE.E29] and [GE.E30b]), for given cut lines `g`, solve loops `S` and
damped loops `V`. -/
noncomputable def coreValue (t : Term G) (g : Fin n → Fin G.g.nH) (S : List (Fin G.g.loops))
    (V : Fin G.g.loops → Bool) (dir : Fin G.g.loops → ℤ) (lsq : ℝ) (ℓ : LoopMomenta G)
    (F : FullLoop G → ℂ) : ℂ :=
  (coreJac t g S ℓ : ℂ) *
    LF.minusValue (fun j : {j : Fin G.g.loops // S.contains j = false} => V j.1) fun m =>
      ((coreHardMap t g S dir lsq ℓ m).2 : ℂ) * F (coreHardMap t g S dir lsq ℓ m).1

/-- **[R.15a.3.p2.v56g]** The damped loops [GE.E29g] as a function on all loops. -/
def virtB (t : Term G) (j : Fin G.g.loops) : Bool := !tgtLoop t j && !eikCoord t.route j

/-- **[R.15a.3.p2.v56g0]** [GE.E14h] is [R.15a.3.p2.v56a] at the cut data of the term. -/
theorem cutMat_eq_core (t : Term G) :
    cutMat t = coreMat t (cutReps (Γ := G)).get (solveLoops t) := by
  funext i i'
  unfold cutMat coreMat
  cases (solveLoops t)[(i' : ℕ)]? <;> rfl

/-- **[R.15a.3.p2.v56g2]** [GE.E14n] is [R.15a.3.p2.v56c] at the cut data of the term. -/
theorem hardCut_eq_core (t : Term G) (k : Fin G.g.loops) :
    hardCut t k = coreHardCut t (cutReps (Γ := G)).get k := by
  unfold hardCut coreHardCut
  dsimp only
  generalize List.filter _ _ = F
  rcases F with _ | ⟨i, _ | _⟩ <;> rfl

/-- **[R.15a.3.p2.v56g5]** [GE.E14q] is the hard cut line of [R.15a.3.p2.v56c]. -/
theorem hardCutOf_eq_core (t : Term G) :
    hardCutOf t = t.hardPlus.bind (coreHardCut t (cutReps (Γ := G)).get) :=
  congrArg t.hardPlus.bind (funext (hardCut_eq_core t))

/-- **[R.15a.3.p2.v56g6]** [GE.E14u] is [R.15a.3.p2.v56c1] at the cut data of the term. -/
theorem cutTerm_eq_core (t : Term G) (i : Fin (cutReps (Γ := G)).length) :
    cutTerm t i = coreCutTerm t (cutReps (Γ := G)).get i := by
  unfold cutTerm coreCutTerm
  rw [hardCutOf_eq_core]
  cases t.hardPlus.bind (coreHardCut t (cutReps (Γ := G)).get) <;> rfl

/-- **[R.15a.3.p2.v56g1]** [GE.E15m4] is [R.15a.3.p2.v56b] at the cut data of the term. -/
theorem assembleMinusD_eq_core (t : Term G) (dir : Fin G.g.loops → ℤ) (lsq : ℝ)
    (ℓ : LoopMomenta G) (m : FreeLoop t → ℝ) : assembleMinusD t dir lsq ℓ m =
      coreAssemble t (cutReps (Γ := G)).get (solveLoops t) dir lsq ℓ m := by
  unfold assembleMinusD coreAssemble cutSolvePlus
  simp only [cutMat_eq_core, hardCutOf_eq_core, cutTerm_eq_core]
  rfl

/-- **[R.15a.3.p2.v56g3]** [GE.E15m5] is [R.15a.3.p2.v56d] at the cut data of the term. -/
theorem cutJacMinus_eq_core (t : Term G) (ℓ : LoopMomenta G) :
    cutJacMinus t ℓ = coreJac t (cutReps (Γ := G)).get (solveLoops t) ℓ := by
  have h0 : freePartMinus t ℓ 0 = fun j => (⟨0, (ℓ j).1, (ℓ j).2⟩ : LC) := by
    funext j
    simp [freePartMinus]
  unfold cutJacMinus coreJac
  simp only [cutMat_eq_core, h0, hardCutOf_eq_core, cutTerm_eq_core]

/-- **[R.15a.3.p2.v56g4]** [GE.E15m6] is [R.15a.3.p2.v56e] at the cut data of the term. -/
theorem hardMapMinus_eq_core (t : Term G) (dir : Fin G.g.loops → ℤ) (lsq : ℝ) (ℓ : LoopMomenta G)
    (m : FreeLoop t → ℝ) : hardMapMinus t dir lsq ℓ m =
      coreHardMap t (cutReps (Γ := G)).get (solveLoops t) dir lsq ℓ m := by
  unfold hardMapMinus coreHardMap
  rw [assembleMinusD_eq_core]
  cases t.hardPlus with
  | none => rfl
  | some k =>
    dsimp only
    rw [hardCut_eq_core]
    cases coreHardCut t (cutReps (Γ := G)).get k with
    | none => rfl
    | some i => rfl

/-- **[R.15a.3.p2.v56h]** [GE.E30b] through [R.15a.3.p2.v56f]. -/
theorem uvBarPoint_eq_core (t : Term G) (u : Fin G.g.loops) (ℓ : LoopMomenta G) (ε : ℂ) (lsq : ℝ)
    (v : EuclideanSpace ℝ (Fin 2)) (η : ℝ) :
    uvBarPoint t u ℓ ε lsq v η = ((2 * Real.pi : ℂ) ^ (4 * G.g.loops))⁻¹ *
      coreValue t (cutReps (Γ := G)).get (solveLoops t) (virtB t) (Pi.single u 1) lsq
        (Function.update ℓ u ((ℓ u).1, v))
        (fun L => preIntegrandD t ⟨Pi.single u 1, L, lsq, true⟩ η (4 - 2 * ε)) := by
  unfold uvBarPoint coreValue
  dsimp only
  simp only [hardMapMinus_eq_core, cutJacMinus_eq_core, mul_assoc]
  rfl

/-- **[R.15a.3.p2.v56i]** With one cut line `c`, [R.15a.3.p2.v56f] is its value at the constant
family `c`. -/
theorem coreValue_of_singleton (t : Term G) {r : List (Fin G.g.nH)} {c : Fin G.g.nH} (hr : r = [c])
    (S : List (Fin G.g.loops)) (V : Fin G.g.loops → Bool) (dir : Fin G.g.loops → ℤ) (lsq : ℝ)
    (ℓ : LoopMomenta G) (F : FullLoop G → ℂ) :
    coreValue t r.get S V dir lsq ℓ F = coreValue t (fun _ : Fin 1 => c) S V dir lsq ℓ F := by
  subst hr
  have h : ([c] : List (Fin G.g.nH)).get = fun _ : Fin 1 => c := by
    funext i
    have hi : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    subst hi
    rfl
  exact congrArg (fun g : Fin 1 → Fin G.g.nH => coreValue t g S V dir lsq ℓ F) h

/-- **[R.15a.3.p2.v56j]** The solve loops [GE.E14g] with one cut line. -/
theorem solveLoops_of_singleton (t : Term G) {c : Fin G.g.nH} (hc : cutReps (Γ := G) = [c]) :
    solveLoops t = solveStep t (coordLoop t c).toList [] c := by
  rw [solveLoops_of_oneCut t hc]
  simp only [List.filterMap_cons, List.filterMap_nil]
  cases h : coordLoop t c <;> simp

end Core

variable {Γ : CutGraph nf} {σV : Equiv.Perm (Fin Γ.g.nV)} {σH : Equiv.Perm (Fin Γ.g.nH)}

/-- **[R.15a.3.p2.v56k]** The coordinate loop [GE.E14g'] of a line transports. -/
theorem coordLoop_unrelabel (t : Term (Γ.relabel σV σH)) (c : Fin Γ.g.nH) :
    coordLoop t (σH c) = coordLoop t.unrelabel c := by
  unfold coordLoop
  apply List.find?_congr
  intro j _
  have hc (h : Fin Γ.g.nH) : (t.route.coord j == σH h) = (t.route.unrelabel.coord j == h) := by
    obtain ⟨y, hy⟩ := σH.surjective (t.route.coord j)
    show (@BEq.beq (Fin Γ.g.nH) _ (t.route.coord j) (σH h)) = (σH.symm (t.route.coord j) == h)
    rw [← hy, Equiv.symm_apply_apply]
    exact Bool.eq_iff_iff.mpr (by simp only [beq_iff_eq]; exact σH.injective.eq_iff)
  simp only [Term.unrelabel, relabel_pair, hc]
  rw [eikCoord_unrelabel t.route j]
  rfl

/-- **[R.15a.3.p2.v56l1]** One solve step [GE.E14g''] transports. -/
theorem solveStep_unrelabel (t : Term (Γ.relabel σV σH)) (tk acc : List (Fin Γ.g.loops))
    (c : Fin Γ.g.nH) : solveStep t tk acc (σH c) = solveStep t.unrelabel tk acc c := by
  have hf : (List.finRange Γ.g.loops).find? (fun j =>
        t.route.loopCoeff (σH c) j != 0 && !acc.contains j && !tk.contains j &&
          !eikCoord t.route j) =
      (List.finRange Γ.g.loops).find? (fun j =>
        t.unrelabel.route.loopCoeff c j != 0 && !acc.contains j && !tk.contains j &&
          !eikCoord t.unrelabel.route j) := by
    apply List.find?_congr
    intro j _
    rw [show eikCoord t.unrelabel.route j = eikCoord t.route j from
      (eikCoord_unrelabel t.route j).symm]
    rfl
  unfold solveStep
  rw [coordLoop_unrelabel t c]
  cases coordLoop t.unrelabel c with
  | some j => rfl
  | none =>
    dsimp only
    erw [hf]
    cases (List.finRange Γ.g.loops).find? (fun j =>
        t.unrelabel.route.loopCoeff c j != 0 && !acc.contains j && !tk.contains j &&
          !eikCoord t.unrelabel.route j) <;> rfl

/-- **[R.15a.3.p2.v56l]** The solve loops [GE.E14g] transport when there is one cut line. -/
theorem solveLoops_unrelabel (t : Term (Γ.relabel σV σH)) {c : Fin Γ.g.nH}
    (hc : cutReps (Γ := Γ) = [c]) : solveLoops t = solveLoops t.unrelabel := by
  rw [solveLoops_of_singleton t (cutReps_relabel_singleton (σV := σV) (σH := σH) hc),
    solveLoops_of_singleton t.unrelabel hc, coordLoop_unrelabel t c]
  exact solveStep_unrelabel t _ [] c

/-- **[R.15a.3.p2.v56m]** The damped loops [R.15a.3.p2.v56g] transport. -/
theorem virtB_unrelabel (t : Term (Γ.relabel σV σH)) (j : Fin Γ.g.loops) :
    virtB t j = virtB t.unrelabel j := by
  have h1 : tgtLoop t j = tgtLoop t.unrelabel j := by
    apply Bool.eq_iff_iff.mpr
    simp only [tgtLoop, Bool.and_eq_true, List.any_eq_true, List.mem_finRange, true_and]
    constructor
    · rintro ⟨h, hh⟩
      obtain ⟨a, rfl⟩ := σH.surjective h
      exact ⟨a, by simpa only [relabel_vtx, relabel_kind] using! hh⟩
    · rintro ⟨a, ha⟩
      exact ⟨σH a, by simpa only [relabel_vtx, relabel_kind] using! ha⟩
  have h2 : eikCoord t.route j = eikCoord t.unrelabel.route j := eikCoord_unrelabel t.route j
  unfold virtB
  rw [h1, h2]

section CoreTransport

variable (t : Term (Γ.relabel σV σH)) {n : ℕ} (g : Fin n → Fin Γ.g.nH) (S : List (Fin Γ.g.loops))
  (dir : Fin Γ.g.loops → ℤ) (lsq : ℝ) (ℓ : LoopMomenta Γ)

/-- **[R.15a.3.p2.v56n1]** The cut matrix [R.15a.3.p2.v56a] transports. -/
theorem coreMat_unrelabel : coreMat (G := Γ.relabel σV σH) t (fun i => σH (g i)) S =
    coreMat (G := Γ) t.unrelabel g S := by
  rfl

/-- **[R.15a.3.p2.v56n3]** The hard cut line [R.15a.3.p2.v56c] transports. -/
theorem coreHardCut_unrelabel (k : Fin Γ.g.loops) :
    coreHardCut (G := Γ.relabel σV σH) t (fun i => σH (g i)) k =
      coreHardCut (G := Γ) t.unrelabel g k := by
  unfold coreHardCut
  rfl

/-- **[R.15a.3.p2.v56n2]** The solved momenta [R.15a.3.p2.v56b] transport. -/
theorem coreAssemble_unrelabel (m : {j : Fin Γ.g.loops // S.contains j = false} → ℝ) :
    coreAssemble (G := Γ.relabel σV σH) t (fun i => σH (g i)) S dir lsq ℓ m =
      coreAssemble (G := Γ) t.unrelabel g S dir lsq ℓ m := by
  have h : coreHardCut (G := Γ.relabel σV σH) t (fun i => σH (g i)) =
      coreHardCut (G := Γ) t.unrelabel g := funext (coreHardCut_unrelabel t g)
  unfold coreAssemble coreCutTerm
  rw [coreMat_unrelabel t g S, h]
  rfl

/-- **[R.15a.3.p2.v56n4]** The cut Jacobian [R.15a.3.p2.v56d] transports. -/
theorem coreJac_unrelabel : coreJac (G := Γ.relabel σV σH) t (fun i => σH (g i)) S ℓ =
    coreJac (G := Γ) t.unrelabel g S ℓ := by
  have h : coreHardCut (G := Γ.relabel σV σH) t (fun i => σH (g i)) =
      coreHardCut (G := Γ) t.unrelabel g := funext (coreHardCut_unrelabel t g)
  unfold coreJac coreCutTerm
  rw [coreMat_unrelabel t g S, h]
  rfl

/-- **[R.15a.3.p2.v56n5]** The hard map [R.15a.3.p2.v56e] transports. -/
theorem coreHardMap_unrelabel (m : {j : Fin Γ.g.loops // S.contains j = false} → ℝ) :
    coreHardMap (G := Γ.relabel σV σH) t (fun i => σH (g i)) S dir lsq ℓ m =
      coreHardMap (G := Γ) t.unrelabel g S dir lsq ℓ m := by
  unfold coreHardMap
  rw [coreAssemble_unrelabel t g S dir lsq ℓ m,
    show t.unrelabel.hardPlus = t.hardPlus from rfl]
  cases t.hardPlus with
  | none => rfl
  | some k =>
    dsimp only
    rw [coreHardCut_unrelabel t g k]
    cases coreHardCut (G := Γ) t.unrelabel g k with
    | none => rfl
    | some i => rfl

end CoreTransport

/-- **[R.15a.3.p2.v56n]** [R.15a.3.p2.v56f] at mapped cut lines is that of the pulled-back term. -/
theorem coreValue_unrelabel (t : Term (Γ.relabel σV σH)) {n : ℕ} (g : Fin n → Fin Γ.g.nH)
    (S : List (Fin Γ.g.loops)) (V : Fin Γ.g.loops → Bool) (dir : Fin Γ.g.loops → ℤ) (lsq : ℝ)
    (ℓ : LoopMomenta Γ) (F : FullLoop Γ → ℂ) :
    coreValue (G := Γ.relabel σV σH) t (fun i => σH (g i)) S V dir lsq ℓ F =
      coreValue (G := Γ) t.unrelabel g S V dir lsq ℓ F := by
  have h := funext (coreHardMap_unrelabel t g S dir lsq ℓ)
  unfold coreValue
  rw [coreJac_unrelabel t g S ℓ]
  refine congrArg _ (congrArg (LF.minusValue _) (funext fun m => ?_))
  exact congrArg (fun p : FullLoop Γ × ℝ => (p.2 : ℂ) * F p.1) (congrFun h m)

/-- **[R.15a.3.p2.v56o] The pointwise UV input [GE.E30b] transports** for a graph with one cut line,
if the pre-integrand [GE.E26] does. -/
theorem uvBarPoint_unrelabel (t : Term (Γ.relabel σV σH)) {c : Fin Γ.g.nH}
    (hc : cutReps (Γ := Γ) = [c]) (u : Fin Γ.g.loops)
    (hpre : ∀ (L : FullLoop Γ) (lsq η : ℝ) (d : ℂ),
      preIntegrandD t ⟨Pi.single u 1, L, lsq, true⟩ η d =
        preIntegrandD t.unrelabel ⟨Pi.single u 1, L, lsq, true⟩ η d)
    (ℓ : LoopMomenta Γ) (ε : ℂ) (lsq : ℝ) (v : EuclideanSpace ℝ (Fin 2)) (η : ℝ) :
    uvBarPoint (Γ := Γ.relabel σV σH) t u ℓ ε lsq v η = uvBarPoint t.unrelabel u ℓ ε lsq v η := by
  refine (uvBarPoint_eq_core t u ℓ ε lsq v η).trans
    (Eq.trans ?_ (uvBarPoint_eq_core t.unrelabel u ℓ ε lsq v η).symm)
  refine congrArg _ ?_
  rw [coreValue_of_singleton t (cutReps_relabel_singleton (σV := σV) (σH := σH) hc),
    coreValue_of_singleton t.unrelabel hc, solveLoops_unrelabel t hc,
    show virtB t = virtB t.unrelabel from funext (virtB_unrelabel t)]
  refine (coreValue_unrelabel t (fun _ : Fin 1 => c) _ _ _ _ _ _).trans ?_
  exact congrArg _ (funext fun L => hpre L lsq η _)

/-- **[R.15a.3.p2.v56p]** The input [GE.E30a] of the compensator transports (one cut line). -/
theorem uvBarInput_unrelabel (t : Term (Γ.relabel σV σH)) {c : Fin Γ.g.nH}
    (hc : cutReps (Γ := Γ) = [c]) (u : Fin Γ.g.loops)
    (hpre : ∀ (L : FullLoop Γ) (lsq η : ℝ) (d : ℂ),
      preIntegrandD t ⟨Pi.single u 1, L, lsq, true⟩ η d =
        preIntegrandD t.unrelabel ⟨Pi.single u 1, L, lsq, true⟩ η d) (ℓ : LoopMomenta Γ) :
    uvBarInput (Γ := Γ.relabel σV σH) t u ℓ = uvBarInput t.unrelabel u ℓ := by
  have hs : ∀ (ε : ℂ) (tt η σ : ℝ), uvBarShell (Γ := Γ.relabel σV σH) t u ℓ ε tt η σ =
      uvBarShell t.unrelabel u ℓ ε tt η σ := fun ε tt η σ => by
    unfold uvBarShell
    simp only [uvBarPoint_unrelabel t hc u hpre]
  funext ε tt
  unfold uvBarInput
  simp only [hs]

/-- **[R.15a.3.p2.v56q]** The pinned plus components [GE.E31] transport. -/
theorem pinPlus_unrelabel_term (t : Term (Γ.relabel σV σH)) :
    pinPlus t = pinPlus t.unrelabel := pinPlus_unrelabel t.kin t.route

end GE

/-- **[R.15a.3.p2.v56r] One UV subtraction value [R.15a.d1a] transports** along a relabelling for a
graph with one cut line, if the pre-integrand [GE.E26] does. -/
theorem uvSubValueD_unrelabel {th : QCDTheory} (D : DimReg) {Γ : CutGraph th.nf}
    {σV : Equiv.Perm (Fin Γ.g.nV)} {σH : Equiv.Perm (Fin Γ.g.nH)}
    (t : GE.Term (Γ.relabel σV σH)) {c : Fin Γ.g.nH} (hc : GE.cutReps (Γ := Γ) = [c])
    (u : Fin Γ.g.loops)
    (hpre : ∀ (L : GE.FullLoop Γ) (lsq η : ℝ) (d : ℂ),
      GE.preIntegrandD t ⟨Pi.single u 1, L, lsq, true⟩ η d =
        GE.preIntegrandD t.unrelabel ⟨Pi.single u 1, L, lsq, true⟩ η d) (ε : ℂ) :
    uvSubValueD (Γ := Γ.relabel σV σH) D t u ε = uvSubValueD D t.unrelabel u ε := by
  have h1 := GE.uvBarInput_unrelabel t hc u hpre
  have h2 := GE.pinPlus_unrelabel_term t
  unfold uvSubValueD
  rw [h2]
  refine congrArg _ (integral_congr_ae (Filter.Eventually.of_forall fun b => ?_))
  refine integral_congr_ae (Filter.Eventually.of_forall fun lp => ?_)
  exact congrArg (fun f => D.integral (FR.transverseDim ε) 0 fun _ ρ =>
    uvSubtraction f t.kin.μ ε (ρ ^ 2)) (h1 (GE.withHard (Γ := Γ) u b lp 0))

namespace GE

variable {nf : ℕ} {Γ : CutGraph nf} {σV : Equiv.Perm (Fin Γ.g.nV)} {σH : Equiv.Perm (Fin Γ.g.nH)}

/-- **[R.15a.3.p2.v56s]** The counterterm coefficient [GE.E14r] transports. -/
theorem ctCoeff_unrelabel (t : Term (Γ.relabel σV σH)) (ε : ℂ) :
    ctCoeff t ε = ctCoeff t.unrelabel ε := by
  unfold ctCoeff
  refine (Equiv.prod_comp σV _).symm.trans (Finset.prod_congr rfl fun v _ => ?_)
  rw [relabel_kind]
  rfl

/-- **[R.15a.3.p2.v56t0]** Terms with the same routing have the same on-shell insertion test. -/
theorem onShellInsertion_congr_route {G : CutGraph nf} {t t' : Term G} (h : t.route = t'.route) :
    onShellInsertion t = onShellInsertion t' := by
  unfold onShellInsertion
  rw [h]

/-- **[R.15a.3.p2.v56t]** The on-shell insertion test [GE.E27b] reads only the routing. -/
theorem onShellInsertion_unrelabel_term (t : Term (Γ.relabel σV σH)) :
    onShellInsertion t = onShellInsertion t.unrelabel :=
  (onShellInsertion_congr_route (t' := Term.base t.kin t.route) rfl).trans
    ((onShellInsertion_unrelabel t.kin t.route).trans
      (onShellInsertion_congr_route (t := Term.base t.kin t.route.unrelabel) rfl))

end GE

/-- **[R.15a.3.p2.v56u]** [R.15a.d1b] outside its two special branches. -/
theorem termUVValueD_of_generic {th : QCDTheory} (D : DimReg) {G : CutGraph th.nf} (t : GE.Term G)
    (h1 : (t.pdfCt.isSome || t.kin.pdf.isSome || GE.hasCt (Γ := G)) = false)
    (h3 : GE.onShellInsertion t = false) (ε : ℂ) :
    termUVValueD D t ε = GE.ctCoeff t ε *
      FR.couplingFactor t.kin.μ ε (G.g.gPower - 2 * GE.ctOrderSum (Γ := G)) *
        (t.uvSub.map fun u => uvSubValueD D t u.loop ε).sum := by
  unfold termUVValueD
  rw [h1, h3]
  exact (ite_eq_right Bool.false_ne_true).trans (ite_eq_right Bool.false_ne_true)

/-- **[R.15a.3.p2.v56] The UV value of one term [R.15a.d1b] transports** along a relabelling, for a
DIS term of a graph with one cut line, without counterterm vertices and without on-shell insertion,
if the pre-integrand [GE.E26] does in the direction of each UV loop. This is the premise `hval` of
[R.15a.3.p2.v55] up to `hpre`. -/
theorem termUVValueD_unrelabel_of_pre {th : QCDTheory} (D : DimReg) {Γ : CutGraph th.nf}
    {σV : Equiv.Perm (Fin Γ.g.nV)} {σH : Equiv.Perm (Fin Γ.g.nH)}
    (t : GE.Term (Γ.relabel σV σH)) {c : Fin Γ.g.nH} (hc : GE.cutReps (Γ := Γ) = [c])
    (hct : GE.hasCt (Γ := Γ) = false) (hpdf : t.pdfCt = none) (hkin : t.kin.pdf = none)
    (hins : GE.onShellInsertion t.unrelabel = false)
    (hpre : ∀ (u : Fin Γ.g.loops) (L : GE.FullLoop Γ) (lsq η : ℝ) (d : ℂ),
      GE.preIntegrandD t ⟨Pi.single u 1, L, lsq, true⟩ η d =
        GE.preIntegrandD t.unrelabel ⟨Pi.single u 1, L, lsq, true⟩ η d) :
    termUVValueD D t.unrelabel = termUVValueD D t := by
  have h1 : (t.pdfCt.isSome || t.kin.pdf.isSome || GE.hasCt (Γ := Γ.relabel σV σH)) = false := by
    rw [GE.hasCt_relabel, hct, hpdf, hkin]; rfl
  have h2 : (t.unrelabel.pdfCt.isSome || t.unrelabel.kin.pdf.isSome || GE.hasCt (Γ := Γ)) =
      false := by
    rw [show t.unrelabel.pdfCt = none from congrArg (Option.map GE.PdfCt.unrelabel) hpdf,
      show t.unrelabel.kin.pdf = none from hkin, hct]; rfl
  have h3 : GE.onShellInsertion t = false := (GE.onShellInsertion_unrelabel_term t).trans hins
  have h4 : ∀ ε, (t.unrelabel.uvSub.map fun u => uvSubValueD D t.unrelabel u.loop ε).sum =
      (t.uvSub.map fun u => uvSubValueD D t u.loop ε).sum := fun ε => by
    rw [show t.unrelabel.uvSub = t.uvSub.map GE.UVSub.unrelabel from rfl, List.map_map]
    exact congrArg List.sum (List.map_congr_left fun u _ =>
      (uvSubValueD_unrelabel D t hc u.loop (hpre u.loop) ε).symm)
  funext ε
  have h5 := termUVValueD_of_generic D t h1 h3 ε
  have h6 := termUVValueD_of_generic D t.unrelabel h2 hins ε
  have h7 : GE.ctCoeff t ε * FR.couplingFactor t.kin.μ ε ((Γ.relabel σV σH).g.gPower -
        2 * GE.ctOrderSum (Γ := Γ.relabel σV σH)) =
      GE.ctCoeff t.unrelabel ε * FR.couplingFactor t.unrelabel.kin.μ ε (Γ.g.gPower -
        2 * GE.ctOrderSum (Γ := Γ)) :=
    congrArg₂ (· * ·) (GE.ctCoeff_unrelabel t ε) (GE.couplingFactor_relabel t.kin.μ ε)
  exact h6.trans ((congrArg₂ (· * ·) h7.symm (h4 ε)).trans h5.symm)

/-- **[R.15a.3.p2.v58] Structural transport for graphs with one cut line, from the pre-integrand:**
the premise `hterm` of [R.15a.3.p2.v57] for a well-formed graph with one cut line, without
counterterm vertices, whose pulled-back routing gives no on-shell insertion, if the pre-integrand
[GE.E26] transports on a class `Q` of terms that contains the base term and is stable under
[RG.11.d8]. -/
theorem remainderUVValueDAt_unrelabel_of_pre (D : DimReg) (th : QCDTheory)
    (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf) (Γ : CutGraph th.nf)
    (hwf : Γ.g.WellFormed) (σV : Equiv.Perm (Fin Γ.g.nV)) (σH : Equiv.Perm (Fin Γ.g.nH))
    (i : StructFn) (x Q μr : ℝ) (R' : GE.MomentumRouting (Γ.relabel σV σH)) {c : Fin Γ.g.nH}
    (hc : GE.cutReps (Γ := Γ) = [c]) (hct : GE.hasCt (Γ := Γ) = false)
    (hins : GE.onShellInsertion (GE.Term.base (GE.disKin th ct T i x Q μr) R'.unrelabel) = false)
    (P : GE.Term (Γ.relabel σV σH) → Prop)
    (hbase : P { GE.Term.base (GE.disKin th ct T i x Q μr) R' with uvSub := GE.uvSubsOf R' })
    (hstep : ∀ (R : Region (Γ.relabel σV σH)) (t : GE.Term (Γ.relabel σV σH)), P t →
      ∀ t' ∈ (approxTerm R.A t).support, P t')
    (hpre : ∀ t, P t → ∀ (u : Fin Γ.g.loops) (L : GE.FullLoop Γ) (lsq η : ℝ) (d : ℂ),
      GE.preIntegrandD t ⟨Pi.single u 1, L, lsq, true⟩ η d =
        GE.preIntegrandD t.unrelabel ⟨Pi.single u 1, L, lsq, true⟩ η d) :
    remainderUVValueDAt D th ct T (Γ.relabel σV σH) i x Q μr R' =
      remainderUVValueDAt D th ct T Γ i x Q μr R'.unrelabel := by
  refine remainderUVValueDAt_unrelabel_of_term D th ct T Γ hwf σV σH i x Q μr R'
    (fun t => (t.route = R' ∧ t.kin = GE.disKin th ct T i x Q μr ∧ t.pdfCt = none) ∧ P t)
    ⟨⟨rfl, rfl, rfl⟩, hbase⟩ ?_ ?_
  · rintro R t ⟨⟨h1, h2, h3⟩, h4⟩ t' ht'
    obtain ⟨e1, -, e2, -, e3⟩ := approxTerm_support_fields R.A t t' ht'
    exact ⟨⟨e1.trans h1, e2.trans h2, e3.trans h3⟩, hstep R t h4 t' ht'⟩
  · rintro t ⟨⟨h1, h2, h3⟩, h4⟩
    have hr : t.unrelabel.route = R'.unrelabel :=
      congrArg (fun R : GE.MomentumRouting (Γ.relabel σV σH) => R.unrelabel) h1
    exact termUVValueD_unrelabel_of_pre D t hc hct h3 (by rw [h2]; rfl)
      ((GE.onShellInsertion_congr_route hr).trans hins) (hpre t h4)

end DISFact
