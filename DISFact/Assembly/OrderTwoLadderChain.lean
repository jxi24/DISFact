import DISFact.Assembly.OrderTwoLadderRoute
import DISFact.Assembly.RelabelPairClass
import DISFact.Assembly.CtHandbagRelabelRouting

/-!
# [P4.h11.c1] The fermion chain and the cut lines of the DIS ladder

One gluon line on one open chain [R.15a.3.p2.v59w], so the pre-integrand of the region term `T_{T,x,y}`
transports to every labelling ([R.15a.3.p2.v65]). Two cut lines, `c c'` and the gluon.
-/

namespace DISFact

variable {nf : ℕ}

namespace OrderTwo

open CutGraph GE

variable (f : Fin nf) (anti : Bool)

/-- **[P4.h11.c1.g0]** The chain of the ladder along the fermion flow. -/
def ladderChain (anti : Bool) : List (Fin 12) := cond anti [1, 10, 5, 3, 7] [0, 6, 2, 4, 9]

/-- **[P4.h11.c1.g1]** The cut lines of the ladder: `c c'` and the gluon. -/
theorem ladder_cutReps : cutReps (Γ := ladderRep f anti) = [(2 : Fin 12), (8 : Fin 12)] := by
  have h : ∀ e : Fin 12, (Canon.isCut (ladderRep f anti) e &&
      (ladderRep f anti).side ((ladderRep f anti).g.vtx e) && (ladderRep f anti).g.field e != .eikonal)
        = decide (e = 2 ∨ e = 8) := by
    intro e
    cases anti <;> fin_cases e <;> rfl
  change ((List.finRange 12).filter fun e : Fin 12 => _) = _
  rw [List.filter_congr fun e _ => h e]
  decide

/-- **[P4.h11.c1.g1a]** The representative with its data written out, for the finite checks. -/
abbrev ladderLit (f : Fin nf) (anti : Bool) : CutGraph nf where
  g :=
    { nV := 5
      nH := 12
      vtx := ![0, 0, 1, 1, 2, 2, 3, 3, 3, 4, 4, 4]
      kind := ![.target, .current f, .current f, .qqg f, .qqg f]
      pair := ![7, 9, 5, 6, 10, 2, 3, 0, 11, 1, 4, 8]
      pair_invol := by decide
      field := repField ![.quark f, .antiquark f] (fun _ => f) anti }
  side := ![true, true, false, true, false]

/-- **[P4.h11.c1.g1b]** The literal graph is the representative. -/
theorem ladderLit_eq : ladderLit f anti = ladderRep f anti := rfl

/-- **[P4.h11.c1.g2]** The gluon line of the ladder. -/
theorem ladderLit_oneGluonLine : OneGluonLine (ladderLit f anti) (8 : Fin 12) where
  inner := by
    refine eq_singleton_of_mem_iff (((List.nodup_finRange _).filter _).filter _) fun x => ?_
    refine (mem_innerGluonReps_iff x).trans ?_
    cases anti <;> fin_cases x <;> simp (config := {decide := true}) [repField, FieldKind.dual]
  tgt := by
    refine List.eq_nil_iff_forall_not_mem.2 fun x hx => ?_
    rw [mem_tgtGluonReps_iff] at hx
    revert hx
    cases anti <;> fin_cases x <;> simp (config := {decide := true}) [repField, FieldKind.dual]
  sym := by cases anti <;> intro h <;> fin_cases h <;> simp [repField, FieldKind.dual]
  fix := by intro h; fin_cases h <;> simp (config := {decide := true})

/-- **[P4.h11.c1.g2]** The gluon line of the ladder, on the representative. -/
theorem ladder_oneGluonLine : OneGluonLine (ladderRep f anti) (8 : Fin 12) :=
  ladderLit_oneGluonLine f anti

/-- **[P4.h11.c1.g3]** The open chain of the ladder [GE.E24b]. -/
theorem ladderLit_openChain (t : Term (ladderLit f anti)) (hp : t.pairProj = [])
    (hpdf : t.kin.pdf = none) : openChain t = some (ladderChain anti) := by
  cases anti <;>
  simp (config := {decide := true}) [openChain, hList, walkQuark, nextQuark, findField, ladderChain,
    repField, List.finRange_succ, List.find?, List.filter, hp, hpdf, FieldKind.dual]

/-- **[P4.h11.c1.g3]** The open chain, on the representative. -/
theorem ladder_openChain (t : Term (ladderRep f anti)) (hp : t.pairProj = [])
    (hpdf : t.kin.pdf = none) : openChain t = some (ladderChain anti) :=
  ladderLit_openChain f anti t hp hpdf

/-- **[P4.h11.c1.g4]** The quark attachments of the region `{T, x, y}`, on the literal graph. -/
theorem ladderLit_quarkAttach (s : Bool) :
    quarkAttach (ladderLit f anti) ({0, 3, 4} : Finset (Fin 5)) s =
      {(cond s (6 : Fin 12) (10 : Fin 12))} := by
  ext h
  cases s <;> cases anti <;> fin_cases h <;>
    simp only [quarkAttach, CutGraph.attachments, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton] <;>
    simp (config := {decide := true}) [CutGraph.isQuarkLike, repField, FieldKind.dual]

/-- **[P4.h11.c1.g4]** The quark attachments of the region `{T, x, y}`: the `x` end of `x c` on the left,
the `y` end of `c' y` on the right. -/
theorem ladder_quarkAttach (s : Bool) :
    quarkAttach (ladderRep f anti) ({0, 3, 4} : Finset (Fin 5)) s =
      {(cond s (6 : Fin 12) (10 : Fin 12))} :=
  ladderLit_quarkAttach f anti s

/-- **[P4.h11.c1.g8]** The quark attachments of the region `{T}`, on the literal graph. -/
theorem ladderLit_quarkAttach_target (s : Bool) :
    quarkAttach (ladderLit f anti) ({0} : Finset (Fin 5)) s = {(cond s (0 : Fin 12) (1 : Fin 12))} := by
  ext h
  cases s <;> cases anti <;> fin_cases h <;>
    simp only [quarkAttach, CutGraph.attachments, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton] <;>
    simp (config := {decide := true}) [CutGraph.isQuarkLike, repField, FieldKind.dual]

/-- **[P4.h11.c1.g8]** The quark attachments of the region `{T}`: the two target legs. -/
theorem ladder_quarkAttach_target (s : Bool) :
    quarkAttach (ladderRep f anti) ({0} : Finset (Fin 5)) s = {(cond s (0 : Fin 12) (1 : Fin 12))} :=
  ladderLit_quarkAttach_target f anti s

/-- **[P4.h11.c1.g8a]** The pairs of `{T}` and `{T, x, y}` are strictly nested cut positions [GE.E24y3] of the
chain, so the evaluator [GE.E26e] reads a term with both projections (B137 (A)). -/
theorem ladder_pairCuts_nested :
    pairCuts (Γ := ladderRep f anti) (ladderChain anti)
      [.quark (0 : Fin 12) (1 : Fin 12), .quark (6 : Fin 12) (10 : Fin 12)] = some [(0, 4), (1, 3)] := by
  change pairCuts (Γ := ladderLit f anti) (ladderChain anti) [.quark 0 1, .quark 6 10] = _
  have hm : [((0 : ℕ), (4 : ℕ)), (1, 3)].mergeSort (fun x y => decide (x.1 ≤ y.1)) = [(0, 4), (1, 3)] :=
    List.mergeSort_of_pairwise (by simp)
  cases anti <;> simp (config := {decide := true}) [ladderChain, pairCuts, pairPos, pairFlow,
    pairPosAt, pairNested, repField, FieldKind.dual, List.idxOf_cons, hm]

/-- **[P4.h11.c1.g5b]** Membership in the hard ends [RG.11.d2]. -/
theorem mem_hardAttach_iff {Γ : CutGraph nf} (A : Finset (Fin Γ.g.nV)) (e : Fin Γ.g.nH) :
    e ∈ hardAttach Γ A ↔ Γ.g.vtx e ∉ A ∧ Γ.g.vtx (Γ.g.pair e) ∈ A := by
  unfold hardAttach
  rw [Finset.mem_filter]
  exact and_iff_right (Finset.mem_univ e)

/-- **[P4.h11.c1.g5a]** Hard ends of the lines that enter the hard part of `{T, x, y}`. -/
theorem ladder_mem_hardAttach (e : Fin 12) :
    e ∈ hardAttach (ladderRep f anti) ({0, 3, 4} : Finset (Fin 5)) ↔
      (ladderRep f anti).g.vtx e ∉ ({0, 3, 4} : Finset (Fin 5)) ∧
        (ladderRep f anti).g.vtx ((ladderRep f anti).g.pair e) ∈ ({0, 3, 4} : Finset (Fin 5)) :=
  mem_hardAttach_iff (Γ := ladderRep f anti) ({0, 3, 4} : Finset (Fin 5)) e

/-- **[P4.h11.c1.g5]** The gluon is inside the region `{T, x, y}`. -/
theorem ladder_gluon_not_mem_hardAttach :
    (8 : Fin 12) ∉ hardAttach (ladderRep f anti) ({0, 3, 4} : Finset (Fin 5)) := fun h =>
  ((ladder_mem_hardAttach f anti 8).1 h).1 (by decide : (3 : Fin 5) ∈ ({0, 3, 4} : Finset (Fin 5)))

end OrderTwo

end DISFact
