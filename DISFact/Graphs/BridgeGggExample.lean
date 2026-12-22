import DISFact.Graphs.BridgeGggFour

/-!
# The B85 graph satisfies the `d = 4` bridge ([GE.15.g9])

The smallest graph with a target-fed three-gluon vertex: target, two currents, `qqg`, `ggg`. It is in
the scope of [GE.E24g1] and has the shape [GE.15.g6], so the bridge [GE.15.g8] is not vacuous.
-/

namespace DISFact

variable {nf : ℕ}

namespace GE

/-- **[GE.15.g9] The B85 graph** for quark flavour `f`: target `0` (legs quark, antiquark, two
gluons), currents `1` (left) and `2` (right), `ggg` vertex `3` and `qqg` vertex `4` (right). The two
target gluons fuse at `3` into the gluon `10 → 12` absorbed at `4`. -/
abbrev gggFedGraph (f : Fin nf) : CutGraph nf where
  g :=
    { nV := 5
      nH := 14
      vtx := ![0, 0, 0, 0, 1, 1, 2, 2, 3, 3, 3, 4, 4, 4]
      kind := ![.target, .current f, .current f, .ggg, .qqg f]
      pair := ![4, 13, 8, 9, 0, 6, 5, 11, 2, 3, 12, 7, 10, 1]
      pair_invol := by decide
      field := ![.quark f, .antiquark f, .gluon, .gluon, .antiquark f, .quark f, .antiquark f,
        .quark f, .gluon, .gluon, .gluon, .antiquark f, .gluon, .quark f] }
  side := ![true, true, false, false, false]

/-- **[GE.15.g9]** Boolean equality tests of the B85 graph's field and vertex kinds. -/
theorem gggFedGraph_beq (f : Fin nf) :
    (FieldKind.antiquark f == (FieldKind.gluon : FieldKind nf)) = false ∧
    (FieldKind.quark f == (FieldKind.gluon : FieldKind nf)) = false ∧
    ((FieldKind.gluon : FieldKind nf) == FieldKind.gluon) = true ∧
    ((VertexKind.target : VertexKind nf) == VertexKind.target) = true ∧
    (VertexKind.current f == (VertexKind.target : VertexKind nf)) = false ∧
    (VertexKind.qqg f == (VertexKind.target : VertexKind nf)) = false ∧
    ((VertexKind.ggg : VertexKind nf) == VertexKind.target) = false ∧
    (VertexKind.current f == (VertexKind.ggg : VertexKind nf)) = false ∧
    (VertexKind.qqg f == (VertexKind.ggg : VertexKind nf)) = false ∧
    ((VertexKind.target : VertexKind nf) == VertexKind.ggg) = false ∧
    ((VertexKind.ggg : VertexKind nf) == VertexKind.ggg) = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **[GE.15.g9]** The quark walk of the B85 graph. -/
theorem walkQuark_gggFedGraph (f : Fin nf) :
    walkQuark (Γ := gggFedGraph f) 14 0 = [5, 7, 13] := by
  simp (config := {decide := true}) [walkQuark, nextQuark, findField, hList, List.finRange_succ,
    List.filter]

/-- **[GE.15.g9]** The B85 graph is in the scope of [GE.E24g1]. -/
theorem openChainG_gggFedGraph (f : Fin nf) (k : Kin nf) (hk : k.pdf = none)
    (R : MomentumRouting (gggFedGraph f)) :
    openChainG (Term.base k R) = some [0, 5, 7, 13] := by
  have hw := walkQuark_gggFedGraph f
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11⟩ := gggFedGraph_beq f
  simp (config := {decide := true}) [openChainG, gggTargetFed, Term.base, hList, hw,
    List.finRange_succ, List.find?, List.filter, hk, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11]

/-- **[GE.15.g9]** The B85 graph has the shape [GE.15.g6]. -/
theorem gggShape_gggFedGraph (f : Fin nf) :
    GggShape (gggFedGraph f) 0 0 3 10 ![8, 9, 10] [8, 9] 5 7 := by
  have hw : walkQuark (Γ := gggFedGraph f) (gggFedGraph f).g.nH 0 = [5, 7, 13] :=
    walkQuark_gggFedGraph f
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11⟩ := gggFedGraph_beq f
  constructor
  case dual => intro h; fin_cases h <;> rfl
  case noext =>
    show ∀ h : Fin 14, (![4, 13, 8, 9, 0, 6, 5, 11, 2, 3, 12, 7, 10, 1] : Fin 14 → Fin 14) h ≠ h
    decide
  case kindT => rfl
  case kindG => rfl
  case nodupV => rw [hw]; show ([0, 3, 1, 2, 4] : List (Fin 5)).Nodup; decide
  case coverV => rw [hw]; show ∀ v : Fin 5, v ∈ ([0, 3, 1, 2, 4] : List (Fin 5)); decide
  case slots =>
    refine ⟨?_, fun i => ?_, 2, rfl⟩
    · show Function.Injective (![8, 9, 10] : Fin 3 → Fin 14)
      decide
    · fin_cases i <;> simp (config := {decide := true}) [slotHE, slotField, findField, hList,
        List.finRange_succ, List.filter]
  case slotsT =>
    show ∀ i, (![8, 9, 10] : Fin 3 → Fin 14) i ≠ 10 →
      (![8, 9, 10] : Fin 3 → Fin 14) i ∈ ([8, 9] : List (Fin 14))
    decide
  case gVf => rfl
  case gVv => rfl
  case gCk => exact ⟨f, rfl⟩
  case gCs => simp (config := {decide := true}) [findField, hList, List.finRange_succ, List.filter]
  case tlp =>
    intro g hg
    fin_cases hg <;> exact ⟨rfl, rfl, by simp⟩
  case startT => rfl
  case startF => exact ⟨f, rfl⟩
  case stop => rw [hw]; rfl
  case step =>
    rw [hw]
    intro x hx
    fin_cases hx <;> refine ⟨f, rfl, ?_, ?_, ?_⟩ <;>
      simp (config := {decide := true}) [findField, hList, List.finRange_succ, List.filter]
  case lineNodup => rw [hw]; show ([0, 5, 7, 1, 10, 2, 3] : List (Fin 14)).Nodup; decide
  case lineCover =>
    rw [hw]
    show ∀ h : Fin 14, h < (![4, 13, 8, 9, 0, 6, 5, 11, 2, 3, 12, 7, 10, 1] : Fin 14 → Fin 14) h →
      h ∈ ([0, 5, 7, 1, 10, 2, 3] : List (Fin 14))
    decide
  case free =>
    rw [hw]
    refine Finset.ext fun (h : Fin 14) => ?_
    rw [freeHE, Finset.mem_filter, List.mem_toFinset]
    have hm : ∀ h : Fin 14, h ∈ ([8, 9, 10, 12, 13, 11, 7, 6, 5, 4] : List (Fin 14)) ↔ 4 ≤ h := by
      decide
    refine Iff.trans ?_ (hm h).symm
    fin_cases h <;> first
      | exact iff_of_false (fun h => h.2.1 rfl) (by decide)
      | exact iff_of_true ⟨Finset.mem_univ _, by simp, rfl⟩ (by decide)
  case freeNodup =>
    rw [hw]
    show ([8, 9, 10, 12, 13, 11, 7, 6, 5, 4] : List (Fin 14)).Nodup
    decide
  case inner =>
    simp (config := {decide := true}) [innerGluonReps, gluonReps, List.finRange_succ, List.filter,
      b1, b2, b3, b4, b5, b6, b7]
  case hLm => rw [hw]; show (5 : Fin 14) ∈ ([5, 7, 13] : List (Fin 14)); decide
  case hRm => rw [hw]; show (7 : Fin 14) ∈ ([5, 7, 13] : List (Fin 14)); decide
  case hLs => rfl
  case hRs => rfl
  case hLc => exact ⟨f, rfl⟩
  case hRc => exact ⟨f, rfl⟩
  case hcur =>
    rw [hw]
    intro h hh
    fin_cases hh <;> simp

/-- **[GE.15.g9] The bridge on the B85 graph** (not vacuous: `openChainG_gggFedGraph`): in Feynman
gauge, [GE.E26g] at `d = 4` is the four-dimensional pre-integrand of the base term. -/
theorem preIntegrandGD_four_gggFedGraph (f : Fin nf) (k : Kin nf) (hk : k.pdf = none)
    (hξ : k.gaugeParam = 1) (R : MomentumRouting (gggFedGraph f)) (L : FullLoop (gggFedGraph f))
    (η : ℝ) :
    preIntegrandGD (Term.base k R) ⟨0, L, 0, true⟩ η 4 = preIntegrand (Term.base k R) L η := by
  refine preIntegrandGD_four_eq (gggShape_gggFedGraph f) (Term.base k R) ?_ L η (Or.inl hξ)
  rw [openChainG_gggFedGraph f k hk R]
  exact congrArg (fun l => some (0 :: l)) (walkQuark_gggFedGraph f).symm

end GE

end DISFact
