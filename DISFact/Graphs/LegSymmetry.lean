import DISFact.Graphs.GraphExpr

/-!
# Identical-leg slot exchanges outside the UFO

These are local facts for issue #97. See `NOTES/design-leg-symmetry.md` and B45 for
the current evaluator's Wilson-line orientation and target-order obstructions.
-/

namespace DISFact.GE

open scoped BigOperators

/-- **[G.16]** Both allowed signatures of a PDF operator have distinct species,
including the gluon operator and the dual-parton signature at the left endpoint. -/
theorem pdfOp_signatures_nodup {nf : ℕ} (a : Parton nf) :
    ({a.toField, .eikonal} : Multiset (FieldKind nf)).Nodup ∧
      ({a.toField.dual, .eikonal} : Multiset (FieldKind nf)).Nodup := by
  cases a <;> simp [Parton.toField, FieldKind.dual]

/-- **[GE.E9c]** The branch of `eikNext` taking the other eikonal half-edge
is invariant under exchanging the enumeration of the two distinct slots. -/
theorem eikNext_slots_swap {ι : Type*} [DecidableEq ι] {incoming a b : ι}
    (hne : a ≠ b) (hin : incoming = a ∨ incoming = b) :
    (if a = incoming then b else a) = (if b = incoming then a else b) := by
  rcases hin with rfl | rfl <;> simp [hne, Ne.symm hne]

/-- **[GE.E25]** If the two eikonal slots have opposite `eikNear` flags, the
colour entry selected by the evaluator is invariant under swapping slot order.
The vertex's scalar factor uses only the unique gluon slot. -/
theorem eikonalColor_slots_swap (a : Model.SM.Adj) (c₁ c₂ : Fin 3) (near₁ near₂ : Bool)
    (h : near₁ ≠ near₂) :
    Model.SM.eikonalColor a (if near₁ then c₁ else c₂) (if near₁ then c₂ else c₁) =
      Model.SM.eikonalColor a (if near₂ then c₂ else c₁) (if near₂ then c₁ else c₂) := by
  cases near₁ <;> cases near₂ <;> simp_all

/-- **[N.W1]** A sum over all attachment orders is invariant under simultaneous
reindexing of the attachment data. Store each gluon's momentum, Lorentz data and
colour together in `A`. The weight can include ordered eikonal propagators and
vertex contractions. The matrix product retains the order of the generators
within each summand. This is a reindexing identity for a complete ordering sum. -/
theorem eikonalOrderingSum_reindex {A : Type*} {n : ℕ} (leg : Fin n → A)
    (adj : A → Model.SM.Adj) (weight : List A → ℂ) (τ : Equiv.Perm (Fin n)) :
    (∑ σ : Equiv.Perm (Fin n), weight (List.ofFn fun j => leg (τ (σ j))) •
      ((List.ofFn fun j => leg (τ (σ j))).map (Model.SM.eikonalColor ∘ adj)).prod) =
    ∑ σ : Equiv.Perm (Fin n), weight (List.ofFn fun j => leg (σ j)) •
      ((List.ofFn fun j => leg (σ j)).map (Model.SM.eikonalColor ∘ adj)).prod :=
  Equiv.sum_comp (Equiv.mulLeft τ) fun σ : Equiv.Perm (Fin n) =>
    weight (List.ofFn fun j => leg (σ j)) •
      ((List.ofFn fun j => leg (σ j)).map (Model.SM.eikonalColor ∘ adj)).prod

/-- **[GE.E25]** Equal orientation flags can make the two enumerations select
different colour entries. The second SU(3) generator has opposite entries at
`(0,1)` and `(1,0)`. -/
theorem eikonalColor_swap_difference :
    Model.SM.eikonalColor 1 0 1 - Model.SM.eikonalColor 1 1 0 = -Complex.I := by
  change (1 / 2 : ℂ) * (-Complex.I) - (1 / 2 : ℂ) * Complex.I = -Complex.I
  ring

/-- **[GE.E9a]** A quark PDF with a gluon connecting the left eikonal line to the
quark chain. The cut eikonal segment is `5–7` and the uncut one is `3–6`. -/
private abbrev oneEmissionPdf : CutGraph 1 where
  g :=
    { nV := 5
      nH := 12
      vtx := ![0, 0, 1, 1, 2, 2, 3, 3, 3, 4, 4, 4]
      kind := ![.target, .pdfOp (.quark 0), .pdfOp (.quark 0), .eikonalG, .qqg 0]
      pair := ![9, 4, 10, 6, 1, 7, 3, 5, 11, 0, 2, 8]
      pair_invol := by decide
      field := ![.quark 0, .antiquark 0, .antiquark 0, .eikonal, .quark 0, .eikonal,
        .eikonal, .eikonal, .gluon, .antiquark 0, .quark 0, .gluon] }
  side := ![true, true, false, true, true]

/-- **[GE.E9a]** Both operator-rooted walks traverse the cut. Both colour slots
at the emission vertex, and both ends of the uncut segment, pass `eikNear`. -/
theorem eikNear_both_slots_oneEmissionPdf :
    findField oneEmissionPdf 3 .eikonal 0 = some 6 ∧
      findField oneEmissionPdf 3 .eikonal 1 = some 7 ∧
      eikChain (Γ := oneEmissionPdf) 12 3 = [3, 7] ∧
      eikChain (Γ := oneEmissionPdf) 12 5 = [5, 6] ∧
      eikNear (Γ := oneEmissionPdf) 3 = true ∧
      eikNear (Γ := oneEmissionPdf) 6 = true ∧
      eikNear (Γ := oneEmissionPdf) 7 = true := by
  decide

end DISFact.GE
