import DISFact.Graphs.RelabelValue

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

/-- **[GE.E9a]** The walks stop on their own sides of the cut. The emission
slots and the uncut segment each have exactly one near end. -/
theorem eikNear_oneEmissionPdf :
    findField oneEmissionPdf 3 .eikonal 0 = some 6 ∧
      findField oneEmissionPdf 3 .eikonal 1 = some 7 ∧
      eikChain (Γ := oneEmissionPdf) 12 3 = [3, 7] ∧
      eikChain (Γ := oneEmissionPdf) 12 5 = [5] ∧
      eikNear (Γ := oneEmissionPdf) 3 = true ∧
      eikNear (Γ := oneEmissionPdf) 6 = false ∧
      eikNear (Γ := oneEmissionPdf) 7 = true := by
  decide

/-- **[GE.E25]** B45's colour swap at the emission exchanges half-edges 6 and
7. With the colours transported, the selected component and its vertex
scalar agree. -/
theorem eikonalColor_oneEmissionPdf_relabel :
    let swapped := oneEmissionPdf.relabel (Equiv.refl _) (Equiv.swap 6 7)
    findField swapped (3 : Fin 5) .eikonal 0 = some (6 : Fin 12) ∧
      findField swapped (3 : Fin 5) .eikonal 1 = some (7 : Fin 12) ∧
      eikVertexD (Γ := oneEmissionPdf) [(8, (1, .label, .label))] 3 *
          Model.SM.eikonalColor 1
            (if eikNear (Γ := oneEmissionPdf) 6 then 0 else 1)
            (if eikNear (Γ := oneEmissionPdf) 6 then 1 else 0) =
        eikVertexD (Γ := swapped) [((8 : Fin 12), (1, .label, .label))] (3 : Fin 5) *
          Model.SM.eikonalColor 1
            (if eikNear (Γ := swapped) (6 : Fin 12) then 1 else 0)
            (if eikNear (Γ := swapped) (6 : Fin 12) then 0 else 1) := by
  exact ⟨rfl, rfl, rfl⟩

/-- **[GE.E32d]** B45's propagator swap exchanges the two ends of the
uncut line. The evaluator uses the transported near-end momentum. -/
theorem eikLinesD_oneEmissionPdf_relabel
    (t : Term oneEmissionPdf) (H : HardSplit oneEmissionPdf)
    (t' : Term (oneEmissionPdf.relabel (Equiv.refl _) (Equiv.swap 3 6)))
    (H' : HardSplit (oneEmissionPdf.relabel (Equiv.refl _) (Equiv.swap 3 6)))
    (η : ℝ) (hmom : t.propMom 3 H.loops = t'.propMom (6 : Fin 12) H'.loops) :
    eikLinesD t H η = eikLinesD t' H' η := by
  let swapped := oneEmissionPdf.relabel (Equiv.refl _) (Equiv.swap 3 6)
  let originalReps := Finset.univ.filter fun h : Fin 12 =>
    h < oneEmissionPdf.g.pair h ∧ (oneEmissionPdf.g.field h == .eikonal) = true
  let swappedReps := Finset.univ.filter fun h : Fin 12 =>
    h < (swapped.g.pair h : Fin 12) ∧ (swapped.g.field h == .eikonal) = true
  have original : originalReps = {3, 5} := by
    ext h
    fin_cases h <;> decide
  have relabelled : swappedReps = {3, 5} := by
    ext h
    fin_cases h <;> decide
  change (∏ h ∈ originalReps, _) = ∏ h ∈ swappedReps, _
  have distinct : (3 : Fin 12) ∉ ({5} : Finset (Fin 12)) := by decide
  rw [original, relabelled]
  simp only [Finset.prod_insert distinct, Finset.prod_singleton]
  change Model.SM.eikonalProp true (LC.dot wilsonDir (t.propMom 3 H.loops)) η * 1 =
    Model.SM.eikonalProp true (LC.dot wilsonDir (t'.propMom (6 : Fin 12) H'.loops)) η * 1
  rw [hmom]

/-- **[G.21]** A tree quark PDF with an eikonal cycle attached to the target
by two gluons. The two eikonal lines of the cycle are uncut. -/
private abbrev cyclePdf : CutGraph 1 where
  g :=
    { nV := 5
      nH := 14
      vtx := ![0, 0, 0, 0, 1, 1, 2, 2, 3, 3, 3, 4, 4, 4]
      kind := ![.target, .pdfOp (.quark 0), .pdfOp (.quark 0), .eikonalG, .eikonalG]
      pair := ![4, 6, 10, 13, 0, 7, 1, 5, 11, 12, 2, 8, 9, 3]
      pair_invol := by decide
      field := ![.quark 0, .antiquark 0, .gluon, .gluon, .antiquark 0, .eikonal,
        .quark 0, .eikonal, .eikonal, .eikonal, .gluon, .eikonal, .eikonal, .gluon] }
  side := ![true, true, false, true, true]

/-- **[G.21]** Each vertex of the example reaches the target without the cut
Wilson line, even though the cycle has no Wilson-line path to either operator. -/
private theorem cyclePdf_isPDF : cyclePdf.IsPDF (.quark 0) := by
  refine
    { wf :=
        { no_external := by decide
          dual := by decide
          no_target_selfloop := by decide
          signature := by
            intro v sig hs
            fin_cases v
            · cases hs
            · exact .inr ⟨.quark 0, rfl, rfl⟩
            · cases hs; exact .inl rfl
            · cases hs; exact .inl rfl
            · cases hs; exact .inl rfl
          ct_pos := by intro v j; fin_cases v <;> simp [VertexKind.ctOrder]
          connected := FGraph.connected_of_root _ 0 fun v => by
            fin_cases v
            · rfl
            · exact .single ⟨0, rfl, rfl⟩
            · exact .single ⟨1, rfl, rfl⟩
            · exact .single ⟨2, rfl, rfl⟩
            · exact .single ⟨3, rfl, rfl⟩ }
      one_target := by decide
      ops := ⟨1, 2, by decide, rfl, rfl, rfl, rfl, by decide⟩
      no_current := by decide
      op_orient := by decide
      cut_ok := by intro h _; fin_cases h <;> trivial
      target_side := by decide
      wilson_reach := ?_ }
  intro v t ht
  have ht0 : ∀ t, cyclePdf.g.kind t = .target → t = 0 := by decide
  rw [ht0 t ht]
  fin_cases v
  · rfl
  · exact .single ⟨4, rfl, rfl, fun h => h.1.2.1 rfl⟩
  · exact .single ⟨6, rfl, rfl, fun h => h.1.2.1 rfl⟩
  · exact .single ⟨10, rfl, rfl, fun h => h.1.2.1 rfl⟩
  · exact .single ⟨13, rfl, rfl, fun h => h.1.2.1 rfl⟩

/-- **[GE.E9a]** B46. An admitted PDF graph contains an uncut eikonal segment
with neither end near an operator, and an emission with neither slot near. -/
theorem eikNear_cyclePdf :
    cyclePdf ∈ pdfGraphs 1 (.quark 0) 2 ∧
      Canon.isCut cyclePdf 8 = false ∧
      cyclePdf.g.pair 8 = 11 ∧
      findField cyclePdf 3 .eikonal 0 = some 8 ∧
      findField cyclePdf 3 .eikonal 1 = some 9 ∧
      eikNear (Γ := cyclePdf) 8 = false ∧
      eikNear (Γ := cyclePdf) 11 = false ∧
      eikNear (Γ := cyclePdf) 9 = false := by
  refine ⟨(Set.Finite.mem_toFinset _).mpr ⟨cyclePdf_isPDF, by decide⟩, ?_⟩
  decide

end DISFact.GE
