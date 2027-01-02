import DISFact.Graphs.FusionWilsonTarget

/-!
# [GE.E32f1] Ordered target legs on a selected fusion PDF

The external-leg test in the selector is a multiset equality. The
unique target identifies the vertex list with the tested half-edges.
The ordering lemma [GE.E11] then puts the left gluon first.
-/

namespace DISFact.GE

variable {nf : ℕ} {Γ : CutGraph nf}

/-- **[GE.E32f1]** The selected target in a PDF has exactly the left
and right gluon slots required by the amplitude form of D1. -/
theorem fusionTarget_order {b : Parton nf} (ok : Γ.IsPDF b) (t : Term Γ)
    {v : Fin Γ.g.nV} (ht : fusionTarget Γ = some v) :
    (targetFactorEdges t v).map (fun h => (Γ.g.field h, Γ.side (Γ.g.vtx (Γ.g.pair h)))) =
      [(.gluon, true), (.gluon, false)] := by
  unfold fusionTarget at ht
  split at ht
  · rename_i hsel
    have hv : Γ.g.kind v = .target := by simpa using List.find?_some ht
    obtain ⟨w, hw⟩ := Finset.card_eq_one.mp ok.one_target
    have unique (u) : Γ.g.kind u = .target ↔ u = w := by
      have hm : u ∈ Γ.verticesOfKind .target ↔ u = w := by rw [hw]; simp
      simpa [CutGraph.verticesOfKind] using hm
    have hvw := (unique v).mp hv
    let S := (List.finRange Γ.g.nH).filter fun h => Γ.g.kind (Γ.g.vtx h) == .target
    have eq : hList Γ v = S := by
      apply List.filter_congr
      intro h _
      rw [Bool.eq_iff_iff]
      simp [unique, hvw]
    let f := fun h => (Γ.g.field h, Γ.side (Γ.g.vtx (Γ.g.pair h)))
    have pair : Multiset.map f (S : Multiset _) = {(.gluon, true), (.gluon, false)} := hsel.1
    obtain ⟨l, ml, fl, rest⟩ := (Multiset.map_eq_cons f _ _ _).mpr pair
    obtain ⟨r, er, fr⟩ := Multiset.map_eq_singleton.mp rest
    have hp : (hList Γ v).Perm [l, r] := by
      rw [eq]
      apply Multiset.coe_eq_coe.mp
      rw [← Multiset.cons_erase ml, er]
      rfl
    rw [targetFactorEdges_opposite hp (congrArg Prod.snd fl) (congrArg Prod.snd fr)]
    change [f l, f r] = _
    rw [fl, fr]
  · contradiction

/-- **[GE.E32f1]** D1 supplies the full filtered exchange premise of
`pdfWilsonPre_zero` for every PDF accepted by the target selector. -/
theorem fusionTarget_flipWilson {b : Parton nf} (ok : Γ.IsPDF b) (t : Term Γ)
    {v : Fin Γ.g.nV} (ht : fusionTarget Γ = some v) (d1 : WilsonPairD1 t.kin.T)
    (h : Fin Γ.g.nH) (L : FullLoop Γ) (σ : Assign Γ) :
    targetFactor t (flipWilson h σ) L v = targetFactor t σ L v :=
  targetFactor_flipWilson (fusionTarget_order ok t ht) d1 h L σ

end DISFact.GE
