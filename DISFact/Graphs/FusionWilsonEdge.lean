import DISFact.Graphs.FusionWilsonSum

/-!
# [GE.E32f1] Locate the Wilson-line gluon on the target

The eikonal vertex signature supplies exactly one gluon. The staged
fusion selector rules out internal gluon lines, so the opposite end
is at the unique target, independently of the half-edge ordering.
-/

namespace DISFact.GE

variable {nf : ℕ} {Γ : CutGraph nf}

/-- **[GE.E32f1]** The unique gluon at an eikonal vertex is the entry
read by the first gluon lookup of the Wilson vertex rule. -/
private theorem fusionWilson_lookup (wf : Γ.g.WellFormed) {w : Fin Γ.g.nV}
    (hw : Γ.g.kind w = .eikonalG) :
    ∃ i, Γ.g.field i = .gluon ∧ Γ.g.vtx i = w ∧ findField Γ w .gluon 0 = some i := by
  let es := (hList Γ w).filter fun e => Γ.g.field e = FieldKind.gluon
  have hlen : es.length = ((Γ.g.halfEdgesAt w).val.map Γ.g.field).count .gluon := by
    rw [Multiset.count_map, FGraph.halfEdgesAt, Fin.univ_def]
    simp [es, hList, eq_comm]
  have hs : (Γ.g.kind w).signature =
      some ({.eikonal, .eikonal, .gluon} : Multiset (FieldKind nf)) := by
    rw [hw]
    rfl
  rcases wf.signature w _ hs with sig | ⟨_, hop, _⟩
  · have one : es.length = 1 := by rw [hlen]; simp [sig]
    obtain ⟨i, hi⟩ := List.length_eq_one_iff.mp one
    have mem : i ∈ es := by rw [hi]; simp
    have pair : Γ.g.field i = .gluon ∧ Γ.g.vtx i = w := by simpa [es, hList] using mem
    refine ⟨i, pair.1, pair.2, ?_⟩
    change es[0]? = some i
    rw [hi]
    rfl
  · rw [hw] at hop
    cases hop

/-- **[GE.E32f1]** Every gluon at a Wilson vertex of an accepted PDF
graph comes directly from the selected target. -/
theorem fusionWilson_edge {b : Parton nf} (ok : Γ.IsPDF b) {v : Fin Γ.g.nV}
    (target : fusionTarget Γ = some v) {w : Fin Γ.g.nV} (hw : Γ.g.kind w = .eikonalG) :
    ∃ h, Γ.g.field h = .gluon ∧ Γ.g.vtx h = v ∧ Γ.g.vtx (Γ.g.pair h) = w ∧
      findField Γ w .gluon 0 = some (Γ.g.pair h) := by
  obtain ⟨i, hi, iw, lookup⟩ := fusionWilson_lookup ok.wf hw
  have hg : Γ.g.field (Γ.g.pair i) = .gluon := by rw [ok.wf.dual, hi]; rfl
  refine ⟨Γ.g.pair i, hg, ?_, by rw [Γ.g.pair_invol, iw], by rw [Γ.g.pair_invol, lookup]⟩
  unfold fusionTarget at target
  split at target
  next scope =>
    have hv : Γ.g.kind v = .target := by simpa using List.find?_some target
    have hp : Γ.g.kind (Γ.g.vtx (Γ.g.pair i)) = .target := by
      by_contra hn
      have empty := scope.2.2
      rcases lt_or_gt_of_ne (ok.wf.no_external i) with hlt | hgt
      · have mem : Γ.g.pair i ∈ innerGluonReps (Γ := Γ) := by
          simp [innerGluonReps, gluonReps, Γ.g.pair_invol, hlt, hg, iw, hw, hn]
        simp [empty] at mem
      · have mem : i ∈ innerGluonReps (Γ := Γ) := by
          simp [innerGluonReps, gluonReps, hgt, hi, iw, hw, hn]
        simp [empty] at mem
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp ok.one_target
    have eq (u : Fin Γ.g.nV) (hu : Γ.g.kind u = .target) : u = x := by
      have mem : u ∈ Γ.verticesOfKind .target := by simp [CutGraph.verticesOfKind, hu]
      simpa [hx] using mem
    exact (eq _ hp).trans (eq _ hv).symm
  next => cases target

end DISFact.GE
