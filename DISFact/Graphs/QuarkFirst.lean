import DISFact.Graphs.GraphExpr

/-!
# Quark lines first in the spanning tree (B94 item 4 (A))

On a graph without a cut Wilson line, the vertices reached from the root through quark lines off the
target have a quark line as their up half-edge. So a gluon that joins two of them is a chord, in every
labelling. Design: `NOTES/design-routing.md`.
-/

namespace DISFact

namespace GE

variable {nf : ℕ} {Γ : CutGraph nf}

/-- **[GE.7b8]** A vertex reached by the quark pass [GE.7b7] keeps the half-edge recorded there, a
quark line off the target. -/
theorem Canon.up_isQuarkLine (hW : Canon.hasCutWilson Γ = false) {v : Fin Γ.g.nV} {h : Fin Γ.g.nH}
    (hv : Canon.quarkSeed Γ v ≠ none) (hu : Canon.up Γ v = some h) :
    Canon.isQuarkLine Γ h = true ∧ Canon.atTarget Γ h = false := by
  have h1 : Canon.bfsSeed Γ v = Canon.quarkSeed Γ v := by
    unfold Canon.bfsSeed
    rw [hW]
    exact Canon.bfsFrom_mono _ _ _ v hv
  have h2 : Canon.bfs Γ v = Canon.quarkSeed Γ v := by
    unfold Canon.bfs
    rw [Canon.bfsFrom_mono _ _ _ v (by rw [h1]; exact hv), h1]
  unfold Canon.up at hu
  rw [h2] at hu
  obtain ⟨x, hx, hxh⟩ := Option.bind_eq_some_iff.mp hu
  simp only [id] at hxh
  subst hxh
  unfold Canon.quarkSeed at hx
  rcases Canon.bfsFrom_spec _ _ _ v _ hx with h3 | h3
  · unfold Canon.rootInit at h3
    split at h3 <;> simp at h3
  · have h4 := h3.1
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h4
    exact h4

/-- **[GE.7b9] A gluon on the quark line is a chord** (B94 item 4 (A)): a line that is not a quark
line, with both ends reached by the quark pass [GE.7b7], is not on the spanning tree. It holds for every
labelling of the graph. -/
theorem Canon.not_isTree_of_quarkSeed (hW : Canon.hasCutWilson Γ = false) {h : Fin Γ.g.nH}
    (h1 : Canon.quarkSeed Γ (Γ.g.vtx h) ≠ none)
    (h2 : Canon.quarkSeed Γ (Γ.g.vtx (Γ.g.pair h)) ≠ none)
    (hg : Canon.isQuarkLine Γ h = false) (hg' : Canon.isQuarkLine Γ (Γ.g.pair h) = false) :
    Canon.isTree Γ h = false := by
  rw [Bool.eq_false_iff]
  intro ht
  unfold Canon.isTree at ht
  rw [Bool.or_eq_true, beq_iff_eq, beq_iff_eq] at ht
  rcases ht with ht | ht
  · rw [(Canon.up_isQuarkLine hW h1 ht).1] at hg
    cases hg
  · rw [(Canon.up_isQuarkLine hW h2 ht).1] at hg'
    cases hg'

end GE

end DISFact
