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

/-- **[GE.7b7]** Starting with more visited vertices preserves reachability after
the same number of sweeps, even when the chosen parent edges differ. -/
theorem Canon.bfsFrom_reaches (allowed : Fin Γ.g.nH → Bool) (a b : Canon.VisMap Γ)
    (hab : ∀ v, a v ≠ none → b v ≠ none) (n : ℕ) :
    ∀ v, Canon.bfsFrom Γ allowed a n v ≠ none → Canon.bfsFrom Γ allowed b n v ≠ none := by
  induction n with
  | zero => exact hab
  | succ n ih =>
    suffices sweep : ∀ (l : List (Fin Γ.g.nH)) (x y : Canon.VisMap Γ),
        (∀ v, x v ≠ none → y v ≠ none) → ∀ v,
        l.foldl (Canon.stepFn Γ allowed) x v ≠ none →
        l.foldl (Canon.stepFn Γ allowed) y v ≠ none from
      sweep (List.finRange Γ.g.nH) _ _ ih
    intro l
    induction l with
    | nil => exact fun _ _ h => h
    | cons h l hl =>
      intro x y hxy
      apply hl (Canon.stepFn Γ allowed x h) (Canon.stepFn Γ allowed y h)
      intro v hv
      by_cases hx : x v ≠ none
      · rw [Canon.stepFn_mono allowed y h v (hxy v hx)]; exact hxy v hx
      rcases Canon.stepFn_cases allowed x h with e | ⟨ha, -, hp, e⟩
      · rw [e] at hv
        exact absurd hv hx
      by_cases he : v = Γ.g.vtx h
      · rw [he]
        exact Canon.stepFn_grow allowed y h ha (hxy _ hp)
      rw [e, Function.update_of_ne he] at hv
      exact absurd hv hx

/-- **[GE.7b7]** Every vertex reached by the original off-target quark search
is still reached after prioritizing lines incident to a photon. -/
theorem Canon.quarkSeed_of_reached {v : Fin Γ.g.nV}
    (hv : Canon.bfsFrom Γ (fun h => Canon.isQuarkLine Γ h && !Canon.atTarget Γ h)
      (Canon.rootInit Γ) Γ.g.nV v ≠ none) : Canon.quarkSeed Γ v ≠ none := by
  unfold Canon.quarkSeed
  refine Canon.bfsFrom_reaches _ _ _ ?_ _ v hv
  intro w hw
  rwa [Canon.bfsFrom_mono _ _ _ w hw]

/-- **[GE.7b7]** Both phases record only off-target quark lines. -/
theorem Canon.quarkSeed_allowed {v : Fin Γ.g.nV} {h : Fin Γ.g.nH}
    (hx : Canon.quarkSeed Γ v = some (some h)) :
    Canon.isQuarkLine Γ h = true ∧ Canon.atTarget Γ h = false := by
  unfold Canon.quarkSeed at hx
  rcases Canon.bfsFrom_spec _ _ _ v _ hx with h3 | h3
  · rcases Canon.bfsFrom_spec _ _ _ v _ h3 with h0 | h0
    · unfold Canon.rootInit at h0
      split at h0 <;> simp at h0
    · have ha := h0.1
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at ha
      exact ha.1
  · have h4 := h3.1
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h4
    exact h4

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
  exact Canon.quarkSeed_allowed hx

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
