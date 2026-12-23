import DISFact.Assembly.RouteTree
import DISFact.Graphs.QuarkFirst

/-!
# [R.15a.3.p2.v90] A gluon between two vertices of the quark-line pass is a chord

The spanning-tree search [GE.7b6] visits the quark lines off the target first [GE.7b7]. A line that is not a quark
line, with both ends reached by that pass, carries a loop coordinate in every labelling. This is the
graph-independent part of the file of the same name on `agent-p3-k2` (same names and IDs), used here for
[R.15a.3.E.h2n17].
-/

namespace DISFact

namespace GE

variable {nf : ℕ} {Γ : CutGraph nf}

section Relabel

variable {σV : Equiv.Perm (Fin Γ.g.nV)} {σH : Equiv.Perm (Fin Γ.g.nH)}

/-- **[R.15a.3.p2.v90d]** The quark-line pass [GE.7b7] on a relabelled graph, at an old vertex. -/
def SeenK (Γ : CutGraph nf) (σV : Equiv.Perm (Fin Γ.g.nV)) (σH : Equiv.Perm (Fin Γ.g.nH)) (n : ℕ)
    (w : Fin Γ.g.nV) : Prop :=
  Canon.bfsFrom (Γ.relabel σV σH) (fun h => Canon.isQuarkLine (Γ.relabel σV σH) h &&
    !Canon.atTarget (Γ.relabel σV σH) h) (Canon.rootInit (Γ.relabel σV σH)) n (σV w) ≠ none

/-- **[R.15a.3.p2.v90d]** The quark-line test [GE.7a8] transports. -/
theorem Canon.isQuarkLine_relabel (h : Fin Γ.g.nH) :
    Canon.isQuarkLine (Γ.relabel σV σH) (σH h) = Canon.isQuarkLine Γ h := by
  have : (Γ.relabel σV σH).g.field (σH h) = Γ.g.field h :=
    congrArg Γ.g.field (σH.symm_apply_apply h)
  unfold Canon.isQuarkLine
  rw [this]

/-- **[R.15a.3.p2.v90d]** One more sweep sees a neighbour along a quark line off the target. -/
theorem SeenK.step {n : ℕ} (h : Fin Γ.g.nH) (hk : Canon.isQuarkLine Γ h = true)
    (ha : Canon.atTarget Γ h = false) (hp : SeenK Γ σV σH n (Γ.g.vtx (Γ.g.pair h))) :
    SeenK Γ σV σH (n + 1) (Γ.g.vtx h) := by
  have e1 : (Γ.relabel σV σH).g.vtx (σH h) = σV (Γ.g.vtx h) := relabel_vtx Γ σV σH h
  have e2 : (Γ.relabel σV σH).g.vtx ((Γ.relabel σV σH).g.pair (σH h)) =
      σV (Γ.g.vtx (Γ.g.pair h)) := by rw [relabel_pair, relabel_vtx]
  have ha' : Canon.atTarget (Γ.relabel σV σH) (σH h) = false := by
    rw [← ha]
    simp only [Canon.atTarget, relabel_pair, relabel_vtx, relabel_kind]
  have h1 := Canon.bfsFrom_step (Γ := Γ.relabel σV σH)
    (allowed := fun h => Canon.isQuarkLine (Γ.relabel σV σH) h &&
      !Canon.atTarget (Γ.relabel σV σH) h)
    (init := Canon.rootInit (Γ.relabel σV σH)) (n := n) (σH h)
    ((Bool.and_eq_true _ _).mpr ⟨(Canon.isQuarkLine_relabel h).trans hk, by simp [ha']⟩)
    (by rw [e2]; exact hp)
  rw [e1] at h1
  exact h1

/-- **[R.15a.3.p2.v90d]** A seen vertex stays seen. -/
theorem SeenK.succ {n : ℕ} {w : Fin Γ.g.nV} (h : SeenK Γ σV σH n w) : SeenK Γ σV σH (n + 1) w :=
  Canon.bfsFrom_succ h

/-- **[R.15a.3.p2.v90e]** A line that is not a quark line carries a loop coordinate of the canonical
routing of every labelling, in the old labels, if the quark-line pass reaches both its ends. -/
theorem exists_coord_unrelabel_of_seenK (hwf : Γ.g.WellFormed)
    (hW : Canon.hasCutWilson Γ = false) {S : Finset (Fin (Γ.relabel σV σH).g.nV)}
    {R' : MomentumRouting (Γ.relabel σV σH)}
    (hR : canonicalRoutingAvoiding (Γ.relabel σV σH) S = some R') {h : Fin Γ.g.nH}
    (h1 : Canon.isQuarkLine Γ h = false) (h2 : Canon.isQuarkLine Γ (Γ.g.pair h) = false)
    (s1 : SeenK Γ σV σH Γ.g.nV (Γ.g.vtx h))
    (s2 : SeenK Γ σV σH Γ.g.nV (Γ.g.vtx (Γ.g.pair h))) :
    ∃ j, R'.unrelabel.coord j = h ∨ R'.unrelabel.coord j = Γ.g.pair h := by
  have hW' : Canon.hasCutWilson (Γ.relabel σV σH) = false := by
    unfold Canon.hasCutWilson at hW ⊢
    rw [List.any_eq_false] at hW ⊢
    intro x _
    obtain ⟨h, rfl⟩ := σH.surjective x
    rw [Canon.cutWilson_relabel]
    exact hW h (List.mem_finRange h)
  have ht : Canon.isTree (Γ.relabel σV σH) (σH h) = false := by
    refine Canon.not_isTree_of_quarkSeed hW' ?_ ?_ ((Canon.isQuarkLine_relabel h).trans h1) ?_
    · rw [relabel_vtx]; exact s1
    · rw [relabel_pair, relabel_vtx]; exact s2
    · rw [relabel_pair]; exact (Canon.isQuarkLine_relabel _).trans h2
  obtain ⟨j, hj⟩ := exists_coord_of_not_isTree hR (h := σH h) (fun e => by
    rw [relabel_pair] at e
    exact hwf.no_external h (σH.injective e)) ht
  rw [relabel_pair] at hj
  exact ⟨j, hj.imp (σH.symm_apply_eq.mpr ·) (σH.symm_apply_eq.mpr ·)⟩

end Relabel

end GE

end DISFact
