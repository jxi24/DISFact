import DISFact.Graphs.GraphExprExamples

/-!
# The root of the spanning tree ([GE.7a'], B127 (A))

The root is the photon vertex of smallest index among those with a line off the target, if any.
If all photon vertices have such a line, or none has, it is the photon vertex of smallest index (the
rule before 2026-12-23); without photon vertices (PDF graphs) it is vertex `0`, as before.
-/

namespace DISFact.GE.Canon

variable {nf : ℕ} {Γ : CutGraph nf}

/-- **[GE.7a10]** [GE.7a9] as a proposition: some half-edge at `v` is on a line off the target. -/
theorem hasOffTargetLine_iff (v : Fin Γ.g.nV) :
    hasOffTargetLine Γ v = true ↔ ∃ h, Γ.g.vtx h = v ∧ atTarget Γ h = false := by
  simp [hasOffTargetLine]

/-- **[GE.7a11] The root is a photon vertex with a line off the target**, if there is one. -/
theorem isRoot_hasOffTargetLine {u v : Fin Γ.g.nV} (hu : (Γ.g.kind u).photonFlavor.isSome = true)
    (ho : hasOffTargetLine Γ u = true) (hv : isRoot Γ v = true) :
    (Γ.g.kind v).photonFlavor.isSome = true ∧ hasOffTargetLine Γ v = true := by
  unfold isRoot at hv
  cases hf : (List.finRange Γ.g.nV).find? fun u =>
      (Γ.g.kind u).photonFlavor.isSome && hasOffTargetLine Γ u with
  | none =>
    have := List.find?_eq_none.mp hf u (List.mem_finRange u)
    exact absurd (Bool.and_eq_true_iff.mpr ⟨hu, ho⟩) this
  | some r =>
    rw [hf] at hv
    have hr := List.find?_some hf
    have hvr : v = r := by simpa using hv
    subst hvr
    exact Bool.and_eq_true_iff.mp hr

/-- **[GE.7a12] The old rule still holds** if all photon vertices have a line off the target, or
none has: the root is the photon vertex of smallest index, else vertex `0`. -/
theorem isRoot_eq_of_all_or_none
    (h : (∀ u, (Γ.g.kind u).photonFlavor.isSome = true → hasOffTargetLine Γ u = true) ∨
      ∀ u, (Γ.g.kind u).photonFlavor.isSome = true → hasOffTargetLine Γ u = false)
    (v : Fin Γ.g.nV) :
    isRoot Γ v = match (List.finRange Γ.g.nV).find? (fun u => (Γ.g.kind u).photonFlavor.isSome) with
      | some r => v == r
      | none => v.val == 0 := by
  rcases h with h | h
  · have hp : (fun u => (Γ.g.kind u).photonFlavor.isSome && hasOffTargetLine Γ u) =
        fun u => (Γ.g.kind u).photonFlavor.isSome := by
      funext u
      by_cases hu : (Γ.g.kind u).photonFlavor.isSome = true
      · rw [hu, h u hu]; rfl
      · rw [Bool.eq_false_of_not_eq_true hu]; rfl
    rw [isRoot, hp, Option.or_self]
    cases (List.finRange Γ.g.nV).find? (fun u => (Γ.g.kind u).photonFlavor.isSome) <;> rfl
  · have hp : (List.finRange Γ.g.nV).find? (fun u =>
        (Γ.g.kind u).photonFlavor.isSome && hasOffTargetLine Γ u) = none := by
      refine List.find?_eq_none.mpr fun u _ hu => ?_
      rw [Bool.and_eq_true] at hu
      rw [h u hu.1] at hu
      exact Bool.false_ne_true hu.2
    rw [isRoot, hp, Option.none_or]
    cases (List.finRange Γ.g.nV).find? (fun u => (Γ.g.kind u).photonFlavor.isSome) <;> rfl

/-- **[GE.7a17] With a photon vertex, the root is one**, whether or not it has a line off the target. -/
theorem isRoot_photonFlavor {u v : Fin Γ.g.nV} (hu : (Γ.g.kind u).photonFlavor.isSome = true)
    (hv : isRoot Γ v = true) : (Γ.g.kind v).photonFlavor.isSome = true := by
  unfold isRoot at hv
  split at hv
  · next r hr =>
    rw [eq_of_beq hv]
    rcases Option.or_eq_some_iff.mp hr with h | h
    · have h1 := List.find?_some h
      exact (Bool.and_eq_true_iff.mp h1).1
    · have h1 := List.find?_some h.2
      exact h1
  · next hn =>
    exact absurd hu (List.find?_eq_none.mp (Option.or_eq_none_iff.mp hn).2 u (List.mem_finRange u))

/-- **[GE.7a13a]** No photon vertex, in the Boolean form of [GE.7a']. -/
theorem no_photon_isSome (h : ∀ u, (Γ.g.kind u).photonFlavor = none) (u : Fin Γ.g.nV) :
    ¬ (Γ.g.kind u).photonFlavor.isSome = true := by
  rw [h u]; exact Bool.false_ne_true

/-- **[GE.7a13] Graphs without photon vertex** (PDF graphs [G.21]): the root is vertex `0`, as
before B127, so their routing did not change. -/
theorem isRoot_of_no_photon (h : ∀ u, (Γ.g.kind u).photonFlavor = none) (v : Fin Γ.g.nV) :
    isRoot Γ v = (v.val == 0) := by
  have hn : (List.finRange Γ.g.nV).find? (fun u => (Γ.g.kind u).photonFlavor.isSome) = none :=
    List.find?_eq_none.mpr fun u _ => no_photon_isSome h u
  rw [isRoot_eq_of_all_or_none (Or.inl fun u hu => absurd hu (no_photon_isSome h u)), hn]

/-- **[GE.7a14] The root of a PDF graph** is vertex `0`. -/
theorem isRoot_of_isPDF {b : Parton nf} (hp : Γ.IsPDF b) (v : Fin Γ.g.nV) :
    isRoot Γ v = (v.val == 0) :=
  isRoot_of_no_photon hp.no_current v

/-- **[GE.7a15] The root does not depend on the cut** (B25). -/
theorem isRoot_side (g : FGraph nf) (s s' : Fin g.nV → Bool) (v : Fin g.nV) :
    isRoot (⟨g, s⟩ : CutGraph nf) v = isRoot (⟨g, s'⟩ : CutGraph nf) v := by
  dsimp only [isRoot, hasOffTargetLine, atTarget]
  split <;> (rename_i h; simp only [h])

/-- **[GE.7a16] Example:** both photon vertices of `vertexCorrLeft` have a line off the target, and
the root is the left one, `1`. -/
example : (∀ u, ((vertexCorrLeft (0 : Fin 1)).g.kind u).photonFlavor.isSome = true →
      hasOffTargetLine (vertexCorrLeft (0 : Fin 1)) u = true) ∧
    ∀ v, isRoot (vertexCorrLeft (0 : Fin 1)) v = decide (v = 1) := by
  decide +kernel

end DISFact.GE.Canon
