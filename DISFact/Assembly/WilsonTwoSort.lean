import DISFact.Assembly.OrderOneWardSum

/-!
# [P4.h12.b] Slot order of a target with two gluon legs

The slot order [GE.E11] of a four-leg target. The two gluon legs can have the same key; the sort is stable, so they stay in the
order of their half-edges.
-/

namespace DISFact

namespace OrderTwo

open _root_.DISFact.GE CtGraphs OrderOne

variable {nf : ℕ}

/-- **[P4.h12.b.s1]** A list without repetition has no pair in both orders. -/
theorem not_pair_both {α : Type*} {m : List α} (hn : m.Nodup) {a b : α} (h1 : [a, b].Sublist m) (h2 : [b, a].Sublist m) : False := by
  induction m with
  | nil => simp at h1
  | cons x m ih =>
    have hx := (List.nodup_cons.1 hn)
    rcases List.sublist_cons_iff.1 h1 with h1 | ⟨r, hr, h1⟩ <;> rcases List.sublist_cons_iff.1 h2 with h2 | ⟨r', hr', h2⟩
    · exact ih hx.2 h1 h2
    · obtain ⟨rfl, rfl⟩ := List.cons.inj hr'
      exact hx.1 (h1.subset (by simp))
    · obtain ⟨rfl, rfl⟩ := List.cons.inj hr
      exact hx.1 (h2.subset (by simp))
    · obtain ⟨rfl, rfl⟩ := List.cons.inj hr
      obtain ⟨h, rfl⟩ := List.cons.inj hr'
      subst h
      exact hx.1 (h1.subset (by simp))

/-- **[P4.h12.b.s2] Stable sort by a key:** the sorted list of a repetition-free list `l` is the list `l'` with the same elements in
which every pair is in key order, and in the order of `l` when the keys agree. -/
theorem mergeSort_eq_of_key {α : Type*} (key : α → ℕ) {l l' : List α} (hl : l.Nodup) (hp : l.Perm l')
    (h : l'.Pairwise fun a b => key a < key b ∨ (key a = key b ∧ [a, b].Sublist l)) :
    (l.mergeSort fun a b => decide (key a ≤ key b)) = l' := by
  set m := l.mergeSort fun a b => decide (key a ≤ key b) with hm
  have tr : ∀ a b c : α, decide (key a ≤ key b) = true → decide (key b ≤ key c) = true → decide (key a ≤ key c) = true :=
    fun a b c h1 h2 => by simp only [decide_eq_true_eq] at *; omega
  have to : ∀ a b : α, (decide (key a ≤ key b) || decide (key b ≤ key a)) = true :=
    fun a b => by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
  have hs : m.Pairwise fun a b => decide (key a ≤ key b) = true := List.pairwise_mergeSort tr to l
  have hpm : m.Perm l := List.mergeSort_perm l _
  have hmn : m.Nodup := hpm.nodup_iff.2 hl
  have hm' : m.Pairwise fun a b => key a < key b ∨ (key a = key b ∧ [a, b].Sublist m) := by
    rw [List.pairwise_iff_forall_sublist]
    intro a b hab
    have h1 := (List.pairwise_iff_forall_sublist.1 hs) hab
    simp only [decide_eq_true_eq] at h1
    rcases lt_or_eq_of_le h1 with h1 | h1
    · exact Or.inl h1
    · exact Or.inr ⟨h1, hab⟩
  have h' : l'.Pairwise fun a b => key a < key b ∨ (key a = key b ∧ [a, b].Sublist m) :=
    h.imp fun {a b} hab => hab.imp id fun ⟨h1, h2⟩ => ⟨h1, List.pair_sublist_mergeSort tr to (by simp [h1]) h2⟩
  refine List.Perm.eq_of_pairwise (le := fun a b => key a < key b ∨ (key a = key b ∧ [a, b].Sublist m)) ?_ hm' h' (hpm.trans hp)
  intro a b _ _ h1 h2
  rcases h1 with h1 | ⟨h1, h1'⟩ <;> rcases h2 with h2 | ⟨h2, h2'⟩
  · omega
  · omega
  · omega
  · exact (not_pair_both hmn h1' h2').elim

/-- **[P4.h12.b.s3]** Slot order [GE.E11] of a target with four legs. -/
theorem targetFactorEdges_four {Γ : CutGraph nf} (t : Term Γ) (v : Fin Γ.g.nV) {l' : List (Fin Γ.g.nH)}
    (hl : (hList Γ v).length = 4) (hp : (hList Γ v).Perm l')
    (h : l'.Pairwise fun a b => targetLegOrderKey (Γ := Γ) a < targetLegOrderKey b ∨
      (targetLegOrderKey (Γ := Γ) a = targetLegOrderKey b ∧ [a, b].Sublist (hList Γ v))) :
    targetFactorEdges t v = l' := by
  unfold targetFactorEdges
  simp only [show 3 ≤ (hList Γ v).length by omega, ite_true]
  exact mergeSort_eq_of_key _ ((List.nodup_finRange _).filter _) hp h

end OrderTwo

end DISFact
