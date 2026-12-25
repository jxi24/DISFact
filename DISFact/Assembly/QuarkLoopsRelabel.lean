import DISFact.Assembly.UVStruckGraph
import DISFact.Graphs.QuarkReturns

/-!
# The quark-line exponent does not depend on the labels (Q-CUTSIGN (a))

The number of uncut closed loops [GE.E12b1] is counted by least labels. It is the number of the
half-edge sets of the uncut closed walks, so it does not depend on the labels if no non-target vertex
has two outgoing quark half-edges of a flavour; with [GE.E12b22] neither does the exponent [GE.E12b].
Also: the struck-line graph with a returning cut has exponent `1` ([GE.E12b31]).
-/

namespace DISFact.GE

variable {nf : ℕ} {Γ : CutGraph nf}

/-- **[GE.E12b26]** Membership in a walk [GE.E12a], by the number of steps. -/
theorem mem_walkQuark_iff {n : ℕ} {h k : Fin Γ.g.nH} :
    k ∈ walkQuark n h ↔ ∃ j < n, (fun o : Option (Fin Γ.g.nH) => o.bind nextQuark)^[j + 1] (some h) = some k := by
  induction n generalizing h with
  | zero => simp [walkQuark]
  | succ n ih =>
    have hnone : ∀ j, (fun o : Option (Fin Γ.g.nH) => o.bind nextQuark)^[j] none = none := fun j =>
      Function.iterate_fixed rfl j
    unfold walkQuark
    cases e : nextQuark h with
    | none =>
      simp only [List.not_mem_nil, false_iff, not_exists, not_and]
      intro j _ hj
      rw [Function.iterate_succ_apply, Option.bind_some, e, hnone] at hj
      cases hj
    | some h' =>
      simp only [List.mem_cons, ih]
      constructor
      · rintro (rfl | ⟨j, hj, hk⟩)
        · exact ⟨0, n.succ_pos, by simpa using e⟩
        · exact ⟨j + 1, Nat.succ_lt_succ hj, by
            rw [Function.iterate_succ_apply, Option.bind_some, e]; exact hk⟩
      · rintro ⟨j, hj, hk⟩
        rw [Function.iterate_succ_apply, Option.bind_some, e] at hk
        cases j with
        | zero => exact .inl (Option.some.inj hk).symm
        | succ j => exact .inr ⟨j, Nat.lt_of_succ_lt_succ hj, hk⟩

/-- **[GE.E12b27]** A closed walk contains every half-edge reached from its start. -/
theorem mem_walkQuark_of_iterate {h k : Fin Γ.g.nH} (hc : h ∈ walkQuark Γ.g.nH h) {m : ℕ}
    (hk : (fun o : Option (Fin Γ.g.nH) => o.bind nextQuark)^[m + 1] (some h) = some k) :
    k ∈ walkQuark Γ.g.nH h := by
  obtain ⟨i, hi, hh⟩ := mem_walkQuark_iff.mp hc
  refine mem_walkQuark_iff.mpr ⟨m % (i + 1), lt_of_lt_of_le (Nat.mod_lt _ i.succ_pos) hi, ?_⟩
  have hp : ∀ a, (fun o : Option (Fin Γ.g.nH) => o.bind nextQuark)^[(i + 1) * a] (some h) = some h := fun a => by
    rw [Function.iterate_mul]; exact Function.iterate_fixed hh a
  have hm : m + 1 = (m % (i + 1) + 1) + (i + 1) * (m / (i + 1)) := by
    have := Nat.mod_add_div m (i + 1); omega
  rw [hm, Function.iterate_add_apply, hp] at hk
  exact hk

/-- **[GE.E12b28]** Each half-edge of a closed walk has the same closed walk, as a set. -/
theorem walkQuark_toFinset_eq {h k : Fin Γ.g.nH} (hc : h ∈ walkQuark Γ.g.nH h)
    (hk : k ∈ walkQuark Γ.g.nH h) :
    k ∈ walkQuark Γ.g.nH k ∧ (walkQuark Γ.g.nH k).toFinset = (walkQuark Γ.g.nH h).toFinset := by
  obtain ⟨i, hi, hh⟩ := mem_walkQuark_iff.mp hc
  obtain ⟨j, hj, hjk⟩ := mem_walkQuark_iff.mp hk
  -- the period `i + 1` also returns `k`
  have hkk : (fun o : Option (Fin Γ.g.nH) => o.bind nextQuark)^[i + 1] (some k) = some k := by
    rw [← hjk, ← Function.iterate_add_apply, Nat.add_comm, Function.iterate_add_apply, hh]
  have hck : k ∈ walkQuark Γ.g.nH k := mem_walkQuark_iff.mpr ⟨i, hi, hkk⟩
  -- `h` is reached from `k`
  have hback : (fun o : Option (Fin Γ.g.nH) => o.bind nextQuark)^[(i + 1) * (j + 1) - (j + 1)] (some k) = some h := by
    rw [← hjk, ← Function.iterate_add_apply, Nat.sub_add_cancel (Nat.le_mul_of_pos_left _ i.succ_pos),
      Function.iterate_mul]
    exact Function.iterate_fixed hh _
  refine ⟨hck, Finset.ext fun x => ?_⟩
  rw [List.mem_toFinset, List.mem_toFinset]
  constructor
  · intro hx
    obtain ⟨a, _, ha⟩ := mem_walkQuark_iff.mp hx
    refine mem_walkQuark_of_iterate hc (m := a + (j + 1)) ?_
    rw [show a + (j + 1) + 1 = (a + 1) + (j + 1) by omega, Function.iterate_add_apply, hjk]
    exact ha
  · intro hx
    obtain ⟨a, _, ha⟩ := mem_walkQuark_iff.mp hx
    refine mem_walkQuark_of_iterate hck (m := a + ((i + 1) * (j + 1) - (j + 1))) ?_
    rw [show a + ((i + 1) * (j + 1) - (j + 1)) + 1 = (a + 1) + ((i + 1) * (j + 1) - (j + 1)) by omega,
      Function.iterate_add_apply, hback]
    exact ha

/-- **[GE.E12b29]** The number of uncut closed loops [GE.E12b1] is the number of the half-edge sets of the
uncut closed walks. -/
theorem uncutFermionLoops_eq_card : uncutFermionLoops (Γ := Γ) =
    ((Finset.univ.filter fun h : Fin Γ.g.nH => h ∈ walkQuark Γ.g.nH h ∧
      ∀ k ∈ walkQuark Γ.g.nH h, Canon.isCut Γ k = false).image
        fun h => (walkQuark Γ.g.nH h).toFinset).card := by
  have hstart : ∀ h : Fin Γ.g.nH, h ∈ walkQuark Γ.g.nH h →
      (∃ f, Γ.g.field h = .quark f) ∧ Γ.g.kind (Γ.g.vtx h) ≠ .target := by
    intro h hc
    obtain ⟨i, _, hh⟩ := mem_walkQuark_iff.mp hc
    have hq : ∃ k, nextQuark h = some k := by
      cases e : nextQuark h with
      | some k => exact ⟨k, rfl⟩
      | none =>
        rw [Function.iterate_succ_apply, Option.bind_some, e, Function.iterate_fixed rfl] at hh
        cases hh
    have hp : ∃ k, nextQuark k = some h := by
      rw [Function.iterate_succ_apply'] at hh
      obtain ⟨k, _, hk⟩ := Option.bind_eq_some_iff.mp hh
      exact ⟨k, hk⟩
    constructor
    · obtain ⟨k, hk⟩ := hq
      unfold nextQuark at hk
      dsimp only at hk
      split at hk
      · cases hk
      · split at hk
        · rename_i f hf; exact ⟨f, hf⟩
        · cases hk
    · obtain ⟨k, hk⟩ := hp
      unfold nextQuark at hk
      dsimp only at hk
      split at hk
      · cases hk
      · rename_i hn
        split at hk
        · have hm := List.mem_of_getElem? hk
          have hv := (List.mem_filter.mp (List.mem_filter.mp hm).1).2
          rw [of_decide_eq_true hv]; exact hn
        · cases hk
  unfold uncutFermionLoops
  rw [← List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _)]
  refine Finset.card_nbij (fun h => (walkQuark Γ.g.nH h).toFinset) ?_ ?_ ?_
  · intro h hh
    simp only [List.toFinset_filter, List.toFinset_finRange, Finset.coe_filter, Finset.mem_univ, true_and,
      Set.mem_setOf_eq, Bool.and_eq_true, List.contains_iff_mem, List.all_eq_true, decide_eq_true_eq,
      Bool.not_eq_true'] at hh
    exact Finset.mem_image.mpr ⟨h, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hh.2.1, fun k hk => (hh.2.2 k hk).2⟩, rfl⟩
  · intro h hh k hk e
    simp only [List.toFinset_filter, List.toFinset_finRange, Finset.coe_filter, Finset.mem_univ, true_and,
      Set.mem_setOf_eq, Bool.and_eq_true, List.contains_iff_mem, List.all_eq_true, decide_eq_true_eq,
      Bool.not_eq_true'] at hh hk
    dsimp only at e
    have h1 : k ∈ walkQuark Γ.g.nH h := List.mem_toFinset.mp (e ▸ List.mem_toFinset.mpr hk.2.1)
    have h2 : h ∈ walkQuark Γ.g.nH k := List.mem_toFinset.mp (e ▸ List.mem_toFinset.mpr hh.2.1)
    exact le_antisymm (hh.2.2 k h1).1 (hk.2.2 h h2).1
  · intro s hs
    obtain ⟨h, hh, rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨hc, hu⟩ := (Finset.mem_filter.mp hh).2
    have hne : (walkQuark Γ.g.nH h).toFinset.Nonempty := ⟨h, List.mem_toFinset.mpr hc⟩
    have hm := List.mem_toFinset.mp (Finset.min'_mem _ hne)
    obtain ⟨m1, m2⟩ := walkQuark_toFinset_eq hc hm
    refine ⟨(walkQuark Γ.g.nH h).toFinset.min' hne, ?_, m2⟩
    have hall : ∀ k ∈ walkQuark Γ.g.nH ((walkQuark Γ.g.nH h).toFinset.min' hne), k ∈ walkQuark Γ.g.nH h :=
      fun k hk => List.mem_toFinset.mp (m2 ▸ List.mem_toFinset.mpr hk)
    obtain ⟨⟨f, hf⟩, ht⟩ := hstart _ m1
    simp only [List.toFinset_filter, List.toFinset_finRange, Finset.coe_filter, Finset.mem_univ, true_and,
      Set.mem_setOf_eq, Bool.and_eq_true, List.contains_iff_mem, List.all_eq_true, decide_eq_true_eq,
      Bool.not_eq_true']
    exact ⟨⟨by rw [hf], by simpa using ht⟩, m1, fun k hk =>
      ⟨Finset.min'_le _ _ (List.mem_toFinset.mpr (hall k hk)), hu k (hall k hk)⟩⟩

/-- **[GE.E12b30] The exponent [GE.E12b] does not depend on the labels** if no non-target vertex has two outgoing
half-edges of a field. -/
theorem closedFermionLoops_relabel (σV : Equiv.Perm (Fin Γ.g.nV)) (σH : Equiv.Perm (Fin Γ.g.nH))
    (hu : ∀ v, Γ.g.kind v ≠ .target → ∀ f',
      ((hList Γ v).filter fun h => Γ.g.field h = .quark f').length ≤ 1) :
    closedFermionLoops (Γ := Γ.relabel σV σH) = closedFermionLoops (Γ := Γ) := by
  refine closedFermionLoops_relabel_of_uncut σV σH ?_
  have hw : ∀ h : Fin Γ.g.nH, walkQuark (Γ := Γ.relabel σV σH) Γ.g.nH (σH h) =
      (walkQuark Γ.g.nH h).map σH := fun h => walkQuark_unrelabel_of_nt hu _ h
  have hl : ∀ l : List (Fin Γ.g.nH), (l.map σH).toFinset = l.toFinset.map σH.toEmbedding := fun l => by
    ext x
    simp only [List.mem_toFinset, List.mem_map, Finset.mem_map, Equiv.coe_toEmbedding]
  rw [uncutFermionLoops_eq_card, uncutFermionLoops_eq_card,
    ← Finset.card_image_of_injective _ (Finset.map_injective σH.toEmbedding), Finset.image_image]
  refine congrArg Finset.card (Finset.ext fun s => ?_)
  refine Finset.mem_image.trans (Iff.trans ?_ Finset.mem_image.symm)
  have hiff : ∀ h : Fin Γ.g.nH, (σH h ∈ walkQuark (Γ := Γ.relabel σV σH) Γ.g.nH (σH h) ∧
      ∀ k ∈ walkQuark (Γ := Γ.relabel σV σH) Γ.g.nH (σH h), Canon.isCut (Γ.relabel σV σH) k = false) ↔
      (h ∈ walkQuark Γ.g.nH h ∧ ∀ k ∈ walkQuark Γ.g.nH h, Canon.isCut Γ k = false) := fun h => by
    rw [hw h]
    refine and_congr (List.mem_map_of_injective σH.injective) ?_
    constructor
    · intro H k hk
      exact (isCut_relabel Γ σV σH k).symm.trans (H (σH k) (List.mem_map_of_mem hk))
    · intro H k hk
      obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hk
      exact (isCut_relabel Γ σV σH m).trans (H m hm)
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨h, rfl⟩ := σH.surjective y
    exact ⟨h, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hiff h).mp (Finset.mem_filter.mp hy).2⟩,
      ((congrArg List.toFinset (hw h)).trans (hl _)).symm⟩
  · rintro ⟨h, hh, rfl⟩
    exact ⟨σH h, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hiff h).mpr (Finset.mem_filter.mp hh).2⟩,
      (congrArg List.toFinset (hw h)).trans (hl _)⟩

/-- **[GE.E12b31] A struck-line graph whose quark line returns:** the self-energy of the struck quark line with
the first gluon vertex `3` right and the second one `4` left of the cut. The exponent is `1`; on the cut with both
left it is `0`. -/
theorem closedFermionLoops_struck_return :
    closedFermionLoops (Γ := ⟨(seG (0 : Fin 1) true true).g, ![true, true, false, false, true]⟩) = 1 ∧
      closedFermionLoops (Γ := seG (0 : Fin 1) true true) = 0 := by
  decide

end DISFact.GE
