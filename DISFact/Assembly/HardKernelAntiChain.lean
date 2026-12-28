import DISFact.Assembly.HardKernelAntiRoute

/-!
# The fermion flow of the reversed graph (P4.h13.d)

On a well-formed graph without operator vertices the step [GE.E12] of the reversed graph is the inverse step: if the flow goes from `h` to
`h'`, the reversed flow goes from `pair h'` to `pair h`. So a walk [GE.E12a] that ends at `k` is, on the reversed graph, the walk from
`pair k` through the paired half-edges in the opposite order.
-/

namespace DISFact.GE

variable {nf : ℕ} {Γ : CutGraph nf}

/-- **[P4.h13.d1]** A species that occurs at most once at a vertex is found at its half-edge. -/
theorem findField_eq_of_count {v : Fin Γ.g.nV} {k : FieldKind nf} {h : Fin Γ.g.nH} (hv : Γ.g.vtx h = v) (hk : Γ.g.field h = k)
    (h1 : ((Γ.g.halfEdgesAt v).val.map Γ.g.field).count k ≤ 1) : findField Γ v k 0 = some h := by
  classical
  have hu : ∀ e, Γ.g.vtx e = v → Γ.g.field e = k → e = h := by
    intro e he hf
    rw [Multiset.count_map] at h1
    have hc : ((Γ.g.halfEdgesAt v).filter fun a => k = Γ.g.field a).card ≤ 1 := h1
    refine Finset.card_le_one.1 hc e ?_ h ?_ <;> simp [FGraph.halfEdgesAt, *]
  have hm : h ∈ (hList Γ v).filter fun e => Γ.g.field e = k := by simp [hList, hv, hk]
  unfold findField
  cases hl : (hList Γ v).filter fun e => Γ.g.field e = k with
  | nil => rw [hl] at hm; simp at hm
  | cons a l =>
    have ha : a ∈ (hList Γ v).filter fun e => Γ.g.field e = k := by rw [hl]; exact List.mem_cons_self
    have ha' : Γ.g.vtx a = v ∧ Γ.g.field a = k := by simpa [hList, and_comm] using ha
    simp [hu a ha'.1 ha'.2]

/-- **[P4.h13.d2]** A quark species occurs at most once at a vertex other than the target and the operators. -/
theorem count_quark_le_one (hwf : Γ.g.WellFormed) (hop : ∀ v a, Γ.g.kind v ≠ .pdfOp a) {v : Fin Γ.g.nV}
    (hv : Γ.g.kind v ≠ .target) (f : Fin nf) : ((Γ.g.halfEdgesAt v).val.map Γ.g.field).count (.quark f) ≤ 1 := by
  have key : ∀ k : VertexKind nf, k ≠ .target → ∃ sig, k.signature = some sig ∧ sig.count (.quark f) ≤ 1 := by
    intro k hk
    cases k with
    | target => exact absurd rfl hk
    | pdfOp a => cases a <;> refine ⟨_, rfl, ?_⟩ <;> simp [Multiset.count_cons, Multiset.count_singleton] <;> split_ifs <;> simp
    | _ => refine ⟨_, rfl, ?_⟩ <;> simp [Multiset.count_cons, Multiset.count_singleton] <;> split_ifs <;> simp
  obtain ⟨sig, h1, h2⟩ := key _ hv
  rcases hwf.signature v sig h1 with h | ⟨a, ha, -⟩
  · rw [h]; exact h2
  · exact absurd ha (hop v a)

/-- **[P4.h13.d3] One step of the reversed flow.** -/
theorem nextQuark_rev (hwf : Γ.g.WellFormed) (hop : ∀ v a, Γ.g.kind v ≠ .pdfOp a) {h h' : Fin Γ.g.nH}
    (hn : nextQuark (Γ := Γ) h = some h') : nextQuark (Γ := Γ.rev) (Γ.g.pair h') = some (Γ.g.pair h) := by
  have hdd : ∀ k : FieldKind nf, k.dual.dual = k := fun k => by cases k <;> rfl
  unfold nextQuark at hn
  dsimp only at hn
  split_ifs at hn with hT
  cases hf : Γ.g.field h with
  | quark f =>
    rw [hf] at hn
    dsimp only at hn
    obtain ⟨hv', hf'⟩ := findField_spec' _ _ _ hn
    have hT' : ¬ Γ.rev.g.kind (Γ.rev.g.vtx (Γ.rev.g.pair (Γ.g.pair h'))) = .target := by
      change ¬ Γ.g.kind (Γ.g.vtx (Γ.g.pair (Γ.g.pair h'))) = .target
      rwa [Γ.g.pair_invol, hv']
    have hfr : (Γ.g.field (Γ.g.pair h')).dual = .quark f := by
      rw [hwf.dual, hdd, hf']
    have hrw := CutGraph.wellFormed_rev hwf hop
    unfold nextQuark
    dsimp only
    rw [ite_eq_right hT', hfr]
    refine findField_eq_of_count (Γ := Γ.rev) ?_ ?_ (count_quark_le_one hrw hop hT' f)
    · change Γ.g.vtx (Γ.g.pair h) = Γ.g.vtx (Γ.g.pair (Γ.g.pair h'))
      rw [Γ.g.pair_invol, hv']
    · change (Γ.g.field (Γ.g.pair h)).dual = _
      rw [hwf.dual, hdd, hf]
  | _ => rw [hf] at hn; simp at hn

/-- **[P4.h13.d4]** A walk [GE.E12a] is a chain of steps. -/
theorem isChain_walkQuark : ∀ (n : ℕ) (h : Fin Γ.g.nH),
    List.IsChain (fun a b => nextQuark (Γ := Γ) a = some b) (h :: walkQuark (Γ := Γ) n h)
  | 0, _ => by simp [walkQuark]
  | n + 1, h => by
    cases hn : nextQuark (Γ := Γ) h with
    | none => simp [walkQuark, hn]
    | some h' =>
      have := isChain_walkQuark n h'
      simp only [walkQuark, hn]
      exact List.isChain_cons_cons.2 ⟨hn, this⟩

/-- **[P4.h13.d4]** A chain of steps whose last half-edge has no next one is the walk from its start. -/
theorem walkQuark_eq_of_isChain : ∀ (l : List (Fin Γ.g.nH)) (h : Fin Γ.g.nH) (n : ℕ), l.length ≤ n →
    List.IsChain (fun a b => nextQuark (Γ := Γ) a = some b) (h :: l) →
    nextQuark (Γ := Γ) ((h :: l).getLast (by simp)) = none → walkQuark (Γ := Γ) n h = l
  | [], h, n, _, _, he => by
    cases n with
    | zero => rfl
    | succ n => simp only [List.getLast_singleton] at he; simp [walkQuark, he]
  | a :: l, h, 0, hl, _, _ => by simp at hl
  | a :: l, h, n + 1, hl, hc, he => by
    obtain ⟨h1, h2⟩ := List.isChain_cons_cons.1 hc
    have := walkQuark_eq_of_isChain l a n (by simpa using hl) h2 (by simpa using he)
    simp [walkQuark, h1, this]

/-- **[P4.h13.d5] The reversed walk:** for a chain of steps `hs` starting at a target leg, the reversed graph walks from the pair of
its last half-edge through the paired half-edges in the opposite order. -/
theorem walkQuark_rev (hwf : Γ.g.WellFormed) (hop : ∀ v a, Γ.g.kind v ≠ .pdfOp a) {h : Fin Γ.g.nH} {l : List (Fin Γ.g.nH)}
    (hc : List.IsChain (fun a b => nextQuark (Γ := Γ) a = some b) (h :: l)) (hT : Γ.g.kind (Γ.g.vtx h) = .target)
    {n : ℕ} (hn : l.length ≤ n) {k : Fin Γ.g.nH} {l' : List (Fin Γ.g.nH)} (hr : ((h :: l).reverse.map Γ.g.pair) = k :: l') :
    walkQuark (Γ := Γ.rev) n k = l' := by
  have hlen : l'.length = l.length := by simpa using (congrArg List.length hr).symm
  refine walkQuark_eq_of_isChain (Γ := Γ.rev) l' k n (hlen ▸ hn) ?_ ?_
  · rw [← hr, List.isChain_map, List.isChain_reverse]
    exact hc.imp fun a b hab => nextQuark_rev hwf hop hab
  · have e : (k :: l').getLast (by simp) = Γ.g.pair h := by
      have : (k :: l').getLast? = some (Γ.g.pair h) := by rw [← hr]; simp
      rw [List.getLast?_eq_some_getLast (by simp)] at this
      exact Option.some.inj this
    rw [e]
    unfold nextQuark
    dsimp only
    refine ite_eq_left ?_
    change Γ.g.kind (Γ.g.vtx (Γ.g.pair (Γ.g.pair h))) = .target
    rwa [Γ.g.pair_invol]

end DISFact.GE
