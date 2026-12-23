import DISFact.Regions.Region

/-!
# Chapter 5 — a decision procedure for the region condition (interface Q-I6)

The region condition [RG.5] is a proposition; its two connectedness clauses quantify over
`Relation.ReflTransGen`. For the amended canonical routing (Q-I6, project lead 2026-12-04: `q`'s
path avoids `⋃_R A(R)`) the union of all regions' collinear subgraphs has to be computable, so that
the routing of a concrete graph still evaluates by `decide`.

* [RG.D1]–[RG.D5]: a breadth-first reachability test `reach` within a vertex predicate, proved
  sound and complete for the induced-subgraph relation of [RG.1] (`nV` sweeps suffice);
* [RG.D6]: `connB`, a Boolean test equivalent to [RG.1] `InducedConnected`;
* [RG.D7]: `IsRegion` is decidable;
* [RG.D8]: `regionUnion`, the union of `A(R)` over all regions, with its membership lemma;
* [RG.D9]–[RG.D14]: for a DIS graph with `gPower ≤ 2`, the two photon vertices are joined by a
  path through vertices outside `regionUnion` (Q-I6 path lemma);
* [RG.D15]: a walk carries a unit flow supported on its vertices (used to route `q` along the
  path of [RG.D14], [GE.7t]).
-/

namespace DISFact

variable {nf : ℕ}

namespace CutGraph

variable (Γ : CutGraph nf)

/-- **[RG.D0] The induced-subgraph relation** of [RG.1] for the vertex predicate `a`. -/
def relIn (a : Fin Γ.g.nV → Bool) (x y : Fin Γ.g.nV) : Prop :=
  a x = true ∧ a y = true ∧ ∃ h, Γ.g.vtx h = x ∧ Γ.g.vtx (Γ.g.pair h) = y

/-- **[RG.D1] One reachability sweep** within the vertex predicate `a`: `y` is added if a line
joins it to a vertex already reached, both ends satisfying `a`. -/
def reachStep (a : Fin Γ.g.nV → Bool) (X : Fin Γ.g.nV → Bool) : Fin Γ.g.nV → Bool := fun y =>
  X y || (a y && (List.finRange Γ.g.nH).any fun h =>
    Γ.g.vtx (Γ.g.pair h) == y && a (Γ.g.vtx h) && X (Γ.g.vtx h))

/-- **[RG.D2] Vertices reached from `v`** within `a` after `n` sweeps. -/
def reach (a : Fin Γ.g.nV → Bool) (v : Fin Γ.g.nV) : ℕ → Fin Γ.g.nV → Bool
  | 0 => fun y => y == v
  | n + 1 => reachStep Γ a (reach a v n)

variable {Γ}

theorem relIn_symm {a : Fin Γ.g.nV → Bool} {x y : Fin Γ.g.nV} (h : Γ.relIn a x y) :
    Γ.relIn a y x := by
  obtain ⟨hx, hy, e, he, he'⟩ := h
  exact ⟨hy, hx, Γ.g.pair e, he', by rw [Γ.g.pair_invol]; exact he⟩

theorem relIn_rtg_symm {a : Fin Γ.g.nV → Bool} {x y : Fin Γ.g.nV}
    (h : Relation.ReflTransGen (Γ.relIn a) x y) : Relation.ReflTransGen (Γ.relIn a) y x := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hyz ih => exact Relation.ReflTransGen.head (relIn_symm hyz) ih

theorem reachStep_iff (a X : Fin Γ.g.nV → Bool) (y : Fin Γ.g.nV) :
    reachStep Γ a X y = true ↔ X y = true ∨ ∃ x, X x = true ∧ Γ.relIn a x y := by
  unfold reachStep relIn
  simp only [Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true, List.mem_finRange, true_and,
    beq_iff_eq]
  constructor
  · rintro (h | ⟨hy, e, ⟨he, hae⟩, hX⟩)
    · exact Or.inl h
    · exact Or.inr ⟨_, hX, hae, hy, e, rfl, he⟩
  · rintro (h | ⟨x, hX, hax, hay, e, rfl, he⟩)
    · exact Or.inl h
    · exact Or.inr ⟨hay, e, ⟨he, hax⟩, hX⟩

theorem reach_succ_of {a : Fin Γ.g.nV → Bool} {v : Fin Γ.g.nV} {n : ℕ} {y : Fin Γ.g.nV}
    (h : reach Γ a v n y = true) : reach Γ a v (n + 1) y = true :=
  (reachStep_iff a _ y).2 (Or.inl h)

theorem reach_mono {a : Fin Γ.g.nV → Bool} {v : Fin Γ.g.nV} {n m : ℕ} (hnm : n ≤ m)
    {y : Fin Γ.g.nV} (h : reach Γ a v n y = true) : reach Γ a v m y = true := by
  induction hnm with
  | refl => exact h
  | step _ ih => exact reach_succ_of ih

/-- **[RG.D3] Soundness:** a reached vertex is joined to `v` within `a`. -/
theorem reach_sound {a : Fin Γ.g.nV → Bool} {v : Fin Γ.g.nV} (hv : a v = true) :
    ∀ n y, reach Γ a v n y = true → Relation.ReflTransGen (Γ.relIn a) v y := by
  intro n
  induction n with
  | zero =>
    intro y hy
    simp only [reach, beq_iff_eq] at hy
    subst hy; exact Relation.ReflTransGen.refl
  | succ n ih =>
    intro y hy
    rcases (reachStep_iff a _ y).1 hy with h | ⟨x, hx, hxy⟩
    · exact ih y h
    · exact (ih x hx).tail hxy

theorem reach_stable {a : Fin Γ.g.nV → Bool} {v : Fin Γ.g.nV} {n : ℕ}
    (h : reach Γ a v (n + 1) = reach Γ a v n) : ∀ m, n ≤ m → reach Γ a v m = reach Γ a v n := by
  intro m hm
  induction hm with
  | refl => rfl
  | step hle ih =>
    rename_i m'
    change reachStep Γ a (reach Γ a v m') = _
    rw [ih]; exact h

theorem reach_card (a : Fin Γ.g.nV → Bool) (v : Fin Γ.g.nV) :
    ∀ n, (∀ m < n, reach Γ a v (m + 1) ≠ reach Γ a v m) →
      n + 1 ≤ (Finset.univ.filter fun y => reach Γ a v n y = true).card := by
  intro n
  induction n with
  | zero =>
    intro _
    apply Finset.card_pos.2
    exact ⟨v, by simp [reach]⟩
  | succ n ih =>
    intro hne
    have h1 := ih fun m hm => hne m (Nat.lt_succ_of_lt hm)
    have hss : (Finset.univ.filter fun y => reach Γ a v n y = true) ⊂
        (Finset.univ.filter fun y => reach Γ a v (n + 1) y = true) := by
      refine Finset.ssubset_iff_subset_ne.2 ⟨?_, ?_⟩
      · intro y hy
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
        exact reach_succ_of hy
      · intro heq
        apply hne n (Nat.lt_succ_self n)
        funext y
        have := congrArg (fun s => y ∈ s) heq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, eq_iff_iff] at this
        cases h : reach Γ a v n y <;> cases h' : reach Γ a v (n + 1) y <;> simp_all
    have := Finset.card_lt_card hss
    omega

/-- **[RG.D4] `nV` sweeps reach a fixed point.** -/
theorem reach_fix (a : Fin Γ.g.nV → Bool) (v : Fin Γ.g.nV) :
    reach Γ a v (Γ.g.nV + 1) = reach Γ a v Γ.g.nV := by
  by_cases hall : ∀ m < Γ.g.nV, reach Γ a v (m + 1) ≠ reach Γ a v m
  · have h1 := reach_card a v Γ.g.nV hall
    have h2 : (Finset.univ.filter fun y => reach Γ a v Γ.g.nV y = true).card ≤ Γ.g.nV := by
      simpa using Finset.card_filter_le (Finset.univ : Finset (Fin Γ.g.nV)) _
    omega
  · push Not at hall
    obtain ⟨m, hm, heq⟩ := hall
    rw [reach_stable heq _ (by omega), reach_stable heq _ hm.le]

/-- **[RG.D5] Completeness:** every vertex joined to `v` within `a` is reached after `nV`
sweeps. -/
theorem reach_complete {a : Fin Γ.g.nV → Bool} {v y : Fin Γ.g.nV}
    (h : Relation.ReflTransGen (Γ.relIn a) v y) : reach Γ a v Γ.g.nV y = true := by
  induction h with
  | refl => exact reach_mono (Nat.zero_le _) (by simp [reach])
  | tail _ hxy ih =>
    rw [← reach_fix]
    exact (reachStep_iff a _ _).2 (Or.inr ⟨_, ih, hxy⟩)

variable (Γ)

/-- **[RG.D6] Connectedness test:** every vertex satisfying `a` is reached from the first one. -/
def connB (a : Fin Γ.g.nV → Bool) : Bool :=
  match (List.finRange Γ.g.nV).find? (a ·) with
  | none => true
  | some v => (List.finRange Γ.g.nV).all fun w => !a w || reach Γ a v Γ.g.nV w

variable {Γ}

/-- **[RG.D6a]** The test [RG.D6] decides [RG.1] for the vertex set `S`. -/
theorem connB_iff (S : Finset (Fin Γ.g.nV)) :
    Γ.connB (fun v => decide (v ∈ S)) = true ↔ Γ.g.InducedConnected S := by
  have hrel : ∀ x y, Γ.relIn (fun v => decide (v ∈ S)) x y ↔
      (x ∈ S ∧ y ∈ S ∧ ∃ h, Γ.g.vtx h = x ∧ Γ.g.vtx (Γ.g.pair h) = y) := by
    intro x y; simp [relIn]
  have hR : Γ.relIn (fun v => decide (v ∈ S)) =
      (fun x y => x ∈ S ∧ y ∈ S ∧ ∃ h, Γ.g.vtx h = x ∧ Γ.g.vtx (Γ.g.pair h) = y) := by
    funext x y; exact propext (hrel x y)
  unfold connB FGraph.InducedConnected
  split
  · rename_i hn
    simp only [true_iff]
    intro v hv
    have := List.find?_eq_none.1 hn v (List.mem_finRange v)
    simp [hv] at this
  · rename_i v0 hs
    have hv0 : v0 ∈ S := by simpa using List.find?_some hs
    simp only [List.all_eq_true, List.mem_finRange, true_implies, Bool.or_eq_true,
      Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not]
    constructor
    · intro h v hv w hw
      have hv' := reach_sound (by simpa using hv0) _ _ ((h v).resolve_left (by simpa using hv))
      have hw' := reach_sound (by simpa using hv0) _ _ ((h w).resolve_left (by simpa using hw))
      rw [hR] at hv' hw'
      have hsymm : Relation.ReflTransGen
          (fun x y => x ∈ S ∧ y ∈ S ∧ ∃ h, Γ.g.vtx h = x ∧ Γ.g.vtx (Γ.g.pair h) = y) v v0 := by
        rw [← hR] at hv' ⊢
        exact relIn_rtg_symm hv'
      exact hsymm.trans hw'
    · intro h w
      by_cases hw : w ∈ S
      · right
        apply reach_complete
        rw [hR]
        exact h v0 hv0 w hw
      · left; exact hw

instance (A : Finset (Fin Γ.g.nV)) : Decidable (Γ.g.InducedConnected A) :=
  decidable_of_iff _ (connB_iff A)

instance : DecidablePred (isParton (nf := nf)) := fun f => by
  cases f <;> unfold isParton <;> infer_instance

instance : DecidablePred (isQuarkLike (nf := nf)) := fun f => by
  cases f <;> unfold isQuarkLike <;> infer_instance

instance : DecidablePred (isGhostLike (nf := nf)) := fun f => by
  cases f <;> unfold isGhostLike <;> infer_instance

instance (h : Fin Γ.g.nH) : Decidable (Γ.IsCut h) := by
  unfold IsCut; infer_instance

set_option synthInstance.maxSize 512 in
/-- **[RG.D7a]** The hard-part clause [RG.5a] is decidable by finite enumeration. -/
instance (A : Finset (Fin Γ.g.nV)) : Decidable (Γ.NoTargetSelfEnergy A) := by
  unfold NoTargetSelfEnergy
  exact Fintype.decidableForallFintype

/-- **[RG.D7b]** The clause [RG.5b] is decidable, by the reachability test [RG.D5] on the vertices
of `Aᶜ` on one side of the cut. -/
instance (A : Finset (Fin Γ.g.nV)) : Decidable (Γ.HardPhoton A) :=
  decidable_of_iff (∀ v, v ∉ A → ∃ w, (Γ.g.kind w).photonFlavor.isSome ∧
      reach Γ (fun u => decide (u ∉ A ∧ Γ.side u = Γ.side v)) v Γ.g.nV w = true) <| by
    have hR : ∀ v, Γ.relIn (fun u => decide (u ∉ A ∧ Γ.side u = Γ.side v)) =
        (fun a b => (a ∉ A ∧ Γ.side a = Γ.side v) ∧ (b ∉ A ∧ Γ.side b = Γ.side v) ∧
          ∃ h, Γ.g.vtx h = a ∧ Γ.g.vtx (Γ.g.pair h) = b) := by
      intro v; funext x y; simp [relIn]
    refine forall_congr' fun v => imp_congr_right fun hv => exists_congr fun w =>
      and_congr_right fun _ => ⟨fun h => ?_, fun h => ?_⟩
    · have := reach_sound (by simpa using hv) _ _ h
      rwa [hR] at this
    · exact reach_complete (by rwa [hR])

set_option synthInstance.maxSize 512 in
/-- **[RG.D7] The region condition is decidable** (by [RG.D6a] for its connectedness clauses). -/
instance (A : Finset (Fin Γ.g.nV)) : Decidable (Γ.IsRegion A) :=
  decidable_of_iff
    ((∀ v, Γ.g.kind v = .target → v ∈ A) ∧
      (∀ v f, (Γ.g.kind v).photonFlavor = some f → v ∉ A) ∧
      Γ.g.InducedConnected A ∧ Γ.g.InducedConnected Aᶜ ∧
      (∀ s, (Γ.attachments A s).Nonempty) ∧
      (∀ s, ∀ h ∈ Γ.attachments A s, isParton (Γ.g.field h)) ∧
      (∀ s, ∀ h ∈ Γ.attachments A s, ∀ h' ∈ Γ.attachments A s,
        isQuarkLike (Γ.g.field h) → isQuarkLike (Γ.g.field h') → h = h') ∧
      (∀ s, ∀ h ∈ Γ.attachments A s, isQuarkLike (Γ.g.field h) → ¬ Γ.IsCut h) ∧
      (∀ s, ∀ h ∈ Γ.targetLegs s, ∀ h' ∈ Γ.targetLegs s,
        isQuarkLike (Γ.g.field h) → isQuarkLike (Γ.g.field h') → h = h') ∧
      (∀ s, ∀ h ∈ Γ.targetLegs s, ¬ isGhostLike (Γ.g.field h)) ∧
      Γ.NoTargetSelfEnergy A ∧ Γ.HardPhoton A)
    ⟨fun ⟨a, b, c, d, e, f, g, i, j, l, m, n⟩ => ⟨a, b, c, d, e, f, g, i, j, l, m, n⟩,
      fun ⟨a, b, c, d, e, f, g, i, j, l, m, n⟩ => ⟨a, b, c, d, e, f, g, i, j, l, m, n⟩⟩

variable (Γ)

/-- **[RG.D8] Union of the collinear subgraphs** of all regions (interface Q-I6): the vertices
lying in `A(R)` for some region `R`. Computable through [RG.D7]. -/
def regionUnion : Finset (Fin Γ.g.nV) :=
  Finset.univ.filter fun v => ∃ A : Finset (Fin Γ.g.nV), Γ.IsRegion A ∧ v ∈ A

variable {Γ}

/-- **[RG.D8a]** Membership in [RG.D8]. -/
theorem mem_regionUnion (v : Fin Γ.g.nV) :
    v ∈ Γ.regionUnion ↔ ∃ R : Region Γ, v ∈ R.A := by
  simp only [regionUnion, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun ⟨A, hA, hv⟩ => ⟨⟨A, hA⟩, hv⟩, fun ⟨R, hv⟩ => ⟨R.1, R.2, hv⟩⟩

/-- **[RG.D8b]** Every region's collinear subgraph lies in [RG.D8]. -/
theorem A_subset_regionUnion (R : Region Γ) : R.A ⊆ Γ.regionUnion :=
  fun v hv => (mem_regionUnion v).2 ⟨R, hv⟩

/-! ### Q-I6: a photon–photon path avoiding every collinear subgraph (`gPower ≤ 2`) -/

/-- **[RG.D9] Boundary step:** along a chain from a vertex with property `P` to one without it,
some step leaves `P`. -/
theorem exists_boundary_step {α : Type*} {r : α → α → Prop} {a b : α}
    (h : Relation.ReflTransGen r a b) (P : α → Prop) (ha : P a) (hb : ¬ P b) :
    ∃ x y, r x y ∧ P x ∧ ¬ P y := by
  revert hb
  induction h with
  | refl => exact fun hb => absurd ha hb
  | tail _ hyz ih =>
    rename_i y z _
    intro hz
    by_cases hy : P y
    · exact ⟨y, z, hyz, hy, hz⟩
    · exact ih hy

variable (Γ)

/-- **[RG.D10] Adjacency** in the graph: a line joins `a` to `b`. -/
def Adj (a b : Fin Γ.g.nV) : Prop := ∃ h, Γ.g.vtx h = a ∧ Γ.g.vtx (Γ.g.pair h) = b

/-- **[RG.D10a] Inner vertex:** neither the target blob nor a photon vertex. -/
def Inner (x : Fin Γ.g.nV) : Prop :=
  Γ.g.kind x ≠ .target ∧ (Γ.g.kind x).photonFlavor = none

variable {Γ}

theorem Adj.symm {a b : Fin Γ.g.nV} (h : Γ.Adj a b) : Γ.Adj b a := by
  obtain ⟨e, he, he'⟩ := h
  exact ⟨Γ.g.pair e, he', by rw [Γ.g.pair_invol]; exact he⟩

/-- **[RG.D11]** In a DIS graph an inner vertex carries at least one power of `g_s`. -/
theorem IsDISBase.one_le_gPower_of_inner (hD : Γ.IsDISBase) {x : Fin Γ.g.nV} (hx : Γ.Inner x) :
    1 ≤ (Γ.g.kind x).gPower := by
  have hct := hD.wf.ct_pos x
  have heik := hD.no_eikonal x
  have hpdf := hD.no_pdfOp x
  obtain ⟨h1, h2⟩ := hx
  cases hk : Γ.g.kind x <;> simp_all [VertexKind.gPower, VertexKind.ctOrder] <;> omega

/-- **[RG.D12]** A DIS graph with `gPower ≤ 2` has at most two inner vertices. -/
theorem IsDISBase.not_three_inner (hD : Γ.IsDISBase) (hk : Γ.g.gPower ≤ 2) {a b c : Fin Γ.g.nV}
    (ha : Γ.Inner a) (hb : Γ.Inner b) (hc : Γ.Inner c) (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) : False := by
  have hsum : ∑ y ∈ ({a, b, c} : Finset (Fin Γ.g.nV)), (Γ.g.kind y).gPower ≤ Γ.g.gPower :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => Nat.zero_le _
  rw [Finset.sum_insert (by simp [hab, hac]), Finset.sum_insert (by simp [hbc]),
    Finset.sum_singleton] at hsum
  have := hD.one_le_gPower_of_inner ha
  have := hD.one_le_gPower_of_inner hb
  have := hD.one_le_gPower_of_inner hc
  omega

/-- **[RG.D12a]** In a well-formed graph, a line ending at a photon vertex carries a quark or an
antiquark ([G.7] signature of `current f` and `ctCurrent f j`, [G.16] duality). -/
theorem isQuarkLike_of_photon (hwf : Γ.g.WellFormed) {y : Fin Γ.g.nV} {f : Fin nf}
    (hy : (Γ.g.kind y).photonFlavor = some f) {e : Fin Γ.g.nH} (he : Γ.g.vtx (Γ.g.pair e) = y) :
    isQuarkLike (Γ.g.field e) := by
  have hsig : (Γ.g.kind y).signature = some {.quark f, .antiquark f} := by
    cases hk : Γ.g.kind y <;> simp_all [VertexKind.photonFlavor, VertexKind.signature]
  have hmem : Γ.g.pair e ∈ Γ.g.halfEdgesAt y := by simp [FGraph.halfEdgesAt, he]
  rcases hwf.signature y _ hsig with h | ⟨a, ha, _⟩
  · have hm : Γ.g.field (Γ.g.pair e) ∈ ({.quark f, .antiquark f} : Multiset (FieldKind nf)) :=
      h ▸ Multiset.mem_map_of_mem _ hmem
    rw [hwf.dual] at hm
    cases hfe : Γ.g.field e <;> simp_all [FieldKind.dual, isQuarkLike]
  · rw [ha] at hy
    simp [VertexKind.photonFlavor] at hy

/-- **[RG.D13]** No vertex of a collinear subgraph `A(R)` other than the target is joined to a
photon vertex on the other side of the cut: the line carries a quark [RG.D12a], so it would be a
cut quark `A`–`H` line, excluded by `attach_not_cut` (Q-D3, as relaxed by B29 (a); hypothesis
`hwf` added for that, region-terms agent 2026-12-06). -/
theorem Region.not_adj_photon_other_side (hwf : Γ.g.WellFormed) (R : Region Γ)
    {x y : Fin Γ.g.nV} (hx : x ∈ R.A)
    (hxt : Γ.g.kind x ≠ .target) {f : Fin nf} (hy : (Γ.g.kind y).photonFlavor = some f)
    (hxy : Γ.Adj x y) (hs : Γ.side x ≠ Γ.side y) : False := by
  obtain ⟨e, he, he'⟩ := hxy
  have hyA : y ∉ R.A := R.2.current_not_mem y f hy
  have hmem : e ∈ Γ.attachments R.A (Γ.side y) := by
    simp only [attachments, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨he ▸ hx, he' ▸ hyA, by rw [he']⟩
  apply R.2.attach_not_cut _ e hmem (isQuarkLike_of_photon hwf hy he')
  have hyt : Γ.g.kind y ≠ .target := by
    intro h; rw [h] at hy; simp at hy
  exact ⟨he ▸ hxt, he' ▸ hyt, by rw [he, he']; exact hs⟩

/-- **[RG.D14] Q-I6 path lemma.** In a DIS cut graph with `gPower ≤ 2`, the two photon vertices
are joined by a path through vertices outside `⋃_R A(R)` [RG.D8] (decision Q-I6, amended by the
project lead 2026-12-04).

Proof. Photon vertices lie in no `A(R)`. If the photon vertices `v` (left) and `w` (right) are
adjacent, done. An inner vertex adjacent to both is in no `A(R)`: one of its two lines to them is
cut, and would be a cut `A`–`H` line [RG.D13]. Otherwise, if there is no region, the graph is
connected. Else take a region `R₀`. `H(R₀)` is connected, so `v` has a neighbour `u` and `w` a
neighbour `x` in `H(R₀)`; both are inner, `u ≠ x` (no inner vertex is adjacent to both), they are
the only inner vertices [RG.D12], and the path in `H(R₀)` forces the line `u – x`. If `u ∈ A(R)`
for some `R`, then `v`'s only possible neighbour in `H(R)` would be `x`, which is not adjacent to
`v`; so `H(R)` would not be connected. Symmetrically for `x`. -/
theorem IsDISBase.photon_path_avoids (hD : Γ.IsDISBase) (hk : Γ.g.gPower ≤ 2) {v w : Fin Γ.g.nV}
    {f f' : Fin nf} (hv : (Γ.g.kind v).photonFlavor = some f)
    (hw : (Γ.g.kind w).photonFlavor = some f') :
    Relation.ReflTransGen (Γ.relIn fun x => decide (x ∉ Γ.regionUnion)) v w := by
  classical
  set N : Fin Γ.g.nV → Bool := fun x => decide (x ∉ Γ.regionUnion) with hN
  -- photon vertices are outside every `A(R)`
  have hphot : ∀ y g, (Γ.g.kind y).photonFlavor = some g → N y = true := by
    intro y g hy
    simp only [hN, decide_eq_true_eq, mem_regionUnion, not_exists]
    exact fun R => R.2.current_not_mem y g hy
  have step : ∀ a b, N a = true → N b = true → Γ.Adj a b →
      Relation.ReflTransGen (Γ.relIn N) a b :=
    fun a b ha hb hab => Relation.ReflTransGen.single ⟨ha, hb, hab⟩
  obtain ⟨g₁, g₂, v₀, w₀, hvw₀, hv₀, hw₀, hsv, hsw, huniq⟩ := hD.currents
  -- reduce to `v = v₀`, `w = w₀` (the other cases follow by symmetry or reflexivity)
  have hsymm : ∀ a b, Relation.ReflTransGen (Γ.relIn N) a b →
      Relation.ReflTransGen (Γ.relIn N) b a :=
    fun a b h => relIn_rtg_symm h
  suffices main : Relation.ReflTransGen (Γ.relIn N) v₀ w₀ by
    rcases huniq v f hv with rfl | rfl <;> rcases huniq w f' hw with rfl | rfl
    · exact Relation.ReflTransGen.refl
    · exact main
    · exact hsymm _ _ main
    · exact Relation.ReflTransGen.refl
  have hNv := hphot v₀ g₁ hv₀
  have hNw := hphot w₀ g₂ hw₀
  have htv : Γ.g.kind v₀ ≠ .target := by intro h; rw [h] at hv₀; simp at hv₀
  have htw : Γ.g.kind w₀ ≠ .target := by intro h; rw [h] at hw₀; simp at hw₀
  -- every vertex is the target, a photon vertex, or inner
  have hcases : ∀ y, Γ.g.kind y = .target ∨ y = v₀ ∨ y = w₀ ∨ Γ.Inner y := by
    intro y
    by_cases ht : Γ.g.kind y = .target
    · exact Or.inl ht
    · cases hp : (Γ.g.kind y).photonFlavor with
      | none => exact Or.inr (Or.inr (Or.inr ⟨ht, hp⟩))
      | some g => rcases huniq y g hp with h | h <;> simp [h]
  -- case A: `v₀` and `w₀` adjacent
  by_cases hA : Γ.Adj v₀ w₀
  · exact step _ _ hNv hNw hA
  have hAs : ¬ Γ.Adj w₀ v₀ := fun h => hA h.symm
  -- an inner vertex adjacent to both photon vertices lies in no `A(R)` (one of its two lines is
  -- cut, and would be a cut `A`–`H` line)
  have hK : ∀ x, Γ.Inner x → Γ.Adj v₀ x → Γ.Adj x w₀ → N x = true := by
    intro x hx hvx hxw
    simp only [hN, decide_eq_true_eq, mem_regionUnion, not_exists]
    intro R hxR
    by_cases hsx : Γ.side x = true
    · exact Region.not_adj_photon_other_side hD.wf R hxR hx.1 hw₀ hxw (by rw [hsx, hsw]; simp)
    · exact Region.not_adj_photon_other_side hD.wf R hxR hx.1 hv₀ hvx.symm
        (by rw [hsv]; simpa using hsx)
  by_cases hB : ∃ x, Γ.Inner x ∧ Γ.Adj v₀ x ∧ Γ.Adj x w₀
  · obtain ⟨x, hx, hvx, hxw⟩ := hB
    have hNx := hK x hx hvx hxw
    exact (step _ _ hNv hNx hvx).trans (step _ _ hNx hNw hxw)
  push Not at hB
  -- membership in `⋃ A(R)`
  have hNiff : ∀ y, N y = true ↔ ∀ R : Region Γ, y ∉ R.A := by
    intro y
    simp only [hN, decide_eq_true_eq, mem_regionUnion, not_exists]
  have hpv : ∀ R : Region Γ, v₀ ∉ R.A := fun R => R.2.current_not_mem v₀ g₁ hv₀
  have hpw : ∀ R : Region Γ, w₀ ∉ R.A := fun R => R.2.current_not_mem w₀ g₂ hw₀
  -- no region: every vertex is outside `⋃ A(R)`, and the graph is connected
  by_cases hreg : Nonempty (Region Γ)
  swap
  · have hall : ∀ y, N y = true := fun y => (hNiff y).2 fun R => (hreg ⟨R⟩).elim
    exact Relation.ReflTransGen.mono (fun a b (hab : ∃ e, _ ∧ _) => by
      obtain ⟨e, he, he'⟩ := hab
      exact ⟨hall a, hall b, e, he, he'⟩) _ _ (hD.wf.connected v₀ w₀)
  obtain ⟨R₀⟩ := hreg
  -- a vertex of `H(R)` other than `a` with a path to another vertex of `H(R)` has a neighbour in
  -- `H(R)`
  have first : ∀ (R : Region Γ) (a b : Fin Γ.g.nV), a ∉ R.A → b ∉ R.A → a ≠ b →
      ∃ y, y ∉ R.A ∧ y ≠ a ∧ Γ.Adj a y := by
    intro R a b ha hb hab
    have hp := R.2.H_connected a (Finset.mem_compl.2 ha) b (Finset.mem_compl.2 hb)
    obtain ⟨x, y, ⟨-, hy, e, he, he'⟩, hx, hy'⟩ := exists_boundary_step hp (· = a) rfl hab.symm
    subst hx
    exact ⟨y, Finset.mem_compl.1 hy, hy', e, he, he'⟩
  -- a neighbour of a photon vertex in `H(R)`, other than the photon vertices, is inner
  have inner_of : ∀ (R : Region Γ) y, y ∉ R.A → y ≠ v₀ → y ≠ w₀ → Γ.Inner y := by
    intro R y hy h1 h2
    rcases hcases y with ht | h | h | h
    · exact absurd (R.2.target_mem y ht) hy
    · exact absurd h h1
    · exact absurd h h2
    · exact h
  obtain ⟨u, hu₀, huv, hvu⟩ := first R₀ v₀ w₀ (hpv R₀) (hpw R₀) hvw₀
  have huw : u ≠ w₀ := by rintro rfl; exact hA hvu
  have hu := inner_of R₀ u hu₀ huv huw
  obtain ⟨x, hx₀, hxw, hwx⟩ := first R₀ w₀ v₀ (hpw R₀) (hpv R₀) hvw₀.symm
  have hxv : x ≠ v₀ := by rintro rfl; exact hAs hwx
  have hx := inner_of R₀ x hx₀ hxv hxw
  have hux : u ≠ x := by rintro rfl; exact hB u hu hvu hwx.symm
  -- `u` and `x` are the only inner vertices
  have honly : ∀ y, Γ.Inner y → y = u ∨ y = x := by
    intro y hy
    by_contra hne
    push Not at hne
    exact hD.not_three_inner hk hu hx hy hux (Ne.symm hne.1) (Ne.symm hne.2)
  -- a neighbour of `v₀` in `H(R)` is `u`; one of `w₀` is `x`
  have nbr_v : ∀ R : Region Γ, ∀ y, y ∉ R.A → y ≠ v₀ → Γ.Adj v₀ y → y = u := by
    intro R y hy hyv hvy
    have hyw : y ≠ w₀ := by rintro rfl; exact hA hvy
    rcases honly y (inner_of R y hy hyv hyw) with h | h
    · exact h
    · subst h; exact (hB y hx hvy hwx.symm).elim
  have nbr_w : ∀ R : Region Γ, ∀ y, y ∉ R.A → y ≠ w₀ → Γ.Adj w₀ y → y = x := by
    intro R y hy hyw hwy
    have hyv : y ≠ v₀ := by rintro rfl; exact hAs hwy
    rcases honly y (inner_of R y hy hyv hyw) with h | h
    · subst h; exact (hB y hu hvu hwy.symm).elim
    · exact h
  -- `u` and `x` lie in no `A(R)`
  have hNu : N u = true := by
    refine (hNiff u).2 fun R huR => ?_
    obtain ⟨y, hy, hyv, hvy⟩ := first R v₀ w₀ (hpv R) (hpw R) hvw₀
    exact hy (nbr_v R y hy hyv hvy ▸ huR)
  have hNx : N x = true := by
    refine (hNiff x).2 fun R hxR => ?_
    obtain ⟨y, hy, hyw, hwy⟩ := first R w₀ v₀ (hpw R) (hpv R) hvw₀.symm
    exact hy (nbr_w R y hy hyw hwy ▸ hxR)
  -- `u` and `x` are adjacent: the path from `v₀` to `w₀` in `H(R₀)` leaves `{v₀, u}` somewhere
  have hux' : Γ.Adj u x := by
    have hp := R₀.2.H_connected v₀ (Finset.mem_compl.2 (hpv R₀)) w₀
      (Finset.mem_compl.2 (hpw R₀))
    obtain ⟨a, b, ⟨-, hb, e, he, he'⟩, ha, hb'⟩ :=
      exists_boundary_step hp (fun y => y = v₀ ∨ y = u) (Or.inl rfl)
        (by rintro (h | h); exacts [hvw₀.symm h, huw h.symm])
    push Not at hb'
    have hab : Γ.Adj a b := ⟨e, he, he'⟩
    rcases ha with rfl | rfl
    · exact absurd (nbr_v R₀ b (Finset.mem_compl.1 hb) hb'.1 hab) hb'.2
    · by_cases hbw : b = w₀
      · subst hbw; exact (hB a hu hvu hab).elim
      · have hbv := hb'.1
        rcases honly b (inner_of R₀ b (Finset.mem_compl.1 hb) hbv hbw) with h | h
        · exact absurd h hb'.2
        · exact h ▸ hab
  exact (step _ _ hNv hNu hvu).trans ((step _ _ hNu hNx hux').trans (step _ _ hNx hNw hwx.symm))

/-- **[RG.D15] A walk carries a unit flow** (interface Q-I6): a chain from `a` to `b` in the
induced-subgraph relation of `N` [RG.D0] gives an integer function on half-edges, antisymmetric
under `pair`, whose sum over the half-edges at `x` is `[x = a] − [x = b]`, and which vanishes on
every half-edge whose vertex fails `N`. (Each step along the line `e` adds `+1` on `e` and `−1` on
its pair.) -/
theorem exists_walk_flow {N : Fin Γ.g.nV → Bool} {a b : Fin Γ.g.nV}
    (hab : Relation.ReflTransGen (Γ.relIn N) a b) :
    ∃ f : Fin Γ.g.nH → ℤ, (∀ e, f (Γ.g.pair e) = -f e) ∧
      (∀ x, ∑ e ∈ Γ.g.halfEdgesAt x, f e = (if x = a then 1 else 0) - (if x = b then 1 else 0)) ∧
      (∀ e, f e ≠ 0 → N (Γ.g.vtx e) = true) := by
  induction hab with
  | refl => exact ⟨0, fun _ => by simp, fun x => by simp, fun e he => (he rfl).elim⟩
  | tail _ hbc ih =>
    rename_i b c _
    obtain ⟨f, hf1, hf2, hf3⟩ := ih
    obtain ⟨hNb, hNc, e, he, he'⟩ := hbc
    let g : Fin Γ.g.nH → ℤ := fun e' =>
      (if e' = e then 1 else 0) - (if e' = Γ.g.pair e then 1 else 0)
    have hpinj : ∀ e₁ e₂, Γ.g.pair e₁ = e₂ ↔ e₁ = Γ.g.pair e₂ := by
      intro e₁ e₂
      constructor
      · rintro rfl; rw [Γ.g.pair_invol]
      · rintro rfl; rw [Γ.g.pair_invol]
    refine ⟨f + g, fun e' => ?_, fun x => ?_, fun e' he'' => ?_⟩
    · simp only [Pi.add_apply, hf1, g, hpinj, Γ.g.pair_invol]
      ring
    · simp only [Pi.add_apply]
      rw [Finset.sum_add_distrib, hf2]
      have hg : ∑ e' ∈ Γ.g.halfEdgesAt x, g e' =
          (if x = b then 1 else 0) - (if x = c then 1 else 0) := by
        simp only [g, Finset.sum_sub_distrib, Finset.sum_ite_eq', FGraph.halfEdgesAt,
          Finset.mem_filter, Finset.mem_univ, true_and]
        rw [he, he']
        simp only [eq_comm]
      rw [hg]; ring
    · simp only [Pi.add_apply] at he''
      by_cases h0 : f e' = 0
      · rw [h0, zero_add] at he''
        by_cases h1 : e' = e
        · subst h1; rw [he]; exact hNb
        · by_cases h2 : e' = Γ.g.pair e
          · subst h2; rw [he']; exact hNc
          · simp [g, h1, h2] at he''
      · exact hf3 e' h0

end CutGraph

end DISFact
