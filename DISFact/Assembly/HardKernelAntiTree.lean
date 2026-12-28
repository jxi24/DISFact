import DISFact.Assembly.HardKernelAntiRoute

/-!
# The canonical routing off the regions exists (P4.h13.j)

For a DIS graph of order at most two the search for `q` off the regions [GE.7c'] reaches both photon vertices, so the canonical candidate
[GE.7p'] passes its checks. Hence the routing [GE.7] of the reversed graph is the routing of the graph.
-/

namespace DISFact.GE.Canon

variable {nf : ℕ} {Γ : CutGraph nf}

attribute [local instance 10] Classical.propDecidable

/-- **[P4.h13.j1]** `nV` sweeps reach every vertex joined to the root by allowed lines. -/
theorem bfsFrom_reach (allowed : Fin Γ.g.nH → Bool) (init : VisMap Γ) {a : Fin Γ.g.nV} (ha : init a ≠ none) {P : Fin Γ.g.nV → Fin Γ.g.nV → Prop}
    (hP : ∀ x y, P x y → ∃ h, allowed h = true ∧ Γ.g.vtx h = y ∧ Γ.g.vtx (Γ.g.pair h) = x) {b : Fin Γ.g.nV}
    (hb : Relation.ReflTransGen P a b) : bfsFrom Γ allowed init Γ.g.nV b ≠ none := by
  have front : ∀ vis : VisMap Γ, vis a ≠ none → ∀ c, Relation.ReflTransGen P a c → vis c = none →
      ∃ h, allowed h = true ∧ vis (Γ.g.vtx h) = none ∧ vis (Γ.g.vtx (Γ.g.pair h)) ≠ none := by
    intro vis hv c hc
    induction hc with
    | refl => exact fun h => absurd h hv
    | @tail x y _ hxy ih =>
      intro hy
      by_cases hx : vis x = none
      · exact ih hx
      · obtain ⟨h, h1, h2, h3⟩ := hP x y hxy
        exact ⟨h, h1, by rw [h2]; exact hy, by rw [h3]; exact hx⟩
  have key : ∀ n, (∀ c, Relation.ReflTransGen P a c → bfsFrom Γ allowed init n c ≠ none) ∨
      n + 1 ≤ (visitedSet (bfsFrom Γ allowed init n)).card := by
    intro n
    induction n with
    | zero =>
      right
      have : a ∈ visitedSet (bfsFrom Γ allowed init 0) := by
        change a ∈ visitedSet init
        simp [visitedSet, ha]
      exact Finset.card_pos.2 ⟨a, this⟩
    | succ n ih =>
      set F := bfsFrom Γ allowed init n
      have hm : ∀ v, F v ≠ none → bfsStep Γ allowed F v ≠ none := fun v hv => by rw [bfsStep_mono allowed F v hv]; exact hv
      rcases ih with ih | ih
      · exact .inl fun c hc => hm c (ih c hc)
      by_cases hall : ∀ c, Relation.ReflTransGen P a c → F c ≠ none
      · exact .inl fun c hc => hm c (hall c hc)
      right
      push Not at hall
      obtain ⟨c, hc, hcF⟩ := hall
      have hFa : F a ≠ none := by
        change bfsFrom Γ allowed init n a ≠ none
        rw [bfsFrom_mono allowed init n a ha]; exact ha
      obtain ⟨h, h1, h2, h3⟩ := front F hFa c hc hcF
      have hnew := bfsStep_grow allowed F h h1 h3
      have hss : visitedSet F ⊂ visitedSet (bfsStep Γ allowed F) := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨fun v hv => ?_, fun heq => ?_⟩
        · simp only [visitedSet, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢; exact hm v hv
        · have : Γ.g.vtx h ∈ visitedSet (bfsStep Γ allowed F) := by simp [visitedSet, hnew]
          rw [← heq] at this; simp [visitedSet, h2] at this
      have := Finset.card_lt_card hss
      change n + 1 + 1 ≤ (visitedSet (bfsStep Γ allowed F)).card
      omega
  rcases key Γ.g.nV with h | h
  · exact h b hb
  · have : (visitedSet (bfsFrom Γ allowed init Γ.g.nV)).card ≤ Γ.g.nV := by
      simpa using Finset.card_le_univ (visitedSet (bfsFrom Γ allowed init Γ.g.nV))
    omega

/-- **[P4.h13.j2]** If the search off `S` reaches every source of `q`, the candidate passes the checks [GE.7o]. -/
theorem checks_of_reach (S : Finset (Fin Γ.g.nV)) (hwf : Γ.g.WellFormed) (hV : 0 < Γ.g.nV) (hq : ∑ v, qSource Γ v = 0)
    (hlen : (chords Γ).length = Γ.g.loops)
    (hr : ∀ u, qSource Γ u ≠ 0 → bfsFrom Γ (fun h => decide (Γ.g.vtx h ∉ S) && decide (Γ.g.vtx (Γ.g.pair h) ∉ S)) (rootInit Γ)
      Γ.g.nV u ≠ none) : Checks S hlen := by
  obtain ⟨c1, -, c3, -, c5⟩ := checks_empty hwf hV hq hlen
  obtain ⟨r, hroot⟩ := root_exists (Γ := Γ) hV
  set F0 : VisMap Γ := bfsFrom Γ (fun h => decide (Γ.g.vtx h ∉ S) && decide (Γ.g.vtx (Γ.g.pair h) ∉ S)) (rootInit Γ) Γ.g.nV with hF0
  set F1 : VisMap Γ := bfsFrom Γ (fun _ => true) F0 Γ.g.nV with hF1
  have hr0 : rootInit Γ r ≠ none := by simp [rootInit, (hroot r).mpr rfl]
  have hr1 : F0 r ≠ none := by rw [hF0, bfsFrom_mono _ _ _ r hr0]; exact hr0
  have i0 : BfsInv Γ F0 := bfsFrom_inv _ _ rootInit_inv _
  let U : Fin Γ.g.nV → Option (Fin Γ.g.nH) := fun v => (F1 v).bind id
  have hT : IsTree Γ U r := isTree_of_inv F1 (bfsFrom_inv _ _ i0 _)
    (bfsFrom_all _ (fun _ => rfl) hwf.connected _ r hr1) r hroot
  have hq0 : ∀ v, qUp Γ S v = (F0 v).bind id := fun _ => rfl
  have A : ∀ v, F0 v ≠ none → U v = qUp Γ S v := fun v hv => by
    change (F1 v).bind id = (F0 v).bind id
    rw [hF1, bfsFrom_mono _ _ _ v hv]
  have A0 : ∀ v, F0 v = none → qUp Γ S v = none := fun v hv => by rw [hq0, hv]; rfl
  have B : ∀ v h, qUp Γ S v = some h → Γ.g.vtx h = v ∧ F0 (Γ.g.vtx (Γ.g.pair h)) ≠ none := by
    intro v h hv
    obtain ⟨rk, hrk⟩ := i0.2
    obtain ⟨x, hx, hxh⟩ := Option.bind_eq_some_iff.mp ((hq0 v).symm.trans hv)
    simp only [id] at hxh
    exact ⟨(hrk v h (by rw [hx, hxh])).1, (hrk v h (by rw [hx, hxh])).2.1⟩
  have C : ∀ k u, F0 u ≠ none → iterPar Γ (treePar Γ U) k u = iterPar Γ (treePar Γ (qUp Γ S)) k u ∧
      ∀ x, iterPar Γ (treePar Γ U) k u = some x → F0 x ≠ none := by
    intro k
    induction k with
    | zero => intro u hu; exact ⟨rfl, fun x hx => by cases hx; exact hu⟩
    | succ k ih =>
      intro u hu
      have e : treePar Γ U u = treePar Γ (qUp Γ S) u := by simp only [treePar, A u hu]
      simp only [iterPar, e]
      cases hp : qUp Γ S u with
      | none => simp [treePar, hp]
      | some h =>
        have hF := (B u h hp).2
        simp only [treePar, hp, Option.map_some, Option.bind_some]
        exact ih _ hF
  have D : ∀ v, treeSub Γ (qUp Γ S) (qSource Γ) v = treeSub Γ U (qSource Γ) v := by
    intro v
    refine Finset.sum_congr rfl fun u _ => ?_
    by_cases hu : qSource Γ u = 0
    · simp [hu]
    · have hc : ((treePath Γ (treePar Γ (qUp Γ S)) Γ.g.nV u).contains v = true) ↔
          ((treePath Γ (treePar Γ U) Γ.g.nV u).contains v = true) := by
        rw [List.contains_iff_mem, List.contains_iff_mem, mem_treePath_iff, mem_treePath_iff]
        exact exists_congr fun k => and_congr_right fun _ => by rw [(C k u (hr u hu)).1]
      exact if_congr hc rfl rfl
  have E : ∀ v, F0 v = none → treeSub Γ U (qSource Γ) v = 0 := by
    intro v hv
    refine Finset.sum_eq_zero fun u _ => ?_
    by_cases hu : qSource Γ u = 0
    · simp [hu]
    · refine ite_eq_right fun hc => ?_
      rw [List.contains_iff_mem, mem_treePath_iff] at hc
      obtain ⟨k, -, hk⟩ := hc
      exact (C k u (hr u hu)).2 v hk hv
  have G : ∀ h, qCoeff S h = treeCoeff Γ U (qSource Γ) h := by
    intro h
    rw [qCoeff_eq]
    unfold treeCoeff
    simp only [D]
    by_cases ha : F0 (Γ.g.vtx h) = none
    · have h2 : ¬ qUp Γ S (Γ.g.vtx (Γ.g.pair h)) = some (Γ.g.pair h) := fun e => by
        have := (B _ _ e).2
        rw [Γ.g.pair_invol] at this
        exact this ha
      rw [ite_eq_right (by rw [A0 _ ha]; simp), ite_eq_right h2, E _ ha]
      by_cases hb : F0 (Γ.g.vtx (Γ.g.pair h)) = none
      · rw [E _ hb]; simp
      · rw [A _ hb, ite_eq_right h2]; simp
    · rw [A _ ha]
      by_cases hb : F0 (Γ.g.vtx (Γ.g.pair h)) = none
      · rw [E _ hb]; simp
      · rw [A _ hb]
  refine ⟨c1, fun h => ?_, c3, fun v => ?_, c5⟩
  · rw [G, G, hT.tc_pair]
  · simp only [G]
    rw [hT.tc_sum, hq]
    simp

end Canon

variable {nf : ℕ} {Γ : CutGraph nf}

/-- **[P4.h13.j3]** The canonical routing off the regions exists for the DIS graphs of order at most two. -/
theorem exists_canonicalRoutingAvoiding (hD : Γ.IsDIS) (hk : Γ.g.gPower ≤ 2) :
    ∃ R, canonicalRoutingAvoiding Γ Γ.regionUnion = some R := by
  obtain ⟨f, f', v, w, hvw, hv, hw, sv, sw, hu⟩ := hD.currents
  have hV : 0 < Γ.g.nV := v.pos
  have hsrc : ∀ u, qSource Γ u ≠ 0 → u = v ∨ u = w := by
    intro u h
    cases hp : (Γ.g.kind u).photonFlavor with
    | none => exact absurd (by unfold qSource; rw [hp]; rfl) h
    | some g => exact hu u g hp
  have hq : ∑ u, qSource Γ u = 0 := by
    rw [← Finset.sum_subset (Finset.subset_univ {v, w}) fun u _ h => by
      by_contra hne
      exact h (by simpa using hsrc u hne), Finset.sum_pair hvw]
    have e1 : qSource Γ v = 1 := by unfold qSource; rw [hv, sv]; rfl
    have e2 : qSource Γ w = -1 := by unfold qSource; rw [hw, sw]; rfl
    rw [e1, e2]; rfl
  obtain ⟨r, hr⟩ := Canon.root_exists (Γ := Γ) hV
  have hlen := Canon.chords_length hD.wf hV r (Canon.up_isTree hD.wf r hr)
  -- the root is a photon vertex
  have hrp : ∃ g, (Γ.g.kind r).photonFlavor = some g := by
    have h1 := (hr r).2 rfl
    unfold Canon.isRoot at h1
    split at h1
    · next x hx =>
      obtain rfl : r = x := by simpa using h1
      rcases Option.or_eq_some_iff.1 hx with h | ⟨-, h⟩
      · have := List.find?_some h
        exact Option.isSome_iff_exists.1 (by simp only [Bool.and_eq_true] at this; exact this.1)
      · exact Option.isSome_iff_exists.1 (by simpa using List.find?_some h)
    · next hx =>
      have h := (Option.or_eq_none_iff.1 hx).2
      have := List.find?_eq_none.1 h v (List.mem_finRange v)
      rw [hv] at this; simp at this
  obtain ⟨g, hg⟩ := hrp
  have hreach : ∀ u, qSource Γ u ≠ 0 → Canon.bfsFrom Γ (fun h => decide (Γ.g.vtx h ∉ Γ.regionUnion) &&
      decide (Γ.g.vtx (Γ.g.pair h) ∉ Γ.regionUnion)) (Canon.rootInit Γ) Γ.g.nV u ≠ none := by
    intro u hne
    obtain ⟨g', hg'⟩ : ∃ g', (Γ.g.kind u).photonFlavor = some g' := by
      rcases hsrc u hne with rfl | rfl
      exacts [⟨_, hv⟩, ⟨_, hw⟩]
    refine Canon.bfsFrom_reach _ _ (a := r) (by simp [Canon.rootInit, (hr r).2 rfl]) ?_
      (hD.toIsDISBase.photon_path_avoids hk hg hg')
    rintro x y ⟨hx, hy, h, h1, h2⟩
    refine ⟨Γ.g.pair h, ?_, h2, by rw [Γ.g.pair_invol]; exact h1⟩
    simp only [Γ.g.pair_invol, h1, h2, Bool.and_eq_true]
    exact ⟨hy, hx⟩
  exact ⟨_, by
    unfold canonicalRoutingAvoiding
    rw [dite_eq_left hlen, dite_eq_left (Canon.checks_of_reach _ hD.wf hV hq hlen hreach)]⟩

/-- **[P4.h13.j4] The routing [GE.7] of the reversed graph.** -/
theorem exists_routing_rev (hD : Γ.IsDIS) (hk : Γ.g.gPower ≤ 2) :
    ∃ R, routing Γ = some R ∧ routing Γ.rev = some (revRouting R) := by
  obtain ⟨R, hR⟩ := exists_canonicalRoutingAvoiding hD hk
  exact ⟨R, routing_rev_of_canonical hD hR⟩

end DISFact.GE
