import DISFact.Assembly.RouteTree

/-!
# [R.15a.3.p2.v83] The canonical routing with `q` off a vertex set exists

[GE.7p'] passes its checks [GE.7o] if the `q` search off `S` reaches every vertex with a `q` source:
its tree flow is that of a spanning tree that extends the search. So the first branch of `routing`
[GE.7] applies.
-/

namespace DISFact

namespace GE.Canon

variable {nf : ℕ} {Γ : CutGraph nf}

/-- **[R.15a.3.p2.v83a]** A path to the root along two parent maps that agree on a set closed under
the first one is the same, and stays in the set. -/
theorem treePath_congr {par par' : Fin Γ.g.nV → Option (Fin Γ.g.nV)} (P : Fin Γ.g.nV → Prop)
    (h1 : ∀ v, P v → par' v = par v) (h2 : ∀ v p, P v → par v = some p → P p) (n : ℕ) :
    ∀ u, P u → treePath Γ par' n u = treePath Γ par n u ∧ ∀ v ∈ treePath Γ par n u, P v := by
  induction n with
  | zero =>
    intro u hu
    exact ⟨rfl, fun v hv => by rw [List.mem_singleton.mp hv]; exact hu⟩
  | succ n ih =>
    intro u hu
    simp only [treePath, h1 u hu]
    cases hp : par u with
    | none => exact ⟨rfl, fun v hv => by rw [List.mem_singleton.mp hv]; exact hu⟩
    | some p =>
      obtain ⟨e, hm⟩ := ih p (h2 u p hu hp)
      refine ⟨congrArg _ e, fun v hv => ?_⟩
      rcases List.mem_cons.mp hv with rfl | hv
      · exact hu
      · exact hm v hv

/-- **[R.15a.3.p2.v83b]** The tree flow of a partial search is that of a spanning tree extending it,
for a weight supported on the searched vertices. -/
theorem treeCoeff_eq_of_extends {F G : VisMap Γ} (hI : BfsInv Γ F)
    (hFG : ∀ v, F v ≠ none → G v = F v) {w : Fin Γ.g.nV → ℤ} (hw : ∀ v, F v = none → w v = 0)
    (h : Fin Γ.g.nH) :
    treeCoeff Γ (fun v => (F v).bind id) w h = treeCoeff Γ (fun v => (G v).bind id) w h := by
  obtain ⟨-, rk, hrk⟩ := hI
  have hsome : ∀ v x, (F v).bind id = some x → F v = some (some x) := by
    intro v x e
    obtain ⟨y, hy, hyx⟩ := Option.bind_eq_some_iff.mp e
    simp only [id] at hyx; rw [hy, hyx]
  have hpath : ∀ n u, F u ≠ none →
      treePath Γ (treePar Γ fun v => (G v).bind id) n u =
        treePath Γ (treePar Γ fun v => (F v).bind id) n u ∧
      ∀ v ∈ treePath Γ (treePar Γ fun v => (F v).bind id) n u, F v ≠ none := by
    intro n u hu
    refine treePath_congr (fun v => F v ≠ none) (fun v hv => ?_) (fun v p hv hp => ?_) n u hu
    · simp only [treePar, hFG v hv]
    · obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp hp
      exact (hrk v x (hsome v x hx)).2.1
  have hA : ∀ v, treeSub Γ (fun v => (F v).bind id) w v = treeSub Γ (fun v => (G v).bind id) w v := by
    intro v
    refine Finset.sum_congr rfl fun u _ => ?_
    by_cases hu : F u = none
    · rw [hw u hu, ite_self, ite_self]
    · rw [(hpath _ u hu).1]
  have hB : ∀ v, F v = none → treeSub Γ (fun v => (G v).bind id) w v = 0 := by
    intro v hv
    refine Finset.sum_eq_zero fun u _ => ?_
    by_cases hu : F u = none
    · rw [hw u hu, ite_self]
    · rw [(hpath _ u hu).1]
      refine ite_eq_right fun hc => ?_
      exact (hpath _ u hu).2 v (by simpa [List.contains_eq_mem] using hc) hv
  have hcase : ∀ x, ((F (Γ.g.vtx x)).bind id = some x → (G (Γ.g.vtx x)).bind id = some x) ∧
      ((F (Γ.g.vtx x)).bind id ≠ some x → (G (Γ.g.vtx x)).bind id = some x →
        F (Γ.g.vtx x) = none) := by
    intro x
    constructor
    · intro e
      rw [hFG _ (by rw [hsome _ _ e]; simp)]; exact e
    · intro e e'
      by_contra hn
      rw [hFG _ hn] at e'
      exact e e'
  have hpar : ∀ x, (F (Γ.g.vtx x)).bind id = some x → F (Γ.g.vtx (Γ.g.pair x)) ≠ none :=
    fun x e => (hrk _ x (hsome _ _ e)).2.1
  unfold treeCoeff
  dsimp only
  by_cases h1 : (F (Γ.g.vtx h)).bind id = some h
  · rw [ite_eq_left h1, ite_eq_left ((hcase h).1 h1), hA]
  · rw [ite_eq_right h1]
    by_cases h2 : (F (Γ.g.vtx (Γ.g.pair h))).bind id = some (Γ.g.pair h)
    · have h3 := hpar _ h2
      rw [Γ.g.pair_invol] at h3
      rw [ite_eq_left h2, ite_eq_right (fun e => h3 ((hcase h).2 h1 e)),
        ite_eq_left ((hcase _).1 h2), hA]
    · rw [ite_eq_right h2]
      by_cases h3 : (G (Γ.g.vtx h)).bind id = some h
      · rw [ite_eq_left h3, hB _ ((hcase h).2 h1 h3)]
      · rw [ite_eq_right h3]
        by_cases h4 : (G (Γ.g.vtx (Γ.g.pair h))).bind id = some (Γ.g.pair h)
        · rw [ite_eq_left h4, hB _ ((hcase _).2 h2 h4), neg_zero]
        · rw [ite_eq_right h4]

/-- **[R.15a.3.p2.v83] The checks [GE.7o] with `q` off `S`** hold if the `q` search off `S` reaches
every vertex with a `q` source. -/
theorem checks_avoiding (hwf : Γ.g.WellFormed) (hV : 0 < Γ.g.nV) (hq : ∑ v, qSource Γ v = 0)
    (S : Finset (Fin Γ.g.nV)) (hS : ∀ v, qSource Γ v ≠ 0 →
      bfsFrom Γ (fun h => decide (Γ.g.vtx h ∉ S) && decide (Γ.g.vtx (Γ.g.pair h) ∉ S)) (rootInit Γ)
        Γ.g.nV v ≠ none)
    (hlen : (chords Γ).length = Γ.g.loops) : Checks S hlen := by
  obtain ⟨r, hr⟩ := root_exists (Γ := Γ) hV
  obtain ⟨c1, -, c3, -, c5⟩ := checks_empty hwf hV hq hlen
  set F := bfsFrom Γ (fun h => decide (Γ.g.vtx h ∉ S) && decide (Γ.g.vtx (Γ.g.pair h) ∉ S))
    (rootInit Γ) Γ.g.nV with hF
  have hI : BfsInv Γ F := bfsFrom_inv _ _ rootInit_inv _
  have hr1 : F r ≠ none := by
    have h0 : rootInit Γ r ≠ none := by simp [rootInit, (hr r).mpr rfl]
    rw [hF, bfsFrom_mono _ _ _ r h0]; exact h0
  have hT := isTree_of_inv _ (bfsFrom_inv (fun _ => true) F hI Γ.g.nV)
    (bfsFrom_all _ (fun _ => rfl) hwf.connected _ r hr1) r hr
  have hqc : ∀ h, qCoeff S h =
      treeCoeff Γ (fun v => (bfsFrom Γ (fun _ => true) F Γ.g.nV v).bind id) (qSource Γ) h :=
    fun h => (qCoeff_eq S h).trans (treeCoeff_eq_of_extends hI
      (fun v hv => bfsFrom_mono _ _ _ v hv) (fun v hv => by
        by_contra hne; exact hS v hne hv) h)
  refine ⟨c1, fun h => ?_, c3, fun v => ?_, c5⟩
  · rw [hqc, hqc, hT.tc_pair]
  · simp only [hqc]
    rw [hT.tc_sum, hq]
    simp

end GE.Canon

end DISFact
