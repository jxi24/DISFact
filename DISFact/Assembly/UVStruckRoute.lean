import DISFact.Assembly.UVStruckValue
import DISFact.Assembly.UVVertexSideSum
import DISFact.Assembly.RouteVertex

/-!
# [R.15a.3.p3.s60]–[R.15a.3.p3.s64] The chosen routing of the struck-line graphs in every labelling (B95)

For the routing [GE.7] of any relabelling, in the old labels: the gluon carries the loop `u` and a target leg the loop `o`
(`StruckBasis`), the photon enters the cut line with coefficient `1`, and [GE.19a] gives the one entry `⟨u, .selfEnergy⟩`.
-/

namespace DISFact

open CtGraphs DISFact.GE

/-- **[R.15a.3.p3.s60]** The target alone is a region of `selfEnergyCutLeft`. -/
theorem struckLeft_isRegion_target {nf : ℕ} (f : Fin nf) :
    (selfEnergyCutLeft f).IsRegion ({0} : Finset (Fin 5)) := by
  have hT : (selfEnergyCutLeft f).attachments ({0} : Finset (Fin 5)) true = {0} := by
    ext h; fin_cases h <;> simp [CutGraph.attachments]
  have hF : (selfEnergyCutLeft f).attachments ({0} : Finset (Fin 5)) false = {1} := by
    ext h; fin_cases h <;> simp [CutGraph.attachments]
  have hLT : (selfEnergyCutLeft f).targetLegs true = {0} := by
    ext h; fin_cases h <;> simp [CutGraph.targetLegs]
  have hLF : (selfEnergyCutLeft f).targetLegs false = {1} := by
    ext h; fin_cases h <;> simp [CutGraph.targetLegs]
  exact
  { target_mem := by intro v hv; fin_cases v <;> simp_all
    current_not_mem := by intro v f' hv; fin_cases v <;> simp_all
    A_connected := FGraph.inducedConnected_of_root _ _ 0 fun v hv => by
      fin_cases v <;> simp at hv
      rfl
    H_connected := FGraph.inducedConnected_of_root _ _ 1 fun v hv => by
      fin_cases v <;> simp at hv
      · rfl
      · exact .tail (.tail (.single ⟨by simp, by simp, 2, rfl, rfl⟩) ⟨by simp, by simp, 4, rfl, rfl⟩)
          ⟨by simp, by simp, 7, rfl, rfl⟩
      · exact .single ⟨by simp, by simp, 2, rfl, rfl⟩
      · exact .tail (.single ⟨by simp, by simp, 2, rfl, rfl⟩) ⟨by simp, by simp, 4, rfl, rfl⟩
    attach_nonempty := by intro s; cases s <;> simp [hT, hF]
    attach_parton := by
      intro s h hh; cases s <;> simp only [hT, hF, Finset.mem_singleton] at hh <;> subst hh <;>
        trivial
    attach_one_quark := by
      intro s h hh h' hh' _ _
      cases s <;> simp only [hT, hF, Finset.mem_singleton] at hh hh' <;> rw [hh, hh']
    attach_not_cut := by
      intro s h hh
      cases s <;> simp only [hT, hF, Finset.mem_singleton] at hh <;> subst hh <;>
        simp [CutGraph.IsCut, FieldKind.dual]
    target_one_quark := by
      intro s h hh h' hh' _ _
      cases s <;> simp only [hLT, hLF, Finset.mem_singleton] at hh hh' <;> rw [hh, hh']
    target_no_ghost := by
      intro s h hh
      cases s <;> simp only [hLT, hLF, Finset.mem_singleton] at hh <;> subst hh <;>
        simp [CutGraph.isGhostLike, FieldKind.dual]
    no_target_selfEnergy := of_decide_eq_true rfl
    H_photon := of_decide_eq_true rfl }

/-- **[R.15a.3.p3.s60]** Both passes of [GE.7] see the current vertices, the quark-line pass sees the loop vertices. -/
theorem struckLeft_seen {nf : ℕ} (f : Fin nf) (σV : Equiv.Perm (Fin (selfEnergyCutLeft f).g.nV))
    (σH : Equiv.Perm (Fin (selfEnergyCutLeft f).g.nH)) :
    (Seen (selfEnergyCutLeft f) σV σH 5 (1 : Fin 5) ∧ Seen (selfEnergyCutLeft f) σV σH 5 (2 : Fin 5)) ∧
      SeenK (selfEnergyCutLeft f) σV σH 5 (3 : Fin 5) ∧ SeenK (selfEnergyCutLeft f) σV σH 5 (4 : Fin 5) := by
  constructor
  · obtain ⟨w, hw, h0⟩ := exists_seen_photon (Γ := selfEnergyCutLeft f) (σV := σV) (σH := σH) (u := (1 : Fin 5)) rfl
    have hw' : w = (1 : Fin 5) ∨ w = (2 : Fin 5) := by
      fin_cases w <;> first | exact Or.inl rfl | exact Or.inr rfl | exact absurd hw (by simp [VertexKind.photonFlavor])
    rcases hw' with rfl | rfl
    · have h3 : Seen (selfEnergyCutLeft f) σV σH 1 (3 : Fin 5) := Seen.step (Γ := selfEnergyCutLeft f) (n := 0) (5 : Fin 12) rfl h0
      have h4 : Seen (selfEnergyCutLeft f) σV σH 2 (4 : Fin 5) := Seen.step (Γ := selfEnergyCutLeft f) (n := 1) (8 : Fin 12) rfl h3
      have h2 : Seen (selfEnergyCutLeft f) σV σH 3 (2 : Fin 5) := Seen.step (Γ := selfEnergyCutLeft f) (n := 2) (11 : Fin 12) rfl h4
      exact ⟨h0.succ.succ.succ.succ.succ, h2.succ.succ⟩
    · have h4 : Seen (selfEnergyCutLeft f) σV σH 1 (4 : Fin 5) := Seen.step (Γ := selfEnergyCutLeft f) (n := 0) (7 : Fin 12) rfl h0
      have h3 : Seen (selfEnergyCutLeft f) σV σH 2 (3 : Fin 5) := Seen.step (Γ := selfEnergyCutLeft f) (n := 1) (4 : Fin 12) rfl h4
      have h1 : Seen (selfEnergyCutLeft f) σV σH 3 (1 : Fin 5) := Seen.step (Γ := selfEnergyCutLeft f) (n := 2) (2 : Fin 12) rfl h3
      exact ⟨h1.succ.succ, h0.succ.succ.succ.succ.succ⟩
  · obtain ⟨w, hw, h0⟩ := exists_rootInit_photon (Γ := selfEnergyCutLeft f) (σV := σV) (σH := σH) (u := (1 : Fin 5)) rfl
    have h0 : SeenK (selfEnergyCutLeft f) σV σH 0 w := h0
    have hw' : w = (1 : Fin 5) ∨ w = (2 : Fin 5) := by
      fin_cases w <;> first | exact Or.inl rfl | exact Or.inr rfl | exact absurd hw (by simp [VertexKind.photonFlavor])
    rcases hw' with rfl | rfl
    · have h3 : SeenK (selfEnergyCutLeft f) σV σH 1 (3 : Fin 5) := SeenK.step (Γ := selfEnergyCutLeft f) (n := 0) (5 : Fin 12) rfl rfl h0
      have h4 : SeenK (selfEnergyCutLeft f) σV σH 2 (4 : Fin 5) := SeenK.step (Γ := selfEnergyCutLeft f) (n := 1) (8 : Fin 12) rfl rfl h3
      exact ⟨h3.succ.succ.succ.succ, h4.succ.succ.succ⟩
    · have h4 : SeenK (selfEnergyCutLeft f) σV σH 1 (4 : Fin 5) := SeenK.step (Γ := selfEnergyCutLeft f) (n := 0) (7 : Fin 12) rfl rfl h0
      have h3 : SeenK (selfEnergyCutLeft f) σV σH 2 (3 : Fin 5) := SeenK.step (Γ := selfEnergyCutLeft f) (n := 1) (4 : Fin 12) rfl rfl h4
      exact ⟨h3.succ.succ.succ, h4.succ.succ.succ.succ⟩

/-- **[R.15a.3.p3.s61]** The UV subtractions [GE.19a] of `selfEnergyCutLeft` on a `StruckBasis`. -/
theorem struckLeft_uvSubsOf {nf : ℕ} (f : Fin nf) {R : MomentumRouting (selfEnergyCutLeft f)} {o u : Fin (selfEnergyCutLeft f).g.loops}
    (B : StruckBasis R (2 : Fin 12) (6 : Fin 12) u o) : uvSubsOf R = [⟨u, .selfEnergy⟩] := by
  obtain ⟨⟨a1, -⟩, ⟨b1, b2, -, -⟩, h3, h10, ha, hg⟩ := struckLeft_coeffs f R
  have gg := B.gg
  have gt := B.gt
  have ag := B.ag
  have at' := B.at'
  rw [hg] at gg gt
  rw [ha] at ag at'
  have p2 : ∀ j, R.loopCoeff 5 j = -R.loopCoeff 2 j := fun j => congrFun (R.pair_loop 2) j
  have p4 : ∀ j, R.loopCoeff 8 j = -R.loopCoeff 4 j := fun j => congrFun (R.pair_loop 4) j
  have p6 : ∀ j, R.loopCoeff 9 j = -R.loopCoeff 6 j := fun j => congrFun (R.pair_loop 6) j
  have p7 : ∀ j, R.loopCoeff 11 j = -R.loopCoeff 7 j := fun j => congrFun (R.pair_loop 7) j
  have hc := ((selfEnergyCutLeft_struckGraph f).coeffs R).2.2.1 u
  have := a1 u; have := b1 u; have := b2 u; have := h3 u; have := h10 u; have := ha u; have := hg u
  have := p2 u; have := p4 u; have := p6 u; have := p7 u
  have z : ∀ x : Fin 12, x ≠ 4 → x ≠ 6 → x ≠ 8 → x ≠ 9 → R.loopCoeff x u = 0 := by
    intro x h4 h6 h8 h9
    have : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 5 ∨ x = 7 ∨ x = 10 ∨ x = 11 := by
      clear * - h4 h6 h8 h9
      revert x; decide
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  have nz : ∀ x : Fin 12, (x = 4 ∨ x = 6 ∨ x = 8 ∨ x = 9) → R.loopCoeff x u ≠ 0 := by
    rintro x (rfl | rfl | rfl | rfl) <;> omega
  have key : ∀ x : Fin 12, (R.loopCoeff x u != 0) = (![false, false, false, false, true, false, true, false, true, true,
      false, false] : Fin 12 → Bool) x := by
    intro x
    by_cases hx : x = 4 ∨ x = 6 ∨ x = 8 ∨ x = 9
    · rw [bne_iff_ne.mpr (nz x hx)]
      rcases hx with rfl | rfl | rfl | rfl <;> rfl
    · have hz := z x (fun h => hx (.inl h)) (fun h => hx (.inr (.inl h))) (fun h => hx (.inr (.inr (.inl h))))
        (fun h => hx (.inr (.inr (.inr h))))
      rw [hz]
      clear * - hx
      revert x; decide
  have h0 : R.loopCoeff (0 : Fin 12) o ≠ 0 := by have := b1 o; omega
  refine filterMap_two (fun j => (B.two j).symm) _ ?_ ?_
  · dsimp only
    rw [ite_eq_left]
    refine Bool.or_eq_true_iff.mpr (Or.inl (List.any_eq_true.mpr ⟨(0 : Fin 12), ?_, rfl⟩))
    exact List.mem_filter.mpr ⟨List.mem_finRange _, by simpa using h0⟩
  · have key' : ∀ x : Fin (selfEnergyCutLeft f).g.nH, (R.loopCoeff x u != 0) = (![false, false, false, false, true, false, true, false,
        true, true, false, false] : Fin 12 → Bool) x := key
    simp only [key']
    rfl

/-- **[R.15a.3.p3.s61] The routing facts of `selfEnergyCutLeft` in every labelling**, in the old labels. -/
theorem struckLeft_routing_facts {nf : ℕ} (f : Fin nf) {σV : Equiv.Perm (Fin (selfEnergyCutLeft f).g.nV)}
    {σH : Equiv.Perm (Fin (selfEnergyCutLeft f).g.nH)} {R' : MomentumRouting ((selfEnergyCutLeft f).relabel σV σH)}
    (hR : canonicalRoutingAvoiding ((selfEnergyCutLeft f).relabel σV σH) ((selfEnergyCutLeft f).relabel σV σH).regionUnion = some R') :
    ∃ o u, StruckBasis R'.unrelabel (2 : Fin 12) (6 : Fin 12) u o ∧ R'.unrelabel.qCoeff (7 : Fin 12) = 1 ∧
      uvSubsOf R'.unrelabel = [⟨u, .selfEnergy⟩] := by
  have hD : (selfEnergyCutLeft f).IsDIS := by
    have h := selfEnergyCutLeft_mem_disGraphs f
    simp only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at h
    exact h.1
  have hW := Canon.hasCutWilson_eq_false_of_isDIS hD.toIsDISBase
  obtain ⟨⟨s1, s2⟩, k3, k4⟩ := struckLeft_seen f σV σH
  obtain ⟨o, ho⟩ := exists_coord_at_target_unrelabel hD.wf hW hR (a := (0 : Fin 12)) (b := (1 : Fin 12)) (by simp) rfl rfl
    s1 s2
  obtain ⟨u, hu⟩ := exists_coord_unrelabel_of_seenK hD.wf hW hR (h := (6 : Fin 12)) rfl rfl k3 k4
  have hne : u ≠ o := by
    rintro rfl
    rcases hu with h | h <;> rcases ho with h' | h' | h' | h' <;> exact absurd (h.symm.trans h') (by simp)
  have two : ∀ j, j = u ∨ j = o := by
    have : ∀ n : ℕ, n = 2 → ∀ o u : Fin n, u ≠ o → ∀ j, j = u ∨ j = o := by
      rintro n rfl; decide
    exact this _ (by simp [FGraph.loops]) o u hne
  have B := (selfEnergyCutLeft_struckGraph f).basis_of_coord R'.unrelabel two hne hu (by
    rcases ho with h | h | h | h <;>
      first | exact .inl h | exact .inr (.inl h) | exact .inr (.inr (.inl h)) | exact .inr (.inr (.inr h)))
  refine ⟨o, u, B, ?_, struckLeft_uvSubsOf f B⟩
  have q0 : R'.unrelabel.qCoeff (0 : Fin 12) = 0 := by
    refine canonicalRoutingAvoiding_qAvoids _ _ R' hR (σH (0 : Fin 12)) ?_
    have h1 : (selfEnergyCutLeft f).g.vtx (0 : Fin 12) ∈ (selfEnergyCutLeft f).regionUnion :=
      CutGraph.A_subset_regionUnion (Γ := selfEnergyCutLeft f)
        (⟨({0} : Finset (Fin 5)), struckLeft_isRegion_target f⟩ : Region (selfEnergyCutLeft f)) (Finset.mem_singleton_self _)
    rw [relabel_vtx]
    exact (mem_regionUnion_relabel _).mpr h1
  have := (struckLeft_coeffs f R'.unrelabel).2.1.2.2.1
  omega

/-- **[R.15a.3.p3.s60]** The target alone is a region of `selfEnergyCutRight`. -/
theorem struckRight_isRegion_target {nf : ℕ} (f : Fin nf) :
    (selfEnergyCutRight f).IsRegion ({0} : Finset (Fin 5)) := by
  have hT : (selfEnergyCutRight f).attachments ({0} : Finset (Fin 5)) true = {0} := by
    ext h; fin_cases h <;> simp [CutGraph.attachments]
  have hF : (selfEnergyCutRight f).attachments ({0} : Finset (Fin 5)) false = {1} := by
    ext h; fin_cases h <;> simp [CutGraph.attachments]
  have hLT : (selfEnergyCutRight f).targetLegs true = {0} := by
    ext h; fin_cases h <;> simp [CutGraph.targetLegs]
  have hLF : (selfEnergyCutRight f).targetLegs false = {1} := by
    ext h; fin_cases h <;> simp [CutGraph.targetLegs]
  exact
  { target_mem := by intro v hv; fin_cases v <;> simp_all
    current_not_mem := by intro v f' hv; fin_cases v <;> simp_all
    A_connected := FGraph.inducedConnected_of_root _ _ 0 fun v hv => by
      fin_cases v <;> simp at hv
      rfl
    H_connected := FGraph.inducedConnected_of_root _ _ 1 fun v hv => by
      fin_cases v <;> simp at hv
      · rfl
      · exact .tail (.tail (.single ⟨by simp, by simp, 2, rfl, rfl⟩) ⟨by simp, by simp, 4, rfl, rfl⟩)
          ⟨by simp, by simp, 7, rfl, rfl⟩
      · exact .single ⟨by simp, by simp, 2, rfl, rfl⟩
      · exact .tail (.single ⟨by simp, by simp, 2, rfl, rfl⟩) ⟨by simp, by simp, 4, rfl, rfl⟩
    attach_nonempty := by intro s; cases s <;> simp [hT, hF]
    attach_parton := by
      intro s h hh; cases s <;> simp only [hT, hF, Finset.mem_singleton] at hh <;> subst hh <;>
        trivial
    attach_one_quark := by
      intro s h hh h' hh' _ _
      cases s <;> simp only [hT, hF, Finset.mem_singleton] at hh hh' <;> rw [hh, hh']
    attach_not_cut := by
      intro s h hh
      cases s <;> simp only [hT, hF, Finset.mem_singleton] at hh <;> subst hh <;>
        simp [CutGraph.IsCut, FieldKind.dual]
    target_one_quark := by
      intro s h hh h' hh' _ _
      cases s <;> simp only [hLT, hLF, Finset.mem_singleton] at hh hh' <;> rw [hh, hh']
    target_no_ghost := by
      intro s h hh
      cases s <;> simp only [hLT, hLF, Finset.mem_singleton] at hh <;> subst hh <;>
        simp [CutGraph.isGhostLike, FieldKind.dual]
    no_target_selfEnergy := of_decide_eq_true rfl
    H_photon := of_decide_eq_true rfl }

/-- **[R.15a.3.p3.s60]** Both passes of [GE.7] see the current vertices, the quark-line pass sees the loop vertices. -/
theorem struckRight_seen {nf : ℕ} (f : Fin nf) (σV : Equiv.Perm (Fin (selfEnergyCutRight f).g.nV))
    (σH : Equiv.Perm (Fin (selfEnergyCutRight f).g.nH)) :
    (Seen (selfEnergyCutRight f) σV σH 5 (1 : Fin 5) ∧ Seen (selfEnergyCutRight f) σV σH 5 (2 : Fin 5)) ∧
      SeenK (selfEnergyCutRight f) σV σH 5 (3 : Fin 5) ∧ SeenK (selfEnergyCutRight f) σV σH 5 (4 : Fin 5) := by
  constructor
  · obtain ⟨w, hw, h0⟩ := exists_seen_photon (Γ := selfEnergyCutRight f) (σV := σV) (σH := σH) (u := (1 : Fin 5)) rfl
    have hw' : w = (1 : Fin 5) ∨ w = (2 : Fin 5) := by
      fin_cases w <;> first | exact Or.inl rfl | exact Or.inr rfl | exact absurd hw (by simp [VertexKind.photonFlavor])
    rcases hw' with rfl | rfl
    · have h3 : Seen (selfEnergyCutRight f) σV σH 1 (3 : Fin 5) := Seen.step (Γ := selfEnergyCutRight f) (n := 0) (5 : Fin 12) rfl h0
      have h4 : Seen (selfEnergyCutRight f) σV σH 2 (4 : Fin 5) := Seen.step (Γ := selfEnergyCutRight f) (n := 1) (8 : Fin 12) rfl h3
      have h2 : Seen (selfEnergyCutRight f) σV σH 3 (2 : Fin 5) := Seen.step (Γ := selfEnergyCutRight f) (n := 2) (11 : Fin 12) rfl h4
      exact ⟨h0.succ.succ.succ.succ.succ, h2.succ.succ⟩
    · have h4 : Seen (selfEnergyCutRight f) σV σH 1 (4 : Fin 5) := Seen.step (Γ := selfEnergyCutRight f) (n := 0) (7 : Fin 12) rfl h0
      have h3 : Seen (selfEnergyCutRight f) σV σH 2 (3 : Fin 5) := Seen.step (Γ := selfEnergyCutRight f) (n := 1) (4 : Fin 12) rfl h4
      have h1 : Seen (selfEnergyCutRight f) σV σH 3 (1 : Fin 5) := Seen.step (Γ := selfEnergyCutRight f) (n := 2) (2 : Fin 12) rfl h3
      exact ⟨h1.succ.succ, h0.succ.succ.succ.succ.succ⟩
  · obtain ⟨w, hw, h0⟩ := exists_rootInit_photon (Γ := selfEnergyCutRight f) (σV := σV) (σH := σH) (u := (1 : Fin 5)) rfl
    have h0 : SeenK (selfEnergyCutRight f) σV σH 0 w := h0
    have hw' : w = (1 : Fin 5) ∨ w = (2 : Fin 5) := by
      fin_cases w <;> first | exact Or.inl rfl | exact Or.inr rfl | exact absurd hw (by simp [VertexKind.photonFlavor])
    rcases hw' with rfl | rfl
    · have h3 : SeenK (selfEnergyCutRight f) σV σH 1 (3 : Fin 5) := SeenK.step (Γ := selfEnergyCutRight f) (n := 0) (5 : Fin 12) rfl rfl h0
      have h4 : SeenK (selfEnergyCutRight f) σV σH 2 (4 : Fin 5) := SeenK.step (Γ := selfEnergyCutRight f) (n := 1) (8 : Fin 12) rfl rfl h3
      exact ⟨h3.succ.succ.succ.succ, h4.succ.succ.succ⟩
    · have h4 : SeenK (selfEnergyCutRight f) σV σH 1 (4 : Fin 5) := SeenK.step (Γ := selfEnergyCutRight f) (n := 0) (7 : Fin 12) rfl rfl h0
      have h3 : SeenK (selfEnergyCutRight f) σV σH 2 (3 : Fin 5) := SeenK.step (Γ := selfEnergyCutRight f) (n := 1) (4 : Fin 12) rfl rfl h4
      exact ⟨h3.succ.succ.succ, h4.succ.succ.succ.succ⟩

/-- **[R.15a.3.p3.s62]** The UV subtractions [GE.19a] of `selfEnergyCutRight` on a `StruckBasis`. -/
theorem struckRight_uvSubsOf {nf : ℕ} (f : Fin nf) {R : MomentumRouting (selfEnergyCutRight f)} {o u : Fin (selfEnergyCutRight f).g.loops}
    (B : StruckBasis R (2 : Fin 12) (6 : Fin 12) u o) : uvSubsOf R = [⟨u, .selfEnergy⟩] := by
  obtain ⟨⟨a1, -⟩, ⟨b1, b2, -, -⟩, h3, h10, ha, hg⟩ := struckRight_coeffs f R
  have gg := B.gg
  have gt := B.gt
  have ag := B.ag
  have at' := B.at'
  rw [hg] at gg gt
  rw [ha] at ag at'
  have p2 : ∀ j, R.loopCoeff 5 j = -R.loopCoeff 2 j := fun j => congrFun (R.pair_loop 2) j
  have p4 : ∀ j, R.loopCoeff 8 j = -R.loopCoeff 4 j := fun j => congrFun (R.pair_loop 4) j
  have p6 : ∀ j, R.loopCoeff 9 j = -R.loopCoeff 6 j := fun j => congrFun (R.pair_loop 6) j
  have p7 : ∀ j, R.loopCoeff 11 j = -R.loopCoeff 7 j := fun j => congrFun (R.pair_loop 7) j
  have hc := ((selfEnergyCutRight_struckGraph f).coeffs R).2.2.1 u
  have := a1 u; have := b1 u; have := b2 u; have := h3 u; have := h10 u; have := ha u; have := hg u
  have := p2 u; have := p4 u; have := p6 u; have := p7 u
  have z : ∀ x : Fin 12, x ≠ 4 → x ≠ 6 → x ≠ 8 → x ≠ 9 → R.loopCoeff x u = 0 := by
    intro x h4 h6 h8 h9
    have : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 5 ∨ x = 7 ∨ x = 10 ∨ x = 11 := by
      clear * - h4 h6 h8 h9
      revert x; decide
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  have nz : ∀ x : Fin 12, (x = 4 ∨ x = 6 ∨ x = 8 ∨ x = 9) → R.loopCoeff x u ≠ 0 := by
    rintro x (rfl | rfl | rfl | rfl) <;> omega
  have key : ∀ x : Fin 12, (R.loopCoeff x u != 0) = (![false, false, false, false, true, false, true, false, true, true,
      false, false] : Fin 12 → Bool) x := by
    intro x
    by_cases hx : x = 4 ∨ x = 6 ∨ x = 8 ∨ x = 9
    · rw [bne_iff_ne.mpr (nz x hx)]
      rcases hx with rfl | rfl | rfl | rfl <;> rfl
    · have hz := z x (fun h => hx (.inl h)) (fun h => hx (.inr (.inl h))) (fun h => hx (.inr (.inr (.inl h))))
        (fun h => hx (.inr (.inr (.inr h))))
      rw [hz]
      clear * - hx
      revert x; decide
  have h0 : R.loopCoeff (0 : Fin 12) o ≠ 0 := by have := b1 o; omega
  refine filterMap_two (fun j => (B.two j).symm) _ ?_ ?_
  · dsimp only
    rw [ite_eq_left]
    refine Bool.or_eq_true_iff.mpr (Or.inl (List.any_eq_true.mpr ⟨(0 : Fin 12), ?_, rfl⟩))
    exact List.mem_filter.mpr ⟨List.mem_finRange _, by simpa using h0⟩
  · have key' : ∀ x : Fin (selfEnergyCutRight f).g.nH, (R.loopCoeff x u != 0) = (![false, false, false, false, true, false, true, false,
        true, true, false, false] : Fin 12 → Bool) x := key
    simp only [key']
    rfl

/-- **[R.15a.3.p3.s62] The routing facts of `selfEnergyCutRight` in every labelling**, in the old labels. -/
theorem struckRight_routing_facts {nf : ℕ} (f : Fin nf) {σV : Equiv.Perm (Fin (selfEnergyCutRight f).g.nV)}
    {σH : Equiv.Perm (Fin (selfEnergyCutRight f).g.nH)} {R' : MomentumRouting ((selfEnergyCutRight f).relabel σV σH)}
    (hR : canonicalRoutingAvoiding ((selfEnergyCutRight f).relabel σV σH) ((selfEnergyCutRight f).relabel σV σH).regionUnion = some R') :
    ∃ o u, StruckBasis R'.unrelabel (2 : Fin 12) (6 : Fin 12) u o ∧ R'.unrelabel.qCoeff (2 : Fin 12) = 1 ∧
      uvSubsOf R'.unrelabel = [⟨u, .selfEnergy⟩] := by
  have hD : (selfEnergyCutRight f).IsDIS := by
    have h := selfEnergyCutRight_mem_disGraphs f
    simp only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at h
    exact h.1
  have hW := Canon.hasCutWilson_eq_false_of_isDIS hD.toIsDISBase
  obtain ⟨⟨s1, s2⟩, k3, k4⟩ := struckRight_seen f σV σH
  obtain ⟨o, ho⟩ := exists_coord_at_target_unrelabel hD.wf hW hR (a := (0 : Fin 12)) (b := (1 : Fin 12)) (by simp) rfl rfl
    s1 s2
  obtain ⟨u, hu⟩ := exists_coord_unrelabel_of_seenK hD.wf hW hR (h := (6 : Fin 12)) rfl rfl k3 k4
  have hne : u ≠ o := by
    rintro rfl
    rcases hu with h | h <;> rcases ho with h' | h' | h' | h' <;> exact absurd (h.symm.trans h') (by simp)
  have two : ∀ j, j = u ∨ j = o := by
    have : ∀ n : ℕ, n = 2 → ∀ o u : Fin n, u ≠ o → ∀ j, j = u ∨ j = o := by
      rintro n rfl; decide
    exact this _ (by simp [FGraph.loops]) o u hne
  have B := (selfEnergyCutRight_struckGraph f).basis_of_coord R'.unrelabel two hne hu (by
    rcases ho with h | h | h | h <;>
      first | exact .inl h | exact .inr (.inl h) | exact .inr (.inr (.inl h)) | exact .inr (.inr (.inr h)))
  refine ⟨o, u, B, ?_, struckRight_uvSubsOf f B⟩
  have q0 : R'.unrelabel.qCoeff (0 : Fin 12) = 0 := by
    refine canonicalRoutingAvoiding_qAvoids _ _ R' hR (σH (0 : Fin 12)) ?_
    have h1 : (selfEnergyCutRight f).g.vtx (0 : Fin 12) ∈ (selfEnergyCutRight f).regionUnion :=
      CutGraph.A_subset_regionUnion (Γ := selfEnergyCutRight f)
        (⟨({0} : Finset (Fin 5)), struckRight_isRegion_target f⟩ : Region (selfEnergyCutRight f)) (Finset.mem_singleton_self _)
    rw [relabel_vtx]
    exact (mem_regionUnion_relabel _).mpr h1
  have := (struckRight_coeffs f R'.unrelabel).2.1.2.2.1
  omega

/-- **[R.15a.3.p3.s60]** The target alone is a region of `antiSelfEnergyCutLeft`. -/
theorem struckAntiLeft_isRegion_target {nf : ℕ} (f : Fin nf) :
    (antiSelfEnergyCutLeft f).IsRegion ({0} : Finset (Fin 5)) := by
  have hT : (antiSelfEnergyCutLeft f).attachments ({0} : Finset (Fin 5)) true = {0} := by
    ext h; fin_cases h <;> simp [CutGraph.attachments]
  have hF : (antiSelfEnergyCutLeft f).attachments ({0} : Finset (Fin 5)) false = {1} := by
    ext h; fin_cases h <;> simp [CutGraph.attachments]
  have hLT : (antiSelfEnergyCutLeft f).targetLegs true = {0} := by
    ext h; fin_cases h <;> simp [CutGraph.targetLegs]
  have hLF : (antiSelfEnergyCutLeft f).targetLegs false = {1} := by
    ext h; fin_cases h <;> simp [CutGraph.targetLegs]
  exact
  { target_mem := by intro v hv; fin_cases v <;> simp_all
    current_not_mem := by intro v f' hv; fin_cases v <;> simp_all
    A_connected := FGraph.inducedConnected_of_root _ _ 0 fun v hv => by
      fin_cases v <;> simp at hv
      rfl
    H_connected := FGraph.inducedConnected_of_root _ _ 1 fun v hv => by
      fin_cases v <;> simp at hv
      · rfl
      · exact .tail (.tail (.single ⟨by simp, by simp, 2, rfl, rfl⟩) ⟨by simp, by simp, 4, rfl, rfl⟩)
          ⟨by simp, by simp, 7, rfl, rfl⟩
      · exact .single ⟨by simp, by simp, 2, rfl, rfl⟩
      · exact .tail (.single ⟨by simp, by simp, 2, rfl, rfl⟩) ⟨by simp, by simp, 4, rfl, rfl⟩
    attach_nonempty := by intro s; cases s <;> simp [hT, hF]
    attach_parton := by
      intro s h hh; cases s <;> simp only [hT, hF, Finset.mem_singleton] at hh <;> subst hh <;>
        trivial
    attach_one_quark := by
      intro s h hh h' hh' _ _
      cases s <;> simp only [hT, hF, Finset.mem_singleton] at hh hh' <;> rw [hh, hh']
    attach_not_cut := by
      intro s h hh
      cases s <;> simp only [hT, hF, Finset.mem_singleton] at hh <;> subst hh <;>
        simp [CutGraph.IsCut, FieldKind.dual]
    target_one_quark := by
      intro s h hh h' hh' _ _
      cases s <;> simp only [hLT, hLF, Finset.mem_singleton] at hh hh' <;> rw [hh, hh']
    target_no_ghost := by
      intro s h hh
      cases s <;> simp only [hLT, hLF, Finset.mem_singleton] at hh <;> subst hh <;>
        simp [CutGraph.isGhostLike, FieldKind.dual]
    no_target_selfEnergy := of_decide_eq_true rfl
    H_photon := of_decide_eq_true rfl }

/-- **[R.15a.3.p3.s60]** Both passes of [GE.7] see the current vertices, the quark-line pass sees the loop vertices. -/
theorem struckAntiLeft_seen {nf : ℕ} (f : Fin nf) (σV : Equiv.Perm (Fin (antiSelfEnergyCutLeft f).g.nV))
    (σH : Equiv.Perm (Fin (antiSelfEnergyCutLeft f).g.nH)) :
    (Seen (antiSelfEnergyCutLeft f) σV σH 5 (1 : Fin 5) ∧ Seen (antiSelfEnergyCutLeft f) σV σH 5 (2 : Fin 5)) ∧
      SeenK (antiSelfEnergyCutLeft f) σV σH 5 (3 : Fin 5) ∧ SeenK (antiSelfEnergyCutLeft f) σV σH 5 (4 : Fin 5) := by
  constructor
  · obtain ⟨w, hw, h0⟩ := exists_seen_photon (Γ := antiSelfEnergyCutLeft f) (σV := σV) (σH := σH) (u := (1 : Fin 5)) rfl
    have hw' : w = (1 : Fin 5) ∨ w = (2 : Fin 5) := by
      fin_cases w <;> first | exact Or.inl rfl | exact Or.inr rfl | exact absurd hw (by simp [VertexKind.photonFlavor])
    rcases hw' with rfl | rfl
    · have h3 : Seen (antiSelfEnergyCutLeft f) σV σH 1 (3 : Fin 5) := Seen.step (Γ := antiSelfEnergyCutLeft f) (n := 0) (5 : Fin 12) rfl h0
      have h4 : Seen (antiSelfEnergyCutLeft f) σV σH 2 (4 : Fin 5) := Seen.step (Γ := antiSelfEnergyCutLeft f) (n := 1) (8 : Fin 12) rfl h3
      have h2 : Seen (antiSelfEnergyCutLeft f) σV σH 3 (2 : Fin 5) := Seen.step (Γ := antiSelfEnergyCutLeft f) (n := 2) (11 : Fin 12) rfl h4
      exact ⟨h0.succ.succ.succ.succ.succ, h2.succ.succ⟩
    · have h4 : Seen (antiSelfEnergyCutLeft f) σV σH 1 (4 : Fin 5) := Seen.step (Γ := antiSelfEnergyCutLeft f) (n := 0) (7 : Fin 12) rfl h0
      have h3 : Seen (antiSelfEnergyCutLeft f) σV σH 2 (3 : Fin 5) := Seen.step (Γ := antiSelfEnergyCutLeft f) (n := 1) (4 : Fin 12) rfl h4
      have h1 : Seen (antiSelfEnergyCutLeft f) σV σH 3 (1 : Fin 5) := Seen.step (Γ := antiSelfEnergyCutLeft f) (n := 2) (2 : Fin 12) rfl h3
      exact ⟨h1.succ.succ, h0.succ.succ.succ.succ.succ⟩
  · obtain ⟨w, hw, h0⟩ := exists_rootInit_photon (Γ := antiSelfEnergyCutLeft f) (σV := σV) (σH := σH) (u := (1 : Fin 5)) rfl
    have h0 : SeenK (antiSelfEnergyCutLeft f) σV σH 0 w := h0
    have hw' : w = (1 : Fin 5) ∨ w = (2 : Fin 5) := by
      fin_cases w <;> first | exact Or.inl rfl | exact Or.inr rfl | exact absurd hw (by simp [VertexKind.photonFlavor])
    rcases hw' with rfl | rfl
    · have h3 : SeenK (antiSelfEnergyCutLeft f) σV σH 1 (3 : Fin 5) := SeenK.step (Γ := antiSelfEnergyCutLeft f) (n := 0) (5 : Fin 12) rfl rfl h0
      have h4 : SeenK (antiSelfEnergyCutLeft f) σV σH 2 (4 : Fin 5) := SeenK.step (Γ := antiSelfEnergyCutLeft f) (n := 1) (8 : Fin 12) rfl rfl h3
      exact ⟨h3.succ.succ.succ.succ, h4.succ.succ.succ⟩
    · have h4 : SeenK (antiSelfEnergyCutLeft f) σV σH 1 (4 : Fin 5) := SeenK.step (Γ := antiSelfEnergyCutLeft f) (n := 0) (7 : Fin 12) rfl rfl h0
      have h3 : SeenK (antiSelfEnergyCutLeft f) σV σH 2 (3 : Fin 5) := SeenK.step (Γ := antiSelfEnergyCutLeft f) (n := 1) (4 : Fin 12) rfl rfl h4
      exact ⟨h3.succ.succ.succ, h4.succ.succ.succ.succ⟩

/-- **[R.15a.3.p3.s63]** The UV subtractions [GE.19a] of `antiSelfEnergyCutLeft` on a `StruckBasis`. -/
theorem struckAntiLeft_uvSubsOf {nf : ℕ} (f : Fin nf) {R : MomentumRouting (antiSelfEnergyCutLeft f)} {o u : Fin (antiSelfEnergyCutLeft f).g.loops}
    (B : StruckBasis R (11 : Fin 12) (9 : Fin 12) u o) : uvSubsOf R = [⟨u, .selfEnergy⟩] := by
  obtain ⟨⟨a1, -⟩, ⟨b1, b2, -, -⟩, h3, h10, ha, hg⟩ := struckAntiLeft_coeffs f R
  have gg := B.gg
  have gt := B.gt
  have ag := B.ag
  have at' := B.at'
  rw [hg] at gg gt
  rw [ha] at ag at'
  have p2 : ∀ j, R.loopCoeff 5 j = -R.loopCoeff 2 j := fun j => congrFun (R.pair_loop 2) j
  have p4 : ∀ j, R.loopCoeff 8 j = -R.loopCoeff 4 j := fun j => congrFun (R.pair_loop 4) j
  have p6 : ∀ j, R.loopCoeff 9 j = -R.loopCoeff 6 j := fun j => congrFun (R.pair_loop 6) j
  have p7 : ∀ j, R.loopCoeff 11 j = -R.loopCoeff 7 j := fun j => congrFun (R.pair_loop 7) j
  have hc := ((antiSelfEnergyCutLeft_struckGraph f).coeffs R).2.2.1 u
  have := a1 u; have := b1 u; have := b2 u; have := h3 u; have := h10 u; have := ha u; have := hg u
  have := p2 u; have := p4 u; have := p6 u; have := p7 u
  have z : ∀ x : Fin 12, x ≠ 4 → x ≠ 6 → x ≠ 8 → x ≠ 9 → R.loopCoeff x u = 0 := by
    intro x h4 h6 h8 h9
    have : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 5 ∨ x = 7 ∨ x = 10 ∨ x = 11 := by
      clear * - h4 h6 h8 h9
      revert x; decide
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  have nz : ∀ x : Fin 12, (x = 4 ∨ x = 6 ∨ x = 8 ∨ x = 9) → R.loopCoeff x u ≠ 0 := by
    rintro x (rfl | rfl | rfl | rfl) <;> omega
  have key : ∀ x : Fin 12, (R.loopCoeff x u != 0) = (![false, false, false, false, true, false, true, false, true, true,
      false, false] : Fin 12 → Bool) x := by
    intro x
    by_cases hx : x = 4 ∨ x = 6 ∨ x = 8 ∨ x = 9
    · rw [bne_iff_ne.mpr (nz x hx)]
      rcases hx with rfl | rfl | rfl | rfl <;> rfl
    · have hz := z x (fun h => hx (.inl h)) (fun h => hx (.inr (.inl h))) (fun h => hx (.inr (.inr (.inl h))))
        (fun h => hx (.inr (.inr (.inr h))))
      rw [hz]
      clear * - hx
      revert x; decide
  have h0 : R.loopCoeff (0 : Fin 12) o ≠ 0 := by have := b1 o; omega
  refine filterMap_two (fun j => (B.two j).symm) _ ?_ ?_
  · dsimp only
    rw [ite_eq_left]
    refine Bool.or_eq_true_iff.mpr (Or.inl (List.any_eq_true.mpr ⟨(0 : Fin 12), ?_, rfl⟩))
    exact List.mem_filter.mpr ⟨List.mem_finRange _, by simpa using h0⟩
  · have key' : ∀ x : Fin (antiSelfEnergyCutLeft f).g.nH, (R.loopCoeff x u != 0) = (![false, false, false, false, true, false, true, false,
        true, true, false, false] : Fin 12 → Bool) x := key
    simp only [key']
    rfl

/-- **[R.15a.3.p3.s63] The routing facts of `antiSelfEnergyCutLeft` in every labelling**, in the old labels. -/
theorem struckAntiLeft_routing_facts {nf : ℕ} (f : Fin nf) {σV : Equiv.Perm (Fin (antiSelfEnergyCutLeft f).g.nV)}
    {σH : Equiv.Perm (Fin (antiSelfEnergyCutLeft f).g.nH)} {R' : MomentumRouting ((antiSelfEnergyCutLeft f).relabel σV σH)}
    (hR : canonicalRoutingAvoiding ((antiSelfEnergyCutLeft f).relabel σV σH) ((antiSelfEnergyCutLeft f).relabel σV σH).regionUnion = some R') :
    ∃ o u, StruckBasis R'.unrelabel (11 : Fin 12) (9 : Fin 12) u o ∧ R'.unrelabel.qCoeff (7 : Fin 12) = 1 ∧
      uvSubsOf R'.unrelabel = [⟨u, .selfEnergy⟩] := by
  have hD : (antiSelfEnergyCutLeft f).IsDIS := by
    have h := antiSelfEnergyCutLeft_mem_disGraphs f
    simp only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at h
    exact h.1
  have hW := Canon.hasCutWilson_eq_false_of_isDIS hD.toIsDISBase
  obtain ⟨⟨s1, s2⟩, k3, k4⟩ := struckAntiLeft_seen f σV σH
  obtain ⟨o, ho⟩ := exists_coord_at_target_unrelabel hD.wf hW hR (a := (0 : Fin 12)) (b := (1 : Fin 12)) (by simp) rfl rfl
    s1 s2
  obtain ⟨u, hu⟩ := exists_coord_unrelabel_of_seenK hD.wf hW hR (h := (9 : Fin 12)) rfl rfl k4 k3
  have hne : u ≠ o := by
    rintro rfl
    rcases hu with h | h <;> rcases ho with h' | h' | h' | h' <;> exact absurd (h.symm.trans h') (by simp)
  have two : ∀ j, j = u ∨ j = o := by
    have : ∀ n : ℕ, n = 2 → ∀ o u : Fin n, u ≠ o → ∀ j, j = u ∨ j = o := by
      rintro n rfl; decide
    exact this _ (by simp [FGraph.loops]) o u hne
  have B := (antiSelfEnergyCutLeft_struckGraph f).basis_of_coord R'.unrelabel two hne hu (by
    rcases ho with h | h | h | h <;>
      first | exact .inl h | exact .inr (.inl h) | exact .inr (.inr (.inl h)) | exact .inr (.inr (.inr h)))
  refine ⟨o, u, B, ?_, struckAntiLeft_uvSubsOf f B⟩
  have q0 : R'.unrelabel.qCoeff (0 : Fin 12) = 0 := by
    refine canonicalRoutingAvoiding_qAvoids _ _ R' hR (σH (0 : Fin 12)) ?_
    have h1 : (antiSelfEnergyCutLeft f).g.vtx (0 : Fin 12) ∈ (antiSelfEnergyCutLeft f).regionUnion :=
      CutGraph.A_subset_regionUnion (Γ := antiSelfEnergyCutLeft f)
        (⟨({0} : Finset (Fin 5)), struckAntiLeft_isRegion_target f⟩ : Region (antiSelfEnergyCutLeft f)) (Finset.mem_singleton_self _)
    rw [relabel_vtx]
    exact (mem_regionUnion_relabel _).mpr h1
  have := (struckAntiLeft_coeffs f R'.unrelabel).2.1.2.2.1
  omega

/-- **[R.15a.3.p3.s60]** The target alone is a region of `antiSelfEnergyCutRight`. -/
theorem struckAntiRight_isRegion_target {nf : ℕ} (f : Fin nf) :
    (antiSelfEnergyCutRight f).IsRegion ({0} : Finset (Fin 5)) := by
  have hT : (antiSelfEnergyCutRight f).attachments ({0} : Finset (Fin 5)) true = {0} := by
    ext h; fin_cases h <;> simp [CutGraph.attachments]
  have hF : (antiSelfEnergyCutRight f).attachments ({0} : Finset (Fin 5)) false = {1} := by
    ext h; fin_cases h <;> simp [CutGraph.attachments]
  have hLT : (antiSelfEnergyCutRight f).targetLegs true = {0} := by
    ext h; fin_cases h <;> simp [CutGraph.targetLegs]
  have hLF : (antiSelfEnergyCutRight f).targetLegs false = {1} := by
    ext h; fin_cases h <;> simp [CutGraph.targetLegs]
  exact
  { target_mem := by intro v hv; fin_cases v <;> simp_all
    current_not_mem := by intro v f' hv; fin_cases v <;> simp_all
    A_connected := FGraph.inducedConnected_of_root _ _ 0 fun v hv => by
      fin_cases v <;> simp at hv
      rfl
    H_connected := FGraph.inducedConnected_of_root _ _ 1 fun v hv => by
      fin_cases v <;> simp at hv
      · rfl
      · exact .tail (.tail (.single ⟨by simp, by simp, 2, rfl, rfl⟩) ⟨by simp, by simp, 4, rfl, rfl⟩)
          ⟨by simp, by simp, 7, rfl, rfl⟩
      · exact .single ⟨by simp, by simp, 2, rfl, rfl⟩
      · exact .tail (.single ⟨by simp, by simp, 2, rfl, rfl⟩) ⟨by simp, by simp, 4, rfl, rfl⟩
    attach_nonempty := by intro s; cases s <;> simp [hT, hF]
    attach_parton := by
      intro s h hh; cases s <;> simp only [hT, hF, Finset.mem_singleton] at hh <;> subst hh <;>
        trivial
    attach_one_quark := by
      intro s h hh h' hh' _ _
      cases s <;> simp only [hT, hF, Finset.mem_singleton] at hh hh' <;> rw [hh, hh']
    attach_not_cut := by
      intro s h hh
      cases s <;> simp only [hT, hF, Finset.mem_singleton] at hh <;> subst hh <;>
        simp [CutGraph.IsCut, FieldKind.dual]
    target_one_quark := by
      intro s h hh h' hh' _ _
      cases s <;> simp only [hLT, hLF, Finset.mem_singleton] at hh hh' <;> rw [hh, hh']
    target_no_ghost := by
      intro s h hh
      cases s <;> simp only [hLT, hLF, Finset.mem_singleton] at hh <;> subst hh <;>
        simp [CutGraph.isGhostLike, FieldKind.dual]
    no_target_selfEnergy := of_decide_eq_true rfl
    H_photon := of_decide_eq_true rfl }

/-- **[R.15a.3.p3.s60]** Both passes of [GE.7] see the current vertices, the quark-line pass sees the loop vertices. -/
theorem struckAntiRight_seen {nf : ℕ} (f : Fin nf) (σV : Equiv.Perm (Fin (antiSelfEnergyCutRight f).g.nV))
    (σH : Equiv.Perm (Fin (antiSelfEnergyCutRight f).g.nH)) :
    (Seen (antiSelfEnergyCutRight f) σV σH 5 (1 : Fin 5) ∧ Seen (antiSelfEnergyCutRight f) σV σH 5 (2 : Fin 5)) ∧
      SeenK (antiSelfEnergyCutRight f) σV σH 5 (3 : Fin 5) ∧ SeenK (antiSelfEnergyCutRight f) σV σH 5 (4 : Fin 5) := by
  constructor
  · obtain ⟨w, hw, h0⟩ := exists_seen_photon (Γ := antiSelfEnergyCutRight f) (σV := σV) (σH := σH) (u := (1 : Fin 5)) rfl
    have hw' : w = (1 : Fin 5) ∨ w = (2 : Fin 5) := by
      fin_cases w <;> first | exact Or.inl rfl | exact Or.inr rfl | exact absurd hw (by simp [VertexKind.photonFlavor])
    rcases hw' with rfl | rfl
    · have h3 : Seen (antiSelfEnergyCutRight f) σV σH 1 (3 : Fin 5) := Seen.step (Γ := antiSelfEnergyCutRight f) (n := 0) (5 : Fin 12) rfl h0
      have h4 : Seen (antiSelfEnergyCutRight f) σV σH 2 (4 : Fin 5) := Seen.step (Γ := antiSelfEnergyCutRight f) (n := 1) (8 : Fin 12) rfl h3
      have h2 : Seen (antiSelfEnergyCutRight f) σV σH 3 (2 : Fin 5) := Seen.step (Γ := antiSelfEnergyCutRight f) (n := 2) (11 : Fin 12) rfl h4
      exact ⟨h0.succ.succ.succ.succ.succ, h2.succ.succ⟩
    · have h4 : Seen (antiSelfEnergyCutRight f) σV σH 1 (4 : Fin 5) := Seen.step (Γ := antiSelfEnergyCutRight f) (n := 0) (7 : Fin 12) rfl h0
      have h3 : Seen (antiSelfEnergyCutRight f) σV σH 2 (3 : Fin 5) := Seen.step (Γ := antiSelfEnergyCutRight f) (n := 1) (4 : Fin 12) rfl h4
      have h1 : Seen (antiSelfEnergyCutRight f) σV σH 3 (1 : Fin 5) := Seen.step (Γ := antiSelfEnergyCutRight f) (n := 2) (2 : Fin 12) rfl h3
      exact ⟨h1.succ.succ, h0.succ.succ.succ.succ.succ⟩
  · obtain ⟨w, hw, h0⟩ := exists_rootInit_photon (Γ := antiSelfEnergyCutRight f) (σV := σV) (σH := σH) (u := (1 : Fin 5)) rfl
    have h0 : SeenK (antiSelfEnergyCutRight f) σV σH 0 w := h0
    have hw' : w = (1 : Fin 5) ∨ w = (2 : Fin 5) := by
      fin_cases w <;> first | exact Or.inl rfl | exact Or.inr rfl | exact absurd hw (by simp [VertexKind.photonFlavor])
    rcases hw' with rfl | rfl
    · have h3 : SeenK (antiSelfEnergyCutRight f) σV σH 1 (3 : Fin 5) := SeenK.step (Γ := antiSelfEnergyCutRight f) (n := 0) (5 : Fin 12) rfl rfl h0
      have h4 : SeenK (antiSelfEnergyCutRight f) σV σH 2 (4 : Fin 5) := SeenK.step (Γ := antiSelfEnergyCutRight f) (n := 1) (8 : Fin 12) rfl rfl h3
      exact ⟨h3.succ.succ.succ.succ, h4.succ.succ.succ⟩
    · have h4 : SeenK (antiSelfEnergyCutRight f) σV σH 1 (4 : Fin 5) := SeenK.step (Γ := antiSelfEnergyCutRight f) (n := 0) (7 : Fin 12) rfl rfl h0
      have h3 : SeenK (antiSelfEnergyCutRight f) σV σH 2 (3 : Fin 5) := SeenK.step (Γ := antiSelfEnergyCutRight f) (n := 1) (4 : Fin 12) rfl rfl h4
      exact ⟨h3.succ.succ.succ, h4.succ.succ.succ.succ⟩

/-- **[R.15a.3.p3.s64]** The UV subtractions [GE.19a] of `antiSelfEnergyCutRight` on a `StruckBasis`. -/
theorem struckAntiRight_uvSubsOf {nf : ℕ} (f : Fin nf) {R : MomentumRouting (antiSelfEnergyCutRight f)} {o u : Fin (antiSelfEnergyCutRight f).g.loops}
    (B : StruckBasis R (11 : Fin 12) (9 : Fin 12) u o) : uvSubsOf R = [⟨u, .selfEnergy⟩] := by
  obtain ⟨⟨a1, -⟩, ⟨b1, b2, -, -⟩, h3, h10, ha, hg⟩ := struckAntiRight_coeffs f R
  have gg := B.gg
  have gt := B.gt
  have ag := B.ag
  have at' := B.at'
  rw [hg] at gg gt
  rw [ha] at ag at'
  have p2 : ∀ j, R.loopCoeff 5 j = -R.loopCoeff 2 j := fun j => congrFun (R.pair_loop 2) j
  have p4 : ∀ j, R.loopCoeff 8 j = -R.loopCoeff 4 j := fun j => congrFun (R.pair_loop 4) j
  have p6 : ∀ j, R.loopCoeff 9 j = -R.loopCoeff 6 j := fun j => congrFun (R.pair_loop 6) j
  have p7 : ∀ j, R.loopCoeff 11 j = -R.loopCoeff 7 j := fun j => congrFun (R.pair_loop 7) j
  have hc := ((antiSelfEnergyCutRight_struckGraph f).coeffs R).2.2.1 u
  have := a1 u; have := b1 u; have := b2 u; have := h3 u; have := h10 u; have := ha u; have := hg u
  have := p2 u; have := p4 u; have := p6 u; have := p7 u
  have z : ∀ x : Fin 12, x ≠ 4 → x ≠ 6 → x ≠ 8 → x ≠ 9 → R.loopCoeff x u = 0 := by
    intro x h4 h6 h8 h9
    have : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 5 ∨ x = 7 ∨ x = 10 ∨ x = 11 := by
      clear * - h4 h6 h8 h9
      revert x; decide
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  have nz : ∀ x : Fin 12, (x = 4 ∨ x = 6 ∨ x = 8 ∨ x = 9) → R.loopCoeff x u ≠ 0 := by
    rintro x (rfl | rfl | rfl | rfl) <;> omega
  have key : ∀ x : Fin 12, (R.loopCoeff x u != 0) = (![false, false, false, false, true, false, true, false, true, true,
      false, false] : Fin 12 → Bool) x := by
    intro x
    by_cases hx : x = 4 ∨ x = 6 ∨ x = 8 ∨ x = 9
    · rw [bne_iff_ne.mpr (nz x hx)]
      rcases hx with rfl | rfl | rfl | rfl <;> rfl
    · have hz := z x (fun h => hx (.inl h)) (fun h => hx (.inr (.inl h))) (fun h => hx (.inr (.inr (.inl h))))
        (fun h => hx (.inr (.inr (.inr h))))
      rw [hz]
      clear * - hx
      revert x; decide
  have h0 : R.loopCoeff (0 : Fin 12) o ≠ 0 := by have := b1 o; omega
  refine filterMap_two (fun j => (B.two j).symm) _ ?_ ?_
  · dsimp only
    rw [ite_eq_left]
    refine Bool.or_eq_true_iff.mpr (Or.inl (List.any_eq_true.mpr ⟨(0 : Fin 12), ?_, rfl⟩))
    exact List.mem_filter.mpr ⟨List.mem_finRange _, by simpa using h0⟩
  · have key' : ∀ x : Fin (antiSelfEnergyCutRight f).g.nH, (R.loopCoeff x u != 0) = (![false, false, false, false, true, false, true, false,
        true, true, false, false] : Fin 12 → Bool) x := key
    simp only [key']
    rfl

/-- **[R.15a.3.p3.s64] The routing facts of `antiSelfEnergyCutRight` in every labelling**, in the old labels. -/
theorem struckAntiRight_routing_facts {nf : ℕ} (f : Fin nf) {σV : Equiv.Perm (Fin (antiSelfEnergyCutRight f).g.nV)}
    {σH : Equiv.Perm (Fin (antiSelfEnergyCutRight f).g.nH)} {R' : MomentumRouting ((antiSelfEnergyCutRight f).relabel σV σH)}
    (hR : canonicalRoutingAvoiding ((antiSelfEnergyCutRight f).relabel σV σH) ((antiSelfEnergyCutRight f).relabel σV σH).regionUnion = some R') :
    ∃ o u, StruckBasis R'.unrelabel (11 : Fin 12) (9 : Fin 12) u o ∧ R'.unrelabel.qCoeff (2 : Fin 12) = 1 ∧
      uvSubsOf R'.unrelabel = [⟨u, .selfEnergy⟩] := by
  have hD : (antiSelfEnergyCutRight f).IsDIS := by
    have h := antiSelfEnergyCutRight_mem_disGraphs f
    simp only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at h
    exact h.1
  have hW := Canon.hasCutWilson_eq_false_of_isDIS hD.toIsDISBase
  obtain ⟨⟨s1, s2⟩, k3, k4⟩ := struckAntiRight_seen f σV σH
  obtain ⟨o, ho⟩ := exists_coord_at_target_unrelabel hD.wf hW hR (a := (0 : Fin 12)) (b := (1 : Fin 12)) (by simp) rfl rfl
    s1 s2
  obtain ⟨u, hu⟩ := exists_coord_unrelabel_of_seenK hD.wf hW hR (h := (9 : Fin 12)) rfl rfl k4 k3
  have hne : u ≠ o := by
    rintro rfl
    rcases hu with h | h <;> rcases ho with h' | h' | h' | h' <;> exact absurd (h.symm.trans h') (by simp)
  have two : ∀ j, j = u ∨ j = o := by
    have : ∀ n : ℕ, n = 2 → ∀ o u : Fin n, u ≠ o → ∀ j, j = u ∨ j = o := by
      rintro n rfl; decide
    exact this _ (by simp [FGraph.loops]) o u hne
  have B := (antiSelfEnergyCutRight_struckGraph f).basis_of_coord R'.unrelabel two hne hu (by
    rcases ho with h | h | h | h <;>
      first | exact .inl h | exact .inr (.inl h) | exact .inr (.inr (.inl h)) | exact .inr (.inr (.inr h)))
  refine ⟨o, u, B, ?_, struckAntiRight_uvSubsOf f B⟩
  have q0 : R'.unrelabel.qCoeff (0 : Fin 12) = 0 := by
    refine canonicalRoutingAvoiding_qAvoids _ _ R' hR (σH (0 : Fin 12)) ?_
    have h1 : (antiSelfEnergyCutRight f).g.vtx (0 : Fin 12) ∈ (antiSelfEnergyCutRight f).regionUnion :=
      CutGraph.A_subset_regionUnion (Γ := antiSelfEnergyCutRight f)
        (⟨({0} : Finset (Fin 5)), struckAntiRight_isRegion_target f⟩ : Region (antiSelfEnergyCutRight f)) (Finset.mem_singleton_self _)
    rw [relabel_vtx]
    exact (mem_regionUnion_relabel _).mpr h1
  have := (struckAntiRight_coeffs f R'.unrelabel).2.1.2.2.1
  omega

end DISFact
