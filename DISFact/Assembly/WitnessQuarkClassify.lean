import DISFact.Assembly.WitnessDimRegGroup

/-!
# Order-two witness graphs with a target quark [P5.V.d2]

Classification steps for the order-two forward graphs of the spacelike quark witness of
flavour `f` (B77 (C)), and the combination of the order-two cases.

* [P5.V.d2] `spacelikeWitness_target_legs`: a supported term forces the target to have exactly
  two legs, a quark `f` going left and an antiquark `f` going right;
* [P5.V.d2] `exists_qqg_of_orderTwo_quarkTarget`: an order-two DIS graph without counterterm
  vertices whose target legs are quark-like has a quark-gluon vertex (a purely gluonic subgraph
  cannot reach a photon vertex);
* [P5.V.d2] `dimRegContinuity_spacelikeWitness_order_two_of_quark`,
  `dimRegContinuity_spacelikeWitness_le_two_of_quark`: the witness clause for `k ≤ 2` from the
  matching-flavour quark case (gluon and other-flavour targets and `k ≤ 1` are proved).
-/

namespace DISFact

open Filter MeasureTheory Set Topology

section Classify

variable {nf : ℕ}

/-- **[P5.V.d2]** A term supported for the witness of flavour `f` fixes the target: it has
exactly two half-edges, a quark `f` whose partner is on the left of the cut and an antiquark `f`
whose partner is on the right. -/
theorem spacelikeWitness_target_legs {Γ : CutGraph nf} (f : Fin nf) {e : GE.GraphExpr Γ}
    {t : GE.Term Γ} (ht : t ∈ spacelikeWitnessSupportedTerms f e) :
    ∃ v hq ha, Γ.g.kind v = .target ∧ hq ≠ ha ∧
      (∀ h, Γ.g.vtx h = v ↔ h = hq ∨ h = ha) ∧
      Γ.g.field hq = .quark f ∧ Γ.side (Γ.g.vtx (Γ.g.pair hq)) = true ∧
      Γ.g.field ha = .antiquark f ∧ Γ.side (Γ.g.vtx (Γ.g.pair ha)) = false := by
  classical
  obtain ⟨-, -, v, hv, hlegs⟩ := Finset.mem_filter.mp ht
  obtain ⟨hq, L, hL, h1, h2⟩ := List.map_eq_cons_iff.mp hlegs
  obtain ⟨ha, L', rfl, h3, h4⟩ := List.map_eq_cons_iff.mp h2
  obtain rfl : L' = [] := List.map_eq_nil_iff.mp h4
  simp only [Prod.mk.injEq] at h1 h3
  refine ⟨v, hq, ha, hv, ?_, fun h => ?_, h1.1, h1.2, h3.1, h3.2⟩
  · rintro rfl
    rw [h1.1] at h3
    cases h3.1
  · have hm := (GE.mem_targetFactorEdges t v h).symm
    rw [hL] at hm
    simpa [GE.hList] using hm

/-- **[P5.V.d2]** A set of vertices closed under propagators, containing no target and no
photon vertex, is empty in a DIS graph (`photon_reach`). -/
theorem eq_empty_of_closed_of_isDIS {Γ : CutGraph nf} (hD : Γ.IsDIS) (S : Set (Fin Γ.g.nV))
    (hS : ∀ h, Γ.g.vtx h ∈ S → Γ.g.vtx (Γ.g.pair h) ∈ S)
    (hph : ∀ v ∈ S, Γ.g.kind v ≠ .target ∧ (Γ.g.kind v).photonFlavor = none) : S = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.mpr fun v hv => ?_
  obtain ⟨w, f, hw, hp⟩ := hD.photon_reach v (hph v hv).1
  have hwS : w ∉ S := fun h => by rw [(hph w h).2] at hw; cases hw
  obtain ⟨a, b, ⟨-, -, h, hha, hhb⟩, ha, hb⟩ := CutGraph.exists_boundary_step hp (· ∈ S) hv hwS
  exact hb (hhb ▸ hS h (hha ▸ ha))

/-- **[P5.V.d2]** A half-edge's species occurs in the signature of its vertex. -/
theorem field_mem_signature_of_isDIS {Γ : CutGraph nf} (hD : Γ.IsDIS) (h : Fin Γ.g.nH)
    {sig : Multiset (FieldKind nf)} (hs : (Γ.g.kind (Γ.g.vtx h)).signature = some sig) :
    Γ.g.field h ∈ sig := by
  rcases hD.wf.signature _ sig hs with he | ⟨a, ha, -⟩
  · rw [← he]
    exact Multiset.mem_map_of_mem _ (by simp [FGraph.halfEdgesAt])
  · exact absurd ha (hD.no_pdfOp _ a)

/-- **[P5.V.d2]** The half-edges of a purely gluonic vertex carry gluons or ghosts. -/
private theorem gluonic_field {k : VertexKind nf} (hk : k = .ggg ∨ k = .gggg ∨ k = .ghost)
    {sig : Multiset (FieldKind nf)} (hs : k.signature = some sig) {φ : FieldKind nf}
    (hφ : φ ∈ sig) : φ = .gluon ∨ φ = .ghost ∨ φ = .antighost := by
  rcases hk with rfl | rfl | rfl <;> simp only [VertexKind.signature, Option.some.injEq] at hs <;>
    subst hs <;> simp at hφ <;> tauto

/-- **[P5.V.d2]** An order-two DIS graph without counterterm vertices whose target legs are
quark-like has a quark-gluon vertex: otherwise the vertices carrying a power of `g_s` would be
purely gluonic, closed under propagators, and could not reach a photon vertex. -/
theorem exists_qqg_of_orderTwo_quarkTarget {Γ : CutGraph nf} (hD : Γ.IsDIS)
    (hpow : Γ.g.gPower = 2) (hct : ∀ v, (Γ.g.kind v).ctOrder = none)
    (htq : ∀ h, Γ.g.kind (Γ.g.vtx h) = .target →
      ∃ f', Γ.g.field h = .quark f' ∨ Γ.g.field h = .antiquark f') :
    ∃ v f', Γ.g.kind v = .qqg f' := by
  classical
  by_contra hno
  push Not at hno
  have hgl : ∀ u, (Γ.g.kind u).gPower ≠ 0 →
      Γ.g.kind u = .ggg ∨ Γ.g.kind u = .gggg ∨ Γ.g.kind u = .ghost := by
    intro u hu
    have h1 := hno u
    have h2 := hct u
    have h3 := hD.no_eikonal u
    cases hk : Γ.g.kind u <;> simp_all [VertexKind.gPower, VertexKind.ctOrder]
  have hS := eq_empty_of_closed_of_isDIS hD {u | (Γ.g.kind u).gPower ≠ 0} ?_ ?_
  · have hne : ∃ v, (Γ.g.kind v).gPower ≠ 0 := by
      by_contra! hz
      simp [FGraph.gPower, hz] at hpow
    obtain ⟨v, hv⟩ := hne
    have : v ∈ ({u | (Γ.g.kind u).gPower ≠ 0} : Set _) := hv
    rw [hS] at this
    exact this
  · intro h hu
    have hk := hgl _ hu
    obtain ⟨sig, hsig⟩ : ∃ sig, (Γ.g.kind (Γ.g.vtx h)).signature = some sig := by
      rcases hk with hk | hk | hk <;> simp [hk, VertexKind.signature]
    have hφ := gluonic_field hk hsig (field_mem_signature_of_isDIS hD h hsig)
    have hφ' : Γ.g.field (Γ.g.pair h) = .gluon ∨ Γ.g.field (Γ.g.pair h) = .ghost ∨
        Γ.g.field (Γ.g.pair h) = .antighost := by
      rw [hD.wf.dual]
      rcases hφ with e | e | e <;> simp [e, FieldKind.dual]
    change (Γ.g.kind (Γ.g.vtx (Γ.g.pair h))).gPower ≠ 0
    intro hy
    have hmem := fun sig (hs : (Γ.g.kind (Γ.g.vtx (Γ.g.pair h))).signature = some sig) =>
      field_mem_signature_of_isDIS hD (Γ.g.pair h) hs
    have h1 := hno (Γ.g.vtx (Γ.g.pair h))
    have h2 := hct (Γ.g.vtx (Γ.g.pair h))
    have h3 := hD.no_eikonal (Γ.g.vtx (Γ.g.pair h))
    have h4 := hD.no_pdfOp (Γ.g.vtx (Γ.g.pair h))
    by_cases hT : Γ.g.kind (Γ.g.vtx (Γ.g.pair h)) = .target
    · obtain ⟨f', e1 | e1⟩ := htq _ hT <;> rcases hφ' with e | e | e <;> rw [e] at e1 <;>
        cases e1
    cases hk' : Γ.g.kind (Γ.g.vtx (Γ.g.pair h)) <;>
      simp_all [VertexKind.gPower, VertexKind.ctOrder, VertexKind.signature]
    rcases hφ' with e | e | e <;> simp_all
  · intro v hv
    rcases hgl v hv with hk | hk | hk <;> simp [hk]

/-- **[P5.V.d2]** The vertices carrying `g_s` in an order-two DIS graph without counterterm
vertices and with quark-like target legs: a quark-gluon vertex `v` and one more vertex `u`, a
quark-gluon, three-gluon or ghost vertex; every other vertex is a target or photon vertex
(power zero). -/
theorem orderTwo_powerVertices_of_quarkTarget {Γ : CutGraph nf} (hD : Γ.IsDIS)
    (hpow : Γ.g.gPower = 2) (hct : ∀ v, (Γ.g.kind v).ctOrder = none)
    (htq : ∀ h, Γ.g.kind (Γ.g.vtx h) = .target →
      ∃ f', Γ.g.field h = .quark f' ∨ Γ.g.field h = .antiquark f') :
    ∃ v u f', v ≠ u ∧ Γ.g.kind v = .qqg f' ∧
      ((∃ f'', Γ.g.kind u = .qqg f'') ∨ Γ.g.kind u = .ggg ∨ Γ.g.kind u = .ghost) ∧
      ∀ w, w ≠ v → w ≠ u → (Γ.g.kind w).gPower = 0 := by
  classical
  obtain ⟨v, f', hv⟩ := exists_qqg_of_orderTwo_quarkTarget hD hpow hct htq
  have hsub : ∀ s : Finset (Fin Γ.g.nV), ∑ w ∈ s, (Γ.g.kind w).gPower ≤ 2 := fun s => by
    rw [← hpow]
    exact Finset.sum_le_sum_of_subset (Finset.subset_univ s)
  have hv1 : (Γ.g.kind v).gPower = 1 := by simp [hv, VertexKind.gPower]
  obtain ⟨u, hu, hu0⟩ : ∃ u, u ≠ v ∧ (Γ.g.kind u).gPower ≠ 0 := by
    by_contra! hz
    have : Γ.g.gPower = (Γ.g.kind v).gPower := by
      unfold FGraph.gPower
      exact Finset.sum_eq_single v (fun w _ hw => hz w hw) (by simp)
    omega
  have hu1 : (Γ.g.kind u).gPower ≤ 1 := by
    have := hsub {v, u}
    rw [Finset.sum_pair hu.symm] at this
    omega
  refine ⟨v, u, f', hu.symm, hv, ?_, fun w hwv hwu => ?_⟩
  · have h2 := hct u
    have h3 := hD.no_eikonal u
    cases hk : Γ.g.kind u <;> simp_all [VertexKind.gPower, VertexKind.ctOrder]
  · have := hsub {v, u, w}
    rw [Finset.sum_insert (by simp [hu.symm, hwv.symm]), Finset.sum_pair hwu.symm] at this
    omega

end Classify

variable {th : QCDTheory}

/-- **[P5.V.d2]** The order-two witness clause follows from the matching-flavour quark case:
a target gluon leg is [R.15c.3] (`dimRegContinuity_spacelikeWitness_gluon`) and a graph
without a target quark of flavour `f` gives zero (`..._of_no_target_quark`). -/
theorem dimRegContinuity_spacelikeWitness_order_two_of_quark
    (ren : MSbarScheme th radialDimReg) (f : Fin th.nf) (i : StructFn) (x : Ioo (0 : ℝ) 1)
    (μr : ℝ) {G : FGraph th.nf}
    (hq : (∃ h, G.kind (G.vtx h) = .target ∧ G.field h = .quark f) →
      (¬ ∃ h, G.kind (G.vtx h) = .target ∧ G.field h = .gluon) →
      DimRegContinuityAt ren (spacelikeQuarkTarget th.nf f) 2 i x μr G) :
    DimRegContinuityAt ren (spacelikeQuarkTarget th.nf f) 2 i x μr G := by
  by_cases hg : ∃ h, G.kind (G.vtx h) = .target ∧ G.field h = .gluon
  · exact dimRegContinuity_spacelikeWitness_gluon ren f i x μr hg
  by_cases hf : ∃ h, G.kind (G.vtx h) = .target ∧ G.field h = .quark f
  · exact hq hf hg
  · exact dimRegContinuity_spacelikeWitness_of_no_target_quark ren f 2 i x μr G hf

/-- **[P5.V.d2]** The witness clause for every `k ≤ 2` from the order-two matching-flavour
quark case ([P5.V.d1] gives `k ≤ 1`). -/
theorem dimRegContinuity_spacelikeWitness_le_two_of_quark
    (ren : MSbarScheme th radialDimReg) (f : Fin th.nf) {k : ℕ} (hk : k ≤ 2) (i : StructFn)
    (x : Ioo (0 : ℝ) 1) {μr : ℝ} (hμr : 0 < μr) {G : FGraph th.nf}
    (hG : G ∈ forwardGraphs th.nf k)
    (hq : G ∈ forwardGraphs th.nf 2 →
      (∃ h, G.kind (G.vtx h) = .target ∧ G.field h = .quark f) →
      (¬ ∃ h, G.kind (G.vtx h) = .target ∧ G.field h = .gluon) →
      DimRegContinuityAt ren (spacelikeQuarkTarget th.nf f) 2 i x μr G) :
    DimRegContinuityAt ren (spacelikeQuarkTarget th.nf f) k i x μr G := by
  rcases Nat.lt_or_ge k 2 with hk1 | hk2
  · exact dimRegContinuity_spacelikeWitness_lowOrder_of_forwardGraph ren f (by omega) i x hμr hG
  · obtain rfl : k = 2 := by omega
    exact dimRegContinuity_spacelikeWitness_order_two_of_quark ren f i x μr (hq hG)

end DISFact
