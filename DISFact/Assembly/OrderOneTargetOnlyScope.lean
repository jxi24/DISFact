import DISFact.Assembly.OrderOneTargetOnly

/-! # Target-only insertions: representatives and regions (B90)

Checks on one representative each of the DIS and PDF target-only insertions [P4.h8.s1.z1]. The
`qqg` vertex lies in the collinear set of every region, so its gluon is not a K-gluon and the
lightlikeness argument of B76 does not apply. See `NOTES/blockers/B90.md`. -/

namespace DISFact

open _root_.DISFact.GE

variable {nf : ℕ}

/-- **[P4.h8.d3]** A DIS graph with a target-only insertion (B90): the target's quark and gluon
join at the `qqg` vertex `3` before the left current. -/
abbrev targetOnlyDISGraph (f : Fin nf) : CutGraph nf where
  g :=
    { nV := 4
      nH := 10
      vtx := ![0, 0, 0, 1, 1, 2, 2, 3, 3, 3]
      kind := ![.target, .current f, .current f, .qqg f]
      pair := ![7, 6, 9, 8, 5, 4, 1, 0, 3, 2]
      pair_invol := by decide
      field := ![.quark f, .antiquark f, .gluon, .antiquark f, .quark f, .antiquark f,
        .quark f, .antiquark f, .quark f, .gluon] }
  side := ![true, true, false, true]

/-- **[P4.h8.d4]** The quark PDF graph with the same target-only insertion (B90). -/
abbrev targetOnlyPDFGraph (f : Fin nf) : CutGraph nf where
  g :=
    { nV := 4
      nH := 10
      vtx := ![0, 0, 0, 1, 1, 2, 2, 3, 3, 3]
      kind := ![.target, .pdfOp (.quark f), .pdfOp (.quark f), .qqg f]
      pair := ![7, 5, 9, 8, 6, 1, 4, 0, 3, 2]
      pair_invol := by decide
      field := ![.quark f, .antiquark f, .gluon, .antiquark f, .eikonal, .quark f,
        .eikonal, .antiquark f, .quark f, .gluon] }
  side := ![true, true, false, true]

/-- **[P4.h8.s1.z15]** The graph [P4.h8.d3] is an order-one DIS graph. -/
theorem targetOnlyDISGraph_mem (f : Fin nf) : targetOnlyDISGraph f ∈ disGraphs nf 1 := by
  simp only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  refine ⟨?_, by simp [FGraph.gPower, Fin.sum_univ_four, VertexKind.gPower]⟩
  exact
    { wf :=
        { no_external := by intro h; fin_cases h <;> simp
          dual := by intro h; fin_cases h <;> rfl
          no_target_selfloop := by intro h; fin_cases h <;> simp
          signature := by
            intro v sig hsig
            fin_cases v <;> cases hsig
            all_goals first
              | exact .inl rfl
              | exact .inl (show ({.antiquark f, .quark f, .gluon} : Multiset (FieldKind nf)) = _
                  from Multiset.cons_swap _ _ _)
              | exact .inl (show ({.antiquark f, .quark f} : Multiset (FieldKind nf)) = _
                  from Multiset.cons_swap _ _ _)
          ct_pos := by intro v j; fin_cases v <;> simp [VertexKind.ctOrder]
          connected := FGraph.connected_of_root _ 0 fun v => by
            fin_cases v
            · rfl
            · exact .tail (.single ⟨0, rfl, rfl⟩) ⟨8, rfl, rfl⟩
            · exact .single ⟨1, rfl, rfl⟩
            · exact .single ⟨0, rfl, rfl⟩ }
      one_target := Finset.card_eq_one.mpr ⟨0, by
        ext v; fin_cases v <;> simp [CutGraph.verticesOfKind]⟩
      currents := ⟨f, f, 1, 2, fun e => Nat.ne_of_beq_eq_false rfl (congrArg Fin.val e), rfl, rfl,
        rfl, rfl, by intro u f'' hu; fin_cases u <;> simp_all⟩
      no_eikonal := by intro v; fin_cases v <;> simp
      no_pdfOp := by intro v a; fin_cases v <;> simp
      cut_ok := by intro h _; fin_cases h <;> trivial
      target_side := by intro v hv; fin_cases v <;> simp_all
      target_cut := by
        intro v hv s; fin_cases v <;> simp at hv
        cases s; exacts [⟨1, rfl, rfl⟩, ⟨0, rfl, rfl⟩]
      photon_reach := by
        intro v hv; fin_cases v
        · simp at hv
        · exact ⟨1, f, rfl, .refl⟩
        · exact ⟨2, f, rfl, .refl⟩
        · exact ⟨1, f, rfl, .single ⟨by simp, by simp, 8, rfl, rfl⟩⟩ }

/-- **[P4.h8.s1.z16]** The graph [P4.h8.d3] is a target-only insertion [P4.h8.s1.z1]. -/
theorem targetOnlyDISGraph_isTargetOnly (f : Fin nf) :
    IsTargetOnlyInsertion (targetOnlyDISGraph f) :=
  ⟨9, 7, rfl, ⟨f, rfl⟩, rfl, trivial, rfl, rfl⟩

/-- **[P4.h8.s1.z17]** Every region of [P4.h8.d3] has the collinear set `{target, qqg vertex}`:
`{target}` alone is excluded by the target self-energy clause [RG.5a] (B65 (c)). So the insertion
is collinear and its gluon does not attach to the hard part. -/
theorem targetOnlyDISGraph_region (f : Fin nf) (A : Finset (Fin 4))
    (hA : (targetOnlyDISGraph f).IsRegion A) : A = {0, 3} := by
  have h0 : (0 : Fin 4) ∈ A := hA.target_mem 0 rfl
  have h1 : (1 : Fin 4) ∉ A := hA.current_not_mem 1 f rfl
  have h2 : (2 : Fin 4) ∉ A := hA.current_not_mem 2 f rfl
  have hx : ∀ e : Fin 10, (![0, 0, 0, 1, 1, 2, 2, 3, 3, 3] : Fin 10 → Fin 4) e = 3 →
      e = 7 ∨ e = 8 ∨ e = 9 := by decide
  have h3 : (3 : Fin 4) ∈ A := by
    by_contra h3
    have hcut : ¬ (targetOnlyDISGraph f).IsCut (8 : Fin 10) := fun h => h.2.2 rfl
    rcases hA.no_target_selfEnergy (8 : Fin 10) h3 h1 hcut {3}
        (by intro v hv; rw [Finset.mem_singleton] at hv; subst hv; exact Finset.mem_compl.2 h3)
        (Finset.mem_singleton.2 rfl) (fun h => absurd (Finset.mem_singleton.1 h) (show ¬ (1 : Fin 4) = 3 by decide)) (by
          intro e he _ hv hp
          rcases hx e (Finset.mem_singleton.1 hv) with rfl | rfl | rfl
          · exact absurd h0 hp
          · exact absurd rfl he
          · exact absurd h0 hp) with ⟨v, hv, hp⟩ | ⟨e, he, hp, hc⟩
    · rw [Finset.mem_singleton] at hv
      subst hv
      exact absurd hp (by simp [VertexKind.photonFlavor])
    · rcases hx e (Finset.mem_singleton.1 he) with rfl | rfl | rfl
      · exact hc.2.1 rfl
      · exact h1 hp
      · exact hc.2.1 rfl
  ext v
  fin_cases v
  · exact ⟨fun _ => by decide, fun _ => h0⟩
  · exact ⟨fun h => absurd h h1, fun h => absurd h (by decide)⟩
  · exact ⟨fun h => absurd h h2, fun h => absurd h (by decide)⟩
  · exact ⟨fun _ => by decide, fun _ => h3⟩

/-- **[P4.h8.s2.z34]** The graph [P4.h8.d4] is an order-one quark PDF graph. -/
theorem targetOnlyPDFGraph_mem (f : Fin nf) :
    targetOnlyPDFGraph f ∈ pdfGraphs nf (.quark f) 1 := by
  simp only [pdfGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  refine ⟨?_, by simp [FGraph.gPower, Fin.sum_univ_four, VertexKind.gPower]⟩
  have hcut : (targetOnlyPDFGraph f).IsCutEikonal (4 : Fin 10) := by
    simp [CutGraph.IsCutEikonal, CutGraph.IsCut]
  exact
    { wf :=
        { no_external := by intro h; fin_cases h <;> simp
          dual := by intro h; fin_cases h <;> rfl
          no_target_selfloop := by intro h; fin_cases h <;> simp
          signature := by
            intro v sig hsig
            fin_cases v
            · cases hsig
            · exact .inr ⟨_, rfl, rfl⟩
            · cases hsig; exact .inl rfl
            · cases hsig
              first
                | exact .inl rfl
                | exact .inl (show ({.antiquark f, .quark f, .gluon} : Multiset (FieldKind nf)) = _
                    from Multiset.cons_swap _ _ _)
          ct_pos := by intro v j; fin_cases v <;> simp [VertexKind.ctOrder]
          connected := FGraph.connected_of_root _ 0 fun v => by
            fin_cases v
            · rfl
            · exact .tail (.single ⟨0, rfl, rfl⟩) ⟨8, rfl, rfl⟩
            · exact .single ⟨1, rfl, rfl⟩
            · exact .single ⟨0, rfl, rfl⟩ }
      one_target := Finset.card_eq_one.mpr ⟨0, by
        ext v; fin_cases v <;> simp [CutGraph.verticesOfKind]⟩
      ops := ⟨1, 2, fun e => Nat.ne_of_beq_eq_false rfl (congrArg Fin.val e), rfl, rfl, rfl, rfl, by
        intro u b hu; fin_cases u <;> simp_all⟩
      no_current := by intro v; fin_cases v <;> rfl
      op_orient := by
        intro h hk he; fin_cases h <;> simp_all [Parton.toField, FieldKind.dual]
      cut_ok := by intro h _; fin_cases h <;> trivial
      target_side := by intro v hv; fin_cases v <;> simp_all
      wilson_reach := by
        intro v t ht
        have h : t = 0 := by fin_cases t <;> simp_all
        subst t
        have h30 : Relation.ReflTransGen (fun a b => ∃ h, (targetOnlyPDFGraph f).g.vtx h = a ∧
            (targetOnlyPDFGraph f).g.vtx ((targetOnlyPDFGraph f).g.pair h) = b ∧
            ¬(targetOnlyPDFGraph f).IsCutEikonal h) (3 : Fin 4) (0 : Fin 4) :=
          .single ⟨7, rfl, rfl, fun h => by simp [CutGraph.IsCutEikonal] at h⟩
        fin_cases v
        · rfl
        · exact .head ⟨3, rfl, rfl, fun h => by simp [CutGraph.IsCutEikonal] at h⟩ h30
        · exact .single ⟨5, rfl, rfl, fun h => by simp [CutGraph.IsCutEikonal] at h⟩
        · exact h30
      wilson_paths := by
        intro h hh
        fin_cases h <;> simp at hh
        · exact ⟨4, 4, 4, rfl, rfl, .refl, .inl rfl, .refl, hcut⟩
        · exact ⟨4, 4, 4, rfl, rfl, .refl, .inr rfl, .refl, hcut⟩ }

/-- **[P4.h8.s2.z35]** The graph [P4.h8.d4] is a target-only insertion [P4.h8.s1.z1]. -/
theorem targetOnlyPDFGraph_isTargetOnly (f : Fin nf) :
    IsTargetOnlyInsertion (targetOnlyPDFGraph f) :=
  ⟨9, 7, rfl, ⟨f, rfl⟩, rfl, trivial, rfl, rfl⟩

set_option maxHeartbeats 1000000 in
/-- **[P4.h8.s2.z36]** The PDF chain [GE.E32] covers [P4.h8.d4]: the target's quark runs through
the `qqg` vertex into the left operator, and the right operator returns it to the target. So the
value of this target-only insertion is not `0` by scope (B90). -/
theorem targetOnlyPDFGraph_pdfChain (f : Fin nf) (k : Kin nf) (ξ : ℝ)
    (hk : k.pdf = some (.quark f, ξ)) (R : MomentumRouting (targetOnlyPDFGraph f)) :
    pdfChain (Term.base k R) = some ([(0 : Fin 10), (8 : Fin 10)], [(5 : Fin 10)], 1) := by
  simp [pdfChain, Term.base, hk, hList, walkQuark, nextQuark, findField, isPdfOp,
    List.finRange, List.find?, pdfThreeLegTarget, FGraph.gPower, Fin.sum_univ_four,
    VertexKind.gPower]
  rfl

end DISFact
