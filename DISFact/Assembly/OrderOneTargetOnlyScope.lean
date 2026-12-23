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

/-- **[P4.h8.s1.z16]** The graph [P4.h8.d3] is a target-only insertion [P4.h8.s1.z1]. -/
theorem targetOnlyDISGraph_isTargetOnly (f : Fin nf) :
    IsTargetOnlyInsertion (targetOnlyDISGraph f) :=
  ⟨9, 7, rfl, ⟨f, rfl⟩, rfl, trivial, rfl, rfl⟩

/-- **[P4.h8.s1.z15]** The graph [P4.h8.d3] of B90 is not a DIS graph: its `qqg` vertex is a
correction on a single target leg [G.20c]. Old → new (Q-TLEG, project lead 2026-12-22): member of
`disGraphs nf 1` → not a member. -/
theorem targetOnlyDISGraph_not_mem (f : Fin nf) : targetOnlyDISGraph f ∉ disGraphs nf 1 := by
  simp only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  exact fun h => not_isTargetOnlyInsertion h.1.wf h.1.no_target_leg
    (targetOnlyDISGraph_isTargetOnly f)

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

/-- **[P4.h8.s2.z35]** The graph [P4.h8.d4] is a target-only insertion [P4.h8.s1.z1]. -/
theorem targetOnlyPDFGraph_isTargetOnly (f : Fin nf) :
    IsTargetOnlyInsertion (targetOnlyPDFGraph f) :=
  ⟨9, 7, rfl, ⟨f, rfl⟩, rfl, trivial, rfl, rfl⟩

/-- **[P4.h8.s2.z34]** The graph [P4.h8.d4] is not a PDF graph. Old → new (Q-TLEG, project lead 2026-12-22):
member of `pdfGraphs nf (.quark f) 1` → not a member ([G.20c]). -/
theorem targetOnlyPDFGraph_not_mem (f : Fin nf) :
    targetOnlyPDFGraph f ∉ pdfGraphs nf (.quark f) 1 := by
  simp only [pdfGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  exact fun h => not_isTargetOnlyInsertion h.1.wf h.1.no_target_leg
    (targetOnlyPDFGraph_isTargetOnly f)

/-- **[P4.h8.s2.z36]** The target's gluon in [P4.h8.d4] ends on the quark chain, so the target does
not have the shape [GE.E32] `pdfGluonLegTarget`.

Old → new (B94 item 1 (A), project lead 2026-12-22): `pdfChain` is `some` → `none`. The graph is not a PDF
graph ([P4.h8.s2.z34]), so no PDF value changes. -/
theorem targetOnlyPDFGraph_pdfChain (f : Fin nf) (k : Kin nf) (ξ : ℝ)
    (hk : k.pdf = some (.quark f, ξ)) (R : MomentumRouting (targetOnlyPDFGraph f)) :
    pdfChain (Term.base k R) = none := by
  have hs : pdfGluonLegTarget (Γ := targetOnlyPDFGraph f) (0 : Fin 4) = false := by
    simp [pdfGluonLegTarget, hList, List.finRange]
  have hl : (hList (targetOnlyPDFGraph f) (0 : Fin 4)).length ≠ 2 := by
    simp [hList, List.finRange]
  have hT : (List.finRange (targetOnlyPDFGraph f).g.nV).find?
      (fun v => (targetOnlyPDFGraph f).g.kind v == .target) = some (0 : Fin 4) := by
    simp [List.finRange]
  simp only [pdfChain, Term.base, hk, hT]
  split <;> [split <;> [split <;> simp [hs, hl]; rfl]; rfl]

end DISFact
