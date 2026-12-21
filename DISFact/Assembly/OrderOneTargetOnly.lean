import DISFact.Assembly.OrderOneClassify

/-! # Order-one DIS graphs outside the cut-adjacent classes

An order-one DIS graph with a region that is no relabelling of a cut-adjacent representative
[P4.h8.d1] is a target-only insertion: its `qqg` vertex sends its gluon and one quark leg to the
target [P4.h8.s1.z1]. Here: the vertex kinds of an order-one DIS graph, and the exclusion of
`ggg` and ghost vertices by `photon_reach`. -/

namespace DISFact

open _root_.DISFact.GE CtGraphs

variable {nf : ℕ}

/-- **[P4.h8.s1.z1] Target-only insertion.** A `qqg` vertex whose gluon leg and one
quark-like leg both end at the target. -/
def IsTargetOnlyInsertion (Γ : CutGraph nf) : Prop :=
  ∃ hg hq : Fin Γ.g.nH, Γ.g.vtx hq = Γ.g.vtx hg ∧ (∃ f, Γ.g.kind (Γ.g.vtx hg) = .qqg f) ∧
    Γ.g.field hg = .gluon ∧ CutGraph.isQuarkLike (Γ.g.field hq) ∧
    Γ.g.kind (Γ.g.vtx (Γ.g.pair hg)) = .target ∧ Γ.g.kind (Γ.g.vtx (Γ.g.pair hq)) = .target

/-- **[P4.h8.s1.z3]** A vertex of an order-one DIS graph is the target, a current, or a
`qqg`, `ggg` or ghost vertex. -/
theorem orderOne_vertex_kind {Γ : CutGraph nf} (hD : Γ.IsDIS) (h1 : Γ.g.gPower = 1)
    (v : Fin Γ.g.nV) :
    Γ.g.kind v = .target ∨ (∃ f, Γ.g.kind v = .current f) ∨ (∃ f, Γ.g.kind v = .qqg f) ∨
      Γ.g.kind v = .ggg ∨ Γ.g.kind v = .ghost := by
  have hp := Γ.g.gPower_kind_le v
  rw [h1] at hp
  have hct := hD.wf.ct_pos v
  have hpdf := hD.no_pdfOp v
  have he := hD.no_eikonal v
  cases hk : Γ.g.kind v <;> simp_all [VertexKind.gPower, VertexKind.ctOrder] <;> omega

/-- **[P4.h8.s1.z4]** Two distinct vertices of positive `g_s` power give total power at
least two. -/
theorem two_le_gPower_of_ne {Γ : CutGraph nf} {v w : Fin Γ.g.nV} (hvw : v ≠ w)
    (hv : 1 ≤ (Γ.g.kind v).gPower) (hw : 1 ≤ (Γ.g.kind w).gPower) : 2 ≤ Γ.g.gPower := by
  calc 2 ≤ (Γ.g.kind v).gPower + (Γ.g.kind w).gPower := by omega
    _ = ∑ u ∈ ({v, w} : Finset _), (Γ.g.kind u).gPower := (Finset.sum_pair (f := fun u => (Γ.g.kind u).gPower) hvw).symm
    _ ≤ ∑ u, (Γ.g.kind u).gPower := Finset.sum_le_sum_of_subset (Finset.subset_univ _)

/-- **[P4.h8.s1.z5]** Away from operator vertices, the species of a half-edge lies in the
signature of its vertex. -/
theorem field_mem_signature {Γ : CutGraph nf} (hwf : Γ.g.WellFormed) {v : Fin Γ.g.nV}
    (hno : ∀ a, Γ.g.kind v ≠ .pdfOp a) {S : Multiset (FieldKind nf)}
    (hS : (Γ.g.kind v).signature = some S) {h : Fin Γ.g.nH} (hh : Γ.g.vtx h = v) :
    Γ.g.field h ∈ S := by
  rcases hwf.signature v S hS with hmap | ⟨a, ha, _⟩
  · rw [← hmap]
    exact Multiset.mem_map_of_mem _ (by simp [FGraph.halfEdgesAt, hh])
  · exact absurd ha (hno a)

/-- **[P4.h8.s1.z6]** An order-one DIS graph has no `ggg` and no ghost vertex: such a vertex
only reaches itself away from the target, so it fails `photon_reach`. -/
theorem orderOne_not_ggg_ghost {Γ : CutGraph nf} (hD : Γ.IsDIS) (h1 : Γ.g.gPower = 1)
    (x : Fin Γ.g.nV) : Γ.g.kind x ≠ .ggg ∧ Γ.g.kind x ≠ .ghost := by
  suffices H : Γ.g.kind x = .ggg ∨ Γ.g.kind x = .ghost → False from
    ⟨fun h => H (.inl h), fun h => H (.inr h)⟩
  intro hx
  have hxp : 1 ≤ (Γ.g.kind x).gPower := by rcases hx with hx | hx <;> simp [hx, VertexKind.gPower]
  have hxt : Γ.g.kind x ≠ .target := by rcases hx with hx | hx <;> simp [hx]
  have hstep : ∀ b, (Γ.g.kind x ≠ .target ∧ Γ.g.kind b ≠ .target ∧
      ∃ h, Γ.g.vtx h = x ∧ Γ.g.vtx (Γ.g.pair h) = b) → b = x := by
    rintro b ⟨-, hb, h, hh, hpb⟩
    by_contra hne
    have hfx : Γ.g.field h = .gluon ∨ Γ.g.field h = .ghost ∨ Γ.g.field h = .antighost := by
      rcases hx with hx | hx
      · have := field_mem_signature hD.wf (hD.no_pdfOp x) (by rw [hx]; rfl) hh
        simp at this
        tauto
      · have := field_mem_signature hD.wf (hD.no_pdfOp x) (by rw [hx]; rfl) hh
        simp at this
        tauto
    rcases orderOne_vertex_kind hD h1 b with hbt | ⟨f, hbf⟩ | ⟨f, hbf⟩ | hbf | hbf
    · exact hb hbt
    · have := field_mem_signature hD.wf (hD.no_pdfOp b) (by rw [hbf]; rfl) hpb
      rw [hD.wf.dual] at this
      rcases hfx with h' | h' | h' <;> rw [h'] at this <;> simp [FieldKind.dual] at this
    all_goals
      have := two_le_gPower_of_ne hne (by simp [hbf, VertexKind.gPower]) hxp
      omega
  obtain ⟨w, f, hw, hpath⟩ := hD.photon_reach x hxt
  have hwx : w = x := by
    clear hw
    induction hpath with
    | refl => rfl
    | @tail b c _ hbc ih => subst ih; exact hstep c hbc
  subst hwx
  rcases hx with hx | hx <;> simp [hx, VertexKind.photonFlavor] at hw

/-- **[P4.h8.s1.z2] (TODO) Classification of order-one DIS graphs with a region.** An
order-one DIS graph with a region that is no relabelling of a cut-adjacent representative
[P4.h8.d1] is a target-only insertion. Remaining work: by [P4.h8.s1.z3]/[P4.h8.s1.z6] the graph
has the target, two currents and one `qqg` vertex, whose gluon ends at the target. If both
quark legs of the `qqg` vertex end at the currents, the graph is a cut-adjacent labelling
(bijection as in [P4.h7.h80]); a `qqg` vertex whose two quark legs end at one current, at
itself, or at the target, contradicts `photon_reach`, `target_cut` or the region's
`target_one_quark`. -/
theorem isTargetOnlyInsertion_of_not_adjacent {Γ : CutGraph nf} (hΓ : Γ ∈ disGraphs nf 1)
    (R : Region Γ)
    (hn : ∀ f left anti, Γ ∉ CtGraphs.labellings (orderOneAdjacentGraph f left anti)) :
    IsTargetOnlyInsertion Γ := by
  sorry

end DISFact
