import DISFact.Assembly.WitnessQuarkCuts

/-!
# Quark-line orderings after Q-TLEG [P5.V.d2]

The two leg orderings of `QuarkLineOrder` put the self-energy `{p, q}` on a single target leg. This is a
correction [G.20c2], excluded from the DIS graphs by `IsDIS.no_target_leg` (Q-TLEG, project lead
2026-12-22). Four orderings remain: ladder rung, the two vertex orderings, struck line.
-/

namespace DISFact

variable {nf : ℕ}

/-- **[P5.V.d2] Orderings that remain DIS graphs** after Q-TLEG [G.20c]: no self-energy on a target
leg. -/
def QuarkLineOrder.Kept (o : QuarkLineOrder) : Prop :=
  o = .vertexFirst ∨ o = .ladder ∨ o = .struck ∨ o = .vertexSecond

namespace HasQuarkOrder

variable {G : FGraph nf} {f : Fin nf} {T p q x y : Fin G.nV}

/-- **[P5.V.d2]** The self-energy pair `{p, q}` is a correction on a single target leg [G.20c2] if one
quark line joins it to the target and every line from `p` or `q` to a vertex other than `p`, `q`, `T`
is the line `l`. -/
theorem isTargetLegCorrection_pair {o : QuarkLineOrder} (H : HasQuarkOrder G f o T p q x y)
    (s : Fin G.nV → Bool) {t l : Fin G.nH} (ht : G.vtx t = p ∨ G.vtx t = q)
    (htT : G.vtx (G.pair t) = T)
    (hl : ∀ h, (G.vtx h = p ∨ G.vtx h = q) → G.vtx (G.pair h) ≠ p → G.vtx (G.pair h) ≠ q →
      G.vtx (G.pair h) ≠ T → h = l) :
    (⟨G, s⟩ : CutGraph nf).IsTargetLegCorrection {p, q} where
  vertex_ok v hv := by
    rcases Finset.mem_insert.mp hv with rfl | hv
    · exact ⟨by simp [H.kp], by simp [H.kp], by simp [H.kp], by simp [H.kp]⟩
    · obtain rfl := Finset.mem_singleton.mp hv
      exact ⟨by simp [H.kq], by simp [H.kq], by simp [H.kq], by simp [H.kq]⟩
  connected := by
    obtain ⟨g, g1, -, g3⟩ := H.gluon
    refine ⟨q, by simp, fun v hv => ?_⟩
    rcases Finset.mem_insert.mp hv with rfl | hv
    · exact Relation.ReflTransGen.single ⟨by simp, by simp, g, g1, g3⟩
    · rw [Finset.mem_singleton.mp hv]
  target_line := ⟨t, by simpa using ht, by simpa [htT] using H.verts.kT⟩
  one_line h h' hh hh' := by
    have key : ∀ k, (G.vtx k ∈ ({p, q} : Finset (Fin G.nV)) ∧
        G.vtx (G.pair k) ∉ ({p, q} : Finset (Fin G.nV)) ∧
        G.kind (G.vtx (G.pair k)) ≠ .target) → k = l := by
      rintro k ⟨h1, h2, h3⟩
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h1 h2
      exact hl k h1 h2.1 h2.2 fun e => h3 (e ▸ H.verts.kT)
    exact (key h hh).trans (key h' hh').symm

/-- **[P5.V.d2]** At a vertex of the quark line with successor `b` and predecessor `a`, every line
ends at `b`, at `a`, or is the gluon line. -/
theorem line_cases {o : QuarkLineOrder} (H : HasQuarkOrder G f o T p q x y) {a w b : Fin G.nV}
    (hin : QuarkStep G f a w) (hout : QuarkStep G f w b) (h : Fin G.nH) (hw : G.vtx h = w) :
    (G.field h = .quark f ∧ G.vtx (G.pair h) = b) ∨ G.vtx (G.pair h) = a ∨
      G.field h = .gluon := by
  have L := H.verts
  obtain ⟨i, i1, i2, i3⟩ := hin
  obtain ⟨j, j1, j2, j3⟩ := hout
  have i4 : G.field (G.pair i) = .antiquark f := by rw [L.wf.dual, i2]; rfl
  rcases L.species h with ⟨g, hg⟩ | ⟨g, hg⟩ | hg
  · have e : g = f := L.flav h j g f (hw.trans j1.symm) (Or.inl hg) (Or.inl j2)
    subst e
    have : h = j := L.uniq _ _ (hw.trans j1.symm) (hg.trans j2.symm)
    exact Or.inl ⟨hg, by rw [this, j3]⟩
  · have e : g = f := L.flav h (G.pair i) g f (hw.trans i3.symm) (Or.inr hg) (Or.inr i4)
    subst e
    have : h = G.pair i := L.uniq _ _ (hw.trans i3.symm) (hg.trans i4.symm)
    exact Or.inr (Or.inl (by rw [this, G.pair_invol, i1]))
  · exact Or.inr (Or.inr hg)

/-- **[P5.V.d2]** The gluon line of an ordering joins `p` and `q`, from either end. -/
theorem gluon_end {o : QuarkLineOrder} (H : HasQuarkOrder G f o T p q x y) {h : Fin G.nH}
    (hf : G.field h = .gluon) : (G.vtx h = p → G.vtx (G.pair h) = q) ∧
      (G.vtx h = q → G.vtx (G.pair h) = p) :=
  ⟨fun e => H.verts.gluon_pair e hf, fun e => H.verts.swap_gluon.gluon_pair e hf⟩

/-- **[P5.V.d2] Q-TLEG:** a self-energy on the outgoing target leg is not a DIS graph. -/
theorem not_isDIS_legFirst (H : HasQuarkOrder G f .legFirst T p q x y) (s : Fin G.nV → Bool) :
    ¬ (⟨G, s⟩ : CutGraph nf).IsDIS := fun hD => by
  have hch := H.chain
  simp only [QuarkLineOrder.word, List.cons_append, List.nil_append, List.isChain_cons_cons,
    List.isChain_singleton, and_true] at hch
  obtain ⟨c1, c2, c3, -, -⟩ := hch
  obtain ⟨i, i1, i2, i3⟩ := id c1
  obtain ⟨j, j1, j2, j3⟩ := id c3
  refine hD.no_target_leg _ (H.isTargetLegCorrection_pair s (t := G.pair i) (l := j) (Or.inl i3)
    (by rw [G.pair_invol, i1]) fun h hh n1 n2 n3 => ?_)
  rcases hh with hh | hh
  · rcases H.line_cases c1 c2 h hh with ⟨-, e⟩ | e | e
    · exact absurd e n2
    · exact absurd e n3
    · exact absurd ((H.gluon_end e).1 hh) n2
  · rcases H.line_cases c2 c3 h hh with ⟨e, -⟩ | e | e
    · exact H.verts.uniq _ _ (hh.trans j1.symm) (e.trans j2.symm)
    · exact absurd e n1
    · exact absurd ((H.gluon_end e).2 hh) n1

/-- **[P5.V.d2] Q-TLEG:** a self-energy on the returning target leg is not a DIS graph. -/
theorem not_isDIS_legSecond (H : HasQuarkOrder G f .legSecond T p q x y) (s : Fin G.nV → Bool) :
    ¬ (⟨G, s⟩ : CutGraph nf).IsDIS := fun hD => by
  have hch := H.chain
  simp only [QuarkLineOrder.word, List.cons_append, List.nil_append, List.isChain_cons_cons,
    List.isChain_singleton, and_true] at hch
  obtain ⟨-, -, c3, c4, c5⟩ := hch
  obtain ⟨i, i1, i2, i3⟩ := id c5
  obtain ⟨j, j1, j2, j3⟩ := id c3
  have j4 : G.field (G.pair j) = .antiquark f := by rw [H.verts.wf.dual, j2]; rfl
  refine hD.no_target_leg _ (H.isTargetLegCorrection_pair s (t := i) (l := G.pair j) (Or.inr i1)
    i3 fun h hh n1 n2 n3 => ?_)
  rcases hh with hh | hh
  · obtain ⟨g, g1, g2, g3⟩ := id c4
    rcases H.verts.species h with ⟨g', hg⟩ | ⟨g', hg⟩ | hg
    · have e : g' = f := H.verts.flav h g g' f (hh.trans g1.symm) (Or.inl hg) (Or.inl g2)
      subst e
      have : h = g := H.verts.uniq _ _ (hh.trans g1.symm) (hg.trans g2.symm)
      exact absurd (this ▸ g3) n2
    · have e : g' = f := H.verts.flav h (G.pair j) g' f (hh.trans j3.symm) (Or.inr hg) (Or.inr j4)
      subst e
      exact H.verts.uniq _ _ (hh.trans j3.symm) (hg.trans j4.symm)
    · exact absurd ((H.gluon_end hg).1 hh) n2
  · rcases H.line_cases c4 c5 h hh with ⟨-, e⟩ | e | e
    · exact absurd e n3
    · exact absurd e n1
    · exact absurd ((H.gluon_end e).2 hh) n1

/-- **[P5.V.d2] Q-TLEG:** the ordering of a DIS graph is one of the four kept ones. -/
theorem kept_of_isDIS {o : QuarkLineOrder} (H : HasQuarkOrder G f o T p q x y)
    {s : Fin G.nV → Bool} (hD : (⟨G, s⟩ : CutGraph nf).IsDIS) : o.Kept := by
  cases o
  · exact absurd hD (H.not_isDIS_legFirst s)
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr rfl))
  · exact absurd hD (H.not_isDIS_legSecond s)

end HasQuarkOrder

open Set in
/-- **[P5.V.d2] The witness clause for `k ≤ 2` from the four kept orderings** (Q-TLEG): as
`dimRegContinuity_spacelikeWitness_le_two_of_orders`, with `hord` only for the ladder, the two vertex
orderings and the struck line. -/
theorem dimRegContinuity_spacelikeWitness_le_two_of_kept_orders {th : QCDTheory}
    (ren : MSbarScheme th radialDimReg) (f : Fin th.nf) {k : ℕ} (hk : k ≤ 2) (i : StructFn)
    (x : Ioo (0 : ℝ) 1) {μr : ℝ} (hμr : 0 < μr) {G : FGraph th.nf}
    (hG : G ∈ forwardGraphs th.nf k)
    (hord : G ∈ forwardGraphs th.nf 2 → ∀ (o : QuarkLineOrder) (T p q y z : Fin G.nV), o.Kept →
      HasQuarkOrder G f o T p q y z →
      DimRegContinuityAt ren (spacelikeQuarkTarget th.nf f) 2 i x μr G) :
    DimRegContinuityAt ren (spacelikeQuarkTarget th.nf f) k i x μr G :=
  dimRegContinuity_spacelikeWitness_le_two_of_orders ren f hk i x hμr hG
    fun hG2 o T p q y z H => by
      classical
      obtain ⟨⟨G', s₀⟩, hs₀, rfl⟩ := Finset.mem_image.mp hG2
      simp only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hs₀
      exact hord hG2 o T p q y z (H.kept_of_isDIS hs₀.1) H

end DISFact
