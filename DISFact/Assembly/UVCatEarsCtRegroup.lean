import DISFact.Assembly.UVCatEarsCutRelabel
import DISFact.Assembly.UVCancelCatEarsFamilies
import DISFact.Assembly.PartnerIdentity

/-!
# Regrouping the counterterm cat's ears by labelling class (S3(c), B67)

[R.15a.3.E.h2s11]: the ten cat's-ears counterterm skeletons of [R.15a.3.E.h2n9] have pairwise
disjoint labelling classes (over flavors `f, g` and family). [R.15a.3.E.h2s12]: the counterterm
part of the non-`Keep` `k = 2` sum regroups as `∑_(f,g,family) |labellings| • value(skeleton)`;
the six FG families are unconditional, the four `catEarsCtQuark…Cut` families enter only through
their pre-integrand transport (`hpre` of [R.15a.3.E.h2s8a]–[R.15a.3.E.h2s8d]).
[R.15a.3.E.h2s13]: each skeleton has `nV! · nH!` labellings (B62 h8 weights).
-/

namespace DISFact.CtGraphs

open DISFact.GE MeasureTheory

variable {nf : ℕ}

/-- **[R.15a.3.E.h2s11a] The ten cat's-ears counterterm skeletons**, in the order of
[R.15a.3.E.h2n9]: current left/right, quark L, L', R, R' (FG), quark L, L', R, R' (Cut). -/
def catEarsCtRep (f g : Fin nf) : Fin 10 → CutGraph nf
  | 0 => catEarsCtCurrentLeftFG f g
  | 1 => catEarsCtCurrentRightFG f g
  | 2 => catEarsCtQuarkLeftFG f g
  | 3 => catEarsCtQuarkLeft'FG f g
  | 4 => catEarsCtQuarkRightFG f g
  | 5 => catEarsCtQuarkRight'FG f g
  | 6 => catEarsCtQuarkLeftCut f g
  | 7 => catEarsCtQuarkLeft'Cut f g
  | 8 => catEarsCtQuarkRightCut f g
  | 9 => catEarsCtQuarkRight'Cut f g

/-- **[R.15a.3.E.h2s11b] A leg of a given type**: a half-edge at a vertex of kind `k` on side `s`,
of species `a`, whose partner sits at a vertex of kind `k'` on side `s'`. -/
def HasLeg (Γ : CutGraph nf) (k : VertexKind nf) (s : Bool) (a : FieldKind nf)
    (k' : VertexKind nf) (s' : Bool) : Prop :=
  ∃ h, Γ.g.kind (Γ.g.vtx h) = k ∧ Γ.side (Γ.g.vtx h) = s ∧ Γ.g.field h = a ∧
    Γ.g.kind (Γ.g.vtx (Γ.g.pair h)) = k' ∧ Γ.side (Γ.g.vtx (Γ.g.pair h)) = s'

/-- **[R.15a.3.E.h2s11c]** `HasLeg` is invariant under relabelling. -/
theorem hasLeg_relabel (Γ : CutGraph nf) (σV : Equiv.Perm (Fin Γ.g.nV))
    (σH : Equiv.Perm (Fin Γ.g.nH)) (k : VertexKind nf) (s : Bool) (a : FieldKind nf)
    (k' : VertexKind nf) (s' : Bool) :
    HasLeg (Γ.relabel σV σH) k s a k' s' ↔ HasLeg Γ k s a k' s' := by
  constructor
  · rintro ⟨h, h1, h2, h3, h4, h5⟩
    exact ⟨σH.symm h, by simpa [CutGraph.relabel] using h1, by simpa [CutGraph.relabel] using h2,
      by simpa [CutGraph.relabel] using h3, by simpa [CutGraph.relabel] using h4,
      by simpa [CutGraph.relabel] using h5⟩
  · rintro ⟨h, h1, h2, h3, h4, h5⟩
    exact ⟨σH h, by simpa [CutGraph.relabel] using h1, by simpa [CutGraph.relabel] using h2,
      by simpa [CutGraph.relabel] using h3, by simpa [CutGraph.relabel] using h4,
      by simpa [CutGraph.relabel] using h5⟩

/-- **[R.15a.3.E.h2s11d] The signature leg of each skeleton**: the counterterm vertex (kind, side),
the species of its half-edge, and the (kind, side) of the partner's vertex: for the quark families
the leg towards the photon vertex of its chain, for the current families a leg to the target. -/
def legSig (f _g : Fin nf) : Fin 10 → VertexKind nf × Bool × FieldKind nf × VertexKind nf × Bool
  | 0 => (.ctCurrent f 1, true, .quark f, .target, true)
  | 1 => (.ctCurrent f 1, false, .quark f, .target, true)
  | 2 => (.ctQuark f 1, true, .quark f, .current f, true)
  | 3 => (.ctQuark f 1, true, .antiquark f, .current f, true)
  | 4 => (.ctQuark f 1, false, .quark f, .current f, false)
  | 5 => (.ctQuark f 1, false, .antiquark f, .current f, false)
  | 6 => (.ctQuark f 1, false, .quark f, .current f, true)
  | 7 => (.ctQuark f 1, false, .antiquark f, .current f, true)
  | 8 => (.ctQuark f 1, true, .quark f, .current f, false)
  | 9 => (.ctQuark f 1, true, .antiquark f, .current f, false)

/-- **[R.15a.3.E.h2s11e] The side of the `current g` vertex** of each skeleton. -/
def gSide : Fin 10 → Bool
  | 0 => false
  | 1 => true
  | 2 => false
  | 3 => false
  | 4 => true
  | 5 => true
  | 6 => false
  | 7 => false
  | 8 => true
  | 9 => true

/-- **[R.15a.3.E.h2s11f]** The signature vertex kind is a counterterm kind (`ctCurrent f 1` or
`ctQuark f 1`). -/
theorem legSig_fst (f g : Fin nf) (c : Fin 10) :
    (legSig f g c).1 = .ctCurrent f 1 ∨ (legSig f g c).1 = .ctQuark f 1 := by
  match c with
  | 0 | 1 => exact .inl rfl
  | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => exact .inr rfl

/-- **[R.15a.3.E.h2s11g]** Each skeleton has its signature leg. -/
theorem hasLeg_catEarsCtRep (f g : Fin nf) (c : Fin 10) :
    HasLeg (catEarsCtRep f g c) (legSig f g c).1 (legSig f g c).2.1 (legSig f g c).2.2.1
      (legSig f g c).2.2.2.1 (legSig f g c).2.2.2.2 := by
  match c with
  | 0 => exact ⟨(4 : Fin 8), rfl, rfl, rfl, rfl, rfl⟩
  | 1 => exact ⟨(6 : Fin 8), rfl, rfl, rfl, rfl, rfl⟩
  | 2 => exact ⟨(8 : Fin 10), rfl, rfl, rfl, rfl, rfl⟩
  | 3 => exact ⟨(9 : Fin 10), rfl, rfl, rfl, rfl, rfl⟩
  | 4 => exact ⟨(8 : Fin 10), rfl, rfl, rfl, rfl, rfl⟩
  | 5 => exact ⟨(9 : Fin 10), rfl, rfl, rfl, rfl, rfl⟩
  | 6 => exact ⟨(8 : Fin 10), rfl, rfl, rfl, rfl, rfl⟩
  | 7 => exact ⟨(9 : Fin 10), rfl, rfl, rfl, rfl, rfl⟩
  | 8 => exact ⟨(8 : Fin 10), rfl, rfl, rfl, rfl, rfl⟩
  | 9 => exact ⟨(9 : Fin 10), rfl, rfl, rfl, rfl, rfl⟩

/-- **[R.15a.3.E.h2s11h]** Each skeleton has a `current g` vertex on side `gSide c`. -/
theorem hasVtx_catEarsCtRep_g (f g : Fin nf) (c : Fin 10) :
    HasVtx (catEarsCtRep f g c) (.current g) (gSide c) := by
  match c with
  | 0 => exact ⟨(2 : Fin 3), rfl, rfl⟩
  | 1 => exact ⟨(1 : Fin 3), rfl, rfl⟩
  | 2 => exact ⟨(2 : Fin 4), rfl, rfl⟩
  | 3 => exact ⟨(2 : Fin 4), rfl, rfl⟩
  | 4 => exact ⟨(1 : Fin 4), rfl, rfl⟩
  | 5 => exact ⟨(1 : Fin 4), rfl, rfl⟩
  | 6 => exact ⟨(2 : Fin 4), rfl, rfl⟩
  | 7 => exact ⟨(2 : Fin 4), rfl, rfl⟩
  | 8 => exact ⟨(1 : Fin 4), rfl, rfl⟩
  | 9 => exact ⟨(1 : Fin 4), rfl, rfl⟩

/-- **[R.15a.3.E.h2s11i] The counterterm legs of a skeleton**: a leg at a counterterm vertex is
the signature leg or a leg to the target from the signature vertex. -/
theorem hasLeg_catEarsCtRep_ct {f g : Fin nf} {c : Fin 10} {k : VertexKind nf} {s : Bool}
    {a : FieldKind nf} {k' : VertexKind nf} {s' : Bool}
    (hl : HasLeg (catEarsCtRep f g c) k s a k' s') (hk : k.ctOrder.isSome) :
    (k, s, a, k', s') = legSig f g c ∨
      (k' = .target ∧ k = (legSig f g c).1 ∧ s = (legSig f g c).2.1) := by
  match c with
  | 0 =>
    obtain ⟨h, rfl, rfl, rfl, rfl, rfl⟩ := (hl : HasLeg (catEarsCtCurrentLeftFG f g) k s a k' s')
    fin_cases h <;> first | exact .inl rfl | exact .inr ⟨rfl, rfl, rfl⟩ |
      simp [VertexKind.ctOrder, catEarsCtRep] at hk
  | 1 =>
    obtain ⟨h, rfl, rfl, rfl, rfl, rfl⟩ := (hl : HasLeg (catEarsCtCurrentRightFG f g) k s a k' s')
    fin_cases h <;> first | exact .inl rfl | exact .inr ⟨rfl, rfl, rfl⟩ |
      simp [VertexKind.ctOrder, catEarsCtRep] at hk
  | 2 =>
    obtain ⟨h, rfl, rfl, rfl, rfl, rfl⟩ := (hl : HasLeg (catEarsCtQuarkLeftFG f g) k s a k' s')
    fin_cases h <;> first | exact .inl rfl | exact .inr ⟨rfl, rfl, rfl⟩ |
      simp [VertexKind.ctOrder, catEarsCtRep] at hk
  | 3 =>
    obtain ⟨h, rfl, rfl, rfl, rfl, rfl⟩ := (hl : HasLeg (catEarsCtQuarkLeft'FG f g) k s a k' s')
    fin_cases h <;> first | exact .inl rfl | exact .inr ⟨rfl, rfl, rfl⟩ |
      simp [VertexKind.ctOrder, catEarsCtRep] at hk
  | 4 =>
    obtain ⟨h, rfl, rfl, rfl, rfl, rfl⟩ := (hl : HasLeg (catEarsCtQuarkRightFG f g) k s a k' s')
    fin_cases h <;> first | exact .inl rfl | exact .inr ⟨rfl, rfl, rfl⟩ |
      simp [VertexKind.ctOrder, catEarsCtRep] at hk
  | 5 =>
    obtain ⟨h, rfl, rfl, rfl, rfl, rfl⟩ := (hl : HasLeg (catEarsCtQuarkRight'FG f g) k s a k' s')
    fin_cases h <;> first | exact .inl rfl | exact .inr ⟨rfl, rfl, rfl⟩ |
      simp [VertexKind.ctOrder, catEarsCtRep] at hk
  | 6 =>
    obtain ⟨h, rfl, rfl, rfl, rfl, rfl⟩ := (hl : HasLeg (catEarsCtQuarkLeftCut f g) k s a k' s')
    fin_cases h <;> first | exact .inl rfl | exact .inr ⟨rfl, rfl, rfl⟩ |
      simp [VertexKind.ctOrder, catEarsCtRep] at hk
  | 7 =>
    obtain ⟨h, rfl, rfl, rfl, rfl, rfl⟩ := (hl : HasLeg (catEarsCtQuarkLeft'Cut f g) k s a k' s')
    fin_cases h <;> first | exact .inl rfl | exact .inr ⟨rfl, rfl, rfl⟩ |
      simp [VertexKind.ctOrder, catEarsCtRep] at hk
  | 8 =>
    obtain ⟨h, rfl, rfl, rfl, rfl, rfl⟩ := (hl : HasLeg (catEarsCtQuarkRightCut f g) k s a k' s')
    fin_cases h <;> first | exact .inl rfl | exact .inr ⟨rfl, rfl, rfl⟩ |
      simp [VertexKind.ctOrder, catEarsCtRep] at hk
  | 9 =>
    obtain ⟨h, rfl, rfl, rfl, rfl, rfl⟩ := (hl : HasLeg (catEarsCtQuarkRight'Cut f g) k s a k' s')
    fin_cases h <;> first | exact .inl rfl | exact .inr ⟨rfl, rfl, rfl⟩ |
      simp [VertexKind.ctOrder, catEarsCtRep] at hk

/-- **[R.15a.3.E.h2s11j] The current vertices of a skeleton**: a `current a` vertex on side `s` is
the `current g` vertex (side `gSide c`) or lies on the other side. -/
theorem hasVtx_catEarsCtRep_current {f g a : Fin nf} {c : Fin 10} {s : Bool}
    (hv : HasVtx (catEarsCtRep f g c) (.current a) s) :
    (a = g ∧ s = gSide c) ∨ s = !gSide c := by
  match c with
  | 0 =>
    obtain ⟨v, hv, rfl⟩ := (hv : HasVtx (catEarsCtCurrentLeftFG f g) (.current a) s)
    fin_cases v <;> first | exact .inr rfl | (cases hv; exact .inl ⟨rfl, rfl⟩) | simp [catEarsCtRep] at hv
  | 1 =>
    obtain ⟨v, hv, rfl⟩ := (hv : HasVtx (catEarsCtCurrentRightFG f g) (.current a) s)
    fin_cases v <;> first | exact .inr rfl | (cases hv; exact .inl ⟨rfl, rfl⟩) | simp [catEarsCtRep] at hv
  | 2 =>
    obtain ⟨v, hv, rfl⟩ := (hv : HasVtx (catEarsCtQuarkLeftFG f g) (.current a) s)
    fin_cases v <;> first | exact .inr rfl | (cases hv; exact .inl ⟨rfl, rfl⟩) | simp [catEarsCtRep] at hv
  | 3 =>
    obtain ⟨v, hv, rfl⟩ := (hv : HasVtx (catEarsCtQuarkLeft'FG f g) (.current a) s)
    fin_cases v <;> first | exact .inr rfl | (cases hv; exact .inl ⟨rfl, rfl⟩) | simp [catEarsCtRep] at hv
  | 4 =>
    obtain ⟨v, hv, rfl⟩ := (hv : HasVtx (catEarsCtQuarkRightFG f g) (.current a) s)
    fin_cases v <;> first | exact .inr rfl | (cases hv; exact .inl ⟨rfl, rfl⟩) | simp [catEarsCtRep] at hv
  | 5 =>
    obtain ⟨v, hv, rfl⟩ := (hv : HasVtx (catEarsCtQuarkRight'FG f g) (.current a) s)
    fin_cases v <;> first | exact .inr rfl | (cases hv; exact .inl ⟨rfl, rfl⟩) | simp [catEarsCtRep] at hv
  | 6 =>
    obtain ⟨v, hv, rfl⟩ := (hv : HasVtx (catEarsCtQuarkLeftCut f g) (.current a) s)
    fin_cases v <;> first | exact .inr rfl | (cases hv; exact .inl ⟨rfl, rfl⟩) | simp [catEarsCtRep] at hv
  | 7 =>
    obtain ⟨v, hv, rfl⟩ := (hv : HasVtx (catEarsCtQuarkLeft'Cut f g) (.current a) s)
    fin_cases v <;> first | exact .inr rfl | (cases hv; exact .inl ⟨rfl, rfl⟩) | simp [catEarsCtRep] at hv
  | 8 =>
    obtain ⟨v, hv, rfl⟩ := (hv : HasVtx (catEarsCtQuarkRightCut f g) (.current a) s)
    fin_cases v <;> first | exact .inr rfl | (cases hv; exact .inl ⟨rfl, rfl⟩) | simp [catEarsCtRep] at hv
  | 9 =>
    obtain ⟨v, hv, rfl⟩ := (hv : HasVtx (catEarsCtQuarkRight'Cut f g) (.current a) s)
    fin_cases v <;> first | exact .inr rfl | (cases hv; exact .inl ⟨rfl, rfl⟩) | simp [catEarsCtRep] at hv

/-- **[R.15a.3.E.h2s11] Labelling classes of different cat's-ears counterterm skeletons are
disjoint** (over the flavors `f, g` and the family; including `f = g`). -/
theorem eq_of_mem_labellings_catEarsCt {Γ : CutGraph nf} {f g f' g' : Fin nf} {c c' : Fin 10}
    (h : Γ ∈ labellings (catEarsCtRep f g c)) (h' : Γ ∈ labellings (catEarsCtRep f' g' c')) :
    f' = f ∧ g' = g ∧ c' = c := by
  classical
  have keyV : ∀ {Γ₀ : CutGraph nf}, Γ ∈ labellings Γ₀ → ∀ k s, HasVtx Γ k s ↔ HasVtx Γ₀ k s := by
    intro Γ₀ hΓ k s
    obtain ⟨σ, -, rfl⟩ := Finset.mem_image.mp hΓ
    exact hasVtx_relabel _ _ _ k s
  have keyL : ∀ {Γ₀ : CutGraph nf}, Γ ∈ labellings Γ₀ → ∀ k s a k' s',
      HasLeg Γ k s a k' s' ↔ HasLeg Γ₀ k s a k' s' := by
    intro Γ₀ hΓ k s a k' s'
    obtain ⟨σ, -, rfl⟩ := Finset.mem_image.mp hΓ
    exact hasLeg_relabel _ _ _ k s a k' s'
  have hl := hasLeg_catEarsCtRep_ct
    ((keyL h _ _ _ _ _).mp ((keyL h' _ _ _ _ _).mpr (hasLeg_catEarsCtRep f' g' c')))
    (by rcases legSig_fst f' g' c' with e | e <;> rw [e] <;> rfl)
  have hv := hasVtx_catEarsCtRep_current
    ((keyV h _ _).mp ((keyV h' _ _).mpr (hasVtx_catEarsCtRep_g f' g' c')))
  fin_cases c <;> fin_cases c' <;> simp_all [legSig, gSide]

/-- **[R.15a.3.E.h2s12a]** Each skeleton is a DIS cut graph with `gPower = 2` failing `Keep`. -/
theorem catEarsCtRep_mem_disGraphs (f g : Fin nf) (c : Fin 10) :
    catEarsCtRep f g c ∈ disGraphs nf 2 ∧ ¬ Keep (catEarsCtRep f g c) := by
  match c with
  | 0 => exact catEarsCtCurrentLeftFG_mem_disGraphs f g
  | 1 => exact catEarsCtCurrentRightFG_mem_disGraphs f g
  | 2 => exact catEarsCtQuarkLeftFG_mem_disGraphs f g
  | 3 => exact catEarsCtQuarkLeft'FG_mem_disGraphs f g
  | 4 => exact catEarsCtQuarkRightFG_mem_disGraphs f g
  | 5 => exact catEarsCtQuarkRight'FG_mem_disGraphs f g
  | 6 => exact catEarsCtQuarkLeftCut_mem_disGraphs f g
  | 7 => exact catEarsCtQuarkLeft'Cut_mem_disGraphs f g
  | 8 => exact catEarsCtQuarkRightCut_mem_disGraphs f g
  | 9 => exact catEarsCtQuarkRight'Cut_mem_disGraphs f g

/-- **[R.15a.3.E.h2s12b]** The labellings of each skeleton lie in the counterterm part of the
non-`Keep` `k = 2` sum ([R.15a.3.E.h2n9]). -/
theorem labellings_catEarsCtRep_subset (f g : Fin nf) (c : Fin 10) :
    labellings (catEarsCtRep f g c) ⊆ ((disGraphs nf 2).filter (fun Γ => ¬ Keep Γ)).filter
      (fun Γ => ∃ v f, Γ.g.kind v = .ctCurrent f 1 ∨ Γ.g.kind v = .ctQuark f 1) := by
  classical
  obtain ⟨h₀, hk₀⟩ := catEarsCtRep_mem_disGraphs f g c
  obtain ⟨h, hk, -⟩ := hasLeg_catEarsCtRep f g c
  intro Γ hΓ
  obtain ⟨σ, -, rfl⟩ := Finset.mem_image.mp hΓ
  simp only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at h₀
  refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨?_, ?_⟩, ?_⟩
  · simp only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    exact ⟨h₀.1.relabel σ.1 σ.2, by rw [CutGraph.gPower_relabel]; exact h₀.2⟩
  · rw [keep_relabel]; exact hk₀
  · refine ⟨σ.1 ((catEarsCtRep f g c).g.vtx h), f, ?_⟩
    have e : ((catEarsCtRep f g c).relabel σ.1 σ.2).g.kind (σ.1 ((catEarsCtRep f g c).g.vtx h)) =
        (catEarsCtRep f g c).g.kind ((catEarsCtRep f g c).g.vtx h) := by
      simp [CutGraph.relabel]
    rw [e, hk]
    exact legSig_fst f g c

/-- **[R.15a.3.E.h2s12f]** A labelling of a graph equal to a skeleton lies in a skeleton class. -/
theorem exists_mem_labellings_catEarsCtRep {Γ Γ₀ : CutGraph nf} {f g : Fin nf} {c : Fin 10}
    (e : catEarsCtRep f g c = Γ₀) (h : Γ ∈ labellings Γ₀) :
    ∃ p : Fin nf × Fin nf × Fin 10, Γ ∈ labellings (catEarsCtRep p.1 p.2.1 p.2.2) :=
  ⟨(f, g, c), e ▸ h⟩

/-- **[R.15a.3.E.h2s12e]** Every graph of the counterterm part of the non-`Keep` `k = 2` sum is a
labelling of one of the ten skeletons ([R.15a.3.E.h2n9] in the indexing `catEarsCtRep`). -/
theorem mem_labellings_catEarsCtRep {th : QCDTheory} {Γ : CutGraph th.nf}
    (hΓ : Γ ∈ ((disGraphs th.nf 2).filter (fun Γ => ¬ Keep Γ)).filter
      (fun Γ => ∃ v f, Γ.g.kind v = .ctCurrent f 1 ∨ Γ.g.kind v = .ctQuark f 1)) :
    ∃ p : Fin th.nf × Fin th.nf × Fin 10, Γ ∈ labellings (catEarsCtRep p.1 p.2.1 p.2.2) := by
  obtain ⟨f, g, (h | h) | (h | h | h | h | h | h | h | h)⟩ := catEarsCt_classify hΓ
  · generalize hG : catEarsCtCurrentLeftFG f g = Γ₀ at h
    exact exists_mem_labellings_catEarsCtRep (c := 0) (by subst hG; exact catEarsCtRep.eq_1 f g) h
  · generalize hG : catEarsCtCurrentRightFG f g = Γ₀ at h
    exact exists_mem_labellings_catEarsCtRep (c := 1) (by subst hG; exact catEarsCtRep.eq_2 f g) h
  · generalize hG : catEarsCtQuarkLeftFG f g = Γ₀ at h
    exact exists_mem_labellings_catEarsCtRep (c := 2) (by subst hG; exact catEarsCtRep.eq_3 f g) h
  · generalize hG : catEarsCtQuarkLeft'FG f g = Γ₀ at h
    exact exists_mem_labellings_catEarsCtRep (c := 3) (by subst hG; exact catEarsCtRep.eq_4 f g) h
  · generalize hG : catEarsCtQuarkRightFG f g = Γ₀ at h
    exact exists_mem_labellings_catEarsCtRep (c := 4) (by subst hG; exact catEarsCtRep.eq_5 f g) h
  · generalize hG : catEarsCtQuarkRight'FG f g = Γ₀ at h
    exact exists_mem_labellings_catEarsCtRep (c := 5) (by subst hG; exact catEarsCtRep.eq_6 f g) h
  · generalize hG : catEarsCtQuarkLeftCut f g = Γ₀ at h
    exact exists_mem_labellings_catEarsCtRep (c := 6) (by subst hG; exact catEarsCtRep.eq_7 f g) h
  · generalize hG : catEarsCtQuarkLeft'Cut f g = Γ₀ at h
    exact exists_mem_labellings_catEarsCtRep (c := 7) (by subst hG; exact catEarsCtRep.eq_8 f g) h
  · generalize hG : catEarsCtQuarkRightCut f g = Γ₀ at h
    exact exists_mem_labellings_catEarsCtRep (c := 8) (by subst hG; exact catEarsCtRep.eq_9 f g) h
  · generalize hG : catEarsCtQuarkRight'Cut f g = Γ₀ at h
    exact exists_mem_labellings_catEarsCtRep (c := 9) (by subst hG; exact catEarsCtRep.eq_10 f g) h

/-- **[R.15a.3.E.h2s12] Regrouping the counterterm cat's ears by labelling class** (S3(c), B67):
a function constant on each labelling class of the ten skeletons sums over the counterterm part
of the non-`Keep` `k = 2` sum ([R.15a.3.E.h2n9]) to `∑_(f,g,family) |labellings| • value`. -/
theorem sum_catEarsCt_eq_sum_labellings {th : QCDTheory} {M : Type*} [AddCommMonoid M]
    (V : CutGraph th.nf → M)
    (hconst : ∀ f g c, ∀ Γ ∈ labellings (catEarsCtRep f g c), V Γ = V (catEarsCtRep f g c)) :
    ∑ Γ ∈ ((disGraphs th.nf 2).filter (fun Γ => ¬ Keep Γ)).filter
        (fun Γ => ∃ v f, Γ.g.kind v = .ctCurrent f 1 ∨ Γ.g.kind v = .ctQuark f 1), V Γ =
      ∑ p : Fin th.nf × Fin th.nf × Fin 10,
        (labellings (catEarsCtRep p.1 p.2.1 p.2.2)).card • V (catEarsCtRep p.1 p.2.1 p.2.2) := by
  classical
  set F := ((disGraphs th.nf 2).filter (fun Γ => ¬ Keep Γ)).filter
    (fun Γ => ∃ v f, Γ.g.kind v = .ctCurrent f 1 ∨ Γ.g.kind v = .ctQuark f 1) with hF
  have hcover : ∀ Γ ∈ F, ∃ p : Fin th.nf × Fin th.nf × Fin 10,
      Γ ∈ labellings (catEarsCtRep p.1 p.2.1 p.2.2) := fun Γ hΓ => mem_labellings_catEarsCtRep hΓ
  have hsplit : ∀ Γ ∈ F, V Γ = ∑ p : Fin th.nf × Fin th.nf × Fin 10,
      if Γ ∈ labellings (catEarsCtRep p.1 p.2.1 p.2.2) then V Γ else 0 := by
    intro Γ hΓ
    obtain ⟨p, hp⟩ := hcover Γ hΓ
    rw [Finset.sum_eq_single_of_mem p (Finset.mem_univ _) fun q _ hqp =>
      ite_eq_right_iff.mpr fun hq => (hqp (by
        obtain ⟨h1, h2, h3⟩ := eq_of_mem_labellings_catEarsCt hp hq
        exact Prod.ext h1 (Prod.ext h2 h3))).elim]
    exact (ite_eq_left_iff.mpr fun h => (h hp).elim).symm
  rw [Finset.sum_congr rfl hsplit, Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
    Finset.inter_eq_right.mpr (labellings_catEarsCtRep_subset p.1 p.2.1 p.2.2),
    Finset.sum_congr rfl (hconst p.1 p.2.1 p.2.2), Finset.sum_const]

/-- **[R.15a.3.E.h2s12c] The pre-integrand transport of a skeleton** (the `hpre` hypothesis of
[R.15a.3.E.h2s8a]–[R.15a.3.E.h2s8d], for all relabellings). -/
def RelabelPre {th : QCDTheory} (Γ₀ : CutGraph th.nf) : Prop :=
  ∀ (σV : Equiv.Perm (Fin Γ₀.g.nV)) (σH : Equiv.Perm (Fin Γ₀.g.nH)) (k : Kin th.nf), k.pdf = none →
    ∀ (R : MomentumRouting (Γ₀.relabel σV σH)) (η : ℝ) (ε : ℂ) (L : FullLoop Γ₀),
      preIntegrandD (Term.base k R) ⟨0, L, 0, true⟩ η (4 - 2 * ε) =
        preIntegrandD (Term.base k R.unrelabel) ⟨0, L, 0, true⟩ η (4 - 2 * ε)

/-- **[R.15a.3.E.h2s12d] Regrouping of the dim-reg values of the counterterm cat's ears**
(S3(c), B67): the counterterm part of the non-`Keep` `k = 2` sum of `evalD ∘ disExpr` equals
`∑_(f,g,family) |labellings| • value(skeleton)`. The six FG families use [R.15a.3.E.h2s10a]–
[R.15a.3.E.h2s10f]; each `catEarsCtQuark…Cut` family enters only through its pre-integrand
transport `RelabelPre` (identical-fermion sign at `f = g` open with the project lead, B67). -/
theorem sum_evalD_catEarsCt_eq_sum_labellings {th : QCDTheory} (D : DimReg)
    (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf) (i : StructFn) (x Q μ : ℝ) (ε : ℂ)
    (hLc : ∀ f g : Fin th.nf, RelabelPre (catEarsCtQuarkLeftCut f g))
    (hL'c : ∀ f g : Fin th.nf, RelabelPre (catEarsCtQuarkLeft'Cut f g))
    (hRc : ∀ f g : Fin th.nf, RelabelPre (catEarsCtQuarkRightCut f g))
    (hR'c : ∀ f g : Fin th.nf, RelabelPre (catEarsCtQuarkRight'Cut f g)) :
    ∑ Γ ∈ ((disGraphs th.nf 2).filter (fun Γ => ¬ Keep Γ)).filter
        (fun Γ => ∃ v f, Γ.g.kind v = .ctCurrent f 1 ∨ Γ.g.kind v = .ctQuark f 1),
        evalD D (disExpr th ct T Γ i x Q μ) ε =
      ∑ p : Fin th.nf × Fin th.nf × Fin 10, (labellings (catEarsCtRep p.1 p.2.1 p.2.2)).card •
        evalD D (disExpr th ct T (catEarsCtRep p.1 p.2.1 p.2.2) i x Q μ) ε := by
  refine sum_catEarsCt_eq_sum_labellings (fun Γ => evalD D (disExpr th ct T Γ i x Q μ) ε) ?_
  intro f g c
  match c with
  | 0 => exact (evalD_disExpr_catEarsCtCurrentLeftFG_labellings D ct T f g i x Q μ ε).1
  | 1 => exact (evalD_disExpr_catEarsCtCurrentRightFG_labellings D ct T f g i x Q μ ε).1
  | 2 => exact (evalD_disExpr_catEarsCtQuarkLeftFG_labellings D ct T f g i x Q μ ε).1
  | 3 => exact (evalD_disExpr_catEarsCtQuarkLeft'FG_labellings D ct T f g i x Q μ ε).1
  | 4 => exact (evalD_disExpr_catEarsCtQuarkRightFG_labellings D ct T f g i x Q μ ε).1
  | 5 => exact (evalD_disExpr_catEarsCtQuarkRight'FG_labellings D ct T f g i x Q μ ε).1
  | 6 => exact (eq_and_sum_labellings_of_relabel (fun Γ => evalD D (disExpr th ct T Γ i x Q μ) ε)
      fun σV σH => evalD_disExpr_catEarsCtQuarkLeftCut_relabel_eq D ct T f g σV σH
        (hLc f g σV σH) i x Q μ ε).1
  | 7 => exact (eq_and_sum_labellings_of_relabel (fun Γ => evalD D (disExpr th ct T Γ i x Q μ) ε)
      fun σV σH => evalD_disExpr_catEarsCtQuarkLeft'Cut_relabel_eq D ct T f g σV σH
        (hL'c f g σV σH) i x Q μ ε).1
  | 8 => exact (eq_and_sum_labellings_of_relabel (fun Γ => evalD D (disExpr th ct T Γ i x Q μ) ε)
      fun σV σH => evalD_disExpr_catEarsCtQuarkRightCut_relabel_eq D ct T f g σV σH
        (hRc f g σV σH) i x Q μ ε).1
  | 9 => exact (eq_and_sum_labellings_of_relabel (fun Γ => evalD D (disExpr th ct T Γ i x Q μ) ε)
      fun σV σH => evalD_disExpr_catEarsCtQuarkRight'Cut_relabel_eq D ct T f g σV σH
        (hR'c f g σV σH) i x Q μ ε).1

/-- **[R.15a.3.E.h2s13] Each cat's-ears counterterm skeleton has `nV! · nH!` labellings** (no
nontrivial automorphism; B62 h8 weights; also at `f = g`). -/
theorem card_labellings_catEarsCtRep (f g : Fin nf) (c : Fin 10) :
    (labellings (catEarsCtRep f g c)).card =
      Nat.factorial (catEarsCtRep f g c).g.nV * Nat.factorial (catEarsCtRep f g c).g.nH := by
  apply card_labellings_of_rigid_incidence
  · match c with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 =>
      intro v w; fin_cases v <;> fin_cases w <;> simp [catEarsCtRep]
  · match c with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 =>
      intro a b; fin_cases a <;> fin_cases b <;> simp [catEarsCtRep]

/-- **[R.15a.3.E.h2s13a] With the label factor `1/(nV! nH!)` of the evaluator, each labelling
class of a cat's-ears counterterm skeleton counts once** (B62 h8). -/
theorem card_labellings_catEarsCtRep_mul_label (f g : Fin nf) (c : Fin 10) :
    ((labellings (catEarsCtRep f g c)).card : ℂ) *
      (1 / ((Nat.factorial (catEarsCtRep f g c).g.nV : ℂ) *
        (Nat.factorial (catEarsCtRep f g c).g.nH : ℂ))) = 1 := by
  rw [card_labellings_catEarsCtRep]
  push_cast
  have h1 : (Nat.factorial (catEarsCtRep f g c).g.nV : ℂ) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero _
  have h2 : (Nat.factorial (catEarsCtRep f g c).g.nH : ℂ) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero _
  field_simp

end DISFact.CtGraphs
