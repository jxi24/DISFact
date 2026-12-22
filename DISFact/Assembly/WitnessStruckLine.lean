import DISFact.Assembly.WitnessQuarkCuts

/-!
# The struck-line self-energy: only the real cut survives [P5.V.d2] (B93)

In the ordering `QuarkLineOrder.struck` the self-energy sits on the line between the two photon
vertices. Both virtual cuts put an uncut quark line on the momentum of the cut quark line, so
their terms are on-shell insertions [GE.E27b] and are amputated in four and in `d` dimensions
(B33 (a)). No virtual cut is left against the final-state collinear singularity of the real
cut; see `NOTES/blockers/B93.md`.
-/

namespace DISFact

variable {nf : ℕ}

namespace HasQuarkOrder

variable {G : FGraph nf} {f : Fin nf} {o : QuarkLineOrder} {T p q x y : Fin G.nV}

/-- **[P5.V.d2]** The photon momentum `q` along one step of the quark line into a quark-gluon
vertex: as `loopCoeff_step`, without a source. -/
theorem qCoeff_step (H : HasQuarkOrder G f o T p q x y) {s : Fin G.nV → Bool}
    (R : GE.MomentumRouting (⟨G, s⟩ : CutGraph nf)) {h0 h1 : Fin G.nH}
    (hh : G.vtx (G.pair h0) = G.vtx h1) (f0 : G.field h0 = .quark f)
    (f1 : G.field h1 = .quark f) (hk : G.kind (G.vtx h1) = .qqg f) {g : Fin G.nH}
    (hg : G.vtx g = G.vtx h1) (fg : G.field g = .gluon) :
    R.qCoeff h1 = R.qCoeff h0 - R.qCoeff g := by
  classical
  have L := H.verts
  have fp : G.field (G.pair h0) = .antiquark f := by rw [L.wf.dual, f0]; rfl
  have hc : ∑ h ∈ G.halfEdgesAt (G.vtx h1), R.qCoeff h = 0 := by
    refine (R.cons_q (G.vtx h1)).trans ?_
    simp [GE.qSource, hk]
  have hset : G.halfEdgesAt (G.vtx h1) = {h1, G.pair h0, g} := by
    ext h
    simp only [FGraph.halfEdgesAt, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hv
      rcases L.species h with ⟨g', e⟩ | ⟨g', e⟩ | e
      · have := L.flav h h1 g' f hv (Or.inl e) (Or.inl f1)
        exact Or.inl (L.uniq _ _ hv (by rw [e, f1, this]))
      · have := L.flav h h1 g' f hv (Or.inr e) (Or.inl f1)
        exact Or.inr (Or.inl (L.uniq _ _ (hv.trans hh.symm) (by rw [e, fp, this])))
      · exact Or.inr (Or.inr (L.uniq _ _ (hv.trans hg.symm) (e.trans fg.symm)))
    · rintro (rfl | rfl | rfl)
      exacts [rfl, hh, hg]
  have n1 : h1 ≠ G.pair h0 := fun e => by rw [e, fp] at f1; cases f1
  have n2 : h1 ≠ g := fun e => by rw [e, fg] at f1; cases f1
  have n3 : G.pair h0 ≠ g := fun e => by rw [e, fg] at fp; cases fp
  rw [hset, Finset.sum_insert (by simp [n1, n2]), Finset.sum_pair n3] at hc
  have hp : R.qCoeff (G.pair h0) = -R.qCoeff h0 := R.pair_q h0
  rw [hp] at hc
  linarith

/-- **[P5.V.d2] Virtual cuts of the struck-line self-energy are on-shell insertions:** when `p` and
`q` lie on the same side, the quark lines `x → p` and `q → y` carry the same momentum, one is cut
and the other is not. -/
theorem onShellInsertion_of_struck (H : HasQuarkOrder G f .struck T p q x y)
    {s : Fin G.nV → Bool} (hpq : s p = s q) (hx : s x = true) (hy : s y = false)
    (t : GE.Term (⟨G, s⟩ : CutGraph nf)) : GE.onShellInsertion t = true := by
  classical
  have L := H.verts
  obtain ⟨g, hg, fg, hg'⟩ := H.gluon
  have fg' : G.field (G.pair g) = .gluon := by rw [L.wf.dual, fg]; rfl
  have hch := H.chain
  simp only [QuarkLineOrder.word, List.cons_append, List.nil_append, List.isChain_cons_cons,
    List.isChain_singleton, and_true] at hch
  obtain ⟨-, ⟨a, a1, a2, a3⟩, ⟨b, b1, b2, b3⟩, ⟨c, c1, c2, c3⟩, -⟩ := hch
  have eL : ∀ j, t.route.loopCoeff a j = t.route.loopCoeff c j := fun j => by
    have e1 := H.loopCoeff_step t.route j (a3.trans b1.symm) a2 b2
    have e2 := H.loopCoeff_step t.route j (b3.trans c1.symm) b2 c2
    obtain ⟨s1, s2, -⟩ := H.sum_gluon t.route j hg fg hg'
    rw [b1, s1] at e1
    rw [c1, s2] at e2
    omega
  have eQ : t.route.qCoeff a = t.route.qCoeff c := by
    have e1 := H.qCoeff_step t.route (a3.trans b1.symm) a2 b2 (by rw [b1]; exact H.kp)
      (hg.trans b1.symm) fg
    have e2 := H.qCoeff_step t.route (b3.trans c1.symm) b2 c2 (by rw [c1]; exact H.kq)
      (hg'.trans c1.symm) fg'
    have e3 : t.route.qCoeff (G.pair g) = -t.route.qCoeff g := t.route.pair_q g
    rw [e3] at e2
    omega
  have key : ∀ h h' : Fin G.nH, GE.Canon.isCut (⟨G, s⟩ : CutGraph nf) h = false →
      GE.Canon.isCut (⟨G, s⟩ : CutGraph nf) h' = true → G.kind (G.vtx h) ≠ .target →
      G.kind (G.vtx (G.pair h)) ≠ .target → G.field h = .quark f → G.field h' = .quark f →
      (∀ j, t.route.loopCoeff h j = t.route.loopCoeff h' j) →
      t.route.qCoeff h = t.route.qCoeff h' → GE.onShellInsertion t = true := by
    intro h h' k1 k2 k3 k4 k5 k6 k7 k8
    unfold GE.onShellInsertion
    rw [List.any_eq_true]
    refine ⟨h, List.mem_finRange _, ?_⟩
    simp only [Bool.and_eq_true, List.any_eq_true]
    refine ⟨⟨⟨⟨by simp [k1], by simpa using k3⟩, by simpa using k4⟩, by simp [k5]⟩,
      h', List.mem_finRange _, ⟨k2, by simp [k6]⟩, ?_⟩
    simp [k7, k8]
  have ka : G.kind (G.vtx a) ≠ .target := by rw [a1, H.kx]; simp
  have ka' : G.kind (G.vtx (G.pair a)) ≠ .target := by rw [a3, H.kp]; simp
  have kc : G.kind (G.vtx c) ≠ .target := by rw [c1, H.kq]; simp
  have kc' : G.kind (G.vtx (G.pair c)) ≠ .target := by rw [c3, H.ky]; simp
  cases hp : s p
  · have hq : s q = false := hpq ▸ hp
    exact key c a (by simp [GE.Canon.isCut, c1, c3, hq, hy])
      (by simp [GE.Canon.isCut, a1, a3, hx, hp, H.kx, H.kp]) kc kc' c2 a2
      (fun j => (eL j).symm) eQ.symm
  · have hq : s q = true := hpq ▸ hp
    exact key a c (by simp [GE.Canon.isCut, a1, a3, hx, hp])
      (by simp [GE.Canon.isCut, c1, c3, hq, hy, H.kq, H.ky]) ka ka' a2 c2 eL eQ

/-- **[P5.V.d2]** The virtual cuts of the struck-line self-energy have no supported term. The zero
is the amputation convention of the evaluator (Q-G1, B33 (a)), not a zero of the diagram's
integrand. -/
theorem supportedTerms_eq_empty_of_struck (H : HasQuarkOrder G f .struck T p q x y)
    {s : Fin G.nV → Bool} (hpq : s p = s q) (hx : s x = true) (hy : s y = false)
    (e : GE.GraphExpr (⟨G, s⟩ : CutGraph nf)) : spacelikeWitnessSupportedTerms f e = ∅ := by
  classical
  refine Finset.filter_eq_empty_iff.mpr fun t _ h => ?_
  rw [H.onShellInsertion_of_struck hpq hx hy t] at h
  exact Bool.noConfusion h.1

end HasQuarkOrder

end DISFact
