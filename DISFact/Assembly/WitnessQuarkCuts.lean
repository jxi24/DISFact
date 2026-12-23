import DISFact.Assembly.WitnessQuarkOrder

/-!
# Routing, hard loop, UV subtractions and cuts of the six quark-line orderings [P5.V.d2]

For an order-two witness graph with quark-line ordering `HasQuarkOrder` and any routing `R`:

* `HasQuarkOrder.loopCoeff_cases`: with `A` the coefficients of the target's quark line and `K`
  those of the gluon, every line carries `±A`, `±K` or `±(A − K)`;
* `HasQuarkOrder.loops_eq_two`, `HasQuarkOrder.hardDirs_eq_singleton`: two loops, one hard direction
  (for every cut: the virtual and the real cuts share it);
* `HasQuarkOrder.uvSubsOf_eq_nil_of_gluon_cut`: a cut through the gluon line has no `uvSub` entry;
* `HasQuarkOrder.cut_sides`: the possible sides of the vertices in a cut that supports the witness;
* `dimRegContinuity_spacelikeWitness_le_two_of_orders`: assembly for `k ≤ 2`.
-/

namespace DISFact

open Filter MeasureTheory Set Topology

variable {nf : ℕ}

namespace HasQuarkOrder

variable {G : FGraph nf} {f : Fin nf} {o : QuarkLineOrder} {T p q x y : Fin G.nV}

/-- **[P5.V.d2]** The momentum conservation of a routing along one step of the quark line: at a
vertex `b` off the target, the outgoing quark coefficient is the incoming one minus the sum over
the gluon half-edges at `b`. -/
theorem loopCoeff_step (H : HasQuarkOrder G f o T p q x y) {s : Fin G.nV → Bool}
    (R : GE.MomentumRouting (⟨G, s⟩ : CutGraph nf)) (j : Fin G.loops) {h0 h1 : Fin G.nH}
    (hh : G.vtx (G.pair h0) = G.vtx h1) (f0 : G.field h0 = .quark f)
    (f1 : G.field h1 = .quark f) :
    R.loopCoeff h1 j = R.loopCoeff h0 j -
      ∑ h ∈ (G.halfEdgesAt (G.vtx h1)).filter (fun h => G.field h = .gluon),
        R.loopCoeff h j := by
  classical
  have L := H.verts
  have fp : G.field (G.pair h0) = .antiquark f := by rw [L.wf.dual, f0]; rfl
  have hc : ∑ h ∈ G.halfEdgesAt (G.vtx h1), R.loopCoeff h j = 0 := by
    have := congrFun (R.cons_loop (G.vtx h1)) j
    rw [Finset.sum_apply] at this
    exact this
  have hrest : (G.halfEdgesAt (G.vtx h1)).filter (fun h => ¬ G.field h = .gluon) =
      {h1, G.pair h0} := by
    ext h
    simp only [FGraph.halfEdgesAt, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hv, hg⟩
      rcases L.species h with ⟨g, e⟩ | ⟨g, e⟩ | e
      · left
        have := L.flav h h1 g f hv (Or.inl e) (Or.inl f1)
        exact L.uniq _ _ hv (by rw [e, f1, this])
      · right
        have := L.flav h h1 g f hv (Or.inr e) (Or.inl f1)
        exact L.uniq _ _ (hv.trans hh.symm) (by rw [e, fp, this])
      · exact absurd e hg
    · rintro (rfl | rfl)
      · exact ⟨rfl, by rw [f1]; simp⟩
      · exact ⟨hh, by rw [fp]; simp⟩
  have hne : h1 ≠ G.pair h0 := fun e => by rw [e, fp] at f1; cases f1
  rw [← Finset.sum_filter_add_sum_filter_not _ (fun h => G.field h = .gluon), hrest,
    Finset.sum_pair hne] at hc
  have hp : R.loopCoeff (G.pair h0) j = -R.loopCoeff h0 j := congrFun (R.pair_loop h0) j
  rw [hp] at hc
  linarith

/-- **[P5.V.d2]** The gluon half-edges at a vertex: `g` at `p`, its partner at `q`, none at the
photon vertices. -/
theorem sum_gluon (H : HasQuarkOrder G f o T p q x y) {s : Fin G.nV → Bool}
    (R : GE.MomentumRouting (⟨G, s⟩ : CutGraph nf)) (j : Fin G.loops) {g : Fin G.nH}
    (hg : G.vtx g = p) (fg : G.field g = .gluon) (hg' : G.vtx (G.pair g) = q) :
    (∑ h ∈ (G.halfEdgesAt p).filter (fun h => G.field h = .gluon), R.loopCoeff h j =
        R.loopCoeff g j) ∧
      (∑ h ∈ (G.halfEdgesAt q).filter (fun h => G.field h = .gluon), R.loopCoeff h j =
        -R.loopCoeff g j) ∧
      (∑ h ∈ (G.halfEdgesAt x).filter (fun h => G.field h = .gluon), R.loopCoeff h j = 0) ∧
      ∑ h ∈ (G.halfEdgesAt y).filter (fun h => G.field h = .gluon), R.loopCoeff h j = 0 := by
  classical
  have L := H.verts
  have fg' : G.field (G.pair g) = .gluon := by rw [L.wf.dual, fg]; rfl
  have one : ∀ h0, G.field h0 = .gluon →
      (G.halfEdgesAt (G.vtx h0)).filter (fun h => G.field h = .gluon) = {h0} := by
    intro h0 e
    ext h
    simp only [FGraph.halfEdgesAt, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton]
    exact ⟨fun ⟨a, b⟩ => L.uniq _ _ a (b.trans e.symm), fun a => by rw [a]; exact ⟨rfl, e⟩⟩
  have hn := L.nodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    not_false_eq_true, List.nodup_nil, and_true] at hn
  have none' : ∀ w, w ≠ p → w ≠ q →
      (G.halfEdgesAt w).filter (fun h => G.field h = .gluon) = ∅ := by
    intro w h1 h2
    refine Finset.filter_eq_empty_iff.mpr fun h hh e => ?_
    have hw : G.vtx h = w := by simpa [FGraph.halfEdgesAt] using hh
    rcases L.gluon h e with a | a
    · exact h1 (hw.symm.trans a)
    · exact h2 (hw.symm.trans a)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← hg, one g fg, Finset.sum_singleton]
  · rw [← hg', one _ fg', Finset.sum_singleton]
    exact congrFun (R.pair_loop g) j
  · rw [none' x (by tauto) (by tauto), Finset.sum_empty]
  · rw [none' y (by tauto) (by tauto), Finset.sum_empty]

/-- **[P5.V.d2] Routing of the six orderings:** with `h₀` the target's quark leg and `g` the gluon
half-edge at `p`, the coefficients of every line are, up to orientation, those of `h₀` (outside
the gluon's span), of `g`, or their difference (under the gluon). The target half-edges carry
`± h₀`. -/
theorem loopCoeff_cases (H : HasQuarkOrder G f o T p q x y) {s : Fin G.nV → Bool}
    (R : GE.MomentumRouting (⟨G, s⟩ : CutGraph nf)) {h0 g : Fin G.nH} (hv0 : G.vtx h0 = T)
    (f0 : G.field h0 = .quark f) (hg : G.vtx g = p) (fg : G.field g = .gluon)
    (hg' : G.vtx (G.pair g) = q) :
    (∀ h, G.vtx h = T → R.loopCoeff h = R.loopCoeff h0 ∨ R.loopCoeff h = -R.loopCoeff h0) ∧
    ∀ h, R.loopCoeff h = R.loopCoeff h0 ∨ R.loopCoeff h = -R.loopCoeff h0 ∨
      R.loopCoeff h = R.loopCoeff g ∨ R.loopCoeff h = -R.loopCoeff g ∨
      R.loopCoeff h = R.loopCoeff h0 - R.loopCoeff g ∨
      R.loopCoeff h = -(R.loopCoeff h0 - R.loopCoeff g) := by
  classical
  have L := H.verts
  have hS := fun j => H.sum_gluon R j hg fg hg'
  -- `Z w c`: the quark half-edge at `w` has flavour `f` and coefficients `c`
  let Z : Fin G.nV → (Fin G.loops → ℤ) → Prop := fun w c =>
    ∃ h, G.vtx h = w ∧ G.field h = .quark f ∧ R.loopCoeff h = c
  have step : ∀ a b c, QuarkStep G f a b → Z a c → b ≠ T → ∀ d : Fin G.loops → ℤ,
      (∀ j, ∑ h ∈ (G.halfEdgesAt b).filter (fun h => G.field h = .gluon), R.loopCoeff h j = d j) →
      Z b (c - d) := by
    rintro a b c ⟨h, h1, h2, h3⟩ ⟨h', a1, a2, a3⟩ hb d hd
    have hh' : h = h' := L.uniq _ _ (h1.trans a1.symm) (h2.trans a2.symm)
    subst hh'
    obtain ⟨k, g', k1, k2⟩ := L.out b
    have kf : G.field k = .quark f := by
      have := L.flav k (G.pair h) g' f (k1.trans h3.symm) (Or.inl k2)
        (Or.inr (by rw [L.wf.dual, h2]; rfl))
      rw [k2, this]
    refine ⟨k, k1, kf, funext fun j => ?_⟩
    rw [H.loopCoeff_step R j (h3.trans k1.symm) h2 kf, k1, hd j, a3]
    rfl
  have ZT : Z T (R.loopCoeff h0) := ⟨h0, hv0, f0, rfl⟩
  have hn := L.nodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    not_false_eq_true, List.nodup_nil, and_true] at hn
  obtain ⟨⟨nTp, nTq, nTx, nTy⟩, -⟩ := hn
  have sp := fun a c h hz => step a p c h hz (Ne.symm nTp) (R.loopCoeff g) fun j => (hS j).1
  have sq := fun a c h hz => step a q c h hz (Ne.symm nTq) (-R.loopCoeff g) fun j => (hS j).2.1
  have sx := fun a c h hz => step a x c h hz (Ne.symm nTx) 0 fun j => (hS j).2.2.1
  have sy := fun a c h hz => step a y c h hz (Ne.symm nTy) 0 fun j => (hS j).2.2.2
  have hch := H.chain
  have all : ∃ a b : Fin G.nV, (∀ w, Z w (R.loopCoeff h0) ∨ Z w (R.loopCoeff h0 - R.loopCoeff g)) ∧
      QuarkStep G f a T ∧ Z a (R.loopCoeff h0) ∧ b = b := by
    have e1 : R.loopCoeff h0 - R.loopCoeff g - -R.loopCoeff g = R.loopCoeff h0 := by abel
    cases o <;>
      simp only [QuarkLineOrder.word, List.cons_append, List.nil_append, List.isChain_cons_cons,
        List.isChain_singleton, and_true] at hch <;>
      obtain ⟨c1, c2, c3, c4, c5⟩ := hch
    · have z1 := sp _ _ c1 ZT
      have z2 := sq _ _ c2 z1
      have z3 := sx _ _ c3 z2
      have z4 := sy _ _ c4 z3
      simp only [e1, sub_zero] at z1 z2 z3 z4
      exact ⟨_, T, fun w => by rcases L.cover w with rfl | rfl | rfl | rfl | rfl <;>
          first | (left; assumption) | (right; assumption),
        c5, z4, rfl⟩
    · have z1 := sp _ _ c1 ZT
      have z2 := sx _ _ c2 z1
      rw [sub_zero] at z2
      have z3 := sq _ _ c3 z2
      have z4 := sy _ _ c4 z3
      simp only [e1, sub_zero] at z1 z2 z3 z4
      exact ⟨_, T, fun w => by rcases L.cover w with rfl | rfl | rfl | rfl | rfl <;>
          first | (left; assumption) | (right; assumption),
        c5, z4, rfl⟩
    · have z1 := sp _ _ c1 ZT
      have z2 := sx _ _ c2 z1
      rw [sub_zero] at z2
      have z3 := sy _ _ c3 z2
      rw [sub_zero] at z3
      have z4 := sq _ _ c4 z3
      simp only [e1] at z4
      exact ⟨_, T, fun w => by rcases L.cover w with rfl | rfl | rfl | rfl | rfl <;>
          first | (left; assumption) | (right; assumption),
        c5, z4, rfl⟩
    · have z1 := sx _ _ c1 ZT
      rw [sub_zero] at z1
      have z2 := sp _ _ c2 z1
      have z3 := sq _ _ c3 z2
      have z4 := sy _ _ c4 z3
      simp only [e1, sub_zero] at z1 z2 z3 z4
      exact ⟨_, T, fun w => by rcases L.cover w with rfl | rfl | rfl | rfl | rfl <;>
          first | (left; assumption) | (right; assumption),
        c5, z4, rfl⟩
    · have z1 := sx _ _ c1 ZT
      rw [sub_zero] at z1
      have z2 := sp _ _ c2 z1
      have z3 := sy _ _ c3 z2
      rw [sub_zero] at z3
      have z4 := sq _ _ c4 z3
      simp only [e1] at z4
      exact ⟨_, T, fun w => by rcases L.cover w with rfl | rfl | rfl | rfl | rfl <;>
          first | (left; assumption) | (right; assumption),
        c5, z4, rfl⟩
    · have z1 := sx _ _ c1 ZT
      rw [sub_zero] at z1
      have z2 := sy _ _ c2 z1
      rw [sub_zero] at z2
      have z3 := sp _ _ c3 z2
      have z4 := sq _ _ c4 z3
      simp only [e1] at z4
      exact ⟨_, T, fun w => by rcases L.cover w with rfl | rfl | rfl | rfl | rfl <;>
          first | (left; assumption) | (right; assumption),
        c5, z4, rfl⟩
  obtain ⟨a, -, hall, hstep, hZa, -⟩ := all
  have hquark : ∀ h, (∃ g', G.field h = .quark g') → R.loopCoeff h = R.loopCoeff h0 ∨
      R.loopCoeff h = R.loopCoeff h0 - R.loopCoeff g := by
    rintro h ⟨g', e⟩
    rcases hall (G.vtx h) with ⟨k, k1, k2, k3⟩ | ⟨k, k1, k2, k3⟩ <;>
    · have := L.flav h k g' f k1.symm (Or.inl e) (Or.inl k2)
      have hk : h = k := L.uniq _ _ k1.symm (by rw [e, k2, this])
      rw [hk, k3]; tauto
  have hpair : ∀ h, R.loopCoeff h = -R.loopCoeff (G.pair h) := fun h => by
    have : R.loopCoeff (G.pair h) = -R.loopCoeff h := R.pair_loop h
    rw [this, neg_neg]
  constructor
  · intro h hh
    rcases L.species h with ⟨g', e⟩ | ⟨g', e⟩ | e
    · left
      have := L.flav h h0 g' f (hh.trans hv0.symm) (Or.inl e) (Or.inl f0)
      rw [L.uniq h h0 (hh.trans hv0.symm) (by rw [e, f0, this])]
    · right
      obtain ⟨k, k1, k2, k3⟩ := hstep
      obtain ⟨k', a1, a2, a3⟩ := hZa
      have ek : k = k' := L.uniq _ _ (k1.trans a1.symm) (k2.trans a2.symm)
      have fk : G.field (G.pair k) = .antiquark f := by rw [L.wf.dual, k2]; rfl
      have := L.flav h (G.pair k) g' f (hh.trans k3.symm) (Or.inr e) (Or.inr fk)
      have hk : h = G.pair k := L.uniq _ _ (hh.trans k3.symm) (by rw [e, fk, this])
      rw [hpair h, hk, G.pair_invol, ek, a3]
    · rcases L.gluon h e with r | r
      · exact absurd (hh.symm.trans r) nTp
      · exact absurd (hh.symm.trans r) nTq
  · intro h
    rcases L.species h with e | ⟨g', e⟩ | e
    · rcases hquark h e with r | r <;> tauto
    · have := hquark (G.pair h) ⟨g', by rw [L.wf.dual, e]; rfl⟩
      rw [hpair h]
      rcases this with r | r <;> rw [r] <;> tauto
    · rcases L.gluon h e with r | r
      · rw [L.uniq h g (r.trans hg.symm) (e.trans fg.symm)]; tauto
      · have : h = G.pair g := L.uniq _ _ (r.trans hg'.symm)
          (by rw [e, L.wf.dual, fg]; rfl)
        rw [hpair h, this, G.pair_invol]; tauto

/-- **[P5.V.d2]** The target's quark leg and the gluon half-edge at `p`. -/
theorem exists_legs (H : HasQuarkOrder G f o T p q x y) : ∃ h0 g : Fin G.nH, G.vtx h0 = T ∧
    G.field h0 = .quark f ∧ G.vtx g = p ∧ G.field g = .gluon ∧ G.vtx (G.pair g) = q := by
  obtain ⟨g, h1, h2, h3⟩ := H.gluon
  have hch := H.chain
  have : ∃ b, QuarkStep G f T b := by
    cases o <;> simp only [QuarkLineOrder.word, List.cons_append, List.isChain_cons_cons] at hch <;>
      exact ⟨_, hch.1⟩
  obtain ⟨b, h0, a1, a2, -⟩ := this
  exact ⟨h0, g, a1, a2, h1, h2, h3⟩

/-- **[P5.V.d2] No UV subtraction on the real cuts:** if the gluon line is cut, [GE.19a]
`uvSubsOf` is empty for every routing. A `uvSub` loop has zero coefficients on the target lines
and on the cut gluon, hence on every line (`loopCoeff_cases`), against its coordinate line. -/
theorem uvSubsOf_eq_nil_of_gluon_cut (H : HasQuarkOrder G f o T p q x y)
    {s : Fin G.nV → Bool} (hs : s p ≠ s q)
    (R : GE.MomentumRouting (⟨G, s⟩ : CutGraph nf)) : GE.uvSubsOf R = [] := by
  classical
  obtain ⟨h0, g, hv0, f0, hg, fg, hg'⟩ := H.exists_legs
  obtain ⟨-, hall⟩ := H.loopCoeff_cases R hv0 f0 hg fg hg'
  unfold GE.uvSubsOf
  rw [List.filterMap_eq_nil_iff]
  intro j _
  dsimp only
  split
  · rfl
  rename_i hn
  exfalso
  simp only [Bool.or_eq_true, not_or, Bool.not_eq_true, List.any_eq_false, List.mem_filter,
    List.mem_finRange, true_and, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq,
    and_imp] at hn
  obtain ⟨hnT, hnC⟩ := hn
  have hpj : ∀ h, R.loopCoeff (G.pair h) j = -R.loopCoeff h j := fun h =>
    congrFun (R.pair_loop h) j
  have hlt : ∀ h, h < G.pair h ∨ G.pair h < h := fun h =>
    lt_or_gt_of_ne (fun e => H.verts.wf.no_external h e.symm)
  have zT : R.loopCoeff h0 j = 0 := by
    by_contra hc
    rcases hlt h0 with hl | hl
    · have := hnT h0 hl hc
      simp [hv0, H.verts.kT] at this
    · have := hnT (G.pair h0) (by simpa [G.pair_invol] using hl) (by rw [hpj]; omega)
      simp [G.pair_invol, hv0, H.verts.kT] at this
  have zg : R.loopCoeff g j = 0 := by
    by_contra hc
    rcases hlt g with hl | hl
    · have := hnC g hl hc
      simp [GE.Canon.isCut, hg, hg', H.kp, H.kq, hs] at this
    · have := hnC (G.pair g) (by simpa [G.pair_invol] using hl) (by rw [hpj]; omega)
      simp [GE.Canon.isCut, G.pair_invol, hg, hg', H.kp, H.kq, Ne.symm hs] at this
  have h1 : R.loopCoeff (R.coord j) j = 1 := by rw [R.coord_loop j]; simp
  rcases hall (R.coord j) with r | r | r | r | r | r <;> rw [r] at h1 <;>
    simp [zT, zg] at h1

/-- **[P5.V.d2]** A graph with one of the six orderings has two loops. -/
theorem loops_eq_two (H : HasQuarkOrder G f o T p q x y) : G.loops = 2 := by
  classical
  have L := H.verts
  obtain ⟨g, hg, fg, hg'⟩ := H.gluon
  have hV : G.nV = 5 := by
    have h1 : (Finset.univ : Finset (Fin G.nV)) = [T, p, q, x, y].toFinset := by
      ext w; simpa using L.cover w
    have := congrArg Finset.card h1
    rw [Finset.card_univ, Fintype.card_fin, List.toFinset_card_of_nodup L.nodup] at this
    simpa using this
  have hcard : ∀ P : FieldKind nf → Prop, ∀ [DecidablePred P],
      (∀ w, ∃ h, G.vtx h = w ∧ P (G.field h)) →
      (∀ h h', G.vtx h = G.vtx h' → P (G.field h) → P (G.field h') → h = h') →
      (Finset.univ.filter fun h => P (G.field h)).card = 5 := by
    intro P _ h1 h2
    rw [← hV, ← Fintype.card_fin G.nV, ← Finset.card_univ]
    refine Finset.card_bij (fun h _ => G.vtx h) (fun _ _ => Finset.mem_univ _) ?_ ?_
    · intro a ha b hb e
      exact h2 a b e (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2
    · intro w _
      obtain ⟨h, a, b⟩ := h1 w
      exact ⟨h, Finset.mem_filter.mpr ⟨Finset.mem_univ _, b⟩, a⟩
  have cQ := hcard (fun φ => ∃ g, φ = .quark g)
    (fun w => by obtain ⟨h, g, a, b⟩ := L.out w; exact ⟨h, a, g, b⟩)
    (fun h h' e ⟨a, ha⟩ ⟨b, hb⟩ => L.uniq _ _ e
      (by rw [ha, hb, L.flav h h' a b e (Or.inl ha) (Or.inl hb)]))
  have cA := hcard (fun φ => ∃ g, φ = .antiquark g)
    (fun w => by obtain ⟨h, g, a, b⟩ := L.inn w; exact ⟨h, a, g, b⟩)
    (fun h h' e ⟨a, ha⟩ ⟨b, hb⟩ => L.uniq _ _ e
      (by rw [ha, hb, L.flav h h' a b e (Or.inr ha) (Or.inr hb)]))
  have fg' : G.field (G.pair g) = .gluon := by rw [L.wf.dual, fg]; rfl
  have cG : (Finset.univ.filter fun h => G.field h = .gluon).card = 2 := by
    rw [← Finset.card_pair (L.wf.no_external g).symm]
    congr 1
    ext h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · intro e
      rcases L.gluon h e with r | r
      · exact Or.inl (L.uniq _ _ (r.trans hg.symm) (e.trans fg.symm))
      · exact Or.inr (L.uniq _ _ (r.trans hg'.symm) (e.trans fg'.symm))
    · rintro (rfl | rfl) <;> assumption
  have hH : G.nH = 12 := by
    have hu : (Finset.univ : Finset (Fin G.nH)) =
        ((Finset.univ.filter fun h => ∃ g, G.field h = .quark g) ∪
          (Finset.univ.filter fun h => ∃ g, G.field h = .antiquark g)) ∪
          (Finset.univ.filter fun h => G.field h = .gluon) := by
      ext h
      have := L.species h
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, true_iff]
      tauto
    have := congrArg Finset.card hu
    rw [Finset.card_union_of_disjoint, Finset.card_union_of_disjoint, cQ, cA, cG,
      Finset.card_univ, Fintype.card_fin] at this
    · exact this
    · rw [Finset.disjoint_filter]; rintro h - ⟨a, ha⟩ ⟨b, hb⟩; rw [ha] at hb; cases hb
    · rw [Finset.disjoint_left]
      intro h h1 h2
      have e := (Finset.mem_filter.mp h2).2
      simp [e] at h1
  unfold FGraph.loops
  rw [hV, hH]

end HasQuarkOrder

/-- **[P5.V.d2]** Two loops whose unit vectors are among `±A, ±K, ±(A − K)`: exactly one of the
candidate hard directions [GE.E27d] annihilates `A`. -/
theorem hardDirs_two_loops {n : ℕ} (hn : n = 2) (A K : Fin n → ℤ)
    (hc : ∀ j : Fin n, Pi.single j 1 = A ∨ Pi.single j 1 = -A ∨ Pi.single j 1 = K ∨
      Pi.single j 1 = -K ∨ Pi.single j 1 = A - K ∨ Pi.single j 1 = -(A - K)) :
    ∃ c : Fin n → ℤ, ((List.finRange n).map (fun j => (Pi.single j 1 : Fin n → ℤ)) ++
      (List.finRange n).flatMap fun j => ((List.finRange n).filter fun k => decide (j < k)).flatMap
        fun k => [Pi.single j 1 - Pi.single k 1, Pi.single j 1 + Pi.single k 1]).filter
          (fun c => decide (∑ k, A k * c k = 0)) = [c] := by
  subst hn
  have h0 := hc 0
  have h1 := hc 1
  simp only [funext_iff, Fin.forall_fin_two, Pi.neg_apply, Pi.sub_apply, Pi.single_eq_same] at h0 h1
  simp only [ne_eq, one_ne_zero, zero_ne_one, not_false_eq_true, Pi.single_eq_of_ne] at h0 h1
  have hA : (A 0 = 1 ∧ A 1 = 0) ∨ (A 0 = -1 ∧ A 1 = 0) ∨ (A 0 = 0 ∧ A 1 = 1) ∨
      (A 0 = 0 ∧ A 1 = -1) ∨ (A 0 = 1 ∧ A 1 = 1) ∨ (A 0 = 1 ∧ A 1 = -1) ∨
      (A 0 = -1 ∧ A 1 = 1) ∨ (A 0 = -1 ∧ A 1 = -1) := by
    rcases h0 with h0 | h0 | h0 | h0 | h0 | h0 <;> rcases h1 with h1 | h1 | h1 | h1 | h1 | h1 <;>
      omega
  have hl : List.finRange 2 = [0, 1] := by decide
  simp only [hl, Fin.sum_univ_two]
  rcases hA with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ <;>
    simp [a, b, List.filter_cons]

namespace HasQuarkOrder

variable {G : FGraph nf} {f : Fin nf} {o : QuarkLineOrder} {T p q x y : Fin G.nV}

/-- **[P5.V.d2] One hard direction:** for every routing and every cut of a graph with one of the
six orderings, exactly one candidate direction [GE.E27d] avoids the target. In particular the
hard loop is the same for the virtual and the real cuts of `G` once they share the routing. -/
theorem hardDirs_eq_singleton (H : HasQuarkOrder G f o T p q x y) {s : Fin G.nV → Bool}
    (R : GE.MomentumRouting (⟨G, s⟩ : CutGraph nf)) : ∃ c, GE.hardDirs R = [c] := by
  classical
  obtain ⟨h0, g, hv0, f0, hg, fg, hg'⟩ := H.exists_legs
  obtain ⟨hT, hall⟩ := H.loopCoeff_cases R hv0 f0 hg fg hg'
  obtain ⟨c, hc⟩ := hardDirs_two_loops (n := (⟨G, s⟩ : CutGraph nf).g.loops) H.loops_eq_two
    (R.loopCoeff h0) (R.loopCoeff g) fun j => by rw [← R.coord_loop j]; exact hall _
  refine ⟨c, ?_⟩
  rw [← hc]
  unfold GE.hardDirs
  dsimp only
  refine List.filter_congr fun c' _ => ?_
  rw [Bool.eq_iff_iff, decide_eq_true_eq]
  simp only [GE.annihTarget, List.all_eq_true, List.mem_finRange, forall_true_left,
    Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq]
  obtain ⟨T', hT'⟩ : ∃ T', ∀ w, G.kind w = .target ↔ w = T' := ⟨T, fun w => by
    refine ⟨fun h => ?_, fun h => h ▸ H.verts.kT⟩
    rcases H.verts.cover w with e | e | e | e | e
    · exact e
    all_goals rw [e] at h
    · rw [H.kp] at h; cases h
    · rw [H.kq] at h; cases h
    · rw [H.kx] at h; cases h
    · rw [H.ky] at h; cases h⟩
  have eT : T = T' := (hT' T).mp H.verts.kT
  constructor
  · intro h
    exact (h h0).resolve_left fun h' => h' (by rw [hv0]; exact H.verts.kT)
  · intro h k
    by_cases hk : G.kind (G.vtx k) = .target
    · right
      rcases hT k (((hT' _).mp hk).trans eT.symm) with r | r
      · rw [r]; exact h
      · rw [r]; simpa using h
    · exact Or.inl hk

/-! ### The cuts -/

/-- **[P5.V.d2]** The gluon line is cut exactly when `p` and `q` lie on opposite sides. -/
theorem gluon_isCut_iff (H : HasQuarkOrder G f o T p q x y) {s : Fin G.nV → Bool}
    {g : Fin G.nH} (hg : G.vtx g = p) (hg' : G.vtx (G.pair g) = q) :
    (⟨G, s⟩ : CutGraph nf).IsCut g ↔ s p ≠ s q := by
  simp [CutGraph.IsCut, hg, hg', H.kp, H.kq]

end HasQuarkOrder

/-- **[P5.V.d2] Sides of the vertices** `p, q, x, y` (`true`: left of the cut) in the cuts of the
six orderings that support the witness. The cuts with `sp = sq` are the virtual ones (one cut quark
line), those with `sp ≠ sq` cut the gluon. Among the latter, the cuts of the two leg insertions
with `sp ≠ sq`, of the struck line with `sp = false, sq = true`, and of the crossed ladder
(`sx = false`) isolate a vertex or an amplitude all of whose lines are cut. -/
def QuarkLineOrder.CutSides (o : QuarkLineOrder) (sp sq sx sy : Bool) : Prop :=
  match o with
  | .legFirst => sp = true ∧ sx = true ∧ sy = false
  | .vertexFirst => sp = true ∧ sx = true ∧ sy = false
  | .ladder => sp = true ∧ sq = false ∧ sx ≠ sy
  | .struck => sx = true ∧ sy = false
  | .vertexSecond => sq = false ∧ sx = true ∧ sy = false
  | .legSecond => sq = false ∧ sx = true ∧ sy = false

namespace HasQuarkOrder

variable {G : FGraph nf} {f : Fin nf} {o : QuarkLineOrder} {T p q x y : Fin G.nV}

/-- **[P5.V.d2] Cuts of the six orderings:** in a DIS cut whose target quark leg ends left and
whose antiquark leg ends right of the cut (a supported witness term), the sides of the vertices
are in the table `QuarkLineOrder.CutSides`. -/
theorem cut_sides (H : HasQuarkOrder G f o T p q x y) {s : Fin G.nV → Bool}
    (hD : (⟨G, s⟩ : CutGraph nf).IsDIS) {hq ha : Fin G.nH} (hqT : G.vtx hq = T)
    (haT : G.vtx ha = T) (fq : G.field hq = .quark f) (fa : G.field ha = .antiquark f)
    (hsq : s (G.vtx (G.pair hq)) = true) (hsa : s (G.vtx (G.pair ha)) = false) :
    o.CutSides (s p) (s q) (s x) (s y) := by
  have L := H.verts
  have first : ∀ b, QuarkStep G f T b → s b = true := by
    rintro b ⟨h, a1, a2, a3⟩
    rw [← a3, L.uniq h hq (a1.trans hqT.symm) (a2.trans fq.symm)]; exact hsq
  have last : ∀ b, QuarkStep G f b T → s b = false := by
    rintro b ⟨h, a1, a2, a3⟩
    have : G.pair h = ha := L.uniq _ _ (a3.trans haT.symm) (by rw [L.wf.dual, a2, fa]; rfl)
    rw [← this, G.pair_invol, a1] at hsa; exact hsa
  have hxy : s x ≠ s y := by
    obtain ⟨g1, g2, a, b, hab, -, -, sa, sb, hu⟩ := hD.currents
    change s a = true at sa
    change s b = false at sb
    have h1 := hu x f (by change (G.kind x).photonFlavor = _; rw [H.kx]; rfl)
    have h2 := hu y f (by change (G.kind y).photonFlavor = _; rw [H.ky]; rfl)
    have hn := L.nodup
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hn
    have nxy : x ≠ y := hn.2.2.2.1
    rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
    · exact absurd rfl nxy
    · rw [sa, sb]; decide
    · rw [sa, sb]; decide
    · exact absurd rfl nxy
  have hch := H.chain
  cases o <;>
    simp only [QuarkLineOrder.word, List.cons_append, List.nil_append, List.isChain_cons_cons,
      List.isChain_singleton, and_true] at hch <;>
    obtain ⟨c1, -, -, -, c5⟩ := hch <;>
    have a1 := first _ c1 <;> have a5 := last _ c5 <;>
    simp only [QuarkLineOrder.CutSides] <;>
    revert hxy a1 a5 <;> generalize s p = sp <;> generalize s q = sq <;>
    generalize s x = sx <;> generalize s y = sy <;> revert sp sq sx sy <;> decide

/-- **[P5.V.d2]** Every supported cut of the ladder ordering cuts the gluon line: the ladder has no
virtual cut and no UV subtraction. -/
theorem uvSubsOf_eq_nil_of_ladder (H : HasQuarkOrder G f .ladder T p q x y)
    {s : Fin G.nV → Bool} (hs : QuarkLineOrder.ladder.CutSides (s p) (s q) (s x) (s y))
    (R : GE.MomentumRouting (⟨G, s⟩ : CutGraph nf)) : GE.uvSubsOf R = [] :=
  H.uvSubsOf_eq_nil_of_gluon_cut (by rw [hs.1, hs.2.1]; decide) R

end HasQuarkOrder

/-! ### Assembly -/

variable {th : QCDTheory}

/-- **[P5.V.d2]** The witness clause for an order-two graph with a closed quark loop through one
quark-gluon vertex (`HasQuarkLoop`): every supported term vanishes. In four dimensions this is
`Tr tᵃ = 0`; the `d`-dimensional evaluator returns `0` because the loop is outside its chain scope,
in agreement with the colour trace. -/
theorem dimRegContinuity_spacelikeWitness_of_quarkLoop
    (ren : MSbarScheme th radialDimReg) (f : Fin th.nf) (k : ℕ)
    (i : StructFn) (x : Ioo (0 : ℝ) 1) (μr : ℝ) (G : FGraph th.nf) (s₀ : Fin G.nV → Bool)
    (hD : (⟨G, s₀⟩ : CutGraph th.nf).IsDIS) (hct : ∀ v, (G.kind v).ctOrder = none)
    (htq : ∀ h, G.kind (G.vtx h) = .target →
      ∃ f', G.field h = .quark f' ∨ G.field h = .antiquark f')
    {v u : Fin G.nV} (hrest : ∀ w, w ≠ v → w ≠ u → (G.kind w).gPower = 0)
    (hL : HasQuarkLoop G) :
    DimRegContinuityAt ren (spacelikeQuarkTarget th.nf f) k i x μr G := by
  classical
  obtain ⟨N, P, g, a, b, hN, hP, ha, hb, hpa, hpb, hqa, hqb, hNq, hPq⟩ := hL
  have hfed : ∀ h, G.kind (G.vtx (G.pair h)) = .target → G.field h ≠ .gluon := fun h hT hg => by
    obtain ⟨f'', hq⟩ := htq _ hT
    have hd : G.field (G.pair h) = (G.field h).dual := hD.wf.dual h
    rw [hg] at hd
    rcases hq with hq | hq <;> rw [hq] at hd <;> simp [FieldKind.dual] at hd
  have hql : ∀ x, (G.field (G.pair x)).quarkLike = (G.field x).quarkLike := fun x => by
    rw [hD.wf.dual, FieldKind.quarkLike_dual]
  let C : Fin G.nV → Prop := fun w => w = N ∨ w = P
  have hCT : ∀ w, C w → G.kind w ≠ .target := by
    rintro w (rfl | rfl) h
    · rw [hN] at h; cases h
    · rcases hP with e | e
      · rw [e, hN] at h; cases h
      · rw [h] at e; simp at e
  have hC1 : ∀ k, (G.field k).quarkLike = true → C (G.vtx k) → C (G.vtx (G.pair k)) := by
    rintro k hq (h | h)
    · rcases hNq k h hq with rfl | rfl
      · exact Or.inr hpa
      · rw [G.pair_invol]; exact Or.inr hb
    · rcases hPq k h hq with rfl | rfl
      · exact Or.inl hpb
      · rw [G.pair_invol]; exact Or.inl ha
  have hC : ∀ k, (G.field k).quarkLike = true → (C (G.vtx (G.pair k)) ↔ C (G.vtx k)) :=
    fun k hq => ⟨fun h => by
      have := hC1 _ (by rw [hql]; exact hq) h; rwa [G.pair_invol] at this, hC1 k hq⟩
  refine dimRegContinuity_spacelikeWitness_of_terms_zero ren f k i x μr G fun s Q t ht => ?_
  have hPQ := regionRemainderExpr_pairProj_quark_orderTwo th ren.ct
    (spacelikeQuarkTarget th.nf f) hD hct htq hrest s i x Q μr t (Finset.mem_filter.mp ht).1
  have hpdf := supportedTerms_pdf_none ren.ct (spacelikeQuarkTarget th.nf f) f i x Q μr t ht
  have h0D : t.kin.pdf = none → ∀ r H η d, GE.preIntegrandD (t.withRes r) H η d = 0 :=
      fun hp r H η d =>
    GE.preIntegrandD_eq_zero_of_closed (Γ := ⟨G, s⟩) (t.withRes r) hp C hC hCT (Or.inl rfl : C N) hfed H η d
  exact ⟨termEvalD_sub_termUVValueD_eq_zero_of_preIntegrandD t h0D,
    GE.termEval_eq_zero_of_preIntegrand_of_preIntegrandD t
      (fun r => GE.preIntegrand_eq_zero_of_quarkLoop (Γ := ⟨G, s⟩) hD.wf (t.withRes r) hpdf hPQ hN
        hP ha hb hpa hpb hqa hqb hNq hPq) h0D⟩

/-- **[P5.V.d2] The witness clause for `k ≤ 2` from the six quark-line orderings** (step (d)):
all other classes are discharged (`k ≤ 1`, target gluon, other flavours, counterterm vertices,
three-gluon and ghost tadpoles, closed quark loops). The open input `hord` is the clause for the
graphs of the closed list `QuarkLineOrder`. -/
theorem dimRegContinuity_spacelikeWitness_le_two_of_orders
    (ren : MSbarScheme th radialDimReg) (f : Fin th.nf) {k : ℕ} (hk : k ≤ 2) (i : StructFn)
    (x : Ioo (0 : ℝ) 1) {μr : ℝ} (hμr : 0 < μr) {G : FGraph th.nf}
    (hG : G ∈ forwardGraphs th.nf k)
    (hord : G ∈ forwardGraphs th.nf 2 → ∀ (o : QuarkLineOrder) (T p q y z : Fin G.nV),
      HasQuarkOrder G f o T p q y z →
      DimRegContinuityAt ren (spacelikeQuarkTarget th.nf f) 2 i x μr G) :
    DimRegContinuityAt ren (spacelikeQuarkTarget th.nf f) k i x μr G := by
  classical
  refine dimRegContinuity_spacelikeWitness_le_two_of_quark ren f hk i x hμr hG
    fun hG2 _ _ => ?_
  obtain ⟨⟨G', s₀⟩, hs₀, rfl⟩ := Finset.mem_image.mp hG2
  simp only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hs₀
  obtain ⟨hD, hpow⟩ := hs₀
  by_cases hct : ∃ v, (G'.kind v).ctOrder.isSome
  · obtain ⟨v, hv⟩ := hct
    exact dimRegContinuity_spacelikeWitness_of_hasCt ren f 2 i x μr G' v hv
  have hct' : ∀ v, (G'.kind v).ctOrder = none := fun v => by
    by_contra h
    exact hct ⟨v, Option.isSome_iff_ne_none.mpr h⟩
  by_cases hsup : ∃ (s : Fin G'.nV → Bool) (Q : ℝ), (spacelikeWitnessSupportedTerms f
      (regionRemainderExpr th ren.ct (spacelikeQuarkTarget th.nf f) ⟨G', s⟩ i x Q μr)).Nonempty
  swap
  · push Not at hsup
    exact dimRegContinuity_spacelikeWitness_of_terms_zero ren f 2 i x μr G' fun s Q t ht => by
      rw [hsup s Q] at ht; simp at ht
  obtain ⟨s, Q, t, ht⟩ := hsup
  obtain ⟨T, hq, ha, hT, -, hlegs, fq, sq, fa, sa⟩ := spacelikeWitness_target_legs f ht
  change G'.kind T = .target at hT
  change ∀ h, G'.vtx h = T ↔ h = hq ∨ h = ha at hlegs
  change G'.field hq = .quark f at fq
  change G'.field ha = .antiquark f at fa
  change s (G'.vtx (G'.pair hq)) = true at sq
  change s (G'.vtx (G'.pair ha)) = false at sa
  obtain ⟨T', hT'⟩ := hD.exists_target
  have hTu : ∀ w, G'.kind w = .target → w = T := fun w hw =>
    ((hT' w).mp hw).trans ((hT' T).mp hT).symm
  have htq : ∀ h, G'.kind (G'.vtx h) = .target →
      ∃ f', G'.field h = .quark f' ∨ G'.field h = .antiquark f' := fun h hh => by
    rcases (hlegs h).mp (hTu _ hh) with rfl | rfl
    · exact ⟨f, Or.inl fq⟩
    · exact ⟨f, Or.inr fa⟩
  obtain ⟨v, u, f', hvu, hv, hu, hrest⟩ := orderTwo_powerVertices_of_quarkTarget hD hpow hct' htq
  rcases hu with hu | hu
  swap
  · exact dimRegContinuity_spacelikeWitness_of_tadpole' ren f 2 i x μr G' s₀ hD hct' htq hvu hv
      hu hrest
  obtain ⟨y, z, L⟩ := exists_quarkLineVertices hD hct' hT hlegs fq fa hvu ⟨f', hv⟩ hu hrest
  rcases orderTwo_quarkOrder_or_loop L ((hlegs hq).mpr (Or.inl rfl)) ((hlegs ha).mpr (Or.inr rfl))
    fq fa (fun e => by rw [e, sa] at sq; cases sq) with ⟨o, p, q, y', z', H⟩ | hL
  · exact hord hG2 o T p q y' z' H
  · exact dimRegContinuity_spacelikeWitness_of_quarkLoop ren f 2 i x μr G' s₀ hD hct' htq hrest hL

end DISFact
