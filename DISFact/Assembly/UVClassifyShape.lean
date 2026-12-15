import DISFact.Assembly.UVClassifyTadpole
import DISFact.Assembly.CtKeep

/-!
# The gluon line of the `k = 2` UV classification (B62 (b) step 3, B68 (a))

[R.15a.3.p3.h6y1]–[R.15a.3.p3.h6y3]: at `k = 2` without counterterm vertices, under `Keep`, with
an entry of [GE.19a] `uvSubsOf R`, the gluon legs of the two `qqg` vertices form one line.
-/

namespace DISFact

variable {nf : ℕ}

/-- **[R.15a.3.p3.h6y1] Legs of a `qqg` vertex:** three, among them a quark and an antiquark of
the vertex flavor. -/
theorem GE.qqg_legs {Γ : CutGraph nf} (hD : Γ.IsDIS) {v : Fin Γ.g.nV} {g : Fin nf}
    (hv : Γ.g.kind v = .qqg g) :
    (Γ.g.halfEdgesAt v).card = 3 ∧ (∃ a, Γ.g.vtx a = v ∧ Γ.g.field a = .quark g) ∧
      ∃ b, Γ.g.vtx b = v ∧ Γ.g.field b = .antiquark g := by
  classical
  have hmap : (Γ.g.halfEdgesAt v).val.map Γ.g.field = {.quark g, .antiquark g, .gluon} := by
    rcases hD.wf.signature v ({.quark g, .antiquark g, .gluon} : Multiset (FieldKind nf))
        (by rw [hv]; rfl) with hm | ⟨a, ha, -⟩
    · exact hm
    · exact absurd ha (hD.no_pdfOp v a)
  have hget : ∀ F : FieldKind nf, F ∈ ({.quark g, .antiquark g, .gluon} : Multiset _) →
      ∃ a, Γ.g.vtx a = v ∧ Γ.g.field a = F := fun F hF => by
    rw [← hmap] at hF
    obtain ⟨h, hh, hf⟩ := Multiset.mem_map.mp hF
    exact ⟨h, by simpa [FGraph.halfEdgesAt] using hh, hf⟩
  refine ⟨?_, hget _ (by simp), hget _ (by simp)⟩
  have := congrArg Multiset.card hmap
  simpa using this

/-- **[R.15a.3.p3.h6y2] One gluon leg at a `qqg` vertex:** two gluon half-edges there coincide
([R.15a.3.p3.h6y1]). -/
theorem GE.eq_of_gluon_qqg {Γ : CutGraph nf} (hD : Γ.IsDIS) {v : Fin Γ.g.nV} {g : Fin nf}
    (hv : Γ.g.kind v = .qqg g) {x y : Fin Γ.g.nH} (hx : Γ.g.vtx x = v) (hy : Γ.g.vtx y = v)
    (hxf : Γ.g.field x = .gluon) (hyf : Γ.g.field y = .gluon) : x = y := by
  classical
  by_contra hxy
  obtain ⟨h3, ⟨a, ha, haf⟩, b, hb, hbf⟩ := GE.qqg_legs hD hv
  have hsub : ({x, y, a, b} : Finset _) ⊆ Γ.g.halfEdgesAt v := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    simp only [FGraph.halfEdgesAt, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hz with rfl | rfl | rfl | rfl <;> assumption
  have hne : ∀ z w : Fin Γ.g.nH, Γ.g.field z ≠ Γ.g.field w → z ≠ w := fun z w h e => h (e ▸ rfl)
  have h4 : ({x, y, a, b} : Finset _).card = 4 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair]
    · exact hne _ _ (by rw [haf, hbf]; simp)
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hne _ _ (by rw [hyf, haf]; simp), hne _ _ (by rw [hyf, hbf]; simp)⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hxy, hne _ _ (by rw [hxf, haf]; simp), hne _ _ (by rw [hxf, hbf]; simp)⟩
  have := Finset.card_le_card hsub
  omega

/-- **[R.15a.3.p3.h6y6] A vertex entry carries a gluon leg** (B62 (b) step 3): at `k = 2` without
counterterm vertices, under `Keep`, a vertex entry whose loop avoids half-edges `γ₁` at `w₁` and
`γ₂` at `w₂` whose far ends are not currents is impossible: the loop runs through the legs of
`w₁`, `w₂` other than `γ₁`, `γ₂` and the two legs of one current `c` ([R.15a.3.p3.h6q]), so both
lines of the other current end at the target on its side of the cut, against `Keep`. -/
theorem GE.false_of_vertex_gluons_offLoop {Γ : CutGraph nf} (hΓ : Γ ∈ disGraphs nf 2)
    (hct : ∀ v, (Γ.g.kind v).ctOrder = none) (hkeep : Keep Γ) (R : GE.MomentumRouting Γ)
    {e : GE.UVSub Γ} (he : e ∈ GE.uvSubsOf R) (hk : e.kind = .vertex) {w₁ w₂ : Fin Γ.g.nV}
    (h12 : w₁ ≠ w₂) (hw₁ : 0 < (Γ.g.kind w₁).gPower) (hw₂ : 0 < (Γ.g.kind w₂).gPower)
    (hall : ∀ w, (Γ.g.kind w).gPower ≠ 0 → w = w₁ ∨ w = w₂) {γ₁ γ₂ : Fin Γ.g.nH}
    (hγ₁ : Γ.g.vtx γ₁ = w₁) (hγ₂ : Γ.g.vtx γ₂ = w₂) (hγ₁0 : R.loopCoeff γ₁ e.loop = 0)
    (hγ₂0 : R.loopCoeff γ₂ e.loop = 0)
    (hγ₁c : ∀ g, Γ.g.kind (Γ.g.vtx (Γ.g.pair γ₁)) ≠ .current g)
    (hγ₂c : ∀ g, Γ.g.kind (Γ.g.vtx (Γ.g.pair γ₂)) ≠ .current g) : False := by
  classical
  have hD : Γ.IsDIS := by
    simp only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hΓ; exact hΓ.1
  have hwf := hD.wf
  obtain ⟨⟨g₁, hg₁⟩, ⟨g₂, hg₂⟩⟩ := GE.qqg_of_entry hΓ hct R he h12 hw₁ hw₂ hall
  obtain ⟨u, p, q, htgt, -, hps, hqs, ⟨gp, hp⟩, ⟨gq, hq⟩, huniq, hcov⟩ :=
    CtGraphs.noCtSetup hD hct
  have hku : Γ.g.kind u = .target := (htgt u).2 rfl
  have hnc : ∀ w, 0 < (Γ.g.kind w).gPower → ∀ g, Γ.g.kind w ≠ .current g := fun w hw g h => by
    rw [h] at hw; simp [VertexKind.gPower] at hw
  have hP : ∀ {a b : Fin Γ.g.nH}, Γ.g.pair a = b → a = Γ.g.pair b := fun h => by
    rw [← h, Γ.g.pair_invol]
  have hpe0 : ∀ h, R.loopCoeff h e.loop = 0 → R.loopCoeff (Γ.g.pair h) e.loop = 0 :=
    fun h hh => by rw [R.pair_loop, Pi.neg_apply, hh, neg_zero]
  obtain ⟨-, -, x, hx, gx, hxg⟩ := (GE.uvSubsOf_card_loopLegs hwf R he).resolve_left
    (fun ⟨hv, _⟩ => absurd (hk.symm.trans hv) (by decide))
  obtain ⟨c, gc, hc, hat⟩ := (GE.entry_loopLegs_at hΓ hct R he h12 hw₁ hw₂ hall).2 hk
  have hwpf : ∀ w, (w = w₁ ∨ w = w₂) → (Γ.g.kind w).photonFlavor = none := by
    intro w hw
    rcases hw with h | h <;> rw [h] <;> simp [hg₁, hg₂, VertexKind.photonFlavor]
  have hxc : Γ.g.vtx x = c := by
    rcases hat x hx with h | h | h
    · rw [hwpf _ (.inl h)] at hxg; cases hxg
    · rw [hwpf _ (.inr h)] at hxg; cases hxg
    · exact h
  obtain ⟨hc2, -⟩ := GE.current_legs hD hc
  obtain ⟨x', -, -, hHc, hvx'⟩ := GE.exists_other_of_card_two R hc2 hxc
  have hx'e : R.loopCoeff x' e.loop ≠ 0 := by
    rw [hvx', Pi.neg_apply, neg_ne_zero]; exact hx
  have hcloop : ∀ h, Γ.g.vtx h = c → R.loopCoeff h e.loop ≠ 0 := fun h hh => by
    rcases hHc h hh with rfl | rfl
    · exact hx
    · exact hx'e
  -- the other current
  have hcf : (Γ.g.kind c).photonFlavor = some gc := by rw [hc]; rfl
  obtain ⟨c', g', hc', hcc'⟩ : ∃ c' g', Γ.g.kind c' = .current g' ∧ c' ≠ c := by
    rcases huniq c gc hcf with h | h
    · refine ⟨q, gq, hq, fun h' => ?_⟩
      have := hqs; rw [h', h, hps] at this; cases this
    · refine ⟨p, gp, hp, fun h' => ?_⟩
      have := hps; rw [h', h, hqs] at this; cases this
  have hcf' : (Γ.g.kind c').photonFlavor = some g' := by rw [hc']; rfl
  have hc'w₁ : c' ≠ w₁ := fun h => hnc w₁ hw₁ g' (by rw [← h]; exact hc')
  have hc'w₂ : c' ≠ w₂ := fun h => hnc w₂ hw₂ g' (by rw [← h]; exact hc')
  have hc'0 : ∀ h, Γ.g.vtx h = c' → R.loopCoeff h e.loop = 0 := fun h hh => by
    by_contra h0
    rcases hat h h0 with h' | h' | h'
    · exact hc'w₁ (hh.symm.trans h')
    · exact hc'w₂ (hh.symm.trans h')
    · exact hcc' (hh.symm.trans h')
  have hct'' : Γ.g.kind c' ≠ .target := by rw [hc']; simp
  obtain ⟨hc'2, hc'Q⟩ := GE.current_legs hD hc'
  have hV : ∀ v, v = u ∨ v = c ∨ v = c' ∨ v = w₁ ∨ v = w₂ := fun v => by
    rcases hcov v with h | h | h | h
    · exact .inl h
    · rcases huniq c gc hcf with h1 | h1 <;> rcases huniq c' g' hcf' with h2 | h2
      · exact absurd (h2.trans h1.symm) hcc'
      · exact .inr (.inl (h.trans h1.symm))
      · exact .inr (.inr (.inl (h.trans h2.symm)))
      · exact absurd (h2.trans h1.symm) hcc'
    · rcases huniq c gc hcf with h1 | h1 <;> rcases huniq c' g' hcf' with h2 | h2
      · exact absurd (h2.trans h1.symm) hcc'
      · exact .inr (.inr (.inl (h.trans h2.symm)))
      · exact .inr (.inl (h.trans h1.symm))
      · exact absurd (h2.trans h1.symm) hcc'
    · rcases hall v h.ne' with h' | h'
      · exact .inr (.inr (.inr (.inl h')))
      · exact .inr (.inr (.inr (.inr h')))
  -- at `w₁`, `w₂` the only loop-free leg is the gluon
  have hwlegs : ∀ w γ, (w = w₁ ∨ w = w₂) → Γ.g.vtx γ = w → R.loopCoeff γ e.loop = 0 →
      ∀ y, Γ.g.vtx y = w → R.loopCoeff y e.loop = 0 → y = γ := by
    intro w γ hw hγw hγ0' y hy hy0
    have hpos : 0 < (Γ.g.kind w).gPower := by
      rcases hw with h | h <;> rw [h] <;> assumption
    have h3 : (Γ.g.halfEdgesAt w).card ≤ 3 := by
      rcases hw with h | h <;> rw [h]
      · exact (GE.qqg_legs hD hg₁).1.le
      · exact (GE.qqg_legs hD hg₂).1.le
    have hc2' := GE.card_loopLegs_gVertex_two hΓ R he w hpos
    obtain ⟨a, b, hab, hAB⟩ := Finset.card_eq_two.mp hc2'
    have ha : a ∈ (Γ.g.halfEdgesAt w).filter fun x => R.loopCoeff x e.loop ≠ 0 := by
      rw [hAB]; simp
    have hb : b ∈ (Γ.g.halfEdgesAt w).filter fun x => R.loopCoeff x e.loop ≠ 0 := by
      rw [hAB]; simp
    simp only [Finset.mem_filter, FGraph.halfEdgesAt, Finset.mem_univ, true_and] at ha hb
    have hγa : a ≠ γ := fun h => ha.2 (by rw [h]; exact hγ0')
    have hγb : b ≠ γ := fun h => hb.2 (by rw [h]; exact hγ0')
    rcases (GE.legs_of_three R h3 ha.1 hb.1 hγw hab hγa hγb).1 y hy with rfl | rfl | rfl
    · exact absurd hy0 ha.2
    · exact absurd hy0 hb.2
    · rfl
  -- the lines of `c'` end at the target
  have hfar' : ∀ z, Γ.g.vtx z = c' → Γ.g.vtx (Γ.g.pair z) = u := fun z hz => by
    have hpz0 := hpe0 z (hc'0 z hz)
    rcases hV (Γ.g.vtx (Γ.g.pair z)) with h | h | h | h | h
    · exact h
    · exact absurd hpz0 (hcloop _ h)
    · exfalso
      obtain ⟨t, -, htc, hH, -⟩ := GE.exists_other_of_card_two R hc'2 hz
      exact GE.pair_vtx_ne_of_two hD hct'' hH hz htc h
    · exfalso
      have h1 := hwlegs w₁ γ₁ (.inl rfl) hγ₁ hγ₁0 _ h hpz0
      apply hγ₁c g'; rw [← h1, Γ.g.pair_invol, hz]; exact hc'
    · exfalso
      have h1 := hwlegs w₂ γ₂ (.inr rfl) hγ₂ hγ₂0 _ h hpz0
      apply hγ₂c g'; rw [← h1, Γ.g.pair_invol, hz]; exact hc'
  -- two quark-like target legs on the side of `c'`
  obtain ⟨s, hs⟩ : ∃ s, Γ.g.vtx s = c' := by
    obtain ⟨s, hs⟩ := Finset.card_pos.mp (lt_of_lt_of_eq two_pos hc'2.symm)
    exact ⟨s, by simpa [FGraph.halfEdgesAt] using hs⟩
  obtain ⟨t, hts, ht, -, -⟩ := GE.exists_other_of_card_two R hc'2 hs
  have hleg : ∀ z, Γ.g.vtx z = c' → (Γ.g.kind (Γ.g.vtx (Γ.g.pair z)) = .target ∧
      Γ.side (Γ.g.vtx (Γ.g.pair (Γ.g.pair z))) = Γ.side c') ∧
      CutGraph.isQuarkLike (Γ.g.field (Γ.g.pair z)) := fun z hz => by
    refine ⟨⟨by rw [hfar' z hz]; exact hku, by rw [Γ.g.pair_invol, hz]⟩, ?_⟩
    obtain ⟨g'', hg''⟩ := hc'Q z hz
    rw [hwf.dual]
    rcases hg'' with h | h <;> simp [h, FieldKind.dual, CutGraph.isQuarkLike]
  have hst := (keep_iff Γ).1 hkeep (Γ.side c') _ (hleg s hs) _ (hleg t ht)
  have hst' := hP hst
  rw [Γ.g.pair_invol] at hst'
  exact hts hst'.symm

/-- **[R.15a.3.p3.h6y3] The gluon legs pair with each other** (B62 (b) step 3a, B68 (a)): at
`k = 2` without counterterm vertices, under `Keep`, with an entry `e` of [GE.19a] `uvSubsOf R` and
`g_s` vertices `w₁ ≠ w₂` ([R.15a.3.p3.h6l]), the gluon legs `γ₁` at `w₁` and `γ₂` at `w₂` form one
line. Otherwise both end at the target ([R.15a.3.p3.h6y2]) and carry no loop
([R.15a.3.p3.h4i]); a self-energy entry then has no gluon on its loop ([R.15a.3.p3.h6g]), and for
a vertex entry both lines of the other current end at the target on one side, against `Keep`. -/
theorem GE.gluon_pair_of_entry {Γ : CutGraph nf} (hΓ : Γ ∈ disGraphs nf 2)
    (hct : ∀ v, (Γ.g.kind v).ctOrder = none) (hkeep : Keep Γ) (R : GE.MomentumRouting Γ)
    {e : GE.UVSub Γ} (he : e ∈ GE.uvSubsOf R) {w₁ w₂ : Fin Γ.g.nV} (h12 : w₁ ≠ w₂)
    (hw₁ : 0 < (Γ.g.kind w₁).gPower) (hw₂ : 0 < (Γ.g.kind w₂).gPower)
    (hall : ∀ w, (Γ.g.kind w).gPower ≠ 0 → w = w₁ ∨ w = w₂) {γ₁ γ₂ : Fin Γ.g.nH}
    (hγ₁ : Γ.g.vtx γ₁ = w₁) (hγ₁f : Γ.g.field γ₁ = .gluon)
    (hγ₂ : Γ.g.vtx γ₂ = w₂) (hγ₂f : Γ.g.field γ₂ = .gluon) : Γ.g.pair γ₁ = γ₂ := by
  classical
  have hD : Γ.IsDIS := by
    simp only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hΓ; exact hΓ.1
  have hwf := hD.wf
  obtain ⟨⟨g₁, hg₁⟩, ⟨g₂, hg₂⟩⟩ := GE.qqg_of_entry hΓ hct R he h12 hw₁ hw₂ hall
  obtain ⟨u, p, q, htgt, -, hps, hqs, ⟨gp, hp⟩, ⟨gq, hq⟩, huniq, hcov⟩ :=
    CtGraphs.noCtSetup hD hct
  have hku : Γ.g.kind u = .target := (htgt u).2 rfl
  have hnc : ∀ w, 0 < (Γ.g.kind w).gPower → ∀ g, Γ.g.kind w ≠ .current g := fun w hw g h => by
    rw [h] at hw; simp [VertexKind.gPower] at hw
  have hP : ∀ {a b : Fin Γ.g.nH}, Γ.g.pair a = b → a = Γ.g.pair b := fun h => by
    rw [← h, Γ.g.pair_invol]
  have hpe0 : ∀ h, R.loopCoeff h e.loop = 0 → R.loopCoeff (Γ.g.pair h) e.loop = 0 :=
    fun h hh => by rw [R.pair_loop, Pi.neg_apply, hh, neg_zero]
  have hglu : ∀ x, Γ.g.field x = .gluon → (Γ.g.vtx x = w₁ ∨ Γ.g.vtx x = w₂) →
      x = γ₁ ∨ x = γ₂ := by
    intro x hx hxw
    rcases hxw with h | h
    · exact .inl (GE.eq_of_gluon_qqg hD hg₁ h hγ₁ hx hγ₁f)
    · exact .inr (GE.eq_of_gluon_qqg hD hg₂ h hγ₂ hx hγ₂f)
  -- a gluon half-edge lies at the target or is `γ₁`, `γ₂`
  have hgluAt : ∀ x, Γ.g.field x = .gluon → Γ.g.vtx x = u ∨ x = γ₁ ∨ x = γ₂ := by
    intro x hx
    rcases hcov (Γ.g.vtx x) with h | h | h | h
    · exact .inl h
    · obtain ⟨g', hg'⟩ := (GE.current_legs hD hp).2 x h; rw [hx] at hg'; simp at hg'
    · obtain ⟨g', hg'⟩ := (GE.current_legs hD hq).2 x h; rw [hx] at hg'; simp at hg'
    · exact .inr (hglu x hx (hall _ h.ne'))
  by_contra hne
  have hne' : Γ.g.pair γ₂ ≠ γ₁ := fun h => hne (by rw [← h, Γ.g.pair_invol])
  have hgf : ∀ x, Γ.g.field x = .gluon → Γ.g.field (Γ.g.pair x) = .gluon := fun x hx => by
    rw [hwf.dual, hx]; rfl
  have hfar : ∀ x, (x = γ₁ ∨ x = γ₂) → Γ.g.vtx (Γ.g.pair x) = u := by
    intro x hx
    have hxf : Γ.g.field x = .gluon := by rcases hx with rfl | rfl <;> assumption
    rcases hgluAt _ (hgf x hxf) with h | h | h
    · exact h
    · exfalso; rcases hx with rfl | rfl
      · exact hwf.no_external _ h
      · exact hne' h
    · exfalso; rcases hx with rfl | rfl
      · exact hne h
      · exact hwf.no_external _ h
  have hγ0 : ∀ x, (x = γ₁ ∨ x = γ₂) → R.loopCoeff x e.loop = 0 := fun x hx => by
    by_contra h0
    exact (GE.uvSubsOf_loop_ne_target hwf R he h0).2 (by rw [hfar x hx]; exact hku)
  rcases GE.uvSubsOf_card_loopLegs hwf R he with ⟨-, -, -, x, hx, hxf⟩ | ⟨hk, -⟩
  · -- self-energy: the gluon on the loop
    rcases hgluAt x hxf with h | h | h
    · exact (GE.uvSubsOf_loop_ne_target hwf R he hx).1 (by rw [h]; exact hku)
    · exact hx (hγ0 x (.inl h))
    · exact hx (hγ0 x (.inr h))
  · exact GE.false_of_vertex_gluons_offLoop hΓ hct hkeep R he hk h12 hw₁ hw₂ hall hγ₁ hγ₂
      (hγ0 _ (.inl rfl)) (hγ0 _ (.inr rfl))
      (fun g h => by rw [hfar _ (.inl rfl), hku] at h; cases h)
      (fun g h => by rw [hfar _ (.inr rfl), hku] at h; cases h)

/-- **[R.15a.3.p3.h6y4] Fields at a `qqg` vertex:** each leg is the vertex flavor's quark or
antiquark, or a gluon. -/
theorem GE.qqg_leg_cases {Γ : CutGraph nf} (hD : Γ.IsDIS) {v : Fin Γ.g.nV} {g : Fin nf}
    (hv : Γ.g.kind v = .qqg g) {h : Fin Γ.g.nH} (hh : Γ.g.vtx h = v) :
    Γ.g.field h = .quark g ∨ Γ.g.field h = .antiquark g ∨ Γ.g.field h = .gluon := by
  classical
  have hmap : (Γ.g.halfEdgesAt v).val.map Γ.g.field = {.quark g, .antiquark g, .gluon} := by
    rcases hD.wf.signature v ({.quark g, .antiquark g, .gluon} : Multiset (FieldKind nf))
        (by rw [hv]; rfl) with hm | ⟨a, ha, -⟩
    · exact hm
    · exact absurd ha (hD.no_pdfOp v a)
  have hmem : Γ.g.field h ∈ (Γ.g.halfEdgesAt v).val.map Γ.g.field :=
    Multiset.mem_map_of_mem _ (by simp [FGraph.halfEdgesAt, hh])
  rw [hmap] at hmem
  simpa using hmem

/-- **[R.15a.3.p3.h6y5] Target legs of the no-counterterm `k = 2` graphs with an entry** (B62 (b)
step 3b): under `Keep`, every target leg is quark-like (its far end is a current or a non-gluon
leg of a `qqg` vertex, the gluons being paired with each other, [R.15a.3.p3.h6y3]) and there is
exactly one target leg on each side of the cut. -/
theorem GE.targetLegs_of_entry {Γ : CutGraph nf} (hΓ : Γ ∈ disGraphs nf 2)
    (hct : ∀ v, (Γ.g.kind v).ctOrder = none) (hkeep : Keep Γ) (R : GE.MomentumRouting Γ)
    {e : GE.UVSub Γ} (he : e ∈ GE.uvSubsOf R) {w₁ w₂ : Fin Γ.g.nV} (h12 : w₁ ≠ w₂)
    (hw₁ : 0 < (Γ.g.kind w₁).gPower) (hw₂ : 0 < (Γ.g.kind w₂).gPower)
    (hall : ∀ w, (Γ.g.kind w).gPower ≠ 0 → w = w₁ ∨ w = w₂) :
    (∀ h, Γ.g.kind (Γ.g.vtx h) = .target → CutGraph.isQuarkLike (Γ.g.field h)) ∧
      ∀ s, (Γ.targetLegs s).card = 1 := by
  classical
  have hD : Γ.IsDIS := by
    simp only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hΓ; exact hΓ.1
  have hwf := hD.wf
  obtain ⟨⟨g₁, hg₁⟩, ⟨g₂, hg₂⟩⟩ := GE.qqg_of_entry hΓ hct R he h12 hw₁ hw₂ hall
  obtain ⟨γ₁, hγ₁, hγ₁f⟩ := GE.exists_gluon_of_qqg hwf hD hg₁
  obtain ⟨γ₂, hγ₂, hγ₂f⟩ := GE.exists_gluon_of_qqg hwf hD hg₂
  have hγ := GE.gluon_pair_of_entry hΓ hct hkeep R he h12 hw₁ hw₂ hall hγ₁ hγ₁f hγ₂ hγ₂f
  obtain ⟨u, p, q, htgt, -, -, -, ⟨gp, hp⟩, ⟨gq, hq⟩, -, hcov⟩ := CtGraphs.noCtSetup hD hct
  have hql : ∀ h, Γ.g.kind (Γ.g.vtx h) = .target → CutGraph.isQuarkLike (Γ.g.field h) := by
    intro h ht
    have hnt := hwf.no_target_selfloop h ht
    have hdual := hwf.dual (Γ.g.pair h)
    rw [Γ.g.pair_invol] at hdual
    suffices hq' : ∃ g, Γ.g.field (Γ.g.pair h) = .quark g ∨
        Γ.g.field (Γ.g.pair h) = .antiquark g by
      obtain ⟨g, hg⟩ := hq'
      rw [hdual]; rcases hg with hg | hg <;> simp [hg, FieldKind.dual, CutGraph.isQuarkLike]
    rcases hcov (Γ.g.vtx (Γ.g.pair h)) with h' | h' | h' | h'
    · exact absurd (show Γ.g.kind (Γ.g.vtx (Γ.g.pair h)) = .target by
        rw [h']; exact (htgt u).2 rfl) hnt
    · exact (GE.current_legs hD hp).2 _ h'
    · exact (GE.current_legs hD hq).2 _ h'
    · rcases hall _ h'.ne' with hw | hw
      · rcases GE.qqg_leg_cases hD hg₁ hw with hf | hf | hf
        · exact ⟨g₁, .inl hf⟩
        · exact ⟨g₁, .inr hf⟩
        · have h1 := GE.eq_of_gluon_qqg hD hg₁ hw hγ₁ hf hγ₁f
          have h2 : h = γ₂ := by rw [← Γ.g.pair_invol h, h1, hγ]
          rw [h2, hγ₂, hg₂] at ht; cases ht
      · rcases GE.qqg_leg_cases hD hg₂ hw with hf | hf | hf
        · exact ⟨g₂, .inl hf⟩
        · exact ⟨g₂, .inr hf⟩
        · have h1 := GE.eq_of_gluon_qqg hD hg₂ hw hγ₂ hf hγ₂f
          have h2 : h = γ₁ := by rw [← Γ.g.pair_invol h, h1, ← hγ, Γ.g.pair_invol]
          rw [h2, hγ₁, hg₁] at ht; cases ht
  refine ⟨hql, fun s => ?_⟩
  have hfilt : (Γ.targetLegs s).filter (fun h => CutGraph.isQuarkLike (Γ.g.field h)) =
      Γ.targetLegs s := by
    refine Finset.filter_true_of_mem fun h hh => ?_
    simp only [CutGraph.targetLegs, Finset.mem_filter, Finset.mem_univ, true_and] at hh
    exact hql h hh.1
  have hle := hkeep s
  rw [hfilt] at hle
  have hut : Γ.g.kind u = .target := (htgt u).2 rfl
  obtain ⟨h, hh, hs⟩ := hD.target_cut u hut s
  have hpos : 0 < (Γ.targetLegs s).card :=
    Finset.card_pos.mpr ⟨h, by simp [CutGraph.targetLegs, hh, hut, hs]⟩
  omega

/-- **[R.15a.3.p3.h6y7] The gluon line carries the entry loop** (B62 (b) step 3): in the setting
of [R.15a.3.p3.h6y3], the gluon legs `γ₁`, `γ₂` carry `e.loop` (a self-energy loop has a gluon,
[R.15a.3.p3.h6g], and the only gluons off the target are `γ₁`, `γ₂`; a vertex entry by
[R.15a.3.p3.h6y6]). -/
theorem GE.gluon_loop_of_entry {Γ : CutGraph nf} (hΓ : Γ ∈ disGraphs nf 2)
    (hct : ∀ v, (Γ.g.kind v).ctOrder = none) (hkeep : Keep Γ) (R : GE.MomentumRouting Γ)
    {e : GE.UVSub Γ} (he : e ∈ GE.uvSubsOf R) {w₁ w₂ : Fin Γ.g.nV} (h12 : w₁ ≠ w₂)
    (hw₁ : 0 < (Γ.g.kind w₁).gPower) (hw₂ : 0 < (Γ.g.kind w₂).gPower)
    (hall : ∀ w, (Γ.g.kind w).gPower ≠ 0 → w = w₁ ∨ w = w₂) {γ₁ γ₂ : Fin Γ.g.nH}
    (hγ₁ : Γ.g.vtx γ₁ = w₁) (hγ₁f : Γ.g.field γ₁ = .gluon)
    (hγ₂ : Γ.g.vtx γ₂ = w₂) (hγ₂f : Γ.g.field γ₂ = .gluon) :
    R.loopCoeff γ₁ e.loop ≠ 0 ∧ R.loopCoeff γ₂ e.loop ≠ 0 := by
  classical
  have hD : Γ.IsDIS := by
    simp only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hΓ; exact hΓ.1
  have hwf := hD.wf
  obtain ⟨⟨g₁, hg₁⟩, ⟨g₂, hg₂⟩⟩ := GE.qqg_of_entry hΓ hct R he h12 hw₁ hw₂ hall
  have hγ := GE.gluon_pair_of_entry hΓ hct hkeep R he h12 hw₁ hw₂ hall hγ₁ hγ₁f hγ₂ hγ₂f
  have hpγ : Γ.g.pair γ₂ = γ₁ := by rw [← hγ, Γ.g.pair_invol]
  suffices h1 : R.loopCoeff γ₁ e.loop ≠ 0 by
    refine ⟨h1, ?_⟩
    rw [← hγ, R.pair_loop, Pi.neg_apply, neg_ne_zero]; exact h1
  intro h0
  have h20 : R.loopCoeff γ₂ e.loop = 0 := by
    rw [← hγ, R.pair_loop, Pi.neg_apply, h0, neg_zero]
  obtain ⟨u, p, q, htgt, -, -, -, ⟨gp, hp⟩, ⟨gq, hq⟩, -, hcov⟩ := CtGraphs.noCtSetup hD hct
  rcases GE.uvSubsOf_card_loopLegs hwf R he with ⟨-, -, -, x, hx, hxf⟩ | ⟨hk, -⟩
  · rcases hcov (Γ.g.vtx x) with h | h | h | h
    · exact (GE.uvSubsOf_loop_ne_target hwf R he hx).1 (by rw [h]; exact (htgt u).2 rfl)
    · obtain ⟨g', hg'⟩ := (GE.current_legs hD hp).2 x h; rw [hxf] at hg'; simp at hg'
    · obtain ⟨g', hg'⟩ := (GE.current_legs hD hq).2 x h; rw [hxf] at hg'; simp at hg'
    · rcases hall _ h.ne' with hw | hw
      · exact hx (by rw [GE.eq_of_gluon_qqg hD hg₁ hw hγ₁ hxf hγ₁f]; exact h0)
      · exact hx (by rw [GE.eq_of_gluon_qqg hD hg₂ hw hγ₂ hxf hγ₂f]; exact h20)
  · exact GE.false_of_vertex_gluons_offLoop hΓ hct hkeep R he hk h12 hw₁ hw₂ hall hγ₁ hγ₂ h0 h20
      (fun g h => by rw [hγ, hγ₂, hg₂] at h; cases h)
      (fun g h => by rw [hpγ, hγ₁, hg₁] at h; cases h)

/-- **[R.15a.3.p3.h6y8] The quark line of a self-energy entry** (B62 (b) step 3b): in the setting
of [R.15a.3.p3.h6y3], a self-energy entry's loop runs through the gluon line `γ₁`–`γ₂`
([R.15a.3.p3.h6y7]) and one quark line `x₁`–`x₂` from `w₁` to `w₂` (the second loop leg at `w₁`,
whose pair is a loop leg at `w₁` or `w₂`, [R.15a.3.p3.h6q]). -/
theorem GE.selfEnergy_quarkLine {Γ : CutGraph nf} (hΓ : Γ ∈ disGraphs nf 2)
    (hct : ∀ v, (Γ.g.kind v).ctOrder = none) (hkeep : Keep Γ) (R : GE.MomentumRouting Γ)
    {e : GE.UVSub Γ} (he : e ∈ GE.uvSubsOf R) (hk : e.kind = .selfEnergy) {w₁ w₂ : Fin Γ.g.nV}
    (h12 : w₁ ≠ w₂) (hw₁ : 0 < (Γ.g.kind w₁).gPower) (hw₂ : 0 < (Γ.g.kind w₂).gPower)
    (hall : ∀ w, (Γ.g.kind w).gPower ≠ 0 → w = w₁ ∨ w = w₂) {γ₁ γ₂ : Fin Γ.g.nH}
    (hγ₁ : Γ.g.vtx γ₁ = w₁) (hγ₁f : Γ.g.field γ₁ = .gluon)
    (hγ₂ : Γ.g.vtx γ₂ = w₂) (hγ₂f : Γ.g.field γ₂ = .gluon) :
    ∃ x₁ x₂, Γ.g.vtx x₁ = w₁ ∧ Γ.g.vtx x₂ = w₂ ∧ Γ.g.pair x₁ = x₂ ∧ x₁ ≠ γ₁ ∧ x₂ ≠ γ₂ ∧
      R.loopCoeff x₁ e.loop ≠ 0 ∧ R.loopCoeff x₂ e.loop ≠ 0 := by
  classical
  have hD : Γ.IsDIS := by
    simp only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hΓ; exact hΓ.1
  have hwf := hD.wf
  have hγ := GE.gluon_pair_of_entry hΓ hct hkeep R he h12 hw₁ hw₂ hall hγ₁ hγ₁f hγ₂ hγ₂f
  have hpγ : Γ.g.pair γ₂ = γ₁ := by rw [← hγ, Γ.g.pair_invol]
  obtain ⟨hγ₁e, -⟩ := GE.gluon_loop_of_entry hΓ hct hkeep R he h12 hw₁ hw₂ hall hγ₁ hγ₁f hγ₂ hγ₂f
  have hpe : ∀ h, R.loopCoeff h e.loop ≠ 0 → R.loopCoeff (Γ.g.pair h) e.loop ≠ 0 :=
    fun h hh => by rw [R.pair_loop, Pi.neg_apply, neg_ne_zero]; exact hh
  have hc2 := GE.card_loopLegs_gVertex_two hΓ R he w₁ hw₁
  have hmem : γ₁ ∈ (Γ.g.halfEdgesAt w₁).filter fun x => R.loopCoeff x e.loop ≠ 0 := by
    simp [FGraph.halfEdgesAt, hγ₁, hγ₁e]
  obtain ⟨x₁, hx₁γ, hA⟩ : ∃ x₁, x₁ ≠ γ₁ ∧
      (Γ.g.halfEdgesAt w₁).filter (fun x => R.loopCoeff x e.loop ≠ 0) = {γ₁, x₁} := by
    obtain ⟨a, b, hab, hAB⟩ := Finset.card_eq_two.mp hc2
    rw [hAB] at hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h | h
    · exact ⟨b, fun h' => hab (h.symm.trans h'.symm), by rw [hAB, h]⟩
    · exact ⟨a, fun h' => hab (h'.trans h), by rw [hAB, h, Finset.pair_comm]⟩
  have hx₁ : x₁ ∈ (Γ.g.halfEdgesAt w₁).filter fun x => R.loopCoeff x e.loop ≠ 0 := by
    rw [hA]; simp
  simp only [Finset.mem_filter, FGraph.halfEdgesAt, Finset.mem_univ, true_and] at hx₁
  have hpx := hpe x₁ hx₁.2
  have hat := (GE.entry_loopLegs_at hΓ hct R he h12 hw₁ hw₂ hall).1 hk
  have hpw₂ : Γ.g.vtx (Γ.g.pair x₁) = w₂ := by
    rcases hat _ hpx with h | h
    · exfalso
      have hm : Γ.g.pair x₁ ∈ (Γ.g.halfEdgesAt w₁).filter
          fun x => R.loopCoeff x e.loop ≠ 0 := by
        simp [FGraph.halfEdgesAt, h, hpx]
      rw [hA] at hm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h' | h'
      · have : x₁ = γ₂ := by rw [← Γ.g.pair_invol x₁, h', hγ]
        exact h12 (by rw [← hx₁.1, this, hγ₂])
      · exact hwf.no_external _ h'
    · exact h
  refine ⟨x₁, _, hx₁.1, hpw₂, rfl, hx₁γ, fun h => hx₁γ ?_, hx₁.2, hpx⟩
  rw [← Γ.g.pair_invol x₁, h, hpγ]

/-- **[R.15a.3.p3.h6y9] The triangle of a vertex entry** (B62 (b) step 3b): in the setting of
[R.15a.3.p3.h6y3], a vertex entry's loop is the gluon line `γ₁`–`γ₂` ([R.15a.3.p3.h6y7]) and two
quark lines from the legs `c₁ ≠ c₂` of one current `c` to the second loop legs `x₁` at `w₁` and
`x₂` at `w₂` ([R.15a.3.p3.h6q]). -/
theorem GE.vertex_triangle {Γ : CutGraph nf} (hΓ : Γ ∈ disGraphs nf 2)
    (hct : ∀ v, (Γ.g.kind v).ctOrder = none) (hkeep : Keep Γ) (R : GE.MomentumRouting Γ)
    {e : GE.UVSub Γ} (he : e ∈ GE.uvSubsOf R) (hk : e.kind = .vertex) {w₁ w₂ : Fin Γ.g.nV}
    (h12 : w₁ ≠ w₂) (hw₁ : 0 < (Γ.g.kind w₁).gPower) (hw₂ : 0 < (Γ.g.kind w₂).gPower)
    (hall : ∀ w, (Γ.g.kind w).gPower ≠ 0 → w = w₁ ∨ w = w₂) {γ₁ γ₂ : Fin Γ.g.nH}
    (hγ₁ : Γ.g.vtx γ₁ = w₁) (hγ₁f : Γ.g.field γ₁ = .gluon)
    (hγ₂ : Γ.g.vtx γ₂ = w₂) (hγ₂f : Γ.g.field γ₂ = .gluon) :
    ∃ c gc c₁ c₂ x₁ x₂, Γ.g.kind c = .current gc ∧ Γ.g.vtx c₁ = c ∧ Γ.g.vtx c₂ = c ∧
      c₁ ≠ c₂ ∧ Γ.g.vtx x₁ = w₁ ∧ Γ.g.vtx x₂ = w₂ ∧ Γ.g.pair c₁ = x₁ ∧ Γ.g.pair c₂ = x₂ ∧
      x₁ ≠ γ₁ ∧ x₂ ≠ γ₂ := by
  classical
  have hD : Γ.IsDIS := by
    simp only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hΓ; exact hΓ.1
  have hwf := hD.wf
  have hγ := GE.gluon_pair_of_entry hΓ hct hkeep R he h12 hw₁ hw₂ hall hγ₁ hγ₁f hγ₂ hγ₂f
  have hpγ : Γ.g.pair γ₂ = γ₁ := by rw [← hγ, Γ.g.pair_invol]
  obtain ⟨hγ₁e, hγ₂e⟩ :=
    GE.gluon_loop_of_entry hΓ hct hkeep R he h12 hw₁ hw₂ hall hγ₁ hγ₁f hγ₂ hγ₂f
  have hpe : ∀ h, R.loopCoeff h e.loop ≠ 0 → R.loopCoeff (Γ.g.pair h) e.loop ≠ 0 :=
    fun h hh => by rw [R.pair_loop, Pi.neg_apply, neg_ne_zero]; exact hh
  have hA : ∀ w γ, 0 < (Γ.g.kind w).gPower → Γ.g.vtx γ = w → R.loopCoeff γ e.loop ≠ 0 →
      ∃ x, x ≠ γ ∧ Γ.g.vtx x = w ∧
        (Γ.g.halfEdgesAt w).filter (fun x => R.loopCoeff x e.loop ≠ 0) = {γ, x} := by
    intro w γ hw hγw hγe
    have hc2 := GE.card_loopLegs_gVertex_two hΓ R he w hw
    have hmem : γ ∈ (Γ.g.halfEdgesAt w).filter fun x => R.loopCoeff x e.loop ≠ 0 := by
      simp [FGraph.halfEdgesAt, hγw, hγe]
    obtain ⟨a, b, hab, hAB⟩ := Finset.card_eq_two.mp hc2
    have hb : b ∈ (Γ.g.halfEdgesAt w).filter fun x => R.loopCoeff x e.loop ≠ 0 := by
      rw [hAB]; simp
    have ha : a ∈ (Γ.g.halfEdgesAt w).filter fun x => R.loopCoeff x e.loop ≠ 0 := by
      rw [hAB]; simp
    simp only [Finset.mem_filter, FGraph.halfEdgesAt, Finset.mem_univ, true_and] at ha hb
    rw [hAB] at hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h | h
    · exact ⟨b, fun h' => hab (h.symm.trans h'.symm), hb.1, by rw [hAB, h]⟩
    · exact ⟨a, fun h' => hab (h'.trans h), ha.1, by rw [hAB, h, Finset.pair_comm]⟩
  obtain ⟨x₁, hx₁γ, hx₁w, hA₁⟩ := hA w₁ γ₁ hw₁ hγ₁ hγ₁e
  obtain ⟨x₂, hx₂γ, hx₂w, hA₂⟩ := hA w₂ γ₂ hw₂ hγ₂ hγ₂e
  obtain ⟨⟨g₁, hg₁⟩, ⟨g₂, hg₂⟩⟩ := GE.qqg_of_entry hΓ hct R he h12 hw₁ hw₂ hall
  obtain ⟨c, gc, hc, hat⟩ := (GE.entry_loopLegs_at hΓ hct R he h12 hw₁ hw₂ hall).2 hk
  obtain ⟨-, -, x, hx, gx, hxg⟩ := (GE.uvSubsOf_card_loopLegs hwf R he).resolve_left
    (fun ⟨hv, _⟩ => absurd (hk.symm.trans hv) (by decide))
  have hwpf : ∀ w, (w = w₁ ∨ w = w₂) → (Γ.g.kind w).photonFlavor = none := by
    intro w hw
    rcases hw with h | h <;> rw [h] <;> simp [hg₁, hg₂, VertexKind.photonFlavor]
  have hxc : Γ.g.vtx x = c := by
    rcases hat x hx with h | h | h
    · rw [hwpf _ (.inl h)] at hxg; cases hxg
    · rw [hwpf _ (.inr h)] at hxg; cases hxg
    · exact h
  have hct' : Γ.g.kind c ≠ .target := by rw [hc]; simp
  have hcw₁ : c ≠ w₁ := fun h => by rw [h, hg₁] at hc; cases hc
  have hcw₂ : c ≠ w₂ := fun h => by rw [h, hg₂] at hc; cases hc
  obtain ⟨hc2, -⟩ := GE.current_legs hD hc
  obtain ⟨x', hx'x, hx'c, hHc, hvx'⟩ := GE.exists_other_of_card_two R hc2 hxc
  have hx'e : R.loopCoeff x' e.loop ≠ 0 := by
    rw [hvx', Pi.neg_apply, neg_ne_zero]; exact hx
  have hto : ∀ h, Γ.g.vtx h = c → R.loopCoeff h e.loop ≠ 0 →
      Γ.g.pair h = x₁ ∨ Γ.g.pair h = x₂ := fun h hh hhe => by
    have hp := hpe h hhe
    rcases hat _ hp with h' | h' | h'
    · have hm : Γ.g.pair h ∈ (Γ.g.halfEdgesAt w₁).filter
          fun x => R.loopCoeff x e.loop ≠ 0 := by
        simp [FGraph.halfEdgesAt, h', hp]
      rw [hA₁] at hm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h'' | h''
      · exfalso
        have : h = γ₂ := by rw [← Γ.g.pair_invol h, h'', hγ]
        exact hcw₂ (by rw [← hh, this, hγ₂])
      · exact .inl h''
    · have hm : Γ.g.pair h ∈ (Γ.g.halfEdgesAt w₂).filter
          fun x => R.loopCoeff x e.loop ≠ 0 := by
        simp [FGraph.halfEdgesAt, h', hp]
      rw [hA₂] at hm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h'' | h''
      · exfalso
        have : h = γ₁ := by rw [← Γ.g.pair_invol h, h'', hpγ]
        exact hcw₁ (by rw [← hh, this, hγ₁])
      · exact .inr h''
    · exfalso
      rcases hHc h hh with rfl | rfl
      · exact GE.pair_vtx_ne_of_two hD hct' hHc hxc hx'c h'
      · exact GE.pair_vtx_ne_of_two hD hct' (fun k hk => (hHc k hk).symm) hx'c hxc h'
  have hne : Γ.g.pair x ≠ Γ.g.pair x' := fun h =>
    hx'x (by rw [← Γ.g.pair_invol x', ← h, Γ.g.pair_invol])
  rcases hto x hxc hx with h1 | h1 <;> rcases hto x' hx'c hx'e with h2 | h2
  · exact absurd (h1.trans h2.symm) hne
  · exact ⟨c, gc, x, x', x₁, x₂, hc, hxc, hx'c, hx'x.symm, hx₁w, hx₂w, h1, h2, hx₁γ, hx₂γ⟩
  · exact ⟨c, gc, x', x, x₁, x₂, hc, hx'c, hxc, hx'x, hx₁w, hx₂w, h2, h1, hx₁γ, hx₂γ⟩
  · exact absurd (h1.trans h2.symm) hne

end DISFact
