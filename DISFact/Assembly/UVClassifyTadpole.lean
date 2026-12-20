import DISFact.Assembly.UVClassify

/-!
# Two-tadpole exclusion for the `k = 2` UV classification (B62 (b), B85 (a))

[R.15a.3.p3.h6s]–[R.15a.3.p3.h6t]: the coordinate half-edges of a momentum routing and the
count of the half-edges outside them (`2 nV − 2`, the lines of a spanning tree); with it, the
two-tadpole shape of [R.15a.3.p3.h6r] (a self-energy entry whose loop runs through a quark self-line
at one `g_s` vertex and a self-line at the other) is impossible, so both `g_s` vertices are `qqg`.
-/

namespace DISFact

variable {nf : ℕ}

/-- **[R.15a.3.p3.h6s] Coordinate half-edges** of a routing: the coordinate half-edge
`coord j` of each loop `j` and its pair. -/
def GE.MomentumRouting.coordSet {Γ : CutGraph nf} (R : GE.MomentumRouting Γ) :
    Finset (Fin Γ.g.nH) :=
  Finset.univ.image R.coord ∪ Finset.univ.image fun j => Γ.g.pair (R.coord j)

namespace GE.MomentumRouting

variable {Γ : CutGraph nf} (R : GE.MomentumRouting Γ)

/-- **[R.15a.3.p3.h6s1]** Membership in [R.15a.3.p3.h6s] `coordSet`. -/
theorem mem_coordSet {h : Fin Γ.g.nH} :
    h ∈ R.coordSet ↔ ∃ j, h = R.coord j ∨ h = Γ.g.pair (R.coord j) := by
  simp only [coordSet, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro (⟨j, rfl⟩ | ⟨j, rfl⟩)
    · exact ⟨j, .inl rfl⟩
    · exact ⟨j, .inr rfl⟩
  · rintro ⟨j, rfl | rfl⟩
    · exact .inl ⟨j, rfl⟩
    · exact .inr ⟨j, rfl⟩

/-- **[R.15a.3.p3.h6s2]** [R.15a.3.p3.h6s] `coordSet` is closed under `pair`. -/
theorem pair_mem_coordSet {h : Fin Γ.g.nH} (hh : h ∈ R.coordSet) :
    Γ.g.pair h ∈ R.coordSet := by
  obtain ⟨j, rfl | rfl⟩ := (R.mem_coordSet).1 hh
  · exact (R.mem_coordSet).2 ⟨j, .inr rfl⟩
  · exact (R.mem_coordSet).2 ⟨j, .inl (Γ.g.pair_invol _)⟩

/-- **[R.15a.3.p3.h6s3]** A half-edge of [R.15a.3.p3.h6s] `coordSet` carries a single loop with
coefficient `±1`. -/
theorem loopCoeff_of_mem_coordSet {h : Fin Γ.g.nH} (hh : h ∈ R.coordSet) :
    ∃ j, R.loopCoeff h = Pi.single j 1 ∨ R.loopCoeff h = -Pi.single j 1 := by
  obtain ⟨j, rfl | rfl⟩ := (R.mem_coordSet).1 hh
  · exact ⟨j, .inl (R.coord_loop j)⟩
  · exact ⟨j, .inr (by rw [R.pair_loop, R.coord_loop])⟩

/-- **[R.15a.3.p3.h6s4]** A half-edge of [R.15a.3.p3.h6s] `coordSet` carrying loop `u` carries
exactly `±u`. -/
theorem loopCoeff_eq_single_of_mem_coordSet {h : Fin Γ.g.nH} (hh : h ∈ R.coordSet)
    {u : Fin Γ.g.loops} (hu : R.loopCoeff h u ≠ 0) :
    R.loopCoeff h = Pi.single u 1 ∨ R.loopCoeff h = -Pi.single u 1 := by
  obtain ⟨j, hj⟩ := R.loopCoeff_of_mem_coordSet hh
  by_cases hju : j = u
  · subst hju; exact hj
  · exfalso; apply hu
    rcases hj with hj | hj <;> simp [hj, Ne.symm hju]

/-- **[R.15a.3.p3.h6s5]** A half-edge carrying no loop is outside [R.15a.3.p3.h6s] `coordSet`. -/
theorem not_mem_coordSet_of_loopCoeff_eq_zero {h : Fin Γ.g.nH} (hh : R.loopCoeff h = 0) :
    h ∉ R.coordSet := fun hm => by
  obtain ⟨j, hj | hj⟩ := R.loopCoeff_of_mem_coordSet hm
  · have := congrFun (hj.symm.trans hh) j; simp at this
  · have := congrFun (hj.symm.trans hh) j; simp at this

/-- **[R.15a.3.p3.h6s6]** Two half-edges of [R.15a.3.p3.h6s] `coordSet` with equal or opposite
loop coefficients lie on one line. -/
theorem eq_or_pair_of_mem_coordSet {h h' : Fin Γ.g.nH} (hh : h ∈ R.coordSet)
    (hh' : h' ∈ R.coordSet)
    (hv : R.loopCoeff h' = R.loopCoeff h ∨ R.loopCoeff h' = -R.loopCoeff h) :
    h' = h ∨ h' = Γ.g.pair h := by
  obtain ⟨j, hj⟩ := (R.mem_coordSet).1 hh
  obtain ⟨j', hj'⟩ := (R.mem_coordSet).1 hh'
  have hjj : j' = j := by
    by_contra hne
    have key : R.loopCoeff h' j' = 1 ∨ R.loopCoeff h' j' = -1 := by
      rcases hj' with rfl | rfl
      · simp [R.coord_loop]
      · simp [R.pair_loop, R.coord_loop]
    have key2 : R.loopCoeff h j' = 0 := by
      rcases hj with rfl | rfl
      · simp [R.coord_loop, hne]
      · simp [R.pair_loop, R.coord_loop, hne]
    rcases hv with hv | hv <;> rw [hv] at key <;> simp [key2] at key
  subst hjj
  rcases hj with rfl | rfl <;> rcases hj' with rfl | rfl
  · exact .inl rfl
  · exact .inr rfl
  · exact .inr (Γ.g.pair_invol _).symm
  · exact .inl rfl

/-- **[R.15a.3.p3.h6s7] Coordinate half-edges number twice the loops.** -/
theorem card_coordSet : R.coordSet.card = 2 * Γ.g.loops := by
  classical
  have hinj : Function.Injective R.coord := fun j j' h => by
    have := congrFun (R.coord_loop j') j
    rw [← h, R.coord_loop] at this
    by_contra hne
    simp [hne] at this
  have hinj' : Function.Injective fun j => Γ.g.pair (R.coord j) := fun j j' h => by
    apply hinj
    have := congrArg Γ.g.pair h
    simpa [Γ.g.pair_invol] using this
  have hdisj : Disjoint (Finset.univ.image R.coord)
      (Finset.univ.image fun j => Γ.g.pair (R.coord j)) := by
    rw [Finset.disjoint_left]
    rintro _ ha hb
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at ha hb
    obtain ⟨j, rfl⟩ := ha
    obtain ⟨j', hj'⟩ := hb
    have := congrFun (congrArg R.loopCoeff hj') j
    rw [R.pair_loop, R.coord_loop, R.coord_loop] at this
    by_cases hjj : j = j'
    · subst hjj; simp at this
    · simp [hjj] at this
  rw [coordSet, Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ hinj,
    Finset.card_image_of_injective _ hinj', Finset.card_univ, Fintype.card_fin]
  ring

/-- **[R.15a.3.p3.h6s8] Few non-coordinate half-edges:** in a well-formed graph with a vertex, at
most `2 nV − 2` half-edges lie outside [R.15a.3.p3.h6s] `coordSet` (`loops = nH/2 + 1 − nV`). -/
theorem card_compl_coordSet_le (hwf : Γ.g.WellFormed) (v : Fin Γ.g.nV) :
    R.coordSetᶜ.card + 2 ≤ 2 * Γ.g.nV := by
  classical
  have h1 := Finset.card_add_card_compl R.coordSet
  rw [Fintype.card_fin, R.card_coordSet] at h1
  obtain ⟨k, hk⟩ := GE.even_card_of_pair_closed hwf Finset.univ (fun h _ => Finset.mem_univ _)
  rw [Finset.card_univ, Fintype.card_fin] at hk
  have hv := v.2
  have hl : Γ.g.loops = Γ.g.nH / 2 + 1 - Γ.g.nV := rfl
  omega

end GE.MomentumRouting

/-- **[R.15a.3.p3.h6s9]** Quark-likeness is invariant under `dual`. -/
theorem FieldKind.quarkLike_dual_iff (F : FieldKind nf) :
    (∃ g, F.dual = .quark g ∨ F.dual = .antiquark g) ↔ ∃ g, F = .quark g ∨ F = .antiquark g := by
  cases F <;> simp [FieldKind.dual]

/-- **[R.15a.3.p3.h6s10] Legs of a current vertex:** two, both quark-like. -/
theorem GE.current_legs {Γ : CutGraph nf} (hD : Γ.IsDIS) {v : Fin Γ.g.nV} {g : Fin nf}
    (hv : Γ.g.kind v = .current g) :
    (Γ.g.halfEdgesAt v).card = 2 ∧ ∀ h, Γ.g.vtx h = v →
      ∃ g', Γ.g.field h = .quark g' ∨ Γ.g.field h = .antiquark g' := by
  classical
  have hmap : (Γ.g.halfEdgesAt v).val.map Γ.g.field = {.quark g, .antiquark g} := by
    rcases hD.wf.signature v ({.quark g, .antiquark g} : Multiset (FieldKind nf))
        (by rw [hv]; rfl) with hm | ⟨a, ha, -⟩
    · exact hm
    · exact absurd ha (hD.no_pdfOp v a)
  refine ⟨?_, fun h hh => ?_⟩
  · have := congrArg Multiset.card hmap
    simpa using this
  · have hmem : Γ.g.field h ∈ (Γ.g.halfEdgesAt v).val.map Γ.g.field :=
      Multiset.mem_map_of_mem _ (by simp [FGraph.halfEdgesAt, hh])
    rw [hmap] at hmem
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hmem
    exact ⟨g, hmem⟩

/-- **[R.15a.3.p3.h6s11] A `qqg` vertex has a gluon leg.** -/
theorem GE.exists_gluon_of_qqg {Γ : CutGraph nf} (hwf : Γ.g.WellFormed) (hD : Γ.IsDIS)
    {v : Fin Γ.g.nV} {g : Fin nf} (hv : Γ.g.kind v = .qqg g) :
    ∃ h, Γ.g.vtx h = v ∧ Γ.g.field h = .gluon := by
  classical
  have hmap : (Γ.g.halfEdgesAt v).val.map Γ.g.field = {.quark g, .antiquark g, .gluon} := by
    rcases hwf.signature v ({.quark g, .antiquark g, .gluon} : Multiset (FieldKind nf))
        (by rw [hv]; rfl) with hm | ⟨a, ha, -⟩
    · exact hm
    · exact absurd ha (hD.no_pdfOp v a)
  have hmem : (FieldKind.gluon : FieldKind nf) ∈ (Γ.g.halfEdgesAt v).val.map Γ.g.field := by
    rw [hmap]; simp
  obtain ⟨h, hh, hf⟩ := Multiset.mem_map.mp hmem
  exact ⟨h, by simpa [FGraph.halfEdgesAt] using hh, hf⟩

/-- **[R.15a.3.p3.h6s12] A self-line at a vertex of at most three legs** (DIS graph, vertex not the
target): the third leg `y` exists (else the vertex alone is a closed cover, [R.15a.3.p3.h4l]),
the legs are exactly `x`, `pair x`, `y`, and `y` carries no loop momentum (conservation). -/
theorem GE.selfLine_third {Γ : CutGraph nf} (hD : Γ.IsDIS) (R : GE.MomentumRouting Γ)
    {w : Fin Γ.g.nV} (hwt : Γ.g.kind w ≠ .target) (h3 : (Γ.g.halfEdgesAt w).card ≤ 3)
    {x : Fin Γ.g.nH} (hx : Γ.g.vtx x = w) (hpx : Γ.g.vtx (Γ.g.pair x) = w) :
    ∃ y, Γ.g.vtx y = w ∧ y ≠ x ∧ y ≠ Γ.g.pair x ∧ R.loopCoeff y = 0 ∧
      ∀ h, Γ.g.vtx h = w → h = x ∨ h = Γ.g.pair x ∨ h = y := by
  classical
  have hxx : x ≠ Γ.g.pair x := fun h => hD.wf.no_external x h.symm
  obtain ⟨y, hyw, hyx, hypx⟩ : ∃ y, Γ.g.vtx y = w ∧ y ≠ x ∧ y ≠ Γ.g.pair x := by
    by_contra hno
    push Not at hno
    refine GE.false_of_closed_cover hD (fun h => Γ.g.vtx h = w) (fun h hh => ?_)
      (fun h hh => by rw [hh]; exact hwt) ⟨x, hx⟩ (fun h k hh hk => hk.trans hh)
    by_cases h1 : h = x
    · rw [h1]; exact hpx
    · rw [hno h hh h1, Γ.g.pair_invol]; exact hx
  have hsub : ({x, Γ.g.pair x, y} : Finset _) ⊆ Γ.g.halfEdgesAt w := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    simp only [FGraph.halfEdgesAt, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hz with rfl | rfl | rfl <;> assumption
  have hnm : x ∉ ({Γ.g.pair x, y} : Finset _) := by simp [hxx, hyx.symm]
  have hcard : ({x, Γ.g.pair x, y} : Finset _).card = 3 := by
    rw [Finset.card_insert_of_notMem hnm, Finset.card_pair hypx.symm]
  have hEq := Finset.eq_of_subset_of_card_le hsub (by omega)
  have hmem : ∀ h, Γ.g.vtx h = w → h = x ∨ h = Γ.g.pair x ∨ h = y := fun h hh => by
    have : h ∈ Γ.g.halfEdgesAt w := by simp [FGraph.halfEdgesAt, hh]
    rw [← hEq] at this; simpa using this
  refine ⟨y, hyw, hyx, hypx, ?_, hmem⟩
  have hc := R.cons_loop w
  rw [← hEq, Finset.sum_insert hnm, Finset.sum_pair hypx.symm, R.pair_loop] at hc
  rw [← add_assoc, add_neg_cancel, zero_add] at hc
  exact hc

/-- **[R.15a.3.p3.h6s13] The other leg of a two-legged vertex** carries the opposite loop
coefficients. -/
theorem GE.exists_other_of_card_two {Γ : CutGraph nf} (R : GE.MomentumRouting Γ)
    {v : Fin Γ.g.nV} (h2 : (Γ.g.halfEdgesAt v).card = 2) {s : Fin Γ.g.nH} (hs : Γ.g.vtx s = v) :
    ∃ t, t ≠ s ∧ Γ.g.vtx t = v ∧ (∀ h, Γ.g.vtx h = v → h = s ∨ h = t) ∧
      R.loopCoeff t = -R.loopCoeff s := by
  classical
  obtain ⟨a, b, hab, hH⟩ := Finset.card_eq_two.mp h2
  have hmem : ∀ h, Γ.g.vtx h = v ↔ h = a ∨ h = b := fun h => by
    have : h ∈ Γ.g.halfEdgesAt v ↔ h ∈ ({a, b} : Finset _) := by rw [hH]
    simpa [FGraph.halfEdgesAt] using this
  have hc := R.cons_loop v
  rw [hH, Finset.sum_pair hab] at hc
  have hneg : ∀ {c d : Fin Γ.g.loops → ℤ}, c + d = 0 → d = -c := fun hcd => by
    funext i; have := congrFun hcd i; simp only [Pi.add_apply, Pi.zero_apply] at this
    simp only [Pi.neg_apply]; omega
  rcases (hmem s).1 hs with rfl | rfl
  · refine ⟨b, hab.symm, (hmem b).2 (.inr rfl), fun h hh => (hmem h).1 hh, hneg hc⟩
  · refine ⟨a, hab, (hmem a).2 (.inl rfl), fun h hh => ((hmem h).1 hh).symm, ?_⟩
    exact hneg (by rw [add_comm]; exact hc)

/-- **[R.15a.3.p3.h6s14] A two-legged non-target vertex has no self-line** (DIS graph; else it is a
closed cover, [R.15a.3.p3.h4l]). -/
theorem GE.pair_vtx_ne_of_two {Γ : CutGraph nf} (hD : Γ.IsDIS) {v : Fin Γ.g.nV}
    (hvt : Γ.g.kind v ≠ .target) {s t : Fin Γ.g.nH}
    (hH : ∀ h, Γ.g.vtx h = v → h = s ∨ h = t) (hs : Γ.g.vtx s = v) (ht : Γ.g.vtx t = v)
    (hps : Γ.g.vtx (Γ.g.pair s) = v) : False := by
  have hst : Γ.g.pair s = t := by
    rcases hH _ hps with h | h
    · exact absurd h (hD.wf.no_external s)
    · exact h
  refine GE.false_of_closed_cover hD (fun h => Γ.g.vtx h = v) (fun h hh => ?_)
    (fun h hh => by rw [hh]; exact hvt) ⟨s, hs⟩ (fun h k hh hk => hk.trans hh)
  rcases hH h hh with rfl | rfl
  · exact hps
  · rw [← hst, Γ.g.pair_invol]; exact hs

/-- **[R.15a.3.p3.h6s15] A two-legged non-target vertex has a non-coordinate leg:** its legs carry
opposite coefficients, so both in [R.15a.3.p3.h6s] `coordSet` would make them one line
([R.15a.3.p3.h6s6]), a self-line ([R.15a.3.p3.h6s14]). -/
theorem GE.not_both_coordSet {Γ : CutGraph nf} (hD : Γ.IsDIS) (R : GE.MomentumRouting Γ)
    {v : Fin Γ.g.nV} (hvt : Γ.g.kind v ≠ .target) {s t : Fin Γ.g.nH} (hts : t ≠ s)
    (hH : ∀ h, Γ.g.vtx h = v → h = s ∨ h = t) (hs : Γ.g.vtx s = v) (ht : Γ.g.vtx t = v)
    (hv : R.loopCoeff t = -R.loopCoeff s) : s ∉ R.coordSet ∨ t ∉ R.coordSet := by
  by_contra hno
  push Not at hno
  rcases R.eq_or_pair_of_mem_coordSet hno.1 hno.2 (.inr hv) with h | h
  · exact hts h
  · exact GE.pair_vtx_ne_of_two hD hvt hH hs ht (by rw [← h]; exact ht)

/-- **[R.15a.3.p3.h6t] No two-tadpole shape** (B62 (b), step 1; B85 (a)): in the setting of
[R.15a.3.p3.h6r], a self-energy entry forces `w₁` to be a `qqg` vertex. Otherwise ([R.15a.3.p3.h6r])
the entry loop runs through a self-line at each of `w₁`, `w₂`; their third legs carry no loop and
end at the target (not at a current: no gluon slot; not at each other: [R.15a.3.p3.h4l]). At most
one of the two self-lines is a coordinate line (both would be `±e.loop`, [R.15a.3.p3.h6s4]), each
current has a non-coordinate leg ([R.15a.3.p3.h6s15]), and the lines through the currents give one
more: at least `9 > 2·5 − 2` half-edges lie outside `coordSet`, against [R.15a.3.p3.h6s8]. -/
theorem GE.false_of_selfEnergy_tadpoles {Γ : CutGraph nf} (hΓ : Γ ∈ disGraphs nf 2)
    (hct : ∀ v, (Γ.g.kind v).ctOrder = none) (R : GE.MomentumRouting Γ) {e : GE.UVSub Γ}
    (he : e ∈ GE.uvSubsOf R) (hk : e.kind = .selfEnergy) {w₁ w₂ : Fin Γ.g.nV} (h12 : w₁ ≠ w₂)
    (hw₁ : 0 < (Γ.g.kind w₁).gPower) (hw₂ : 0 < (Γ.g.kind w₂).gPower)
    (hall : ∀ w, (Γ.g.kind w).gPower ≠ 0 → w = w₁ ∨ w = w₂)
    (hq₁ : ∀ g, Γ.g.kind w₁ ≠ .qqg g) : False := by
  classical
  have hD : Γ.IsDIS := by
    simp only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hΓ; exact hΓ.1
  have hwf := hD.wf
  obtain ⟨⟨x₂, hx₂e, hx₂w, hpx₂w, g₂, hf₂⟩, htad⟩ :=
    GE.selfEnergy_tadpoles_of_not_qqg hΓ hct R he hk h12 hw₁ hw₂ hall hq₁
  obtain ⟨u, p, q, htgt, -, hps, hqs, ⟨gp, hp⟩, ⟨gq, hq⟩, -, hcov⟩ := CtGraphs.noCtSetup hD hct
  have hle := GE.gPower_le_one_of_entry hΓ hct R he
  have hku : Γ.g.kind u = .target := (htgt u).2 rfl
  have hnt : ∀ w, 0 < (Γ.g.kind w).gPower → Γ.g.kind w ≠ .target := fun w hw h => by
    rw [h] at hw; simp [VertexKind.gPower] at hw
  have hnc : ∀ w, 0 < (Γ.g.kind w).gPower → ∀ g, Γ.g.kind w ≠ .current g := fun w hw g h => by
    rw [h] at hw; simp [VertexKind.gPower] at hw
  have hpt : Γ.g.kind p ≠ .target := by rw [hp]; simp
  have hqt : Γ.g.kind q ≠ .target := by rw [hq]; simp
  have hup : u ≠ p := fun h => by rw [h, hp] at hku; cases hku
  have huq : u ≠ q := fun h => by rw [h, hq] at hku; cases hku
  have hpq : p ≠ q := fun h => by rw [h, hqs] at hps; cases hps
  have hw₁u : w₁ ≠ u := fun h => hnt w₁ hw₁ (by rw [h]; exact hku)
  have hw₂u : w₂ ≠ u := fun h => hnt w₂ hw₂ (by rw [h]; exact hku)
  have hw₁p : w₁ ≠ p := fun h => hnc w₁ hw₁ gp (by rw [h]; exact hp)
  have hw₂p : w₂ ≠ p := fun h => hnc w₂ hw₂ gp (by rw [h]; exact hp)
  have hw₁q : w₁ ≠ q := fun h => hnc w₁ hw₁ gq (by rw [h]; exact hq)
  have hw₂q : w₂ ≠ q := fun h => hnc w₂ hw₂ gq (by rw [h]; exact hq)
  have hV : ∀ v, v = u ∨ v = p ∨ v = q ∨ v = w₁ ∨ v = w₂ := fun v => by
    rcases hcov v with h | h | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h))
    · rcases hall v h.ne' with h' | h'
      · exact .inr (.inr (.inr (.inl h')))
      · exact .inr (.inr (.inr (.inr h')))
  have hP : ∀ {a b : Fin Γ.g.nH}, Γ.g.pair a = b → a = Γ.g.pair b := fun h => by
    rw [← h, Γ.g.pair_invol]
  have hne : ∀ a b : Fin Γ.g.nH, Γ.g.vtx a ≠ Γ.g.vtx b → Γ.g.pair a ≠ Γ.g.pair b :=
    fun a b h hab => h (by rw [hP hab, Γ.g.pair_invol])
  -- the legs at the `g_s` vertices
  have h3 : ∀ w, 0 < (Γ.g.kind w).gPower → (Γ.g.halfEdgesAt w).card ≤ 3 := fun w hw => by
    have := GE.card_halfEdgesAt_le_gPower_add_two hwf w (hnt w hw); have := hle w; omega
  have hc1 := GE.card_loopLegs_gVertex_two hΓ R he w₁ hw₁
  obtain ⟨x₁, hx₁⟩ := Finset.card_pos.mp (lt_of_lt_of_eq two_pos hc1.symm)
  simp only [Finset.mem_filter, FGraph.halfEdgesAt, Finset.mem_univ, true_and] at hx₁
  obtain ⟨hx₁w, hx₁e⟩ := hx₁
  have hpx₁w := htad x₁ hx₁e hx₁w
  obtain ⟨y₁, hy₁w, hy₁x, hy₁px, hy₁0, hH₁⟩ :=
    GE.selfLine_third hD R (hnt w₁ hw₁) (h3 w₁ hw₁) hx₁w hpx₁w
  obtain ⟨y₂, hy₂w, hy₂x, hy₂px, hy₂0, hH₂⟩ :=
    GE.selfLine_third hD R (hnt w₂ hw₂) (h3 w₂ hw₂) hx₂w hpx₂w
  have hxx₁ : x₁ ≠ Γ.g.pair x₁ := fun h => hwf.no_external x₁ h.symm
  have hxx₂ : x₂ ≠ Γ.g.pair x₂ := fun h => hwf.no_external x₂ h.symm
  -- fields
  have hQL : ∀ h, (∃ g, Γ.g.field (Γ.g.pair h) = .quark g ∨
      Γ.g.field (Γ.g.pair h) = .antiquark g) ↔
      ∃ g, Γ.g.field h = .quark g ∨ Γ.g.field h = .antiquark g := fun h => by
    rw [hwf.dual]; exact FieldKind.quarkLike_dual_iff _
  have hy₁f : ¬ ∃ g, Γ.g.field y₁ = .quark g ∨ Γ.g.field y₁ = .antiquark g := fun hf => by
    obtain ⟨g, hg⟩ := CtGraphs.kind_qqg_of_quarkLeg hD hct hf
      (by rw [hy₁w]; exact hnt w₁ hw₁) (by rw [hy₁w]; exact hnc w₁ hw₁)
    rw [hy₁w] at hg; exact hq₁ g hg
  obtain ⟨gw, hg₂⟩ := CtGraphs.kind_qqg_of_quarkLeg hD hct ⟨g₂, hf₂⟩
    (by rw [hx₂w]; exact hnt w₂ hw₂) (by rw [hx₂w]; exact hnc w₂ hw₂)
  rw [hx₂w] at hg₂
  obtain ⟨z, hzw, hzg⟩ := GE.exists_gluon_of_qqg hwf hD hg₂
  have hy₂g : Γ.g.field y₂ = .gluon := by
    rcases hH₂ z hzw with rfl | rfl | rfl
    · rcases hf₂ with h | h <;> simp [h] at hzg
    · rw [hwf.dual] at hzg; rcases hf₂ with h | h <;> simp [h, FieldKind.dual] at hzg
    · exact hzg
  have hy₂f : ¬ ∃ g, Γ.g.field y₂ = .quark g ∨ Γ.g.field y₂ = .antiquark g := by
    rw [hy₂g]; simp
  obtain ⟨hp2, hpQ⟩ := GE.current_legs hD hp
  obtain ⟨hq2, hqQ⟩ := GE.current_legs hD hq
  have hnotpq : ∀ h, ¬ (∃ g, Γ.g.field h = .quark g ∨ Γ.g.field h = .antiquark g) →
      Γ.g.vtx h ≠ p ∧ Γ.g.vtx h ≠ q := fun h hh =>
    ⟨fun e => hh (hpQ h e), fun e => hh (hqQ h e)⟩
  have hntW : ∀ k, (Γ.g.vtx k = w₁ ∨ Γ.g.vtx k = w₂) → Γ.g.kind (Γ.g.vtx k) ≠ .target :=
    fun k hk => by
      rcases hk with hk | hk
      · rw [hk]; exact hnt w₁ hw₁
      · rw [hk]; exact hnt w₂ hw₂
  -- the third legs end at the target
  have hpy₁u : Γ.g.vtx (Γ.g.pair y₁) = u := by
    rcases hV (Γ.g.vtx (Γ.g.pair y₁)) with h | h | h | h | h
    · exact h
    · exact absurd h (hnotpq _ (fun hf => hy₁f ((hQL y₁).1 hf))).1
    · exact absurd h (hnotpq _ (fun hf => hy₁f ((hQL y₁).1 hf))).2
    · exfalso
      rcases hH₁ _ h with h' | h' | h'
      · exact hy₁px (hP h')
      · exact hy₁x (by rw [hP h', Γ.g.pair_invol])
      · exact hwf.no_external y₁ h'
    · exfalso
      rcases hH₂ _ h with h' | h' | h'
      · exact h12 (by rw [← hy₁w, hP h', hpx₂w])
      · exact h12 (by rw [← hy₁w, hP h', Γ.g.pair_invol, hx₂w])
      · refine GE.false_of_closed_cover hD (fun k => Γ.g.vtx k = w₁ ∨ Γ.g.vtx k = w₂)
          (fun k hk => ?_) hntW ⟨x₁, .inl hx₁w⟩ (fun k l hk hl => by rw [hl]; exact hk)
        rcases hk with hk | hk
        · rcases hH₁ k hk with rfl | rfl | rfl
          · exact .inl hpx₁w
          · rw [Γ.g.pair_invol]; exact .inl hx₁w
          · exact .inr h
        · rcases hH₂ k hk with rfl | rfl | rfl
          · exact .inr hpx₂w
          · rw [Γ.g.pair_invol]; exact .inr hx₂w
          · rw [← h', Γ.g.pair_invol]; exact .inl hy₁w
  have hpy₂u : Γ.g.vtx (Γ.g.pair y₂) = u := by
    rcases hV (Γ.g.vtx (Γ.g.pair y₂)) with h | h | h | h | h
    · exact h
    · exact absurd h (hnotpq _ (fun hf => hy₂f ((hQL y₂).1 hf))).1
    · exact absurd h (hnotpq _ (fun hf => hy₂f ((hQL y₂).1 hf))).2
    · exfalso
      rcases hH₁ _ h with h' | h' | h'
      · exact h12 (by rw [← hy₂w, hP h', hpx₁w])
      · exact h12 (by rw [← hy₂w, hP h', Γ.g.pair_invol, hx₁w])
      · exact hw₂u (by rw [← hy₂w, hP h', hpy₁u])
    · exfalso
      rcases hH₂ _ h with h' | h' | h'
      · exact hy₂px (hP h')
      · exact hy₂x (by rw [hP h', Γ.g.pair_invol])
      · exact hwf.no_external y₂ h'
  -- coordinate half-edges
  set C := R.coordSet with hCdef
  have hy₁C : y₁ ∉ C := R.not_mem_coordSet_of_loopCoeff_eq_zero hy₁0
  have hy₂C : y₂ ∉ C := R.not_mem_coordSet_of_loopCoeff_eq_zero hy₂0
  have hpC : ∀ h, h ∉ C → Γ.g.pair h ∉ C := fun h hh hp' => hh (by
    have := R.pair_mem_coordSet hp'; rwa [Γ.g.pair_invol] at this)
  have hself : x₁ ∉ C ∨ x₂ ∉ C := by
    by_contra hno
    push Not at hno
    have h1 := R.loopCoeff_eq_single_of_mem_coordSet hno.1 hx₁e
    have h2 := R.loopCoeff_eq_single_of_mem_coordSet hno.2 hx₂e
    have hv : R.loopCoeff x₂ = R.loopCoeff x₁ ∨ R.loopCoeff x₂ = -R.loopCoeff x₁ := by
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> simp [h1, h2]
    rcases R.eq_or_pair_of_mem_coordSet hno.1 hno.2 hv with h | h
    · exact h12 (by rw [← hx₁w, ← h, hx₂w])
    · exact h12 (by rw [← hpx₁w, ← h, hx₂w])
  -- the count
  have hCc : Cᶜ.card + 2 ≤ 2 * Γ.g.nV := R.card_compl_coordSet_le hwf u
  obtain ⟨f, hf⟩ : ∃ f : Fin Γ.g.nV → ℕ,
      ∀ v, f v = (Cᶜ.filter fun h => Γ.g.vtx h = v).card := ⟨_, fun _ => rfl⟩
  have hsum : Cᶜ.card = ∑ v, f v := by
    rw [Finset.card_eq_sum_card_fiberwise (f := Γ.g.vtx) (t := Finset.univ) (by intro x _; simp)]
    exact Finset.sum_congr rfl fun v _ => (hf v).symm
  have hU : (Finset.univ : Finset (Fin Γ.g.nV)) = {u, p, q, w₁, w₂} := by
    ext v
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact hV v
  have hn1 : u ∉ ({p, q, w₁, w₂} : Finset _) := by simp [hup, huq, hw₁u.symm, hw₂u.symm]
  have hn2 : p ∉ ({q, w₁, w₂} : Finset _) := by simp [hpq, hw₁p.symm, hw₂p.symm]
  have hn3 : q ∉ ({w₁, w₂} : Finset _) := by simp [hw₁q.symm, hw₂q.symm]
  have hnV : Γ.g.nV = 5 := by
    have h := Finset.card_univ (α := Fin Γ.g.nV)
    rw [Fintype.card_fin, hU] at h
    rw [← h, Finset.card_insert_of_notMem hn1, Finset.card_insert_of_notMem hn2,
      Finset.card_insert_of_notMem hn3, Finset.card_pair h12]
  have hsum5 : Cᶜ.card = f u + (f p + (f q + (f w₁ + f w₂))) := by
    rw [hsum, hU, Finset.sum_insert hn1, Finset.sum_insert hn2, Finset.sum_insert hn3,
      Finset.sum_pair h12]
  have hlb : ∀ v (S : Finset (Fin Γ.g.nH)), (∀ h ∈ S, h ∉ C ∧ Γ.g.vtx h = v) → S.card ≤ f v :=
    fun v S hS => by
      rw [hf]
      exact Finset.card_le_card fun h hh => by
        simp only [Finset.mem_filter, Finset.mem_compl]; exact hS h hh
  have hlb1 : ∀ v h, h ∉ C → Γ.g.vtx h = v → 1 ≤ f v := fun v h hC hv => by
    have := hlb v {h} (by simp [hC, hv]); simpa using this
  have hlb2 : ∀ v a b, a ≠ b → a ∉ C → b ∉ C → Γ.g.vtx a = v → Γ.g.vtx b = v → 2 ≤ f v :=
    fun v a b hab ha hb hav hbv => by
      have := hlb v {a, b} (by
        intro h hh; simp only [Finset.mem_insert, Finset.mem_singleton] at hh
        rcases hh with rfl | rfl
        · exact ⟨ha, hav⟩
        · exact ⟨hb, hbv⟩)
      rwa [Finset.card_pair hab] at this
  have hlb3 : ∀ v a b c, a ≠ b → a ≠ c → b ≠ c → a ∉ C → b ∉ C → c ∉ C → Γ.g.vtx a = v →
      Γ.g.vtx b = v → Γ.g.vtx c = v → 3 ≤ f v :=
    fun v a b c hab hac hbc ha hb hc hav hbv hcv => by
      have := hlb v {a, b, c} (by
        intro h hh; simp only [Finset.mem_insert, Finset.mem_singleton] at hh
        rcases hh with rfl | rfl | rfl
        · exact ⟨ha, hav⟩
        · exact ⟨hb, hbv⟩
        · exact ⟨hc, hcv⟩)
      rwa [Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_pair hbc] at this
  have hw : 4 ≤ f w₁ + f w₂ := by
    rcases hself with hC1 | hC2
    · have a := hlb3 w₁ _ _ _ hxx₁ hy₁x.symm hy₁px.symm hC1 (hpC _ hC1) hy₁C hx₁w hpx₁w hy₁w
      have b := hlb1 w₂ y₂ hy₂C hy₂w
      omega
    · have a := hlb3 w₂ _ _ _ hxx₂ hy₂x.symm hy₂px.symm hC2 (hpC _ hC2) hy₂C hx₂w hpx₂w hy₂w
      have b := hlb1 w₁ y₁ hy₁C hy₁w
      omega
  have hu2 : 2 ≤ f u := hlb2 u _ _ (hne _ _ (by rw [hy₁w, hy₂w]; exact h12)) (hpC _ hy₁C)
    (hpC _ hy₂C) hpy₁u hpy₂u
  -- the current legs
  have hex : ∀ v, (Γ.g.halfEdgesAt v).card = 2 → ∃ s, Γ.g.vtx s = v := fun v h2 => by
    obtain ⟨s, hs⟩ := Finset.card_pos.mp (lt_of_lt_of_eq two_pos h2.symm)
    exact ⟨s, by simpa [FGraph.halfEdgesAt] using hs⟩
  obtain ⟨s₀, hs₀⟩ := hex p hp2
  obtain ⟨t₀, ht₀, ht₀p, hHp₀, hvt₀⟩ := GE.exists_other_of_card_two R hp2 hs₀
  obtain ⟨s, t, hts, hsp, htp, hHp, hvt, hsC⟩ : ∃ s t, t ≠ s ∧ Γ.g.vtx s = p ∧
      Γ.g.vtx t = p ∧ (∀ h, Γ.g.vtx h = p → h = s ∨ h = t) ∧
      R.loopCoeff t = -R.loopCoeff s ∧ s ∉ C := by
    rcases GE.not_both_coordSet hD R hpt ht₀ hHp₀ hs₀ ht₀p hvt₀ with h | h
    · exact ⟨s₀, t₀, ht₀, hs₀, ht₀p, hHp₀, hvt₀, h⟩
    · exact ⟨t₀, s₀, ht₀.symm, ht₀p, hs₀, fun h hh => (hHp₀ h hh).symm,
        by rw [hvt₀, neg_neg], h⟩
  have hp1 : 1 ≤ f p := hlb1 p s hsC hsp
  have hpsQ := (hQL s).2 (hpQ s hsp)
  rcases hV (Γ.g.vtx (Γ.g.pair s)) with hl | hl | hl | hl | hl
  · -- the line of `s` ends at the target
    obtain ⟨sq, hsq⟩ := hex q hq2
    obtain ⟨tq, htq, htqq, hHq, hvtq⟩ := GE.exists_other_of_card_two R hq2 hsq
    have hq1 : 1 ≤ f q := by
      rcases GE.not_both_coordSet hD R hqt htq hHq hsq htqq hvtq with h | h
      · exact hlb1 q sq h hsq
      · exact hlb1 q tq h htqq
    have hu3 : 3 ≤ f u := hlb3 u _ _ _ (hne _ _ (by rw [hy₁w, hy₂w]; exact h12))
      (hne _ _ (by rw [hy₁w, hsp]; exact hw₁p)) (hne _ _ (by rw [hy₂w, hsp]; exact hw₂p))
      (hpC _ hy₁C) (hpC _ hy₂C) (hpC _ hsC) hpy₁u hpy₂u hl
    omega
  · exact GE.pair_vtx_ne_of_two hD hpt hHp hsp htp hl
  · -- the line of `s` ends at the other current
    obtain ⟨t', ht's, ht'q, hHq, hvt'⟩ := GE.exists_other_of_card_two R hq2 hl
    have hpq3 : 3 ≤ f p + f q := by
      by_cases htC : t ∈ C
      · have ht'C : t' ∉ C := by
          intro ht'C
          rcases R.eq_or_pair_of_mem_coordSet htC ht'C
              (.inr (by rw [hvt', R.pair_loop, hvt])) with h | h
          · exact hpq (by rw [← htp, ← h, ht'q])
          · refine GE.false_of_closed_cover hD (fun k => Γ.g.vtx k = p ∨ Γ.g.vtx k = q)
              (fun k hk => ?_) (fun k hk => by
                rcases hk with hk | hk
                · rw [hk]; exact hpt
                · rw [hk]; exact hqt) ⟨s, .inl hsp⟩ (fun k l hk hl => by rw [hl]; exact hk)
            rcases hk with hk | hk
            · rcases hHp k hk with rfl | rfl
              · exact .inr hl
              · rw [← Γ.g.pair_invol k, ← h] at *; exact .inr ht'q
            · rcases hHq k hk with rfl | rfl
              · rw [Γ.g.pair_invol]; exact .inl hsp
              · rw [h, Γ.g.pair_invol]; exact .inl htp
        have := hlb2 q _ _ ht's.symm (hpC _ hsC) ht'C hl ht'q
        omega
      · have := hlb2 p _ _ hts.symm hsC htC hsp htp
        have := hlb1 q _ (hpC _ hsC) hl
        omega
    omega
  · exfalso
    obtain ⟨g, hg⟩ := CtGraphs.kind_qqg_of_quarkLeg hD hct hpsQ
      (by rw [hl]; exact hnt w₁ hw₁) (by rw [hl]; exact hnc w₁ hw₁)
    rw [hl] at hg; exact hq₁ g hg
  · exfalso
    rcases hH₂ _ hl with h' | h' | h'
    · exact hw₂p (by rw [← hsp, hP h', hpx₂w])
    · exact hw₂p (by rw [← hsp, hP h', Γ.g.pair_invol, hx₂w])
    · rw [h', hy₂g] at hpsQ; simp at hpsQ

/-- **[R.15a.3.p3.h6u] Both `g_s` vertices are `qqg` for a self-energy entry** (B62 (b), step 1):
[R.15a.3.p3.h6t] applied to `w₁` and to `w₂`. -/
theorem GE.qqg_of_selfEnergy {Γ : CutGraph nf} (hΓ : Γ ∈ disGraphs nf 2)
    (hct : ∀ v, (Γ.g.kind v).ctOrder = none) (R : GE.MomentumRouting Γ) {e : GE.UVSub Γ}
    (he : e ∈ GE.uvSubsOf R) (hk : e.kind = .selfEnergy) {w₁ w₂ : Fin Γ.g.nV} (h12 : w₁ ≠ w₂)
    (hw₁ : 0 < (Γ.g.kind w₁).gPower) (hw₂ : 0 < (Γ.g.kind w₂).gPower)
    (hall : ∀ w, (Γ.g.kind w).gPower ≠ 0 → w = w₁ ∨ w = w₂) :
    (∃ g, Γ.g.kind w₁ = .qqg g) ∧ ∃ g, Γ.g.kind w₂ = .qqg g := by
  constructor
  · by_contra h
    push Not at h
    exact GE.false_of_selfEnergy_tadpoles hΓ hct R he hk h12 hw₁ hw₂ hall h
  · by_contra h
    push Not at h
    exact GE.false_of_selfEnergy_tadpoles hΓ hct R he hk h12.symm hw₂ hw₁
      (fun w hw => (hall w hw).symm) h

/-- **[R.15a.3.p3.h6v1] Three legs:** at a vertex of at most three half-edges, three distinct
half-edges `a`, `b`, `y` there are all of them, and their loop coefficients sum to zero. -/
theorem GE.legs_of_three {Γ : CutGraph nf} (R : GE.MomentumRouting Γ) {w : Fin Γ.g.nV}
    (h3 : (Γ.g.halfEdgesAt w).card ≤ 3) {a b y : Fin Γ.g.nH} (ha : Γ.g.vtx a = w)
    (hb : Γ.g.vtx b = w) (hy : Γ.g.vtx y = w) (hab : a ≠ b) (hay : a ≠ y) (hby : b ≠ y) :
    (∀ h, Γ.g.vtx h = w → h = a ∨ h = b ∨ h = y) ∧
      R.loopCoeff a + (R.loopCoeff b + R.loopCoeff y) = 0 := by
  classical
  have hsub : ({a, b, y} : Finset _) ⊆ Γ.g.halfEdgesAt w := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    simp only [FGraph.halfEdgesAt, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hz with rfl | rfl | rfl <;> assumption
  have hnm : a ∉ ({b, y} : Finset _) := by simp [hab, hay]
  have hcard : ({a, b, y} : Finset _).card = 3 := by
    rw [Finset.card_insert_of_notMem hnm, Finset.card_pair hby]
  have hEq := Finset.eq_of_subset_of_card_le hsub (by omega)
  refine ⟨fun h hh => ?_, ?_⟩
  · have : h ∈ Γ.g.halfEdgesAt w := by simp [FGraph.halfEdgesAt, hh]
    rw [← hEq] at this; simpa using this
  · have hc := R.cons_loop w
    rwa [← hEq, Finset.sum_insert hnm, Finset.sum_pair hby] at hc

/-- **[R.15a.3.p3.h6v] No vertex-entry tadpole** (B62 (b), step 1; B85 (a)): in the setting of
[R.15a.3.p3.h6q], a vertex entry forces `w₁` to be a `qqg` vertex. Otherwise the current `c` of
[R.15a.3.p3.h6q] has both legs on the loop with both lines ending at `w₂` (not at `w₁`, which has
no quark slot), so the loop meets `w₁` in a self-line; the third legs carry no loop and end at the
target, and the count of [R.15a.3.p3.h6t] gives `9 > 2·5 − 2` non-coordinate half-edges. -/
theorem GE.false_of_vertex_tadpole {Γ : CutGraph nf} (hΓ : Γ ∈ disGraphs nf 2)
    (hct : ∀ v, (Γ.g.kind v).ctOrder = none) (R : GE.MomentumRouting Γ) {e : GE.UVSub Γ}
    (he : e ∈ GE.uvSubsOf R) (hk : e.kind = .vertex) {w₁ w₂ : Fin Γ.g.nV} (h12 : w₁ ≠ w₂)
    (hw₁ : 0 < (Γ.g.kind w₁).gPower) (hw₂ : 0 < (Γ.g.kind w₂).gPower)
    (hall : ∀ w, (Γ.g.kind w).gPower ≠ 0 → w = w₁ ∨ w = w₂)
    (hq₁ : ∀ g, Γ.g.kind w₁ ≠ .qqg g) : False := by
  classical
  have hD : Γ.IsDIS := by
    simp only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hΓ; exact hΓ.1
  have hwf := hD.wf
  obtain ⟨u, p, q, htgt, -, hps, hqs, ⟨gp, hp⟩, ⟨gq, hq⟩, huniq, hcov⟩ :=
    CtGraphs.noCtSetup hD hct
  have hle := GE.gPower_le_one_of_entry hΓ hct R he
  have hku : Γ.g.kind u = .target := (htgt u).2 rfl
  have hnt : ∀ w, 0 < (Γ.g.kind w).gPower → Γ.g.kind w ≠ .target := fun w hw h => by
    rw [h] at hw; simp [VertexKind.gPower] at hw
  have hnc : ∀ w, 0 < (Γ.g.kind w).gPower → ∀ g, Γ.g.kind w ≠ .current g := fun w hw g h => by
    rw [h] at hw; simp [VertexKind.gPower] at hw
  have hpt : Γ.g.kind p ≠ .target := by rw [hp]; simp
  have hqt : Γ.g.kind q ≠ .target := by rw [hq]; simp
  have hup : u ≠ p := fun h => by rw [h, hp] at hku; cases hku
  have huq : u ≠ q := fun h => by rw [h, hq] at hku; cases hku
  have hpq : p ≠ q := fun h => by rw [h, hqs] at hps; cases hps
  have hw₁u : w₁ ≠ u := fun h => hnt w₁ hw₁ (by rw [h]; exact hku)
  have hw₂u : w₂ ≠ u := fun h => hnt w₂ hw₂ (by rw [h]; exact hku)
  have hw₁p : w₁ ≠ p := fun h => hnc w₁ hw₁ gp (by rw [h]; exact hp)
  have hw₂p : w₂ ≠ p := fun h => hnc w₂ hw₂ gp (by rw [h]; exact hp)
  have hw₁q : w₁ ≠ q := fun h => hnc w₁ hw₁ gq (by rw [h]; exact hq)
  have hw₂q : w₂ ≠ q := fun h => hnc w₂ hw₂ gq (by rw [h]; exact hq)
  have hV : ∀ v, v = u ∨ v = p ∨ v = q ∨ v = w₁ ∨ v = w₂ := fun v => by
    rcases hcov v with h | h | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h))
    · rcases hall v h.ne' with h' | h'
      · exact .inr (.inr (.inr (.inl h')))
      · exact .inr (.inr (.inr (.inr h')))
  have hP : ∀ {a b : Fin Γ.g.nH}, Γ.g.pair a = b → a = Γ.g.pair b := fun h => by
    rw [← h, Γ.g.pair_invol]
  have hne : ∀ a b : Fin Γ.g.nH, Γ.g.vtx a ≠ Γ.g.vtx b → Γ.g.pair a ≠ Γ.g.pair b :=
    fun a b h hab => h (by rw [hP hab, Γ.g.pair_invol])
  have h3 : ∀ w, 0 < (Γ.g.kind w).gPower → (Γ.g.halfEdgesAt w).card ≤ 3 := fun w hw => by
    have := GE.card_halfEdgesAt_le_gPower_add_two hwf w (hnt w hw); have := hle w; omega
  have hQL : ∀ h, (∃ g, Γ.g.field (Γ.g.pair h) = .quark g ∨
      Γ.g.field (Γ.g.pair h) = .antiquark g) ↔
      ∃ g, Γ.g.field h = .quark g ∨ Γ.g.field h = .antiquark g := fun h => by
    rw [hwf.dual]; exact FieldKind.quarkLike_dual_iff _
  have hnq₁ : ∀ h, Γ.g.vtx h = w₁ →
      ¬ ∃ g, Γ.g.field h = .quark g ∨ Γ.g.field h = .antiquark g := fun h hh hf => by
    obtain ⟨g, hg⟩ := CtGraphs.kind_qqg_of_quarkLeg hD hct hf
      (by rw [hh]; exact hnt w₁ hw₁) (by rw [hh]; exact hnc w₁ hw₁)
    rw [hh] at hg; exact hq₁ g hg
  obtain ⟨hp2, hpQ⟩ := GE.current_legs hD hp
  obtain ⟨hq2, hqQ⟩ := GE.current_legs hD hq
  have hnotpq : ∀ h, ¬ (∃ g, Γ.g.field h = .quark g ∨ Γ.g.field h = .antiquark g) →
      Γ.g.vtx h ≠ p ∧ Γ.g.vtx h ≠ q := fun h hh =>
    ⟨fun e => hh (hpQ h e), fun e => hh (hqQ h e)⟩
  have hpe : ∀ h, R.loopCoeff h e.loop ≠ 0 → R.loopCoeff (Γ.g.pair h) e.loop ≠ 0 :=
    fun h hh => by rw [R.pair_loop, Pi.neg_apply, neg_ne_zero]; exact hh
  -- the current on the loop
  obtain ⟨c, gc, hc, hat⟩ := (GE.entry_loopLegs_at hΓ hct R he h12 hw₁ hw₂ hall).2 hk
  have hcpq : c = p ∨ c = q := huniq c gc (by simp [hc])
  have hct' : Γ.g.kind c ≠ .target := by rw [hc]; simp
  have hcw₁ : c ≠ w₁ := fun h => hnc w₁ hw₁ gc (by rw [← h]; exact hc)
  have hcw₂ : c ≠ w₂ := fun h => hnc w₂ hw₂ gc (by rw [← h]; exact hc)
  obtain ⟨hc2, hcQ⟩ := GE.current_legs hD hc
  obtain ⟨c₁, hc₁e, hc₁c⟩ : ∃ h, R.loopCoeff h e.loop ≠ 0 ∧ Γ.g.vtx h = c := by
    obtain ⟨-, -, h, hh, g, hg⟩ := (GE.uvSubsOf_card_loopLegs hwf R he).resolve_left
      (fun ⟨hv, _⟩ => absurd (hk.symm.trans hv) (by decide))
    refine ⟨h, hh, ?_⟩
    rcases hat h hh with h' | h' | h'
    · exfalso
      rcases huniq _ g hg with h'' | h''
      · exact hw₁p (h'.symm.trans h'')
      · exact hw₁q (h'.symm.trans h'')
    · exfalso
      rcases huniq _ g hg with h'' | h''
      · exact hw₂p (h'.symm.trans h'')
      · exact hw₂q (h'.symm.trans h'')
    · exact h'
  obtain ⟨c₂, hc₂₁, hc₂c, hHc, hvc₂⟩ := GE.exists_other_of_card_two R hc2 hc₁c
  have hc₂e : R.loopCoeff c₂ e.loop ≠ 0 := by
    rw [hvc₂, Pi.neg_apply, neg_ne_zero]; exact hc₁e
  have hcw : ∀ h, Γ.g.vtx h = c → R.loopCoeff h e.loop ≠ 0 →
      Γ.g.vtx (Γ.g.pair h) = w₂ := fun h hh he' => by
    rcases hat _ (hpe h he') with h' | h' | h'
    · exact absurd ((hQL h).2 (hcQ h hh)) (hnq₁ _ h')
    · exact h'
    · exfalso
      rcases hHc h hh with rfl | rfl
      · exact GE.pair_vtx_ne_of_two hD hct' hHc hc₁c hc₂c h'
      · exact GE.pair_vtx_ne_of_two hD hct' (fun k hk => (hHc k hk).symm) hc₂c hc₁c h'
  have ha := hcw c₁ hc₁c hc₁e
  have hb := hcw c₂ hc₂c hc₂e
  have hab : Γ.g.pair c₁ ≠ Γ.g.pair c₂ := fun h => hc₂₁ (by rw [hP h, Γ.g.pair_invol])
  obtain ⟨gw, hg₂⟩ := CtGraphs.kind_qqg_of_quarkLeg hD hct ((hQL c₁).2 (hcQ c₁ hc₁c))
    (by rw [ha]; exact hnt w₂ hw₂) (by rw [ha]; exact hnc w₂ hw₂)
  rw [ha] at hg₂
  obtain ⟨y₂, hy₂w, hy₂g⟩ := GE.exists_gluon_of_qqg hwf hD hg₂
  have hy₂f : ¬ ∃ g, Γ.g.field y₂ = .quark g ∨ Γ.g.field y₂ = .antiquark g := by
    rw [hy₂g]; simp
  have hay : ∀ h, Γ.g.vtx h = c → Γ.g.pair h ≠ y₂ := fun h hh h' => by
    have := (hQL h).2 (hcQ h hh); rw [h'] at this; exact hy₂f this
  obtain ⟨hH₂, hc0⟩ := GE.legs_of_three R (h3 w₂ hw₂) ha hb hy₂w hab (hay c₁ hc₁c)
    (hay c₂ hc₂c)
  have hy₂0 : R.loopCoeff y₂ = 0 := by
    rw [R.pair_loop, R.pair_loop, hvc₂] at hc0
    funext i; have := congrFun hc0 i
    simp only [Pi.add_apply, Pi.neg_apply, Pi.zero_apply, neg_neg] at this ⊢; omega
  -- the loop meets `w₁` in a self-line
  have hc1 := GE.card_loopLegs_gVertex_two hΓ R he w₁ hw₁
  obtain ⟨x₁, hx₁⟩ := Finset.card_pos.mp (lt_of_lt_of_eq two_pos hc1.symm)
  simp only [Finset.mem_filter, FGraph.halfEdgesAt, Finset.mem_univ, true_and] at hx₁
  obtain ⟨hx₁w, hx₁e⟩ := hx₁
  have hpx₁w : Γ.g.vtx (Γ.g.pair x₁) = w₁ := by
    rcases hat _ (hpe x₁ hx₁e) with h | h | h
    · exact h
    · exfalso
      rcases hH₂ _ h with h' | h' | h'
      · exact hcw₁ (by rw [← hc₁c, ← hx₁w, ← Γ.g.pair_invol x₁, h', Γ.g.pair_invol])
      · exact hcw₁ (by rw [← hc₂c, ← hx₁w, ← Γ.g.pair_invol x₁, h', Γ.g.pair_invol])
      · exact hpe x₁ hx₁e (by rw [h', hy₂0]; rfl)
    · exact absurd ((hQL x₁).1 ((hcQ _ h))) (hnq₁ x₁ hx₁w)
  obtain ⟨y₁, hy₁w, hy₁x, hy₁px, hy₁0, hH₁⟩ :=
    GE.selfLine_third hD R (hnt w₁ hw₁) (h3 w₁ hw₁) hx₁w hpx₁w
  have hxx₁ : x₁ ≠ Γ.g.pair x₁ := fun h => hwf.no_external x₁ h.symm
  have hy₁f := hnq₁ y₁ hy₁w
  -- the third legs end at the target
  have hpy₁u : Γ.g.vtx (Γ.g.pair y₁) = u := by
    rcases hV (Γ.g.vtx (Γ.g.pair y₁)) with h | h | h | h | h
    · exact h
    · exact absurd h (hnotpq _ (fun hf => hy₁f ((hQL y₁).1 hf))).1
    · exact absurd h (hnotpq _ (fun hf => hy₁f ((hQL y₁).1 hf))).2
    · exfalso
      rcases hH₁ _ h with h' | h' | h'
      · exact hy₁px (hP h')
      · exact hy₁x (by rw [hP h', Γ.g.pair_invol])
      · exact hwf.no_external y₁ h'
    · exfalso
      rcases hH₂ _ h with h' | h' | h'
      · exact hcw₁ (by rw [← hc₁c, ← hy₁w, ← Γ.g.pair_invol y₁, h', Γ.g.pair_invol])
      · exact hcw₁ (by rw [← hc₂c, ← hy₁w, ← Γ.g.pair_invol y₁, h', Γ.g.pair_invol])
      · refine GE.false_of_closed_cover hD
          (fun k => Γ.g.vtx k = w₁ ∨ Γ.g.vtx k = w₂ ∨ Γ.g.vtx k = c) (fun k hk => ?_)
          (fun k hk => by
            rcases hk with hk | hk | hk
            · rw [hk]; exact hnt w₁ hw₁
            · rw [hk]; exact hnt w₂ hw₂
            · rw [hk]; exact hct') ⟨x₁, .inl hx₁w⟩ (fun k l hk hl => by rw [hl]; exact hk)
        rcases hk with hk | hk | hk
        · rcases hH₁ k hk with rfl | rfl | rfl
          · exact .inl hpx₁w
          · rw [Γ.g.pair_invol]; exact .inl hx₁w
          · exact .inr (.inl h)
        · rcases hH₂ k hk with rfl | rfl | rfl
          · rw [Γ.g.pair_invol]; exact .inr (.inr hc₁c)
          · rw [Γ.g.pair_invol]; exact .inr (.inr hc₂c)
          · rw [← h', Γ.g.pair_invol]; exact .inl hy₁w
        · rcases hHc k hk with rfl | rfl
          · exact .inr (.inl ha)
          · exact .inr (.inl hb)
  have hpy₂u : Γ.g.vtx (Γ.g.pair y₂) = u := by
    rcases hV (Γ.g.vtx (Γ.g.pair y₂)) with h | h | h | h | h
    · exact h
    · exact absurd h (hnotpq _ (fun hf => hy₂f ((hQL y₂).1 hf))).1
    · exact absurd h (hnotpq _ (fun hf => hy₂f ((hQL y₂).1 hf))).2
    · exfalso
      rcases hH₁ _ h with h' | h' | h'
      · exact h12 (by rw [← hy₂w, hP h', hpx₁w])
      · exact h12 (by rw [← hy₂w, hP h', Γ.g.pair_invol, hx₁w])
      · exact hw₂u (by rw [← hy₂w, hP h', hpy₁u])
    · exfalso
      rcases hH₂ _ h with h' | h' | h'
      · exact hcw₂ (by rw [← hc₁c, ← hy₂w, ← Γ.g.pair_invol y₂, h', Γ.g.pair_invol])
      · exact hcw₂ (by rw [← hc₂c, ← hy₂w, ← Γ.g.pair_invol y₂, h', Γ.g.pair_invol])
      · exact hwf.no_external y₂ h'
  -- coordinate half-edges
  set C := R.coordSet with hCdef
  have hy₁C : y₁ ∉ C := R.not_mem_coordSet_of_loopCoeff_eq_zero hy₁0
  have hy₂C : y₂ ∉ C := R.not_mem_coordSet_of_loopCoeff_eq_zero hy₂0
  have hpC : ∀ h, h ∉ C → Γ.g.pair h ∉ C := fun h hh hp' => hh (by
    have := R.pair_mem_coordSet hp'; rwa [Γ.g.pair_invol] at this)
  have hxc : x₁ ∈ C → ∀ h, Γ.g.vtx h = c → R.loopCoeff h e.loop ≠ 0 → h ∉ C :=
    fun hx h hh he' hC => by
      have h1 := R.loopCoeff_eq_single_of_mem_coordSet hx hx₁e
      have h2 := R.loopCoeff_eq_single_of_mem_coordSet hC he'
      have hv : R.loopCoeff h = R.loopCoeff x₁ ∨ R.loopCoeff h = -R.loopCoeff x₁ := by
        rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> simp [h1, h2]
      rcases R.eq_or_pair_of_mem_coordSet hx hC hv with h' | h'
      · exact hcw₁ (by rw [← hh, h', hx₁w])
      · exact hcw₁ (by rw [← hh, h', hpx₁w])
  -- the count
  have hCc : Cᶜ.card + 2 ≤ 2 * Γ.g.nV := R.card_compl_coordSet_le hwf u
  obtain ⟨f, hf⟩ : ∃ f : Fin Γ.g.nV → ℕ,
      ∀ v, f v = (Cᶜ.filter fun h => Γ.g.vtx h = v).card := ⟨_, fun _ => rfl⟩
  have hsum : Cᶜ.card = ∑ v, f v := by
    rw [Finset.card_eq_sum_card_fiberwise (f := Γ.g.vtx) (t := Finset.univ) (by intro x _; simp)]
    exact Finset.sum_congr rfl fun v _ => (hf v).symm
  have hU : (Finset.univ : Finset (Fin Γ.g.nV)) = {u, p, q, w₁, w₂} := by
    ext v
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact hV v
  have hn1 : u ∉ ({p, q, w₁, w₂} : Finset _) := by simp [hup, huq, hw₁u.symm, hw₂u.symm]
  have hn2 : p ∉ ({q, w₁, w₂} : Finset _) := by simp [hpq, hw₁p.symm, hw₂p.symm]
  have hn3 : q ∉ ({w₁, w₂} : Finset _) := by simp [hw₁q.symm, hw₂q.symm]
  have hnV : Γ.g.nV = 5 := by
    have h := Finset.card_univ (α := Fin Γ.g.nV)
    rw [Fintype.card_fin, hU] at h
    rw [← h, Finset.card_insert_of_notMem hn1, Finset.card_insert_of_notMem hn2,
      Finset.card_insert_of_notMem hn3, Finset.card_pair h12]
  have hsum5 : Cᶜ.card = f u + (f p + (f q + (f w₁ + f w₂))) := by
    rw [hsum, hU, Finset.sum_insert hn1, Finset.sum_insert hn2, Finset.sum_insert hn3,
      Finset.sum_pair h12]
  have hlb : ∀ v (S : Finset (Fin Γ.g.nH)), (∀ h ∈ S, h ∉ C ∧ Γ.g.vtx h = v) → S.card ≤ f v :=
    fun v S hS => by
      rw [hf]
      exact Finset.card_le_card fun h hh => by
        simp only [Finset.mem_filter, Finset.mem_compl]; exact hS h hh
  have hlb1 : ∀ v h, h ∉ C → Γ.g.vtx h = v → 1 ≤ f v := fun v h hC hv => by
    have := hlb v {h} (by simp [hC, hv]); simpa using this
  have hlb2 : ∀ v a b, a ≠ b → a ∉ C → b ∉ C → Γ.g.vtx a = v → Γ.g.vtx b = v → 2 ≤ f v :=
    fun v a b hab ha hb hav hbv => by
      have := hlb v {a, b} (by
        intro h hh; simp only [Finset.mem_insert, Finset.mem_singleton] at hh
        rcases hh with rfl | rfl
        · exact ⟨ha, hav⟩
        · exact ⟨hb, hbv⟩)
      rwa [Finset.card_pair hab] at this
  have hlb3 : ∀ v a b c, a ≠ b → a ≠ c → b ≠ c → a ∉ C → b ∉ C → c ∉ C → Γ.g.vtx a = v →
      Γ.g.vtx b = v → Γ.g.vtx c = v → 3 ≤ f v :=
    fun v a b c hab hac hbc ha hb hc hav hbv hcv => by
      have := hlb v {a, b, c} (by
        intro h hh; simp only [Finset.mem_insert, Finset.mem_singleton] at hh
        rcases hh with rfl | rfl | rfl
        · exact ⟨ha, hav⟩
        · exact ⟨hb, hbv⟩
        · exact ⟨hc, hcv⟩)
      rwa [Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_pair hbc] at this
  have hu2 : 2 ≤ f u := hlb2 u _ _ (hne _ _ (by rw [hy₁w, hy₂w]; exact h12)) (hpC _ hy₁C)
    (hpC _ hy₂C) hpy₁u hpy₂u
  have hex : ∀ v, (Γ.g.halfEdgesAt v).card = 2 → ∃ s, Γ.g.vtx s = v := fun v h2 => by
    obtain ⟨s, hs⟩ := Finset.card_pos.mp (lt_of_lt_of_eq two_pos h2.symm)
    exact ⟨s, by simpa [FGraph.halfEdgesAt] using hs⟩
  have hcur1 : ∀ v, v ≠ u → Γ.g.kind v ≠ .target → (Γ.g.halfEdgesAt v).card = 2 → 1 ≤ f v :=
    fun v _ hvt h2 => by
      obtain ⟨s, hs⟩ := hex v h2
      obtain ⟨t, hts, htv, hH, hvt'⟩ := GE.exists_other_of_card_two R h2 hs
      rcases GE.not_both_coordSet hD R hvt hts hH hs htv hvt' with h | h
      · exact hlb1 v s h hs
      · exact hlb1 v t h htv
  have hp1 := hcur1 p hup.symm hpt hp2
  have hq1 := hcur1 q huq.symm hqt hq2
  by_cases hx : x₁ ∈ C
  · have hc₁C := hxc hx c₁ hc₁c hc₁e
    have hc₂C := hxc hx c₂ hc₂c hc₂e
    have hfc : 2 ≤ f c := hlb2 c _ _ hc₂₁.symm hc₁C hc₂C hc₁c hc₂c
    have hfw₂ : 3 ≤ f w₂ := hlb3 w₂ _ _ _ hab (hay c₁ hc₁c) (hay c₂ hc₂c) (hpC _ hc₁C)
      (hpC _ hc₂C) hy₂C ha hb hy₂w
    have hfw₁ := hlb1 w₁ y₁ hy₁C hy₁w
    rcases hcpq with h | h <;> rw [h] at hfc <;> omega
  · have hfw₁ : 3 ≤ f w₁ := hlb3 w₁ _ _ _ hxx₁ hy₁x.symm hy₁px.symm hx (hpC _ hx) hy₁C hx₁w
      hpx₁w hy₁w
    have hfw₂ : 2 ≤ f w₂ := by
      rcases GE.not_both_coordSet hD R hct' hc₂₁ hHc hc₁c hc₂c hvc₂ with h | h
      · exact hlb2 w₂ _ _ (hay c₁ hc₁c) (hpC _ h) hy₂C ha hy₂w
      · exact hlb2 w₂ _ _ (hay c₂ hc₂c) (hpC _ h) hy₂C hb hy₂w
    omega

/-- **[R.15a.3.p3.h6w] Both `g_s` vertices are `qqg`** (B62 (b), step 1 done): at `k = 2` without
counterterm vertices, with an entry `e` of [GE.19a] `uvSubsOf R` and `g_s` vertices `w₁ ≠ w₂`
([R.15a.3.p3.h6l]), both are `qqg` vertices ([R.15a.3.p3.h6t] for a self-energy entry,
[R.15a.3.p3.h6v] for a vertex entry, each applied to `w₁` and to `w₂`). -/
theorem GE.qqg_of_entry {Γ : CutGraph nf} (hΓ : Γ ∈ disGraphs nf 2)
    (hct : ∀ v, (Γ.g.kind v).ctOrder = none) (R : GE.MomentumRouting Γ) {e : GE.UVSub Γ}
    (he : e ∈ GE.uvSubsOf R) {w₁ w₂ : Fin Γ.g.nV} (h12 : w₁ ≠ w₂)
    (hw₁ : 0 < (Γ.g.kind w₁).gPower) (hw₂ : 0 < (Γ.g.kind w₂).gPower)
    (hall : ∀ w, (Γ.g.kind w).gPower ≠ 0 → w = w₁ ∨ w = w₂) :
    (∃ g, Γ.g.kind w₁ = .qqg g) ∧ ∃ g, Γ.g.kind w₂ = .qqg g := by
  have hD : Γ.IsDIS := by
    simp only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hΓ; exact hΓ.1
  have hall' : ∀ w, (Γ.g.kind w).gPower ≠ 0 → w = w₂ ∨ w = w₁ := fun w hw => (hall w hw).symm
  rcases (GE.uvSubsOf_card_loopLegs hD.wf R he).imp (fun h => h.1) (fun h => h.1) with hk | hk
  · exact GE.qqg_of_selfEnergy hΓ hct R he hk h12 hw₁ hw₂ hall
  · constructor
    · by_contra h
      push Not at h
      exact GE.false_of_vertex_tadpole hΓ hct R he hk h12 hw₁ hw₂ hall h
    · by_contra h
      push Not at h
      exact GE.false_of_vertex_tadpole hΓ hct R he hk h12.symm hw₂ hw₁ hall' h

/-- **[R.15a.3.p3.h6x] Vertex set of the no-counterterm `k = 2` graphs with an entry** (B62 (b),
start of step 3): the target `u` (left), the currents `p` (left) and `q` (right) and two `qqg`
vertices `w₁ ≠ w₂` ([R.15a.3.p3.h6d], [R.15a.3.p3.h6l], [R.15a.3.p3.h6w]); these five are distinct
and are all the vertices. -/
theorem GE.noCt_entry_vertices {Γ : CutGraph nf} (hΓ : Γ ∈ disGraphs nf 2)
    (hct : ∀ v, (Γ.g.kind v).ctOrder = none) (R : GE.MomentumRouting Γ) {e : GE.UVSub Γ}
    (he : e ∈ GE.uvSubsOf R) :
    ∃ u p q w₁ w₂ : Fin Γ.g.nV, ∃ gp gq g₁ g₂ : Fin nf,
      Γ.g.kind u = .target ∧ Γ.g.kind p = .current gp ∧ Γ.g.kind q = .current gq ∧
      Γ.g.kind w₁ = .qqg g₁ ∧ Γ.g.kind w₂ = .qqg g₂ ∧
      Γ.side u = true ∧ Γ.side p = true ∧ Γ.side q = false ∧
      u ≠ p ∧ u ≠ q ∧ p ≠ q ∧ w₁ ≠ u ∧ w₁ ≠ p ∧ w₁ ≠ q ∧ w₂ ≠ u ∧ w₂ ≠ p ∧ w₂ ≠ q ∧
      w₁ ≠ w₂ ∧ (∀ v, v = u ∨ v = p ∨ v = q ∨ v = w₁ ∨ v = w₂) := by
  have hD : Γ.IsDIS := by
    simp only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hΓ; exact hΓ.1
  obtain ⟨u, p, q, htgt, hus, hps, hqs, ⟨gp, hp⟩, ⟨gq, hq⟩, -, hcov⟩ := CtGraphs.noCtSetup hD hct
  obtain ⟨w₁, w₂, h12, hw₁, hw₂, hall⟩ := GE.exists_two_gVertices_of_entry hΓ hct R he
  obtain ⟨⟨g₁, hg₁⟩, ⟨g₂, hg₂⟩⟩ :=
    GE.qqg_of_entry hΓ hct R he h12 (by omega) (by omega) hall
  have hku : Γ.g.kind u = .target := (htgt u).2 rfl
  refine ⟨u, p, q, w₁, w₂, gp, gq, g₁, g₂, hku, hp, hq, hg₁, hg₂, hus, hps, hqs,
    (fun h => by rw [h, hp] at hku; cases hku), (fun h => by rw [h, hq] at hku; cases hku),
    (fun h => by rw [h, hqs] at hps; cases hps), (fun h => by rw [h, hku] at hg₁; cases hg₁),
    (fun h => by rw [h, hp] at hg₁; cases hg₁), (fun h => by rw [h, hq] at hg₁; cases hg₁),
    (fun h => by rw [h, hku] at hg₂; cases hg₂), (fun h => by rw [h, hp] at hg₂; cases hg₂),
    (fun h => by rw [h, hq] at hg₂; cases hg₂), h12, fun v => ?_⟩
  rcases hcov v with h | h | h | h
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h))
  · rcases hall v h.ne' with h' | h'
    · exact .inr (.inr (.inr (.inl h')))
    · exact .inr (.inr (.inr (.inr h')))

end DISFact
