import DISFact.Assembly.OrderTwoSum

/-!
# [P4.h10.r] The listed contents are regions

Converse of [P4.h10.a.3]: every content of [P4.h10.a.d12] is a region, so the sum over the regions of a
graph with the skeleton of a shape is the sum over the list `contents`. The region clauses [RG.5] of the
representatives are checked on the incidence data (`Fin 5`, `Fin 12`) by `decide`, and transported along
relabellings.
-/

namespace DISFact

open Classical

variable {nf : ℕ}

namespace OrderTwo

open CutGraph

variable {Γ : CutGraph nf}

/-! ### A decidable form of the region clauses -/

/-- **[P4.h10.r.d1]** `w` is reached from `v` in at most `k` steps along half-edges with `ok`. -/
def reachB {N H : ℕ} (vtx : Fin H → Fin N) (pair : Fin H → Fin H) (ok : Fin H → Bool) :
    ℕ → Fin N → Fin N → Bool
  | 0, v, w => decide (v = w)
  | k + 1, v, w => decide (v = w) ||
      decide (∃ h, vtx h = v ∧ ok h = true ∧ reachB vtx pair ok k (vtx (pair h)) w = true)

/-- **[P4.h10.r.h1]** [P4.h10.r.d1] gives a path. -/
theorem reachB_sound {N H : ℕ} {vtx : Fin H → Fin N} {pair : Fin H → Fin H} {ok : Fin H → Bool}
    {k : ℕ} {v w : Fin N} (h : reachB vtx pair ok k v w = true) :
    Relation.ReflTransGen (fun a b => ∃ h, ok h = true ∧ vtx h = a ∧ vtx (pair h) = b) v w := by
  induction k generalizing v with
  | zero => rw [of_decide_eq_true h]
  | succ k ih =>
    rw [reachB, Bool.or_eq_true] at h
    rcases h with h | h
    · rw [of_decide_eq_true h]
    · obtain ⟨e, h1, h2, h3⟩ := of_decide_eq_true h
      exact .head ⟨e, h2, h1, rfl⟩ (ih h3)

/-- **[P4.h10.r.d2]** The region clauses [RG.5] for the vertex set `A`, on the incidence data: `ph`
photon vertices, `tg` the target, `ql` the half-edges that may be quark-like. -/
structure RegionCheck {N H : ℕ} (vtx : Fin H → Fin N) (pair : Fin H → Fin H) (side : Fin N → Bool)
    (ph tg : Fin N → Bool) (ql : Fin H → Bool) (A : Fin N → Bool) : Prop where
  tgt : ∀ v, tg v = true → A v = true
  cur : ∀ v, ph v = true → A v = false
  connA : ∀ v w, A v = true → A w = true →
    reachB vtx pair (fun h => A (vtx h) && A (vtx (pair h))) 4 v w = true
  connH : ∀ v w, A v = false → A w = false →
    reachB vtx pair (fun h => !A (vtx h) && !A (vtx (pair h))) 4 v w = true
  att : ∀ s, ∃ h, A (vtx h) = true ∧ A (vtx (pair h)) = false ∧ side (vtx (pair h)) = s
  one : ∀ h h', A (vtx h) = true → A (vtx (pair h)) = false → A (vtx h') = true →
    A (vtx (pair h')) = false → side (vtx (pair h)) = side (vtx (pair h')) → ql h = true →
    ql h' = true → h = h'
  ncut : ∀ h, A (vtx h) = true → A (vtx (pair h)) = false → ql h = true →
    tg (vtx h) = true ∨ tg (vtx (pair h)) = true ∨ side (vtx h) = side (vtx (pair h))
  tone : ∀ h h', tg (vtx h) = true → tg (vtx h') = true →
    side (vtx (pair h)) = side (vtx (pair h')) → ql h = true → ql h' = true → h = h'
  self : ∀ h, A (vtx h) = false → A (vtx (pair h)) = false →
    (tg (vtx h) = true ∨ tg (vtx (pair h)) = true ∨ side (vtx h) = side (vtx (pair h))) →
    ∃ w, reachB vtx pair (fun e => decide (e ≠ h) && decide (e ≠ pair h) && !A (vtx (pair e))) 4
        (vtx h) w = true ∧
      (w = vtx (pair h) ∨ ph w = true ∨ ∃ e, vtx e = w ∧ A (vtx (pair e)) = true ∧
        tg (vtx e) = false ∧ tg (vtx (pair e)) = false ∧ side (vtx e) ≠ side (vtx (pair e)))
  phot : ∀ v, A v = false → ∃ w, ph w = true ∧
    reachB vtx pair (fun h => (!A (vtx h) && decide (side (vtx h) = side v)) &&
      (!A (vtx (pair h)) && decide (side (vtx (pair h)) = side v))) 4 v w = true

/-- **[P4.h10.r.h2] Region from the check:** if the data [P4.h10.r.d2] of a cut graph satisfy the
check, all lines are partons, then `A` is a region. -/
theorem isRegion_of_check (Γ : CutGraph nf) (ph tg : Fin Γ.g.nV → Bool) (ql : Fin Γ.g.nH → Bool)
    (A : Fin Γ.g.nV → Bool) (hph : ∀ v, (Γ.g.kind v).photonFlavor.isSome = ph v)
    (htg : ∀ v, Γ.g.kind v = .target ↔ tg v = true)
    (hql : ∀ h, isQuarkLike (Γ.g.field h) → ql h = true) (hpa : ∀ h, isParton (Γ.g.field h))
    (hc : RegionCheck Γ.g.vtx Γ.g.pair Γ.side ph tg ql A) :
    Γ.IsRegion (Finset.univ.filter fun v => A v = true) := by
  have hm : ∀ v, v ∈ (Finset.univ.filter fun v => A v = true) ↔ A v = true := by simp
  have hn : ∀ v, v ∉ (Finset.univ.filter fun v => A v = true) ↔ A v = false := by simp
  have ha : ∀ s h, h ∈ Γ.attachments (Finset.univ.filter fun v => A v = true) s ↔
      A (Γ.g.vtx h) = true ∧ A (Γ.g.vtx (Γ.g.pair h)) = false ∧
        Γ.side (Γ.g.vtx (Γ.g.pair h)) = s := by
    intro s h; simp [attachments]
  have htl : ∀ s h, h ∈ Γ.targetLegs s ↔ tg (Γ.g.vtx h) = true ∧
      Γ.side (Γ.g.vtx (Γ.g.pair h)) = s := by
    intro s h; simp [targetLegs, htg]
  have htf : ∀ v, Γ.g.kind v ≠ .target ↔ tg v = false := fun v => by
    rw [Ne, htg, Bool.not_eq_true]
  refine ⟨fun v hv => (hm v).2 (hc.tgt v ((htg v).1 hv)),
    fun v f hv => (hn v).2 (hc.cur v (by rw [← hph, hv]; rfl)), ?_, ?_, ?_, fun s h _ => hpa h,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v hv w hw
    refine (reachB_sound (hc.connA v w ((hm v).1 hv) ((hm w).1 hw))).mono ?_
    rintro a b ⟨h, h1, rfl, rfl⟩
    rw [Bool.and_eq_true] at h1
    exact ⟨(hm _).2 h1.1, (hm _).2 h1.2, h, rfl, rfl⟩
  · intro v hv w hw
    rw [Finset.mem_compl] at hv hw
    refine (reachB_sound (hc.connH v w ((hn v).1 hv) ((hn w).1 hw))).mono ?_
    rintro a b ⟨h, h1, rfl, rfl⟩
    rw [Bool.and_eq_true, Bool.not_eq_true', Bool.not_eq_true'] at h1
    exact ⟨Finset.mem_compl.2 ((hn _).2 h1.1), Finset.mem_compl.2 ((hn _).2 h1.2), h, rfl, rfl⟩
  · intro s
    obtain ⟨h, h1⟩ := hc.att s
    exact ⟨h, (ha s h).2 h1⟩
  · intro s h hh h' hh' q q'
    obtain ⟨h1, h2, h3⟩ := (ha s h).1 hh
    obtain ⟨h1', h2', h3'⟩ := (ha s h').1 hh'
    exact hc.one h h' h1 h2 h1' h2' (h3.trans h3'.symm) (hql h q) (hql h' q')
  · intro s h hh q hcut
    obtain ⟨h1, h2, -⟩ := (ha s h).1 hh
    rcases hc.ncut h h1 h2 (hql h q) with h3 | h3 | h3
    · exact hcut.1 ((htg _).2 h3)
    · exact hcut.2.1 ((htg _).2 h3)
    · exact hcut.2.2 h3
  · intro s h hh h' hh' q q'
    obtain ⟨h1, h2⟩ := (htl s h).1 hh
    obtain ⟨h1', h2'⟩ := (htl s h').1 hh'
    exact hc.tone h h' h1 h1' (h2.trans h2'.symm) (hql h q) (hql h' q')
  · intro s h _ hg
    have := hpa h
    cases hf : Γ.g.field h <;> rw [hf] at this hg <;> first | exact this | exact hg
  · intro h h1 h2 hcut W hW hhW hpW hcl
    rw [hn] at h1 h2
    have h3 : tg (Γ.g.vtx h) = true ∨ tg (Γ.g.vtx (Γ.g.pair h)) = true ∨
        Γ.side (Γ.g.vtx h) = Γ.side (Γ.g.vtx (Γ.g.pair h)) := by
      by_contra hcon
      push Not at hcon
      exact hcut ⟨fun e => hcon.1 ((htg _).1 e), fun e => hcon.2.1 ((htg _).1 e), hcon.2.2⟩
    obtain ⟨w, hr, hw⟩ := hc.self h h1 h2 h3
    have hwW : w ∈ W := by
      have := reachB_sound hr
      clear hr hw
      induction this with
      | refl => exact hhW
      | tail _ hs ih =>
        obtain ⟨e, he, rfl, rfl⟩ := hs
        simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at he
        exact hcl e he.1.1 he.1.2 ih ((hn _).2 he.2)
    rcases hw with rfl | hw | ⟨e, rfl, he1, he2, he3, he4⟩
    · exact absurd hwW hpW
    · exact .inl ⟨w, hwW, by rw [hph]; exact hw⟩
    · exact .inr ⟨e, hwW, (hm _).2 he1, (htf _).2 he2, (htf _).2 he3, he4⟩
  · intro v hv
    obtain ⟨w, hw, hr⟩ := hc.phot v ((hn v).1 hv)
    refine ⟨w, by rw [hph]; exact hw, (reachB_sound hr).mono ?_⟩
    rintro a b ⟨h, h1, rfl, rfl⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h1
    exact ⟨⟨(hn _).2 h1.1.1, h1.1.2⟩, ⟨(hn _).2 h1.2.1, h1.2.2⟩, h, rfl, rfl⟩

/-- **[P4.h10.r.d2a]** The check [P4.h10.r.d2] is decidable. -/
instance {N H : ℕ} (vtx : Fin H → Fin N) (pair : Fin H → Fin H) (side ph tg : Fin N → Bool)
    (ql : Fin H → Bool) (A : Fin N → Bool) : Decidable (RegionCheck vtx pair side ph tg ql A) :=
  @decidable_of_iff _ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _)
    ⟨fun ⟨a, b, c, d, e, f, g, h, i, j⟩ => ⟨a, b, c, d, e, f, g, h, i, j⟩,
      fun ⟨a, b, c, d, e, f, g, h, i, j⟩ => ⟨a, b, c, d, e, f, g, h, i, j⟩⟩
    (@instDecidableAnd _ _ inferInstance (@instDecidableAnd _ _ inferInstance
      (@instDecidableAnd _ _ inferInstance (@instDecidableAnd _ _ inferInstance
        (@instDecidableAnd _ _ inferInstance (@instDecidableAnd _ _ inferInstance
          (@instDecidableAnd _ _ inferInstance (@instDecidableAnd _ _ inferInstance
            (@instDecidableAnd _ _ inferInstance inferInstance)))))))))

/-! ### The representatives -/

/-- **[P4.h10.r.d3]** The photon vertices of a skeleton. -/
abbrev skelPh : Fin 5 → Bool := ![false, true, true, false, false]

/-- **[P4.h10.r.d4]** The target of a skeleton. -/
abbrev skelTg : Fin 5 → Bool := ![true, false, false, false, false]

/-- **[P4.h10.r.d5]** The quark half-edges of [P4.h10.a.d4]; `g`: the target legs are gluons. -/
abbrev repQl (g : Bool) : Fin 12 → Bool :=
  ![!g, !g, true, true, true, true, true, true, false, true, true, false]

/-- **[P4.h10.r.d6]** The quark half-edges of [P4.h10.a.d4e]. -/
abbrev repQlW : Fin 14 → Bool :=
  ![true, true, true, true, true, true, true, true, false, true, true, false, false, false]

/-- **[P4.h10.r.h3]** Regions of the representatives with two target legs [P4.h10.a.d4]. -/
theorem isRegion_repGraph (g : Bool) (p : Fin 12 → Fin 12) (hp : ∀ h, p (p h) = h)
    (T : Fin 2 → FieldKind nf) (hT : ∃ f, T = bif g then ![.gluon, .gluon] else
      ![.quark f, .antiquark f]) (F : Fin 4 → Fin nf) (anti sx sy : Bool) (A : Fin 5 → Bool)
    (hc : RegionCheck repVtx p ![true, true, false, sx, sy] skelPh skelTg (repQl g) A) :
    (repGraph p hp T F anti sx sy).IsRegion
      ((Finset.univ : Finset (Fin 5)).filter fun v => A v = true) := by
  obtain ⟨f, rfl⟩ := hT
  refine isRegion_of_check (repGraph p hp _ F anti sx sy) skelPh skelTg (repQl g) A ?_ ?_ ?_ ?_ hc
  · intro v; fin_cases v <;> rfl
  · intro v; fin_cases v <;> simp [repGraph, skelKind]
  · intro h hq
    cases g <;> cases anti <;> fin_cases h <;> first | rfl | exact hq.elim
  · intro h
    cases g <;> cases anti <;> fin_cases h <;> trivial

/-- **[P4.h10.r.h4]** Regions of the representatives with two target gluons [P4.h10.a.d4e]. -/
theorem isRegion_repGraphW (f : Fin nf) (anti sx sy : Bool) (A : Fin 5 → Bool)
    (hc : RegionCheck repVtxW ![3, 4, 7, 0, 1, 9, 10, 2, 12, 5, 6, 13, 8, 11]
      ![true, true, false, sx, sy] skelPh skelTg repQlW A) :
    (repGraphW f anti sx sy).IsRegion
      ((Finset.univ : Finset (Fin 5)).filter fun v => A v = true) := by
  refine isRegion_of_check (repGraphW f anti sx sy) skelPh skelTg repQlW A ?_ ?_ ?_ ?_ hc
  · intro v; fin_cases v <;> rfl
  · intro v; fin_cases v <;> simp [repGraphW, skelKind]
  · intro h hq
    cases anti <;> fin_cases h <;> first | rfl | exact hq.elim
  · intro h
    cases anti <;> fin_cases h <;> trivial

/-- **[P4.h10.r.d7]** The vertices of the content `c` in a graph with numbering `V`. -/
def skelSet {N : ℕ} (V : Fin 5 → Fin N) (c : Bool × Bool) : Finset (Fin N) :=
  Finset.univ.filter fun v => ∃ i, V i = v ∧ contentSet c.1 c.2 i = true

/-- **[P4.h10.r.d7a]** Membership in [P4.h10.r.d7]. -/
theorem mem_skelSet {N : ℕ} {V : Fin 5 → Fin N} (hV : Function.Injective V) (c : Bool × Bool)
    (i : Fin 5) : V i ∈ skelSet V c ↔ contentSet c.1 c.2 i = true := by
  simp only [skelSet, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun ⟨j, hj, h⟩ => hV hj ▸ h, fun h => ⟨i, rfl, h⟩⟩

/-- **[P4.h10.r.h5a]** [P4.h10.r.d7] for the identity numbering. -/
theorem skelSet_id (c : Bool × Bool) :
    skelSet (id : Fin 5 → Fin 5) c = Finset.univ.filter fun v => contentSet c.1 c.2 v = true := by
  ext v
  exact (mem_skelSet Function.injective_id c v).trans (by simp)

set_option maxRecDepth 4000 in
/-- **[P4.h10.r.h5]** Every representative has a skeleton numbering for which all listed contents
[P4.h10.a.d12] are regions. -/
theorem OrderTwoShape.isRegion_graph (f f' : Fin nf) (anti : Bool) (S : OrderTwoShape) :
    ∃ V, HasSkel (S.graph f f' anti) V (S.flav f f') (S.next anti) S.joined
        ![true, true, false, S.sides.1, S.sides.2] ∧
      ∀ c ∈ S.contents, (S.graph f f' anti).IsRegion (skelSet V c) := by
  rcases S with _ | ⟨_ | _, _ | _⟩ | (_ | _ | _) | (_ | _ | _) | ⟨_ | _⟩ | _ | _
  case wilson.none | wilson.some.false | wilson.some.true =>
    refine ⟨id, repGraphW_hasSkel f anti _ _, fun c hc => ?_⟩
    erw [skelSet_id]
    refine isRegion_repGraphW f anti _ _ _ ?_
    revert c
    decide +kernel
  case gluonLadder | gluonBox =>
    refine ⟨id, repGraph_hasSkel _ _ _ _ _ _ _ _ _ (by intro i; cases anti <;> fin_cases i <;> rfl)
        (by intro i; cases anti <;> fin_cases i <;> rfl) rfl rfl, fun c hc => ?_⟩
    erw [skelSet_id]
    refine isRegion_repGraph true _ _ _ ⟨f, rfl⟩ _ anti _ _ _ ?_
    revert c
    decide +kernel
  all_goals
    refine ⟨id, repGraph_hasSkel _ _ _ _ _ _ _ _ _ (by intro i; cases anti <;> fin_cases i <;> rfl)
        (by intro i; cases anti <;> fin_cases i <;> rfl) rfl rfl, fun c hc => ?_⟩
    erw [skelSet_id]
    refine isRegion_repGraph false _ _ _ ⟨f, rfl⟩ _ anti _ _ _ ?_
    revert c
    decide +kernel

/-! ### Regions of a graph with the skeleton of a shape -/

/-- **[P4.h10.r1] Converse of [P4.h10.a.3]:** in a well-formed graph with the skeleton of a shape, every
listed content is a region. -/
theorem isRegion_skelSet (hwf : Γ.g.WellFormed) {V : Fin 5 → Fin Γ.g.nV} {f f' : Fin nf}
    {S : OrderTwoShape} {anti : Bool} (H : HasSkel Γ V (S.flav f f') (S.next anti) S.joined
      ![true, true, false, S.sides.1, S.sides.2]) {c : Bool × Bool} (hc : c ∈ S.contents) :
    Γ.IsRegion (skelSet V c) := by
  obtain ⟨V₀, H₀, hR⟩ := OrderTwoShape.isRegion_graph f f' anti S
  have hm := mem_labellings_of_hasSkel (S.graph_spec f f' anti).1 hwf H₀ H
  obtain ⟨σ, -, rfl⟩ := Finset.mem_image.mp hm
  let e := CutGraph.relabelIso (S.graph f f' anti) σ.1 σ.2
  obtain ⟨-, -, -, hV⟩ := H.shape_unique hwf (H₀.map e)
  have := e.isRegion_map (hR c hc)
  convert this using 1
  ext v
  obtain ⟨i, rfl⟩ := H.bij.surjective v
  rw [mem_skelSet H.bij.injective, hV, Function.comp_apply, Finset.mem_map_equiv,
    Equiv.symm_apply_apply, mem_skelSet H₀.bij.injective]

/-- **[P4.h10.r2]** The region with content `c`. -/
def skelRegion (hwf : Γ.g.WellFormed) {V : Fin 5 → Fin Γ.g.nV} {f f' : Fin nf}
    {S : OrderTwoShape} {anti : Bool} (H : HasSkel Γ V (S.flav f f') (S.next anti) S.joined
      ![true, true, false, S.sides.1, S.sides.2]) (c : {c // c ∈ S.contents}) : Region Γ :=
  ⟨skelSet V c.1, isRegion_skelSet hwf H c.2⟩

/-- **[P4.h10.r3]** The regions of a graph with the skeleton of a shape are exactly the listed
contents. -/
theorem skelRegion_bijective (hD : Γ.IsDIS) {V : Fin 5 → Fin Γ.g.nV} {f f' : Fin nf}
    {S : OrderTwoShape} {anti : Bool} (H : HasSkel Γ V (S.flav f f') (S.next anti) S.joined
      ![true, true, false, S.sides.1, S.sides.2]) :
    Function.Bijective (skelRegion hD.wf H) := by
  constructor
  · intro c c' h
    have h1 : skelSet V c.1 = skelSet V c'.1 := congrArg Subtype.val h
    have h2 : ∀ i, contentSet c.1.1 c.1.2 i = contentSet c'.1.1 c'.1.2 i := fun i => by
      rw [Bool.eq_iff_iff, ← mem_skelSet H.bij.injective, ← mem_skelSet H.bij.injective, h1]
    exact Subtype.ext (Prod.ext (h2 3) (h2 4))
  · intro R
    obtain ⟨c, hc, hR⟩ := region_content hD R H
    refine ⟨⟨c, hc⟩, Subtype.ext ?_⟩
    change skelSet V c = R.A
    ext v
    obtain ⟨i, rfl⟩ := H.bij.surjective v
    rw [mem_skelSet H.bij.injective, hR]

/-- **[P4.h10.r] Region sums of the shapes:** the sum over the regions of a graph with the skeleton of a
shape is the sum over the listed contents [P4.h10.a.d12]. -/
theorem sum_region_eq_contents {M : Type*} [AddCommMonoid M] (hD : Γ.IsDIS)
    {V : Fin 5 → Fin Γ.g.nV} {f f' : Fin nf} {S : OrderTwoShape} {anti : Bool}
    (H : HasSkel Γ V (S.flav f f') (S.next anti) S.joined
      ![true, true, false, S.sides.1, S.sides.2]) (g : Region Γ → M) :
    ∑ R : Region Γ, g R = ∑ c : {c // c ∈ S.contents}, g (skelRegion hD.wf H c) :=
  ((skelRegion_bijective hD H).sum_comp g).symm

end OrderTwo

end DISFact
