import DISFact.Assembly.CtKeep
import DISFact.Assembly.CtClassify

/-!
# Target legs of the order-two quark counterterm graphs ([R.15a.3.p2h], B67)

For a DIS cut graph at `gPower = 2` whose counterterm vertex is a `ctCurrent` or `ctQuark`,
every other vertex is the target or a current, so every target leg is quark-like; with `Keep`
and `target_cut` the target has exactly one leg on each side of the cut.
-/

namespace DISFact.CtGraphs

open DISFact.GE

variable {nf : ℕ}

/-- **[R.15a.3.p2h.h10]** At power two every vertex other than the counterterm vertex is the
target or a current: the other power-zero kinds are excluded by `ct_pos` and [G.20]. -/
theorem kind_of_ne_ctVertex {Γ : CutGraph nf} (hD : Γ.IsDIS) (v : Fin Γ.g.nV)
    (hpow : ∀ w, w ≠ v → (Γ.g.kind w).gPower = 0) (w : Fin Γ.g.nV) (hw : w ≠ v) :
    Γ.g.kind w = .target ∨ ∃ g, Γ.g.kind w = .current g := by
  have h0 := hpow w hw
  have hct := hD.wf.ct_pos w
  have hpdf := hD.no_pdfOp w
  cases hk : Γ.g.kind w <;> simp_all [VertexKind.gPower, VertexKind.ctOrder]

/-- **[R.15a.3.p2h.h11]** The far end of a target leg carries a quark or antiquark of the
non-target vertex's signature, and so does the leg itself (duality). -/
theorem isQuarkLike_target_leg {Γ : CutGraph nf} (hD : Γ.IsDIS) (v : Fin Γ.g.nV) (f : Fin nf)
    (hv : Γ.g.kind v = .ctCurrent f 1 ∨ Γ.g.kind v = .ctQuark f 1)
    (hpow : ∀ w, w ≠ v → (Γ.g.kind w).gPower = 0) (h : Fin Γ.g.nH)
    (ht : Γ.g.kind (Γ.g.vtx h) = .target) :
    CutGraph.isQuarkLike (Γ.g.field h) ∧ CutGraph.isQuarkLike (Γ.g.field (Γ.g.pair h)) := by
  set w := Γ.g.vtx (Γ.g.pair h) with hwdef
  have hwt : Γ.g.kind w ≠ .target := hD.wf.no_target_selfloop h ht
  have hsig : ∃ g, (Γ.g.kind w).signature = some {.quark g, .antiquark g} := by
    by_cases hwv : w = v
    · rw [hwv]
      rcases hv with hv | hv <;> exact ⟨f, by simp [hv, VertexKind.signature]⟩
    · rcases kind_of_ne_ctVertex hD v hpow w hwv with hk | ⟨g, hk⟩
      · exact absurd hk hwt
      · exact ⟨g, by simp [hk, VertexKind.signature]⟩
  obtain ⟨g, hg⟩ := hsig
  have hmap : (Γ.g.halfEdgesAt w).val.map Γ.g.field = {.quark g, .antiquark g} := by
    rcases hD.wf.signature w _ hg with hm | ⟨a, ha, -⟩
    · exact hm
    · exact absurd ha (hD.no_pdfOp w a)
  have hmem : Γ.g.field (Γ.g.pair h) ∈ (Γ.g.halfEdgesAt w).val.map Γ.g.field :=
    Multiset.mem_map_of_mem _ (by simp [FGraph.halfEdgesAt, hwdef])
  rw [hmap] at hmem
  have hdual := hD.wf.dual (Γ.g.pair h)
  rw [Γ.g.pair_invol] at hdual
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hmem
  rcases hmem with hm | hm <;> rw [hm] at hdual ⊢ <;>
    simp [hdual, FieldKind.dual, CutGraph.isQuarkLike]

/-- **[R.15a.3.p2h.h12]** Under `Keep` and `target_cut`, the target of an order-two `ctCurrent`
or `ctQuark` graph has exactly one leg on each side of the cut. -/
theorem card_targetLegs_eq_one {Γ : CutGraph nf} (hD : Γ.IsDIS) (hkeep : Keep Γ)
    (v : Fin Γ.g.nV) (f : Fin nf)
    (hv : Γ.g.kind v = .ctCurrent f 1 ∨ Γ.g.kind v = .ctQuark f 1)
    (hpow : ∀ w, w ≠ v → (Γ.g.kind w).gPower = 0) (s : Bool) :
    (Γ.targetLegs s).card = 1 := by
  have hfilt : (Γ.targetLegs s).filter (fun h => CutGraph.isQuarkLike (Γ.g.field h)) =
      Γ.targetLegs s := by
    refine Finset.filter_true_of_mem fun h hh => ?_
    simp only [CutGraph.targetLegs, Finset.mem_filter, Finset.mem_univ, true_and] at hh
    exact (isQuarkLike_target_leg hD v f hv hpow h hh.1).1
  have hle := hkeep s
  rw [hfilt] at hle
  obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hD.one_target
  have hut : Γ.g.kind u = .target := by
    have : u ∈ Γ.verticesOfKind .target := by rw [hu]; exact Finset.mem_singleton_self u
    simpa [CutGraph.verticesOfKind] using this
  obtain ⟨h, hh, hs⟩ := hD.target_cut u hut s
  have hpos : 0 < (Γ.targetLegs s).card :=
    Finset.card_pos.mpr ⟨h, by simp [CutGraph.targetLegs, hh, hut, hs]⟩
  omega

/-- **[R.15a.3.p2h.h13]** A non-target vertex of an order-two `ctCurrent`/`ctQuark` graph is
bivalent with signature `{q_g, q̄_g}`: each half-edge `x` there has exactly one partner `y` at the
same vertex, of the dual species. -/
theorem bivalent_partner {Γ : CutGraph nf} (hD : Γ.IsDIS) (v : Fin Γ.g.nV) (f : Fin nf)
    (hv : Γ.g.kind v = .ctCurrent f 1 ∨ Γ.g.kind v = .ctQuark f 1)
    (hpow : ∀ w, w ≠ v → (Γ.g.kind w).gPower = 0) (x : Fin Γ.g.nH)
    (hx : Γ.g.kind (Γ.g.vtx x) ≠ .target) :
    ∃ y g, Γ.g.vtx y = Γ.g.vtx x ∧ y ≠ x ∧ Γ.g.field y = (Γ.g.field x).dual ∧
      (∀ z, Γ.g.vtx z = Γ.g.vtx x → z = x ∨ z = y) ∧
      (Γ.g.field x = .quark g ∨ Γ.g.field x = .antiquark g) ∧
      (Γ.g.kind (Γ.g.vtx x) = .current g ∨ Γ.g.kind (Γ.g.vtx x) = .ctCurrent g 1 ∨
        Γ.g.kind (Γ.g.vtx x) = .ctQuark g 1) := by
  classical
  set w := Γ.g.vtx x with hwdef
  have hk : ∃ g, (Γ.g.kind w = .current g ∨ Γ.g.kind w = .ctCurrent g 1 ∨
      Γ.g.kind w = .ctQuark g 1) := by
    by_cases hwv : w = v
    · rw [hwv]; rcases hv with hv | hv
      · exact ⟨f, .inr (.inl hv)⟩
      · exact ⟨f, .inr (.inr hv)⟩
    · rcases kind_of_ne_ctVertex hD v hpow w hwv with hk | ⟨g, hk⟩
      · exact absurd hk hx
      · exact ⟨g, .inl hk⟩
  obtain ⟨g, hkg⟩ := hk
  have hg : (Γ.g.kind w).signature = some {.quark g, .antiquark g} := by
    rcases hkg with hk | hk | hk <;> simp [hk, VertexKind.signature]
  have hmap : (Γ.g.halfEdgesAt w).val.map Γ.g.field = {.quark g, .antiquark g} := by
    rcases hD.wf.signature w _ hg with hm | ⟨a, ha, -⟩
    · exact hm
    · exact absurd ha (hD.no_pdfOp w a)
  rw [Multiset.insert_eq_cons, ← Multiset.map_eq_cons] at hmap
  obtain ⟨h₁, hh₁, hf₁, hrest⟩ := hmap
  obtain ⟨h₂, hh₂, hf₂⟩ := Multiset.map_eq_singleton.mp hrest
  have hset : (Γ.g.halfEdgesAt w).val = h₁ ::ₘ {h₂} := by
    rw [← hh₂, Multiset.cons_erase hh₁]
  have hmemw : ∀ z, Γ.g.vtx z = w ↔ z = h₁ ∨ z = h₂ := by
    intro z
    have : z ∈ (Γ.g.halfEdgesAt w).val ↔ z ∈ h₁ ::ₘ {h₂} := by rw [hset]
    simpa [FGraph.halfEdgesAt] using this
  have h12 : h₁ ≠ h₂ := by rintro rfl; rw [hf₁] at hf₂; cases hf₂
  rcases (hmemw x).1 rfl with rfl | rfl
  · refine ⟨h₂, g, (hmemw h₂).2 (.inr rfl), h12.symm, by rw [hf₁, hf₂]; rfl,
      fun z hz => (hmemw z).1 hz, .inl hf₁, hkg⟩
  · refine ⟨h₁, g, (hmemw h₁).2 (.inl rfl), h12, by rw [hf₁, hf₂]; rfl,
      fun z hz => ((hmemw z).1 hz).symm, .inr hf₂, hkg⟩

/-- **[R.15a.3.p2h.h14]** Bijections preserving incidence, kinds, pairing, fields and sides
identify a labelling [R.15a.3.c9] (as [GE.E33ac.h6], for any representative). -/
theorem mem_labellings_of_bijective {Γ₀ Γ : CutGraph nf}
    (V : Fin Γ₀.g.nV → Fin Γ.g.nV) (H : Fin Γ₀.g.nH → Fin Γ.g.nH)
    (hV : Function.Bijective V) (hH : Function.Bijective H)
    (hvtx : ∀ h, Γ.g.vtx (H h) = V (Γ₀.g.vtx h))
    (hkind : ∀ v, Γ.g.kind (V v) = Γ₀.g.kind v)
    (hpair : ∀ h, Γ.g.pair (H h) = H (Γ₀.g.pair h))
    (hfield : ∀ h, Γ.g.field (H h) = Γ₀.g.field h)
    (hside : ∀ v, Γ.side (V v) = Γ₀.side v) :
    Γ ∈ labellings Γ₀ := by
  classical
  have hnV : Γ.g.nV = Γ₀.g.nV := by
    simpa using (Fintype.card_congr (Equiv.ofBijective V hV)).symm
  have hnH : Γ.g.nH = Γ₀.g.nH := by
    simpa using (Fintype.card_congr (Equiv.ofBijective H hH)).symm
  obtain ⟨⟨nV, nH, vtx, kind, pair, invol, field⟩, side⟩ := Γ
  dsimp only at hnV hnH
  subst hnV hnH
  let σV := Equiv.ofBijective V hV
  let σH := Equiv.ofBijective H hH
  apply Finset.mem_image.mpr
  refine ⟨(σV, σH), Finset.mem_univ _, ?_⟩
  simp only [CutGraph.relabel, CutGraph.mk.injEq, FGraph.mk.injEq, true_and, heq_eq_eq]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · funext y
    obtain ⟨x, rfl⟩ := σH.surjective y
    change σV (Γ₀.g.vtx (σH.symm (σH x))) = vtx (σH x)
    rw [σH.symm_apply_apply]
    exact (hvtx x).symm
  · funext y
    obtain ⟨x, rfl⟩ := σV.surjective y
    change Γ₀.g.kind (σV.symm (σV x)) = kind (σV x)
    rw [σV.symm_apply_apply]
    exact (hkind x).symm
  · funext y
    obtain ⟨x, rfl⟩ := σH.surjective y
    change σH (Γ₀.g.pair (σH.symm (σH x))) = pair (σH x)
    rw [σH.symm_apply_apply]
    exact (hpair x).symm
  · funext y
    obtain ⟨x, rfl⟩ := σH.surjective y
    change Γ₀.g.field (σH.symm (σH x)) = field (σH x)
    rw [σH.symm_apply_apply]
    exact (hfield x).symm
  · funext y
    obtain ⟨x, rfl⟩ := σV.surjective y
    change Γ₀.side (σV.symm (σV x)) = side (σV x)
    rw [σV.symm_apply_apply]
    exact (hside x).symm

/-- **[R.15a.3.p2h.h15]** A vertex all of whose half-edges are paired at itself reaches only
itself. -/
theorem eq_of_reach_closed {Γ : CutGraph nf} (w : Fin Γ.g.nV)
    (hcl : ∀ h, Γ.g.vtx h = w → Γ.g.vtx (Γ.g.pair h) = w) {u : Fin Γ.g.nV}
    (hr : Relation.ReflTransGen
      (fun a b => ∃ h, Γ.g.vtx h = a ∧ Γ.g.vtx (Γ.g.pair h) = b) w u) : u = w := by
  induction hr with
  | refl => rfl
  | tail _ hab ih =>
    obtain ⟨h, h1, h2⟩ := hab
    rw [← h2]
    exact hcl h (h1.trans ih)

/-- **[R.15a.3.p2h.h16]** The common setup of the `ctCurrent`/`ctQuark` branch: the unique
target `u`, the photon vertices `p` (left) and `q` (right), and the target legs `a` (to the left)
and `b` (to the right), which are all of the target's half-edges. -/
theorem ctSetup {Γ : CutGraph nf} (hD : Γ.IsDIS) (hkeep : Keep Γ) (v : Fin Γ.g.nV) (f : Fin nf)
    (hv : Γ.g.kind v = .ctCurrent f 1 ∨ Γ.g.kind v = .ctQuark f 1)
    (hpow : ∀ w, w ≠ v → (Γ.g.kind w).gPower = 0) :
    ∃ u p q a b, (∀ w, Γ.g.kind w = .target ↔ w = u) ∧ Γ.side u = true ∧
      Γ.side p = true ∧ Γ.side q = false ∧ (∃ g, (Γ.g.kind p).photonFlavor = some g) ∧
      (∃ g, (Γ.g.kind q).photonFlavor = some g) ∧
      (∀ w g, (Γ.g.kind w).photonFlavor = some g → w = p ∨ w = q) ∧
      (∀ w, w = u ∨ w = v ∨ ∃ g, Γ.g.kind w = .current g) ∧
      Γ.g.vtx a = u ∧ Γ.g.vtx b = u ∧ Γ.side (Γ.g.vtx (Γ.g.pair a)) = true ∧
      Γ.side (Γ.g.vtx (Γ.g.pair b)) = false ∧ Γ.g.kind (Γ.g.vtx (Γ.g.pair a)) ≠ .target ∧
      Γ.g.kind (Γ.g.vtx (Γ.g.pair b)) ≠ .target ∧
      (∀ h, Γ.g.vtx h = u → h = a ∨ h = b) := by
  classical
  have hv' := hv
  obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hD.one_target
  have htgt : ∀ w, Γ.g.kind w = .target ↔ w = u := fun w => by
    have : w ∈ Γ.verticesOfKind .target ↔ w ∈ ({u} : Finset _) := by rw [hu]
    simpa [CutGraph.verticesOfKind] using this
  obtain ⟨g1, g2, p, q, -, hp, hq, hps, hqs, huniq⟩ := hD.currents
  have hut : Γ.g.kind u = .target := (htgt u).2 rfl
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp (card_targetLegs_eq_one hD hkeep v f hv' hpow true)
  obtain ⟨b, hb⟩ := Finset.card_eq_one.mp (card_targetLegs_eq_one hD hkeep v f hv' hpow false)
  have hmemleg : ∀ s h, h ∈ Γ.targetLegs s ↔
      Γ.g.kind (Γ.g.vtx h) = .target ∧ Γ.side (Γ.g.vtx (Γ.g.pair h)) = s := by
    intro s h; simp [CutGraph.targetLegs]
  have ha' := (hmemleg true a).1 (by rw [ha]; exact Finset.mem_singleton_self a)
  have hb' := (hmemleg false b).1 (by rw [hb]; exact Finset.mem_singleton_self b)
  refine ⟨u, p, q, a, b, htgt, hD.target_side u hut, hps, hqs, ⟨g1, hp⟩, ⟨g2, hq⟩, huniq,
    fun w => ?_, (htgt _).1 ha'.1, (htgt _).1 hb'.1, ha'.2, hb'.2,
    hD.wf.no_target_selfloop a ha'.1, hD.wf.no_target_selfloop b hb'.1, fun h hh => ?_⟩
  · by_cases hwv : w = v
    · exact .inr (.inl hwv)
    · rcases kind_of_ne_ctVertex hD v hpow w hwv with hk | hk
      · exact .inl ((htgt w).1 hk)
      · exact .inr (.inr hk)
  · have hk : Γ.g.kind (Γ.g.vtx h) = .target := (htgt _).2 hh
    cases hs : Γ.side (Γ.g.vtx (Γ.g.pair h))
    · have : h ∈ Γ.targetLegs false := (hmemleg false h).2 ⟨hk, hs⟩
      rw [hb] at this; exact .inr (Finset.mem_singleton.mp this)
    · have : h ∈ Γ.targetLegs true := (hmemleg true h).2 ⟨hk, hs⟩
      rw [ha] at this; exact .inl (Finset.mem_singleton.mp this)

/-- **[R.15a.3.p2h.h17]** Under `Keep`, an order-two DIS graph whose counterterm is a
`ctCurrent f 1` is a labelling of one of the four current-counterterm handbags
[R.15a.3.c1], [R.15a.3.c2], [R.15a.3.c10], [R.15a.3.c11]: the target, the two photon vertices
and three lines form a triangle. -/
theorem mem_labellings_of_ctCurrent {Γ : CutGraph nf} (hD : Γ.IsDIS) (hkeep : Keep Γ)
    (v : Fin Γ.g.nV) (f : Fin nf) (hv : Γ.g.kind v = .ctCurrent f 1)
    (hpow : ∀ w, w ≠ v → (Γ.g.kind w).gPower = 0) :
    Γ ∈ labellings (ctCurrentLeft f) ∨ Γ ∈ labellings (ctCurrentRight f) ∨
      Γ ∈ labellings (antiCtCurrentLeft f) ∨ Γ ∈ labellings (antiCtCurrentRight f) := by
  classical
  have hv' : Γ.g.kind v = .ctCurrent f 1 ∨ Γ.g.kind v = .ctQuark f 1 := .inl hv
  obtain ⟨u, p, q, a, b, htgt, hus, hps, hqs, hp0, hq0, huniq, cover0, hva, hvb, hsa, hsb, hna, hnb,
    hatu⟩ := ctSetup hD hkeep v f hv' hpow
  have hvpq : v = p ∨ v = q := huniq v f (by simp [hv])
  have cover : ∀ w, w = u ∨ w = p ∨ w = q := by
    intro w
    rcases cover0 w with h | h | ⟨g, h⟩
    · exact .inl h
    · rw [h]; exact .inr hvpq
    · exact .inr (huniq w g (by simp [h]))
  have hut : Γ.g.kind u = .target := (htgt u).2 rfl
  obtain ⟨gp0, hp⟩ := hp0
  obtain ⟨gq0, hq⟩ := hq0
  have hup : u ≠ p := by rintro rfl; simp [hut] at hp
  have huq : u ≠ q := by rintro rfl; simp [hut] at hq
  have hpq : p ≠ q := by rintro rfl; rw [hps] at hqs; exact Bool.noConfusion hqs
  have hpa : Γ.g.vtx (Γ.g.pair a) = p := by
    rcases cover (Γ.g.vtx (Γ.g.pair a)) with h | h | h
    · exact absurd ((htgt _).2 h) hna
    · exact h
    · rw [h, hqs] at hsa; exact absurd hsa (by simp)
  have hpb : Γ.g.vtx (Γ.g.pair b) = q := by
    rcases cover (Γ.g.vtx (Γ.g.pair b)) with h | h | h
    · exact absurd ((htgt _).2 h) hnb
    · rw [h, hps] at hsb; exact absurd hsb (by simp)
    · exact h
  obtain ⟨c, gp, hc, hca, hcf, hcp, hgp, hkp⟩ := bivalent_partner hD v f hv' hpow _ hna
  obtain ⟨d, gq, hd, hdb, hdf, hdq, hgq, hkq⟩ := bivalent_partner hD v f hv' hpow _ hnb
  rw [hpa] at hc hcp hkp
  rw [hpb] at hd hdq hkq
  have pinv := Γ.g.pair_invol
  have hpinj : Function.Injective Γ.g.pair := Function.Involutive.injective pinv
  have hpc : Γ.g.vtx (Γ.g.pair c) = q := by
    rcases cover (Γ.g.vtx (Γ.g.pair c)) with h | h | h
    · rcases hatu _ h with h' | h'
      · exact absurd (show c = Γ.g.pair a by rw [← h', pinv]) hca
      · have : c = Γ.g.pair b := by rw [← h', pinv]
        rw [this, hpb] at hc; exact absurd hc.symm hpq
    · rcases hcp _ h with h' | h'
      · have := hpinj h'; rw [this, hva] at hc; exact absurd hc hup
      · exact absurd h' (hD.wf.no_external c)
    · exact h
  have hcd : Γ.g.pair c = d := by
    rcases hdq _ hpc with h' | h'
    · have := hpinj h'; rw [this, hvb] at hc; exact absurd hc hup
    · exact h'
  have hdc : Γ.g.pair d = c := by rw [← hcd, pinv]
  have hab : a ≠ b := by rintro rfl; rw [hpa] at hpb; exact hpq hpb
  have dd : ∀ F : FieldKind nf, F.dual.dual = F := by intro F; cases F <;> rfl
  have hfa : Γ.g.field a = (Γ.g.field (Γ.g.pair a)).dual := by rw [hD.wf.dual a, dd]
  have hfd : Γ.g.field d = Γ.g.field (Γ.g.pair a) := by rw [← hcd, hD.wf.dual c, hcf, dd]
  have hfpb : Γ.g.field (Γ.g.pair b) = (Γ.g.field (Γ.g.pair a)).dual := by rw [← hfd, hdf, dd]
  have hfb : Γ.g.field b = Γ.g.field (Γ.g.pair a) := by
    rw [← dd (Γ.g.field b), ← hD.wf.dual b, hfpb, dd]
  have hgg : gq = gp := by
    have h3 := hfpb
    rcases hgp with h1 | h1 <;> rcases hgq with h2 | h2 <;> rw [h1, h2] at h3 <;>
      simp [FieldKind.dual] at h3 <;> exact h3
  have hkpq : (Γ.g.kind p = .ctCurrent f 1 ∧ Γ.g.kind q = .current f ∧ gp = f) ∨
      (Γ.g.kind p = .current f ∧ Γ.g.kind q = .ctCurrent f 1 ∧ gp = f) := by
    rcases hvpq with hvp | hvq
    · have kp : Γ.g.kind p = .ctCurrent f 1 := hvp ▸ hv
      rw [kp] at hkp
      have hgf : gp = f := by simp at hkp; exact hkp.symm
      rcases cover0 q with h | h | ⟨g, h⟩
      · exact absurd h.symm huq
      · exact absurd (h.trans hvp) hpq.symm
      · rw [h] at hkq
        simp at hkq
        exact .inl ⟨kp, by rw [h, hkq, hgg, hgf], hgf⟩
    · have kq : Γ.g.kind q = .ctCurrent f 1 := hvq ▸ hv
      rw [kq] at hkq
      have hgf : gp = f := by simp at hkq; rw [← hgg]; exact hkq.symm
      rcases cover0 p with h | h | ⟨g, h⟩
      · exact absurd h.symm hup
      · exact absurd (h.trans hvq) hpq
      · rw [h] at hkp
        simp at hkp
        exact .inr ⟨by rw [h, hkp, hgf], kq, hgf⟩
  let V : Fin 3 → Fin Γ.g.nV := ![u, p, q]
  let H : Fin 6 → Fin Γ.g.nH := ![a, b, c, Γ.g.pair a, Γ.g.pair b, d]
  have hV : Function.Bijective V := by
    refine ⟨fun i j hij => ?_, fun w => ?_⟩
    · fin_cases i <;> fin_cases j <;> simp [V] at hij ⊢ <;>
        first
        | exact hup hij | exact huq hij | exact hpq hij | exact hup hij.symm
        | exact huq hij.symm | exact hpq hij.symm
    · rcases cover w with rfl | rfl | rfl
      exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]
  have hH : Function.Bijective H := by
    refine ⟨fun i j hij => ?_, fun x => ?_⟩
    · fin_cases i <;> fin_cases j <;> simp [H] at hij ⊢ <;>
        first
        | exact hab hij | exact hab hij.symm | exact hca hij | exact hca hij.symm
        | exact hdb hij | exact hdb hij.symm
        | (have h' := congrArg Γ.g.vtx hij
           simp only [hva, hvb, hc, hpa, hpb, hd] at h'
           first
           | exact hup h' | exact huq h' | exact hpq h' | exact hup h'.symm
           | exact huq h'.symm | exact hpq h'.symm)
    · rcases cover (Γ.g.vtx x) with h | h | h
      · rcases hatu x h with rfl | rfl
        exacts [⟨0, rfl⟩, ⟨1, rfl⟩]
      · rcases hcp x h with rfl | rfl
        exacts [⟨3, rfl⟩, ⟨2, rfl⟩]
      · rcases hdq x h with rfl | rfl
        exacts [⟨4, rfl⟩, ⟨5, rfl⟩]
  rcases hkpq with ⟨kp, kq, hgf⟩ | ⟨kp, kq, hgf⟩ <;> subst hgf <;> rcases hgp with hF | hF
  on_goal 1 => refine .inr (.inr (.inl ?_))
  on_goal 2 => refine .inl ?_
  on_goal 3 => refine .inr (.inr (.inr ?_))
  on_goal 4 => refine .inr (.inl ?_)
  all_goals
    exact mem_labellings_of_bijective V H hV hH
      (fun h => by fin_cases h <;> simp [H, V, hva, hvb, hc, hpa, hpb, hd])
      (fun w => by fin_cases w <;> simp [V, hut, kp, kq])
      (fun h => by fin_cases h <;> simp [H, pinv, hcd, hdc])
      (fun h => by fin_cases h <;> simp [H, hfa, hfb, hfd, hfpb, hcf, hF, FieldKind.dual])
      (fun w => by fin_cases w <;> simp [V, hus, hps, hqs])

/-- **[R.15a.3.p2h.h18]** Two distinct half-edges at a non-target vertex of an order-two
`ctCurrent`/`ctQuark` graph are all of its half-edges. -/
theorem cover_two {Γ : CutGraph nf} (hD : Γ.IsDIS) (v : Fin Γ.g.nV) (f : Fin nf)
    (hv : Γ.g.kind v = .ctCurrent f 1 ∨ Γ.g.kind v = .ctQuark f 1)
    (hpow : ∀ w, w ≠ v → (Γ.g.kind w).gPower = 0) {x y : Fin Γ.g.nH}
    (hx : Γ.g.kind (Γ.g.vtx x) ≠ .target) (hxy : Γ.g.vtx y = Γ.g.vtx x) (hne : y ≠ x) :
    ∀ z, Γ.g.vtx z = Γ.g.vtx x → z = x ∨ z = y := by
  obtain ⟨x', -, -, -, -, hcov, -, -⟩ := bivalent_partner hD v f hv hpow x hx
  rcases hcov y hxy with h | rfl
  · exact absurd h hne
  · exact hcov

set_option maxHeartbeats 2000000 in
/-- **[R.15a.3.p2h.h19]** Under `Keep`, an order-two DIS graph whose counterterm is a
`ctQuark f 1` is a labelling of one of the quark-counterterm handbags [R.15a.3.c3], [R.15a.3.c4],
[R.15a.3.c12], [R.15a.3.c13], or the insertion sits on the photon–photon line, where the
cut-line criterion [GE.E27b] holds for every routing (via [R.15a.3.p2h.h6], [R.15a.3.p2h.h8]). -/
theorem ctQuark_cases {Γ : CutGraph nf} (hD : Γ.IsDIS) (hkeep : Keep Γ)
    (v : Fin Γ.g.nV) (f : Fin nf) (hv : Γ.g.kind v = .ctQuark f 1)
    (hpow : ∀ w, w ≠ v → (Γ.g.kind w).gPower = 0) :
    Γ ∈ labellings (ctQuarkLeft f) ∨ Γ ∈ labellings (ctQuarkRight f) ∨
      Γ ∈ labellings (antiCtQuarkLeft f) ∨ Γ ∈ labellings (antiCtQuarkRight f) ∨
      ∀ (k : Kin nf) (R : MomentumRouting Γ), onShellInsertion (Term.base k R) = true := by
  classical
  have hv' : Γ.g.kind v = .ctCurrent f 1 ∨ Γ.g.kind v = .ctQuark f 1 := .inr hv
  obtain ⟨u, p, q, a, b, htgt, hus, hps, hqs, ⟨gp0, hp⟩, ⟨gq0, hq⟩, huniq, cover0, hva, hvb, hsa,
    hsb, hna, hnb, hatu⟩ := ctSetup hD hkeep v f hv' hpow
  have hut : Γ.g.kind u = .target := (htgt u).2 rfl
  have hup : u ≠ p := by rintro rfl; simp [hut] at hp
  have huq : u ≠ q := by rintro rfl; simp [hut] at hq
  have hpq : p ≠ q := by rintro rfl; rw [hps] at hqs; exact Bool.noConfusion hqs
  have hvp : v ≠ p := by rintro rfl; simp [hv] at hp
  have hvq : v ≠ q := by rintro rfl; simp [hv] at hq
  have huv : u ≠ v := by rintro rfl; rw [hut] at hv; cases hv
  have cover : ∀ w, w = u ∨ w = p ∨ w = q ∨ w = v := by
    intro w; rcases cover0 w with h | h | ⟨g, h⟩
    · exact .inl h
    · exact .inr (.inr (.inr h))
    · rcases huniq w g (by simp [h]) with h' | h'
      · exact .inr (.inl h')
      · exact .inr (.inr (.inl h'))
  have hnt : ∀ x, Γ.g.vtx x ≠ u → Γ.g.kind (Γ.g.vtx x) ≠ .target :=
    fun x hx hk => hx ((htgt _).1 hk)
  have pinv := Γ.g.pair_invol
  have hpinj : Function.Injective Γ.g.pair := Function.Involutive.injective pinv
  have dd : ∀ F : FieldKind nf, F.dual.dual = F := by intro F; cases F <;> rfl
  have closed : ∀ w, w ≠ u → (∀ h, Γ.g.vtx h = w → Γ.g.vtx (Γ.g.pair h) = w) → False :=
    fun w hw hcl => hw (eq_of_reach_closed w hcl (hD.wf.connected w u)).symm
  -- three distinct half-edges never share a non-target vertex
  have three : ∀ x y z, Γ.g.vtx x ≠ u → Γ.g.vtx y = Γ.g.vtx x → Γ.g.vtx z = Γ.g.vtx x →
      y ≠ x → z ≠ x → z ≠ y → False := by
    intro x y z hx hy hz hyx hzx hzy
    rcases cover_two hD v f hv' hpow (hnt x hx) hy hyx z hz with h | h
    exacts [hzx h, hzy h]
  -- no half-edge at a non-target vertex is paired at the same vertex
  have noself : ∀ x, Γ.g.vtx x ≠ u → Γ.g.vtx (Γ.g.pair x) ≠ Γ.g.vtx x := by
    intro x hx h
    apply closed _ hx
    intro z hz
    rcases cover_two hD v f hv' hpow (hnt x hx) h (hD.wf.no_external x) z hz with rfl | rfl
    · exact h
    · rw [pinv]
  have toU : ∀ x, Γ.g.vtx (Γ.g.pair x) = u → x = Γ.g.pair a ∨ x = Γ.g.pair b := by
    intro x h
    rcases hatu _ h with h' | h'
    · left; rw [← h', pinv]
    · right; rw [← h', pinv]
  have qS : qSource Γ v = 0 := by simp [qSource, hv]
  -- far ends of the target legs
  have hxa : Γ.g.vtx (Γ.g.pair a) = p ∨ Γ.g.vtx (Γ.g.pair a) = v := by
    rcases cover (Γ.g.vtx (Γ.g.pair a)) with h | h | h | h
    · exact absurd ((htgt _).2 h) hna
    · exact .inl h
    · rw [h, hqs] at hsa; exact absurd hsa (by simp)
    · exact .inr h
  have hyb : Γ.g.vtx (Γ.g.pair b) = q ∨ Γ.g.vtx (Γ.g.pair b) = v := by
    rcases cover (Γ.g.vtx (Γ.g.pair b)) with h | h | h | h
    · exact absurd ((htgt _).2 h) hnb
    · rw [h, hps] at hsb; exact absurd hsb (by simp)
    · exact .inl h
    · exact .inr h
  have flav : ∀ (F : FieldKind nf) g g', (F = .quark g ∨ F = .antiquark g) →
      (F = .quark g' ∨ F = .antiquark g') → g = g' := by
    intro F g g' h1 h2
    rcases h1 with rfl | rfl <;> rcases h2 with h2 | h2 <;> simp at h2 <;> exact h2
  have flavD : ∀ (F : FieldKind nf) g, (F = .quark g ∨ F = .antiquark g) →
      (F.dual = .quark g ∨ F.dual = .antiquark g) := by
    intro F g h; rcases h with rfl | rfl <;> simp [FieldKind.dual]
  have kindCur : ∀ w g', w ≠ u → w ≠ v →
      (Γ.g.kind w = .current g' ∨ Γ.g.kind w = .ctCurrent g' 1 ∨ Γ.g.kind w = .ctQuark g' 1) →
      Γ.g.kind w = .current g' := by
    intro w g' hwu hwv hk
    rcases cover0 w with h | h | ⟨g, h⟩
    · exact absurd h hwu
    · exact absurd h hwv
    · rw [h] at hk ⊢; simp at hk; rw [hk]
  rcases hxa with hxa | hxa <;> rcases hyb with hyb | hyb
  · -- the insertion on the photon–photon line
    right; right; right; right
    have hvnu : v ≠ u := huv.symm
    have hkp : Γ.g.kind p ≠ .target := by intro h; rw [h] at hp; simp at hp
    have hkq : Γ.g.kind q ≠ .target := by intro h; rw [h] at hq; simp at hq
    obtain ⟨e0, he0⟩ : ∃ e, Γ.g.vtx e = v := by
      rcases Relation.ReflTransGen.cases_head (hD.wf.connected v u) with h | ⟨w, ⟨h, h1, -⟩, -⟩
      · exact absurd h hvnu
      · exact ⟨h, h1⟩
    obtain ⟨e1, -, he1, he10, -, -, -, -⟩ :=
      bivalent_partner hD v f hv' hpow e0 (hnt e0 (by rw [he0]; exact hvnu))
    rw [he0] at he1
    have pq : ∀ x, Γ.g.vtx x = v →
        Γ.g.vtx (Γ.g.pair x) = p ∨ Γ.g.vtx (Γ.g.pair x) = q := by
      intro x hx
      rcases cover (Γ.g.vtx (Γ.g.pair x)) with h | h | h | h
      · rcases toU x h with rfl | rfl
        · rw [hxa] at hx; exact absurd hx.symm hvp
        · rw [hyb] at hx; exact absurd hx.symm hvq
      · exact .inl h
      · exact .inr h
      · exact absurd (h.trans hx.symm) (noself x (by rw [hx]; exact hvnu))
    have nea : ∀ x, Γ.g.vtx x = v → Γ.g.pair x ≠ Γ.g.pair a := fun x hx h =>
      hvnu (by rw [← hx, hpinj h, hva])
    have neb : ∀ x, Γ.g.vtx x = v → Γ.g.pair x ≠ Γ.g.pair b := fun x hx h =>
      hvnu (by rw [← hx, hpinj h, hvb])
    have key : ∃ ep eq', Γ.g.vtx ep = v ∧ Γ.g.vtx eq' = v ∧ eq' ≠ ep ∧
        Γ.g.vtx (Γ.g.pair ep) = p ∧ Γ.g.vtx (Γ.g.pair eq') = q := by
      rcases pq e0 he0 with h0 | h0 <;> rcases pq e1 he1 with h1 | h1
      · exact (three (Γ.g.pair a) (Γ.g.pair e0) (Γ.g.pair e1) (by rw [hxa]; exact hup.symm)
          (by rw [h0, hxa]) (by rw [h1, hxa]) (nea e0 he0) (nea e1 he1)
          (fun h => he10 (hpinj h))).elim
      · exact ⟨e0, e1, he0, he1, he10, h0, h1⟩
      · exact ⟨e1, e0, he1, he0, he10.symm, h1, h0⟩
      · exact (three (Γ.g.pair b) (Γ.g.pair e0) (Γ.g.pair e1) (by rw [hyb]; exact huq.symm)
          (by rw [h0, hyb]) (by rw [h1, hyb]) (neb e0 he0) (neb e1 he1)
          (fun h => he10 (hpinj h))).elim
    obtain ⟨ep, eq', hep, heq, hne, hpp, hqq⟩ := key
    have hlegs : Γ.g.halfEdgesAt v = {ep, eq'} := by
      ext z
      simp only [FGraph.halfEdgesAt, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hz
        rw [← hep] at hz
        exact cover_two hD v f hv' hpow (hnt ep (by rw [hep]; exact hvnu)) (by rw [heq, hep])
          hne z hz
      · rintro (rfl | rfl) <;> assumption
    have hfq : ∀ x, Γ.g.vtx x = v → Γ.g.field x ≠ .eikonal ∧
        Γ.g.field (Γ.g.pair x) ≠ .eikonal := by
      intro x hx
      obtain ⟨-, g, -, -, -, -, hf, -⟩ :=
        bivalent_partner hD v f hv' hpow x (hnt x (by rw [hx]; exact hvnu))
      rw [hD.wf.dual x]
      rcases hf with hf | hf <;> rw [hf] <;> simp [FieldKind.dual]
    intro k R
    cases hsv : Γ.side v
    · -- `v` right of the cut: `v`–`q` uncut, `v`–`p` cut
      have hr := routing_of_bivalent R v eq' ep hne (by rw [hlegs, Finset.pair_comm])
      refine onShellInsertion_of_matching_quark_lines (Term.base k R) eq' (Γ.g.pair ep)
        ?_ ?_ ?_ ?_ (hfq eq' heq).1 (hfq ep hep).2 (fun j => ?_) (hr.2 qS)
      · simp [Canon.isCut, heq, hqq, hsv, hqs]
      · simp [Canon.isCut, hpp, pinv, hep, hps, hsv, hkp, hv]
      · rw [heq, hv]; simp
      · rw [hqq]; exact hkq
      · show R.loopCoeff eq' j = R.loopCoeff (Γ.g.pair ep) j
        rw [R.pair_loop]; simp [hr.1 j]
    · -- `v` left of the cut: `v`–`p` uncut, `v`–`q` cut
      have hr := routing_of_bivalent R v ep eq' hne.symm hlegs
      refine onShellInsertion_of_matching_quark_lines (Term.base k R) ep (Γ.g.pair eq')
        ?_ ?_ ?_ ?_ (hfq ep hep).1 (hfq eq' heq).2 (fun j => ?_) (hr.2 qS)
      · simp [Canon.isCut, hep, hpp, hsv, hps]
      · simp [Canon.isCut, hqq, pinv, heq, hqs, hsv, hkq, hv]
      · rw [hep, hv]; simp
      · rw [hpp]; exact hkp
      · show R.loopCoeff ep j = R.loopCoeff (Γ.g.pair eq') j
        rw [R.pair_loop]; simp [hr.1 j]
  · -- `ctQuark` on the right target line: [R.15a.3.c4] / [R.15a.3.c13]
    have hvnu : v ≠ u := huv.symm
    have hsv : Γ.side v = false := by rw [← hyb]; exact hsb
    obtain ⟨e, gv, he, heb, hfe, hve, hgv, hkv⟩ := bivalent_partner hD v f hv' hpow _ hnb
    rw [hyb] at he hve hkv
    have hgvf : gv = f := by rw [hv] at hkv; simp at hkv; exact hkv.symm
    obtain ⟨c, gp', hc, hca, hfc, hcp, hgp', hkp'⟩ := bivalent_partner hD v f hv' hpow _ hna
    rw [hxa] at hc hcp hkp'
    have hqe : Γ.g.vtx (Γ.g.pair e) = q := by
      rcases cover (Γ.g.vtx (Γ.g.pair e)) with h | h | h | h
      · rcases toU e h with h' | h'
        · rw [h', hxa] at he; exact absurd he.symm hvp
        · exact absurd h' heb
      · exfalso
        apply closed q huq.symm
        intro z hz
        rcases cover (Γ.g.vtx (Γ.g.pair z)) with h2 | h2 | h2 | h2
        · rcases toU z h2 with rfl | rfl
          · rw [hxa] at hz; exact absurd hz hpq
          · rw [hyb] at hz; exact absurd hz hvq
        · exact (three (Γ.g.pair a) (Γ.g.pair e) (Γ.g.pair z) (by rw [hxa]; exact hup.symm)
            (by rw [h, hxa]) (by rw [h2, hxa])
            (fun h3 => hvnu (by rw [← he, hpinj h3, hva]))
            (fun h3 => huq.symm (by rw [← hz, hpinj h3, hva]))
            (fun h3 => hvq.symm (by rw [← hz, hpinj h3, he]))).elim
        · exact h2
        · rcases hve _ h2 with h3 | h3
          · rw [hpinj h3, hvb] at hz; exact absurd hz huq
          · have : z = Γ.g.pair e := by rw [← h3, pinv]
            rw [this, h] at hz; exact absurd hz hpq
      · exact h
      · exact absurd (h.trans he.symm) (noself e (by rw [he]; exact hvnu))
    obtain ⟨d1, gq', hd1, hd1e, hfd1, hdq, hgq', hkq'⟩ :=
      bivalent_partner hD v f hv' hpow (Γ.g.pair e) (hnt _ (by rw [hqe]; exact huq.symm))
    rw [hqe] at hd1 hdq hkq'
    have hpd : Γ.g.vtx (Γ.g.pair d1) = p := by
      rcases cover (Γ.g.vtx (Γ.g.pair d1)) with h | h | h | h
      · rcases toU d1 h with h' | h'
        · rw [h', hxa] at hd1; exact absurd hd1 hpq
        · rw [h', hyb] at hd1; exact absurd hd1 hvq
      · exact h
      · exact absurd (h.trans hd1.symm) (noself d1 (by rw [hd1]; exact huq.symm))
      · rcases hve _ h with h3 | h3
        · rw [hpinj h3, hvb] at hd1; exact absurd hd1 huq
        · exact absurd (show d1 = Γ.g.pair e by rw [← h3, pinv]) hd1e
    have hdc : Γ.g.pair d1 = c := by
      rcases hcp _ hpd with h | h
      · rw [hpinj h, hva] at hd1; exact absurd hd1 huq
      · exact h
    have hcd : Γ.g.pair c = d1 := by rw [← hdc, pinv]
    have hfb : Γ.g.field b = (Γ.g.field (Γ.g.pair b)).dual := by rw [hD.wf.dual b, dd]
    have hfpe : Γ.g.field (Γ.g.pair e) = Γ.g.field (Γ.g.pair b) := by
      rw [hD.wf.dual e, hfe, dd]
    have hfd1' : Γ.g.field d1 = (Γ.g.field (Γ.g.pair b)).dual := by rw [hfd1, hfpe]
    have hfc' : Γ.g.field c = Γ.g.field (Γ.g.pair b) := by
      rw [← hdc, hD.wf.dual d1, hfd1', dd]
    have hfpa : Γ.g.field (Γ.g.pair a) = (Γ.g.field (Γ.g.pair b)).dual := by
      rw [← hfc', hfc, dd]
    have hfa : Γ.g.field a = Γ.g.field (Γ.g.pair b) := by
      rw [← dd (Γ.g.field a), ← hD.wf.dual a, hfpa, dd]
    have kp : Γ.g.kind p = .current f := by
      rw [kindCur p gp' hup.symm hvp.symm hkp', ← hgvf,
        flav _ _ _ hgp' (by rw [hfpa]; exact flavD _ _ hgv)]
    have kq : Γ.g.kind q = .current f := by
      rw [kindCur q gq' huq.symm hvq.symm hkq', ← hgvf,
        flav _ _ _ hgq' (by rw [hfpe]; exact hgv)]
    let V : Fin 4 → Fin Γ.g.nV := ![u, p, q, v]
    let H : Fin 8 → Fin Γ.g.nH := ![a, b, c, Γ.g.pair a, Γ.g.pair e, d1, Γ.g.pair b, e]
    have hab : a ≠ b := by rintro rfl; rw [hxa] at hyb; exact hvp hyb.symm
    have hV : Function.Bijective V := by
      refine ⟨fun i j hij => ?_, fun w => ?_⟩
      · fin_cases i <;> fin_cases j <;> simp [V] at hij ⊢ <;>
          first
          | exact hup hij | exact huq hij | exact hpq hij | exact hvp hij | exact hvq hij
          | exact huv hij | exact hup hij.symm | exact huq hij.symm | exact hpq hij.symm
          | exact hvp hij.symm | exact hvq hij.symm | exact huv hij.symm
      · rcases cover w with rfl | rfl | rfl | rfl
        exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩]
    have hH : Function.Bijective H := by
      refine ⟨fun i j hij => ?_, fun x => ?_⟩
      · fin_cases i <;> fin_cases j <;> simp [H] at hij ⊢ <;>
          first
          | exact hab hij | exact hab hij.symm | exact hca hij | exact hca hij.symm
          | exact hd1e hij | exact hd1e hij.symm | exact heb hij | exact heb hij.symm
          | (have h' := congrArg Γ.g.vtx hij
             simp only [hva, hvb, hc, hxa, hqe, hd1, hyb, he] at h'
             first
             | exact hup h' | exact huq h' | exact hpq h' | exact hvp h' | exact hvq h'
             | exact huv h' | exact hup h'.symm | exact huq h'.symm | exact hpq h'.symm
             | exact hvp h'.symm | exact hvq h'.symm | exact huv h'.symm)
      · rcases cover (Γ.g.vtx x) with h | h | h | h
        · rcases hatu x h with rfl | rfl
          exacts [⟨0, rfl⟩, ⟨1, rfl⟩]
        · rcases hcp x h with rfl | rfl
          exacts [⟨3, rfl⟩, ⟨2, rfl⟩]
        · rcases hdq x h with rfl | rfl
          exacts [⟨4, rfl⟩, ⟨5, rfl⟩]
        · rcases hve x h with rfl | rfl
          exacts [⟨6, rfl⟩, ⟨7, rfl⟩]
    subst hgvf
    rcases hgv with hF | hF
    on_goal 1 => refine .inr (.inl ?_)
    on_goal 2 => refine .inr (.inr (.inr (.inl ?_)))
    all_goals
      exact mem_labellings_of_bijective V H hV hH
        (fun h => by fin_cases h <;> simp [H, V, hva, hvb, hc, hxa, hqe, hd1, hyb, he])
        (fun w => by fin_cases w <;> simp [V, hut, kp, kq, hv])
        (fun h => by fin_cases h <;> simp [H, pinv, hcd, hdc])
        (fun h => by
          fin_cases h <;> simp [H, hfa, hfb, hfd1', hfpa, hfc', hfpe, hfe, hF, FieldKind.dual])
        (fun w => by fin_cases w <;> simp [V, hus, hps, hqs, hsv])
  · -- `ctQuark` on the left target line: [R.15a.3.c3] / [R.15a.3.c12]
    have hvnu : v ≠ u := huv.symm
    have hsv : Γ.side v = true := by rw [← hxa]; exact hsa
    obtain ⟨e, gv, he, hea, hfe, hve, hgv, hkv⟩ := bivalent_partner hD v f hv' hpow _ hna
    rw [hxa] at he hve hkv
    have hgvf : gv = f := by rw [hv] at hkv; simp at hkv; exact hkv.symm
    obtain ⟨d, gq', hd, hdb, hfd, hdq, hgq', hkq'⟩ := bivalent_partner hD v f hv' hpow _ hnb
    rw [hyb] at hd hdq hkq'
    have hpe : Γ.g.vtx (Γ.g.pair e) = p := by
      rcases cover (Γ.g.vtx (Γ.g.pair e)) with h | h | h | h
      · rcases toU e h with h' | h'
        · exact absurd h' hea
        · rw [h', hyb] at he; exact absurd he.symm hvq
      · exact h
      · exfalso
        apply closed p hup.symm
        intro z hz
        rcases cover (Γ.g.vtx (Γ.g.pair z)) with h2 | h2 | h2 | h2
        · rcases toU z h2 with rfl | rfl
          · rw [hxa] at hz; exact absurd hz hvp
          · rw [hyb] at hz; exact absurd hz.symm hpq
        · exact h2
        · exact (three (Γ.g.pair b) (Γ.g.pair e) (Γ.g.pair z) (by rw [hyb]; exact huq.symm)
            (by rw [h, hyb]) (by rw [h2, hyb])
            (fun h3 => hvnu (by rw [← he, hpinj h3, hvb]))
            (fun h3 => hup.symm (by rw [← hz, hpinj h3, hvb]))
            (fun h3 => hvp.symm (by rw [← hz, hpinj h3, he]))).elim
        · rcases hve _ h2 with h3 | h3
          · rw [hpinj h3, hva] at hz; exact absurd hz hup
          · have : z = Γ.g.pair e := by rw [← h3, pinv]
            rw [this, h] at hz; exact absurd hz.symm hpq
      · exact absurd (h.trans he.symm) (noself e (by rw [he]; exact hvnu))
    obtain ⟨c2, gp', hc2, hc21, hfc2, hcp, hgp', hkp'⟩ :=
      bivalent_partner hD v f hv' hpow (Γ.g.pair e) (hnt _ (by rw [hpe]; exact hup.symm))
    rw [hpe] at hc2 hcp hkp'
    have hqc : Γ.g.vtx (Γ.g.pair c2) = q := by
      rcases cover (Γ.g.vtx (Γ.g.pair c2)) with h | h | h | h
      · rcases toU c2 h with h' | h'
        · rw [h', hxa] at hc2; exact absurd hc2 hvp
        · rw [h', hyb] at hc2; exact absurd hc2 hpq.symm
      · exact absurd (h.trans hc2.symm) (noself c2 (by rw [hc2]; exact hup.symm))
      · exact h
      · rcases hve _ h with h3 | h3
        · rw [hpinj h3, hva] at hc2; exact absurd hc2 hup
        · exact absurd (show c2 = Γ.g.pair e by rw [← h3, pinv]) hc21
    have hcd : Γ.g.pair c2 = d := by
      rcases hdq _ hqc with h | h
      · rw [hpinj h, hvb] at hc2; exact absurd hc2 hup
      · exact h
    have hdc : Γ.g.pair d = c2 := by rw [← hcd, pinv]
    have hfa : Γ.g.field a = (Γ.g.field (Γ.g.pair a)).dual := by rw [hD.wf.dual a, dd]
    have hfpe : Γ.g.field (Γ.g.pair e) = Γ.g.field (Γ.g.pair a) := by
      rw [hD.wf.dual e, hfe, dd]
    have hfc2' : Γ.g.field c2 = (Γ.g.field (Γ.g.pair a)).dual := by rw [hfc2, hfpe]
    have hfd' : Γ.g.field d = Γ.g.field (Γ.g.pair a) := by
      rw [← hcd, hD.wf.dual c2, hfc2', dd]
    have hfpb : Γ.g.field (Γ.g.pair b) = (Γ.g.field (Γ.g.pair a)).dual := by
      rw [← hfd', hfd, dd]
    have hfb : Γ.g.field b = Γ.g.field (Γ.g.pair a) := by
      rw [← dd (Γ.g.field b), ← hD.wf.dual b, hfpb, dd]
    have kp : Γ.g.kind p = .current f := by
      rw [kindCur p gp' hup.symm hvp.symm hkp', ← hgvf,
        flav _ _ _ hgp' (by rw [hfpe]; exact hgv)]
    have kq : Γ.g.kind q = .current f := by
      rw [kindCur q gq' huq.symm hvq.symm hkq', ← hgvf,
        flav _ _ _ hgq' (by rw [hfpb]; exact flavD _ _ hgv)]
    let V : Fin 4 → Fin Γ.g.nV := ![u, p, q, v]
    let H : Fin 8 → Fin Γ.g.nH := ![a, b, c2, Γ.g.pair e, Γ.g.pair b, d, e, Γ.g.pair a]
    have hab : a ≠ b := by rintro rfl; rw [hxa] at hyb; exact hvq hyb
    have hV : Function.Bijective V := by
      refine ⟨fun i j hij => ?_, fun w => ?_⟩
      · fin_cases i <;> fin_cases j <;> simp [V] at hij ⊢ <;>
          first
          | exact hup hij | exact huq hij | exact hpq hij | exact hvp hij | exact hvq hij
          | exact huv hij | exact hup hij.symm | exact huq hij.symm | exact hpq hij.symm
          | exact hvp hij.symm | exact hvq hij.symm | exact huv hij.symm
      · rcases cover w with rfl | rfl | rfl | rfl
        exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩]
    have hH : Function.Bijective H := by
      refine ⟨fun i j hij => ?_, fun x => ?_⟩
      · fin_cases i <;> fin_cases j <;> simp [H] at hij ⊢ <;>
          first
          | exact hab hij | exact hab hij.symm | exact hc21 hij | exact hc21 hij.symm
          | exact hdb hij | exact hdb hij.symm | exact hea hij | exact hea hij.symm
          | (have h' := congrArg Γ.g.vtx hij
             simp only [hva, hvb, hc2, hpe, hd, hyb, he, hxa] at h'
             first
             | exact hup h' | exact huq h' | exact hpq h' | exact hvp h' | exact hvq h'
             | exact huv h' | exact hup h'.symm | exact huq h'.symm | exact hpq h'.symm
             | exact hvp h'.symm | exact hvq h'.symm | exact huv h'.symm)
      · rcases cover (Γ.g.vtx x) with h | h | h | h
        · rcases hatu x h with rfl | rfl
          exacts [⟨0, rfl⟩, ⟨1, rfl⟩]
        · rcases hcp x h with rfl | rfl
          exacts [⟨3, rfl⟩, ⟨2, rfl⟩]
        · rcases hdq x h with rfl | rfl
          exacts [⟨4, rfl⟩, ⟨5, rfl⟩]
        · rcases hve x h with rfl | rfl
          exacts [⟨7, rfl⟩, ⟨6, rfl⟩]
    subst hgvf
    rcases hgv with hF | hF
    on_goal 1 => refine .inr (.inr (.inl ?_))
    on_goal 2 => refine .inl ?_
    all_goals
      exact mem_labellings_of_bijective V H hV hH
        (fun h => by fin_cases h <;> simp [H, V, hva, hvb, hc2, hpe, hd, hyb, he, hxa])
        (fun w => by fin_cases w <;> simp [V, hut, kp, kq, hv])
        (fun h => by fin_cases h <;> simp [H, pinv, hcd, hdc])
        (fun h => by
          fin_cases h <;> simp [H, hfa, hfb, hfd', hfpb, hfc2', hfpe, hfe, hF, FieldKind.dual])
        (fun w => by fin_cases w <;> simp [V, hus, hps, hqs, hsv])
  · exfalso; rw [hxa] at hsa; rw [hyb, hsa] at hsb; exact Bool.noConfusion hsb

end DISFact.CtGraphs
