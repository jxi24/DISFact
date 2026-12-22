import DISFact.Assembly.WitnessQuarkLoop

/-!
# Orderings along the quark line of the order-two witness graphs [P5.V.d2]

Step (a'') of the matching-flavour quark case: both `g_s`-carrying vertices are quark-gluon
vertices `p`, `q`.

* `QuarkLineOrder`: the six orderings of `p, q` and the photon vertices `x, y` along the quark line
  that leaves and re-enters the target;
* `orderTwo_quarkOrder_or_loop`: the list is complete, up to graphs with a closed quark loop
  through one quark-gluon vertex, which vanish (`Tr tᵃ = 0`);
* `HasQuarkOrder.cut_sides`: the sides of the vertices in each DIS cut;
* `HasQuarkOrder.uvSubsOf_eq_nil_of_gluon_cut`: a cut through the gluon has no UV subtraction;
* `dimRegContinuity_spacelikeWitness_le_two_of_orders`: the witness clause for `k ≤ 2` from the
  six orderings.
-/

namespace DISFact

open Filter MeasureTheory Set Topology

/-- **[P5.V.d2] Orderings along the target quark line** of an order-two graph with quark-gluon
vertices `p, q` and photon vertices `x, y`, starting from the target's outgoing quark leg:
self-energy on the outgoing target leg, correction of the first photon vertex, ladder (the gluon
spans both photon vertices), self-energy of the struck line, correction of the second photon
vertex, self-energy on the returning target leg. -/
inductive QuarkLineOrder
  | legFirst | vertexFirst | ladder | struck | vertexSecond | legSecond
  deriving DecidableEq

/-- **[P5.V.d2]** The six orderings. -/
instance : Fintype QuarkLineOrder :=
  ⟨{.legFirst, .vertexFirst, .ladder, .struck, .vertexSecond, .legSecond}, fun o => by
    cases o <;> decide⟩

/-- **[P5.V.d2]** The vertices met along the quark line. -/
def QuarkLineOrder.word {α : Type*} : QuarkLineOrder → α → α → α → α → List α
  | .legFirst, p, q, x, y => [p, q, x, y]
  | .vertexFirst, p, q, x, y => [p, x, q, y]
  | .ladder, p, q, x, y => [p, x, y, q]
  | .struck, p, q, x, y => [x, p, q, y]
  | .vertexSecond, p, q, x, y => [x, p, y, q]
  | .legSecond, p, q, x, y => [x, y, p, q]

/-- **[P5.V.d2]** The vertex list commutes with maps. -/
theorem QuarkLineOrder.map_word {α β : Type*} (e : α → β) (o : QuarkLineOrder) (p q x y : α) :
    (o.word p q x y).map e = o.word (e p) (e q) (e x) (e y) := by
  cases o <;> rfl

set_option maxRecDepth 100000 in
set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
/-- **[P5.V.d2]** The successor permutation of five vertices `0` (target), `1, 2` (quark-gluon),
`3, 4` (photon): either a single cycle in one of the six orderings, or a cycle off `0`. -/
theorem quarkLine_perm_cases : ∀ s0 : Fin 5, s0 ≠ 0 → ∀ s1 : Fin 5, s1 ≠ s0 →
    ∀ s2 : Fin 5, (s2 ≠ s0 ∧ s2 ≠ s1) → ∀ s3 : Fin 5, (s3 ≠ s0 ∧ s3 ≠ s1 ∧ s3 ≠ s2) →
    ∀ s4 : Fin 5, (s4 ≠ s0 ∧ s4 ≠ s1 ∧ s4 ≠ s2 ∧ s4 ≠ s3) →
    ![s0, s1, s2, s3, s4] s0 ≠ 0 →
    (∃ (o : QuarkLineOrder) (a b : Bool),
      o.word (cond a 1 2) (cond a 2 1) (cond b 3 4) (cond b 4 3) =
        [s0, ![s0, s1, s2, s3, s4] s0, ![s0, s1, s2, s3, s4] (![s0, s1, s2, s3, s4] s0),
          ![s0, s1, s2, s3, s4] (![s0, s1, s2, s3, s4] (![s0, s1, s2, s3, s4] s0))] ∧
      ![s0, s1, s2, s3, s4] (![s0, s1, s2, s3, s4] (![s0, s1, s2, s3, s4]
        (![s0, s1, s2, s3, s4] s0))) = 0) ∨
    s3 = 3 ∨ s4 = 4 ∨ (s3 = 4 ∧ s4 = 3) ∨ (s1 = 2 ∧ s2 = 1) ∨ s1 = 1 ∨ s2 = 2 ∨
    (s1 = 3 ∧ s3 = 1) ∨ (s1 = 4 ∧ s4 = 1) ∨ (s2 = 3 ∧ s3 = 2) ∨ (s2 = 4 ∧ s4 = 2) := by
  decide +kernel

variable {nf : ℕ}

/-- **[P5.V.d2] One step along the fermion flow:** a quark line of flavour `f` from `a` to `b`. -/
def QuarkStep (G : FGraph nf) (f : Fin nf) (a b : Fin G.nV) : Prop :=
  ∃ h, G.vtx h = a ∧ G.field h = .quark f ∧ G.vtx (G.pair h) = b

/-- **[P5.V.d2] Local structure** of an order-two forward graph with target `T` (one quark and one
antiquark leg), quark-gluon vertices `v, u` and photon vertices `x, y`. -/
structure QuarkLineVertices (G : FGraph nf) (T v u x y : Fin G.nV) : Prop where
  wf : G.WellFormed
  nodup : [T, v, u, x, y].Nodup
  cover : ∀ w, w = T ∨ w = v ∨ w = u ∨ w = x ∨ w = y
  kT : G.kind T = .target
  kv : ∃ g, G.kind v = .qqg g
  ku : ∃ g, G.kind u = .qqg g
  kx : ∃ g, G.kind x = .current g
  ky : ∃ g, G.kind y = .current g
  out : ∀ w, ∃ h g, G.vtx h = w ∧ G.field h = .quark g
  inn : ∀ w, ∃ h g, G.vtx h = w ∧ G.field h = .antiquark g
  uniq : ∀ h h', G.vtx h = G.vtx h' → G.field h = G.field h' → h = h'
  flav : ∀ h h' g g', G.vtx h = G.vtx h' → (G.field h = .quark g ∨ G.field h = .antiquark g) →
    (G.field h' = .quark g' ∨ G.field h' = .antiquark g') → g = g'
  kflav : ∀ h g g', G.field h = .quark g →
    (G.kind (G.vtx h) = .qqg g' ∨ G.kind (G.vtx h) = .current g') → g = g'
  species : ∀ h, (∃ g, G.field h = .quark g) ∨ (∃ g, G.field h = .antiquark g) ∨
    G.field h = .gluon
  gluon : ∀ h, G.field h = .gluon → G.vtx h = v ∨ G.vtx h = u
  gluon_ex : ∃ h, G.vtx h = v ∧ G.field h = .gluon

/-- **[P5.V.d2]** The local structure holds for an order-two DIS graph without counterterm
vertices whose target has exactly a quark and an antiquark leg and whose `g_s`-carrying vertices
are both quark-gluon vertices. -/
theorem exists_quarkLineVertices {G : FGraph nf} {s₀ : Fin G.nV → Bool}
    (hD : (⟨G, s₀⟩ : CutGraph nf).IsDIS) (hct : ∀ v, (G.kind v).ctOrder = none)
    {T : Fin G.nV} {hq ha : Fin G.nH} {f : Fin nf} (hT : G.kind T = .target)
    (hlegs : ∀ h, G.vtx h = T ↔ h = hq ∨ h = ha) (fq : G.field hq = .quark f)
    (fa : G.field ha = .antiquark f) {v u : Fin G.nV} (hvu : v ≠ u)
    (hv : ∃ g, G.kind v = .qqg g) (hu : ∃ g, G.kind u = .qqg g)
    (hrest : ∀ w, w ≠ v → w ≠ u → (G.kind w).gPower = 0) :
    ∃ x y, QuarkLineVertices G T v u x y := by
  classical
  obtain ⟨T', hT'⟩ := hD.exists_target
  have hTu : ∀ w, G.kind w = .target ↔ w = T := fun w =>
    (hT' w).trans (by rw [(hT' T).mp hT])
  have hkind : ∀ w, w ≠ T → (∃ g, G.kind w = .qqg g) ∨ ∃ g, G.kind w = .current g := by
    intro w hw
    by_cases h1 : w = v
    · subst h1; exact Or.inl hv
    by_cases h2 : w = u
    · subst h2; exact Or.inl hu
    have h0 := hrest w h1 h2
    have a1 := hct w
    have a2 := hD.no_pdfOp w
    have a3 : G.kind w ≠ .target := fun h => hw ((hTu w).mp h)
    change ∀ a, G.kind w ≠ .pdfOp a at a2
    cases hk : G.kind w <;> simp_all [VertexKind.gPower, VertexKind.ctOrder]
  obtain ⟨g1, g2, x, y, hxy, hx, hy, -, -, huniq⟩ := hD.currents
  change (G.kind x).photonFlavor = some g1 at hx
  change (G.kind y).photonFlavor = some g2 at hy
  have hcur : ∀ w g, (G.kind w).photonFlavor = some g → ∃ g, G.kind w = .current g := by
    intro w g hg
    have hw : w ≠ T := fun h => by rw [h, hT] at hg; simp at hg
    rcases hkind w hw with ⟨g', h⟩ | h
    · rw [h] at hg; simp at hg
    · exact h
  have hkx := hcur x _ hx
  have hky := hcur y _ hy
  -- the fields at a vertex off the target
  have hms : ∀ w, w ≠ T → ∃ g, (G.kind w = .qqg g ∧
        (G.halfEdgesAt w).val.map G.field = {.quark g, .antiquark g, .gluon}) ∨
      (G.kind w = .current g ∧ (G.halfEdgesAt w).val.map G.field = {.quark g, .antiquark g}) := by
    intro w hw
    rcases hkind w hw with ⟨g, h⟩ | ⟨g, h⟩
    · refine ⟨g, Or.inl ⟨h, ?_⟩⟩
      rcases hD.wf.signature w _ (by change (G.kind w).signature = _; rw [h]; rfl) with h' | ⟨a, h', -⟩
      · exact h'
      · exact absurd h' (hD.no_pdfOp _ a)
    · refine ⟨g, Or.inr ⟨h, ?_⟩⟩
      rcases hD.wf.signature w _ (by change (G.kind w).signature = _; rw [h]; rfl) with h' | ⟨a, h', -⟩
      · exact h'
      · exact absurd h' (hD.no_pdfOp _ a)
  have hmem : ∀ h, G.field h ∈ (G.halfEdgesAt (G.vtx h)).val.map G.field := fun h =>
    Multiset.mem_map_of_mem _ (by simp [FGraph.halfEdgesAt])
  have hex : ∀ w φ, φ ∈ (G.halfEdgesAt w).val.map G.field → ∃ h, G.vtx h = w ∧ G.field h = φ := by
    intro w φ hφ
    obtain ⟨h, h1, h2⟩ := Multiset.mem_map.mp hφ
    exact ⟨h, by simpa [FGraph.halfEdgesAt] using h1, h2⟩
  have hfl : ∀ h, G.vtx h ≠ T → ∃ g, (G.kind (G.vtx h) = .qqg g ∨ G.kind (G.vtx h) = .current g) ∧
      (G.field h = .quark g ∨ G.field h = .antiquark g ∨
        G.field h = .gluon ∧ G.kind (G.vtx h) = .qqg g) := by
    intro h hw
    have hm := hmem h
    obtain ⟨g, ⟨hk, hs⟩ | ⟨hk, hs⟩⟩ := hms _ hw <;> rw [hs] at hm <;> simp at hm
    · exact ⟨g, Or.inl hk, by tauto⟩
    · exact ⟨g, Or.inr hk, by tauto⟩
  have hftgt : ∀ h, G.vtx h = T → G.field h = .quark f ∧ h = hq ∨ G.field h = .antiquark f ∧ h = ha := by
    intro h hh
    rcases (hlegs h).mp hh with rfl | rfl
    · exact Or.inl ⟨fq, rfl⟩
    · exact Or.inr ⟨fa, rfl⟩
  have hvT : v ≠ T := fun h => by obtain ⟨g, hg⟩ := hv; rw [h, hT] at hg; cases hg
  have huT : u ≠ T := fun h => by obtain ⟨g, hg⟩ := hu; rw [h, hT] at hg; cases hg
  have hxT : x ≠ T := fun h => by obtain ⟨g, hg⟩ := hkx; rw [h, hT] at hg; cases hg
  have hyT : y ≠ T := fun h => by obtain ⟨g, hg⟩ := hky; rw [h, hT] at hg; cases hg
  have hcv : ∀ {a b : Fin G.nV}, (∃ g, G.kind a = .current g) → (∃ g, G.kind b = .qqg g) → a ≠ b := by
    rintro a b ⟨g, hg⟩ ⟨g', hg'⟩ rfl
    rw [hg] at hg'; cases hg'
  refine ⟨x, y, ⟨hD.wf, ?_, ?_, hT, hv, hu, hkx, hky, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · have := hcv hkx hv; have := hcv hkx hu; have := hcv hky hv; have := hcv hky hu
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      not_false_eq_true, List.nodup_nil, and_true]
    exact ⟨⟨hvT.symm, huT.symm, hxT.symm, hyT.symm⟩, ⟨hvu, by tauto, by tauto⟩,
      ⟨by tauto, by tauto⟩, hxy⟩
  · intro w
    by_cases hw : w = T
    · exact Or.inl hw
    by_cases h1 : w = v
    · tauto
    by_cases h2 : w = u
    · tauto
    rcases hkind w hw with ⟨g, h⟩ | ⟨g, h⟩
    · have := hrest w h1 h2; rw [h] at this; simp [VertexKind.gPower] at this
    · have := huniq w g (by change (G.kind w).photonFlavor = _; rw [h]; rfl)
      tauto
  · intro w
    by_cases hw : w = T
    · exact ⟨hq, f, by rw [hw]; exact (hlegs hq).mpr (Or.inl rfl), fq⟩
    · obtain ⟨g, ⟨-, hs⟩ | ⟨-, hs⟩⟩ := hms w hw <;>
      · obtain ⟨h, h1, h2⟩ := hex w (.quark g) (by rw [hs]; simp)
        exact ⟨h, g, h1, h2⟩
  · intro w
    by_cases hw : w = T
    · exact ⟨ha, f, by rw [hw]; exact (hlegs ha).mpr (Or.inr rfl), fa⟩
    · obtain ⟨g, ⟨-, hs⟩ | ⟨-, hs⟩⟩ := hms w hw <;>
      · obtain ⟨h, h1, h2⟩ := hex w (.antiquark g) (by rw [hs]; simp)
        exact ⟨h, g, h1, h2⟩
  · intro h h' hh hf
    by_cases hw : G.vtx h = T
    · rcases hftgt h hw with ⟨a, b⟩ | ⟨a, b⟩ <;> rcases hftgt h' (hh ▸ hw) with ⟨c, d⟩ | ⟨c, d⟩
      · rw [b, d]
      · rw [a, c] at hf; cases hf
      · rw [a, c] at hf; cases hf
      · rw [b, d]
    · by_contra hne
      obtain ⟨g, ⟨-, hs⟩ | ⟨-, hs⟩⟩ := hms _ hw <;>
      · have h2 := GE.two_le_count_of_ne (Γ := ⟨G, s₀⟩) (f := G.field h) hs hne rfl hh.symm rfl
          hf.symm
        refine absurd h2 (not_le.mpr (Nat.lt_succ_of_le
          (Multiset.nodup_iff_count_le_one.mp ?_ _)))
        simp
  · intro h h' g g' hh hf hf'
    by_cases hw : G.vtx h = T
    · rcases hftgt h hw with ⟨a, -⟩ | ⟨a, -⟩ <;> rcases hftgt h' (hh ▸ hw) with ⟨c, -⟩ | ⟨c, -⟩ <;>
        rw [a] at hf <;> rw [c] at hf' <;> simp at hf hf' <;> rw [← hf, ← hf']
    · obtain ⟨a, a1, a2⟩ := hfl h hw
      obtain ⟨b, b1, b2⟩ := hfl h' (hh ▸ hw)
      have hab : a = b := by
        rw [← hh] at b1
        rcases a1 with a1 | a1 <;> rcases b1 with b1 | b1 <;> rw [a1] at b1 <;> simp at b1 <;>
          exact b1
      have e1 : g = a := by
        rcases hf with e | e <;> rw [e] at a2 <;> simp at a2 <;> exact a2
      have e2 : g' = b := by
        rcases hf' with e | e <;> rw [e] at b2 <;> simp at b2 <;> exact b2
      rw [e1, e2, hab]
  · intro h g g' hf hk
    have hw : G.vtx h ≠ T := fun e => by rw [e, hT] at hk; simp at hk
    obtain ⟨a, a1, a2⟩ := hfl h hw
    have e1 : g = a := by rw [hf] at a2; simpa using a2
    have e2 : a = g' := by
      rcases a1 with a1 | a1 <;> rcases hk with b1 | b1 <;> rw [a1] at b1 <;> simp at b1 <;>
        exact b1
    rw [e1, e2]
  · intro h
    by_cases hw : G.vtx h = T
    · rcases hftgt h hw with ⟨a, -⟩ | ⟨a, -⟩
      · exact Or.inl ⟨f, a⟩
      · exact Or.inr (Or.inl ⟨f, a⟩)
    · obtain ⟨g, -, e | e | ⟨e, -⟩⟩ := hfl h hw
      · exact Or.inl ⟨g, e⟩
      · exact Or.inr (Or.inl ⟨g, e⟩)
      · exact Or.inr (Or.inr e)
  · intro h hf
    have hw : G.vtx h ≠ T := fun hw => by
      rcases hftgt h hw with ⟨a, -⟩ | ⟨a, -⟩ <;> rw [hf] at a <;> cases a
    obtain ⟨g, -, e | e | ⟨-, e⟩⟩ := hfl h hw
    · rw [hf] at e; cases e
    · rw [hf] at e; cases e
    · by_contra hn
      push Not at hn
      have := hrest _ hn.1 hn.2
      rw [e] at this; simp [VertexKind.gPower] at this
  · obtain ⟨g, ⟨-, hs⟩ | ⟨hk, -⟩⟩ := hms v hvT
    · exact hex v .gluon (by rw [hs]; simp)
    · obtain ⟨g', hg'⟩ := hv; rw [hk] at hg'; cases hg'

/-- **[P5.V.d2] Quark-line ordering of a graph:** the vertices are the target `T`, quark-gluon
vertices `p, q` and photon vertices `x, y`, all of flavour `f`; the quark line runs from `T`
through `o.word p q x y` back to `T`, and one gluon line joins `p` and `q`. -/
structure HasQuarkOrder (G : FGraph nf) (f : Fin nf) (o : QuarkLineOrder)
    (T p q x y : Fin G.nV) : Prop where
  verts : QuarkLineVertices G T p q x y
  kp : G.kind p = .qqg f
  kq : G.kind q = .qqg f
  kx : G.kind x = .current f
  ky : G.kind y = .current f
  chain : List.IsChain (QuarkStep G f) (T :: (o.word p q x y ++ [T]))
  gluon : ∃ g, G.vtx g = p ∧ G.field g = .gluon ∧ G.vtx (G.pair g) = q

namespace QuarkLineVertices

variable {G : FGraph nf} {T v u x y : Fin G.nV}

/-- **[P5.V.d2]** The gluon line joins the two quark-gluon vertices. -/
theorem gluon_pair (L : QuarkLineVertices G T v u x y) {h : Fin G.nH} (hh : G.vtx h = v)
    (hf : G.field h = .gluon) : G.vtx (G.pair h) = u := by
  have hf' : G.field (G.pair h) = .gluon := by rw [L.wf.dual, hf]; rfl
  refine (L.gluon _ hf').resolve_left fun e => ?_
  exact L.wf.no_external h (L.uniq _ _ (e.trans hh.symm) (hf'.trans hf.symm))

/-- **[P5.V.d2]** Exchanging the two quark-gluon vertices. -/
theorem swap_gluon (L : QuarkLineVertices G T v u x y) : QuarkLineVertices G T u v x y := by
  obtain ⟨h, h1, h2⟩ := L.gluon_ex
  have hn := L.nodup
  refine ⟨L.wf, ?_, fun w => ?_, L.kT, L.ku, L.kv, L.kx, L.ky, L.out, L.inn, L.uniq, L.flav,
    L.kflav, L.species, fun h hh => (L.gluon h hh).symm,
    ⟨G.pair h, L.gluon_pair h1 h2, by rw [L.wf.dual, h2]; rfl⟩⟩
  · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      not_false_eq_true, List.nodup_nil, and_true] at hn ⊢
    have h' : u ≠ v := fun e => hn.2.1.1 e.symm
    tauto
  · have := L.cover w; tauto

/-- **[P5.V.d2]** Exchanging the two photon vertices. -/
theorem swap_photon (L : QuarkLineVertices G T v u x y) : QuarkLineVertices G T v u y x := by
  have hn := L.nodup
  refine ⟨L.wf, ?_, fun w => ?_, L.kT, L.kv, L.ku, L.ky, L.kx, L.out, L.inn, L.uniq, L.flav,
    L.kflav, L.species, L.gluon, L.gluon_ex⟩
  · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      not_false_eq_true, List.nodup_nil, and_true] at hn ⊢
    have h' : y ≠ x := fun e => hn.2.2.2 e.symm
    tauto
  · have := L.cover w; tauto

end QuarkLineVertices

/-- **[P5.V.d2]** A closed quark loop through the quark-gluon vertex `N` and at most one photon
vertex `P` (`P = N`: self-contraction): the graph data of `GE.preIntegrand_eq_zero_of_quarkLoop`. -/
def HasQuarkLoop (G : FGraph nf) : Prop :=
  ∃ (N P : Fin G.nV) (g : Fin nf) (a b : Fin G.nH), G.kind N = .qqg g ∧
    (P = N ∨ (G.kind P).photonFlavor.isSome) ∧ G.vtx a = N ∧ G.vtx b = P ∧
    G.vtx (G.pair a) = P ∧ G.vtx (G.pair b) = N ∧ (G.field a).quarkLike = true ∧
    (G.field b).quarkLike = true ∧
    (∀ k, G.vtx k = N → (G.field k).quarkLike = true → k = a ∨ k = G.pair b) ∧
    ∀ k, G.vtx k = P → (G.field k).quarkLike = true → k = b ∨ k = G.pair a

/-- **[P5.V.d2] Completeness of the list of orderings** (step (a'')): a graph with the local
structure `QuarkLineVertices` whose target legs end on different vertices is one of the six
quark-line orderings, or it has a closed quark loop through one quark-gluon vertex. The other
closed loops are components cut off from the target. -/
theorem orderTwo_quarkOrder_or_loop {G : FGraph nf} {T v u x y : Fin G.nV}
    (L : QuarkLineVertices G T v u x y) {hq ha : Fin G.nH} {f : Fin nf} (hqT : G.vtx hq = T)
    (haT : G.vtx ha = T) (fq : G.field hq = .quark f) (fa : G.field ha = .antiquark f)
    (hne : G.vtx (G.pair hq) ≠ G.vtx (G.pair ha)) :
    (∃ o p q x' y', HasQuarkOrder G f o T p q x' y') ∨ HasQuarkLoop G := by
  classical
  choose hO fl hOv hOf using L.out
  let nx : Fin G.nV → Fin G.nV := fun w => G.vtx (G.pair (hO w))
  have hOu : ∀ h g, G.field h = .quark g → h = hO (G.vtx h) := by
    intro h g hg
    have h1 := hOv (G.vtx h)
    have := L.flav h (hO (G.vtx h)) g (fl (G.vtx h)) h1.symm (Or.inl hg) (Or.inl (hOf _))
    exact L.uniq _ _ h1.symm (by rw [hg, hOf, this])
  have hOin : ∀ h g, G.field h = .antiquark g →
      G.pair h = hO (G.vtx (G.pair h)) ∧ nx (G.vtx (G.pair h)) = G.vtx h := by
    intro h g hg
    have h1 : G.field (G.pair h) = .quark g := by rw [L.wf.dual, hg]; rfl
    have h2 := hOu _ _ h1
    exact ⟨h2, by simp only [nx]; rw [← h2, G.pair_invol]⟩
  have hpf : ∀ w, G.field (G.pair (hO w)) = .antiquark (fl w) := fun w => by
    rw [L.wf.dual, hOf]; rfl
  have hinj : ∀ w w', nx w = nx w' → w = w' := by
    intro w w' h
    have h1 := L.flav _ _ (fl w) (fl w') h (Or.inr (hpf w)) (Or.inr (hpf w'))
    have h2 := L.uniq _ _ h (by rw [hpf, hpf, h1])
    have h3 : hO w = hO w' := by rw [← G.pair_invol (hO w), h2, G.pair_invol]
    rw [← hOv w, h3, hOv]
  -- a set closed under the flow, not separating the gluon line, contains the target
  have hclosed : ∀ (S : Fin G.nV → Prop) (a : Fin G.nV), S a → ¬ S T → (S v ↔ S u) →
      (∀ w, S w → S (nx w)) → (∀ w, S (nx w) → S w) → False := by
    intro S a hSa hST hg h1 h2
    obtain ⟨b, c, ⟨h, hb, hc⟩, hSb, hSc⟩ :=
      CutGraph.exists_boundary_step (L.wf.connected a T) S hSa hST
    apply hSc
    rcases L.species h with ⟨g, hf⟩ | ⟨g, hf⟩ | hf
    · rw [← hc, hOu h g hf, hb]; exact h1 _ hSb
    · obtain ⟨-, e⟩ := hOin h g hf
      rw [← hc]
      exact h2 _ (by rw [e, hb]; exact hSb)
    · have hf' : G.field (G.pair h) = .gluon := by rw [L.wf.dual, hf]; rfl
      rcases L.gluon h hf with e | e <;> rcases L.gluon _ hf' with e' | e' <;>
        rw [hb] at e <;> rw [hc] at e' <;> subst e <;> subst e' <;> tauto
  have hloop : ∀ N P, (∃ g, G.kind N = .qqg g) → (P = N ∨ (G.kind P).photonFlavor.isSome) →
      nx N = P → nx P = N → HasQuarkLoop G := by
    rintro N P ⟨g, hN⟩ hP h1 h2
    have key : ∀ A B, nx B = A → ∀ k, G.vtx k = A → (G.field k).quarkLike = true →
        k = hO A ∨ k = G.pair (hO B) := by
      intro A B hBA k hk hkq
      rcases L.species k with ⟨g, hf⟩ | ⟨g, hf⟩ | hf
      · left; rw [← hk]; exact hOu k g hf
      · right
        obtain ⟨e1, e2⟩ := hOin k g hf
        have : G.vtx (G.pair k) = B := hinj _ _ (by rw [e2, hk, hBA])
        rw [this] at e1
        rw [← e1, G.pair_invol]
      · rw [hf] at hkq; simp [FieldKind.quarkLike] at hkq
    exact ⟨N, P, g, hO N, hO P, hN, hP, hOv N, hOv P, h1, h2, by rw [hOf]; rfl, by rw [hOf]; rfl,
      key N P h2, key P N h1⟩
  -- transport to `Fin 5`
  let e : Fin 5 → Fin G.nV := ![T, v, u, x, y]
  have hsurj : ∀ w, ∃ i, e i = w := by
    intro w
    rcases L.cover w with rfl | rfl | rfl | rfl | rfl
    exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩, ⟨4, rfl⟩]
  have hn := L.nodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    not_false_eq_true, List.nodup_nil, and_true] at hn
  obtain ⟨⟨nTv, nTu, nTx, nTy⟩, ⟨nvu, nvx, nvy⟩, ⟨nux, nuy⟩, nxy⟩ := hn
  choose σ hσ using fun i => hsurj (nx (e i))
  have hσi : ∀ i j, σ i = σ j → i = j := by
    intro i j h
    have h1 : e i = e j := hinj _ _ (by rw [← hσ, ← hσ, h])
    have hei : Function.Injective e := by
      have : (List.ofFn e).Nodup := by
        simpa [e, List.ofFn_succ] using L.nodup
      exact List.nodup_ofFn.mp this
    exact hei h1
  have hnT : nx T = G.vtx (G.pair hq) := by
    simp only [nx]; rw [← hqT, ← hOu hq f fq]
  have hd : nx (G.vtx (G.pair ha)) = T := by rw [(hOin ha f fa).2, haT]
  have hσ0 : σ 0 ≠ 0 := by
    intro h
    have h1 := hσ 0
    rw [h] at h1
    have h2 : nx T = T := h1.symm
    exact L.wf.no_target_selfloop hq (by rw [hqT]; exact L.kT) (by rw [← hnT, h2]; exact L.kT)
  have hvec : ∀ i, ![σ 0, σ 1, σ 2, σ 3, σ 4] i = σ i := by
    intro i; fin_cases i <;> rfl
  have hσσ : σ (σ 0) ≠ 0 := by
    intro h
    have h1 := hσ (σ 0)
    rw [h, hσ 0] at h1
    have h2 : nx (nx T) = T := h1.symm
    exact hne (by rw [← hnT]; exact hinj _ _ (h2.trans hd.symm))
  have hd' : ∀ i j, i ≠ j → σ i ≠ σ j := fun i j h h' => h (hσi i j h')
  have hcases := quarkLine_perm_cases (σ 0) hσ0 (σ 1) (hd' _ _ (by decide)) (σ 2)
    ⟨hd' _ _ (by decide), hd' _ _ (by decide)⟩ (σ 3)
    ⟨hd' _ _ (by decide), hd' _ _ (by decide), hd' _ _ (by decide)⟩ (σ 4)
    ⟨hd' _ _ (by decide), hd' _ _ (by decide), hd' _ _ (by decide), hd' _ _ (by decide)⟩
    (by rw [hvec]; exact hσσ)
  simp only [hvec] at hcases
  have n1 : nx v = e (σ 1) := (hσ 1).symm
  have n2 : nx u = e (σ 2) := (hσ 2).symm
  have n3 : nx x = e (σ 3) := (hσ 3).symm
  have n4 : nx y = e (σ 4) := (hσ 4).symm
  have phx : (G.kind x).photonFlavor.isSome := by obtain ⟨g, h⟩ := L.kx; rw [h]; rfl
  have phy : (G.kind y).photonFlavor.isSome := by obtain ⟨g, h⟩ := L.ky; rw [h]; rfl
  rcases hcases with ⟨o, a, b, hw, h0⟩ | h | h | ⟨h, h'⟩ | ⟨h, h'⟩ | h | h | ⟨h, h'⟩ | ⟨h, h'⟩ |
    ⟨h, h'⟩ | ⟨h, h'⟩
  · left
    have hw' := congrArg (List.map e) hw
    rw [QuarkLineOrder.map_word] at hw'
    simp only [List.map_cons, List.map_nil, hσ] at hw'
    change _ = [nx T, nx (nx T), nx (nx (nx T)), nx (nx (nx (nx T)))] at hw'
    have hback : nx (nx (nx (nx (nx T)))) = T := by
      have := hσ (σ (σ (σ (σ 0))))
      rw [h0] at this
      simp only [hσ] at this
      exact this.symm
    have hstep : ∀ w, fl w = f → QuarkStep G f w (nx w) ∧ fl (nx w) = f := by
      intro w hwf
      refine ⟨⟨hO w, hOv w, by rw [hOf, hwf], rfl⟩, ?_⟩
      exact (L.flav (G.pair (hO w)) (hO (nx w)) (fl w) (fl (nx w)) (hOv _).symm
        (Or.inr (hpf w)) (Or.inl (hOf _))).symm.trans hwf
    have f0 : fl T = f := by
      have := hOu hq f fq
      rw [hqT] at this
      have h2 := hOf T
      rw [← this, fq] at h2
      simpa using h2.symm
    obtain ⟨s0, f1⟩ := hstep _ f0
    obtain ⟨s1, f2⟩ := hstep _ f1
    obtain ⟨s2, f3⟩ := hstep _ f2
    obtain ⟨s3, f4⟩ := hstep _ f3
    obtain ⟨s4, -⟩ := hstep _ f4
    rw [hback] at s4
    have hchain : List.IsChain (QuarkStep G f)
        (T :: (o.word (e (cond a 1 2)) (e (cond a 2 1)) (e (cond b 3 4)) (e (cond b 4 3)) ++ [T])) := by
      rw [hw']
      simp [s0, s1, s2, s3, s4]
    have hall : ∀ w ∈ o.word (e (cond a 1 2)) (e (cond a 2 1)) (e (cond b 3 4)) (e (cond b 4 3)),
        fl w = f := by
      rw [hw']
      intro w hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl <;> assumption
    have hmk : ∀ p q x' y', QuarkLineVertices G T p q x' y' →
        List.IsChain (QuarkStep G f) (T :: (o.word p q x' y' ++ [T])) →
        (∀ w ∈ o.word p q x' y', fl w = f) → HasQuarkOrder G f o T p q x' y' := by
      intro p q x' y' L' hc hf
      have hfk : ∀ w g, fl w = f → (G.kind w = .qqg g ∨ G.kind w = .current g) → g = f := by
        intro w g h1 h2
        exact (L'.kflav (hO w) (fl w) g (hOf w) (by rw [hOv]; exact h2)).symm.trans h1
      have m : fl p = f ∧ fl q = f ∧ fl x' = f ∧ fl y' = f := by
        refine ⟨hf _ ?_, hf _ ?_, hf _ ?_, hf _ ?_⟩ <;> cases o <;> simp [QuarkLineOrder.word]
      obtain ⟨g1, k1⟩ := L'.kv
      obtain ⟨g2, k2⟩ := L'.ku
      obtain ⟨g3, k3⟩ := L'.kx
      obtain ⟨g4, k4⟩ := L'.ky
      obtain ⟨g, hg1, hg2⟩ := L'.gluon_ex
      exact ⟨L', by rw [k1, hfk _ _ m.1 (Or.inl k1)], by rw [k2, hfk _ _ m.2.1 (Or.inl k2)],
        by rw [k3, hfk _ _ m.2.2.1 (Or.inr k3)], by rw [k4, hfk _ _ m.2.2.2 (Or.inr k4)], hc,
        g, hg1, hg2, L'.gluon_pair hg1 hg2⟩
    refine ⟨o, _, _, _, _, hmk _ _ _ _ ?_ hchain hall⟩
    cases a <;> cases b
    · exact L.swap_gluon.swap_photon
    · exact L.swap_gluon
    · exact L.swap_photon
    · exact L
  · exfalso
    rw [h] at n3; change nx x = x at n3
    exact hclosed (· = x) x rfl nTx (by tauto) (fun w hw => by rw [hw, n3])
      (fun w hw => hinj _ _ (hw.trans n3.symm))
  · exfalso
    rw [h] at n4; change nx y = y at n4
    exact hclosed (· = y) y rfl nTy (by tauto) (fun w hw => by rw [hw, n4])
      (fun w hw => hinj _ _ (hw.trans n4.symm))
  · exfalso
    rw [h] at n3; rw [h'] at n4; change nx x = y at n3; change nx y = x at n4
    refine hclosed (fun w => w = x ∨ w = y) x (Or.inl rfl) (by tauto) (by tauto) ?_ ?_
    · rintro w (rfl | rfl)
      exacts [Or.inr n3, Or.inl n4]
    · rintro w (hw | hw)
      exacts [Or.inr (hinj _ _ (hw.trans n4.symm)), Or.inl (hinj _ _ (hw.trans n3.symm))]
  · exfalso
    rw [h] at n1; rw [h'] at n2; change nx v = u at n1; change nx u = v at n2
    refine hclosed (fun w => w = v ∨ w = u) v (Or.inl rfl) (by tauto) (by tauto) ?_ ?_
    · rintro w (rfl | rfl)
      exacts [Or.inr n1, Or.inl n2]
    · rintro w (hw | hw)
      exacts [Or.inr (hinj _ _ (hw.trans n2.symm)), Or.inl (hinj _ _ (hw.trans n1.symm))]
  · rw [h] at n1; exact Or.inr (hloop v v L.kv (Or.inl rfl) n1 n1)
  · rw [h] at n2; exact Or.inr (hloop u u L.ku (Or.inl rfl) n2 n2)
  · rw [h] at n1; rw [h'] at n3; exact Or.inr (hloop v x L.kv (Or.inr phx) n1 n3)
  · rw [h] at n1; rw [h'] at n4; exact Or.inr (hloop v y L.kv (Or.inr phy) n1 n4)
  · rw [h] at n2; rw [h'] at n3; exact Or.inr (hloop u x L.ku (Or.inr phx) n2 n3)
  · rw [h] at n2; rw [h'] at n4; exact Or.inr (hloop u y L.ku (Or.inr phy) n2 n4)

end DISFact
