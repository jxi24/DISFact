import DISFact.Assembly.NonVacuityStruckAll
import DISFact.Assembly.NonVacuityClassify

/-!
# [P5.V.1.X2] The two vertex orders: graph data and cuts

A forward graph with the order `vertexFirst` has two cuts for the witness: the real cut `T x c | y c' T` (`outerLeftG`) and
the virtual cut `T x c y | c' T` (`vertexG`), with the same numbering of vertices and half-edges. For `vertexSecond` they are
`T c y | c' x T` (`outerRightG`) and `T c | y c' x T` (`vertexRG`). All other cuts have remainder 0.
-/

namespace DISFact.NonVac

open Complex Filter Set Topology MeasureTheory _root_.DISFact.GE _root_.DISFact.CtGraphs _root_.DISFact.OrderTwo
  _root_.DISFact.HardKernelReal

variable {nf : ℕ}

/-! ### Tables -/

/-- **[P5.V.1.X2.t1]** The partner of each half-edge, gluon vertex on the left target leg. -/
def firstPair : Fin 12 → Fin 12 := ![7, 4, 10, 6, 1, 9, 3, 0, 11, 5, 2, 8]

/-- **[P5.V.1.X2.t2]** The partner of each half-edge, gluon vertex on the right target leg. -/
def secondPair : Fin 12 → Fin 12 := ![3, 6, 10, 0, 7, 9, 1, 4, 11, 5, 2, 8]

/-- **[P5.V.1.X2.t3]** The sides of the five vertices: target and first photon left, second photon right. -/
def tabSide (b c : Bool) : Fin 5 → Bool := ![true, true, false, b, c]

/-- **[P5.V.1.X2.t4]** The tables describe the graphs `realG`. -/
theorem realG_tables (f : Fin nf) {P : Fin 12 → Fin 12} (hP : ∀ h, P (P h) = h) (b c : Bool) :
    (∀ h : Fin 12, (realG f P hP b c).g.vtx h = tabVtx h) ∧
    (∀ h : Fin 12, (realG f P hP b c).g.field h = specField f (tabSpec h)) ∧
    (∀ v : Fin 5, (realG f P hP b c).g.kind v = tabKind f v) ∧
    ∀ v : Fin 5, (realG f P hP b c).side v = tabSide b c v := by
  refine ⟨fun h => ?_, fun h => ?_, fun v => ?_, fun v => ?_⟩
  · fin_cases h <;> rfl
  · fin_cases h <;> rfl
  · fin_cases v <;> rfl
  · fin_cases v <;> rfl

set_option maxHeartbeats 800000 in
/-- **[P5.V.1.X2.a1] A forward graph with the tables of `realG` is a relabelling of it**, with any sides of the gluon
vertices. `V` and `M` are the maps of vertices and half-edges. -/
theorem exists_relabel_of_tables {G : FGraph nf} {f : Fin nf} {o : QuarkLineOrder} {T p q y z : Fin G.nV}
    (H : HasQuarkOrder G f o T p q y z) {P : Fin 12 → Fin 12} (hP : ∀ h, P (P h) = h) {V : Fin 5 → Fin G.nV}
    {M : Fin 12 → Fin G.nH} (hVi : Function.Injective V) (hVs : Function.Surjective V)
    (hvtx : ∀ h, G.vtx (M h) = V (tabVtx h)) (hfld : ∀ h, G.field (M h) = specField f (tabSpec h))
    (hpr : ∀ h, G.pair (M h) = M (P h)) (hknd : ∀ v, G.kind (V v) = tabKind f v)
    (hgl : ∀ h, G.field h = .gluon → G.vtx h = V 3 ∨ G.vtx h = V 4) (b c : Bool) :
    ∃ (s : Fin G.nV → Bool) (σV : Equiv.Perm (Fin (realG f P hP b c).g.nV))
      (σH : Equiv.Perm (Fin (realG f P hP b c).g.nH)),
      (realG f P hP b c).relabel σV σH = (⟨G, s⟩ : CutGraph nf) ∧ ∀ v, s (V v) = tabSide b c v := by
  classical
  have L := H.verts
  obtain ⟨t1, t2, t3⟩ := tab_props
  have hMi : Function.Injective M := fun a b h =>
    t1 a b (hVi (by rw [← hvtx, ← hvtx, h])) (specField_injective f (by rw [← hfld, ← hfld, h]))
  have hMs : Function.Surjective M := by
    intro h
    obtain ⟨v, hv⟩ := hVs (G.vtx h)
    obtain ⟨a, r1, r2⟩ := t2 v
    obtain ⟨b, r3, r4⟩ := t3 v
    have ha : G.vtx (M a) = G.vtx h := by rw [hvtx, r1, hv]
    have hb : G.vtx (M b) = G.vtx h := by rw [hvtx, r3, hv]
    have fa : G.field (M a) = .quark f := by rw [hfld, r2]; rfl
    have fb : G.field (M b) = .antiquark f := by rw [hfld, r4]; rfl
    rcases L.species h with ⟨k, hk⟩ | ⟨k, hk⟩ | hk
    · obtain rfl := L.flav h (M a) k f ha.symm (.inl hk) (.inl fa)
      exact ⟨a, L.uniq _ _ ha (fa.trans hk.symm)⟩
    · obtain rfl := L.flav h (M a) k f ha.symm (.inr hk) (.inl fa)
      exact ⟨b, L.uniq _ _ hb (fb.trans hk.symm)⟩
    · have v8 : tabVtx 8 = 3 ∧ tabSpec 8 = 2 ∧ tabVtx 11 = 4 ∧ tabSpec 11 = 2 := by decide
      have f2 : specField f 2 = .gluon := rfl
      rcases hgl h hk with e | e
      · exact ⟨8, L.uniq _ _ (by rw [hvtx, v8.1, e]) (by rw [hfld, v8.2.1, f2, hk])⟩
      · exact ⟨11, L.uniq _ _ (by rw [hvtx, v8.2.2.1, e]) (by rw [hfld, v8.2.2.2, f2, hk])⟩
  let E := Equiv.ofBijective V ⟨hVi, hVs⟩
  let s : Fin G.nV → Bool := fun w => tabSide b c (E.symm w)
  have hs : ∀ v, s (V v) = tabSide b c v := fun v => congrArg (tabSide b c) (E.symm_apply_apply v)
  obtain ⟨q1, q3, q4, q5⟩ := realG_tables f hP b c
  have hcl : InClass (⟨G, s⟩ : CutGraph nf) (realG f P hP b c) :=
    inClass_of_bijective (Γ₀ := realG f P hP b c) (Γ := ⟨G, s⟩) V M ⟨hVi, hVs⟩ ⟨hMi, hMs⟩
      (fun h => (hvtx h).trans (congrArg V (q1 h).symm)) (fun v => (hknd v).trans (q4 v).symm)
      hpr (fun h => (hfld h).trans (q3 h).symm) (fun v => (hs v).trans (q5 v).symm)
  obtain ⟨σV, σH, h⟩ := hcl.exists_relabel
  exact ⟨s, σV, σH, h, hs⟩

/-- **[P5.V.1.X2.a2]** Five different vertices give an injective map. -/
theorem injective_five {α : Type*} {a0 a1 a2 a3 a4 : α} (h : [a0, a1, a2, a3, a4].Nodup) :
    Function.Injective (![a0, a1, a2, a3, a4] : Fin 5 → α) := by
  have hl : List.ofFn (![a0, a1, a2, a3, a4] : Fin 5 → α) = [a0, a1, a2, a3, a4] := rfl
  exact List.nodup_ofFn.1 (hl ▸ h)

set_option maxHeartbeats 800000 in
/-- **[P5.V.1.X2.a] Graphs with the order `vertexFirst`** are relabellings of `T x c y c' T`. -/
theorem exists_first_relabel {G : FGraph nf} {f : Fin nf} {T p q y z : Fin G.nV}
    (H : HasQuarkOrder G f .vertexFirst T p q y z) (hP : ∀ h, firstPair (firstPair h) = h) (b c : Bool) :
    ∃ (s : Fin G.nV → Bool) (σV : Equiv.Perm (Fin (realG f firstPair hP b c).g.nV))
      (σH : Equiv.Perm (Fin (realG f firstPair hP b c).g.nH)),
      (realG f firstPair hP b c).relabel σV σH = (⟨G, s⟩ : CutGraph nf) ∧
        ∀ v, s ((![T, y, z, p, q] : Fin 5 → Fin G.nV) v) = tabSide b c v := by
  have L := H.verts
  have hc := H.chain
  simp only [QuarkLineOrder.word, List.cons_append, List.nil_append, List.isChain_cons_cons, List.isChain_singleton,
    and_true] at hc
  obtain ⟨⟨oT, a1, a2, a3⟩, ⟨op, c1, c2, c3⟩, ⟨oy, b1, b2, b3⟩, ⟨oq, d1, d2, d3⟩, ⟨oz, e1, e2, e3⟩⟩ := hc
  obtain ⟨g, g1, g2, g3⟩ := H.gluon
  have hdq : ∀ h, G.field h = .quark f → G.field (G.pair h) = .antiquark f := fun h hh => by rw [L.wf.dual, hh]; rfl
  have hdg : G.field (G.pair g) = .gluon := by rw [L.wf.dual, g2]; rfl
  have hinv : ∀ h, G.pair (G.pair h) = h := fun h => G.pair_invol h
  refine exists_relabel_of_tables H hP (M := ![oT, G.pair oz, oy, G.pair op, oz, G.pair oq, op, G.pair oT, g, oq,
    G.pair oy, G.pair g]) (injective_five ?_) ?_ ?_ ?_ ?_ ?_ ?_ b c
  · have hn := L.nodup
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true,
      and_true] at hn ⊢
    obtain ⟨⟨n1, n2, n3, n4⟩, ⟨n5, n6, n7⟩, ⟨n8, n9⟩, n10⟩ := hn
    exact ⟨⟨n3, n4, n1, n2⟩, ⟨n10, Ne.symm n6, Ne.symm n8⟩, ⟨Ne.symm n7, Ne.symm n9⟩, n5⟩
  · intro w
    rcases L.cover w with rfl | rfl | rfl | rfl | rfl
    exacts [⟨0, rfl⟩, ⟨3, rfl⟩, ⟨4, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]
  · intro h; fin_cases h
    exacts [a1, e3, b1, c3, e1, d3, c1, a3, g1, d1, b3, g3]
  · intro h; fin_cases h
    exacts [a2, hdq _ e2, b2, hdq _ c2, e2, hdq _ d2, c2, hdq _ a2, g2, d2, hdq _ b2, hdg]
  · intro h; fin_cases h
    exacts [rfl, hinv _, rfl, hinv _, rfl, hinv _, rfl, hinv _, rfl, rfl, hinv _, hinv _]
  · intro v; fin_cases v
    exacts [L.kT, H.kx, H.ky, H.kp, H.kq]
  · exact fun h hk => L.gluon h hk

set_option maxHeartbeats 800000 in
/-- **[P5.V.1.X2.b] Graphs with the order `vertexSecond`** are relabellings of `T c y c' x T`. -/
theorem exists_second_relabel {G : FGraph nf} {f : Fin nf} {T p q y z : Fin G.nV}
    (H : HasQuarkOrder G f .vertexSecond T p q y z) (hP : ∀ h, secondPair (secondPair h) = h) (b c : Bool) :
    ∃ (s : Fin G.nV → Bool) (σV : Equiv.Perm (Fin (realG f secondPair hP b c).g.nV))
      (σH : Equiv.Perm (Fin (realG f secondPair hP b c).g.nH)),
      (realG f secondPair hP b c).relabel σV σH = (⟨G, s⟩ : CutGraph nf) ∧
        ∀ v, s ((![T, y, z, q, p] : Fin 5 → Fin G.nV) v) = tabSide b c v := by
  have L := H.verts
  have hc := H.chain
  simp only [QuarkLineOrder.word, List.cons_append, List.nil_append, List.isChain_cons_cons, List.isChain_singleton,
    and_true] at hc
  obtain ⟨⟨oT, a1, a2, a3⟩, ⟨oy, b1, b2, b3⟩, ⟨op, c1, c2, c3⟩, ⟨oz, e1, e2, e3⟩, ⟨oq, d1, d2, d3⟩⟩ := hc
  obtain ⟨g, g1, g2, g3⟩ := H.gluon
  have hdq : ∀ h, G.field h = .quark f → G.field (G.pair h) = .antiquark f := fun h hh => by rw [L.wf.dual, hh]; rfl
  have hdg : G.field (G.pair g) = .gluon := by rw [L.wf.dual, g2]; rfl
  have hinv : ∀ h, G.pair (G.pair h) = h := fun h => G.pair_invol h
  refine exists_relabel_of_tables H hP (M := ![oT, G.pair oq, oy, G.pair oT, oz, G.pair op, oq, G.pair oz, G.pair g, op,
    G.pair oy, g]) (injective_five ?_) ?_ ?_ ?_ ?_ ?_ ?_ b c
  · have hn := L.nodup
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true,
      and_true] at hn ⊢
    obtain ⟨⟨n1, n2, n3, n4⟩, ⟨n5, n6, n7⟩, ⟨n8, n9⟩, n10⟩ := hn
    exact ⟨⟨n3, n4, n2, n1⟩, ⟨n10, Ne.symm n8, Ne.symm n6⟩, ⟨Ne.symm n9, Ne.symm n7⟩, Ne.symm n5⟩
  · intro w
    rcases L.cover w with rfl | rfl | rfl | rfl | rfl
    exacts [⟨0, rfl⟩, ⟨4, rfl⟩, ⟨3, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]
  · intro h; fin_cases h
    exacts [a1, d3, b1, a3, e1, c3, d1, e3, g3, c1, b3, g1]
  · intro h; fin_cases h
    exacts [a2, hdq _ d2, b2, hdq _ a2, e2, hdq _ c2, d2, hdq _ e2, hdg, c2, hdq _ b2, g2]
  · intro h; fin_cases h
    exacts [rfl, hinv _, rfl, hinv _, rfl, hinv _, rfl, hinv _, hinv _, rfl, hinv _, rfl]
  · intro v; fin_cases v
    exacts [L.kT, H.kx, H.ky, H.kq, H.kp]
  · exact fun h hk => (L.gluon h hk).symm

/-! ### The sum over the cuts -/

/-- **[P5.V.1.X2.c1] Two cuts.** On a relabelled `realG` a function of the cut that vanishes unless target and first photon
are left, the second photon right and gluon vertex `3` on the side `m`, sums to its values on the two cuts with vertex `4`
left or right. -/
theorem sum_two_cuts (f : Fin nf) {P : Fin 12 → Fin 12} (hP : ∀ h, P (P h) = h) (m : Bool) (σV : Equiv.Perm (Fin 5))
    (σH : Equiv.Perm (Fin 12)) (hD : ∀ c, (realG f P hP m c).relabel σV σH ∈ disGraphs nf 2) (F : CutGraph nf → ℂ)
    (hF : ∀ s ∈ cutsOf nf 2 ((realG f P hP m (!m)).relabel σV σH).g,
      ¬ (s (σV 0) = true ∧ s (σV 1) = true ∧ s (σV 2) = false ∧ s (σV 3) = m) →
        F ⟨((realG f P hP m (!m)).relabel σV σH).g, s⟩ = 0) :
    ∑ s ∈ cutsOf nf 2 ((realG f P hP m (!m)).relabel σV σH).g, F ⟨((realG f P hP m (!m)).relabel σV σH).g, s⟩ =
      F ((realG f P hP m (!m)).relabel σV σH) + F ((realG f P hP m m).relabel σV σH) := by
  classical
  set G := ((realG f P hP m (!m)).relabel σV σH).g with hG
  let c : Bool → Fin G.nV → Bool := fun b v => (![true, true, false, m, b] : Fin 5 → Bool) (σV.symm v)
  have hc : ∀ b, (⟨G, c b⟩ : CutGraph nf) = (realG f P hP m b).relabel σV σH := fun _ => rfl
  have hmem : ∀ b, c b ∈ cutsOf nf 2 G := fun b => by
    simp only [cutsOf, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hD b
  have hinj : c (!m) ≠ c m := fun h => by
    have h4 := congrFun h (σV 4)
    simp only [c, Equiv.symm_apply_apply] at h4
    revert h4; cases m <;> simp
  have hsub : ({c (!m), c m} : Finset (Fin G.nV → Bool)) ⊆ cutsOf nf 2 G := by
    intro s hs
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl <;> exact hmem _
  refine (Finset.sum_subset hsub fun s hs hns => hF s hs fun h => hns ?_).symm.trans ?_
  · obtain ⟨h0, h1, h2, h3⟩ := h
    have hs' : s = c (s (σV 4)) := by
      funext v
      obtain ⟨v, rfl⟩ := σV.surjective v
      simp only [c, Equiv.symm_apply_apply]
      fin_cases v
      exacts [h0, h1, h2, h3, rfl]
    rw [hs', Finset.mem_insert, Finset.mem_singleton]
    cases m <;> cases s (σV 4) <;> simp
  · rw [Finset.sum_insert (by rw [Finset.mem_singleton]; exact hinj), Finset.sum_singleton]
    rfl

/-- **[P5.V.1.X2.c2]** The labellings of the four cuts are DIS graphs of order two. -/
theorem vertex_mem_disGraphs (f : Fin nf) (c : Bool) (σV : Equiv.Perm (Fin 5)) (σH : Equiv.Perm (Fin 12)) :
    (realG f firstPair (by decide) true c).relabel σV σH ∈ disGraphs nf 2 ∧
      (realG f secondPair (by decide) false c).relabel σV σH ∈ disGraphs nf 2 := by
  obtain ⟨-, e2, e3, -⟩ := graph_eq f f
  obtain ⟨v1, v2, -, -⟩ := graph_virt f f
  cases c
  · exact ⟨InClass.mem_disGraphs (f := f) (inClass_relabel e2 (σV := σV) (σH := σH) rfl),
      InClass.mem_disGraphs (f := f) (inClass_relabel v2 (σV := σV) (σH := σH) rfl)⟩
  · exact ⟨InClass.mem_disGraphs (f := f) (inClass_relabel v1 (σV := σV) (σH := σH) rfl),
      InClass.mem_disGraphs (f := f) (inClass_relabel e3 (σV := σV) (σH := σH) rfl)⟩

/-- **[P5.V.1.X2.c3]** On a real cut the target, the photon vertices and gluon vertex `3` are fixed by kind and side. -/
theorem tab_index (f : Fin nf) (m : Bool) (v : Fin 5) : (tabKind f v = .target → v = 0) ∧
    (tabKind f v = .current f → tabSide m (!m) v = true → v = 1) ∧
    (tabKind f v = .current f → tabSide m (!m) v = false → v = 2) ∧
    (tabKind f v = .qqg f → tabSide m (!m) v = m → v = 3) := by
  cases m <;> fin_cases v <;> simp [tabKind, tabSide]

/-- **[P5.V.1.X2.c4]** [P5.V.1.X2.c1] for a graph `Γ` that is a relabelled real cut, with its own names of the vertices. -/
theorem sum_two_cuts_of_eq (f : Fin nf) {P : Fin 12 → Fin 12} (hP : ∀ h, P (P h) = h) (m : Bool)
    (σV : Equiv.Perm (Fin 5)) (σH : Equiv.Perm (Fin 12)) (hD : ∀ c, (realG f P hP m c).relabel σV σH ∈ disGraphs nf 2)
    {Γ : CutGraph nf} (h : (realG f P hP m (!m)).relabel σV σH = Γ) {T y z g : Fin Γ.g.nV} (kT : Γ.g.kind T = .target)
    (ky : Γ.g.kind y = .current f) (kz : Γ.g.kind z = .current f) (kg : Γ.g.kind g = .qqg f) (sy : Γ.side y = true)
    (sz : Γ.side z = false) (sg : Γ.side g = m) (F : CutGraph nf → ℂ)
    (hF : ∀ s ∈ cutsOf nf 2 Γ.g, ¬ (s T = true ∧ s y = true ∧ s z = false ∧ s g = m) → F ⟨Γ.g, s⟩ = 0) :
    ∑ s ∈ cutsOf nf 2 Γ.g, F ⟨Γ.g, s⟩ =
      F ((realG f P hP m (!m)).relabel σV σH) + F ((realG f P hP m m).relabel σV σH) := by
  subst h
  obtain ⟨-, -, q4, q5⟩ := realG_tables f hP m (!m)
  have e : ∀ {v : Fin 5} {w : Fin 5}, σV.symm v = w → v = σV w := fun h => (Equiv.symm_apply_eq σV).1 h
  have h0 : T = σV 0 := e ((tab_index f m _).1 ((q4 _).symm.trans kT))
  have h1 : y = σV 1 := e ((tab_index f m _).2.1 ((q4 _).symm.trans ky) ((q5 _).symm.trans sy))
  have h2 : z = σV 2 := e ((tab_index f m _).2.2.1 ((q4 _).symm.trans kz) ((q5 _).symm.trans sz))
  have h3 : g = σV 3 := e ((tab_index f m _).2.2.2 ((q4 _).symm.trans kg) ((q5 _).symm.trans sg))
  refine sum_two_cuts f hP m σV σH hD F fun s hs hn => hF s hs ?_
  rw [h0, h1, h2, h3]
  exact hn

/-- **[P5.V.1.X2.c5]** The target is left of every cut. -/
theorem target_left {G : FGraph nf} {T : Fin G.nV} (kT : G.kind T = .target) {s : Fin G.nV → Bool}
    (hs : s ∈ cutsOf nf 2 G) : s T = true := by
  have h : (⟨G, s⟩ : CutGraph nf) ∈ disGraphs nf 2 := by
    simpa only [cutsOf, Finset.mem_filter, Finset.mem_univ, true_and] using hs
  exact ((Set.Finite.mem_toFinset _).1 h).1.target_side T kT

variable {th : QCDTheory}

/-- **[P5.V.1.X2.c] The cut sum of a graph with the order `vertexFirst`** for the witness: the real cut `T x c | y c' T` and
the virtual cut `T x c y | c' T`, with one common labelling. -/
theorem first_cut_sum (ct : CounterTerms th.nf) (f : Fin th.nf) {G : FGraph th.nf} {T p q y z : Fin G.nV}
    (H : HasQuarkOrder G f .vertexFirst T p q y z) :
    ∃ (σV : Equiv.Perm (Fin 5)) (σH : Equiv.Perm (Fin 12)), ∀ (i : StructFn) (x Q μ : ℝ) (ε : ℂ),
      ∑ s ∈ cutsOf th.nf 2 G, remainderValueDExt radialDimReg th ct (edgeQuarkTarget th.nf f) ⟨G, s⟩ i x Q μ ε =
        remainderValueDExt radialDimReg th ct (edgeQuarkTarget th.nf f) ((outerLeftG f).relabel σV σH) i x Q μ ε +
          remainderValueDExt radialDimReg th ct (edgeQuarkTarget th.nf f) ((vertexG f).relabel σV σH) i x Q μ ε := by
  obtain ⟨s, σV, σH, h, hs⟩ := exists_first_relabel H (by decide) true false
  refine ⟨σV, σH, fun i x Q μ ε => ?_⟩
  refine sum_two_cuts_of_eq f (P := firstPair) (by decide) true σV σH (fun c => (vertex_mem_disGraphs f c σV σH).1)
    (Γ := ⟨G, s⟩) h (T := T) (y := y) (z := z) (g := p) H.verts.kT H.kx H.ky H.kp (hs 1) (hs 2) (hs 3)
    (fun Γ => remainderValueDExt radialDimReg th ct (edgeQuarkTarget th.nf f) Γ i x Q μ ε) fun s' hs' hn => ?_
  refine _root_.DISFact.NonVacuityZero.remainder_eq_zero_of_not_cutSides ct f H hs' (fun hc => hn ?_) i x Q μ ε
  exact ⟨target_left H.verts.kT hs', hc.2.1, hc.2.2, hc.1⟩

/-- **[P5.V.1.X2.d] The cut sum of a graph with the order `vertexSecond`:** the real cut `T c y | c' x T` and the virtual cut
`T c | y c' x T`. -/
theorem second_cut_sum (ct : CounterTerms th.nf) (f : Fin th.nf) {G : FGraph th.nf} {T p q y z : Fin G.nV}
    (H : HasQuarkOrder G f .vertexSecond T p q y z) :
    ∃ (σV : Equiv.Perm (Fin 5)) (σH : Equiv.Perm (Fin 12)), ∀ (i : StructFn) (x Q μ : ℝ) (ε : ℂ),
      ∑ s ∈ cutsOf th.nf 2 G, remainderValueDExt radialDimReg th ct (edgeQuarkTarget th.nf f) ⟨G, s⟩ i x Q μ ε =
        remainderValueDExt radialDimReg th ct (edgeQuarkTarget th.nf f) ((outerRightG f).relabel σV σH) i x Q μ ε +
          remainderValueDExt radialDimReg th ct (edgeQuarkTarget th.nf f) ((vertexRG f).relabel σV σH) i x Q μ ε := by
  obtain ⟨s, σV, σH, h, hs⟩ := exists_second_relabel H (by decide) false true
  refine ⟨σV, σH, fun i x Q μ ε => ?_⟩
  refine sum_two_cuts_of_eq f (P := secondPair) (by decide) false σV σH (fun c => (vertex_mem_disGraphs f c σV σH).2)
    (Γ := ⟨G, s⟩) h (T := T) (y := y) (z := z) (g := q) H.verts.kT H.kx H.ky H.kq (hs 1) (hs 2) (hs 3)
    (fun Γ => remainderValueDExt radialDimReg th ct (edgeQuarkTarget th.nf f) Γ i x Q μ ε) fun s' hs' hn => ?_
  refine _root_.DISFact.NonVacuityZero.remainder_eq_zero_of_not_cutSides ct f H hs' (fun hc => hn ?_) i x Q μ ε
  exact ⟨target_left H.verts.kT hs', hc.2.1, hc.2.2, hc.1⟩

end DISFact.NonVac
