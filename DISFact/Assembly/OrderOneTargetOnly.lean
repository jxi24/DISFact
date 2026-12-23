import DISFact.Assembly.OrderOneClassify
import DISFact.Assembly.CtClassifyLegs

/-! # Order-one DIS graphs outside the cut-adjacent classes

An order-one DIS graph with a region that is no relabelling of a cut-adjacent representative
[P4.h8.d1] is a target-only insertion: its `qqg` vertex sends its gluon and one quark leg to the
target [P4.h8.s1.z1]. Here: the vertex kinds of an order-one DIS graph, and the exclusion of
`ggg` and ghost vertices by `photon_reach`. -/

namespace DISFact

open _root_.DISFact.GE CtGraphs

variable {nf : ℕ}

/-- **[P4.h8.s1.z1] Target-only insertion.** A `qqg` vertex whose gluon leg and one
quark-like leg both end at the target. -/
def IsTargetOnlyInsertion (Γ : CutGraph nf) : Prop :=
  ∃ hg hq : Fin Γ.g.nH, Γ.g.vtx hq = Γ.g.vtx hg ∧ (∃ f, Γ.g.kind (Γ.g.vtx hg) = .qqg f) ∧
    Γ.g.field hg = .gluon ∧ CutGraph.isQuarkLike (Γ.g.field hq) ∧
    Γ.g.kind (Γ.g.vtx (Γ.g.pair hg)) = .target ∧ Γ.g.kind (Γ.g.vtx (Γ.g.pair hq)) = .target

/-- **[P4.h8.s1.z3]** A vertex of an order-one DIS graph is the target, a current, or a
`qqg`, `ggg` or ghost vertex. -/
theorem orderOne_vertex_kind {Γ : CutGraph nf} (hD : Γ.IsDIS) (h1 : Γ.g.gPower = 1)
    (v : Fin Γ.g.nV) :
    Γ.g.kind v = .target ∨ (∃ f, Γ.g.kind v = .current f) ∨ (∃ f, Γ.g.kind v = .qqg f) ∨
      Γ.g.kind v = .ggg ∨ Γ.g.kind v = .ghost := by
  have hp := Γ.g.gPower_kind_le v
  rw [h1] at hp
  have hct := hD.wf.ct_pos v
  have hpdf := hD.no_pdfOp v
  have he := hD.no_eikonal v
  cases hk : Γ.g.kind v <;> simp_all [VertexKind.gPower, VertexKind.ctOrder] <;> omega

/-- **[P4.h8.s1.z4]** Two distinct vertices of positive `g_s` power give total power at
least two. -/
theorem two_le_gPower_of_ne {Γ : CutGraph nf} {v w : Fin Γ.g.nV} (hvw : v ≠ w)
    (hv : 1 ≤ (Γ.g.kind v).gPower) (hw : 1 ≤ (Γ.g.kind w).gPower) : 2 ≤ Γ.g.gPower := by
  calc 2 ≤ (Γ.g.kind v).gPower + (Γ.g.kind w).gPower := by omega
    _ = ∑ u ∈ ({v, w} : Finset _), (Γ.g.kind u).gPower := (Finset.sum_pair (f := fun u => (Γ.g.kind u).gPower) hvw).symm
    _ ≤ ∑ u, (Γ.g.kind u).gPower := Finset.sum_le_sum_of_subset (Finset.subset_univ _)

/-- **[P4.h8.s1.z5]** Away from operator vertices, the species of a half-edge lies in the
signature of its vertex. -/
theorem field_mem_signature {Γ : CutGraph nf} (hwf : Γ.g.WellFormed) {v : Fin Γ.g.nV}
    (hno : ∀ a, Γ.g.kind v ≠ .pdfOp a) {S : Multiset (FieldKind nf)}
    (hS : (Γ.g.kind v).signature = some S) {h : Fin Γ.g.nH} (hh : Γ.g.vtx h = v) :
    Γ.g.field h ∈ S := by
  rcases hwf.signature v S hS with hmap | ⟨a, ha, _⟩
  · rw [← hmap]
    exact Multiset.mem_map_of_mem _ (by simp [FGraph.halfEdgesAt, hh])
  · exact absurd ha (hno a)

/-- **[P4.h8.s1.z6]** An order-one DIS graph has no `ggg` and no ghost vertex: such a vertex
only reaches itself away from the target, so it fails `photon_reach`. -/
theorem orderOne_not_ggg_ghost {Γ : CutGraph nf} (hD : Γ.IsDIS) (h1 : Γ.g.gPower = 1)
    (x : Fin Γ.g.nV) : Γ.g.kind x ≠ .ggg ∧ Γ.g.kind x ≠ .ghost := by
  suffices H : Γ.g.kind x = .ggg ∨ Γ.g.kind x = .ghost → False from
    ⟨fun h => H (.inl h), fun h => H (.inr h)⟩
  intro hx
  have hxp : 1 ≤ (Γ.g.kind x).gPower := by rcases hx with hx | hx <;> simp [hx, VertexKind.gPower]
  have hxt : Γ.g.kind x ≠ .target := by rcases hx with hx | hx <;> simp [hx]
  have hstep : ∀ b, (Γ.g.kind x ≠ .target ∧ Γ.g.kind b ≠ .target ∧
      ∃ h, Γ.g.vtx h = x ∧ Γ.g.vtx (Γ.g.pair h) = b) → b = x := by
    rintro b ⟨-, hb, h, hh, hpb⟩
    by_contra hne
    have hfx : Γ.g.field h = .gluon ∨ Γ.g.field h = .ghost ∨ Γ.g.field h = .antighost := by
      rcases hx with hx | hx
      · have := field_mem_signature hD.wf (hD.no_pdfOp x) (by rw [hx]; rfl) hh
        simp at this
        tauto
      · have := field_mem_signature hD.wf (hD.no_pdfOp x) (by rw [hx]; rfl) hh
        simp at this
        tauto
    rcases orderOne_vertex_kind hD h1 b with hbt | ⟨f, hbf⟩ | ⟨f, hbf⟩ | hbf | hbf
    · exact hb hbt
    · have := field_mem_signature hD.wf (hD.no_pdfOp b) (by rw [hbf]; rfl) hpb
      rw [hD.wf.dual] at this
      rcases hfx with h' | h' | h' <;> rw [h'] at this <;> simp [FieldKind.dual] at this
    all_goals
      have := two_le_gPower_of_ne hne (by simp [hbf, VertexKind.gPower]) hxp
      omega
  obtain ⟨w, f, hw, hpath⟩ := hD.photon_reach x hxt
  have hwx : w = x := by
    clear hw
    induction hpath with
    | refl => rfl
    | @tail b c _ hbc ih => subst ih; exact hstep c hbc
  subst hwx
  rcases hx with hx | hx <;> simp [hx, VertexKind.photonFlavor] at hw

/-- **[P4.h8.s1.z8]** The two legs of a current vertex of a well-formed graph. -/
theorem orderOne_current_legs {Γ : CutGraph nf} (hwf : Γ.g.WellFormed) {v : Fin Γ.g.nV}
    {f : Fin nf} (hv : Γ.g.kind v = .current f) :
    ∃ y₁ y₂, Γ.g.vtx y₁ = v ∧ Γ.g.vtx y₂ = v ∧ Γ.g.field y₁ = .quark f ∧
      Γ.g.field y₂ = .antiquark f ∧ ∀ z, Γ.g.vtx z = v → z = y₁ ∨ z = y₂ := by
  classical
  have hsig : (Γ.g.kind v).signature = some {.quark f, .antiquark f} := by rw [hv]; rfl
  rcases hwf.signature _ _ hsig with hmap | ⟨a, ha, _⟩
  · obtain ⟨q, hq, hfq, hrest⟩ := (Multiset.map_eq_cons _ _ _ _).mpr
      (show _ = FieldKind.quark f ::ₘ {FieldKind.antiquark f} from hmap)
    obtain ⟨r, hr, hfr⟩ := Multiset.map_eq_singleton.mp hrest
    have hlegs : (Γ.g.halfEdgesAt v).val = q ::ₘ {r} := by rw [← hr, Multiset.cons_erase hq]
    have hat (z : Fin Γ.g.nH) : Γ.g.vtx z = v ↔ z = q ∨ z = r := by
      have : z ∈ (Γ.g.halfEdgesAt v).val ↔ z ∈ q ::ₘ {r} := by rw [hlegs]
      simpa [FGraph.halfEdgesAt] using this
    exact ⟨q, r, (hat q).2 (.inl rfl), (hat r).2 (.inr rfl), hfq, hfr, fun z hz => (hat z).1 hz⟩
  · rw [hv] at ha; cases ha

/-- **[P4.h8.s1.z9]** The partner leg of a half-edge at a current vertex. -/
theorem orderOne_current_partner {Γ : CutGraph nf} (hwf : Γ.g.WellFormed) {v : Fin Γ.g.nV}
    {f : Fin nf} (hv : Γ.g.kind v = .current f) (y : Fin Γ.g.nH) (hy : Γ.g.vtx y = v) :
    ∃ y', Γ.g.vtx y' = v ∧ y' ≠ y ∧ Γ.g.field y' = (Γ.g.field y).dual ∧
      (∀ z, Γ.g.vtx z = v → z = y ∨ z = y') ∧
      (Γ.g.field y = .quark f ∨ Γ.g.field y = .antiquark f) := by
  obtain ⟨r₁, r₂, h1, h2, hf1, hf2, hat⟩ := orderOne_current_legs hwf hv
  rcases hat y hy with h | h <;> rw [h]
  · refine ⟨r₂, h2, fun e => ?_, by rw [hf1, hf2]; rfl, fun z hz => hat z hz, .inl hf1⟩
    rw [e, hf1] at hf2; cases hf2
  · refine ⟨r₁, h1, fun e => ?_, by rw [hf1, hf2]; rfl, fun z hz => (hat z hz).symm, .inr hf2⟩
    rw [e, hf2] at hf1; cases hf1

/-- **[P4.h8.s1.z10]** The three legs of a `qqg` vertex of a well-formed graph. -/
theorem orderOne_qqg_legs {Γ : CutGraph nf} (hwf : Γ.g.WellFormed) {v : Fin Γ.g.nV}
    {f : Fin nf} (hv : Γ.g.kind v = .qqg f) :
    ∃ a b c, Γ.g.vtx a = v ∧ Γ.g.vtx b = v ∧ Γ.g.vtx c = v ∧ Γ.g.field a = .quark f ∧
      Γ.g.field b = .antiquark f ∧ Γ.g.field c = .gluon ∧
      ∀ z, Γ.g.vtx z = v → z = a ∨ z = b ∨ z = c := by
  classical
  have hsig : (Γ.g.kind v).signature = some {.quark f, .antiquark f, .gluon} := by rw [hv]; rfl
  rcases hwf.signature _ _ hsig with hmap | ⟨a, ha, _⟩
  · obtain ⟨a, ha, hfa, h1⟩ := (Multiset.map_eq_cons _ _ _ _).mpr
      (show _ = FieldKind.quark f ::ₘ FieldKind.antiquark f ::ₘ {FieldKind.gluon} from hmap)
    obtain ⟨b, hb, hfb, h2⟩ := (Multiset.map_eq_cons _ _ _ _).mpr h1
    obtain ⟨c, hc, hfc⟩ := Multiset.map_eq_singleton.mp h2
    have hlegs : (Γ.g.halfEdgesAt v).val = a ::ₘ b ::ₘ {c} := by
      rw [← hc, Multiset.cons_erase hb, Multiset.cons_erase ha]
    have hat (z : Fin Γ.g.nH) : Γ.g.vtx z = v ↔ z = a ∨ z = b ∨ z = c := by
      have : z ∈ (Γ.g.halfEdgesAt v).val ↔ z ∈ a ::ₘ b ::ₘ {c} := by rw [hlegs]
      simpa [FGraph.halfEdgesAt] using this
    exact ⟨a, b, c, (hat a).2 (.inl rfl), (hat b).2 (.inr (.inl rfl)),
      (hat c).2 (.inr (.inr rfl)), hfa, hfb, hfc, fun z hz => (hat z).1 hz⟩
  · rw [hv] at ha; cases ha

/-- **[P4.h8.s1.z11]** A non-target vertex without photon flavour whose propagators all end at
itself or at the target fails `photon_reach`. -/
theorem orderOne_false_of_closed {Γ : CutGraph nf} (hD : Γ.IsDIS) {x : Fin Γ.g.nV}
    (hxt : Γ.g.kind x ≠ .target) (hxf : (Γ.g.kind x).photonFlavor = none)
    (hcl : ∀ h, Γ.g.vtx h = x →
      Γ.g.kind (Γ.g.vtx (Γ.g.pair h)) = .target ∨ Γ.g.vtx (Γ.g.pair h) = x) : False := by
  obtain ⟨w, f, hw, hpath⟩ := hD.photon_reach x hxt
  have hwx : w = x := by
    clear hw
    induction hpath with
    | refl => rfl
    | @tail b c _ hbc ih =>
      subst ih
      obtain ⟨-, hc, h, hh, hpc⟩ := hbc
      rcases hcl h hh with h' | h'
      · rw [hpc] at h'; exact absurd h' hc
      · rw [hpc] at h'; exact h'
  subst hwx
  rw [hxf] at hw; cases hw

/-- **[P4.h8.s1.z12]** A target vertex with a single leg fails `target_cut`. -/
theorem orderOne_false_of_target_one_leg {Γ : CutGraph nf} (hD : Γ.IsDIS) {u : Fin Γ.g.nV}
    (hu : Γ.g.kind u = .target) (e : Fin Γ.g.nH) (he : ∀ h, Γ.g.vtx h = u → h = e) : False := by
  obtain ⟨h₁, hh₁, hs₁⟩ := hD.target_cut u hu true
  obtain ⟨h₂, hh₂, hs₂⟩ := hD.target_cut u hu false
  rw [he h₁ hh₁] at hs₁
  rw [he h₂ hh₂, hs₁] at hs₂
  cases hs₂

/-- **[P4.h8.s1.z13]** In the cut-adjacent representative, a half-edge is fixed by its vertex
and its species. -/
theorem orderOneAdjacentGraph_vtx_field_inj (f : Fin nf) (left anti : Bool) (i j : Fin 10)
    (hv : (orderOneAdjacentGraph f left anti).g.vtx i =
      (orderOneAdjacentGraph f left anti).g.vtx j)
    (hf : (orderOneAdjacentGraph f left anti).g.field i =
      (orderOneAdjacentGraph f left anti).g.field j) : i = j := by
  revert hv hf
  cases anti <;> fin_cases i <;> fin_cases j <;> simp [orderOneAdjacentGraph, FieldKind.dual]

/-- **[P4.h8.s1.z14]** An order-one graph with target `u`, currents `p` (left) and `q` (right),
and a `qqg` vertex `x` whose legs `s`, `t` end at `p`, `q`, whose gluon `c` and whose
currents' other legs `p'`, `q'` end at the target, is a cut-adjacent labelling. -/
theorem mem_orderOneAdjacentLabellings_of_legs {Γ : CutGraph nf} (f : Fin nf) (anti : Bool)
    {u p q x : Fin Γ.g.nV} {s t c p' q' : Fin Γ.g.nH}
    (ku : Γ.g.kind u = .target) (kp : Γ.g.kind p = .current f) (kq : Γ.g.kind q = .current f)
    (kx : Γ.g.kind x = .qqg f) (hsu : Γ.side u = true) (hsp : Γ.side p = true)
    (hsq : Γ.side q = false)
    (hup : u ≠ p) (huq : u ≠ q) (hux : u ≠ x) (hpq : p ≠ q) (hpx : p ≠ x) (hqx : q ≠ x)
    (cover : ∀ w, w = u ∨ w = p ∨ w = q ∨ w = x)
    (hvs : Γ.g.vtx s = x) (hvt : Γ.g.vtx t = x) (hvc : Γ.g.vtx c = x)
    (hvp' : Γ.g.vtx p' = p) (hvq' : Γ.g.vtx q' = q)
    (hps : Γ.g.vtx (Γ.g.pair s) = p) (hpt : Γ.g.vtx (Γ.g.pair t) = q)
    (hpc : Γ.g.vtx (Γ.g.pair c) = u) (hpp' : Γ.g.vtx (Γ.g.pair p') = u)
    (hpq' : Γ.g.vtx (Γ.g.pair q') = u)
    (hatu : ∀ z, Γ.g.vtx z = u → z = Γ.g.pair p' ∨ z = Γ.g.pair q' ∨ z = Γ.g.pair c)
    (hatp : ∀ z, Γ.g.vtx z = p → z = Γ.g.pair s ∨ z = p')
    (hatq : ∀ z, Γ.g.vtx z = q → z = Γ.g.pair t ∨ z = q')
    (hatx : ∀ z, Γ.g.vtx z = x → z = s ∨ z = t ∨ z = c)
    (hdual : ∀ h, Γ.g.field (Γ.g.pair h) = (Γ.g.field h).dual)
    (hfs : Γ.g.field s = if anti then .quark f else .antiquark f)
    (hft : Γ.g.field t = (Γ.g.field s).dual) (hfc : Γ.g.field c = .gluon)
    (hfp' : Γ.g.field p' = Γ.g.field s) (hfq' : Γ.g.field q' = Γ.g.field t) :
    Γ ∈ CtGraphs.labellings (orderOneAdjacentGraph f (Γ.side x) anti) := by
  classical
  have pinv := Γ.g.pair_invol
  let V : Fin 4 → Fin Γ.g.nV := ![u, p, q, x]
  let H : Fin 10 → Fin Γ.g.nH :=
    ![Γ.g.pair p', Γ.g.pair q', Γ.g.pair c, p', Γ.g.pair s, Γ.g.pair t, q', s, t, c]
  have hV : Function.Bijective V := by
    refine ⟨fun i j hij => ?_, fun w => ?_⟩
    · fin_cases i <;> fin_cases j <;> simp [V] at hij ⊢ <;>
        first
        | exact hup hij | exact hup hij.symm | exact huq hij | exact huq hij.symm
        | exact hux hij | exact hux hij.symm | exact hpq hij | exact hpq hij.symm
        | exact hpx hij | exact hpx hij.symm | exact hqx hij | exact hqx hij.symm
    · rcases cover w with rfl | rfl | rfl | rfl
      exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩]
  have hvtx : ∀ h : Fin 10,
      Γ.g.vtx (H h) = V ((orderOneAdjacentGraph f (Γ.side x) anti).g.vtx h) := by
    intro h
    fin_cases h <;> simp [H, V, hps, hpt, hpc, hpp', hpq', hvs, hvt, hvc, hvp', hvq']
  have hfield : ∀ h : Fin 10,
      Γ.g.field (H h) = (orderOneAdjacentGraph f (Γ.side x) anti).g.field h := by
    intro h
    cases anti <;> fin_cases h <;>
      simp [H, hdual, hfs, hft, hfc, hfp', hfq', FieldKind.dual]
  have hH : Function.Bijective H := by
    refine ⟨fun i j hij => ?_, fun z => ?_⟩
    · have hv : V ((orderOneAdjacentGraph f (Γ.side x) anti).g.vtx i) =
          V ((orderOneAdjacentGraph f (Γ.side x) anti).g.vtx j) := by
        rw [← hvtx, ← hvtx, hij]
      have hf : (orderOneAdjacentGraph f (Γ.side x) anti).g.field i =
          (orderOneAdjacentGraph f (Γ.side x) anti).g.field j := by
        rw [← hfield, ← hfield, hij]
      exact orderOneAdjacentGraph_vtx_field_inj f _ anti i j (hV.1 hv) hf
    · rcases cover (Γ.g.vtx z) with h | h | h | h
      · rcases hatu z h with rfl | rfl | rfl
        exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]
      · rcases hatp z h with rfl | rfl
        exacts [⟨4, rfl⟩, ⟨3, rfl⟩]
      · rcases hatq z h with rfl | rfl
        exacts [⟨5, rfl⟩, ⟨6, rfl⟩]
      · rcases hatx z h with rfl | rfl | rfl
        exacts [⟨7, rfl⟩, ⟨8, rfl⟩, ⟨9, rfl⟩]
  exact CtGraphs.mem_labellings_of_bijective V H hV hH hvtx
    (fun v => by fin_cases v <;> simp [V, ku, kp, kq, kx])
    (fun h => by fin_cases h <;> simp [H, pinv _])
    hfield
    (fun v => by fin_cases v <;> simp [V, hsu, hsp, hsq])

/-- **[P4.h8.s1.z2] Classification of order-one DIS graphs with a region.** An
order-one DIS graph with a region that is no relabelling of a cut-adjacent representative
[P4.h8.d1] is a target-only insertion. By [P4.h8.s1.z3]/[P4.h8.s1.z6] the graph has the target,
two currents and one `qqg` vertex, whose gluon ends at the target. If a quark leg of the `qqg`
vertex ends at the target, it is a target-only insertion; if they end at different currents,
the graph is a cut-adjacent labelling [P4.h8.s1.z14]; a `qqg` vertex whose two quark legs end at
one current or at itself contradicts `photon_reach`, `target_cut` or `target_one_quark`. -/
theorem isTargetOnlyInsertion_of_not_adjacent {Γ : CutGraph nf} (hΓ : Γ ∈ disGraphs nf 1)
    (R : Region Γ)
    (hn : ∀ f left anti, Γ ∉ CtGraphs.labellings (orderOneAdjacentGraph f left anti)) :
    IsTargetOnlyInsertion Γ := by
  classical
  have hΓ' := hΓ
  simp only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hΓ'
  obtain ⟨hD, h1⟩ := hΓ'
  have pinv := Γ.g.pair_invol
  have pinj : Function.Injective Γ.g.pair := Function.Involutive.injective pinv
  have hne := hD.wf.no_external
  have hdual := hD.wf.dual
  have dual_dual (F : FieldKind nf) : F.dual.dual = F := by cases F <;> rfl
  obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hD.one_target
  have ht (w : Fin Γ.g.nV) : Γ.g.kind w = .target ↔ w = u := by
    have : w ∈ Γ.verticesOfKind .target ↔ w ∈ ({u} : Finset _) := by rw [hu]
    simpa [CutGraph.verticesOfKind] using this
  have hut := (ht u).2 rfl
  have hus := hD.target_side u hut
  obtain ⟨f, g, p, q, hpq, hp, hq, sdp, sdq, hcurr⟩ := hD.currents
  have hcurrent {v : Fin Γ.g.nV} {j : Fin nf}
      (hv : (Γ.g.kind v).photonFlavor = some j) : Γ.g.kind v = .current j := by
    rcases orderOne_vertex_kind hD h1 v with h | ⟨k, h⟩ | ⟨k, h⟩ | h | h <;>
      first
      | (simp [h, VertexKind.photonFlavor] at hv; done)
      | simpa [h, VertexKind.photonFlavor] using hv
  have kp := hcurrent hp
  have kq := hcurrent hq
  have hex : ∃ x, 1 ≤ (Γ.g.kind x).gPower := by
    by_contra hno
    push_neg at hno
    have h0 : Γ.g.gPower = 0 := Finset.sum_eq_zero fun v _ => by have := hno v; omega
    omega
  obtain ⟨x, hx1⟩ := hex
  obtain ⟨f', kx⟩ : ∃ f', Γ.g.kind x = .qqg f' := by
    rcases orderOne_vertex_kind hD h1 x with h | ⟨k, h⟩ | ⟨k, h⟩ | h | h
    · simp [h, VertexKind.gPower] at hx1
    · simp [h, VertexKind.gPower] at hx1
    · exact ⟨k, h⟩
    · exact absurd h (orderOne_not_ggg_ghost hD h1 x).1
    · exact absurd h (orderOne_not_ggg_ghost hD h1 x).2
  have hxu : x ≠ u := by rintro rfl; rw [hut] at kx; cases kx
  have hxp : x ≠ p := by rintro rfl; rw [kp] at kx; cases kx
  have hxq : x ≠ q := by rintro rfl; rw [kq] at kx; cases kx
  have hup : u ≠ p := by rintro rfl; rw [hut] at kp; cases kp
  have huq : u ≠ q := by rintro rfl; rw [hut] at kq; cases kq
  have cover (w : Fin Γ.g.nV) : w = u ∨ w = p ∨ w = q ∨ w = x := by
    rcases orderOne_vertex_kind hD h1 w with h | ⟨k, h⟩ | ⟨k, h⟩ | h | h
    · exact .inl ((ht w).1 h)
    · exact .inr ((hcurr w k (by rw [h]; rfl)).imp id .inl)
    · right; right; right
      by_contra hw
      have := two_le_gPower_of_ne hw (by simp [h, VertexKind.gPower]) hx1
      omega
    · exact absurd h (orderOne_not_ggg_ghost hD h1 w).1
    · exact absurd h (orderOne_not_ggg_ghost hD h1 w).2
  obtain ⟨a, b, c, hva, hvb, hvc, hfa, hfb, hfc, hatx⟩ := orderOne_qqg_legs hD.wf kx
  have hab : a ≠ b := fun h => by rw [h, hfb] at hfa; cases hfa
  -- the gluon ends at the target
  have hpcu : Γ.g.vtx (Γ.g.pair c) = u := by
    have hfpc : Γ.g.field (Γ.g.pair c) = .gluon := by rw [hdual, hfc]; rfl
    rcases cover (Γ.g.vtx (Γ.g.pair c)) with h | h | h | h
    · exact h
    · obtain ⟨-, -, -, -, -, hfl⟩ := orderOne_current_partner hD.wf kp _ h
      rcases hfl with h' | h' <;> rw [hfpc] at h' <;> cases h'
    · obtain ⟨-, -, -, -, -, hfl⟩ := orderOne_current_partner hD.wf kq _ h
      rcases hfl with h' | h' <;> rw [hfpc] at h' <;> cases h'
    · rcases hatx _ h with e | e | e
      · rw [e, hfa] at hfpc; cases hfpc
      · rw [e, hfb] at hfpc; cases hfpc
      · exact absurd e (hne c)
  -- a quark leg at the target: target-only insertion
  have hxk : ∃ f, Γ.g.kind (Γ.g.vtx c) = .qqg f := ⟨f', by rw [hvc, kx]⟩
  by_cases hau : Γ.g.vtx (Γ.g.pair a) = u
  · exact ⟨c, a, by rw [hva, hvc], hxk, hfc, by rw [hfa]; exact trivial,
      by rw [hpcu]; exact hut, by rw [hau]; exact hut⟩
  by_cases hbu : Γ.g.vtx (Γ.g.pair b) = u
  · exact ⟨c, b, by rw [hvb, hvc], hxk, hfc, by rw [hfb]; exact trivial,
      by rw [hpcu]; exact hut, by rw [hbu]; exact hut⟩
  exfalso
  -- no quark self-loop at the `qqg` vertex
  have hxx : Γ.g.vtx (Γ.g.pair a) ≠ x := by
    intro hax
    have hpab : Γ.g.pair a = b := by
      rcases hatx _ hax with h | h | h
      · exact absurd h (hne a)
      · exact h
      · have := hdual a; rw [h, hfc, hfa] at this; cases this
    apply orderOne_false_of_closed hD (x := x) (by rw [kx]; simp) (by rw [kx]; rfl)
    intro h hh
    rcases hatx h hh with rfl | rfl | rfl
    · exact .inr hax
    · right; rw [← hpab, pinv]; exact hva
    · left; rw [hpcu]; exact hut
  have hbx : Γ.g.vtx (Γ.g.pair b) ≠ x := by
    intro hbx'
    rcases hatx _ hbx' with h | h | h
    · apply hxx; rw [← h, pinv, hvb]
    · exact hne b h
    · have := hdual b; rw [h, hfc, hfb] at this; cases this
  have hapq : Γ.g.vtx (Γ.g.pair a) = p ∨ Γ.g.vtx (Γ.g.pair a) = q := by
    rcases cover (Γ.g.vtx (Γ.g.pair a)) with h | h | h | h
    exacts [absurd h hau, .inl h, .inr h, absurd h hxx]
  have hbpq : Γ.g.vtx (Γ.g.pair b) = p ∨ Γ.g.vtx (Γ.g.pair b) = q := by
    rcases cover (Γ.g.vtx (Γ.g.pair b)) with h | h | h | h
    exacts [absurd h hbu, .inl h, .inr h, absurd h hbx]
  -- quark legs at different currents: a cut-adjacent labelling
  have keyA : ∀ (s t : Fin Γ.g.nH) (anti : Bool), ((s = a ∧ t = b) ∨ (s = b ∧ t = a)) →
      Γ.g.field s = (if anti then .quark f' else .antiquark f') →
      Γ.g.field t = (Γ.g.field s).dual →
      Γ.g.vtx (Γ.g.pair s) = p → Γ.g.vtx (Γ.g.pair t) = q → False := by
    intro s t anti hst hfs hft hsp htq
    have hvs : Γ.g.vtx s = x := by
      rcases hst with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> assumption
    have hvt : Γ.g.vtx t = x := by
      rcases hst with ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h] <;> assumption
    have hatx' : ∀ z, Γ.g.vtx z = x → z = s ∨ z = t ∨ z = c := by
      intro z hz
      rcases hst with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [h, h'] <;>
        rcases hatx z hz with e | e | e <;> simp [e]
    obtain ⟨p', hvp', hp'ne, hfp', hatp', hflp⟩ := orderOne_current_partner hD.wf kp _ hsp
    obtain ⟨q', hvq', hq'ne, hfq', hatq', hflq⟩ := orderOne_current_partner hD.wf kq _ htq
    have e1 : f' = f := by
      cases anti <;> rcases hflp with h | h <;> rw [hdual, hfs] at h <;>
        simp [FieldKind.dual] at h <;> first | exact h | exact h.symm
    have e2 : f' = g := by
      cases anti <;> rcases hflq with h | h <;> rw [hdual, hft, hfs] at h <;>
        simp [FieldKind.dual] at h <;> first | exact h | exact h.symm
    have hatu : ∀ z, Γ.g.vtx z = u →
        z = Γ.g.pair p' ∨ z = Γ.g.pair q' ∨ z = Γ.g.pair c := by
      intro z hz
      have hnu := hD.wf.no_target_selfloop z (by rw [hz]; exact hut)
      rcases cover (Γ.g.vtx (Γ.g.pair z)) with h | h | h | h
      · exact absurd ((ht _).2 h) hnu
      · rcases hatp' _ h with e | e
        · exact absurd (show u = x by rw [← hz, pinj e, hvs]) hxu.symm
        · exact .inl (by rw [← e, pinv])
      · rcases hatq' _ h with e | e
        · exact absurd (show u = x by rw [← hz, pinj e, hvt]) hxu.symm
        · exact .inr (.inl (by rw [← e, pinv]))
      · rcases hatx' _ h with e | e | e
        · exact absurd (show u = p by rw [← hz, ← pinv z, e, hsp]) hup
        · exact absurd (show u = q by rw [← hz, ← pinv z, e, htq]) huq
        · exact .inr (.inr (by rw [← e, pinv]))
    have hp'u : Γ.g.vtx (Γ.g.pair p') = u := by
      by_contra hne'
      have hloop : Γ.g.pair p' = q' := by
        rcases cover (Γ.g.vtx (Γ.g.pair p')) with h | h | h | h
        · exact absurd h hne'
        · rcases hatp' _ h with e | e
          · exact absurd (show p = x by rw [← hvp', pinj e, hvs]) hxp.symm
          · exact absurd e (hne p')
        · rcases hatq' _ h with e | e
          · exact absurd (show p = x by rw [← hvp', pinj e, hvt]) hxp.symm
          · exact e
        · rcases hatx' _ h with e | e | e
          · exact absurd (by rw [← e, pinv] : p' = Γ.g.pair s) hp'ne
          · exact absurd (show p = q by rw [← hvp', ← pinv p', e, htq]) hpq
          · exact absurd (show p = u by rw [← hvp', ← pinv p', e, hpcu]) hup.symm
      apply orderOne_false_of_target_one_leg hD hut (Γ.g.pair c)
      intro z hz
      rcases hatu z hz with h | h | h
      · exact absurd (by rw [← h]; exact hz) hne'
      · exact absurd (show p = u by rw [← hz, h, ← hloop, pinv, hvp']) hup.symm
      · exact h
    have hq'u : Γ.g.vtx (Γ.g.pair q') = u := by
      rcases cover (Γ.g.vtx (Γ.g.pair q')) with h | h | h | h
      · exact h
      · rcases hatp' _ h with e | e
        · exact absurd (show q = x by rw [← hvq', pinj e, hvs]) hxq.symm
        · exact absurd (show u = q by rw [← hp'u, ← e, pinv, hvq']) huq
      · rcases hatq' _ h with e | e
        · exact absurd (show q = x by rw [← hvq', pinj e, hvt]) hxq.symm
        · exact absurd e (hne q')
      · rcases hatx' _ h with e | e | e
        · exact absurd (show q = p by rw [← hvq', ← pinv q', e, hsp]) hpq.symm
        · exact absurd (by rw [← e, pinv] : q' = Γ.g.pair t) hq'ne
        · exact absurd (show q = u by rw [← hvq', ← pinv q', e, hpcu]) huq.symm
    rw [e1] at kx hfs
    rw [← e2, e1] at kq
    exact hn f (Γ.side x) anti (mem_orderOneAdjacentLabellings_of_legs f anti
      (ku := hut) (kp := kp) (kq := kq) (kx := kx) (hsu := hus) (hsp := sdp) (hsq := sdq)
      (hup := hup) (huq := huq) (hux := hxu.symm) (hpq := hpq) (hpx := hxp.symm)
      (hqx := hxq.symm) (cover := cover) (hvs := hvs) (hvt := hvt) (hvc := hvc)
      (hvp' := hvp') (hvq' := hvq') (hps := hsp) (hpt := htq) (hpc := hpcu)
      (hpp' := hp'u) (hpq' := hq'u) (hatu := hatu) (hatp := hatp') (hatq := hatq')
      (hatx := hatx') (hdual := hdual) (hfs := hfs) (hft := hft) (hfc := hfc)
      (hfp' := by rw [hfp', hdual, dual_dual]) (hfq' := by rw [hfq', hdual, dual_dual]))
  -- both quark legs at one current `r`: the other current `r'` fails the cut or the region
  have keyC : ∀ r r' : Fin Γ.g.nV, ((r = p ∧ r' = q) ∨ (r = q ∧ r' = p)) →
      Γ.g.vtx (Γ.g.pair a) = r → Γ.g.vtx (Γ.g.pair b) = r → False := by
    intro r r' hrr ha' hb'
    have hcov : ∀ w, w = u ∨ w = r ∨ w = r' ∨ w = x := by
      intro w
      rcases hrr with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [h, h'] <;> rcases cover w with e | e | e | e <;>
        simp [e]
    have hur : u ≠ r := by rcases hrr with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> assumption
    have hur' : u ≠ r' := by rcases hrr with ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h] <;> assumption
    have hxr : x ≠ r := by rcases hrr with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> assumption
    have hxr' : x ≠ r' := by rcases hrr with ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h] <;> assumption
    have hrr' : r ≠ r' := by
      rcases hrr with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [h, h']
      exacts [hpq, hpq.symm]
    obtain ⟨j, kr⟩ : ∃ j, Γ.g.kind r = .current j := by
      rcases hrr with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h]
      exacts [⟨f, kp⟩, ⟨g, kq⟩]
    obtain ⟨j', kr'⟩ : ∃ j, Γ.g.kind r' = .current j := by
      rcases hrr with ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h]
      exacts [⟨g, kq⟩, ⟨f, kp⟩]
    obtain ⟨r₁, -, -, -, hatr, -⟩ := orderOne_current_partner hD.wf kr _ ha'
    have hrb : ∀ z, Γ.g.vtx z = r → z = Γ.g.pair a ∨ z = Γ.g.pair b := by
      intro z hz
      rcases hatr z hz with h | h
      · exact .inl h
      · rcases hatr _ hb' with h' | h'
        · exact absurd (pinj h') hab.symm
        · exact .inr (h.trans h'.symm)
    obtain ⟨y₁, y₂, hvy₁, hvy₂, hfy₁, hfy₂, haty⟩ := orderOne_current_legs hD.wf kr'
    have hy : ∀ y, Γ.g.vtx y = r' → Γ.g.vtx (Γ.g.pair y) = u ∨ Γ.g.vtx (Γ.g.pair y) = r' := by
      intro y hyv
      rcases hcov (Γ.g.vtx (Γ.g.pair y)) with h | h | h | h
      · exact .inl h
      · rcases hrb _ h with e | e
        · exact absurd (show r' = x by rw [← hyv, pinj e, hva]) hxr'.symm
        · exact absurd (show r' = x by rw [← hyv, pinj e, hvb]) hxr'.symm
      · exact .inr h
      · rcases hatx _ h with e | e | e
        · exact absurd (show r = r' by rw [← ha', ← e, pinv, hyv]) hrr'
        · exact absurd (show r = r' by rw [← hb', ← e, pinv, hyv]) hrr'
        · exact absurd (show u = r' by rw [← hpcu, ← e, pinv, hyv]) hur'
    by_cases hloop : Γ.g.vtx (Γ.g.pair y₁) = r'
    · have e₁ : Γ.g.pair y₁ = y₂ := by
        rcases haty _ hloop with e | e
        · exact absurd e (hne y₁)
        · exact e
      apply orderOne_false_of_target_one_leg hD hut (Γ.g.pair c)
      intro z hz
      have hnu := hD.wf.no_target_selfloop z (by rw [hz]; exact hut)
      rcases hcov (Γ.g.vtx (Γ.g.pair z)) with h | h | h | h
      · exact absurd ((ht _).2 h) hnu
      · rcases hrb _ h with e | e
        · exact absurd (show u = x by rw [← hz, pinj e, hva]) hxu.symm
        · exact absurd (show u = x by rw [← hz, pinj e, hvb]) hxu.symm
      · rcases haty _ h with e | e
        · exact absurd (show u = r' by rw [← hz, ← pinv z, e, e₁, hvy₂]) hur'
        · exact absurd (show u = r' by rw [← hz, ← pinv z, e, ← e₁, pinv, hvy₁]) hur'
      · rcases hatx _ h with e | e | e
        · exact absurd (show u = r by rw [← hz, ← pinv z, e, ha']) hur
        · exact absurd (show u = r by rw [← hz, ← pinv z, e, hb']) hur
        · rw [← e, pinv]
    · have hu₁ : Γ.g.vtx (Γ.g.pair y₁) = u := (hy y₁ hvy₁).resolve_right hloop
      have hu₂ : Γ.g.vtx (Γ.g.pair y₂) = u := by
        rcases hy y₂ hvy₂ with h | h
        · exact h
        · rcases haty _ h with e | e
          · exact absurd (by rw [← e, pinv, hvy₂]) hloop
          · exact absurd e (hne y₂)
      have hm : ∀ y, Γ.g.vtx y = r' → Γ.g.vtx (Γ.g.pair y) = u →
          Γ.g.pair y ∈ Γ.targetLegs (Γ.side r') := by
        intro y hyv hyu
        simp [CutGraph.targetLegs, hyu, hut, pinv y, hyv]
      have e := R.2.target_one_quark _ _ (hm y₁ hvy₁ hu₁) _ (hm y₂ hvy₂ hu₂)
        (by rw [hdual, hfy₁]; exact trivial) (by rw [hdual, hfy₂]; exact trivial)
      rw [pinj e, hfy₂] at hfy₁
      cases hfy₁
  rcases hapq with hap | haq <;> rcases hbpq with hbp | hbq
  · exact keyC p q (.inl ⟨rfl, rfl⟩) hap hbp
  · exact keyA a b true (.inl ⟨rfl, rfl⟩) (by rw [hfa]; rfl) (by rw [hfa, hfb]; rfl) hap hbq
  · exact keyA b a false (.inr ⟨rfl, rfl⟩) (by rw [hfb]; rfl) (by rw [hfa, hfb]; rfl) hbp haq
  · exact keyC q p (.inr ⟨rfl, rfl⟩) haq hbq

/-- **[P4.h8.s1.z18]** A graph without corrections on a target leg [G.20c] has no target-only
insertion (Q-TLEG, project lead 2026-12-22): the `qqg` vertex alone has two lines to the target and one other line. -/
theorem not_isTargetOnlyInsertion {Γ : CutGraph nf} (hwf : Γ.g.WellFormed)
    (H : Γ.NoTargetLegCorrection) : ¬ IsTargetOnlyInsertion Γ := by
  rintro ⟨hg, hq, hqg, ⟨f, kx⟩, fg, fq, tg, tq⟩
  obtain ⟨a, b, c, -, -, -, fa, fb, fc, hat⟩ := orderOne_qqg_legs hwf kx
  have hgc : hg = c := by
    rcases hat hg rfl with h | h | h
    · rw [h, fa] at fg; cases fg
    · rw [h, fb] at fg; cases fg
    · exact h
  have hok : Γ.LegVertexOK (Γ.g.vtx hg) := by simp [CutGraph.LegVertexOK, kx]
  have hqab : hq = a ∨ hq = b := by
    rcases hat hq hqg with h | h | h
    · exact .inl h
    · exact .inr h
    · rw [h, fc] at fq; exact absurd fq (by simp [CutGraph.isQuarkLike])
  rcases hqab with h | h
  · refine H _ (Γ.isTargetLegCorrection_singleton hok b rfl tg fun z hz => ?_)
    rcases hat z hz with hz | hz | hz
    · rw [hz, ← h]; exact .inl tq
    · exact .inr hz
    · rw [hz, ← hgc]; exact .inl tg
  · refine H _ (Γ.isTargetLegCorrection_singleton hok a rfl tg fun z hz => ?_)
    rcases hat z hz with hz | hz | hz
    · exact .inr hz
    · rw [hz, ← h]; exact .inl tq
    · rw [hz, ← hgc]; exact .inl tg

end DISFact
