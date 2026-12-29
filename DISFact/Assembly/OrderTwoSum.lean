import DISFact.Assembly.OrderTwoScope
import DISFact.Assembly.OrderTwoMembers
import DISFact.Assembly.CtHandbagRelabelRegion
import DISFact.Assembly.CtGraphsRegroup
import DISFact.Assembly.FactorizeRemainder
import DISFact.Assembly.UVStruckLabelSide
import DISFact.Assembly.UVVertexRightInput
import DISFact.Assembly.UVVertexTreeValue

/-!
# [P4.h10.s] The order-two region sum as a sum over labelling classes

The labelling classes of the classification [P4.h10] lie in `disGraphs nf 2` and are disjoint, so the
order-two DIS sum of the region values is a sum over the live shapes [P4.h10.a.d14], the
current-counterterm triangles and the struck line with a `ctQuark` insertion.
-/

namespace DISFact

open Classical

variable {nf : ℕ}

namespace OrderTwo

open CutGraph

variable {Γ : CutGraph nf}

/-! ### Uniqueness of the skeleton -/

/-- **[P4.h10.s1]** Skeletons transport along an isomorphism of cut graphs. -/
theorem HasSkel.map {Γ' : CutGraph nf} (e : CutGraph.RelabelIso Γ Γ') {V : Fin 5 → Fin Γ.g.nV}
    {F : Fin 4 → Fin nf} {n : Fin 4 → Fin 5} {J : Bool} {s : Fin 5 → Bool}
    (H : HasSkel Γ V F n J s) : HasSkel Γ' (e.eV ∘ V) F n J s where
  bij := e.eV.bijective.comp H.bij
  kind i := (e.kind _).trans (H.kind i)
  side i := (e.side _).trans (H.side i)
  quark i h hv hf := by
    obtain ⟨h, rfl⟩ := e.eH.surjective h
    rw [e.vtx] at hv
    rw [e.field] at hf
    rw [e.pair, e.vtx, H.quark i h (e.eV.injective hv) hf]
    rfl
  anti i h hv hf := by
    obtain ⟨h, rfl⟩ := e.eH.surjective h
    rw [e.vtx] at hv
    rw [e.field] at hf
    rw [e.pair, e.vtx, H.anti i h (e.eV.injective hv) hf]
    rfl
  gluX h hv hf := by
    obtain ⟨h, rfl⟩ := e.eH.surjective h
    rw [e.vtx] at hv
    rw [e.field] at hf
    rw [e.pair, e.vtx, H.gluX h (e.eV.injective hv) hf]
    rfl
  gluY h hv hf := by
    obtain ⟨h, rfl⟩ := e.eH.surjective h
    rw [e.vtx] at hv
    rw [e.field] at hf
    rw [e.pair, e.vtx, H.gluY h (e.eV.injective hv) hf]
    rfl

/-- **[P4.h10.s2]** Two skeletons with the same numbering of the vertices agree. -/
theorem HasSkel.eq_of_same (hwf : Γ.g.WellFormed) {V : Fin 5 → Fin Γ.g.nV}
    {F F' : Fin 4 → Fin nf} {n n' : Fin 4 → Fin 5} {J J' : Bool} {s s' : Fin 5 → Bool}
    (H : HasSkel Γ V F n J s) (H' : HasSkel Γ V F' n' J' s') :
    F = F' ∧ n = n' ∧ J = J' ∧ s = s' := by
  have hF : F = F' := by
    funext i
    have h := (H.kind i.succ).symm.trans (H'.kind i.succ)
    fin_cases i
    · exact VertexKind.current.inj h
    · exact VertexKind.current.inj h
    · exact VertexKind.qqg.inj h
    · exact VertexKind.qqg.inj h
  subst hF
  refine ⟨rfl, ?_, ?_, funext fun i => (H.side i).symm.trans (H'.side i)⟩
  · funext i
    obtain ⟨sig, hs, -, hp, h1, -⟩ := skel_sig F i
    obtain ⟨h, hv, hf⟩ := exists_halfEdge hwf (v := V i.succ) (by rw [H.kind]; exact hs)
      (fun a => by rw [H.kind]; exact hp a) h1
    exact H.bij.injective ((H.quark i h hv hf).symm.trans (H'.quark i h hv hf))
  · obtain ⟨sig, hs, -, hp, -, -, h1, -⟩ := skel_sig F 2
    obtain ⟨h, hv, hf⟩ := exists_halfEdge hwf (v := V 3) (by rw [H.kind]; exact hs)
      (fun a => by rw [H.kind]; exact hp a) (h1 (.inl rfl))
    have h2 := H.bij.injective ((H.gluX h hv hf).symm.trans (H'.gluX h hv hf))
    cases J <;> cases J' <;> first | rfl | exact absurd h2 (by decide)

/-- **[P4.h10.s3]** Two numberings of the vertices of a graph with a skeleton agree up to the exchange
of the two `qqg` vertices. -/
theorem HasSkel.vertices_eq {V V' : Fin 5 → Fin Γ.g.nV}
    {F F' : Fin 4 → Fin nf} {n n' : Fin 4 → Fin 5} {J J' a b a' b' : Bool}
    (H : HasSkel Γ V F n J ![true, true, false, a, b])
    (H' : HasSkel Γ V' F' n' J' ![true, true, false, a', b']) :
    V = V' ∨ V = V' ∘ Equiv.swap 3 4 := by
  have hVi := H.bij.injective
  have key : ∀ i, ∃ j, V' j = V i ∧ skelKind F' j = skelKind F i ∧
      (![true, true, false, a', b'] : Fin 5 → Bool) j =
        (![true, true, false, a, b] : Fin 5 → Bool) i := fun i => by
    obtain ⟨j, hj⟩ := H'.bij.surjective (V i)
    exact ⟨j, hj, by rw [← H'.kind, hj, H.kind], by rw [← H'.side, hj, H.side]⟩
  have h0 : V' 0 = V 0 := by
    obtain ⟨j, hj, hk, -⟩ := key 0
    fin_cases j <;> first | exact hj | cases hk
  have h1 : V' 1 = V 1 := by
    obtain ⟨j, hj, hk, hs⟩ := key 1
    fin_cases j <;> first | exact hj | cases hk | cases hs
  have h2 : V' 2 = V 2 := by
    obtain ⟨j, hj, hk, hs⟩ := key 2
    fin_cases j <;> first | exact hj | cases hk | cases hs
  have h3 : V' 3 = V 3 ∨ V' 4 = V 3 := by
    obtain ⟨j, hj, hk, -⟩ := key 3
    fin_cases j <;> first | exact .inl hj | exact .inr hj | cases hk
  have h4 : V' 3 = V 4 ∨ V' 4 = V 4 := by
    obtain ⟨j, hj, hk, -⟩ := key 4
    fin_cases j <;> first | exact .inl hj | exact .inr hj | cases hk
  have h34 : V 3 ≠ V 4 := fun h => absurd (hVi h) (by decide)
  rcases h3 with h3 | h3 <;> rcases h4 with h4 | h4
  · exact absurd (h3.symm.trans h4) h34
  · left; funext i; fin_cases i
    exacts [h0.symm, h1.symm, h2.symm, h3.symm, h4.symm]
  · right; funext i; fin_cases i
    exacts [h0.symm, h1.symm, h2.symm, h3.symm, h4.symm]
  · exact absurd (h3.symm.trans h4) h34

/-- **[P4.h10.s4a]** The quark flow of a shape is injective away from the target. -/
theorem next_injOn : ∀ S ∈ OrderTwoShape.all, ∀ (anti : Bool) (i j : Fin 4),
    S.next anti i = S.next anti j → S.next anti i ≠ 0 → i = j := by
  decide +kernel

/-- **[P4.h10.s4b]** Shape and orientation are fixed by the skeleton, also up to the exchange of the two
`qqg` vertices. -/
theorem shape_eq_of_skel : ∀ S ∈ OrderTwoShape.all, ∀ S' ∈ OrderTwoShape.all, ∀ anti anti' : Bool,
    (S.next anti = S'.next anti' → S.joined = S'.joined → S.sides = S'.sides →
      S = S' ∧ anti = anti') ∧
    ¬ (S.next anti = swapNext (S'.next anti') ∧ S.joined = S'.joined ∧
      S.sides = (S'.sides.2, S'.sides.1)) := by
  decide +kernel

/-- **[P4.h10.s4] The skeleton of a shape is unique:** shape, orientation, flavours and numbering of
the vertices are fixed by the graph. -/
theorem HasSkel.shape_unique (hwf : Γ.g.WellFormed) {S S' : OrderTwoShape} {anti anti' : Bool}
    {V V' : Fin 5 → Fin Γ.g.nV} {F F' : Fin 4 → Fin nf}
    (H : HasSkel Γ V F (S.next anti) S.joined ![true, true, false, S.sides.1, S.sides.2])
    (H' : HasSkel Γ V' F' (S'.next anti') S'.joined
      ![true, true, false, S'.sides.1, S'.sides.2]) :
    S = S' ∧ anti = anti' ∧ F = F' ∧ V = V' := by
  have hS := shape_eq_of_skel S S.mem_all S' S'.mem_all anti anti'
  rcases H.vertices_eq H' with rfl | rfl
  · obtain ⟨hF, hn, hJ, hs⟩ := H.eq_of_same hwf H'
    obtain ⟨h1, h2⟩ := hS.1 hn hJ (Prod.ext (congrFun hs 3) (congrFun hs 4))
    exact ⟨h1, h2, hF, rfl⟩
  · obtain ⟨-, hn, hJ, hs⟩ :=
      H.eq_of_same hwf (H'.swap (next_injOn S' S'.mem_all anti'))
    exact absurd ⟨hn, hJ, Prod.ext (congrFun hs 3) (congrFun hs 4)⟩ hS.2

/-- **[P4.h10.s5]** A relabelling of a representative has the skeleton of its shape. -/
theorem hasSkel_of_mem_labellings {S : OrderTwoShape} {f f' : Fin nf} {anti : Bool}
    (h : Γ ∈ CtGraphs.labellings (S.graph f f' anti)) : ∃ V, HasSkel Γ V (S.flav f f')
      (S.next anti) S.joined ![true, true, false, S.sides.1, S.sides.2] := by
  obtain ⟨σ, -, rfl⟩ := Finset.mem_image.mp h
  obtain ⟨-, V, H⟩ := S.graph_spec f f' anti
  exact ⟨_, H.map (CutGraph.relabelIso _ σ.1 σ.2)⟩

/-! ### The labelling classes -/

/-- **[P4.h10.s6]** The labellings of an order-two DIS graph are order-two DIS graphs. -/
theorem labellings_subset {Γ₀ : CutGraph nf} (h₀ : Γ₀ ∈ disGraphs nf 2) :
    CtGraphs.labellings Γ₀ ⊆ disGraphs nf 2 := by
  intro Γ hΓ
  obtain ⟨⟨σV, σH⟩, -, rfl⟩ := Finset.mem_image.mp hΓ
  simp only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at h₀ ⊢
  exact ⟨h₀.1.relabel σV σH, (CutGraph.gPower_relabel _ _ _).trans h₀.2⟩

/-- **[P4.h10.s7]** The labelling classes of the live shapes are disjoint. -/
theorem eq_of_mem_labellings_graph {S S' : OrderTwoShape} (hS : S.live = true) {f f' : Fin nf}
    {anti anti' : Bool} (h : Γ ∈ CtGraphs.labellings (S.graph f f anti))
    (h' : Γ ∈ CtGraphs.labellings (S'.graph f' f' anti')) : S = S' ∧ f = f' ∧ anti = anti' := by
  have hwf : Γ.g.WellFormed :=
    ((Set.Finite.mem_toFinset _).mp (labellings_subset (S.graph_mem_disGraphs f f anti) h)).1.wf
  obtain ⟨V, H⟩ := hasSkel_of_mem_labellings h
  obtain ⟨V', H'⟩ := hasSkel_of_mem_labellings h'
  obtain ⟨rfl, rfl, hF, -⟩ := H.shape_unique hwf H'
  refine ⟨rfl, ?_, rfl⟩
  have h0 := congrFun hF 0
  rcases S with _ | ⟨m, s⟩ | c | c | m | _ | _
  · exact h0
  · exact h0
  · exact h0
  · exact h0
  · cases hS
  · cases hS
  · cases hS

/-- **[P4.h10.s8a]** The vertex `0` is the target of [P4.h10.a.d11]. -/
theorem ctStruck_target (f : Fin nf) (left anti : Bool) :
    (ctStruck f left anti).verticesOfKind .target = {(0 : Fin 4)} := by
  refine Finset.ext fun v => ⟨fun h => Finset.mem_singleton.2 ?_, fun h =>
    Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩⟩
  · have h' := (Finset.mem_filter.1 h).2
    fin_cases v <;> first | rfl | cases h'
  · have h' := Finset.mem_singleton.1 h
    subst h'
    rfl

/-- **[P4.h10.s8]** The struck line with a `ctQuark` insertion [P4.h10.a.d11] is a DIS cut graph. -/
theorem ctStruck_isDIS (f : Fin nf) (left anti : Bool) : (ctStruck f left anti).IsDIS := by
  have hwf := ctStruck_wf f left anti
  cases anti <;> cases left
  all_goals exact
    { wf := hwf
      one_target := Finset.card_eq_one.mpr ⟨(0 : Fin 4), ctStruck_target f _ _⟩
      currents := ⟨f, f, (1 : Fin 4), (2 : Fin 4), by simp [ctStruck], rfl, rfl, rfl, rfl, by
        intro u f'' hu; fin_cases u <;> simp_all [ctStruck]⟩
      no_eikonal := by intro v; fin_cases v <;> simp [ctStruck]
      no_pdfOp := by intro v a; fin_cases v <;> simp [ctStruck]
      cut_ok := by intro h _; fin_cases h <;> trivial
      target_side := by intro v hv; fin_cases v <;> simp_all [ctStruck]
      target_cut := by
        intro v hv s; fin_cases v <;> simp [ctStruck] at hv
        cases s; exacts [⟨(1 : Fin 8), rfl, rfl⟩, ⟨(0 : Fin 8), rfl, rfl⟩]
      photon_reach := by
        intro v hv; fin_cases v
        · simp [ctStruck] at hv
        · exact ⟨(1 : Fin 4), f, rfl, .refl⟩
        · exact ⟨(2 : Fin 4), f, rfl, .refl⟩
        · exact ⟨(1 : Fin 4), f, rfl,
            .single ⟨by simp [ctStruck], by simp [ctStruck], (7 : Fin 8), rfl, rfl⟩⟩
      no_target_leg := CutGraph.noTargetLegCorrection_of_two_lines _ fun v hv => by
        fin_cases v <;> simp [CutGraph.LegVertexOK, ctStruck] at hv
        exact ⟨(6 : Fin 8), (7 : Fin 8), by simp [ctStruck], rfl, rfl,
          by simp [CutGraph.LegVertexOK, ctStruck], by simp [CutGraph.LegVertexOK, ctStruck]⟩ }

/-- **[P4.h10.s9]** [P4.h10.a.d11] is an order-two DIS graph. -/
theorem ctStruck_mem_disGraphs (f : Fin nf) (left anti : Bool) :
    ctStruck f left anti ∈ disGraphs nf 2 := by
  simp only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  refine ⟨ctStruck_isDIS f left anti, ?_⟩
  change ∑ v : Fin 4, ((![.target, .current f, .current f, .ctQuark f 1] :
    Fin 4 → VertexKind nf) v).gPower = 2
  simp [Fin.sum_univ_four, VertexKind.gPower]

/-- **[P4.h10.s10]** The labelling classes of [P4.h10.a.d11] are disjoint. -/
theorem eq_of_mem_labellings_ctStruck {f f' : Fin nf} {left left' anti anti' : Bool}
    (h : Γ ∈ CtGraphs.labellings (ctStruck f left anti))
    (h' : Γ ∈ CtGraphs.labellings (ctStruck f' left' anti')) :
    f = f' ∧ left = left' ∧ anti = anti' := by
  obtain ⟨σ, -, rfl⟩ := Finset.mem_image.mp h
  obtain ⟨τ, -, he⟩ := Finset.mem_image.mp h'
  have h1 : HasSideVtx (ctStruck f left anti) (.ctQuark f 1) left := ⟨(3 : Fin 4), rfl, rfl⟩
  have h2 : HasLeftTargetLeg (ctStruck f left anti) (if anti then .antiquark f else .quark f) :=
    ⟨(0 : Fin 8), rfl, rfl, by cases anti <;> rfl⟩
  rw [← hasSideVtx_relabel _ σ.1 σ.2, ← he, hasSideVtx_relabel] at h1
  rw [← hasLeftTargetLeg_relabel _ σ.1 σ.2, ← he, hasLeftTargetLeg_relabel] at h2
  obtain ⟨v, hv, hs⟩ := h1
  obtain ⟨e, hk, hse, hf⟩ := h2
  have hv' : f = f' ∧ left = left' := by
    fin_cases v
    · cases hv
    · cases hv
    · cases hv
    · exact ⟨(VertexKind.ctQuark.inj hv).1.symm, hs.symm⟩
  obtain ⟨rfl, rfl⟩ := hv'
  refine ⟨rfl, rfl, ?_⟩
  fin_cases e
  · cases anti <;> cases anti' <;> first | rfl | cases hf
  · cases hse
  all_goals cases hk

/-! ### The sum over classes -/

/-- **[P4.h10.s11]** The live shapes [P4.h10.a.d14]. -/
def liveShapes : Finset OrderTwoShape := OrderTwoShape.all.toFinset.filter fun S => S.live = true

/-- **[P4.h10.s11a]** Membership in [P4.h10.s11]. -/
theorem mem_liveShapes {S : OrderTwoShape} : S ∈ liveShapes ↔ S.live = true := by
  simp [liveShapes, S.mem_all]

/-- **[P4.h10.s12]** Index of the labelling classes that carry the order-two region sum: a live shape,
flavour and flow; a current-counterterm triangle [R.15a.3.p2f.h17]; or a struck line with `ctQuark`. -/
abbrev LiveClass (nf : ℕ) : Type :=
  (OrderTwoShape × Fin nf × Bool) ⊕ (Fin nf × Fin 8) ⊕ (Fin nf × Bool × Bool)

/-- **[P4.h10.s12a]** The representative of a class [P4.h10.s12]. -/
def LiveClass.graph : LiveClass nf → CutGraph nf
  | .inl p => p.1.graph p.2.1 p.2.1 p.2.2
  | .inr (.inl p) => CtGraphs.repAll p.1 p.2
  | .inr (.inr p) => ctStruck p.1 p.2.1 p.2.2

/-- **[P4.h10.s12c]** The representative of a live shape. -/
theorem LiveClass.graph_shape (p : OrderTwoShape × Fin nf × Bool) :
    LiveClass.graph (.inl p) = p.1.graph p.2.1 p.2.1 p.2.2 := rfl

/-- **[P4.h10.s12d]** The representative of a current-counterterm triangle. -/
theorem LiveClass.graph_cur (p : Fin nf × Fin 8) :
    LiveClass.graph (.inr (.inl p)) = CtGraphs.repAll p.1 p.2 := rfl

/-- **[P4.h10.s12e]** The representative of a struck line with `ctQuark`. -/
theorem LiveClass.graph_struck (p : Fin nf × Bool × Bool) :
    LiveClass.graph (.inr (.inr p)) = ctStruck p.1 p.2.1 p.2.2 := rfl

/-- **[P4.h10.s12b]** The classes [P4.h10.s12] that occur. -/
def liveClasses (nf : ℕ) : Finset (LiveClass nf) :=
  (liveShapes ×ˢ Finset.univ).disjSum ((Finset.univ ×ˢ CtGraphs.curIdx).disjSum Finset.univ)

/-- **[P4.h10.s13]** The representatives [P4.h10.s12a] are order-two DIS graphs. -/
theorem LiveClass.graph_mem_disGraphs {p : LiveClass nf} (hp : p ∈ liveClasses nf) :
    p.graph ∈ disGraphs nf 2 := by
  rcases p with p | p | p
  · exact p.1.graph_mem_disGraphs _ _ _
  · have hp : p ∈ (Finset.univ : Finset (Fin nf)) ×ˢ CtGraphs.curIdx := by
      simpa [liveClasses] using hp
    exact CtGraphs.repAll_mem_disGraphs p.1 (Finset.mem_product.1 hp).2
  · exact ctStruck_mem_disGraphs _ _ _

/-- **[P4.h10.s14a]** Relabelling keeps the number of vertices. -/
theorem nV_of_mem_labellings {Γ₀ : CutGraph nf} (h : Γ ∈ CtGraphs.labellings Γ₀) :
    Γ.g.nV = Γ₀.g.nV := by
  obtain ⟨σ, -, rfl⟩ := Finset.mem_image.mp h
  rfl

/-- **[P4.h10.s14b]** Number of vertices of the representatives: `5`, `3`, `4`. -/
theorem LiveClass.nV_graph {p : LiveClass nf} (hp : p ∈ liveClasses nf) :
    p.graph.g.nV = Sum.elim (fun _ => 5) (Sum.elim (fun _ => 3) fun _ => 4) p := by
  rcases p with ⟨S, f, anti⟩ | ⟨f, c⟩ | p
  · rcases S with _ | ⟨_ | _, s⟩ | c | c | ⟨_ | _⟩ | _ | _ <;> rfl
  · have hc : c ∈ CtGraphs.curIdx := by simpa [liveClasses] using hp
    match c with
    | 0 | 1 | 4 | 5 => rfl
    | 2 | 3 | 6 | 7 => exact absurd hc (by decide)
  · rfl

/-- **[P4.h10.s14] The labelling classes [P4.h10.s12] are disjoint.** -/
theorem LiveClass.eq_of_mem_labellings {p p' : LiveClass nf} (hp : p ∈ liveClasses nf)
    (hp' : p' ∈ liveClasses nf) (h : Γ ∈ CtGraphs.labellings p.graph)
    (h' : Γ ∈ CtGraphs.labellings p'.graph) : p = p' := by
  have hn := (LiveClass.nV_graph hp).symm.trans ((nV_of_mem_labellings h).symm.trans
    ((nV_of_mem_labellings h').trans (LiveClass.nV_graph hp')))
  rcases p with ⟨S, f, anti⟩ | ⟨f, c⟩ | ⟨f, left, anti⟩ <;>
    rcases p' with ⟨S', f', anti'⟩ | ⟨f', c'⟩ | ⟨f', left', anti'⟩
  · have hS : S ∈ liveShapes := by simpa [liveClasses] using hp
    obtain ⟨rfl, rfl, rfl⟩ := eq_of_mem_labellings_graph (mem_liveShapes.1 hS) h h'
    rfl
  · exact absurd hn (by simp)
  · exact absurd hn (by simp)
  · exact absurd hn (by simp)
  · obtain ⟨rfl, rfl⟩ := CtGraphs.eq_of_mem_labellings_repAll h h'
    rfl
  · exact absurd hn (by simp)
  · exact absurd hn (by simp)
  · exact absurd hn (by simp)
  · obtain ⟨rfl, rfl, rfl⟩ := eq_of_mem_labellings_ctStruck h h'
    rfl

/-- **[P4.h10.s15] The order-two DIS sum over classes:** a function on the cut graphs that vanishes
on the order-two DIS graphs outside the classes [P4.h10.s12] sums to the sum over the classes. -/
theorem sum_disGraphs_two_eq_classes {M : Type*} [AddCommMonoid M] (g : CutGraph nf → M)
    (hz : ∀ Γ ∈ disGraphs nf 2, (∀ p ∈ liveClasses nf, Γ ∉ CtGraphs.labellings p.graph) → g Γ = 0) :
    ∑ Γ ∈ disGraphs nf 2, g Γ =
      ∑ p ∈ liveClasses nf, ∑ Γ ∈ CtGraphs.labellings p.graph, g Γ := by
  have hdisj : ((liveClasses nf : Finset (LiveClass nf)) : Set (LiveClass nf)).PairwiseDisjoint
      fun p => CtGraphs.labellings p.graph := fun p hp p' hp' hne =>
    Finset.disjoint_left.2 fun Γ h h' => hne (LiveClass.eq_of_mem_labellings hp hp' h h')
  rw [← Finset.sum_biUnion hdisj]
  symm
  refine Finset.sum_subset (Finset.biUnion_subset.2 fun p hp =>
    labellings_subset (LiveClass.graph_mem_disGraphs hp)) fun Γ hΓ hnot => hz Γ hΓ fun p hp h =>
      hnot (Finset.mem_biUnion.2 ⟨p, hp, h⟩)

/-- **[P4.h10.s16a]** A graph outside the classes is not a relabelling of a live shape. -/
theorem not_mem_of_not_class_shape
    (h : ∀ p ∈ liveClasses nf, Γ ∉ CtGraphs.labellings p.graph) {S : OrderTwoShape}
    (hS : S.live = true) {f f' : Fin nf} {anti : Bool} :
    Γ ∉ CtGraphs.labellings (S.graph f f' anti) := by
  have hg : S.graph f f' anti = S.graph f f anti := by
    rcases S with _ | ⟨_ | _, s⟩ | c | c | m | _ | _
    all_goals first | rfl | cases hS
  have hp : (Sum.inl (S, f, anti) : LiveClass nf) ∈ liveClasses nf := by
    rw [liveClasses, Finset.inl_mem_disjSum, Finset.mem_product]
    exact ⟨mem_liveShapes.2 hS, Finset.mem_univ _⟩
  have h' := h _ hp
  rw [LiveClass.graph_shape] at h'
  rw [hg]
  exact h'

/-- **[P4.h10.s16b]** A graph outside the classes is not a relabelling of a current-counterterm
triangle. -/
theorem not_mem_of_not_class_cur
    (h : ∀ p ∈ liveClasses nf, Γ ∉ CtGraphs.labellings p.graph) (f : Fin nf) :
    ¬ (Γ ∈ CtGraphs.labellings (CtGraphs.ctCurrentLeft f) ∨
      Γ ∈ CtGraphs.labellings (CtGraphs.ctCurrentRight f) ∨
      Γ ∈ CtGraphs.labellings (CtGraphs.antiCtCurrentLeft f) ∨
      Γ ∈ CtGraphs.labellings (CtGraphs.antiCtCurrentRight f)) := by
  have hcur : ∀ c ∈ CtGraphs.curIdx, Γ ∉ CtGraphs.labellings (CtGraphs.repAll f c) := by
    intro c hc
    have hp : (Sum.inr (Sum.inl (f, c)) : LiveClass nf) ∈ liveClasses nf := by
      rw [liveClasses, Finset.inr_mem_disjSum, Finset.inl_mem_disjSum, Finset.mem_product]
      exact ⟨Finset.mem_univ _, hc⟩
    have h' := h _ hp
    rw [LiveClass.graph_cur] at h'
    exact h'
  have e0 : CtGraphs.ctCurrentLeft f = CtGraphs.repAll f 0 := rfl
  have e1 : CtGraphs.ctCurrentRight f = CtGraphs.repAll f 1 := rfl
  have e4 : CtGraphs.antiCtCurrentLeft f = CtGraphs.repAll f 4 := rfl
  have e5 : CtGraphs.antiCtCurrentRight f = CtGraphs.repAll f 5 := rfl
  rw [e0, e1, e4, e5]
  rintro (hm | hm | hm | hm)
  · exact hcur 0 (by decide) hm
  · exact hcur 1 (by decide) hm
  · exact hcur 4 (by decide) hm
  · exact hcur 5 (by decide) hm

/-- **[P4.h10.s16c]** A graph outside the classes is not a relabelling of [P4.h10.a.d11]. -/
theorem not_mem_of_not_class_struck
    (h : ∀ p ∈ liveClasses nf, Γ ∉ CtGraphs.labellings p.graph) (f : Fin nf) (left anti : Bool) :
    Γ ∉ CtGraphs.labellings (ctStruck f left anti) := by
  have hp : (Sum.inr (Sum.inr (f, left, anti)) : LiveClass nf) ∈ liveClasses nf := by
    rw [liveClasses, Finset.inr_mem_disjSum, Finset.inr_mem_disjSum]
    exact Finset.mem_univ _
  have h' := h _ hp
  rw [LiveClass.graph_struck] at h'
  exact h'

/-- **[P4.h10.s16] Region sums outside the classes vanish** ([P4.h10] in the index [P4.h10.s12]). -/
theorem sum_regionTerm_two_eq_zero_of_not_class {th : QCDTheory} (ct : CounterTerms th.nf)
    (T : TargetSubgraph th.nf) {Γ : CutGraph th.nf} (hΓ : Γ ∈ disGraphs th.nf 2)
    (h : ∀ p ∈ liveClasses th.nf, Γ ∉ CtGraphs.labellings p.graph) (i : StructFn) (x Q μr : ℝ)
    (ε : ℂ) : (∑ A, GE.evalD radialDimReg (regionTermExpr th ct T Γ i x Q μr A) ε) = 0 := by
  rcases sum_regionTerm_two_eq_zero_or ct T hΓ with h0 | ⟨S, f, f', anti, hS, hm, -⟩ |
      ⟨f, hm⟩ | ⟨f, left, anti, hm⟩
  · exact h0 i x Q μr ε
  · exact absurd hm (not_mem_of_not_class_shape h hS)
  · exact absurd hm (not_mem_of_not_class_cur h f)
  · exact absurd hm (not_mem_of_not_class_struck h f left anti)

/-- **[P4.h10.s] The order-two region sum over classes.** The sum of the region terms over the
order-two DIS graphs is the sum over the labelling classes of the live shapes, the
current-counterterm triangles, and the struck lines with a `ctQuark` insertion. -/
theorem sum_regionTerm_two_eq_classes {th : QCDTheory} (ct : CounterTerms th.nf)
    (T : TargetSubgraph th.nf) (i : StructFn) (x Q μr : ℝ) (ε : ℂ) :
    (∑ Γ ∈ disGraphs th.nf 2, ∑ R : Region Γ,
        GE.evalD radialDimReg (regionTermExpr th ct T Γ i x Q μr R) ε) =
      (∑ p ∈ liveShapes ×ˢ (Finset.univ : Finset (Fin th.nf × Bool)),
        ∑ Γ ∈ CtGraphs.labellings (p.1.graph p.2.1 p.2.1 p.2.2), ∑ R : Region Γ,
          GE.evalD radialDimReg (regionTermExpr th ct T Γ i x Q μr R) ε) +
      ((∑ p ∈ (Finset.univ : Finset (Fin th.nf)) ×ˢ CtGraphs.curIdx,
        ∑ Γ ∈ CtGraphs.labellings (CtGraphs.repAll p.1 p.2), ∑ R : Region Γ,
          GE.evalD radialDimReg (regionTermExpr th ct T Γ i x Q μr R) ε) +
      ∑ p : Fin th.nf × Bool × Bool,
        ∑ Γ ∈ CtGraphs.labellings (ctStruck p.1 p.2.1 p.2.2), ∑ R : Region Γ,
          GE.evalD radialDimReg (regionTermExpr th ct T Γ i x Q μr R) ε) := by
  rw [sum_disGraphs_two_eq_classes (fun Γ => ∑ R : Region Γ,
      GE.evalD radialDimReg (regionTermExpr th ct T Γ i x Q μr R) ε)
    fun Γ hΓ h => sum_regionTerm_two_eq_zero_of_not_class ct T hΓ h i x Q μr ε,
    liveClasses, Finset.sum_disjSum, Finset.sum_disjSum]
  simp only [LiveClass.graph_shape, LiveClass.graph_cur, LiveClass.graph_struck]

/-- **[P4.h10.s17]** The order-two sum of the region values `regionTermValue` [P4.d1] is the sum of the
evaluated region terms: the PDF counterterms cancel in the sum over graphs [P4.d1.2]. -/
theorem sum_regionTermValue_two_eq {th : QCDTheory} (ren : MSbarScheme th radialDimReg)
    (T : TargetSubgraph th.nf) (i : StructFn) (x Q μr μf : ℝ) (ε : ℂ) :
    (∑ Γ ∈ disGraphs th.nf 2, ∑ R : Region Γ, regionTermValue ren T Γ i x Q μr μf R ε) =
      ∑ Γ ∈ disGraphs th.nf 2, ∑ R : Region Γ,
        GE.evalD radialDimReg (regionTermExpr th ren.ct T Γ i x Q μr R) ε := by
  simp only [regionTermValue, Finset.sum_sub_distrib, sum_regionPdfCt_eq_zero ren T le_rfl,
    sub_zero]

end OrderTwo

end DISFact
