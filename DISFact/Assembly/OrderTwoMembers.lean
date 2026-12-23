import DISFact.Assembly.OrderTwoScope

/-!
# [P4.h10.a] The representatives of the order-two classes are DIS graphs

Converse of the classification: every representative is an order-two DIS graph, so its labelling
class lies in `disGraphs nf 2`.
-/

namespace DISFact

variable {nf : ℕ}

namespace OrderTwo

open CutGraph

/-- **[P4.h10.a.s1a]** Conditions on a skeleton that make the graph a DIS graph: a target leg on each
side; `x` joined to a current, `y` joined to a current; and either `x` joined to `y`, or both joined
to both currents. -/
abbrev SkelDIS (n : Fin 4 → Fin 5) (J : Bool) (s : Fin 5 → Bool) : Prop :=
  (∀ t : Bool, ∃ i : Fin 4, (n i = 0 ∨ skelPrev n i = 0 ∨ (J = false ∧ (i = 2 ∨ i = 3))) ∧
    s i.succ = t) ∧
  (((n 2 = 1 ∨ n 2 = 2 ∨ skelPrev n 2 = 1 ∨ skelPrev n 2 = 2) ∧
      (n 3 = 1 ∨ n 3 = 2 ∨ skelPrev n 3 = 1 ∨ skelPrev n 3 = 2) ∧
      (J = true ∨ n 2 = 4 ∨ skelPrev n 2 = 4)) ∨
    ((n 2 = 1 ∨ n 2 = 2) ∧ (skelPrev n 2 = 1 ∨ skelPrev n 2 = 2) ∧
      (n 3 = 1 ∨ n 3 = 2) ∧ (skelPrev n 3 = 1 ∨ skelPrev n 3 = 2)))

set_option synthInstance.maxSize 4000 in
set_option synthInstance.maxHeartbeats 400000 in
/-- **[P4.h10.a.s1b]** The shapes satisfy [P4.h10.a.s1a]. -/
theorem skelDIS_shape : ∀ S ∈ OrderTwoShape.all, ∀ anti : Bool,
    SkelDIS (S.next anti) S.joined ![true, true, false, S.sides.1, S.sides.2] := by
  decide +kernel

/-- **[P4.h10.a.s1]** A well-formed graph whose skeleton satisfies [P4.h10.a.s1a] is a DIS graph. -/
theorem isDIS_of_hasSkel {Γ : CutGraph nf} (hwf : Γ.g.WellFormed) {V : Fin 5 → Fin Γ.g.nV}
    {F : Fin 4 → Fin nf} {n : Fin 4 → Fin 5} {J a b : Bool}
    (H : HasSkel Γ V F n J ![true, true, false, a, b])
    (hS : SkelDIS n J ![true, true, false, a, b]) : Γ.IsDIS := by
  have pinv := Γ.g.pair_invol
  have hVi := H.bij.injective
  have hT : Γ.g.kind (V 0) = .target := H.kind 0
  have k1 : Γ.g.kind (V 1) = .current (F 0) := H.kind 1
  have k2 : Γ.g.kind (V 2) = .current (F 1) := H.kind 2
  have k3 : Γ.g.kind (V 3) = .qqg (F 2) := H.kind 3
  have k4 : Γ.g.kind (V 4) = .qqg (F 3) := H.kind 4
  have hkS : ∀ i : Fin 4, Γ.g.kind (V i.succ) ≠ .target := fun i => by
    rw [H.kind]; exact skelKind_succ_ne F i
  have ht : ∀ v, Γ.g.kind v = .target ↔ v = V 0 := by
    intro v
    obtain ⟨i, rfl⟩ := H.bij.surjective v
    cases i using Fin.cases with
    | zero => exact ⟨fun _ => rfl, fun _ => hT⟩
    | succ i => exact ⟨fun h => absurd h (hkS i), fun h => absurd (hVi h) (Fin.succ_ne_zero i)⟩
  have hph : ∀ v f, (Γ.g.kind v).photonFlavor = some f → v = V 1 ∨ v = V 2 := by
    intro v f hv
    obtain ⟨i, rfl⟩ := H.bij.surjective v
    rw [H.kind] at hv
    fin_cases i
    · cases hv
    · exact .inl rfl
    · exact .inr rfl
    · cases hv
    · cases hv
  obtain ⟨q, p, g, hqv, hpv, hgv, hqf, hpf, hgf, -⟩ := orderOne_qqg_legs hwf k3
  obtain ⟨q', p', g', hqv', hpv', hgv', hqf', hpf', hgf', -⟩ := orderOne_qqg_legs hwf k4
  have eq := H.quark 2 q hqv hqf
  have ep := H.anti 2 p hpv hpf
  have eg := H.gluX g hgv hgf
  have eq' := H.quark 3 q' hqv' hqf'
  have ep' := H.anti 3 p' hpv' hpf'
  have eg' := H.gluY g' hgv' hgf'
  have hq : ∀ i, ∃ h, Γ.g.vtx h = V (Fin.succ i) ∧ Γ.g.vtx (Γ.g.pair h) = V (n i) := fun i => by
    obtain ⟨sig, hs, -, hp, h1, -⟩ := skel_sig F i
    obtain ⟨h, hv, hf⟩ := exists_halfEdge hwf (v := V i.succ) (by rw [H.kind]; exact hs)
      (fun a => by rw [H.kind]; exact hp a) h1
    exact ⟨h, hv, H.quark i h hv hf⟩
  have ha : ∀ i, ∃ h, Γ.g.vtx h = V (Fin.succ i) ∧
      Γ.g.vtx (Γ.g.pair h) = V (skelPrev n i) := fun i => by
    obtain ⟨sig, hs, -, hp, -, h1, -⟩ := skel_sig F i
    obtain ⟨h, hv, hf⟩ := exists_halfEdge hwf (v := V i.succ) (by rw [H.kind]; exact hs)
      (fun a => by rw [H.kind]; exact hp a) h1
    exact ⟨h, hv, H.anti i h hv hf⟩
  obtain ⟨hcut, hrung⟩ := hS
  -- a vertex joined to a current
  have cur12 : ∀ w : Fin 5, w = 1 ∨ w = 2 → Γ.g.kind (V w) ≠ .target ∧ ¬ Γ.LegVertexOK (V w) := by
    rintro w (rfl | rfl)
    · exact ⟨hkS 0, fun h => by have := h.2.1; rw [k1] at this; cases this⟩
    · exact ⟨hkS 1, fun h => by have := h.2.1; rw [k2] at this; cases this⟩
  have toX : (n 2 = 1 ∨ n 2 = 2 ∨ skelPrev n 2 = 1 ∨ skelPrev n 2 = 2) →
      ∃ l w, (l = q ∨ l = p) ∧ Γ.g.vtx l = V 3 ∧ Γ.g.vtx (Γ.g.pair l) = V w ∧
        (w = 1 ∨ w = 2) := by
    rintro (h | h | h | h)
    exacts [⟨q, _, .inl rfl, hqv, eq, .inl h⟩, ⟨q, _, .inl rfl, hqv, eq, .inr h⟩,
      ⟨p, _, .inr rfl, hpv, ep, .inl h⟩, ⟨p, _, .inr rfl, hpv, ep, .inr h⟩]
  have toY : (n 3 = 1 ∨ n 3 = 2 ∨ skelPrev n 3 = 1 ∨ skelPrev n 3 = 2) →
      ∃ l w, (l = q' ∨ l = p') ∧ Γ.g.vtx l = V 4 ∧ Γ.g.vtx (Γ.g.pair l) = V w ∧
        (w = 1 ∨ w = 2) := by
    rintro (h | h | h | h)
    exacts [⟨q', _, .inl rfl, hqv', eq', .inl h⟩, ⟨q', _, .inl rfl, hqv', eq', .inr h⟩,
      ⟨p', _, .inr rfl, hpv', ep', .inl h⟩, ⟨p', _, .inr rfl, hpv', ep', .inr h⟩]
  have hX : n 2 = 1 ∨ n 2 = 2 ∨ skelPrev n 2 = 1 ∨ skelPrev n 2 = 2 := by
    exact hrung.elim (fun h => h.1) fun h => h.1.elim .inl fun h => .inr (.inl h)
  have hY : n 3 = 1 ∨ n 3 = 2 ∨ skelPrev n 3 = 1 ∨ skelPrev n 3 = 2 := by
    exact hrung.elim (fun h => h.2.1) fun h => h.2.2.1.elim .inl fun h => .inr (.inl h)
  have hLV : ∀ v, Γ.LegVertexOK v → v = V 3 ∨ v = V 4 := by
    intro v hv
    obtain ⟨i, rfl⟩ := H.bij.surjective v
    fin_cases i
    · exact absurd hT hv.1
    · exact absurd hv (cur12 1 (.inl rfl)).2
    · exact absurd hv (cur12 2 (.inr rfl)).2
    · exact .inl rfl
    · exact .inr rfl
  have h34 : V 3 ≠ V 4 := fun h => absurd (hVi h) (by decide)
  have hsv : ∀ i, Γ.side (V i) = (![true, true, false, a, b] : Fin 5 → Bool) i := H.side
  exact
    { wf := hwf
      one_target := Finset.card_eq_one.mpr ⟨V 0, by ext v; simp [verticesOfKind, ht v]⟩
      currents := ⟨F 0, F 1, V 1, V 2, fun h => absurd (hVi h) (by decide), by rw [k1]; rfl,
        by rw [k2]; rfl, hsv 1, hsv 2, hph⟩
      no_eikonal := fun v => by
        obtain ⟨i, rfl⟩ := H.bij.surjective v
        rw [H.kind]; fin_cases i <;> simp [skelKind]
      no_pdfOp := fun v c => by
        obtain ⟨i, rfl⟩ := H.bij.surjective v
        rw [H.kind]; fin_cases i <;> simp [skelKind]
      cut_ok := fun h hc => by
        obtain ⟨i, hi⟩ := H.bij.surjective (Γ.g.vtx h)
        cases i using Fin.cases with
        | zero => exact absurd (by rw [← hi]; exact hT) hc.1
        | succ i =>
          obtain ⟨sig, hs, -, hp, -, -, -, hall⟩ := skel_sig F i
          rcases hall _ (field_mem hwf (v := V i.succ) (by rw [H.kind]; exact hs)
            (fun a => by rw [H.kind]; exact hp a) hi.symm) with h' | h' | ⟨h', -⟩ <;>
            rw [h'] <;> trivial
      target_side := fun v hv => by rw [(ht v).1 hv]; exact hsv 0
      target_cut := fun v hv t => by
        rw [(ht v).1 hv]
        obtain ⟨i, hi, hs⟩ := hcut t
        have key : ∃ h, Γ.g.vtx h = V i.succ ∧ Γ.g.vtx (Γ.g.pair h) = V 0 := by
          rcases hi with h | h | ⟨hJ, rfl | rfl⟩
          · obtain ⟨e, e1, e2⟩ := hq i; exact ⟨e, e1, by rw [e2, h]⟩
          · obtain ⟨e, e1, e2⟩ := ha i; exact ⟨e, e1, by rw [e2, h]⟩
          · exact ⟨g, hgv, by rw [eg, hJ]; rfl⟩
          · exact ⟨g', hgv', by rw [eg', hJ]; rfl⟩
        obtain ⟨h, h1, h2⟩ := key
        exact ⟨Γ.g.pair h, h2, by rw [pinv, h1, hsv]; exact hs⟩
      photon_reach := fun v hv => by
        obtain ⟨i, rfl⟩ := H.bij.surjective v
        have one : ∀ {l w z}, Γ.g.kind (V z) ≠ .target → Γ.g.vtx l = V z →
            Γ.g.vtx (Γ.g.pair l) = V w → (w = 1 ∨ w = 2) →
            ∃ u f, (Γ.g.kind u).photonFlavor = some f ∧ Relation.ReflTransGen
              (fun a b => Γ.g.kind a ≠ .target ∧ Γ.g.kind b ≠ .target ∧
                ∃ h, Γ.g.vtx h = a ∧ Γ.g.vtx (Γ.g.pair h) = b) (V z) u := by
          intro l w z hz h1 h2 hw
          have hs : ∃ f, (Γ.g.kind (V w)).photonFlavor = some f := by
            rcases hw with rfl | rfl
            exacts [⟨F 0, by rw [k1]; rfl⟩, ⟨F 1, by rw [k2]; rfl⟩]
          obtain ⟨f, hf⟩ := hs
          exact ⟨V w, f, hf, .single ⟨hz, (cur12 w hw).1, l, h1, h2⟩⟩
        fin_cases i
        · exact absurd hT hv
        · exact ⟨V 1, F 0, by rw [k1]; rfl, .refl⟩
        · exact ⟨V 2, F 1, by rw [k2]; rfl, .refl⟩
        · obtain ⟨l, w, -, h1, h2, hw⟩ := toX hX
          exact one (z := 3) (hkS 2) h1 h2 hw
        · obtain ⟨l, w, -, h1, h2, hw⟩ := toY hY
          exact one (z := 4) (hkS 3) h1 h2 hw
      no_target_leg := by
        rcases hrung with ⟨hx, hy, hxy⟩ | ⟨h1, h2, h3, h4⟩
        · obtain ⟨l, w, hl, l1, l2, hw⟩ := toX hx
          obtain ⟨l', w', -, l1', l2', hw'⟩ := toY hy
          obtain ⟨m, hm, hm'⟩ : ∃ m, Γ.g.vtx m = V 3 ∧ Γ.g.vtx (Γ.g.pair m) = V 4 := by
            rcases hxy with h | h | h
            · exact ⟨g, hgv, by rw [eg, h]; rfl⟩
            · exact ⟨q, hqv, by rw [eq, h]⟩
            · exact ⟨p, hpv, by rw [ep, h]⟩
          have w4 : ∀ {z : Fin 5}, z = 1 ∨ z = 2 → z ≠ 4 ∧ z ≠ 3 := by
            rintro z (rfl | rfl) <;> decide
          refine noTargetLegCorrection_of_rung Γ h34 hLV (hkS 2) (hkS 3) l1 l1' hm hm' ?_ ?_
            (by rw [l2]; exact cur12 w hw) (by rw [l2']; exact cur12 w' hw')
          · rintro rfl
            exact (w4 hw).1 (hVi (l2.symm.trans hm'))
          · rintro rfl
            rw [pinv, hm] at l2'
            exact (w4 hw').2 (hVi l2').symm
        · refine noTargetLegCorrection_of_two_lines Γ fun v hv => ?_
          rcases hLV v hv with rfl | rfl
          · exact ⟨q, p, (fun h => by rw [h, hpf] at hqf; cases hqf), hqv, hpv,
              by rw [eq]; exact cur12 _ h1, by rw [ep]; exact cur12 _ h2⟩
          · exact ⟨q', p', (fun h => by rw [h, hpf'] at hqf'; cases hqf'), hqv', hpv',
              by rw [eq']; exact cur12 _ h3, by rw [ep']; exact cur12 _ h4⟩ }

/-- **[P4.h10.a.s2]** Every representative [P4.h10.a.d6] is an order-two DIS graph. -/
theorem OrderTwoShape.graph_mem_disGraphs (S : OrderTwoShape) (f f' : Fin nf) (anti : Bool) :
    S.graph f f' anti ∈ disGraphs nf 2 := by
  obtain ⟨hwf, V, H⟩ := S.graph_spec f f' anti
  refine (Set.Finite.mem_toFinset _).mpr
    ⟨isDIS_of_hasSkel hwf H (skelDIS_shape S S.mem_all anti), ?_⟩
  have e := (Equiv.ofBijective V H.bij).sum_comp fun v => ((S.graph f f' anti).g.kind v).gPower
  rw [FGraph.gPower, ← e, Fin.sum_univ_five]
  simp only [Equiv.ofBijective_apply, H.kind]
  rfl

end OrderTwo

end DISFact
