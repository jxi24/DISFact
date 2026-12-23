import DISFact.Assembly.OrderTwoClassify

/-!
# [P4.h10.a], [P4.h10.b] Region terms of the order-two DIS graphs

The struck line with a `ctQuark` insertion, the classification [P4.h10.a] with the collinear
content of every region, and the vanishing of the virtual struck-line self-energy (scaleless,
[GE.E27b]).
-/

namespace DISFact

variable {nf : ℕ}

namespace OrderTwo

open CutGraph

variable {Γ : CutGraph nf}

/-! ### The struck line with a counterterm -/

/-- **[P4.h10.a.d11]** The quark line `T – cur – ctQuark – cur – T`, with the counterterm on side
`left`; the flow is reversed for `anti`. -/
def ctStruck (f : Fin nf) (left anti : Bool) : CutGraph nf where
  g :=
    { nV := 4
      nH := 8
      vtx := ![0, 0, 1, 1, 2, 2, 3, 3]
      kind := ![.target, .current f, .current f, .ctQuark f 1]
      pair := ![3, 4, 7, 0, 1, 6, 5, 2]
      pair_invol := by decide
      field := fun h =>
        let x : FieldKind nf := (![.quark f, .antiquark f, .quark f, .antiquark f, .quark f,
          .antiquark f, .quark f, .antiquark f] : Fin 8 → FieldKind nf) h
        if anti then x.dual else x }
  side := ![true, true, false, left]

/-- **[P4.h10.a.c12]** [P4.h10.a.d11] is well-formed. -/
theorem ctStruck_wf (f : Fin nf) (left anti : Bool) : (ctStruck f left anti).g.WellFormed where
  no_external := (by decide : ∀ h : Fin 8, (![3, 4, 7, 0, 1, 6, 5, 2] : Fin 8 → Fin 8) h ≠ h)
  dual := by intro h; cases anti <;> fin_cases h <;> rfl
  no_target_selfloop := by intro h; fin_cases h <;> simp [ctStruck]
  signature := by
    intro v sig hsig
    left
    have sw2 : ∀ g : Fin nf, ({.antiquark g, .quark g} : Multiset (FieldKind nf)) =
        {.quark g, .antiquark g} := fun g => Multiset.cons_swap _ _ _
    cases anti <;> fin_cases v <;> cases hsig
    all_goals first
      | rfl
      | exact sw2 f
  ct_pos := by
    intro v j hv
    fin_cases v <;> simp [ctStruck, VertexKind.ctOrder] at hv
    exact hv.le
  connected := connected_of_rank (G := (ctStruck f left anti).g) (![0, 1, 1, 2] : Fin 4 → ℕ)
    (0 : Fin 4)
    (by
      change ∀ v : Fin 4, v ≠ 0 → ∃ e : Fin 8,
        (![0, 0, 1, 1, 2, 2, 3, 3] : Fin 8 → Fin 4)
          ((![3, 4, 7, 0, 1, 6, 5, 2] : Fin 8 → Fin 8) e) = v ∧
          (![0, 1, 1, 2] : Fin 4 → ℕ) ((![0, 0, 1, 1, 2, 2, 3, 3] : Fin 8 → Fin 4) e) <
            (![0, 1, 1, 2] : Fin 4 → ℕ) v
      decide)

/-- **[P4.h10.a.2] Classification of the `ctQuark` graphs:** an order-two DIS graph with a `ctQuark`
vertex and at most one quark-like target leg per side is a relabelling of [P4.h10.a.d11]: the
counterterm on a target leg is a correction on that leg [G.20c], so it joins the two currents. -/
theorem mem_labellings_ctStruck (hD : Γ.IsDIS) (hkeep : Keep Γ) (v : Fin Γ.g.nV) (f : Fin nf)
    (hv : Γ.g.kind v = .ctQuark f 1) (hpow : ∀ w, w ≠ v → (Γ.g.kind w).gPower = 0) :
    ∃ left anti, Γ ∈ CtGraphs.labellings (ctStruck f left anti) := by
  have hv' : Γ.g.kind v = .ctCurrent f 1 ∨ Γ.g.kind v = .ctQuark f 1 := .inr hv
  obtain ⟨u, p, q, a, b, htgt, hus, hps, hqs, ⟨gp0, hp⟩, ⟨gq0, hq⟩, huniq, cover0, hva, hvb, hsa,
    hsb, hna, hnb, hatu⟩ := CtGraphs.ctSetup hD hkeep v f hv' hpow
  have pinv := Γ.g.pair_invol
  have pinj : ∀ {x y}, Γ.g.pair x = Γ.g.pair y → x = y := fun {x y} h => by
    rw [← pinv x, h, pinv]
  have dd : ∀ F : FieldKind nf, F.dual.dual = F := by intro F; cases F <;> rfl
  have hut : Γ.g.kind u = .target := (htgt u).2 rfl
  have hup : u ≠ p := by rintro rfl; simp [hut] at hp
  have huq : u ≠ q := by rintro rfl; simp [hut] at hq
  have hpq : p ≠ q := by rintro rfl; rw [hps] at hqs; exact Bool.noConfusion hqs
  have hvp : v ≠ p := by rintro rfl; simp [hv] at hp
  have hvq : v ≠ q := by rintro rfl; simp [hv] at hq
  have huv : u ≠ v := by rintro rfl; rw [hut] at hv; cases hv
  have cover : ∀ w, w = u ∨ w = p ∨ w = q ∨ w = v := by
    intro w
    rcases cover0 w with h | h | ⟨g, h⟩
    · exact .inl h
    · exact .inr (.inr (.inr h))
    · rcases huniq w g (by simp [h]) with h' | h'
      · exact .inr (.inl h')
      · exact .inr (.inr (.inl h'))
  have hvi : Γ.Inner v := ⟨by rw [hv]; simp, by rw [hv]; rfl⟩
  have hnt : ∀ x, Γ.g.vtx x ≠ u → Γ.g.kind (Γ.g.vtx x) ≠ .target := fun x hx h => hx ((htgt _).1 h)
  obtain ⟨c, gp, hc, hca, hcf, hcp, hgp, hkp⟩ :=
    CtGraphs.bivalent_partner hD v f hv' hpow (Γ.g.pair a) hna
  obtain ⟨d, gq, hd, hdb, hdf, hdq, hgq, hkq⟩ :=
    CtGraphs.bivalent_partner hD v f hv' hpow (Γ.g.pair b) hnb
  -- no target leg at the counterterm
  have hnv : ∀ t c', Γ.g.vtx t = u → (∀ z, Γ.g.vtx z = Γ.g.vtx (Γ.g.pair t) →
      z = Γ.g.pair t ∨ z = c') → Γ.g.vtx (Γ.g.pair t) ≠ v := by
    intro t c' ht hz h
    refine hD.no_target_leg _ (isTargetLegCorrection_one (legVertexOK_of_inner hD hvi)
      (Γ.g.pair t) c' h (by rw [pinv, ht]; exact hut) fun z hz' => ?_)
    rcases hz z (hz'.trans h.symm) with e | e
    exacts [.inl (by rw [e, pinv, ht]; exact hut), .inr (.inr e)]
  have hpa : Γ.g.vtx (Γ.g.pair a) = p := by
    rcases cover (Γ.g.vtx (Γ.g.pair a)) with h | h | h | h
    · exact absurd ((htgt _).2 h) hna
    · exact h
    · rw [h, hqs] at hsa; exact absurd hsa (by simp)
    · exact absurd h (hnv a c hva hcp)
  have hpb : Γ.g.vtx (Γ.g.pair b) = q := by
    rcases cover (Γ.g.vtx (Γ.g.pair b)) with h | h | h | h
    · exact absurd ((htgt _).2 h) hnb
    · rw [h, hps] at hsb; exact absurd hsb (by simp)
    · exact h
    · exact absurd h (hnv b d hvb hdq)
  rw [hpa] at hc hcp hkp
  rw [hpb] at hd hdq hkq
  -- the legs of the target
  have hlegu : ∀ x, Γ.g.vtx (Γ.g.pair x) = u → x = Γ.g.pair a ∨ x = Γ.g.pair b := by
    intro x hx
    rcases hatu _ hx with h | h
    exacts [.inl (by rw [← h, pinv]), .inr (by rw [← h, pinv])]
  -- the counterterm is joined to a current
  obtain ⟨w, f', hw, hpath⟩ := hD.photon_reach v hvi.1
  have hwv : w ≠ v := by rintro rfl; rw [hvi.2] at hw; cases hw
  obtain ⟨a₁, b₁, ⟨-, hb1, e₀, he0, he0'⟩, ha1, hb1'⟩ := exists_boundary_step hpath (· = v) rfl hwv
  have he0v : Γ.g.vtx e₀ = v := he0.trans ha1
  have hcd : Γ.g.pair c ≠ d := by
    intro h
    have hdc : Γ.g.pair d = c := by rw [← h, pinv]
    rcases cover (Γ.g.vtx (Γ.g.pair e₀)) with h' | h' | h' | h'
    · exact hb1 (by rw [← he0', h']; exact hut)
    · rcases hcp _ h' with e | e
      · rw [pinj e, hva] at he0v; exact huv he0v
      · rw [← pinv e₀, e, h, hd] at he0v; exact hvq he0v.symm
    · rcases hdq _ h' with e | e
      · rw [pinj e, hvb] at he0v; exact huv he0v
      · rw [← pinv e₀, e, hdc, hc] at he0v; exact hvp he0v.symm
    · exact hb1' (he0'.symm.trans h')
  have hpc : Γ.g.vtx (Γ.g.pair c) = v := by
    rcases cover (Γ.g.vtx (Γ.g.pair c)) with h | h | h | h
    · rcases hlegu c h with e | e
      · exact absurd e hca
      · rw [e, hpb] at hc; exact absurd hc.symm hpq
    · rcases hcp _ h with e | e
      · rw [pinj e, hva] at hc; exact absurd hc hup
      · exact absurd e (hD.wf.no_external c)
    · rcases hdq _ h with e | e
      · rw [pinj e, hvb] at hc; exact absurd hc hup
      · exact absurd e hcd
    · exact h
  have hpd : Γ.g.vtx (Γ.g.pair d) = v := by
    rcases cover (Γ.g.vtx (Γ.g.pair d)) with h | h | h | h
    · rcases hlegu d h with e | e
      · rw [e, hpa] at hd; exact absurd hd hpq
      · exact absurd e hdb
    · rcases hcp _ h with e | e
      · rw [pinj e, hva] at hd; exact absurd hd huq
      · exact absurd (by rw [← e, pinv]) hcd
    · rcases hdq _ h with e | e
      · rw [pinj e, hvb] at hd; exact absurd hd huq
      · exact absurd e (hD.wf.no_external d)
    · exact h
  obtain ⟨e', gv, -, -, hef, hev, hgv, hkv⟩ :=
    CtGraphs.bivalent_partner hD v f hv' hpow (Γ.g.pair c) (by rw [hpc]; exact hvi.1)
  rw [hpc] at hev hkv
  have hcdne : c ≠ d := by rintro rfl; rw [hc] at hd; exact hpq hd
  have hatv : ∀ z, Γ.g.vtx z = v → z = Γ.g.pair c ∨ z = Γ.g.pair d := by
    have hde : Γ.g.pair d = e' := (hev _ hpd).resolve_left fun h => hcdne (pinj h).symm
    intro z hz
    rw [hde]; exact hev z hz
  have hde : Γ.g.pair d = e' := (hev _ hpd).resolve_left fun h => hcdne (pinj h).symm
  -- species along the line
  have f1 : Γ.g.field (Γ.g.pair c) = Γ.g.field (Γ.g.pair a) := by rw [hD.wf.dual, hcf, dd]
  have f2 : Γ.g.field (Γ.g.pair d) = (Γ.g.field (Γ.g.pair a)).dual := by rw [hde, hef, f1]
  have f3 : Γ.g.field d = Γ.g.field (Γ.g.pair a) := by
    rw [← dd (Γ.g.field d), ← hD.wf.dual, f2, dd]
  have f4 : Γ.g.field (Γ.g.pair b) = (Γ.g.field (Γ.g.pair a)).dual := by rw [← f3, hdf, dd]
  -- flavours
  have hgvf : gv = f := by
    rw [hv] at hkv; rcases hkv with h | h | h <;> cases h; rfl
  have hφ : Γ.g.field (Γ.g.pair a) = .quark f ∨ Γ.g.field (Γ.g.pair a) = .antiquark f := by
    rw [← f1, ← hgvf]; exact hgv
  have hcur : ∀ w g, w ≠ v → (Γ.g.kind w = .current g ∨ Γ.g.kind w = .ctCurrent g 1 ∨
      Γ.g.kind w = .ctQuark g 1) → Γ.g.kind w = .current g := by
    intro w g hw h
    have h0 := hpow w hw
    rcases h with h | h | h
    · exact h
    all_goals rw [h] at h0; simp [VertexKind.gPower] at h0
  have kp : Γ.g.kind p = .current f := by
    have h := hcur p gp hvp.symm hkp
    have : gp = f := by
      rcases hφ with h1 | h1 <;> rcases hgp with h2 | h2 <;> rw [h1] at h2 <;> cases h2 <;> rfl
    rw [h, this]
  have kq : Γ.g.kind q = .current f := by
    have h := hcur q gq hvq.symm hkq
    have : gq = f := by
      rw [f4] at hgq
      rcases hφ with h1 | h1 <;> rcases hgq with h2 | h2 <;> rw [h1] at h2 <;> cases h2 <;> rfl
    rw [h, this]
  -- where the half-edges at the three vertices lead
  have ep : ∀ h, Γ.g.vtx h = p → (Γ.g.field h = Γ.g.field (Γ.g.pair a) ∧ Γ.g.vtx (Γ.g.pair h) = u) ∨
      (Γ.g.field h = (Γ.g.field (Γ.g.pair a)).dual ∧ Γ.g.vtx (Γ.g.pair h) = v) := by
    intro h hh
    rcases hcp h hh with rfl | rfl
    exacts [.inl ⟨rfl, by rw [pinv, hva]⟩, .inr ⟨hcf, hpc⟩]
  have eq : ∀ h, Γ.g.vtx h = q →
      (Γ.g.field h = (Γ.g.field (Γ.g.pair a)).dual ∧ Γ.g.vtx (Γ.g.pair h) = u) ∨
      (Γ.g.field h = Γ.g.field (Γ.g.pair a) ∧ Γ.g.vtx (Γ.g.pair h) = v) := by
    intro h hh
    rcases hdq h hh with rfl | rfl
    exacts [.inl ⟨f4, by rw [pinv, hvb]⟩, .inr ⟨f3, hpd⟩]
  have ev : ∀ h, Γ.g.vtx h = v → (Γ.g.field h = Γ.g.field (Γ.g.pair a) ∧ Γ.g.vtx (Γ.g.pair h) = p) ∨
      (Γ.g.field h = (Γ.g.field (Γ.g.pair a)).dual ∧ Γ.g.vtx (Γ.g.pair h) = q) := by
    intro h hh
    rcases hatv h hh with rfl | rfl
    exacts [.inl ⟨f1, by rw [pinv, hc]⟩, .inr ⟨f2, by rw [pinv, hd]⟩]
  let V : Fin 4 → Fin Γ.g.nV := ![u, p, q, v]
  have hV : Function.Bijective V := by
    refine ⟨fun i j h => ?_, fun w => ?_⟩
    · fin_cases i <;> fin_cases j <;>
        first
        | rfl
        | exact absurd h hup | exact absurd h huq | exact absurd h huv | exact absurd h hpq
        | exact absurd h hvp.symm | exact absurd h hvq.symm
        | exact absurd h.symm hup | exact absurd h.symm huq | exact absurd h.symm huv
        | exact absurd h.symm hpq | exact absurd h hvp | exact absurd h hvq
    · rcases cover w with h | h | h | h
      exacts [⟨0, h.symm⟩, ⟨1, h.symm⟩, ⟨2, h.symm⟩, ⟨3, h.symm⟩]
  have hfin : ∀ anti : Bool,
      Γ.g.field (Γ.g.pair a) = (bif anti then .quark f else .antiquark f) →
      Γ ∈ CtGraphs.labellings (ctStruck f (Γ.side v) anti) := by
    intro anti hf
    rw [hf] at ep eq ev
    refine mem_labellings_of_match (ctStruck_wf f _ anti) hD.wf V hV ?_ ?_ ?_ ?_
    · intro i
      change Fin 4 at i
      fin_cases i
      exacts [hut, kp, kq, hv]
    · intro i
      change Fin 4 at i
      fin_cases i
      exacts [hus, hps, hqs, rfl]
    · intro i hi
      change Fin 4 at i
      fin_cases i
      · exact absurd rfl hi
      all_goals exact ⟨{.quark f, .antiquark f}, rfl, by simp, by simp [ctStruck]⟩
    · intro h₀ h hn hh hfh
      change Fin 8 at h₀
      cases anti <;> fin_cases h₀ <;>
        first
        | exact absurd rfl hn
        | (rcases ep h hh with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;>
            first
            | exact e2
            | (exfalso; rw [hfh] at e1; revert e1; simp [ctStruck, FieldKind.dual]; done))
        | (rcases eq h hh with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;>
            first
            | exact e2
            | (exfalso; rw [hfh] at e1; revert e1; simp [ctStruck, FieldKind.dual]; done))
        | (rcases ev h hh with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;>
            first
            | exact e2
            | (exfalso; rw [hfh] at e1; revert e1; simp [ctStruck, FieldKind.dual]; done))
  rcases hφ with h | h
  · exact ⟨_, true, hfin true h⟩
  · exact ⟨_, false, hfin false h⟩

/-! ### Collinear content of the regions -/

/-- **[P4.h10.a.d12]** The regions of a shape: which of `x`, `y` belong to `A` (the target always
does, the currents never). -/
def OrderTwoShape.contents : OrderTwoShape → List (Bool × Bool)
  | .ladder => [(false, false), (true, false), (false, true), (true, true)]
  | .outer _ _ => [(false, false), (true, false)]
  | .gluonLadder => [(false, false), (true, true)]
  | _ => [(false, false)]

/-- **[P4.h10.a.d12a]** Which vertices are collinear, for the content `(c, d)`. -/
abbrev contentSet (c d : Bool) : Fin 5 → Bool := ![true, false, false, c, d]

/-- **[P4.h10.a.d13]** Consequences of the region clauses for the content `(c, d)`: `A` contains a
vertex joined to the target (`A_connected`), no quark line between `A` and `H` is cut, and there is
at most one per side (`attach_one_quark`). -/
abbrev ContentOK (n : Fin 4 → Fin 5) (J : Bool) (s : Fin 5 → Bool) (c d : Bool) : Prop :=
  ((c = true ∨ d = true) → ∃ i, ((i = 2 ∧ c = true) ∨ (i = 3 ∧ d = true)) ∧ SkelLine n J i 0) ∧
  (∀ (i : Fin 4) (w : Fin 5), contentSet c d i.succ = false → contentSet c d w = true → w ≠ 0 →
    (n i = w ∨ skelPrev n i = w) → s w = s i.succ) ∧
  (∀ i j : Fin 4, contentSet c d i.succ = false → contentSet c d j.succ = false → contentSet c d (n i) = true →
    contentSet c d (skelPrev n j) = true → s i.succ ≠ s j.succ) ∧
  (∀ i j : Fin 4, i ≠ j → contentSet c d i.succ = false → contentSet c d j.succ = false → contentSet c d (n i) = true →
    contentSet c d (n j) = true → s i.succ ≠ s j.succ) ∧
  (∀ i j : Fin 4, i ≠ j → contentSet c d i.succ = false → contentSet c d j.succ = false → contentSet c d (skelPrev n i) = true →
    contentSet c d (skelPrev n j) = true → s i.succ ≠ s j.succ)

set_option synthInstance.maxSize 4000 in
set_option synthInstance.maxHeartbeats 400000 in
/-- **[P4.h10.a.c13]** The contents allowed by [P4.h10.a.d13] are those of [P4.h10.a.d12]. -/
theorem mem_contents_of_contentOK : ∀ S ∈ OrderTwoShape.all, ∀ anti c d : Bool,
    ContentOK (S.next anti) S.joined ![true, true, false, S.sides.1, S.sides.2] c d →
      (c, d) ∈ S.contents := by
  decide +kernel

/-- **[P4.h10.a.c14]** The list [P4.h10.a.d5a] is complete. -/
theorem OrderTwoShape.mem_all (S : OrderTwoShape) : S ∈ OrderTwoShape.all := by
  rcases S with _ | ⟨_ | _, _ | _⟩ | (_ | _ | _) | (_ | _ | _) | ⟨_ | _⟩ | _ | _ <;> decide

/-- **[P4.h10.a.3] Regions of the shapes:** every region of a graph with the skeleton of a shape
consists of the target and one of the listed subsets of `{x, y}`. -/
theorem region_content (hD : Γ.IsDIS) (R : Region Γ) {V : Fin 5 → Fin Γ.g.nV} {F : Fin 4 → Fin nf}
    {S : OrderTwoShape} {anti : Bool}
    (H : HasSkel Γ V F (S.next anti) S.joined ![true, true, false, S.sides.1, S.sides.2]) :
    ∃ c ∈ S.contents, ∀ i, V i ∈ R.A ↔ (![true, false, false, c.1, c.2] : Fin 5 → Bool) i = true := by
  classical
  have pinv := Γ.g.pair_invol
  have hVi := H.bij.injective
  have hT : Γ.g.kind (V 0) = .target := H.kind 0
  have hA0 : V 0 ∈ R.A := R.2.target_mem _ hT
  have hA1 : V 1 ∉ R.A := R.2.current_not_mem _ (F 0) (by rw [H.kind]; rfl)
  have hA2 : V 2 ∉ R.A := R.2.current_not_mem _ (F 1) (by rw [H.kind]; rfl)
  have hkS : ∀ i : Fin 4, Γ.g.kind (V i.succ) ≠ .target := fun i => by
    rw [H.kind]; exact skelKind_succ_ne F i
  have hiff : ∀ i, V i ∈ R.A ↔ (![true, false, false, decide (V 3 ∈ R.A), decide (V 4 ∈ R.A)] :
      Fin 5 → Bool) i = true := by
    intro i
    fin_cases i
    · exact ⟨fun _ => rfl, fun _ => hA0⟩
    · exact ⟨fun h => absurd h hA1, fun h => absurd (show false = true from h) (by decide)⟩
    · exact ⟨fun h => absurd h hA2, fun h => absurd (show false = true from h) (by decide)⟩
    · exact (decide_eq_true_iff (p := V 3 ∈ R.A)).symm
    · exact (decide_eq_true_iff (p := V 4 ∈ R.A)).symm
  have hiff' : ∀ i, (![true, false, false, decide (V 3 ∈ R.A), decide (V 4 ∈ R.A)] :
      Fin 5 → Bool) i = false → V i ∉ R.A := fun i hi h => by
    rw [(hiff i).1 h] at hi; cases hi
  have hq : ∀ i, ∃ h, Γ.g.vtx h = V (Fin.succ i) ∧ Γ.g.field h = .quark (F i) ∧
      Γ.g.vtx (Γ.g.pair h) = V (S.next anti i) := fun i => by
    obtain ⟨sig, hs, -, hp, h1, -⟩ := skel_sig F i
    obtain ⟨h, hv, hf⟩ := exists_halfEdge hD.wf (v := V i.succ) (by rw [H.kind]; exact hs)
      (fun a => by rw [H.kind]; exact hp a) h1
    exact ⟨h, hv, hf, H.quark i h hv hf⟩
  have ha : ∀ i, ∃ h, Γ.g.vtx h = V (Fin.succ i) ∧ Γ.g.field h = .antiquark (F i) ∧
      Γ.g.vtx (Γ.g.pair h) = V (skelPrev (S.next anti) i) := fun i => by
    obtain ⟨sig, hs, -, hp, -, h1, -⟩ := skel_sig F i
    obtain ⟨h, hv, hf⟩ := exists_halfEdge hD.wf (v := V i.succ) (by rw [H.kind]; exact hs)
      (fun a => by rw [H.kind]; exact hp a) h1
    exact ⟨h, hv, hf, H.anti i h hv hf⟩
  have hdq : ∀ e, isQuarkLike (Γ.g.field e) → isQuarkLike (Γ.g.field (Γ.g.pair e)) := by
    intro e he
    rw [hD.wf.dual]
    cases hk : Γ.g.field e <;> rw [hk] at he <;> first | exact trivial | exact he.elim
  have hatt : ∀ i w h, Γ.g.vtx h = V (Fin.succ i) → Γ.g.vtx (Γ.g.pair h) = V w →
      V (Fin.succ i) ∉ R.A → V w ∈ R.A →
      Γ.g.pair h ∈ Γ.attachments R.A (Γ.side (V (Fin.succ i))) := by
    intro i w h h1 h2 h3 h4
    simp only [attachments, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨by rw [h2]; exact h4, by rw [pinv, h1]; exact h3, by rw [pinv, h1]⟩
  have hncut : ∀ i w h, Γ.g.vtx h = V (Fin.succ i) → isQuarkLike (Γ.g.field h) →
      Γ.g.vtx (Γ.g.pair h) = V w → V (Fin.succ i) ∉ R.A → V w ∈ R.A → w ≠ 0 →
      Γ.side (V w) = Γ.side (V (Fin.succ i)) := by
    intro i w h h1 hf h2 h3 h4 hw
    by_contra hs
    obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.2 hw
    exact R.2.attach_not_cut _ _ (hatt i _ h h1 h2 h3 h4) (hdq h hf)
      ⟨by rw [h2]; exact hkS k, by rw [pinv, h1]; exact hkS i, by rw [pinv, h1, h2]; exact hs⟩
  have hone : ∀ i j w w' h h', Γ.g.vtx h = V (Fin.succ i) → Γ.g.vtx h' = V (Fin.succ j) →
      isQuarkLike (Γ.g.field h) → isQuarkLike (Γ.g.field h') → Γ.g.vtx (Γ.g.pair h) = V w →
      Γ.g.vtx (Γ.g.pair h') = V w' → V (Fin.succ i) ∉ R.A → V (Fin.succ j) ∉ R.A →
      V w ∈ R.A → V w' ∈ R.A → Γ.side (V (Fin.succ i)) = Γ.side (V (Fin.succ j)) → h = h' := by
    intro i j w w' h h' h1 h1' hf hf' h2 h2' h3 h3' h4 h4' hs
    have := R.2.attach_one_quark _ _ (hatt i w h h1 h2 h3 h4) _
      (hs ▸ hatt j w' h' h1' h2' h3' h4') (hdq h hf) (hdq h' hf')
    rw [← pinv h, this, pinv]
  refine ⟨(decide (V 3 ∈ R.A), decide (V 4 ∈ R.A)),
    mem_contents_of_contentOK S S.mem_all anti _ _ ⟨?_, ?_, ?_, ?_, ?_⟩, hiff⟩
  · intro hcd
    obtain ⟨z, hz, hz0⟩ : ∃ z, V z ∈ R.A ∧ z ≠ 0 := by
      rcases hcd with h | h
      exacts [⟨3, of_decide_eq_true h, by decide⟩, ⟨4, of_decide_eq_true h, by decide⟩]
    obtain ⟨a, b, ⟨-, hbA, e, he, he'⟩, hab, hb⟩ :=
      exists_boundary_step (R.2.A_connected (V 0) hA0 (V z) hz) (· = V 0) rfl
        (fun h => hz0 (hVi h))
    obtain ⟨j, rfl⟩ := H.bij.surjective b
    have hback : Γ.g.vtx (Γ.g.pair (Γ.g.pair e)) = V 0 := by rw [pinv, he, hab]
    fin_cases j
    · exact absurd rfl hb
    · exact absurd hbA hA1
    · exact absurd hbA hA2
    · exact ⟨2, .inl ⟨rfl, decide_eq_true hbA⟩, H.line hD.wf (i := 2) he' hback⟩
    · exact ⟨3, .inr ⟨rfl, decide_eq_true hbA⟩, H.line hD.wf (i := 3) he' hback⟩
  · intro i w hi hw hw0 hl
    rw [← H.side, ← H.side]
    rcases hl with rfl | rfl
    · obtain ⟨h, h1, h2, h3⟩ := hq i
      exact hncut i _ h h1 (by rw [h2]; trivial) h3 (hiff' _ hi) ((hiff _).2 hw) hw0
    · obtain ⟨h, h1, h2, h3⟩ := ha i
      exact hncut i _ h h1 (by rw [h2]; trivial) h3 (hiff' _ hi) ((hiff _).2 hw) hw0
  · intro i j hi hj hni hnj hs
    rw [← H.side, ← H.side] at hs
    obtain ⟨h, h1, h2, h3⟩ := hq i
    obtain ⟨h', h1', h2', h3'⟩ := ha j
    have := hone i j _ _ h h' h1 h1' (by rw [h2]; trivial) (by rw [h2']; trivial) h3 h3'
      (hiff' _ hi) (hiff' _ hj) ((hiff _).2 hni) ((hiff _).2 hnj) hs
    rw [this, h2'] at h2; cases h2
  · intro i j hij hi hj hni hnj hs
    rw [← H.side, ← H.side] at hs
    obtain ⟨h, h1, h2, h3⟩ := hq i
    obtain ⟨h', h1', h2', h3'⟩ := hq j
    have := hone i j _ _ h h' h1 h1' (by rw [h2]; trivial) (by rw [h2']; trivial) h3 h3'
      (hiff' _ hi) (hiff' _ hj) ((hiff _).2 hni) ((hiff _).2 hnj) hs
    rw [this, h1'] at h1
    exact hij (Fin.succ_injective _ (hVi h1)).symm
  · intro i j hij hi hj hni hnj hs
    rw [← H.side, ← H.side] at hs
    obtain ⟨h, h1, h2, h3⟩ := ha i
    obtain ⟨h', h1', h2', h3'⟩ := ha j
    have := hone i j _ _ h h' h1 h1' (by rw [h2]; trivial) (by rw [h2']; trivial) h3 h3'
      (hiff' _ hi) (hiff' _ hj) ((hiff _).2 hni) ((hiff _).2 hnj) hs
    rw [this, h1'] at h1
    exact hij (Fin.succ_injective _ (hVi h1)).symm

/-- **[P4.h10.a] Classification of the order-two DIS graphs with a region.** An order-two DIS graph
with a region `R` is
* a relabelling of a representative [P4.h10.a.d6], and `A(R)` is the target with one of the subsets
  of the two `qqg` vertices listed in [P4.h10.a.d12]; or
* a relabelling of a current-counterterm triangle [R.15a.3.c1], [R.15a.3.c2] or its antiquark
  version; or
* a relabelling of the struck line with a `ctQuark` insertion [P4.h10.a.d11]. -/
theorem orderTwo_classification (hΓ : Γ ∈ disGraphs nf 2) (R : Region Γ) :
    (∃ (S : OrderTwoShape) (f f' : Fin nf) (anti : Bool),
      Γ ∈ CtGraphs.labellings (S.graph f f' anti) ∧ ∃ V, HasSkel Γ V (S.flav f f') (S.next anti)
        S.joined ![true, true, false, S.sides.1, S.sides.2] ∧ ∃ c ∈ S.contents, ∀ i, V i ∈ R.A ↔
          (![true, false, false, c.1, c.2] : Fin 5 → Bool) i = true) ∨
    (∃ f, Γ ∈ CtGraphs.labellings (CtGraphs.ctCurrentLeft f) ∨
      Γ ∈ CtGraphs.labellings (CtGraphs.ctCurrentRight f) ∨
      Γ ∈ CtGraphs.labellings (CtGraphs.antiCtCurrentLeft f) ∨
      Γ ∈ CtGraphs.labellings (CtGraphs.antiCtCurrentRight f)) ∨
    ∃ f left anti, Γ ∈ CtGraphs.labellings (ctStruck f left anti) := by
  obtain ⟨hD, -⟩ : Γ.IsDIS ∧ Γ.g.gPower = 2 := (Set.Finite.mem_toFinset _).mp hΓ
  rcases orderTwo_vertices hΓ R with ⟨x, y, fx, fy, hxy, hx, hy, cover⟩ | ⟨v, f, hv, hpow⟩
  · obtain ⟨S, f, f', anti, hm, V, H⟩ := mem_labellings_of_region_qqg hD R hxy hx hy cover
    exact .inl ⟨S, f, f', anti, hm, V, H, region_content hD R H⟩
  · have hkeep : Keep Γ := (keep_iff Γ).2 fun s a ha b hb => by
      have hmem : ∀ e, Γ.g.kind (Γ.g.vtx e) = .target ∧ Γ.side (Γ.g.vtx (Γ.g.pair e)) = s →
          e ∈ Γ.targetLegs s := fun e he => by simpa [CutGraph.targetLegs] using he
      exact R.2.target_one_quark s a (hmem a ha.1) b (hmem b hb.1) ha.2 hb.2
    right
    rcases hv with hv | hv
    · exact .inl ⟨f, CtGraphs.mem_labellings_of_ctCurrent hD hkeep v f hv hpow⟩
    · obtain ⟨left, anti, h⟩ := mem_labellings_ctStruck hD hkeep v f hv hpow
      exact .inr ⟨f, left, anti, h⟩

end OrderTwo

end DISFact
