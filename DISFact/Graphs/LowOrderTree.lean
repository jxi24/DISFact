import DISFact.Graphs.LowOrderUV

/-!
# [R.15c.1] graph facts: tree shape at `gPower ≤ 1`

Helpers for [R.15c.1] `dimRegContinuity_lowOrder` (B61, "Progress (agent-r15c1-tree)").
In a DIS cut graph with `gPower ≤ 1` the vertices are the target `T`, the two photon
vertices (two quark-like legs each) and at most one vertex `N` carrying `g_s` (at most three legs).
A circulation (antisymmetric under `pair`, conserved at every vertex) that vanishes on the
target legs is `0`, except on the closed-quark-loop bubble (a photon vertex joined by both its
lines to one vertex). Hence the target rows of every routing have trivial kernel and
[GE.E27g] `hardShape R = .tree` off the bubble.
-/

namespace DISFact

open Finset

variable {nf : ℕ}

/-- **[R.15c.1.h40] Quark-like legs and photon vertices, by kind** [G.7], [G.8], [G.9a]: every
vertex kind other than `pdfOp` and the target has an even number of quark-like legs; all legs of a
photon vertex are quark-like; a photon vertex with at most one power of `g_s` has none. -/
theorem VertexKind.quarkLike_facts (k : VertexKind nf) {sig : Multiset (FieldKind nf)}
    (hsig : k.signature = some sig) (hct : ∀ j, k.ctOrder = some j → 1 ≤ j)
    (hpdf : ∀ a, k ≠ .pdfOp a) :
    sig.countP (fun x => x.quarkLike = true) % 2 = 0 ∧
      (k.photonFlavor.isSome → sig.countP (fun x => x.quarkLike = true) = Multiset.card sig) ∧
      (k.photonFlavor.isSome → k.gPower ≤ 1 → k.gPower = 0) := by
  cases k with
  | pdfOp a => exact absurd rfl (hpdf a)
  | target => simp [VertexKind.signature] at hsig
  | _ =>
    simp only [VertexKind.signature, Option.some.injEq] at hsig
    subst hsig
    simp only [VertexKind.ctOrder, Option.some.injEq, forall_eq'] at hct
    simp only [Multiset.insert_eq_cons, Multiset.countP_cons, ← Multiset.cons_zero,
      Multiset.countP_zero]
    simp [FieldKind.quarkLike, VertexKind.gPower] <;> omega

/-- **[R.15c.1.h41] Quark-likeness is preserved by `dual`** [G.5]. -/
theorem FieldKind.quarkLike_dual (x : FieldKind nf) : x.dual.quarkLike = x.quarkLike := by
  cases x <;> rfl

namespace FGraph

variable {G : FGraph nf}

/-- **[R.15c.1.h42] Quark-like legs through the signature** [G.16]: at a vertex `v` with signature
`sig` (not a `pdfOp` vertex) of a well-formed graph, the number of quark-like half-edges is
`countP quarkLike sig`. -/
theorem card_filter_quarkLike (hwf : G.WellFormed) {v : Fin G.nV} {sig : Multiset (FieldKind nf)}
    (hsig : (G.kind v).signature = some sig) (hpdf : ∀ a, G.kind v ≠ .pdfOp a) :
    ((G.halfEdgesAt v).filter fun h => (G.field h).quarkLike = true).card =
      sig.countP (fun x => x.quarkLike = true) := by
  rcases hwf.signature v sig hsig with h | ⟨a, ha, -⟩
  · rw [← h, Multiset.countP_map, ← Finset.filter_val, Finset.card_val]
  · exact absurd ha (hpdf a)

/-- **[R.15c.1.h43] Closed vertex sets:** in a connected graph, a vertex property preserved along
every propagator and true at one vertex is true at every vertex. -/
theorem forall_of_closed (hwf : G.WellFormed) (W : Fin G.nV → Prop)
    (hW : ∀ h, W (G.vtx h) → W (G.vtx (G.pair h))) {v : Fin G.nV} (hv : W v) (w : Fin G.nV) :
    W w := by
  have key : ∀ w, Relation.ReflTransGen
      (fun a b => ∃ h, G.vtx h = a ∧ G.vtx (G.pair h) = b) v w → W w := by
    intro w hw
    induction hw with
    | refl => exact hv
    | tail _ hbc ih =>
      obtain ⟨h, h1, h2⟩ := hbc
      rw [← h2]
      exact hW h (h1 ▸ ih)
  exact key w (hwf.connected v w)

/-- **[R.15c.1.h44] Closed-quark-loop bubble:** a photon vertex both of whose lines end on one
vertex other than the target (two distinct half-edges `a`, `b` at a photon vertex with partners at
the same non-target vertex; both lines at the target is the cat's-ears chain `T → L → T`, not a
bubble). At `gPower ≤ 1` this is the family "two quark lines from a current to `V`, the gluon of
`V` to the target" (B61). -/
def PhotonBubble (G : FGraph nf) : Prop :=
  ∃ a b : Fin G.nH, a ≠ b ∧ G.vtx a = G.vtx b ∧ (G.kind (G.vtx a)).photonFlavor.isSome ∧
    G.vtx (G.pair a) = G.vtx (G.pair b) ∧ G.kind (G.vtx (G.pair a)) ≠ .target

end FGraph

namespace GE

/-- **[R.15c.1.h45] Circulations at `gPower ≤ 1`:** in a DIS cut graph with `gPower ≤ 1` that is
not a [R.15c.1.h44] bubble, a function on half-edges that is antisymmetric under `pair`, conserved
at every vertex and `0` on the target's half-edges is `0`. (Cases: a line at a photon vertex `P`
whose other line ends elsewhere closes either through the other photon vertex, isolating the
currents, or through the `g_s` vertex, leaving the target one leg against `target_cut`; a tadpole at
the `g_s` vertex contradicts `photon_reach` or the parity of quark-like legs.) -/
theorem circulation_eq_zero_lowOrder {Γ : CutGraph nf} (hdis : Γ.IsDIS) (hk : Γ.g.gPower ≤ 1)
    (hbub : ¬ Γ.g.PhotonBubble) (f : Fin Γ.g.nH → ℚ)
    (hpair : ∀ h, f (Γ.g.pair h) = -f h) (hcons : ∀ v, ∑ h ∈ Γ.g.halfEdgesAt v, f h = 0)
    (htz : ∀ h, Γ.g.kind (Γ.g.vtx h) = .target → f h = 0) : f = 0 := by
  classical
  have hwf := hdis.wf
  have hpdf : ∀ v a, Γ.g.kind v ≠ .pdfOp a := hdis.no_pdfOp
  obtain ⟨T, hT⟩ : ∃ t, Γ.g.kind t = .target := by
    obtain ⟨t, ht⟩ := Finset.card_pos.mp (hdis.one_target ▸ Nat.one_pos)
    exact ⟨t, (Finset.mem_filter.mp ht).2⟩
  have hle1 : ∀ v, (Γ.g.kind v).gPower ≤ 1 := fun v => (Γ.g.gPower_kind_le v).trans hk
  have hone : ∀ x y, 0 < (Γ.g.kind x).gPower → 0 < (Γ.g.kind y).gPower → x = y := by
    intro x y hx hy
    by_contra hxy
    have := two_le_gPower_of_ne hxy hx hy
    omega
  have hmemL : ∀ z v, z ∈ Γ.g.halfEdgesAt v ↔ Γ.g.vtx z = v := fun z v => by
    simp [FGraph.halfEdgesAt]
  -- classification of non-target vertices
  have hcls : ∀ v, Γ.g.kind v ≠ .target →
      ((Γ.g.kind v).photonFlavor.isSome ∧ (Γ.g.halfEdgesAt v).card = 2 ∧
        (Γ.g.kind v).gPower = 0 ∧ ∀ z, Γ.g.vtx z = v → (Γ.g.field z).quarkLike = true) ∨
      (0 < (Γ.g.kind v).gPower ∧ (Γ.g.halfEdgesAt v).card ≤ 3 ∧
        (Γ.g.kind v).photonFlavor = none ∧
        ((Γ.g.halfEdgesAt v).filter (fun h => (Γ.g.field h).quarkLike = true)).card % 2 = 0) := by
    intro v hv
    obtain ⟨sig, hs, -⟩ := VertexKind.signature_card_le _ hv
    have hc : (Γ.g.halfEdgesAt v).card = Multiset.card sig := by
      rcases hwf.signature v sig hs with h | ⟨c, hc, -⟩
      · rw [← h, Multiset.card_map, Finset.card_val]
      · exact absurd hc (hpdf _ c)
    have F := VertexKind.gPower_facts _ hs (hwf.ct_pos _) (hpdf _)
    have Q := VertexKind.quarkLike_facts _ hs (hwf.ct_pos _) (hpdf _)
    have hq := FGraph.card_filter_quarkLike hwf hs (hpdf _)
    by_cases hph : ((Γ.g.kind v).photonFlavor).isSome
    · left
      refine ⟨hph, hc.trans (F.2.1 hph), Q.2.2 hph (hle1 v), fun z hz => ?_⟩
      have heq := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ (Γ.g.halfEdgesAt v))
        (by rw [hq, Q.2.1 hph, hc])
      have : z ∈ (Γ.g.halfEdgesAt v).filter (fun h => (Γ.g.field h).quarkLike = true) := by
        rw [heq]; exact (hmemL z v).mpr hz
      exact (Finset.mem_filter.mp this).2
    · right
      refine ⟨Nat.pos_of_ne_zero fun h0 => hph (F.1 h0), hc ▸ F.2.2 (hle1 v),
        Option.not_isSome_iff_eq_none.mp hph, hq ▸ Q.1⟩
  have hTg : ∀ v, 0 < (Γ.g.kind v).gPower → Γ.g.kind v ≠ .target := by
    intro v hv h; rw [h] at hv; simp [VertexKind.gPower] at hv
  have hNi : ∀ v, 0 < (Γ.g.kind v).gPower → (Γ.g.halfEdgesAt v).card ≤ 3 ∧
      (Γ.g.kind v).photonFlavor = none ∧
      ((Γ.g.halfEdgesAt v).filter (fun h => (Γ.g.field h).quarkLike = true)).card % 2 = 0 := by
    intro v hv
    rcases hcls v (hTg v hv) with h | h
    · omega
    · exact h.2
  have hPi : ∀ v, (Γ.g.kind v).photonFlavor.isSome → (Γ.g.halfEdgesAt v).card = 2 ∧
      (Γ.g.kind v).gPower = 0 ∧ ∀ z, Γ.g.vtx z = v → (Γ.g.field z).quarkLike = true := by
    intro v hv
    have hvT : Γ.g.kind v ≠ .target := by intro h; rw [h] at hv; simp at hv
    rcases hcls v hvT with h | h
    · exact h.2
    · rw [h.2.2.1] at hv; simp at hv
  have hsplit : ∀ v, Γ.g.kind v ≠ .target →
      (Γ.g.kind v).photonFlavor.isSome ∨ 0 < (Γ.g.kind v).gPower := by
    intro v hv
    rcases hcls v hv with h | h
    · exact Or.inl h.1
    · exact Or.inr h.1
  -- photon vertices: at most two
  obtain ⟨-, -, PL, PR, -, -, -, -, -, huniq⟩ := hdis.currents
  have hthree : ∀ x y z, (Γ.g.kind x).photonFlavor.isSome →
      (Γ.g.kind y).photonFlavor.isSome →
      (Γ.g.kind z).photonFlavor.isSome → x ≠ y → z = x ∨ z = y := by
    intro x y z hx hy hz hxy
    have hP : ∀ u, (Γ.g.kind u).photonFlavor.isSome → u = PL ∨ u = PR := fun u hu => by
      obtain ⟨g, hg⟩ := Option.isSome_iff_exists.mp hu
      exact huniq u g hg
    rcases hP x hx with rfl | rfl <;> rcases hP y hy with rfl | rfl <;>
      rcases hP z hz with rfl | rfl <;>
      first | exact Or.inl rfl | exact Or.inr rfl | exact absurd rfl hxy
  have hTnp : ¬ (Γ.g.kind T).photonFlavor.isSome := by rw [hT]; simp
  have hnotT : ∀ v, (Γ.g.kind v).photonFlavor.isSome → v ≠ T := by
    rintro v hv rfl; exact hTnp hv
  -- vertices with two and three legs
  have two : ∀ x : Fin Γ.g.nH, (Γ.g.halfEdgesAt (Γ.g.vtx x)).card = 2 →
      ∃ x', x' ≠ x ∧ Γ.g.vtx x' = Γ.g.vtx x ∧
        ∀ z, Γ.g.vtx z = Γ.g.vtx x → z = x ∨ z = x' := by
    intro x hx
    obtain ⟨a, b, hab, he⟩ := Finset.card_eq_two.mp hx
    have mem : ∀ z, Γ.g.vtx z = Γ.g.vtx x ↔ z = a ∨ z = b := fun z => by
      rw [← hmemL, he]; simp
    rcases (mem x).mp rfl with rfl | rfl
    · exact ⟨b, hab.symm, (mem b).mpr (Or.inr rfl), fun z hz => (mem z).mp hz⟩
    · exact ⟨a, hab, (mem a).mpr (Or.inl rfl), fun z hz => Or.symm ((mem z).mp hz)⟩
  have three : ∀ a b c z : Fin Γ.g.nH, (Γ.g.halfEdgesAt (Γ.g.vtx a)).card ≤ 3 → a ≠ b →
      a ≠ c → b ≠ c → Γ.g.vtx b = Γ.g.vtx a → Γ.g.vtx c = Γ.g.vtx a →
      Γ.g.vtx z = Γ.g.vtx a → z = a ∨ z = b ∨ z = c := by
    intro a b c z hc3 hab hac hbc hb hc hz
    have hsub : ({a, b, c} : Finset _) ⊆ Γ.g.halfEdgesAt (Γ.g.vtx a) := by
      intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rw [hmemL]
      rcases hw with rfl | rfl | rfl
      · rfl
      · exact hb
      · exact hc
    have heq := Finset.eq_of_subset_of_card_le hsub
      (by rw [Finset.card_eq_three.mpr ⟨a, b, c, hab, hac, hbc, rfl⟩]; exact hc3)
    have : z ∈ ({a, b, c} : Finset _) := by rw [heq, hmemL]; exact hz
    simpa using this
  -- no line of a two-leg vertex returns to it
  have noself : ∀ x : Fin Γ.g.nH, (Γ.g.halfEdgesAt (Γ.g.vtx x)).card = 2 →
      Γ.g.kind (Γ.g.vtx x) ≠ .target → Γ.g.vtx (Γ.g.pair x) ≠ Γ.g.vtx x := by
    intro x hx hxT hself
    obtain ⟨x', hne, hv, hall⟩ := two x hx
    have hpx : Γ.g.pair x = x' := by
      rcases hall _ hself with h | h
      · exact absurd h (hwf.no_external x)
      · exact h
    have hiso : ∀ h, Γ.g.vtx h = Γ.g.vtx x → Γ.g.vtx (Γ.g.pair h) = Γ.g.vtx x := by
      intro h hh
      rcases hall h hh with rfl | rfl
      · exact hself
      · rw [← hpx, Γ.g.pair_invol]
    exact hxT (FGraph.eq_of_isolated hwf hiso T ▸ hT)
  have cons2 : ∀ x x', x' ≠ x → Γ.g.vtx x' = Γ.g.vtx x →
      (∀ z, Γ.g.vtx z = Γ.g.vtx x → z = x ∨ z = x') → f x' = -f x := by
    intro x x' hne hv hall
    have hL : Γ.g.halfEdgesAt (Γ.g.vtx x) = {x, x'} := by
      ext z
      rw [hmemL]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      refine ⟨hall z, ?_⟩
      rintro (rfl | rfl)
      · rfl
      · exact hv
    have h := hcons (Γ.g.vtx x)
    rw [hL, Finset.sum_pair hne.symm] at h
    linarith
  have nt : ∀ h, f h ≠ 0 → Γ.g.kind (Γ.g.vtx h) ≠ .target := fun h hh ht => hh (htz h ht)
  have ntp : ∀ h, f h ≠ 0 → f (Γ.g.pair h) ≠ 0 := fun h hh => by
    rw [hpair]; exact neg_ne_zero.mpr hh
  have hPT : ∀ v, (Γ.g.kind v).photonFlavor.isSome → Γ.g.kind v ≠ .target := by
    intro v hv h; rw [h] at hv; simp at hv
  -- the triangle `P – N – P' – P` leaves the target a single leg
  have tri : ∀ x x', x' ≠ x → Γ.g.vtx x' = Γ.g.vtx x →
      (∀ z, Γ.g.vtx z = Γ.g.vtx x → z = x ∨ z = x') →
      (Γ.g.kind (Γ.g.vtx x)).photonFlavor.isSome → f x' ≠ 0 →
      0 < (Γ.g.kind (Γ.g.vtx (Γ.g.pair x))).gPower →
      (Γ.g.kind (Γ.g.vtx (Γ.g.pair x'))).photonFlavor.isSome →
      Γ.g.vtx (Γ.g.pair x') ≠ Γ.g.vtx x → False := by
    intro x x' hne hv hall hP hfx' hN hP' hPP'
    have hy0 : f (Γ.g.pair x') ≠ 0 := ntp x' hfx'
    have hyT := nt _ hy0
    have hP'c := (hPi _ hP').1
    obtain ⟨y', hne', hv', hall'⟩ := two _ hP'c
    have hy'0 : f y' ≠ 0 := by
      rw [cons2 _ y' hne' hv' hall']; exact neg_ne_zero.mpr hy0
    -- the other line at `P'` ends on `N`
    have hB : Γ.g.vtx (Γ.g.pair y') = Γ.g.vtx (Γ.g.pair x) := by
      rcases hsplit _ (nt _ (ntp y' hy'0)) with hBp | hBg
      · exfalso
        rcases hthree _ _ _ hP hP' hBp (fun h => hPP' h.symm) with hBP | hBP'
        · rcases hall _ hBP with h | h
          · have hy'x : y' = Γ.g.pair x := by rw [← h, Γ.g.pair_invol]
            rw [hy'x] at hv'
            have := (hPi _ hP').2.1
            rw [← hv'] at this
            omega
          · exact hne' (by rw [← h, Γ.g.pair_invol])
        · exact noself y' (by rw [hv']; exact hP'c) (by rw [hv']; exact hyT)
            (hBP'.trans hv'.symm)
      · exact hone _ _ hBg hN
    have hxy : Γ.g.pair y' ≠ Γ.g.pair x := by
      intro h
      have : y' = x := by rw [← Γ.g.pair_invol y', h, Γ.g.pair_invol]
      exact hPP' (by rw [← hv', this])
    have bad : ∀ t, Γ.g.vtx t = T → Γ.g.kind (Γ.g.vtx t) ≠ .target → False :=
      fun t ht h => h (ht ▸ hT)
    -- every target leg ends on `N`, on a third leg
    have hTleg : ∀ t, Γ.g.vtx t = T → Γ.g.vtx (Γ.g.pair t) = Γ.g.vtx (Γ.g.pair x) ∧
        Γ.g.pair t ≠ Γ.g.pair x ∧ Γ.g.pair t ≠ Γ.g.pair y' := by
      intro t ht
      have hQT := hwf.no_target_selfloop t (ht ▸ hT)
      have hne1 : Γ.g.pair t ≠ Γ.g.pair x := fun h => by
        have : t = x := by rw [← Γ.g.pair_invol t, h, Γ.g.pair_invol]
        exact bad t ht (by rw [this]; exact hPT _ hP)
      have hne2 : Γ.g.pair t ≠ Γ.g.pair y' := fun h => by
        have : t = y' := by rw [← Γ.g.pair_invol t, h, Γ.g.pair_invol]
        exact bad t ht (by rw [this, hv']; exact hPT _ hP')
      refine ⟨?_, hne1, hne2⟩
      rcases hsplit _ hQT with hQp | hQg
      · exfalso
        rcases hthree _ _ _ hP hP' hQp (fun h => hPP' h.symm) with hQ | hQ
        · rcases hall _ hQ with h | h
          · have : t = Γ.g.pair x := by rw [← h, Γ.g.pair_invol]
            exact bad t ht (by rw [this]; exact hTg _ hN)
          · have : t = Γ.g.pair x' := by rw [← h, Γ.g.pair_invol]
            exact bad t ht (by rw [this]; exact hPT _ hP')
        · rcases hall' _ hQ with h | h
          · have : t = x' := by rw [← Γ.g.pair_invol t, h, Γ.g.pair_invol]
            exact bad t ht (by rw [this, hv]; exact hPT _ hP)
          · have : t = Γ.g.pair y' := by rw [← h, Γ.g.pair_invol]
            exact bad t ht (by rw [this, hB]; exact hTg _ hN)
      · exact hone _ _ hQg hN
    obtain ⟨t1, ht1, hs1⟩ := hdis.target_cut T hT true
    obtain ⟨t2, ht2, hs2⟩ := hdis.target_cut T hT false
    obtain ⟨a1, b1, c1⟩ := hTleg t1 ht1
    obtain ⟨a2, b2, c2⟩ := hTleg t2 ht2
    have hN3 := (hNi _ hN).1
    have e1 := three (Γ.g.pair x) (Γ.g.pair y') (Γ.g.pair t1) (Γ.g.pair t2) hN3 hxy.symm
      b1.symm c1.symm hB a1 a2
    have h21 : Γ.g.pair t2 = Γ.g.pair t1 := by
      rcases e1 with h | h | h
      · exact absurd h b2
      · exact absurd h c2
      · exact h
    have : t2 = t1 := by rw [← Γ.g.pair_invol t2, h21, Γ.g.pair_invol]
    rw [this, hs1] at hs2
    cases hs2
  -- a nonzero line at a photon vertex
  have hPcase : ∀ x, f x ≠ 0 → (Γ.g.kind (Γ.g.vtx x)).photonFlavor.isSome → False := by
    intro x hx hP
    have hc2 := (hPi _ hP).1
    obtain ⟨x', hne, hv, hall⟩ := two x hc2
    have hx'0 : f x' ≠ 0 := by rw [cons2 x x' hne hv hall]; exact neg_ne_zero.mpr hx
    have hxT := hPT _ hP
    have hA := noself x hc2 hxT
    have hA' : Γ.g.vtx (Γ.g.pair x') ≠ Γ.g.vtx x := by
      have := noself x' (by rw [hv]; exact hc2) (by rw [hv]; exact hxT)
      rwa [hv] at this
    have hAA : Γ.g.vtx (Γ.g.pair x) ≠ Γ.g.vtx (Γ.g.pair x') := fun h =>
      hbub ⟨x, x', hne.symm, hv.symm, hP, h, nt _ (ntp x hx)⟩
    rcases hsplit _ (nt _ (ntp x hx)) with h1 | h1 <;>
      rcases hsplit _ (nt _ (ntp x' hx'0)) with h2 | h2
    · rcases hthree _ _ _ hP h1 h2 hA.symm with h | h
      · exact hA' h
      · exact hAA h.symm
    · exact tri x' x hne.symm hv.symm (fun z hz => Or.symm (hall z (hz.trans hv)))
        (by rw [hv]; exact hP) hx h2 h1 (by rw [hv]; exact hA)
    · exact tri x x' hne hv hall hP hx'0 h1 h2 hA'
    · exact hAA (hone _ _ h1 h2)
  funext h0
  by_contra hf0
  have hT0 := nt h0 hf0
  rcases hsplit _ hT0 with h1 | h1
  · exact hPcase h0 hf0 h1
  rcases hsplit _ (nt _ (ntp h0 hf0)) with h2 | h2
  · exact hPcase _ (ntp h0 hf0) h2
  -- a tadpole at the `g_s` vertex `N`
  have hself : Γ.g.vtx (Γ.g.pair h0) = Γ.g.vtx h0 := hone _ _ h2 h1
  obtain ⟨hN3, hNph, hpar⟩ := hNi _ h1
  have hne0 : Γ.g.pair h0 ≠ h0 := hwf.no_external h0
  obtain ⟨e, he, hne1, hne2⟩ :
      ∃ e, Γ.g.vtx e = Γ.g.vtx h0 ∧ e ≠ h0 ∧ e ≠ Γ.g.pair h0 := by
    by_contra hno
    push Not at hno
    have hiso : ∀ h, Γ.g.vtx h = Γ.g.vtx h0 → Γ.g.vtx (Γ.g.pair h) = Γ.g.vtx h0 := by
      intro h hh
      by_cases a : h = h0
      · rw [a]; exact hself
      · rw [hno h hh a, Γ.g.pair_invol]
    exact hT0 (FGraph.eq_of_isolated hwf hiso T ▸ hT)
  have hlegs := three h0 (Γ.g.pair h0) e
  by_cases hQT : Γ.g.kind (Γ.g.vtx (Γ.g.pair e)) = .target
  · -- `N` cannot reach a photon vertex
    obtain ⟨w, g, hw, hreach⟩ := hdis.photon_reach _ hT0
    have key : ∀ w, Relation.ReflTransGen (fun a b => Γ.g.kind a ≠ .target ∧
        Γ.g.kind b ≠ .target ∧ ∃ h, Γ.g.vtx h = a ∧ Γ.g.vtx (Γ.g.pair h) = b)
        (Γ.g.vtx h0) w → w = Γ.g.vtx h0 := by
      intro w hw
      induction hw with
      | refl => rfl
      | tail _ hbc ih =>
        obtain ⟨-, hb, h, hh1, hh2⟩ := hbc
        rw [ih] at hh1
        rcases hlegs h hN3 hne0.symm hne1.symm hne2.symm hself he hh1 with h' | h' | h'
        · rw [← hh2, h']; exact hself
        · rw [← hh2, h', Γ.g.pair_invol]
        · rw [h'] at hh2; rw [hh2] at hQT; exact absurd hQT hb
    rw [key w hreach, hNph] at hw
    simp at hw
  -- `pair e` sits at a photon vertex: an odd number of quark-like legs at `N`
  have hQN : Γ.g.vtx (Γ.g.pair e) ≠ Γ.g.vtx h0 := by
    intro h
    rcases hlegs (Γ.g.pair e) hN3 hne0.symm hne1.symm hne2.symm hself he h with h' | h' | h'
    · exact hne2 (by rw [← h', Γ.g.pair_invol])
    · exact hne1 (by rw [← Γ.g.pair_invol e, h', Γ.g.pair_invol])
    · exact hwf.no_external e h'
  have hQp : (Γ.g.kind (Γ.g.vtx (Γ.g.pair e))).photonFlavor.isSome := by
    rcases hsplit _ hQT with h | h
    · exact h
    · exact absurd (hone _ _ h h1) hQN
  have hqe : (Γ.g.field e).quarkLike = true := by
    have := (hPi _ hQp).2.2 (Γ.g.pair e) rfl
    rwa [hwf.dual, FieldKind.quarkLike_dual] at this
  have hq0 : (Γ.g.field (Γ.g.pair h0)).quarkLike = (Γ.g.field h0).quarkLike := by
    rw [hwf.dual, FieldKind.quarkLike_dual]
  have hL : Γ.g.halfEdgesAt (Γ.g.vtx h0) = {h0, Γ.g.pair h0, e} := by
    ext z
    rw [hmemL]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    refine ⟨hlegs z hN3 hne0.symm hne1.symm hne2.symm hself he, ?_⟩
    rintro (h | h | h) <;> rw [h]
    · exact hself
    · exact he
  rw [hL] at hpar
  cases hq : (Γ.g.field h0).quarkLike
  · have hF : (({h0, Γ.g.pair h0, e} : Finset _).filter
        fun h => (Γ.g.field h).quarkLike = true) = {e} := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨h | h | h, hz⟩
        · rw [h, hq] at hz; exact absurd hz (by decide)
        · rw [h, hq0, hq] at hz; exact absurd hz (by decide)
        · exact h
      · rintro h; exact ⟨Or.inr (Or.inr h), h ▸ hqe⟩
    rw [hF, Finset.card_singleton] at hpar
    omega
  · have hF : (({h0, Γ.g.pair h0, e} : Finset _).filter
        fun h => (Γ.g.field h).quarkLike = true) = {h0, Γ.g.pair h0, e} := by
      rw [Finset.filter_eq_self]
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with h | h | h <;> rw [h]
      · exact hq
      · rw [hq0, hq]
      · exact hqe
    rw [hF, Finset.card_eq_three.mpr ⟨h0, Γ.g.pair h0, e, hne0.symm, hne1.symm, hne2.symm,
      rfl⟩] at hpar
    omega

/-- **[R.15c.1.h46] Trivial kernel of the target rows at `gPower ≤ 1`:** off the [R.15c.1.h44]
bubble, a loop-space vector annihilated by every target half-edge of a routing `R` is `0` (its
half-edge momenta form a circulation vanishing on the target, [R.15c.1.h45]). -/
theorem ker_targetRows_lowOrder {Γ : CutGraph nf} (hdis : Γ.IsDIS) (hk : Γ.g.gPower ≤ 1)
    (hbub : ¬ Γ.g.PhotonBubble) (R : MomentumRouting Γ) (c : Fin Γ.g.loops → ℚ)
    (hc : ∀ h, Γ.g.kind (Γ.g.vtx h) = .target → ∑ k, (R.loopCoeff h k : ℚ) * c k = 0) :
    c = 0 := by
  classical
  have hf := circulation_eq_zero_lowOrder hdis hk hbub
    (fun h => ∑ k, (R.loopCoeff h k : ℚ) * c k)
    (fun h => by simp [R.pair_loop, Finset.sum_neg_distrib])
    (fun v => by
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [← Finset.sum_mul]
      have h0 := congrFun (R.cons_loop v) k
      simp only [Finset.sum_apply, Pi.zero_apply] at h0
      have : (∑ h ∈ Γ.g.halfEdgesAt v, (R.loopCoeff h k : ℚ)) = 0 := by exact_mod_cast h0
      rw [this, zero_mul])
    hc
  funext j
  have := congrFun hf (R.coord j)
  simpa [R.coord_loop, Pi.single_apply] using this

/-- **[R.15c.1.h47] Tree shape at `gPower ≤ 1`:** off the [R.15c.1.h44] bubble, every routing of a
DIS cut graph with `gPower ≤ 1` has [GE.E27g] `hardShape R = .tree` ([R.15c.1.h39],
[R.15c.1.h46]). -/
theorem hardShape_eq_tree_lowOrder {Γ : CutGraph nf} (hdis : Γ.IsDIS) (hk : Γ.g.gPower ≤ 1)
    (hbub : ¬ Γ.g.PhotonBubble) (R : MomentumRouting Γ) : hardShape R = .tree :=
  hardShape_eq_tree_of_ker R (ker_targetRows_lowOrder hdis hk hbub R)

/-- **[R.15c.1.h48] Tree shape for the `k ≤ 1` DIS graphs:** [R.15c.1.h47] for a member of
[G.25] `disGraphs nf k` with `k ≤ 1` that is not a [R.15c.1.h44] bubble. -/
theorem hardShape_eq_tree_of_mem_disGraphs {k : ℕ} (hk : k ≤ 1) {Γ : CutGraph nf}
    (hΓ : Γ ∈ disGraphs nf k) (hbub : ¬ Γ.g.PhotonBubble) (R : MomentumRouting Γ) :
    hardShape R = .tree := by
  simp only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hΓ
  obtain ⟨hdis, hg⟩ := hΓ
  exact hardShape_eq_tree_lowOrder hdis (hg ▸ hk) hbub R

/-- **[R.15c.1.h49] Shape of the bubble at `gPower ≤ 1`:** in a DIS cut graph with `gPower ≤ 1`,
if the two lines `a`, `b` of a photon vertex end on one non-target vertex `N` ([R.15c.1.h44]),
then `N` carries `g_s`, and `N` has a third line `e` that ends on the target: the closed quark loop
`P ⇉ N` with `N`'s other leg attached to the target (B61, the family needing `Tr tᵃ = 0`). -/
theorem photonBubble_shape {Γ : CutGraph nf} (hdis : Γ.IsDIS) (hk : Γ.g.gPower ≤ 1)
    {a b : Fin Γ.g.nH} (hab : a ≠ b) (hv : Γ.g.vtx a = Γ.g.vtx b)
    (hP : (Γ.g.kind (Γ.g.vtx a)).photonFlavor.isSome)
    (hN : Γ.g.vtx (Γ.g.pair a) = Γ.g.vtx (Γ.g.pair b))
    (hNT : Γ.g.kind (Γ.g.vtx (Γ.g.pair a)) ≠ .target) :
    0 < (Γ.g.kind (Γ.g.vtx (Γ.g.pair a))).gPower ∧
      ∃ e, Γ.g.vtx e = Γ.g.vtx (Γ.g.pair a) ∧
      e ≠ Γ.g.pair a ∧ e ≠ Γ.g.pair b ∧ Γ.g.kind (Γ.g.vtx (Γ.g.pair e)) = .target := by
  classical
  have hwf := hdis.wf
  have hpdf : ∀ v a, Γ.g.kind v ≠ .pdfOp a := hdis.no_pdfOp
  obtain ⟨T, hT⟩ : ∃ t, Γ.g.kind t = .target := by
    obtain ⟨t, ht⟩ := Finset.card_pos.mp (hdis.one_target ▸ Nat.one_pos)
    exact ⟨t, (Finset.mem_filter.mp ht).2⟩
  have hle1 : ∀ v, (Γ.g.kind v).gPower ≤ 1 := fun v => (Γ.g.gPower_kind_le v).trans hk
  have hmemL : ∀ z v, z ∈ Γ.g.halfEdgesAt v ↔ Γ.g.vtx z = v := fun z v => by
    simp [FGraph.halfEdgesAt]
  -- facts at a non-target vertex
  have hfacts : ∀ v, Γ.g.kind v ≠ .target → ∃ sig, (Γ.g.kind v).signature = some sig ∧
      (Γ.g.halfEdgesAt v).card = Multiset.card sig := by
    intro v hv
    obtain ⟨sig, hs, -⟩ := VertexKind.signature_card_le _ hv
    refine ⟨sig, hs, ?_⟩
    rcases hwf.signature v sig hs with h | ⟨c, hc, -⟩
    · rw [← h, Multiset.card_map, Finset.card_val]
    · exact absurd hc (hpdf _ c)
  have hPT : Γ.g.kind (Γ.g.vtx a) ≠ .target := by
    intro h; rw [h] at hP; simp at hP
  obtain ⟨sigP, hsP, hcP⟩ := hfacts _ hPT
  have FP := VertexKind.gPower_facts _ hsP (hwf.ct_pos _) (hpdf _)
  have QP := VertexKind.quarkLike_facts _ hsP (hwf.ct_pos _) (hpdf _)
  have hpb : Γ.g.pair a ≠ Γ.g.pair b := fun h => hab (by
    rw [← Γ.g.pair_invol a, h, Γ.g.pair_invol])
  -- the legs at `P`
  have hlegP : Γ.g.halfEdgesAt (Γ.g.vtx a) = {a, b} := by
    symm
    refine Finset.eq_of_subset_of_card_le (fun z hz => ?_) ?_
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rw [hmemL]; rcases hz with rfl | rfl
      · rfl
      · exact hv.symm
    · rw [hcP, FP.2.1 hP, Finset.card_pair hab]
  have hatP : ∀ z, Γ.g.vtx z = Γ.g.vtx a → z = a ∨ z = b := fun z hz => by
    have : z ∈ ({a, b} : Finset _) := by rw [← hlegP, hmemL]; exact hz
    simpa using this
  -- a third leg at `N`
  obtain ⟨e, he, hea, heb⟩ :
      ∃ e, Γ.g.vtx e = Γ.g.vtx (Γ.g.pair a) ∧ e ≠ Γ.g.pair a ∧ e ≠ Γ.g.pair b := by
    by_contra hno
    push Not at hno
    have hW := FGraph.forall_of_closed hwf
      (fun v => v = Γ.g.vtx a ∨ v = Γ.g.vtx (Γ.g.pair a)) (fun h hh => by
        rcases hh with hh | hh
        · right
          rcases hatP h hh with rfl | rfl
          · rfl
          · exact hN.symm
        · left
          by_cases h1 : h = Γ.g.pair a
          · rw [h1, Γ.g.pair_invol]
          · rw [hno h hh h1, Γ.g.pair_invol]; exact hv.symm) (Or.inl rfl) T
    rcases hW with h | h
    · exact hPT (h ▸ hT)
    · exact hNT (h ▸ hT)
  obtain ⟨sigN, hsN, hcN⟩ := hfacts _ hNT
  have FN := VertexKind.gPower_facts _ hsN (hwf.ct_pos _) (hpdf _)
  have QN := VertexKind.quarkLike_facts _ hsN (hwf.ct_pos _) (hpdf _)
  have hsub3 : ({Γ.g.pair a, Γ.g.pair b, e} : Finset _) ⊆
      Γ.g.halfEdgesAt (Γ.g.vtx (Γ.g.pair a)) := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rw [hmemL]; rcases hz with rfl | rfl | rfl
    · rfl
    · exact hN.symm
    · exact he
  have hc3 : ({Γ.g.pair a, Γ.g.pair b, e} : Finset _).card = 3 :=
    Finset.card_eq_three.mpr ⟨_, _, _, hpb, hea.symm, heb.symm, rfl⟩
  have hgN : 0 < (Γ.g.kind (Γ.g.vtx (Γ.g.pair a))).gPower := by
    by_contra h0
    have := (Finset.card_le_card hsub3).trans_eq (hcN.trans (FN.2.1 (FN.1 (by omega))))
    omega
  refine ⟨hgN, e, he, hea, heb, ?_⟩
  have hlegN : Γ.g.halfEdgesAt (Γ.g.vtx (Γ.g.pair a)) = {Γ.g.pair a, Γ.g.pair b, e} :=
    (Finset.eq_of_subset_of_card_le hsub3 (by rw [hc3, hcN]; exact FN.2.2 (hle1 _))).symm
  by_contra hQT
  obtain ⟨sigQ, hsQ, hcQ⟩ := hfacts _ hQT
  have FQ := VertexKind.gPower_facts _ hsQ (hwf.ct_pos _) (hpdf _)
  -- photon legs are quark-like
  have hqP : ∀ v, (Γ.g.kind v).photonFlavor.isSome → ∀ z, Γ.g.vtx z = v →
      (Γ.g.field z).quarkLike = true := by
    intro v hv z hz
    have hvT : Γ.g.kind v ≠ .target := by intro h; rw [h] at hv; simp at hv
    obtain ⟨sig, hs, hc⟩ := hfacts _ hvT
    have Q := VertexKind.quarkLike_facts _ hs (hwf.ct_pos _) (hpdf _)
    have F := VertexKind.gPower_facts _ hs (hwf.ct_pos _) (hpdf _)
    have heq := Finset.eq_of_subset_of_card_le (Finset.filter_subset
      (fun h => (Γ.g.field h).quarkLike = true) (Γ.g.halfEdgesAt v))
      (by rw [FGraph.card_filter_quarkLike hwf hs (hpdf _), Q.2.1 hv, hc])
    have : z ∈ (Γ.g.halfEdgesAt v).filter (fun h => (Γ.g.field h).quarkLike = true) := by
      rw [heq, hmemL]; exact hz
    exact (Finset.mem_filter.mp this).2
  have hdq : ∀ z, (Γ.g.field z).quarkLike = true →
      (Γ.g.field (Γ.g.pair z)).quarkLike = true :=
    fun z hz => by rw [hwf.dual, FieldKind.quarkLike_dual]; exact hz
  by_cases hQg : 0 < (Γ.g.kind (Γ.g.vtx (Γ.g.pair e))).gPower
  · -- `pair e` at a `g_s` vertex: it is `N` (one such vertex), so `e` returns to `N`
    have hQN : Γ.g.vtx (Γ.g.pair e) = Γ.g.vtx (Γ.g.pair a) := by
      by_contra hne
      have := GE.two_le_gPower_of_ne hne hQg hgN
      omega
    have : Γ.g.pair e ∈ ({Γ.g.pair a, Γ.g.pair b, e} : Finset _) := by
      rw [← hlegN, hmemL]; exact hQN
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with h | h | h
    · have : e = a := by rw [← Γ.g.pair_invol e, h, Γ.g.pair_invol]
      rw [this] at he
      have := FP.1
      have hP0 := QP.2.2 hP (hle1 _)
      rw [he] at hP0; omega
    · have : e = b := by rw [← Γ.g.pair_invol e, h, Γ.g.pair_invol]
      rw [this, ← hv] at he
      have hP0 := QP.2.2 hP (hle1 _)
      rw [he] at hP0; omega
    · exact hwf.no_external e h
  · have hQp := FQ.1 (by omega)
    by_cases hQP : Γ.g.vtx (Γ.g.pair e) = Γ.g.vtx a
    · rcases hatP _ hQP with h | h
      · exact hea (by rw [← h, Γ.g.pair_invol])
      · exact heb (by rw [← h, Γ.g.pair_invol])
    · -- three quark-like legs at `N`
      have hq3 : ((Γ.g.halfEdgesAt (Γ.g.vtx (Γ.g.pair a))).filter
          fun h => (Γ.g.field h).quarkLike = true) = {Γ.g.pair a, Γ.g.pair b, e} := by
        rw [hlegN, Finset.filter_eq_self]
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with h | h | h <;> rw [h]
        · exact hdq _ (hqP _ hP a rfl)
        · exact hdq _ (hqP _ hP b hv.symm)
        · have := hdq _ (hqP _ hQp (Γ.g.pair e) rfl)
          rwa [Γ.g.pair_invol] at this
      have := QN.1
      rw [← FGraph.card_filter_quarkLike hwf hsN (hpdf _), hq3, hc3] at this
      omega

end GE

end DISFact
