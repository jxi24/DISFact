import DISFact.Assembly.UVCatEarsOrdinaryClassify
import DISFact.Assembly.UVCatEarsOrdinaryLabel
import DISFact.Assembly.UVCancelCatEarsClassify

/-!
# [R.15a.3.E.h2j] Ordinary classification at `k = 2`: vertex entries on the gluon line (N1) (B67)

A graph of `disGraphs nf 2` without counterterm vertex that fails [R.15a.3.keep], whose gluon legs
form the line `w₁`–`w₂` and which has a vertex entry, is a labelling of `catEarsVertexLeftFG f g`
or `catEarsVertexRightFG f g` ([R.15a.3.E.h2j16], [R.15a.3.E.h2j18], [R.15a.3.E.h2j21a/g]).
-/

namespace DISFact.CtGraphs

variable {nf : ℕ}

/-- **[R.15a.3.E.h2j23] The triangle of a vertex entry, with sides** (B67, h2j; [R.15a.3.E.h2j16]
plus the sides of [R.15a.3.p3.h7i]): the triangle `c`–`w₁`–`w₂` of [R.15a.3.E.h2j16], and both
`qqg` vertices lie on the side of `c` (the loop lines `c₁x₁`, `c₂x₂` are uncut). -/
theorem GE.vertex_triangle_sides_of_pair {Γ : CutGraph nf} (hΓ : Γ ∈ disGraphs nf 2)
    (hct : ∀ v, (Γ.g.kind v).ctOrder = none) (R : GE.MomentumRouting Γ)
    {e : GE.UVSub Γ} (he : e ∈ GE.uvSubsOf R) (hk : e.kind = .vertex) {w₁ w₂ : Fin Γ.g.nV}
    (h12 : w₁ ≠ w₂) (hw₁ : 0 < (Γ.g.kind w₁).gPower) (hw₂ : 0 < (Γ.g.kind w₂).gPower)
    (hall : ∀ w, (Γ.g.kind w).gPower ≠ 0 → w = w₁ ∨ w = w₂) {γ₁ γ₂ : Fin Γ.g.nH}
    (hγ₁ : Γ.g.vtx γ₁ = w₁) (hγ₁f : Γ.g.field γ₁ = .gluon)
    (hγ₂ : Γ.g.vtx γ₂ = w₂) (hγ₂f : Γ.g.field γ₂ = .gluon)
    (hγ : Γ.g.pair γ₁ = γ₂)
    (hoff : e.kind = .vertex → R.loopCoeff γ₁ e.loop = 0 → R.loopCoeff γ₂ e.loop = 0 → False) :
    ∃ c gc c₁ c₂ x₁ x₂, Γ.g.kind c = .current gc ∧ Γ.g.vtx c₁ = c ∧ Γ.g.vtx c₂ = c ∧
      c₁ ≠ c₂ ∧ Γ.g.vtx x₁ = w₁ ∧ Γ.g.vtx x₂ = w₂ ∧ Γ.g.pair c₁ = x₁ ∧ Γ.g.pair c₂ = x₂ ∧
      x₁ ≠ γ₁ ∧ x₂ ≠ γ₂ ∧ Γ.side w₁ = Γ.side c ∧ Γ.side w₂ = Γ.side c := by
  classical
  have hD : Γ.IsDIS := by
    simp only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hΓ; exact hΓ.1
  have hwf := hD.wf
  have hpγ : Γ.g.pair γ₂ = γ₁ := by rw [← hγ, Γ.g.pair_invol]
  obtain ⟨hγ₁e, hγ₂e⟩ :=
    GE.gluon_loop_of_entry_of_pair hΓ hct R he h12 hw₁ hw₂ hall hγ₁ hγ₁f hγ₂ hγ₂f hγ hoff
  have hpe : ∀ h, R.loopCoeff h e.loop ≠ 0 → R.loopCoeff (Γ.g.pair h) e.loop ≠ 0 :=
    fun h hh => by rw [R.pair_loop, Pi.neg_apply, neg_ne_zero]; exact hh
  have hA : ∀ w γ, 0 < (Γ.g.kind w).gPower → Γ.g.vtx γ = w → R.loopCoeff γ e.loop ≠ 0 →
      ∃ x, x ≠ γ ∧ Γ.g.vtx x = w ∧
        (Γ.g.halfEdgesAt w).filter (fun x => R.loopCoeff x e.loop ≠ 0) = {γ, x} := by
    intro w γ hw hγw hγe
    have hc2 := GE.card_loopLegs_gVertex_two hΓ R he w hw
    have hmem : γ ∈ (Γ.g.halfEdgesAt w).filter fun x => R.loopCoeff x e.loop ≠ 0 := by
      simp [FGraph.halfEdgesAt, hγw, hγe]
    obtain ⟨a, b, hab, hAB⟩ := Finset.card_eq_two.mp hc2
    have hb : b ∈ (Γ.g.halfEdgesAt w).filter fun x => R.loopCoeff x e.loop ≠ 0 := by
      rw [hAB]; simp
    have ha : a ∈ (Γ.g.halfEdgesAt w).filter fun x => R.loopCoeff x e.loop ≠ 0 := by
      rw [hAB]; simp
    simp only [Finset.mem_filter, FGraph.halfEdgesAt, Finset.mem_univ, true_and] at ha hb
    rw [hAB] at hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h | h
    · exact ⟨b, fun h' => hab (h.symm.trans h'.symm), hb.1, by rw [hAB, h]⟩
    · exact ⟨a, fun h' => hab (h'.trans h), ha.1, by rw [hAB, h, Finset.pair_comm]⟩
  obtain ⟨x₁, hx₁γ, hx₁w, hA₁⟩ := hA w₁ γ₁ hw₁ hγ₁ hγ₁e
  obtain ⟨x₂, hx₂γ, hx₂w, hA₂⟩ := hA w₂ γ₂ hw₂ hγ₂ hγ₂e
  obtain ⟨⟨g₁, hg₁⟩, ⟨g₂, hg₂⟩⟩ := GE.qqg_of_entry hΓ hct R he h12 hw₁ hw₂ hall
  obtain ⟨c, gc, hc, hat⟩ := (GE.entry_loopLegs_at hΓ hct R he h12 hw₁ hw₂ hall).2 hk
  obtain ⟨-, -, x, hx, gx, hxg⟩ := (GE.uvSubsOf_card_loopLegs hwf R he).resolve_left
    (fun ⟨hv, _⟩ => absurd (hk.symm.trans hv) (by decide))
  have hwpf : ∀ w, (w = w₁ ∨ w = w₂) → (Γ.g.kind w).photonFlavor = none := by
    intro w hw
    rcases hw with h | h <;> rw [h] <;> simp [hg₁, hg₂, VertexKind.photonFlavor]
  have hxc : Γ.g.vtx x = c := by
    rcases hat x hx with h | h | h
    · rw [hwpf _ (.inl h)] at hxg; cases hxg
    · rw [hwpf _ (.inr h)] at hxg; cases hxg
    · exact h
  have hct' : Γ.g.kind c ≠ .target := by rw [hc]; simp
  have hcw₁ : c ≠ w₁ := fun h => by rw [h, hg₁] at hc; cases hc
  have hcw₂ : c ≠ w₂ := fun h => by rw [h, hg₂] at hc; cases hc
  obtain ⟨hc2, -⟩ := GE.current_legs hD hc
  obtain ⟨x', hx'x, hx'c, hHc, hvx'⟩ := GE.exists_other_of_card_two R hc2 hxc
  have hx'e : R.loopCoeff x' e.loop ≠ 0 := by
    rw [hvx', Pi.neg_apply, neg_ne_zero]; exact hx
  have hto : ∀ h, Γ.g.vtx h = c → R.loopCoeff h e.loop ≠ 0 →
      Γ.g.pair h = x₁ ∨ Γ.g.pair h = x₂ := fun h hh hhe => by
    have hp := hpe h hhe
    rcases hat _ hp with h' | h' | h'
    · have hm : Γ.g.pair h ∈ (Γ.g.halfEdgesAt w₁).filter
          fun x => R.loopCoeff x e.loop ≠ 0 := by
        simp [FGraph.halfEdgesAt, h', hp]
      rw [hA₁] at hm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h'' | h''
      · exfalso
        have : h = γ₂ := by rw [← Γ.g.pair_invol h, h'', hγ]
        exact hcw₂ (by rw [← hh, this, hγ₂])
      · exact .inl h''
    · have hm : Γ.g.pair h ∈ (Γ.g.halfEdgesAt w₂).filter
          fun x => R.loopCoeff x e.loop ≠ 0 := by
        simp [FGraph.halfEdgesAt, h', hp]
      rw [hA₂] at hm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h'' | h''
      · exfalso
        have : h = γ₁ := by rw [← Γ.g.pair_invol h, h'', hpγ]
        exact hcw₁ (by rw [← hh, this, hγ₁])
      · exact .inr h''
    · exfalso
      rcases hHc h hh with rfl | rfl
      · exact GE.pair_vtx_ne_of_two hD hct' hHc hxc hx'c h'
      · exact GE.pair_vtx_ne_of_two hD hct' (fun k hk => (hHc k hk).symm) hx'c hxc h'
  have hne : Γ.g.pair x ≠ Γ.g.pair x' := fun h =>
    hx'x (by rw [← Γ.g.pair_invol x', ← h, Γ.g.pair_invol])
  rcases hto x hxc hx with h1 | h1 <;> rcases hto x' hx'c hx'e with h2 | h2
  · exact absurd (h1.trans h2.symm) hne
  · have s₁ := GE.uvSubsOf_loop_side_eq hwf R he hx
    have s₂ := GE.uvSubsOf_loop_side_eq hwf R he hx'e
    rw [hxc, h1, hx₁w] at s₁
    rw [hx'c, h2, hx₂w] at s₂
    exact ⟨c, gc, x, x', x₁, x₂, hc, hxc, hx'c, hx'x.symm, hx₁w, hx₂w, h1, h2, hx₁γ, hx₂γ,
      s₁.symm, s₂.symm⟩
  · have s₁ := GE.uvSubsOf_loop_side_eq hwf R he hx'e
    have s₂ := GE.uvSubsOf_loop_side_eq hwf R he hx
    rw [hx'c, h2, hx₁w] at s₁
    rw [hxc, h1, hx₂w] at s₂
    exact ⟨c, gc, x', x, x₁, x₂, hc, hx'c, hxc, hx'x, hx₁w, hx₂w, h2, h1, hx₁γ, hx₂γ,
      s₁.symm, s₂.symm⟩
  · exact absurd (h1.trans h2.symm) hne

/-- **[R.15a.3.E.h2j24] Half-edge count from five covering vertices** (B67, h2j step 4): `nH` is
the sum of the degrees of five distinct vertices covering the graph. -/
theorem nH_eq_sum_five {Γ : CutGraph nf} {u p q w₁ w₂ : Fin Γ.g.nV}
    (hup : u ≠ p) (huq : u ≠ q) (hpq : p ≠ q) (h1u : w₁ ≠ u) (h1p : w₁ ≠ p) (h1q : w₁ ≠ q)
    (h2u : w₂ ≠ u) (h2p : w₂ ≠ p) (h2q : w₂ ≠ q) (h12 : w₁ ≠ w₂)
    (cover : ∀ v, v = u ∨ v = p ∨ v = q ∨ v = w₁ ∨ v = w₂) :
    Γ.g.nH = (Γ.g.halfEdgesAt u).card + (Γ.g.halfEdgesAt p).card + (Γ.g.halfEdgesAt q).card +
      (Γ.g.halfEdgesAt w₁).card + (Γ.g.halfEdgesAt w₂).card := by
  have hc := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin Γ.g.nH)))
    (t := ({u, p, q, w₁, w₂} : Finset (Fin Γ.g.nV))) (f := Γ.g.vtx) (fun h _ => by
      rcases cover (Γ.g.vtx h) with e | e | e | e | e <;> simp [e])
  rw [Finset.card_univ, Fintype.card_fin] at hc
  refine hc.trans ?_
  rw [Finset.sum_insert (by simp [hup, huq, h1u.symm, h2u.symm]),
    Finset.sum_insert (by simp [hpq, h1p.symm, h2p.symm]),
    Finset.sum_insert (by simp [h1q.symm, h2q.symm]), Finset.sum_pair h12]
  simp only [FGraph.halfEdgesAt, add_assoc]

/-- **[R.15a.3.E.h2j25] An ordinary vertex entry from its oriented triangle** (B67, h2j step 2):
with the triangle `c`–`w₁`–`w₂` (lines `c₁x₁`, `c₂x₂`, gluon `γ₁γ₂`, `c₁` the antiquark leg of
`c`), both `qqg` vertices on the side of `c` and `¬ Keep`, the third legs of `w₁`, `w₂` and both
legs of the other current `c'` end at the target ([R.15a.3.E.h2h1]: three target legs, all far
ends among these four), and `Γ` is a labelling of `catEarsVertexLeftFG gc gc'` (`c` on the target
side) or `catEarsVertexRightFG gc gc'`. -/
theorem GE.catEarsVertex_inner {Γ : CutGraph nf} (hD : Γ.IsDIS) (hkeep : ¬ Keep Γ)
    (R : GE.MomentumRouting Γ)
    {u c c' w₁ w₂ : Fin Γ.g.nV} {gc gc' g₁ g₂ : Fin nf}
    (huc : u ≠ c) (huc' : u ≠ c') (hcc' : c ≠ c') (h1u : w₁ ≠ u) (h1c : w₁ ≠ c) (h1c' : w₁ ≠ c')
    (h2u : w₂ ≠ u) (h2c : w₂ ≠ c) (h2c' : w₂ ≠ c') (h12 : w₁ ≠ w₂)
    (cover : ∀ v, v = u ∨ v = c ∨ v = c' ∨ v = w₁ ∨ v = w₂)
    (ku : Γ.g.kind u = .target) (kc : Γ.g.kind c = .current gc)
    (kc' : Γ.g.kind c' = .current gc') (k₁ : Γ.g.kind w₁ = .qqg g₁) (k₂ : Γ.g.kind w₂ = .qqg g₂)
    (su : Γ.side u = true) (sw₁ : Γ.side w₁ = Γ.side c) (sw₂ : Γ.side w₂ = Γ.side c)
    (hs : Γ.side c ≠ Γ.side c') {γ₁ γ₂ c₁ c₂ x₁ x₂ : Fin Γ.g.nH}
    (hγ₁ : Γ.g.vtx γ₁ = w₁) (fγ₁ : Γ.g.field γ₁ = .gluon) (hγ₂ : Γ.g.vtx γ₂ = w₂)
    (fγ₂ : Γ.g.field γ₂ = .gluon) (hγ : Γ.g.pair γ₁ = γ₂)
    (hc₁ : Γ.g.vtx c₁ = c) (hc₂ : Γ.g.vtx c₂ = c) (hc : c₁ ≠ c₂)
    (hx₁ : Γ.g.vtx x₁ = w₁) (hx₂ : Γ.g.vtx x₂ = w₂) (pc₁ : Γ.g.pair c₁ = x₁)
    (pc₂ : Γ.g.pair c₂ = x₂) (xγ₁ : x₁ ≠ γ₁) (xγ₂ : x₂ ≠ γ₂)
    (fc₁ : Γ.g.field c₁ = .antiquark gc) (fc₂ : Γ.g.field c₂ = .quark gc) :
    ∃ f g, Γ ∈ labellings (catEarsVertexLeftFG f g) ∨ Γ ∈ labellings (catEarsVertexRightFG f g) := by
  classical
  have pinv := Γ.g.pair_invol
  have hwf := hD.wf
  have hpγ : Γ.g.pair γ₂ = γ₁ := by rw [← hγ, pinv]
  have hxc₁ : Γ.g.pair x₁ = c₁ := by rw [← pc₁, pinv]
  have hxc₂ : Γ.g.pair x₂ = c₂ := by rw [← pc₂, pinv]
  obtain ⟨y₁, hy₁, yγ₁, yx₁, hW₁⟩ := GE.qqg_third_leg hD R k₁ hγ₁ hx₁ xγ₁
  obtain ⟨y₂, hy₂, yγ₂, yx₂, hW₂⟩ := GE.qqg_third_leg hD R k₂ hγ₂ hx₂ xγ₂
  have hcl := (GE.current_pair_fields hD kc hc₁ hc₂ hc).1
  obtain ⟨d₁, d₂, hdne, hdeq⟩ := Finset.card_eq_two.mp (GE.current_legs hD kc').1
  have hmem : ∀ h, h ∈ Γ.g.halfEdgesAt c' ↔ Γ.g.vtx h = c' := fun h => by
    simp only [FGraph.halfEdgesAt, Finset.mem_filter, Finset.mem_univ, true_and]
  have hd₁ : Γ.g.vtx d₁ = c' := (hmem d₁).1 (by rw [hdeq]; simp)
  have hd₂ : Γ.g.vtx d₂ = c' := (hmem d₂).1 (by rw [hdeq]; simp)
  obtain ⟨hdl, hdf⟩ := GE.current_pair_fields hD kc' hd₁ hd₂ hdne
  -- fields and flavors
  have fx₁ : Γ.g.field x₁ = .quark gc := by rw [← pc₁, hwf.dual, fc₁]; rfl
  have fx₂ : Γ.g.field x₂ = .antiquark gc := by rw [← pc₂, hwf.dual, fc₂]; rfl
  have eg₁ : g₁ = gc := by
    rcases GE.qqg_leg_cases hD k₁ hx₁ with h | h | h <;> rw [fx₁] at h <;>
      first | exact (FieldKind.quark.inj h).symm | cases h
  have eg₂ : g₂ = gc := by
    rcases GE.qqg_leg_cases hD k₂ hx₂ with h | h | h <;> rw [fx₂] at h <;>
      first | exact (FieldKind.antiquark.inj h).symm | cases h
  rw [eg₁] at k₁
  rw [eg₂] at k₂
  have fy₁ : Γ.g.field y₁ = .antiquark gc := by
    rcases GE.qqg_pair_fields hD k₁ hγ₁ fγ₁ hx₁ hy₁ xγ₁ yγ₁ (Ne.symm yx₁) with ⟨-, h⟩ | ⟨h, -⟩
    · exact h
    · rw [fx₁] at h; cases h
  have fy₂ : Γ.g.field y₂ = .quark gc := by
    rcases GE.qqg_pair_fields hD k₂ hγ₂ fγ₂ hx₂ hy₂ xγ₂ yγ₂ (Ne.symm yx₂) with ⟨h, -⟩ | ⟨-, h⟩
    · rw [fx₂] at h; cases h
    · exact h
  -- the four free legs
  obtain ⟨F, hFd⟩ : ∃ F : Finset (Fin Γ.g.nH), F = {y₁, y₂, d₁, d₂} := ⟨_, rfl⟩
  have hN : ∀ h, Γ.g.vtx h ≠ u → h ∈ F ∨ (Γ.g.pair h ∉ F ∧ Γ.g.vtx (Γ.g.pair h) ≠ u) := by
    intro h hu
    rcases cover (Γ.g.vtx h) with e | e | e | e | e
    · exact absurd e hu
    · rcases hcl h e with e' | e' <;> rw [e'] <;> right
      · rw [pc₁]; exact ⟨(by rw [hFd]; simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; refine ⟨?_, ?_, ?_, ?_⟩ <;> (intro e0; have e1 := congrArg Γ.g.vtx e0; simp only [hx₁, hx₂, hy₁, hy₂, hγ₁, hγ₂, hc₁, hc₂, hd₁, hd₂, h12, Ne.symm h12, h1c, Ne.symm h1c, h2c, Ne.symm h2c, h1c', Ne.symm h1c', h2c', Ne.symm h2c', hcc', Ne.symm hcc', h1u, Ne.symm h1u, h2u, Ne.symm h2u, huc, Ne.symm huc, huc', Ne.symm huc'] at e1 <;> first | exact yx₁ e0 | exact yx₁ e0.symm | exact yγ₁ e0 | exact yγ₁ e0.symm | exact yx₂ e0 | exact yx₂ e0.symm | exact yγ₂ e0 | exact yγ₂ e0.symm | exact xγ₁ e0 | exact xγ₁ e0.symm | exact xγ₂ e0 | exact xγ₂ e0.symm | exact hc e0 | exact hc e0.symm | exact hdne e0 | exact hdne e0.symm)), by rw [hx₁]; exact h1u⟩
      · rw [pc₂]; exact ⟨(by rw [hFd]; simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; refine ⟨?_, ?_, ?_, ?_⟩ <;> (intro e0; have e1 := congrArg Γ.g.vtx e0; simp only [hx₁, hx₂, hy₁, hy₂, hγ₁, hγ₂, hc₁, hc₂, hd₁, hd₂, h12, Ne.symm h12, h1c, Ne.symm h1c, h2c, Ne.symm h2c, h1c', Ne.symm h1c', h2c', Ne.symm h2c', hcc', Ne.symm hcc', h1u, Ne.symm h1u, h2u, Ne.symm h2u, huc, Ne.symm huc, huc', Ne.symm huc'] at e1 <;> first | exact yx₁ e0 | exact yx₁ e0.symm | exact yγ₁ e0 | exact yγ₁ e0.symm | exact yx₂ e0 | exact yx₂ e0.symm | exact yγ₂ e0 | exact yγ₂ e0.symm | exact xγ₁ e0 | exact xγ₁ e0.symm | exact xγ₂ e0 | exact xγ₂ e0.symm | exact hc e0 | exact hc e0.symm | exact hdne e0 | exact hdne e0.symm)), by rw [hx₂]; exact h2u⟩
    · left; rcases hdl h e with e' | e' <;> rw [e', hFd] <;> simp
    · rcases hW₁ h e with e' | e' | e' <;> rw [e']
      · right; rw [hγ]; exact ⟨(by rw [hFd]; simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; refine ⟨?_, ?_, ?_, ?_⟩ <;> (intro e0; have e1 := congrArg Γ.g.vtx e0; simp only [hx₁, hx₂, hy₁, hy₂, hγ₁, hγ₂, hc₁, hc₂, hd₁, hd₂, h12, Ne.symm h12, h1c, Ne.symm h1c, h2c, Ne.symm h2c, h1c', Ne.symm h1c', h2c', Ne.symm h2c', hcc', Ne.symm hcc', h1u, Ne.symm h1u, h2u, Ne.symm h2u, huc, Ne.symm huc, huc', Ne.symm huc'] at e1 <;> first | exact yx₁ e0 | exact yx₁ e0.symm | exact yγ₁ e0 | exact yγ₁ e0.symm | exact yx₂ e0 | exact yx₂ e0.symm | exact yγ₂ e0 | exact yγ₂ e0.symm | exact xγ₁ e0 | exact xγ₁ e0.symm | exact xγ₂ e0 | exact xγ₂ e0.symm | exact hc e0 | exact hc e0.symm | exact hdne e0 | exact hdne e0.symm)), by rw [hγ₂]; exact h2u⟩
      · right; rw [hxc₁]; exact ⟨(by rw [hFd]; simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; refine ⟨?_, ?_, ?_, ?_⟩ <;> (intro e0; have e1 := congrArg Γ.g.vtx e0; simp only [hx₁, hx₂, hy₁, hy₂, hγ₁, hγ₂, hc₁, hc₂, hd₁, hd₂, h12, Ne.symm h12, h1c, Ne.symm h1c, h2c, Ne.symm h2c, h1c', Ne.symm h1c', h2c', Ne.symm h2c', hcc', Ne.symm hcc', h1u, Ne.symm h1u, h2u, Ne.symm h2u, huc, Ne.symm huc, huc', Ne.symm huc'] at e1 <;> first | exact yx₁ e0 | exact yx₁ e0.symm | exact yγ₁ e0 | exact yγ₁ e0.symm | exact yx₂ e0 | exact yx₂ e0.symm | exact yγ₂ e0 | exact yγ₂ e0.symm | exact xγ₁ e0 | exact xγ₁ e0.symm | exact xγ₂ e0 | exact xγ₂ e0.symm | exact hc e0 | exact hc e0.symm | exact hdne e0 | exact hdne e0.symm)), by rw [hc₁]; exact Ne.symm huc⟩
      · left; rw [hFd]; simp
    · rcases hW₂ h e with e' | e' | e' <;> rw [e']
      · right; rw [hpγ]; exact ⟨(by rw [hFd]; simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; refine ⟨?_, ?_, ?_, ?_⟩ <;> (intro e0; have e1 := congrArg Γ.g.vtx e0; simp only [hx₁, hx₂, hy₁, hy₂, hγ₁, hγ₂, hc₁, hc₂, hd₁, hd₂, h12, Ne.symm h12, h1c, Ne.symm h1c, h2c, Ne.symm h2c, h1c', Ne.symm h1c', h2c', Ne.symm h2c', hcc', Ne.symm hcc', h1u, Ne.symm h1u, h2u, Ne.symm h2u, huc, Ne.symm huc, huc', Ne.symm huc'] at e1 <;> first | exact yx₁ e0 | exact yx₁ e0.symm | exact yγ₁ e0 | exact yγ₁ e0.symm | exact yx₂ e0 | exact yx₂ e0.symm | exact yγ₂ e0 | exact yγ₂ e0.symm | exact xγ₁ e0 | exact xγ₁ e0.symm | exact xγ₂ e0 | exact xγ₂ e0.symm | exact hc e0 | exact hc e0.symm | exact hdne e0 | exact hdne e0.symm)), by rw [hγ₁]; exact h1u⟩
      · right; rw [hxc₂]; exact ⟨(by rw [hFd]; simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; refine ⟨?_, ?_, ?_, ?_⟩ <;> (intro e0; have e1 := congrArg Γ.g.vtx e0; simp only [hx₁, hx₂, hy₁, hy₂, hγ₁, hγ₂, hc₁, hc₂, hd₁, hd₂, h12, Ne.symm h12, h1c, Ne.symm h1c, h2c, Ne.symm h2c, h1c', Ne.symm h1c', h2c', Ne.symm h2c', hcc', Ne.symm hcc', h1u, Ne.symm h1u, h2u, Ne.symm h2u, huc, Ne.symm huc, huc', Ne.symm huc'] at e1 <;> first | exact yx₁ e0 | exact yx₁ e0.symm | exact yγ₁ e0 | exact yγ₁ e0.symm | exact yx₂ e0 | exact yx₂ e0.symm | exact yγ₂ e0 | exact yγ₂ e0.symm | exact xγ₁ e0 | exact xγ₁ e0.symm | exact xγ₂ e0 | exact xγ₂ e0.symm | exact hc e0 | exact hc e0.symm | exact hdne e0 | exact hdne e0.symm)), by rw [hc₂]; exact Ne.symm huc⟩
      · left; rw [hFd]; simp
  have hFvtx : ∀ z ∈ F, Γ.g.vtx z ≠ u := by
    intro z hz
    rw [hFd] at hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with e | e | e | e <;> rw [e]
    · rw [hy₁]; exact h1u
    · rw [hy₂]; exact h2u
    · rw [hd₁]; exact Ne.symm huc'
    · rw [hd₂]; exact Ne.symm huc'
  have hTT : ∀ x, Γ.g.vtx x = u → Γ.g.vtx (Γ.g.pair x) ≠ u := fun x hx h =>
    hwf.no_target_selfloop x (by rw [hx]; exact ku) (by rw [h]; exact ku)
  have hF : ∀ a, Γ.g.vtx a = u → Γ.g.pair a ∈ F := by
    intro a ha
    rcases hN (Γ.g.pair a) (hTT a ha) with h | ⟨-, h⟩
    · exact h
    · rw [pinv] at h; exact absurd ha h
  have hinj := Function.Involutive.injective pinv
  have key : ∀ z ∈ F, Γ.g.vtx (Γ.g.pair z) = u := by
    intro z hz
    by_contra hne
    have hpz : Γ.g.pair z ∈ F := by
      rcases hN (Γ.g.pair z) hne with h | ⟨h, -⟩
      · exact h
      · rw [pinv] at h; exact absurd hz h
    obtain ⟨s, a₁, a₂, a₃, ha12, ha₁, ha₂, ha₃, hs₁, hs₂, hs₃⟩ :=
      three_legs_of_not_keep hD hkeep u ku
    have hin : ∀ a, Γ.g.vtx a = u → Γ.g.pair a ∈ (F.erase z).erase (Γ.g.pair z) := fun a ha =>
      Finset.mem_erase.mpr ⟨fun e => hFvtx z hz (by rw [← hinj e]; exact ha),
        Finset.mem_erase.mpr ⟨fun e => hne (by rw [← e, pinv]; exact ha), hF a ha⟩⟩
    have hne13 : a₁ ≠ a₃ := fun e => by
      rw [e] at hs₁; rw [hs₁] at hs₃; cases s <;> exact absurd hs₃ (by decide)
    have hne23 : a₂ ≠ a₃ := fun e => by
      rw [e] at hs₂; rw [hs₂] at hs₃; cases s <;> exact absurd hs₃ (by decide)
    have h3 : ({Γ.g.pair a₁, Γ.g.pair a₂, Γ.g.pair a₃} : Finset _).card = 3 :=
      Finset.card_eq_three.mpr ⟨_, _, _, fun e => ha12 (hinj e), fun e => hne13 (hinj e),
        fun e => hne23 (hinj e), rfl⟩
    have hsub : ({Γ.g.pair a₁, Γ.g.pair a₂, Γ.g.pair a₃} : Finset _) ⊆
        (F.erase z).erase (Γ.g.pair z) := by
      intro y hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with e | e | e <;> rw [e]
      exacts [hin a₁ ha₁, hin a₂ ha₂, hin a₃ ha₃]
    have hc4 : F.card ≤ 4 := by rw [hFd]; exact Finset.card_le_four
    have hcz := Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hwf.no_external z, hpz⟩)
    have hcz' := Finset.card_erase_of_mem hz
    have := Finset.card_le_card hsub
    omega
  have uy₁ := key y₁ (by rw [hFd]; simp)
  have uy₂ := key y₂ (by rw [hFd]; simp)
  have ud₁ := key d₁ (by rw [hFd]; simp)
  have ud₂ := key d₂ (by rw [hFd]; simp)
  -- the half-edge count
  have hFc : F.card = 4 := by
    rw [hFd, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair hdne]
    · exact (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; refine ⟨?_, ?_⟩ <;> (intro e0; have e1 := congrArg Γ.g.vtx e0; simp only [hx₁, hx₂, hy₁, hy₂, hγ₁, hγ₂, hc₁, hc₂, hd₁, hd₂, h12, Ne.symm h12, h1c, Ne.symm h1c, h2c, Ne.symm h2c, h1c', Ne.symm h1c', h2c', Ne.symm h2c', hcc', Ne.symm hcc', h1u, Ne.symm h1u, h2u, Ne.symm h2u, huc, Ne.symm huc, huc', Ne.symm huc'] at e1 <;> first | exact yx₁ e0 | exact yx₁ e0.symm | exact yγ₁ e0 | exact yγ₁ e0.symm | exact yx₂ e0 | exact yx₂ e0.symm | exact yγ₂ e0 | exact yγ₂ e0.symm | exact xγ₁ e0 | exact xγ₁ e0.symm | exact xγ₂ e0 | exact xγ₂ e0.symm | exact hc e0 | exact hc e0.symm | exact hdne e0 | exact hdne e0.symm))
    · exact (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; refine ⟨?_, ?_, ?_⟩ <;> (intro e0; have e1 := congrArg Γ.g.vtx e0; simp only [hx₁, hx₂, hy₁, hy₂, hγ₁, hγ₂, hc₁, hc₂, hd₁, hd₂, h12, Ne.symm h12, h1c, Ne.symm h1c, h2c, Ne.symm h2c, h1c', Ne.symm h1c', h2c', Ne.symm h2c', hcc', Ne.symm hcc', h1u, Ne.symm h1u, h2u, Ne.symm h2u, huc, Ne.symm huc, huc', Ne.symm huc'] at e1 <;> first | exact yx₁ e0 | exact yx₁ e0.symm | exact yγ₁ e0 | exact yγ₁ e0.symm | exact yx₂ e0 | exact yx₂ e0.symm | exact yγ₂ e0 | exact yγ₂ e0.symm | exact xγ₁ e0 | exact xγ₁ e0.symm | exact xγ₂ e0 | exact xγ₂ e0.symm | exact hc e0 | exact hc e0.symm | exact hdne e0 | exact hdne e0.symm))
  have hu4 : (Γ.g.halfEdgesAt u).card = 4 := by
    have : Γ.g.halfEdgesAt u = F.image Γ.g.pair := by
      ext h
      simp only [FGraph.halfEdgesAt, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_image]
      constructor
      · intro hh; exact ⟨Γ.g.pair h, hF h hh, pinv h⟩
      · rintro ⟨z, hz, rfl⟩; exact key z hz
    rw [this, Finset.card_image_of_injective _ hinj, hFc]
  have hnH : Γ.g.nH = 14 := by
    rw [nH_eq_sum_five huc huc' hcc' h1u h1c h1c' h2u h2c h2c' h12 cover, hu4,
      (GE.current_legs hD kc).1, (GE.current_legs hD kc').1, (GE.qqg_legs hD k₁).1,
      (GE.qqg_legs hD k₂).1]
  -- leg adjacencies
  have Lg : LegAdj Γ w₁ .gluon w₂ := ⟨γ₁, hγ₁, fγ₁, by rw [hγ, hγ₂]⟩
  have Ly₁ : LegAdj Γ u (.quark gc) w₁ :=
    ⟨Γ.g.pair y₁, uy₁, by rw [hwf.dual, fy₁]; rfl, by rw [pinv, hy₁]⟩
  have Ly₂ : LegAdj Γ u (.antiquark gc) w₂ :=
    ⟨Γ.g.pair y₂, uy₂, by rw [hwf.dual, fy₂]; rfl, by rw [pinv, hy₂]⟩
  have Lc₁ : LegAdj Γ c (.antiquark gc) w₁ := ⟨c₁, hc₁, fc₁, by rw [pc₁, hx₁]⟩
  have Lc₂ : LegAdj Γ c (.quark gc) w₂ := ⟨c₂, hc₂, fc₂, by rw [pc₂, hx₂]⟩
  have Ld : LegAdj Γ u (.quark gc') c' ∧ LegAdj Γ u (.antiquark gc') c' := by
    rcases hdf with ⟨f1, f2⟩ | ⟨f1, f2⟩
    · exact ⟨⟨Γ.g.pair d₂, ud₂, by rw [hwf.dual, f2]; rfl, by rw [pinv, hd₂]⟩,
        ⟨Γ.g.pair d₁, ud₁, by rw [hwf.dual, f1]; rfl, by rw [pinv, hd₁]⟩⟩
    · exact ⟨⟨Γ.g.pair d₁, ud₁, by rw [hwf.dual, f1]; rfl, by rw [pinv, hd₁]⟩,
        ⟨Γ.g.pair d₂, ud₂, by rw [hwf.dual, f2]; rfl, by rw [pinv, hd₂]⟩⟩
  have sc' : Γ.side c' = !Γ.side c := by
    cases h1 : Γ.side c <;> cases h2 : Γ.side c' <;> simp only [h1, h2] at hs ⊢ <;>
      first | rfl | exact absurd rfl hs
  have cover' : ∀ v, v = u ∨ v = c' ∨ v = c ∨ v = w₁ ∨ v = w₂ := fun v => by
    rcases cover v with h | h | h | h | h
    exacts [.inl h, .inr (.inr (.inl h)), .inr (.inl h), .inr (.inr (.inr (.inl h))),
      .inr (.inr (.inr (.inr h)))]
  refine ⟨gc, gc', ?_⟩
  cases hsc : Γ.side c
  · refine .inr ?_
    generalize hG : catEarsVertexRightFG gc gc' = Γ₀
    exact (mem_catEarsVertexRightFG_of_adj' hD gc gc' hG
      (five_bijective huc' huc (Ne.symm h1u) (Ne.symm h2u) (Ne.symm hcc') (Ne.symm h1c')
        (Ne.symm h2c') (Ne.symm h1c) (Ne.symm h2c) h12 cover') hnH hTT
      Ld.1 Ld.2 Ly₁ Ly₂ Lc₂ Lc₁ Lg ku kc' kc k₁ k₂ su (by simp [sc', hsc]) hsc
      (sw₁.trans hsc) (sw₂.trans hsc))
  · refine .inl ?_
    generalize hG : catEarsVertexLeftFG gc gc' = Γ₀
    exact (mem_catEarsVertexLeftFG_of_adj' hD gc gc' hG
      (five_bijective huc huc' (Ne.symm h1u) (Ne.symm h2u) hcc' (Ne.symm h1c) (Ne.symm h2c)
        (Ne.symm h1c') (Ne.symm h2c') h12 cover) hnH hTT
      Ly₁ Ly₂ Ld.1 Ld.2 Lc₂ Lc₁ Lg ku kc kc' k₁ k₂ su hsc (by simp [sc', hsc])
      (sw₁.trans hsc) (sw₂.trans hsc))

/-- **[R.15a.3.E.h2j26] An ordinary vertex entry from its triangle** (B67, h2j step 2):
[R.15a.3.E.h2j25] in either orientation of the triangle (`c₁` the antiquark or the quark leg of
`c`; the second case is [R.15a.3.E.h2j25] with `w₁ ↔ w₂`). -/
theorem GE.catEarsVertex_core {Γ : CutGraph nf} (hD : Γ.IsDIS) (hkeep : ¬ Keep Γ)
    (R : GE.MomentumRouting Γ)
    {u c c' w₁ w₂ : Fin Γ.g.nV} {gc gc' g₁ g₂ : Fin nf}
    (huc : u ≠ c) (huc' : u ≠ c') (hcc' : c ≠ c') (h1u : w₁ ≠ u) (h1c : w₁ ≠ c) (h1c' : w₁ ≠ c')
    (h2u : w₂ ≠ u) (h2c : w₂ ≠ c) (h2c' : w₂ ≠ c') (h12 : w₁ ≠ w₂)
    (cover : ∀ v, v = u ∨ v = c ∨ v = c' ∨ v = w₁ ∨ v = w₂)
    (ku : Γ.g.kind u = .target) (kc : Γ.g.kind c = .current gc)
    (kc' : Γ.g.kind c' = .current gc') (k₁ : Γ.g.kind w₁ = .qqg g₁) (k₂ : Γ.g.kind w₂ = .qqg g₂)
    (su : Γ.side u = true) (sw₁ : Γ.side w₁ = Γ.side c) (sw₂ : Γ.side w₂ = Γ.side c)
    (hs : Γ.side c ≠ Γ.side c') {γ₁ γ₂ c₁ c₂ x₁ x₂ : Fin Γ.g.nH}
    (hγ₁ : Γ.g.vtx γ₁ = w₁) (fγ₁ : Γ.g.field γ₁ = .gluon) (hγ₂ : Γ.g.vtx γ₂ = w₂)
    (fγ₂ : Γ.g.field γ₂ = .gluon) (hγ : Γ.g.pair γ₁ = γ₂)
    (hc₁ : Γ.g.vtx c₁ = c) (hc₂ : Γ.g.vtx c₂ = c) (hc : c₁ ≠ c₂)
    (hx₁ : Γ.g.vtx x₁ = w₁) (hx₂ : Γ.g.vtx x₂ = w₂) (pc₁ : Γ.g.pair c₁ = x₁)
    (pc₂ : Γ.g.pair c₂ = x₂) (xγ₁ : x₁ ≠ γ₁) (xγ₂ : x₂ ≠ γ₂) :
    ∃ f g, Γ ∈ labellings (catEarsVertexLeftFG f g) ∨ Γ ∈ labellings (catEarsVertexRightFG f g) := by
  rcases (GE.current_pair_fields hD kc hc₁ hc₂ hc).2 with ⟨f1, f2⟩ | ⟨f1, f2⟩
  · have cover' : ∀ v, v = u ∨ v = c ∨ v = c' ∨ v = w₂ ∨ v = w₁ := fun v => by
      rcases cover v with h | h | h | h | h
      exacts [.inl h, .inr (.inl h), .inr (.inr (.inl h)), .inr (.inr (.inr (.inr h))),
        .inr (.inr (.inr (.inl h)))]
    have hγ' : Γ.g.pair γ₂ = γ₁ := by rw [← hγ, Γ.g.pair_invol]
    exact GE.catEarsVertex_inner hD hkeep R huc huc' hcc' h2u h2c h2c' h1u h1c h1c' (Ne.symm h12)
      cover' ku kc kc' k₂ k₁ su sw₂ sw₁ hs hγ₂ fγ₂ hγ₁ fγ₁ hγ' hc₂ hc₁ (Ne.symm hc) hx₂ hx₁ pc₂ pc₁
      xγ₂ xγ₁ f2 f1
  · exact GE.catEarsVertex_inner hD hkeep R huc huc' hcc' h1u h1c h1c' h2u h2c h2c' h12 cover ku
      kc kc' k₁ k₂ su sw₁ sw₂ hs hγ₁ fγ₁ hγ₂ fγ₂ hγ hc₁ hc₂ hc hx₁ hx₂ pc₁ pc₂ xγ₁ xγ₂ f1 f2

/-- **[R.15a.3.E.h2j27] Vertex entries on the gluon line are N1** (B67, h2j step 2): in the
setting of [R.15a.3.p3.h6x] (`GE.noCt_entry_vertices`), if `Γ` fails `Keep`, its gluon legs form
the line `γ₁`–`γ₂` and the entry is a vertex, `Γ` is a labelling of `catEarsVertexLeftFG f g` or
`catEarsVertexRightFG f g` ([R.15a.3.E.h2j18], [R.15a.3.E.h2j23], [R.15a.3.E.h2j26]). -/
theorem GE.catEarsVertex_classify {Γ : CutGraph nf} (hΓ : Γ ∈ disGraphs nf 2)
    (hct : ∀ v, (Γ.g.kind v).ctOrder = none) (hkeep : ¬ Keep Γ) (R : GE.MomentumRouting Γ)
    {e : GE.UVSub Γ} (he : e ∈ GE.uvSubsOf R) (hk : e.kind = .vertex)
    {u p q w₁ w₂ : Fin Γ.g.nV} {gp gq g₁ g₂ : Fin nf}
    (ku : Γ.g.kind u = .target) (kp : Γ.g.kind p = .current gp) (kq : Γ.g.kind q = .current gq)
    (k₁ : Γ.g.kind w₁ = .qqg g₁) (k₂ : Γ.g.kind w₂ = .qqg g₂)
    (su : Γ.side u = true) (sp : Γ.side p = true) (sq : Γ.side q = false)
    (hup : u ≠ p) (huq : u ≠ q) (hpq : p ≠ q) (h1u : w₁ ≠ u) (h1p : w₁ ≠ p) (h1q : w₁ ≠ q)
    (h2u : w₂ ≠ u) (h2p : w₂ ≠ p) (h2q : w₂ ≠ q) (h12 : w₁ ≠ w₂)
    (cover : ∀ v, v = u ∨ v = p ∨ v = q ∨ v = w₁ ∨ v = w₂) {γ₁ γ₂ : Fin Γ.g.nH}
    (hγ₁ : Γ.g.vtx γ₁ = w₁) (fγ₁ : Γ.g.field γ₁ = .gluon)
    (hγ₂ : Γ.g.vtx γ₂ = w₂) (fγ₂ : Γ.g.field γ₂ = .gluon) (hγ : Γ.g.pair γ₁ = γ₂) :
    ∃ f g, Γ ∈ labellings (catEarsVertexLeftFG f g) ∨ Γ ∈ labellings (catEarsVertexRightFG f g) := by
  have hD : Γ.IsDIS := by
    simp only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hΓ; exact hΓ.1
  have hw₁ : 0 < (Γ.g.kind w₁).gPower := by rw [k₁]; exact Nat.one_pos
  have hw₂ : 0 < (Γ.g.kind w₂).gPower := by rw [k₂]; exact Nat.one_pos
  have hall : ∀ w, (Γ.g.kind w).gPower ≠ 0 → w = w₁ ∨ w = w₂ := by
    intro w hw
    rcases cover w with h | h | h | h | h
    · rw [h, ku] at hw; exact absurd rfl hw
    · rw [h, kp] at hw; exact absurd rfl hw
    · rw [h, kq] at hw; exact absurd rfl hw
    · exact .inl h
    · exact .inr h
  obtain ⟨c, gc, c₁, c₂, x₁, x₂, kc, hc₁, hc₂, hc, hx₁, hx₂, pc₁, pc₂, xγ₁, xγ₂, sw₁, sw₂⟩ :=
    GE.vertex_triangle_sides_of_pair hΓ hct R he hk h12 hw₁ hw₂ hall hγ₁ fγ₁ hγ₂ fγ₂ hγ
      (GE.hoff_of_line hΓ hct R he h12 hw₁ hw₂ hall hγ₁ hγ₂ hγ)
  rcases cover c with h | h | h | h | h
  · rw [h, ku] at kc; cases kc
  · subst h
    exact GE.catEarsVertex_core hD hkeep R hup huq hpq h1u h1p h1q h2u h2p h2q h12 cover ku kc kq
      k₁ k₂ su sw₁ sw₂ (by rw [sp, sq]; decide) hγ₁ fγ₁ hγ₂ fγ₂ hγ hc₁ hc₂ hc hx₁ hx₂ pc₁ pc₂
      xγ₁ xγ₂
  · subst h
    have cover' : ∀ v, v = u ∨ v = c ∨ v = p ∨ v = w₁ ∨ v = w₂ := fun v => by
      rcases cover v with h | h | h | h | h
      exacts [.inl h, .inr (.inr (.inl h)), .inr (.inl h), .inr (.inr (.inr (.inl h))),
        .inr (.inr (.inr (.inr h)))]
    exact GE.catEarsVertex_core hD hkeep R huq hup (Ne.symm hpq) h1u h1q h1p h2u h2q h2p h12
      cover' ku kc kp k₁ k₂ su sw₁ sw₂ (by rw [sq, sp]; decide) hγ₁ fγ₁ hγ₂ fγ₂ hγ hc₁ hc₂ hc
      hx₁ hx₂ pc₁ pc₂ xγ₁ xγ₂
  · rw [h, k₁] at kc; cases kc
  · rw [h, k₂] at kc; cases kc

end DISFact.CtGraphs
