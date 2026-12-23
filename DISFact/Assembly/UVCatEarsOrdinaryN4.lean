import DISFact.Assembly.UVCatEarsOrdinaryN1
import DISFact.Assembly.UVCatEarsOrdinaryN2

/-!
# [R.15a.3.E.h2j] Ordinary classification at `k = 2`: self-energy entries (N4), top level (B67)

A graph of `disGraphs nf 2` without counterterm vertex that fails [R.15a.3.keep], whose gluon legs
form the line `w₁`–`w₂` and which has a self-energy entry, is a labelling of one of the eight
`catEarsSelfEnergy…` families ([R.15a.3.E.h2j3–6], [R.15a.3.E.h2j9–12]). With [R.15a.3.E.h2j27]
(N1), [R.15a.3.E.h2j31] (N2) and [R.15a.3.E.h2j22] this classifies every such graph
([R.15a.3.E.h2j37]).
-/

namespace DISFact.CtGraphs

variable {nf : ℕ}

/-- **[R.15a.3.E.h2j32] The N4 labelling classes** (B67, h2j step 2b): `Γ` is a labelling of one
of the eight self-energy families [R.15a.3.E.h2j3–6], [R.15a.3.E.h2j9–12] for some flavors. -/
abbrev catEarsN4 (Γ : CutGraph nf) : Prop := ∃ f g : Fin nf,
  Γ ∈ labellings (catEarsSelfEnergyLeftFG f g) ∨ Γ ∈ labellings (catEarsSelfEnergyLeftCut f g) ∨
  Γ ∈ labellings (catEarsSelfEnergyLeft'FG f g) ∨ Γ ∈ labellings (catEarsSelfEnergyLeft'Cut f g) ∨
  Γ ∈ labellings (catEarsSelfEnergyRightFG f g) ∨ Γ ∈ labellings (catEarsSelfEnergyRightCut f g) ∨
  Γ ∈ labellings (catEarsSelfEnergyRight'FG f g) ∨ Γ ∈ labellings (catEarsSelfEnergyRight'Cut f g)

/-- **[R.15a.3.E.h2j33] A closed bubble is impossible** (B67, h2j step 2b): if the legs of the
`qqg` vertices `w₁`, `w₂` are the gluon line, the bubble line `x₁x₂` and third legs `y₁`, `y₂`
that end at the target or form the line `y₁y₂`, the set `{w₁, w₂}` is closed and photonless away
from the target, against `photon_reach` ([R.15a.3.E.h2j28]). -/
theorem GE.false_of_bubble_closed {Γ : CutGraph nf} (hD : Γ.IsDIS) {u w₁ w₂ : Fin Γ.g.nV}
    {g₁ g₂ : Fin nf} (ku : Γ.g.kind u = .target) (k₁ : Γ.g.kind w₁ = .qqg g₁)
    (k₂ : Γ.g.kind w₂ = .qqg g₂) {γ₁ γ₂ x₁ x₂ y₁ y₂ : Fin Γ.g.nH}
    (hγ₁ : Γ.g.vtx γ₁ = w₁) (hγ₂ : Γ.g.vtx γ₂ = w₂) (hγ : Γ.g.pair γ₁ = γ₂)
    (hx₁ : Γ.g.vtx x₁ = w₁) (hx₂ : Γ.g.vtx x₂ = w₂) (px : Γ.g.pair x₁ = x₂)
    (hy₁ : Γ.g.vtx y₁ = w₁) (hy₂ : Γ.g.vtx y₂ = w₂)
    (hW₁ : ∀ h, Γ.g.vtx h = w₁ → h = γ₁ ∨ h = x₁ ∨ h = y₁)
    (hW₂ : ∀ h, Γ.g.vtx h = w₂ → h = γ₂ ∨ h = x₂ ∨ h = y₂)
    (hY₁ : Γ.g.vtx (Γ.g.pair y₁) = u ∨ Γ.g.pair y₁ = y₂)
    (hY₂ : Γ.g.vtx (Γ.g.pair y₂) = u ∨ Γ.g.pair y₂ = y₁) : False := by
  have pinv := Γ.g.pair_invol
  have hpγ : Γ.g.pair γ₂ = γ₁ := by rw [← hγ, pinv]
  have hpx : Γ.g.pair x₂ = x₁ := by rw [← px, pinv]
  refine GE.false_of_closed_photonless hD (P := fun v => v = w₁ ∨ v = w₂) (v := w₁) (.inl rfl)
    (by rw [k₁]; intro h; cases h) ?_
    (fun w hw => by rcases hw with e | e <;> rw [e] <;> simp [k₁, k₂])
  intro h hP ht
  rcases hP with e | e
  · rcases hW₁ h e with e' | e' | e' <;> rw [e'] at ht ⊢
    · exact .inr (by rw [hγ, hγ₂])
    · exact .inr (by rw [px, hx₂])
    · rcases hY₁ with e'' | e''
      · exact (ht (by rw [e'', ku])).elim
      · exact .inr (by rw [e'', hy₂])
  · rcases hW₂ h e with e' | e' | e' <;> rw [e'] at ht ⊢
    · exact .inl (by rw [hpγ, hγ₁])
    · exact .inl (by rw [hpx, hx₁])
    · rcases hY₂ with e'' | e''
      · exact (ht (by rw [e'', ku])).elim
      · exact .inl (by rw [e'', hy₁])

/-- **[R.15a.3.E.h2j34] A self-energy entry from its chained current** (B67, h2j step 2b): with
the gluon line `γ₁γ₂`, the bubble line `x₁x₂` (`w₁` and `w₂` on one side), the third leg `y₂` of
`w₂` joined to the leg `c₁` of the current `c` and `¬ Keep`, the remaining free legs (third leg of
`w₁`, other leg of `c`, both legs of the other current `c'`) end at the target
([R.15a.3.E.h2h1]), and `Γ` is an N4 labelling: `Left`/`Right` by the side of `c`, `FG`/`Cut` by
the side of the bubble, unprimed or primed by the quark direction of the bubble. -/
theorem GE.catEarsSelfEnergy_inner {Γ : CutGraph nf} (hD : Γ.IsDIS) (hkeep : ¬ Keep Γ)
    (R : GE.MomentumRouting Γ)
    {u c c' w₁ w₂ : Fin Γ.g.nV} {gc gc' g₁ g₂ : Fin nf}
    (huc : u ≠ c) (huc' : u ≠ c') (hcc' : c ≠ c') (h1u : w₁ ≠ u) (h1c : w₁ ≠ c) (h1c' : w₁ ≠ c')
    (h2u : w₂ ≠ u) (h2c : w₂ ≠ c) (h2c' : w₂ ≠ c') (h12 : w₁ ≠ w₂)
    (cover : ∀ v, v = u ∨ v = c ∨ v = c' ∨ v = w₁ ∨ v = w₂)
    (ku : Γ.g.kind u = .target) (kc : Γ.g.kind c = .current gc)
    (kc' : Γ.g.kind c' = .current gc') (k₁ : Γ.g.kind w₁ = .qqg g₁) (k₂ : Γ.g.kind w₂ = .qqg g₂)
    (su : Γ.side u = true) (sw : Γ.side w₂ = Γ.side w₁) (hs : Γ.side c ≠ Γ.side c')
    {γ₁ γ₂ x₁ x₂ y₂ c₁ : Fin Γ.g.nH}
    (hγ₁ : Γ.g.vtx γ₁ = w₁) (fγ₁ : Γ.g.field γ₁ = .gluon) (hγ₂ : Γ.g.vtx γ₂ = w₂)
    (fγ₂ : Γ.g.field γ₂ = .gluon) (hγ : Γ.g.pair γ₁ = γ₂)
    (hx₁ : Γ.g.vtx x₁ = w₁) (hx₂ : Γ.g.vtx x₂ = w₂) (px : Γ.g.pair x₁ = x₂)
    (xγ₁ : x₁ ≠ γ₁) (xγ₂ : x₂ ≠ γ₂)
    (hy₂ : Γ.g.vtx y₂ = w₂) (yγ₂ : y₂ ≠ γ₂) (yx₂ : y₂ ≠ x₂)
    (hW₂ : ∀ h, Γ.g.vtx h = w₂ → h = γ₂ ∨ h = x₂ ∨ h = y₂)
    (hc₁ : Γ.g.vtx c₁ = c) (pc₁ : Γ.g.pair c₁ = y₂) :
    catEarsN4 Γ := by
  classical
  have pinv := Γ.g.pair_invol
  have hwf := hD.wf
  have hpγ : Γ.g.pair γ₂ = γ₁ := by rw [← hγ, pinv]
  have hpx : Γ.g.pair x₂ = x₁ := by rw [← px, pinv]
  have hpy : Γ.g.pair y₂ = c₁ := by rw [← pc₁, pinv]
  obtain ⟨y₁, hy₁, yγ₁, yx₁, hW₁⟩ := GE.qqg_third_leg hD R k₁ hγ₁ hx₁ xγ₁
  obtain ⟨c₂, hc₂m, hc⟩ := Finset.exists_mem_ne (s := Γ.g.halfEdgesAt c)
    (by rw [(GE.current_legs hD kc).1]; norm_num) c₁
  have hc₂ : Γ.g.vtx c₂ = c := by simpa [FGraph.halfEdgesAt] using hc₂m
  replace hc : c₁ ≠ c₂ := Ne.symm hc
  obtain ⟨hcl, hcf⟩ := GE.current_pair_fields hD kc hc₁ hc₂ hc
  obtain ⟨d₁, d₂, hdne, hdeq⟩ := Finset.card_eq_two.mp (GE.current_legs hD kc').1
  have hmem : ∀ h, h ∈ Γ.g.halfEdgesAt c' ↔ Γ.g.vtx h = c' := fun h => by
    simp only [FGraph.halfEdgesAt, Finset.mem_filter, Finset.mem_univ, true_and]
  have hd₁ : Γ.g.vtx d₁ = c' := (hmem d₁).1 (by rw [hdeq]; simp)
  have hd₂ : Γ.g.vtx d₂ = c' := (hmem d₂).1 (by rw [hdeq]; simp)
  obtain ⟨hdl, hdf⟩ := GE.current_pair_fields hD kc' hd₁ hd₂ hdne
  -- the four free legs
  obtain ⟨F, hFd⟩ : ∃ F : Finset (Fin Γ.g.nH), F = {y₁, c₂, d₁, d₂} := ⟨_, rfl⟩
  have hN : ∀ h, Γ.g.vtx h ≠ u → h ∈ F ∨ (Γ.g.pair h ∉ F ∧ Γ.g.vtx (Γ.g.pair h) ≠ u) := by
    intro h hu
    rcases cover (Γ.g.vtx h) with e | e | e | e | e
    · exact absurd e hu
    · rcases hcl h e with e' | e' <;> rw [e']
      · right; rw [pc₁]; exact ⟨(by rw [hFd]; simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; refine ⟨?_, ?_, ?_, ?_⟩ <;> (intro e0; have e1 := congrArg Γ.g.vtx e0; simp only [hx₁, hx₂, hy₁, hy₂, hγ₁, hγ₂, hc₁, hc₂, hd₁, hd₂, h12, Ne.symm h12, h1c, Ne.symm h1c, h2c, Ne.symm h2c, h1c', Ne.symm h1c', h2c', Ne.symm h2c', hcc', Ne.symm hcc', h1u, Ne.symm h1u, h2u, Ne.symm h2u, huc, Ne.symm huc, huc', Ne.symm huc'] at e1 <;> first | exact yx₁ e0 | exact yx₁ e0.symm | exact yγ₁ e0 | exact yγ₁ e0.symm | exact yx₂ e0 | exact yx₂ e0.symm | exact yγ₂ e0 | exact yγ₂ e0.symm | exact xγ₁ e0 | exact xγ₁ e0.symm | exact xγ₂ e0 | exact xγ₂ e0.symm | exact hc e0 | exact hc e0.symm | exact hdne e0 | exact hdne e0.symm)), by rw [hy₂]; exact h2u⟩
      · left; rw [hFd]; simp
    · left; rcases hdl h e with e' | e' <;> rw [e', hFd] <;> simp
    · rcases hW₁ h e with e' | e' | e' <;> rw [e']
      · right; rw [hγ]; exact ⟨(by rw [hFd]; simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; refine ⟨?_, ?_, ?_, ?_⟩ <;> (intro e0; have e1 := congrArg Γ.g.vtx e0; simp only [hx₁, hx₂, hy₁, hy₂, hγ₁, hγ₂, hc₁, hc₂, hd₁, hd₂, h12, Ne.symm h12, h1c, Ne.symm h1c, h2c, Ne.symm h2c, h1c', Ne.symm h1c', h2c', Ne.symm h2c', hcc', Ne.symm hcc', h1u, Ne.symm h1u, h2u, Ne.symm h2u, huc, Ne.symm huc, huc', Ne.symm huc'] at e1 <;> first | exact yx₁ e0 | exact yx₁ e0.symm | exact yγ₁ e0 | exact yγ₁ e0.symm | exact yx₂ e0 | exact yx₂ e0.symm | exact yγ₂ e0 | exact yγ₂ e0.symm | exact xγ₁ e0 | exact xγ₁ e0.symm | exact xγ₂ e0 | exact xγ₂ e0.symm | exact hc e0 | exact hc e0.symm | exact hdne e0 | exact hdne e0.symm)), by rw [hγ₂]; exact h2u⟩
      · right; rw [px]; exact ⟨(by rw [hFd]; simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; refine ⟨?_, ?_, ?_, ?_⟩ <;> (intro e0; have e1 := congrArg Γ.g.vtx e0; simp only [hx₁, hx₂, hy₁, hy₂, hγ₁, hγ₂, hc₁, hc₂, hd₁, hd₂, h12, Ne.symm h12, h1c, Ne.symm h1c, h2c, Ne.symm h2c, h1c', Ne.symm h1c', h2c', Ne.symm h2c', hcc', Ne.symm hcc', h1u, Ne.symm h1u, h2u, Ne.symm h2u, huc, Ne.symm huc, huc', Ne.symm huc'] at e1 <;> first | exact yx₁ e0 | exact yx₁ e0.symm | exact yγ₁ e0 | exact yγ₁ e0.symm | exact yx₂ e0 | exact yx₂ e0.symm | exact yγ₂ e0 | exact yγ₂ e0.symm | exact xγ₁ e0 | exact xγ₁ e0.symm | exact xγ₂ e0 | exact xγ₂ e0.symm | exact hc e0 | exact hc e0.symm | exact hdne e0 | exact hdne e0.symm)), by rw [hx₂]; exact h2u⟩
      · left; rw [hFd]; simp
    · rcases hW₂ h e with e' | e' | e' <;> rw [e']
      · right; rw [hpγ]; exact ⟨(by rw [hFd]; simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; refine ⟨?_, ?_, ?_, ?_⟩ <;> (intro e0; have e1 := congrArg Γ.g.vtx e0; simp only [hx₁, hx₂, hy₁, hy₂, hγ₁, hγ₂, hc₁, hc₂, hd₁, hd₂, h12, Ne.symm h12, h1c, Ne.symm h1c, h2c, Ne.symm h2c, h1c', Ne.symm h1c', h2c', Ne.symm h2c', hcc', Ne.symm hcc', h1u, Ne.symm h1u, h2u, Ne.symm h2u, huc, Ne.symm huc, huc', Ne.symm huc'] at e1 <;> first | exact yx₁ e0 | exact yx₁ e0.symm | exact yγ₁ e0 | exact yγ₁ e0.symm | exact yx₂ e0 | exact yx₂ e0.symm | exact yγ₂ e0 | exact yγ₂ e0.symm | exact xγ₁ e0 | exact xγ₁ e0.symm | exact xγ₂ e0 | exact xγ₂ e0.symm | exact hc e0 | exact hc e0.symm | exact hdne e0 | exact hdne e0.symm)), by rw [hγ₁]; exact h1u⟩
      · right; rw [hpx]; exact ⟨(by rw [hFd]; simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; refine ⟨?_, ?_, ?_, ?_⟩ <;> (intro e0; have e1 := congrArg Γ.g.vtx e0; simp only [hx₁, hx₂, hy₁, hy₂, hγ₁, hγ₂, hc₁, hc₂, hd₁, hd₂, h12, Ne.symm h12, h1c, Ne.symm h1c, h2c, Ne.symm h2c, h1c', Ne.symm h1c', h2c', Ne.symm h2c', hcc', Ne.symm hcc', h1u, Ne.symm h1u, h2u, Ne.symm h2u, huc, Ne.symm huc, huc', Ne.symm huc'] at e1 <;> first | exact yx₁ e0 | exact yx₁ e0.symm | exact yγ₁ e0 | exact yγ₁ e0.symm | exact yx₂ e0 | exact yx₂ e0.symm | exact yγ₂ e0 | exact yγ₂ e0.symm | exact xγ₁ e0 | exact xγ₁ e0.symm | exact xγ₂ e0 | exact xγ₂ e0.symm | exact hc e0 | exact hc e0.symm | exact hdne e0 | exact hdne e0.symm)), by rw [hx₁]; exact h1u⟩
      · right; rw [hpy]; exact ⟨(by rw [hFd]; simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; refine ⟨?_, ?_, ?_, ?_⟩ <;> (intro e0; have e1 := congrArg Γ.g.vtx e0; simp only [hx₁, hx₂, hy₁, hy₂, hγ₁, hγ₂, hc₁, hc₂, hd₁, hd₂, h12, Ne.symm h12, h1c, Ne.symm h1c, h2c, Ne.symm h2c, h1c', Ne.symm h1c', h2c', Ne.symm h2c', hcc', Ne.symm hcc', h1u, Ne.symm h1u, h2u, Ne.symm h2u, huc, Ne.symm huc, huc', Ne.symm huc'] at e1 <;> first | exact yx₁ e0 | exact yx₁ e0.symm | exact yγ₁ e0 | exact yγ₁ e0.symm | exact yx₂ e0 | exact yx₂ e0.symm | exact yγ₂ e0 | exact yγ₂ e0.symm | exact xγ₁ e0 | exact xγ₁ e0.symm | exact xγ₂ e0 | exact xγ₂ e0.symm | exact hc e0 | exact hc e0.symm | exact hdne e0 | exact hdne e0.symm)), by rw [hc₁]; exact Ne.symm huc⟩
  have hFvtx : ∀ z ∈ F, Γ.g.vtx z ≠ u := by
    intro z hz
    rw [hFd] at hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with e | e | e | e <;> rw [e]
    · rw [hy₁]; exact h1u
    · rw [hc₂]; exact Ne.symm huc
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
  have uc₂ := key c₂ (by rw [hFd]; simp)
  have ud₁ := key d₁ (by rw [hFd]; simp)
  have ud₂ := key d₂ (by rw [hFd]; simp)
  -- the half-edge count
  have hFc : F.card = 4 := by
    rw [hFd, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair hdne]
    all_goals (simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; repeat' constructor)
    all_goals (intro e0; have e1 := congrArg Γ.g.vtx e0; simp only [hx₁, hx₂, hy₁, hy₂, hγ₁, hγ₂, hc₁, hc₂, hd₁, hd₂, h12, Ne.symm h12, h1c, Ne.symm h1c, h2c, Ne.symm h2c, h1c', Ne.symm h1c', h2c', Ne.symm h2c', hcc', Ne.symm hcc', h1u, Ne.symm h1u, h2u, Ne.symm h2u, huc, Ne.symm huc, huc', Ne.symm huc'] at e1 <;> first | exact yx₁ e0 | exact yx₁ e0.symm | exact yγ₁ e0 | exact yγ₁ e0.symm | exact yx₂ e0 | exact yx₂ e0.symm | exact yγ₂ e0 | exact yγ₂ e0.symm | exact xγ₁ e0 | exact xγ₁ e0.symm | exact xγ₂ e0 | exact xγ₂ e0.symm | exact hc e0 | exact hc e0.symm | exact hdne e0 | exact hdne e0.symm)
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
  -- adjacencies common to all cases
  have Ld : LegAdj Γ u (.quark gc') c' ∧ LegAdj Γ u (.antiquark gc') c' := by
    rcases hdf with ⟨f1, f2⟩ | ⟨f1, f2⟩
    · exact ⟨⟨Γ.g.pair d₂, ud₂, by rw [hwf.dual, f2]; rfl, by rw [pinv, hd₂]⟩,
        ⟨Γ.g.pair d₁, ud₁, by rw [hwf.dual, f1]; rfl, by rw [pinv, hd₁]⟩⟩
    · exact ⟨⟨Γ.g.pair d₁, ud₁, by rw [hwf.dual, f1]; rfl, by rw [pinv, hd₁]⟩,
        ⟨Γ.g.pair d₂, ud₂, by rw [hwf.dual, f2]; rfl, by rw [pinv, hd₂]⟩⟩
  have Lg : LegAdj Γ w₁ .gluon w₂ := ⟨γ₁, hγ₁, fγ₁, by rw [hγ, hγ₂]⟩
  have Lg' : LegAdj Γ w₂ .gluon w₁ := ⟨γ₂, hγ₂, fγ₂, by rw [hpγ, hγ₁]⟩
  have sc' : Γ.side c' = !Γ.side c := by
    cases h1 : Γ.side c <;> cases h2 : Γ.side c' <;> simp only [h1, h2] at hs ⊢ <;>
      first | rfl | exact absurd rfl hs
  have cover' : ∀ v, v = u ∨ v = c' ∨ v = c ∨ v = w₁ ∨ v = w₂ := fun v => by
    rcases cover v with h | h | h | h | h
    exacts [.inl h, .inr (.inr (.inl h)), .inr (.inl h), .inr (.inr (.inr (.inl h))),
      .inr (.inr (.inr (.inr h)))]
  have cover'' : ∀ v, v = u ∨ v = c ∨ v = c' ∨ v = w₂ ∨ v = w₁ := fun v => by
    rcases cover v with h | h | h | h | h
    exacts [.inl h, .inr (.inl h), .inr (.inr (.inl h)), .inr (.inr (.inr (.inr h))),
      .inr (.inr (.inr (.inl h)))]
  have cover''' : ∀ v, v = u ∨ v = c' ∨ v = c ∨ v = w₂ ∨ v = w₁ := fun v => by
    rcases cover v with h | h | h | h | h
    exacts [.inl h, .inr (.inr (.inl h)), .inr (.inl h), .inr (.inr (.inr (.inr h))),
      .inr (.inr (.inr (.inl h)))]
  have bL := five_bijective huc huc' (Ne.symm h1u) (Ne.symm h2u) hcc' (Ne.symm h1c)
    (Ne.symm h2c) (Ne.symm h1c') (Ne.symm h2c') h12 cover
  have bR := five_bijective huc' huc (Ne.symm h1u) (Ne.symm h2u) (Ne.symm hcc') (Ne.symm h1c')
    (Ne.symm h2c') (Ne.symm h1c) (Ne.symm h2c) h12 cover'
  have bL' := five_bijective huc huc' (Ne.symm h2u) (Ne.symm h1u) hcc' (Ne.symm h2c)
    (Ne.symm h1c) (Ne.symm h2c') (Ne.symm h1c') (Ne.symm h12) cover''
  have bR' := five_bijective huc' huc (Ne.symm h2u) (Ne.symm h1u) (Ne.symm hcc') (Ne.symm h2c')
    (Ne.symm h1c') (Ne.symm h2c) (Ne.symm h1c) (Ne.symm h12) cover'''
  rcases GE.qqg_pair_fields hD k₁ hγ₁ fγ₁ hx₁ hy₁ xγ₁ yγ₁ (Ne.symm yx₁) with
    ⟨fx₁, fy₁⟩ | ⟨fx₁, fy₁⟩
  · -- bubble quark line `w₁ → w₂`: unprimed families
    have fx₂ : Γ.g.field x₂ = .antiquark g₁ := by rw [← px, hwf.dual, fx₁]; rfl
    obtain ⟨e₂, fy₂⟩ : g₂ = g₁ ∧ Γ.g.field y₂ = .quark g₁ := by
      rcases GE.qqg_pair_fields hD k₂ hγ₂ fγ₂ hx₂ hy₂ xγ₂ yγ₂ (Ne.symm yx₂) with
        ⟨h, -⟩ | ⟨h, h'⟩
      · rw [fx₂] at h; cases h
      · rw [fx₂] at h; have := FieldKind.antiquark.inj h; subst this; exact ⟨rfl, h'⟩
    rw [e₂] at k₂
    have fc₁ : Γ.g.field c₁ = .antiquark g₁ := by rw [← hpy, hwf.dual, fy₂]; rfl
    obtain ⟨ec, fc₂⟩ : gc = g₁ ∧ Γ.g.field c₂ = .quark g₁ := by
      rcases hcf with ⟨h, -⟩ | ⟨h, h'⟩
      · rw [fc₁] at h; cases h
      · rw [fc₁] at h; have := FieldKind.antiquark.inj h; subst this; exact ⟨rfl, h'⟩
    rw [ec] at kc
    have Ly₁ : LegAdj Γ u (.quark g₁) w₁ :=
      ⟨Γ.g.pair y₁, uy₁, by rw [hwf.dual, fy₁]; rfl, by rw [pinv, hy₁]⟩
    have Lc₂ : LegAdj Γ u (.antiquark g₁) c :=
      ⟨Γ.g.pair c₂, uc₂, by rw [hwf.dual, fc₂]; rfl, by rw [pinv, hc₂]⟩
    have Lc₁ : LegAdj Γ c (.antiquark g₁) w₂ := ⟨c₁, hc₁, fc₁, by rw [pc₁, hy₂]⟩
    have Lx : LegAdj Γ w₁ (.quark g₁) w₂ := ⟨x₁, hx₁, fx₁, by rw [px, hx₂]⟩
    refine ⟨g₁, gc', ?_⟩
    cases hsc : Γ.side c <;> cases hsw : Γ.side w₁
    · refine .inr (.inr (.inr (.inr (.inl ?_))))
      generalize hG : catEarsSelfEnergyRightFG g₁ gc' = Γ₀
      exact mem_catEarsSelfEnergyRightFG_of_adj' hD g₁ gc' hG bR hnH hTT Ld.1 Ld.2 Ly₁ Lc₂ Lc₁
        Lx Lg ku kc' kc k₁ k₂ su (by simp [sc', hsc]) hsc hsw (sw.trans hsw)
    · refine .inr (.inr (.inr (.inr (.inr (.inl ?_)))))
      generalize hG : catEarsSelfEnergyRightCut g₁ gc' = Γ₀
      exact mem_catEarsSelfEnergyRightCut_of_adj' hD g₁ gc' hG bR hnH hTT Ld.1 Ld.2 Ly₁ Lc₂ Lc₁
        Lx Lg ku kc' kc k₁ k₂ su (by simp [sc', hsc]) hsc hsw (sw.trans hsw)
    · refine .inr (.inl ?_)
      generalize hG : catEarsSelfEnergyLeftCut g₁ gc' = Γ₀
      exact mem_catEarsSelfEnergyLeftCut_of_adj' hD g₁ gc' hG bL hnH hTT Ly₁ Lc₂ Ld.1 Ld.2 Lc₁
        Lx Lg ku kc kc' k₁ k₂ su hsc (by simp [sc', hsc]) hsw (sw.trans hsw)
    · refine .inl ?_
      generalize hG : catEarsSelfEnergyLeftFG g₁ gc' = Γ₀
      exact mem_catEarsSelfEnergyLeftFG_of_adj' hD g₁ gc' hG bL hnH hTT Ly₁ Lc₂ Ld.1 Ld.2 Lc₁
        Lx Lg ku kc kc' k₁ k₂ su hsc (by simp [sc', hsc]) hsw (sw.trans hsw)
  · -- bubble quark line `w₂ → w₁`: primed families (`w₁ ↔ w₂`)
    have fx₂ : Γ.g.field x₂ = .quark g₁ := by rw [← px, hwf.dual, fx₁]; rfl
    obtain ⟨e₂, fy₂⟩ : g₂ = g₁ ∧ Γ.g.field y₂ = .antiquark g₁ := by
      rcases GE.qqg_pair_fields hD k₂ hγ₂ fγ₂ hx₂ hy₂ xγ₂ yγ₂ (Ne.symm yx₂) with
        ⟨h, h'⟩ | ⟨h, -⟩
      · rw [fx₂] at h; have := FieldKind.quark.inj h; subst this; exact ⟨rfl, h'⟩
      · rw [fx₂] at h; cases h
    rw [e₂] at k₂
    have fc₁ : Γ.g.field c₁ = .quark g₁ := by rw [← hpy, hwf.dual, fy₂]; rfl
    obtain ⟨ec, fc₂⟩ : gc = g₁ ∧ Γ.g.field c₂ = .antiquark g₁ := by
      rcases hcf with ⟨h, h'⟩ | ⟨h, -⟩
      · rw [fc₁] at h; have := FieldKind.quark.inj h; subst this; exact ⟨rfl, h'⟩
      · rw [fc₁] at h; cases h
    rw [ec] at kc
    have Ly₁ : LegAdj Γ u (.antiquark g₁) w₁ :=
      ⟨Γ.g.pair y₁, uy₁, by rw [hwf.dual, fy₁]; rfl, by rw [pinv, hy₁]⟩
    have Lc₂ : LegAdj Γ u (.quark g₁) c :=
      ⟨Γ.g.pair c₂, uc₂, by rw [hwf.dual, fc₂]; rfl, by rw [pinv, hc₂]⟩
    have Lc₁ : LegAdj Γ c (.quark g₁) w₂ := ⟨c₁, hc₁, fc₁, by rw [pc₁, hy₂]⟩
    have Lx : LegAdj Γ w₂ (.quark g₁) w₁ := ⟨x₂, hx₂, fx₂, by rw [hpx, hx₁]⟩
    refine ⟨g₁, gc', ?_⟩
    cases hsc : Γ.side c <;> cases hsw : Γ.side w₁
    · refine .inr (.inr (.inr (.inr (.inr (.inr (.inl ?_))))))
      generalize hG : catEarsSelfEnergyRight'FG g₁ gc' = Γ₀
      exact mem_catEarsSelfEnergyRight'FG_of_adj' hD g₁ gc' hG bR' hnH hTT Ld.1 Ld.2 Lc₂ Ly₁
        Lc₁ Lx Lg' ku kc' kc k₂ k₁ su (by simp [sc', hsc]) hsc (sw.trans hsw) hsw
    · refine .inr (.inr (.inr (.inr (.inr (.inr (.inr ?_))))))
      generalize hG : catEarsSelfEnergyRight'Cut g₁ gc' = Γ₀
      exact mem_catEarsSelfEnergyRight'Cut_of_adj' hD g₁ gc' hG bR' hnH hTT Ld.1 Ld.2 Lc₂ Ly₁
        Lc₁ Lx Lg' ku kc' kc k₂ k₁ su (by simp [sc', hsc]) hsc (sw.trans hsw) hsw
    · refine .inr (.inr (.inr (.inl ?_)))
      generalize hG : catEarsSelfEnergyLeft'Cut g₁ gc' = Γ₀
      exact mem_catEarsSelfEnergyLeft'Cut_of_adj' hD g₁ gc' hG bL' hnH hTT Lc₂ Ly₁ Ld.1 Ld.2
        Lc₁ Lx Lg' ku kc kc' k₂ k₁ su hsc (by simp [sc', hsc]) (sw.trans hsw) hsw
    · refine .inr (.inr (.inl ?_))
      generalize hG : catEarsSelfEnergyLeft'FG g₁ gc' = Γ₀
      exact mem_catEarsSelfEnergyLeft'FG_of_adj' hD g₁ gc' hG bL' hnH hTT Lc₂ Ly₁ Ld.1 Ld.2
        Lc₁ Lx Lg' ku kc kc' k₂ k₁ su hsc (by simp [sc', hsc]) (sw.trans hsw) hsw

/-- **[R.15a.3.E.h2j35] A self-energy entry with a chained third leg** (B67, h2j step 2b): in the
setting of [R.15a.3.p3.h6x] with the gluon line and the bubble line `x₁x₂`, if the third leg `y₂`
of `w₂` does not end at the target, its far end is a leg of a current (the other cases close the
bubble, [R.15a.3.E.h2j33]), and [R.15a.3.E.h2j34] applies. -/
theorem GE.catEarsSelfEnergy_half {Γ : CutGraph nf} (hD : Γ.IsDIS) (hkeep : ¬ Keep Γ)
    (R : GE.MomentumRouting Γ) {u p q w₁ w₂ : Fin Γ.g.nV} {gp gq g₁ g₂ : Fin nf}
    (ku : Γ.g.kind u = .target) (kp : Γ.g.kind p = .current gp) (kq : Γ.g.kind q = .current gq)
    (k₁ : Γ.g.kind w₁ = .qqg g₁) (k₂ : Γ.g.kind w₂ = .qqg g₂)
    (su : Γ.side u = true) (sp : Γ.side p = true) (sq : Γ.side q = false)
    (hup : u ≠ p) (huq : u ≠ q) (hpq : p ≠ q) (h1u : w₁ ≠ u) (h1p : w₁ ≠ p) (h1q : w₁ ≠ q)
    (h2u : w₂ ≠ u) (h2p : w₂ ≠ p) (h2q : w₂ ≠ q) (h12 : w₁ ≠ w₂)
    (cover : ∀ v, v = u ∨ v = p ∨ v = q ∨ v = w₁ ∨ v = w₂) {γ₁ γ₂ x₁ x₂ y₁ y₂ : Fin Γ.g.nH}
    (hγ₁ : Γ.g.vtx γ₁ = w₁) (fγ₁ : Γ.g.field γ₁ = .gluon)
    (hγ₂ : Γ.g.vtx γ₂ = w₂) (fγ₂ : Γ.g.field γ₂ = .gluon) (hγ : Γ.g.pair γ₁ = γ₂)
    (hx₁ : Γ.g.vtx x₁ = w₁) (hx₂ : Γ.g.vtx x₂ = w₂) (px : Γ.g.pair x₁ = x₂)
    (xγ₁ : x₁ ≠ γ₁) (xγ₂ : x₂ ≠ γ₂) (sw : Γ.side w₂ = Γ.side w₁)
    (hy₁ : Γ.g.vtx y₁ = w₁) (hW₁ : ∀ h, Γ.g.vtx h = w₁ → h = γ₁ ∨ h = x₁ ∨ h = y₁)
    (hy₂ : Γ.g.vtx y₂ = w₂) (yγ₂ : y₂ ≠ γ₂) (yx₂ : y₂ ≠ x₂)
    (hW₂ : ∀ h, Γ.g.vtx h = w₂ → h = γ₂ ∨ h = x₂ ∨ h = y₂)
    (hy₂u : Γ.g.vtx (Γ.g.pair y₂) ≠ u) : catEarsN4 Γ := by
  have pinv := Γ.g.pair_invol
  have hpy : Γ.g.pair (Γ.g.pair y₂) = y₂ := pinv y₂
  rcases cover (Γ.g.vtx (Γ.g.pair y₂)) with e | e | e | e | e
  · exact absurd e hy₂u
  · exact GE.catEarsSelfEnergy_inner hD hkeep R hup huq hpq h1u h1p h1q h2u h2p h2q h12 cover ku
      kp kq k₁ k₂ su sw (by rw [sp, sq]; decide) hγ₁ fγ₁ hγ₂ fγ₂ hγ hx₁ hx₂ px xγ₁ xγ₂ hy₂ yγ₂
      yx₂ hW₂ e hpy
  · have cover' : ∀ v, v = u ∨ v = q ∨ v = p ∨ v = w₁ ∨ v = w₂ := fun v => by
      rcases cover v with h | h | h | h | h
      exacts [.inl h, .inr (.inr (.inl h)), .inr (.inl h), .inr (.inr (.inr (.inl h))),
        .inr (.inr (.inr (.inr h)))]
    exact GE.catEarsSelfEnergy_inner hD hkeep R huq hup (Ne.symm hpq) h1u h1q h1p h2u h2q h2p
      h12 cover' ku kq kp k₁ k₂ su sw (by rw [sq, sp]; decide) hγ₁ fγ₁ hγ₂ fγ₂ hγ hx₁ hx₂ px
      xγ₁ xγ₂ hy₂ yγ₂ yx₂ hW₂ e hpy
  · exfalso
    rcases hW₁ _ e with e' | e' | e'
    · exact yγ₂ (by rw [← hpy, e', hγ])
    · exact yx₂ (by rw [← hpy, e', px])
    · have hy₁' : Γ.g.pair y₁ = y₂ := by rw [← e', hpy]
      exact GE.false_of_bubble_closed hD ku k₁ k₂ hγ₁ hγ₂ hγ hx₁ hx₂ px hy₁ hy₂ hW₁ hW₂
        (.inr hy₁') (.inr e')
  · exfalso
    rcases hW₂ _ e with e' | e' | e'
    · have := congrArg Γ.g.vtx (show y₂ = γ₁ by rw [← hpy, e', ← hγ, pinv])
      rw [hy₂, hγ₁] at this; exact h12 this.symm
    · have := congrArg Γ.g.vtx (show y₂ = x₁ by rw [← hpy, e', ← px, pinv])
      rw [hy₂, hx₁] at this; exact h12 this.symm
    · exact hD.wf.no_external y₂ e'

/-- **[R.15a.3.E.h2j36] Self-energy entries on the gluon line are N4** (B67, h2j step 2b): in
the setting of [R.15a.3.p3.h6x] (`GE.noCt_entry_vertices`), if `Γ` fails `Keep`, its gluon legs
form the line `γ₁`–`γ₂` and the entry is a self-energy, `Γ` is an N4 labelling: the bubble line
`x₁x₂` ([R.15a.3.E.h2j15]) is uncut, a third leg not at the target is chained to a current
([R.15a.3.E.h2j35], either orientation), and both at the target close the bubble
([R.15a.3.E.h2j33]). -/
theorem GE.catEarsSelfEnergy_classify {Γ : CutGraph nf} (hΓ : Γ ∈ disGraphs nf 2)
    (hct : ∀ v, (Γ.g.kind v).ctOrder = none) (hkeep : ¬ Keep Γ) (R : GE.MomentumRouting Γ)
    {e : GE.UVSub Γ} (he : e ∈ GE.uvSubsOf R) (hk : e.kind = .selfEnergy)
    {u p q w₁ w₂ : Fin Γ.g.nV} {gp gq g₁ g₂ : Fin nf}
    (ku : Γ.g.kind u = .target) (kp : Γ.g.kind p = .current gp) (kq : Γ.g.kind q = .current gq)
    (k₁ : Γ.g.kind w₁ = .qqg g₁) (k₂ : Γ.g.kind w₂ = .qqg g₂)
    (su : Γ.side u = true) (sp : Γ.side p = true) (sq : Γ.side q = false)
    (hup : u ≠ p) (huq : u ≠ q) (hpq : p ≠ q) (h1u : w₁ ≠ u) (h1p : w₁ ≠ p) (h1q : w₁ ≠ q)
    (h2u : w₂ ≠ u) (h2p : w₂ ≠ p) (h2q : w₂ ≠ q) (h12 : w₁ ≠ w₂)
    (cover : ∀ v, v = u ∨ v = p ∨ v = q ∨ v = w₁ ∨ v = w₂) {γ₁ γ₂ : Fin Γ.g.nH}
    (hγ₁ : Γ.g.vtx γ₁ = w₁) (fγ₁ : Γ.g.field γ₁ = .gluon)
    (hγ₂ : Γ.g.vtx γ₂ = w₂) (fγ₂ : Γ.g.field γ₂ = .gluon) (hγ : Γ.g.pair γ₁ = γ₂) :
    catEarsN4 Γ := by
  have hD : Γ.IsDIS := by
    simp only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hΓ; exact hΓ.1
  have pinv := Γ.g.pair_invol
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
  obtain ⟨x₁, x₂, hx₁, hx₂, px, xγ₁, xγ₂, hl₁, -⟩ :=
    GE.selfEnergy_quarkLine_of_pair hΓ hct R he hk h12 hw₁ hw₂ hall hγ₁ fγ₁ hγ₂ fγ₂ hγ
  have sw : Γ.side w₂ = Γ.side w₁ := by
    have s := GE.uvSubsOf_loop_side_eq hD.wf R he hl₁
    rw [hx₁, px, hx₂] at s; exact s.symm
  obtain ⟨y₁, hy₁, yγ₁, yx₁, hW₁⟩ := GE.qqg_third_leg hD R k₁ hγ₁ hx₁ xγ₁
  obtain ⟨y₂, hy₂, yγ₂, yx₂, hW₂⟩ := GE.qqg_third_leg hD R k₂ hγ₂ hx₂ xγ₂
  by_cases hy₂u : Γ.g.vtx (Γ.g.pair y₂) = u
  · by_cases hy₁u : Γ.g.vtx (Γ.g.pair y₁) = u
    · exact (GE.false_of_bubble_closed hD ku k₁ k₂ hγ₁ hγ₂ hγ hx₁ hx₂ px hy₁ hy₂ hW₁ hW₂
        (.inl hy₁u) (.inl hy₂u)).elim
    · have cover' : ∀ v, v = u ∨ v = p ∨ v = q ∨ v = w₂ ∨ v = w₁ := fun v => by
        rcases cover v with h | h | h | h | h
        exacts [.inl h, .inr (.inl h), .inr (.inr (.inl h)), .inr (.inr (.inr (.inr h))),
          .inr (.inr (.inr (.inl h)))]
      have hpγ : Γ.g.pair γ₂ = γ₁ := by rw [← hγ, pinv]
      have hpx : Γ.g.pair x₂ = x₁ := by rw [← px, pinv]
      exact GE.catEarsSelfEnergy_half hD hkeep R ku kp kq k₂ k₁ su sp sq hup huq hpq h2u h2p h2q
        h1u h1p h1q (Ne.symm h12) cover' hγ₂ fγ₂ hγ₁ fγ₁ hpγ hx₂ hx₁ hpx xγ₂ xγ₁ sw.symm hy₂ hW₂
        hy₁ yγ₁ yx₁ hW₁ hy₁u
  · exact GE.catEarsSelfEnergy_half hD hkeep R ku kp kq k₁ k₂ su sp sq hup huq hpq h1u h1p h1q
      h2u h2p h2q h12 cover hγ₁ fγ₁ hγ₂ fγ₂ hγ hx₁ hx₂ px xγ₁ xγ₂ sw hy₁ hW₁ hy₂ yγ₂ yx₂ hW₂ hy₂u

/-- **[R.15a.3.E.h2j37] Ordinary classification at `k = 2`** (B67, h2j): a graph of
`disGraphs nf 2` without counterterm vertex that fails [R.15a.3.keep] and has a UV entry `e` is
a labelling of an N1 family (vertex entry, gluon line, [R.15a.3.E.h2j27]), an N2 family (vertex
entry, both gluons at the target, [R.15a.3.E.h2j31]) or an N4 family (self-energy entry,
[R.15a.3.E.h2j36]); a self-energy entry with both gluons at the target is impossible
([R.15a.3.E.h2j22]). -/
theorem GE.catEars_ordinary_classify {Γ : CutGraph nf} (hΓ : Γ ∈ disGraphs nf 2)
    (hct : ∀ v, (Γ.g.kind v).ctOrder = none) (hkeep : ¬ Keep Γ) (R : GE.MomentumRouting Γ)
    {e : GE.UVSub Γ} (he : e ∈ GE.uvSubsOf R) :
    (∃ f g, Γ ∈ labellings (catEarsVertexLeftFG f g) ∨
      Γ ∈ labellings (catEarsVertexRightFG f g)) ∨
    (∃ f g, Γ ∈ labellings (catEarsTriangleLeftFG f g) ∨
      Γ ∈ labellings (catEarsTriangleRightFG f g)) ∨
    catEarsN4 Γ := by
  have hD : Γ.IsDIS := by
    simp only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hΓ; exact hΓ.1
  obtain ⟨u, p, q, w₁, w₂, gp, gq, g₁, g₂, ku, kp, kq, k₁, k₂, su, sp, sq, hup, huq, hpq, h1u,
    h1p, h1q, h2u, h2p, h2q, h12, cover⟩ := GE.noCt_entry_vertices hΓ hct R he
  obtain ⟨γ₁, hγ₁, fγ₁⟩ := GE.exists_gluon_of_qqg hD.wf hD k₁
  obtain ⟨γ₂, hγ₂, fγ₂⟩ := GE.exists_gluon_of_qqg hD.wf hD k₂
  rcases GE.gluon_line_or_target hD kp kq k₁ k₂ cover hγ₁ fγ₁ hγ₂ fγ₂ with hγ | ⟨h₁, h₂⟩
  · cases hk : e.kind
    · exact .inl (GE.catEarsVertex_classify hΓ hct hkeep R he hk ku kp kq k₁ k₂ su sp sq hup
        huq hpq h1u h1p h1q h2u h2p h2q h12 cover hγ₁ fγ₁ hγ₂ fγ₂ hγ)
    · exact .inr (.inr (GE.catEarsSelfEnergy_classify hΓ hct hkeep R he hk ku kp kq k₁ k₂ su sp
        sq hup huq hpq h1u h1p h1q h2u h2p h2q h12 cover hγ₁ fγ₁ hγ₂ fγ₂ hγ))
  · cases hk : e.kind
    · exact .inr (.inl (GE.catEarsTriangle_classify hΓ hct R he hk ku kp kq k₁ k₂ su sp sq hup
        huq hpq h1u h1p h1q h2u h2p h2q h12 cover hγ₁ fγ₁ hγ₂ fγ₂ h₁ h₂))
    · exact (GE.false_of_selfEnergy_gluons_target hΓ R he hk ku kp kq k₁ k₂ cover hγ₁ fγ₁ hγ₂
        fγ₂ h₁ h₂).elim

end DISFact.CtGraphs
