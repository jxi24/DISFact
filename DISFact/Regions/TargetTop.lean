import DISFact.Regions.RegionDec
import DISFact.Regions.Approximator

/-!
# Chapter 5 — Regions: the target-only region is the top region (B32 (g), `gPower ≤ 2`)

With the target condition of [RG.5] (decision of the project lead, 2026-12-07, B32 (g)): in a DIS
graph, if some region exists and `{T}` satisfies the hard-part clause of [RG.5a], then
`{T}` is a region [RG.T8] and the top region [RG.T9]. At
`gPower ≤ 2` its approximation is a single term (`h1` of [P4.d1.17]) [RG.T10]. The core is
[RG.T7]: if the target has only gluon legs, it has at most two of them (the photon vertices need
a `qqg` vertex, which carries one gluon, and the only other inner vertex has `g_s` power `1`).
-/

namespace DISFact

variable {nf : ℕ}

namespace CutGraph

variable {Γ : CutGraph nf}

/-- **[RG.T1]** In a DIS graph, the species of a half-edge at a vertex with a signature belongs to
that signature. -/
theorem IsDISBase.field_mem_sig (hD : Γ.IsDISBase) {e : Fin Γ.g.nH} {x : Fin Γ.g.nV}
    (hx : Γ.g.vtx e = x) {sig : Multiset (FieldKind nf)}
    (hsig : (Γ.g.kind x).signature = some sig) : Γ.g.field e ∈ sig := by
  rcases hD.wf.signature x sig hsig with h | ⟨a, ha, _⟩
  · rw [← h]
    exact Multiset.mem_map_of_mem _ (by simp [FGraph.halfEdgesAt, hx])
  · exact absurd ha (hD.no_pdfOp x a)

/-- **[RG.T2]** In a DIS graph, the number of half-edges of species `φ` at a vertex is at most the
multiplicity of `φ` in its signature. -/
theorem IsDISBase.card_le_count (hD : Γ.IsDISBase) {x : Fin Γ.g.nV} {sig : Multiset (FieldKind nf)}
    (hsig : (Γ.g.kind x).signature = some sig) (φ : FieldKind nf) {S : Finset (Fin Γ.g.nH)}
    (hS : ∀ e ∈ S, Γ.g.vtx e = x ∧ Γ.g.field e = φ) : S.card ≤ sig.count φ := by
  classical
  rcases hD.wf.signature x sig hsig with h | ⟨a, ha, _⟩
  · rw [← h, Multiset.count_map]
    calc S.card ≤ ((Γ.g.halfEdgesAt x).filter fun e => φ = Γ.g.field e).card :=
          Finset.card_le_card fun e he => by
            simp [FGraph.halfEdgesAt, (hS e he).1, (hS e he).2]
      _ = _ := by rw [Finset.card_def, Finset.filter_val]
  · exact absurd ha (hD.no_pdfOp x a)

/-- **[RG.T3]** Two distinct vertices carry at most the total `g_s` power. -/
theorem gPower_add_le {x y : Fin Γ.g.nV} (hxy : x ≠ y) :
    (Γ.g.kind x).gPower + (Γ.g.kind y).gPower ≤ Γ.g.gPower := by
  have hsum : ∑ v ∈ ({x, y} : Finset (Fin Γ.g.nV)), (Γ.g.kind v).gPower ≤ Γ.g.gPower :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => Nat.zero_le _
  rwa [Finset.sum_insert (by simpa using hxy), Finset.sum_singleton] at hsum

/-- **[RG.T4]** In a DIS graph, an inner vertex has a line to a non-target vertex (the first step
of its path to a photon vertex, `photon_reach`). -/
theorem IsDISBase.exists_step_of_inner (hD : Γ.IsDISBase) {x : Fin Γ.g.nV} (hx : Γ.Inner x) :
    ∃ e, Γ.g.vtx e = x ∧ Γ.g.kind (Γ.g.vtx (Γ.g.pair e)) ≠ .target := by
  obtain ⟨w, f, hw, hp⟩ := hD.photon_reach x hx.1
  rcases hp.cases_head with rfl | ⟨c, ⟨_, hc, e, he, he'⟩, _⟩
  · rw [hx.2] at hw; exact absurd hw (by simp)
  · exact ⟨e, he, he' ▸ hc⟩

/-- **[RG.T5]** If a DIS graph has an inner vertex, some inner vertex has a quark-like half-edge
(the last inner vertex on a path to a photon vertex, [RG.D12a]). -/
theorem IsDISBase.exists_inner_quark (hD : Γ.IsDISBase) {x : Fin Γ.g.nV} (hx : Γ.Inner x) :
    ∃ y e, Γ.Inner y ∧ Γ.g.vtx e = y ∧ isQuarkLike (Γ.g.field e) := by
  obtain ⟨w, f, hw, hp⟩ := hD.photon_reach x hx.1
  obtain ⟨a, b, ⟨_, hb, e, he, he'⟩, ha, hnb⟩ := exists_boundary_step hp Γ.Inner hx
    (fun h => by rw [h.2] at hw; simp at hw)
  rcases hpf : (Γ.g.kind b).photonFlavor with _ | g
  · exact absurd ⟨hb, hpf⟩ hnb
  · exact ⟨a, e, ha, he, isQuarkLike_of_photon hD.wf hpf he'⟩

/-- **[RG.T6]** A gluon leg of the target ends at an inner vertex, on a gluon half-edge. -/
theorem IsDISBase.inner_of_gluon_leg (hD : Γ.IsDISBase) {e : Fin Γ.g.nH}
    (he : Γ.g.kind (Γ.g.vtx e) = .target) (hg : Γ.g.field e = .gluon) :
    Γ.Inner (Γ.g.vtx (Γ.g.pair e)) ∧ Γ.g.field (Γ.g.pair e) = .gluon := by
  refine ⟨⟨hD.wf.no_target_selfloop e he, ?_⟩, by rw [hD.wf.dual, hg]; rfl⟩
  rcases hpf : (Γ.g.kind (Γ.g.vtx (Γ.g.pair e))).photonFlavor with _ | f
  · rfl
  · have := isQuarkLike_of_photon hD.wf hpf rfl
    rw [hg] at this
    simp [isQuarkLike] at this

/-- **[RG.T6a]** A leg of the target in a DIS graph is not an eikonal line. -/
theorem IsDISBase.leg_ne_eikonal (hD : Γ.IsDISBase) {e : Fin Γ.g.nH}
    (he : Γ.g.kind (Γ.g.vtx e) = .target) : Γ.g.field e ≠ .eikonal := by
  intro hfe
  have hvt := hD.wf.no_target_selfloop e he
  have hd : Γ.g.field (Γ.g.pair e) = .eikonal := by rw [hD.wf.dual, hfe]; rfl
  cases hkv : Γ.g.kind (Γ.g.vtx (Γ.g.pair e)) <;>
    first
    | exact hvt hkv
    | exact hD.no_eikonal _ hkv
    | exact hD.no_pdfOp _ _ hkv
    | (have hm := hD.field_mem_sig (e := Γ.g.pair e) rfl (by rw [hkv]; rfl)
       rw [hd] at hm
       simp [VertexKind.signature] at hm)

/-- **[RG.T7a]** At `gPower ≤ 2`, with a `qqg` vertex `y`, three target gluon legs `a, b, c`
whose other ends `z` (of `b` and `c`) differ from `y`, and the end of `a` at `y` or `z`, are
impossible. -/
theorem IsDISBase.no_three_gluon_legs_aux (hD : Γ.IsDISBase) (hk : Γ.g.gPower ≤ 2) {y : Fin Γ.g.nV}
    (hy : Γ.Inner y) {f : Fin nf} (hyf : Γ.g.kind y = .qqg f) {a b c : Fin Γ.g.nH}
    (hta : Γ.g.kind (Γ.g.vtx a) = .target) (htb : Γ.g.kind (Γ.g.vtx b) = .target)
    (htc : Γ.g.kind (Γ.g.vtx c) = .target) (hga : Γ.g.field a = .gluon)
    (hgb : Γ.g.field b = .gluon) (hgc : Γ.g.field c = .gluon) (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) (hby : Γ.g.vtx (Γ.g.pair b) ≠ y)
    (hbc' : Γ.g.vtx (Γ.g.pair c) = Γ.g.vtx (Γ.g.pair b))
    (ha : Γ.g.vtx (Γ.g.pair a) = y ∨ Γ.g.vtx (Γ.g.pair a) = Γ.g.vtx (Γ.g.pair b)) : False := by
  classical
  have hinj : ∀ p q : Fin Γ.g.nH, Γ.g.pair p = Γ.g.pair q → p = q := fun p q h => by
    simpa [Γ.g.pair_invol] using congrArg Γ.g.pair h
  set z := Γ.g.vtx (Γ.g.pair b) with hzdef
  obtain ⟨hiz, hpb⟩ := hD.inner_of_gluon_leg htb hgb
  obtain ⟨-, hpc⟩ := hD.inner_of_gluon_leg htc hgc
  obtain ⟨-, hpa⟩ := hD.inner_of_gluon_leg hta hga
  -- `z` has `g_s` power at most `1`
  have hzP : (Γ.g.kind z).gPower ≤ 1 := by
    have := gPower_add_le (Γ := Γ) hby
    have hy1 : (Γ.g.kind y).gPower = 1 := by rw [hyf]; rfl
    omega
  -- `z` carries two gluon half-edges, so it is a `ggg` vertex
  have hpbc : Γ.g.pair b ≠ Γ.g.pair c := fun h => hbc (hinj _ _ h)
  have hcnt : ∀ sig, (Γ.g.kind z).signature = some sig → 2 ≤ sig.count .gluon := by
    intro sig hs
    have := hD.card_le_count hs .gluon (S := {Γ.g.pair b, Γ.g.pair c}) (by
      intro e he
      simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl
      · exact ⟨rfl, hpb⟩
      · exact ⟨hbc', hpc⟩)
    rwa [Finset.card_pair hpbc] at this
  have hct := hD.wf.ct_pos z
  have hz : Γ.g.kind z = .ggg := by
    cases hkz : Γ.g.kind z <;>
      first
      | rfl
      | exact absurd hkz hiz.1
      | exact absurd hkz (hD.no_eikonal z)
      | exact absurd hkz (hD.no_pdfOp z _)
      | (exfalso; have := hiz.2; rw [hkz] at this; simp at this; done)
      | (exfalso; have := hcnt _ (by rw [hkz]; rfl); simp at this; done)
      | (exfalso; rw [hkz] at hzP; simp [VertexKind.gPower] at hzP; done)
      | (exfalso; have := hct _ (by rw [hkz]; rfl); rw [hkz] at hzP
         simp only [VertexKind.gPower] at hzP; omega)
  -- four distinct gluon half-edges at `z` are impossible
  have hfour : ∀ p q r s : Fin Γ.g.nH, Γ.g.vtx p = z → Γ.g.vtx q = z → Γ.g.vtx r = z →
      Γ.g.vtx s = z → Γ.g.field p = .gluon → Γ.g.field q = .gluon → Γ.g.field r = .gluon →
      Γ.g.field s = .gluon → p ≠ q → p ≠ r → p ≠ s → q ≠ r → q ≠ s → r ≠ s → False := by
    intro p q r s hp hq hr hs gp gq gr gs hpq hpr hps hqr hqs hrs
    have := hD.card_le_count (x := z) (by rw [hz]; rfl) .gluon (S := {p, q, r, s}) (by
      intro e he
      simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl | rfl <;> simp_all)
    rw [Finset.card_insert_of_notMem (by simp [hpq, hpr, hps]),
      Finset.card_insert_of_notMem (by simp [hqr, hqs]), Finset.card_pair hrs] at this
    simp at this
  -- the first step of `z` towards a photon vertex
  obtain ⟨e, hez, hent⟩ := hD.exists_step_of_inner hiz
  have hge : Γ.g.field e = .gluon := by
    have hm := hD.field_mem_sig hez (by rw [hz]; rfl)
    simpa [VertexKind.signature] using hm
  have hgpe : Γ.g.field (Γ.g.pair e) = .gluon := by rw [hD.wf.dual, hge]; rfl
  -- `e` is not the other end of a target leg
  have hne : ∀ p, Γ.g.kind (Γ.g.vtx p) = .target → e ≠ Γ.g.pair p := by
    rintro p hp rfl
    rw [Γ.g.pair_invol] at hent
    exact hent hp
  have hzt : Γ.g.kind z ≠ .target := hiz.1
  have hpne : ∀ p, Γ.g.kind (Γ.g.vtx p) = .target → Γ.g.pair e ≠ Γ.g.pair p := by
    intro p hp h
    have := hinj _ _ h
    subst this
    apply hzt
    rw [hzdef, ← hez]
    exact hp
  rcases ha with hay | haz
  swap
  · exact hfour _ _ _ _ haz rfl hbc' hez hpa hpb hpc hge
      (fun h => hab (hinj _ _ h)) (fun h => hac (hinj _ _ h)) (hne a hta).symm hpbc
      (hne b htb).symm (hne c htc).symm
  set w := Γ.g.vtx (Γ.g.pair e) with hwdef
  rcases hpf : (Γ.g.kind w).photonFlavor with _ | g
  · have hiw : Γ.Inner w := ⟨hent, hpf⟩
    by_cases hwz : w = z
    · exact hfour _ _ _ _ rfl hbc' hez hwz hpb hpc hge hgpe hpbc (hne b htb).symm
        (hpne b htb).symm (hne c htc).symm (hpne c htc).symm
        (fun h => hD.wf.no_external e h.symm)
    by_cases hwy : w = y
    · have := hD.card_le_count (x := y) (by rw [hyf]; rfl) .gluon
        (S := {Γ.g.pair a, Γ.g.pair e}) (by
          intro p hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl
          · exact ⟨hay, hpa⟩
          · exact ⟨hwy, hgpe⟩)
      rw [Finset.card_pair (hpne a hta).symm] at this
      simp at this
    · exact hD.not_three_inner hk hy hiz hiw (Ne.symm hby) (Ne.symm hwy) (Ne.symm hwz)
  · have := isQuarkLike_of_photon hD.wf hpf rfl
    rw [hge] at this
    simp [isQuarkLike] at this

/-- **[RG.T7] At `gPower ≤ 2` the target has at most two gluon legs**: three distinct gluon legs
of the target are impossible. -/
theorem IsDISBase.no_three_gluon_legs (hD : Γ.IsDISBase) (hk : Γ.g.gPower ≤ 2) {h₁ h₂ h₃ : Fin Γ.g.nH}
    (ht₁ : Γ.g.kind (Γ.g.vtx h₁) = .target) (ht₂ : Γ.g.kind (Γ.g.vtx h₂) = .target)
    (ht₃ : Γ.g.kind (Γ.g.vtx h₃) = .target) (hg₁ : Γ.g.field h₁ = .gluon)
    (hg₂ : Γ.g.field h₂ = .gluon) (hg₃ : Γ.g.field h₃ = .gluon) (h12 : h₁ ≠ h₂)
    (h13 : h₁ ≠ h₃) (h23 : h₂ ≠ h₃) : False := by
  classical
  have hinj : ∀ p q : Fin Γ.g.nH, Γ.g.pair p = Γ.g.pair q → p = q := fun p q h => by
    simpa [Γ.g.pair_invol] using congrArg Γ.g.pair h
  obtain ⟨hi₁, hp₁⟩ := hD.inner_of_gluon_leg ht₁ hg₁
  obtain ⟨hi₂, hp₂⟩ := hD.inner_of_gluon_leg ht₂ hg₂
  obtain ⟨hi₃, hp₃⟩ := hD.inner_of_gluon_leg ht₃ hg₃
  obtain ⟨y, ey, hy, hey, hqy⟩ := hD.exists_inner_quark hi₁
  have hgy := Γ.g.gPower_kind_le y
  have hct := hD.wf.ct_pos y
  have hyk : (∃ f, Γ.g.kind y = .qqg f) ∨ (∃ f j, Γ.g.kind y = .ctQuark f j ∧ 1 ≤ j) := by
    cases hky : Γ.g.kind y <;>
      first
      | exact Or.inl ⟨_, rfl⟩
      | exact Or.inr ⟨_, _, rfl, hct _ (by rw [hky]; rfl)⟩
      | exact absurd hky hy.1
      | exact absurd hky (hD.no_eikonal y)
      | exact absurd hky (hD.no_pdfOp y _)
      | (exfalso; have := hy.2; rw [hky] at this; simp at this; done)
      | (exfalso; have := hct _ (by rw [hky]; rfl); rw [hky] at hgy
         simp only [VertexKind.gPower] at hgy; omega)
      | (exfalso; have hm := hD.field_mem_sig hey (by rw [hky]; rfl)
         cases hf : Γ.g.field ey <;> simp_all [isQuarkLike, VertexKind.signature])
  rcases hyk with ⟨f, hyf⟩ | ⟨f, j, hyf, hj⟩
  · -- `y` is a `qqg` vertex: one gluon half-edge
    have hy1 : ∀ p q, Γ.g.vtx (Γ.g.pair p) = y → Γ.g.vtx (Γ.g.pair q) = y →
        Γ.g.field (Γ.g.pair p) = .gluon → Γ.g.field (Γ.g.pair q) = .gluon → p = q := by
      intro p q hp hq gp gq
      by_contra hpq
      have := hD.card_le_count (x := y) (by rw [hyf]; rfl) .gluon
        (S := {Γ.g.pair p, Γ.g.pair q}) (by
          intro e he
          simp only [Finset.mem_insert, Finset.mem_singleton] at he
          rcases he with rfl | rfl
          · exact ⟨hp, gp⟩
          · exact ⟨hq, gq⟩)
      rw [Finset.card_pair fun h => hpq (hinj _ _ h)] at this
      simp at this
    have heq : ∀ p q, Γ.Inner (Γ.g.vtx (Γ.g.pair p)) → Γ.Inner (Γ.g.vtx (Γ.g.pair q)) →
        Γ.g.vtx (Γ.g.pair p) ≠ y → Γ.g.vtx (Γ.g.pair q) ≠ y →
        Γ.g.vtx (Γ.g.pair q) = Γ.g.vtx (Γ.g.pair p) := by
      intro p q hip hiq hpy hqy
      by_contra hpq
      exact hD.not_three_inner hk hy hip hiq (Ne.symm hpy) (Ne.symm hqy) (Ne.symm hpq)
    have aux := @IsDISBase.no_three_gluon_legs_aux _ _ hD hk y hy f hyf
    by_cases hv₁ : Γ.g.vtx (Γ.g.pair h₁) = y
    · have hv₂ : Γ.g.vtx (Γ.g.pair h₂) ≠ y := fun h => h12 (hy1 _ _ hv₁ h hp₁ hp₂)
      have hv₃ : Γ.g.vtx (Γ.g.pair h₃) ≠ y := fun h => h13 (hy1 _ _ hv₁ h hp₁ hp₃)
      exact aux ht₁ ht₂ ht₃ hg₁ hg₂ hg₃ h12 h13 h23 hv₂ (heq _ _ hi₂ hi₃ hv₂ hv₃) (.inl hv₁)
    by_cases hv₂ : Γ.g.vtx (Γ.g.pair h₂) = y
    · have hv₃ : Γ.g.vtx (Γ.g.pair h₃) ≠ y := fun h => h23 (hy1 _ _ hv₂ h hp₂ hp₃)
      exact aux ht₂ ht₁ ht₃ hg₂ hg₁ hg₃ (Ne.symm h12) h23 h13 hv₁ (heq _ _ hi₁ hi₃ hv₁ hv₃)
        (.inl hv₂)
    by_cases hv₃ : Γ.g.vtx (Γ.g.pair h₃) = y
    · exact aux ht₃ ht₁ ht₂ hg₃ hg₁ hg₂ (Ne.symm h13) (Ne.symm h23) h12 hv₁
        (heq _ _ hi₁ hi₂ hv₁ hv₂) (.inl hv₃)
    · exact aux ht₁ ht₂ ht₃ hg₁ hg₂ hg₃ h12 h13 h23 hv₂ (heq _ _ hi₂ hi₃ hv₂ hv₃)
        (.inr (heq _ _ hi₂ hi₁ hv₂ hv₁))
  · -- `y` is a quark counterterm (`g_s` power `≥ 2`): it is the only inner vertex, but it has no
    -- gluon half-edge
    have hv₁ : Γ.g.vtx (Γ.g.pair h₁) = y := by
      by_contra hne
      have h2 := gPower_add_le (Γ := Γ) hne
      have h3 := hD.one_le_gPower_of_inner hi₁
      have h4 : (Γ.g.kind y).gPower = 2 * j := by rw [hyf]; rfl
      omega
    have hm := hD.field_mem_sig hv₁ (by rw [hyf]; rfl)
    rw [hp₁] at hm
    simp at hm

/-- **[RG.T7b]** An inner vertex with `g_s` power `1` has at most three half-edges. -/
theorem IsDISBase.not_four_halfEdges (hD : Γ.IsDISBase) {x : Fin Γ.g.nV} (hx : Γ.Inner x)
    (hp : (Γ.g.kind x).gPower = 1) {a b c d : Fin Γ.g.nH} (ha : Γ.g.vtx a = x) (hb : Γ.g.vtx b = x)
    (hc : Γ.g.vtx c = x) (hd : Γ.g.vtx d = x) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) : False := by
  classical
  have hcard : ({a, b, c, d} : Finset (Fin Γ.g.nH)).card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [hab, hac, had]),
      Finset.card_insert_of_notMem (by simp [hbc, hbd]), Finset.card_pair hcd]
  have hsub : ({a, b, c, d} : Finset (Fin Γ.g.nH)) ⊆ Γ.g.halfEdgesAt x := by
    intro e he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl <;> simp [FGraph.halfEdgesAt, *]
  have h4 := Finset.card_le_card hsub
  rw [hcard] at h4
  have key : ∀ sig, (Γ.g.kind x).signature = some sig → 4 ≤ sig.card := by
    intro sig hs
    rcases hD.wf.signature x sig hs with h | ⟨p, hp', _⟩
    · rw [← h, Multiset.card_map]; exact h4
    · exact absurd hp' (hD.no_pdfOp x p)
  have hct := hD.wf.ct_pos x
  cases hk : Γ.g.kind x <;> rw [hk] at hp key hct <;>
    first
    | exact hx.1 hk
    | exact hD.no_eikonal x hk
    | exact hD.no_pdfOp x _ hk
    | (have := key _ rfl; simp at this; done)
    | (have := hct _ rfl; simp only [VertexKind.gPower] at hp; omega)
    | (simp only [VertexKind.gPower] at hp; omega)

/-- **[RG.T7b1]** The dual of a parton that is not quark-like is a gluon. -/
theorem dual_eq_gluon_of_parton {φ : FieldKind nf} (h : isParton φ) (hq : ¬ isQuarkLike φ) :
    φ.dual = .gluon := by
  cases φ <;> first | rfl | exact h.elim | exact absurd trivial hq

/-- **[RG.T7b2]** No QCD vertex kind with `g_s` power `1` has two gluon slots and a quark slot. -/
theorem not_two_gluons_and_quark {κ : VertexKind nf} {φ : FieldKind nf} (h1 : κ ≠ .target)
    (h2 : κ ≠ .eikonalG) (h3 : ∀ a, κ ≠ .pdfOp a) (hct : ∀ j, κ.ctOrder = some j → 1 ≤ j)
    (hp : κ.gPower = 1) (hg : ∀ sig, κ.signature = some sig → 2 ≤ sig.count .gluon)
    (hm : ∀ sig, κ.signature = some sig → φ ∈ sig) (hq : isQuarkLike φ) : False := by
  cases κ <;>
    first
    | exact h1 rfl
    | exact h2 rfl
    | exact h3 _ rfl
    | (simp only [VertexKind.gPower] at hp; omega)
    | (have := hct _ rfl; simp only [VertexKind.gPower] at hp; omega)
    | (have := hg _ rfl; simp at this; done)
    | (have := hm _ rfl; simp at this; subst this; exact hq)

/-- **[RG.T7c] `{T}` satisfies the clause [RG.5b] if a region exists**, for a DIS graph with
`gPower ≤ 2`. A piece on one side of the cut without a photon vertex would be a single vertex `v` in
`A(R)`, joined to the target and to one vertex `w` across the cut; then `v` or `{v, w}` is a
correction on a single target leg [G.20c], or `v` and `w` have too many half-edges. It uses `IsDIS`:
for [G.20d] it is false (two target gluons that merge into one cut gluon). -/
theorem IsDIS.hardPhoton_target (hD : Γ.IsDIS) (hk : Γ.g.gPower ≤ 2) {t : Fin Γ.g.nV}
    (ht : ∀ v, Γ.g.kind v = .target ↔ v = t) (R : Region Γ) : Γ.HardPhoton {t} := by
  classical
  intro v hv
  by_contra hno
  have htR : t ∈ R.A := R.2.target_mem t ((ht t).2 rfl)
  have hvt : v ≠ t := by simpa using hv
  set r := fun a b => (a ∉ ({t} : Finset (Fin Γ.g.nV)) ∧ Γ.side a = Γ.side v) ∧
    (b ∉ ({t} : Finset (Fin Γ.g.nV)) ∧ Γ.side b = Γ.side v) ∧
      ∃ h, Γ.g.vtx h = a ∧ Γ.g.vtx (Γ.g.pair h) = b with hr
  have hph : ∀ u, Relation.ReflTransGen r v u → (Γ.g.kind u).photonFlavor = none := by
    intro u hu
    cases hf : (Γ.g.kind u).photonFlavor with
    | none => rfl
    | some f => exact absurd ⟨u, by rw [hf]; rfl, hu⟩ hno
  -- the piece of `v` lies in `A(R)`
  have hA : ∀ u, Γ.side u = Γ.side v → Relation.ReflTransGen r v u → u ∈ R.A := by
    intro u hs hu
    by_contra hun
    obtain ⟨w, hw, hp⟩ := R.2.H_photon u hun
    have := hph w (hu.trans (Relation.ReflTransGen.mono (by
      rintro a b ⟨⟨ha, ha'⟩, ⟨hb, hb'⟩, hab⟩
      have hm : ∀ z, z ∉ R.A → z ∉ ({t} : Finset (Fin Γ.g.nV)) := fun z hz h =>
        hz (Finset.mem_singleton.1 h ▸ htR)
      exact ⟨⟨hm a ha, ha'.trans hs⟩, ⟨hm b hb, hb'.trans hs⟩, hab⟩) _ _ hp))
    rw [this] at hw
    simp at hw
  -- no line from the piece to a photon vertex
  have hnp : ∀ u, u ≠ t → Γ.side u = Γ.side v → Relation.ReflTransGen r v u →
      ∀ e, Γ.g.vtx e = u → (Γ.g.kind (Γ.g.vtx (Γ.g.pair e))).photonFlavor = none := by
    intro u hut hs hu e he
    cases hf : (Γ.g.kind (Γ.g.vtx (Γ.g.pair e))).photonFlavor with
    | none => rfl
    | some f =>
      exfalso
      have hyt : Γ.g.vtx (Γ.g.pair e) ≠ t := fun h => by
        rw [(ht _).2 h] at hf; simp at hf
      by_cases hsy : Γ.side (Γ.g.vtx (Γ.g.pair e)) = Γ.side v
      · have := hph _ (hu.tail ⟨⟨by simpa using hut, hs⟩, ⟨by simpa using hyt, hsy⟩, e, he, rfl⟩)
        rw [hf] at this; simp at this
      · refine R.2.attach_not_cut (Γ.side (Γ.g.vtx (Γ.g.pair e))) e ?_
          (isQuarkLike_of_photon hD.wf hf rfl) ?_
        · simp only [attachments, Finset.mem_filter, Finset.mem_univ, true_and, and_true]
          exact ⟨he ▸ hA u hs hu, R.2.current_not_mem _ f hf⟩
        · refine ⟨fun h => hut (he ▸ (ht _).1 h), fun h => hyt ((ht _).1 h), ?_⟩
          rw [he, hs]; exact fun h => hsy h.symm
  have hvi : Γ.Inner v := ⟨fun h => hvt ((ht v).1 h), hph v .refl⟩
  have hvA : v ∈ R.A := hA v rfl .refl
  have hvn := hnp v hvt rfl .refl
  obtain ⟨x, f, hx, hpx⟩ := hD.photon_reach v hvi.1
  -- a second inner vertex `w`, across the cut, with a line to a photon vertex
  obtain ⟨v', w, ⟨_, hwt, e₀, he₀, he₀'⟩, hv', hwv⟩ := exists_boundary_step hpx (fun y => y = v) rfl
    (fun h => by rw [h, hvi.2] at hx; simp at hx)
  replace he₀ : Γ.g.vtx e₀ = v := he₀.trans hv'
  have hwi : Γ.Inner w := ⟨hwt, he₀' ▸ hvn e₀ he₀⟩
  have hin : ∀ y, Γ.Inner y → y = v ∨ y = w := by
    intro y hy
    by_contra h
    push Not at h
    exact hD.not_three_inner hk hvi hwi hy (Ne.symm hwv) (Ne.symm h.1) (Ne.symm h.2)
  have hwt' : w ≠ t := fun h => hwt ((ht w).2 h)
  obtain ⟨a, b, ⟨_, hbt, e₁, he₁, he₁'⟩, ha, hnb⟩ := exists_boundary_step hpx Γ.Inner hvi
    (fun h => by rw [h.2] at hx; simp at hx)
  have hbp : (Γ.g.kind b).photonFlavor ≠ none := fun h => hnb ⟨hbt, h⟩
  have haw : a = w := by
    rcases hin a ha with h | h
    · exact absurd (he₁' ▸ hvn e₁ (he₁.trans h)) hbp
    · exact h
  subst haw
  have hside : Γ.side a ≠ Γ.side v := fun hs =>
    hbp (he₁' ▸ hnp a hwt' hs (.single ⟨⟨by simpa using hvt, rfl⟩, ⟨by simpa using hwt', hs⟩,
      e₀, he₀, he₀'⟩) e₁ he₁)
  have hpv := hD.one_le_gPower_of_inner hvi
  have hpa := hD.one_le_gPower_of_inner hwi
  have hpow := (gPower_add_le (Γ := Γ) hwv).trans hk
  have hpa1 : (Γ.g.kind a).gPower = 1 := by omega
  have hok : ∀ y, Γ.Inner y → Γ.LegVertexOK y := fun y hy =>
    ⟨hy.1, hy.2, hD.no_pdfOp y, hD.no_eikonal y⟩
  have hppi : ∀ p q : Fin Γ.g.nH, Γ.g.pair p = Γ.g.pair q → p = q := fun p q h => by
    simpa [Γ.g.pair_invol] using congrArg Γ.g.pair h
  -- lines leaving `{v}` end at `a`
  have hva : ∀ e, Γ.g.vtx e = v → Γ.g.vtx (Γ.g.pair e) ≠ v →
      Γ.g.kind (Γ.g.vtx (Γ.g.pair e)) ≠ .target → Γ.g.vtx (Γ.g.pair e) = a := fun e he h1 h2 =>
    (hin _ ⟨h2, hvn e he⟩).resolve_left h1
  -- if `v` has a target line, two lines join `v` to `a`
  have htwo : (∃ h, Γ.g.vtx h = v ∧ Γ.g.kind (Γ.g.vtx (Γ.g.pair h)) = .target) →
      ∃ g₁ g₂, g₁ ≠ g₂ ∧ (Γ.g.vtx g₁ = v ∧ Γ.g.vtx (Γ.g.pair g₁) = a) ∧
        (Γ.g.vtx g₂ = v ∧ Γ.g.vtx (Γ.g.pair g₂) = a) := by
    rintro ⟨h, h1, h2⟩
    by_contra hcon
    push Not at hcon
    refine hD.no_target_leg {v}
      { vertex_ok := fun y hy => by rw [Finset.mem_singleton.1 hy]; exact hok v hvi
        connected := ⟨v, Finset.mem_singleton_self v, fun y hy => by
          rw [Finset.mem_singleton.1 hy]⟩
        target_line := ⟨h, Finset.mem_singleton.2 h1, h2⟩
        one_line := ?_ }
    rintro p q ⟨p1, p2, p3⟩ ⟨q1, q2, q3⟩
    rw [Finset.mem_singleton] at p1 p2 q1 q2
    by_contra hpq
    exact hcon p q hpq ⟨p1, hva p p1 p2 p3⟩ q1 (hva q q1 q2 q3)
  have hconn := R.2.A_connected v hvA t htR
  by_cases haA : a ∈ R.A
  · -- `A(R) = {T, v, a}`: `{v, a}` would be a correction on a target leg
    obtain ⟨p, q, ⟨_, hqA, eT, heT, heT'⟩, hp, hq⟩ := exists_boundary_step hconn
      (fun y => y = v ∨ y = a) (.inl rfl) (by rintro (h | h); exacts [hvt h.symm, hwt' h.symm])
    have hqt : Γ.g.kind q = .target := by
      by_contra hqt
      refine hq (hin q ⟨hqt, ?_⟩)
      cases hf : (Γ.g.kind q).photonFlavor with
      | none => rfl
      | some f' => exact absurd hqA (R.2.current_not_mem q f' hf)
    have hpA : Γ.g.vtx (Γ.g.pair e₀) = a := he₀'
    have hpp₀ : Γ.g.vtx (Γ.g.pair (Γ.g.pair e₀)) = v := by rw [Γ.g.pair_invol]; exact he₀
    refine hD.no_target_leg {v, a}
      { vertex_ok := fun y hy => ?_
        connected := ⟨a, by simp, fun y hy => ?_⟩
        target_line := ⟨eT, ?_, by rw [heT']; exact hqt⟩
        one_line := ?_ }
    · rcases Finset.mem_insert.1 hy with rfl | h
      · exact hok _ hvi
      · rw [Finset.mem_singleton.1 h]; exact hok a hwi
    · rcases Finset.mem_insert.1 hy with rfl | h
      · exact .single ⟨by simp, by simp, e₀, he₀, he₀'⟩
      · rw [Finset.mem_singleton.1 h]
    · rw [heT]; simpa using hp
    rintro h h' ⟨h1, h2, h3⟩ ⟨h1', h2', h3'⟩
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h1 h2 h1' h2'
    have hloc : ∀ e, (Γ.g.vtx e = v ∨ Γ.g.vtx e = a) → Γ.g.vtx (Γ.g.pair e) ≠ v →
        Γ.g.vtx (Γ.g.pair e) ≠ a → Γ.g.kind (Γ.g.vtx (Γ.g.pair e)) ≠ .target →
        Γ.g.vtx e = a := fun e h1 h2 h3 h4 =>
      h1.resolve_left fun he => h3 (hva e he h2 h4)
    have ha1 := hloc h h1 h2.1 h2.2 h3
    have ha1' := hloc h' h1' h2'.1 h2'.2 h3'
    by_contra hne
    have hT : ∀ e e' : Fin Γ.g.nH, Γ.g.vtx (Γ.g.pair e) ≠ Γ.g.vtx (Γ.g.pair e') → e ≠ e' :=
      fun e e' h he => h (by rw [he])
    rcases hp with hp | hp
    · obtain ⟨g₁, g₂, hg, ⟨g1, g1'⟩, g2, g2'⟩ := htwo ⟨eT, heT.trans hp, by rw [heT']; exact hqt⟩
      have q1 : Γ.g.vtx (Γ.g.pair (Γ.g.pair g₁)) = v := by rw [Γ.g.pair_invol]; exact g1
      have q2 : Γ.g.vtx (Γ.g.pair (Γ.g.pair g₂)) = v := by rw [Γ.g.pair_invol]; exact g2
      exact hD.not_four_halfEdges hwi hpa1 ha1 ha1' g1' g2' hne
        (hT _ _ (by rw [q1]; exact h2.1)) (hT _ _ (by rw [q2]; exact h2.1))
        (hT _ _ (by rw [q1]; exact h2'.1)) (hT _ _ (by rw [q2]; exact h2'.1))
        (fun h => hg (hppi _ _ h))
    · refine hD.not_four_halfEdges hwi hpa1 ha1 ha1' (heT.trans hp) hpA hne
        (fun h => h3 ?_) (hT _ _ (by rw [hpp₀]; exact h2.1)) (fun h => h3' ?_)
        (hT _ _ (by rw [hpp₀]; exact h2'.1)) (hT _ _ ?_)
      · rw [h, heT']; exact hqt
      · rw [h, heT']; exact hqt
      · rw [hpp₀, heT']; rintro rfl; exact hvi.1 hqt
  · -- `A(R) = {T, v}`: the two lines from `v` to `a` are cut gluons, and `a` also has a quark line
    obtain ⟨p, q, ⟨_, hqA, eT, heT, heT'⟩, hp, hq⟩ := exists_boundary_step hconn (fun y => y = v) rfl
      (fun h => hvt h.symm)
    replace heT : Γ.g.vtx eT = v := heT.trans hp
    have hqt : Γ.g.kind q = .target := by
      by_contra hqt
      have := hva eT heT (by rw [heT']; exact hq) (by rw [heT']; exact hqt)
      rw [heT'] at this
      exact haA (this ▸ hqA)
    obtain ⟨g₁, g₂, hg, ⟨g1, g1'⟩, g2, g2'⟩ := htwo ⟨eT, heT, by rw [heT']; exact hqt⟩
    have hgl : ∀ g, Γ.g.vtx g = v → Γ.g.vtx (Γ.g.pair g) = a →
        Γ.g.field (Γ.g.pair g) = .gluon := by
      intro g h1 h2
      have hm : g ∈ Γ.attachments R.A (Γ.side a) := by
        simp only [attachments, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨h1 ▸ hvA, h2 ▸ haA, by rw [h2]⟩
      have hc : Γ.IsCut g :=
        ⟨by rw [h1]; exact hvi.1, by rw [h2]; exact hwt, by rw [h1, h2]; exact hside.symm⟩
      have hpt := R.2.attach_parton _ g hm
      have hqk : ¬ isQuarkLike (Γ.g.field g) := fun h => R.2.attach_not_cut _ g hm h hc
      rw [hD.wf.dual]
      exact dual_eq_gluon_of_parton hpt hqk
    have hq1 : isQuarkLike (Γ.g.field e₁) := by
      obtain ⟨f', hf'⟩ := Option.ne_none_iff_exists'.1 hbp
      exact isQuarkLike_of_photon hD.wf hf' he₁'
    have hS : ∀ e ∈ ({Γ.g.pair g₁, Γ.g.pair g₂} : Finset (Fin Γ.g.nH)),
        Γ.g.vtx e = a ∧ Γ.g.field e = .gluon := by
      intro e he
      rcases Finset.mem_insert.1 he with rfl | he
      · exact ⟨g1', hgl _ g1 g1'⟩
      · rw [Finset.mem_singleton.1 he]; exact ⟨g2', hgl _ g2 g2'⟩
    have hcard := Finset.card_pair fun h => hg (hppi g₁ g₂ h)
    refine not_two_gluons_and_quark hwt (hD.no_eikonal a) (hD.no_pdfOp a) (hD.wf.ct_pos a) hpa1
      (fun sig hs => ?_) (fun sig hs => hD.field_mem_sig he₁ hs) hq1
    exact hcard ▸ hD.card_le_count hs .gluon hS

/-- **[RG.T8] `{T}` is a region given a region and the clauses [RG.5a], [RG.5b].** The
target legs satisfy the attachment clauses by the target condition of [RG.5], and the
complement of `T` is connected because every vertex reaches a photon vertex (`photon_reach`) and
`H(R)` joins the two photon vertices.
Old → new (B65 (c), lead 2026-12-14): a region alone → a region and
`Γ.NoTargetSelfEnergy {t}`.
Old → new (B107 (A), project lead 2026-12-23): also `Γ.HardPhoton {t}`, the new clause [RG.5b]; at
`gPower ≤ 2` it follows from [RG.T7c]. -/
theorem IsDISBase.isRegion_target (hD : Γ.IsDISBase) {t : Fin Γ.g.nV}
    (ht : ∀ v, Γ.g.kind v = .target ↔ v = t) (R : Region Γ)
    (hSE : Γ.NoTargetSelfEnergy {t}) (hP : Γ.HardPhoton {t}) : Γ.IsRegion {t} := by
  classical
  have htt : Γ.g.kind t = .target := (ht t).2 rfl
  have hA : ∀ s, Γ.attachments {t} s = Γ.targetLegs s := by
    intro s; ext h
    simp only [attachments, targetLegs, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton]
    constructor
    · rintro ⟨h1, _, h3⟩; exact ⟨(ht _).2 h1, h3⟩
    · rintro ⟨h1, h3⟩
      exact ⟨(ht _).1 h1, fun h2 => hD.wf.no_target_selfloop h h1 ((ht _).2 h2), h3⟩
  have htR : t ∈ R.A := R.2.target_mem t htt
  refine
  { target_mem := fun v hv => Finset.mem_singleton.2 ((ht v).1 hv)
    current_not_mem := fun v f hv hvt => by
      rw [(ht v).2 (Finset.mem_singleton.1 hvt)] at hv; simp at hv
    A_connected := fun v hv w hw => by
      obtain rfl := Finset.mem_singleton.1 hv
      obtain rfl := Finset.mem_singleton.1 hw
      exact .refl
    H_connected := ?_
    attach_nonempty := fun s => by
      obtain ⟨h, hh, hs⟩ := hD.target_cut t htt s
      exact ⟨h, by rw [hA]; simp [targetLegs, hh, hs, htt]⟩
    attach_parton := fun s h hh => by
      rw [hA] at hh
      have h1 := hD.leg_ne_eikonal (Finset.mem_filter.1 hh).2.1
      have h2 := R.2.target_no_ghost s h hh
      cases hf : Γ.g.field h <;> simp_all [isParton, isGhostLike]
    attach_one_quark := fun s h hh h' hh' => by
      rw [hA] at hh hh'; exact R.2.target_one_quark s h hh h' hh'
    attach_not_cut := fun s h hh _ hc => by
      rw [hA] at hh; exact hc.1 (Finset.mem_filter.1 hh).2.1
    target_one_quark := R.2.target_one_quark
    target_no_ghost := R.2.target_no_ghost
    no_target_selfEnergy := hSE
    H_photon := hP }
  -- `H_connected`
  intro v hv w hw
  set r := fun a b => a ∈ ({t}ᶜ : Finset (Fin Γ.g.nV)) ∧ b ∈ ({t}ᶜ : Finset (Fin Γ.g.nV)) ∧
    ∃ h, Γ.g.vtx h = a ∧ Γ.g.vtx (Γ.g.pair h) = b with hr
  have hstep : ∀ a b, r a b → r b a := by
    rintro a b ⟨ha, hb, h, h1, h2⟩
    exact ⟨hb, ha, Γ.g.pair h, h2, by rw [Γ.g.pair_invol]; exact h1⟩
  have hsymm : ∀ a b, Relation.ReflTransGen r a b → Relation.ReflTransGen r b a := by
    intro a b h
    induction h with
    | refl => exact .refl
    | tail _ hbc ih => exact .head (hstep _ _ hbc) ih
  have hne : ∀ u, u ∉ ({t}ᶜ : Finset (Fin Γ.g.nV)) ↔ Γ.g.kind u = .target := by
    intro u; simp [ht u]
  have hreach : ∀ u ∈ ({t}ᶜ : Finset (Fin Γ.g.nV)), ∃ w f,
      (Γ.g.kind w).photonFlavor = some f ∧ Relation.ReflTransGen r u w := by
    intro u hu
    obtain ⟨w, f, hw, hp⟩ := hD.photon_reach u (fun h => (hne u).2 h hu)
    refine ⟨w, f, hw, Relation.ReflTransGen.mono ?_ _ _ hp⟩
    rintro a b ⟨ha, hb, hab⟩
    exact ⟨by by_contra h; exact ha ((hne a).1 h), by by_contra h; exact hb ((hne b).1 h), hab⟩
  have hHR : ∀ a ∈ R.Aᶜ, a ∈ ({t}ᶜ : Finset (Fin Γ.g.nV)) := fun a ha => by
    simp only [Finset.mem_compl, Finset.mem_singleton] at ha ⊢
    rintro rfl; exact ha htR
  obtain ⟨v', f, hv', hpv⟩ := hreach v hv
  obtain ⟨w', f', hw', hpw⟩ := hreach w hw
  have hmid : Relation.ReflTransGen r v' w' := by
    have := R.2.H_connected v' (Finset.mem_compl.2 (R.2.current_not_mem v' f hv'))
      w' (Finset.mem_compl.2 (R.2.current_not_mem w' f' hw'))
    refine Relation.ReflTransGen.mono ?_ _ _ this
    rintro a b ⟨ha, hb, hab⟩
    exact ⟨hHR a ha, hHR b hb, hab⟩
  exact (hpv.trans hmid).trans (hsymm _ _ hpw)

/-- **[RG.T9] The target vertex** of a DIS graph. -/
theorem IsDISBase.exists_target (hD : Γ.IsDISBase) : ∃ t, ∀ v, Γ.g.kind v = .target ↔ v = t := by
  obtain ⟨t, ht⟩ := Finset.card_eq_one.1 hD.one_target
  exact ⟨t, fun v => by simpa [verticesOfKind] using Finset.ext_iff.1 ht v⟩

/-- **[RG.T10] B32 (g): the top region is target-only, with one parton per side.** In a DIS
graph with `gPower ≤ 2` that has a region, `{T}` is a region, it is the top region, and its
approximation is a single term (`h1` of [P4.d1.17]): either the target has a quark-like leg, or
it has only gluon legs and then exactly one on each side [RG.T7].
Old → new (B65 (c), lead 2026-12-14): existence of a region → existence of a region
plus the hard-part clause [RG.5a] at the singleton target.
Old → new (B107 (A), project lead 2026-12-23): `Γ.IsDISBase` → `Γ.IsDIS` ([RG.T7c] needs [G.20c]);
the name is unchanged. -/
theorem IsDISBase.exists_top_target (hD : Γ.IsDIS) (hk : Γ.g.gPower ≤ 2) (R : Region Γ)
    (hSE : ∀ t, Γ.g.kind t = .target → Γ.NoTargetSelfEnergy {t}) :
    ∃ H : Region Γ, IsTop H ∧ (∀ v ∈ H.A, Γ.g.kind v = .target) ∧
      ((quarkAttach Γ H.A true).Nonempty ∨ (quarkAttach Γ H.A false).Nonempty ∨
        ((physGluonAttach Γ H.A true).card = 1 ∧ (physGluonAttach Γ H.A false).card = 1)) := by
  classical
  obtain ⟨t, ht⟩ := hD.exists_target
  have htt : Γ.g.kind t = .target := (ht t).2 rfl
  have hA : ∀ s, Γ.attachments {t} s = Γ.targetLegs s := by
    intro s; ext h
    simp only [attachments, targetLegs, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton]
    constructor
    · rintro ⟨h1, _, h3⟩; exact ⟨(ht _).2 h1, h3⟩
    · rintro ⟨h1, h3⟩
      exact ⟨(ht _).1 h1, fun h2 => hD.wf.no_target_selfloop h h1 ((ht _).2 h2), h3⟩
  refine ⟨(⟨{t}, hD.isRegion_target ht R (hSE t htt) (hD.hardPhoton_target hk ht R)⟩ : Region Γ), fun R' => ?_, fun v hv => ?_, ?_⟩
  · refine (Region.le_iff R' _).2 ?_
    intro v hv
    rw [Finset.mem_singleton.1 hv]
    exact R'.2.target_mem t htt
  · rw [Finset.mem_singleton.1 hv]; exact htt
  change (quarkAttach Γ {t} true).Nonempty ∨ (quarkAttach Γ {t} false).Nonempty ∨
    ((physGluonAttach Γ {t} true).card = 1 ∧ (physGluonAttach Γ {t} false).card = 1)
  by_cases hq : ∃ s, ∃ h ∈ Γ.targetLegs s, isQuarkLike (Γ.g.field h)
  · obtain ⟨s, h, hh, hqh⟩ := hq
    have hmem : h ∈ quarkAttach Γ {t} s := by
      simp only [quarkAttach, Finset.mem_filter, hA]
      exact ⟨hh, hqh⟩
    cases s
    · exact .inr (.inl ⟨h, hmem⟩)
    · exact .inl ⟨h, hmem⟩
  push Not at hq
  refine .inr (.inr ?_)
  have hglu : ∀ s, ∀ h ∈ Γ.targetLegs s, Γ.g.field h = .gluon := by
    intro s h hh
    have h1 := hD.leg_ne_eikonal (Finset.mem_filter.1 hh).2.1
    have h2 := R.2.target_no_ghost s h hh
    have h3 := hq s h hh
    cases hf : Γ.g.field h <;> simp_all [isQuarkLike, isGhostLike]
  have hphys : ∀ s, physGluonAttach Γ {t} s = Γ.targetLegs s := by
    intro s; ext h
    simp only [physGluonAttach, gluonAttach, Finset.mem_filter, hA]
    constructor
    · exact fun h' => h'.1.1
    · intro hh
      exact ⟨⟨hh, hglu s h hh⟩, fun hc => hc.1 (Finset.mem_filter.1 hh).2.1⟩
  have hcard : ∀ s, (Γ.targetLegs s).card = 1 := by
    intro s
    obtain ⟨h₀, hh₀, hs₀⟩ := hD.target_cut t htt s
    have hm₀ : h₀ ∈ Γ.targetLegs s := by simp [targetLegs, hh₀, hs₀, htt]
    refine le_antisymm (Finset.card_le_one.2 fun h hh h' hh' => ?_)
      (Finset.card_pos.2 ⟨h₀, hm₀⟩)
    by_contra hne
    obtain ⟨h'', hh'', hs''⟩ := hD.target_cut t htt (!s)
    have hm'' : h'' ∈ Γ.targetLegs (!s) := by simp [targetLegs, hh'', hs'', htt]
    have hside : ∀ p ∈ Γ.targetLegs s, p ≠ h'' := by
      rintro p hp rfl
      have h1 := (Finset.mem_filter.1 hp).2.2
      rw [hs''] at h1
      cases s <;> simp at h1
    exact hD.no_three_gluon_legs hk (Finset.mem_filter.1 hh).2.1 (Finset.mem_filter.1 hh').2.1
      (Finset.mem_filter.1 hm'').2.1 (hglu s h hh) (hglu s h' hh') (hglu _ h'' hm'') hne
      (hside h hh) (hside h' hh')
  exact ⟨by rw [hphys, hcard], by rw [hphys, hcard]⟩

end CutGraph

end DISFact
