import DISFact.Assembly.UVCatEarsOrdinaryN1

/-!
# [R.15a.3.E.h2j] Ordinary classification at `k = 2`: both gluons at the target (N2) (B67)

A graph of `disGraphs nf 2` without counterterm vertex that fails [R.15a.3.keep], whose two gluon
legs end at the target and which has a vertex entry, is a labelling of `catEarsTriangleLeftFG f g`
or `catEarsTriangleRightFG f g`: the entry loop is the quark triangle `c`–`w₁`–`w₂`.
-/

namespace DISFact.CtGraphs

variable {nf : ℕ}

/-- **[R.15a.3.E.h2j28] No photon vertex in a closed set** (B67, h2j): a set of non-target
vertices closed under steps along lines to non-target vertices and without photon vertex contains
no vertex at all (`photon_reach`). -/
theorem GE.false_of_closed_photonless {Γ : CutGraph nf} (hD : Γ.IsDIS) {P : Fin Γ.g.nV → Prop}
    {v : Fin Γ.g.nV} (hv : P v) (hvt : Γ.g.kind v ≠ .target)
    (hcl : ∀ h, P (Γ.g.vtx h) → Γ.g.kind (Γ.g.vtx (Γ.g.pair h)) ≠ .target →
      P (Γ.g.vtx (Γ.g.pair h)))
    (hph : ∀ w, P w → (Γ.g.kind w).photonFlavor = none) : False := by
  obtain ⟨w, f, hw, hr⟩ := hD.photon_reach v hvt
  have key : ∀ b, Relation.ReflTransGen (fun a b => Γ.g.kind a ≠ .target ∧
      Γ.g.kind b ≠ .target ∧ ∃ h, Γ.g.vtx h = a ∧ Γ.g.vtx (Γ.g.pair h) = b) v b → P b := by
    intro b hb
    induction hb with
    | refl => exact hv
    | tail _ hab ih =>
      obtain ⟨-, hbt, h, h1, h2⟩ := hab
      rw [← h2]
      exact hcl h (by rw [h1]; exact ih) (by rw [h2]; exact hbt)
  rw [hph w (key w hr)] at hw
  cases hw

/-- **[R.15a.3.E.h2j29] The quark triangle of a vertex entry with both gluons at the target**
(B67, h2j step 3): in the setting of [R.15a.3.p3.h6x], if the gluon legs `γ₁`, `γ₂` end at the
target, a vertex entry's loop consists of the two legs `c₁`, `c₂` of one current `c`, the lines
`c₁x₁`, `c₂x₂` to `w₁`, `w₂` and the quark line `y₁y₂` between the third legs, and both `qqg`
vertices lie on the side of `c`. (Both legs of `c` cannot end at the same `qqg` vertex: the other
one would only have lines to itself and the target, against `photon_reach`, [R.15a.3.E.h2j28].) -/
theorem GE.triangle_of_gluons_target {Γ : CutGraph nf} (hΓ : Γ ∈ disGraphs nf 2)
    (hct : ∀ v, (Γ.g.kind v).ctOrder = none) (R : GE.MomentumRouting Γ)
    {e : GE.UVSub Γ} (he : e ∈ GE.uvSubsOf R) (hk : e.kind = .vertex)
    {u p q w₁ w₂ : Fin Γ.g.nV} {gp gq g₁ g₂ : Fin nf}
    (ku : Γ.g.kind u = .target) (kp : Γ.g.kind p = .current gp) (kq : Γ.g.kind q = .current gq)
    (k₁ : Γ.g.kind w₁ = .qqg g₁) (k₂ : Γ.g.kind w₂ = .qqg g₂)
    (h12 : w₁ ≠ w₂) (h1u : w₁ ≠ u) (h2u : w₂ ≠ u)
    (cover : ∀ v, v = u ∨ v = p ∨ v = q ∨ v = w₁ ∨ v = w₂) {γ₁ γ₂ : Fin Γ.g.nH}
    (hγ₁ : Γ.g.vtx γ₁ = w₁) (fγ₁ : Γ.g.field γ₁ = .gluon)
    (hγ₂ : Γ.g.vtx γ₂ = w₂) (fγ₂ : Γ.g.field γ₂ = .gluon)
    (h₁ : Γ.g.vtx (Γ.g.pair γ₁) = u) (h₂ : Γ.g.vtx (Γ.g.pair γ₂) = u) :
    ∃ c gc c₁ c₂ x₁ x₂ y₁ y₂, Γ.g.kind c = .current gc ∧ Γ.g.vtx c₁ = c ∧ Γ.g.vtx c₂ = c ∧
      c₁ ≠ c₂ ∧ Γ.g.vtx x₁ = w₁ ∧ Γ.g.vtx x₂ = w₂ ∧ Γ.g.pair c₁ = x₁ ∧ Γ.g.pair c₂ = x₂ ∧
      x₁ ≠ γ₁ ∧ x₂ ≠ γ₂ ∧ Γ.g.vtx y₁ = w₁ ∧ Γ.g.vtx y₂ = w₂ ∧ y₁ ≠ γ₁ ∧ y₁ ≠ x₁ ∧
      y₂ ≠ γ₂ ∧ y₂ ≠ x₂ ∧ Γ.g.pair y₁ = y₂ ∧ Γ.side w₁ = Γ.side c ∧ Γ.side w₂ = Γ.side c := by
  classical
  have hD : Γ.IsDIS := by
    simp only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hΓ; exact hΓ.1
  have hwf := hD.wf
  have pinv := Γ.g.pair_invol
  have hinj := Function.Involutive.injective pinv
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
  have hpe : ∀ h, R.loopCoeff h e.loop ≠ 0 → R.loopCoeff (Γ.g.pair h) e.loop ≠ 0 :=
    fun h hh => by rw [R.pair_loop, Pi.neg_apply, neg_ne_zero]; exact hh
  obtain ⟨c, gc, kc, hat⟩ := (GE.entry_loopLegs_at hΓ hct R he h12 hw₁ hw₂ hall).2 hk
  obtain ⟨-, -, x, hx, gx, hxg⟩ := (GE.uvSubsOf_card_loopLegs hwf R he).resolve_left
    (fun ⟨hv, _⟩ => absurd (hk.symm.trans hv) (by decide))
  have hxc : Γ.g.vtx x = c := by
    rcases hat x hx with h | h | h
    · rw [h, k₁] at hxg; simp [VertexKind.photonFlavor] at hxg
    · rw [h, k₂] at hxg; simp [VertexKind.photonFlavor] at hxg
    · exact h
  have hct' : Γ.g.kind c ≠ .target := by rw [kc]; simp
  have hcu : c ≠ u := fun h => hct' (by rw [h]; exact ku)
  have hc1 : c ≠ w₁ := fun h => by rw [h, k₁] at kc; cases kc
  have hc2' : c ≠ w₂ := fun h => by rw [h, k₂] at kc; cases kc
  obtain ⟨hc2, -⟩ := GE.current_legs hD kc
  obtain ⟨x', hx'x, hx'c, hHc, hvx'⟩ := GE.exists_other_of_card_two R hc2 hxc
  have hx'e : R.loopCoeff x' e.loop ≠ 0 := by rw [hvx', Pi.neg_apply, neg_ne_zero]; exact hx
  have hγ0 : ∀ γ, Γ.g.vtx (Γ.g.pair γ) = u → R.loopCoeff γ e.loop = 0 := fun γ hγ => by
    by_contra hne; exact (GE.uvSubsOf_loop_ne_target hwf R he hne).2 (by rw [hγ]; exact ku)
  have hcw : ∀ h, Γ.g.vtx h = c → R.loopCoeff h e.loop ≠ 0 →
      Γ.g.vtx (Γ.g.pair h) = w₁ ∨ Γ.g.vtx (Γ.g.pair h) = w₂ := fun h hh he' => by
    rcases hat _ (hpe h he') with e' | e' | e'
    · exact .inl e'
    · exact .inr e'
    · exfalso
      rcases hHc h hh with rfl | rfl
      · exact GE.pair_vtx_ne_of_two hD hct' hHc hxc hx'c e'
      · exact GE.pair_vtx_ne_of_two hD hct' (fun k hk => (hHc k hk).symm) hx'c hxc e'
  have hWl : ∀ w γ g, Γ.g.kind w = .qqg g → Γ.g.vtx γ = w → Γ.g.vtx (Γ.g.pair γ) = u →
      ∀ a, Γ.g.vtx a = w → a ≠ γ → R.loopCoeff a e.loop ≠ 0 := by
    intro w γ g kw hγ hγu a ha haγ
    have hw : 0 < (Γ.g.kind w).gPower := by rw [kw]; exact Nat.one_pos
    have hc2w := GE.card_loopLegs_gVertex_two hΓ R he w hw
    obtain ⟨y, hy, -, -, hWy⟩ := GE.qqg_third_leg hD R kw hγ ha haγ
    by_contra ha0
    have hsub : (Γ.g.halfEdgesAt w).filter (fun x => R.loopCoeff x e.loop ≠ 0) ⊆ {y} := by
      intro z hz
      simp only [Finset.mem_filter, FGraph.halfEdgesAt, Finset.mem_univ, true_and] at hz
      rcases hWy z hz.1 with e' | e' | e'
      · rw [e'] at hz; exact absurd (hγ0 γ hγu) hz.2
      · rw [e'] at hz; exact absurd ha0 hz.2
      · rw [e']; exact Finset.mem_singleton_self y
    have := Finset.card_le_card hsub
    rw [hc2w, Finset.card_singleton] at this
    omega
  -- both legs of `c` cannot end at the same `qqg` vertex
  have hsame : ∀ wa wb ga gb γa γb, Γ.g.kind wa = .qqg ga → Γ.g.kind wb = .qqg gb →
      Γ.g.vtx γa = wa → Γ.g.vtx γb = wb → Γ.g.field γb = .gluon →
      Γ.g.vtx (Γ.g.pair γa) = u → Γ.g.vtx (Γ.g.pair γb) = u → wa ≠ wb → c ≠ wb → wb ≠ u →
      (∀ h, R.loopCoeff h e.loop ≠ 0 → Γ.g.vtx h = wa ∨ Γ.g.vtx h = wb ∨ Γ.g.vtx h = c) →
      Γ.g.vtx (Γ.g.pair x) = wa → Γ.g.vtx (Γ.g.pair x') = wa → False := by
    intro wa wb ga gb γa γb ka kb hγa hγb fγb hγau hγbu hab hcb hbu hatab pxa px'a
    have xγ : Γ.g.pair x ≠ γa := fun h => hcu (by rw [← hxc, ← pinv x, h, hγau])
    obtain ⟨y, -, -, -, hWa⟩ := GE.qqg_third_leg hD R ka hγa pxa xγ
    have hy : Γ.g.pair x' = y := by
      rcases hWa _ px'a with h | h | h
      · exact absurd (show c = u by rw [← hx'c, ← pinv x', h, hγau]) hcu
      · exact absurd (hinj h) hx'x
      · exact h
    obtain ⟨a, ha, fa⟩ := (GE.qqg_legs hD kb).2.1
    have haγ : a ≠ γb := fun h => by rw [h, fγb] at fa; cases fa
    obtain ⟨b, hb, hbγ, -, hWb⟩ := GE.qqg_third_leg hD R kb hγb ha haγ
    have hstay : ∀ z, Γ.g.vtx z = wb → z ≠ γb → Γ.g.vtx (Γ.g.pair z) = wb := by
      intro z hz hzγ
      have hze := hWl wb γb gb kb hγb hγbu z hz hzγ
      rcases hatab _ (hpe z hze) with e' | e' | e'
      · exfalso
        rcases hWa _ e' with h | h | h
        · exact hbu (by rw [← hz, ← pinv z, h, hγau])
        · exact hcb (by rw [← hxc, ← hinj h, hz])
        · exact hcb (by rw [← hx'c, ← hinj (h.trans hy.symm), hz])
      · exact e'
      · exfalso
        rcases hHc _ e' with h | h
        · exact hab (by rw [← pxa, ← h, pinv, hz])
        · exact hab (by rw [← px'a, ← h, pinv, hz])
    exact GE.false_of_closed_photonless hD (P := fun v => v = wb) rfl (by rw [kb]; simp)
      (fun h hP hnt => by
        rcases hWb h hP with e' | e' | e'
        · rw [e', hγbu] at hnt; exact absurd ku hnt
        · exact hstay h hP (by rw [e']; exact haγ)
        · exact hstay h hP (by rw [e']; exact hbγ))
      (fun w hw => by rw [hw, kb]; rfl)
  have hat' : ∀ h, R.loopCoeff h e.loop ≠ 0 →
      Γ.g.vtx h = w₂ ∨ Γ.g.vtx h = w₁ ∨ Γ.g.vtx h = c := fun h hh => by
    rcases hat h hh with e' | e' | e'
    exacts [.inr (.inl e'), .inl e', .inr (.inr e')]
  have hgood : ∀ s t, Γ.g.vtx s = c → Γ.g.vtx t = c → s ≠ t →
      (∀ h, Γ.g.vtx h = c → h = s ∨ h = t) → R.loopCoeff s e.loop ≠ 0 →
      R.loopCoeff t e.loop ≠ 0 → Γ.g.vtx (Γ.g.pair s) = w₁ → Γ.g.vtx (Γ.g.pair t) = w₂ →
      ∃ c gc c₁ c₂ x₁ x₂ y₁ y₂, Γ.g.kind c = .current gc ∧ Γ.g.vtx c₁ = c ∧ Γ.g.vtx c₂ = c ∧
      c₁ ≠ c₂ ∧ Γ.g.vtx x₁ = w₁ ∧ Γ.g.vtx x₂ = w₂ ∧ Γ.g.pair c₁ = x₁ ∧ Γ.g.pair c₂ = x₂ ∧
      x₁ ≠ γ₁ ∧ x₂ ≠ γ₂ ∧ Γ.g.vtx y₁ = w₁ ∧ Γ.g.vtx y₂ = w₂ ∧ y₁ ≠ γ₁ ∧ y₁ ≠ x₁ ∧
      y₂ ≠ γ₂ ∧ y₂ ≠ x₂ ∧ Γ.g.pair y₁ = y₂ ∧ Γ.side w₁ = Γ.side c ∧ Γ.side w₂ = Γ.side c := by
    intro s t hs ht hst hH hse hte ps pt
    have xγ₁ : Γ.g.pair s ≠ γ₁ := fun h => hcu (by rw [← hs, ← pinv s, h, h₁])
    have xγ₂ : Γ.g.pair t ≠ γ₂ := fun h => hcu (by rw [← ht, ← pinv t, h, h₂])
    obtain ⟨y₁, hy₁, yγ₁, yx₁, hW₁⟩ := GE.qqg_third_leg hD R k₁ hγ₁ ps xγ₁
    obtain ⟨y₂, hy₂, yγ₂, yx₂, hW₂⟩ := GE.qqg_third_leg hD R k₂ hγ₂ pt xγ₂
    have hy₁e := hWl w₁ γ₁ g₁ k₁ hγ₁ h₁ y₁ hy₁ yγ₁
    have py : Γ.g.pair y₁ = y₂ := by
      rcases hat _ (hpe y₁ hy₁e) with e' | e' | e'
      · exfalso
        rcases hW₁ _ e' with h | h | h
        · exact h1u (by rw [← hy₁, ← pinv y₁, h, h₁])
        · exact hc1 (by rw [← hs, ← hinj h, hy₁])
        · exact hwf.no_external _ h
      · rcases hW₂ _ e' with h | h | h
        · exact absurd (show w₁ = u by rw [← hy₁, ← pinv y₁, h, h₂]) h1u
        · exact absurd (show c = w₁ by rw [← ht, ← hinj h, hy₁]) hc1
        · exact h
      · exfalso
        rcases hH _ e' with h | h
        · exact yx₁ (by rw [← h, pinv])
        · exact h12 (by rw [← hy₁, ← pt, ← h, pinv])
    have s₁ := GE.uvSubsOf_loop_side_eq hwf R he hse
    have s₂ := GE.uvSubsOf_loop_side_eq hwf R he hte
    rw [hs, ps] at s₁
    rw [ht, pt] at s₂
    exact ⟨c, gc, s, t, _, _, y₁, y₂, kc, hs, ht, hst, ps, pt, rfl, rfl, xγ₁, xγ₂, hy₁, hy₂, yγ₁,
      yx₁, yγ₂, yx₂, py, s₁.symm, s₂.symm⟩
  rcases hcw x hxc hx with px | px <;> rcases hcw x' hx'c hx'e with px' | px'
  · exact (hsame w₁ w₂ g₁ g₂ γ₁ γ₂ k₁ k₂ hγ₁ hγ₂ fγ₂ h₁ h₂ h12 hc2' h2u hat px px').elim
  · exact hgood x x' hxc hx'c (Ne.symm hx'x) hHc hx hx'e px px'
  · exact hgood x' x hx'c hxc hx'x (fun k hk => (hHc k hk).symm) hx'e hx px' px
  · exact (hsame w₂ w₁ g₂ g₁ γ₂ γ₁ k₂ k₁ hγ₂ hγ₁ fγ₁ h₂ h₁ (Ne.symm h12) hc1 h1u hat' px
      px').elim

/-- **[R.15a.3.E.h2j30] N2 from its oriented triangle** (B67, h2j step 3): with the quark
triangle `c`–`w₁`–`w₂` of [R.15a.3.E.h2j29] (`c₁` the quark leg of `c`) and both gluons at the
target, both legs of the other current `c'` end at the target (every other half-edge is paired),
and `Γ` is a labelling of `catEarsTriangleLeftFG gc gc'` (`c` on the target side) or
`catEarsTriangleRightFG gc gc'`. -/
theorem GE.catEarsTriangle_inner {Γ : CutGraph nf} (hD : Γ.IsDIS) (R : GE.MomentumRouting Γ)
    {u c c' w₁ w₂ : Fin Γ.g.nV} {gc gc' g₁ g₂ : Fin nf}
    (huc : u ≠ c) (huc' : u ≠ c') (hcc' : c ≠ c') (h1u : w₁ ≠ u) (h1c : w₁ ≠ c) (h1c' : w₁ ≠ c')
    (h2u : w₂ ≠ u) (h2c : w₂ ≠ c) (h2c' : w₂ ≠ c') (h12 : w₁ ≠ w₂)
    (cover : ∀ v, v = u ∨ v = c ∨ v = c' ∨ v = w₁ ∨ v = w₂)
    (ku : Γ.g.kind u = .target) (kc : Γ.g.kind c = .current gc)
    (kc' : Γ.g.kind c' = .current gc') (k₁ : Γ.g.kind w₁ = .qqg g₁) (k₂ : Γ.g.kind w₂ = .qqg g₂)
    (su : Γ.side u = true) (sw₁ : Γ.side w₁ = Γ.side c) (sw₂ : Γ.side w₂ = Γ.side c)
    (hs : Γ.side c ≠ Γ.side c') {γ₁ γ₂ c₁ c₂ x₁ x₂ y₁ y₂ : Fin Γ.g.nH}
    (hγ₁ : Γ.g.vtx γ₁ = w₁) (fγ₁ : Γ.g.field γ₁ = .gluon) (hγ₂ : Γ.g.vtx γ₂ = w₂)
    (fγ₂ : Γ.g.field γ₂ = .gluon) (h₁ : Γ.g.vtx (Γ.g.pair γ₁) = u)
    (h₂ : Γ.g.vtx (Γ.g.pair γ₂) = u)
    (hc₁ : Γ.g.vtx c₁ = c) (hc₂ : Γ.g.vtx c₂ = c) (hc : c₁ ≠ c₂)
    (hx₁ : Γ.g.vtx x₁ = w₁) (hx₂ : Γ.g.vtx x₂ = w₂) (pc₁ : Γ.g.pair c₁ = x₁)
    (pc₂ : Γ.g.pair c₂ = x₂) (xγ₁ : x₁ ≠ γ₁) (xγ₂ : x₂ ≠ γ₂)
    (hy₁ : Γ.g.vtx y₁ = w₁) (hy₂ : Γ.g.vtx y₂ = w₂) (yγ₁ : y₁ ≠ γ₁) (yx₁ : y₁ ≠ x₁)
    (yγ₂ : y₂ ≠ γ₂) (yx₂ : y₂ ≠ x₂) (py : Γ.g.pair y₁ = y₂)
    (fc₁ : Γ.g.field c₁ = .quark gc) (fc₂ : Γ.g.field c₂ = .antiquark gc) :
    ∃ f g, Γ ∈ labellings (catEarsTriangleLeftFG f g) ∨ Γ ∈ labellings (catEarsTriangleRightFG f g) := by
  classical
  have pinv := Γ.g.pair_invol
  have hwf := hD.wf
  have hinj := Function.Involutive.injective pinv
  have hxc₁ : Γ.g.pair x₁ = c₁ := by rw [← pc₁, pinv]
  have hxc₂ : Γ.g.pair x₂ = c₂ := by rw [← pc₂, pinv]
  have hpy : Γ.g.pair y₂ = y₁ := by rw [← py, pinv]
  have hW₁ : ∀ h, Γ.g.vtx h = w₁ → h = γ₁ ∨ h = x₁ ∨ h = y₁ := by
    obtain ⟨y, -, -, -, hW⟩ := GE.qqg_third_leg hD R k₁ hγ₁ hx₁ xγ₁
    have : y₁ = y := by
      rcases hW y₁ hy₁ with e | e | e
      exacts [absurd e yγ₁, absurd e yx₁, e]
    rw [this]; exact hW
  have hW₂ : ∀ h, Γ.g.vtx h = w₂ → h = γ₂ ∨ h = x₂ ∨ h = y₂ := by
    obtain ⟨y, -, -, -, hW⟩ := GE.qqg_third_leg hD R k₂ hγ₂ hx₂ xγ₂
    have : y₂ = y := by
      rcases hW y₂ hy₂ with e | e | e
      exacts [absurd e yγ₂, absurd e yx₂, e]
    rw [this]; exact hW
  have hcl := (GE.current_pair_fields hD kc hc₁ hc₂ hc).1
  obtain ⟨d₁, d₂, hdne, hdeq⟩ := Finset.card_eq_two.mp (GE.current_legs hD kc').1
  have hmem : ∀ h, h ∈ Γ.g.halfEdgesAt c' ↔ Γ.g.vtx h = c' := fun h => by
    simp only [FGraph.halfEdgesAt, Finset.mem_filter, Finset.mem_univ, true_and]
  have hd₁ : Γ.g.vtx d₁ = c' := (hmem d₁).1 (by rw [hdeq]; simp)
  have hd₂ : Γ.g.vtx d₂ = c' := (hmem d₂).1 (by rw [hdeq]; simp)
  obtain ⟨hdl, hdf⟩ := GE.current_pair_fields hD kc' hd₁ hd₂ hdne
  have fx₁ : Γ.g.field x₁ = .antiquark gc := by rw [← pc₁, hwf.dual, fc₁]; rfl
  have fx₂ : Γ.g.field x₂ = .quark gc := by rw [← pc₂, hwf.dual, fc₂]; rfl
  have eg₁ : g₁ = gc := by
    rcases GE.qqg_leg_cases hD k₁ hx₁ with h | h | h <;> rw [fx₁] at h <;>
      first | exact (FieldKind.antiquark.inj h).symm | cases h
  have eg₂ : g₂ = gc := by
    rcases GE.qqg_leg_cases hD k₂ hx₂ with h | h | h <;> rw [fx₂] at h <;>
      first | exact (FieldKind.quark.inj h).symm | cases h
  rw [eg₁] at k₁
  rw [eg₂] at k₂
  have fy₁ : Γ.g.field y₁ = .quark gc := by
    rcases GE.qqg_pair_fields hD k₁ hγ₁ fγ₁ hx₁ hy₁ xγ₁ yγ₁ (Ne.symm yx₁) with ⟨h, -⟩ | ⟨-, h⟩
    · rw [fx₁] at h; cases h
    · exact h
  have hTT : ∀ x, Γ.g.vtx x = u → Γ.g.vtx (Γ.g.pair x) ≠ u := fun x hx h =>
    hwf.no_target_selfloop x (by rw [hx]; exact ku) (by rw [h]; exact ku)
  have hc't : Γ.g.kind c' ≠ .target := by rw [kc']; simp
  have ud : ∀ d, Γ.g.vtx d = c' → Γ.g.vtx (Γ.g.pair d) = u := by
    intro d hd
    rcases cover (Γ.g.vtx (Γ.g.pair d)) with e | e | e | e | e
    · exact e
    · exfalso
      rcases hcl _ e with h | h
      · exact h1c' (by rw [← hx₁, ← pc₁, ← h, pinv, hd])
      · exact h2c' (by rw [← hx₂, ← pc₂, ← h, pinv, hd])
    · exfalso
      rcases hdl d hd with h | h <;> rw [h] at e
      · exact GE.pair_vtx_ne_of_two hD hc't hdl hd₁ hd₂ e
      · exact GE.pair_vtx_ne_of_two hD hc't (fun k hk => (hdl k hk).symm) hd₂ hd₁ e
    · exfalso
      rcases hW₁ _ e with h | h | h
      · exact huc' (by rw [← hd, ← pinv d, h, h₁])
      · exact hcc' (by rw [← hc₁, ← hxc₁, ← h, pinv, hd])
      · exact h2c' (by rw [← hy₂, ← py, ← h, pinv, hd])
    · exfalso
      rcases hW₂ _ e with h | h | h
      · exact huc' (by rw [← hd, ← pinv d, h, h₂])
      · exact hcc' (by rw [← hc₂, ← hxc₂, ← h, pinv, hd])
      · exact h1c' (by rw [← hy₁, ← hpy, ← h, pinv, hd])
  obtain ⟨F, hFd⟩ : ∃ F : Finset (Fin Γ.g.nH), F = {γ₁, γ₂, d₁, d₂} := ⟨_, rfl⟩
  have hF : ∀ a, Γ.g.vtx a = u → Γ.g.pair a ∈ F := by
    intro a ha
    rcases cover (Γ.g.vtx (Γ.g.pair a)) with e | e | e | e | e
    · exact absurd e (hTT a ha)
    · exfalso
      rcases hcl _ e with h | h
      · exact h1u (by rw [← hx₁, ← pc₁, ← h, pinv, ha])
      · exact h2u (by rw [← hx₂, ← pc₂, ← h, pinv, ha])
    · rcases hdl _ e with h | h <;> rw [h, hFd] <;> simp
    · rcases hW₁ _ e with h | h | h
      · rw [h, hFd]; simp
      · exact absurd (show u = c by rw [← ha, ← pinv a, h, hxc₁, hc₁]) huc
      · exact absurd (show w₂ = u by rw [← hy₂, ← py, ← h, pinv, ha]) h2u
    · rcases hW₂ _ e with h | h | h
      · rw [h, hFd]; simp
      · exact absurd (show u = c by rw [← ha, ← pinv a, h, hxc₂, hc₂]) huc
      · exact absurd (show w₁ = u by rw [← hy₁, ← hpy, ← h, pinv, ha]) h1u
  have key : ∀ z ∈ F, Γ.g.vtx (Γ.g.pair z) = u := by
    intro z hz
    rw [hFd] at hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with e | e | e | e <;> rw [e]
    exacts [h₁, h₂, ud d₁ hd₁, ud d₂ hd₂]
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
  have Lg₁ : LegAdj Γ u .gluon w₁ :=
    ⟨Γ.g.pair γ₁, h₁, by rw [hwf.dual, fγ₁]; rfl, by rw [pinv, hγ₁]⟩
  have Lg₂ : LegAdj Γ u .gluon w₂ :=
    ⟨Γ.g.pair γ₂, h₂, by rw [hwf.dual, fγ₂]; rfl, by rw [pinv, hγ₂]⟩
  have Lc₁ : LegAdj Γ c (.quark gc) w₁ := ⟨c₁, hc₁, fc₁, by rw [pc₁, hx₁]⟩
  have Lc₂ : LegAdj Γ c (.antiquark gc) w₂ := ⟨c₂, hc₂, fc₂, by rw [pc₂, hx₂]⟩
  have Ly : LegAdj Γ w₁ (.quark gc) w₂ := ⟨y₁, hy₁, fy₁, by rw [py, hy₂]⟩
  have Ld : LegAdj Γ u (.quark gc') c' ∧ LegAdj Γ u (.antiquark gc') c' := by
    rcases hdf with ⟨f1, f2⟩ | ⟨f1, f2⟩
    · exact ⟨⟨Γ.g.pair d₂, ud d₂ hd₂, by rw [hwf.dual, f2]; rfl, by rw [pinv, hd₂]⟩,
        ⟨Γ.g.pair d₁, ud d₁ hd₁, by rw [hwf.dual, f1]; rfl, by rw [pinv, hd₁]⟩⟩
    · exact ⟨⟨Γ.g.pair d₁, ud d₁ hd₁, by rw [hwf.dual, f1]; rfl, by rw [pinv, hd₁]⟩,
        ⟨Γ.g.pair d₂, ud d₂ hd₂, by rw [hwf.dual, f2]; rfl, by rw [pinv, hd₂]⟩⟩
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
    generalize hG : catEarsTriangleRightFG gc gc' = Γ₀
    exact (mem_catEarsTriangleRightFG_of_adj' hD gc gc' hG
      (five_bijective huc' huc (Ne.symm h1u) (Ne.symm h2u) (Ne.symm hcc') (Ne.symm h1c')
        (Ne.symm h2c') (Ne.symm h1c) (Ne.symm h2c) h12 cover') hnH hTT
      Ld.1 Ld.2 Lg₁ Lg₂ Lc₁ Lc₂ Ly ku kc' kc k₁ k₂ su (by simp [sc', hsc]) hsc
      (sw₁.trans hsc) (sw₂.trans hsc))
  · refine .inl ?_
    generalize hG : catEarsTriangleLeftFG gc gc' = Γ₀
    exact (mem_catEarsTriangleLeftFG_of_adj' hD gc gc' hG
      (five_bijective huc huc' (Ne.symm h1u) (Ne.symm h2u) hcc' (Ne.symm h1c) (Ne.symm h2c)
        (Ne.symm h1c') (Ne.symm h2c') h12 cover) hnH hTT
      Lg₁ Lg₂ Ld.1 Ld.2 Lc₁ Lc₂ Ly ku kc kc' k₁ k₂ su hsc (by simp [sc', hsc])
      (sw₁.trans hsc) (sw₂.trans hsc))

/-- **[R.15a.3.E.h2j31] Vertex entries with both gluons at the target are N2** (B67, h2j step 3):
in the setting of [R.15a.3.p3.h6x], if `Γ` fails `Keep` (not needed: the target legs are forced),
both gluon legs end at the target and the entry is a vertex, `Γ` is a labelling of
`catEarsTriangleLeftFG f g` or `catEarsTriangleRightFG f g` ([R.15a.3.E.h2j29],
[R.15a.3.E.h2j30] in the orientation of the triangle). -/
theorem GE.catEarsTriangle_classify {Γ : CutGraph nf} (hΓ : Γ ∈ disGraphs nf 2)
    (hct : ∀ v, (Γ.g.kind v).ctOrder = none) (R : GE.MomentumRouting Γ)
    {e : GE.UVSub Γ} (he : e ∈ GE.uvSubsOf R) (hk : e.kind = .vertex)
    {u p q w₁ w₂ : Fin Γ.g.nV} {gp gq g₁ g₂ : Fin nf}
    (ku : Γ.g.kind u = .target) (kp : Γ.g.kind p = .current gp) (kq : Γ.g.kind q = .current gq)
    (k₁ : Γ.g.kind w₁ = .qqg g₁) (k₂ : Γ.g.kind w₂ = .qqg g₂)
    (su : Γ.side u = true) (sp : Γ.side p = true) (sq : Γ.side q = false)
    (hup : u ≠ p) (huq : u ≠ q) (hpq : p ≠ q) (h1u : w₁ ≠ u) (h1p : w₁ ≠ p) (h1q : w₁ ≠ q)
    (h2u : w₂ ≠ u) (h2p : w₂ ≠ p) (h2q : w₂ ≠ q) (h12 : w₁ ≠ w₂)
    (cover : ∀ v, v = u ∨ v = p ∨ v = q ∨ v = w₁ ∨ v = w₂) {γ₁ γ₂ : Fin Γ.g.nH}
    (hγ₁ : Γ.g.vtx γ₁ = w₁) (fγ₁ : Γ.g.field γ₁ = .gluon)
    (hγ₂ : Γ.g.vtx γ₂ = w₂) (fγ₂ : Γ.g.field γ₂ = .gluon)
    (h₁ : Γ.g.vtx (Γ.g.pair γ₁) = u) (h₂ : Γ.g.vtx (Γ.g.pair γ₂) = u) :
    ∃ f g, Γ ∈ labellings (catEarsTriangleLeftFG f g) ∨ Γ ∈ labellings (catEarsTriangleRightFG f g) := by
  have hD : Γ.IsDIS := by
    simp only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hΓ; exact hΓ.1
  obtain ⟨c, gc, c₁, c₂, x₁, x₂, y₁, y₂, kc, hc₁, hc₂, hc, hx₁, hx₂, pc₁, pc₂, xγ₁, xγ₂, hy₁, hy₂,
    yγ₁, yx₁, yγ₂, yx₂, py, sw₁, sw₂⟩ := GE.triangle_of_gluons_target hΓ hct R he hk ku kp kq
      k₁ k₂ h12 h1u h2u cover hγ₁ fγ₁ hγ₂ fγ₂ h₁ h₂
  have core : ∀ c', ∀ gc', Γ.g.kind c' = .current gc' → u ≠ c → u ≠ c' → c ≠ c' → w₁ ≠ c →
      w₁ ≠ c' → w₂ ≠ c → w₂ ≠ c' → (∀ v, v = u ∨ v = c ∨ v = c' ∨ v = w₁ ∨ v = w₂) →
      Γ.side c ≠ Γ.side c' →
    ∃ f g, Γ ∈ labellings (catEarsTriangleLeftFG f g) ∨ Γ ∈ labellings (catEarsTriangleRightFG f g) := by
    intro c' gc' kc' huc huc' hcc' h1c h1c' h2c h2c' cov hs
    have hpy : Γ.g.pair y₂ = y₁ := by rw [← py, Γ.g.pair_invol]
    have cov' : ∀ v, v = u ∨ v = c ∨ v = c' ∨ v = w₂ ∨ v = w₁ := fun v => by
      rcases cov v with h | h | h | h | h
      exacts [.inl h, .inr (.inl h), .inr (.inr (.inl h)), .inr (.inr (.inr (.inr h))),
        .inr (.inr (.inr (.inl h)))]
    rcases (GE.current_pair_fields hD kc hc₁ hc₂ hc).2 with ⟨f1, f2⟩ | ⟨f1, f2⟩
    · exact GE.catEarsTriangle_inner hD R huc huc' hcc' h1u h1c h1c' h2u h2c h2c' h12 cov ku kc
        kc' k₁ k₂ su sw₁ sw₂ hs hγ₁ fγ₁ hγ₂ fγ₂ h₁ h₂ hc₁ hc₂ hc hx₁ hx₂ pc₁ pc₂ xγ₁ xγ₂ hy₁ hy₂
        yγ₁ yx₁ yγ₂ yx₂ py f1 f2
    · exact GE.catEarsTriangle_inner hD R huc huc' hcc' h2u h2c h2c' h1u h1c h1c' (Ne.symm h12)
        cov' ku kc kc' k₂ k₁ su sw₂ sw₁ hs hγ₂ fγ₂ hγ₁ fγ₁ h₂ h₁ hc₂ hc₁ (Ne.symm hc) hx₂ hx₁ pc₂
        pc₁ xγ₂ xγ₁ hy₂ hy₁ yγ₂ yx₂ yγ₁ yx₁ hpy f2 f1
  rcases cover c with h | h | h | h | h
  · rw [h, ku] at kc; cases kc
  · subst h
    exact core q gq kq hup huq hpq h1p h1q h2p h2q cover (by rw [sp, sq]; decide)
  · subst h
    exact core p gp kp huq hup (Ne.symm hpq) h1q h1p h2q h2p (fun v => by
      rcases cover v with h | h | h | h | h
      exacts [.inl h, .inr (.inr (.inl h)), .inr (.inl h), .inr (.inr (.inr (.inl h))),
        .inr (.inr (.inr (.inr h)))]) (by rw [sq, sp]; decide)
  · rw [h, k₁] at kc; cases kc
  · rw [h, k₂] at kc; cases kc

end DISFact.CtGraphs
