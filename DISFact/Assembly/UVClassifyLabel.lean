import DISFact.Assembly.UVClassifyShape
import DISFact.Assembly.CtClassifyLegs

/-!
# Labellings from leg adjacency ([R.15a.3.p3] h4 (ii), B62 (b) step 4)

[R.15a.3.p3.h7a] `CtGraphs.LegAdj Γ a φ b`: vertex `a` has a leg of field `φ` whose line ends at
`b`. [R.15a.3.p3.h7b] `CtGraphs.mem_labellings_of_legAdj`: a vertex bijection `V` with matching
kinds and sides, under which every leg of the skeleton `Γ₀` has a matching leg of `Γ` (same field,
far end the image of the far end), identifies a labelling, when half-edges are determined by vertex
and field (in both graphs) and `Γ` has as many half-edges as `Γ₀`. The half-edge bijection is
chosen, not written down (cf. [R.15a.3.p2h.h14]). [R.15a.3.p3.h7f], [R.15a.3.p3.h7g1]–[h7g11]: each
of the 12 `Keep` skeletons from its quark (antiquark) chain, gluon, kinds and sides.
-/

namespace DISFact.CtGraphs

variable {nf : ℕ}

/-- **[R.15a.3.p3.h7a] Leg adjacency:** vertex `a` has a leg of field `φ` whose line ends at
vertex `b`. -/
def LegAdj (Γ : CutGraph nf) (a : Fin Γ.g.nV) (φ : FieldKind nf) (b : Fin Γ.g.nV) : Prop :=
  ∃ x, Γ.g.vtx x = a ∧ Γ.g.field x = φ ∧ Γ.g.vtx (Γ.g.pair x) = b

/-- **[R.15a.3.p3.h7a1] Leg adjacency is symmetric up to the dual field.** -/
theorem LegAdj.symm {Γ : CutGraph nf} (hdual : ∀ h, Γ.g.field (Γ.g.pair h) = (Γ.g.field h).dual)
    {a b : Fin Γ.g.nV} {φ : FieldKind nf} (h : LegAdj Γ a φ b) : LegAdj Γ b φ.dual a := by
  obtain ⟨x, hx, hf, hp⟩ := h
  exact ⟨Γ.g.pair x, hp, by rw [hdual, hf], by rw [Γ.g.pair_invol, hx]⟩

/-- **[R.15a.3.p3.h7b] Labellings from leg adjacency** (B62 (b) step 4). -/
theorem mem_labellings_of_legAdj {Γ₀ Γ : CutGraph nf}
    (V : Fin Γ₀.g.nV → Fin Γ.g.nV) (hV : Function.Bijective V) (hnH : Γ.g.nH = Γ₀.g.nH)
    (huniq : ∀ x y, Γ.g.vtx x = Γ.g.vtx y → Γ.g.field x = Γ.g.field y → x = y)
    (huniq₀ : ∀ x y, Γ₀.g.vtx x = Γ₀.g.vtx y → Γ₀.g.field x = Γ₀.g.field y → x = y)
    (hdual : ∀ h, Γ.g.field (Γ.g.pair h) = (Γ.g.field h).dual)
    (hdual₀ : ∀ h, Γ₀.g.field (Γ₀.g.pair h) = (Γ₀.g.field h).dual)
    (hadj : ∀ h, LegAdj Γ (V (Γ₀.g.vtx h)) (Γ₀.g.field h) (V (Γ₀.g.vtx (Γ₀.g.pair h))))
    (hkind : ∀ v, Γ.g.kind (V v) = Γ₀.g.kind v)
    (hside : ∀ v, Γ.side (V v) = Γ₀.side v) :
    Γ ∈ labellings Γ₀ := by
  classical
  choose H hHv hHf hHp using hadj
  have hinj : Function.Injective H := by
    intro i j hij
    refine huniq₀ i j (hV.1 ?_) ?_
    · rw [← hHv i, ← hHv j, hij]
    · rw [← hHf i, ← hHf j, hij]
  have hH : Function.Bijective H :=
    (Fintype.bijective_iff_injective_and_card H).mpr ⟨hinj, by simp [hnH]⟩
  refine mem_labellings_of_bijective V H hV hH hHv hkind (fun h => ?_) hHf hside
  refine huniq _ _ ?_ ?_
  · rw [hHp, hHv]
  · rw [hdual, hHf, hHf, hdual₀]

/-- **[R.15a.3.p3.h7c] Half-edges at a current or `qqg` vertex are determined by their field**
(the vertex signature has no repeated field). -/
theorem vtxField_inj {Γ : CutGraph nf} (hD : Γ.IsDIS) {v : Fin Γ.g.nV}
    (hv : (∃ g, Γ.g.kind v = .current g) ∨ ∃ g, Γ.g.kind v = .qqg g) {x y : Fin Γ.g.nH}
    (hx : Γ.g.vtx x = v) (hy : Γ.g.vtx y = v) (hf : Γ.g.field x = Γ.g.field y) : x = y := by
  classical
  obtain ⟨M, hM, hnd⟩ : ∃ M : Multiset (FieldKind nf), (Γ.g.kind v).signature = some M ∧ M.Nodup := by
    rcases hv with ⟨g, hg⟩ | ⟨g, hg⟩
    · exact ⟨{.quark g, .antiquark g}, by rw [hg]; rfl, by simp⟩
    · exact ⟨{.quark g, .antiquark g, .gluon}, by rw [hg]; rfl, by simp⟩
  have hmap : (Γ.g.halfEdgesAt v).val.map Γ.g.field = M := by
    rcases hD.wf.signature v M hM with hm | ⟨a, ha, -⟩
    · exact hm
    · exact absurd ha (hD.no_pdfOp v a)
  rw [← hmap] at hnd
  exact Multiset.inj_on_of_nodup_map hnd x (by simpa [FGraph.halfEdgesAt] using hx) y
    (by simpa [FGraph.halfEdgesAt] using hy) hf

/-- **[R.15a.3.p3.h7d] Outer lines of a vertex entry** (B62 (b) step 3b): with the triangle
`c`–`w₁`–`w₂` of [R.15a.3.p3.h6y9] (lines `c₁x₁`, `c₂x₂`, `γ₁γ₂`), the third legs `y₁`, `y₂` end
one at the target `u` and one at the other current `c'`, and the other leg of `c'` ends at `u`. -/
theorem vertex_outer {Γ : CutGraph nf} (hD : Γ.IsDIS) {u c c' w₁ w₂ : Fin Γ.g.nV}
    (htgt : ∀ v, Γ.g.kind v = .target → v = u) (hu : Γ.g.kind u = .target)
    (cover : ∀ v, v = u ∨ v = c ∨ v = c' ∨ v = w₁ ∨ v = w₂)
    (huc : u ≠ c) (huc' : u ≠ c') (hcc' : c ≠ c') (hw₁u : w₁ ≠ u) (hw₁c : w₁ ≠ c)
    (hw₁c' : w₁ ≠ c') (hw₂u : w₂ ≠ u) (hw₂c : w₂ ≠ c) (hw₂c' : w₂ ≠ c') (h12 : w₁ ≠ w₂)
    {t₁ t₂ c₁ c₂ d₁ d₂ γ₁ x₁ y₁ γ₂ x₂ y₂ : Fin Γ.g.nH}
    (hT : ∀ h, Γ.g.vtx h = u → h = t₁ ∨ h = t₂) (ht₁ : Γ.g.vtx t₁ = u)
    (hc : ∀ h, Γ.g.vtx h = c → h = c₁ ∨ h = c₂) (hd : ∀ h, Γ.g.vtx h = c' → h = d₁ ∨ h = d₂)
    (hW₁ : ∀ h, Γ.g.vtx h = w₁ → h = γ₁ ∨ h = x₁ ∨ h = y₁)
    (hW₂ : ∀ h, Γ.g.vtx h = w₂ → h = γ₂ ∨ h = x₂ ∨ h = y₂)
    (hc₁ : Γ.g.vtx c₁ = c) (hc₂ : Γ.g.vtx c₂ = c) (hd₁ : Γ.g.vtx d₁ = c') (hd₂ : Γ.g.vtx d₂ = c')
    (hγ₁ : Γ.g.vtx γ₁ = w₁) (hx₁ : Γ.g.vtx x₁ = w₁) (hy₁ : Γ.g.vtx y₁ = w₁)
    (hγ₂ : Γ.g.vtx γ₂ = w₂) (hx₂ : Γ.g.vtx x₂ = w₂) (hy₂ : Γ.g.vtx y₂ = w₂)
    (hyx₁ : y₁ ≠ x₁) (hyx₂ : y₂ ≠ x₂) (hyγ₁ : y₁ ≠ γ₁) (hyγ₂ : y₂ ≠ γ₂)
    (hγ : Γ.g.pair γ₁ = γ₂) (hcx₁ : Γ.g.pair c₁ = x₁) (hcx₂ : Γ.g.pair c₂ = x₂) :
    (Γ.g.vtx (Γ.g.pair y₁) = u ∧ Γ.g.vtx (Γ.g.pair y₂) = c' ∧
        ∀ d, Γ.g.vtx d = c' → d ≠ Γ.g.pair y₂ → Γ.g.vtx (Γ.g.pair d) = u) ∨
      (Γ.g.vtx (Γ.g.pair y₂) = u ∧ Γ.g.vtx (Γ.g.pair y₁) = c' ∧
        ∀ d, Γ.g.vtx d = c' → d ≠ Γ.g.pair y₁ → Γ.g.vtx (Γ.g.pair d) = u) := by
  have pinv : ∀ h, Γ.g.pair (Γ.g.pair h) = h := Γ.g.pair_invol
  have vx : ∀ a b, Γ.g.pair a = b → Γ.g.vtx a = Γ.g.vtx (Γ.g.pair b) := by
    intro a b h; rw [← h, pinv]
  have hxc₁ : Γ.g.pair x₁ = c₁ := by rw [← hcx₁, pinv]
  have hxc₂ : Γ.g.pair x₂ = c₂ := by rw [← hcx₂, pinv]
  have hγ' : Γ.g.pair γ₂ = γ₁ := by rw [← hγ, pinv]
  have nself := hD.wf.no_external
  have pinj : ∀ a b, Γ.g.pair a = b → a = Γ.g.pair b := fun a b h => by rw [← h, pinv]
  have hcu : c ≠ u := huc.symm
  have hc'u : c' ≠ u := huc'.symm
  have hc'c : c' ≠ c := hcc'.symm
  have huw₁ : u ≠ w₁ := hw₁u.symm
  have huw₂ : u ≠ w₂ := hw₂u.symm
  have hcw₁ : c ≠ w₁ := hw₁c.symm
  have hcw₂ : c ≠ w₂ := hw₂c.symm
  have hc'w₁ : c' ≠ w₁ := hw₁c'.symm
  have hc'w₂ : c' ≠ w₂ := hw₂c'.symm
  have h21 : w₂ ≠ w₁ := h12.symm
  have hc't : Γ.g.kind c' ≠ .target := fun h => huc' (htgt c' h).symm
  -- the pair of `y₁` (resp. `y₂`) is not at `c`, nor at `w₁`, `w₂` except as `y₂` (resp. `y₁`)
  have yy : Γ.g.pair y₁ ≠ y₂ := by
    intro hyy
    have hyy' : Γ.g.pair y₂ = y₁ := by rw [← hyy, pinv]
    refine GE.false_of_closed_cover hD
      (fun h => Γ.g.vtx h = c ∨ Γ.g.vtx h = w₁ ∨ Γ.g.vtx h = w₂) (fun h hh => ?_)
      (fun h hh => ?_) ⟨γ₁, .inr (.inl hγ₁)⟩ (fun h k hh hk => by rw [hk]; exact hh)
    · rcases hh with hh | hh | hh
      · rcases hc _ hh with rfl | rfl
        · exact .inr (.inl (by rw [hcx₁, hx₁]))
        · exact .inr (.inr (by rw [hcx₂, hx₂]))
      · rcases hW₁ _ hh with rfl | rfl | rfl
        · exact .inr (.inr (by rw [hγ, hγ₂]))
        · exact .inl (by rw [hxc₁, hc₁])
        · exact .inr (.inr (by rw [hyy, hy₂]))
      · rcases hW₂ _ hh with rfl | rfl | rfl
        · exact .inr (.inl (by rw [hγ', hγ₁]))
        · exact .inl (by rw [hxc₂, hc₂])
        · exact .inr (.inl (by rw [hyy', hy₁]))
    · intro ht
      rcases hh with hh | hh | hh <;> rw [hh] at ht
      · exact huc (htgt c ht).symm
      · exact hw₁u (htgt w₁ ht)
      · exact hw₂u (htgt w₂ ht)
  have yy' : Γ.g.pair y₂ ≠ y₁ := fun h => yy (by rw [← h, pinv])
  have loc : ∀ z, z = y₁ ∨ z = y₂ → Γ.g.vtx (Γ.g.pair z) = u ∨ Γ.g.vtx (Γ.g.pair z) = c' := by
    intro z hz
    rcases cover (Γ.g.vtx (Γ.g.pair z)) with h | h | h | h | h
    · exact .inl h
    · exfalso
      rcases hz with rfl | rfl <;> rcases hc _ h with h' | h'
      all_goals first
        | exact hyx₁ ((pinj _ _ h').trans hcx₁) | exact hyx₂ ((pinj _ _ h').trans hcx₂)
        | (have e := vx _ _ h'; simp only [hcx₁, hcx₂, hx₁, hx₂, hy₁, hy₂] at e
           first | exact absurd e ‹_› | exact absurd e.symm ‹_›)
    · exact .inr h
    · exfalso
      rcases hz with rfl | rfl <;> rcases hW₁ _ h with h' | h' | h'
      all_goals first
        | exact nself _ h' | exact yy' h' | exact yy h'
        | exact hyγ₁ ((pinj _ _ h').trans hγ') | exact hyγ₂ ((pinj _ _ h').trans hγ)
        | (have e := vx _ _ h'
           simp only [hγ, hγ', hγ₁, hγ₂, hxc₁, hxc₂, hc₁, hc₂, hy₁, hy₂] at e
           first | exact absurd e ‹_› | exact absurd e.symm ‹_›)
    · exfalso
      rcases hz with rfl | rfl <;> rcases hW₂ _ h with h' | h' | h'
      all_goals first
        | exact nself _ h' | exact yy' h' | exact yy h'
        | exact hyγ₁ ((pinj _ _ h').trans hγ') | exact hyγ₂ ((pinj _ _ h').trans hγ)
        | (have e := vx _ _ h'
           simp only [hγ, hγ', hγ₁, hγ₂, hxc₁, hxc₂, hc₁, hc₂, hy₁, hy₂] at e
           first | exact absurd e ‹_› | exact absurd e.symm ‹_›)
  -- a leg of `c'` other than the pairs of `y₁`, `y₂` ends at `u`
  have dloc : ∀ d, Γ.g.vtx d = c' → d ≠ Γ.g.pair y₁ → d ≠ Γ.g.pair y₂ →
      Γ.g.vtx (Γ.g.pair d) = u := by
    intro d hdc n1 n2
    rcases cover (Γ.g.vtx (Γ.g.pair d)) with h | h | h | h | h
    · exact h
    · rcases hc _ h with h' | h'
      · have e := vx _ _ h'; rw [hcx₁, hx₁, hdc] at e; exact absurd e.symm hw₁c'
      · have e := vx _ _ h'; rw [hcx₂, hx₂, hdc] at e; exact absurd e.symm hw₂c'
    · exfalso
      rcases hd _ hdc with rfl | rfl
      · exact GE.pair_vtx_ne_of_two hD hc't hd hdc hd₂ h
      · exact GE.pair_vtx_ne_of_two hD hc't (fun h hh => (hd h hh).symm) hdc hd₁ h
    · rcases hW₁ _ h with h' | h' | h'
      · have e := vx _ _ h'; rw [hγ, hγ₂, hdc] at e; exact absurd e hc'w₂
      · have e := vx _ _ h'; rw [hxc₁, hc₁, hdc] at e; exact absurd e hc'c
      · exact absurd (by rw [← h', pinv]) n1
    · rcases hW₂ _ h with h' | h' | h'
      · have e := vx _ _ h'; rw [hγ', hγ₁, hdc] at e; exact absurd e hc'w₁
      · have e := vx _ _ h'; rw [hxc₂, hc₂, hdc] at e; exact absurd e hc'c
      · exact absurd (by rw [← h', pinv]) n2
  -- not both `y`'s at `u`, not both at `c'`
  have ne12 : Γ.g.pair y₁ ≠ Γ.g.pair y₂ := fun h => by
    have := congrArg Γ.g.vtx (show y₁ = y₂ by rw [← pinv y₁, h, pinv])
    rw [hy₁, hy₂] at this; exact h12 this
  rcases loc y₁ (.inl rfl) with a | a <;> rcases loc y₂ (.inr rfl) with b | b
  · -- both at `u`: then the legs of `c'` have nowhere to go
    have hT' : ∀ z, Γ.g.vtx z = u → z = Γ.g.pair y₁ ∨ z = Γ.g.pair y₂ := by
      intro z hz
      rcases hT _ a with h1 | h1 <;> rcases hT _ b with h2 | h2 <;> rcases hT _ hz with rfl | rfl
      all_goals first | exact .inl h1.symm | exact .inr h2.symm | exact absurd (h1.trans h2.symm) ne12
    have e := dloc d₁ hd₁ (fun h => hc'u (by rw [← hd₁, h, a]))
      (fun h => hc'u (by rw [← hd₁, h, b]))
    rcases hT' _ e with h | h
    · have := congrArg Γ.g.vtx (show d₁ = y₁ by rw [← pinv d₁, h, pinv])
      rw [hd₁, hy₁] at this; exact absurd this.symm hw₁c'
    · have := congrArg Γ.g.vtx (show d₁ = y₂ by rw [← pinv d₁, h, pinv])
      rw [hd₁, hy₂] at this; exact absurd this.symm hw₂c'
  · exact .inl ⟨a, b, fun d hdc n2 => dloc d hdc (fun h => hc'u (by rw [← hdc, h, a])) n2⟩
  · exact .inr ⟨b, a, fun d hdc n1 => dloc d hdc n1 (fun h => hc'u (by rw [← hdc, h, b]))⟩
  · -- both at `c'`: the leg `t₁` of `u` has nowhere to go
    have hD' : ∀ z, Γ.g.vtx z = c' → z = Γ.g.pair y₁ ∨ z = Γ.g.pair y₂ := by
      intro z hz
      rcases hd _ a with h1 | h1 <;> rcases hd _ b with h2 | h2 <;> rcases hd _ hz with rfl | rfl
      all_goals first | exact .inl h1.symm | exact .inr h2.symm | exact absurd (h1.trans h2.symm) ne12
    have nt := hD.wf.no_target_selfloop t₁ (by rw [ht₁]; exact hu)
    rcases cover (Γ.g.vtx (Γ.g.pair t₁)) with h | h | h | h | h
    · rw [h] at nt; exact (nt hu).elim
    · rcases hc _ h with h' | h'
      · have e := vx _ _ h'; rw [hcx₁, hx₁, ht₁] at e; exact absurd e.symm hw₁u
      · have e := vx _ _ h'; rw [hcx₂, hx₂, ht₁] at e; exact absurd e.symm hw₂u
    · rcases hD' _ h with h' | h'
      · have := congrArg Γ.g.vtx (show t₁ = y₁ by rw [← pinv t₁, h', pinv])
        rw [ht₁, hy₁] at this; exact absurd this.symm hw₁u
      · have := congrArg Γ.g.vtx (show t₁ = y₂ by rw [← pinv t₁, h', pinv])
        rw [ht₁, hy₂] at this; exact absurd this.symm hw₂u
    · rcases hW₁ _ h with h' | h' | h'
      · have e := vx _ _ h'; rw [hγ, hγ₂, ht₁] at e; exact absurd e huw₂
      · have e := vx _ _ h'; rw [hxc₁, hc₁, ht₁] at e; exact absurd e huc
      · have e := vx _ _ h'; rw [a, ht₁] at e; exact absurd e huc'
    · rcases hW₂ _ h with h' | h' | h'
      · have e := vx _ _ h'; rw [hγ', hγ₁, ht₁] at e; exact absurd e huw₁
      · have e := vx _ _ h'; rw [hxc₂, hc₂, ht₁] at e; exact absurd e huc
      · have e := vx _ _ h'; rw [b, ht₁] at e; exact absurd e huc'

/-- **[R.15a.3.p3.h7e] Five distinct vertices covering the graph give a bijection from `Fin 5`.** -/
theorem five_bijective {Γ : CutGraph nf} {a b c d e : Fin Γ.g.nV}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e) (hbc : b ≠ c) (hbd : b ≠ d)
    (hbe : b ≠ e) (hcd : c ≠ d) (hce : c ≠ e) (hde : d ≠ e)
    (cover : ∀ v, v = a ∨ v = b ∨ v = c ∨ v = d ∨ v = e) :
    Function.Bijective (![a, b, c, d, e] : Fin 5 → Fin Γ.g.nV) := by
  refine ⟨fun i j hij => ?_, fun w => ?_⟩
  · fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;>
      first
      | exact hab hij | exact hac hij | exact had hij | exact hae hij | exact hbc hij
      | exact hbd hij | exact hbe hij | exact hcd hij | exact hce hij | exact hde hij
      | exact hab hij.symm | exact hac hij.symm | exact had hij.symm | exact hae hij.symm
      | exact hbc hij.symm | exact hbd hij.symm | exact hbe hij.symm | exact hcd hij.symm
      | exact hce hij.symm | exact hde hij.symm
  · rcases cover w with rfl | rfl | rfl | rfl | rfl
    exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩, ⟨4, rfl⟩]

/-- **[R.15a.3.p3.h7f] `vertexLeft` from its quark chain** (B62 (b) step 4): `u →q w₁ →q p →q w₂
→q q →q u` with the gluon `w₁`–`w₂`, kinds and sides as in [R.15a.3.p3.h4r]. -/
theorem mem_vertexLeft_of_adj {Γ : CutGraph nf} (f : Fin nf) {u p q w₁ w₂ : Fin Γ.g.nV}
    (hV : Function.Bijective (![u, p, q, w₁, w₂] : Fin 5 → Fin Γ.g.nV)) (hnH : Γ.g.nH = 12)
    (huniq : ∀ x y, Γ.g.vtx x = Γ.g.vtx y → Γ.g.field x = Γ.g.field y → x = y)
    (hdual : ∀ h, Γ.g.field (Γ.g.pair h) = (Γ.g.field h).dual)
    (A1 : LegAdj Γ u (.quark f) w₁) (A2 : LegAdj Γ w₁ (.quark f) p)
    (A3 : LegAdj Γ p (.quark f) w₂) (A4 : LegAdj Γ w₂ (.quark f) q)
    (A5 : LegAdj Γ q (.quark f) u) (A6 : LegAdj Γ w₁ .gluon w₂)
    (ku : Γ.g.kind u = .target) (kp : Γ.g.kind p = .current f) (kq : Γ.g.kind q = .current f)
    (k₁ : Γ.g.kind w₁ = .qqg f) (k₂ : Γ.g.kind w₂ = .qqg f)
    (su : Γ.side u = true) (sp : Γ.side p = true) (sq : Γ.side q = false)
    (s₁ : Γ.side w₁ = true) (s₂ : Γ.side w₂ = true) :
    Γ ∈ labellings (vertexLeft f) := by
  generalize hG : vertexLeft f = Γ₀
  have h5 : Γ₀.g.nV = 5 := by subst hG; rfl
  have h12 : Γ.g.nH = Γ₀.g.nH := by subst hG; exact hnH
  refine mem_labellings_of_legAdj (fun i => ![u, p, q, w₁, w₂] (i.cast h5))
    (hV.comp ⟨Fin.cast_injective h5, fun j => ⟨j.cast h5.symm, by simp⟩⟩) h12 huniq ?_ hdual
    ?_ ?_ ?_ ?_ <;> subst hG
  · intro x y hv hf
    fin_cases x <;> fin_cases y <;> first | rfl | simp at hv hf
  · intro h; fin_cases h <;> simp [FieldKind.dual]
  · intro h
    fin_cases h <;> simp <;>
      first
      | exact A1 | exact A2 | exact A3 | exact A4 | exact A5 | exact A6
      | exact A1.symm hdual | exact A2.symm hdual | exact A3.symm hdual | exact A4.symm hdual
      | exact A5.symm hdual | exact A6.symm hdual
  · intro v; fin_cases v <;> simp [ku, kp, kq, k₁, k₂]
  · intro v; fin_cases v <;> simp [su, sp, sq, s₁, s₂]

/-- **[R.15a.3.p3.h7g1] `vertexRight` from its quark chain** (as [R.15a.3.p3.h7f]):
`u → p → w₂ → q → w₁ → u` (quark field) with the gluon `w₁`–`w₂`, kinds and sides as in
[R.15a.3.p3.h4v]. -/
theorem mem_vertexRight_of_adj {Γ : CutGraph nf} (f : Fin nf) {u p q w₁ w₂ : Fin Γ.g.nV}
    (hV : Function.Bijective (![u, p, q, w₁, w₂] : Fin 5 → Fin Γ.g.nV)) (hnH : Γ.g.nH = 12)
    (huniq : ∀ x y, Γ.g.vtx x = Γ.g.vtx y → Γ.g.field x = Γ.g.field y → x = y)
    (hdual : ∀ h, Γ.g.field (Γ.g.pair h) = (Γ.g.field h).dual)
    (A1 : LegAdj Γ u (.quark f) p)
    (A2 : LegAdj Γ p (.quark f) w₂)
    (A3 : LegAdj Γ w₂ (.quark f) q)
    (A4 : LegAdj Γ q (.quark f) w₁)
    (A5 : LegAdj Γ w₁ (.quark f) u)
    (A6 : LegAdj Γ w₁ .gluon w₂)
    (ku : Γ.g.kind u = .target) (kp : Γ.g.kind p = .current f) (kq : Γ.g.kind q = .current f)
    (k₁ : Γ.g.kind w₁ = .qqg f) (k₂ : Γ.g.kind w₂ = .qqg f)
    (su : Γ.side u = true) (sp : Γ.side p = true) (sq : Γ.side q = false)
    (s₁ : Γ.side w₁ = false) (s₂ : Γ.side w₂ = false) :
    Γ ∈ labellings (vertexRight f) := by
  generalize hG : vertexRight f = Γ₀
  have h5 : Γ₀.g.nV = 5 := by subst hG; rfl
  have h12 : Γ.g.nH = Γ₀.g.nH := by subst hG; exact hnH
  refine mem_labellings_of_legAdj (fun i => ![u, p, q, w₁, w₂] (i.cast h5))
    (hV.comp ⟨Fin.cast_injective h5, fun j => ⟨j.cast h5.symm, by simp⟩⟩) h12 huniq ?_ hdual
    ?_ ?_ ?_ ?_ <;> subst hG
  · intro x y hv hf
    fin_cases x <;> fin_cases y <;> first | rfl | simp [FieldKind.dual] at hv hf
  · intro h; fin_cases h <;> simp [FieldKind.dual]
  · intro h
    fin_cases h <;> simp [FieldKind.dual] <;>
      first
      | exact A1 | exact A2 | exact A3 | exact A4 | exact A5 | exact A6
      | exact A1.symm hdual | exact A2.symm hdual | exact A3.symm hdual | exact A4.symm hdual
      | exact A5.symm hdual | exact A6.symm hdual
  · intro v; fin_cases v <;> simp [ku, kp, kq, k₁, k₂]
  · intro v; fin_cases v <;> simp [su, sp, sq, s₁, s₂]

/-- **[R.15a.3.p3.h7g2] `selfEnergyLeft` from its quark chain** (as [R.15a.3.p3.h7f]):
`u → w₁ → w₂ → p → q → u` (quark field) with the gluon `w₁`–`w₂`, kinds and sides as in
[R.15a.3.p3.h4s]. -/
theorem mem_selfEnergyLeft_of_adj {Γ : CutGraph nf} (f : Fin nf) {u p q w₁ w₂ : Fin Γ.g.nV}
    (hV : Function.Bijective (![u, p, q, w₁, w₂] : Fin 5 → Fin Γ.g.nV)) (hnH : Γ.g.nH = 12)
    (huniq : ∀ x y, Γ.g.vtx x = Γ.g.vtx y → Γ.g.field x = Γ.g.field y → x = y)
    (hdual : ∀ h, Γ.g.field (Γ.g.pair h) = (Γ.g.field h).dual)
    (A1 : LegAdj Γ u (.quark f) w₁)
    (A2 : LegAdj Γ w₁ (.quark f) w₂)
    (A3 : LegAdj Γ w₂ (.quark f) p)
    (A4 : LegAdj Γ p (.quark f) q)
    (A5 : LegAdj Γ q (.quark f) u)
    (A6 : LegAdj Γ w₁ .gluon w₂)
    (ku : Γ.g.kind u = .target) (kp : Γ.g.kind p = .current f) (kq : Γ.g.kind q = .current f)
    (k₁ : Γ.g.kind w₁ = .qqg f) (k₂ : Γ.g.kind w₂ = .qqg f)
    (su : Γ.side u = true) (sp : Γ.side p = true) (sq : Γ.side q = false)
    (s₁ : Γ.side w₁ = true) (s₂ : Γ.side w₂ = true) :
    Γ ∈ labellings (selfEnergyLeft f) := by
  generalize hG : selfEnergyLeft f = Γ₀
  have h5 : Γ₀.g.nV = 5 := by subst hG; rfl
  have h12 : Γ.g.nH = Γ₀.g.nH := by subst hG; exact hnH
  refine mem_labellings_of_legAdj (fun i => ![u, p, q, w₁, w₂] (i.cast h5))
    (hV.comp ⟨Fin.cast_injective h5, fun j => ⟨j.cast h5.symm, by simp⟩⟩) h12 huniq ?_ hdual
    ?_ ?_ ?_ ?_ <;> subst hG
  · intro x y hv hf
    fin_cases x <;> fin_cases y <;> first | rfl | simp [FieldKind.dual] at hv hf
  · intro h; fin_cases h <;> simp [FieldKind.dual]
  · intro h
    fin_cases h <;> simp [FieldKind.dual] <;>
      first
      | exact A1 | exact A2 | exact A3 | exact A4 | exact A5 | exact A6
      | exact A1.symm hdual | exact A2.symm hdual | exact A3.symm hdual | exact A4.symm hdual
      | exact A5.symm hdual | exact A6.symm hdual
  · intro v; fin_cases v <;> simp [ku, kp, kq, k₁, k₂]
  · intro v; fin_cases v <;> simp [su, sp, sq, s₁, s₂]

/-- **[R.15a.3.p3.h7g3] `selfEnergyRight` from its quark chain** (as [R.15a.3.p3.h7f]):
`u → p → q → w₂ → w₁ → u` (quark field) with the gluon `w₁`–`w₂`, kinds and sides as in
[R.15a.3.p3.h4w]. -/
theorem mem_selfEnergyRight_of_adj {Γ : CutGraph nf} (f : Fin nf) {u p q w₁ w₂ : Fin Γ.g.nV}
    (hV : Function.Bijective (![u, p, q, w₁, w₂] : Fin 5 → Fin Γ.g.nV)) (hnH : Γ.g.nH = 12)
    (huniq : ∀ x y, Γ.g.vtx x = Γ.g.vtx y → Γ.g.field x = Γ.g.field y → x = y)
    (hdual : ∀ h, Γ.g.field (Γ.g.pair h) = (Γ.g.field h).dual)
    (A1 : LegAdj Γ u (.quark f) p)
    (A2 : LegAdj Γ p (.quark f) q)
    (A3 : LegAdj Γ q (.quark f) w₂)
    (A4 : LegAdj Γ w₂ (.quark f) w₁)
    (A5 : LegAdj Γ w₁ (.quark f) u)
    (A6 : LegAdj Γ w₁ .gluon w₂)
    (ku : Γ.g.kind u = .target) (kp : Γ.g.kind p = .current f) (kq : Γ.g.kind q = .current f)
    (k₁ : Γ.g.kind w₁ = .qqg f) (k₂ : Γ.g.kind w₂ = .qqg f)
    (su : Γ.side u = true) (sp : Γ.side p = true) (sq : Γ.side q = false)
    (s₁ : Γ.side w₁ = false) (s₂ : Γ.side w₂ = false) :
    Γ ∈ labellings (selfEnergyRight f) := by
  generalize hG : selfEnergyRight f = Γ₀
  have h5 : Γ₀.g.nV = 5 := by subst hG; rfl
  have h12 : Γ.g.nH = Γ₀.g.nH := by subst hG; exact hnH
  refine mem_labellings_of_legAdj (fun i => ![u, p, q, w₁, w₂] (i.cast h5))
    (hV.comp ⟨Fin.cast_injective h5, fun j => ⟨j.cast h5.symm, by simp⟩⟩) h12 huniq ?_ hdual
    ?_ ?_ ?_ ?_ <;> subst hG
  · intro x y hv hf
    fin_cases x <;> fin_cases y <;> first | rfl | simp [FieldKind.dual] at hv hf
  · intro h; fin_cases h <;> simp [FieldKind.dual]
  · intro h
    fin_cases h <;> simp [FieldKind.dual] <;>
      first
      | exact A1 | exact A2 | exact A3 | exact A4 | exact A5 | exact A6
      | exact A1.symm hdual | exact A2.symm hdual | exact A3.symm hdual | exact A4.symm hdual
      | exact A5.symm hdual | exact A6.symm hdual
  · intro v; fin_cases v <;> simp [ku, kp, kq, k₁, k₂]
  · intro v; fin_cases v <;> simp [su, sp, sq, s₁, s₂]

/-- **[R.15a.3.p3.h7g4] `selfEnergyCutLeft` from its quark chain** (as [R.15a.3.p3.h7f]):
`u → p → w₁ → w₂ → q → u` (quark field) with the gluon `w₁`–`w₂`, kinds and sides as in
[R.15a.3.p3.h6a]. -/
theorem mem_selfEnergyCutLeft_of_adj {Γ : CutGraph nf} (f : Fin nf) {u p q w₁ w₂ : Fin Γ.g.nV}
    (hV : Function.Bijective (![u, p, q, w₁, w₂] : Fin 5 → Fin Γ.g.nV)) (hnH : Γ.g.nH = 12)
    (huniq : ∀ x y, Γ.g.vtx x = Γ.g.vtx y → Γ.g.field x = Γ.g.field y → x = y)
    (hdual : ∀ h, Γ.g.field (Γ.g.pair h) = (Γ.g.field h).dual)
    (A1 : LegAdj Γ u (.quark f) p)
    (A2 : LegAdj Γ p (.quark f) w₁)
    (A3 : LegAdj Γ w₁ (.quark f) w₂)
    (A4 : LegAdj Γ w₂ (.quark f) q)
    (A5 : LegAdj Γ q (.quark f) u)
    (A6 : LegAdj Γ w₁ .gluon w₂)
    (ku : Γ.g.kind u = .target) (kp : Γ.g.kind p = .current f) (kq : Γ.g.kind q = .current f)
    (k₁ : Γ.g.kind w₁ = .qqg f) (k₂ : Γ.g.kind w₂ = .qqg f)
    (su : Γ.side u = true) (sp : Γ.side p = true) (sq : Γ.side q = false)
    (s₁ : Γ.side w₁ = true) (s₂ : Γ.side w₂ = true) :
    Γ ∈ labellings (selfEnergyCutLeft f) := by
  generalize hG : selfEnergyCutLeft f = Γ₀
  have h5 : Γ₀.g.nV = 5 := by subst hG; rfl
  have h12 : Γ.g.nH = Γ₀.g.nH := by subst hG; exact hnH
  refine mem_labellings_of_legAdj (fun i => ![u, p, q, w₁, w₂] (i.cast h5))
    (hV.comp ⟨Fin.cast_injective h5, fun j => ⟨j.cast h5.symm, by simp⟩⟩) h12 huniq ?_ hdual
    ?_ ?_ ?_ ?_ <;> subst hG
  · intro x y hv hf
    fin_cases x <;> fin_cases y <;> first | rfl | simp [FieldKind.dual] at hv hf
  · intro h; fin_cases h <;> simp [FieldKind.dual]
  · intro h
    fin_cases h <;> simp [FieldKind.dual] <;>
      first
      | exact A1 | exact A2 | exact A3 | exact A4 | exact A5 | exact A6
      | exact A1.symm hdual | exact A2.symm hdual | exact A3.symm hdual | exact A4.symm hdual
      | exact A5.symm hdual | exact A6.symm hdual
  · intro v; fin_cases v <;> simp [ku, kp, kq, k₁, k₂]
  · intro v; fin_cases v <;> simp [su, sp, sq, s₁, s₂]

/-- **[R.15a.3.p3.h7g5] `selfEnergyCutRight` from its quark chain** (as [R.15a.3.p3.h7f]):
`u → p → w₁ → w₂ → q → u` (quark field) with the gluon `w₁`–`w₂`, kinds and sides as in
[R.15a.3.p3.h6b]. -/
theorem mem_selfEnergyCutRight_of_adj {Γ : CutGraph nf} (f : Fin nf) {u p q w₁ w₂ : Fin Γ.g.nV}
    (hV : Function.Bijective (![u, p, q, w₁, w₂] : Fin 5 → Fin Γ.g.nV)) (hnH : Γ.g.nH = 12)
    (huniq : ∀ x y, Γ.g.vtx x = Γ.g.vtx y → Γ.g.field x = Γ.g.field y → x = y)
    (hdual : ∀ h, Γ.g.field (Γ.g.pair h) = (Γ.g.field h).dual)
    (A1 : LegAdj Γ u (.quark f) p)
    (A2 : LegAdj Γ p (.quark f) w₁)
    (A3 : LegAdj Γ w₁ (.quark f) w₂)
    (A4 : LegAdj Γ w₂ (.quark f) q)
    (A5 : LegAdj Γ q (.quark f) u)
    (A6 : LegAdj Γ w₁ .gluon w₂)
    (ku : Γ.g.kind u = .target) (kp : Γ.g.kind p = .current f) (kq : Γ.g.kind q = .current f)
    (k₁ : Γ.g.kind w₁ = .qqg f) (k₂ : Γ.g.kind w₂ = .qqg f)
    (su : Γ.side u = true) (sp : Γ.side p = true) (sq : Γ.side q = false)
    (s₁ : Γ.side w₁ = false) (s₂ : Γ.side w₂ = false) :
    Γ ∈ labellings (selfEnergyCutRight f) := by
  generalize hG : selfEnergyCutRight f = Γ₀
  have h5 : Γ₀.g.nV = 5 := by subst hG; rfl
  have h12 : Γ.g.nH = Γ₀.g.nH := by subst hG; exact hnH
  refine mem_labellings_of_legAdj (fun i => ![u, p, q, w₁, w₂] (i.cast h5))
    (hV.comp ⟨Fin.cast_injective h5, fun j => ⟨j.cast h5.symm, by simp⟩⟩) h12 huniq ?_ hdual
    ?_ ?_ ?_ ?_ <;> subst hG
  · intro x y hv hf
    fin_cases x <;> fin_cases y <;> first | rfl | simp [FieldKind.dual] at hv hf
  · intro h; fin_cases h <;> simp [FieldKind.dual]
  · intro h
    fin_cases h <;> simp [FieldKind.dual] <;>
      first
      | exact A1 | exact A2 | exact A3 | exact A4 | exact A5 | exact A6
      | exact A1.symm hdual | exact A2.symm hdual | exact A3.symm hdual | exact A4.symm hdual
      | exact A5.symm hdual | exact A6.symm hdual
  · intro v; fin_cases v <;> simp [ku, kp, kq, k₁, k₂]
  · intro v; fin_cases v <;> simp [su, sp, sq, s₁, s₂]

/-- **[R.15a.3.p3.h7g6] `antiVertexLeft` from its antiquark chain** (as [R.15a.3.p3.h7f]):
`u → w₁ → p → w₂ → q → u` (antiquark field) with the gluon `w₁`–`w₂`, kinds and sides as in
[R.15a.3.p3.h4z1]. -/
theorem mem_antiVertexLeft_of_adj {Γ : CutGraph nf} (f : Fin nf) {u p q w₁ w₂ : Fin Γ.g.nV}
    (hV : Function.Bijective (![u, p, q, w₁, w₂] : Fin 5 → Fin Γ.g.nV)) (hnH : Γ.g.nH = 12)
    (huniq : ∀ x y, Γ.g.vtx x = Γ.g.vtx y → Γ.g.field x = Γ.g.field y → x = y)
    (hdual : ∀ h, Γ.g.field (Γ.g.pair h) = (Γ.g.field h).dual)
    (A1 : LegAdj Γ u (.antiquark f) w₁)
    (A2 : LegAdj Γ w₁ (.antiquark f) p)
    (A3 : LegAdj Γ p (.antiquark f) w₂)
    (A4 : LegAdj Γ w₂ (.antiquark f) q)
    (A5 : LegAdj Γ q (.antiquark f) u)
    (A6 : LegAdj Γ w₁ .gluon w₂)
    (ku : Γ.g.kind u = .target) (kp : Γ.g.kind p = .current f) (kq : Γ.g.kind q = .current f)
    (k₁ : Γ.g.kind w₁ = .qqg f) (k₂ : Γ.g.kind w₂ = .qqg f)
    (su : Γ.side u = true) (sp : Γ.side p = true) (sq : Γ.side q = false)
    (s₁ : Γ.side w₁ = true) (s₂ : Γ.side w₂ = true) :
    Γ ∈ labellings (antiVertexLeft f) := by
  generalize hG : antiVertexLeft f = Γ₀
  have h5 : Γ₀.g.nV = 5 := by subst hG; rfl
  have h12 : Γ.g.nH = Γ₀.g.nH := by subst hG; exact hnH
  refine mem_labellings_of_legAdj (fun i => ![u, p, q, w₁, w₂] (i.cast h5))
    (hV.comp ⟨Fin.cast_injective h5, fun j => ⟨j.cast h5.symm, by simp⟩⟩) h12 huniq ?_ hdual
    ?_ ?_ ?_ ?_ <;> subst hG
  · intro x y hv hf
    fin_cases x <;> fin_cases y <;> first | rfl | simp [FieldKind.dual] at hv hf
  · intro h; fin_cases h <;> simp [FieldKind.dual]
  · intro h
    fin_cases h <;> simp [FieldKind.dual] <;>
      first
      | exact A1 | exact A2 | exact A3 | exact A4 | exact A5 | exact A6
      | exact A1.symm hdual | exact A2.symm hdual | exact A3.symm hdual | exact A4.symm hdual
      | exact A5.symm hdual | exact A6.symm hdual
  · intro v; fin_cases v <;> simp [ku, kp, kq, k₁, k₂]
  · intro v; fin_cases v <;> simp [su, sp, sq, s₁, s₂]

/-- **[R.15a.3.p3.h7g7] `antiVertexRight` from its antiquark chain** (as [R.15a.3.p3.h7f]):
`u → p → w₂ → q → w₁ → u` (antiquark field) with the gluon `w₁`–`w₂`, kinds and sides as in
[R.15a.3.p3.h4z3]. -/
theorem mem_antiVertexRight_of_adj {Γ : CutGraph nf} (f : Fin nf) {u p q w₁ w₂ : Fin Γ.g.nV}
    (hV : Function.Bijective (![u, p, q, w₁, w₂] : Fin 5 → Fin Γ.g.nV)) (hnH : Γ.g.nH = 12)
    (huniq : ∀ x y, Γ.g.vtx x = Γ.g.vtx y → Γ.g.field x = Γ.g.field y → x = y)
    (hdual : ∀ h, Γ.g.field (Γ.g.pair h) = (Γ.g.field h).dual)
    (A1 : LegAdj Γ u (.antiquark f) p)
    (A2 : LegAdj Γ p (.antiquark f) w₂)
    (A3 : LegAdj Γ w₂ (.antiquark f) q)
    (A4 : LegAdj Γ q (.antiquark f) w₁)
    (A5 : LegAdj Γ w₁ (.antiquark f) u)
    (A6 : LegAdj Γ w₁ .gluon w₂)
    (ku : Γ.g.kind u = .target) (kp : Γ.g.kind p = .current f) (kq : Γ.g.kind q = .current f)
    (k₁ : Γ.g.kind w₁ = .qqg f) (k₂ : Γ.g.kind w₂ = .qqg f)
    (su : Γ.side u = true) (sp : Γ.side p = true) (sq : Γ.side q = false)
    (s₁ : Γ.side w₁ = false) (s₂ : Γ.side w₂ = false) :
    Γ ∈ labellings (antiVertexRight f) := by
  generalize hG : antiVertexRight f = Γ₀
  have h5 : Γ₀.g.nV = 5 := by subst hG; rfl
  have h12 : Γ.g.nH = Γ₀.g.nH := by subst hG; exact hnH
  refine mem_labellings_of_legAdj (fun i => ![u, p, q, w₁, w₂] (i.cast h5))
    (hV.comp ⟨Fin.cast_injective h5, fun j => ⟨j.cast h5.symm, by simp⟩⟩) h12 huniq ?_ hdual
    ?_ ?_ ?_ ?_ <;> subst hG
  · intro x y hv hf
    fin_cases x <;> fin_cases y <;> first | rfl | simp [FieldKind.dual] at hv hf
  · intro h; fin_cases h <;> simp [FieldKind.dual]
  · intro h
    fin_cases h <;> simp [FieldKind.dual] <;>
      first
      | exact A1 | exact A2 | exact A3 | exact A4 | exact A5 | exact A6
      | exact A1.symm hdual | exact A2.symm hdual | exact A3.symm hdual | exact A4.symm hdual
      | exact A5.symm hdual | exact A6.symm hdual
  · intro v; fin_cases v <;> simp [ku, kp, kq, k₁, k₂]
  · intro v; fin_cases v <;> simp [su, sp, sq, s₁, s₂]

/-- **[R.15a.3.p3.h7g8] `antiSelfEnergyLeft` from its antiquark chain** (as [R.15a.3.p3.h7f]):
`u → w₁ → w₂ → p → q → u` (antiquark field) with the gluon `w₁`–`w₂`, kinds and sides as in
[R.15a.3.p3.h4z2]. -/
theorem mem_antiSelfEnergyLeft_of_adj {Γ : CutGraph nf} (f : Fin nf) {u p q w₁ w₂ : Fin Γ.g.nV}
    (hV : Function.Bijective (![u, p, q, w₁, w₂] : Fin 5 → Fin Γ.g.nV)) (hnH : Γ.g.nH = 12)
    (huniq : ∀ x y, Γ.g.vtx x = Γ.g.vtx y → Γ.g.field x = Γ.g.field y → x = y)
    (hdual : ∀ h, Γ.g.field (Γ.g.pair h) = (Γ.g.field h).dual)
    (A1 : LegAdj Γ u (.antiquark f) w₁)
    (A2 : LegAdj Γ w₁ (.antiquark f) w₂)
    (A3 : LegAdj Γ w₂ (.antiquark f) p)
    (A4 : LegAdj Γ p (.antiquark f) q)
    (A5 : LegAdj Γ q (.antiquark f) u)
    (A6 : LegAdj Γ w₁ .gluon w₂)
    (ku : Γ.g.kind u = .target) (kp : Γ.g.kind p = .current f) (kq : Γ.g.kind q = .current f)
    (k₁ : Γ.g.kind w₁ = .qqg f) (k₂ : Γ.g.kind w₂ = .qqg f)
    (su : Γ.side u = true) (sp : Γ.side p = true) (sq : Γ.side q = false)
    (s₁ : Γ.side w₁ = true) (s₂ : Γ.side w₂ = true) :
    Γ ∈ labellings (antiSelfEnergyLeft f) := by
  generalize hG : antiSelfEnergyLeft f = Γ₀
  have h5 : Γ₀.g.nV = 5 := by subst hG; rfl
  have h12 : Γ.g.nH = Γ₀.g.nH := by subst hG; exact hnH
  refine mem_labellings_of_legAdj (fun i => ![u, p, q, w₁, w₂] (i.cast h5))
    (hV.comp ⟨Fin.cast_injective h5, fun j => ⟨j.cast h5.symm, by simp⟩⟩) h12 huniq ?_ hdual
    ?_ ?_ ?_ ?_ <;> subst hG
  · intro x y hv hf
    fin_cases x <;> fin_cases y <;> first | rfl | simp [FieldKind.dual] at hv hf
  · intro h; fin_cases h <;> simp [FieldKind.dual]
  · intro h
    fin_cases h <;> simp [FieldKind.dual] <;>
      first
      | exact A1 | exact A2 | exact A3 | exact A4 | exact A5 | exact A6
      | exact A1.symm hdual | exact A2.symm hdual | exact A3.symm hdual | exact A4.symm hdual
      | exact A5.symm hdual | exact A6.symm hdual
  · intro v; fin_cases v <;> simp [ku, kp, kq, k₁, k₂]
  · intro v; fin_cases v <;> simp [su, sp, sq, s₁, s₂]

/-- **[R.15a.3.p3.h7g9] `antiSelfEnergyRight` from its antiquark chain** (as [R.15a.3.p3.h7f]):
`u → p → q → w₂ → w₁ → u` (antiquark field) with the gluon `w₁`–`w₂`, kinds and sides as in
[R.15a.3.p3.h4z4]. -/
theorem mem_antiSelfEnergyRight_of_adj {Γ : CutGraph nf} (f : Fin nf) {u p q w₁ w₂ : Fin Γ.g.nV}
    (hV : Function.Bijective (![u, p, q, w₁, w₂] : Fin 5 → Fin Γ.g.nV)) (hnH : Γ.g.nH = 12)
    (huniq : ∀ x y, Γ.g.vtx x = Γ.g.vtx y → Γ.g.field x = Γ.g.field y → x = y)
    (hdual : ∀ h, Γ.g.field (Γ.g.pair h) = (Γ.g.field h).dual)
    (A1 : LegAdj Γ u (.antiquark f) p)
    (A2 : LegAdj Γ p (.antiquark f) q)
    (A3 : LegAdj Γ q (.antiquark f) w₂)
    (A4 : LegAdj Γ w₂ (.antiquark f) w₁)
    (A5 : LegAdj Γ w₁ (.antiquark f) u)
    (A6 : LegAdj Γ w₁ .gluon w₂)
    (ku : Γ.g.kind u = .target) (kp : Γ.g.kind p = .current f) (kq : Γ.g.kind q = .current f)
    (k₁ : Γ.g.kind w₁ = .qqg f) (k₂ : Γ.g.kind w₂ = .qqg f)
    (su : Γ.side u = true) (sp : Γ.side p = true) (sq : Γ.side q = false)
    (s₁ : Γ.side w₁ = false) (s₂ : Γ.side w₂ = false) :
    Γ ∈ labellings (antiSelfEnergyRight f) := by
  generalize hG : antiSelfEnergyRight f = Γ₀
  have h5 : Γ₀.g.nV = 5 := by subst hG; rfl
  have h12 : Γ.g.nH = Γ₀.g.nH := by subst hG; exact hnH
  refine mem_labellings_of_legAdj (fun i => ![u, p, q, w₁, w₂] (i.cast h5))
    (hV.comp ⟨Fin.cast_injective h5, fun j => ⟨j.cast h5.symm, by simp⟩⟩) h12 huniq ?_ hdual
    ?_ ?_ ?_ ?_ <;> subst hG
  · intro x y hv hf
    fin_cases x <;> fin_cases y <;> first | rfl | simp [FieldKind.dual] at hv hf
  · intro h; fin_cases h <;> simp [FieldKind.dual]
  · intro h
    fin_cases h <;> simp [FieldKind.dual] <;>
      first
      | exact A1 | exact A2 | exact A3 | exact A4 | exact A5 | exact A6
      | exact A1.symm hdual | exact A2.symm hdual | exact A3.symm hdual | exact A4.symm hdual
      | exact A5.symm hdual | exact A6.symm hdual
  · intro v; fin_cases v <;> simp [ku, kp, kq, k₁, k₂]
  · intro v; fin_cases v <;> simp [su, sp, sq, s₁, s₂]

/-- **[R.15a.3.p3.h7g10] `antiSelfEnergyCutLeft` from its antiquark chain** (as [R.15a.3.p3.h7f]):
`u → p → w₁ → w₂ → q → u` (antiquark field) with the gluon `w₁`–`w₂`, kinds and sides as in
[R.15a.3.p3.h6m]. -/
theorem mem_antiSelfEnergyCutLeft_of_adj {Γ : CutGraph nf} (f : Fin nf) {u p q w₁ w₂ : Fin Γ.g.nV}
    (hV : Function.Bijective (![u, p, q, w₁, w₂] : Fin 5 → Fin Γ.g.nV)) (hnH : Γ.g.nH = 12)
    (huniq : ∀ x y, Γ.g.vtx x = Γ.g.vtx y → Γ.g.field x = Γ.g.field y → x = y)
    (hdual : ∀ h, Γ.g.field (Γ.g.pair h) = (Γ.g.field h).dual)
    (A1 : LegAdj Γ u (.antiquark f) p)
    (A2 : LegAdj Γ p (.antiquark f) w₁)
    (A3 : LegAdj Γ w₁ (.antiquark f) w₂)
    (A4 : LegAdj Γ w₂ (.antiquark f) q)
    (A5 : LegAdj Γ q (.antiquark f) u)
    (A6 : LegAdj Γ w₁ .gluon w₂)
    (ku : Γ.g.kind u = .target) (kp : Γ.g.kind p = .current f) (kq : Γ.g.kind q = .current f)
    (k₁ : Γ.g.kind w₁ = .qqg f) (k₂ : Γ.g.kind w₂ = .qqg f)
    (su : Γ.side u = true) (sp : Γ.side p = true) (sq : Γ.side q = false)
    (s₁ : Γ.side w₁ = true) (s₂ : Γ.side w₂ = true) :
    Γ ∈ labellings (antiSelfEnergyCutLeft f) := by
  generalize hG : antiSelfEnergyCutLeft f = Γ₀
  have h5 : Γ₀.g.nV = 5 := by subst hG; rfl
  have h12 : Γ.g.nH = Γ₀.g.nH := by subst hG; exact hnH
  refine mem_labellings_of_legAdj (fun i => ![u, p, q, w₁, w₂] (i.cast h5))
    (hV.comp ⟨Fin.cast_injective h5, fun j => ⟨j.cast h5.symm, by simp⟩⟩) h12 huniq ?_ hdual
    ?_ ?_ ?_ ?_ <;> subst hG
  · intro x y hv hf
    fin_cases x <;> fin_cases y <;> first | rfl | simp [FieldKind.dual] at hv hf
  · intro h; fin_cases h <;> simp [FieldKind.dual]
  · intro h
    fin_cases h <;> simp [FieldKind.dual] <;>
      first
      | exact A1 | exact A2 | exact A3 | exact A4 | exact A5 | exact A6
      | exact A1.symm hdual | exact A2.symm hdual | exact A3.symm hdual | exact A4.symm hdual
      | exact A5.symm hdual | exact A6.symm hdual
  · intro v; fin_cases v <;> simp [ku, kp, kq, k₁, k₂]
  · intro v; fin_cases v <;> simp [su, sp, sq, s₁, s₂]

/-- **[R.15a.3.p3.h7g11] `antiSelfEnergyCutRight` from its antiquark chain** (as [R.15a.3.p3.h7f]):
`u → p → w₁ → w₂ → q → u` (antiquark field) with the gluon `w₁`–`w₂`, kinds and sides as in
[R.15a.3.p3.h6n]. -/
theorem mem_antiSelfEnergyCutRight_of_adj {Γ : CutGraph nf} (f : Fin nf) {u p q w₁ w₂ : Fin Γ.g.nV}
    (hV : Function.Bijective (![u, p, q, w₁, w₂] : Fin 5 → Fin Γ.g.nV)) (hnH : Γ.g.nH = 12)
    (huniq : ∀ x y, Γ.g.vtx x = Γ.g.vtx y → Γ.g.field x = Γ.g.field y → x = y)
    (hdual : ∀ h, Γ.g.field (Γ.g.pair h) = (Γ.g.field h).dual)
    (A1 : LegAdj Γ u (.antiquark f) p)
    (A2 : LegAdj Γ p (.antiquark f) w₁)
    (A3 : LegAdj Γ w₁ (.antiquark f) w₂)
    (A4 : LegAdj Γ w₂ (.antiquark f) q)
    (A5 : LegAdj Γ q (.antiquark f) u)
    (A6 : LegAdj Γ w₁ .gluon w₂)
    (ku : Γ.g.kind u = .target) (kp : Γ.g.kind p = .current f) (kq : Γ.g.kind q = .current f)
    (k₁ : Γ.g.kind w₁ = .qqg f) (k₂ : Γ.g.kind w₂ = .qqg f)
    (su : Γ.side u = true) (sp : Γ.side p = true) (sq : Γ.side q = false)
    (s₁ : Γ.side w₁ = false) (s₂ : Γ.side w₂ = false) :
    Γ ∈ labellings (antiSelfEnergyCutRight f) := by
  generalize hG : antiSelfEnergyCutRight f = Γ₀
  have h5 : Γ₀.g.nV = 5 := by subst hG; rfl
  have h12 : Γ.g.nH = Γ₀.g.nH := by subst hG; exact hnH
  refine mem_labellings_of_legAdj (fun i => ![u, p, q, w₁, w₂] (i.cast h5))
    (hV.comp ⟨Fin.cast_injective h5, fun j => ⟨j.cast h5.symm, by simp⟩⟩) h12 huniq ?_ hdual
    ?_ ?_ ?_ ?_ <;> subst hG
  · intro x y hv hf
    fin_cases x <;> fin_cases y <;> first | rfl | simp [FieldKind.dual] at hv hf
  · intro h; fin_cases h <;> simp [FieldKind.dual]
  · intro h
    fin_cases h <;> simp [FieldKind.dual] <;>
      first
      | exact A1 | exact A2 | exact A3 | exact A4 | exact A5 | exact A6
      | exact A1.symm hdual | exact A2.symm hdual | exact A3.symm hdual | exact A4.symm hdual
      | exact A5.symm hdual | exact A6.symm hdual
  · intro v; fin_cases v <;> simp [ku, kp, kq, k₁, k₂]
  · intro v; fin_cases v <;> simp [su, sp, sq, s₁, s₂]

/-- **[R.15a.3.p3.h7r0]** [R.15a.3.p3.h7f] with the skeleton generalized to `Γ₀`,
`hG : vertexLeft f = Γ₀`. Use this form: elaborating an application whose type is
`Γ ∈ labellings (vertexLeft f)` runs `whnf` through the abbrev and the permutation image
(maximum recursion, B62 progress 7). -/
theorem mem_vertexLeft_of_adj' {Γ Γ₀ : CutGraph nf} (f : Fin nf) (hG : vertexLeft f = Γ₀)
    {u p q w₁ w₂ : Fin Γ.g.nV}
    (hV : Function.Bijective (![u, p, q, w₁, w₂] : Fin 5 → Fin Γ.g.nV)) (hnH : Γ.g.nH = 12)
    (huniq : ∀ x y, Γ.g.vtx x = Γ.g.vtx y → Γ.g.field x = Γ.g.field y → x = y)
    (hdual : ∀ h, Γ.g.field (Γ.g.pair h) = (Γ.g.field h).dual)
    (A1 : LegAdj Γ u (.quark f) w₁) (A2 : LegAdj Γ w₁ (.quark f) p)
    (A3 : LegAdj Γ p (.quark f) w₂) (A4 : LegAdj Γ w₂ (.quark f) q)
    (A5 : LegAdj Γ q (.quark f) u) (A6 : LegAdj Γ w₁ .gluon w₂)
    (ku : Γ.g.kind u = .target) (kp : Γ.g.kind p = .current f) (kq : Γ.g.kind q = .current f)
    (k₁ : Γ.g.kind w₁ = .qqg f) (k₂ : Γ.g.kind w₂ = .qqg f)
    (su : Γ.side u = true) (sp : Γ.side p = true) (sq : Γ.side q = false)
    (s₁ : Γ.side w₁ = true) (s₂ : Γ.side w₂ = true) :
    Γ ∈ labellings Γ₀ := by
  have h5 : Γ₀.g.nV = 5 := by subst hG; rfl
  have h12 : Γ.g.nH = Γ₀.g.nH := by subst hG; exact hnH
  refine mem_labellings_of_legAdj (fun i => ![u, p, q, w₁, w₂] (i.cast h5))
    (hV.comp ⟨Fin.cast_injective h5, fun j => ⟨j.cast h5.symm, by simp⟩⟩) h12 huniq ?_ hdual
    ?_ ?_ ?_ ?_ <;> subst hG
  · intro x y hv hf
    fin_cases x <;> fin_cases y <;> first | rfl | simp at hv hf
  · intro h; fin_cases h <;> simp [FieldKind.dual]
  · intro h
    fin_cases h <;> simp <;>
      first
      | exact A1 | exact A2 | exact A3 | exact A4 | exact A5 | exact A6
      | exact A1.symm hdual | exact A2.symm hdual | exact A3.symm hdual | exact A4.symm hdual
      | exact A5.symm hdual | exact A6.symm hdual
  · intro v; fin_cases v <;> simp [ku, kp, kq, k₁, k₂]
  · intro v; fin_cases v <;> simp [su, sp, sq, s₁, s₂]

/-- **[R.15a.3.p3.h7r1]** [R.15a.3.p3.h7g1] with the skeleton generalized to `Γ₀`,
`hG : vertexRight f = Γ₀`. Use this form: elaborating an application whose type is
`Γ ∈ labellings (vertexRight f)` runs `whnf` through the abbrev and the permutation image
(maximum recursion, B62 progress 7). -/
theorem mem_vertexRight_of_adj' {Γ Γ₀ : CutGraph nf} (f : Fin nf) (hG : vertexRight f = Γ₀)
    {u p q w₁ w₂ : Fin Γ.g.nV}
    (hV : Function.Bijective (![u, p, q, w₁, w₂] : Fin 5 → Fin Γ.g.nV)) (hnH : Γ.g.nH = 12)
    (huniq : ∀ x y, Γ.g.vtx x = Γ.g.vtx y → Γ.g.field x = Γ.g.field y → x = y)
    (hdual : ∀ h, Γ.g.field (Γ.g.pair h) = (Γ.g.field h).dual)
    (A1 : LegAdj Γ u (.quark f) p)
    (A2 : LegAdj Γ p (.quark f) w₂)
    (A3 : LegAdj Γ w₂ (.quark f) q)
    (A4 : LegAdj Γ q (.quark f) w₁)
    (A5 : LegAdj Γ w₁ (.quark f) u)
    (A6 : LegAdj Γ w₁ .gluon w₂)
    (ku : Γ.g.kind u = .target) (kp : Γ.g.kind p = .current f) (kq : Γ.g.kind q = .current f)
    (k₁ : Γ.g.kind w₁ = .qqg f) (k₂ : Γ.g.kind w₂ = .qqg f)
    (su : Γ.side u = true) (sp : Γ.side p = true) (sq : Γ.side q = false)
    (s₁ : Γ.side w₁ = false) (s₂ : Γ.side w₂ = false) :
    Γ ∈ labellings Γ₀ := by
  have h5 : Γ₀.g.nV = 5 := by subst hG; rfl
  have h12 : Γ.g.nH = Γ₀.g.nH := by subst hG; exact hnH
  refine mem_labellings_of_legAdj (fun i => ![u, p, q, w₁, w₂] (i.cast h5))
    (hV.comp ⟨Fin.cast_injective h5, fun j => ⟨j.cast h5.symm, by simp⟩⟩) h12 huniq ?_ hdual
    ?_ ?_ ?_ ?_ <;> subst hG
  · intro x y hv hf
    fin_cases x <;> fin_cases y <;> first | rfl | simp [FieldKind.dual] at hv hf
  · intro h; fin_cases h <;> simp [FieldKind.dual]
  · intro h
    fin_cases h <;> simp [FieldKind.dual] <;>
      first
      | exact A1 | exact A2 | exact A3 | exact A4 | exact A5 | exact A6
      | exact A1.symm hdual | exact A2.symm hdual | exact A3.symm hdual | exact A4.symm hdual
      | exact A5.symm hdual | exact A6.symm hdual
  · intro v; fin_cases v <;> simp [ku, kp, kq, k₁, k₂]
  · intro v; fin_cases v <;> simp [su, sp, sq, s₁, s₂]

/-- **[R.15a.3.p3.h7r2]** [R.15a.3.p3.h7g2] with the skeleton generalized to `Γ₀`,
`hG : selfEnergyLeft f = Γ₀`. Use this form: elaborating an application whose type is
`Γ ∈ labellings (selfEnergyLeft f)` runs `whnf` through the abbrev and the permutation image
(maximum recursion, B62 progress 7). -/
theorem mem_selfEnergyLeft_of_adj' {Γ Γ₀ : CutGraph nf} (f : Fin nf) (hG : selfEnergyLeft f = Γ₀)
    {u p q w₁ w₂ : Fin Γ.g.nV}
    (hV : Function.Bijective (![u, p, q, w₁, w₂] : Fin 5 → Fin Γ.g.nV)) (hnH : Γ.g.nH = 12)
    (huniq : ∀ x y, Γ.g.vtx x = Γ.g.vtx y → Γ.g.field x = Γ.g.field y → x = y)
    (hdual : ∀ h, Γ.g.field (Γ.g.pair h) = (Γ.g.field h).dual)
    (A1 : LegAdj Γ u (.quark f) w₁)
    (A2 : LegAdj Γ w₁ (.quark f) w₂)
    (A3 : LegAdj Γ w₂ (.quark f) p)
    (A4 : LegAdj Γ p (.quark f) q)
    (A5 : LegAdj Γ q (.quark f) u)
    (A6 : LegAdj Γ w₁ .gluon w₂)
    (ku : Γ.g.kind u = .target) (kp : Γ.g.kind p = .current f) (kq : Γ.g.kind q = .current f)
    (k₁ : Γ.g.kind w₁ = .qqg f) (k₂ : Γ.g.kind w₂ = .qqg f)
    (su : Γ.side u = true) (sp : Γ.side p = true) (sq : Γ.side q = false)
    (s₁ : Γ.side w₁ = true) (s₂ : Γ.side w₂ = true) :
    Γ ∈ labellings Γ₀ := by
  have h5 : Γ₀.g.nV = 5 := by subst hG; rfl
  have h12 : Γ.g.nH = Γ₀.g.nH := by subst hG; exact hnH
  refine mem_labellings_of_legAdj (fun i => ![u, p, q, w₁, w₂] (i.cast h5))
    (hV.comp ⟨Fin.cast_injective h5, fun j => ⟨j.cast h5.symm, by simp⟩⟩) h12 huniq ?_ hdual
    ?_ ?_ ?_ ?_ <;> subst hG
  · intro x y hv hf
    fin_cases x <;> fin_cases y <;> first | rfl | simp [FieldKind.dual] at hv hf
  · intro h; fin_cases h <;> simp [FieldKind.dual]
  · intro h
    fin_cases h <;> simp [FieldKind.dual] <;>
      first
      | exact A1 | exact A2 | exact A3 | exact A4 | exact A5 | exact A6
      | exact A1.symm hdual | exact A2.symm hdual | exact A3.symm hdual | exact A4.symm hdual
      | exact A5.symm hdual | exact A6.symm hdual
  · intro v; fin_cases v <;> simp [ku, kp, kq, k₁, k₂]
  · intro v; fin_cases v <;> simp [su, sp, sq, s₁, s₂]

/-- **[R.15a.3.p3.h7r3]** [R.15a.3.p3.h7g3] with the skeleton generalized to `Γ₀`,
`hG : selfEnergyRight f = Γ₀`. Use this form: elaborating an application whose type is
`Γ ∈ labellings (selfEnergyRight f)` runs `whnf` through the abbrev and the permutation image
(maximum recursion, B62 progress 7). -/
theorem mem_selfEnergyRight_of_adj' {Γ Γ₀ : CutGraph nf} (f : Fin nf) (hG : selfEnergyRight f = Γ₀)
    {u p q w₁ w₂ : Fin Γ.g.nV}
    (hV : Function.Bijective (![u, p, q, w₁, w₂] : Fin 5 → Fin Γ.g.nV)) (hnH : Γ.g.nH = 12)
    (huniq : ∀ x y, Γ.g.vtx x = Γ.g.vtx y → Γ.g.field x = Γ.g.field y → x = y)
    (hdual : ∀ h, Γ.g.field (Γ.g.pair h) = (Γ.g.field h).dual)
    (A1 : LegAdj Γ u (.quark f) p)
    (A2 : LegAdj Γ p (.quark f) q)
    (A3 : LegAdj Γ q (.quark f) w₂)
    (A4 : LegAdj Γ w₂ (.quark f) w₁)
    (A5 : LegAdj Γ w₁ (.quark f) u)
    (A6 : LegAdj Γ w₁ .gluon w₂)
    (ku : Γ.g.kind u = .target) (kp : Γ.g.kind p = .current f) (kq : Γ.g.kind q = .current f)
    (k₁ : Γ.g.kind w₁ = .qqg f) (k₂ : Γ.g.kind w₂ = .qqg f)
    (su : Γ.side u = true) (sp : Γ.side p = true) (sq : Γ.side q = false)
    (s₁ : Γ.side w₁ = false) (s₂ : Γ.side w₂ = false) :
    Γ ∈ labellings Γ₀ := by
  have h5 : Γ₀.g.nV = 5 := by subst hG; rfl
  have h12 : Γ.g.nH = Γ₀.g.nH := by subst hG; exact hnH
  refine mem_labellings_of_legAdj (fun i => ![u, p, q, w₁, w₂] (i.cast h5))
    (hV.comp ⟨Fin.cast_injective h5, fun j => ⟨j.cast h5.symm, by simp⟩⟩) h12 huniq ?_ hdual
    ?_ ?_ ?_ ?_ <;> subst hG
  · intro x y hv hf
    fin_cases x <;> fin_cases y <;> first | rfl | simp [FieldKind.dual] at hv hf
  · intro h; fin_cases h <;> simp [FieldKind.dual]
  · intro h
    fin_cases h <;> simp [FieldKind.dual] <;>
      first
      | exact A1 | exact A2 | exact A3 | exact A4 | exact A5 | exact A6
      | exact A1.symm hdual | exact A2.symm hdual | exact A3.symm hdual | exact A4.symm hdual
      | exact A5.symm hdual | exact A6.symm hdual
  · intro v; fin_cases v <;> simp [ku, kp, kq, k₁, k₂]
  · intro v; fin_cases v <;> simp [su, sp, sq, s₁, s₂]

/-- **[R.15a.3.p3.h7r4]** [R.15a.3.p3.h7g4] with the skeleton generalized to `Γ₀`,
`hG : selfEnergyCutLeft f = Γ₀`. Use this form: elaborating an application whose type is
`Γ ∈ labellings (selfEnergyCutLeft f)` runs `whnf` through the abbrev and the permutation image
(maximum recursion, B62 progress 7). -/
theorem mem_selfEnergyCutLeft_of_adj' {Γ Γ₀ : CutGraph nf} (f : Fin nf) (hG : selfEnergyCutLeft f = Γ₀)
    {u p q w₁ w₂ : Fin Γ.g.nV}
    (hV : Function.Bijective (![u, p, q, w₁, w₂] : Fin 5 → Fin Γ.g.nV)) (hnH : Γ.g.nH = 12)
    (huniq : ∀ x y, Γ.g.vtx x = Γ.g.vtx y → Γ.g.field x = Γ.g.field y → x = y)
    (hdual : ∀ h, Γ.g.field (Γ.g.pair h) = (Γ.g.field h).dual)
    (A1 : LegAdj Γ u (.quark f) p)
    (A2 : LegAdj Γ p (.quark f) w₁)
    (A3 : LegAdj Γ w₁ (.quark f) w₂)
    (A4 : LegAdj Γ w₂ (.quark f) q)
    (A5 : LegAdj Γ q (.quark f) u)
    (A6 : LegAdj Γ w₁ .gluon w₂)
    (ku : Γ.g.kind u = .target) (kp : Γ.g.kind p = .current f) (kq : Γ.g.kind q = .current f)
    (k₁ : Γ.g.kind w₁ = .qqg f) (k₂ : Γ.g.kind w₂ = .qqg f)
    (su : Γ.side u = true) (sp : Γ.side p = true) (sq : Γ.side q = false)
    (s₁ : Γ.side w₁ = true) (s₂ : Γ.side w₂ = true) :
    Γ ∈ labellings Γ₀ := by
  have h5 : Γ₀.g.nV = 5 := by subst hG; rfl
  have h12 : Γ.g.nH = Γ₀.g.nH := by subst hG; exact hnH
  refine mem_labellings_of_legAdj (fun i => ![u, p, q, w₁, w₂] (i.cast h5))
    (hV.comp ⟨Fin.cast_injective h5, fun j => ⟨j.cast h5.symm, by simp⟩⟩) h12 huniq ?_ hdual
    ?_ ?_ ?_ ?_ <;> subst hG
  · intro x y hv hf
    fin_cases x <;> fin_cases y <;> first | rfl | simp [FieldKind.dual] at hv hf
  · intro h; fin_cases h <;> simp [FieldKind.dual]
  · intro h
    fin_cases h <;> simp [FieldKind.dual] <;>
      first
      | exact A1 | exact A2 | exact A3 | exact A4 | exact A5 | exact A6
      | exact A1.symm hdual | exact A2.symm hdual | exact A3.symm hdual | exact A4.symm hdual
      | exact A5.symm hdual | exact A6.symm hdual
  · intro v; fin_cases v <;> simp [ku, kp, kq, k₁, k₂]
  · intro v; fin_cases v <;> simp [su, sp, sq, s₁, s₂]

/-- **[R.15a.3.p3.h7r5]** [R.15a.3.p3.h7g5] with the skeleton generalized to `Γ₀`,
`hG : selfEnergyCutRight f = Γ₀`. Use this form: elaborating an application whose type is
`Γ ∈ labellings (selfEnergyCutRight f)` runs `whnf` through the abbrev and the permutation image
(maximum recursion, B62 progress 7). -/
theorem mem_selfEnergyCutRight_of_adj' {Γ Γ₀ : CutGraph nf} (f : Fin nf) (hG : selfEnergyCutRight f = Γ₀)
    {u p q w₁ w₂ : Fin Γ.g.nV}
    (hV : Function.Bijective (![u, p, q, w₁, w₂] : Fin 5 → Fin Γ.g.nV)) (hnH : Γ.g.nH = 12)
    (huniq : ∀ x y, Γ.g.vtx x = Γ.g.vtx y → Γ.g.field x = Γ.g.field y → x = y)
    (hdual : ∀ h, Γ.g.field (Γ.g.pair h) = (Γ.g.field h).dual)
    (A1 : LegAdj Γ u (.quark f) p)
    (A2 : LegAdj Γ p (.quark f) w₁)
    (A3 : LegAdj Γ w₁ (.quark f) w₂)
    (A4 : LegAdj Γ w₂ (.quark f) q)
    (A5 : LegAdj Γ q (.quark f) u)
    (A6 : LegAdj Γ w₁ .gluon w₂)
    (ku : Γ.g.kind u = .target) (kp : Γ.g.kind p = .current f) (kq : Γ.g.kind q = .current f)
    (k₁ : Γ.g.kind w₁ = .qqg f) (k₂ : Γ.g.kind w₂ = .qqg f)
    (su : Γ.side u = true) (sp : Γ.side p = true) (sq : Γ.side q = false)
    (s₁ : Γ.side w₁ = false) (s₂ : Γ.side w₂ = false) :
    Γ ∈ labellings Γ₀ := by
  have h5 : Γ₀.g.nV = 5 := by subst hG; rfl
  have h12 : Γ.g.nH = Γ₀.g.nH := by subst hG; exact hnH
  refine mem_labellings_of_legAdj (fun i => ![u, p, q, w₁, w₂] (i.cast h5))
    (hV.comp ⟨Fin.cast_injective h5, fun j => ⟨j.cast h5.symm, by simp⟩⟩) h12 huniq ?_ hdual
    ?_ ?_ ?_ ?_ <;> subst hG
  · intro x y hv hf
    fin_cases x <;> fin_cases y <;> first | rfl | simp [FieldKind.dual] at hv hf
  · intro h; fin_cases h <;> simp [FieldKind.dual]
  · intro h
    fin_cases h <;> simp [FieldKind.dual] <;>
      first
      | exact A1 | exact A2 | exact A3 | exact A4 | exact A5 | exact A6
      | exact A1.symm hdual | exact A2.symm hdual | exact A3.symm hdual | exact A4.symm hdual
      | exact A5.symm hdual | exact A6.symm hdual
  · intro v; fin_cases v <;> simp [ku, kp, kq, k₁, k₂]
  · intro v; fin_cases v <;> simp [su, sp, sq, s₁, s₂]

/-- **[R.15a.3.p3.h7r6]** [R.15a.3.p3.h7g6] with the skeleton generalized to `Γ₀`,
`hG : antiVertexLeft f = Γ₀`. Use this form: elaborating an application whose type is
`Γ ∈ labellings (antiVertexLeft f)` runs `whnf` through the abbrev and the permutation image
(maximum recursion, B62 progress 7). -/
theorem mem_antiVertexLeft_of_adj' {Γ Γ₀ : CutGraph nf} (f : Fin nf) (hG : antiVertexLeft f = Γ₀)
    {u p q w₁ w₂ : Fin Γ.g.nV}
    (hV : Function.Bijective (![u, p, q, w₁, w₂] : Fin 5 → Fin Γ.g.nV)) (hnH : Γ.g.nH = 12)
    (huniq : ∀ x y, Γ.g.vtx x = Γ.g.vtx y → Γ.g.field x = Γ.g.field y → x = y)
    (hdual : ∀ h, Γ.g.field (Γ.g.pair h) = (Γ.g.field h).dual)
    (A1 : LegAdj Γ u (.antiquark f) w₁)
    (A2 : LegAdj Γ w₁ (.antiquark f) p)
    (A3 : LegAdj Γ p (.antiquark f) w₂)
    (A4 : LegAdj Γ w₂ (.antiquark f) q)
    (A5 : LegAdj Γ q (.antiquark f) u)
    (A6 : LegAdj Γ w₁ .gluon w₂)
    (ku : Γ.g.kind u = .target) (kp : Γ.g.kind p = .current f) (kq : Γ.g.kind q = .current f)
    (k₁ : Γ.g.kind w₁ = .qqg f) (k₂ : Γ.g.kind w₂ = .qqg f)
    (su : Γ.side u = true) (sp : Γ.side p = true) (sq : Γ.side q = false)
    (s₁ : Γ.side w₁ = true) (s₂ : Γ.side w₂ = true) :
    Γ ∈ labellings Γ₀ := by
  have h5 : Γ₀.g.nV = 5 := by subst hG; rfl
  have h12 : Γ.g.nH = Γ₀.g.nH := by subst hG; exact hnH
  refine mem_labellings_of_legAdj (fun i => ![u, p, q, w₁, w₂] (i.cast h5))
    (hV.comp ⟨Fin.cast_injective h5, fun j => ⟨j.cast h5.symm, by simp⟩⟩) h12 huniq ?_ hdual
    ?_ ?_ ?_ ?_ <;> subst hG
  · intro x y hv hf
    fin_cases x <;> fin_cases y <;> first | rfl | simp [FieldKind.dual] at hv hf
  · intro h; fin_cases h <;> simp [FieldKind.dual]
  · intro h
    fin_cases h <;> simp [FieldKind.dual] <;>
      first
      | exact A1 | exact A2 | exact A3 | exact A4 | exact A5 | exact A6
      | exact A1.symm hdual | exact A2.symm hdual | exact A3.symm hdual | exact A4.symm hdual
      | exact A5.symm hdual | exact A6.symm hdual
  · intro v; fin_cases v <;> simp [ku, kp, kq, k₁, k₂]
  · intro v; fin_cases v <;> simp [su, sp, sq, s₁, s₂]

/-- **[R.15a.3.p3.h7r7]** [R.15a.3.p3.h7g7] with the skeleton generalized to `Γ₀`,
`hG : antiVertexRight f = Γ₀`. Use this form: elaborating an application whose type is
`Γ ∈ labellings (antiVertexRight f)` runs `whnf` through the abbrev and the permutation image
(maximum recursion, B62 progress 7). -/
theorem mem_antiVertexRight_of_adj' {Γ Γ₀ : CutGraph nf} (f : Fin nf) (hG : antiVertexRight f = Γ₀)
    {u p q w₁ w₂ : Fin Γ.g.nV}
    (hV : Function.Bijective (![u, p, q, w₁, w₂] : Fin 5 → Fin Γ.g.nV)) (hnH : Γ.g.nH = 12)
    (huniq : ∀ x y, Γ.g.vtx x = Γ.g.vtx y → Γ.g.field x = Γ.g.field y → x = y)
    (hdual : ∀ h, Γ.g.field (Γ.g.pair h) = (Γ.g.field h).dual)
    (A1 : LegAdj Γ u (.antiquark f) p)
    (A2 : LegAdj Γ p (.antiquark f) w₂)
    (A3 : LegAdj Γ w₂ (.antiquark f) q)
    (A4 : LegAdj Γ q (.antiquark f) w₁)
    (A5 : LegAdj Γ w₁ (.antiquark f) u)
    (A6 : LegAdj Γ w₁ .gluon w₂)
    (ku : Γ.g.kind u = .target) (kp : Γ.g.kind p = .current f) (kq : Γ.g.kind q = .current f)
    (k₁ : Γ.g.kind w₁ = .qqg f) (k₂ : Γ.g.kind w₂ = .qqg f)
    (su : Γ.side u = true) (sp : Γ.side p = true) (sq : Γ.side q = false)
    (s₁ : Γ.side w₁ = false) (s₂ : Γ.side w₂ = false) :
    Γ ∈ labellings Γ₀ := by
  have h5 : Γ₀.g.nV = 5 := by subst hG; rfl
  have h12 : Γ.g.nH = Γ₀.g.nH := by subst hG; exact hnH
  refine mem_labellings_of_legAdj (fun i => ![u, p, q, w₁, w₂] (i.cast h5))
    (hV.comp ⟨Fin.cast_injective h5, fun j => ⟨j.cast h5.symm, by simp⟩⟩) h12 huniq ?_ hdual
    ?_ ?_ ?_ ?_ <;> subst hG
  · intro x y hv hf
    fin_cases x <;> fin_cases y <;> first | rfl | simp [FieldKind.dual] at hv hf
  · intro h; fin_cases h <;> simp [FieldKind.dual]
  · intro h
    fin_cases h <;> simp [FieldKind.dual] <;>
      first
      | exact A1 | exact A2 | exact A3 | exact A4 | exact A5 | exact A6
      | exact A1.symm hdual | exact A2.symm hdual | exact A3.symm hdual | exact A4.symm hdual
      | exact A5.symm hdual | exact A6.symm hdual
  · intro v; fin_cases v <;> simp [ku, kp, kq, k₁, k₂]
  · intro v; fin_cases v <;> simp [su, sp, sq, s₁, s₂]

/-- **[R.15a.3.p3.h7r8]** [R.15a.3.p3.h7g8] with the skeleton generalized to `Γ₀`,
`hG : antiSelfEnergyLeft f = Γ₀`. Use this form: elaborating an application whose type is
`Γ ∈ labellings (antiSelfEnergyLeft f)` runs `whnf` through the abbrev and the permutation image
(maximum recursion, B62 progress 7). -/
theorem mem_antiSelfEnergyLeft_of_adj' {Γ Γ₀ : CutGraph nf} (f : Fin nf) (hG : antiSelfEnergyLeft f = Γ₀)
    {u p q w₁ w₂ : Fin Γ.g.nV}
    (hV : Function.Bijective (![u, p, q, w₁, w₂] : Fin 5 → Fin Γ.g.nV)) (hnH : Γ.g.nH = 12)
    (huniq : ∀ x y, Γ.g.vtx x = Γ.g.vtx y → Γ.g.field x = Γ.g.field y → x = y)
    (hdual : ∀ h, Γ.g.field (Γ.g.pair h) = (Γ.g.field h).dual)
    (A1 : LegAdj Γ u (.antiquark f) w₁)
    (A2 : LegAdj Γ w₁ (.antiquark f) w₂)
    (A3 : LegAdj Γ w₂ (.antiquark f) p)
    (A4 : LegAdj Γ p (.antiquark f) q)
    (A5 : LegAdj Γ q (.antiquark f) u)
    (A6 : LegAdj Γ w₁ .gluon w₂)
    (ku : Γ.g.kind u = .target) (kp : Γ.g.kind p = .current f) (kq : Γ.g.kind q = .current f)
    (k₁ : Γ.g.kind w₁ = .qqg f) (k₂ : Γ.g.kind w₂ = .qqg f)
    (su : Γ.side u = true) (sp : Γ.side p = true) (sq : Γ.side q = false)
    (s₁ : Γ.side w₁ = true) (s₂ : Γ.side w₂ = true) :
    Γ ∈ labellings Γ₀ := by
  have h5 : Γ₀.g.nV = 5 := by subst hG; rfl
  have h12 : Γ.g.nH = Γ₀.g.nH := by subst hG; exact hnH
  refine mem_labellings_of_legAdj (fun i => ![u, p, q, w₁, w₂] (i.cast h5))
    (hV.comp ⟨Fin.cast_injective h5, fun j => ⟨j.cast h5.symm, by simp⟩⟩) h12 huniq ?_ hdual
    ?_ ?_ ?_ ?_ <;> subst hG
  · intro x y hv hf
    fin_cases x <;> fin_cases y <;> first | rfl | simp [FieldKind.dual] at hv hf
  · intro h; fin_cases h <;> simp [FieldKind.dual]
  · intro h
    fin_cases h <;> simp [FieldKind.dual] <;>
      first
      | exact A1 | exact A2 | exact A3 | exact A4 | exact A5 | exact A6
      | exact A1.symm hdual | exact A2.symm hdual | exact A3.symm hdual | exact A4.symm hdual
      | exact A5.symm hdual | exact A6.symm hdual
  · intro v; fin_cases v <;> simp [ku, kp, kq, k₁, k₂]
  · intro v; fin_cases v <;> simp [su, sp, sq, s₁, s₂]

/-- **[R.15a.3.p3.h7r9]** [R.15a.3.p3.h7g9] with the skeleton generalized to `Γ₀`,
`hG : antiSelfEnergyRight f = Γ₀`. Use this form: elaborating an application whose type is
`Γ ∈ labellings (antiSelfEnergyRight f)` runs `whnf` through the abbrev and the permutation image
(maximum recursion, B62 progress 7). -/
theorem mem_antiSelfEnergyRight_of_adj' {Γ Γ₀ : CutGraph nf} (f : Fin nf) (hG : antiSelfEnergyRight f = Γ₀)
    {u p q w₁ w₂ : Fin Γ.g.nV}
    (hV : Function.Bijective (![u, p, q, w₁, w₂] : Fin 5 → Fin Γ.g.nV)) (hnH : Γ.g.nH = 12)
    (huniq : ∀ x y, Γ.g.vtx x = Γ.g.vtx y → Γ.g.field x = Γ.g.field y → x = y)
    (hdual : ∀ h, Γ.g.field (Γ.g.pair h) = (Γ.g.field h).dual)
    (A1 : LegAdj Γ u (.antiquark f) p)
    (A2 : LegAdj Γ p (.antiquark f) q)
    (A3 : LegAdj Γ q (.antiquark f) w₂)
    (A4 : LegAdj Γ w₂ (.antiquark f) w₁)
    (A5 : LegAdj Γ w₁ (.antiquark f) u)
    (A6 : LegAdj Γ w₁ .gluon w₂)
    (ku : Γ.g.kind u = .target) (kp : Γ.g.kind p = .current f) (kq : Γ.g.kind q = .current f)
    (k₁ : Γ.g.kind w₁ = .qqg f) (k₂ : Γ.g.kind w₂ = .qqg f)
    (su : Γ.side u = true) (sp : Γ.side p = true) (sq : Γ.side q = false)
    (s₁ : Γ.side w₁ = false) (s₂ : Γ.side w₂ = false) :
    Γ ∈ labellings Γ₀ := by
  have h5 : Γ₀.g.nV = 5 := by subst hG; rfl
  have h12 : Γ.g.nH = Γ₀.g.nH := by subst hG; exact hnH
  refine mem_labellings_of_legAdj (fun i => ![u, p, q, w₁, w₂] (i.cast h5))
    (hV.comp ⟨Fin.cast_injective h5, fun j => ⟨j.cast h5.symm, by simp⟩⟩) h12 huniq ?_ hdual
    ?_ ?_ ?_ ?_ <;> subst hG
  · intro x y hv hf
    fin_cases x <;> fin_cases y <;> first | rfl | simp [FieldKind.dual] at hv hf
  · intro h; fin_cases h <;> simp [FieldKind.dual]
  · intro h
    fin_cases h <;> simp [FieldKind.dual] <;>
      first
      | exact A1 | exact A2 | exact A3 | exact A4 | exact A5 | exact A6
      | exact A1.symm hdual | exact A2.symm hdual | exact A3.symm hdual | exact A4.symm hdual
      | exact A5.symm hdual | exact A6.symm hdual
  · intro v; fin_cases v <;> simp [ku, kp, kq, k₁, k₂]
  · intro v; fin_cases v <;> simp [su, sp, sq, s₁, s₂]

/-- **[R.15a.3.p3.h7r10]** [R.15a.3.p3.h7g10] with the skeleton generalized to `Γ₀`,
`hG : antiSelfEnergyCutLeft f = Γ₀`. Use this form: elaborating an application whose type is
`Γ ∈ labellings (antiSelfEnergyCutLeft f)` runs `whnf` through the abbrev and the permutation image
(maximum recursion, B62 progress 7). -/
theorem mem_antiSelfEnergyCutLeft_of_adj' {Γ Γ₀ : CutGraph nf} (f : Fin nf) (hG : antiSelfEnergyCutLeft f = Γ₀)
    {u p q w₁ w₂ : Fin Γ.g.nV}
    (hV : Function.Bijective (![u, p, q, w₁, w₂] : Fin 5 → Fin Γ.g.nV)) (hnH : Γ.g.nH = 12)
    (huniq : ∀ x y, Γ.g.vtx x = Γ.g.vtx y → Γ.g.field x = Γ.g.field y → x = y)
    (hdual : ∀ h, Γ.g.field (Γ.g.pair h) = (Γ.g.field h).dual)
    (A1 : LegAdj Γ u (.antiquark f) p)
    (A2 : LegAdj Γ p (.antiquark f) w₁)
    (A3 : LegAdj Γ w₁ (.antiquark f) w₂)
    (A4 : LegAdj Γ w₂ (.antiquark f) q)
    (A5 : LegAdj Γ q (.antiquark f) u)
    (A6 : LegAdj Γ w₁ .gluon w₂)
    (ku : Γ.g.kind u = .target) (kp : Γ.g.kind p = .current f) (kq : Γ.g.kind q = .current f)
    (k₁ : Γ.g.kind w₁ = .qqg f) (k₂ : Γ.g.kind w₂ = .qqg f)
    (su : Γ.side u = true) (sp : Γ.side p = true) (sq : Γ.side q = false)
    (s₁ : Γ.side w₁ = true) (s₂ : Γ.side w₂ = true) :
    Γ ∈ labellings Γ₀ := by
  have h5 : Γ₀.g.nV = 5 := by subst hG; rfl
  have h12 : Γ.g.nH = Γ₀.g.nH := by subst hG; exact hnH
  refine mem_labellings_of_legAdj (fun i => ![u, p, q, w₁, w₂] (i.cast h5))
    (hV.comp ⟨Fin.cast_injective h5, fun j => ⟨j.cast h5.symm, by simp⟩⟩) h12 huniq ?_ hdual
    ?_ ?_ ?_ ?_ <;> subst hG
  · intro x y hv hf
    fin_cases x <;> fin_cases y <;> first | rfl | simp [FieldKind.dual] at hv hf
  · intro h; fin_cases h <;> simp [FieldKind.dual]
  · intro h
    fin_cases h <;> simp [FieldKind.dual] <;>
      first
      | exact A1 | exact A2 | exact A3 | exact A4 | exact A5 | exact A6
      | exact A1.symm hdual | exact A2.symm hdual | exact A3.symm hdual | exact A4.symm hdual
      | exact A5.symm hdual | exact A6.symm hdual
  · intro v; fin_cases v <;> simp [ku, kp, kq, k₁, k₂]
  · intro v; fin_cases v <;> simp [su, sp, sq, s₁, s₂]

/-- **[R.15a.3.p3.h7r11]** [R.15a.3.p3.h7g11] with the skeleton generalized to `Γ₀`,
`hG : antiSelfEnergyCutRight f = Γ₀`. Use this form: elaborating an application whose type is
`Γ ∈ labellings (antiSelfEnergyCutRight f)` runs `whnf` through the abbrev and the permutation image
(maximum recursion, B62 progress 7). -/
theorem mem_antiSelfEnergyCutRight_of_adj' {Γ Γ₀ : CutGraph nf} (f : Fin nf) (hG : antiSelfEnergyCutRight f = Γ₀)
    {u p q w₁ w₂ : Fin Γ.g.nV}
    (hV : Function.Bijective (![u, p, q, w₁, w₂] : Fin 5 → Fin Γ.g.nV)) (hnH : Γ.g.nH = 12)
    (huniq : ∀ x y, Γ.g.vtx x = Γ.g.vtx y → Γ.g.field x = Γ.g.field y → x = y)
    (hdual : ∀ h, Γ.g.field (Γ.g.pair h) = (Γ.g.field h).dual)
    (A1 : LegAdj Γ u (.antiquark f) p)
    (A2 : LegAdj Γ p (.antiquark f) w₁)
    (A3 : LegAdj Γ w₁ (.antiquark f) w₂)
    (A4 : LegAdj Γ w₂ (.antiquark f) q)
    (A5 : LegAdj Γ q (.antiquark f) u)
    (A6 : LegAdj Γ w₁ .gluon w₂)
    (ku : Γ.g.kind u = .target) (kp : Γ.g.kind p = .current f) (kq : Γ.g.kind q = .current f)
    (k₁ : Γ.g.kind w₁ = .qqg f) (k₂ : Γ.g.kind w₂ = .qqg f)
    (su : Γ.side u = true) (sp : Γ.side p = true) (sq : Γ.side q = false)
    (s₁ : Γ.side w₁ = false) (s₂ : Γ.side w₂ = false) :
    Γ ∈ labellings Γ₀ := by
  have h5 : Γ₀.g.nV = 5 := by subst hG; rfl
  have h12 : Γ.g.nH = Γ₀.g.nH := by subst hG; exact hnH
  refine mem_labellings_of_legAdj (fun i => ![u, p, q, w₁, w₂] (i.cast h5))
    (hV.comp ⟨Fin.cast_injective h5, fun j => ⟨j.cast h5.symm, by simp⟩⟩) h12 huniq ?_ hdual
    ?_ ?_ ?_ ?_ <;> subst hG
  · intro x y hv hf
    fin_cases x <;> fin_cases y <;> first | rfl | simp [FieldKind.dual] at hv hf
  · intro h; fin_cases h <;> simp [FieldKind.dual]
  · intro h
    fin_cases h <;> simp [FieldKind.dual] <;>
      first
      | exact A1 | exact A2 | exact A3 | exact A4 | exact A5 | exact A6
      | exact A1.symm hdual | exact A2.symm hdual | exact A3.symm hdual | exact A4.symm hdual
      | exact A5.symm hdual | exact A6.symm hdual
  · intro v; fin_cases v <;> simp [ku, kp, kq, k₁, k₂]
  · intro v; fin_cases v <;> simp [su, sp, sq, s₁, s₂]

/-- **[R.15a.3.p3.h7h] The triangle of a vertex entry, with its loop** ([R.15a.3.p3.h6y9] with the
same proof): moreover the current's legs `c₁`, `c₂` carry `e.loop`. -/
theorem GE.vertex_triangle_loop {Γ : CutGraph nf} (hΓ : Γ ∈ disGraphs nf 2)
    (hct : ∀ v, (Γ.g.kind v).ctOrder = none) (hkeep : Keep Γ) (R : GE.MomentumRouting Γ)
    {e : GE.UVSub Γ} (he : e ∈ GE.uvSubsOf R) (hk : e.kind = .vertex) {w₁ w₂ : Fin Γ.g.nV}
    (h12 : w₁ ≠ w₂) (hw₁ : 0 < (Γ.g.kind w₁).gPower) (hw₂ : 0 < (Γ.g.kind w₂).gPower)
    (hall : ∀ w, (Γ.g.kind w).gPower ≠ 0 → w = w₁ ∨ w = w₂) {γ₁ γ₂ : Fin Γ.g.nH}
    (hγ₁ : Γ.g.vtx γ₁ = w₁) (hγ₁f : Γ.g.field γ₁ = .gluon)
    (hγ₂ : Γ.g.vtx γ₂ = w₂) (hγ₂f : Γ.g.field γ₂ = .gluon) :
    ∃ c gc c₁ c₂ x₁ x₂, Γ.g.kind c = .current gc ∧ Γ.g.vtx c₁ = c ∧ Γ.g.vtx c₂ = c ∧
      c₁ ≠ c₂ ∧ Γ.g.vtx x₁ = w₁ ∧ Γ.g.vtx x₂ = w₂ ∧ Γ.g.pair c₁ = x₁ ∧ Γ.g.pair c₂ = x₂ ∧
      x₁ ≠ γ₁ ∧ x₂ ≠ γ₂ ∧ R.loopCoeff c₁ e.loop ≠ 0 ∧ R.loopCoeff c₂ e.loop ≠ 0 := by
  classical
  have hD : Γ.IsDIS := by
    simp only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hΓ; exact hΓ.1
  have hwf := hD.wf
  have hγ := GE.gluon_pair_of_entry hΓ hct hkeep R he h12 hw₁ hw₂ hall hγ₁ hγ₁f hγ₂ hγ₂f
  have hpγ : Γ.g.pair γ₂ = γ₁ := by rw [← hγ, Γ.g.pair_invol]
  obtain ⟨hγ₁e, hγ₂e⟩ :=
    GE.gluon_loop_of_entry hΓ hct hkeep R he h12 hw₁ hw₂ hall hγ₁ hγ₁f hγ₂ hγ₂f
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
  · exact ⟨c, gc, x, x', x₁, x₂, hc, hxc, hx'c, hx'x.symm, hx₁w, hx₂w, h1, h2, hx₁γ, hx₂γ, hx, hx'e⟩
  · exact ⟨c, gc, x', x, x₁, x₂, hc, hx'c, hxc, hx'x, hx₁w, hx₂w, h2, h1, hx₁γ, hx₂γ, hx'e, hx⟩
  · exact absurd (h1.trans h2.symm) hne

/-- **[R.15a.3.p3.h7i] Sides of a vertex entry's triangle** (B62 (b) step 3b): the loop lines
`c₁x₁`, `c₂x₂` are uncut ([R.15a.3.p3.h6f]), so `w₁`, `w₂` lie on the side of the current `c`. -/
theorem GE.vertex_triangle_sides {Γ : CutGraph nf} (hΓ : Γ ∈ disGraphs nf 2)
    (hct : ∀ v, (Γ.g.kind v).ctOrder = none) (hkeep : Keep Γ) (R : GE.MomentumRouting Γ)
    {e : GE.UVSub Γ} (he : e ∈ GE.uvSubsOf R) (hk : e.kind = .vertex) {w₁ w₂ : Fin Γ.g.nV}
    (h12 : w₁ ≠ w₂) (hw₁ : 0 < (Γ.g.kind w₁).gPower) (hw₂ : 0 < (Γ.g.kind w₂).gPower)
    (hall : ∀ w, (Γ.g.kind w).gPower ≠ 0 → w = w₁ ∨ w = w₂) {γ₁ γ₂ : Fin Γ.g.nH}
    (hγ₁ : Γ.g.vtx γ₁ = w₁) (hγ₁f : Γ.g.field γ₁ = .gluon)
    (hγ₂ : Γ.g.vtx γ₂ = w₂) (hγ₂f : Γ.g.field γ₂ = .gluon) :
    ∃ c gc c₁ c₂ x₁ x₂, Γ.g.kind c = .current gc ∧ Γ.g.vtx c₁ = c ∧ Γ.g.vtx c₂ = c ∧
      c₁ ≠ c₂ ∧ Γ.g.vtx x₁ = w₁ ∧ Γ.g.vtx x₂ = w₂ ∧ Γ.g.pair c₁ = x₁ ∧ Γ.g.pair c₂ = x₂ ∧
      x₁ ≠ γ₁ ∧ x₂ ≠ γ₂ ∧ Γ.side w₁ = Γ.side c ∧ Γ.side w₂ = Γ.side c := by
  have hD : Γ.IsDIS := by
    simp only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hΓ; exact hΓ.1
  obtain ⟨c, gc, c₁, c₂, x₁, x₂, hc, hc₁, hc₂, h12', hx₁, hx₂, hp₁, hp₂, hxγ₁, hxγ₂, hl₁, hl₂⟩ :=
    GE.vertex_triangle_loop hΓ hct hkeep R he hk h12 hw₁ hw₂ hall hγ₁ hγ₁f hγ₂ hγ₂f
  have s₁ := GE.uvSubsOf_loop_side_eq hD.wf R he hl₁
  have s₂ := GE.uvSubsOf_loop_side_eq hD.wf R he hl₂
  rw [hc₁, hp₁, hx₁] at s₁
  rw [hc₂, hp₂, hx₂] at s₂
  exact ⟨c, gc, c₁, c₂, x₁, x₂, hc, hc₁, hc₂, h12', hx₁, hx₂, hp₁, hp₂, hxγ₁, hxγ₂, s₁.symm, s₂.symm⟩

/-- **[R.15a.3.p3.h7j] The two legs of a current** (B62 (b) step 3b): two distinct legs `c₁`,
`c₂` at a current of flavor `g` are all its legs, and carry the quark and the antiquark of `g`. -/
theorem GE.current_pair_fields {Γ : CutGraph nf} (hD : Γ.IsDIS) {c : Fin Γ.g.nV} {g : Fin nf}
    (hc : Γ.g.kind c = .current g) {c₁ c₂ : Fin Γ.g.nH} (hc₁ : Γ.g.vtx c₁ = c)
    (hc₂ : Γ.g.vtx c₂ = c) (hne : c₁ ≠ c₂) :
    (∀ h, Γ.g.vtx h = c → h = c₁ ∨ h = c₂) ∧
      ((Γ.g.field c₁ = .quark g ∧ Γ.g.field c₂ = .antiquark g) ∨
        (Γ.g.field c₁ = .antiquark g ∧ Γ.g.field c₂ = .quark g)) := by
  classical
  have hmap : (Γ.g.halfEdgesAt c).val.map Γ.g.field = {.quark g, .antiquark g} := by
    rcases hD.wf.signature c ({.quark g, .antiquark g} : Multiset (FieldKind nf))
        (by rw [hc]; rfl) with hm | ⟨a, ha, -⟩
    · exact hm
    · exact absurd ha (hD.no_pdfOp c a)
  have hmem : ∀ h, Γ.g.vtx h = c → Γ.g.field h = .quark g ∨ Γ.g.field h = .antiquark g :=
    fun h hh => by
      have hm : Γ.g.field h ∈ (Γ.g.halfEdgesAt c).val.map Γ.g.field :=
        Multiset.mem_map_of_mem _ (by simp [FGraph.halfEdgesAt, hh])
      rw [hmap] at hm; simpa using hm
  have hinj : Γ.g.field c₁ ≠ Γ.g.field c₂ := fun hf =>
    hne (vtxField_inj hD (.inl ⟨g, hc⟩) hc₁ hc₂ hf)
  refine ⟨fun h hh => ?_, ?_⟩
  · by_contra hn
    push_neg at hn
    have hsub : ({h, c₁, c₂} : Finset _) ⊆ Γ.g.halfEdgesAt c := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl <;> simp [FGraph.halfEdgesAt, hh, hc₁, hc₂]
    have := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem (by simp [hn.1, hn.2]), Finset.card_pair hne,
      (GE.current_legs hD hc).1] at this
    omega
  · rcases hmem c₁ hc₁ with h1 | h1 <;> rcases hmem c₂ hc₂ with h2 | h2
    · exact absurd (h1.trans h2.symm) hinj
    · exact .inl ⟨h1, h2⟩
    · exact .inr ⟨h1, h2⟩
    · exact absurd (h1.trans h2.symm) hinj

/-- **[R.15a.3.p3.h7k] The two quark legs of a `qqg` vertex** (B62 (b) step 3b): besides the
gluon `γ`, two distinct legs `x`, `y` carry the quark and the antiquark of the vertex flavor. -/
theorem GE.qqg_pair_fields {Γ : CutGraph nf} (hD : Γ.IsDIS) {w : Fin Γ.g.nV} {g : Fin nf}
    (hw : Γ.g.kind w = .qqg g) {γ x y : Fin Γ.g.nH} (hγ : Γ.g.vtx γ = w)
    (hγf : Γ.g.field γ = .gluon) (hx : Γ.g.vtx x = w) (hy : Γ.g.vtx y = w) (hxγ : x ≠ γ)
    (hyγ : y ≠ γ) (hxy : x ≠ y) :
    (Γ.g.field x = .quark g ∧ Γ.g.field y = .antiquark g) ∨
      (Γ.g.field x = .antiquark g ∧ Γ.g.field y = .quark g) := by
  have hinj : Γ.g.field x ≠ Γ.g.field y := fun hf =>
    hxy (vtxField_inj hD (.inr ⟨g, hw⟩) hx hy hf)
  rcases GE.qqg_leg_cases hD hw hx with h1 | h1 | h1 <;>
    rcases GE.qqg_leg_cases hD hw hy with h2 | h2 | h2
  · exact absurd (h1.trans h2.symm) hinj
  · exact .inl ⟨h1, h2⟩
  · exact absurd (GE.eq_of_gluon_qqg hD hw hy hγ h2 hγf) hyγ
  · exact .inr ⟨h1, h2⟩
  · exact absurd (h1.trans h2.symm) hinj
  · exact absurd (GE.eq_of_gluon_qqg hD hw hy hγ h2 hγf) hyγ
  all_goals exact absurd (GE.eq_of_gluon_qqg hD hw hx hγ h1 hγf) hxγ

/-- **[R.15a.3.p3.h7l] The two target legs** (B62 (b) step 3b): with one target leg on each side
of the cut ([R.15a.3.p3.h6y5]) and a unique target `u`, `u` has exactly two legs, `t₁` ending on
the left and `t₂` on the right. -/
theorem GE.target_two_legs {Γ : CutGraph nf} {u : Fin Γ.g.nV}
    (htgt : ∀ v, Γ.g.kind v = .target → v = u) (hcard : ∀ s, (Γ.targetLegs s).card = 1) :
    ∃ t₁ t₂, Γ.g.vtx t₁ = u ∧ Γ.g.vtx t₂ = u ∧ Γ.side (Γ.g.vtx (Γ.g.pair t₁)) = true ∧
      Γ.side (Γ.g.vtx (Γ.g.pair t₂)) = false ∧ ∀ h, Γ.g.kind (Γ.g.vtx h) = .target →
        h = t₁ ∨ h = t₂ := by
  classical
  obtain ⟨t₁, ht₁⟩ := Finset.card_eq_one.mp (hcard true)
  obtain ⟨t₂, ht₂⟩ := Finset.card_eq_one.mp (hcard false)
  have m₁ : t₁ ∈ Γ.targetLegs true := by rw [ht₁]; simp
  have m₂ : t₂ ∈ Γ.targetLegs false := by rw [ht₂]; simp
  simp only [CutGraph.targetLegs, Finset.mem_filter, Finset.mem_univ, true_and] at m₁ m₂
  refine ⟨t₁, t₂, htgt _ m₁.1, htgt _ m₂.1, m₁.2, m₂.2, fun h hh => ?_⟩
  cases hs : Γ.side (Γ.g.vtx (Γ.g.pair h))
  · have : h ∈ Γ.targetLegs false := by
      simp only [CutGraph.targetLegs, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hh, hs⟩
    rw [ht₂] at this
    exact .inr (Finset.mem_singleton.mp this)
  · have : h ∈ Γ.targetLegs true := by
      simp only [CutGraph.targetLegs, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hh, hs⟩
    rw [ht₁] at this
    exact .inl (Finset.mem_singleton.mp this)

/-- **[R.15a.3.p3.h7m] Twelve half-edges** (B62 (b) step 4): five vertices, bijectively labelled,
with `2, 2, 2, 3, 3` legs. -/
theorem nH_eq_twelve {Γ : CutGraph nf} {u p q w₁ w₂ : Fin Γ.g.nV}
    (hV : Function.Bijective (![u, p, q, w₁, w₂] : Fin 5 → Fin Γ.g.nV))
    (cu : (Γ.g.halfEdgesAt u).card = 2) (cp : (Γ.g.halfEdgesAt p).card = 2)
    (cq : (Γ.g.halfEdgesAt q).card = 2) (c₁ : (Γ.g.halfEdgesAt w₁).card = 3)
    (c₂ : (Γ.g.halfEdgesAt w₂).card = 3) : Γ.g.nH = 12 := by
  classical
  have h := Finset.card_eq_sum_card_fiberwise (f := Γ.g.vtx) (s := Finset.univ)
    (t := Finset.univ) (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _))
  have e : ∀ v, (Finset.univ.filter fun a => Γ.g.vtx a = v).card =
      (Γ.g.halfEdgesAt v).card := fun v => by
    first | rfl | simp [FGraph.halfEdgesAt] | (unfold FGraph.halfEdgesAt; congr)
  simp only [e] at h
  rw [Finset.card_univ, Fintype.card_fin,
    ← (Equiv.ofBijective _ hV).sum_comp (fun b => (Γ.g.halfEdgesAt b).card),
    Fin.sum_univ_five] at h
  simp [cu, cp, cq, c₁, c₂] at h
  omega

/-- **[R.15a.3.p3.h7n] Half-edges determined by vertex and field** (B62 (b) step 4): if every
vertex other than the target `u` is a current or a `qqg` vertex ([R.15a.3.p3.h7c]) and the two
legs `t₁`, `t₂` of `u` carry different fields. -/
theorem huniq_of_target_legs {Γ : CutGraph nf} (hD : Γ.IsDIS) {u : Fin Γ.g.nV}
    (hv : ∀ v, v ≠ u → (∃ g, Γ.g.kind v = .current g) ∨ ∃ g, Γ.g.kind v = .qqg g)
    {t₁ t₂ : Fin Γ.g.nH} (hT : ∀ h, Γ.g.vtx h = u → h = t₁ ∨ h = t₂)
    (hf : Γ.g.field t₁ ≠ Γ.g.field t₂) :
    ∀ x y, Γ.g.vtx x = Γ.g.vtx y → Γ.g.field x = Γ.g.field y → x = y := by
  intro x y hxy hfxy
  by_cases hx : Γ.g.vtx x = u
  · rcases hT x hx with rfl | rfl <;> rcases hT y (hxy ▸ hx) with rfl | rfl
    · rfl
    · exact absurd hfxy hf
    · exact absurd hfxy.symm hf
    · rfl
  · exact vtxField_inj hD (hv _ hx) rfl hxy.symm hfxy

/-- **[R.15a.3.p3.h7o] Fields along the chain of a vertex entry** (B62 (b) step 3b): the quark
line `u – a – C – b – C' – u` (loop current `C` with legs `c₁`, `c₂` to `a`, `b`; `b`'s third leg
`yb` to `C'`; the third leg `ya` of `a` and the other leg `d₂` of `C'` to `u`; gluon `a`–`b`)
carries one field `φ`, the quark or the antiquark of the flavor of `C`, in one direction; all
flavors agree and the two target legs carry different fields. -/
theorem GE.vertex_chain {Γ : CutGraph nf} (hD : Γ.IsDIS) {u C C' a b : Fin Γ.g.nV}
    {g g' ga gb : Fin nf} (kC : Γ.g.kind C = .current g) (kC' : Γ.g.kind C' = .current g')
    (ka : Γ.g.kind a = .qqg ga) (kb : Γ.g.kind b = .qqg gb)
    {c₁ c₂ d₁ d₂ γa xa ya γb xb yb : Fin Γ.g.nH}
    (hc₁ : Γ.g.vtx c₁ = C) (hc₂ : Γ.g.vtx c₂ = C) (hc : c₁ ≠ c₂)
    (hd₁ : Γ.g.vtx d₁ = C') (hd₂ : Γ.g.vtx d₂ = C') (hd : d₁ ≠ d₂)
    (hγa : Γ.g.vtx γa = a) (hxa : Γ.g.vtx xa = a) (hya : Γ.g.vtx ya = a)
    (hγb : Γ.g.vtx γb = b) (hxb : Γ.g.vtx xb = b) (hyb : Γ.g.vtx yb = b)
    (fγa : Γ.g.field γa = .gluon) (fγb : Γ.g.field γb = .gluon)
    (xγa : xa ≠ γa) (yγa : ya ≠ γa) (xya : xa ≠ ya)
    (xγb : xb ≠ γb) (yγb : yb ≠ γb) (xyb : xb ≠ yb)
    (pγ : Γ.g.pair γa = γb) (p₁ : Γ.g.pair c₁ = xa) (p₂ : Γ.g.pair c₂ = xb)
    (pyb : Γ.g.pair yb = d₁) (uya : Γ.g.vtx (Γ.g.pair ya) = u)
    (ud₂ : Γ.g.vtx (Γ.g.pair d₂) = u) :
    ∃ φ : FieldKind nf, (φ = .quark g ∨ φ = .antiquark g) ∧ ga = g ∧ gb = g ∧ g' = g ∧
      LegAdj Γ u φ a ∧ LegAdj Γ a φ C ∧ LegAdj Γ C φ b ∧ LegAdj Γ b φ C' ∧ LegAdj Γ C' φ u ∧
      LegAdj Γ a .gluon b ∧ Γ.g.field (Γ.g.pair ya) ≠ Γ.g.field (Γ.g.pair d₂) := by
  have hdual := hD.wf.dual
  have pinv := Γ.g.pair_invol
  have fxa : Γ.g.field xa = (Γ.g.field c₁).dual := by rw [← p₁, hdual]
  have fxb : Γ.g.field xb = (Γ.g.field c₂).dual := by rw [← p₂, hdual]
  have fd₁ : Γ.g.field d₁ = (Γ.g.field yb).dual := by rw [← pyb, hdual]
  have fpya := hdual ya
  have fpd₂ := hdual d₂
  have Lg : LegAdj Γ a .gluon b := ⟨γa, hγa, fγa, by rw [pγ, hγb]⟩
  have La : LegAdj Γ a (Γ.g.field xa) C := ⟨xa, hxa, rfl, by rw [← p₁, pinv, hc₁]⟩
  have LC : LegAdj Γ C (Γ.g.field c₂) b := ⟨c₂, hc₂, rfl, by rw [p₂, hxb]⟩
  have Lb : LegAdj Γ b (Γ.g.field yb) C' := ⟨yb, hyb, rfl, by rw [pyb, hd₁]⟩
  have LC' : LegAdj Γ C' (Γ.g.field d₂) u := ⟨d₂, hd₂, rfl, ud₂⟩
  have Lu : LegAdj Γ u (Γ.g.field (Γ.g.pair ya)) a := ⟨Γ.g.pair ya, uya, rfl, by rw [pinv, hya]⟩
  rw [fpya] at Lu
  obtain ⟨-, F⟩ := GE.current_pair_fields hD kC hc₁ hc₂ hc
  obtain ⟨-, F'⟩ := GE.current_pair_fields hD kC' hd₁ hd₂ hd
  have Fa := GE.qqg_pair_fields hD ka hγa fγa hxa hya xγa yγa xya
  have Fb := GE.qqg_pair_fields hD kb hγb fγb hxb hyb xγb yγb xyb
  rcases F with ⟨f1, f2⟩ | ⟨f1, f2⟩ <;>
    rcases Fa with ⟨fa1, fa2⟩ | ⟨fa1, fa2⟩ <;> rcases Fb with ⟨fb1, fb2⟩ | ⟨fb1, fb2⟩ <;>
    rcases F' with ⟨fc1, fc2⟩ | ⟨fc1, fc2⟩ <;>
    rw [f1, fa1] at fxa <;> rw [f2] at fxb LC <;> rw [fb1] at fxb <;> rw [fb2, fc1] at fd₁ <;>
    rw [fa2] at Lu <;> rw [fa1] at La <;> rw [fb2] at Lb <;> rw [fc2] at LC' <;>
    simp only [FieldKind.dual, reduceCtorEq, FieldKind.quark.injEq,
      FieldKind.antiquark.injEq] at fxa fxb fd₁ <;>
    subst fxa fxb fd₁
  all_goals first
    | exact ⟨_, .inl rfl, rfl, rfl, rfl, Lu, La, LC, Lb, LC', Lg,
        by rw [fpya, fpd₂, fa2, fc2]; simp [FieldKind.dual]⟩
    | exact ⟨_, .inr rfl, rfl, rfl, rfl, Lu, La, LC, Lb, LC', Lg,
        by rw [fpya, fpd₂, fa2, fc2]; simp [FieldKind.dual]⟩

/-- **[R.15a.3.p3.h7p] The third leg of a `qqg` vertex** (B62 (b) step 3b): besides two distinct
legs `γ`, `x` there is a third `y`, and these are all the legs. -/
theorem GE.qqg_third_leg {Γ : CutGraph nf} (hD : Γ.IsDIS) (R : GE.MomentumRouting Γ)
    {w : Fin Γ.g.nV} {g : Fin nf} (hw : Γ.g.kind w = .qqg g) {γ x : Fin Γ.g.nH}
    (hγ : Γ.g.vtx γ = w) (hx : Γ.g.vtx x = w) (hxγ : x ≠ γ) :
    ∃ y, Γ.g.vtx y = w ∧ y ≠ γ ∧ y ≠ x ∧ ∀ h, Γ.g.vtx h = w → h = γ ∨ h = x ∨ h = y := by
  classical
  have h3 := (GE.qqg_legs hD hw).1
  obtain ⟨y, hy, hyn⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := {γ, x}) (t := Γ.g.halfEdgesAt w)
    (by rw [h3]; exact lt_of_le_of_lt Finset.card_le_two (by norm_num))
  simp only [FGraph.halfEdgesAt, Finset.mem_filter, Finset.mem_univ, true_and] at hy
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hyn
  exact ⟨y, hy, hyn.1, hyn.2, (GE.legs_of_three R h3.le hγ hx hy (Ne.symm hxγ)
    (Ne.symm hyn.1) (Ne.symm hyn.2)).1⟩


/-- **[R.15a.3.p3.h7q] Vertex skeletons from the chain** (B62 (b) step 4): the chain
`u →φ a →φ C →φ b →φ C' →φ u` of [R.15a.3.p3.h7o] with the gluon `a`–`b`, `a`, `b` on the side
of `C`, `C'` on the other side, is a labelling of `vertexLeft` (`C` left, `φ` quark),
`antiVertexLeft` (`C` left, antiquark), `antiVertexRight` (`C` right, quark: the reversed chain)
or `vertexRight` (`C` right, antiquark). -/
theorem GE.vertex_finish {Γ : CutGraph nf} (hD : Γ.IsDIS) {u C C' a b : Fin Γ.g.nV} {g : Fin nf}
    {φ : FieldKind nf} (hφ : φ = .quark g ∨ φ = .antiquark g)
    (huC : u ≠ C) (huC' : u ≠ C') (hCC' : C ≠ C') (hau : a ≠ u) (haC : a ≠ C) (haC' : a ≠ C')
    (hbu : b ≠ u) (hbC : b ≠ C) (hbC' : b ≠ C') (hab : a ≠ b)
    (cover : ∀ v, v = u ∨ v = C ∨ v = C' ∨ v = a ∨ v = b)
    (ku : Γ.g.kind u = .target) (kC : Γ.g.kind C = .current g) (kC' : Γ.g.kind C' = .current g)
    (ka : Γ.g.kind a = .qqg g) (kb : Γ.g.kind b = .qqg g)
    (su : Γ.side u = true) (sa : Γ.side a = Γ.side C) (sb : Γ.side b = Γ.side C)
    (hs : Γ.side C ≠ Γ.side C') {t₁ t₂ : Fin Γ.g.nH} (ht₁ : Γ.g.vtx t₁ = u)
    (ht₂ : Γ.g.vtx t₂ = u) (hT : ∀ h, Γ.g.vtx h = u → h = t₁ ∨ h = t₂)
    (hf : Γ.g.field t₁ ≠ Γ.g.field t₂)
    (Lu : LegAdj Γ u φ a) (La : LegAdj Γ a φ C) (LC : LegAdj Γ C φ b) (Lb : LegAdj Γ b φ C')
    (LC' : LegAdj Γ C' φ u) (Lg : LegAdj Γ a .gluon b) :
    ∃ f, Γ ∈ labellings (vertexLeft f) ∨ Γ ∈ labellings (antiVertexLeft f) ∨
      Γ ∈ labellings (vertexRight f) ∨ Γ ∈ labellings (antiVertexRight f) := by
  classical
  refine ⟨g, ?_⟩
  generalize hG1 : vertexLeft g = G1
  generalize hG2 : antiVertexLeft g = G2
  generalize hG3 : vertexRight g = G3
  generalize hG4 : antiVertexRight g = G4
  have hdual := hD.wf.dual
  have hv : ∀ v, v ≠ u → (∃ g, Γ.g.kind v = .current g) ∨ ∃ g, Γ.g.kind v = .qqg g := by
    intro v hv
    rcases cover v with h | h | h | h | h <;> subst h
    · exact absurd rfl hv
    · exact .inl ⟨g, kC⟩
    · exact .inl ⟨g, kC'⟩
    · exact .inr ⟨g, ka⟩
    · exact .inr ⟨g, kb⟩
  have huniq := huniq_of_target_legs hD hv hT hf
  have ht : t₁ ≠ t₂ := fun h => hf (h ▸ rfl)
  have cu : (Γ.g.halfEdgesAt u).card = 2 := Finset.card_eq_two.mpr ⟨t₁, t₂, ht, by
    ext h
    simp only [FGraph.halfEdgesAt, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton]
    exact ⟨hT h, fun h' => by rcases h' with rfl | rfl <;> assumption⟩⟩
  have cC := (GE.current_legs hD kC).1
  have cC' := (GE.current_legs hD kC').1
  have ca := (GE.qqg_legs hD ka).1
  have cb := (GE.qqg_legs hD kb).1
  cases hsC : Γ.side C
  · have sC' : Γ.side C' = true := by rw [hsC] at hs; simpa using hs.symm
    have cover' : ∀ v, v = u ∨ v = C' ∨ v = C ∨ v = a ∨ v = b := by
      intro v
      rcases cover v with h | h | h | h | h
      · exact .inl h
      · exact .inr (.inr (.inl h))
      · exact .inr (.inl h)
      · exact .inr (.inr (.inr (.inl h)))
      · exact .inr (.inr (.inr (.inr h)))
    have hV : Function.Bijective (![u, C', C, a, b] : Fin 5 → Fin Γ.g.nV) :=
      five_bijective huC' huC hau.symm hbu.symm hCC'.symm haC'.symm hbC'.symm
        haC.symm hbC.symm hab cover'
    have h12 := nH_eq_twelve hV cu cC' cC ca cb
    have s₁ : Γ.side a = false := sa.trans hsC
    have s₂ : Γ.side b = false := sb.trans hsC
    rcases hφ with rfl | rfl
    · have A1 : LegAdj Γ u (.antiquark g) C' := LC'.symm hdual
      have A2 : LegAdj Γ C' (.antiquark g) b := Lb.symm hdual
      have A3 : LegAdj Γ b (.antiquark g) C := LC.symm hdual
      have A4 : LegAdj Γ C (.antiquark g) a := La.symm hdual
      have A5 : LegAdj Γ a (.antiquark g) u := Lu.symm hdual
      exact .inr (.inr (.inr (mem_antiVertexRight_of_adj' g hG4 hV h12 huniq hdual A1 A2 A3 A4 A5
        Lg ku kC' kC ka kb su sC' hsC s₁ s₂)))
    · have A1 : LegAdj Γ u (.quark g) C' := LC'.symm hdual
      have A2 : LegAdj Γ C' (.quark g) b := Lb.symm hdual
      have A3 : LegAdj Γ b (.quark g) C := LC.symm hdual
      have A4 : LegAdj Γ C (.quark g) a := La.symm hdual
      have A5 : LegAdj Γ a (.quark g) u := Lu.symm hdual
      exact .inr (.inr (.inl (mem_vertexRight_of_adj' g hG3 hV h12 huniq hdual A1 A2 A3 A4 A5
        Lg ku kC' kC ka kb su sC' hsC s₁ s₂)))
  · have sC' : Γ.side C' = false := by rw [hsC] at hs; simpa using hs.symm
    have hV := five_bijective huC huC' hau.symm hbu.symm hCC' haC.symm hbC.symm
      haC'.symm hbC'.symm hab cover
    have h12 := nH_eq_twelve hV cu cC cC' ca cb
    have s₁ : Γ.side a = true := sa.trans hsC
    have s₂ : Γ.side b = true := sb.trans hsC
    rcases hφ with rfl | rfl
    · exact .inl (mem_vertexLeft_of_adj' g hG1 hV h12 huniq hdual Lu La LC Lb LC' Lg ku kC kC'
        ka kb su hsC sC' s₁ s₂)
    · exact .inr (.inl (mem_antiVertexLeft_of_adj' g hG2 hV h12 huniq hdual Lu La LC Lb LC' Lg ku
        kC kC' ka kb su hsC sC' s₁ s₂))

/-- **[R.15a.3.p3.h7s] Two legs exhaust a two-legged vertex** (B62 (b) step 3b): if `v` has two
half-edges and `a ≠ b` are at `v`, every half-edge at `v` is `a` or `b`. -/
theorem legs_of_card_two {Γ : CutGraph nf} {v : Fin Γ.g.nV} (h2 : (Γ.g.halfEdgesAt v).card = 2)
    {a b : Fin Γ.g.nH} (ha : Γ.g.vtx a = v) (hb : Γ.g.vtx b = v) (hab : a ≠ b) :
    ∀ h, Γ.g.vtx h = v → h = a ∨ h = b := by
  classical
  intro h hh
  by_contra hne
  push_neg at hne
  have hsub : ({h, a, b} : Finset (Fin Γ.g.nH)) ⊆ Γ.g.halfEdgesAt v := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    simp only [FGraph.halfEdgesAt, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hx with rfl | rfl | rfl <;> assumption
  have hle := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem (by simp [hne.1, hne.2]), Finset.card_pair hab] at hle
  omega

/-- **[R.15a.3.p3.h7t] A vertex entry from its chain data** (B62 (b) step 4): [R.15a.3.p3.h7o]
along `u → a → C → b → C' → u` (the leg `ya` of `a` ends at `u`, `yb` of `b` at `C'`, the other
leg of `C'` at `u`) followed by [R.15a.3.p3.h7q]. -/
theorem GE.vertex_classify_chain {Γ : CutGraph nf} (hD : Γ.IsDIS) (R : GE.MomentumRouting Γ)
    {u C C' a b : Fin Γ.g.nV} {g g' ga gb : Fin nf}
    (huC : u ≠ C) (huC' : u ≠ C') (hCC' : C ≠ C') (hau : a ≠ u) (haC : a ≠ C) (haC' : a ≠ C')
    (hbu : b ≠ u) (hbC : b ≠ C) (hbC' : b ≠ C') (hab : a ≠ b)
    (cover : ∀ v, v = u ∨ v = C ∨ v = C' ∨ v = a ∨ v = b)
    (ku : Γ.g.kind u = .target) (kC : Γ.g.kind C = .current g) (kC' : Γ.g.kind C' = .current g')
    (ka : Γ.g.kind a = .qqg ga) (kb : Γ.g.kind b = .qqg gb)
    (su : Γ.side u = true) (sa : Γ.side a = Γ.side C) (sb : Γ.side b = Γ.side C)
    (hs : Γ.side C ≠ Γ.side C') (cu : (Γ.g.halfEdgesAt u).card = 2)
    {c₁ c₂ γa xa ya γb xb yb : Fin Γ.g.nH}
    (hc₁ : Γ.g.vtx c₁ = C) (hc₂ : Γ.g.vtx c₂ = C) (hc : c₁ ≠ c₂)
    (hγa : Γ.g.vtx γa = a) (hxa : Γ.g.vtx xa = a) (hya : Γ.g.vtx ya = a)
    (hγb : Γ.g.vtx γb = b) (hxb : Γ.g.vtx xb = b) (hyb : Γ.g.vtx yb = b)
    (fγa : Γ.g.field γa = .gluon) (fγb : Γ.g.field γb = .gluon)
    (xγa : xa ≠ γa) (yγa : ya ≠ γa) (xya : xa ≠ ya)
    (xγb : xb ≠ γb) (yγb : yb ≠ γb) (xyb : xb ≠ yb)
    (pγ : Γ.g.pair γa = γb) (p₁ : Γ.g.pair c₁ = xa) (p₂ : Γ.g.pair c₂ = xb)
    (uya : Γ.g.vtx (Γ.g.pair ya) = u) (yC' : Γ.g.vtx (Γ.g.pair yb) = C')
    (hd : ∀ d, Γ.g.vtx d = C' → d ≠ Γ.g.pair yb → Γ.g.vtx (Γ.g.pair d) = u) :
    ∃ f, Γ ∈ labellings (vertexLeft f) ∨ Γ ∈ labellings (antiVertexLeft f) ∨
      Γ ∈ labellings (vertexRight f) ∨ Γ ∈ labellings (antiVertexRight f) := by
  obtain ⟨d₂, hd₂ne, hd₂, -, -⟩ := GE.exists_other_of_card_two R (GE.current_legs hD kC').1 yC'
  have ud₂ := hd d₂ hd₂ hd₂ne
  obtain ⟨φ, hφ, rfl, rfl, rfl, Lu, La, LC, Lb, LC', Lg, hf⟩ :=
    GE.vertex_chain hD kC kC' ka kb hc₁ hc₂ hc yC' hd₂ hd₂ne.symm hγa hxa hya hγb hxb hyb fγa fγb
      xγa yγa xya xγb yγb xyb pγ p₁ p₂ rfl uya ud₂
  have hne : Γ.g.pair ya ≠ Γ.g.pair d₂ := fun h => hf (by rw [h])
  exact GE.vertex_finish hD hφ huC huC' hCC' hau haC haC' hbu hbC hbC' hab cover ku kC kC' ka kb
    su sa sb hs uya ud₂ (legs_of_card_two cu uya ud₂ hne) hf Lu La LC Lb LC' Lg

/-- **[R.15a.3.p3.h7u] A vertex entry from its triangle** (B62 (b) step 4): with the triangle
`c`–`w₁`–`w₂` ([R.15a.3.p3.h7i]), the gluon line `γ₁γ₂` and one target leg per side, the outer lines
([R.15a.3.p3.h7d]) give the chain of [R.15a.3.p3.h7t] in one of the two orders of `w₁`, `w₂`. -/
theorem GE.vertex_classify_core {Γ : CutGraph nf} (hD : Γ.IsDIS) (R : GE.MomentumRouting Γ)
    {u c c' w₁ w₂ : Fin Γ.g.nV} {gc gc' g₁ g₂ : Fin nf}
    (huc : u ≠ c) (huc' : u ≠ c') (hcc' : c ≠ c') (h1u : w₁ ≠ u) (h1c : w₁ ≠ c) (h1c' : w₁ ≠ c')
    (h2u : w₂ ≠ u) (h2c : w₂ ≠ c) (h2c' : w₂ ≠ c') (h12 : w₁ ≠ w₂)
    (cover : ∀ v, v = u ∨ v = c ∨ v = c' ∨ v = w₁ ∨ v = w₂)
    (ku : Γ.g.kind u = .target) (kc : Γ.g.kind c = .current gc)
    (kc' : Γ.g.kind c' = .current gc') (k₁ : Γ.g.kind w₁ = .qqg g₁) (k₂ : Γ.g.kind w₂ = .qqg g₂)
    (su : Γ.side u = true) (sw₁ : Γ.side w₁ = Γ.side c) (sw₂ : Γ.side w₂ = Γ.side c)
    (hs : Γ.side c ≠ Γ.side c') (htgt : ∀ v, Γ.g.kind v = .target → v = u)
    (hcard : ∀ s, (Γ.targetLegs s).card = 1) {γ₁ γ₂ c₁ c₂ x₁ x₂ : Fin Γ.g.nH}
    (hγ₁ : Γ.g.vtx γ₁ = w₁) (fγ₁ : Γ.g.field γ₁ = .gluon) (hγ₂ : Γ.g.vtx γ₂ = w₂)
    (fγ₂ : Γ.g.field γ₂ = .gluon) (hγ : Γ.g.pair γ₁ = γ₂)
    (hc₁ : Γ.g.vtx c₁ = c) (hc₂ : Γ.g.vtx c₂ = c) (hc : c₁ ≠ c₂)
    (hx₁ : Γ.g.vtx x₁ = w₁) (hx₂ : Γ.g.vtx x₂ = w₂) (pc₁ : Γ.g.pair c₁ = x₁)
    (pc₂ : Γ.g.pair c₂ = x₂) (xγ₁ : x₁ ≠ γ₁) (xγ₂ : x₂ ≠ γ₂) :
    ∃ f, Γ ∈ labellings (vertexLeft f) ∨ Γ ∈ labellings (antiVertexLeft f) ∨
      Γ ∈ labellings (vertexRight f) ∨ Γ ∈ labellings (antiVertexRight f) := by
  classical
  obtain ⟨y₁, hy₁, yγ₁, yx₁, hW₁⟩ := GE.qqg_third_leg hD R k₁ hγ₁ hx₁ xγ₁
  obtain ⟨y₂, hy₂, yγ₂, yx₂, hW₂⟩ := GE.qqg_third_leg hD R k₂ hγ₂ hx₂ xγ₂
  obtain ⟨t₁, t₂, ht₁, ht₂, st₁, st₂, hT⟩ := GE.target_two_legs htgt hcard
  have hTu : ∀ h, Γ.g.vtx h = u → h = t₁ ∨ h = t₂ := fun h hh => hT h (by rw [hh, ku])
  have ht : t₁ ≠ t₂ := fun h => by
    subst h
    rw [st₁] at st₂
    exact absurd st₂ (by decide)
  have cu : (Γ.g.halfEdgesAt u).card = 2 := Finset.card_eq_two.mpr ⟨t₁, t₂, ht, by
    ext h
    simp only [FGraph.halfEdgesAt, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton]
    exact ⟨hTu h, fun h' => by rcases h' with rfl | rfl <;> assumption⟩⟩
  have hcl := legs_of_card_two (GE.current_legs hD kc).1 hc₁ hc₂ hc
  obtain ⟨d₁, d₂, hdne, hdeq⟩ := Finset.card_eq_two.mp (GE.current_legs hD kc').1
  have hmem : ∀ h, h ∈ Γ.g.halfEdgesAt c' ↔ Γ.g.vtx h = c' := fun h => by
    simp only [FGraph.halfEdgesAt, Finset.mem_filter, Finset.mem_univ, true_and]
  have hd₁ : Γ.g.vtx d₁ = c' := (hmem d₁).1 (by rw [hdeq]; simp)
  have hd₂ : Γ.g.vtx d₂ = c' := (hmem d₂).1 (by rw [hdeq]; simp)
  have hdl : ∀ h, Γ.g.vtx h = c' → h = d₁ ∨ h = d₂ := fun h hh => by
    have := (hmem h).2 hh
    rw [hdeq] at this
    simpa using this
  rcases vertex_outer hD htgt ku cover huc huc' hcc' h1u h1c h1c' h2u h2c h2c' h12 hTu ht₁ hcl hdl
    hW₁ hW₂ hc₁ hc₂ hd₁ hd₂ hγ₁ hx₁ hy₁ hγ₂ hx₂ hy₂ yx₁ yx₂ yγ₁ yγ₂ hγ pc₁ pc₂ with
    ⟨u1, c2, hd⟩ | ⟨u2, c1, hd⟩
  · exact GE.vertex_classify_chain hD R huc huc' hcc' h1u h1c h1c' h2u h2c h2c' h12 cover ku kc kc'
      k₁ k₂ su sw₁ sw₂ hs cu hc₁ hc₂ hc hγ₁ hx₁ hy₁ hγ₂ hx₂ hy₂ fγ₁ fγ₂ xγ₁ yγ₁ yx₁.symm xγ₂ yγ₂
      yx₂.symm hγ pc₁ pc₂ u1 c2 hd
  · have cover' : ∀ v, v = u ∨ v = c ∨ v = c' ∨ v = w₂ ∨ v = w₁ := fun v => by
      rcases cover v with h | h | h | h | h
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr (.inl h))
      · exact .inr (.inr (.inr (.inr h)))
      · exact .inr (.inr (.inr (.inl h)))
    have hγ' : Γ.g.pair γ₂ = γ₁ := by rw [← hγ, Γ.g.pair_invol]
    exact GE.vertex_classify_chain hD R huc huc' hcc' h2u h2c h2c' h1u h1c h1c' h12.symm cover' ku
      kc kc' k₂ k₁ su sw₂ sw₁ hs cu hc₂ hc₁ hc.symm hγ₂ hx₂ hy₂ hγ₁ hx₁ hy₁ fγ₂ fγ₁ xγ₂ yγ₂
      yx₂.symm xγ₁ yγ₁ yx₁.symm hγ' pc₂ pc₁ u2 c1 hd

/-- **[R.15a.3.p3.h7v] Vertex entries at `k = 2`** (B62 (b), h4 (ii)): a `Keep` graph in
`disGraphs nf 2` without counterterm vertices with a vertex entry is a labelling of `vertexLeft`,
`antiVertexLeft`, `vertexRight` or `antiVertexRight` ([R.15a.3.p3.h6x], [R.15a.3.p3.h6y3],
[R.15a.3.p3.h7i], [R.15a.3.p3.h6y5], [R.15a.3.p3.h7u]). -/
theorem GE.vertex_classify {Γ : CutGraph nf} (hΓ : Γ ∈ disGraphs nf 2)
    (hct : ∀ v, (Γ.g.kind v).ctOrder = none) (hkeep : Keep Γ) (R : GE.MomentumRouting Γ)
    {e : GE.UVSub Γ} (he : e ∈ GE.uvSubsOf R) (hk : e.kind = .vertex) :
    ∃ f, Γ ∈ labellings (vertexLeft f) ∨ Γ ∈ labellings (antiVertexLeft f) ∨
      Γ ∈ labellings (vertexRight f) ∨ Γ ∈ labellings (antiVertexRight f) := by
  have hD : Γ.IsDIS := by
    simp only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hΓ; exact hΓ.1
  obtain ⟨u, p, q, w₁, w₂, gp, gq, g₁, g₂, ku, kp, kq, k₁, k₂, su, sp, sq, hup, huq, hpq, h1u,
    h1p, h1q, h2u, h2p, h2q, h12, cover⟩ := GE.noCt_entry_vertices hΓ hct R he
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
  have htgt : ∀ v, Γ.g.kind v = .target → v = u := by
    intro v hv
    rcases cover v with h | h | h | h | h
    · exact h
    · rw [h, kp] at hv; cases hv
    · rw [h, kq] at hv; cases hv
    · rw [h, k₁] at hv; cases hv
    · rw [h, k₂] at hv; cases hv
  obtain ⟨γ₁, hγ₁, fγ₁⟩ := GE.exists_gluon_of_qqg hD.wf hD k₁
  obtain ⟨γ₂, hγ₂, fγ₂⟩ := GE.exists_gluon_of_qqg hD.wf hD k₂
  have hγ := GE.gluon_pair_of_entry hΓ hct hkeep R he h12 hw₁ hw₂ hall hγ₁ fγ₁ hγ₂ fγ₂
  obtain ⟨c, gc, c₁, c₂, x₁, x₂, kc, hc₁, hc₂, hc, hx₁, hx₂, pc₁, pc₂, xγ₁, xγ₂, sw₁, sw₂⟩ :=
    GE.vertex_triangle_sides hΓ hct hkeep R he hk h12 hw₁ hw₂ hall hγ₁ fγ₁ hγ₂ fγ₂
  have hcard := (GE.targetLegs_of_entry hΓ hct hkeep R he h12 hw₁ hw₂ hall).2
  rcases cover c with h | h | h | h | h
  · rw [h, ku] at kc; cases kc
  · subst h
    exact GE.vertex_classify_core hD R hup huq hpq h1u h1p h1q h2u h2p h2q h12 cover ku kc kq k₁ k₂
      su sw₁ sw₂ (by rw [sp, sq]; decide) htgt hcard hγ₁ fγ₁ hγ₂ fγ₂ hγ hc₁ hc₂ hc hx₁ hx₂ pc₁ pc₂
      xγ₁ xγ₂
  · subst h
    have cover' : ∀ v, v = u ∨ v = c ∨ v = p ∨ v = w₁ ∨ v = w₂ := fun v => by
      rcases cover v with h | h | h | h | h
      · exact .inl h
      · exact .inr (.inr (.inl h))
      · exact .inr (.inl h)
      · exact .inr (.inr (.inr (.inl h)))
      · exact .inr (.inr (.inr (.inr h)))
    exact GE.vertex_classify_core hD R huq hup hpq.symm h1u h1q h1p h2u h2q h2p h12 cover' ku kc kp
      k₁ k₂ su sw₁ sw₂ (by rw [sq, sp]; decide) htgt hcard hγ₁ fγ₁ hγ₂ fγ₂ hγ hc₁ hc₂ hc hx₁ hx₂
      pc₁ pc₂ xγ₁ xγ₂
  · rw [h, k₁] at kc; cases kc
  · rw [h, k₂] at kc; cases kc

end DISFact.CtGraphs
