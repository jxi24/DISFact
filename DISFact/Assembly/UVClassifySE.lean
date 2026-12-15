import DISFact.Assembly.UVClassifyLabel

/-!
# Self-energy entries at `k = 2` ([R.15a.3.p3] h4 (ii), B62 (b) step 4)

The self-energy analogue of the vertex classification of `UVClassifyLabel.lean`: the bubble
`w₁`–`w₂` (gluon line `γ₁γ₂`, quark line `x₁x₂`) with third legs `y₁`, `y₂` closes, through the
target `u` and the two currents, into a 5-cycle ([R.15a.3.p3.h7w8]); the fields along the cycle are
one quark or antiquark field ([R.15a.3.p3.h7w6]); the 8 self-energy skeletons follow from the
`_of_adj'` lemmas ([R.15a.3.p3.h7w9]). [R.15a.3.p3.h7w11] `GE.selfEnergy_classify`;
[R.15a.3.p3.h7w12] `GE.entry_classify`: the 12 `Keep` skeletons at `k = 2` (B68 (a)).
-/

namespace DISFact.CtGraphs

variable {nf : ℕ}

/-- **[R.15a.3.p3.h7w1] A proper closed set of half-edges is impossible** (B62 (b) step 3b):
[R.15a.3.p3.h6] `GE.false_of_closed_cover` applied to the set or to its complement, whichever
misses the unique target `u`. -/
theorem GE.false_of_closed_split {Γ : CutGraph nf} (hD : Γ.IsDIS) {u : Fin Γ.g.nV}
    (htgt : ∀ v, Γ.g.kind v = .target → v = u) (U : Fin Γ.g.nH → Prop)
    (hU : ∀ h, U h → U (Γ.g.pair h)) (hcov : ∀ h k, U h → Γ.g.vtx k = Γ.g.vtx h → U k)
    (h0 : ∃ h, U h) (h1 : ∃ h, ¬ U h) : False := by
  by_cases hP : ∃ h, U h ∧ Γ.g.vtx h = u
  · obtain ⟨h, hh, hu⟩ := hP
    refine GE.false_of_closed_cover hD (fun k => ¬ U k) (fun k hk hk' => hk ?_)
      (fun k hk ht => hk ?_) h1 (fun k l hk hl hUl => hk (hcov l k hUl hl.symm))
    · rw [← Γ.g.pair_invol k]; exact hU _ hk'
    · exact hcov h k hh (by rw [hu, htgt _ ht])
  · exact GE.false_of_closed_cover hD U hU (fun k hk ht => hP ⟨k, hk, htgt _ ht⟩) h0 hcov

/-- **[R.15a.3.p3.h7w2] A third element of a three-element set.** -/
theorem three_third {α : Type*} {a b c A B : α} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hA : A = a ∨ A = b ∨ A = c) (hB : B = a ∨ B = b ∨ B = c) :
    ∃ C, (C = a ∨ C = b ∨ C = c) ∧ C ≠ A ∧ C ≠ B := by
  rcases hA with rfl | rfl | rfl <;> rcases hB with rfl | rfl | rfl
  all_goals first
    | (refine ⟨a, .inl rfl, ?_, ?_⟩ <;> rintro rfl <;> simp_all; done)
    | (refine ⟨b, .inr (.inl rfl), ?_, ?_⟩ <;> rintro rfl <;> simp_all; done)
    | (refine ⟨c, .inr (.inr rfl), ?_, ?_⟩ <;> rintro rfl <;> simp_all; done)

/-- **[R.15a.3.p3.h7w3] Three distinct elements of a three-element set cover it.** -/
theorem three_cover {α : Type*} {a b c A B C v : α} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hA : A = a ∨ A = b ∨ A = c) (hB : B = a ∨ B = b ∨ B = c) (hC : C = a ∨ C = b ∨ C = c)
    (hAB : A ≠ B) (hAC : A ≠ C) (hBC : B ≠ C) (hv : v = a ∨ v = b ∨ v = c) :
    v = A ∨ v = B ∨ v = C := by
  rcases hA with rfl | rfl | rfl <;> rcases hB with rfl | rfl | rfl <;>
    rcases hC with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;> simp_all [eq_comm]

/-- **[R.15a.3.p3.h7w4] The dual of a quark or antiquark field of flavor `g`** is one too. -/
theorem qa_dual {φ : FieldKind nf} {g : Fin nf} (h : φ = .quark g ∨ φ = .antiquark g) :
    φ.dual = .quark g ∨ φ.dual = .antiquark g := by
  rcases h with rfl | rfl <;> simp [FieldKind.dual]

/-- **[R.15a.3.p3.h7w5] Through legs of a current or a `qqg` vertex** (B62 (b) step 3b): two
distinct legs `i`, `o` of a current, or two distinct non-gluon legs of a `qqg` vertex, carry the
quark and the antiquark of the vertex flavor ([R.15a.3.p3.h7j], [R.15a.3.p3.h7k]). -/
theorem GE.thru_fields {Γ : CutGraph nf} (hD : Γ.IsDIS) {v : Fin Γ.g.nV} {g : Fin nf}
    {i o : Fin Γ.g.nH}
    (hk : Γ.g.kind v = .current g ∨ (Γ.g.kind v = .qqg g ∧
      ∃ γ, Γ.g.vtx γ = v ∧ Γ.g.field γ = .gluon ∧ i ≠ γ ∧ o ≠ γ))
    (hi : Γ.g.vtx i = v) (ho : Γ.g.vtx o = v) (hne : i ≠ o) :
    (Γ.g.field i = .quark g ∧ Γ.g.field o = .antiquark g) ∨
      (Γ.g.field i = .antiquark g ∧ Γ.g.field o = .quark g) := by
  rcases hk with hk | ⟨hk, γ, hγ, hγf, hiγ, hoγ⟩
  · exact (GE.current_pair_fields hD hk hi ho hne).2
  · exact GE.qqg_pair_fields hD hk hγ hγf hi ho hiγ hoγ hne

/-- **[R.15a.3.p3.h7w6] Fields along a 5-cycle through the target** (B62 (b) step 3b, as
[R.15a.3.p3.h7o]): `u → v₁ → v₂ → v₃ → v₄ → u`, each `vₖ` a current or a `qqg` vertex entered by
`iₖ` and left by `oₖ` (non-gluon legs), carries one field `φ`, the quark or the antiquark of the
flavor of `v₁`, in one direction; all flavors agree. -/
theorem GE.cycle_chain {Γ : CutGraph nf} (hD : Γ.IsDIS) {u v₁ v₂ v₃ v₄ : Fin Γ.g.nV}
    {g₁ g₂ g₃ g₄ : Fin nf} {i₁ o₁ i₂ o₂ i₃ o₃ i₄ o₄ : Fin Γ.g.nH}
    (hi₁ : Γ.g.vtx i₁ = v₁) (ho₁ : Γ.g.vtx o₁ = v₁) (n₁ : i₁ ≠ o₁)
    (hi₂ : Γ.g.vtx i₂ = v₂) (ho₂ : Γ.g.vtx o₂ = v₂) (n₂ : i₂ ≠ o₂)
    (hi₃ : Γ.g.vtx i₃ = v₃) (ho₃ : Γ.g.vtx o₃ = v₃) (n₃ : i₃ ≠ o₃)
    (hi₄ : Γ.g.vtx i₄ = v₄) (ho₄ : Γ.g.vtx o₄ = v₄) (n₄ : i₄ ≠ o₄)
    (k₁ : Γ.g.kind v₁ = .current g₁ ∨ (Γ.g.kind v₁ = .qqg g₁ ∧
      ∃ γ, Γ.g.vtx γ = v₁ ∧ Γ.g.field γ = .gluon ∧ i₁ ≠ γ ∧ o₁ ≠ γ))
    (k₂ : Γ.g.kind v₂ = .current g₂ ∨ (Γ.g.kind v₂ = .qqg g₂ ∧
      ∃ γ, Γ.g.vtx γ = v₂ ∧ Γ.g.field γ = .gluon ∧ i₂ ≠ γ ∧ o₂ ≠ γ))
    (k₃ : Γ.g.kind v₃ = .current g₃ ∨ (Γ.g.kind v₃ = .qqg g₃ ∧
      ∃ γ, Γ.g.vtx γ = v₃ ∧ Γ.g.field γ = .gluon ∧ i₃ ≠ γ ∧ o₃ ≠ γ))
    (k₄ : Γ.g.kind v₄ = .current g₄ ∨ (Γ.g.kind v₄ = .qqg g₄ ∧
      ∃ γ, Γ.g.vtx γ = v₄ ∧ Γ.g.field γ = .gluon ∧ i₄ ≠ γ ∧ o₄ ≠ γ))
    (p₁ : Γ.g.pair o₁ = i₂) (p₂ : Γ.g.pair o₂ = i₃) (p₃ : Γ.g.pair o₃ = i₄)
    (ui : Γ.g.vtx (Γ.g.pair i₁) = u) (uo : Γ.g.vtx (Γ.g.pair o₄) = u) :
    ∃ φ : FieldKind nf, (φ = .quark g₁ ∨ φ = .antiquark g₁) ∧ g₂ = g₁ ∧ g₃ = g₁ ∧ g₄ = g₁ ∧
      LegAdj Γ u φ v₁ ∧ LegAdj Γ v₁ φ v₂ ∧ LegAdj Γ v₂ φ v₃ ∧ LegAdj Γ v₃ φ v₄ ∧
      LegAdj Γ v₄ φ u := by
  have hdual := hD.wf.dual
  have pinv := Γ.g.pair_invol
  have f₂ : Γ.g.field i₂ = (Γ.g.field o₁).dual := by rw [← p₁, hdual]
  have f₃ : Γ.g.field i₃ = (Γ.g.field o₂).dual := by rw [← p₂, hdual]
  have f₄ : Γ.g.field i₄ = (Γ.g.field o₃).dual := by rw [← p₃, hdual]
  have L₀ : LegAdj Γ u (Γ.g.field i₁).dual v₁ := ⟨Γ.g.pair i₁, ui, hdual i₁, by rw [pinv, hi₁]⟩
  have L₁ : LegAdj Γ v₁ (Γ.g.field o₁) v₂ := ⟨o₁, ho₁, rfl, by rw [p₁, hi₂]⟩
  have L₂ : LegAdj Γ v₂ (Γ.g.field o₂) v₃ := ⟨o₂, ho₂, rfl, by rw [p₂, hi₃]⟩
  have L₃ : LegAdj Γ v₃ (Γ.g.field o₃) v₄ := ⟨o₃, ho₃, rfl, by rw [p₃, hi₄]⟩
  have L₄ : LegAdj Γ v₄ (Γ.g.field o₄) u := ⟨o₄, ho₄, rfl, uo⟩
  rcases GE.thru_fields hD k₁ hi₁ ho₁ n₁ with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;>
    rcases GE.thru_fields hD k₂ hi₂ ho₂ n₂ with ⟨b1, b2⟩ | ⟨b1, b2⟩ <;>
    rcases GE.thru_fields hD k₃ hi₃ ho₃ n₃ with ⟨c1, c2⟩ | ⟨c1, c2⟩ <;>
    rcases GE.thru_fields hD k₄ hi₄ ho₄ n₄ with ⟨d1, d2⟩ | ⟨d1, d2⟩ <;>
    rw [a2, b1] at f₂ <;> rw [b2, c1] at f₃ <;> rw [c2, d1] at f₄ <;>
    rw [a1] at L₀ <;> rw [a2] at L₁ <;> rw [b2] at L₂ <;> rw [c2] at L₃ <;> rw [d2] at L₄ <;>
    simp only [FieldKind.dual, reduceCtorEq, FieldKind.quark.injEq,
      FieldKind.antiquark.injEq] at f₂ f₃ f₄ L₀ <;>
    subst f₂ f₃ f₄
  all_goals first
    | exact ⟨_, .inl rfl, rfl, rfl, rfl, L₀, L₁, L₂, L₃, L₄⟩
    | exact ⟨_, .inr rfl, rfl, rfl, rfl, L₀, L₁, L₂, L₃, L₄⟩

/-- **[R.15a.3.p3.h7w7] Half-edges determined by vertex and field, from a chain through `u`**
([R.15a.3.p3.h7n]): the two legs of `u` carry `φ` (towards `a`) and its dual (from `b`). -/
theorem huniq_of_chain {Γ : CutGraph nf} (hD : Γ.IsDIS) {u a b : Fin Γ.g.nV}
    (hv : ∀ v, v ≠ u → (∃ g, Γ.g.kind v = .current g) ∨ ∃ g, Γ.g.kind v = .qqg g)
    (cu : (Γ.g.halfEdgesAt u).card = 2) {φ : FieldKind nf} {g : Fin nf}
    (hφ : φ = .quark g ∨ φ = .antiquark g) (Lu : LegAdj Γ u φ a) (Lv : LegAdj Γ b φ u) :
    ∀ x y, Γ.g.vtx x = Γ.g.vtx y → Γ.g.field x = Γ.g.field y → x = y := by
  obtain ⟨s, hs, fs, -⟩ := Lu
  obtain ⟨r, -, fr, hr⟩ := Lv
  have hne : Γ.g.field s ≠ Γ.g.field (Γ.g.pair r) := by
    rw [hD.wf.dual, fs, fr]; rcases hφ with rfl | rfl <;> simp [FieldKind.dual]
  exact huniq_of_target_legs hD hv (legs_of_card_two cu hs hr (fun e => hne (by rw [e]))) hne

/-- **[R.15a.3.p3.h7w8] Outer lines of a self-energy entry** (B62 (b) step 3b, as
[R.15a.3.p3.h7d]): with the bubble `w₁`–`w₂` (lines `γ₁γ₂`, `x₁x₂`, third legs `y₁`, `y₂`) and
three two-legged vertices `a`, `b`, `c`, the far ends `A` of `y₁` and `B` of `y₂` differ, and the
remaining vertex `C` has one leg `c₁` to `A` (from the other leg `o` of `A`) and one `c₂` to `B`:
the 5-cycle `w₁ – A – C – B – w₂ – w₁`. -/
theorem GE.selfEnergy_outer {Γ : CutGraph nf} (hD : Γ.IsDIS) {u a b c w₁ w₂ : Fin Γ.g.nV}
    (htgt : ∀ v, Γ.g.kind v = .target → v = u)
    (cover : ∀ v, v = a ∨ v = b ∨ v = c ∨ v = w₁ ∨ v = w₂)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (h1a : w₁ ≠ a) (h1b : w₁ ≠ b) (h1c : w₁ ≠ c)
    (h2a : w₂ ≠ a) (h2b : w₂ ≠ b) (h2c : w₂ ≠ c) (h12 : w₁ ≠ w₂)
    (h2 : ∀ v, v ≠ w₁ → v ≠ w₂ → (Γ.g.halfEdgesAt v).card = 2)
    {γ₁ x₁ y₁ γ₂ x₂ y₂ : Fin Γ.g.nH}
    (hW₁ : ∀ h, Γ.g.vtx h = w₁ → h = γ₁ ∨ h = x₁ ∨ h = y₁)
    (hW₂ : ∀ h, Γ.g.vtx h = w₂ → h = γ₂ ∨ h = x₂ ∨ h = y₂)
    (hγ₁ : Γ.g.vtx γ₁ = w₁) (hx₁ : Γ.g.vtx x₁ = w₁) (hy₁ : Γ.g.vtx y₁ = w₁)
    (hγ₂ : Γ.g.vtx γ₂ = w₂) (hx₂ : Γ.g.vtx x₂ = w₂) (hy₂ : Γ.g.vtx y₂ = w₂)
    (hyγ₁ : y₁ ≠ γ₁) (hyx₁ : y₁ ≠ x₁) (hyγ₂ : y₂ ≠ γ₂) (hyx₂ : y₂ ≠ x₂)
    (hγ : Γ.g.pair γ₁ = γ₂) (hx : Γ.g.pair x₁ = x₂) :
    ∃ A B C : Fin Γ.g.nV, ∃ o c₁ c₂ : Fin Γ.g.nH,
      (∀ v, v = A ∨ v = B ∨ v = C ∨ v = w₁ ∨ v = w₂) ∧
      Γ.g.vtx (Γ.g.pair y₁) = A ∧ Γ.g.vtx o = A ∧ o ≠ Γ.g.pair y₁ ∧ Γ.g.pair o = c₁ ∧
      Γ.g.vtx c₁ = C ∧ Γ.g.vtx c₂ = C ∧ c₁ ≠ c₂ ∧ Γ.g.vtx (Γ.g.pair c₂) = B ∧
      Γ.g.vtx (Γ.g.pair y₂) = B ∧ Γ.g.pair c₂ ≠ Γ.g.pair y₂ := by
  classical
  have pinv : ∀ h, Γ.g.pair (Γ.g.pair h) = h := Γ.g.pair_invol
  have nself := hD.wf.no_external
  have pinj : ∀ a b, Γ.g.pair a = b → a = Γ.g.pair b := fun a b h => by rw [← h, pinv]
  have hγ' : Γ.g.pair γ₂ = γ₁ := by rw [← hγ, pinv]
  have hx' : Γ.g.pair x₂ = x₁ := by rw [← hx, pinv]
  have h21 : w₂ ≠ w₁ := h12.symm
  have hy12 : y₁ ≠ y₂ := fun e => h12 (by rw [← hy₁, e, hy₂])
  have leg : ∀ v, v ≠ w₁ → v ≠ w₂ → ∃ h, Γ.g.vtx h = v := fun v n1 n2 => by
    obtain ⟨h, hh⟩ := Finset.card_pos.mp
      (show 0 < (Γ.g.halfEdgesAt v).card by rw [h2 v n1 n2]; norm_num)
    exact ⟨h, by simpa [FGraph.halfEdgesAt] using hh⟩
  have nw : ∀ v, (v = a ∨ v = b ∨ v = c) → v ≠ w₁ ∧ v ≠ w₂ := fun v hv => by
    rcases hv with rfl | rfl | rfl
    exacts [⟨Ne.symm h1a, Ne.symm h2a⟩, ⟨Ne.symm h1b, Ne.symm h2b⟩, ⟨Ne.symm h1c, Ne.symm h2c⟩]
  have abc : ∀ v, v ≠ w₁ → v ≠ w₂ → v = a ∨ v = b ∨ v = c := fun v n1 n2 => by
    rcases cover v with h | h | h | h | h
    exacts [.inl h, .inr (.inl h), .inr (.inr h), absurd h n1, absurd h n2]
  -- the legs at `w₁`, `w₂` other than `y₁`, `y₂` pair among themselves
  have inn : ∀ h, (Γ.g.vtx h = w₁ ∨ Γ.g.vtx h = w₂) → h ≠ y₁ → h ≠ y₂ →
      (Γ.g.pair h = γ₁ ∨ Γ.g.pair h = x₁ ∨ Γ.g.pair h = γ₂ ∨ Γ.g.pair h = x₂) := by
    intro h hh n1 n2
    rcases hh with hh | hh
    · rcases hW₁ h hh with e | e | e <;> rw [e]
      exacts [.inr (.inr (.inl hγ)), .inr (.inr (.inr hx)), absurd e n1]
    · rcases hW₂ h hh with e | e | e <;> rw [e]
      exacts [.inl hγ', .inr (.inl hx'), absurd e n2]
  have yy : Γ.g.pair y₁ ≠ y₂ := by
    intro hyy
    have hyy' : Γ.g.pair y₂ = y₁ := by rw [← hyy, pinv]
    obtain ⟨h₀, hh₀⟩ := leg a (Ne.symm h1a) (Ne.symm h2a)
    refine GE.false_of_closed_split hD htgt (fun h => Γ.g.vtx h = w₁ ∨ Γ.g.vtx h = w₂)
      (fun h hh => ?_) (fun h k hh hk => by rw [hk]; exact hh) ⟨γ₁, .inl hγ₁⟩
      ⟨h₀, by rw [hh₀]; exact not_or.2 ⟨Ne.symm h1a, Ne.symm h2a⟩⟩
    by_cases n1 : h = y₁
    · exact .inr (by rw [n1, hyy, hy₂])
    by_cases n2 : h = y₂
    · exact .inl (by rw [n2, hyy', hy₁])
    rcases inn h hh n1 n2 with e | e | e | e <;> rw [e]
    exacts [.inl hγ₁, .inl hx₁, .inr hγ₂, .inr hx₂]
  have yy' : Γ.g.pair y₂ ≠ y₁ := fun e => yy (by rw [← e, pinv])
  -- the far ends of `y₁`, `y₂` are not `w₁`, `w₂`
  have yW : ∀ z, (z = y₁ ∨ z = y₂) →
      Γ.g.vtx (Γ.g.pair z) ≠ w₁ ∧ Γ.g.vtx (Γ.g.pair z) ≠ w₂ := by
    intro z hz
    have key : ∀ h, Γ.g.pair z = h →
        (h = γ₁ ∨ h = x₁ ∨ h = γ₂ ∨ h = x₂ ∨ h = y₁ ∨ h = y₂) → False := by
      intro h e hh
      have e' := pinj _ _ e
      rcases hz with hz | hz <;> rw [hz] at e' <;>
        rcases hh with hh | hh | hh | hh | hh | hh <;> rw [hh] at e' <;>
        (try simp only [hγ, hx, hγ', hx'] at e')
      all_goals first
        | exact hyγ₁ e' | exact hyγ₂ e' | exact hyx₁ e' | exact hyx₂ e'
        | exact nself _ e'.symm | exact yy e'.symm | exact yy' e'.symm
        | exact h12 (by rw [← hy₁, e', hγ₂]) | exact h12 (by rw [← hy₁, e', hx₂])
        | exact h21 (by rw [← hy₂, e', hγ₁]) | exact h21 (by rw [← hy₂, e', hx₁])
    constructor <;> intro hw
    · rcases hW₁ _ hw with h' | h' | h'
      exacts [key _ h' (.inl rfl), key _ h' (.inr (.inl rfl)),
        key _ h' (.inr (.inr (.inr (.inr (.inl rfl)))))]
    · rcases hW₂ _ hw with h' | h' | h'
      exacts [key _ h' (.inr (.inr (.inl rfl))), key _ h' (.inr (.inr (.inr (.inl rfl)))),
        key _ h' (.inr (.inr (.inr (.inr (.inr rfl)))))]
  obtain ⟨A, hA⟩ : ∃ A, Γ.g.vtx (Γ.g.pair y₁) = A := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, Γ.g.vtx (Γ.g.pair y₂) = B := ⟨_, rfl⟩
  have hA1 := yW y₁ (.inl rfl)
  have hB1 := yW y₂ (.inr rfl)
  rw [hA] at hA1
  rw [hB] at hB1
  have hA3 := abc A hA1.1 hA1.2
  have hB3 := abc B hB1.1 hB1.2
  have hpy : Γ.g.pair y₁ ≠ Γ.g.pair y₂ := fun e => hy12 (by rw [← pinv y₁, e, pinv])
  -- `A ≠ B`: otherwise `{A, w₁, w₂}` is closed
  have hAB : A ≠ B := by
    intro e
    have lA := legs_of_card_two (h2 A hA1.1 hA1.2) hA
      (by rw [hB, ← e] : Γ.g.vtx (Γ.g.pair y₂) = A) hpy
    obtain ⟨D, hD3, hDA, -⟩ := three_third hab hac hbc hA3 hA3
    obtain ⟨h₀, hh₀⟩ := leg D (nw D hD3).1 (nw D hD3).2
    refine GE.false_of_closed_split hD htgt
      (fun h => Γ.g.vtx h = A ∨ Γ.g.vtx h = w₁ ∨ Γ.g.vtx h = w₂) (fun h hh => ?_)
      (fun h k hh hk => by rw [hk]; exact hh) ⟨γ₁, .inr (.inl hγ₁)⟩
      ⟨h₀, by
        rw [hh₀]
        exact fun h => h.elim hDA (fun h => h.elim (nw D hD3).1 (nw D hD3).2)⟩
    rcases hh with hh | hh
    · rcases lA h hh with e' | e' <;> rw [e', pinv]
      exacts [.inr (.inl hy₁), .inr (.inr hy₂)]
    · by_cases n1 : h = y₁
      · exact .inl (by rw [n1, hA])
      by_cases n2 : h = y₂
      · exact .inl (by rw [n2, hB, ← e])
      rcases inn h hh n1 n2 with e' | e' | e' | e' <;> rw [e']
      exacts [.inr (.inl hγ₁), .inr (.inl hx₁), .inr (.inr hγ₂), .inr (.inr hx₂)]
  obtain ⟨C, hC3, hCA, hCB⟩ := three_third hab hac hbc hA3 hB3
  have hC1 := nw C hC3
  have cov' : ∀ v, v = A ∨ v = B ∨ v = C ∨ v = w₁ ∨ v = w₂ := fun v => by
    by_cases n1 : v = w₁
    · exact .inr (.inr (.inr (.inl n1)))
    by_cases n2 : v = w₂
    · exact .inr (.inr (.inr (.inr n2)))
    rcases three_cover hab hac hbc hA3 hB3 hC3 hAB (Ne.symm hCA) (Ne.symm hCB) (abc v n1 n2) with
      h | h | h
    exacts [.inl h, .inr (.inl h), .inr (.inr (.inl h))]
  obtain ⟨c₁, c₂, hc, hceq⟩ := Finset.card_eq_two.mp (h2 C hC1.1 hC1.2)
  have hmem : ∀ h, h ∈ Γ.g.halfEdgesAt C ↔ Γ.g.vtx h = C := fun h => by
    simp only [FGraph.halfEdgesAt, Finset.mem_filter, Finset.mem_univ, true_and]
  have hc₁ : Γ.g.vtx c₁ = C := (hmem c₁).1 (by rw [hceq]; simp)
  have hc₂ : Γ.g.vtx c₂ = C := (hmem c₂).1 (by rw [hceq]; simp)
  -- the far ends of the legs of `C` are `A` or `B`
  have cAB : ∀ h, Γ.g.vtx h = C →
      Γ.g.vtx (Γ.g.pair h) = A ∨ Γ.g.vtx (Γ.g.pair h) = B := by
    intro h hh
    have notW : ∀ k, Γ.g.pair h = k → (Γ.g.vtx k = w₁ ∨ Γ.g.vtx k = w₂) → False := by
      intro k e hk
      by_cases n1 : k = y₁
      · rw [n1] at e; exact hCA (by rw [← hh, pinj _ _ e, hA])
      by_cases n2 : k = y₂
      · rw [n2] at e; exact hCB (by rw [← hh, pinj _ _ e, hB])
      rcases inn k hk n1 n2 with e' | e' | e' | e' <;> rw [← e, pinv] at e' <;> rw [e'] at hh
      exacts [hC1.1 (hh.symm.trans hγ₁), hC1.1 (hh.symm.trans hx₁),
        hC1.2 (hh.symm.trans hγ₂), hC1.2 (hh.symm.trans hx₂)]
    have nC : Γ.g.vtx (Γ.g.pair h) ≠ C := by
      intro hpc
      obtain ⟨k₀, hk₀⟩ := leg A hA1.1 hA1.2
      refine GE.false_of_closed_split hD htgt (fun k => Γ.g.vtx k = C) (fun k hk => ?_)
        (fun k l hk hl => by rw [hl]; exact hk) ⟨h, hh⟩ ⟨k₀, by rw [hk₀]; exact Ne.symm hCA⟩
      rcases legs_of_card_two (h2 C hC1.1 hC1.2) hh hpc (Ne.symm (nself h)) k hk with e | e <;>
        rw [e]
      · exact hpc
      · rw [pinv]; exact hh
    rcases cov' (Γ.g.vtx (Γ.g.pair h)) with e | e | e | e | e
    exacts [.inl e, .inr e, absurd e nC, (notW _ rfl (.inl e)).elim, (notW _ rfl (.inr e)).elim]
  have hcy : ∀ h, Γ.g.vtx h = C → ∀ z, (z = y₁ ∨ z = y₂) → Γ.g.pair h ≠ Γ.g.pair z := by
    intro h hh z hz e
    have e' : h = z := by rw [← pinv h, e, pinv]
    rcases hz with hz | hz <;> rw [e', hz] at hh
    exacts [hC1.1 (hh.symm.trans hy₁), hC1.2 (hh.symm.trans hy₂)]
  have hpc : Γ.g.pair c₁ ≠ Γ.g.pair c₂ := fun e => hc (by rw [← pinv c₁, e, pinv])
  rcases cAB c₁ hc₁ with e1 | e1 <;> rcases cAB c₂ hc₂ with e2 | e2
  · exfalso
    rcases legs_of_card_two (h2 A hA1.1 hA1.2) e1 e2 hpc _ hA with e | e
    exacts [hcy c₁ hc₁ y₁ (.inl rfl) e.symm, hcy c₂ hc₂ y₁ (.inl rfl) e.symm]
  · exact ⟨A, B, C, Γ.g.pair c₁, c₁, c₂, cov', hA, e1, hcy c₁ hc₁ y₁ (.inl rfl), pinv c₁, hc₁,
      hc₂, hc, e2, hB, hcy c₂ hc₂ y₂ (.inr rfl)⟩
  · exact ⟨A, B, C, Γ.g.pair c₂, c₂, c₁, cov', hA, e2, hcy c₂ hc₂ y₁ (.inl rfl), pinv c₂, hc₂,
      hc₁, Ne.symm hc, e1, hB, hcy c₁ hc₁ y₂ (.inr rfl)⟩
  · exfalso
    rcases legs_of_card_two (h2 B hB1.1 hB1.2) e1 e2 hpc _ hB with e | e
    exacts [hcy c₁ hc₁ y₂ (.inr rfl) e.symm, hcy c₂ hc₂ y₂ (.inr rfl) e.symm]

/-- **[R.15a.3.p3.h7w9] Self-energy skeletons from the chain** (B62 (b) step 4, as
[R.15a.3.p3.h7q]): the chain of [R.15a.3.p3.h7w6] in one of the three shapes
`u → w₁ → w₂ → p → q → u` (bubble on the left), `u → p → q → w₂ → w₁ → u` (bubble on the right),
`u → p → w₁ → w₂ → q → u` (bubble between the currents, either side), with `φ` the quark or the
antiquark, is a labelling of one of the 8 self-energy skeletons ([R.15a.3.p3.h7r2]–[h7r5],
[R.15a.3.p3.h7r8]–[h7r11]). -/
theorem GE.selfEnergy_finish {Γ : CutGraph nf} (hD : Γ.IsDIS) {u p q w₁ w₂ : Fin Γ.g.nV}
    {g : Fin nf} {φ : FieldKind nf} (hφ : φ = .quark g ∨ φ = .antiquark g)
    (hV : Function.Bijective (![u, p, q, w₁, w₂] : Fin 5 → Fin Γ.g.nV)) (hnH : Γ.g.nH = 12)
    (huniq : ∀ x y, Γ.g.vtx x = Γ.g.vtx y → Γ.g.field x = Γ.g.field y → x = y)
    (ku : Γ.g.kind u = .target) (kp : Γ.g.kind p = .current g) (kq : Γ.g.kind q = .current g)
    (k₁ : Γ.g.kind w₁ = .qqg g) (k₂ : Γ.g.kind w₂ = .qqg g)
    (su : Γ.side u = true) (sp : Γ.side p = true) (sq : Γ.side q = false) {s : Bool}
    (s₁ : Γ.side w₁ = s) (s₂ : Γ.side w₂ = s) (Lg : LegAdj Γ w₁ .gluon w₂)
    (hsh : (LegAdj Γ u φ w₁ ∧ LegAdj Γ w₁ φ w₂ ∧ LegAdj Γ w₂ φ p ∧ LegAdj Γ p φ q ∧
        LegAdj Γ q φ u ∧ s = true) ∨
      (LegAdj Γ u φ p ∧ LegAdj Γ p φ q ∧ LegAdj Γ q φ w₂ ∧ LegAdj Γ w₂ φ w₁ ∧
        LegAdj Γ w₁ φ u ∧ s = false) ∨
      (LegAdj Γ u φ p ∧ LegAdj Γ p φ w₁ ∧ LegAdj Γ w₁ φ w₂ ∧ LegAdj Γ w₂ φ q ∧
        LegAdj Γ q φ u)) :
    ∃ f, Γ ∈ labellings (selfEnergyLeft f) ∨ Γ ∈ labellings (antiSelfEnergyLeft f) ∨
      Γ ∈ labellings (selfEnergyRight f) ∨ Γ ∈ labellings (antiSelfEnergyRight f) ∨
      Γ ∈ labellings (selfEnergyCutLeft f) ∨ Γ ∈ labellings (antiSelfEnergyCutLeft f) ∨
      Γ ∈ labellings (selfEnergyCutRight f) ∨ Γ ∈ labellings (antiSelfEnergyCutRight f) := by
  refine ⟨g, ?_⟩
  generalize hG1 : selfEnergyLeft g = G1
  generalize hG2 : antiSelfEnergyLeft g = G2
  generalize hG3 : selfEnergyRight g = G3
  generalize hG4 : antiSelfEnergyRight g = G4
  generalize hG5 : selfEnergyCutLeft g = G5
  generalize hG6 : antiSelfEnergyCutLeft g = G6
  generalize hG7 : selfEnergyCutRight g = G7
  generalize hG8 : antiSelfEnergyCutRight g = G8
  have hdual := hD.wf.dual
  rcases hφ with rfl | rfl <;>
    rcases hsh with ⟨A1, A2, A3, A4, A5, rfl⟩ | ⟨A1, A2, A3, A4, A5, rfl⟩ | ⟨A1, A2, A3, A4, A5⟩
  · exact .inl (mem_selfEnergyLeft_of_adj' g hG1 hV hnH huniq hdual A1 A2 A3 A4 A5 Lg ku kp kq
      k₁ k₂ su sp sq s₁ s₂)
  · exact .inr (.inr (.inl (mem_selfEnergyRight_of_adj' g hG3 hV hnH huniq hdual A1 A2 A3 A4 A5
      Lg ku kp kq k₁ k₂ su sp sq s₁ s₂)))
  · cases s
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl (mem_selfEnergyCutRight_of_adj' g hG7 hV hnH
        huniq hdual A1 A2 A3 A4 A5 Lg ku kp kq k₁ k₂ su sp sq s₁ s₂)))))))
    · exact .inr (.inr (.inr (.inr (.inl (mem_selfEnergyCutLeft_of_adj' g hG5 hV hnH huniq hdual
        A1 A2 A3 A4 A5 Lg ku kp kq k₁ k₂ su sp sq s₁ s₂)))))
  · exact .inr (.inl (mem_antiSelfEnergyLeft_of_adj' g hG2 hV hnH huniq hdual A1 A2 A3 A4 A5 Lg
      ku kp kq k₁ k₂ su sp sq s₁ s₂))
  · exact .inr (.inr (.inr (.inl (mem_antiSelfEnergyRight_of_adj' g hG4 hV hnH huniq hdual A1 A2
      A3 A4 A5 Lg ku kp kq k₁ k₂ su sp sq s₁ s₂))))
  · cases s
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (mem_antiSelfEnergyCutRight_of_adj' g hG8 hV
        hnH huniq hdual A1 A2 A3 A4 A5 Lg ku kp kq k₁ k₂ su sp sq s₁ s₂)))))))
    · exact .inr (.inr (.inr (.inr (.inr (.inl (mem_antiSelfEnergyCutLeft_of_adj' g hG6 hV hnH
        huniq hdual A1 A2 A3 A4 A5 Lg ku kp kq k₁ k₂ su sp sq s₁ s₂))))))

/-- **[R.15a.3.p3.h7w10] A self-energy entry from its bubble** (B62 (b) step 4, as
[R.15a.3.p3.h7u]): with the gluon line `γ₁γ₂` and the quark line `x₁x₂` of the bubble on one side,
the target `u` with one target leg per side and the currents `p` (left), `q` (right), the outer
lines ([R.15a.3.p3.h7w8]) close a 5-cycle; [R.15a.3.p3.h7w6] along it from `u` and
[R.15a.3.p3.h7w9] (the bubble's side from the target legs when it is next to `u`). -/
theorem GE.selfEnergy_classify_core {Γ : CutGraph nf} (hD : Γ.IsDIS) (R : GE.MomentumRouting Γ)
    {u p q w₁ w₂ : Fin Γ.g.nV} {gp gq g₁ g₂ : Fin nf}
    (hup : u ≠ p) (huq : u ≠ q) (hpq : p ≠ q) (h1u : w₁ ≠ u) (h1p : w₁ ≠ p) (h1q : w₁ ≠ q)
    (h2u : w₂ ≠ u) (h2p : w₂ ≠ p) (h2q : w₂ ≠ q) (h12 : w₁ ≠ w₂)
    (cover : ∀ v, v = u ∨ v = p ∨ v = q ∨ v = w₁ ∨ v = w₂)
    (ku : Γ.g.kind u = .target) (kp : Γ.g.kind p = .current gp) (kq : Γ.g.kind q = .current gq)
    (k₁ : Γ.g.kind w₁ = .qqg g₁) (k₂ : Γ.g.kind w₂ = .qqg g₂)
    (su : Γ.side u = true) (sp : Γ.side p = true) (sq : Γ.side q = false)
    (s12 : Γ.side w₁ = Γ.side w₂) (htgt : ∀ v, Γ.g.kind v = .target → v = u)
    (hcard : ∀ s, (Γ.targetLegs s).card = 1) {γ₁ γ₂ x₁ x₂ : Fin Γ.g.nH}
    (hγ₁ : Γ.g.vtx γ₁ = w₁) (fγ₁ : Γ.g.field γ₁ = .gluon) (hγ₂ : Γ.g.vtx γ₂ = w₂)
    (fγ₂ : Γ.g.field γ₂ = .gluon) (hγ : Γ.g.pair γ₁ = γ₂)
    (hx₁ : Γ.g.vtx x₁ = w₁) (hx₂ : Γ.g.vtx x₂ = w₂) (hx : Γ.g.pair x₁ = x₂)
    (xγ₁ : x₁ ≠ γ₁) (xγ₂ : x₂ ≠ γ₂) :
    ∃ f, Γ ∈ labellings (selfEnergyLeft f) ∨ Γ ∈ labellings (antiSelfEnergyLeft f) ∨
      Γ ∈ labellings (selfEnergyRight f) ∨ Γ ∈ labellings (antiSelfEnergyRight f) ∨
      Γ ∈ labellings (selfEnergyCutLeft f) ∨ Γ ∈ labellings (antiSelfEnergyCutLeft f) ∨
      Γ ∈ labellings (selfEnergyCutRight f) ∨ Γ ∈ labellings (antiSelfEnergyCutRight f) := by
  classical
  have hdual := hD.wf.dual
  have pinv : ∀ h, Γ.g.pair (Γ.g.pair h) = h := Γ.g.pair_invol
  have hx' : Γ.g.pair x₂ = x₁ := by rw [← hx, pinv]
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
  have cp := (GE.current_legs hD kp).1
  have cq := (GE.current_legs hD kq).1
  have h2 : ∀ v, v ≠ w₁ → v ≠ w₂ → (Γ.g.halfEdgesAt v).card = 2 := by
    intro v n1 n2
    rcases cover v with h | h | h | h | h <;> rw [h]
    exacts [cu, cp, cq, absurd h n1, absurd h n2]
  have hv : ∀ v, v ≠ u → (∃ g, Γ.g.kind v = .current g) ∨ ∃ g, Γ.g.kind v = .qqg g := by
    intro v hv
    rcases cover v with h | h | h | h | h <;> rw [h]
    exacts [absurd h hv, .inl ⟨_, kp⟩, .inl ⟨_, kq⟩, .inr ⟨_, k₁⟩, .inr ⟨_, k₂⟩]
  -- the far ends of the two legs of `u` lie on different sides
  have nbr : ∀ a b, Γ.g.vtx a = u → Γ.g.vtx b = u → a ≠ b →
      Γ.side (Γ.g.vtx (Γ.g.pair a)) ≠ Γ.side (Γ.g.vtx (Γ.g.pair b)) := by
    intro a b ha hb hab
    rcases hTu a ha with rfl | rfl <;> rcases hTu b hb with rfl | rfl
    · exact absurd rfl hab
    · rw [st₁, st₂]; decide
    · rw [st₁, st₂]; decide
    · exact absurd rfl hab
  have Lg : LegAdj Γ w₁ .gluon w₂ := ⟨γ₁, hγ₁, fγ₁, by rw [hγ, hγ₂]⟩
  have Lg' : LegAdj Γ w₂ .gluon w₁ := Lg.symm hdual
  have hV := five_bijective hup huq h1u.symm h2u.symm hpq h1p.symm h2p.symm h1q.symm h2q.symm
    h12 cover
  have cover' : ∀ v, v = u ∨ v = p ∨ v = q ∨ v = w₂ ∨ v = w₁ := fun v => by
    rcases cover v with h | h | h | h | h
    exacts [.inl h, .inr (.inl h), .inr (.inr (.inl h)), .inr (.inr (.inr (.inr h))),
      .inr (.inr (.inr (.inl h)))]
  have hV' := five_bijective hup huq h2u.symm h1u.symm hpq h2p.symm h1p.symm h2q.symm h1q.symm
    h12.symm cover'
  have hnH := nH_eq_twelve hV cu cp cq (GE.qqg_legs hD k₁).1 (GE.qqg_legs hD k₂).1
  have T₁ : Γ.g.kind w₁ = .current g₁ ∨ (Γ.g.kind w₁ = .qqg g₁ ∧
      ∃ γ, Γ.g.vtx γ = w₁ ∧ Γ.g.field γ = .gluon ∧ x₁ ≠ γ ∧ y₁ ≠ γ) :=
    .inr ⟨k₁, γ₁, hγ₁, fγ₁, xγ₁, yγ₁⟩
  have T₂ : Γ.g.kind w₂ = .current g₂ ∨ (Γ.g.kind w₂ = .qqg g₂ ∧
      ∃ γ, Γ.g.vtx γ = w₂ ∧ Γ.g.field γ = .gluon ∧ y₂ ≠ γ ∧ x₂ ≠ γ) :=
    .inr ⟨k₂, γ₂, hγ₂, fγ₂, yγ₂, xγ₂⟩
  obtain ⟨A, B, C, o, c₁, c₂, cv, hA, ho, hoy, hoc, hc₁, hc₂, hc, hcB, hB, hcy⟩ :=
    GE.selfEnergy_outer hD htgt cover hup huq hpq h1u h1p h1q h2u h2p h2q h12 h2 hW₁ hW₂ hγ₁ hx₁
      hy₁ hγ₂ hx₂ hy₂ yγ₁ yx₁ yγ₂ yx₂ hγ hx
  have pick : ∀ v, v ≠ w₁ → v ≠ w₂ → v = A ∨ v = B ∨ v = C := fun v n1 n2 => by
    rcases cv v with h | h | h | h | h
    exacts [.inl h, .inr (.inl h), .inr (.inr h), absurd h n1, absurd h n2]
  rcases pick u (Ne.symm h1u) (Ne.symm h2u) with rfl | rfl | rfl
  · -- `u = A`: the cycle `u → C → B → w₂ → w₁ → u`
    have e := nbr _ _ ho hA hoy
    rw [hoc, hc₁, pinv, hy₁] at e
    rcases pick p (Ne.symm h1p) (Ne.symm h2p) with rfl | rfl | rfl
    · exact absurd rfl hup
    · rcases pick q (Ne.symm h1q) (Ne.symm h2q) with rfl | rfl | rfl
      · exact absurd rfl huq
      · exact absurd rfl hpq
      · -- `C = q`, `B = p`: reversed, bubble on the left
        obtain ⟨φ, hφ, rfl, rfl, rfl, L0, L1, L2, L3, L4⟩ := GE.cycle_chain hD
          hc₁ hc₂ hc hcB hB hcy hy₂ hx₂ yx₂ hx₁ hy₁ yx₁.symm (.inl kq) (.inl kp) T₂ T₁
          rfl (pinv _) hx' (by rw [← hoc, pinv]; exact ho) hA
        have sw : Γ.side w₁ = true := by
          rw [sq] at e; revert e; cases Γ.side w₁ <;> simp
        exact GE.selfEnergy_finish hD (qa_dual hφ) hV hnH (huniq_of_chain hD hv cu hφ L0 L4) ku kp
          kq k₁ k₂ su sp sq sw (s12.symm.trans sw) Lg
          (.inl ⟨L4.symm hdual, L3.symm hdual, L2.symm hdual, L1.symm hdual, L0.symm hdual, rfl⟩)
    · rcases pick q (Ne.symm h1q) (Ne.symm h2q) with rfl | rfl | rfl
      · exact absurd rfl huq
      · -- `C = p`, `B = q`: bubble on the right
        obtain ⟨φ, hφ, rfl, rfl, rfl, L0, L1, L2, L3, L4⟩ := GE.cycle_chain hD
          hc₁ hc₂ hc hcB hB hcy hy₂ hx₂ yx₂ hx₁ hy₁ yx₁.symm (.inl kp) (.inl kq) T₂ T₁
          rfl (pinv _) hx' (by rw [← hoc, pinv]; exact ho) hA
        have sw : Γ.side w₁ = false := by
          rw [sp] at e; revert e; cases Γ.side w₁ <;> simp
        exact GE.selfEnergy_finish hD hφ hV hnH (huniq_of_chain hD hv cu hφ L0 L4) ku kp kq k₁ k₂
          su sp sq sw (s12.symm.trans sw) Lg (.inr (.inl ⟨L0, L1, L2, L3, L4, rfl⟩))
      · exact absurd rfl hpq
  · -- `u = B`: the cycle `u → w₂ → w₁ → A → C → u`
    have e := nbr _ _ hB hcB hcy.symm
    rw [pinv, pinv, hy₂, hc₂] at e
    rcases pick p (Ne.symm h1p) (Ne.symm h2p) with rfl | rfl | rfl
    · rcases pick q (Ne.symm h1q) (Ne.symm h2q) with rfl | rfl | rfl
      · exact absurd rfl hpq
      · exact absurd rfl huq
      · -- `A = p`, `C = q`: bubble on the left, `w₁ ↔ w₂`
        obtain ⟨φ, hφ, rfl, rfl, rfl, L0, L1, L2, L3, L4⟩ := GE.cycle_chain hD
          hy₂ hx₂ yx₂ hx₁ hy₁ yx₁.symm hA ho hoy.symm hc₁ hc₂ hc T₂ T₁ (.inl kp) (.inl kq)
          hx' rfl hoc hB hcB
        have sw : Γ.side w₂ = true := by
          rw [sq] at e; revert e; cases Γ.side w₂ <;> simp
        exact GE.selfEnergy_finish hD hφ hV' hnH (huniq_of_chain hD hv cu hφ L0 L4) ku kp kq k₂ k₁
          su sp sq sw (s12.trans sw) Lg' (.inl ⟨L0, L1, L2, L3, L4, rfl⟩)
    · exact absurd rfl hup
    · rcases pick q (Ne.symm h1q) (Ne.symm h2q) with rfl | rfl | rfl
      · -- `A = q`, `C = p`: reversed, bubble on the right, `w₁ ↔ w₂`
        obtain ⟨φ, hφ, rfl, rfl, rfl, L0, L1, L2, L3, L4⟩ := GE.cycle_chain hD
          hy₂ hx₂ yx₂ hx₁ hy₁ yx₁.symm hA ho hoy.symm hc₁ hc₂ hc T₂ T₁ (.inl kq) (.inl kp)
          hx' rfl hoc hB hcB
        have sw : Γ.side w₂ = false := by
          rw [sp] at e; revert e; cases Γ.side w₂ <;> simp
        exact GE.selfEnergy_finish hD (qa_dual hφ) hV' hnH (huniq_of_chain hD hv cu hφ L0 L4) ku
          kp kq k₂ k₁ su sp sq sw (s12.trans sw) Lg'
          (.inr (.inl ⟨L4.symm hdual, L3.symm hdual, L2.symm hdual, L1.symm hdual, L0.symm hdual,
            rfl⟩))
      · exact absurd rfl huq
      · exact absurd rfl hpq
  · -- `u = C`: the cycle `u → B → w₂ → w₁ → A → u`
    have ui : Γ.g.vtx (Γ.g.pair (Γ.g.pair c₂)) = u := by rw [pinv]; exact hc₂
    have uo : Γ.g.vtx (Γ.g.pair o) = u := by rw [hoc]; exact hc₁
    rcases pick p (Ne.symm h1p) (Ne.symm h2p) with rfl | rfl | rfl
    · rcases pick q (Ne.symm h1q) (Ne.symm h2q) with rfl | rfl | rfl
      · exact absurd rfl hpq
      · -- `A = p`, `B = q`: reversed, bubble between the currents
        obtain ⟨φ, hφ, rfl, rfl, rfl, L0, L1, L2, L3, L4⟩ := GE.cycle_chain hD
          hcB hB hcy hy₂ hx₂ yx₂ hx₁ hy₁ yx₁.symm hA ho hoy.symm (.inl kq) T₂ T₁ (.inl kp)
          (pinv _) hx' rfl ui uo
        exact GE.selfEnergy_finish hD (qa_dual hφ) hV hnH (huniq_of_chain hD hv cu hφ L0 L4) ku kp
          kq k₁ k₂ su sp sq rfl s12.symm Lg
          (.inr (.inr ⟨L4.symm hdual, L3.symm hdual, L2.symm hdual, L1.symm hdual,
            L0.symm hdual⟩))
      · exact absurd rfl huq
    · rcases pick q (Ne.symm h1q) (Ne.symm h2q) with rfl | rfl | rfl
      · -- `A = q`, `B = p`: bubble between the currents, `w₁ ↔ w₂`
        obtain ⟨φ, hφ, rfl, rfl, rfl, L0, L1, L2, L3, L4⟩ := GE.cycle_chain hD
          hcB hB hcy hy₂ hx₂ yx₂ hx₁ hy₁ yx₁.symm hA ho hoy.symm (.inl kp) T₂ T₁ (.inl kq)
          (pinv _) hx' rfl ui uo
        exact GE.selfEnergy_finish hD hφ hV' hnH (huniq_of_chain hD hv cu hφ L0 L4) ku kp kq k₂ k₁
          su sp sq rfl s12 Lg' (.inr (.inr ⟨L0, L1, L2, L3, L4⟩))
      · exact absurd rfl hpq
      · exact absurd rfl huq
    · exact absurd rfl hup

/-- **[R.15a.3.p3.h7w11] Self-energy entries at `k = 2`** (B62 (b), h4 (ii), as
[R.15a.3.p3.h7v]): a `Keep` graph in `disGraphs nf 2` without counterterm vertices with a
self-energy entry is a labelling of one of the 8 self-energy skeletons, the 4 cut-line ones
included (B68 (a)) ([R.15a.3.p3.h6x], [R.15a.3.p3.h6y3], [R.15a.3.p3.h6y8], [R.15a.3.p3.h6y5],
[R.15a.3.p3.h7w10]). -/
theorem GE.selfEnergy_classify {Γ : CutGraph nf} (hΓ : Γ ∈ disGraphs nf 2)
    (hct : ∀ v, (Γ.g.kind v).ctOrder = none) (hkeep : Keep Γ) (R : GE.MomentumRouting Γ)
    {e : GE.UVSub Γ} (he : e ∈ GE.uvSubsOf R) (hk : e.kind = .selfEnergy) :
    ∃ f, Γ ∈ labellings (selfEnergyLeft f) ∨ Γ ∈ labellings (antiSelfEnergyLeft f) ∨
      Γ ∈ labellings (selfEnergyRight f) ∨ Γ ∈ labellings (antiSelfEnergyRight f) ∨
      Γ ∈ labellings (selfEnergyCutLeft f) ∨ Γ ∈ labellings (antiSelfEnergyCutLeft f) ∨
      Γ ∈ labellings (selfEnergyCutRight f) ∨ Γ ∈ labellings (antiSelfEnergyCutRight f) := by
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
  obtain ⟨x₁, x₂, hx₁, hx₂, hx, xγ₁, xγ₂, l₁, -⟩ :=
    GE.selfEnergy_quarkLine hΓ hct hkeep R he hk h12 hw₁ hw₂ hall hγ₁ fγ₁ hγ₂ fγ₂
  have s12 := GE.uvSubsOf_loop_side_eq hD.wf R he l₁
  rw [hx₁, hx, hx₂] at s12
  have hcard := (GE.targetLegs_of_entry hΓ hct hkeep R he h12 hw₁ hw₂ hall).2
  exact GE.selfEnergy_classify_core hD R hup huq hpq h1u h1p h1q h2u h2p h2q h12 cover ku kp kq k₁
    k₂ su sp sq s12 htgt hcard hγ₁ fγ₁ hγ₂ fγ₂ hγ hx₁ hx₂ hx xγ₁ xγ₂

/-- **[R.15a.3.p3.h7w12] Classification of the `k = 2` entries** (B62 (b), h4 (ii), B68 (a)): a
`Keep` graph in `disGraphs nf 2` without counterterm vertices with a vertex or self-energy entry
is a labelling of one of the 12 `Keep` skeletons: the 4 vertex skeletons ([R.15a.3.p3.h7v]) or
the 8 self-energy skeletons, the 4 cut-line ones included ([R.15a.3.p3.h7w11]). -/
theorem GE.entry_classify {Γ : CutGraph nf} (hΓ : Γ ∈ disGraphs nf 2)
    (hct : ∀ v, (Γ.g.kind v).ctOrder = none) (hkeep : Keep Γ) (R : GE.MomentumRouting Γ)
    {e : GE.UVSub Γ} (he : e ∈ GE.uvSubsOf R)
    (hk : e.kind = .vertex ∨ e.kind = .selfEnergy) :
    ∃ f, (Γ ∈ labellings (vertexLeft f) ∨ Γ ∈ labellings (antiVertexLeft f) ∨
        Γ ∈ labellings (vertexRight f) ∨ Γ ∈ labellings (antiVertexRight f)) ∨
      (Γ ∈ labellings (selfEnergyLeft f) ∨ Γ ∈ labellings (antiSelfEnergyLeft f) ∨
        Γ ∈ labellings (selfEnergyRight f) ∨ Γ ∈ labellings (antiSelfEnergyRight f) ∨
        Γ ∈ labellings (selfEnergyCutLeft f) ∨ Γ ∈ labellings (antiSelfEnergyCutLeft f) ∨
        Γ ∈ labellings (selfEnergyCutRight f) ∨ Γ ∈ labellings (antiSelfEnergyCutRight f)) := by
  rcases hk with hk | hk
  · obtain ⟨f, h⟩ := GE.vertex_classify hΓ hct hkeep R he hk
    exact ⟨f, .inl h⟩
  · obtain ⟨f, h⟩ := GE.selfEnergy_classify hΓ hct hkeep R he hk
    exact ⟨f, .inr h⟩

end DISFact.CtGraphs
