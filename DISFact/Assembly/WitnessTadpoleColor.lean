import DISFact.Graphs.LowOrderBubbleColor

/-!
# Order-two witness graphs: the colour sum of a tadpole vanishes [P5.V.d2]

Step (a') of the order-two quark case of the witness `dimReg` clause (B77 (C), B61 Resume),
four-dimensional half: at a three-gluon or ghost vertex `u` whose legs are one line to the rest of
the graph and one self-loop, the colour sum is `f^{abb} = 0`.

* `structConst_eq_zero_of_mem_pair`: `f^{abc} = 0` when `a, b, c` take at most two values.
* `vertexFactor_eq_zero_of_two_colours`: the [GE.E9] factor of a `ggg` / ghost vertex vanishes at
  every index assignment whose colour labels at `u` take at most two values.
* `lineFactor_eq_zero_of_adj`: a gluon / ghost line [GE.E10] carries the adjoint `δ`.
* `preIntegrand_eq_zero_of_selfLoop`: the pre-integrand [GE.E13] of a term whose graph has such a
  self-loop (not replaced by a pair projection) vanishes identically.
-/

namespace DISFact

namespace GE

variable {nf : ℕ} {Γ : CutGraph nf}

/-- **[P5.V.d2]** The structure constants vanish when two labels agree. -/
theorem structConst_eq_zero_of_eq {a b c : Model.SM.Adj} (h : a = b ∨ b = c ∨ a = c) :
    SU3.su3.structConst a b c = 0 := by
  have hz : ∀ a c : Model.SM.Adj, SU3.su3.structConst a a c = 0 := fun a c => by
    have := SU3.su3.structConst_swap a a c
    linear_combination (1 / 2 : ℂ) * this
  rcases h with rfl | rfl | rfl
  · exact hz a c
  · rw [SU3.su3.structConst_cyclic]; exact hz b a
  · rw [SU3.su3.structConst_cyclic, SU3.su3.structConst_cyclic]; exact hz a b

/-- **[P5.V.d2]** The structure constants vanish when the three labels take at most two values
(pigeonhole). -/
theorem structConst_eq_zero_of_mem_pair {a b c c₁ c₂ : Model.SM.Adj}
    (ha : a = c₁ ∨ a = c₂) (hb : b = c₁ ∨ b = c₂) (hc : c = c₁ ∨ c = c₂) :
    SU3.su3.structConst a b c = 0 := by
  apply structConst_eq_zero_of_eq
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;> simp

/-- **[P5.V.d2]** The vertex factor [GE.E9] of a three-gluon or ghost vertex vanishes at an index
assignment whose adjoint labels on the half-edges at the vertex take at most two values: the
rule is `∝ f^{a₀a₁a₂}` ([N.V.V_36], [N.V.V_35]). Every slot is assumed to be filled. -/
theorem vertexFactor_eq_zero_of_two_colours (t : Term Γ) (σ : Assign Γ) (ℓ : FullLoop Γ)
    (ρL ρR : Fin 4) (u : Fin Γ.g.nV) (hu : Γ.g.kind u = .ggg ∨ Γ.g.kind u = .ghost)
    (hsome : ∀ i < 3, ∃ k,
      slotHE Γ u ((Model.SM.slotKinds (Γ.g.kind u)).getD []) i = some k)
    (c₁ c₂ : Model.SM.Adj)
    (hcol : ∀ k, Γ.g.vtx k = u → adjOf (Γ.g.field k) (σ k).2 = c₁ ∨
      adjOf (Γ.g.field k) (σ k).2 = c₂) :
    vertexFactor t σ ℓ ρL ρR u = 0 := by
  obtain ⟨k₀, e₀⟩ := hsome 0 (by norm_num)
  obtain ⟨k₁, e₁⟩ := hsome 1 (by norm_num)
  obtain ⟨k₂, e₂⟩ := hsome 2 (by norm_num)
  have hf : SU3.su3.structConst (adjOf (Γ.g.field k₀) (σ k₀).2) (adjOf (Γ.g.field k₁) (σ k₁).2)
      (adjOf (Γ.g.field k₂) (σ k₂).2) = 0 :=
    structConst_eq_zero_of_mem_pair (hcol _ (slotHE_spec e₀).1) (hcol _ (slotHE_spec e₁).1)
      (hcol _ (slotHE_spec e₂).1)
  have hp : isPdfOp u = false := by rcases hu with hu | hu <;> simp [isPdfOp, hu]
  rcases hu with hu | hu <;> rw [hu] at e₀ e₁ e₂ <;>
    simp only [Model.SM.slotKinds, Option.getD_some] at e₀ e₁ e₂ <;>
    simp [vertexFactor, hu, hp, Model.SM.slotKinds, Model.SM.lineRule, Model.SM.bosonRule,
      Model.SM.V_36, Model.SM.V_35, e₀, e₁, e₂, hf]

/-- **[P5.V.d2]** The adjoint colour `δ` of a gluon or ghost line [GE.E10]. -/
theorem lineFactor_eq_zero_of_adj (t : Term Γ) (σ : Assign Γ) (ℓ : FullLoop Γ) (η : ℝ)
    {k : Fin Γ.g.nH}
    (hk : Γ.g.field k = .gluon ∨ Γ.g.field k = .ghost ∨ Γ.g.field k = .antighost)
    (hne : adjOf (Γ.g.field k) (σ k).2 ≠ adjOf (Γ.g.field (Γ.g.pair k)) (σ (Γ.g.pair k)).2) :
    lineFactor t σ ℓ η k = 0 := by
  unfold lineFactor
  rcases hk with hk | hk | hk <;> split <;> simp_all

/-- **[P5.V.d2] The colour sum of a tadpole vanishes:** if a three-gluon or ghost vertex `u` has
its half-edges among a self-loop `k, pair k` and one more half-edge `g`, every slot of its rule is
filled, and the self-loop is not replaced by a pair projection, then the four-dimensional
pre-integrand [GE.E13] of the term is `0` (`f^{abb} = 0`: the line's `δ` and [N.V.V_36] /
[N.V.V_35]). -/
theorem preIntegrand_eq_zero_of_selfLoop (hwf : Γ.g.WellFormed) (t : Term Γ) (u : Fin Γ.g.nV)
    (hu : Γ.g.kind u = .ggg ∨ Γ.g.kind u = .ghost)
    (hsome : ∀ i < 3, ∃ k,
      slotHE Γ u ((Model.SM.slotKinds (Γ.g.kind u)).getD []) i = some k)
    (k g : Fin Γ.g.nH) (hk : Γ.g.vtx k = u) (hpk : Γ.g.vtx (Γ.g.pair k) = u)
    (hall : ∀ h, Γ.g.vtx h = u → h = k ∨ h = Γ.g.pair k ∨ h = g)
    (hkf : Γ.g.field k = .gluon ∨ Γ.g.field k = .ghost ∨ Γ.g.field k = .antighost)
    (hpe : k ∉ pairEdges t.factorTerm ∧ Γ.g.pair k ∉ pairEdges t.factorTerm)
    (L : FullLoop Γ) (η : ℝ) : preIntegrand t L η = 0 := by
  have hpkf : Γ.g.field (Γ.g.pair k) = .gluon ∨ Γ.g.field (Γ.g.pair k) = .ghost ∨
      Γ.g.field (Γ.g.pair k) = .antighost := by
    rw [hwf.dual]
    rcases hkf with e | e | e <;> simp [e, FieldKind.dual]
  have hV : ∀ (σ : Assign Γ) (ρL ρR : Fin 4),
      (∏ v, vertexFactor t.factorTerm σ L ρL ρR v) *
        (∏ h ∈ Finset.univ.filter (fun h : Fin Γ.g.nH =>
          h < Γ.g.pair h ∧ h ∉ pairEdges t.factorTerm), lineFactor t.factorTerm σ L η h) = 0 := by
    intro σ ρL ρR
    by_cases hc : adjOf (Γ.g.field k) (σ k).2 =
        adjOf (Γ.g.field (Γ.g.pair k)) (σ (Γ.g.pair k)).2
    · refine mul_eq_zero_of_left (Finset.prod_eq_zero (Finset.mem_univ u) ?_) _
      refine vertexFactor_eq_zero_of_two_colours _ σ L ρL ρR u hu hsome
        (adjOf (Γ.g.field k) (σ k).2) (adjOf (Γ.g.field g) (σ g).2) fun h hh => ?_
      rcases hall h hh with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inl hc.symm
      · exact Or.inr rfl
    · refine mul_eq_zero_of_right _ ?_
      have hne : k ≠ Γ.g.pair k := fun e => hwf.no_external k e.symm
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · refine Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, hpe.1⟩) ?_
        exact lineFactor_eq_zero_of_adj _ σ L η hkf hc
      · refine Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          by rw [Γ.g.pair_invol]; exact hlt, hpe.2⟩) ?_
        refine lineFactor_eq_zero_of_adj _ σ L η hpkf ?_
        rw [Γ.g.pair_invol]
        exact Ne.symm hc
  unfold preIntegrand
  dsimp only
  split <;> simp [hV]

end GE

end DISFact
