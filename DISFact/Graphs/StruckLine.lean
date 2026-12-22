import DISFact.Graphs.GraphExpr

/-!
# On-shell insertions on the struck line: basic lemmas (B93 (A), B94-2)

The definitions are in `GraphExpr.lean` ([GE.11g], [GE.E27q]–[GE.E27s], [GE.14r], [GE.15r]); the design is
in `NOTES/design-struck-line.md`.
-/

namespace DISFact

open Filter MeasureTheory Topology

namespace GE

variable {nf : ℕ} {Γ : CutGraph nf}

/-- **[GE.12r]** Setting a term's own rules changes nothing. -/
theorem Term.withRes_self (t : Term Γ) : t.withRes t.res = t := rfl

/-- **[GE.E27q]** No struck line outside `gPower = 2`. -/
theorem struckLines_of_gPower_ne (t : Term Γ) (h : Γ.g.gPower ≠ 2) : struckLines t = [] := by
  simp [struckLines, h]

/-- **[GE.E27r]** No residue term of a counterterm outside `gPower = 2`. -/
theorem struckCt_of_gPower_ne (t : Term Γ) (h : Γ.g.gPower ≠ 2) : struckCt t = none := by
  simp [struckCt, struckLines_of_gPower_ne t h]

/-- **[GE.E27s]** No residue term of a self-energy outside `gPower = 2`. -/
theorem struckSE_of_gPower_ne (t : Term Γ) (h : Γ.g.gPower ≠ 2) : struckSE t = none := by
  simp [struckSE, struckLines_of_gPower_ne t h]

/-- **[GE.E27r]** The residue term changes only the rules `res`. -/
theorem struckCt_eq_withRes {t t' : Term Γ} (h : struckCt t = some t') :
    ∃ r, t' = t.withRes r := by
  unfold struckCt at h
  split at h
  · dsimp only at h
    split_ifs at h
    exact ⟨_, (Option.some.inj h).symm⟩
  · cases h

/-- **[GE.E27s]** The residue term changes only the rules `res`. -/
theorem struckSE_eq_withRes {t t' : Term Γ} (h : struckSE t = some t') :
    ∃ r, t' = t.withRes r := by
  unfold struckSE at h
  split at h
  · dsimp only at h
    split at h
    · exact ⟨_, (Option.some.inj h).symm⟩
    · cases h
  · cases h

/-- **[GE.E27r]** Without a counterterm vertex there is no residue term of a counterterm. -/
theorem struckCt_of_hasCt_eq_false (t : Term Γ) (h : hasCt (Γ := Γ) = false) :
    struckCt t = none := by
  have hv : ∀ v, (match Γ.g.kind v with | .ctQuark _ _ => true | _ => false) = false := by
    intro v
    have hv := List.any_eq_false.mp h v (List.mem_finRange v)
    cases hk : Γ.g.kind v <;> simp_all [VertexKind.ctOrder]
  unfold struckCt
  split
  · dsimp only
    split_ifs with hh
    · exfalso
      simp only [Bool.or_eq_true, Bool.and_eq_true] at hh
      rcases hh with ⟨-, h1⟩ | ⟨-, h1⟩ <;> exact Bool.noConfusion ((hv _).symm.trans h1)
    · rfl
  · rfl

/-- **[GE.E27r]** No residue term of a counterterm if no `ctQuark` vertex joins two quark lines off the
target. -/
theorem struckCt_eq_none_of_forall (t : Term Γ)
    (h : ∀ c u : Fin Γ.g.nH, Γ.g.kind (Γ.g.vtx (Γ.g.pair c)) ≠ .target →
      Γ.g.kind (Γ.g.vtx (Γ.g.pair u)) ≠ .target → (∀ f, Γ.g.field c ≠ .antiquark f) →
      (∀ f, Γ.g.field u ≠ .antiquark f) →
      Γ.g.kind (Γ.g.vtx u) ≠ .target → Γ.g.vtx c = Γ.g.vtx (Γ.g.pair u) →
      ∀ f j, Γ.g.kind (Γ.g.vtx c) ≠ .ctQuark f j) :
    struckCt t = none := by
  have hq : ∀ x : Fin Γ.g.nH, (match Γ.g.field x with | .quark _ => true | _ => false) = true →
      ∀ f, Γ.g.field x ≠ .antiquark f := by
    intro x hx f he
    rw [he] at hx
    cases hx
  have hmem : ∀ c u, (c, u) ∈ struckLines t →
      (Γ.g.kind (Γ.g.vtx (Γ.g.pair c)) ≠ .target ∧ (∀ f, Γ.g.field c ≠ .antiquark f) ∧
        Γ.g.kind (Γ.g.vtx c) ≠ .target) ∧
      Γ.g.kind (Γ.g.vtx (Γ.g.pair u)) ≠ .target ∧ (∀ f, Γ.g.field u ≠ .antiquark f) ∧
        Γ.g.kind (Γ.g.vtx u) ≠ .target := by
    intro c u hm
    unfold struckLines at hm
    dsimp only at hm
    split_ifs at hm
    · simp only [List.mem_flatMap, List.mem_filter, List.mem_map, Bool.and_eq_true,
        Bool.not_eq_true', Bool.or_eq_false_iff, beq_eq_false_iff_ne, Prod.mk.injEq] at hm
      obtain ⟨c', ⟨⟨-, hc, hc', h1⟩, -⟩, u', ⟨⟨-, hu, hu', h2⟩, -⟩, rfl, rfl⟩ := hm
      exact ⟨⟨h1, hq _ hc, hc'⟩, h2, hq _ hu, hu'⟩
    · cases hm
  unfold struckCt
  split
  · rename_i c u hs
    obtain ⟨⟨h1, h1f, h1t⟩, h2, h2f, h2t⟩ := hmem c u (by simp [hs])
    dsimp only
    split_ifs with hh
    · exfalso
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hh
      rcases hh with ⟨e, hk⟩ | ⟨e, hk⟩
      · split at hk
        · exact h c u h1 h2 h1f h2f h2t e _ _ (by assumption)
        · cases hk
      · split at hk
        · exact h u c h2 h1 h2f h1f h1t e _ _ (by assumption)
        · cases hk
    · rfl
  · rfl

/-- **[GE.14r]** Without a residue term the 4-d value of an on-shell insertion is `0`. -/
theorem struckEval_of_none (t : Term Γ) (h : struckSE t = none) : struckEval t = 0 := by
  funext ℓ
  simp [struckEval, h]

/-- **[GE.14r]** The 4-d value of an on-shell insertion is `0` on a counterterm graph. -/
theorem struckEval_of_hasCt (t : Term Γ) (h : hasCt (Γ := Γ) = true) : struckEval t = 0 := by
  funext ℓ
  simp [struckEval, h]

/-- **[GE.15r]** Without a residue term the dim-reg value of an on-shell insertion is `0`. -/
theorem struckValueD_of_none (t : Term Γ) (h : struckCt t = none) (ε : ℂ) :
    struckValueD t ε = 0 := by
  simp [struckValueD, h]

/-- **[GE.14r]** The 4-d value of an on-shell insertion vanishes if the subtracted value of every
residue term does. -/
theorem struckEval_eq_zero_of_inner (t : Term Γ)
    (h : t.kin.pdf = none → ∀ r ℓ,
      limUnder (𝓝[>] (0 : ℝ)) (fun η : ℝ => termEvalAt (t.withRes r) ℓ η) -
        ((t.withRes r).uvSub.map fun u => uvSubtractionRay (uvRayInput (t.withRes r) u.loop ℓ)
          (uvBarInput (t.withRes r) u.loop ℓ) (t.withRes r).kin.μ (ℓ u.loop).2).sum = 0) :
    struckEval t = 0 := by
  funext ℓ
  simp only [struckEval, Pi.zero_apply]
  split_ifs with hc
  · rfl
  · have hp : t.kin.pdf = none := by
      simp only [Bool.or_eq_true, Option.isSome_iff_ne_none, not_or, ne_eq, not_not] at hc
      exact hc.1.1.2
    split
    · rfl
    · rename_i t' ht'
      obtain ⟨r, rfl⟩ := struckSE_eq_withRes ht'
      rw [h hp r ℓ, mul_zero]

/-- **[GE.15r]** The dim-reg value of an on-shell insertion vanishes if the reduced integrand
[GE.E29] vanishes for every choice of residue rules. -/
theorem struckValueD_eq_zero_of_termEvalDAt (t : Term Γ) (h : ∀ r ℓ η (ε : ℂ),
    termEvalDAt (t.withRes r) false 0 0 ℓ η ε = 0) (ε : ℂ) : struckValueD t ε = 0 := by
  unfold struckValueD
  split_ifs
  · rfl
  · split
    · rfl
    · rename_i t' ht'
      obtain ⟨r, rfl⟩ := struckCt_eq_withRes ht'
      have hz : limUnder (𝓝[>] (0 : ℝ)) (fun _ : ℝ => (0 : ℂ)) = 0 :=
        tendsto_const_nhds.limUnder_eq
      split <;> simp [h, hz]

/-- **[GE.15r]** The dim-reg value of an on-shell insertion vanishes if the `d`-dimensional
pre-integrand [GE.E26] vanishes for every choice of residue rules. -/
theorem struckValueD_eq_zero_of_preIntegrandD (t : Term Γ)
    (h0 : ∀ r H η d, preIntegrandD (t.withRes r) H η d = 0) (ε : ℂ) : struckValueD t ε = 0 :=
  struckValueD_eq_zero_of_termEvalDAt t (fun r ℓ η ε => by
    simp only [termEvalDAt, h0, mul_zero, LF.minusValue_zero]) ε

end GE

end DISFact
