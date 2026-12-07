import DISFact.Graphs.GraphExpr

/-!
# Counterterm graphs in [GE.15]: sanity lemmas

The `hasCt` branch of [GE.15d] `termEvalDBare` evaluates a counterterm graph with unit
counterterm coefficients in the chain ([GE.E24i]) and multiplies by their product [GE.E14r],
with the bare-coupling factor `μ^{ε (gPower − 2 Σ j_v)}` ([GE.E14s]). These lemmas check that
nothing changes on graphs without counterterm vertices, and that a graph with a single
counterterm vertex of order `j` carries exactly its coefficient and `μ^{ε (gPower − 2j)}`.
-/

namespace DISFact

namespace GE

variable {nf : ℕ} {Γ : CutGraph nf}

/-- **[GE.15j]** Without counterterm vertices every vertex has `ctOrder = none`. -/
theorem ctOrder_eq_none_of_hasCt (h : hasCt (Γ := Γ) = false) (v : Fin Γ.g.nV) :
    (Γ.g.kind v).ctOrder = none := by
  unfold hasCt at h
  rw [List.any_eq_false] at h
  simpa using h v (List.mem_finRange v)

/-- **[GE.15k]** Without counterterm vertices the counterterm coefficient [GE.E14r] is `1` and
the total counterterm order [GE.E14s] is `0`, so [GE.15d] takes the factor `μ^{ε · gPower}` of
[GE.15] unchanged. -/
theorem ctCoeff_mul_couplingFactor_of_hasCt (t : Term Γ) (h : hasCt (Γ := Γ) = false) (ε : ℂ) :
    ctCoeff t ε * FR.couplingFactor t.kin.μ ε (Γ.g.gPower - 2 * ctOrderSum (Γ := Γ)) =
      FR.couplingFactor t.kin.μ ε Γ.g.gPower := by
  have h1 : ctCoeff t ε = 1 := by
    unfold ctCoeff
    exact Finset.prod_eq_one fun v _ => by rw [ctOrder_eq_none_of_hasCt h v]
  have h0 : ctOrderSum (Γ := Γ) = 0 := by
    unfold ctOrderSum
    exact Finset.sum_eq_zero fun v _ => by rw [ctOrder_eq_none_of_hasCt h v]; rfl
  rw [h1, h0, one_mul, Nat.mul_zero, Nat.sub_zero]

/-- **[GE.15l] A single counterterm vertex.** If `v₀` is the only counterterm vertex, of order
`j`, then the counterterm coefficient [GE.E14r] is `kin.ct (kind v₀) ε` (e.g. `δ₂` for
`ctQuark f 1`, Q-H1) and the total counterterm order [GE.E14s] is `j`, so the bare-coupling
factor of [GE.15d] is `μ^{ε (gPower − 2j)}`. -/
theorem ctCoeff_single (t : Term Γ) (v₀ : Fin Γ.g.nV) {j : ℕ}
    (h₀ : (Γ.g.kind v₀).ctOrder = some j)
    (hv : ∀ v, v ≠ v₀ → (Γ.g.kind v).ctOrder = none) (ε : ℂ) :
    ctCoeff t ε = t.kin.ct (Γ.g.kind v₀) ε ∧ ctOrderSum (Γ := Γ) = j := by
  constructor
  · unfold ctCoeff
    rw [Finset.prod_eq_single v₀ (fun v _ hne => by rw [hv v hne])
      (fun h => absurd (Finset.mem_univ v₀) h), h₀]
  · unfold ctOrderSum
    rw [Finset.sum_eq_single v₀ (fun v _ hne => by rw [hv v hne]; rfl)
      (fun h => absurd (Finset.mem_univ v₀) h), h₀]
    rfl

end GE

end DISFact
