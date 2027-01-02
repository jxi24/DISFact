import DISFact.Graphs.FusionStaged

/-!
# [GE.E26h] D2 projection for a single gluon pair

The target stores covariant components. The covariant transverse slot
after projection is Aᵢ + kⁱ A⁺ / K. Its sign relative to the contravariant
component cancels between the two slots. Keep the hard indices independent.
-/

namespace DISFact.GE

/-- **[GE.E26h]** Coefficient of target slot a in the projected slot i. -/
noncomputable def fusionWeight (k : LC) (i : Fin 2) (a : Fin 4) : ℂ :=
  (if a = i.succ.castSucc then 1 else 0) +
    (k.perp i : ℂ) / k.plus *
      ((if a = 0 then 1 else 0) - (if a = 3 then 1 else 0)) / (Real.sqrt 2 : ℂ)

/-- **[GE.E26h]** The two longitudinal components enter through A⁺. -/
theorem fusionWeight_apply (k : LC) (i : Fin 2) (A : Fin 4 → ℂ) :
    ∑ a, fusionWeight k i a * A a =
      A i.succ.castSucc + (k.perp i : ℂ) / k.plus * ((A 0 - A 3) / (Real.sqrt 2 : ℂ)) := by
  fin_cases i <;> norm_num [Fin.sum_univ_four, fusionWeight, Fin.castSucc, Fin.succ] <;> ring

/-- **[GE.E26h]** A pure momentum vanishes in either projected slot. -/
theorem fusionWeight_momentum (k : LC) (hk : 0 < k.plus) (i : Fin 2) :
    ∑ a, fusionWeight k i a * cvec k a = 0 := by
  have hp : (cvec k 0 - cvec k 3) / (Real.sqrt 2 : ℂ) = k.plus := by
    have h := congrArg LC.plus (LC.ofMink_toMink k)
    change (k.toMink 0 + k.toMink 3) / Real.sqrt 2 = k.plus at h
    simp [cvec, DiracModel4.η, sub_eq_add_neg, ← Complex.ofReal_add, ← Complex.ofReal_div, h]
  have ht : cvec k i.succ.castSucc = -(k.perp i : ℂ) := by
    fin_cases i <;> simp [cvec, LC.toMink, DiracModel4.η, Fin.castSucc, Fin.succ]
  rw [fusionWeight_apply, hp, ht, div_mul_cancel₀ _ (by exact_mod_cast hk.ne')]
  ring

/-- **[GE.E26h]** D2 in contravariant Cartesian components. The two
mixed terms use different entries of the ordered target tensor. -/
theorem fusionWeight_D2 (k : LC) (i j : Fin 2) (M : Fin 4 → Fin 4 → ℂ) :
    let x := i.succ.castSucc
    let y := j.succ.castSucc
    let p := (k.perp i : ℂ) / k.plus
    let q := (k.perp j : ℂ) / k.plus
    let r := (Real.sqrt 2 : ℂ)
    (∑ a, fusionWeight k i a * ∑ b, fusionWeight k j b *
      (DiracModel4.η a * DiracModel4.η b * M a b)) =
      M x y - p * ((M 0 y + M 3 y) / r) - q * ((M x 0 + M x 3) / r) +
        p * q * ((M 0 0 + M 0 3 + M 3 0 + M 3 3) / r / r) := by
  have ht (u : Fin 2) : DiracModel4.η u.succ.castSucc = -1 := by
    fin_cases u <;> rfl
  simp only [fusionWeight_apply, ht]
  norm_num [DiracModel4.η, Fin.castSucc, Fin.succ]
  ring

/-- **[GE.E26h]** D1 eliminates the two longitudinal corrections separately,
including for a nonsymmetric ordered pair. -/
theorem fusionWeight_D1 (k : LC) (i j : Fin 2) (M : Fin 4 → Fin 4 → ℂ)
    (left : ∀ b, M 0 b = M 3 b) (right : ∀ a, M a 0 = M a 3) :
    (∑ a, fusionWeight k i a * ∑ b, fusionWeight k j b * M a b) =
      M i.succ.castSucc j.succ.castSucc := by
  simp_rw [fusionWeight_apply, right, sub_self, zero_div, mul_zero, add_zero]
  simp [left]

/-- **[GE.E26h]** The D2 hard tensor at fixed target indices. There is no
polarization average here. -/
noncomputable def fusionHardPair (k : LC) (F : Fin 2 → Fin 2 → ℂ) (a b : Fin 4) : ℂ :=
  ∑ i, ∑ j, fusionWeight k i a * fusionWeight k j b * F i j

/-- **[GE.E26h]** Contracting the full ordered pair under D1 gives all
four transverse entries, including the two off-diagonal entries. -/
theorem fusionHardPair_D1 (k : LC) (F : Fin 2 → Fin 2 → ℂ) (M : Fin 4 → Fin 4 → ℂ)
    (left : ∀ b, M 0 b = M 3 b) (right : ∀ a, M a 0 = M a 3) :
    (∑ a, ∑ b, M a b * fusionHardPair k F a b) =
      ∑ i, ∑ j, M i.succ.castSucc j.succ.castSucc * F i j := by
  conv_rhs =>
    enter [2, i, 2, j]
    rw [← fusionWeight_D1 k i j M left right]
  simp only [fusionHardPair, Finset.mul_sum, Finset.sum_mul]
  simp only [Fin.sum_univ_two, Fin.sum_univ_four]
  ring

variable {nf : ℕ} {Γ : CutGraph nf}

/-- **[GE.E26h]** One gluon pair on the two target ends in left-right order.
Erasing the marker only for cycle discovery retains the substitutions in
the term used for the hard and target factors. -/
noncomputable def fusionProjectedChain (t : Term Γ) :
    Option (Fin Γ.g.nV × List (Fin Γ.g.nH) × Fin Γ.g.nH × Fin Γ.g.nH) := do
  let [.gluon l r] := t.pairProj | none
  let (v, hs) ← fusionChain { t with pairProj := [] }
  guard (targetFactorEdges t v == [l, r])
  return (v, hs, l, r)

/-- **[GE.E26h]** Staged D2 numerator for the target-only region. Read
the transverse momentum at the left target end before hard projection.
The hard word keeps the projected vertex and propagator substitutions. -/
noncomputable def preIntegrandFusD2 (t : Term Γ) (H : HardSplit Γ) (η : ℝ) (d : ℂ) :
    Option ℂ := do
  let (v, hs, l, r) ← fusionProjectedChain t
  let k := t.vertexMom l H.loops
  guard (0 < k.plus)
  let u := t.factorTerm
  let ab := photonSplit d u.kin.projectorP u.kin.q u.kin.Q u.kin.i
  return (1 / (4 * Real.pi : ℂ)) * fusionSum t H v fun σ =>
    let hard := fun i j : Fin 2 =>
      let ch := (tgtGluonReps (Γ := Γ)).map (tgtGluonEntry fun h =>
        if h = l then i.succ.castSucc else j.succ.castSucc)
      let tr := fusionTraceWith u H η d hs ch
      (-ab.1) * tr .metric + ab.2 * tr .momenta
    fusionHardPair k hard (spin4 (Γ.g.field l) (σ l).1) (spin4 (Γ.g.field r) (σ r).1)

/-- **[GE.E26h]** The exact branch and the D2 branch cannot both contribute. -/
theorem fusionProjected_disjoint (t : Term Γ) (H : HardSplit Γ) (η : ℝ) (d : ℂ) :
    preIntegrandFus t H η d = none ∨ preIntegrandFusD2 t H η d = none := by
  cases hp : t.pairProj with
  | nil => right; simp [preIntegrandFusD2, fusionProjectedChain, hp]
  | cons p ps => left; simp [preIntegrandFus, fusionChain, hp, guard]

end DISFact.GE
