import DISFact.Graphs.FusionWilson

/-!
# [GE.E32f1] D1 cancellation in the full Wilson assignment sum

At one target gluon incident to the Wilson line, exchange the covariant
indices 0 and 3. The target factor is invariant under this exchange by
the slot form of D1. The Wilson contraction changes sign. The other
target index, all colours and the assignment filter are unchanged.

The application to the staged PDF numerator assumes that the selected
Wilson slot factors out of the word and the rest is invariant. This is
a local condition on each assignment, before the target or colour sum.
-/

namespace DISFact.GE

variable {nf : ℕ} {Γ : CutGraph nf}

/-- **[GE.E32f1]** Transpose the two longitudinal basis labels. -/
private def flipWilsonIndex : Fin 4 → Fin 4 := ![3, 1, 2, 0]

/-- **[GE.E32f1]** The transposition squares to the identity. -/
private theorem flipWilsonIndex_twice : ∀ i, flipWilsonIndex (flipWilsonIndex i) = i := by
  decide

/-- **[GE.E32f1]** Swap the two longitudinal indices of a gluon only. -/
private def flipWilsonSpin : (f : FieldKind nf) → f.spinIdx → f.spinIdx
  | .gluon => flipWilsonIndex
  | _ => id

/-- **[GE.E32f1]** Exchange the longitudinal labels at a selected half-edge,
keeping its colour and every label at every other half-edge. -/
def flipWilson (h : Fin Γ.g.nH) (σ : Assign Γ) : Assign Γ :=
  fun e => (if e = h then flipWilsonSpin (Γ.g.field e) (σ e).1 else (σ e).1, (σ e).2)

/-- **[GE.E32f1]** The reindexing is its own inverse. -/
theorem flipWilson_twice (h : Fin Γ.g.nH) (σ : Assign Γ) :
    flipWilson h (flipWilson h σ) = σ := by
  have twice (f : FieldKind nf) (a : f.spinIdx) :
      flipWilsonSpin f (flipWilsonSpin f a) = a := by
    cases f with
    | gluon => exact flipWilsonIndex_twice a
    | _ => rfl
  funext e
  by_cases he : e = h <;> simp [flipWilson, he, twice]

/-- **[GE.E32f1]** The colour factor does not read the changed spin. -/
theorem colorFactorD_flipWilson (t : Term Γ) (h : Fin Γ.g.nH) (σ : Assign Γ) :
    colorFactorD t (flipWilson h σ) = colorFactorD t σ := by
  rfl

/-- **[GE.E32f1]** The longitudinal exchange negates the Wilson slot,
including at the two fixed transverse indices where it vanishes. -/
theorem fusionWilsonSlot_flip (h : Fin Γ.g.nH) (hg : Γ.g.field h = .gluon)
    (σ : Assign Γ) :
    fusionWilsonSlot (spin4 (Γ.g.field h) (flipWilson h σ h).1) =
      -fusionWilsonSlot (spin4 (Γ.g.field h) (σ h).1) := by
  have flip (i : Fin 4) : fusionWilsonSlot (flipWilsonIndex i) = -fusionWilsonSlot i := by
    fin_cases i <;>
      simp [flipWilsonIndex, fusionWilsonSlot, ndotLine, DiracModel4.g, Chain.basisSlot,
        cvec, wilsonDir, LC.toMink, DiracModel4.η, div_eq_mul_inv]
  have aux (f : FieldKind nf) (hf : f = .gluon) (a : f.spinIdx) :
      fusionWilsonSlot (spin4 f (flipWilsonSpin f a)) = -fusionWilsonSlot (spin4 f a) := by
    subst f
    exact flip a
  simp only [flipWilson, ↓reduceIte]
  exact aux _ hg (σ h).1

/-- **[GE.E32f1]** D1 at one target gluon cancels the entire filtered
assignment sum when the hard factor contains a Wilson slot there and
its remaining factors are invariant under the exchange. -/
theorem fusionSum_wilson_zero (t : Term Γ) (H : HardSplit Γ) (v : Fin Γ.g.nV)
    (h : Fin Γ.g.nH) (hg : Γ.g.field h = .gluon) (ht : Γ.g.kind (Γ.g.vtx h) = .target)
    (F G : Assign Γ → ℂ)
    (d1 : ∀ σ, tgtSpinOnly σ →
      targetFactor t (flipWilson h σ) H.loops v = targetFactor t σ H.loops v)
    (factor : ∀ σ, tgtSpinOnly σ →
      F σ = fusionWilsonSlot (spin4 (Γ.g.field h) (σ h).1) * G σ)
    (rest : ∀ σ, tgtSpinOnly σ → G (flipWilson h σ) = G σ) :
    fusionSum t H v F = 0 := by
  have keep (σ : Assign Γ) (hs : tgtSpinOnly σ) : tgtSpinOnly (flipWilson h σ) := by
    intro e he
    have ne : e ≠ h := by rintro rfl; exact he ht
    simp only [flipWilson, ne, ↓reduceIte]
    exact hs e he
  let S := Finset.univ.filter (fun σ : Assign Γ => tgtSpinOnly σ)
  have mem (σ : Assign Γ) (hs : σ ∈ S) : flipWilson h σ ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, keep σ (Finset.mem_filter.mp hs).2⟩
  unfold fusionSum
  apply mul_eq_zero_of_right
  apply CharZero.eq_neg_self_iff.mp
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_bij' (fun σ _ => flipWilson h σ) (fun σ _ => flipWilson h σ)
    mem mem (fun σ _ => flipWilson_twice h σ) (fun σ _ => flipWilson_twice h σ) ?_
  intro σ hσ
  have hs := (Finset.mem_filter.mp hσ).2
  rw [colorFactorD_flipWilson, d1 σ hs, factor σ hs, factor _ (keep σ hs),
    fusionWilsonSlot_flip h hg, rest σ hs, neg_mul, mul_neg, neg_neg]

/-- **[GE.E32f1]** Word multiplying the target and colour factors in
`pdfWilsonPre`, including each eikonal vertex exactly once. -/
noncomputable def pdfWilsonWord (t : Term Γ) (H : HardSplit Γ) (η : ℝ) (d s : ℂ)
    (path : List (Fin Γ.g.nH)) (σ : Assign Γ) : ℂ :=
  let ws := (List.finRange Γ.g.nV).filter fun w => Γ.g.kind w == .eikonalG
  let ch := fusionSlots σ
  let word := chainLineD t.factorTerm H η .metric path ch
  (ws.map (eikVertexD ch)).prod * (flatMatD H d (fmul word (pdfJunction s))).trace

/-- **[GE.E32f1]** An accepted Wilson term with the local D1 and Wilson
factorization properties has value `some 0`, distinct from rejection. -/
theorem pdfWilsonPre_zero (t : Term Γ) (H : HardSplit Γ) (η : ℝ) (d : ℂ)
    {b : Parton nf} {ξ : ℝ} {s : ℂ} {v : Fin Γ.g.nV} {path : List (Fin Γ.g.nH)}
    (pdf : t.kin.pdf = some (b, ξ)) (sgn : pdfFusionSign b = some s)
    (bare : t.pairProj = []) (target : fusionTarget Γ = some v)
    (walk : pdfWilsonPath Γ b = some path)
    (h : Fin Γ.g.nH) (hg : Γ.g.field h = .gluon) (hv : Γ.g.vtx h = v)
    (ht : Γ.g.kind v = .target) (G : Assign Γ → ℂ)
    (d1 : ∀ σ, tgtSpinOnly σ →
      targetFactor t (flipWilson h σ) H.loops v = targetFactor t σ H.loops v)
    (factor : ∀ σ, tgtSpinOnly σ → pdfWilsonWord t H η d s path σ =
      fusionWilsonSlot (spin4 (Γ.g.field h) (σ h).1) * G σ)
    (rest : ∀ σ, tgtSpinOnly σ → G (flipWilson h σ) = G σ) :
    pdfWilsonPre t H η d = some 0 := by
  have hz := fusionSum_wilson_zero t H v h hg (by rw [hv, ht]) (pdfWilsonWord t H η d s path) G d1 factor rest
  simp [pdfWilsonPre, pdf, sgn, bare, target, walk, guard, -mul_eq_zero]
  change eikLinesD t.factorTerm H η * fusionSum t H v (pdfWilsonWord t H η d s path) = 0
  rw [hz, mul_zero]

end DISFact.GE
