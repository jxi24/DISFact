import DISFact.Graphs.FusionStaged

/-!
# [GE.E32f1] PDF fusion with target gluons on the Wilson line

At order two a Wilson attachment replaces one quark-gluon vertex.
Keep these terms separate from the ladder, including on diagnostic
targets without the D1 restriction.
-/

namespace DISFact.GE

variable {nf : ℕ} {Γ : CutGraph nf}

/-- **[GE.E32f1]** One or two Wilson attachments leave respectively two
or one fermion lines between the two operators. All remaining vertices
are on the path or the Wilson line, or are the target. -/
def pdfWilsonPath (Γ : CutGraph nf) (b : Parton nf) : Option (List (Fin Γ.g.nH)) :=
  pdfPairPath true Γ b

/-- **[GE.E32f1]** Staged Wilson terms with the same target slots as the
ladder. Each target entry has unit coefficient. Each Wilson vertex is
included once, separately from its propagators. -/
noncomputable def pdfWilsonPre (t : Term Γ) (H : HardSplit Γ) (η : ℝ) (d : ℂ) :
    Option ℂ := do
  let (b, _) ← t.kin.pdf
  let s ← pdfFusionSign b
  guard t.pairProj.isEmpty
  let v ← fusionTarget Γ
  let path ← pdfWilsonPath Γ b
  let u := t.factorTerm
  let ws := (List.finRange Γ.g.nV).filter fun w => Γ.g.kind w == .eikonalG
  return eikLinesD u H η * fusionSum t H v fun σ =>
    let ch := fusionSlots σ
    let word := chainLineD u H η .metric path ch
    (ws.map (eikVertexD ch)).prod * (flatMatD H d (fmul word (pdfJunction s))).trace

/-- **[GE.E32f1]** Wilson contraction on the single basis atom supplied
by a target gluon entry [GE.E24m]. -/
noncomputable def fusionWilsonSlot (a : Fin 4) : ℂ :=
  ndotLine [(1, [Chain.Atom.vec (Chain.basisSlot a)])]

/-- **[GE.E32f1]** Only the plus component survives on a Wilson end. -/
theorem fusionWilsonSlot_sum (A : Fin 4 → ℂ) :
    ∑ a, A a * fusionWilsonSlot a = (A 0 - A 3) / (Real.sqrt 2 : ℂ) := by
  simp [Fin.sum_univ_four, fusionWilsonSlot, ndotLine, DiracModel4.g,
    Chain.basisSlot, cvec, wilsonDir, LC.toMink, DiracModel4.η, div_eq_mul_inv]
  ring

/-- **[GE.E32f1]** D1 kills the left Wilson end for any remaining
right-slot factor, including a second Wilson end. -/
theorem fusionWilson_left (M : Fin 4 → Fin 4 → ℂ) (F : Fin 4 → ℂ)
    (left : ∀ b, M 0 b = M 3 b) :
    (∑ a, ∑ b, M a b * fusionWilsonSlot a * F b) = 0 := by
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, fusionWilsonSlot_sum, left]
  simp

/-- **[GE.E32f1]** The right Wilson end uses the independent D1
condition on the other slot. No symmetry of the pair is needed. -/
theorem fusionWilson_right (M : Fin 4 → Fin 4 → ℂ) (F : Fin 4 → ℂ)
    (right : ∀ a, M a 0 = M a 3) :
    (∑ a, ∑ b, M a b * fusionWilsonSlot b * F a) = 0 := by
  simp_rw [← Finset.sum_mul, fusionWilsonSlot_sum, right]
  simp

/-- **[GE.E32f1]** The two path selectors never overlap, for any labelling. -/
theorem pdfPairPath_disjoint {nf : ℕ} (Γ : CutGraph nf) (b : Parton nf) :
    pdfFusionPath Γ b = none ∨ pdfWilsonPath Γ b = none := by
  let ws := (List.finRange Γ.g.nV).filter fun v => Γ.g.kind v == .eikonalG
  cases hw : ws.isEmpty
  · left
    unfold ws at hw
    simp [pdfFusionPath, pdfPairPath, hw, guard]
  · right
    unfold ws at hw
    simp [pdfWilsonPath, pdfPairPath, hw, guard]

end DISFact.GE
