import DISFact.Graphs.GluonPDFSum

namespace DISFact.GluonPDF

open _root_.DISFact.GE

variable {nf : ℕ} {Γ : CutGraph nf}

/-- **[G.38]** Pure-glue color assignments. Propagators preserve their
adjoint index, and the linear field strength identifies its two indices.
No identification is made between different slots at a contact. -/
noncomputable def adjointAssignments (Γ : CutGraph nf) :
    Finset (Fin Γ.g.nH → Model.SM.Adj) :=
  open Classical in Finset.univ.filter fun σ =>
    (∀ h, σ (Γ.g.pair h) = σ h) ∧
    ∀ h k, Γ.g.vtx h = Γ.g.vtx k → Γ.g.kind (Γ.g.vtx h) = .pdfOp .gluon →
      ¬ Γ.g.IsGluonContact (Γ.g.vtx h) → σ h = σ k

/-- **[G.38]** Kinematics for one transverse component of the ordinary
real cut. The measurement Jacobian and external residue are separate. -/
structure RealInput (Γ : CutGraph nf) where
  term : Term Γ
  split : HardSplit Γ
  η : ℝ
  g : ℝ
  d : ℂ
  plus : ℝ
  z : ℝ
  unmarked : ∀ h, term.gnum h ≠ .kGluon

/-- **[G.38]** Q-D2 labelled graph weight, before the cut phase space. -/
noncomputable def graphWeight (Γ : CutGraph nf) : ℂ :=
  1 / ((Nat.factorial Γ.g.nV : ℂ) * (Nat.factorial Γ.g.nH : ℂ))

namespace RealInput

variable (a : RealInput Γ)

/-- **[G.38]** Direct double-contact color sum with Q7 transverse target
density. The physical cut carries the negative shared metric. -/
noncomputable def doubleNumerator (p : DoublePorts Γ) : ℂ :=
  ∑ σ ∈ adjointAssignments Γ, graphWeight Γ *
    (if σ p.s.b = σ p.r.b then (8 * (a.d - 2))⁻¹ *
      targetTransverse (fun x y u v => unmarkedCut (fun i j k l =>
        p.s.openCut a.g σ x y i j * p.r.openCut a.g σ u v k l)) else 0)

/-- **[G.38]** Enumerate the density and cut contractions. The two callbacks
are unreachable for ordinary cuts and the collinear target density. -/
noncomputable def doubleSamples : List (DoubleSample Γ) :=
  (adjointAssignments Γ).toList.map fun σ =>
    ⟨a.term, a.split, a.η, a.g, σ, fun _ _ => 0, a.d, fun _ => 0, graphWeight Γ⟩

/-- **[G.38]** Match the direct color sum to the production cut list and
target density before using any vanishing of the contact tensor. -/
theorem double_expand (p : DoublePorts Γ) :
    a.doubleNumerator p = (a.doubleSamples.map fun s => s.value p).sum := by
  unfold doubleNumerator doubleSamples
  rw [List.map_map, Finset.sum_map_toList]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp only [Function.comp_apply, DoubleSample.value]
  rw [ordinary_terms a.term a.split a.η p.s.c p.cut (a.unmarked _) (a.unmarked _)]
  rw [density_contract]
  · simp [contractTerms]
  · simp [densityVectors, densityPlus_end, wilsonDir, PartonicEval.momentum]
  · simp [densityVectors, densityPlus_end, wilsonDir, PartonicEval.momentum]

/-- **[G.38]** The mixed external gluon is transverse, so the contact
receives (0,1) and the linear endpoint contributes its signed derivative.
The emitted gluon carries (1−z)P⁺ along the future ray. -/
noncomputable def mixedWeight (p : MixedPorts Γ) (σ : Fin Γ.g.nH → Model.SM.Adj) : ℂ :=
  let left := Γ.side (Γ.g.vtx p.near)
  if σ p.s.b = σ p.near then
    graphWeight Γ * (8 * (a.d - 2))⁻¹ *
      Model.SM.eikonalProp left ((1 - a.z) * a.plus) a.η *
      ((if left then -Complex.I else Complex.I) * a.plus)
  else 0

/-- **[G.38]** Direct mixed numerator in the collinear transverse basis. -/
noncomputable def mixedNumerator (p : MixedPorts Γ) : ℂ :=
  ∑ σ ∈ adjointAssignments Γ, a.mixedWeight p σ *
    unmarkedCut (p.s.mixedTensor a.g σ p.near p.far 0 1)

/-- **[G.38]** The mixed sample list for a certified outward Wilson path. -/
noncomputable def mixedSamples (p : MixedPorts Γ) : List (MixedSample Γ) :=
  (adjointAssignments Γ).toList.map fun σ =>
    ⟨a.term, a.split, a.η, a.g, σ, fun _ _ => 0, 0, 1, a.mixedWeight p σ⟩

/-- **[G.38]** Match the mixed numerator to [GE.E23a] term by term. -/
theorem mixed_expand (p : MixedPorts Γ) :
    a.mixedNumerator p = ((a.mixedSamples p).map fun s => s.value p).sum := by
  unfold mixedNumerator mixedSamples
  rw [List.map_map, Finset.sum_map_toList]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp only [Function.comp_apply, MixedSample.value]
  rw [ordinary_terms a.term a.split a.η p.s.c p.cut (a.unmarked _) (a.unmarked _)]
  simp [contractTerms]

end RealInput
end DISFact.GluonPDF
