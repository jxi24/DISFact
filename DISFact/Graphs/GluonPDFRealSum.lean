import DISFact.Graphs.GluonPDFNumerator

namespace DISFact.GluonPDF.RealInput

open Classical

variable {nf : ℕ} {Γ : CutGraph nf} (a : RealInput Γ)

/-- **[G.38]** Vanishing of the explicit double-contact numerator follows
after applying the external density, separately in each color assignment. -/
theorem double_zero (p : DoublePorts Γ) : a.doubleNumerator p = 0 := by
  simp [doubleNumerator, doubleTensor_zero]

/-- **[G.38]** For either placement the Wilson plus index gives zero
already in the physical polarization sum. -/
theorem mixed_zero (p : MixedPorts Γ) : a.mixedNumerator p = 0 := by
  simp [mixedNumerator, mixedTensor_zero]

/-- **[G.38]** Select the ordinary contact numerators for a gluon target.
The caller retains the linear, virtual and unclassified terms in rest.
This is an integrand, before the phase-space integral and residue. -/
noncomputable def numerator (rest : ℂ) : ℂ :=
  if partonicTreeLegs Γ .gluon then
    if hd : Γ.g.gluonContacts.card = 2 ∧ Nonempty (DoublePorts Γ) then
      a.doubleNumerator (Classical.choice hd.2)
    else if hm : Γ.g.gluonContacts.card = 1 ∧ Nonempty (MixedPorts Γ) then
      a.mixedNumerator (Classical.choice hm.2)
    else rest
  else 0

/-- **[G.38]** Choose the weight at a witnessed Wilson path. The contact
cancellation below holds even if a different witness opens the slots. -/
noncomputable def selectedMixed : List (MixedSample Γ) :=
  if h : Nonempty (MixedPorts Γ) then a.mixedSamples (Classical.choice h) else []

/-- **[G.38]** The unmarked term is shared by all sampled colors. -/
theorem selected_unmarked (s : MixedSample Γ) (hs : s ∈ a.selectedMixed) :
    ∀ h, s.term.gnum h ≠ .kGluon := by
  unfold selectedMixed at hs
  split at hs
  · unfold mixedSamples at hs
    obtain ⟨σ, _, rfl⟩ := List.mem_map.mp hs
    exact a.unmarked
  · simp at hs

/-- **[G.38]** The single-contact expansion premise for the explicitly
routed integrand. It is independent of the choice of port witness. -/
theorem numerator_mixed (rest : ℂ) (hc : Γ.g.gluonContacts.card = 1)
    (p : MixedPorts Γ) :
    a.numerator rest = (a.selectedMixed.map fun s => s.value p).sum := by
  have hn : Nonempty (MixedPorts Γ) := ⟨p⟩
  have zero : a.numerator rest = 0 := by
    simp [numerator, hc, hn, mixed_zero]
  rw [zero]
  have eq (xs : List (MixedSample Γ)) (h : ∀ s ∈ xs, ∀ i, s.term.gnum i ≠ .kGluon) :
      (xs.map fun s => s.value p).sum = 0 := by
    induction xs with
    | nil => rfl
    | cons s xs ih =>
      have hs := h s (by simp)
      have ht := ih (fun b hb => h b (by simp [hb]))
      have hv : s.value p = 0 := by
        unfold MixedSample.value
        rw [mixed_terms_zero _ _ _ _ _ _ _ _ _ _ _ p.cut (hs _) (hs _), mul_zero]
      simp [hv, ht]
  exact (eq _ a.selected_unmarked).symm

/-- **[G.38]** Discharge the double-contact expansion premise using
the actual target signature and the measured coupling power. -/
theorem numerator_double (rest : ℂ) (hc : Γ.g.gluonContacts.card = 2)
    (legs : partonicTreeLegs Γ .gluon) (p : DoublePorts Γ) :
    a.numerator rest = (a.doubleSamples.map fun s => s.value p).sum := by
  rw [← a.double_expand p]
  have hn : Nonempty (DoublePorts Γ) := ⟨p⟩
  simp [numerator, hc, legs, hn, double_zero]

/-- **[G.38]** Both reductions for the ordinary real gluon-target
integrand with no expansion hypotheses. The linear and unresolved
single-contact terms retain their original graph weights. -/
theorem real_sum (nf : ℕ) (inputs : ∀ G : CutGraph nf, RealInput G)
    (rest : CutGraph nf → ℂ) :
    let f := fun G => (inputs G).numerator (rest G)
    (∑ G ∈ gluonPDFGraphs nf 2, f G) =
      (∑ G ∈ pdfGraphs nf .gluon 2, f G) +
      (∑ G ∈ ((gluonPDFGraphs nf 2).filter (fun G => G.g.gluonContacts.card = 1)).filter
        (fun G => ¬Nonempty (MixedPorts G)), f G) := by
  intro f
  rw [sum_order_two nf f (fun G => (inputs G).doubleSamples)
    (fun G _ hc legs p => (inputs G).numerator_double (rest G) hc legs p)]
  rw [sum_single_contacts nf f (fun G => (inputs G).selectedMixed)
    (fun G _ hc p => (inputs G).numerator_mixed (rest G) hc p)]
  have he (G : CutGraph nf) :
      ordinaryMixed (inputs G).selectedMixed ↔ Nonempty (MixedPorts G) := by
    constructor
    · rintro ⟨p, _⟩
      exact ⟨p⟩
    · rintro ⟨p⟩
      exact ⟨p, fun s hs => ⟨(inputs G).selected_unmarked s hs _,
        (inputs G).selected_unmarked s hs _⟩⟩
  simp only [he]
  apply add_eq_left.mpr
  refine Finset.sum_eq_zero fun G hG => ?_
  have no := (Finset.mem_filter.mp hG).2
  have hn : ¬ partonicTreeLegs G .gluon := by
    intro legs
    apply no
    refine ⟨legs, ?_⟩
    intro p s hs
    unfold doubleSamples at hs
    obtain ⟨σ, _, rfl⟩ := List.mem_map.mp hs
    exact ⟨(inputs G).unmarked _, (inputs G).unmarked _⟩
  simp [f, numerator, hn]

end DISFact.GluonPDF.RealInput
