import DISFact.Graphs.GluonPDFTopology

namespace DISFact.GluonPDF

open _root_.DISFact.GE

variable {nf : ℕ} {Γ : CutGraph nf}

/-- **[G.38]** One fixed color and transverse component of a double-contact
integrand. The weight holds the factors independent of the exposed indices. -/
structure DoubleSample (Γ : CutGraph nf) where
  term : Term Γ
  split : HardSplit Γ
  regulator : ℝ
  coupling : ℝ
  color : Fin Γ.g.nH → Fin (3 ^ 2 - 1)
  other : GEnd → GEnd → ℂ
  dimension : ℂ
  fallback : GEnd → ℂ
  weight : ℂ

/-- **[G.38]** Apply the actual cut and external density to the labelled slots. -/
noncomputable def DoubleSample.value (a : DoubleSample Γ) (p : DoublePorts Γ) : ℂ :=
  let F := fun x y u v => contractTerms a.other (fun i j k l =>
    p.s.openCut a.coupling a.color x y i j * p.r.openCut a.coupling a.color u v k l)
    (gluonTermsD a.term a.split a.regulator p.s.c)
  a.weight * contractTerms (densityVectors a.fallback F) F
    (PartonicEval.gluonDensity a.dimension (a.color p.s.b) (a.color p.r.b))

/-- **[G.38]** Only the two ends of the cut joining the contacts need to
be unmarked. Marks on unrelated lines are unrestricted. -/
def DoubleSample.ordinary (a : DoubleSample Γ) (p : DoublePorts Γ) : Prop :=
  a.term.gnum p.s.c ≠ .kGluon ∧ a.term.gnum p.r.c ≠ .kGluon

/-- **[G.38]** The ordinary double-contact integrand vanishes before any
integration or limit, for arbitrary remaining scalar factors. -/
theorem DoubleSample.value_zero (a : DoubleSample Γ) (p : DoublePorts Γ)
    (h : a.ordinary p) : a.value p = 0 := by
  exact (congrArg (a.weight * ·) (double_density_zero a.term a.split a.regulator
    a.coupling a.color a.other p.s p.r p.paired p.cut h.1 h.2 a.dimension
    a.fallback)).trans (mul_zero _)

/-- **[G.38]** A gluon target with no K marks at the paired contact slots
in any term of its finite color and polarization sum. -/
def ordinaryTarget (samples : List (DoubleSample Γ)) : Prop :=
  partonicTreeLegs Γ .gluon ∧ ∀ p : DoublePorts Γ, ∀ a ∈ samples, a.ordinary p

open Classical in
/-- **[G.38]** Remove precisely the ordinary two-contact gluon-target sector
of the order-two integrand sum. The matching premise identifies the actual
integrand with its tensor expansion. No vanishing premise is required.
All single contacts, other targets and marked double contacts are retained. -/
theorem sum_order_two (nf : ℕ) (f : CutGraph nf → ℂ)
    (samples : ∀ Γ : CutGraph nf, List (DoubleSample Γ))
    (expand : ∀ Γ ∈ gluonPDFGraphs nf 2, Γ.g.gluonContacts.card = 2 →
      partonicTreeLegs Γ .gluon → ∀ p : DoublePorts Γ,
      f Γ = ((samples Γ).map fun a => a.value p).sum) :
    (∑ Γ ∈ gluonPDFGraphs nf 2, f Γ) =
      (∑ Γ ∈ pdfGraphs nf .gluon 2, f Γ) +
      (∑ Γ ∈ (gluonPDFGraphs nf 2).filter (fun Γ => Γ.g.gluonContacts.card = 1), f Γ) +
      (∑ Γ ∈ ((gluonPDFGraphs nf 2).filter (fun Γ => Γ.g.gluonContacts.card = 2)).filter
        (fun Γ => ¬ordinaryTarget (samples Γ)), f Γ) := by
  rw [sum_gluonPDFGraphs, Finset.sum_filter (p := fun Γ => ¬ordinaryTarget (samples Γ))]
  congr 1
  refine Finset.sum_congr rfl fun Γ hΓ => ?_
  by_cases ho : ordinaryTarget (samples Γ)
  · obtain ⟨hm, hc⟩ := Finset.mem_filter.mp hΓ
    have data := hm
    simp only [gluonPDFGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at data
    obtain ⟨p⟩ := double_ports data.1 data.2 hc ho.1
    rw [ite_eq_right (not_not.mpr ho), expand Γ hm hc ho.1 p]
    have aux (xs : List (DoubleSample Γ)) (hs : ∀ a ∈ xs, a.ordinary p) :
        (xs.map fun a => a.value p).sum = 0 := by
      induction xs with
      | nil => rfl
      | cons a xs ih =>
        have ha := hs a (by simp)
        have ht := ih (fun b hb => hs b (by simp [hb]))
        simp [a.value_zero p ha, ht]
    exact aux _ (ho.2 p)
  · rw [ite_eq_left ho]

/-- **[G.38]** A contact connected across the physical cut to a Wilson
emission on the outward step from the opposite gluon operator. -/
structure MixedPorts (Γ : CutGraph nf) where
  vertex : Fin Γ.g.nV
  contact : Γ.g.IsGluonContact vertex
  s : ContactSlots Γ vertex
  target : Γ.g.kind (Γ.g.vtx (Γ.g.pair s.b)) = .target
  near : Fin Γ.g.nH
  far : Fin Γ.g.nH
  root : Γ.g.kind (Γ.g.vtx near) = .pdfOp .gluon
  step : Γ.WilsonStep near far
  stop : Γ.IsCutEikonal far
  emission : Γ.g.vtx (Γ.g.pair s.c) = Γ.g.vtx far
  cut : Canon.isCut Γ s.c = true

/-- **[G.38]** Both example placements have the required Wilson routing. -/
theorem mixed_ports_examples : Nonempty (MixedPorts mixed) ∧ Nonempty (MixedPorts reflected) := by
  constructor
  · exact ⟨⟨1, (mixed_slots 1).mpr rfl, ⟨2, 3, 4, by decide, rfl, rfl, rfl⟩,
      rfl, 6, 9, rfl, mixed_route.1, mixed_route.2.1, rfl, by decide⟩⟩
  · exact ⟨⟨1, (mixed_slots 1).mpr rfl, ⟨2, 3, 4, by decide, rfl, rfl, rfl⟩,
      rfl, 6, 9, rfl, reflected_route.1, reflected_route.2.1, rfl, by decide⟩⟩

/-- **[G.38]** Inputs to the mixed cut with all factors independent of
the cut polarization collected in the weight. -/
structure MixedSample (Γ : CutGraph nf) where
  term : Term Γ
  split : HardSplit Γ
  regulator : ℝ
  coupling : ℝ
  color : Fin Γ.g.nH → Fin (3 ^ 2 - 1)
  other : GEnd → GEnd → ℂ
  plus : ℂ
  transverse : ℂ
  weight : ℂ

/-- **[G.38]** Mixed integrand term at certified slots. -/
noncomputable def MixedSample.value (a : MixedSample Γ) (p : MixedPorts Γ) : ℂ :=
  a.weight * contractTerms a.other
    (p.s.mixedTensor a.coupling a.color p.near p.far a.plus a.transverse)
    (gluonTermsD a.term a.split a.regulator p.s.c)

/-- **[G.38]** A mixed topology must be witnessed even for an empty sum.
Both ends of the physical gluon must be unmarked in every sample. -/
def ordinaryMixed (xs : List (MixedSample Γ)) : Prop :=
  ∃ p : MixedPorts Γ, ∀ a ∈ xs,
    a.term.gnum p.s.c ≠ .kGluon ∧ a.term.gnum (Γ.g.pair p.s.c) ≠ .kGluon

open Classical in
/-- **[G.38]** Remove the certified ordinary mixed placements from the
single-contact sum in sum_order_two. Other cubic vertices, virtual lines
and marked cuts are retained. -/
theorem sum_single_contacts (nf : ℕ) (f : CutGraph nf → ℂ)
    (samples : ∀ Γ : CutGraph nf, List (MixedSample Γ))
    (expand : ∀ Γ ∈ gluonPDFGraphs nf 2, Γ.g.gluonContacts.card = 1 →
      ∀ p : MixedPorts Γ, f Γ = ((samples Γ).map fun a => a.value p).sum) :
    (∑ Γ ∈ (gluonPDFGraphs nf 2).filter (fun Γ => Γ.g.gluonContacts.card = 1), f Γ) =
    (∑ Γ ∈ ((gluonPDFGraphs nf 2).filter (fun Γ => Γ.g.gluonContacts.card = 1)).filter
      (fun Γ => ¬ordinaryMixed (samples Γ)), f Γ) := by
  rw [Finset.sum_filter (p := fun Γ => ¬ordinaryMixed (samples Γ))]
  refine Finset.sum_congr rfl fun Γ hΓ => ?_
  by_cases ho : ordinaryMixed (samples Γ)
  · rw [ite_eq_right (not_not.mpr ho)]
    obtain ⟨p, hp⟩ := ho
    obtain ⟨hm, hc⟩ := Finset.mem_filter.mp hΓ
    rw [expand Γ hm hc p]
    have aux (xs : List (MixedSample Γ)) (hs : ∀ a ∈ xs,
        a.term.gnum p.s.c ≠ .kGluon ∧ a.term.gnum (Γ.g.pair p.s.c) ≠ .kGluon) :
        (xs.map fun a => a.value p).sum = 0 := by
      induction xs with
      | nil => rfl
      | cons a xs ih =>
        have ha := hs a (by simp)
        have ht := ih (fun b hb => hs b (by simp [hb]))
        have hz : a.value p = 0 := by
          unfold MixedSample.value
          rw [mixed_terms_zero _ _ _ _ _ _ _ _ _ _ _ p.cut ha.1 ha.2, mul_zero]
        simp [hz, ht]
    exact aux _ hp
  · rw [ite_eq_left ho]

end DISFact.GluonPDF
