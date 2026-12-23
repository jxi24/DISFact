import DISFact.Graphs.GluonPDFContraction
import DISFact.Graphs.Model.SM

namespace DISFact.GluonPDF

/-- **[G.21]** Left contact, right linear operator and right Wilson emission.
Target edges are 0–2 and 1–5. Gluon 3–7 and Wilson line 4–9 cross the cut. -/
abbrev mixed : CutGraph 0 where
  g :=
    { nV := 4
      nH := 10
      kind := ![.target, .pdfOp .gluon, .pdfOp .gluon, .eikonalG]
      vtx := ![0, 0, 1, 1, 1, 2, 2, 3, 3, 3]
      pair := ![2, 5, 0, 7, 9, 1, 8, 3, 6, 4]
      pair_invol := by decide
      field := ![.gluon, .gluon, .gluon, .gluon, .eikonal, .gluon,
        .eikonal, .gluon, .eikonal, .eikonal] }
  side := ![true, true, false, false]

/-- **[G.21b]** The operator segment enters at 8 and leaves at 9 toward
the cut. This fixes the matrix order of the adjoint Wilson generator. -/
theorem mixed_route : mixed.WilsonStep 6 9 ∧ mixed.IsCutEikonal 9 ∧
    mixed.g.pair 6 = 8 ∧ mixed.IsCut 7 := by
  unfold CutGraph.WilsonStep CutGraph.IsCutEikonal CutGraph.IsCut
  decide

/-- **[G.7]** Only the left endpoint is nonlinear. -/
theorem mixed_slots : ∀ v, mixed.g.IsGluonContact v ↔ v = 1 := by
  unfold FGraph.IsGluonContact
  decide

/-- **[G.21]** Every vertex reaches the target without the cut Wilson
line, including the emission via the uncut operator segment. -/
theorem mixed_valid : mixed.IsGluonPDF := by
  refine ⟨⟨by decide, by decide, by decide, ?_, ?_, ?_⟩, ?_, ?_, by decide,
    by decide, ?_, by decide, ?_, ?_,
    CutGraph.noTargetLegCorrection_of_forall _ fun v hv => by
      fin_cases v <;> simp [CutGraph.LegVertexOK, mixed] at hv⟩
  · intro v s hs
    by_cases hv : v = 1
    · exact Or.inl ((mixed_slots v).mpr hv)
    have h : ∀ u, u ≠ 0 → u ≠ 1 → (mixed.g.kind u).signature =
        some ((mixed.g.halfEdgesAt u).val.map mixed.g.field) := by decide
    by_cases hz : v = 0
    · subst v
      change none = some s at hs
      contradiction
    exact Or.inr (Or.inl (Option.some.inj ((h v hz hv).symm.trans hs)))
  · intro v j hj
    have hn : ∀ u, (mixed.g.kind u).ctOrder = none := by decide
    rw [hn] at hj
    contradiction
  · intro v w
    let E := fun a b => ∃ h, mixed.g.vtx h = a ∧ mixed.g.vtx (mixed.g.pair h) = b
    have h : ∀ a b, E a b ∨ ∃ k, E a k ∧ E k b := by unfold E; decide
    rcases h v w with h | ⟨k, h, h'⟩
    · exact .single h
    · exact .tail (.single h) h'
  · unfold CutGraph.verticesOfKind
    decide
  · exact ⟨1, 2, by decide, rfl, rfl, rfl, rfl, by decide⟩
  · intro h _
    cases mixed.g.field h <;> simp [CutGraph.cutSpeciesOK]
  · intro v t ht
    have target : ∀ u, mixed.g.kind u = .target → u = 0 := by decide
    have ht0 := target t ht
    subst t
    have casesV : ∀ u : Fin 4, u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 := by decide
    rcases casesV v with rfl | rfl | rfl | rfl
    · exact .refl
    · exact .single ⟨2, rfl, rfl, by unfold CutGraph.IsCutEikonal CutGraph.IsCut; decide⟩
    · exact .single ⟨5, rfl, rfl, by unfold CutGraph.IsCutEikonal CutGraph.IsCut; decide⟩
    · exact .tail (b := 2)
        (.single ⟨8, rfl, rfl, by unfold CutGraph.IsCutEikonal CutGraph.IsCut; decide⟩)
        ⟨5, rfl, rfl, by unfold CutGraph.IsCutEikonal CutGraph.IsCut; decide⟩
  · intro h hh
    have e : ∀ i, mixed.g.field i = .eikonal → i = 4 ∨ i = 6 ∨ i = 8 ∨ i = 9 := by decide
    rcases e h hh with rfl | rfl | rfl | rfl
    · exact ⟨4, 4, 4, rfl, rfl, .refl, Or.inl rfl, .refl,
        by unfold CutGraph.IsCutEikonal CutGraph.IsCut; decide⟩
    · exact ⟨6, 6, 9, rfl, rfl, .refl, Or.inl rfl, .single mixed_route.1, mixed_route.2.1⟩
    · exact ⟨6, 6, 9, rfl, rfl, .refl, Or.inr rfl, .single mixed_route.1, mixed_route.2.1⟩
    · exact ⟨6, 9, 9, rfl, rfl, .single mixed_route.1, Or.inl rfl, .refl, mixed_route.2.1⟩

/-- **[G.26]** One contact and one Wilson emission give order two. -/
theorem mixed_order_two : mixed ∈ gluonPDFGraphs 0 2 := by
  have hc : mixed.g.gluonContacts = {1} := by
    ext v
    simp only [FGraph.gluonContacts, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton]
    exact mixed_slots v
  simp only [gluonPDFGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  refine ⟨mixed_valid, ?_⟩
  rw [FGraph.gluonPower, hc, Finset.card_singleton]
  decide

/-- **[G.38]** Color flow on the mixed graph. The linear endpoint identifies
the target color d with the incoming Wilson segment. -/
def mixedColors (a c b d : Fin (3 ^ 2 - 1)) : Fin 10 → Fin (3 ^ 2 - 1) :=
  ![b, d, b, c, a, d, d, c, d, a]

/-- **[G.38]** Local mixed product for one transverse component. The input
np is the absorbed plus momentum on segment 6–8. The right derivative
phase is explicit. No propagator denominator is attached to cut edge 4–9. -/
noncomputable def mixedFactor (g np δ : ℝ) (phase kPlus kT : ℂ)
    (P T : Fin 10 → ℂ) (color : Fin 10 → Fin (3 ^ 2 - 1)) : ℂ :=
  (contactValue (Γ := mixed) g color P T ((mixed_slots 1).mpr rfl) *
    wilsonEmission (mixed.side (mixed.g.vtx 7)) g (color 7) (color 9)
      (color (mixed.g.pair 6)) (P 7)) *
    (Model.SM.eikonalProp (mixed.side (mixed.g.vtx 6)) np δ *
      (phase * star (kPlus * T 5 - P 5 * kT)))

/-- **[G.38]** The mixed contraction uses the right-side Q7 propagator
and the adjoint Casimir, with both target colors left open. -/
theorem mixedFactor_sum (g np δ : ℝ) (phase kPlus kT : ℂ)
    (P T : Fin 10 → ℂ) (b d : Fin (3 ^ 2 - 1)) :
    (∑ a, ∑ c, mixedFactor g np δ phase kPlus kT P T (mixedColors a c b d)) =
    ((if b = d then (3 : ℂ) else 0) *
      ((g * (P 2 * T 3 - P 3 * T 2)) * star (g * P 7))) *
    (Model.SM.eikonalProp false np δ * (phase * star (kPlus * T 5 - P 5 * kT))) := by
  rw [← cut_color_sum]
  simp only [Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
  let left : ContactSlots mixed 1 := ⟨2, 3, 4, by decide, rfl, rfl, rfl⟩
  unfold mixedFactor contactValue
  rw [eval_independent g (mixedColors a c b d) P T _ left]
  change (contact g a b c (P 2) (T 2) (P 3) (T 3) * wilsonEmission false g c a d (P 7)) *
    (Model.SM.eikonalProp false np δ * (phase * star (kPlus * T 5 - P 5 * kT))) = _
  rw [wilson_in_contact_order]
  unfold contact
  rw [mul_comm (g : ℂ) (SU3.su3.structConst a b c), mul_assoc (SU3.su3.structConst a b c)]
  rfl

/-- **[G.38]** Apply the Q7 target color average to the mixed product,
leaving the polarization sum and phase-space measure separate. -/
theorem mixedFactor_average (g np δ : ℝ) (phase kPlus kT : ℂ) (P T : Fin 10 → ℂ) :
    (∑ b, ∑ a, ∑ c, mixedFactor g np δ phase kPlus kT P T (mixedColors a c b b)) / 8 =
    3 * (((g * (P 2 * T 3 - P 3 * T 2)) * star (g * P 7)) *
      (Model.SM.eikonalProp false np δ * (phase * star (kPlus * T 5 - P 5 * kT)))) := by
  refine target_color_average (fun b d =>
    ∑ a, ∑ c, mixedFactor g np δ phase kPlus kT P T (mixedColors a c b d)) _ ?_
  intro b d
  rw [mixedFactor_sum, mul_assoc]

end DISFact.GluonPDF
