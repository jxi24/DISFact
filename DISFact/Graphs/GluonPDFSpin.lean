import DISFact.Graphs.GluonPDFVirtualRule

namespace DISFact.GluonPDF

open _root_.DISFact.GE PartonicEval Model.SM

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
  (B : LinearMap.BilinForm ℂ V) (g : ℝ)

/-- **[G.38]** In the physical transverse basis the diagonal real
contraction is independent of the index, including the derivative term.
The transverse multiplicity is counted before spin averaging. -/
theorem real_spin_sum (a b c d : Adj) (n : V) (p : Fin 3 → V)
    (m : ℕ) (e : Fin m → V) (kt : Fin m → ℂ)
    (nn : B n n = 0) (ne : ∀ i, B n (e i) = 0) (unit : ∀ i, B (e i) (e i) = -1) :
    (∑ i, realThreeVertex B g a b c d n (e i) (e i) p (kt i)) =
      (m : ℂ) * (SU3.su3.structConst b a c * SU3.su3.structConst d a c *
        ((g : ℂ)^2 * B n (p 1) * (B n (p 1) - B n (p 2)))) := by
  conv_rhs => rw [← Fintype.card_fin m, ← Finset.card_univ, ← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [realThreeVertex_reduce B g a b c d n (e i) (e i) p (kt i) (ne i) nn (ne i), unit]
  ring

/-- **[G.38]** The virtual diagonal trace at conserved outgoing plus
momentum has the same transverse multiplicity and one metric minus. -/
theorem virtual_spin_sum (a b c d : Adj) (n : V) (p : Fin 3 → V)
    (m : ℕ) (e : Fin m → V)
    (ne : ∀ i, B n (e i) = 0) (en : ∀ i, B (e i) n = 0)
    (unit : ∀ i, B (e i) (e i) = -1)
    (flow : B n (p 0) + B n (p 1) + B n (p 2) = 0) :
    (∑ i, threeContact B g a b c d n (e i) (e i) p) =
      (m : ℂ) * (SU3.su3.structConst a b c * SU3.su3.structConst d b c *
        (-3 * (g : ℂ)^2 * B n (p 2))) := by
  conv_rhs => rw [← Fintype.card_fin m, ← Finset.card_univ, ← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [threeContact_reduce B g a b c d n (e i) (e i) p (ne i) (en i) (ne i) flow, unit]
  ring

/-- **[G.38]** The affine continuation of the index count from
integer transverse dimensions is uniquely fixed by counts one and two.
The coefficient K is held fixed while continuing the multiplicity. -/
theorem spin_affine (a b K : ℂ)
    (counts : ∀ m : ℕ, a * ((m : ℂ) + 2) + b = (m : ℂ) * K) (D : ℂ) :
    a * D + b = (D - 2) * K := by
  have one := counts 1
  have two := counts 2
  norm_num at one two
  linear_combination (4 - D) * one + (D - 3) * two

/-- **[G.38]** The continued diagonal multiplicity cancels precisely
the spin factor in the production target density for D ≠ 2. Keep
the color average and the external color delta. -/
theorem spin_density (D : ℂ) (hD : D ≠ 2) (a b : Adj)
    (F : ℂ → ℂ → ℂ → ℂ → ℂ) (fallback : GEnd → ℂ) :
    (D - 2) * contractTerms (densityVectors fallback F) F (gluonDensity D a b) =
      if a = b then F 0 1 0 1 / 8 else 0 := by
  rw [density_component]
  by_cases h : a = b
  · simp only [h, ite_true]
    have nz : D - 2 ≠ 0 := sub_ne_zero.mpr hD
    field_simp
  · simp [h]

variable {nf : ℕ} {Γ : CutGraph nf}

/-- **[G.38]** The second target half-edge ends at the linear operator
opposite the virtual exchange. Its color is transported through that
operator and the Wilson cut to the contact. -/
theorem VirtualThree.target_color (r : VirtualThree Γ) (ok : Γ.IsGluonPDF)
    (legs : partonicTreeLegs Γ .gluon) (order : Γ.g.gluonPower = 2)
    (count : Γ.g.gluonContacts.card = 1) :
    ∃ h, Γ.g.kind (Γ.g.vtx h) = .target ∧
      Γ.g.vtx (Γ.g.pair h) = Γ.g.vtx (Γ.g.pair r.s.a) ∧
      ∀ σ ∈ adjointAssignments Γ, σ h = σ r.s.a ∧ σ (Γ.g.pair r.ext) = σ r.ext := by
  classical
  obtain ⟨cut, op⟩ := cubic_wire ok order count r.u r.cubic r.s.a r.s.ha
  have va : Γ.g.vtx r.s.a = r.v := by
    have mem : r.s.a ∈ (Γ.g.halfEdgesAt r.v).val := by rw [r.s.cover]; simp
    change r.s.a ∈ Γ.g.halfEdgesAt r.v at mem
    simpa [FGraph.halfEdgesAt] using mem
  have opp := cut.2.2
  rw [va] at opp
  have single := (cubic_linear_wire ok order count r.u r.v _ r.cubic r.contact op opp).1
  obtain ⟨l, k, _, _, sl, sk, targets⟩ := gluon_legs legs
  have other : ∃ h, Γ.g.kind (Γ.g.vtx h) = .target ∧
      Γ.side (Γ.g.vtx (Γ.g.pair h)) = Γ.side (Γ.g.vtx (Γ.g.pair r.s.a)) := by
    cases side : Γ.side (Γ.g.vtx (Γ.g.pair r.s.a))
    · exact ⟨k, (targets k).mpr (.inr rfl), sk⟩
    · exact ⟨l, (targets l).mpr (.inl rfl), sl⟩
  obtain ⟨h, th, side⟩ := other
  obtain ⟨u, _, only⟩ := one_contact_vertex ok order count
  have eq : r.u = u := by
    by_contra ne
    have z := only _ ne
    simp [r.cubic, VertexKind.gPower] at z
  have ne : Γ.g.vtx (Γ.g.pair h) ≠ u := by
    intro e
    rw [e, ← eq, r.same] at side
    exact opp side
  have oh := (free_vertex ok _ (only _ ne)).resolve_left (ok.wf.no_target_selfloop h th)
  have same : Γ.g.vtx (Γ.g.pair h) = Γ.g.vtx (Γ.g.pair r.s.a) := by
    obtain ⟨x, y, _, _, _, sx, sy, ops⟩ := ok.ops
    rcases ops _ .gluon oh with a | a <;> rcases ops _ .gluon op with b | b
    · exact a.trans b.symm
    · rw [a, b, sx, sy] at side
      contradiction
    · rw [a, b, sy, sx] at side
      contradiction
    · exact a.trans b.symm
  refine ⟨h, th, same, ?_⟩
  intro σ hs
  obtain ⟨pair, delta⟩ := (Finset.mem_filter.mp hs).2
  exact ⟨(pair h).symm.trans ((delta _ _ same.symm op single).symm.trans (pair _)), pair _⟩

/-- **[G.38]** With the continued multiplicity, the physical target
density uses the contact and cubic colors and leaves the average 1/8. -/
theorem VirtualThree.target_density (r : VirtualThree Γ) (ok : Γ.IsGluonPDF)
    (legs : partonicTreeLegs Γ .gluon) (order : Γ.g.gluonPower = 2)
    (count : Γ.g.gluonContacts.card = 1) (D : ℂ) (hD : D ≠ 2) :
    ∃ h, Γ.g.kind (Γ.g.vtx h) = .target ∧
      Γ.g.vtx (Γ.g.pair h) = Γ.g.vtx (Γ.g.pair r.s.a) ∧
      ∀ σ ∈ adjointAssignments Γ, ∀ (F : ℂ → ℂ → ℂ → ℂ → ℂ) (fallback : GEnd → ℂ),
        (D - 2) * contractTerms (densityVectors fallback F) F
          (gluonDensity D (σ h) (σ (Γ.g.pair r.ext))) =
        if σ r.s.a = σ r.ext then F 0 1 0 1 / 8 else 0 := by
  obtain ⟨h, th, same, colors⟩ := r.target_color ok legs order count
  refine ⟨h, th, same, ?_⟩
  intro σ hs F fallback
  rw [(colors σ hs).1, (colors σ hs).2, spin_density D hD]

end DISFact.GluonPDF
