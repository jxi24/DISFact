import DISFact.Graphs.GluonPDFVirtualSum
import DISFact.Graphs.GluonPDFOrder

namespace DISFact.GluonPDF

open _root_.DISFact.GE PartonicEval Model.SM Classical

variable {nf : ℕ} {Γ : CutGraph nf}
variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- **[G.38]** The one-contact cubic topology before testing the side
of the interaction or whether two of its legs are paired together. -/
def oneContactCubic (G : CutGraph nf) : Prop :=
  partonicTreeLegs G .gluon ∧ G.g.gluonContacts.card = 1 ∧
    ∃ u v, G.g.kind u = .ggg ∧ G.g.IsGluonContact v

/-- **[G.38]** A component of the graph value factors through the
ordered UFO vertex. All other factors may depend on the colour assignment. -/
def cubicFactor (B : LinearMap.BilinForm ℂ V) (g : ℝ) (G : CutGraph nf)
    (u : Fin G.g.nV) (value : ℂ) : Prop :=
  ∃ (weight : (Fin G.g.nH → Adj) → ℂ)
    (pol mom : (Fin G.g.nH → Adj) → Fin 3 → V),
    ∀ slot : Fin 3 → Fin G.g.nH,
      (∀ i : Fin 3, slotHE G u [.gluon,.gluon,.gluon] i.val = some (slot i)) →
      value = graphWeight G * (∑ τ ∈ adjointAssignments G, weight τ *
        ggg B g 1 (fun k => τ (slot k)) (pol τ) (mom τ))

/-- **[G.38]** The evaluator's defaulted boson rule factors in slot order,
even when the remaining weight and kinematics depend on the assignment. -/
theorem cubicFactor.of_bosonRule (B : LinearMap.BilinForm ℂ V) (g : ℝ)
    (u : Fin Γ.g.nV) (hu : Γ.g.kind u = .ggg)
    (weight : (Fin Γ.g.nH → Adj) → ℂ)
    (pol mom : (Fin Γ.g.nH → Adj) → Fin Γ.g.nH → V) :
    cubicFactor B g Γ u (graphWeight Γ * ∑ τ ∈ adjointAssignments Γ, weight τ *
      (bosonRule B g 1 (Γ.side u) (Γ.g.kind u) (cubicRead (Γ := Γ) u τ)
        (cubicRead (Γ := Γ) u (pol τ)) (cubicRead (Γ := Γ) u (mom τ))).getD 0) := by
  refine ⟨fun τ => weight τ * (if Γ.side u then 1 else -1 : ℂ),
    fun τ i => cubicRead (Γ := Γ) u (pol τ) i,
    fun τ i => cubicRead (Γ := Γ) u (mom τ) i, ?_⟩
  intro slot lookup
  apply congrArg (graphWeight Γ * ·)
  refine Finset.sum_congr rfl fun τ _ => ?_
  have read : (fun i : Fin 3 => cubicRead (Γ := Γ) u τ i) = fun i => τ (slot i) := by
    funext i
    simp [cubicRead, lookup i]
  rw [hu]
  simp only [bosonRule, Option.getD, read]
  exact (mul_assoc _ _ _).symm

/-- **[G.38]** Successful slot lookup makes the factorization condition
nonvacuous at a cubic self-loop. -/
theorem cubicFactor.zero {B : LinearMap.BilinForm ℂ V} {g : ℝ}
    {u : Fin Γ.g.nV} {value : ℂ} (factor : cubicFactor B g Γ u value)
    (ok : Γ.IsGluonPDF) (hu : Γ.g.kind u = .ggg)
    (loop : ∃ h, Γ.g.vtx h = u ∧ Γ.g.vtx (Γ.g.pair h) = u) : value = 0 := by
  obtain ⟨w, x, p, eq⟩ := factor
  obtain ⟨slot, lookup, zero⟩ := cubic_loop_lookup B g ok u hu loop w x p
  exact (eq slot lookup).trans zero

/-- **[G.38]** Reduce the labelled cubic sum to the remaining topologies
when both tadpole components vanish. -/
theorem sum_oneContactCubic_of_zero (kin : Kin nf) (hx : kin.x = 0) (gauge : kin.gaugeParam = 1)
    (g : ℝ) (p e : LC) (hp : p.plus = 0) (he : e.plus = 0) (z μ : ℝ) (ε : ℂ)
    (rest failure : CutGraph nf → ℂ × ℂ)
    (zero : ∀ G ∈ gluonPDFGraphs nf 2, oneContactCubic G →
      ∀ u, G.g.kind u = .ggg → (∃ h, G.g.vtx h = u ∧ G.g.vtx (G.g.pair h) = u) →
        rest G = 0) :
    (∑ G ∈ gluonPDFGraphs nf 2,
      (cubicComponents G kin g p e z μ ε (rest G)).getD (failure G)) =
      ∑ G ∈ (gluonPDFGraphs nf 2).filter (fun G => ¬ oneContactCubic G), rest G := by
  rw [sum_cubicComponents kin hx gauge g p e hp he, Finset.sum_filter, Finset.sum_filter]
  refine Finset.sum_congr rfl fun G member => ?_
  by_cases sector : realCubicSector G ∨ virtualCubicSector G
  · have all : oneContactCubic G := by
      rcases sector with ⟨legs, count, u, v, hu, hv, _⟩ | ⟨legs, count, u, v, hu, hv, _⟩ <;>
        exact ⟨legs, count, u, v, hu, hv⟩
    rw [ite_eq_right (not_not.mpr sector), ite_eq_right (not_not.mpr all)]
  rw [ite_eq_left sector]
  by_cases all : oneContactCubic G
  · rw [ite_eq_right (not_not.mpr all)]
    obtain ⟨legs, count, u, v, hu, hv⟩ := all
    by_cases loop : ∃ h, G.g.vtx h = u ∧ G.g.vtx (G.g.pair h) = u
    · exact zero G member ⟨legs, count, u, v, hu, hv⟩ u hu loop
    exfalso
    apply sector
    by_cases same : G.side u = G.side v
    · exact Or.inr ⟨legs, count, u, v, hu, hv, same, loop⟩
    · exact Or.inl ⟨legs, count, u, v, hu, hv, same, loop⟩
  · rw [ite_eq_left all]

/-- **[G.38]** Remove the whole one-contact cubic topology from the
labelled sum given the UFO decomposition of each tadpole component.
No condition on the other residual topologies is needed. -/
theorem sum_oneContactCubic (kin : Kin nf) (hx : kin.x = 0) (gauge : kin.gaugeParam = 1)
    (g : ℝ) (p e : LC) (hp : p.plus = 0) (he : e.plus = 0) (z μ : ℝ) (ε : ℂ)
    (rest failure : CutGraph nf → ℂ × ℂ) (B : LinearMap.BilinForm ℂ V)
    (factor : ∀ G ∈ gluonPDFGraphs nf 2, oneContactCubic G →
      ∀ u, G.g.kind u = .ggg → (∃ h, G.g.vtx h = u ∧ G.g.vtx (G.g.pair h) = u) →
        cubicFactor B g G u (rest G).1 ∧ cubicFactor B g G u (rest G).2) :
    (∑ G ∈ gluonPDFGraphs nf 2,
      (cubicComponents G kin g p e z μ ε (rest G)).getD (failure G)) =
      ∑ G ∈ (gluonPDFGraphs nf 2).filter (fun G => ¬ oneContactCubic G), rest G := by
  apply sum_oneContactCubic_of_zero kin hx gauge g p e hp he z μ ε rest failure
  intro G member all u hu loop
  obtain ⟨a, b⟩ := factor G member all u hu loop
  simp only [gluonPDFGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at member
  exact Prod.ext (a.zero member.1 hu loop) (b.zero member.1 hu loop)

/-- **[G.38]** The self-loop colour delta in GE.E10 kills unequal
colours. For equal colours the GE.E9 vertex vanishes in either orientation. -/
theorem cubic_vertex_line_zero (ok : Γ.IsGluonPDF) (u : Fin Γ.g.nV)
    (hu : Γ.g.kind u = .ggg) (h : Fin Γ.g.nH)
    (vh : Γ.g.vtx h = u) (vp : Γ.g.vtx (Γ.g.pair h) = u)
    (t : Term Γ) (σ : Assign Γ) (ℓ : FullLoop Γ) (η : ℝ) (ρL ρR : Fin 4) :
    vertexFactor t σ ℓ ρL ρR u * lineFactor t σ ℓ η h = 0 := by
  obtain ⟨_, fields, i, vi, ih, ip⟩ := cubic_spare ok u hu h (Γ.g.pair h)
  let color := fun j => adjOf (Γ.g.field j) (σ j).2
  by_cases eq : color h = color (Γ.g.pair h)
  · have sym (a b) : DiracModel4.g a b = DiracModel4.g b a := by
      simp [DiracModel4.g]
      ring
    have rule := cubic_rule DiracModel4.g (4 * Real.pi) sym ok u hu color
      (fun j => Chain.basisSlot (spin4 (Γ.g.field j) (σ j).1))
      (fun j => cvec (t.vertexMom j ℓ)) i h (Γ.g.pair h) vi vh vp ih ip
      (ok.wf.no_external h).symm
    have z : vertexFactor t σ ℓ ρL ρR u = 0 := by
      rw [hu] at rule
      simp [cubicAt, ggg, V_36, eq, (tadpole_colors (color i) (color (Γ.g.pair h))).2] at rule
      simp [vertexFactor, isPdfOp, hu, slotKinds, lineRule]
      exact congrArg (fun v : Option ℂ => v.getD 0) rule
    rw [z, zero_mul]
  · have z : lineFactor t σ ℓ η h = 0 := by
      unfold color at eq
      simp [lineFactor, fields h vh, eq]
    rw [z, mul_zero]

/-- **[G.38]** An unprojected cubic self-loop annihilates the full
four-dimensional assignment sum before any loop integration. -/
theorem preIntegrand_cubic_loop (ok : Γ.IsGluonPDF) (u : Fin Γ.g.nV)
    (hu : Γ.g.kind u = .ggg) (h : Fin Γ.g.nH)
    (vh : Γ.g.vtx h = u) (vp : Γ.g.vtx (Γ.g.pair h) = u)
    (lt : h < Γ.g.pair h) (t : Term Γ) (free : h ∉ pairEdges t.factorTerm)
    (ℓ : FullLoop Γ) (η : ℝ) : preIntegrand t ℓ η = 0 := by
  classical
  have body (ρL ρR : Fin 4) (σ : Assign Γ) :
      (∏ v, vertexFactor t.factorTerm σ ℓ ρL ρR v) *
      (∏ j ∈ Finset.univ.filter (fun j : Fin Γ.g.nH =>
        j < Γ.g.pair j ∧ j ∉ pairEdges t.factorTerm), lineFactor t.factorTerm σ ℓ η j) = 0 := by
    rcases mul_eq_zero.mp (cubic_vertex_line_zero ok u hu h vh vp t.factorTerm σ ℓ η ρL ρR)
      with vertex | line
    · exact mul_eq_zero.mpr (.inl (Finset.prod_eq_zero (Finset.mem_univ u) vertex))
    · exact mul_eq_zero.mpr (.inr (Finset.prod_eq_zero
        (Finset.mem_filter.mpr ⟨Finset.mem_univ h, lt, free⟩) line))
  simp only [preIntegrand, body, zero_mul, Finset.sum_const_zero, mul_zero]
  split <;> rfl

/-- **[G.38]** The base term of a cubic tadpole vanishes after the
light-front minus integration for every routing and regulator. -/
theorem termEvalAt_base_cubic_loop (ok : Γ.IsGluonPDF) (u : Fin Γ.g.nV)
    (hu : Γ.g.kind u = .ggg)
    (loop : ∃ h, Γ.g.vtx h = u ∧ Γ.g.vtx (Γ.g.pair h) = u)
    (kin : Kin nf) (R : MomentumRouting Γ) (ℓ : LoopMomenta Γ) (η : ℝ) :
    termEvalAt (Term.base kin R) ℓ η = 0 := by
  obtain ⟨h, vh, vp⟩ := loop
  have oriented : ∃ j, Γ.g.vtx j = u ∧ Γ.g.vtx (Γ.g.pair j) = u ∧ j < Γ.g.pair j := by
    rcases lt_or_gt_of_ne (ok.wf.no_external h) with lt | gt
    · exact ⟨Γ.g.pair h, vp, by rw [Γ.g.pair_invol, vh], by rw [Γ.g.pair_invol]; exact lt⟩
    · exact ⟨h, vh, vp, gt⟩
  obtain ⟨j, vj, vpj, lt⟩ := oriented
  have free : j ∉ pairEdges (Term.base kin R).factorTerm := by
    rw [Term.factorTerm_base]
    simp [pairEdges, Term.base]
  have zero := preIntegrand_cubic_loop ok u hu j vj vpj lt (Term.base kin R) free
  simp only [termEvalAt, zero, mul_zero, LF.minusValue_zero]

end DISFact.GluonPDF
