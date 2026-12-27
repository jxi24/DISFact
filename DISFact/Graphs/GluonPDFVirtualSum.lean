import DISFact.Graphs.GluonPDFEndpoint
import DISFact.Graphs.GluonPDFCubicSum

namespace DISFact.GluonPDF

open _root_.DISFact.GE PartonicEval
open Classical

variable {nf : ℕ} {Γ : CutGraph nf}

/-- **[G.38]** Virtual cubic attachments have the contact and the
three-gluon interaction on the same side. Tadpoles remain separate. -/
def virtualCubicSector (G : CutGraph nf) : Prop :=
  partonicTreeLegs G .gluon ∧ G.g.gluonContacts.card = 1 ∧
    ∃ u v, G.g.kind u = .ggg ∧ G.g.IsGluonContact v ∧ G.side u = G.side v ∧
      ¬ ∃ h, G.g.vtx h = u ∧ G.g.vtx (G.g.pair h) = u

/-- **[G.38]** The virtual graph test supplies the ports and excludes
the real cut by the physical cut list of the same labelled graph. -/
theorem virtualCubic_ports (member : Γ ∈ gluonPDFGraphs nf 2)
    (sector : virtualCubicSector Γ) : Nonempty (VirtualThree Γ) ∧ ¬realCubicSector Γ := by
  obtain ⟨legs, count, u, v, hu, hv, same, noLoop⟩ := sector
  have data := member
  simp only [gluonPDFGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at data
  obtain ⟨ok, order⟩ := data
  rcases cubic_classify ok legs order count u v hu hv with loop | real | virt
  · exact (noLoop loop).elim
  · exact (real.1 same).elim
  · obtain ⟨_, r, _⟩ := virt
    refine ⟨⟨r⟩, ?_⟩
    intro both
    obtain ⟨_, _, ⟨p⟩⟩ := (realCubicSector_iff member).mp both
    have cuts := (p.select ok legs order count).2
    rw [(r.select ok legs order count).2] at cuts
    contradiction

/-- **[G.38]** Evaluate one labelled cubic graph. The first component
is the virtual delta coefficient and the second is the real profile at z.
Other contributions pass through unchanged. -/
noncomputable def cubicComponents (G : CutGraph nf) (kin : Kin nf) (g : ℝ)
    (p e : LC) (z μ : ℝ) (ε : ℂ) (rest : ℂ × ℂ) : Option (ℂ × ℂ) :=
  if h : G ∈ gluonPDFGraphs nf 2 ∧ virtualCubicSector G then
    let r := Classical.choice (virtualCubic_ports h.1 h.2).1
    (virtualEndpoint kin (r.numerator g p e) μ ε).map fun x => (x, 0)
  else if realCubicSector G then
    (realCubicTerm G kin g p e z ε 0).map fun x => (0, x)
  else some rest

/-- **[G.38]** Both cubic branches succeed and give zero in their
respective components, independently of which ports witness the graph. -/
theorem cubicComponents_eq (member : Γ ∈ gluonPDFGraphs nf 2)
    (kin : Kin nf) (hx : kin.x = 0) (gauge : kin.gaugeParam = 1)
    (g : ℝ) (p e : LC) (hp : p.plus = 0) (he : e.plus = 0) (z μ : ℝ) (ε : ℂ)
    (rest : ℂ × ℂ) :
    cubicComponents Γ kin g p e z μ ε rest =
      some (if realCubicSector Γ ∨ virtualCubicSector Γ then 0 else rest) := by
  unfold cubicComponents
  split
  · rename_i h
    have data := member
    simp only [gluonPDFGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at data
    let r := Classical.choice (virtualCubic_ports h.1 h.2).1
    have zero := r.endpoint_zero data.1 h.2.1 data.2 h.2.2.1 kin hx gauge g p e hp he μ ε
    change (virtualEndpoint kin (r.numerator g p e) μ ε).map (fun x => (x, 0)) = _
    rw [zero, ite_eq_left (Or.inr h.2)]; rfl
  · rename_i h
    have nv : ¬virtualCubicSector Γ := fun v => h ⟨member, v⟩
    by_cases real : realCubicSector Γ
    · rw [ite_eq_left real, realCubicTerm_eq member kin hx gauge g p e hp he z ε,
        ite_eq_left real, ite_eq_left (Or.inl real)]; rfl
    · simp [real, nv]

/-- **[G.38]** Remove both tadpole-free cubic sectors in a single
order-two sum without combining the endpoint and the real profile.
No routing failure value contributes. -/
theorem sum_cubicComponents (kin : Kin nf) (hx : kin.x = 0) (gauge : kin.gaugeParam = 1)
    (g : ℝ) (p e : LC) (hp : p.plus = 0) (he : e.plus = 0) (z μ : ℝ) (ε : ℂ)
    (rest failure : CutGraph nf → ℂ × ℂ) :
    (∑ G ∈ gluonPDFGraphs nf 2,
      (cubicComponents G kin g p e z μ ε (rest G)).getD (failure G)) =
      ∑ G ∈ (gluonPDFGraphs nf 2).filter
        (fun G => ¬ (realCubicSector G ∨ virtualCubicSector G)), rest G := by
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun G member => ?_
  rw [cubicComponents_eq member kin hx gauge g p e hp he z μ ε]
  by_cases h : realCubicSector G ∨ virtualCubicSector G
  · rw [ite_eq_left h, ite_eq_right (not_not.mpr h)]; rfl
  · rw [ite_eq_right h, ite_eq_left h]; rfl

end DISFact.GluonPDF
