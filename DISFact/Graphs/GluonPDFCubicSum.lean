import DISFact.Graphs.GluonPDFWilsonRouting

namespace DISFact.GluonPDF

open _root_.DISFact.GE PartonicEval
open Classical

variable {nf : ℕ} {Γ : CutGraph nf}

/-- **[G.38]** Identify a real cubic attachment from the labelled graph
alone. The interaction lies across the cut from the sole contact and
does not contain a tadpole. -/
def realCubicSector (G : CutGraph nf) : Prop :=
  partonicTreeLegs G .gluon ∧ G.g.gluonContacts.card = 1 ∧
    ∃ u v, G.g.kind u = .ggg ∧ G.g.IsGluonContact v ∧ G.side u ≠ G.side v ∧
      ¬ ∃ h, G.g.vtx h = u ∧ G.g.vtx (G.g.pair h) = u

/-- **[G.38]** The graph test is equivalent to having the ports needed
by the real numerator on the enumerated order-two graphs. -/
theorem realCubicSector_iff (member : Γ ∈ gluonPDFGraphs nf 2) :
    realCubicSector Γ ↔ partonicTreeLegs Γ .gluon ∧ Γ.g.gluonContacts.card = 1 ∧
      Nonempty (RealThreePorts Γ) := by
  simp only [gluonPDFGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at member
  obtain ⟨ok, order⟩ := member
  constructor
  · rintro ⟨legs, count, u, v, hu, hv, opp, noLoop⟩
    refine ⟨legs, count, ?_⟩
    rcases cubic_classify ok legs order count u v hu hv with loop | real | virt
    · exact (noLoop loop).elim
    · obtain ⟨_, r, _⟩ := real
      exact ⟨r⟩
    · exact (opp virt.1).elim
  · rintro ⟨legs, count, ⟨r⟩⟩
    have opp := r.physical.2.2
    rw [r.s.free.1, r.first] at opp
    refine ⟨legs, count, _, _, r.cubic, r.contact, Ne.symm opp, ?_⟩
    rintro ⟨h, vh, ph⟩
    have mem : h ∈ Γ.g.halfEdgesAt (Γ.g.vtx r.i) := by simp [FGraph.halfEdgesAt, vh]
    rw [r.cubic_slots ok] at mem
    have kind := congrArg Γ.g.kind ph
    rw [r.cubic] at kind
    simp only [Finset.mem_insert, Finset.mem_singleton] at mem
    rcases mem with e | e | e
    · rw [e, r.linear] at kind; contradiction
    · rw [e, Γ.g.pair_invol, r.s.free.1, r.contact.1] at kind; contradiction
    · rw [e, r.target'] at kind; contradiction

/-- **[G.38]** Evaluate one real cubic integral per labelled graph,
retaining the supplied value for all other sectors. A routing failure
would remain visible as none. -/
noncomputable def realCubicTerm (G : CutGraph nf) (kin : Kin nf) (g : ℝ)
    (p e : LC) (z : ℝ) (ε rest : ℂ) : Option ℂ :=
  if h : partonicTreeLegs G .gluon ∧ G.g.gluonContacts.card = 1 ∧
      Nonempty (RealThreePorts G) then
    realBaseIntegral kin ((Classical.choice h.2.2).numerator g p e) z ε
  else some rest

/-- **[G.38]** The integral succeeds for every selected graph. The
proof works for any port witness and therefore introduces no extra
multiplicity into the enumeration. -/
theorem realCubicTerm_eq (member : Γ ∈ gluonPDFGraphs nf 2)
    (kin : Kin nf) (hx : kin.x = 0) (gauge : kin.gaugeParam = 1)
    (g : ℝ) (p e : LC) (hp : p.plus = 0) (he : e.plus = 0) (z : ℝ) (ε rest : ℂ) :
    realCubicTerm Γ kin g p e z ε rest = some (if realCubicSector Γ then 0 else rest) := by
  unfold realCubicTerm
  split
  · rename_i h
    rw [ite_eq_left ((realCubicSector_iff member).mpr h)]
    simp only [gluonPDFGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at member
    exact (Classical.choice h.2.2).profile_zero member.1 h.1 member.2 h.2.1
      kin hx gauge g p e hp he z ε
  · rename_i h
    rw [ite_eq_right (fun sector => h ((realCubicSector_iff member).mp sector))]

/-- **[G.38]** Remove the real cubic sector from the full labelled
order-two sum at fixed momentum fraction and regulator. The arbitrary
failure value is never used, including for graphs outside the sector. -/
theorem sum_realCubicTerm (kin : Kin nf) (hx : kin.x = 0) (gauge : kin.gaugeParam = 1)
    (g : ℝ) (p e : LC) (hp : p.plus = 0) (he : e.plus = 0) (z : ℝ) (ε : ℂ)
    (rest failure : CutGraph nf → ℂ) :
    (∑ G ∈ gluonPDFGraphs nf 2,
      (realCubicTerm G kin g p e z ε (rest G)).getD (failure G)) =
      ∑ G ∈ (gluonPDFGraphs nf 2).filter (fun G => ¬ realCubicSector G), rest G := by
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun G member => ?_
  rw [realCubicTerm_eq member kin hx gauge g p e hp he z ε]
  by_cases h : realCubicSector G <;> simp [h]

/-- **[G.38]** The real cubic example belongs to the removed sector. -/
theorem realCubic_mem_sector : realCubicSector realCubic := by
  apply (realCubicSector_iff realCubic_order_two).mpr
  have hc : realCubic.g.gluonContacts = {1} := by
    ext v
    simp only [FGraph.gluonContacts, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton]
    exact realCubic_slots v
  exact ⟨by unfold partonicTreeLegs; decide, by rw [hc, Finset.card_singleton], ⟨realCubicPorts⟩⟩

end DISFact.GluonPDF
