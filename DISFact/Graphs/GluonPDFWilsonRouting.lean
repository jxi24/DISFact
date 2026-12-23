import DISFact.Graphs.GluonPDFChords
import DISFact.Graphs.RelabelValue

namespace DISFact.GluonPDF

open _root_.DISFact.GE PartonicEval

variable {nf : ℕ} {Γ : CutGraph nf}

/-- **[G.38]** A gluon PDF with local field-strength contacts still
admits the Wilson search, since the search only uses incidence and reachability. -/
theorem wilson_data (ok : Γ.IsGluonPDF) : WilsonRoutingData Γ :=
  ⟨ok.wf.no_external, ok.wf.dual, ok.wf.connected, ok.one_target, ok.no_current, ok.wilson_reach⟩

/-- **[G.38]** In either orientation the measured Wilson line supplies
a coordinate of the canonical routing, with no external source term. -/
theorem wilson_coordinate (ok : Γ.IsGluonPDF) (h : Fin Γ.g.nH) (cut : Γ.IsCutEikonal h) :
    ∃ R, routing Γ = some R ∧ (∃ j, R.coord j = h ∨ R.coord j = Γ.g.pair h) ∧
      ∀ e, R.qCoeff e = 0 := by
  have data := wilson_data ok
  have hw := (Canon.cutWilson_iff Γ h).mpr cut
  cases side : Γ.side (Γ.g.vtx h) with
  | true =>
    obtain ⟨R, hr, ⟨j, hj⟩, hz⟩ := routing_of_wilson data h hw side
    exact ⟨R, hr, ⟨j, .inl hj⟩, hz⟩
  | false =>
    have left : Γ.side (Γ.g.vtx (Γ.g.pair h)) = true := by
      have diff := cut.1.2.2
      rw [side] at diff
      cases e : Γ.side (Γ.g.vtx (Γ.g.pair h)) <;> simp_all
    have paired : Canon.cutWilson Γ (Γ.g.pair h) = true := by
      rw [Canon.cutWilson_pair_of_dual Γ data.dual, hw]
    obtain ⟨R, hr, ⟨j, hj⟩, hz⟩ := routing_of_wilson data _ paired left
    exact ⟨R, hr, ⟨j, .inr hj⟩, hz⟩

/-- **[G.38]** All labellings of the real one-contact cubic sector
select a supported integral and return zero at the Feynman-gauge base term. -/
theorem RealThreePorts.profile_zero (r : RealThreePorts Γ) (ok : Γ.IsGluonPDF)
    (legs : partonicTreeLegs Γ .gluon) (order : Γ.g.gluonPower = 2)
    (count : Γ.g.gluonContacts.card = 1)
    (kin : Kin nf) (hx : kin.x = 0) (gauge : kin.gaugeParam = 1)
    (g : ℝ) (p e : LC) (hp : p.plus = 0) (he : e.plus = 0) (z : ℝ) (ε : ℂ) :
    realBaseIntegral kin (r.numerator g p e) z ε = some 0 := by
  obtain ⟨R, hr, ⟨j, wire⟩, _⟩ := wilson_coordinate ok r.s.a r.measured
  exact r.profile_wire ok legs order count R hr j wire kin hx gauge g p e hp he z ε

end DISFact.GluonPDF
