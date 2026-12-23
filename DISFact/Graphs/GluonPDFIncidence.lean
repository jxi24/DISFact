import DISFact.Graphs.GluonPDFRouted

namespace DISFact.GluonPDF

variable {nf : ℕ} {Γ : CutGraph nf}

/-- **[G.38]** Recover the ordered ports from the two target attachments,
the contact-to-cubic edge and the two links to the linear operator.
Only the side of the cubic relative to the linear operator is needed.
The two cuts and the uncut propagator follow from the operator sides. -/
theorem realThree_of_incidence (ok : Γ.IsGluonPDF) (v : Fin Γ.g.nV)
    (hv : Γ.g.IsGluonContact v) (b c i ext : Fin Γ.g.nH)
    (vb : Γ.g.vtx b = v) (fb : Γ.g.field b = .gluon)
    (vc : Γ.g.vtx c = v) (fc : Γ.g.field c = .gluon)
    (tb : Γ.g.kind (Γ.g.vtx (Γ.g.pair b)) = .target)
    (te : Γ.g.kind (Γ.g.vtx (Γ.g.pair ext)) = .target)
    (cubic : Γ.g.kind (Γ.g.vtx i) = .ggg)
    (first : Γ.g.vtx (Γ.g.pair c) = Γ.g.vtx i)
    (third : Γ.g.vtx ext = Γ.g.vtx i)
    (linear : Γ.g.kind (Γ.g.vtx (Γ.g.pair i)) = .pdfOp .gluon)
    (single : ¬ Γ.g.IsGluonContact (Γ.g.vtx (Γ.g.pair i)))
    (wire : ∀ a, Γ.g.vtx a = v → Γ.g.field a = .eikonal →
      Γ.g.vtx (Γ.g.pair a) = Γ.g.vtx (Γ.g.pair i))
    (side : Γ.side (Γ.g.vtx i) = Γ.side (Γ.g.vtx (Γ.g.pair i))) :
    ∃ p : RealThreePorts Γ, p.s.b = b ∧ p.s.c = c ∧ p.i = i ∧ p.ext = ext := by
  obtain ⟨s, sb⟩ := target_slots (Γ := Γ) hv b vb fb
  have sc : s.c = c := by
    rcases s.cases_gluon c vc fc with e | e
    · rw [e, sb] at first
      rw [first, cubic] at tb
      contradiction
    · exact e.symm
  have va : Γ.g.vtx s.a = v := by
    have hm : s.a ∈ (Γ.g.halfEdgesAt v).val := by rw [s.cover]; simp
    change s.a ∈ Γ.g.halfEdgesAt v at hm
    simpa [FGraph.halfEdgesAt] using hm
  have wa := wire s.a va s.ha
  have opp : Γ.side v ≠ Γ.side (Γ.g.vtx (Γ.g.pair i)) := by
    obtain ⟨x, y, _, _, _, sx, sy, ops⟩ := ok.ops
    rcases ops v .gluon hv.1 with vx | vy <;>
      rcases ops _ .gluon linear with wx | wy
    · exact (single (by rw [wx, ← vx]; exact hv)).elim
    · simp [vx, wy, sx, sy]
    · simp [vy, wx, sx, sy]
    · exact (single (by rw [wy, ← vy]; exact hv)).elim
  have phys : Γ.IsCut s.c := by
    unfold CutGraph.IsCut
    rw [sc, vc, first, hv.1, cubic, side]
    exact ⟨by simp, by simp, opp⟩
  have measured : Γ.IsCutEikonal s.a := by
    refine ⟨?_, s.ha⟩
    unfold CutGraph.IsCut
    rw [va, wa, hv.1, linear]
    exact ⟨by simp, by simp, opp⟩
  exact ⟨⟨v, hv, s, i, ext, cubic, by rw [sc, first], third, by rw [sb, tb],
    te, linear, single, wa.symm, phys, measured, fun cut => cut.2.2 side⟩,
    sb, sc, rfl, rfl⟩

/-- **[G.38]** Regression for incidence extraction on the labelled real graph. -/
theorem realCubic_incidence :
    ∃ p : RealThreePorts realCubic, p.s.b = 2 ∧ p.s.c = 3 ∧ p.i = 8 ∧ p.ext = 9 :=
  realThree_of_incidence realCubic_valid 1 ((realCubic_slots 1).mpr rfl)
    2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (by unfold FGraph.IsGluonContact; decide) (by decide) rfl

end DISFact.GluonPDF
