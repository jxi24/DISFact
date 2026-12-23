import DISFact.Assembly.UVClassifySE
import DISFact.Assembly.CtKeep

/-!
# [R.15a.3.p2] at `k = 2`: struck-line class of the skeletons

Which of the `k = 2` skeletons lie in the struck-line class [R.15a.3.struck]: the vertex and
`ctCurrent` handbags do not, the cut-line self-energies do (ladder V1–V2 of B62, "p2 at k = 2").
-/

namespace DISFact

variable {nf : ℕ}

/-- **[R.15a.3.p2.v1]** `StruckClass` is invariant under relabelling [GE.E33ab]. -/
theorem struckClass_relabel (Γ : CutGraph nf) (σV : Equiv.Perm (Fin Γ.g.nV))
    (σH : Equiv.Perm (Fin Γ.g.nH)) : StruckClass (Γ.relabel σV σH) ↔ StruckClass Γ := by
  constructor
  · intro H h hh
    have := H (σH h) (by simpa using hh)
    simpa using this
  · intro H h hh
    obtain ⟨h, rfl⟩ := σH.surjective h
    simp only [GE.relabel_vtx, GE.relabel_pair, GE.relabel_kind] at hh ⊢
    exact H h hh

/-- **[R.15a.3.p2.v2]** `StruckClass` holds on a labelling class iff it holds on the
representative. -/
theorem struckClass_of_mem_labellings {Γ₀ Γ : CutGraph nf} (hΓ : Γ ∈ CtGraphs.labellings Γ₀) :
    StruckClass Γ ↔ StruckClass Γ₀ := by
  classical
  obtain ⟨σ, -, rfl⟩ := Finset.mem_image.mp hΓ
  exact struckClass_relabel _ σ.1 σ.2

/-- **[R.15a.3.p2.v3]** The four vertex skeletons are not in the struck-line class: a target leg
ends at a `qqg` vertex. -/
theorem vertex_not_struckClass (f : Fin nf) : ¬ StruckClass (CtGraphs.vertexLeft f) ∧
    ¬ StruckClass (CtGraphs.antiVertexLeft f) ∧ ¬ StruckClass (CtGraphs.vertexRight f) ∧
    ¬ StruckClass (CtGraphs.antiVertexRight f) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · obtain ⟨g, hg⟩ := h (0 : Fin 12) rfl
    simp at hg
  · obtain ⟨g, hg⟩ := h (0 : Fin 12) rfl
    simp at hg
  · obtain ⟨g, hg⟩ := h (1 : Fin 12) rfl
    simp at hg
  · obtain ⟨g, hg⟩ := h (1 : Fin 12) rfl
    simp at hg

/-- **[R.15a.3.p2.v4]** The antiquark-flow `ctCurrent` handbags are not in the struck-line class
(as [R.15a.3.struck.h2]). -/
theorem antiCtCurrent_not_struckClass (f : Fin nf) :
    ¬ StruckClass (CtGraphs.antiCtCurrentLeft f) ∧
      ¬ StruckClass (CtGraphs.antiCtCurrentRight f) := by
  constructor
  · intro h
    obtain ⟨g, hg⟩ := h (0 : Fin 6) rfl
    simp at hg
  · intro h
    obtain ⟨g, hg⟩ := h (1 : Fin 6) rfl
    simp at hg

/-- **[R.15a.3.p2.v5]** The left cut-line self-energy skeleton is in the struck-line class: both
target legs end at a current. -/
theorem selfEnergyCutLeft_struckClass (f : Fin nf) :
    StruckClass (CtGraphs.selfEnergyCutLeft f) := by
  intro h hh
  fin_cases h
  · exact ⟨f, rfl⟩
  · exact ⟨f, rfl⟩
  all_goals simp at hh

/-- **[R.15a.3.p2.v5]** The right cut-line self-energy skeleton is in the struck-line class. -/
theorem selfEnergyCutRight_struckClass (f : Fin nf) :
    StruckClass (CtGraphs.selfEnergyCutRight f) := by
  intro h hh
  fin_cases h
  · exact ⟨f, rfl⟩
  · exact ⟨f, rfl⟩
  all_goals simp at hh

/-- **[R.15a.3.p2.v5]** The antiquark-flow left cut-line self-energy skeleton is in the
struck-line class. -/
theorem antiSelfEnergyCutLeft_struckClass (f : Fin nf) :
    StruckClass (CtGraphs.antiSelfEnergyCutLeft f) := by
  intro h hh
  fin_cases h
  · exact ⟨f, rfl⟩
  · exact ⟨f, rfl⟩
  all_goals simp at hh

/-- **[R.15a.3.p2.v5]** The antiquark-flow right cut-line self-energy skeleton is in the
struck-line class. -/
theorem antiSelfEnergyCutRight_struckClass (f : Fin nf) :
    StruckClass (CtGraphs.antiSelfEnergyCutRight f) := by
  intro h hh
  fin_cases h
  · exact ⟨f, rfl⟩
  · exact ⟨f, rfl⟩
  all_goals simp at hh

/-- **[R.15a.3.p2.v6a]** The two UV entry kinds [GE.11f]. -/
theorem uvKind_cases (k : GE.UVKind) : k = .vertex ∨ k = .selfEnergy := by
  cases k
  · exact .inl rfl
  · exact .inr rfl

/-- **[R.15a.3.p2.v9]** The left target-leg self-energy `{3, 4}` is a correction on a single
target leg [G.20c2]. -/
theorem selfEnergyLeft_not_noTargetLeg (f : Fin nf) :
    ¬ (CtGraphs.selfEnergyLeft f).NoTargetLegCorrection ∧
      ¬ (CtGraphs.antiSelfEnergyLeft f).NoTargetLegCorrection := by
  have key : ∀ h : Fin 12, (CtGraphs.selfEnergyLeft f).g.vtx h ∈ ({3, 4} : Finset (Fin 5)) ∧
      (CtGraphs.selfEnergyLeft f).g.vtx ((CtGraphs.selfEnergyLeft f).g.pair h) ∉
        ({3, 4} : Finset (Fin 5)) ∧
      (CtGraphs.selfEnergyLeft f).g.kind
        ((CtGraphs.selfEnergyLeft f).g.vtx ((CtGraphs.selfEnergyLeft f).g.pair h)) ≠ .target →
      h = 5 := by
    intro h hh
    fin_cases h <;> simp at hh ⊢
  have hX : (CtGraphs.selfEnergyLeft f).IsTargetLegCorrection ({3, 4} : Finset (Fin 5)) :=
    { vertex_ok := by
        intro v hv
        fin_cases v <;> simp [CutGraph.LegVertexOK] at hv ⊢
      connected := ⟨4, by simp, fun v hv => by
        fin_cases v <;> simp at hv
        · exact .single ⟨by simp, by simp, 2, rfl, rfl⟩
        · exact .refl⟩
      target_line := ⟨3, by simp, rfl⟩
      one_line := fun h h' hh hh' => (key h hh).trans (key h' hh').symm }
  exact ⟨fun H => H _ hX, fun H => H _ ⟨hX.1, hX.2, hX.3, hX.4⟩⟩

/-- **[R.15a.3.p2.v9]** The right target-leg self-energy `{3, 4}` is a correction on a single
target leg [G.20c2]. -/
theorem selfEnergyRight_not_noTargetLeg (f : Fin nf) :
    ¬ (CtGraphs.selfEnergyRight f).NoTargetLegCorrection ∧
      ¬ (CtGraphs.antiSelfEnergyRight f).NoTargetLegCorrection := by
  have key : ∀ h : Fin 12, (CtGraphs.selfEnergyRight f).g.vtx h ∈ ({3, 4} : Finset (Fin 5)) ∧
      (CtGraphs.selfEnergyRight f).g.vtx ((CtGraphs.selfEnergyRight f).g.pair h) ∉
        ({3, 4} : Finset (Fin 5)) ∧
      (CtGraphs.selfEnergyRight f).g.kind
        ((CtGraphs.selfEnergyRight f).g.vtx ((CtGraphs.selfEnergyRight f).g.pair h)) ≠ .target →
      h = 6 := by
    intro h hh
    fin_cases h <;> simp at hh ⊢
  have hX : (CtGraphs.selfEnergyRight f).IsTargetLegCorrection ({3, 4} : Finset (Fin 5)) :=
    { vertex_ok := by
        intro v hv
        fin_cases v <;> simp [CutGraph.LegVertexOK] at hv ⊢
      connected := ⟨4, by simp, fun v hv => by
        fin_cases v <;> simp at hv
        · exact .single ⟨by simp, by simp, 4, rfl, rfl⟩
        · exact .refl⟩
      target_line := ⟨2, by simp, rfl⟩
      one_line := fun h h' hh hh' => (key h hh).trans (key h' hh').symm }
  exact ⟨fun H => H _ hX, fun H => H _ ⟨hX.1, hX.2, hX.3, hX.4⟩⟩

end DISFact
