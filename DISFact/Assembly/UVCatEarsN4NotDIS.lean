import DISFact.Assembly.UVCatEarsCtCurrentRegroup
import DISFact.Assembly.UVCatEarsOrdinaryN4

/-!
# [R.15a.3.E.h2n15] The N4 graphs are not DIS graphs (Q-TLEG)

The self-energy bubble `{3, 4}` of an N4 skeleton is a correction on a target leg [G.20c2], so no labelling of it is
a DIS graph (as [R.15a.3.E.h2s14c], [R.15a.3.E.h2s14d] for the `ctQuark` cat's ears).
-/

namespace DISFact.CtGraphs

open DISFact.GE

variable {nf : ℕ}

/-- **[R.15a.3.E.h2n15a]** Two QCD vertices `a`, `b` joined by a line, with a line to the target and at most one
other leaving line `l`, are a correction on a target leg [G.20c2]. -/
theorem isTargetLegCorrection_bubble {Γ : CutGraph nf} {a b : Fin Γ.g.nV} (ha : Γ.LegVertexOK a)
    (hb : Γ.LegVertexOK b) (j : Fin Γ.g.nH) (hj : Γ.g.vtx j = a) (hj' : Γ.g.vtx (Γ.g.pair j) = b)
    (t : Fin Γ.g.nH) (ht : Γ.g.vtx t = a ∨ Γ.g.vtx t = b) (ht' : Γ.g.kind (Γ.g.vtx (Γ.g.pair t)) = .target)
    (l : Fin Γ.g.nH) (hl : ∀ h, (Γ.g.vtx h = a ∨ Γ.g.vtx h = b) → Γ.g.vtx (Γ.g.pair h) = a ∨
      Γ.g.vtx (Γ.g.pair h) = b ∨ Γ.g.kind (Γ.g.vtx (Γ.g.pair h)) = .target ∨ h = l) :
    Γ.IsTargetLegCorrection {a, b} where
  vertex_ok v hv := by
    rcases Finset.mem_insert.mp hv with rfl | hv
    · exact ha
    · rw [Finset.mem_singleton.mp hv]; exact hb
  connected := by
    refine ⟨b, by simp, fun v hv => ?_⟩
    rcases Finset.mem_insert.mp hv with rfl | hv
    · exact .single ⟨by simp, by simp, j, hj, hj'⟩
    · rw [Finset.mem_singleton.mp hv]
  target_line := ⟨t, by simpa using ht, ht'⟩
  one_line h h' hh hh' := by
    have key : ∀ e, (Γ.g.vtx e ∈ ({a, b} : Finset (Fin Γ.g.nV)) ∧ Γ.g.vtx (Γ.g.pair e) ∉ ({a, b} : Finset (Fin Γ.g.nV)) ∧
        Γ.g.kind (Γ.g.vtx (Γ.g.pair e)) ≠ .target) → e = l := fun e he => by
      obtain ⟨h1, h2, h3⟩ := he
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h1 h2
      rcases hl e h1 with h | h | h | h
      · exact absurd h h2.1
      · exact absurd h h2.2
      · exact absurd h h3
      · exact h
    exact (key h hh).trans (key h' hh').symm

/-- **[R.15a.3.E.h2n15b]** The bubble of `catEarsSelfEnergyLeftFG` is a correction on a target leg. -/
theorem isTargetLegCorrection_catEarsSelfEnergyLeftFG (f g : Fin nf) :
    ∃ X, (catEarsSelfEnergyLeftFG f g).IsTargetLegCorrection X :=
  ⟨_, isTargetLegCorrection_bubble (Γ := catEarsSelfEnergyLeftFG f g)
    (a := (3 : Fin 5)) (b := (4 : Fin 5)) ⟨by simp, rfl, by simp, by simp⟩ ⟨by simp, rfl, by simp, by simp⟩
    (10 : Fin 14) rfl rfl (9 : Fin 14) (by simp) rfl (11 : Fin 14)
    (fun e he => by fin_cases e <;> simp at he ⊢)⟩

/-- **[R.15a.3.E.h2n15b]** The bubble of `catEarsSelfEnergyLeftCut` is a correction on a target leg. -/
theorem isTargetLegCorrection_catEarsSelfEnergyLeftCut (f g : Fin nf) :
    ∃ X, (catEarsSelfEnergyLeftCut f g).IsTargetLegCorrection X :=
  ⟨_, isTargetLegCorrection_bubble (Γ := catEarsSelfEnergyLeftCut f g)
    (a := (3 : Fin 5)) (b := (4 : Fin 5)) ⟨by simp, rfl, by simp, by simp⟩ ⟨by simp, rfl, by simp, by simp⟩
    (10 : Fin 14) rfl rfl (9 : Fin 14) (by simp) rfl (11 : Fin 14)
    (fun e he => by fin_cases e <;> simp at he ⊢)⟩

/-- **[R.15a.3.E.h2n15b]** The bubble of `catEarsSelfEnergyLeft'FG` is a correction on a target leg. -/
theorem isTargetLegCorrection_catEarsSelfEnergyLeft'FG (f g : Fin nf) :
    ∃ X, (catEarsSelfEnergyLeft'FG f g).IsTargetLegCorrection X :=
  ⟨_, isTargetLegCorrection_bubble (Γ := catEarsSelfEnergyLeft'FG f g)
    (a := (3 : Fin 5)) (b := (4 : Fin 5)) ⟨by simp, rfl, by simp, by simp⟩ ⟨by simp, rfl, by simp, by simp⟩
    (10 : Fin 14) rfl rfl (11 : Fin 14) (by simp) rfl (9 : Fin 14)
    (fun e he => by fin_cases e <;> simp at he ⊢)⟩

/-- **[R.15a.3.E.h2n15b]** The bubble of `catEarsSelfEnergyLeft'Cut` is a correction on a target leg. -/
theorem isTargetLegCorrection_catEarsSelfEnergyLeft'Cut (f g : Fin nf) :
    ∃ X, (catEarsSelfEnergyLeft'Cut f g).IsTargetLegCorrection X :=
  ⟨_, isTargetLegCorrection_bubble (Γ := catEarsSelfEnergyLeft'Cut f g)
    (a := (3 : Fin 5)) (b := (4 : Fin 5)) ⟨by simp, rfl, by simp, by simp⟩ ⟨by simp, rfl, by simp, by simp⟩
    (10 : Fin 14) rfl rfl (11 : Fin 14) (by simp) rfl (9 : Fin 14)
    (fun e he => by fin_cases e <;> simp at he ⊢)⟩

/-- **[R.15a.3.E.h2n15b]** The bubble of `catEarsSelfEnergyRightFG` is a correction on a target leg. -/
theorem isTargetLegCorrection_catEarsSelfEnergyRightFG (f g : Fin nf) :
    ∃ X, (catEarsSelfEnergyRightFG f g).IsTargetLegCorrection X :=
  ⟨_, isTargetLegCorrection_bubble (Γ := catEarsSelfEnergyRightFG f g)
    (a := (3 : Fin 5)) (b := (4 : Fin 5)) ⟨by simp, rfl, by simp, by simp⟩ ⟨by simp, rfl, by simp, by simp⟩
    (10 : Fin 14) rfl rfl (9 : Fin 14) (by simp) rfl (11 : Fin 14)
    (fun e he => by fin_cases e <;> simp at he ⊢)⟩

/-- **[R.15a.3.E.h2n15b]** The bubble of `catEarsSelfEnergyRightCut` is a correction on a target leg. -/
theorem isTargetLegCorrection_catEarsSelfEnergyRightCut (f g : Fin nf) :
    ∃ X, (catEarsSelfEnergyRightCut f g).IsTargetLegCorrection X :=
  ⟨_, isTargetLegCorrection_bubble (Γ := catEarsSelfEnergyRightCut f g)
    (a := (3 : Fin 5)) (b := (4 : Fin 5)) ⟨by simp, rfl, by simp, by simp⟩ ⟨by simp, rfl, by simp, by simp⟩
    (10 : Fin 14) rfl rfl (9 : Fin 14) (by simp) rfl (11 : Fin 14)
    (fun e he => by fin_cases e <;> simp at he ⊢)⟩

/-- **[R.15a.3.E.h2n15b]** The bubble of `catEarsSelfEnergyRight'FG` is a correction on a target leg. -/
theorem isTargetLegCorrection_catEarsSelfEnergyRight'FG (f g : Fin nf) :
    ∃ X, (catEarsSelfEnergyRight'FG f g).IsTargetLegCorrection X :=
  ⟨_, isTargetLegCorrection_bubble (Γ := catEarsSelfEnergyRight'FG f g)
    (a := (3 : Fin 5)) (b := (4 : Fin 5)) ⟨by simp, rfl, by simp, by simp⟩ ⟨by simp, rfl, by simp, by simp⟩
    (10 : Fin 14) rfl rfl (11 : Fin 14) (by simp) rfl (9 : Fin 14)
    (fun e he => by fin_cases e <;> simp at he ⊢)⟩

/-- **[R.15a.3.E.h2n15b]** The bubble of `catEarsSelfEnergyRight'Cut` is a correction on a target leg. -/
theorem isTargetLegCorrection_catEarsSelfEnergyRight'Cut (f g : Fin nf) :
    ∃ X, (catEarsSelfEnergyRight'Cut f g).IsTargetLegCorrection X :=
  ⟨_, isTargetLegCorrection_bubble (Γ := catEarsSelfEnergyRight'Cut f g)
    (a := (3 : Fin 5)) (b := (4 : Fin 5)) ⟨by simp, rfl, by simp, by simp⟩ ⟨by simp, rfl, by simp, by simp⟩
    (10 : Fin 14) rfl rfl (11 : Fin 14) (by simp) rfl (9 : Fin 14)
    (fun e he => by fin_cases e <;> simp at he ⊢)⟩

/-- **[R.15a.3.E.h2n15c]** Eight families with a correction on a target leg have no DIS labelling. -/
theorem not_isDIS_of_families {Γ : CutGraph nf} (A₁ A₂ A₃ A₄ A₅ A₆ A₇ A₈ : Fin nf → Fin nf → CutGraph nf)
    (h1 : ∀ f g, ∃ X, (A₁ f g).IsTargetLegCorrection X)
    (h2 : ∀ f g, ∃ X, (A₂ f g).IsTargetLegCorrection X)
    (h3 : ∀ f g, ∃ X, (A₃ f g).IsTargetLegCorrection X)
    (h4 : ∀ f g, ∃ X, (A₄ f g).IsTargetLegCorrection X)
    (h5 : ∀ f g, ∃ X, (A₅ f g).IsTargetLegCorrection X)
    (h6 : ∀ f g, ∃ X, (A₆ f g).IsTargetLegCorrection X)
    (h7 : ∀ f g, ∃ X, (A₇ f g).IsTargetLegCorrection X)
    (h8 : ∀ f g, ∃ X, (A₈ f g).IsTargetLegCorrection X)
    (h : ∃ f g : Fin nf, Γ ∈ labellings (A₁ f g) ∨
      Γ ∈ labellings (A₂ f g) ∨
      Γ ∈ labellings (A₃ f g) ∨
      Γ ∈ labellings (A₄ f g) ∨
      Γ ∈ labellings (A₅ f g) ∨
      Γ ∈ labellings (A₆ f g) ∨
      Γ ∈ labellings (A₇ f g) ∨
      Γ ∈ labellings (A₈ f g)) : ¬ Γ.IsDIS := by
  have key : ∀ {Γ₀ : CutGraph nf}, (∃ X, Γ₀.IsTargetLegCorrection X) → Γ ∈ labellings Γ₀ → ¬ Γ.IsDIS :=
    fun hX h => hX.elim fun _ hX => not_isDIS_of_mem_labellings h hX
  obtain ⟨f, g, h | h | h | h | h | h | h | h⟩ := h
  · exact key (h1 f g) h
  · exact key (h2 f g) h
  · exact key (h3 f g) h
  · exact key (h4 f g) h
  · exact key (h5 f g) h
  · exact key (h6 f g) h
  · exact key (h7 f g) h
  · exact key (h8 f g) h

/-- **[R.15a.3.E.h2n15] No N4 graph is a DIS graph:** its bubble is a correction on a target leg. -/
theorem not_isDIS_of_catEarsN4 {Γ : CutGraph nf} (h : catEarsN4 Γ) : ¬ Γ.IsDIS :=
  not_isDIS_of_families catEarsSelfEnergyLeftFG catEarsSelfEnergyLeftCut catEarsSelfEnergyLeft'FG catEarsSelfEnergyLeft'Cut catEarsSelfEnergyRightFG catEarsSelfEnergyRightCut catEarsSelfEnergyRight'FG catEarsSelfEnergyRight'Cut
    isTargetLegCorrection_catEarsSelfEnergyLeftFG
    isTargetLegCorrection_catEarsSelfEnergyLeftCut
    isTargetLegCorrection_catEarsSelfEnergyLeft'FG
    isTargetLegCorrection_catEarsSelfEnergyLeft'Cut
    isTargetLegCorrection_catEarsSelfEnergyRightFG
    isTargetLegCorrection_catEarsSelfEnergyRightCut
    isTargetLegCorrection_catEarsSelfEnergyRight'FG
    isTargetLegCorrection_catEarsSelfEnergyRight'Cut h

end DISFact.CtGraphs
