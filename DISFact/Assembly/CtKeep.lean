import DISFact.Assembly.CtGraphsRegroup
import DISFact.Regions.RegionDec

/-!
# The leading-twist graph filter `Keep` (B67, project lead 2026-12-14)

B67 (decision (B), Codex proposal approved): the counterterm cancellation [R.15a.3.p2h]–[R.15a.3]
runs over the DIS cut graphs with at most one quark-like target leg per side of the cut, the
quark-like condition of [RG.5]. The graphs with more (four-quark, higher twist, Q-B60-4q) enter
[R.15a]/[R.15] through the omitted term `E` ([R.15a.3.E]).
-/

namespace DISFact

variable {nf : ℕ}

/-- **[R.15a.3.keep] Leading-twist graph filter** (B67, project lead 2026-12-14): on each side
of the cut, at most one target leg [RG.4b] is quark-like [RG.4]. -/
def Keep (Γ : CutGraph nf) : Prop :=
  ∀ s : Bool, ((Γ.targetLegs s).filter fun h => CutGraph.isQuarkLike (Γ.g.field h)).card ≤ 1

/-- **[R.15a.3.keep.h1]** `Keep` is decidable. -/
instance : DecidablePred (Keep (nf := nf)) := fun Γ => by
  unfold Keep; infer_instance

/-- **[R.15a.3.keep.h2]** `Keep` unfolded: two quark-like target legs on the same side coincide. -/
theorem keep_iff (Γ : CutGraph nf) : Keep Γ ↔ ∀ s : Bool, ∀ a,
    (Γ.g.kind (Γ.g.vtx a) = .target ∧ Γ.side (Γ.g.vtx (Γ.g.pair a)) = s) ∧
      CutGraph.isQuarkLike (Γ.g.field a) → ∀ b,
    (Γ.g.kind (Γ.g.vtx b) = .target ∧ Γ.side (Γ.g.vtx (Γ.g.pair b)) = s) ∧
      CutGraph.isQuarkLike (Γ.g.field b) → a = b := by
  unfold Keep
  refine forall_congr' fun s => ?_
  rw [Finset.card_le_one]
  simp only [Finset.mem_filter, CutGraph.targetLegs, Finset.mem_univ, true_and]

/-- **[R.15a.3.keep.h3]** `Keep` is invariant under relabelling [GE.E33ab]. -/
theorem keep_relabel (Γ : CutGraph nf) (σV : Equiv.Perm (Fin Γ.g.nV))
    (σH : Equiv.Perm (Fin Γ.g.nH)) : Keep (Γ.relabel σV σH) ↔ Keep Γ := by
  rw [keep_iff, keep_iff]
  constructor
  · intro H s a ha b hb
    exact σH.injective (H s (σH a) (by simpa using ha) (σH b) (by simpa using hb))
  · intro H s a ha b hb
    obtain ⟨a, rfl⟩ := σH.surjective a
    obtain ⟨b, rfl⟩ := σH.surjective b
    simp only [GE.relabel_vtx, GE.relabel_pair, GE.relabel_field,
      GE.relabel_kind, GE.relabel_side] at ha hb
    exact congrArg σH (H s a ha b hb)

set_option maxHeartbeats 1000000 in
/-- **[R.15a.3.keep.h3a]** The eight counterterm handbags [R.15a.3.p2f.h17] satisfy `Keep`. -/
theorem keep_repAll (f : Fin nf) (c : Fin 8) : Keep (CtGraphs.repAll f c) := by
  rw [keep_iff]
  fin_cases c <;> simp only [Fin.isValue, CtGraphs.repAll] <;>
    (intro s a ha b hb
     fin_cases a <;> simp at ha <;> fin_cases b <;> simp at hb <;> simp_all)

/-- **[R.15a.3.keep.h4]** Every labelling [R.15a.3.c9] of a counterterm handbag satisfies
`Keep`. -/
theorem keep_of_mem_labellings_repAll {f : Fin nf} {c : Fin 8} {Γ : CutGraph nf}
    (hΓ : Γ ∈ CtGraphs.labellings (CtGraphs.repAll f c)) : Keep Γ := by
  classical
  obtain ⟨σ, -, rfl⟩ := Finset.mem_image.mp hΓ
  exact (keep_relabel _ σ.1 σ.2).mpr (keep_repAll f c)

/-- **[R.15a.3.keep.h5]** A graph with a region [RG.5] satisfies `Keep` (the [RG.5] clause
`target_one_quark`). -/
theorem keep_of_region {Γ : CutGraph nf} (R : Region Γ) : Keep Γ := by
  rw [keep_iff]
  intro s a ha b hb
  exact R.2.target_one_quark s a (by simpa [CutGraph.targetLegs] using ha.1) b
    (by simpa [CutGraph.targetLegs] using hb.1) ha.2 hb.2

/-- **[R.15a.3.keep.h6]** Summing over the `Keep` graphs of a filtered set is summing the
`Keep`-truncated function. -/
theorem sum_filter_keep_filter (S : Finset (CutGraph nf)) (P : CutGraph nf → Prop)
    [DecidablePred P] (V : CutGraph nf → ℂ) :
    ∑ Γ ∈ (S.filter fun Γ => Keep Γ).filter P, V Γ =
      ∑ Γ ∈ S.filter P, if Keep Γ then V Γ else 0 := by
  rw [Finset.filter_comm, Finset.sum_filter]

/-- **[R.15a.3.struck] Struck-line class** (restatement of [R.15a.3.p2]/[R.15a.3.p3], B95 (A) and
Q-TLEG, project lead 2026-12-22): every target leg ends at a current vertex `.current f`. At
`gPower = 2` these are the graphs whose correction sits on the line between the two currents: the
struck-line self-energy (all cuts) and the cut-line `ctQuark` graphs. A vertex or rung graph has a
target leg at a `qqg` vertex, a `ctCurrent` graph one at the `ctCurrent` vertex. -/
def StruckClass (Γ : CutGraph nf) : Prop :=
  ∀ h, Γ.g.kind (Γ.g.vtx h) = .target → ∃ f, Γ.g.kind (Γ.g.vtx (Γ.g.pair h)) = .current f

/-- **[R.15a.3.struck.h1]** `StruckClass` is decidable (classically). -/
noncomputable instance : DecidablePred (StruckClass (nf := nf)) := Classical.decPred _

/-- **[R.15a.3.struck.h2]** The `ctCurrent` handbags are not in the struck-line class. -/
theorem ctCurrent_not_struckClass (f : Fin nf) : ¬ StruckClass (CtGraphs.ctCurrentLeft f) ∧
    ¬ StruckClass (CtGraphs.ctCurrentRight f) := by
  constructor
  · intro h
    obtain ⟨g, hg⟩ := h (0 : Fin 6) rfl
    simp at hg
  · intro h
    obtain ⟨g, hg⟩ := h (1 : Fin 6) rfl
    simp at hg

end DISFact
