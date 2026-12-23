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

/-- **[R.15a.3.p2.v10]** Relabelling back by the inverse permutations gives the original graph. -/
theorem relabel_relabel_symm (Γ : CutGraph nf) (σV : Equiv.Perm (Fin Γ.g.nV))
    (σH : Equiv.Perm (Fin Γ.g.nH)) : (Γ.relabel σV σH).relabel σV.symm σH.symm = Γ := by
  revert σV σH
  obtain ⟨⟨nV, nH, vtx, kind, pair, hp, field⟩, side⟩ := Γ
  intro (σV : Equiv.Perm (Fin nV)) (σH : Equiv.Perm (Fin nH))
  simp only [CutGraph.relabel, Equiv.symm_symm]
  congr
  · funext x
    exact (congrArg σV.symm (congrArg σV (congrArg vtx (σH.symm_apply_apply x)))).trans
      (σV.symm_apply_apply _)
  · funext x; exact congrArg kind (σV.symm_apply_apply x)
  · funext x
    exact (congrArg σH.symm (congrArg σH (congrArg pair (σH.symm_apply_apply x)))).trans
      (σH.symm_apply_apply _)
  · funext x; exact congrArg field (σH.symm_apply_apply x)
  · funext x; exact congrArg side (σV.symm_apply_apply x)

/-- **[R.15a.3.p2.v11]** If a labelling has no correction on a single target leg [G.20c], neither
has the representative. -/
theorem noTargetLeg_of_mem_labellings {Γ₀ Γ : CutGraph nf} (hΓ : Γ ∈ CtGraphs.labellings Γ₀)
    (H : Γ.NoTargetLegCorrection) : Γ₀.NoTargetLegCorrection := by
  classical
  obtain ⟨σ, -, rfl⟩ := Finset.mem_image.mp hΓ
  have := H.relabel σ.1.symm σ.2.symm
  rwa [relabel_relabel_symm] at this

/-- **[R.15a.3.p2.v11b]** A labelling of a graph with a correction on a single target leg is not
a DIS graph. -/
theorem not_mem_disGraphs_of_mem_labellings {Γ₀ Γ : CutGraph nf}
    (h0 : ¬ Γ₀.NoTargetLegCorrection) (h : Γ ∈ CtGraphs.labellings Γ₀) (k : ℕ) :
    Γ ∉ disGraphs nf k := by
  intro hΓ
  obtain ⟨hD, -⟩ := (Set.Finite.mem_toFinset _).mp hΓ
  exact h0 (noTargetLeg_of_mem_labellings h hD.no_target_leg)

/-- **[R.15a.3.p2.v13]** The self-energy disjunct of [R.15a.3.p3.h7w12] does not occur for a
DIS graph outside the struck-line class: the four target-leg skeletons `G₁`–`G₄` have a correction
on a target leg, so their labellings are not DIS graphs ([R.15a.3.p2.v11b], with
[R.15a.3.p2.v9]); the four cut-line ones `G₅`–`G₈` are struck ([R.15a.3.p2.v5],
[R.15a.3.p2.v2]). Stated for general graphs: the skeletons are `abbrev`s, and naming a labelling
hypothesis of one of them makes `whnf` unfold `labellings`. -/
theorem selfEnergy_classes_absurd {Γ G₁ G₂ G₃ G₄ G₅ G₆ G₇ G₈ : CutGraph nf} {k : ℕ}
    (hΓ : Γ ∈ disGraphs nf k) (hns : ¬ StruckClass Γ)
    (n₁ : ¬ G₁.NoTargetLegCorrection) (n₂ : ¬ G₂.NoTargetLegCorrection)
    (n₃ : ¬ G₃.NoTargetLegCorrection) (n₄ : ¬ G₄.NoTargetLegCorrection)
    (s₅ : StruckClass G₅) (s₆ : StruckClass G₆) (s₇ : StruckClass G₇) (s₈ : StruckClass G₈)
    (h : Γ ∈ CtGraphs.labellings G₁ ∨ Γ ∈ CtGraphs.labellings G₂ ∨ Γ ∈ CtGraphs.labellings G₃ ∨
      Γ ∈ CtGraphs.labellings G₄ ∨ Γ ∈ CtGraphs.labellings G₅ ∨ Γ ∈ CtGraphs.labellings G₆ ∨
      Γ ∈ CtGraphs.labellings G₇ ∨ Γ ∈ CtGraphs.labellings G₈) : False := by
  rcases h with h | h | h | h | h | h | h | h
  · exact not_mem_disGraphs_of_mem_labellings n₁ h k hΓ
  · exact not_mem_disGraphs_of_mem_labellings n₂ h k hΓ
  · exact not_mem_disGraphs_of_mem_labellings n₃ h k hΓ
  · exact not_mem_disGraphs_of_mem_labellings n₄ h k hΓ
  · exact hns ((struckClass_of_mem_labellings h).2 s₅)
  · exact hns ((struckClass_of_mem_labellings h).2 s₆)
  · exact hns ((struckClass_of_mem_labellings h).2 s₇)
  · exact hns ((struckClass_of_mem_labellings h).2 s₈)

set_option linter.constructorNameAsVariable false in
/-- **[R.15a.3.p2.v15] (V3)** A `Keep` graph in `disGraphs nf 2` outside the struck-line class,
without counterterm vertices, with a `uvSub` entry is a labelling of a vertex skeleton
([R.15a.3.p3.h7w12] with [R.15a.3.p2.v13]). -/
theorem vertex_classify_of_entry {Γ : CutGraph nf} (hΓ : Γ ∈ disGraphs nf 2)
    (hct : ∀ v, (Γ.g.kind v).ctOrder = none) (hkeep : Keep Γ) (hns : ¬ StruckClass Γ)
    (R : GE.MomentumRouting Γ) {e : GE.UVSub Γ} (he : e ∈ GE.uvSubsOf R) :
    ∃ f, Γ ∈ CtGraphs.labellings (CtGraphs.vertexLeft f) ∨
      Γ ∈ CtGraphs.labellings (CtGraphs.antiVertexLeft f) ∨
      Γ ∈ CtGraphs.labellings (CtGraphs.vertexRight f) ∨
      Γ ∈ CtGraphs.labellings (CtGraphs.antiVertexRight f) := by
  obtain ⟨f, hf⟩ := CtGraphs.GE.entry_classify hΓ hct hkeep R he (uvKind_cases e.kind)
  refine ⟨f, hf.resolve_right fun hse => ?_⟩
  exact selfEnergy_classes_absurd hΓ hns (selfEnergyLeft_not_noTargetLeg f).1
    (selfEnergyLeft_not_noTargetLeg f).2 (selfEnergyRight_not_noTargetLeg f).1
    (selfEnergyRight_not_noTargetLeg f).2 (selfEnergyCutLeft_struckClass f)
    (antiSelfEnergyCutLeft_struckClass f) (selfEnergyCutRight_struckClass f)
    (antiSelfEnergyCutRight_struckClass f) hse

/-- **[R.15a.3.p2.v14] (V4)** An order-two `Keep` DIS graph whose counterterm is a `ctQuark` is in
the struck-line class: a target leg ending at the insertion would make it a correction on a
single target leg [G.20c6], so both target legs end at a current. -/
theorem ctQuark_struckClass {Γ : CutGraph nf} (hD : Γ.IsDIS) (hkeep : Keep Γ)
    (v : Fin Γ.g.nV) (f : Fin nf) (hv : Γ.g.kind v = .ctQuark f 1)
    (hpow : ∀ w, w ≠ v → (Γ.g.kind w).gPower = 0) : StruckClass Γ := by
  classical
  have hv' : Γ.g.kind v = .ctCurrent f 1 ∨ Γ.g.kind v = .ctQuark f 1 := .inr hv
  obtain ⟨u, p, q, a, b, htgt, -, -, -, -, -, -, cover0, -, -, -, -, hna, hnb, hab⟩ :=
    CtGraphs.ctSetup hD hkeep v f hv' hpow
  have pinv := Γ.g.pair_invol
  have key : ∀ h, Γ.g.vtx h = u → Γ.g.vtx (Γ.g.pair h) ≠ v := by
    intro h hh hvt
    have hkt : Γ.g.kind (Γ.g.vtx (Γ.g.pair h)) ≠ .target := by rw [hvt, hv]; simp
    have ht' : Γ.g.kind (Γ.g.vtx (Γ.g.pair (Γ.g.pair h))) = .target := by
      rw [pinv, hh]; exact (htgt u).2 rfl
    have hok : Γ.LegVertexOK v := ⟨by simp [hv], by simp [hv], by simp [hv], by simp [hv]⟩
    by_cases hl : ∃ l, Γ.g.vtx l = v ∧ l ≠ Γ.g.pair h
    · obtain ⟨l, hl1, hl2⟩ := hl
      refine hD.no_target_leg {v} (CutGraph.isTargetLegCorrection_singleton Γ hok l hvt ht'
        fun h' hh' => ?_)
      rcases CtGraphs.cover_two hD v f hv' hpow hkt (hl1.trans hvt.symm) hl2 h'
        (hh'.trans hvt.symm) with e | e
      · exact .inl (e ▸ ht')
      · exact .inr e
    · push Not at hl
      exact hD.no_target_leg {v} (CutGraph.isTargetLegCorrection_singleton Γ hok (Γ.g.pair h) hvt
        ht' fun h' hh' => .inr (hl h' hh'))
  intro h hh
  have hu : Γ.g.vtx h = u := (htgt _).1 hh
  have hwu : Γ.g.vtx (Γ.g.pair h) ≠ u := by
    intro e
    rcases hab h hu with rfl | rfl
    · exact hna ((htgt _).2 e)
    · exact hnb ((htgt _).2 e)
  rcases cover0 (Γ.g.vtx (Γ.g.pair h)) with e | e | ⟨g, e⟩
  · exact absurd e hwu
  · exact absurd e (key h hu)
  · exact ⟨g, e⟩

set_option linter.constructorNameAsVariable false in
/-- **[R.15a.3.p2.v16] (V5, classification)** A `Keep` graph in `disGraphs nf 2` outside the
struck-line class is a labelling of one of the 8 classes of a flavor (4 vertex skeletons, 4
`ctCurrent` handbags), or has a `ctGluon`/`ctGhost` vertex, or has no counterterm vertex and no
`uvSub` entry. The `ctQuark` graphs are struck ([R.15a.3.p2.v14]); the self-energies drop out by
[R.15a.3.p2.v15]. -/
theorem vertexClass_cases {Γ : CutGraph nf} (hΓ : Γ ∈ disGraphs nf 2) (hkeep : Keep Γ)
    (hns : ¬ StruckClass Γ) :
    (∃ f, (Γ ∈ CtGraphs.labellings (CtGraphs.vertexLeft f) ∨
        Γ ∈ CtGraphs.labellings (CtGraphs.antiVertexLeft f) ∨
        Γ ∈ CtGraphs.labellings (CtGraphs.vertexRight f) ∨
        Γ ∈ CtGraphs.labellings (CtGraphs.antiVertexRight f)) ∨
      (Γ ∈ CtGraphs.labellings (CtGraphs.ctCurrentLeft f) ∨
        Γ ∈ CtGraphs.labellings (CtGraphs.ctCurrentRight f) ∨
        Γ ∈ CtGraphs.labellings (CtGraphs.antiCtCurrentLeft f) ∨
        Γ ∈ CtGraphs.labellings (CtGraphs.antiCtCurrentRight f))) ∨
    (∃ v, Γ.g.kind v = .ctGluon 1 ∨ Γ.g.kind v = .ctGhost 1) ∨
    (GE.hasCt (Γ := Γ) = false ∧ ∀ R, GE.routing Γ = some R → GE.uvSubsOf R = []) := by
  by_cases hc : GE.hasCt (Γ := Γ) = true
  · obtain ⟨hD, -⟩ := (Set.Finite.mem_toFinset _).mp hΓ
    obtain ⟨v, hv, hpow⟩ := CtGraphs.ctVertex_of_mem_disGraphs_two hΓ hc
    rcases hv with ⟨f, hvc | hvq⟩ | hvg
    · exact .inl ⟨f, .inr (CtGraphs.mem_labellings_of_ctCurrent hD hkeep v f hvc hpow)⟩
    · exact absurd (ctQuark_struckClass hD hkeep v f hvq hpow) hns
    · exact .inr (.inl ⟨v, hvg⟩)
  · have hc' : GE.hasCt (Γ := Γ) = false := by simpa using hc
    by_cases hu : ∀ R, GE.routing Γ = some R → GE.uvSubsOf R = []
    · exact .inr (.inr ⟨hc', hu⟩)
    · push Not at hu
      obtain ⟨R, -, hR⟩ := hu
      obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil _ hR
      have h2 : ((List.finRange Γ.g.nV).any fun v => (Γ.g.kind v).ctOrder.isSome) = false := hc'
      have hct : ∀ v, (Γ.g.kind v).ctOrder = none := fun v => by
        simpa using List.any_eq_false.mp h2 v (List.mem_finRange v)
      obtain ⟨f, hf⟩ := vertex_classify_of_entry hΓ hct hkeep hns R he
      exact .inl ⟨f, .inl hf⟩

end DISFact
