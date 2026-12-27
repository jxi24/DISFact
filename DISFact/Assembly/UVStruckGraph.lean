import DISFact.Assembly.PartnerIdentityAnti
import DISFact.Assembly.RelabelPairPre
import DISFact.Assembly.RouteVertex
import DISFact.Assembly.UVClassify
import DISFact.Assembly.UVVertexSideSum
import DISFact.Assembly.WitnessStruckApprox
import DISFact.Assembly.WitnessStruckTarget
import DISFact.Assembly.WitnessStruckVirtual

/-!
# [R.15a.3.p3.s10], [R.15a.3.p3.s55]–[R.15a.3.p3.s61], [R.15a.3.p3.s133]–[R.15a.3.p3.s135] The four virtual cuts of the struck line (B95)

The four graphs in one form `seG f left a`: loop left of the cut for `left`, quark flow for `a`. The momenta (on `2`, `4`, `6`, `7`
along the quark line, the same for both flows), the only region, and the routing facts of every labelling.
-/

namespace DISFact

open CtGraphs DISFact.GE

/-- **[R.15a.3.p3.s133] Common form of the four virtual cuts of the struck line:** loop left of the cut for `left`, quark flow
for `a`. -/
abbrev seG {nf : ℕ} (f : Fin nf) (left a : Bool) : CutGraph nf :=
  ⟨{ (selfEnergyCutLeft f).g with
      field := fun h => cond a ((selfEnergyCutLeft f).g.field h) ((selfEnergyCutLeft f).g.field h).dual },
    ![true, true, false, left, left]⟩

/-- **[R.15a.3.p3.s133]** The four graphs are DIS graphs. -/
theorem seG_isDIS {nf : ℕ} (f : Fin nf) (left a : Bool) : (seG f left a).IsDIS := by
  have h : seG f left a ∈ disGraphs nf 2 := by
    cases left <;> cases a
    exacts [antiSelfEnergyCutRight_mem_disGraphs f, selfEnergyCutRight_mem_disGraphs f, antiSelfEnergyCutLeft_mem_disGraphs f,
      selfEnergyCutLeft_mem_disGraphs f]
  simp only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at h
  exact h.1

/-- **[R.15a.3.p3.s10]** The four graphs are struck-line graphs [P5.V.d2]: lines `2`, `4`, `7`, gluon `6` along the quark flow,
their pairs `11`, `8`, `5`, `9` along the antiquark flow. -/
theorem seG_struckGraph {nf : ℕ} (f : Fin nf) (left a : Bool) :
    StruckGraph (seG f left a) f (0 : Fin 5) (cond a 3 4 : Fin 5) (cond a 4 3 : Fin 5) (cond a 1 2 : Fin 5) (cond a 2 1 : Fin 5)
      (cond a 2 11 : Fin 12) (cond a 4 8 : Fin 12) (cond a 7 5 : Fin 12) (cond a 6 9 : Fin 12) (cond a 0 1 : Fin 12)
      (cond a 10 3 : Fin 12) := by
  have hD := (seG_isDIS f left a).wf
  have hu : ∀ h h' : Fin 12, (seG f left a).g.vtx h = (seG f left a).g.vtx h' →
      (seG f left a).g.field h = (seG f left a).g.field h' → h = h' := by
    clear hD
    intro h h'
    cases a <;> fin_cases h <;> fin_cases h' <;> simp [FieldKind.dual]
  cases a <;> exact
  { legs :=
      { wf := hD
        hpq := by simp
        Vp := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun h h' h1 h2 h3 => hu h h' (h1.trans h2.symm) h3⟩
        Vq := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun h h' h1 h2 h3 => hu h h' (h1.trans h2.symm) h3⟩
        fa := rfl
        ap := by simp
        aq := by simp
        cp := by simp
        cq := by simp
        ka := by simp
        kc := by simp }
    nodup := by simp
    cover := by intro w; fin_cases w <;> simp
    uniq := hu
    lines := by intro h; fin_cases h <;> simp
    kT := rfl, kx := rfl, ky := rfl, ax := rfl, cy := rfl, fl := rfl, lT := rfl, lx := rfl, fr := rfl, ry := rfl
    rT := rfl }

/-- **[R.15a.3.p3.s55]** Conservation on the four graphs, with the line `7` as reference. -/
theorem seG_coeffs {nf : ℕ} {f : Fin nf} {left a : Bool} (R : MomentumRouting (seG f left a)) :
    (∀ j, R.loopCoeff 7 j = R.loopCoeff 4 j + R.loopCoeff 6 j ∧ R.loopCoeff 2 j = R.loopCoeff 7 j ∧
      R.loopCoeff 0 j = R.loopCoeff 7 j ∧ R.loopCoeff 1 j = -R.loopCoeff 7 j ∧ R.loopCoeff 3 j = -R.loopCoeff 7 j ∧
      R.loopCoeff 5 j = -R.loopCoeff 7 j ∧ R.loopCoeff 8 j = -R.loopCoeff 4 j ∧ R.loopCoeff 9 j = -R.loopCoeff 6 j ∧
      R.loopCoeff 10 j = R.loopCoeff 7 j ∧ R.loopCoeff 11 j = -R.loopCoeff 7 j) ∧
    R.qCoeff 7 = R.qCoeff 4 + R.qCoeff 6 ∧ R.qCoeff 2 = R.qCoeff 7 ∧ R.qCoeff 0 = R.qCoeff 7 + -1 ∧
      R.qCoeff 1 = -(R.qCoeff 7 + -1) := by
  constructor
  · intro j
    have c : ∀ v, ∑ h ∈ (seG f left a).g.halfEdgesAt v, R.loopCoeff h j = 0 := fun v => by
      rw [← Finset.sum_apply, R.cons_loop]; rfl
    have c0 := c (0 : Fin 5)
    have c1 := c (1 : Fin 5)
    have c2 := c (2 : Fin 5)
    have c3 := c (3 : Fin 5)
    simp [FGraph.halfEdgesAt, Finset.sum_filter, Fin.sum_univ_succ] at c0 c1 c2 c3
    have p0 : R.loopCoeff 3 j = -R.loopCoeff 0 j := congrFun (R.pair_loop 0) j
    have p1 : R.loopCoeff 10 j = -R.loopCoeff 1 j := congrFun (R.pair_loop 1) j
    have p2 : R.loopCoeff 5 j = -R.loopCoeff 2 j := congrFun (R.pair_loop 2) j
    have p4 : R.loopCoeff 8 j = -R.loopCoeff 4 j := congrFun (R.pair_loop 4) j
    have p6 : R.loopCoeff 9 j = -R.loopCoeff 6 j := congrFun (R.pair_loop 6) j
    have p7 : R.loopCoeff 11 j = -R.loopCoeff 7 j := congrFun (R.pair_loop 7) j
    omega
  · have c0 := R.cons_q (0 : Fin 5)
    have c1 := R.cons_q (1 : Fin 5)
    have c2 := R.cons_q (2 : Fin 5)
    have c3 := R.cons_q (3 : Fin 5)
    simp [FGraph.halfEdgesAt, Finset.sum_filter, Fin.sum_univ_succ, qSource, VertexKind.photonFlavor] at c0 c1 c2 c3
    have q0 : R.qCoeff 3 = -R.qCoeff 0 := R.pair_q 0
    have q1 : R.qCoeff 10 = -R.qCoeff 1 := R.pair_q 1
    have q2 : R.qCoeff 5 = -R.qCoeff 2 := R.pair_q 2
    have q7 : R.qCoeff 11 = -R.qCoeff 7 := R.pair_q 7
    omega

/-- **[R.15a.3.p3.s55]** A `StruckBasis` in terms of the lines `6` and `7`. -/
theorem seG_basis {nf : ℕ} {f : Fin nf} {left a : Bool} {R : MomentumRouting (seG f left a)} {o u : Fin (seG f left a).g.loops}
    (B : StruckBasis R (cond a 2 11 : Fin 12) (cond a 6 9 : Fin 12) u o) :
    (R.loopCoeff 6 u = 1 ∨ R.loopCoeff 6 u = -1) ∧ R.loopCoeff 6 o = 0 ∧ R.loopCoeff 7 u = 0 ∧
      (R.loopCoeff 7 o = 1 ∨ R.loopCoeff 7 o = -1) := by
  obtain ⟨-, -, gg, gt, ag, at'⟩ := B
  have h1 := (seG_coeffs R).1 u
  have h2 := (seG_coeffs R).1 o
  cases a <;> simp only [cond_true, cond_false] at gg gt ag at' <;> omega

/-- **[R.15a.3.p3.s134]** The chain of the four graphs, with its gluon line `6`–`9` (as [R.15a.3.p2.v60]). -/
theorem seG_chain {nf : ℕ} (f : Fin nf) (left a : Bool) :
    OneGluonChain (seG f left a) (0 : Fin 5) (6 : Fin 12) (cond a [0, 2, 4, 7, 10] [1, 11, 8, 5, 3] : List (Fin 12)) where
  line :=
    { inner := by
        refine eq_singleton_of_mem_iff (((List.nodup_finRange _).filter _).filter _) fun x => ?_
        refine (mem_innerGluonReps_iff x).trans ?_
        cases a <;> fin_cases x <;> simp (config := {decide := true}) [FieldKind.dual]
      tgt := by
        refine List.eq_nil_iff_forall_not_mem.2 fun x hx => ?_
        rw [mem_tgtGluonReps_iff] at hx
        revert hx
        cases a <;> fin_cases x <;> simp (config := {decide := true}) [FieldKind.dual]
      sym := by cases a <;> intro h <;> fin_cases h <;> simp [FieldKind.dual]
      fix := by intro h; fin_cases h <;> simp (config := {decide := true}) }
  target := by intro v; fin_cases v <;> simp (config := {decide := true})
  legs := ⟨(0 : Fin 12), (1 : Fin 12), .refl _, rfl, rfl⟩
  start := by
    cases a
    · exact ⟨(1 : Fin 12), by simp (config := {decide := true}) [hList, List.finRange_succ, List.filter, FieldKind.dual]⟩
    · exact ⟨(0 : Fin 12), by simp (config := {decide := true}) [hList, List.finRange_succ, List.filter]⟩
  slots v := by
    refine ⟨?_, ?_, fun f' => slots_of_nodup ?_ f'⟩
    · fin_cases v <;> simp (config := {decide := true}) [isPdfOp]
    · fin_cases v <;> simp (config := {decide := true})
    · cases a <;> fin_cases v <;> simp (config := {decide := true}) [hList, List.finRange_succ, FieldKind.dual]
  colour σ h := by
    cases a <;> unfold pairColorFactor <;> fin_cases h <;> simp [FieldKind.dual] <;> split_ifs <;> simp_all [eq_comm]
  acyclic := by
    cases a <;> intro h <;> fin_cases h <;> simp (config := {decide := true})
      [walkQuark, nextQuark, findField, hList, List.finRange_succ, List.filter, FieldKind.dual]
  verts := by
    cases a <;> simp (config := {decide := true}) [ChainVerts, findField, hList, List.finRange_succ, List.filter,
      FieldKind.dual]
  sign := by
    cases a <;> simp (config := {decide := true}) [chainSg, vSg, findField, hList, List.finRange_succ, List.filter,
      FieldKind.dual]
  chain k R hk := by
    cases a <;> simp (config := {decide := true}) [openChain, hList, walkQuark, nextQuark, findField, List.finRange_succ,
      List.find?, List.filter, Term.base, hk, FieldKind.dual]

/-- **[R.15a.3.p3.s55]** The only cut line is `7` (loop left) or `2` (loop right). -/
theorem seG_cutReps {nf : ℕ} (f : Fin nf) (left a : Bool) :
    cutReps (Γ := seG f left a) = [(cond left 7 2 : Fin 12)] := by
  cases left <;> cases a <;> simp (config := {decide := true}) [cutReps, Canon.isCut, List.finRange_succ, FieldKind.dual]

/-- **[R.15a.3.p3.s55]** No counterterm vertex. -/
theorem seG_noCt {nf : ℕ} (f : Fin nf) (left a : Bool) : hasCt (Γ := seG f left a) = false := by
  simp (config := {decide := true}) [hasCt, List.finRange_succ, VertexKind.ctOrder]

/-- **[R.15a.3.p3.s135]** `{0}` is the only region of the four graphs: a loop vertex in `A` would give two quark attachments
on one side. -/
theorem seG_region {nf : ℕ} (f : Fin nf) (left a : Bool) (R : Region (seG f left a)) : R.A = ({0} : Finset (Fin 5)) := by
  have h0 := R.2.target_mem (0 : Fin 5) rfl
  have h1 := R.2.current_not_mem (1 : Fin 5) f rfl
  have h2 := R.2.current_not_mem (2 : Fin 5) f rfl
  have s1 : (seG f left a).side (1 : Fin 5) = true := rfl
  have s2 : (seG f left a).side (2 : Fin 5) = false := rfl
  have h3 : (3 : Fin 5) ∉ R.1 := fun h3 => by
    have h := R.2.attach_one_quark true (0 : Fin 12)
      (by simp only [CutGraph.attachments, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨h0, h1, s1⟩) (5 : Fin 12)
      (by simp only [CutGraph.attachments, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨h3, h1, s1⟩)
      (by cases a <;> trivial) (by cases a <;> trivial)
    exact absurd (h : (0 : Fin 12) = 5) (show ¬ (0 : Fin 12) = 5 by decide)
  have h4 : (4 : Fin 5) ∉ R.1 := fun h4 => by
    have h := R.2.attach_one_quark false (1 : Fin 12)
      (by simp only [CutGraph.attachments, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨h0, h2, s2⟩) (7 : Fin 12)
      (by simp only [CutGraph.attachments, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨h4, h2, s2⟩)
      (by cases a <;> trivial) (by cases a <;> trivial)
    exact absurd (h : (1 : Fin 12) = 7) (show ¬ (1 : Fin 12) = 7 by decide)
  change R.1 = ({0} : Finset (Fin 5))
  refine Finset.eq_singleton_iff_unique_mem.2 ⟨h0, fun v hv => ?_⟩
  fin_cases v
  exacts [rfl, absurd hv h1, absurd hv h2, absurd hv h3, absurd hv h4]

/-- **[R.15a.3.p3.s60]** The clause [RG.5a] for the target, loop left. -/
theorem selfEnergyCutLeft_noTargetSelfEnergy {nf : ℕ} (f : Fin nf) :
    (selfEnergyCutLeft f).NoTargetSelfEnergy ({0} : Finset (Fin 5)) := of_decide_eq_true rfl

/-- **[R.15a.3.p3.s60]** The clause [RG.5a] for the target, loop right. -/
theorem selfEnergyCutRight_noTargetSelfEnergy {nf : ℕ} (f : Fin nf) :
    (selfEnergyCutRight f).NoTargetSelfEnergy ({0} : Finset (Fin 5)) := of_decide_eq_true rfl

/-- **[R.15a.3.p3.s60]** The clause [RG.5a] for the target. -/
theorem seG_noTargetSelfEnergy {nf : ℕ} (f : Fin nf) (left : Bool) :
    (⟨(selfEnergyCutLeft f).g, ![true, true, false, left, left]⟩ : CutGraph nf).NoTargetSelfEnergy ({0} : Finset (Fin 5)) := by
  cases left
  exacts [selfEnergyCutRight_noTargetSelfEnergy f, selfEnergyCutLeft_noTargetSelfEnergy f]

/-- **[R.15a.3.p3.s60]** The clause [RG.5b] for the target. -/
theorem seG_hardPhoton {nf : ℕ} (f : Fin nf) (left : Bool) : (⟨(selfEnergyCutLeft f).g, ![true, true, false, left, left]⟩ : CutGraph nf).HardPhoton ({0} : Finset (Fin 5)) := by
  cases left <;> exact of_decide_eq_true rfl

/-- **[R.15a.3.p3.s60]** The target alone is a region of the four graphs. -/
theorem seG_isRegion_target {nf : ℕ} (f : Fin nf) (left a : Bool) : (seG f left a).IsRegion ({0} : Finset (Fin 5)) := by
  have key : (⟨(selfEnergyCutLeft f).g, ![true, true, false, left, left]⟩ : CutGraph nf).IsRegion ({0} : Finset (Fin 5)) := by
    have hT : (⟨(selfEnergyCutLeft f).g, ![true, true, false, left, left]⟩ : CutGraph nf).attachments ({0} : Finset (Fin 5)) true = {0} := by
      ext h; fin_cases h <;> simp [CutGraph.attachments]
    have hF : (⟨(selfEnergyCutLeft f).g, ![true, true, false, left, left]⟩ : CutGraph nf).attachments ({0} : Finset (Fin 5)) false = {1} := by
      ext h; fin_cases h <;> simp [CutGraph.attachments]
    have hLT : (⟨(selfEnergyCutLeft f).g, ![true, true, false, left, left]⟩ : CutGraph nf).targetLegs true = {0} := by
      ext h; fin_cases h <;> simp [CutGraph.targetLegs]
    have hLF : (⟨(selfEnergyCutLeft f).g, ![true, true, false, left, left]⟩ : CutGraph nf).targetLegs false = {1} := by
      ext h; fin_cases h <;> simp [CutGraph.targetLegs]
    exact
    { target_mem := by intro v hv; fin_cases v <;> simp_all
      current_not_mem := by intro v f' hv; fin_cases v <;> simp_all
      A_connected := FGraph.inducedConnected_of_root _ _ 0 fun v hv => by
        fin_cases v <;> simp at hv
        rfl
      H_connected := FGraph.inducedConnected_of_root _ _ 1 fun v hv => by
        fin_cases v <;> simp at hv
        · rfl
        · exact .tail (.tail (.single ⟨by simp, by simp, 2, rfl, rfl⟩) ⟨by simp, by simp, 4, rfl, rfl⟩)
            ⟨by simp, by simp, 7, rfl, rfl⟩
        · exact .single ⟨by simp, by simp, 2, rfl, rfl⟩
        · exact .tail (.single ⟨by simp, by simp, 2, rfl, rfl⟩) ⟨by simp, by simp, 4, rfl, rfl⟩
      attach_nonempty := by intro s; cases s <;> simp [hT, hF]
      attach_parton := by
        intro s h hh; cases s <;> simp only [hT, hF, Finset.mem_singleton] at hh <;> subst hh <;>
          trivial
      attach_one_quark := by
        intro s h hh h' hh' _ _
        cases s <;> simp only [hT, hF, Finset.mem_singleton] at hh hh' <;> rw [hh, hh']
      attach_not_cut := by
        intro s h hh
        cases s <;> simp only [hT, hF, Finset.mem_singleton] at hh <;> subst hh <;>
          simp [CutGraph.IsCut]
      target_one_quark := by
        intro s h hh h' hh' _ _
        cases s <;> simp only [hLT, hLF, Finset.mem_singleton] at hh hh' <;> rw [hh, hh']
      target_no_ghost := by
        intro s h hh
        cases s <;> simp only [hLT, hLF, Finset.mem_singleton] at hh <;> subst hh <;>
          simp [CutGraph.isGhostLike]
      no_target_selfEnergy := seG_noTargetSelfEnergy f left
      H_photon := seG_hardPhoton f left }
  cases a
  · exact (CutGraph.isRegion_dual_fields _ _).2 key
  · exact key

/-- **[R.15a.3.p3.s60]** Both passes of [GE.7] see the current vertices, the quark-line pass sees the loop vertices. -/
theorem seG_seen {nf : ℕ} (f : Fin nf) (left a : Bool) (σV : Equiv.Perm (Fin (seG f left a).g.nV))
    (σH : Equiv.Perm (Fin (seG f left a).g.nH)) :
    (Seen (seG f left a) σV σH 5 (1 : Fin 5) ∧ Seen (seG f left a) σV σH 5 (2 : Fin 5)) ∧
      SeenK (seG f left a) σV σH 5 (3 : Fin 5) ∧ SeenK (seG f left a) σV σH 5 (4 : Fin 5) := by
  have hq : ∀ h : Fin 12, h ≠ 6 → h ≠ 9 → Canon.isQuarkLine (seG f left a) h = true := by
    clear σV σH
    cases a <;> intro h h1 h2 <;> fin_cases h <;> first | rfl | exact absurd rfl h1 | exact absurd rfl h2
  constructor
  · obtain ⟨w, hw, h0⟩ := exists_seen_photon (Γ := seG f left a) (σV := σV) (σH := σH) (u := (1 : Fin 5)) rfl
    have hw' : w = (1 : Fin 5) ∨ w = (2 : Fin 5) := by
      fin_cases w <;> first | exact Or.inl rfl | exact Or.inr rfl | exact absurd hw (by simp [VertexKind.photonFlavor])
    rcases hw' with rfl | rfl
    · have h3 : Seen (seG f left a) σV σH 1 (3 : Fin 5) := Seen.step (Γ := seG f left a) (n := 0) (5 : Fin 12) rfl h0
      have h4 : Seen (seG f left a) σV σH 2 (4 : Fin 5) := Seen.step (Γ := seG f left a) (n := 1) (8 : Fin 12) rfl h3
      have h2 : Seen (seG f left a) σV σH 3 (2 : Fin 5) := Seen.step (Γ := seG f left a) (n := 2) (11 : Fin 12) rfl h4
      exact ⟨h0.succ.succ.succ.succ.succ, h2.succ.succ⟩
    · have h4 : Seen (seG f left a) σV σH 1 (4 : Fin 5) := Seen.step (Γ := seG f left a) (n := 0) (7 : Fin 12) rfl h0
      have h3 : Seen (seG f left a) σV σH 2 (3 : Fin 5) := Seen.step (Γ := seG f left a) (n := 1) (4 : Fin 12) rfl h4
      have h1 : Seen (seG f left a) σV σH 3 (1 : Fin 5) := Seen.step (Γ := seG f left a) (n := 2) (2 : Fin 12) rfl h3
      exact ⟨h1.succ.succ, h0.succ.succ.succ.succ.succ⟩
  · obtain ⟨w, hw, h0⟩ := exists_rootInit_photon (Γ := seG f left a) (σV := σV) (σH := σH) (u := (1 : Fin 5)) rfl
    have h0 : SeenK (seG f left a) σV σH 0 w := h0
    have hw' : w = (1 : Fin 5) ∨ w = (2 : Fin 5) := by
      fin_cases w <;> first | exact Or.inl rfl | exact Or.inr rfl | exact absurd hw (by simp [VertexKind.photonFlavor])
    rcases hw' with rfl | rfl
    · have h3 : SeenK (seG f left a) σV σH 1 (3 : Fin 5) := SeenK.step (Γ := seG f left a) (n := 0) (5 : Fin 12) (hq _ (by decide) (by decide)) rfl h0
      have h4 : SeenK (seG f left a) σV σH 2 (4 : Fin 5) := SeenK.step (Γ := seG f left a) (n := 1) (8 : Fin 12) (hq _ (by decide) (by decide)) rfl h3
      exact ⟨h3.succ.succ.succ.succ, h4.succ.succ.succ⟩
    · have h4 : SeenK (seG f left a) σV σH 1 (4 : Fin 5) := SeenK.step (Γ := seG f left a) (n := 0) (7 : Fin 12) (hq _ (by decide) (by decide)) rfl h0
      have h3 : SeenK (seG f left a) σV σH 2 (3 : Fin 5) := SeenK.step (Γ := seG f left a) (n := 1) (4 : Fin 12) (hq _ (by decide) (by decide)) rfl h4
      exact ⟨h3.succ.succ.succ, h4.succ.succ.succ.succ⟩

/-- **[R.15a.3.p3.s61]** The UV subtractions [GE.19a] of the four graphs on a `StruckBasis`. -/
theorem seG_uvSubsOf {nf : ℕ} {f : Fin nf} {left a : Bool} {R : MomentumRouting (seG f left a)}
    {o u : Fin (seG f left a).g.loops} (B : StruckBasis R (cond a 2 11 : Fin 12) (cond a 6 9 : Fin 12) u o) :
    uvSubsOf R = [⟨u, .selfEnergy⟩] := by
  obtain ⟨gg, -, cu, co⟩ := seG_basis B
  have hu := (seG_coeffs R).1 u
  have key : ∀ x : Fin (seG f left a).g.nH, (R.loopCoeff x u != 0) = (![false, false, false, false, true, false, true, false,
      true, true, false, false] : Fin 12 → Bool) x := by
    have z : ∀ x : Fin 12, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 5 ∨ x = 7 ∨ x = 10 ∨ x = 11 → R.loopCoeff x u = 0 := by
      rintro x (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> omega
    have nz : ∀ x : Fin 12, x = 4 ∨ x = 6 ∨ x = 8 ∨ x = 9 → R.loopCoeff x u ≠ 0 := by
      rintro x (rfl | rfl | rfl | rfl) <;> omega
    have hx : ∀ x : Fin 12, (x = 4 ∨ x = 6 ∨ x = 8 ∨ x = 9) ∨
        (x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 5 ∨ x = 7 ∨ x = 10 ∨ x = 11) := by decide
    intro x
    rcases hx x with h | h
    · rw [bne_iff_ne.mpr (nz x h)]
      rcases h with rfl | rfl | rfl | rfl <;> rfl
    · rw [z x h]
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  have h0 : R.loopCoeff (0 : Fin 12) o ≠ 0 := by have := (seG_coeffs R).1 o; omega
  refine filterMap_two (fun j => (B.two j).symm) _ ?_ ?_
  · dsimp only
    rw [ite_eq_left]
    refine Bool.or_eq_true_iff.mpr (Or.inl (List.any_eq_true.mpr ⟨(0 : Fin 12), ?_, rfl⟩))
    exact List.mem_filter.mpr ⟨List.mem_finRange _, by simpa using h0⟩
  · simp only [key]
    clear * -
    cases left <;> cases a <;> rfl

/-- **[R.15a.3.p3.s61] The routing facts of the four graphs in every labelling**, in the old labels. -/
theorem seG_routing_facts {nf : ℕ} (f : Fin nf) (left a : Bool) {σV : Equiv.Perm (Fin (seG f left a).g.nV)}
    {σH : Equiv.Perm (Fin (seG f left a).g.nH)} {R' : MomentumRouting ((seG f left a).relabel σV σH)}
    (hR : canonicalRoutingAvoiding ((seG f left a).relabel σV σH) ((seG f left a).relabel σV σH).regionUnion = some R') :
    ∃ o u, StruckBasis R'.unrelabel (cond a 2 11 : Fin 12) (cond a 6 9 : Fin 12) u o ∧ R'.unrelabel.qCoeff (7 : Fin 12) = 1 ∧
      uvSubsOf R'.unrelabel = [⟨u, .selfEnergy⟩] := by
  have hD := seG_isDIS f left a
  have hW := Canon.hasCutWilson_eq_false_of_isDIS hD.toIsDISBase
  obtain ⟨⟨s1, s2⟩, k3, k4⟩ := seG_seen f left a σV σH
  obtain ⟨o, ho⟩ := exists_coord_at_target_unrelabel hD.wf hW hR (a := (0 : Fin 12)) (b := (1 : Fin 12)) (by simp) rfl rfl
    s1 s2
  have hg : ∀ h : Fin 12, h = 6 ∨ h = 9 → Canon.isQuarkLine (seG f left a) h = false := by
    clear * -
    cases a <;> rintro h (rfl | rfl) <;> rfl
  obtain ⟨u, hu⟩ := exists_coord_unrelabel_of_seenK hD.wf hW hR (h := (6 : Fin 12)) (hg 6 (.inl rfl)) (hg 9 (.inr rfl)) k3 k4
  have hne : u ≠ o := by
    rintro rfl
    rcases hu with h | h <;> rcases ho with h' | h' | h' | h' <;> exact absurd (h.symm.trans h') (by simp)
  have two : ∀ j, j = u ∨ j = o := by
    have : ∀ n : ℕ, n = 2 → ∀ o u : Fin n, u ≠ o → ∀ j, j = u ∨ j = o := by
      rintro n rfl; decide
    exact this _ (by simp [FGraph.loops]) o u hne
  have B := (seG_struckGraph f left a).basis_of_coord R'.unrelabel two hne
    (by clear * - hu; cases a; exacts [hu.symm, hu])
    (by clear * - ho; cases a <;> rcases ho with h | h | h | h <;>
          first | exact .inl h | exact .inr (.inl h) | exact .inr (.inr (.inl h)) | exact .inr (.inr (.inr h)))
  refine ⟨o, u, B, ?_, seG_uvSubsOf B⟩
  have q0 : R'.unrelabel.qCoeff (0 : Fin 12) = 0 := by
    refine canonicalRoutingAvoiding_qAvoids _ _ R' hR (σH (0 : Fin 12)) ?_
    have h1 : (seG f left a).g.vtx (0 : Fin 12) ∈ (seG f left a).regionUnion :=
      CutGraph.A_subset_regionUnion (Γ := seG f left a)
        (⟨({0} : Finset (Fin 5)), seG_isRegion_target f left a⟩ : Region (seG f left a)) (Finset.mem_singleton_self _)
    rw [relabel_vtx]
    exact (mem_regionUnion_relabel _).mpr h1
  have := (seG_coeffs R'.unrelabel).2
  omega

end DISFact
