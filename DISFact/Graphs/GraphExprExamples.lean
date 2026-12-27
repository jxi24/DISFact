import DISFact.Regions.Examples
import DISFact.Graphs.GraphExpr

/-!
# Chapter 3 — Examples: the canonical routing of the example cut graphs

The computable spanning-tree routing [GE.7p] passes its checks on the handbag
and on the one-loop real-emission graph, so `GE.routing` is the canonical routing there and
`GE.disExpr` is a single explicit term.
-/

namespace DISFact

namespace GE

set_option maxRecDepth 20000

/-- **[GE.21]** The handbag has a canonical momentum routing. -/
theorem canonicalRouting_handbag_isSome : (canonicalRouting (handbag (0 : Fin 1))).isSome = true := by
  decide

/-- **[GE.22]** The one-loop real-emission graph has a canonical momentum routing. -/
theorem canonicalRouting_realEmission_isSome :
    (canonicalRouting (realEmission (0 : Fin 1))).isSome = true := by
  decide

/-- **[GE.23]** In the canonical routing of the real-emission graph, `q` avoids the collinear
region `A = {target, both quark–gluon vertices}` ([RG.ex2c]; interface Q-I6). -/
theorem canonicalRouting_realEmission_qAvoids :
    ∀ R ∈ canonicalRouting (realEmission (0 : Fin 1)), R.QAvoids ({0, 3, 4} : Finset (Fin 5)) := by
  decide

/-- **[GE.24] The coordinates of the real-emission graph** in the cut-independent routing (B25):
the right target leg (half-edge `1`, loop `0`) and the cut gluon (half-edge `8`, loop `1`). The
cut quark line is a tree line; its `δ⁺` is solved by [GE.E14]. (Old: every cut line was a
coordinate.) -/
theorem canonicalRouting_realEmission_coord :
    ∀ R ∈ canonicalRouting (realEmission (0 : Fin 1)),
      (List.finRange (realEmission (0 : Fin 1)).g.loops).map R.coord = [1, 8] := by
  decide

/-! ### Q-I6: a labelling for which the canonical `q` path runs through the target -/

variable {nf : ℕ}

/-- **[GE.25] Left vertex correction, relabelled.** Vertices: `0` target, `1` current (left),
`2` current (right), `3`, `4` quark–gluon vertices (left). Quark line: target → `3` → `1` → `4` →
(cut) → `2` → target; gluon `3`–`4`. The half-edges are numbered so that the breadth-first sweep
from the left photon vertex reaches the target (through `3`) before the right photon vertex. -/
abbrev vertexCorrLeft (f : Fin nf) : CutGraph nf where
  g :=
    { nV := 5
      nH := 12
      vtx := ![3, 3, 0, 2, 0, 1, 1, 2, 4, 4, 3, 4]
      kind := ![.target, .current f, .current f, .qqg f, .qqg f]
      pair := ![6, 2, 1, 4, 3, 9, 0, 8, 7, 5, 11, 10]
      pair_invol := by decide
      field := ![.quark f, .antiquark f, .quark f, .quark f, .antiquark f, .quark f,
        .antiquark f, .antiquark f, .quark f, .antiquark f, .gluon, .gluon] }
  side := ![true, true, false, true, true]

/-- **[GE.25a]** It is a DIS cut graph. -/
theorem vertexCorrLeft_isDIS (f : Fin nf) : (vertexCorrLeft f).IsDIS where
  wf :=
    { no_external := by intro h; fin_cases h <;> simp
      dual := by intro h; fin_cases h <;> rfl
      no_target_selfloop := by intro h; fin_cases h <;> simp
      signature := by intro v sig hsig; fin_cases v <;> cases hsig <;> exact .inl rfl
      ct_pos := by intro v j; fin_cases v <;> simp [VertexKind.ctOrder]
      connected := FGraph.connected_of_root _ 0 fun v => by
        fin_cases v
        · rfl
        · exact Relation.ReflTransGen.tail (.single ⟨2, rfl, rfl⟩) ⟨0, rfl, rfl⟩
        · exact .single ⟨4, rfl, rfl⟩
        · exact .single ⟨2, rfl, rfl⟩
        · exact Relation.ReflTransGen.tail
            (Relation.ReflTransGen.tail (.single ⟨2, rfl, rfl⟩) ⟨0, rfl, rfl⟩) ⟨5, rfl, rfl⟩ }
  one_target := Finset.card_eq_one.mpr ⟨0, by
    ext v; fin_cases v <;> simp [CutGraph.verticesOfKind]⟩
  currents := ⟨f, f, 1, 2, by simp, rfl, rfl, rfl, rfl, by
    intro u f'' hu; fin_cases u <;> simp_all⟩
  no_eikonal := by intro v; fin_cases v <;> simp
  no_pdfOp := by intro v a; fin_cases v <;> simp
  cut_ok := by intro h _; fin_cases h <;> trivial
  target_side := by intro v hv; fin_cases v <;> simp_all
  target_cut := by
    intro v hv s; fin_cases v <;> simp at hv
    cases s; exacts [⟨4, rfl, rfl⟩, ⟨2, rfl, rfl⟩]
  photon_reach := by
    intro v hv; fin_cases v
    · simp at hv
    · exact ⟨1, f, rfl, .refl⟩
    · exact ⟨2, f, rfl, .refl⟩
    · exact ⟨1, f, rfl, .single ⟨by simp, by simp, 0, rfl, rfl⟩⟩
    · exact ⟨1, f, rfl, .single ⟨by simp, by simp, 9, rfl, rfl⟩⟩
  no_target_leg := CutGraph.noTargetLegCorrection_of_rung _ (x := (3 : Fin 5)) (y := (4 : Fin 5))
    (l := (0 : Fin 12)) (l' := (9 : Fin 12)) (m := (10 : Fin 12)) (by simp)
    (by intro v hv; fin_cases v <;> simp [CutGraph.LegVertexOK] at hv ⊢) (by simp) (by simp)
    rfl rfl rfl rfl (by simp) (by simp) (by simp [CutGraph.LegVertexOK])
    (by simp [CutGraph.LegVertexOK])

/-- **[GE.25b]** It is in `disGraphs nf 2`. -/
theorem vertexCorrLeft_mem_disGraphs (f : Fin nf) : vertexCorrLeft f ∈ disGraphs nf 2 := by
  simp only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  exact ⟨vertexCorrLeft_isDIS f, by simp [FGraph.gPower, Fin.sum_univ_five, VertexKind.gPower]⟩

/-- **[GE.25c]** `A = {target}` is a region of it. -/
theorem vertexCorrLeft_isRegion (f : Fin nf) :
    (vertexCorrLeft f).IsRegion ({0} : Finset (Fin 5)) := by
  have hT : (vertexCorrLeft f).attachments ({0} : Finset (Fin 5)) true = {2} := by
    ext h; fin_cases h <;> simp [CutGraph.attachments]
  have hF : (vertexCorrLeft f).attachments ({0} : Finset (Fin 5)) false = {4} := by
    ext h; fin_cases h <;> simp [CutGraph.attachments]
  have hLT : (vertexCorrLeft f).targetLegs true = {2} := by
    ext h; fin_cases h <;> simp [CutGraph.targetLegs]
  have hLF : (vertexCorrLeft f).targetLegs false = {4} := by
    ext h; fin_cases h <;> simp [CutGraph.targetLegs]
  exact
  { target_mem := by intro v hv; fin_cases v <;> simp_all
    current_not_mem := by intro v f' hv; fin_cases v <;> simp_all
    A_connected := FGraph.inducedConnected_of_root _ _ 0 fun v hv => by
      fin_cases v <;> simp at hv; rfl
    H_connected := FGraph.inducedConnected_of_root _ _ 1 fun v hv => by
      fin_cases v <;> simp at hv
      · rfl
      · exact Relation.ReflTransGen.tail (.single ⟨by simp, by simp, 5, rfl, rfl⟩)
          ⟨by simp, by simp, 8, rfl, rfl⟩
      · exact .single ⟨by simp, by simp, 6, rfl, rfl⟩
      · exact .single ⟨by simp, by simp, 5, rfl, rfl⟩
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
    no_target_selfEnergy := of_decide_eq_true rfl
    H_photon := of_decide_eq_true rfl }

/-- **[GE.25d] The canonical routing violates Q-I6 here:** it exists, and it puts `q` on a
half-edge at the target, so it does not avoid the region `A = {target}` [GE.25c]. The canonical
`q` path is a breadth-first search through all lines, and its sweeps visit half-edges in index
order, so whether it avoids `A` depends on the labelling. -/
theorem canonicalRouting_vertexCorrLeft_not_qAvoids :
    ∃ R ∈ canonicalRouting (vertexCorrLeft (0 : Fin 1)), ¬ R.QAvoids ({0} : Finset (Fin 5)) := by
  decide

/-- **[GE.25e]** The routing avoiding the region `A = {target}` [GE.7p'] exists on the same graph,
and keeps `q` off `A` by [GE.7s]. -/
theorem canonicalRoutingAvoiding_vertexCorrLeft :
    (canonicalRoutingAvoiding (vertexCorrLeft (0 : Fin 1)) {0}).isSome = true ∧
      ∀ R ∈ canonicalRoutingAvoiding (vertexCorrLeft (0 : Fin 1)) {0},
        R.QAvoids ({0} : Finset (Fin 5)) :=
  ⟨by decide, canonicalRoutingAvoiding_qAvoids _ _⟩

/-! ### The regulated direction and the UV subtractions on the examples -/

/-- **[GE.26] Real emission: the regulated direction is `e₁`**, the gluon loop ([GE.E27d]): the
target legs carry loop `0` only [GE.24]. The cut quark line carries `q − ℓ₁` plus the target
momentum, so the hard loop's regulated momentum runs through both cut lines ([GE.26a]; Agent H's
review of #24). (Old, with cut lines as coordinates: `e₀ − e₁`.) -/
theorem hardDirs_realEmission :
    ∀ R ∈ canonicalRouting (realEmission (0 : Fin 1)),
      hardDirs R = [Pi.single ⟨1, by decide⟩ 1] := by
  decide

/-- **[GE.26a] Real emission: both cut lines carry `l_reg` with coefficient `±1`**, i.e.
`c'² = 1` in [GE.E28] (with [GE.E21d] for the unsubstituted base term), so both cut `δ⁺` put
`l_reg²` in the mass shell and [GE.E28c] gives the `d − 2`-dimensional sphere. -/
theorem realEmission_cut_regCoeff :
    ∀ R ∈ canonicalRouting (realEmission (0 : Fin 1)), ∀ h,
      Canon.isCut (realEmission (0 : Fin 1)) h = true →
      (∑ i, R.loopCoeff h i *
        (Pi.single ⟨1, by decide⟩ 1 : Fin (realEmission (0 : Fin 1)).g.loops → ℤ) i) ^ 2 = 1 := by
  decide

/-- **[GE.26b]** Real emission and the handbag have no UV subtraction [GE.19a]. -/
theorem uvSubsOf_realEmission_handbag :
    (∀ R ∈ canonicalRouting (realEmission (0 : Fin 1)), uvSubsOf R = []) ∧
      ∀ R ∈ canonicalRouting (handbag (0 : Fin 1)), uvSubsOf R = [] := by
  decide

/-- **[GE.26c] The vertex correction:** one regulated direction, a unit vector (the gluon loop,
which does not touch the target), and one UV subtraction of kind `vertex` [GE.19a]. -/
theorem vertexCorrLeft_hard_uv :
    ∀ R ∈ canonicalRouting (vertexCorrLeft (0 : Fin 1)),
      (∃ j, hardDirs R = [Pi.single j 1]) ∧ (uvSubsOf R).map (fun u => decide (u.kind = .vertex)) = [true] := by
  decide

/-! ### B22 (a): the tree-level PDF graphs -/

-- [GE.27] `pdfTree` is in `GraphExpr.lean` (B30 Q2).

/-- **[GE.27a.w]** The two eikonal half-edges of the tree start and terminate their walks. -/
private theorem pdfTree_wilson_paths (a : Parton nf) : ∀ h, (pdfTree a).g.field h = .eikonal →
    (pdfTree a).OnWilsonPath a h := by
  intro h hh
  have he : h = 3 ∨ h = 5 := by
    cases a <;> fin_cases h <;> first | exact Or.inl rfl | exact Or.inr rfl | cases hh
  rcases he with rfl | rfl
  all_goals
    refine ⟨_, _, _, rfl, rfl, .refl, .inl rfl, .refl, ?_⟩
    simp [CutGraph.IsCutEikonal, CutGraph.IsCut]

/-- **[GE.27a]** For a quark or an antiquark, the tree graph is a PDF cut graph for that parton
(decision B22 (a): the left operator carries `a.dual`, the right one `a`). -/
theorem pdfTree_isPDF (a : Parton nf) (ha : a ≠ .gluon) : (pdfTree a).IsPDF a := by
  rcases a with f | f | _
  all_goals first
    | exact absurd rfl ha
    | exact
      { wf :=
          { no_external := by intro h; fin_cases h <;> simp
            dual := by intro h; fin_cases h <;> rfl
            no_target_selfloop := by intro h; fin_cases h <;> simp
            signature := by
              intro v sig hsig
              fin_cases v
              · cases hsig
              · exact .inr ⟨_, rfl, rfl⟩
              · cases hsig; exact .inl rfl
            ct_pos := by intro v j; fin_cases v <;> simp [VertexKind.ctOrder]
            connected := FGraph.connected_of_root _ 0 fun v => by
              fin_cases v
              · rfl
              · exact .single ⟨0, rfl, rfl⟩
              · exact .single ⟨1, rfl, rfl⟩ }
        one_target := Finset.card_eq_one.mpr ⟨0, by
          ext v; fin_cases v <;> simp [CutGraph.verticesOfKind]⟩
        ops := ⟨1, 2, by simp [Fin.ext_iff], rfl, rfl, rfl, rfl, by
          intro u b hu; fin_cases u <;> simp_all⟩
        no_current := by intro v; fin_cases v <;> rfl
        op_orient := by intro h hk he; fin_cases h <;> simp_all [Parton.toField, FieldKind.dual]
        cut_ok := by intro h _; fin_cases h <;> trivial
        target_side := by intro v hv; fin_cases v <;> simp_all
        wilson_reach := by
          intro v t ht
          have h : t = 0 := by fin_cases t <;> simp_all
          subst t
          fin_cases v
          · rfl
          · exact .single ⟨2, rfl, rfl, fun h => h.1.2.1 rfl⟩
          · exact .single ⟨4, rfl, rfl, fun h => h.1.2.1 rfl⟩
        wilson_paths := pdfTree_wilson_paths _
        no_target_leg := CutGraph.noTargetLegCorrection_of_forall _ fun v hv => by
          fin_cases v <;> simp [CutGraph.LegVertexOK] at hv }

/-- **[GE.27b] The quark tree graph is in `pdfGraphs nf (.quark f) 0`** (decision B22 (a)). -/
theorem pdfTree_quark_mem (f : Fin nf) : pdfTree (.quark f) ∈ pdfGraphs nf (.quark f) 0 := by
  simp only [pdfGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  exact ⟨pdfTree_isPDF _ (by simp), by simp [FGraph.gPower, Fin.sum_univ_three, VertexKind.gPower]⟩

/-- **[GE.27c] The antiquark tree graph is in `pdfGraphs nf (.antiquark f) 0`.** -/
theorem pdfTree_antiquark_mem (f : Fin nf) :
    pdfTree (.antiquark f) ∈ pdfGraphs nf (.antiquark f) 0 := by
  simp only [pdfGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  exact ⟨pdfTree_isPDF _ (by simp), by simp [FGraph.gPower, Fin.sum_univ_three, VertexKind.gPower]⟩

/-- **[GE.27h] The gluon tree graph is a PDF cut graph for the gluon** (B30 Q2: the gluon version
of [GE.27a]). -/
theorem pdfTree_gluon_isPDF : (pdfTree (nf := nf) .gluon).IsPDF .gluon :=
  { wf :=
      { no_external := by intro h; fin_cases h <;> simp
        dual := by intro h; fin_cases h <;> rfl
        no_target_selfloop := by intro h; fin_cases h <;> simp
        signature := by
          intro v sig hsig
          fin_cases v
          · cases hsig
          · exact .inr ⟨_, rfl, rfl⟩
          · cases hsig; exact .inl rfl
        ct_pos := by intro v j; fin_cases v <;> simp [VertexKind.ctOrder]
        connected := FGraph.connected_of_root _ 0 fun v => by
          fin_cases v
          · rfl
          · exact .single ⟨0, rfl, rfl⟩
          · exact .single ⟨1, rfl, rfl⟩ }
    one_target := Finset.card_eq_one.mpr ⟨0, by
      ext v; fin_cases v <;> simp [CutGraph.verticesOfKind]⟩
    ops := ⟨1, 2, by simp [Fin.ext_iff], rfl, rfl, rfl, rfl, by
      intro u b hu; fin_cases u <;> simp_all⟩
    no_current := by intro v; fin_cases v <;> rfl
    op_orient := by intro h hk he; fin_cases h <;> simp_all [Parton.toField, FieldKind.dual]
    cut_ok := by intro h _; fin_cases h <;> trivial
    target_side := by intro v hv; fin_cases v <;> simp_all
    wilson_reach := by
      intro v t ht
      have h : t = 0 := by fin_cases t <;> simp_all
      subst t
      fin_cases v
      · rfl
      · exact .single ⟨2, rfl, rfl, fun h => h.1.2.1 rfl⟩
      · exact .single ⟨4, rfl, rfl, fun h => h.1.2.1 rfl⟩
    wilson_paths := pdfTree_wilson_paths .gluon
    no_target_leg := CutGraph.noTargetLegCorrection_of_forall _ fun v hv => by
      fin_cases v <;> simp [CutGraph.LegVertexOK] at hv }

/-- **[GE.27i] The gluon tree graph is in `pdfGraphs nf .gluon 0`.** -/
theorem pdfTree_gluon_mem : pdfTree (nf := nf) .gluon ∈ pdfGraphs nf .gluon 0 := by
  simp only [pdfGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  exact ⟨pdfTree_gluon_isPDF, by simp [FGraph.gPower, Fin.sum_univ_three, VertexKind.gPower]⟩

/-- **[GE.27d] Target legs of the quark tree graph:** `[(.quark f, true), (.antiquark f, false)]`,
the leg pair of Q-G29 / G.29 (the correlator `Φ` of `f_q`). -/
theorem tLegs_pdfTree_quark (f : Fin nf) :
    tLegs (Γ := pdfTree (.quark f)) 0 = [(.quark f, true), (.antiquark f, false)] := by
  rfl

/-- **[GE.27e] Target legs of the antiquark tree graph:** `[(.antiquark f, true), (.quark f, false)]`,
the antiquark-left orientation of Q-G8 (the correlator `Φ̄` of `f_q̄`). -/
theorem tLegs_pdfTree_antiquark (f : Fin nf) :
    tLegs (Γ := pdfTree (.antiquark f)) 0 = [(.antiquark f, true), (.quark f, false)] := by
  rfl

/-- **[GE.27f] The PDF chain of the quark tree graph** [GE.E32]: `hs₁ = [0]` (the quark leaves the
target towards the left operator), `hs₂ = [4]` (from the right operator back to the target),
operator sign `1`. -/
theorem pdfChain_pdfTree_quark (f : Fin nf) (k : Kin nf) (ξ : ℝ) (hk : k.pdf = some (.quark f, ξ))
    (R : MomentumRouting (pdfTree (.quark f))) :
    pdfChain (Term.base k R) = some ([0], [4], 1) := by
  simp [pdfChain, Term.base, hk, hList, walkQuark, nextQuark, findField, isPdfOp,
    List.finRange, List.find?, Parton.toField, FieldKind.dual]
  rfl

/-- **[GE.27g] The PDF chain matrix of the tree graph** is the operator's `s γ⁺/2` [GE.E13a] (no
gluons; the target lines are `1`). -/
theorem pdfMatD_pdfTree_quark (f : Fin nf) (k : Kin nf) (R : MomentumRouting (pdfTree (.quark f)))
    (H : HardSplit (pdfTree (.quark f))) (η : ℝ) (d s : ℂ) :
    pdfMatD (Term.base k R) H η d [0] [4] s = (s / 2) • DiracModel4.γ (cvec ⟨0, 1, 0⟩) := by
  have hg : gluonReps (Γ := pdfTree (.quark f)) = [] := by
    simp [gluonReps, List.finRange, Parton.toField, FieldKind.dual]
  simp [pdfMatD, hg, pdfLineD, chainElemsD, quarkLineD, Term.base, matLine, fone, fmul, fsmul,
    pdfJunction, List.finRange, flatMatD_vec]

/-! ### B30: the PDF-counterterm branch on the real-emission graph -/

/-- **[GE.28] The real-emission counterterm is in the scope of the `pdfCt` branch** [GE.E33o]: for
the collinear region `A = {target, both quark–gluon vertices}` and the canonical routing, the hard
chain [GE.E33c], the hard cut line [GE.E33d] and the inflow loop [GE.E33e] exist, so the branch
evaluates the tree hard part `γ* q → q` and does not return `0` by scope. -/
theorem pdfCtScope_realEmission :
    ∀ R ∈ canonicalRouting (realEmission (0 : Fin 1)),
      ((hardChain R ({0, 3, 4} : Finset (Fin 5))).bind fun c => inflowLoop R c.1).isSome ∧
        (hardCutLine (Γ := realEmission (0 : Fin 1)) ({0, 3, 4} : Finset (Fin 5))).isSome := by
  decide

end GE

end DISFact
