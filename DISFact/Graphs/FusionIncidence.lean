import DISFact.Graphs.FusionTargetOrder
import DISFact.Graphs.FusionWilsonEdge
import DISFact.Graphs.FusionWilsonTarget

/-!
# [GE.E32f1] Wilson attachment incidence

A target spin change reaches exactly the vertex across its gluon edge.
These lemmas do not fix the representative of the edge or the ordering
of the vertices.
-/

namespace DISFact.GE

variable {nf : ℕ} {Γ : CutGraph nf}

/-- **[GE.E32f1]** The field lookup is local to its vertex. -/
private theorem vertex_of_lookup {v : Fin Γ.g.nV} {g : Fin Γ.g.nH}
    (hg : findField Γ v .gluon 0 = some g) : Γ.g.vtx g = v := by
  have hm := List.mem_of_getElem? hg
  exact (List.mem_filter.mp (List.mem_filter.mp hm).1).2 |> of_decide_eq_true

/-- **[GE.E32f1]** Neither orientation of an unrelated gluon sees the flip. -/
private theorem lookup_flip {h g : Fin Γ.g.nH} (h₁ : g ≠ h) (h₂ : g ≠ Γ.g.pair h)
    (σ : Assign Γ) :
    (fusionSlots (flipWilson h σ)).find? (fun e => e.1 == g || Γ.g.pair e.1 == g) =
    (fusionSlots σ).find? (fun e => e.1 == g || Γ.g.pair e.1 == g) := by
  unfold fusionSlots
  rw [List.find?_map, List.find?_map]
  simp only [Function.comp_def, tgtGluonEntry]
  generalize he : (tgtGluonReps (Γ := Γ)).find? (fun a => a == g || Γ.g.pair a == g) = x
  cases x with
  | none => rfl
  | some a =>
    have ha : a = g ∨ Γ.g.pair a = g := by simpa using List.find?_some he
    have ne : a ≠ h := by rintro rfl; exact ha.elim (Ne.symm h₁) (Ne.symm h₂)
    have np : Γ.g.pair a ≠ h := by
      rintro rfl
      rw [Γ.g.pair_invol] at h₂
      exact ha.elim (Ne.symm h₂) (Ne.symm h₁)
    have hn : (if Γ.g.kind (Γ.g.vtx a) == .target then a else Γ.g.pair a) ≠ h := by
      split <;> assumption
    simp only [Option.map_some, tgtGluonEntry, flipWilson, hn, ↓reduceIte]

/-- **[GE.E32f1]** The selected eikonal vertex contributes a constant
times the target's Wilson contraction, for either line representative. -/
private theorem selected_vertex {v : Fin Γ.g.nV} {h : Fin Γ.g.nH}
    (ht : Γ.g.kind (Γ.g.vtx h) = .target)
    (hw : Γ.g.kind (Γ.g.vtx (Γ.g.pair h)) = .eikonalG)
    (hf : findField Γ v .gluon 0 = some (Γ.g.pair h)) :
    ∃ C : ℂ, ∀ σ : Assign Γ, eikVertexD (fusionSlots σ) v =
      C * fusionWilsonSlot (spin4 (Γ.g.field h) (σ h).1) := by
  unfold eikVertexD fusionSlots
  simp only [hf, List.find?_map]
  simp only [Function.comp_def, tgtGluonEntry]
  generalize he : (tgtGluonReps (Γ := Γ)).find?
    (fun a => a == Γ.g.pair h || Γ.g.pair a == Γ.g.pair h) = x
  cases x with
  | none => exact ⟨0, fun _ => (zero_mul _).symm⟩
  | some a =>
    have ha : a = Γ.g.pair h ∨ Γ.g.pair a = Γ.g.pair h := by simpa using List.find?_some he
    refine ⟨Chain.sideConj (Γ.side v) (Complex.I * ((4 * Real.pi : ℝ) : ℂ)), ?_⟩
    intro σ
    rcases ha with ha | ha
    · subst a
      simp [tgtGluonEntry, hw, fusionWilsonSlot]
      left
      rw [show (if Γ.g.kind (Γ.g.vtx (Γ.g.pair h)) == .target then Γ.g.pair h else Γ.g.pair (Γ.g.pair h)) = h by simp [hw, Γ.g.pair_invol]]
    · have eq : a = h := by simpa only [Γ.g.pair_invol] using congrArg Γ.g.pair ha
      subst a
      simp [tgtGluonEntry, ht, fusionWilsonSlot]
      left
      rw [show (if Γ.g.kind (Γ.g.vtx h) == .target then h else Γ.g.pair h) = h by simp [ht]]

/-- **[GE.E32f1]** Other Wilson vertices are independent of the chosen spin. -/
private theorem other_vertex {h : Fin Γ.g.nH} {v : Fin Γ.g.nV}
    (hv : Γ.g.vtx h ≠ v) (hw : Γ.g.vtx (Γ.g.pair h) ≠ v) (σ : Assign Γ) :
    eikVertexD (fusionSlots (flipWilson h σ)) v = eikVertexD (fusionSlots σ) v := by
  unfold eikVertexD
  cases hf : findField Γ v .gluon 0 with
  | none => rfl
  | some g =>
    have hg := vertex_of_lookup hf
    have a : g ≠ h := by rintro rfl; contradiction
    have b : g ≠ Γ.g.pair h := by rintro rfl; contradiction
    simp only [lookup_flip a b]

/-- **[GE.E32f1]** Only vertices on the fermion path enter the chain.
All line coefficients in the target list are one. -/
private theorem chain_flip (t : Term Γ) (H : HardSplit Γ) (η : ℝ)
    {h : Fin Γ.g.nH} {path : List (Fin Γ.g.nH)}
    (outside : ∀ e ∈ path.tail, Γ.g.vtx h ≠ Γ.g.vtx e ∧ Γ.g.vtx (Γ.g.pair h) ≠ Γ.g.vtx e)
    (σ : Assign Γ) :
    chainLineD t H η .metric path (fusionSlots (flipWilson h σ)) =
      chainLineD t H η .metric path (fusionSlots σ) := by
  have coeff (τ : Assign Γ) :
      ((fusionSlots τ).map fun e => e.2.1) = (tgtGluonReps (Γ := Γ)).map (fun _ => (1 : ℂ)) := by
    rw [fusionSlots, List.map_map]; rfl
  unfold chainLineD
  rw [coeff, coeff]
  cases path with
  | nil => rfl
  | cons x xs =>
    simp only [chainElemsD, List.flatMap_def]
    congr 4
    apply List.map_congr_left
    intro e he
    obtain ⟨a, b⟩ := outside e (List.mem_reverse.mp he)
    have eq : vertexLineD t .metric (fusionSlots (flipWilson h σ)) (Γ.g.vtx e) =
        vertexLineD t .metric (fusionSlots σ) (Γ.g.vtx e) := by
      unfold vertexLineD
      cases hf : findField Γ (Γ.g.vtx e) .gluon 0 with
      | none => rfl
      | some g =>
        have hg := vertex_of_lookup hf
        have u : g ≠ h := by rintro rfl; contradiction
        have w : g ≠ Γ.g.pair h := by rintro rfl; contradiction
        simp only [lookup_flip u w]
    rw [eq]

/-- **[GE.E32f1]** The path test restricts all internal vertices to qqg.
In particular neither end of a Wilson attachment is read on the path. -/
private theorem path_outside {b : Parton nf} {path : List (Fin Γ.g.nH)}
    (walk : pdfWilsonPath Γ b = some path) {h : Fin Γ.g.nH}
    (ht : Γ.g.kind (Γ.g.vtx h) = .target)
    (hw : Γ.g.kind (Γ.g.vtx (Γ.g.pair h)) = .eikonalG) :
    ∀ e ∈ path.tail, Γ.g.vtx h ≠ Γ.g.vtx e ∧ Γ.g.vtx (Γ.g.pair h) ≠ Γ.g.vtx e := by
  unfold pdfWilsonPath pdfPairPath at walk
  obtain ⟨start, _, hx⟩ := Option.bind_eq_some_iff.mp walk
  obtain ⟨u, hu, heq⟩ := Option.bind_eq_some_iff.mp hx
  cases Option.some.inj heq
  unfold guard at hu
  split at hu
  · rename_i ok
    have hall := (Bool.and_eq_true _ _ |>.mp ok).1
    have hall' := (Bool.and_eq_true _ _ |>.mp hall).2
    intro e he
    have hk := List.all_eq_true.mp hall' e he
    constructor
    · intro eq
      rw [← eq, ht] at hk
      contradiction
    · intro eq
      rw [← eq, hw] at hk
      contradiction
  · contradiction

/-- **[GE.E32f1]** Any accepted Wilson path with a target-fed Wilson
vertex vanishes under the two D1 amplitude equalities. The incident
edge can be on either side and need not be its own line representative. -/
theorem pdfWilsonPre_zero_of_incidence (t : Term Γ) (H : HardSplit Γ) (η : ℝ) (d : ℂ)
    {b : Parton nf} {ξ : ℝ} {s : ℂ} {v : Fin Γ.g.nV} {path : List (Fin Γ.g.nH)}
    (pdf : t.kin.pdf = some (b, ξ)) (sgn : pdfFusionSign b = some s)
    (bare : t.pairProj = []) (target : fusionTarget Γ = some v)
    (walk : pdfWilsonPath Γ b = some path)
    (legs : (targetFactorEdges t v).map (fun h =>
      (Γ.g.field h, Γ.side (Γ.g.vtx (Γ.g.pair h)))) = [(.gluon, true), (.gluon, false)])
    (h : Fin Γ.g.nH) (hg : Γ.g.field h = .gluon) (hv : Γ.g.vtx h = v)
    (ht : Γ.g.kind v = .target)
    (hw : Γ.g.kind (Γ.g.vtx (Γ.g.pair h)) = .eikonalG)
    (hf : findField Γ (Γ.g.vtx (Γ.g.pair h)) .gluon 0 = some (Γ.g.pair h))
    (d1 : WilsonPairD1 t.kin.T) : pdfWilsonPre t H η d = some 0 := by
  let w := Γ.g.vtx (Γ.g.pair h)
  let ws := (List.finRange Γ.g.nV).filter fun x => Γ.g.kind x == .eikonalG
  have hm : w ∈ ws := by simp [w, ws, hw]
  have nd : ws.Nodup := (List.nodup_finRange _).filter _
  have atT : Γ.g.kind (Γ.g.vtx h) = .target := by rw [hv, ht]
  obtain ⟨C, hC⟩ := selected_vertex atT hw hf
  let G := fun σ : Assign Γ =>
    let ch := fusionSlots σ
    let word := chainLineD t.factorTerm H η .metric path ch
    C * ((ws.erase w).map (eikVertexD ch)).prod *
      (flatMatD H d (fmul word (pdfJunction s))).trace
  refine pdfWilsonPre_zero t H η d pdf sgn bare target walk h hg hv ht G
    (fun σ _ => targetFactor_flipWilson legs d1 h _ σ) ?_ ?_
  · intro σ _
    have ep := ((List.perm_cons_erase hm).map (eikVertexD (fusionSlots σ))).prod_eq
    simp only [List.map_cons, List.prod_cons] at ep
    unfold pdfWilsonWord
    dsimp only [G]
    rw [ep, hC σ]
    ring
  · intro σ _
    have rest : (ws.erase w).map (eikVertexD (fusionSlots (flipWilson h σ))) =
        (ws.erase w).map (eikVertexD (fusionSlots σ)) := by
      apply List.map_congr_left
      intro x hx
      have hx' : Γ.g.kind x = .eikonalG := by
        simpa using (List.mem_filter.mp (List.mem_of_mem_erase hx : x ∈ ws)).2
      refine other_vertex ?_ ?_ σ
      · intro eq; rw [← eq, atT] at hx'; contradiction
      · intro eq; subst x; exact nd.not_mem_erase (a := w) hx
    dsimp only [G]
    rw [rest, chain_flip _ _ _ (path_outside walk atT hw)]

/-- **[GE.E32f1]** A successful Wilson path has at least one attachment. -/
theorem pdfWilsonPath_vertex {b : Parton nf} {path : List (Fin Γ.g.nH)}
    (walk : pdfWilsonPath Γ b = some path) : ∃ w, Γ.g.kind w = .eikonalG := by
  by_contra! hn
  have no : (List.finRange Γ.g.nV).filter (fun v => Γ.g.kind v == .eikonalG) = [] := by
    simp [List.filter_eq_nil_iff, hn]
  simp [pdfWilsonPath, pdfPairPath, no, guard] at walk

/-- **[GE.E32f1]** For every labelling of a valid fermion PDF, every
value returned by the staged Wilson branch vanishes under D1. Neither
the side of the Wilson attachment nor its half-edge is an input. -/
theorem pdfWilsonPre_zero_of_D1 {b : Parton nf} (ok : Γ.IsPDF b)
    (t : Term Γ) (H : HardSplit Γ) (η : ℝ) (d : ℂ) {ξ : ℝ}
    (pdf : t.kin.pdf = some (b, ξ)) (d1 : WilsonPairD1 t.kin.T)
    {z : ℂ} (accepted : pdfWilsonPre t H η d = some z) : z = 0 := by
  cases sgn : pdfFusionSign b with
  | none => simp [pdfWilsonPre, pdf, sgn] at accepted
  | some s =>
    cases bare : t.pairProj with
    | cons p ps => simp [pdfWilsonPre, pdf, bare, guard] at accepted
    | nil =>
      cases target : fusionTarget Γ with
      | none => simp [pdfWilsonPre, pdf, bare, guard, target] at accepted
      | some v =>
        cases walk : pdfWilsonPath Γ b with
        | none => simp [pdfWilsonPre, pdf, sgn, bare, guard, target, walk] at accepted
        | some path =>
          obtain ⟨w, hw⟩ := pdfWilsonPath_vertex walk
          obtain ⟨h, hg, hv, he, hf⟩ := fusionWilson_edge ok target hw
          have ht : Γ.g.kind v = .target := by
            unfold fusionTarget at target
            split at target
            · simpa using List.find?_some target
            · contradiction
          have zero := pdfWilsonPre_zero_of_incidence t H η d pdf sgn bare target walk
            (fusionTarget_order ok t target) h hg hv ht (he.symm ▸ hw) (by rw [he]; exact hf) d1
          exact Option.some.inj (accepted.symm.trans zero)

end DISFact.GE
