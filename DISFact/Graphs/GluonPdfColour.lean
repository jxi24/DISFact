import DISFact.Graphs.GluonPdfBoson

/-! # [G.38] Separating the antisymmetric vertex colours -/

namespace DISFact.GE
open GluonNet

variable {nf : ℕ} {Γ : CutGraph nf} (v : Equiv.Perm (Fin Γ.g.nV))
  (e : Equiv.Perm (Fin Γ.g.nH))

open Classical in
/-- **[G.38]** All colour factors except the cubic ones. -/
noncomputable def otherColours (σ : Assign Γ) (l r : Fin Γ.g.nH) : ℂ :=
  if gluonPdfLinesMatch σ then wilsonColor σ l r *
    ∏ x, if Γ.g.kind x = .ggg then 1 else gluonPdfVertexColor σ x
  else 0

/-- **[G.38]** Separate the cubic factors without dividing by a colour. -/
theorem splitColour (σ : Assign Γ) (l r : Fin Γ.g.nH) :
    gluonColorD σ l r = otherColours σ l r * ((triples Γ).map (gluonPdfVertexColor σ)).prod := by
  classical
  have nd : (triples Γ).Nodup := (List.nodup_finRange _).filter _
  have eq : (triples Γ).toFinset = Finset.univ.filter fun x => Γ.g.kind x = .ggg := by
    ext x
    simp [triples]
  rw [← List.prod_toFinset _ nd,eq,Finset.prod_filter]
  unfold gluonColorD otherColours
  split
  · rw [mul_assoc,← Finset.prod_mul_distrib]
    congr 1
    apply Finset.prod_congr rfl
    intro x _
    split <;> simp
  · exact (zero_mul _).symm

/-- **[G.38]** Arbitrary relabelling preserves all remaining colour factors. -/
theorem otherColours_relabel (wf : Γ.g.WellFormed) (σ : Assign Γ)
    (l r : Fin Γ.g.nH) (hl : Γ.g.kind (Γ.g.vtx l) = .pdfOp .gluon)
    (hr : Γ.g.kind (Γ.g.vtx r) = .pdfOp .gluon)
    (hm : gluonPdfLinesMatch (fun i => σ (e.symm i) : Assign (Γ.relabel v e)) ↔
      gluonPdfLinesMatch σ) :
    otherColours (fun i => σ (e.symm i) : Assign (Γ.relabel v e)) (e l) (e r) =
    otherColours σ l r := by
  classical
  unfold otherColours
  refine if_congr hm ?_ rfl
  refine congrArg₂ (· * ·) (wilsonColor_relabel v e wf σ l r hl hr) ?_
  symm
  refine Fintype.prod_equiv v _ _ fun x => ?_
  erw [relabel_kind]
  split
  · rfl
  · exact (gluonPdfVertexColor_relabel v e wf σ x (by assumption)).symm

/-- **[G.38]** Multiply back the target and all remaining colours,
including when the contraction failed or a factor vanishes. -/
theorem coloured_assignment (wf : Γ.g.WellFormed) (σ : Assign Γ)
    (l r : Fin Γ.g.nH) (hl : Γ.g.kind (Γ.g.vtx l) = .pdfOp .gluon)
    (hr : Γ.g.kind (Γ.g.vtx r) = .pdfOp .gluon)
    (hm : gluonPdfLinesMatch (fun i => σ (e.symm i) : Assign (Γ.relabel v e)) ↔
      gluonPdfLinesMatch σ)
    {T T' : ℂ} (ht : T' = T) {L L' : Option ℂ}
    (h : L.map (((triples Γ).map (gluonPdfVertexColor σ)).prod * ·) =
      L'.map (((triples (Γ.relabel v e)).map
        (gluonPdfVertexColor (Γ := Γ.relabel v e) (fun i => σ (e.symm i)))).prod * ·)) :
    (L'.map fun z => gluonColorD (fun i => σ (e.symm i) : Assign (Γ.relabel v e))
      (e l) (e r) * T' * z) = (L.map fun z => gluonColorD σ l r * T * z) := by
  have a := congrArg (Option.map (fun z => otherColours σ l r * T * z)) h.symm
  erw [splitColour σ,splitColour (Γ := Γ.relabel v e),otherColours_relabel v e wf σ l r hl hr hm,ht]
  simp only [Option.map_map,Function.comp_def] at a
  simpa only [mul_assoc,mul_left_comm,mul_comm] using a

end DISFact.GE
