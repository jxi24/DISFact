import DISFact.Graphs.GluonPdfPaint
import DISFact.Graphs.GluonPdfFlip

/-! # [G.38] Transport of the coloured scalar resolution sum -/
namespace DISFact.GE.GluonNet

variable {nf : ℕ} {Γ : CutGraph nf} (v : Equiv.Perm (Fin Γ.g.nV))
  (e : Equiv.Perm (Fin Γ.g.nH))

/-- **[G.38]** Cubic vertices in enumeration order. -/
def triples (Γ : CutGraph nf) :=
  (List.finRange Γ.g.nV).filter fun x => Γ.g.kind x == .ggg

/-- **[G.38]** Pair the actual alternatives with the vertex factors. -/
noncomputable def weightedBlocks (t : Term Γ) (H : HardSplit Γ) (σ : Assign Γ)
    (K : ℝ) (l r : Fin Γ.g.nH) : List (ℂ × List (Piece Γ.g.nH)) :=
  (1,(gluonOpTerms t H K l r).filterMap (pair? l r)) ::
    (triples Γ).map fun x =>
      (gluonPdfVertexColor σ x,(gggTermsD t H x).filterMap (cubic? (Γ := Γ)))

/-- **[G.38]** Colour each alternative before taking sections. -/
noncomputable def coloured (t : Term Γ) (H : HardSplit Γ) (σ : Assign Γ)
    (K : ℝ) (l r : Fin Γ.g.nH) :=
  (weightedBlocks t H σ K l r).map fun b => b.2.map (paint b.1)

/-- **[G.38]** Transport the operator together with every cubic vertex. -/
theorem coloured_relabel (wf : Γ.g.WellFormed) (k : Kin nf)
    (S : MomentumRouting (Γ.relabel v e)) (J : HardSplit (Γ.relabel v e))
    (d : ℂ) (σ : Assign Γ) (K : ℝ) (l r : Fin Γ.g.nH) :
    blocks (response J.lsq d (pdfPorts (Γ.relabel v e)) ∘ Piece.rename e)
      (coloured (Γ := Γ) (Term.base k S.unrelabel) ⟨J.dir,J.loops,J.lsq,J.extra⟩ σ K l r) =
    blocks (response J.lsq d (pdfPorts (Γ.relabel v e)))
      (coloured (Term.base k S) J (fun i => σ (e.symm i)) K (e l) (e r)) := by
  have hp : (triples (Γ.relabel v e)).Perm ((triples Γ).map v) := by
    unfold triples
    refine (List.perm_ext_iff_of_nodup ((List.nodup_finRange _).filter _)
      (((List.nodup_finRange _).filter _).map v.injective)).mpr fun y => ?_
    obtain ⟨x,rfl⟩ := v.surjective y
    rw [List.mem_map_of_injective v.injective]
    erw [List.mem_filter,List.mem_filter,relabel_kind]
    simp only [List.mem_finRange]
  let f := response (n := Γ.g.nH) J.lsq d (pdfPorts (Γ.relabel v e))
  have op (ts : List (ℂ × GEnd × GEnd)) :
      ((ts.filterMap (pair? l r)).map (paint 1)).map (f ∘ Piece.rename e) =
      ((ts.filterMap (pair? (e l) (e r))).map (paint 1)).map f := by
    induction ts with
    | nil => rfl
    | cons x xs ih =>
      rcases x with ⟨c,a,b⟩
      cases a <;> cases b <;> simp only [List.filterMap_cons,pair?,List.map_cons,ih] <;> rfl
  unfold blocks coloured weightedBlocks
  simp only [List.map_cons]
  apply Multiset.coe_eq_coe.mpr
  have eq : gluonOpTerms (Term.base k S) J K (e l) (e r) =
      gluonOpTerms (Term.base k S.unrelabel) ⟨J.dir,J.loops,J.lsq,J.extra⟩ K l r := by
    simp only [gluonOpTerms]; rfl
  erw [List.map_cons,eq,op]
  apply List.Perm.cons
  symm
  refine (((hp.map _).map _).map _).trans ?_
  erw [List.map_map,List.map_map,List.map_map,List.map_map,List.map_map]
  apply List.Perm.of_eq
  apply List.map_congr_left
  intro x hx
  have h := beq_iff_eq.mp (List.mem_filter.mp hx).2
  apply painted_relabel v e wf σ x h k S J d
  intro i hi hf
  apply (pdfPorts_relabel v e).mem_iff.mpr
  exact List.mem_map_of_mem (by simp [pdfPorts,hi,hf,h])

/-- **[G.38]** Generated scalar sum including all cubic colours. -/
noncomputable def colouredSum (t : Term Γ) (H : HardSplit Γ) (η : ℝ) (d : ℂ)
    (σ : Assign Γ) (K : ℝ) (l r : Fin Γ.g.nH) :=
  scalarSum H.lsq d (pdfPorts Γ) ((pdfPorts Γ).flatMap (fixedVertex Γ))
    ((pdfPorts Γ).flatMap (targetEnd Γ fun i => spin4 (Γ.g.field i) (σ i).1))
    (coloured t H σ K l r) ((lineBlocks t H η).map (List.map trimZero))

/-- **[G.38]** Arbitrary vertex and port permutations, including flipped lines. -/
theorem colouredSum_relabel (wf : Γ.g.WellFormed) (k : Kin nf) (kg : k.gaugeParam = 1)
    (S : MomentumRouting (Γ.relabel v e)) (J : HardSplit (Γ.relabel v e))
    (η : ℝ) (d : ℂ) (σ : Assign Γ) (K : ℝ) (l r : Fin Γ.g.nH) :
    colouredSum (Γ := Γ) (Term.base k S.unrelabel) ⟨J.dir,J.loops,J.lsq,J.extra⟩ η d σ K l r =
    colouredSum (Term.base k S) J η d (fun i => σ (e.symm i)) K (e l) (e r) :=
  scalarSum_relabel (n := Γ.g.nH) J.lsq d e (pdfPorts_relabel v e) (pdfFixedVertex_relabel v e)
    (pdfTargetEnd_relabel v e σ) (coloured_relabel v e wf k S J d σ K l r)
    (lines_relabel v e wf k kg S J η)


/-- **[G.38]** A piece without open Dirac indices. -/
private def slotless {n : ℕ} (z : Piece n) := ∀ e ∈ z.ends, e.2 ≠ End.slot

/-- **[G.38]** Every section of slotless blocks is slotless. -/
private theorem section_slotless {n : ℕ} {bs : List (List (Piece n))} {zs : List (Piece n)}
    (hz : zs ∈ bs.sections) (h : ∀ b ∈ bs, ∀ z ∈ b, slotless z) :
    ∀ z ∈ zs, slotless z := by
  replace hz := List.mem_sections.mp hz
  induction hz with
  | nil => simp
  | cons ha _ ih =>
    intro z hz
    rcases List.mem_cons.mp hz with rfl|hz
    · exact h _ (List.mem_cons_self ..) _ ha
    · exact ih (fun b hb => h b (List.mem_cons_of_mem _ hb)) _ hz

/-- **[G.38]** Without a quark vertex, no resolution produces a slot. -/
private theorem generated_scalar (nqq : ∀ x f, Γ.g.kind x ≠ .qqg f) (k : Kin nf) (R : MomentumRouting Γ) (H : HardSplit Γ)
    (η : ℝ) (σ : Assign Γ) (K : ℝ) (l r : Fin Γ.g.nH)
    (z : List (Piece Γ.g.nH) × List (Piece Γ.g.nH))
    (hz : z ∈ (vertexBlocks (Term.base k R) H K l r).sections.product
      (lineBlocks (Term.base k R) H η).sections) :
    scalarOnly (((pdfPorts Γ).flatMap (fixedVertex Γ) ++ z.1) ++
      ((pdfPorts Γ).flatMap (targetEnd Γ fun i => spin4 (Γ.g.field i) (σ i).1) ++ z.2.map trimZero)) := by
  obtain ⟨hv,hl⟩ := List.mem_product.mp hz
  have cv := section_slotless hv (by
    intro b hb
    rcases List.mem_cons.mp hb with rfl|hm
    · simp [gluonOpTerms,gluonOpExpansion,gluonOpTransverse,pair?,or_imp,forall_and,slotless]
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp hm
      unfold gggTermsD
      dsimp only
      split <;> simp [gggTermsAt,cubic?,slotless])
  have cl := section_slotless hl (by
    intro b hb
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hb
    dsimp only [gluonTermsD,Term.base]
    split <;> simp [pair?,or_imp,forall_and,slotless])

  intro u hu
  obtain ⟨w,hw,hm⟩ := List.mem_flatMap.mp hu
  suffices slotless w from this _ hm
  simp only [List.mem_append,List.mem_flatMap] at hw
  rcases hw with (⟨j,_,hj⟩|hw)|(⟨j,_,hj⟩|hw)
  · unfold fixedVertex at hj
    dsimp only at hj
    split at hj
    · exact (nqq _ _ (by assumption)).elim
    · simp at hj
      subst w
      simp [slotless]
    · simp at hj
  · exact cv _ hw
  · unfold targetEnd at hj
    dsimp only at hj
    split at hj <;> simp at hj
    subst w
    simp [slotless]
  · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hw
    unfold trimZero
    split
    · intro y hy
      obtain ⟨⟨i,b⟩,hb,rfl⟩ := List.mem_map.mp hy
      have hb' := cl _ ha _ hb
      cases b
      · simp [shapeEnd]
      · exact (hb' rfl).elim
    · exact cl _ ha

/-- **[G.38]** Recover the evaluator with its external cubic colour product. -/
theorem colouredSum_eq (nqq : ∀ x f, Γ.g.kind x ≠ .qqg f)
    (nq : ∀ i f, Γ.g.field i ≠ .quark f)
    (k : Kin nf) (R : MomentumRouting Γ) (H : HardSplit Γ)
    (η : ℝ) (d : ℂ) (σ : Assign Γ) (K : ℝ) (l r : Fin Γ.g.nH)
    (ok : (H.extra || (List.finRange Γ.g.loops).all fun i => H.dir i == 0) = true) :
    colouredSum (Term.base k R) H η d σ K l r =
    (lorentzNetD (Term.base k R) H η d σ K l r).map
      (((triples Γ).map (gluonPdfVertexColor σ)).prod * ·) := by
  unfold colouredSum coloured
  rw [scalarSum_paint,lorentz_generated k R H η d σ K l r ok,← resolutionSum_trim]
  have snd : (weightedBlocks (Term.base k R) H σ K l r).map Prod.snd =
      vertexBlocks (Term.base k R) H K l r := by
    simp only [weightedBlocks,vertexBlocks,triples,List.map_cons,List.map_map,Function.comp_def]
  have fst : ((weightedBlocks (Term.base k R) H σ K l r).map Prod.fst).prod =
      ((triples Γ).map (gluonPdfVertexColor σ)).prod := by
    simp [weightedBlocks,Function.comp_def]
  rw [fst,snd]
  apply congrArg
  unfold scalarSum resolutionSum
  have eq : (fun zs : List ℂ => (zs.map id).sum) = List.sum := by funext z; simp
  rw [collect,← eq,collect]
  congr 1
  apply List.map_congr_left
  rintro ⟨x,y⟩ hz
  obtain ⟨hx,hy⟩ := List.mem_product.mp hz
  rw [mapped_section] at hy
  obtain ⟨z,hz0,rfl⟩ := List.mem_map.mp hy
  have hs := generated_scalar nqq k R H η σ K l r (x,z) (List.mem_product.mpr ⟨hx,hz0⟩)
  simp only [scalarNet,ite_eq_left hs,Option.map_id,id_eq,
    fermions_no_quarks _ _ _ _ _ _ nq,mul_one,contract_evaluation]

/-- **[G.38]** For quark-free graphs the actual Lorentz sum transports
together with its cubic colours under arbitrary permutations. -/
theorem cubic_lorentz_relabel (wf : Γ.g.WellFormed)
    (nqq : ∀ x f, Γ.g.kind x ≠ .qqg f) (nq : ∀ i f, Γ.g.field i ≠ .quark f)
    (k : Kin nf) (kg : k.gaugeParam = 1)
    (S : MomentumRouting (Γ.relabel v e)) (J : HardSplit (Γ.relabel v e))
    (η : ℝ) (d : ℂ) (σ : Assign Γ) (K : ℝ) (l r : Fin Γ.g.nH)
    (ok : (J.extra || (List.finRange (Γ.relabel v e).g.loops).all fun i => J.dir i == 0) = true) :
    (lorentzNetD (Term.base k S.unrelabel) ⟨J.dir,J.loops,J.lsq,J.extra⟩ η d σ K l r).map
      (((triples Γ).map (gluonPdfVertexColor σ)).prod * ·) =
    (lorentzNetD (Term.base k S) J η d (fun i => σ (e.symm i)) K (e l) (e r)).map
      (((triples (Γ.relabel v e)).map
        (gluonPdfVertexColor (Γ := Γ.relabel v e) (fun i => σ (e.symm i)))).prod * ·) := by
  have h := colouredSum_relabel v e wf k kg S J η d σ K l r
  have nqq' : ∀ x f, (Γ.relabel v e).g.kind x ≠ .qqg f := fun x => nqq (v.symm x)
  have nq' : ∀ i f, (Γ.relabel v e).g.field i ≠ .quark f := fun i => nq (e.symm i)
  erw [colouredSum_eq nqq nq k _ _ η d σ K l r ok,
    colouredSum_eq nqq' nq' k S J η d _ K (e l) (e r) ok] at h
  exact h

end DISFact.GE.GluonNet
