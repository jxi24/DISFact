import DISFact.Graphs.GluonPdfFlip
import DISFact.Graphs.LegSymmetry

/-! # [G.38] Wilson propagators under arbitrary labellings -/
namespace DISFact.GE

variable {nf : ℕ} {Γ : CutGraph nf}
  (v : Equiv.Perm (Fin Γ.g.nV)) (e : Equiv.Perm (Fin Γ.g.nH))

/-- **[G.38]** Both operator species occur once in the signature. -/
theorem gluon_pdf_slots (wf : Γ.g.WellFormed) {x : Fin Γ.g.nV}
    (hx : Γ.g.kind x = .pdfOp .gluon) :
    (Γ.g.halfEdgesAt x).val.map Γ.g.field = {.gluon,.eikonal} := by
  have sig : (Γ.g.kind x).signature =
      some ({.gluon,.eikonal} : Multiset (FieldKind nf)) := by rw [hx]; rfl
  obtain hs | ⟨a,ha,hs⟩ := wf.signature _ _ sig
  · exact hs
  · rw [hx] at ha
    cases ha
    exact hs

/-- **[G.38]** Walking from a Wilson port commutes with the permutation. -/
private theorem chain (wf : Γ.g.WellFormed) (n : ℕ) (i : Fin Γ.g.nH)
    (he : Γ.g.field i = .eikonal) :
    eikChain (Γ := Γ.relabel v e) n (e i) = (eikChain (Γ := Γ) n i).map e := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    simp only [eikChain,List.map_cons]
    erw [isCut_relabel,gluon_eikNext_relabel v e wf i he]
    split
    · rfl
    cases h : eikNext (Γ := Γ) i with
    | none => rfl
    | some j =>
      have hj : Γ.g.field j = .eikonal := by
        have aux (x k) (a : findField Γ x .eikonal k = some j) : Γ.g.field j = .eikonal :=
          of_decide_eq_true (List.mem_filter.mp (List.mem_of_getElem? a)).2
        dsimp only [eikNext] at h
        split at h <;> try contradiction
        split at h <;> try contradiction
        split at h <;> cases h <;> exact aux _ _ (by assumption)
      exact congrArg (List.cons (e i)) (ih j hj)

/-- **[G.38]** The operator-side test does not depend on vertex order. -/
private theorem near (pdf : Γ.IsPDF .gluon) (i : Fin Γ.g.nH) :
    eikNear (Γ := Γ.relabel v e) (e i) = eikNear (Γ := Γ) i := by
  have iff' {Δ : CutGraph nf} (j : Fin Δ.g.nH) : eikNear (Γ := Δ) j = true ↔
      ∃ x a, isPdfOp (Γ := Δ) x = true ∧ findField Δ x .eikonal 0 = some a ∧
        j ∈ eikChain (Γ := Δ) Δ.g.nH a := by
    simp only [eikNear,List.any_eq_true,List.mem_finRange,true_and,Bool.and_eq_true]
    apply exists_congr
    intro x
    cases findField Δ x .eikonal 0 <;> simp
  have op (x : Fin Γ.g.nV) :
      isPdfOp (Γ := Γ.relabel v e) (v x) = isPdfOp (Γ := Γ) x := by
    unfold isPdfOp
    erw [relabel_kind]
  have field (x : Fin Γ.g.nV) (ho : isPdfOp (Γ := Γ) x = true) :
      findField (Γ.relabel v e) (v x) .eikonal 0 = (findField Γ x .eikonal 0).map e := by
    have hg : Γ.g.kind x = .pdfOp .gluon := by
      unfold isPdfOp at ho
      split at ho <;> try contradiction
      rename_i a hx
      obtain ⟨p,q,_,hp,hq,_,_,hu⟩ := pdf.ops
      rcases hu x a hx with rfl|rfl <;> assumption
    exact pdf_slot_unique v e x _ (by simp [gluon_pdf_slots pdf.wf hg])
  apply Bool.eq_iff_iff.mpr
  erw [iff',iff']
  constructor
  · rintro ⟨y,b,hy,hb,hi⟩
    obtain ⟨x,rfl⟩ := v.surjective y
    erw [op] at hy
    erw [field x hy] at hb
    obtain ⟨a,ha,rfl⟩ := Option.map_eq_some_iff.mp hb
    have he : Γ.g.field a = .eikonal :=
      of_decide_eq_true (List.mem_filter.mp (List.mem_of_getElem? ha)).2
    erw [chain v e pdf.wf _ a he,List.mem_map_of_injective e.injective] at hi
    exact ⟨x,a,hy,ha,hi⟩
  · rintro ⟨x,a,hx,ha,hi⟩
    have he : Γ.g.field a = .eikonal :=
      of_decide_eq_true (List.mem_filter.mp (List.mem_of_getElem? ha)).2
    refine ⟨v x,e a,(op x).trans hx,?_,?_⟩
    · erw [field x hx,ha]; rfl
    · erw [chain v e pdf.wf _ a he,List.mem_map_of_injective e.injective]
      exact hi

/-- **[G.38]** Transport each gluon encountered on the way to the cut. -/
private theorem emissions (pdf : Γ.IsPDF .gluon) (i : Fin Γ.g.nH)
    (he : Γ.g.field i = .eikonal) :
    eikEmissions (Γ := Γ.relabel v e) (e i) = (eikEmissions (Γ := Γ) i).map e := by
  have hn : eikNearEnd (Γ := Γ.relabel v e) (e i) = e (eikNearEnd (Γ := Γ) i) := by
    unfold eikNearEnd
    erw [near v e pdf,relabel_pair]
    cases h : eikNear (Γ := Γ) i <;> rfl
  have hg : Γ.g.field (eikNearEnd (Γ := Γ) i) = .eikonal := by
    unfold eikNearEnd
    split <;> simp [pdf.wf.dual,he,FieldKind.dual]
  have outer : eikOuterGluons (Γ := Γ.relabel v e) (e i) =
      (eikOuterGluons (Γ := Γ) i).map e := by
    unfold eikOuterGluons
    erw [hn,chain v e pdf.wf Γ.g.nH _ hg]
    generalize eikChain (Γ := Γ) Γ.g.nH (eikNearEnd (Γ := Γ) i) = xs
    induction xs with
    | nil => rfl
    | cons j js ih =>
      have a (x : Fin Γ.g.nV) (h : Γ.g.kind x = .eikonalG) :
          findField (Γ.relabel v e) (v x) .gluon 0 = (findField Γ x .gluon 0).map e := by
        apply pdf_slot_unique
        have sig : (Γ.g.kind x).signature =
            some ({.eikonal,.eikonal,.gluon} : Multiset (FieldKind nf)) := by rw [h]; rfl
        obtain hs | ⟨_,bad,_⟩ := pdf.wf.signature x _ sig
        · simp [hs]
        · rw [h] at bad; cases bad
      simp only [List.map_cons,List.filterMap_cons]
      erw [List.filterMap_cons,isCut_relabel,relabel_pair,relabel_vtx,relabel_kind]
      by_cases h : Γ.g.kind (Γ.g.vtx (Γ.g.pair j)) = .eikonalG
      · erw [a _ h]
        cases Canon.isCut Γ j <;> cases findField Γ (Γ.g.vtx (Γ.g.pair j)) .gluon 0 <;>
          simp only [h,beq_self_eq_true,↓reduceIte,Bool.false_eq_true,Option.map_none,
            Option.map_some,List.map_cons,ih] <;> rfl
      · simpa only [beq_eq_false_iff_ne.mpr h,Bool.false_eq_true,ite_false,ite_self] using ih
  unfold eikEmissions
  erw [outer,List.map_map,List.map_map]
  apply List.map_congr_left
  intro j _
  dsimp only [Function.comp]
  erw [relabel_vtx,relabel_side,relabel_pair]
  cases h : Γ.side (Γ.g.vtx j) <;> rfl

/-- **[G.38]** Neither end of a Wilson propagator belongs to the target. -/
theorem gluon_eikonal_not_target (pdf : Γ.IsPDF .gluon) (i : Fin Γ.g.nH)
    (he : Γ.g.field i = .eikonal) : Γ.g.kind (Γ.g.vtx i) ≠ .target := by
  obtain ⟨r,n,s,hr,_,path,eq,tail,hc⟩ := pdf.wilson_paths i he
  rcases eq with rfl|rfl'
  · cases path with
    | refl => rw [hr]; simp
    | tail _ h => rw [h.2.2.2.1,h.2.2.1]; simp
  · subst n
    rcases tail.cases_head with eq|⟨_,h,_⟩
    · subst s
      simpa only [Γ.g.pair_invol] using hc.1.2.1
    · have hh := h.2.2.1
      rw [Γ.g.pair_invol] at hh
      rw [hh]; simp

/-- **[G.38]** The factor attached to one Wilson segment. -/
private noncomputable def segment (t : Term Γ) (H : HardSplit Γ) (η : ℝ) (i : Fin Γ.g.nH) :=
  if Canon.isCut Γ i then (1 : ℂ) else
    Model.SM.eikonalProp (Γ.side (Γ.g.vtx i)) (eikPropagatorPlus t H i) η

/-- **[G.38]** The same near end and emission list are used on a reversed segment. -/
private theorem reverse_segment (pdf : Γ.IsPDF .gluon) (t : Term Γ) (H : HardSplit Γ)
    (η : ℝ) (i : Fin Γ.g.nH) (he : Γ.g.field i = .eikonal) :
    segment t H η (Γ.g.pair i) = segment t H η i := by
  have h₁ := gluon_eikonal_not_target pdf i he
  have h₂ := gluon_eikonal_not_target pdf (Γ.g.pair i) (by rw [pdf.wf.dual,he]; rfl)
  by_cases side : Γ.side (Γ.g.vtx i) = Γ.side (Γ.g.vtx (Γ.g.pair i))
  · have nc : ¬ Γ.IsCut i := fun h => h.2.2 side
    have hn := (pdf_eikNear_unique pdf).1 i he nc
    have eq : eikNearEnd (Γ := Γ) (Γ.g.pair i) = eikNearEnd (Γ := Γ) i := by
      unfold eikNearEnd
      rw [Γ.g.pair_invol]
      cases h : eikNear (Γ := Γ) i <;> cases g : eikNear (Γ := Γ) (Γ.g.pair i) <;>
        simp_all only [Bool.false_eq_true,↓reduceIte,ne_eq,not_true_eq_false]
    simp only [segment,Canon.isCut,Γ.g.pair_invol,side,eikPropagatorPlus,eikPlusAt,
      eikEmissions,eikOuterGluons,eq]
    simp
  · simp [segment,Canon.isCut,h₁,h₂,Γ.g.pair_invol,side,Ne.symm side]

/-- **[G.38]** Transport of a segment before choosing its representative. -/
private theorem segment_relabel (pdf : Γ.IsPDF .gluon) (k : Kin nf)
    (S : MomentumRouting (Γ.relabel v e)) (J : HardSplit (Γ.relabel v e))
    (η : ℝ) (i : Fin Γ.g.nH) (he : Γ.g.field i = .eikonal) :
    segment (Term.base k S) J η (e i) =
      segment (Term.base k S.unrelabel) ⟨J.dir,J.loops,J.lsq,J.extra⟩ η i := by
  have hn : eikNearEnd (Γ := Γ.relabel v e) (e i) = e (eikNearEnd (Γ := Γ) i) := by
    unfold eikNearEnd
    erw [near v e pdf,relabel_pair]
    cases h : eikNear (Γ := Γ) i <;> rfl
  unfold segment eikPropagatorPlus eikPlusAt
  erw [isCut_relabel,relabel_vtx,relabel_side,emissions v e pdf i he,hn]
  erw [List.isEmpty_map,List.map_map]
  rfl

/-- **[G.38]** Reindex the Wilson product, including representatives
whose orientation changes. -/
theorem gluon_eikLines_relabel (pdf : Γ.IsPDF .gluon) (k : Kin nf)
    (S : MomentumRouting (Γ.relabel v e)) (J : HardSplit (Γ.relabel v e)) (η : ℝ) :
    eikLinesD (Term.base k S) J η =
      eikLinesD (Term.base k S.unrelabel) ⟨J.dir,J.loops,J.lsq,J.extra⟩ η := by
  let reps (Δ : CutGraph nf) := Finset.univ.filter fun i =>
    i < Δ.g.pair i ∧ (Δ.g.field i == .eikonal) = true
  have mem {Δ : CutGraph nf} (i : Fin Δ.g.nH) :
      i ∈ reps Δ ↔ i < Δ.g.pair i ∧ Δ.g.field i = .eikonal := by simp [reps]
  have img (i : Fin Γ.g.nH) : e i ∈ reps (Γ.relabel v e) ↔
      e i < e (Γ.g.pair i) ∧ Γ.g.field i = .eikonal := by
    erw [mem,relabel_pair,relabel_field]
    rfl
  have wf := pdf.wf
  symm
  change (∏ i ∈ reps Γ, segment (Term.base k S.unrelabel) ⟨J.dir,J.loops,J.lsq,J.extra⟩ η i) =
    ∏ i ∈ reps (Γ.relabel v e), segment (Term.base k S) J η i
  refine Finset.prod_bij (fun i _ => GluonNet.repImage (Γ := Γ) e i) ?_ ?_ ?_ ?_
  · intro i hi
    have fg := ((mem i).mp hi).2
    unfold GluonNet.repImage
    split
    · exact (img i).mpr ⟨by assumption,fg⟩
    · rename_i hn
      apply (img _).mpr
      rw [Γ.g.pair_invol,wf.dual,fg]
      exact ⟨lt_of_le_of_ne (le_of_not_gt hn) (e.injective.ne (wf.no_external i)),rfl⟩
  · intro i hi j hj
    have a := ((mem i).mp hi).1
    have b := ((mem j).mp hj).1
    unfold GluonNet.repImage
    split_ifs <;> erw [e.injective.eq_iff] <;> intro he
    · exact he
    · rw [he,Γ.g.pair_invol] at a
      exact (lt_asymm a b).elim
    · rw [← he,Γ.g.pair_invol] at b
      exact (lt_asymm a b).elim
    · simpa only [Γ.g.pair_invol] using congrArg Γ.g.pair he
  · intro y hy
    obtain ⟨i,rfl⟩ := e.surjective y
    obtain ⟨lt,fg⟩ := (img i).mp hy
    by_cases h : i < Γ.g.pair i
    · exact ⟨i,(mem i).mpr ⟨h,fg⟩,ite_eq_left lt⟩
    · refine ⟨Γ.g.pair i,(mem _).mpr ?_,?_⟩
      · rw [Γ.g.pair_invol,wf.dual,fg]
        exact ⟨lt_of_le_of_ne (le_of_not_gt h) (wf.no_external i),rfl⟩
      · simp [GluonNet.repImage,Γ.g.pair_invol,not_lt.mpr lt.le]
        rfl
  · intro i hi
    have fg := ((mem i).mp hi).2
    unfold GluonNet.repImage
    split
    · exact (segment_relabel v e pdf k S J η i fg).symm
    · exact ((segment_relabel v e pdf k S J η (Γ.g.pair i) (by rw [wf.dual,fg]; rfl)).trans
        (reverse_segment pdf _ _ _ i fg)).symm

end DISFact.GE
