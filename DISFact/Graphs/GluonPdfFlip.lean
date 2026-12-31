import DISFact.Graphs.GluonPdfGenerated
import DISFact.Graphs.GluonPdfCycles

/-! # [G.38] Reversing internal gluon representatives in Feynman gauge -/

namespace DISFact.GE.GluonNet

variable {nf : ℕ} {Γ : CutGraph nf} (v : Equiv.Perm (Fin Γ.g.nV))
  (e : Equiv.Perm (Fin Γ.g.nH))

/-- **[G.38]** Select the representative after renaming both ends. -/
def repImage (i : Fin Γ.g.nH) : Fin Γ.g.nH :=
  if e i < e (Γ.g.pair i) then e i else e (Γ.g.pair i)

/-- **[G.38]** The representative condition before relabelling. -/
private theorem mem_rep (i : Fin Γ.g.nH) :
    i ∈ innerGluonReps (Γ := Γ) ↔ i < Γ.g.pair i ∧ Γ.g.field i = .gluon ∧
      Γ.g.kind (Γ.g.vtx i) ≠ .target ∧ Γ.g.kind (Γ.g.vtx (Γ.g.pair i)) ≠ .target := by
  simp [innerGluonReps,gluonReps,and_assoc,and_comm,and_left_comm]

/-- **[G.38]** The representative may flip independently on each line. -/
theorem reps_relabel (wf : Γ.g.WellFormed) :
    (innerGluonReps (Γ := Γ.relabel v e)).Perm
      ((innerGluonReps (Γ := Γ)).map (repImage (Γ := Γ) e)) := by
  have nodup {Δ : CutGraph nf} : (innerGluonReps (Γ := Δ)).Nodup :=
    ((List.nodup_finRange _).filter _).filter _
  have inj : ∀ i ∈ innerGluonReps (Γ := Γ), ∀ j ∈ innerGluonReps (Γ := Γ),
      repImage (Γ := Γ) e i = repImage (Γ := Γ) e j → i = j := by
    intro i hi j hj
    have a := ((mem_rep (Γ := Γ) i).mp hi).1
    have b := ((mem_rep (Γ := Γ) j).mp hj).1
    unfold repImage
    split_ifs <;> rw [e.injective.eq_iff] <;> intro he
    · exact he
    · rw [he,Γ.g.pair_invol] at a
      exact (lt_asymm a b).elim
    · rw [← he,Γ.g.pair_invol] at b
      exact (lt_asymm a b).elim
    · simpa only [Γ.g.pair_invol] using congrArg Γ.g.pair he
  have mem (i : Fin Γ.g.nH) : e i ∈ innerGluonReps (Γ := Γ.relabel v e) ↔
      e i < e (Γ.g.pair i) ∧ Γ.g.field i = .gluon ∧
      Γ.g.kind (Γ.g.vtx i) ≠ .target ∧ Γ.g.kind (Γ.g.vtx (Γ.g.pair i)) ≠ .target := by
    refine (mem_rep (Γ := Γ.relabel v e) (e i)).trans ?_
    rw [relabel_pair,relabel_field,relabel_vtx,relabel_vtx,relabel_kind,relabel_kind]
    exact Iff.rfl
  have nd : (innerGluonReps (Γ := Γ.relabel v e) : List (Fin Γ.g.nH)).Nodup := nodup (Δ := Γ.relabel v e)
  refine (List.perm_ext_iff_of_nodup nd (List.Nodup.map_on inj (nodup (Δ := Γ)))).mpr fun y => ?_
  constructor
  · obtain ⟨i,rfl⟩ := e.surjective y
    intro hi
    obtain ⟨lt,fg,a,b⟩ := (mem i).mp hi
    apply List.mem_map.mpr
    by_cases h : i < Γ.g.pair i
    · exact ⟨i,(mem_rep (Γ := Γ) i).mpr ⟨h,fg,a,b⟩,ite_eq_left lt⟩
    · refine ⟨Γ.g.pair i,(mem_rep (Γ := Γ) _).mpr ?_,?_⟩
      · rw [Γ.g.pair_invol,wf.dual,fg]
        exact ⟨lt_of_le_of_ne (le_of_not_gt h) (wf.no_external i),rfl,b,a⟩
      · simp [repImage,Γ.g.pair_invol,not_lt.mpr lt.le]
        rfl
  · intro hy
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hy
    obtain ⟨lt,fg,a,b⟩ := (mem_rep (Γ := Γ) i).mp hi
    unfold repImage
    split
    · exact (mem i).mpr ⟨by assumption,fg,a,b⟩
    · rename_i hn
      apply (mem _).mpr
      rw [Γ.g.pair_invol,wf.dual,fg]
      exact ⟨lt_of_le_of_ne (le_of_not_gt hn) (e.injective.ne (wf.no_external i)),rfl,b,a⟩


/-- **[G.38]** The numerical data left after trimming a longitudinal
alternative in Feynman gauge. -/
private noncomputable def dummyLine : GluonNetLine := [(1,[.vec 0]),(1,[.lT])]

/-- **[G.38]** The metric alternative, with its two ports. -/
private def metricPiece {n : ℕ} (a b : Fin n) (s : ℂ) : Piece n := ⟨s,[(a,b)],[]⟩

/-- **[G.38]** Keep the zero-weight longitudinal alternative to retain
the complete failure test. -/
private noncomputable def zeroPiece {n : ℕ} (a b : Fin n) : Piece n :=
  ⟨0,[],[(a,.vec dummyLine),(b,.vec dummyLine)]⟩

/-- **[G.38]** A normalized block of propagator choices. -/
private noncomputable def block (t : Term Γ) (H : HardSplit Γ) (η : ℝ) (i : Fin Γ.g.nH) :=
  ((gluonTermsD t H η i).filterMap (pair? i (Γ.g.pair i))).map trimZero

/-- **[G.38]** The two possible bare blocks in Feynman gauge. -/
private theorem block_eq (k : Kin nf) (kg : k.gaugeParam = 1) (R : MomentumRouting Γ)
    (H : HardSplit Γ) (η : ℝ) (i : Fin Γ.g.nH) :
    block (Term.base k R) H η i =
      if Canon.isCut Γ i then [metricPiece i (Γ.g.pair i) (-1)] else
      [metricPiece i (Γ.g.pair i) (Chain.sideConj (Γ.side (Γ.g.vtx i)) (-Complex.I) /
        Model.SM.feynmanDenom (Γ.side (Γ.g.vtx i)) (sqD (Term.base k R) H i) η),
        zeroPiece i (Γ.g.pair i)] := by
  have met (s : ℂ) : trimZero (metricPiece i (Γ.g.pair i) s) = metricPiece i (Γ.g.pair i) s := by
    unfold trimZero; split <;> rfl
  have num (j : Fin Γ.g.nH) : (Term.base k R).gnum j = .feynman := rfl
  have gauge : (Term.base k R).kin.gaugeParam = 1 := kg
  unfold block
  simp only [gluonTermsD,num,gauge,Complex.ofReal_one,sub_self,neg_zero,mul_zero,zero_div]
  split
  · exact congrArg (fun z => [z]) (met _)
  · exact congrArg₂ List.cons (met _) (by
      change [trimZero ⟨0,[],[(i,.vec _),(Γ.g.pair i,.vec _)]⟩] = _
      rw [trimZero,ite_eq_left (by rfl)]
      rfl)

/-- **[G.38]** The regulated denominator is even under reversal. -/
private theorem square_pair (k : Kin nf) (R : MomentumRouting Γ) (H : HardSplit Γ)
    (i : Fin Γ.g.nH) :
    sqD (Term.base k R) H (Γ.g.pair i) = sqD (Term.base k R) H i := by
  have mom (L : FullLoop Γ) : (Term.base k R).propMom (Γ.g.pair i) L =
      lcNeg ((Term.base k R).propMom i L) := by
    simp only [Term.propMom,Term.base,lineMomentum,R.pair_loop,R.pair_q,lcAdd,zlin,
      lcZsmul,lcNeg,Pi.neg_apply,Int.cast_neg,neg_mul,neg_smul,Finset.sum_neg_distrib,neg_add]
  have coeff : ltCoeff (Term.base k R) H.dir (Γ.g.pair i) =
      -ltCoeff (Term.base k R) H.dir i := by
    simp only [ltCoeff,mom,lcNeg,PiLp.neg_apply]
    push_cast
    ring
  have dot (q : LC) : LC.dot (lcNeg q) (lcNeg q) = LC.dot q q := by
    simp only [LC.dot,lcNeg,inner_neg_right,inner_neg_left]
    ring
  simp only [sqD,mom,coeff,dot,neg_sq]

/-- **[G.38]** Both directions of the metric give the same signature. -/
private theorem metric_swap (i j : Fin Γ.g.nH) (s : ℂ) :
    signature e (metricPiece j i s) = signature e (metricPiece i j s) := by
  simp [signature,metricPiece,ports,links,Multiset.coe_eq_coe,List.perm_pair]

/-- **[G.38]** The erased longitudinal ends are interchangeable. -/
private theorem zero_swap (i j : Fin Γ.g.nH) :
    signature e (zeroPiece j i) = signature e (zeroPiece i j) := by
  simp [signature,zeroPiece,ports,links,Multiset.coe_eq_coe,List.perm_pair]

/-- **[G.38]** The bare signature list is independent of the chosen end. -/
private theorem block_swap (k : Kin nf) (kg : k.gaugeParam = 1) (R : MomentumRouting Γ)
    (H : HardSplit Γ) (η : ℝ) (i : Fin Γ.g.nH)
    (ha : Γ.g.kind (Γ.g.vtx i) ≠ .target)
    (hb : Γ.g.kind (Γ.g.vtx (Γ.g.pair i)) ≠ .target) :
    (block (Term.base k R) H η (Γ.g.pair i)).map (signature e) =
      (block (Term.base k R) H η i).map (signature e) := by
  rw [block_eq k kg,block_eq k kg,Γ.g.pair_invol,square_pair]
  by_cases hs : Γ.side (Γ.g.vtx (Γ.g.pair i)) = Γ.side (Γ.g.vtx i)
  · simp [Canon.isCut,Γ.g.pair_invol,hs,metric_swap (Γ := Γ) e i (Γ.g.pair i),
      zero_swap (Γ := Γ) e i (Γ.g.pair i)]
  · simp [Canon.isCut,Γ.g.pair_invol,ha,hb,hs,Ne.symm hs,metric_swap (Γ := Γ) e i (Γ.g.pair i)]

/-- **[G.38]** The normalized block at an oriented image agrees with
the original block read in the same orientation. -/
private theorem block_image (k : Kin nf) (kg : k.gaugeParam = 1)
    (S : MomentumRouting (Γ.relabel v e)) (J : HardSplit (Γ.relabel v e))
    (η : ℝ) (i : Fin Γ.g.nH) :
    (block (Term.base k S) J η (e i)).map (signature (Equiv.refl _)) =
      (block (Term.base k S.unrelabel) ⟨J.dir,J.loops,J.lsq,J.extra⟩ η i).map (signature e) := by
  erw [block_eq k kg S J η (e i),block_eq k kg S.unrelabel _ η i]
  simp only [relabel_pair,relabel_vtx,relabel_side,isCut_relabel]
  split <;> rfl


/-- **[G.38]** All propagator alternatives match, including changes
of orientation and arbitrary reorderings. -/
theorem lines_relabel (wf : Γ.g.WellFormed) (k : Kin nf) (kg : k.gaugeParam = 1)
    (S : MomentumRouting (Γ.relabel v e)) (J : HardSplit (Γ.relabel v e)) (η : ℝ) :
    blocks (signature e) ((lineBlocks (Term.base k S.unrelabel)
      ⟨J.dir,J.loops,J.lsq,J.extra⟩ η).map (List.map trimZero)) =
    blocks (signature (Equiv.refl _)) ((lineBlocks (Term.base k S) J η).map (List.map trimZero)) := by
  have eq {Δ : CutGraph nf} (t : Term Δ) (H : HardSplit Δ) :
      (lineBlocks t H η).map (List.map trimZero) =
        (innerGluonReps (Γ := Δ)).map (block t H η) := by
    rw [lineBlocks,List.map_map]; rfl
  rw [eq,eq]
  unfold blocks
  apply Multiset.coe_eq_coe.mpr
  symm
  refine (((reps_relabel v e wf).map _).map _).trans ?_
  erw [List.map_map,List.map_map,List.map_map]
  apply List.Perm.of_eq
  apply List.map_congr_left
  intro i hi
  obtain ⟨_,_,ha,hb⟩ := (mem_rep (Γ := Γ) i).mp hi
  dsimp only [Function.comp,repImage]
  split
  · erw [block_image v e k kg S J η i]
    rfl
  · erw [block_image v e k kg S J η (Γ.g.pair i),block_swap e k kg _ _ η i ha hb]
    rfl

/-- **[G.38]** Normalization cannot introduce a dummy index. -/
private theorem shape_fixed (x : End) (u : GluonNetLine) (h : shapeEnd x = .vec u)
    (p : Equiv.Perm ℕ) : u.map (Chain.Dummy.term p) = u := by
  cases x with
  | slot => contradiction
  | vec ts =>
    simp only [shapeEnd,End.vec.injEq] at h
    subst u
    rw [List.map_map]
    apply List.map_congr_left
    rintro ⟨c,w⟩ _
    match w with
    | [] => rfl
    | [a] => cases a <;> rfl
    | a :: _ :: _ => cases a <;> rfl

/-- **[G.38]** Any section of a mapped list comes from an original section. -/
private theorem mapped_section {n : ℕ} (L : List (List (Piece n))) :
    (L.map (List.map trimZero)).sections = L.sections.map (List.map trimZero) := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons,List.sections,ih,List.flatMap_map,List.map_flatMap,
      List.map_map,Function.comp_def]

/-- **[G.38]** The normalized input to the open-chain theorem has only
external vector words and explicit quark slots. -/
private theorem fixed_trim {n : ℕ} {xs ys zs : List (Piece n)}
    (h : FixedEnds (xs ++ (ys ++ zs))) : FixedEnds (xs ++ (ys ++ zs.map trimZero)) := by
  intro i u hi p
  simp only [List.flatMap_append,List.mem_append] at hi
  rcases hi with ha|hb|hc
  · exact h _ _ (by simp only [List.flatMap_append,List.mem_append]; exact Or.inl ha) p
  · exact h _ _ (by simp only [List.flatMap_append,List.mem_append]; exact Or.inr (.inl hb)) p
  obtain ⟨q,hq,hm⟩ := List.mem_flatMap.mp hc
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hq
  unfold trimZero at hm
  split at hm
  · obtain ⟨x,_,hx⟩ := List.mem_map.mp hm
    exact shape_fixed x.2 u (congrArg Prod.snd hx) p
  · apply h i u _ p
    simp only [List.flatMap_append,List.mem_append]
    exact Or.inr (.inr (List.mem_flatMap.mpr ⟨w,hw,hm⟩))

/-- **[G.38]** In Feynman gauge all half-edge and vertex permutations
preserve the Lorentz evaluator on open chains without cubic vertices.
Internal gluon representatives may flip. -/
theorem lorentz_open_relabel (wf : Γ.g.WellFormed) (hk : pdfKinds Γ)
    (ha : ∀ h : Fin Γ.g.nH, h ∉ walkQuark (Γ := Γ) Γ.g.nH h)
    (no3 : ∀ x, Γ.g.kind x ≠ .ggg)
    (k : Kin nf) (kg : k.gaugeParam = 1) (S : MomentumRouting (Γ.relabel v e))
    (J : HardSplit (Γ.relabel v e)) (η : ℝ) (d : ℂ)
    (σ : Assign Γ) (K : ℝ) (l r : Fin Γ.g.nH)
    (ok : (J.extra || (List.finRange (Γ.relabel v e).g.loops).all fun i => J.dir i == 0) = true) :
    lorentzNetD (Term.base k S.unrelabel) ⟨J.dir,J.loops,J.lsq,J.extra⟩ η d σ K l r =
      lorentzNetD (Term.base k S) J η d (fun i => σ (e.symm i)) K (e l) (e r) := by
  let H : HardSplit Γ := ⟨J.dir,J.loops,J.lsq,J.extra⟩
  rw [lorentz_generated k S.unrelabel H η d σ K l r ok]
  erw [lorentz_generated k S J η d _ K (e l) (e r) ok]
  erw [← resolutionSum_trim H,← resolutionSum_trim J]
  refine resolutionSum_shared v e wf hk ha k S.unrelabel S H J η d σ rfl rfl
    (fun _ => rfl) (fun _ => rfl) (pdfPorts_relabel v e)
    (pdfFixedVertex_relabel v e) (pdfTargetEnd_relabel v e σ)
    (vertices_no_cubic v e k _ _ H J K l r no3 rfl (fun _ => rfl) (fun _ => rfl))
    (lines_relabel v e wf k kg S J η) ?_
  rintro ⟨x,y⟩ hz
  obtain ⟨hx,hy⟩ := List.mem_product.mp hz
  rw [mapped_section] at hy
  obtain ⟨z,hsection,rfl⟩ := List.mem_map.mp hy
  exact fixed_trim (generated_fixed k S.unrelabel H η σ K l r (x,z) (List.mem_product.mpr ⟨hx,hsection⟩))

/-- **[G.38]** At order two the PDF conditions suffice for the trace
factor. Reversals of propagators and all quark cycles are included. -/
theorem lorentz_pdf_relabel (pdf : Γ.IsPDF .gluon) (hk : pdfKinds Γ)
    (power : Γ.g.gPower ≤ 2)
    (no3 : ∀ x, Γ.g.kind x ≠ .ggg)
    (k : Kin nf) (kg : k.gaugeParam = 1) (S : MomentumRouting (Γ.relabel v e))
    (J : HardSplit (Γ.relabel v e)) (η : ℝ) (d : ℂ)
    (σ : Assign Γ) (K : ℝ) (l r : Fin Γ.g.nH)
    (ok : (J.extra || (List.finRange (Γ.relabel v e).g.loops).all fun i => J.dir i == 0) = true) :
    lorentzNetD (Term.base k S.unrelabel) ⟨J.dir,J.loops,J.lsq,J.extra⟩ η d σ K l r =
      lorentzNetD (Term.base k S) J η d (fun i => σ (e.symm i)) K (e l) (e r) := by
  have wf := pdf.wf
  let H : HardSplit Γ := ⟨J.dir,J.loops,J.lsq,J.extra⟩
  rw [lorentz_generated k S.unrelabel H η d σ K l r ok]
  erw [lorentz_generated k S J η d _ K (e l) (e r) ok]
  erw [← resolutionSum_trim H,← resolutionSum_trim J]
  refine resolutionSum_relabel_pairs v e H J rfl d (pdfPorts_relabel v e)
    (pdfFixedVertex_relabel v e) (pdfTargetEnd_relabel v e σ)
    (vertices_no_cubic v e k S.unrelabel S H J K l r no3 rfl (fun _ => rfl) (fun _ => rfl))
    (lines_relabel v e wf k kg S J η) (gluonPdfFermions (Term.base k S.unrelabel) H η d σ)
    (gluonPdfFermions (Term.base k S) J η d (fun i => σ (e.symm i))) ?_
  rintro ⟨x,y⟩ hz z' hw hw' a b ha hb _
  obtain ⟨hx,hy⟩ := List.mem_product.mp hz
  rw [mapped_section] at hy
  obtain ⟨z,hsection,rfl⟩ := List.mem_map.mp hy
  have fixed := fixed_trim (generated_fixed k S.unrelabel H η σ K l r (x,z)
    (List.mem_product.mpr ⟨hx,hsection⟩))
  obtain ⟨p,slot⟩ := contract_rename v e H J d (pdfPorts_relabel v e) hw hw' fixed ha hb
  exact (GluonCycles.fermions v e pdf hk power k S J η d σ a b p slot).symm

end DISFact.GE.GluonNet
